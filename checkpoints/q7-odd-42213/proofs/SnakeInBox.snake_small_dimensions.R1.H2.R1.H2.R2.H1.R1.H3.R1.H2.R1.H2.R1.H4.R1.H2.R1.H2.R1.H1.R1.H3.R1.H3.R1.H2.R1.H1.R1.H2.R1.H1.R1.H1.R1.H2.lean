import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (lf 123708011454621) (lf 1646665) (lf 122609976598687)) (node (node (lf 110512261177481) (lf 3211615) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 53331750412361) (lf 16175177933)) (node (node (lf 86321931657363) (lf 117657408552976) (lf 86321931657363) (lf 86321931657363)) (lf 99517749035156) (lf 122610110881991) (lf 2056371)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216607263) (lf 9224371956933029675162) (lf 17114587327))) (node (node (node (lf 10000375941) (lf 3326269) (lf 10000375941) (lf 10000375941)) (lf 11611185285) (lf 972888033719779464) (lf 15101321377)) (node (node (lf 918828892453707908) (lf 3506535) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 132505178579145) (lf 132507192058063)) (node (node (lf 6641530511650192507012) (lf 131951596797976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819341499) (lf 48934106603545) (lf 8523800663)) (node (node (lf 8117414157133615939724) (lf 126456722931776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362592289) (lf 68725718556701) (lf 16980517057))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 14832771277) (lf 1892455)) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 5839151123) (lf 62129856716849)) (node (node (lf 118208171532435) (lf 138548935098396) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311925) (lf 123709622509781) (lf 8523833403)) (node (node (lf 8191210140627843072142) (lf 131955623329876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14295834821) (lf 8265136760400524181660) (lf 3260675))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 7449862223) (lf 62129454243913)) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855234388183685070992) (lf 121510599237781) (lf 1007735)) (node (node (lf 119307817394313) (lf 105564391079976) (lf 119307817394313) (lf 119307817394313)) (lf 106115557138589) (lf 136904298930377) (lf 139105067180221)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 12027736546106405347334) (lf 69825364451359) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 57729796874311) (lf 8265145767599913156766)) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 62127843418185) (lf 15906480301)) (node (node (lf 117108525670547) (lf 139647641436176) (lf 117108525670547) (lf 117108525670547)) (lf 4362510361) (lf 119311441649815) (lf 1126035161941164210)) (node (node (lf 51129237069845) (lf 1736788) (lf 51129237069845) (lf 51129237069845)) (lf 106115691405471) (lf 53332555816989) (lf 17114833121))) (node (node (node (lf 13221666949) (lf 3309887) (lf 13221666949) (lf 13221666949)) (lf 56628003266567) (lf 1695949) (lf 15101272225)) (node (node (lf 96216999387271) (lf 3244399) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 1237015) (lf 86871887822876) (lf 1237015) (lf 1237015)) (lf 16845889723) (lf 66526426882121) (lf 16712130775)) (node (node (lf 34636831121431) (lf 139650862661696) (lf 34636831121431) (lf 34636831121431)) (lf 12953575601) (lf 105181121517887267174711324) (lf 16711950529))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (lf 96768366002340) (lf 15906480325) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (lf 33538661785629) (lf 123709622509769) (lf 17114816731)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 117111747289221) (lf 1826911) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 3359063) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 14027448519) (lf 57731273269289)) (node (node (lf 29139004465171) (lf 3473791) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 972894631594852500) (lf 1007715)) (node (node (lf 972861642219094152) (lf 126455112319016) (lf 972861642219094152) (lf 972861642219094152)) (lf 139101174472861) (lf 9150593986187843240136) (lf 1139548160517701820)) (node (node (lf 88521357631633) (lf 138555109113976) (lf 88521357631633) (lf 88521357631633)) (lf 113812943986823) (lf 69825364353055) (lf 3326235)))) (node (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (lf 1315079681447600132) (lf 99135754527523827993837576) (lf 53332689952801)) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (lf 7449468943) (lf 62127843385361) (lf 62129856897103)) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (lf 8120606745) (lf 9076798002144061571222) (lf 8389566549)) (node (node (lf 86322065875085) (lf 1966192) (lf 86322065875085) (lf 86322065875085)) (lf 140200686117023) (lf 53332555767885) (lf 17114800321))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 1679437) (lf 1892579)) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688721) (lf 8855446076609906966672) (lf 1144046262788341934)) (node (node (lf 47830836371475) (lf 105563585773596) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 66526963769429) (lf 2039929)) (node (node (lf 86441664369572614550765582) (lf 126457259802696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 869299194305052832) (lf 139103053766813) (lf 1144052859925168320))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 15906480269) (lf 131407143297191)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 1744981) (lf 16175177937)) (node (node (lf 18143619751945) (lf 123155906297886) (lf 18143619751945) (lf 18143619751945)) (lf 95507501207548606221221916) (lf 119311441666201) (lf 2072701)) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (lf 1630279) (lf 53332690001999) (lf 3383707))) (node (node (node (lf 110512261111943) (lf 3490135) (lf 110512261111943) (lf 110512261111943)) (lf 11879686285) (lf 14966972615) (lf 66527500509225)) (node (node (lf 46731190542357) (lf 85771570872336) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 87421711769747) (lf 139649252048936) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 1794139) (lf 14093884496544902529118)) (node (lf 106113677910169) (lf 127008023109831) (lf 123710025195735) (lf 3522847)))) (node (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (lf 12148088997) (lf 119310502109321) (lf 12986944728738600452128)) (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (lf 11879702671) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 99516339626117) (lf 116558433779736) (lf 99516339626117) (lf 99516339626117)) (lf 8120508441) (lf 1777753) (lf 8523817079)) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (lf 1144019321196232862) (lf 53332555702301) (lf 16980582641))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (lf 126455515504774) (lf 6241755205) (lf 15839543460)) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446953) (lf 5839167571) (lf 62129856946257)) (node (node (lf 118207768879251) (lf 123155772080156) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860085) (lf 66526963769417) (lf 8523849851)) (node (node (lf 7010483411371519295630) (lf 139651399532616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1459208065542299652) (lf 139103053717709) (lf 3187075))) (node (node (node (lf 40134925950983) (lf 3178833) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 7449747535) (lf 1108012517094375590)) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 132504104607913) (lf 102762089264516544363790356) (lf 1085498367919390896)) (node (node (lf 119307817394327) (lf 138549069316126) (lf 119307817394327) (lf 119307817394327)) (lf 103916399665309) (lf 123709622493337) (lf 14020088513050675216444)) (node (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 47833655336967) (lf 53332689936415) (lf 3522833))) (node (node (node (lf 110511187370117) (lf 3440987) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 14966972559) (lf 62129722466349)) (node (node (lf 46731190509573) (lf 1179664) (lf 46731190509573) (lf 46731190509573)) (lf 103915996995749) (lf 103367511432038939215052822) (lf 2023635)) (node (node (lf 120407194820755) (lf 116560312827956) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956091) (lf 14967087323) (lf 14093884494345342271550)) (node (lf 88521223381137) (lf 1035945575865450695) (lf 140202699612375) (lf 3326245))))) (node (node (node (node (node (lf 141838207991812) (lf 3457321) (lf 141838207991812) (lf 141838207991812)) (lf 106113677861009) (lf 44535120453701) (lf 140202699579551)) (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 62127843434569) (lf 16175177901)) (node (node (lf 99516071190675) (lf 123154966773776) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 135804653084887) (lf 1859795)) (node (node (lf 981886983952621714) (lf 139650057355316) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732417495893935505438) (lf 1810525) (lf 9408965512754617893054))) (node (node (node (lf 11074117765) (lf 3211583) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 972891882211819656) (lf 15101305049)) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (lf 12819226767) (lf 114912724066449) (lf 132507192058031)) (node (node (lf 7822122132367603810436) (lf 136349643374616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685107355) (lf 53332287348809) (lf 7986798679)) (node (node (lf 8117414157133615890572) (lf 131954281152576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356162593) (lf 68725718491165) (lf 16980385985))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (lf 97318121824393) (lf 15906513101) (lf 61029942616135)) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 14430150867) (lf 13577312605488510992464)) (node (node (lf 118208171532423) (lf 139648446742556) (lf 118208171532423) (lf 118208171532423)) (lf 35738221912093) (lf 119311441764553) (lf 17114833147)) (node (node (lf 8191210140077751713934) (lf 136353669906516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 117111478853765) (lf 9298167940976811344028) (lf 3293443))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 6375989263) (lf 62129454243881)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 119311307415701) (lf 974947)) (node (node (lf 720660063086346376) (lf 109962437656616) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472885) (lf 123709622395033) (lf 16980484317)) (node (node (lf 53330676293649) (lf 136355548954736) (lf 53330676293649) (lf 53330676293649)) (lf 12027736550504854511622) (lf 69825364418639) (lf 3277079)))) (node (node (node (node (lf 9798992004) (lf 3309867) (lf 9798992004) (lf 9798992004)) (lf 8265006124671490523280) (lf 57729796874309) (lf 1843297)) (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 62128917192781) (lf 1135039063399170220)) (node (node (lf 117110136283283) (lf 85772107743256) (lf 117110136283283) (lf 117110136283283)) (lf 8120705077) (lf 122609976533143) (lf 8389599349)) (node (node (lf 33537319477269) (lf 1753174) (lf 33537319477269) (lf 33537319477269)) (lf 140200686117051) (lf 68725718605909) (lf 17114833089))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (lf 1324083581899038726) (lf 1794253) (lf 8302034753247350751392)) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 132505178546321) (lf 131407143362735)) (node (node (lf 47830433718291) (lf 92369446043676) (lf 47830433718291) (lf 47830433718291)) (lf 12550824091) (lf 48934106505241) (lf 17114783975)) (node (node (lf 34636696870935) (lf 116561655005256) (lf 34636696870935) (lf 34636696870935)) (lf 12953575585) (lf 123709890978005) (lf 16175079617))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (lf 92919873962120) (lf 13758931085) (lf 108203214755541699262988326)) (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 14430134419) (lf 13577312604388730732592)) (node (node (lf 18143619768341) (lf 109961766567966) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810925) (lf 136904298930391) (lf 17114816699)) (node (node (lf 53328528793625) (lf 126458199326806) (lf 53328528793625) (lf 53328528793625)) (lf 13758931077) (lf 53332690034775) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 14966989007) (lf 66528037642313)) (node (node (lf 46731190509587) (lf 3506559) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 990909030104334484) (lf 1007699)) (node (node (lf 972865490711134344) (lf 131952670539816) (lf 972865490711134344) (lf 972865490711134344)) (lf 103915996946589) (lf 8265118743802991411352) (lf 2089087)) (node (node (lf 106113677910173) (lf 139654620758136) (lf 106113677910173) (lf 106113677910173)) (lf 127008023060679) (lf 105784551419033653416149022) (lf 3440925)))) (node (node (node (node (lf 2483134469) (lf 3309875) (lf 2483134469) (lf 2483134469)) (lf 99517413531813) (lf 99135754527527676485877768) (lf 53332555735073)) (node (node (lf 95118293082253) (lf 3228003) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122137102) (lf 62128917192721) (lf 62129856897071)) (node (node (lf 99516071190661) (lf 1245208) (lf 99516071190661) (lf 99516071190661)) (lf 4362412057) (lf 9076770979996205891734) (lf 8389566517)) (node (node (lf 103914386186381) (lf 2031736) (lf 103914386186381) (lf 103914386186381)) (lf 140200551866527) (lf 68725987057749) (lf 17114734817))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 5436448837) (lf 15906660517)) (node (node (lf 113811198828687) (lf 3408241) (lf 113811198828687) (lf 113811198828687)) (lf 62125695672361) (lf 8855446076609906933904) (lf 1080995317645164718)) (node (node (lf 47830836371463) (lf 109961632350236) (lf 47830836371463) (lf 47830836371463)) (lf 35738222026805) (lf 53332287332377) (lf 13872496543863466164312)) (node (node (lf 87421577519247) (lf 131954818023496) (lf 87421577519247) (lf 87421577519247)) (lf 1613893) (lf 123709890928845) (lf 1144050660901912768))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (lf 483375) (lf 1695823) (lf 1108016365720846534)) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 51132995625029) (lf 16175177905)) (node (node (lf 2214797333) (lf 126454441230366) (lf 2214797333) (lf 2214797333)) (lf 106115557187765) (lf 136903762043033) (lf 68726792364093)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 47834058006599) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 84122371432581) (lf 3539287) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 16040714439) (lf 1941613)) (node (node (lf 46730922074117) (lf 86871082516496) (lf 46730922074117) (lf 46730922074117)) (lf 33538661834773) (lf 103366625961301253300994070) (lf 111830139851395718072385586)) (node (node (lf 102815008792731) (lf 1474612) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401697964) (lf 6376104027) (lf 14093884496544902529086)) (node (lf 123705863954585) (lf 118211393151111) (lf 123710025162959) (lf 3326241)))) (node (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (lf 11342749829) (lf 972891882211819716) (lf 12986944728738332016672)) (node (node (lf 112710479093893) (lf 3408231) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (lf 4228358203) (lf 53332287348821) (lf 8121147495)) (node (node (lf 6936696433977169445004) (lf 116561118134336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1581121) (lf 68725987057693) (lf 16980582625))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 7315497029) (lf 15168209060)) (node (node (lf 82209907429028706310520840) (lf 3506545) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62125695639569) (lf 6107603027) (lf 62129856946225)) (node (node (lf 87421443301511) (lf 126454307012636) (lf 87421443301511) (lf 87421443301511)) (lf 68723570860061) (lf 53332287234073) (lf 8389615707)) (node (node (lf 8191075032088930599054) (lf 117661971955796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1459212463857246212) (lf 121510330736797) (lf 3195139))) (node (node (node (lf 40133315338245) (lf 3211601) (lf 40133315338245) (lf 40133315338245)) (lf 1532079) (lf 6375989319) (lf 1108016365720617126)) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 102762974726248130400632852) (lf 1007733)) (node (node (lf 119307280507017) (lf 139648580960286) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021045) (lf 136903762026697) (lf 14020088513050138345532)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 56629748359175) (lf 69825498701855) (lf 3178773))) (node (node (node (lf 110512261111941) (lf 3178845) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 16040714383) (lf 1639371844329504812)) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 103367511432038389123694614) (lf 2023603)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956079) (lf 16846135515) (lf 17114816751)) (node (lf 106113677893785) (lf 963883583378350214) (lf 122610245099679) (lf 3211559))))) (node (node (node (node (node (lf 1106053) (lf 3522857) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 57729259987013) (lf 140202699514015)) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 62128917192783) (lf 16980484301)) (node (node (lf 117108257235091) (lf 131951059927056) (lf 117108257235091) (lf 117108257235091)) (lf 103366241058964) (lf 122610110881943) (lf 1859763)) (node (node (lf 1286173) (lf 1572928) (lf 1286173) (lf 1286173)) (lf 11732696719620923932702) (lf 53332555817045) (lf 17114833145))) (node (node (node (lf 13221601413) (lf 3244351) (lf 13221601413) (lf 13221601413)) (lf 810742502202318980) (lf 972891882211803272) (lf 15101304993)) (node (node (lf 9961593105864873598982) (lf 3309933) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 132505178579089) (lf 132507191861423)) (node (node (lf 7822230218758660702340) (lf 138548666662936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16845873339) (lf 66526963769431) (lf 17114800375)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 11806208975238779502624) (lf 105180088500219139439820828) (lf 16712081633))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (lf 97318121808009) (lf 14027432077) (lf 61029808365639)) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 14698586323) (lf 13577312605488510992432)) (node (node (lf 711652314142883974) (lf 98966650126366) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723839311917) (lf 136903762043093) (lf 16980599003)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 13490495621) (lf 9298167940976811278492) (lf 3326211))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020201997) (lf 7449731087) (lf 66527500755017)) (node (node (lf 15944596496403) (lf 3408255) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 990910679573217476) (lf 974931)) (node (node (lf 7969714099905612644488) (lf 116559507521576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557073053) (lf 136904298930329) (lf 16980484285)) (node (node (lf 87045020344130017658339344) (lf 138554572243056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 118211393167559) (lf 52232641437727) (lf 3326231)))) (node (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 99135754527527676485877828) (lf 53332690051153)) (node (node (lf 42333143965709) (lf 3490145) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 62128917192777) (lf 1957999)) (node (node (lf 86321931657349) (lf 86871619387416) (lf 86321931657349) (lf 86321931657349)) (lf 3557105689) (lf 9076798002144061571270) (lf 8121131093)) (node (node (lf 33537050976269) (lf 1835104) (lf 33537050976269) (lf 33537050976269)) (lf 106115691307167) (lf 51133398294557) (lf 17114800369))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1324114368627269638) (lf 1794255) (lf 1859683)) (node (node (lf 113810124972175) (lf 3309935) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688745) (lf 8855446076609906966728) (lf 140203773255855)) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (lf 16845856923) (lf 66526426882073) (lf 17114783959)) (node (node (lf 86441664369572614550798358) (lf 117661166649416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953559217) (lf 139103053766869) (lf 1144052860462170336))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (lf 96768366002312) (lf 15906611405) (lf 108203214782563847118569510)) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 14698569875) (lf 16175194349)) (node (node (lf 2214797335) (lf 116558836432926) (lf 2214797335) (lf 2214797335)) (lf 68723570810909) (lf 123709622509721) (lf 16846119099)) (node (node (lf 35736342749201) (lf 131955757547606) (lf 35736342749201) (lf 35736342749201)) (lf 14295801989) (lf 69825498701915) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 16040730831) (lf 66528037642281)) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 990910679573102740) (lf 1007667)) (node (node (lf 972865490711117960) (lf 136350717116456) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100905971885) (lf 9150593986187843240088) (lf 69827243663455)) (node (node (lf 123705863954589) (lf 139654889193596) (lf 123705863954589) (lf 123705863954589)) (lf 118210990497927) (lf 105785658228184424664121374) (lf 3522845)))) (node (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (lf 11611218085) (lf 99135754527527676485861384) (lf 12986944728738600517712)) (node (node (lf 112710479126669) (lf 3309923) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 101553901283135817486237712) (lf 69826572574799)) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (lf 8120705065) (lf 9076798002144061472918) (lf 7852433461)) (node (node (lf 121508719763613) (lf 2064508) (lf 121508719763613) (lf 121508719763613)) (lf 140200551768223) (lf 53332555767837) (lf 17114734785))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 6241787981) (lf 15906414757)) (node (node (lf 927837190414786694) (lf 3441009) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 8855446076609772716176) (lf 1144046262788145326)) (node (node (lf 10256524826167014998022) (lf 116558702215196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 68723839311931) (lf 66526426865737) (lf 16712122584)) (node (node (lf 105014032031887) (lf 136352864600136) (lf 105014032031887) (lf 105014032031887)) (lf 46734412161093) (lf 139103322218709) (lf 1135043461647171776))) (node (node (node (lf 40133315338247) (lf 3342667) (lf 40133315338247) (lf 40133315338247)) (lf 163831125229612) (lf 5436465223) (lf 1108016365720846502)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 51132995510293) (lf 132507057660081)) (node (node (lf 88520954929301) (lf 131951999451166) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187741) (lf 123709622493385) (lf 14020088513050675347548)) (node (node (lf 53328528777241) (lf 131956428636256) (lf 53328528777241) (lf 53328528777241)) (lf 56630151028807) (lf 53332690001951) (lf 3326221))) (node (node (node (lf 92918464454789) (lf 3359067) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 13893165199) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 92368640737296) (lf 46732801155093) (lf 46732801155093)) (lf 4094074901) (lf 103367511432038939215151126) (lf 2056439)) (node (node (lf 120407194837147) (lf 105565196386356) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 8255168603) (lf 14093884496544902398014)) (node (lf 106113677910161) (lf 127007486173319) (lf 140202833862871) (lf 3227941)))) (node (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 7969930299079227113608) (lf 12986944727638820388896)) (node (node (lf 918828891648401540) (lf 3424615) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 114912858284177) (lf 13503521126143398363182)) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (lf 8254890043) (lf 48934106603593) (lf 8121147479)) (node (node (lf 8117288054694580748428) (lf 117660629778496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356260897) (lf 68725718556749) (lf 16980582593))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 7315628109) (lf 129757540286628)) (node (node (lf 82209907429036952849055752) (lf 3359091) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446929) (lf 5704933395) (lf 62129856913489)) (node (node (lf 118208171548823) (lf 131951865233436) (lf 118208171548823) (lf 118208171548823)) (lf 35738221977645) (lf 66526963769369) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 117111747322053) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 40133852209157) (lf 3375445) (lf 40133852209157) (lf 40133852209157)) (lf 12483674284) (lf 7449731143) (lf 9076870067985174806694)) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 102762974708232082422267924) (lf 958563)) (node (node (lf 119307817394325) (lf 98967321215016) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021021) (lf 119311307448473) (lf 14020088509751603462204)) (node (node (lf 35736342700049) (lf 131956831289446) (lf 35736342700049) (lf 35736342700049)) (lf 56630687948871) (lf 69825364451415) (lf 3326229))) (node (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 8781650092566125265038) (lf 1639378441399271468)) (node (node (lf 46732801122309) (lf 109960827043856) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173668) (lf 122610110882003) (lf 2056419)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956063) (lf 14832853147) (lf 17114718431)) (node (lf 123705863938201) (lf 1035941177416278150) (lf 140202699612319) (lf 3227943))))) (node (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 40136939708425) (lf 9371954918371161194702)) (node (node (lf 7379454317793297612932) (lf 3408225) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228259887) (lf 53331750395977) (lf 16980484269)) (node (node (lf 99516339626131) (lf 136349106503696) (lf 99516339626131) (lf 99516339626131)) (lf 4362510377) (lf 135804250415303) (lf 1728691)) (node (node (lf 33537319477275) (lf 1638472) (lf 33537319477275) (lf 33537319477275)) (lf 11732696719620923834398) (lf 68725987057755) (lf 17114833137))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 181425459019852) (lf 15101272273)) (node (node (lf 87420906365063) (lf 3211631) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 132506252353737) (lf 140203773452495)) (node (node (lf 7822230220957683957892) (lf 139648178307096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819325083) (lf 53332287348761) (lf 16712130791)) (node (node (lf 34636831121435) (lf 138551351017536) (lf 34636831121435) (lf 34636831121435)) (lf 12953575613) (lf 105181121531399715726917660) (lf 16712081601))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (lf 792726454291169416) (lf 14832738501) (lf 108203214782563847118798918)) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 14295916691) (lf 13577312605488510795824)) (node (node (lf 963857191810515078) (lf 1294366) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311901) (lf 119311441764505) (lf 16980598971)) (node (node (lf 35736342749213) (lf 139652204838996) (lf 35736342749213) (lf 35736342749213)) (lf 14295867589) (lf 9298167940976408625308) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3539285) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 100949364644900102929432590) (lf 66527500754985)) (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (lf 1378133375302656018) (lf 990910679573217428) (lf 974899)) (node (node (lf 972865490711134356) (lf 123156577386536) (lf 972865490711134356) (lf 972865490711134356)) (lf 139101174472877) (lf 136903761928345) (lf 16980353213)) (node (node (lf 88521357631641) (lf 139654083887216) (lf 88521357631641) (lf 88521357631641)) (lf 127007486189767) (lf 69825364418591) (lf 3293467)))) (node (node (node (node (lf 1409359877) (lf 3440943) (lf 1409359877) (lf 1409359877)) (lf 1315075283132653572) (lf 99135164195684672269221896) (lf 53332690051105)) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 53331750363153) (lf 69826572574823)) (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 8120606761) (lf 8191327264458147414166) (lf 8121131061)) (node (node (lf 85837127663781805736230924) (lf 1884262) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117039) (lf 68725718605853) (lf 17114800353))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 14631420108) (lf 23757373539)) (node (node (lf 96217938911367) (lf 3342703) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446959) (lf 8265082710607389065360) (lf 1144046262788341966)) (node (node (lf 47830433718279) (lf 1277980) (lf 47830433718279) (lf 47830433718279)) (lf 9224227824150620029082) (lf 53332287332425) (lf 16577781975)) (node (node (lf 86441664369572614550798350) (lf 123158724870216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12953559201) (lf 121510733455517) (lf 1144052860462039232))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (lf 96768365985928) (lf 14832738445) (lf 127008828350631)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 97318390276241) (lf 981902380739747986) (lf 16175194289)) (node (node (lf 1677910025) (lf 117658348077086) (lf 1677910025) (lf 1677910025)) (lf 68723570745373) (lf 136903762043081) (lf 1144052860663316666)) (node (node (lf 53328528793617) (lf 136353804124246) (lf 53328528793617) (lf 53328528793617)) (lf 954875284611965060) (lf 53332690034719) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3473751) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 14027448463) (lf 62129453998121)) (node (node (lf 29139004497941) (lf 83572547584016) (lf 29139004497941) (lf 29139004497941)) (lf 102266662445202) (lf 1761367) (lf 811091)) (node (node (lf 10404369013426366930962) (lf 138549740404776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905971869) (lf 9150593986187708924056) (lf 69826975227999)) (node (lf 88521357598865) (lf 127007083520135) (lf 105785658223678075989245982) (lf 3359007)))) (node (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 119310502125705) (lf 12986944728738600517664)) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 101553901350691461298487312) (lf 69826572574767)) (node (node (lf 117110136316053) (lf 109961363914776) (lf 117110136316053) (lf 117110136316053)) (lf 8120705049) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 103914386137229) (lf 2080894) (lf 103914386137229) (lf 103914386137229)) (lf 1144019871287689390) (lf 68725987057741) (lf 17114603713))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (lf 95668787273862) (lf 7315529805) (lf 15839543492)) (node (node (lf 927837191354310790) (lf 3457393) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446957) (lf 1728595) (lf 1974385)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (lf 33539064504349) (lf 66526426865689) (lf 2056315)) (node (node (lf 122606218043535) (lf 138551887888456) (lf 122606218043535) (lf 122606218043535)) (lf 46734143692805) (lf 123709890928797) (lf 3162371))) (node (node (node (lf 40133852209159) (lf 3359055) (lf 40133852209159) (lf 40133852209159)) (lf 1433773) (lf 6376005711) (lf 1071983720075411622)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 102762974726248130400632900) (lf 16174948529)) (node (node (lf 84122774184073) (lf 136350046027806) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472891) (lf 136904298930389) (lf 14020088513050675347516)) (node (node (lf 35736342732817) (lf 136354475212896) (lf 35736342732817) (lf 35736342732817)) (lf 56630687899719) (lf 69825498701903) (lf 3326223))) (node (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 16040845519) (lf 68727060930605)) (node (node (lf 29139004465157) (lf 98965710602256) (lf 29139004465157) (lf 29139004465157)) (lf 93091568025196665124454420) (lf 103367511405016791359471638) (lf 2023651)) (node (node (lf 102815008776339) (lf 109963242962996) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (lf 123708011454623) (lf 127008023044231) (lf 123710025162911) (lf 3309861)))) (node (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (lf 12148121765) (lf 936859236700815496) (lf 15101321433)) (node (node (lf 918828892453732493) (lf 3457383) (lf 918828892453732493) (lf 918828892453732493)) (lf 11745419407) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 117110136283269) (lf 126454038577176) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 66526426882133) (lf 8523800679)) (node (node (lf 8117414157133615939732) (lf 123158187999296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592305) (lf 51132995575837) (lf 16980517089))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (lf 89464347790445215167578120) (lf 14027432133) (lf 15839297700)) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91880723694654925561987088) (lf 6107619411) (lf 62129856913457)) (node (node (lf 118207768879239) (lf 136349911810076) (lf 118207768879239) (lf 118207768879239)) (lf 35738221977629) (lf 66526426767385) (lf 8523833435)) (node (node (lf 8191210140627843104910) (lf 126458065109076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 13758963909) (lf 9298167940976811344076) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 5302181903) (lf 66528037642343)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497320616) (lf 102762974726248130400518164) (lf 958547)) (node (node (lf 119307280490633) (lf 1376296) (lf 119307280490633) (lf 119307280490633)) (lf 106115557138605) (lf 136903762026649) (lf 16980598973)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 56630687883271) (lf 52232909938719) (lf 3211543))) (node (node (node (lf 110511187435657) (lf 3342685) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 1712209) (lf 16980517101)) (node (node (lf 83417800140907063963435012) (lf 116557896908816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241173652) (lf 119311441748167) (lf 2056403)) (node (node (lf 981886983952629915) (lf 131953475846196) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705567) (lf 14967070875) (lf 17114718399)) (node (lf 106113677893777) (lf 1035945575865442438) (lf 140202699579599) (lf 3309863))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26aa4f7c31512bd 0x13c24f8c5390a62 0x26424f9c3d70a46 0x27de4c789f58cbe) (w 0x27e64dd85251379 0x27e4298851f1391 0x19c039800a9393 0x8741b5830493f3)) (q (w 0x85c18249fb8232 0x1ce43ba49fd8232 0x280625c84f493ff 0x280e13a82770335) (w 0x28163aa86eb09ad 0xe2e1c5838f04b9 0x281e37286eb0ee9 0x282603780790015))) (q (q (w 0x13ce27c86e509e5 0x13ca27cc44b0139 0xbfa505c5d50a4e 0x17fc2864a0d86c2) (w 0x238c4344a0f8e5a 0x2352509c8411423 0x285e4438a1591ae 0x286e30b8a198eaa)) (q (w 0x1dca50ec2a70169 0x147426d4a1f8d1e 0x1cb42884a218972 0x2a512c13d1447) (w 0x2382513c1030226 0x28ae4698a2991c6 0x179c3ac8a2d8eea 0x2a517c7390e42)))) (q (q (q (w 0x28ce09b8a318276 0x1be428a4a358122 0x17cc1f2850f8a1e 0x47c1e184e88a2b) (w 0x28e650a88b2946f 0x282a51dc6c30eaa 0x7cc0b54a0b825a 0xe241c6825c947b)) (q (w 0x29060f8816a947f 0x290e2af85671355 0x290c4da855d1385 0x245c2ad89189487) (w 0x2302521ca431246 0x139a522c8e111c6 0x238c42e4a47822e 0x1e144d34a4990d2))) (q (q (w 0x1e744d44a4b8f22 0x2132525ca4b13da 0x7c44a84a4d91a2 0x29460b58a4f840e) (w 0x2212529c3910371 0x295e4708a5591c6 0x22f43794a598c36 0x149430d46f38fa2)) (q (w 0x2946528899e917b 0x294410381f31291 0x22e44374a5182d6 0x235c42f4a5b913e) (w 0x266a52fc88714bb 0x21a2530c9990aba 0x298e2788a5594aa 0x2232532c3eb0cb1))))) (q (q (q (q (w 0x186c4188a67911e 0xfac2894a69874a 0x29b6463886094d7 0x13c4537c6eb0ee1) (w 0x294e0f88a5294e3 0x143a539c3bd09c9 0x15744c44a7587da 0x17d453a4a77930e)) (q (w 0x29ee471882c94f3 0x4d253ec1fb1251 0x79c0dc47df8fbe 0x2a06109825c94ff) (w 0x2a0e49681171269 0x972542c6fb05fd 0xef42764a87859a 0x2a2e0f381ba9513))) (q (q (w 0x2a3649985631271 0x2a3e4d5811712ed 0x2622548c8e31161 0x2a564b98a93822e) (w 0x2a5e4c18117138d 0x109c405888310a5 0xbac17f4a9984aa 0x2a54ec10b1537)) (q (w 0x11945384a9f8216 0xfb4005445f88be 0x136436f84de88cb 0x9543e3880c89b3) (w 0x29c626184e6901b 0x27aa550c04f0495 0x180c5124aa38e42 0x1f8645f87e0944b)))) (q (q (q (w 0x2a0c087811112f1 0x2a0e2de84e692f3 0x2a96210843f0845 0x9723f2c7c70fc9) (w 0x235c40b4aa784da 0x15442b389ce902f 0x26d42a989ac9553 0x297c30e4aa99552)) (q (w 0x2ab61b782fe9557 0x137a53dca7b11c1 0x223c43244df9556 0x25ec1038974955f) (w 0x2ace16c824e9563 0x2ad60fe81fb133d 0x230a55bc8c71189 0x17c453a4ab994ba))) (q (q (w 0x16cc2d5842e94eb 0x226647188989577 0x160255ec73f0ee9 0x202c12a4abf8e8a) (w 0x2a4654888e09017 0x1cca560c2330499 0x84c1274ac39572 0x4e40054ac5859a)) (q (w 0x5b2564c13f158f 0x932565c1fb021e 0x231c46c4acd85b2 0x2a7e08f8a9e959f) (w 0x2a22568c59b0eb1 0xf042744a898b76 0x2b56393873495a7 0x76430c4ad78a32)))))) (q (q (q (q (q (w 0x2b6e03f816a95b3 0x18da56ec6e10eb1 0x14bc4c44adf8886 0xa541d84ae1930e) (w 0x4040054ae3853a 0x1e444e34ae5821a 0x4340b64ae79336 0x6460c880be95d3)) (q (w 0x181a575c4490d15 0x6e42388aed8afe 0xf0431d4aef8382 0x2bce3a6870895e3) (w 0x2bd63ac87cf11bd 0x1c9c57bc55b0e69 0x2bee463886c95f3 0x2bfe2788afd91ce))) (q (q (w 0x2224580c8c71089 0x186c582c4131607 0x2c2645f87bc960f 0x18da585c0031012) (w 0x20dc1dd4b0d8766 0x2c3e213884b0f72 0x18dc31d82790d15 0x9cc13c824e9623)) (q (w 0xdb412e4b138d16 0x1c1c3b384ea962b 0x2c5258bc301060a 0x2c244274b1586b6) (w 0x1d5a584c4270006 0x299c30d4b198ce6 0x286650c86149637 0x2c763e488d50eb1)))) (q (q (q (w 0x187458fca170eb1 0x2c8e54083009643 0x1c84592c5d309e1 0x217c46b8842964f) (w 0x5d42d885809653 0x2cb6174825c9657 0x18e2597c6850c6d 0x1d1c3844b318d0a)) (q (w 0x87c17e474785da 0x2cd60e281c09667 0x97259bc1e90381 0x1dd21aec35d06e2) (w 0x176c30d837194ae 0xc9c1cb4b3986fa 0x1f121cbc1c10376 0x1b4c57547c58f8e))) (q (q (w 0x18e4127863b04e6 0x71426f47c78432 0x1ec407083b101c6 0x1d2c194832d064a) (w 0x13fc28482ed0e12 0x90410d87350016 0x1a24224825d0c76 0xca6027860b1626)) (q (w 0x1a264758a670c29 0x234a575cb0d09ad 0x223c4384b3b9422 0x1ee441b83b890e3) (w 0x2cf6213884b106f 0x2c54dc1071535 0xe744ff4b3f93fa 0x234c47386170eb2))))) (q (q (q (q (w 0x21b43e887cb110a 0x12e439084f110d2 0xe762c987110e72 0x18ea5a0c7390ea9) (w 0x3ec26d4b43841a 0x18ea5a2c7150b2a 0x1d625a3c4d70766 0x285c30e4b498e72)) (q (w 0x2d2e5318616942f 0x21843e588d90ea9 0x31c47d4b4d89b6 0x2d46246861c969f) (w 0x185a5a9c4b909b5 0x295430b4b55963e 0x2d663a5825c96af 0x7145adcaef128d))) (q (q (w 0x282c279861b0252 0x1f443e588691112 0x19bc2098841108a 0x182c1e8848d00c6) (w 0x223c4244a0b8ba6 0x2d7e249861a96bb 0x18725b0c0f11259 0x23625b1c88708fe)) (q (w 0x1d5426c8b6594da 0x18e431d86730766 0x1bac26d4b678e22 0x23644328b698eb2) (w 0x206440d87cb0f9a 0x1efc3de80028f9b 0x1efe38887cc8f7b 0x1f363e5886109b5)))) (q (q (q (w 0x103a432c6731619 0x2c925b5c4d91652 0x12e439084db1492 0x2db60ef861c964b) (w 0x1b64015843f079d 0x13245794b6f8c72 0x1a0c340825d085e 0x22be40688ae96e3)) (q (w 0x1d5423f86730db1 0x1f2c44388d90c3a 0x1c4442f88610f92 0x10ec3aa4b738b26) (w 0x1ee4451867a96eb 0x1b625bbc4271096 0x8644af4b7988fe 0x2df631d8b7b92e6))) (q (q (w 0x193c1d983130612 0x2e0607a897296ff 0x2dcc12e84d905d2 0x164c369868316e2) (w 0x18e41208b6e96e3 0x1c9c1188b710c6e 0x2dbc31b4b7189a2 0x23e459b894696df)) (q (w 0x103c30b848f0bb6 0x23543e48843110e 0x24bc5b786730eaa 0x18c5b984d901e2) (w 0x257c14f829d052a 0xf444c38b71046e 0x2b5c3278651009e 0x13441f883eb0e72))))))) (q (q (q (q (q (q (w 0x1ec40f085930e22 0x182c3b587510736 0x1c9c39a85010a12 0x1f3c4024b3796fe) (w 0x1874581840e900b 0x2dc6175800a96df 0x9725b9c2ff13fa 0x2cdc4894b7f8462)) (q (w 0xec41bb8772966f 0x104a35dc2ab0d76 0x6825c1c48d0cde 0x24bc4a3825d02e6) (w 0x7540e5833115c6 0x1bc430e82f7038a 0x136c2268451091a 0x1e9c07a8b111322))) (q (q (w 0x8344c28973130e 0x218431b863b04f2 0x1f243e588871032 0x19cc3aa88d511b2) (w 0x1c4439c87510c6e 0x1f3c40e48198b26 0x257c16b80c88f9f 0x18c21f844b11f2)) (q (w 0xf3c0e281df00a6 0x123401584df16d6 0x1e9c07a899116ce 0xecc4c28973130e) (w 0x134439c83d11032 0x95240cc5930e22 0x210c206481d9616 0x2b5c32788189617)))) (q (q (q (w 0x206659b891307d6 0x123c22580c31209 0xf3c043847f091a 0x18e40e2802b0c3a) (w 0xcc43398ae30c6e 0x222446c87590eaa 0x2dc25c2c295053e 0x2e1e18282ff0446)) (q (w 0xf440318b831321 0x1f2c422895f0f4e 0x1c442688739170a 0x13c11b87a70b26) (w 0x2e1622483ce8f97 0x18e431d8b89803e 0x8da5c5c2190f8e 0x10ac384874f04b6))) (q (q (w 0x2c1e784cb05d6 0x13c31b86390056 0xa7c14a80c2971b 0x943e5823711f6) (w 0xf3c23f848f003e 0xf441d98449081e 0x18c11d84d1009e 0x1d5446a87c91086)) (q (w 0x1ce438885930ce6 0x2e3e3d389848f97 0x96c3a7842b1622 0x1c243b58751046e) (w 0x88c00584cb05d6 0x25823a7c7270c76 0x1a2c3d389990f96 0x1d3c224823704ae))))) (q (q (q (q (w 0x2b5c327804f1716 0x1d441f584d11226 0x2e323a7c819166e 0x20643a786390432) (w 0x134432787270ed6 0x18723a7c75107d6 0x77c5b747cb9606 0x268c47d8063091a)) (q (w 0x2dba40cc99912c2 0x25ac47a848d00be 0x20640f0831312c6 0x97414f82950186) (w 0x2e343a587910f1a 0xbac21f844b0e12 0x2c1e780870996 0xecc0158219043e))) (q (q (w 0x13c1e886370c72 0x258c246896a9033 0x2cde0f083130c3a 0x268c47d848d16d9) (w 0xa540618b371332 0x9742288443053e 0x1e443c6874b0d16 0x1e9c18989a8966f)) (q (w 0x25c40318b8313ce 0x210c4438b371372 0x1cdc3aa88d50f92 0x21c26582eb0e12) (w 0xf4410f82230016 0x21e3398751009e 0x18c484848f16dd 0x26e44b880c303c2)))) (q (q (q (w 0x1e9c3c686d11352 0x95c14f82950d16 0xf3c00f8025046e 0x21c31d83b30892) (w 0x13c1e888191716 0xc344c140878ea2 0xc4c4ba481992e2 0xc244ae4b37861a)) (q (w 0x20643c88b3712c2 0x257618489989033 0xecc5b580530651 0xca61e886390c76) (w 0x132c3a582ed0e11 0x86c10a800b04ba 0x1ec44d1848d0652 0x26a2194c04f0c16))) (q (q (w 0x257418483290f1a 0x164c388875101ea 0x265a194c81912e6 0x8c4194895d8f22) (w 0x1c9c3a780871032 0x13444898ad70c9e 0x21e2c9871107d6 0x952194c48d0819)) (q (w 0x213c213474f9012 0x20661a9825c9013 0x213e1b5835904b9 0x85c5b84b3796e6) (w 0x24c25b6c30505fe 0xc945914b6f909e 0x1bac3ac43258e02 0x217c46a84d71647)))))) (q (q (q (q (q (w 0x22e445b47c98f92 0x1b2c5b9c88b116f 0xb3c12e4b8d8c3a 0x97426587469723) (w 0x2e4e10d82150016 0x26125cac59509bd 0x2e664af8b978626 0x2e763ce8b9b9226)) (q (w 0x26145cfc30912e5 0x13c3938b929743 0x2e4e5ce82310c9e 0x2e8e17e875f0e11) (w 0xdb45b680290c75 0xba4005804f04ba 0xdb60278ba305d6 0x2d82423c8b9108d))) (q (q (w 0x37c1774b6181ea 0x13fc1b68ba085df 0x1e74118864f0e6a 0x124c47e436d8e4e) (w 0x2e4c1b644ff891a 0x2440d1436d9226 0x2e8e34387689727 0xdb63ce836d1735)) (q (w 0x1dd25cdc6870c71 0x2e2c11b4ba58dda 0x1ee43db80029717 0x21c1b689948f73) (w 0xc41b87b6810f 0x1ede2ca861686db 0x165441bc1d50c2d 0xe762e9839c974f)))) (q (q (q (w 0x8da5d4c5fd0f05 0x1bac5754b37966e 0x1c443ae87590ce6 0x262a5d5c8d510be) (w 0x54c5ab4bad810e 0x12e42e98b25164e 0x15ac20b87c682a7 0x1c9c4ae8ba10e6a)) (q (w 0x2e625d7c4d10c9e 0x2eb40a98baf12ba 0xf444ca87110b26 0x21c4898ad70c16) (w 0x24bc1ae8b3e82a7 0x1f4444286170b2a 0x12e42e98b2710d2 0x2eb61e881e11316))) (q (q (w 0x2e9c4988b6f167d 0x2c9c43487d1110a 0x2eb44ce84b90ba6 0x265c5d08b990462) (w 0x13c1e8879d0f0a 0x2d5c59347d195ae 0x12e45934b3f8ba6 0x2dbe2ca892e96af)) (q (w 0x54a5d3c12d128d 0x262448980870fa2 0x1e745d08912810f 0x8c458a8b6c82a7) (w 0x2e7611d8b9c8fa3 0x2a7c5ce87d112bd 0x2e76027808702a6 0x13ac5d6c01f0015))))) (q (q (q (q (w 0xc04127870705d6 0x2a7c5b6821304de 0x2ec6263800a975f 0x2a7c1808709042e) (w 0x2cdc2e28baf165a 0x156c1fd8429085a 0x2db439a83250a8a 0x2a7c32787270462)) (q (w 0x88c0054325809e 0x182c192895e965b 0xf3431d4b37973a 0x1e44505899696db) (w 0x2e62505c98b1732 0x261c50589910f4e 0x2e74192891315ae 0xa7414f8b370c16))) (q (q (w 0x151439a4a0b95f2 0x282e3938a0b15f3 0x8da59bc02b0015 0x13c30583251416) (w 0x2bd44194325973a 0xc9619280869417 0x31a57ac171033d 0x7144af88f905ae)) (q (w 0x186c337805300be 0xecc246840d081e 0x11a41f38b11130e 0x1adc1e8842908ea) (w 0x3125d7c8851082 0x17245114bb38126 0x2ede24689b8976b 0x13cc5dcca550c35)))) (q (q (q (w 0x2ef61e684ec9777 0x13925dfc3c10849 0xe4c3c14bc18782 0x2f165ac825d1787) (w 0x103c5e3c3b31621 0xc961928972881f 0x22244638845081d 0x5344c8848d0c36)) (q (w 0x10a432783d1029e 0x238c5d78990829b 0x1ec40a684f310d2 0x536305864f07a2) (w 0x5340a7c5d3132d 0xf9c4c383f11316 0xc244c287a70f22 0x2e744898ad7064a))) (q (q (w 0x53457c83fa829b 0x2bdc393804f010e 0x12b2043c727010e 0x7e405f80c7012a) (w 0x1840e28b4e829b 0x22145c1861b00a6 0x123443488e31082 0x26644d18b570ba6)) (q (w 0x7140e88b5a864b 0x12345dc440f8c16 0x26244c3899116ae 0xf442078b4f8ba6) (w 0x185c0f188f8881f 0xc1401181a30b06 0x28cc09b818106de 0x7445a74b5b837e)))))))) (q (q (q (q (q (q (q (w 0x238c4428b5b128e 0x56c27980c710d2 0x174c207812902b2 0x11a4238842d07a2) (w 0xa7414a825b08ea 0x13c51383fb046e 0xc944b0440f932e 0xf44207899b1496)) (q (w 0x1e6423a84690abe 0x8dc14a87850f3a 0x13c2b3855307f6 0x154c56b87d11316) (w 0x25cc51387270e6a 0xc964ca8087009e 0x103e38a85951649 0x1cd23e8c3071255))) (q (q (w 0x2586393892b8aa6 0x1cc0604a4b810e 0x103e07d840e96b7 0x1cd25cec12902c5) (w 0x159c39a4baf8abe 0x2f2639380871773 0x31c05f84450959 0x1f451a80c09797)) (q (w 0x251c49788f9072e 0x7140e881db03c6 0x11c41e8898b169e 0x13c1fd847508d2) (w 0x1e645d7839b0ed6 0x21c56b87270462 0xc1c4af4a359496 0xc961928a35169f)))) (q (q (q (w 0xc9451ac79d1309 0x2f363c28996864b 0x21c3938bb9064a 0x16545558b44864b) (w 0xc944ca4aab8972 0x26a43d389e6864b 0x2f460f38166979f 0x2d525e9c0530825)) (q (w 0x2f56389834103a2 0x1c4c1a681c916a9 0x1cd42a9898a97af 0x21c39385d317b3) (w 0x22be457869c97b7 0x1ae419c8459051e 0x18543b889ff04d6 0x221447387550eb2))) (q (q (w 0x21b447188c711a6 0x1c4c3908b5710d2 0x2f645eec5930e72 0xf44393864117b6) (w 0x2f66192808715ae 0x21c3938baf1311 0x1c225eccbd917b7 0x2f725efc32d0656)) (q (w 0xd2c3ab4bdd8ba6 0x295430a4be18cee 0x2f9657d84f097c7 0x2f5430b86e114c5) (w 0x265a531c5d503a2 0x298c4c24bd597b2 0x1e4456b83d10972 0x298e192859317aa))))) (q (q (q (q (w 0x18742468aa90e69 0x2eac46b888717b3 0x27344ce834103a2 0x193c393873114c6) (w 0x1e443c6808715ae 0x298e192859317aa 0x29362138a4d1101 0x1cc45ec45ef8bde)) (q (w 0x1fc0b64bd98b26 0x7143988aa9135a 0x2d6a554c1e31202 0x2c441e78b5b8122) (w 0xfec214846908ea 0x24045728aa90802 0x7140ed81e3126e 0x2eac46b888717b2))) (q (q (w 0x13c4e6899d0682 0x2aa62c984d10ea2 0x9bc1b9c32306e5 0x2eae06281a3033a) (w 0x2eac049868b0c6d 0x1d445728b5b079e 0x13443c8878d05e2 0x1f43e84bab8802)) (q (w 0xa541388bc48fa3 0x24a43e880c70182 0x76c0e28bab0fa3 0x2f0e3a58bc2978b) (w 0x11d42df8bc511f1 0x10a4216847108d2 0x182c027840107f6 0x2f160f184d10ea2)))) (q (q (q (w 0x5b25ecc29f0169 0x2fa62b38be78106 0x2b945f4830711e9 0x21c02788f111fa) (w 0x23d60f181db038a 0x2c51981710375 0x11c4234847516b6 0xfec4a5893316b7)) (q (w 0x13c5e288f51792 0x21c5ea8a630ca2 0x71419287270c9e 0x123455548f583b6) (w 0x7e44aa894b1252 0x1f44b54bc583de 0x2244c380c1091a 0x231c3f5818f060e))) (q (q (w 0x2d1407d8aab10c2 0x2261a084b90b26 0x13c5ad8bab1295 0x1f4423a84690852) (w 0x11d42df8bc50112 0x10a4216847108d2 0x19440278bc907f6 0x2aa426887510c16)) (q (w 0x2f543c6879114c6 0x1c9c3278ad7010e 0x135a044c8f5064a 0x124c47c47d190ca) (w 0x164c446861d0fd7 0xe9415e88f890cb 0x2d2c2e4878306ee 0x23743ac87370dc2)))))) (q (q (q (q (q (w 0x2644432888f1062 0xf441a088f50112 0x12e42c987130ca2 0x2f543c687911552) (w 0x193c56b8087064a 0x2f543c889850e4e 0x22e446d408997b6 0x1c9c495808890cb)) (q (w 0x135a044c973010e 0x164c3a8885d178e 0x265a446c6b70e22 0x22344718869164e) (w 0xfec21483d10972 0x223602787350ace 0x234c42e87d10ea9 0x1ce4593886911c6))) (q (q (w 0xf4425c888d179e 0x20623e8c7110b26 0x1f444c5481986be 0x21c3938ad70c9e) (w 0xc023e8c3251496 0x1e444c248698446 0x2ebc4c487d1111b 0x262a3e8c0870e4e)) (q (w 0x218426b88db8972 0x18ec46c83b3118e 0x1ec436c86730eba 0x1d4438082f90f06) (w 0xbe638883310736 0x21865138b2d0601 0x1e344c5839d132d 0x218400383cf1622)))) (q (q (q (w 0xf4414a829d05f2 0x164c5d78ad70c9e 0x11a43e88b8717b6 0x159c1fd842908e2) (w 0x21c5138a4b0e6a 0x194430587510112 0x2e2c1928727009e 0x2ebc04487350ace)) (q (w 0x21c327804f0e4e 0x1cd2043c3250ea2 0x2d9426b40898aca 0x21c4c642f98eba) (w 0x13a2192c9970f1e 0x79c5f4464f8986 0x179c1be87748ca3 0x21865b287588fa3))) (q (q (w 0xd3407d85a11442 0xa7c05b48f58e26 0xfc41f3856a9257 0x298e37786469497) (w 0x3c44974aa989ee 0x2d6e2d08a2095af 0x2d9651f85e7128d 0x6fa5c5c4910825)) (q (w 0x218426d4bab8166 0x1ce45e2c5a110c3 0x2ac0634bc78e22 0x2f3e34787709793) (w 0x1b225eac5a109b5 0x2f6e3b88a919522 0x19625f5c8c711cd 0x68a5f6c7270c62))))) (q (q (q (q (w 0x1aa412e4bef8126 0x2fce594841497e3 0x2fd626485f10a19 0x2fde5008a4909b5) (w 0xd561aa836504b9 0xc645fcc7a91325 0x2ff623986b497f7 0x2ffe34c869b1531)) (q (w 0x2e62600c8c71169 0x13ea5fdc23b17f6 0x300e1eb86470dde 0x13da602c04102d5) (w 0xf5c28e8a211492 0xc02524c4b90e46 0x301e089816d003a 0x244a604c1f31466))) (q (q (w 0x1ba43234c0b8aca 0x303e2d08758981b 0x2f6a5f5cbeb1139 0x1ea44c24bdb8e72) (w 0x227e45c889e9823 0x197245cc07915d1 0x59a609c68d07a2 0xc1260ac16b0036)) (q (w 0x40c4fc4c17821e 0x3066102816b02ce 0x2312422cc011089 0x2b3e3998759159e) (w 0x230260dc70b0e72 0x1ccc2798c1d9422 0x306a60fc52907ae 0x308638c851f0b42)))) (q (q (q (w 0x139c27680dd166d 0x291652287329847 0x30763998c1d09e9 0xcba612c51f0972) (w 0x29144ff4c2782e6 0x741824c298e32 0x2fec4894c2b8036 0x2ae655c84da97f7)) (q (w 0x1c2c28f8c2d8e66 0x168425c87190cda 0x265c4c5892f185f 0x264c4c48991132a) (w 0x15642a680e3021e 0x12c020816b02c6 0x1e8c3d58797046e 0x30c6103823b15c6))) (q (q (w 0x5aa619c361125d 0x1c6460d80410a32 0x26444cb866d144e 0x265461983310b42) (w 0x1e5c4c983631526 0x289a549c2070f56 0x2a4e6188a930096 0x30ce33886671361)) (q (w 0x30d6385870d1389 0x156460d85a11311 0x261a61bc7190a32 0x306c564853500f2) (w 0x1c6461085a11316 0xbac5d684e89873 0x21943ac4c3b8e0e 0x308c11f85831006))))))) (q (q (q (q (q (q (w 0x262461d8301041a 0x5b402580531872 0x19b439c8c3702ce 0x1eac3cb8991132e) (w 0x81c4ca892f0e16 0xd841b18331044e 0x2196339863c9007 0x30c454988031325)) (q (w 0x264461789969007 0x1e8c3d58797132a 0x270434789be9527 0x30c62f38c28985f) (w 0x27364e683d71365 0x15642a688db1311 0x30f610f830491b7 0x28fc42f8bd501c6))) (q (q (w 0x179c461894711ae 0x30dc61483310e66 0xddc28c8797132e 0x15644c4870d0e3a) (w 0x30fe3d1899490bf 0x2d9242fc92f10be 0x265c0d18c2904ee 0x1e8c4ca87970c46)) (q (w 0x217c1b0810f060a 0x26244c3870d0ce2 0x158c2ac8519040e 0x10c32c485f86ee) (w 0x310642f899296cb 0x38c0878a93125d 0xc141748aa69527 0x2a9e40c8a9305fe)))) (q (q (q (w 0xf4444788490825 0x1c14399865d1196 0x14641d682ff0df6 0x1c342b189870e3a) (w 0x124454985591312 0xb2447c899100c2 0x262455382c70536 0x158c4c386710ab2)) (q (w 0x24bc61b89969887 0xd8c1b08797132a 0x310c61bc3b10662 0x31044c989870ce2) (w 0x200c46d8563040e 0x30de1038c369007 0x212444788cb0e65 0x264403084910826))) (q (q (w 0x2a9c16382c911f2 0x263c38683d7186e 0x30cc42f8989130e 0x158c2ac85190e3a) (w 0x262c46d88031326 0x2b0c5ea48038a9a 0x1c7461248498a3e 0x236e08b84e8911f)) (q (w 0x24ba447c70d111d 0x5b433683311872 0x26444cb82ff141a 0x262c3d587971526) (w 0x26541038c071592 0x2f6a553c6fb0f46 0x143c4c785c90d1e 0x265c4c584910e5e))))) (q (q (q (q (w 0x1eac3cb8a931322 0x10c60c88f90e2e 0x28244c38671144e 0x2a9c0b3810302d6) (w 0x1b2a553cc3f040e 0x197251cc7551472 0x30ac5b84c258c62 0x2f22620c2ff16e3)) (q (w 0x30444c94c43875a 0x2a4c564898a988b 0x5ac0b68113152a 0x200a623c20705e2) (w 0x3102401c39b1822 0x261a624c03f02ae 0x13a460d83c10a52 0x308c4c580dd0b06))) (q (q (w 0x301c1808ac90016 0x24bc61c89891876 0xfc624833106c2 0x309206ec71902ae) (w 0x1a34347898f154e 0x143c24885c917b6 0x104021898b130e 0x289c54988f91412)) (q (w 0x59c60c8103152a 0x1c644018c4701ba 0x2fe44c889970cda 0x81c17887ab0f2e) (w 0x200e38282fc82af 0x1052549c72b0cb1 0x1c141804aa78922 0x308e26188da980f)))) (q (q (q (w 0xa612cc070c75 0x17d428747c58f8a 0x18c439786589873 0x265c61889469893) (w 0xddc385838b147e 0x55e0ab8c3e9863 0x27e651389f902d9 0x27e2625c3d70c99)) (q (w 0x23e24fcc13f0272 0x265c06e82bb1832 0x1e5c62389951322 0x37610387a30f56) (w 0x26244c584b910bd 0x3742ac854d186e 0x55c155823d17f2 0x55e39087d081bb))) (q (q (w 0xdd211ec37d145d 0x29ec3bc485f84b6 0x104a517c68f074a 0x124434786c9108a) (w 0x1c3425c8848908b 0x29ee1f784229093 0x288a462cc011189 0xc544c24c018bea)) (q (w 0x51a623c993186f 0x1b12003c007000a 0x1c744244c4d8d1e 0x313e34687829093) (w 0xd1c2d087110479 0x314618a8992847b 0x261a629c0dd1309 0x1a3c331807f1806)))))) (q (q (q (q (q (w 0x7344c7816d11f2 0xcc41d28ad5038a 0x179c39082b905fe 0x8f44974c0386fa) (w 0x300c0878a9518ab 0x231c416886d113a 0x55c47088e711c6 0x26441788c09128e)) (q (w 0x1e6c4ca87390f4a 0x311c3c78c53132e 0x1cd2436c12901ba 0x21b406e8c470df6) (w 0x168450583a490db 0x7140fe892f068e 0x21943ab48e18e22 0xe9441788d711aa))) (q (q (w 0x7c47c8331039a 0x5b44fc8c41003a 0x21a4382871111c2 0x27e6564813f144e) (w 0x30ec523862502d9 0x21a438389f91312 0x2b24513894706fa 0x21b44c5813f027a)) (q (w 0x265c3cd89950e72 0x1e944c882b90f1e 0x189662980dd188e 0xe94419c8351065) (w 0x55c1a3886d91da 0x7f44a3892f06fa 0x23b639c81c503e6 0xd1c4c3851d178d)))) (q (q (q (w 0x2a544978a090972 0x5ac071810f0206 0x23b617888ed02ce 0xdf426188e11311) (w 0x7cc31089470a22 0xdf41d246218e72 0x17dc46b8947105e 0x75c3ac850f11aa)) (q (w 0x1c442d08043068e 0x43c54a8a27125e 0x1ca4310816702d6 0x306447c88ed1316) (w 0x264439c82b90c4a 0x1e946298997132a 0xbc4623878f0f36 0x1cdc3b441d781ba))) (q (q (w 0x2bf427a46218ce6 0x1c8439c85e70fa2 0xb7e13682de8c4b 0x3740eb8565188d) (w 0xd84610890a81bb 0xc6448941d78662 0x148425c8bc68e6f 0x14ac4da48d581e2)) (q (w 0x37606e8bfa91c3 0x23b600480050245 0x1a3c3268beb0ef1 0x28024fcc72107ae) (w 0x231c44e4a0b8a3a 0x231e1898912913b 0x97257ec5b509cd 0x30a25fdc36706ae))))) (q (q (q (q (w 0x3ec5ea4c038e16 0x18c43294c098e2a 0x2fde25c8bf69833 0x5b4614c01f09d1) (w 0x13c261dc6f9022a 0x179c5f24c4187ae 0x20d43f84be591ce 0x25cc18789928fe3)) (q (w 0x315e06e897298a7 0x37462983071821 0xc3448940dd98ae 0x2a8e38e8aa2861b) (w 0x24ba3e8c7390fa1 0x2cf262bc995068e 0x19b44d94c598cea 0xbac0a34c5b8ce2))) (q (q (w 0x317e2f389fe98bb 0x13e250ec47b1439 0x11c49544f9804a 0x2f660238bd89257) (w 0xbba28ac5490a29 0x1ca457c42ef8656 0x2be62a38c228657 0x29e2506c10f1419)) (q (w 0x1c45604a798a92 0x2d5e28d8b569847 0x287a4f9c72313e5 0x1c643ba4c618e3e) (w 0x2f563888bd498c7 0x306a3e8c7210fa1 0x1c8462f4c1b8e32 0x2c9628d8b2498bf)))) (q (q (q (w 0x2aaa1cec51b0739 0x178c22f4aab8a36 0x2f7628d8bdc88bf 0x2d325ebc59b17ad) (w 0x1c8c60f4b4d8e22 0x28be38f8a2e983f 0x21124fcc66113f1 0x1f0c00148458cc2)) (q (w 0x1eee3dd80028f87 0x952001c7c10005 0x203c1494255900e 0xb9e40982e68527) (w 0x109a3e0c84b084d 0x21442134807909a 0x204e4298426901f 0x119a213c855084d))) (q (q (w 0x21d42bb446790ae 0x213643b85769097 0x18ba2bbc8790aed 0x225c31748519126) (w 0x18be44a862e90a7 0x119a3f7c8e30fdd 0x238c425446791c6 0x213646b884c9097)) (q (w 0x1f623f6c8350fd9 0x233c12a47d9906a 0x1f0646787c084ab 0x201a3ddc8d10f75) (w 0x22fc3fa480791a2 0x1ff645f87fc8feb 0x20f241ac8bf1071 0x22fc4284839917e))))))))) (q (q (q (q (q (q (q (q (w 0xe4558002907b 0x1f9a407c8ab101d 0x220c3e147e79106 0x204e44188128f87) (w 0x1fe23ebc82b0fad 0x20ac3f447f99056 0x200641588008fd3 0x20823eec82b0fb9)) (q (w 0x20ac3ea48219056 0x1fce41587f28fab 0x117a207c51b081d 0x74459c445f8e42) (w 0x21463328c1e9057 0x109242ac4a7177d 0xdd242bc4a7078a 0xc0431c82e90d06))) (q (q (w 0x21d610c8c07060a 0x21de10c82eb0601 0x41443cc1150015 0x224e25384229107) (w 0x1ef244ac30b12e5 0x13d427984c107b2 0x22ae1be8996912f 0x22fe38e851f1401)) (q (w 0x13aa467c5331385 0x14ec5a848d18766 0xa5c15180be91af 0x12f425d8b08852f) (w 0x2ce6246841491c7 0x2d462ca80f109bd 0x145a3e5c7cb0829 0xb1c12e4c1f8b92)))) (q (q (q (w 0xddc1d84c6585a6 0x2af62e68abc98cf 0x31a6242848b084d 0x309a635c0290245) (w 0x13245954c6d85d2 0x3823a2c7450bf6 0xbac595c4cb0282 0x23e2637c10702e2)) (q (w 0x7fc4974c7198ca 0x229433e4c7391f2 0x295c30b467d9026 0x16142e6861698eb) (w 0xe14129838698ef 0x265c1c8894684a7 0x28a450384da870b 0x185c443888514ba))) (q (q (w 0x31e622580a0870f 0x283a63dc3e90839 0x16e45394c7d87ca 0x1b0c310877094e7) (w 0x31fe33986c28c43 0x32060538093017d 0x1dd2641c48b0c39 0x207c1a84c8586fe)) (q (w 0x1d5418e881f84aa 0x1804287431d8eba 0x322639e8758990f 0x1cb43c14c8b8676) (w 0xa1c1448772991b 0x21663e08858850f 0xa8458a4c8f892a 0x324e130875c9923))))) (q (q (q (q (w 0x192a64ac3351911 0xd844a04c978076 0xe464b4c9986c6 0x326e3d08990992f) (w 0x327e4ca8c9d930a 0x21f407380e50b51 0x396404880f0f7a 0x32861bc874118c5)) (q (w 0x328e3c3878b1345 0x328c4d487a113cd 0x269c3ca89ec9947 0x194a651cca313ca) (w 0x329e34f8ca587d6 0x251a654c4c309d5 0x11643b84cab8c06 0x265a656c5d70c36))) (q (q (w 0x98c6494cab9956 0x32a61d98ca89927 0x32be4c882dd11f1 0x32c627484470b89) (w 0x32ce21984371409 0x10521a2c3451039 0x32d630d8b039606 0x187265bc10b15a5)) (q (w 0x12ec26b4b05960a 0x1de437087769973 0x1de6456869c8eef 0x22b624d84a1085d) (w 0x2d5263acc7513fd 0x32f62ed8cbb8e72 0x32fe2eb85cd1025 0x33062eb85cd1011)))) (q (q (q (w 0x330e261854509cd 0x972662c5930c2d 0xc02164c2d50592 0x164c4ca4cc78e02) (w 0x332e1fb85129993 0xc12581cb030c29 0xf942174ccd86c2 0x33462618a36999f)) (q (w 0x196432982a1046d 0x1ac2558422846f 0x108c00f841a80d7 0x335608584e899a7) (w 0x185c66bca5f09b5 0x336e01f841c99b3 0x1dc266ec4cb0015 0x1dc266fc61714ae))) (q (q (w 0x2ac0624ce18e72 0x339623686b499c7 0x1204206845b0c35 0x29c048800a99cf) (w 0x186a674c0c70192 0x89c1264ceb8bb2 0x33be2fc850c99db 0x2b3a653c72d194d)) (q (w 0x1cca567c6e50dd6 0x22243708cf1956e 0x1952679c61716aa 0x1dac192c653064a) (w 0x36c0c14cf58e4a 0x33e6246861499ef 0x170e2e3842b0b85 0x185c2e3ca671195)))))) (q (q (q (q (q (w 0x77c247861a99f7 0x31c00c80a099fb 0x43c5564cff818a 0x14c43db4aad8df6) (w 0x1a3c39c8a3a8f6f 0x6ec15180b49477 0x66405040b5837a 0x31c1388021089e)) (q (w 0x12e461640218182 0x1bc00541998a3e 0x59c0b5810304e3 0x1e4089816c985b) (w 0x1cca616cc2d1a03 0x16d42764d038cca 0x1ccc46e8adc9a0b 0x1cca683c8c3155e))) (q (q (w 0x29746834add95ba 0x342629a87329a0f 0x2a62422c3d71089 0x19cc31f4d0b8cee) (w 0x2d960208b649a1b 0x13d2687c5b3085d 0x33ca688c61714aa 0x33ce387859b069a)) (q (w 0x344e39985c70c35 0x2f5e2ed873917ad 0x27fc39c8b1d11c9 0x1cca68ac59b069a) (w 0x19ac3994d178b8e 0x19ac2468d129a33 0x346e039816c9a27 0x2192047c7d5011d)))) (q (q (q (w 0x11c41fe47d58766 0x132c2898d1d8a22 0x4ec0b54d1f8e52 0x348e03381ef1a43) (w 0x349634883d50c8d 0x176c693c68f0eed 0x2dcc30e4d2986fa 0x1cec54c4d2b8d92)) (q (w 0x34b633b86750eb2 0x30b66168d011591 0x1eda697c29b05c1 0x1b843994d319a2e) (w 0x222450a8ab70eaa 0x19944b44d33910e 0xfc0b6496392c6 0xebc1824d3582ce))) (q (q (w 0x34de00f802b02da 0x18ea50bca170eb9 0x1d0454c4d398dee 0x1ddc3ba845d0d2e) (w 0x34ee5088a2909e2 0x34f6341821f0c71 0x1c1c3b4863509d5 0x2aaa69fc2ff0e02)) (q (w 0x21c32a4d4183b6 0x175430d4d438ca6 0x18c431c4d4583a2 0x352650884f49a8f) (w 0x18da6a5c1d11695 0xecc3398d4d8c62 0x354639089fe9a9f 0x144a662c5331989))))) (q (q (q (q (w 0x1c8c5004d538986 0x22143758d489aab 0x20ae390861b1056 0x350a1b8c3710c2d) (w 0x1dc26a4c7270c62 0x4bc3e24d578d2a 0x109c44b8d598256 0x117c2334d5b9012)) (q (w 0x28a4508869507a6 0x119e52d864688bf 0x139252dc71f179d 0x153c39a4bcf8986) (w 0x357e08c88689abb 0xec2599c35f1665 0x2f026b0c1f518ca 0x17c4224d638aaa))) (q (q (w 0x35962a08a70908b 0x2aa26b3c05f154d 0x1b22554ca111132 0x104a315c62b08fe) (w 0x17c5c54d699082 0x1c26318870880bf 0x2e2e272802909cd 0x18726b5c07715d1)) (q (w 0xbac59b4d6d83aa 0x13ac6b7c30505fe 0x35ce08e83611ae3 0x35d6078859509b1) (w 0x174c2ca81db0c2d 0x73c5af4d778a36 0x291e2ac8a469af3 0x1cac35383e70ca5)))) (q (q (q (w 0x35f610c83049af7 0x8926bfc72f0a25 0x7c40b34d8184f2 0x361604181689b07) (w 0x18fa535c72f14d5 0x640b24d878782 0x144a6c4c10d0346 0x1442238c51108e2)) (q (w 0x1da26c5c7290a8a 0x1f40b146338c66 0x14cc6ba4d8d83de 0x13a26c7ca5d1aeb) (w 0x139a6c8c4e7088e 0xfc45074cb19962 0x364e0e88616941f 0x3656286804d0a21))) (q (q (w 0x365e0a183f30a1d 0x1ca426185451b29 0x366e0a185169b33 0x144a6cec67f0c71) (w 0x150c5394d9f8096 0x77c5af4da18986 0x36961f985169b47 0x151c6d3c1111505)) (q (w 0x28fc1d84da98986 0x36b624d84249b57 0x2a4a6d7c47f0c29 0x2a4e1f786310466) (w 0x36c624f83bf0839 0x67a6d9c3611af9 0x3826dac20106c2 0x4e408182eb0996))))))) (q (q (q (q (q (q (w 0x145453a842e9b6f 0x36e626384e694eb 0x29d242bc07910ad 0x1bc09f83ed1b62) (w 0x36c613f868a94eb 0x18ea6ddc4c715a5 0xfac32d4dbd8c62 0x12443644dbf8e5e)) (q (w 0x9f43454dc1857a 0x37162648d949b87 0x1cd26e3c7270e11 0x132c5354dc98e4a) (w 0x1d94014830494d7 0x18ec31c8b31079e 0x1dda6e5c2190656 0x2540644dcd94b2))) (q (q (w 0x43c0cf4095894a 0x8cc12544a583f6 0x2b0e56184d69b9f 0x151c5384dd18b26) (w 0xf045e74a71822e 0x374e2648510979f 0x21da6eac7030c6d 0x360431b4dd78206)) (q (w 0x36ea6c0c7030c76 0x1bc0b54dd9820a 0x34263868d089bb7 0xc026eec0830849) (w 0x160c3b44ddf822e 0x378e041816a9bc3 0x138c31d4de58ac6 0x31b61c98c6c9bcf)))) (q (q (q (w 0x143c28883f719b9 0xa6c35a4cdd8e5e 0x86417482fc9bd3 0x2a1e1608a869bd7) (w 0x194a6f6c7271771 0x1ce450d4def8e56 0x8926f8c7110b26 0xdbc498402b8056)) (q (w 0x192c146822a9be7 0x1ce466f4df58c8e 0x34926fcc5931bef 0xc244894d258cc2) (w 0x3b407e87c49bf7 0x37fe2c987c89bfb 0x10ba700c3270301 0x2772701c499093e))) (q (q (w 0x972702c6650cd6 0x149430b4e078642 0x8c00c82469c13 0x1cb42648cee8033) (w 0x380670081ba99df 0x2b4639c834d15a1 0x5b2705c34b0eb1 0x186a706c0830aba)) (q (w 0x1aca707c48f039e 0xf82708c2a708f6 0xd1c5aa4e1388aa 0x12345824e158b36) (w 0x38662ed86169c2f 0x334270dc55f11b5 0x172460e4cd18a86 0x22a260ec71d0f06))))) (q (q (q (q (w 0x29bc27a48a99072 0x3876383830094df 0x2e6a70fc21915fa 0x71430e4e21843e) (w 0x130c2a18ad29c47 0x389e08b8d7c9c4b 0x1032652c6311949 0x44c1824e298876)) (q (w 0x38b60718b669c57 0x38be5d786fb1bbd 0x1ce4718c5d30ee1 0x2d4e2c98b529c67) (w 0x32da71ac48f0c39 0x11245894cb7898e 0x36aa71bc6390c76 0xd4c6f54e3983e2))) (q (q (w 0x195423983fa9c77 0x38fe03681629c7b 0x33d2720c68d0d85 0x158c5f34e438d3e) (w 0x58c041856897cf 0x16446414e4582ce 0x391e04181649907 0x3532724c4350b51)) (q (w 0x1dc0b64e4b8766 0x29ae09c8a6a9c9b 0x36c25bcc68d16f1 0x130c6c54db188a2) (w 0x2f3e2a18bce9b17 0x29aa6ecc55d1bb1 0x155442a4a6b8aa2 0x21563938d428aab)))) (q (q (q (w 0x129242bc56310ad 0x2468f44a586c2 0x33f629d8cfc9a3f 0x2b4253ac55114e9) (w 0x1c443e44ad18e26 0x66638e81988f93 0x34ca683c70b1a0d 0x1b7c5674d338e16)) (q (w 0x34de0148d36959f 0x2d42554c7231551 0x1c446594b5183aa 0x344e29c8d129967) (w 0x117a674c1e919d1 0x1c84537445f8bc6 0x20ae2e9882a94df 0x12ce25a84290965))) (q (q (w 0x12d632b86f70cb5 0x66232bc7211c65 0x14cc5a841998e1a 0x2d462ce8cb28cb7) (w 0x117a659c7131a29 0x1c4005445f8906 0x16142c884269a2b 0x258e61989629a87)) (q (w 0x13da719c10b10ed 0xf5c29584c10256 0xa545c84e4f8e46 0x8646f5824b049e) (w 0x39461eb86469723 0x13c420684b711a1 0x232c5ae88c11422 0x14d455c8d0891a3)))))) (q (q (q (q (q (w 0x1b8e37786dd0dc6 0x171e39985c70c39 0x17b640388810bd9 0x220639183d709ed) (w 0xdb4213858b09ad 0x2dd426b4ab98f8a 0x394e50a8a5d0b3a 0x135c3ac80150689)) (q (w 0xd1650a8a5d09b6 0x1f6e3dc87db01fd 0x59a68dc1131a35 0x5b272ac1390206) (w 0x171a72bc559040e 0xa841234e59891e 0x39766038b6c9cb7 0x344a72fc117042e))) (q (q (w 0x17544e84e618392 0x174c4ad4e638bb6 0x265a4a7ce63129e 0xfe40284e638e32) (w 0x12d21fcc2a70d4a 0x1c744c546a58d52 0x399e35487829ccb 0x91a732ce651325)) (q (w 0x375c0054e698432 0x39aa736c06d1cd7 0x397c7368e69045e 0x389c1a98a871032) (w 0x23cc0ec89289c4f 0x7240e788f09cbf 0x2fc432e4e5f9cbe 0x123c4d94bf18e56)))) (q (q (q (w 0x29545004e698926 0x29562c9851b0c2a 0xa36142828d0d91 0x355e37586e51aad) (w 0x1b0c36482630cf9 0x296652c8a5a9cd7 0x381a5d5c3951755 0x6740cf82a304f6)) (q (w 0x143a151c1bd1516 0x143a545c04b009e 0x1dda703c03f0086 0xfac5fa4a919522) (w 0x17743b84bf58e5e 0x20fc1f04e6f8e7e 0x3746f1895e907f 0x178c54c4e718ac6))) (q (q (w 0x10d430b4e738bba 0x1b9c5d24e758c36 0x2e9639487348dcf 0x1e644e74e779326) (w 0x273a73cc9911cee 0x246a73dc9230a8e 0x39ee73d85450abe 0x39e673d8e791329)) (q (w 0x265473ec7991321 0x102c676864a9cff 0x241c26e807d0806 0x39e473f89c31246) (w 0xad424a869d13e6 0x201c54c885b114e 0x186c73a86c108b2 0xa2415586e90db6))))) (q (q (q (q (w 0x20346a18618914f 0xa2415b86c10d2a 0x1cd4393898e99db 0x39fc740cd291cf3) (w 0xe9445385191326 0x22645578a67105e 0x205440d88171422 0x27fc3bb8a0703a2)) (q (w 0x176c3ba8741157a 0x1a3c73f481586fa 0x27fc3bb85191cf2 0x23e240bc37d0bb6) (w 0x257c15e8dfb00fa 0x154c48c481b860e 0x206c73f48a79376 0xc1c4af89ff049e))) (q (q (w 0x8341be85db0556 0xc1c4af881505ee 0x1b6c373830b0612 0x206e1be85db0eea) (w 0x1464521848d14d1 0x244a4ddca2f1cf2 0x26ec73f4e838abe 0x176c184830b13fe)) (q (w 0x26ee40d837d03a2 0xee2742c9ff1cfd 0x12344048017106a 0x14645348e7509ba) (w 0x3a1451786951cf2 0x1b6c55e8777140e 0x299c4178a5d0eea 0x206c4dd83a51062)))) (q (q (q (w 0xc1c4af881505ee 0x1b9c0e8830b0612 0xdf42ed87750db6 0x21f200bc30b1326) (w 0xdc3e24815901e 0x62407481ad035e 0xdc0d740e981ee 0x37f401bc16f035a)) (q (w 0x21ec0748e4901da 0x116421387c10fd2 0x1fbc30b861b1cea 0x3a64188a67105a) (w 0x6b207bc30b1325 0x3da067c0cd019e 0x1e644ca4189902e 0x323c15a8a98835b))) (q (q (w 0x3a123f7c61b1cea 0x1f0a40bc37d0bb6 0x202c3f887e7006e 0x205c67682b71122) (w 0x74407d80ed01fa 0xa243ba8741157a 0xde2ed837d0eee 0x229a3f3c13309e9)) (q (w 0x32d240bc7311cf6 0x1f9c3de800f002a 0x33c7408a43102e 0x224444287f11422) (w 0x1afc15b861b0e9e 0x1d0450381d10d82 0x1ddc14487310eea 0xdc73f85db06fa)))))))) (q (q (q (q (q (q (q (w 0x74418480e9074a 0x1d0455e89ff0eee 0x5c1be85db0eea 0x39e200bc18901ee) (w 0x1c84489898b0aa6 0x264c00b83090e3e 0x24ba00bc0170e32 0x1c5c65984e70222)) (q (w 0x157c5d78e7f0df2 0x26242c981ac806f 0x176c2468991006e 0x2d5c4c540378b06) (w 0xf045dc89890e52 0x20c212842307a2 0x11fc01b89870ace 0xde2ed86170c36))) (q (q (w 0x2624394851b1315 0x146421283c11772 0x1ca45dc40cf8106 0x2f02074c51b1316) (w 0x3a44c48af70df2 0x33c23f86190b06 0xcac4c540cf8a32 0x261c570852301d3)) (q (w 0x176c6fd8037019e 0x23ac53388e715f6 0x7441be8017169e 0x8aa00bc30b1326) (w 0x2a4201bc74f0ffa 0x123436440cf891a 0x172c2c28cd881ef 0x1afe036816a8313)))) (q (q (q (w 0x1b06392872713c1 0x1f9e24083d30819 0x2cf240bcb7105f9 0x1c14432481b891a) (w 0x20be29484f0905b 0x20c638c871b13c1 0x3be07a80ef1269 0x229e13f827d0345)) (q (w 0x5924ddcb7f0969 0x18fa517c13f1c0e 0x1a6c32642218442 0x37f441e83d90452) (w 0x8a654c84271012 0x1c642f183d3105d 0xf646fe8852905f 0x1eec3ef485387ae))) (q (q (w 0x29a61fb86588fbf 0x2022548c0cd0fb5 0x27a55ec5d10b96 0xed4584427f84fe) (w 0x2f062c98d9296e3 0x454647c55d09d9 0x47c2754cb38786 0x392602183fa99db)) (q (w 0x194a740c70711b5 0xf82742c655009e 0x2022743c8091072 0xfdc6cd4e89907a) (w 0x5ac06a816c9b37 0x287e39c8a1e9d17 0x1362746c5950b8d 0x3572747c63f0766))))) (q (q (q (q (w 0x45472b4d5d8e52 0x3a4e1eb840c9d23 0x18da41fc7c5107d 0x58a015c6390056) (w 0x3744af4e95821a 0x30160258c049d2f 0x3a6609c810502d1 0x3a6e2a5856107f5)) (q (w 0xbf274ec13d02c5 0x162c3aa4e9f85d6 0x4f42874ea18e76 0x3a9637d82fc9d47) (w 0xff26cfc04f1b3d 0x1a4c54c4ea7809e 0x164c28d86169d53 0x3ab639c87569d57))) (q (q (w 0x2394575ca5d15d5 0x45c17f4eaf8cae 0x1ba444c8e509d63 0x198430d8a59110a) (w 0x174c347871f091a 0x37d43e187fe9d67 0x27cc3778e509d6b 0x195c4738afb113a)) (q (w 0x296275bc71f0ba6 0x185275cc5db0396 0x12342918ebb8ba6 0x3ace2918eb29d7b) (w 0x296a75fc11102cd 0x1b2a57fc71f15fe 0x22747284ec18912 0x296c57f88e70dde)))) (q (q (q (w 0x22761eb868f0e3e 0xff2761c06702d5 0x1a643b84ec58092 0x162c65c4ec78bae) (w 0x125e42c84969973 0x216622a8d5709e1 0x10526abc6950d91 0x1cbc6524ec980c6)) (q (w 0x223c0a58198994b 0x1cf419c87569d97 0x3b3e39c8a5a9d9b 0x3b4636482630d85) (w 0x187241bc59b106d 0x10d43654ed38b22 0x1d5421a86c29dab 0x22dc4618a150cea))) (q (q (w 0x12e47294ed79192 0x312e3478c4a9ca7 0x8aa5dec11b1779 0x43c7224ed99002) (w 0x3b7637486489db7 0x3a5276fc68f14b6 0x160c0cf4e9580ee 0x3b8e1988d7c9dc3)) (q (w 0x3612772c11502d1 0x11fc20e4d858aa2 0x9ac3654ee78766 0x3afe0fd8ebe9dd3) (w 0xec2775c0430a2d 0x3f43de4eed83e2 0x3bc62c688069ddf 0x3bce23084570d91)))))) (q (q (q (q (q (w 0x1b2a77ac03b1521 0x33825a8cb510cea 0x3bde2f184f108ba 0x169e407887d0b4d) (w 0x382422a85851011 0x1c7445e84f11cea 0x37ca407c51f0972 0xc7c173487d86c6)) (q (w 0x37ce3478e6a85cf 0x8060f5820112a1 0x265a720ce410f05 0x3bee4ca8ef98f16) (w 0x1b2c1568c930639 0x3bfe0b981b89dfb 0xe0a780c31912bd 0x3384601831b051e))) (q (q (w 0x394c2134f039836 0x3c162ee85e30e72 0x3c1e1db83d31611 0x2cf43f280010269) (w 0x62c284391a86 0x37c2b4822304e1 0x28340b3830502c6 0x24bc08784a503f6)) (q (w 0x223c094891309de 0x160c78084d10e62 0x26142c985951932 0x314c06e89ef131a) (w 0x1f960cc80df8e62 0x3e42c6859f1611 0x2c263c4898c8b3f 0x3c260f9820511e5)))) (q (q (q (w 0xee2785c0dd1319 0x3c363e2883b1e0e 0x3212787c3b5084d 0x1cfc2134c858e82) (w 0x3c463bb877508ba 0x1ddc39f845d0b4d 0x1cfc3794c6398c6 0x12e41da8f0710a6)) (q (w 0x129c20d485381da 0x7243ef44a78ac6 0x3c4e06687b701f2 0x1dc4173845d1025) (w 0x1dd2173c6ed0dce 0x37ba3a0c7410636 0x3a2278ac69f0c62 0x1bca744c3d307ae))) (q (q (w 0xda44c24f178c5e 0x162c4044f19925e 0x19fc31f4f1b8b3a 0x268c25389989e3b) (w 0x135a253c99f122a 0x5477a4f0f9e1e 0x297450884d709e2 0x1ccc44788c31182)) (q (w 0x147c25c871d0e1a 0x13c401d8f129deb 0x23044658a1114ce 0x1c743868733111e) (w 0x3c4e77a851f0972 0x3c0418787e501be 0x7443ef40df9e16 0xed41ec8f068fcb))))) (q (q (q (q (w 0x13dc0998dfc9e0f 0x12e41da8f07084e 0x10ec3654f1f81da 0x169c21e8ed49e43) (w 0x109a2d3cef30ae6 0x13da76acc691e42 0x1f8c22d85e5026a 0x12e46fe8003084e)) (q (w 0x3c5a3f1c0ed01fa 0x26423b6c76d0d1e 0x167a779c98d0f3e 0x3be4623459f81d6) (w 0x1cc478585d3132a 0x3c20a4f1781be 0x76430e4f21886a 0x3c963ca89909e47))) (q (q (w 0x174c793c997188e 0x18743ae818b1dfa 0xc3c39884330876 0x285426a823b01be) (w 0x22dc4658a671186 0x147c38687331192 0x29405d4f298e3a 0xd441288c9304d2)) (q (w 0x2ee1338210814b 0x84615d8c930cf5 0x8b4128828d0cf5 0x1d7405d8211047e) (w 0x1cf430e81e5014a 0x13dc3798403080e 0x1f1406680eb01a2 0x20142ea830f0972)))) (q (q (q (w 0x230450888cd0fb2 0x232445b88cb14ce 0x1fe43eb8015167a 0x109c3f988211002) (w 0x204c4528abd107a 0x1ccc4618a151e52 0x135438e851f1e2e 0x37c2e885cb0e1a)) (q (w 0x59a052c23b1e02 0x311c48988f90406 0x13dc2098129091e 0x15a405283d900b2) (w 0x2d747948b3d0802 0x1ccc46088cb1422 0x13bc26880151e2e 0x1c7438687310972))) (q (q (w 0x182c0718f010a3e 0x8ec06f85cb0ba2 0x2ee3868dd0814b 0x1c7425c80a51e2e) (w 0x1f7a052c23b0a3e 0x206418240d1819a 0x2960528f0a8423 0x19ea116c1370015)) (q (w 0x1ba43aa8759069e 0x1644518c971706 0x1f043e2888107ae 0x1d7202cc427167a) (w 0x10cc21d861d0316 0x172c2e880eb00b2 0x542c9823b01be 0x230c50a84b90176))))))) (q (q (q (q (q (q (w 0x2d7446088991422 0x1c3439988cb14ce 0x3fa02cc71d0a3e 0x2cf43ee8881019a) (w 0x265a07fc015084e 0x3bf4793423f9e4a 0x16407f84330876 0x232450a8a11116e)) (q (w 0x2ec39988c31182 0x1cc425c8f170b26 0x3c0428f871d0e1a 0x174c2e880a5061e) (w 0x3c2c11d80df0b96 0x24740fb890c80b3 0x81c49c40a5949e 0x164c0cc40bb83f6))) (q (q (w 0x3a5c02c898d01bf 0xaac1d840598476 0x8ec02c8f1681ff 0x137202cc23b13de) (w 0x1644af42518b3e 0x1e5c3ca89d484cf 0x244c5c0819884d3 0x171c641881a86a3)) (q (w 0x1c3439988cb14ce 0xa240c5831c880f 0x2d443ae86c31926 0xc7600a8b3d18b2) (w 0xcc4180882d0eb9 0x30923ebcd7d0432 0x3c464c47dd8432 0x24a2400c9251afa)))) (q (q (q (w 0x7de100893903ee 0x285426b83b30fad 0x80639988c314ba 0x147c38e870d0972) (w 0x38c40080e304ce 0xd461a8819904ce 0x3c1c0f280550825 0x3b5459e87f31bfa)) (q (w 0x3b407d801516a2 0x200603b800a80ab 0x391412389550276 0x9a41d782a10baa) (w 0x1c041c587830f2e 0xc041af88190df6 0x38ec10c8d7d150e 0x9a62e484ef1bae))) (q (q (w 0x1bec38086731c81 0x301c180863d074e 0x101c30882191afa 0x22dc26b83b3002a) (w 0x1ccc46188c914ba 0x1c3425c85d10b96 0x38c2e4851f0e3a 0x201410089d8900b)) (q (w 0x147c38e870d0972 0x9a2100c0e30f2e 0x1cc426882010f2a 0x287460e420181c6) (w 0xcbc094813b0df6 0x2d640b981bd037e 0xb0416b82cd150e 0x9a61c881fb0762))))) (q (q (q (q (w 0x201655880fb0175 0x5b469a81371001 0xc74200856902ce 0x38c2688981128a) (w 0xaac02a431d838a 0xe4413483b11282 0x285452e81490972 0x22dc4658b5d1186)) (q (w 0x147c38687331192 0x206e07d81c50e3a 0x15415583850761 0x28540a4881b12b2) (w 0x232445b88cb16ba 0x135c00a8407038a 0x12e439988c314ba 0x206e38e851f0e1a))) (q (q (w 0x2a643f982b103c9 0x324c39e843b084e 0x285402a87590eba 0x232445b88cb16ba) (w 0x297426b8015080e 0x1c3425c87331186 0x265407d871d0a3e 0xc740a4881b0662)) (q (w 0x135c00a84070c22 0x232452e8a15116e 0x17442e587331186 0x12e4277860b0baa) (w 0x147c38e870d0e62 0xd4413382010b92 0x9a449c40559e4a 0x15a20f2c79712a2)))) (q (q (q (w 0x59c0b180830f2e 0x17b422d84f70252 0x1d643ae85750876 0x297450a8a1109ae) (w 0x134439988c31182 0xcc438e873109de 0x1c3428f85c903ca 0x1e5c4ec41e58972)) (q (w 0xbd43ae41e583ca 0x284426b8f1f18b2 0x230c4608a5d142a 0x1c7438684b90e66) (w 0x177c2f280fd0a3e 0x25cc07d81e5132a 0x8047928055100a 0x265c1a8826701c6))) (q (q (w 0xec202ac9850332 0x80651f81e5950e 0x152134c1f114f9 0x85412740558f16) (w 0x1544cb42b19c72 0xc761ca825c80ab 0x70202ac0551309 0xd4609d80b11c02)) (q (w 0x101e4b980f51225 0xecc07187dd12bd 0x177e64b8df48aeb 0x1d722f2c0910059) (w 0xc5c48945ed8682 0x135c02c85748fe7 0x1c7439988c314ba 0x66428f870d0972)))))) (q (q (q (q (q (w 0x257c3eb89948aeb 0x28540cc80e300b2 0x230c52e84d70766 0x1c3425c871d0e66) (w 0x1f447e47d78a3e 0x206e2b18e46900b 0x25ea410c1fd17cd 0x224a416c91d01ea)) (q (w 0x35f241ec5630106 0x3ec488489386de 0x399a452cb611216 0x2a4bdc72b072a) (w 0x5c412e80998132 0x26060d1819f02e6 0x1562ba889500a9 0x15d60f381ef11e1))) (q (q (w 0x15d449481f911e5 0x27663f9898493ab 0x1542c989950f16 0x29f66be895e943b) (w 0x265449780e306de 0x1542ca859300b2 0xa645ec80189563 0x2441ca8bab037e)) (q (w 0x27f4016884f0326 0x4ec0058077042e 0x43c0f38e45026e 0x664ac896f1282) (w 0x24bc1b7810f14f9 0x13741d98a1d0032 0x12e427784d11562 0x182c2e480590e62)))) (q (q (q (w 0x29742ca85930baa 0x1c3402a87331186 0x261200cc71d0a3e 0x25663f981938f2e) (w 0x1fcc48a496f931a 0x25be00c896e943b 0x259a53ec7891329 0x644c649679c8a)) (q (w 0x213c5bf86a49563 0x43c6be835906d6 0x13dc440898f07a2 0x2f9c4c384b90252) (w 0x284402c895f021e 0x1c340fe87331182 0x39b2352c71d0a3e 0x1a940b18b5180ee))) (q (q (w 0x257c497810f03fa 0x8646de46a580b2 0x1542d086a496c3 0x2652352cab112de) (w 0x1a9400c896f9612 0x20c2b181688033 0xd7416180be8d4b 0x2440ce81a30366)) (q (w 0x6600c89728367 0x2632558c30b1569 0x244a02ac0550b26 0xd744c04ab58622) (w 0x9a40f3894886bb 0x2c2618589849303 0x2eae4ca8b818f16 0x169a02ac01900aa))))) (q (q (q (q (w 0x64c02a4bd9857a 0x265200cc0190616 0x30764c280558f16 0x79200cc019132d) (w 0x345c75541e582e6 0x309628f871d0e1a 0x37c6128ecb1e25 0x3b2c3f24c25983a)) (q (w 0x13c470480150076 0x29745088a6709ae 0x230c46088cb019a 0x3094399888f0332) (w 0x147c38e870d0972 0x30963c589848fcb 0x1f946e8c5931839 0x1f9655a80190fe6))) (q (q (w 0x3912700c0fd01a1 0x299c30b8e09838a 0x1ccc0cc88cb01c6 0x1c3439884ef09a2) (w 0x3906305851f0e3a 0x391e447812904ce 0x23ea736c1fb125d 0x7140fc861b0926)) (q (w 0x37466e88e469d97 0x390644781291c81 0x374600c8dd10fc9 0x54219840306d9) (w 0x66430a84d7019a 0x232c53388c314ba 0x230450884f10076 0x1c7428f870d0e66)))) (q (q (q (w 0x22f2219c88f0972 0x7140fc89910fd6 0x1cc42778edb0f0e 0x4a426889730c16) (w 0x1644ca895f125e 0x1c3439988cb14ce 0x164c447871d0a3e 0x643f284330b2a)) (q (w 0x1ef40e8880e8fcb 0xec06680fd1c02 0x12e438e851f09e2 0x374418587e49c8f) (w 0x2b5e56b89128fcb 0x37463f281931319 0xa8a76ac129111d 0x46400542a382e2))) (q (q (w 0x3bf64858edb820e 0x2132789c7f31ba1 0x1cec786484d8e76 0xd1c3ae87590876) (w 0x135c0668ef501f2 0x285452e814909b6 0x2844278803b1186 0x147c38687331182)) (q (w 0x3bd644784b90e3a 0x213c39586a90ca5 0x8646be898f180e 0x1a944c3892f07ae) (w 0x3c3602c895f07a2 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16118775923458627952947131184775880710),(1,220453289377796),(3,117658348609669),(11,4685909879624235917343),(12,4649124499310699536469),(16,66800826099900788803485832),(21,1062973768954380456),(27,2140029502325107515398),(42,17114341500),(44,544992735355641897),(47,812122821762932697843678519313),(53,8892303531561723240583),(67,1121523314164293729),(68,136905708282009),(71,15089778950056423038980),(74,72845344589573134576918664),(76,779209056996925574),(82,869283245211238424),(90,549707643026093256057979797638),(93,869283249036984348),(103,2576145827361938038853907807453232),(104,1106912743459423043588),(110,1843241),(111,37783396443450692820705300),(114,2515249074903823188992562502352900),(116,16711852118),(119,954848886466486293),(123,111225344864159682557190192),(127,869299194304921649),(166,39881383643390443131807643919503704200),(167,139644487065687),(169,139104932495512),(171,14093884496542821785631),(196,2352999701897524548000900513529876),(200,435803256654214220941869826184),(201,17114603584),(204,4464580490782332067860),(214,16712081532),(217,344402312521997222101737868195732145635461),(235,262729393945857422852124655492785039384600),(242,477902286077325449020279333019),(251,869283245211238428),(256,58337607609941672504590495),(264,869294245563105428),(272,129755526832261),(276,2194628657982152998633011713861661529459939796772435886101),(278,716156463525970052),(283,9076838540037124849798),(286,38388006850642804872568861),(287,12953043056),(296,56494542810656395003609061501729742854),(297,1432213955031851038),(298,213858904293420),(307,756671264831758421),(308,869283249036443676),(312,905307647540011140),(319,1067465272343003277),(323,14093884496544902029359),(326,13577312602188096593959),(329,126941269622481847775969294),(331,7047444454062500708488),(337,4503239673990855957787116230049939),(344,58337607564904026292297864),(356,132504104681649),(367,8855301943827497287845),(371,63473212956931659042167562966651002898),(375,12081062043),(380,2535588435189964738085235238404156),(390,10200981545),(398,1148522920823586975),(402,9187586565073077551230),(404,812122821762973238486863757380),(405,16711868629),(418,38091780385588636199186320060911211887806214455302),(424,4503234736435614099234905578946695),(426,106115557081245),(430,626464157218668824716580651142),(438,2804229396311381688324),(440,2576168112700238546999185020272672),(441,9298023808193998979227),(450,106115690905630),(451,21103847432788343848839105142306635796),(453,140200686117036),(459,628940642424295230179183345806),(462,38388006895679902000398401),(508,40047841438432966402568670886589694087),(515,98966247743509),(519,38386973832974677473402909),(531,224306412503116),(537,36573843403010711197769813),(559,124826276857160326758129737),(562,968384434159108228),(563,103669742959008987713650758),(568,9076770979996205965462),(587,33853465129440271045066768),(594,8117436686676624883865),(595,490283500006225885933737607192),(601,1080987069898621072),(602,130857387475110),(620,12544200349672429617172),(623,2352999702199755993894608833871892),(633,12617996333166656798742),(636,108313439240333),(639,900799097895395409),(647,999917878962077846),(650,1013428127551529110),(682,1085491219550249096),(698,725166961448943632),(699,126941712488478997090025498),(719,3431477246561202905094),(723,7464233777429549249599166499651612),(737,1135030266232471708),(739,2454463750953809599533818548191264),(751,7261830582517546880698291272876055),(754,59243416400319521383055493),(758,114852565071885135562416181),(759,38084668604606074516504606),(784,4259943270604754603766150645590459758932639824),(786,314474552157368362210888507414),(789,61149051897978828111922237476950573104),(791,27112816739),(793,9335178526013210984613),(807,972895731307806868),(808,75263048623324056102576276),(811,14093884498193632993367),(813,35062427820024499074736153),(830,4575283472122610548780),(836,14130642861308592717904),(850,8301940149613401129108),(861,63474551769297054193658676232479154225),(863,7969754636150751019143),(864,136905774579814),(881,36573843412016810471006228),(883,1720444882952634419),(889,124826092412252981700476978),(900,1126035162276708530),(923,10201538601),(928,14093884494344268259387),(930,1139531116677685405),(931,9335160511064274591891),(935,217707194990636),(950,68629589690348594783829128449303920690),(955,1720444884026638398),(956,14905473675745324285998),(987,106389936675054051691593757),(988,213856219611140),(989,216055242866692),(990,218254266122244),(991,93394131665628081068408852),(992,213861052039244),(993,222652312633348),(994,224851335888900),(995,1135031363059392648),(996,126035128795223068785541180),(997,2109610786955935926285395390889992),(998,127243722573444371188432916),(999,3547445),(1000,14093884498192089227295),(1002,124255820685381),(1003,76169004902069056555376725),(1004,3547409),(1005,15717068780756244143063044),(1006,107764287611028),(1007,1106912743459221716996),(1008,3252503),(1009,3813588058012331324871311365600783513331867654),(1010,77073670124931920721272917),(1011,812120101421584155593287475268),(1012,3350811),(1013,79172421296209),(1014,3547421),(1015,32154284995056160535286354257552133638542059749408),(1016,3547423),(1017,10201538625),(1018,3252517),(1020,3350821),(1022,3252519),(1024,761192459464155270),(1025,124807187701924),(1026,7379458821942680289296),(1027,216060075294796),(1028,217709342736460),(1029,222105241501740),(1030,224854020571180),(1031,8032705816201340521614119382196256),(1033,222657145061452),(1034,191870819483724),(1035,846776246754943110),(1036,106115557138606),(1037,68009493705636830541693076),(1038,2140029502323630850052),(1039,19345063877848428137775132),(1040,8301940149613669589140),(1045,2576106206630961632929005114220566),(1046,8264952076524132671509),(1047,103367843595028905834700873),(1048,139653412757623),(1049,3547457),(1050,3252549),(1051,106390084249006641569308697),(1052,3252551),(1054,8892344063958369771673),(1055,30830486416546749686530052),(1058,2576145825245727513670405222244369),(1059,3481929),(1060,37783396443445195127889940),(1061,124826092304153396034289690),(1062,126035128804232467466305562),(1063,103915996954781),(1064,36574286151890077655572502),(1065,37726427271556591028104045687359086459100659359750),(1066,1121527164602957921),(1067,1085491218744549509),(1068,63477573697286619261994545881039904847),(1071,9298023808193663434908),(1072,2535603292888287801877792377241620),(1074,124257968619629),(1076,99517748904069),(1078,14130498728526183006240),(1080,3514711),(1082,76171218831155811610493076),(1083,99517144924307),(1084,959350843269857414),(1086,1139514621720789020),(1088,103366958002694580072947734),(1089,117108257235078),(1094,17114800192),(1095,4464580491881843695638),(1097,1139510222869733524),(1098,12080586817),(1099,8052963399303364421297108674592772),(1100,3383655),(1102,2576168111189339567431426643779657),(1103,3481959),(1106,810733705034899477),(1107,8744747577974843482260),(1108,3006791),(1109,139642339319839),(1110,132505782591689),(1111,33854018585804027250196524),(1115,3481969),(1116,7969898751339095335045),(1118,106389936675054051826204704),(1119,12618117933655130808342),(1122,3088753),(1123,10201079849),(1127,9150539889658148102169),(1128,4203989953799610364607341038379338966522994758),(1130,38388006850642804537008153),(1131,106389641527147772021833753),(1133,7969952822025031950489),(1136,9150485846462082768921),(1137,3136320334185749331972),(1142,954848893111279751),(1146,37783433260371048564957213),(1173,113260906135695),(1191,1144031963700273247),(1196,140202833281145),(1198,16711688318),(1200,136904701567129),(1201,1035937876733272169),(1203,41210611658986025820422552859412529192),(1207,17113776224),(1212,689132662241525788),(1213,9408965504507206557855),(1216,5940558740992907526172),(1245,8781690619463803961513),(1252,1008923978503233625),(1254,8855401035659521876039),(1258,725163654659670032),(1260,12886147193),(1271,11275280449),(1272,954873080286290009),(1273,103366958043230825345597513),(1274,131949516365927),(1275,131956831363177),(1276,314470925933343368481358725158),(1277,99517413433477),(1278,846776247090651269),(1279,14093884498194169839678),(1280,103367511432038939215175702),(1281,6383316631413488566420),(1282,7708157486397560813708492415868996),(1283,1720444882952806462),(1284,110511187443849),(1285,103367511432038389325045782),(1286,869294245831483545),(1287,9408879927867479834831),(1288,3383639),(1289,2810185),(1290,3416445),(1291,2535588435190149223542019976560672),(1292,2535603292888878138225496202870864),(1293,2535603292888878138225496202870816),(1294,105563317805080),(1295,115457101809206640602046526),(1296,102762974726247580644745236),(1297,9408839395470833500310),(1298,9408812373322977501337),(1299,99516071190662),(1300,3383679),(1301,3137917),(1302,14056991008397483294782),(1303,67103352950413652806238343),(1304,716156463526068356),(1305,87421443301508),(1306,16980582464),(1307,7969952822025367494789),(1308,2535603292889062655211326757535792),(1309,2576175539736601708340871393149008),(1310,8302007698110253547656),(1311,106115691282591),(1312,7969862721992052097160),(1313,977347095474798616),(1314,14130750960895399886936),(1315,8302025742199402438809),(1316,287233222348656069942127542292),(1317,69823731201487537983512728),(1318,192970331111500),(1319,869283249036984350),(1320,65287639638491247896166430),(1321,77076142159802075190575246),(1322,309520676712115436784521445398),(1323,3137889),(1324,2576168111189302646921681460396064),(1325,14093884496544566927454),(1326,3416405),(1327,2892117),(1328,8006751703236677795904),(1329,108203214782563847118676038),(1330,9076838540038265970854),(1331,3514721),(1332,9076838540038265684103),(1333,1040449724912705683),(1334,3449173),(1335,945889557857576023181557948438),(1336,990910129817165977),(1337,9335025395928628043977),(1338,1013428127148482695),(1339,119307279958088),(1340,9408852905719019782279),(1341,8523368653936024158343),(1342,17114603644),(1343,57429843203460139597349006),(1344,837769048171552933),(1345,9335025395928627650708),(1346,135802303979668),(1347,106115355779241),(1348,7969952819276588228756),(1349,999917878961823879),(1350,8006589573650897764380),(1351,7379386762146062336052),(1352,15717068780757343856017412),(1353,1148544912062750855),(1354,84122639433780),(1355,9371635122109512581172),(1356,3320765255823988736044),(1357,103366241001619),(1358,117110606307475),(1359,117110136283270),(1360,896309245586243719),(1361,139654620700759),(1362,972890232944377992),(1363,812122821762932697843544236040),(1364,1022571721747150195846537592854),(1365,29319661241973535297241117),(1366,1139546507558756505),(1367,3514709),(1368,5940558740996733272117),(1369,1085473624411111560),(1370,10201538613),(1371,3449209),(1372,3791296844209257404693797833607582357229977604),(1373,123709890928846),(1374,1783478785128718412),(1375,9335052421375286984858),(1376,1040428282288341127),(1377,2454463750953809577013621186773060),(1378,869294245496037512),(1379,968358042658717828),(1380,118207768879236),(1381,7969862734086948462728),(1382,1085473624411127944),(1383,37783396443447944108728380),(1384,14020097521897922011165),(1385,972894631594893460),(1386,16711999704),(1387,85772108210197),(1388,106389051217826614903808017),(1389,7969898751338826875025),(1390,7708246618080573864564416605519932),(1391,124258841370820),(1392,116561655111769),(1393,869298093920936096),(1394,86321931657350),(1395,1121512863904202816),(1396,7969714102104837128325),(1397,1032513327725815201844110729298),(1398,9371954918370892693659),(1399,5152286701149998147341654684778638),(1400,124259109773476),(1401,9076816018191502762162),(1402,66497856775239681491239059),(1403,136905708183753),(1404,968391031027835033),(1405,3449175),(1406,9335065929974743187604),(1407,2576168111189302633407583976308806),(1408,3449161),(1409,2109610787560546446077945300156424),(1410,2109610786955935926285395525107720),(1411,2109610787560398836092710112460808),(1412,12885893173),(1413,125732122559049518329413700),(1414,15839543365),(1415,3320792278522472734724),(1416,1135039062660972740),(1417,9298240007366002417800),(1418,139100905971886),(1419,9335011875781950603412),(1420,14020592917858611003452),(1421,15827743316089602965536),(1422,15385147574505182036028),(1423,13023964333070359429180),(1424,2535603292888472287334577115463712),(1425,14020088509750529646652),(1426,314471832406338143370275766292),(1427,103367843486943064869191750),(1428,2793801),(1429,7932901679850289528979),(1430,99516876472454),(1431,139103389196484),(1432,139103389196452),(1433,106115020243117),(1434,8191210140077483212833),(1435,108312969494662),(1436,812122821762973238486863740936),(1437,3121495),(1438,3320765255824928448516),(1439,314466089824209518745889587232),(1440,14020097521899197530204),(1441,15168208933),(1442,102762273731957281459183645),(1443,841867537073921337796724432978),(1444,14020097521899197399100),(1445,2393564522011669832017055712854048),(1446,309521886043754414385807376404),(1447,11274821685),(1448,99517144965257),(1449,841837009926003066741935742996),(1450,2535603292888472296343975930331168),(1451,12618144956902162473030),(1452,140204578291884),(1453,841837009925958029095454613524),(1454,3514697),(1455,106389641527148872540094481),(1456,127006747828393),(1457,15348632374980956061728),(1458,1108012517093875847),(1459,559598468327831592215935361044),(1460,7708157486397560741648699153154068),(1461,1866199586675493380595453123526664),(1462,124259109470341),(1463,85768417288277),(1464,222854899623056136557652131844),(1465,3023201),(1466,114852565098911131373248581),(1467,4132561614353581309996),(1468,1085497264380436561),(1469,11073388584),(1470,124257967702056),(1471,1040433780048076967),(1472,140204712075317),(1473,812122821504678280811744927752),(1474,1067469673342738564),(1475,103366240927878),(1476,1067469673342738569),(1477,990910679573217413),(1478,2292179711696774792755625400336416),(1479,16712081472),(1480,846776247090552968),(1481,66497856775238581375606917),(1482,2352999700990719471290939779293204),(1483,12885237785),(1484,12886278169),(1485,139103388934308),(1486,720660062952030231),(1487,12080128025),(1488,12886376473),(1489,1139548159443697837),(1490,16711876823),(1491,86867257270295),(1492,77078245480485829578571935),(1493,140196055031861),(1494,108311694352518),(1495,136905708183705),(1496,117112149426308),(1497,62870636653085369849487502),(1498,9408812373322977427551),(1499,9371846778646742966353),(1500,136905708085401),(1501,240188780625143531241661005846),(1502,990910679572783237),(1503,972894631460675720),(1504,871547570167862407739535269919),(1505,9408947493956987871391),(1506,2535603292888140214412753074626580),(1507,314474552157359355011298205716),(1508,62870636662092569238446216),(1509,4868332964281059952614886513688712),(1510,16980582526),(1511,120960709206217),(1512,7969709598505209872532),(1513,99136972084698533870510150),(1514,102763306749625409193877524),(1515,38388006895680449608409117),(1516,61147003104702867452716371966286856209),(1517,2576175540341064627155384631164976),(1518,314474552673922235021151223861),(1519,1108009767241474203),(1520,114852565098911132782338093),(1521,12654903335411828588624),(1522,948300457841202021045948170271),(1523,8301940149613870915732),(1524,9187383865151929393300),(1525,3137895),(1526,136904701427878),(1527,66497856833787026402869393),(1528,77077544414117043620905126),(1529,103064763441275221303656456),(1530,8523409192380991725769),(1531,2393611563733162676467502080507924),(1532,15101075576),(1533,139101174472878),(1534,1144046262788087982),(1535,38387490413869084560539692),(1536,9408852906269715611798),(1537,38388007003775639510253630),(1538,972869339471618183),(1539,124806717800596),(1540,102763306749625409194074141),(1541,136904298930200),(1542,108203399286036679835312198),(1543,114852565098911130903347229),(1544,16711950400),(1545,9076838540034976899143),(1546,972865490711134341),(1547,846776246755106969),(1548,135255904018630),(1549,38388007003775639376035900),(1550,17113776192),(1551,9076766473646993752159),(1552,314474553374930035019505696797),(1553,1040442026653720711),(1554,17114832960),(1555,75564874335441879278280861),(1556,7969952822021810364549),(1557,103366240837765),(1558,7969961824275477561497),(1559,8855473099851636269140),(1560,477902587718286362491094761559),(1561,1035937873579024425),(1562,138552693170293),(1563,12885893161),(1564,9408852906269715513494),(1565,9113664467040757555333),(1566,103366241132692),(1567,15101075580),(1568,846786653983331405525146026057),(1569,515041393987172077984317317256),(1570,15100477504),(1571,16644571177),(1572,127008023036070),(1573,7261417110544757609586151284875302),(1574,111225861386506744800010288),(1575,9408965512753543889007),(1576,16643530793),(1577,16644472873),(1578,47152793000963047921557535),(1579,138548934615101),(1580,309519165997544756919897989124),(1581,1080973869852729385),(1582,7896021713497137275014),(1583,14093884498192089202719),(1584,14093884496544566927422),(1585,519972560664945459071521020202317666304028),(1586,106115355779217),(1587,869298093987987519),(1588,1837530776884428881),(1589,7822306782151550607506),(1590,77078245219249011094184093),(1591,968373436358566035),(1592,106115355779088),(1593,106113676836880),(1594,2576175540340474259280834415018016),(1595,106390158035981287140532256),(1596,887303695062114436),(1597,65289669037080275546341511),(1598,9408812373322977894601),(1599,13577871053491706593360),(1600,435807185773826451725500874887),(1601,106389641527145573804253216),(1602,14093884494344268242975),(1603,7969961827575153287318),(1604,14020088509750529458235),(1605,14020088509750529450013),(1606,9408965508355497582782),(1607,8117526769666905809044),(1608,1139542110049312935),(1609,14020088509750529368109),(1610,14020088509750529499195),(1611,108203214755541699262603271),(1612,869298644079050780),(1613,16980123760),(1614,16979460160),(1615,8322416704),(1616,14093884495993535733819),(1617,69277554966592),(1618,130857387614409),(1619,9408924972110828986569),(1620,990910129816895557),(1621,122609975935006),(1622,7748752016770491319457928652120096),(1623,106114751266832),(1624,623989487689483388551901184148),(1625,990909029500002437),(1626,2109610787560398836092709978243080),(1627,972894630990749843),(1628,102763306875729497698246724),(1629,2576175539736011349473519827648544),(1630,2576175539736011340464119670374431),(1631,1824027674583752780),(1632,1783495277937418316),(1633,1121517267924459668),(1634,106390084249006641368006681),(1635,138000857333908),(1636,138544975421525),(1637,74357461274957479163379847),(1638,869294244891959444),(1639,981902929958609095),(1640,968391031363379333),(1641,972891882211819653),(1642,7969952822025031950483),(1643,106691983639995675218427924),(1644,2352999702804366491168061698342932),(1645,65289669010057028514799751),(1646,8523395679932774531204),(1647,2576168112700718175857000131002400),(1648,14093884498194169970782),(1649,62870636662092569238446220),(1650,1144046262788169902),(1651,7140220300586809573380627290947616),(1652,62870636590033325060661384),(1653,106389051190798420002734111),(1654,8117526774614708363397),(1655,1148538315999994054),(1656,15532703510497325809752),(1657,2535600813381616266737337235669021),(1658,1148554810150936802),(1659,981886983952621719),(1660,106389641527148872808988745),(1661,13909281932424078098464),(1662,12986944728737324933137),(1663,515044718053547161499015979150),(1664,7969898762884168753285),(1665,113643491687329514750935113),(1666,9335065929974743072916),(1667,103065538353158300222816316),(1668,13872496543862660702281),(1669,309519165997544756920166334510),(1670,13154680941),(1671,1013431426824708302),(1672,2393564522011669832017055712542742),(1673,299617157098894243277373513760),(1674,905316443633033348),(1675,13023946316472826789976),(1676,113643491687329515422023753),(1677,7969808679346279424133),(1678,4990042280206309504225034221305990),(1679,75264118746180302954217619),(1680,7969714103204348756103),(1681,972864940955279495),(1682,108203214796074095909396553),(1683,14093884491596093440062),(1684,115457101755155197662339103),(1685,2292184663456931934276724996833312),(1686,63140865388220205712150747939890217006),(1687,8855513613009849483408),(1688,20106967047813608239390048746373120029),(1689,106692315812004387575529560),(1690,972865490711117959),(1691,7969880755084138324101),(1692,16577495204),(1693,4605276766547374598339218445303158230772858924),(1694,132506319233197),(1695,76472675617387814373859476),(1696,29319661241973536102719517),(1697,1837521980522930254),(1698,106389051190802268360810527),(1699,15839584420),(1700,136905171460193),(1701,19608080564319599263883720399700631583),(1702,15839584452),(1703,15503040581),(1704,14093884498192559169598),(1705,9076770979996407218326),(1706,103366958029716727928627222),(1707,111225861386504544165945392),(1708,1842020078028251140),(1709,465525885967551004076928298734546093023236),(1710,16711868617),(1711,99517748977797),(1712,7121298999747663880337),(1713,1013430876733325513),(1714,1013430876867567764),(1715,812122821762932697843544301585),(1716,124523196739434889154707464),(1717,7969754636151019479173),(1718,106389051208817216625811481),(1719,887312492832915590),(1720,66498779337639292866560134),(1721,66498779337642041645703302),(1722,12544222866020157857817),(1723,106390158035979087915786269),(1724,106389641527148872540086289),(1725,1148544913740783817),(1726,103366241099924),(1727,8523368657784919343254),(1728,950367285595668612),(1729,7969862721992052097172),(1730,7933005268139210096788),(1731,129756667912356),(1732,544758906216522944908151144581),(1733,1121518367436087446),(1734,6235715653377287422097),(1735,15385021453371428806681),(1736,972894631594926228),(1737,106389051217826615440973855),(1738,9076798002144061571207),(1739,8191327264457945768071),(1740,1121518367436087431),(1741,74357461301979076927676551),(1742,139104396001444),(1743,9076770979996205637767),(1744,1139528917520589001),(1745,106389641527148872540037137),(1746,74357129229057803783684231),(1747,9335025395928627650713),(1748,1139528917520195737),(1749,7121289985950399856799),(1750,8892303534860459868296),(1751,12987449133546267705432),(1752,138554573168781),(1753,869294245227503764),(1754,68010194790009567702106260),(1755,968373436022988947),(1756,990910679572709523),(1757,972894630990479507),(1758,15503753380),(1759,1071983719337238694),(1760,111225344864159680946511889),(1761,1135039063399170237),(1762,9076798003793396162695),(1763,1126036811544150194),(1764,17114800344),(1765,76473745587105729365844137),(1766,314470019017617729175188652064),(1767,1040424433662099591),(1768,77073670124931920050167872),(1769,9076798003793396162710),(1770,15839420612),(1771,99517144965267),(1772,117111478493331),(1773,7969898751338826875015),(1774,7969930299079092674713),(1775,959366238378950809),(1776,1139548160517439581),(1777,7969898756287098986646),(1778,8301940149613870915734),(1779,1017932827092877461),(1780,1144046262788145329),(1781,103366643851433),(1782,136904701452441),(1783,1148548762367180998),(1784,314474552895283167754157989920),(1785,61147063979169079650284075099575926860),(1786,7261830582517546880698291272876038),(1787,2576175540340953888138649525747744),(1788,2576175540340953888138649257287712),(1789,10201079861),(1790,1842018980395655174),(1791,1032479775975951629076266516540),(1792,25691629156803867679301638),(1793,123709689569481),(1794,1080990362527146057),(1795,999917878961578119),(1796,5030592243528567645564446555930657),(1797,114852565098911131373051949),(1798,7859218291844841676948),(1799,106389051217824415410806801),(1800,131957436235919),(1801,12027736547755672788998),(1802,2535603292888472296341775363342365),(1803,2292169806060655839924442538180616),(1804,106390158035981836895911967),(1805,9187437930889862357145),(1806,116010624778388),(1807,76472860098353094246867092),(1808,139103388999853),(1809,12987232960764019671120),(1810,118211795820692),(1811,959372835650085017),(1812,812121612837113087063264665670),(1813,846776246755074181),(1814,559598469213288835045818826837),(1815,1121513417351659673),(1816,115457101795695841518559319),(1817,117110136447123),(1818,106389051208817216156074001),(1819,9298240001316339613832),(1820,7121289985950399848601),(1821,106115422920873),(1822,609136323133382041686701817990),(1823,6235720156976914792583),(1824,3428106069242997031021915797119061),(1825,1148554810352263394),(1826,5030592243528567645568295047970964),(1827,3925396681325878579465735760617648464737787925),(1828,963883583378350217),(1829,15839584325),(1830,7969754636150751002757),(1831,12618036865012607426579),(1832,886400735498763035597200875593),(1833,1032479776197398126353835532365),(1834,7969961813278951940243),(1835,8301994206003069091976),(1836,20106967047813608239381041546313072657),(1837,8818336396986193051784),(1838,959366237439295621),(1839,711654512695975969),(1840,2454463750954141640928243824713757),(1841,17046642807),(1842,16644751479),(1843,77078245480481981489201327),(1844,1080973868241920017),(1845,7464233777429770646554098381996108),(1846,106113677860892),(1847,14093884494345342246999),(1848,1013420427815624854),(1849,38386900045993434027507756),(1850,12986944728738331992096),(1851,14497276024),(1852,16711876710),(1853,977398225181523992),(1854,16980582512),(1855,16711123056),(1856,7969952814327443906713),(1857,136903762026520),(1858,1108016365720846471),(1859,30830929165428868883472390),(1860,3652860698394811244615),(1861,972865490711109768),(1862,20106967047813608239363025499005911069),(1863,102767402269087193088303124),(1864,8301994206003068993669),(1865,812120101642945084477869203524),(1866,6235720159176139391109),(1867,1843368),(1868,7969961830870668173448),(1869,9187491977934352736390),(1870,7932820615056929751176),(1871,103366241058963),(1872,14020088509751603454037),(1873,8191327264457341788313),(1874,135802303979684),(1875,1035941177416278183),(1876,279808000370424894123485380652),(1877,106390084249006641502658592),(1878,14020097521899197530172),(1879,2631795569790340080593519741298911393153196114),(1880,959370086871089305),(1881,38387564200849228427763744),(1882,59485346393230877836646678015892307972),(1883,314474552969101674194794111049),(1884,2576168111189302646918382388240409),(1885,106390158035981836896362576),(1886,106390158108042179981795401),(1887,7969952812676565639318),(1888,111225344855152481960271920),(1889,7969714099905612619911),(1890,1035941177416278159),(1891,115457101795695841048797263),(1892,812120101089506725772176728089),(1893,58489926435844348162013877882845855808),(1894,14020088509751603191861),(1895,14093884498193834369118),(1896,13577312605488242360365),(1897,106389051190801168849281056),(1898,5571461702996110008405),(1899,933444573054567718107344601165),(1900,1841997539046645766),(1901,99516339626118),(1902,108203399286036679835312166),(1903,7748766872050815147554488925798438),(1904,6936696433977169444957),(1905,99517144924221),(1906,7969952790685863182469),(1907,7969898772228406386757),(1908,111225344837124888237309997),(1909,74357129229057799958372487),(1910,7121298999746992791705),(1911,14647097629632178044934),(1912,14499559723435532320797),(1913,16979460192),(1914,25424021020199897574862575175977148468),(1915,7748727257969816292311925057536079),(1916,16980123774),(1917,12953043068),(1918,6678405983748827086872),(1919,57430876234641815261855886),(1920,11275280409),(1921,4259875193194102487662000199814235111410892830),(1922,8458775002182810418343014640050261),(1923,27204041057644087159070738),(1924,1013398437112299536),(1925,786473),(1926,2843651297019770279892747952453165134312431644),(1927,67797524091525848814907959157025521737),(1928,1010274529158647972564272996414),(1929,77074629378151098073407573),(1930,140203907670214),(1932,139100905013276),(1933,1783494178157273166),(1934,139104395755684),(1936,6652887869636691537966286678171653),(1937,106389051208817216625811473),(1938,17114341488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c3478bc10f125d 0x13c44c685a10252 0x1c3439988c11422 0x223c25c871d0a3e) (w 0x158c51e4ef59dea 0x3bd677a89729e1b 0x25ba78fc3b30fb9 0x643f28dd11dea)) (q (w 0x3c1c12840199e26 0x147c38684b907a6 0x37944db42518b1a 0x641858dd08b1b) (w 0x1f962ca89428033 0x265a4b7c6930d91 0x3a2437940198032 0x11542134dd18b16))) (q (q (w 0x186c63b8e751ab2 0x35662e9814b01e6 0x299c2e9888f1226 0x23045088b271196) (w 0x6438e870d0e66 0x35f273ac51f0972 0x1082744c9851932 0x27f4083800b00e2)) (q (w 0x261464c83b3125e 0x182c2b68e89130e 0xf44268873109de 0x37c4608a11164e) (w 0x39d426d859509ba 0x1ccc4618a5d0972 0x1c7428f870d0032 0x356c48940df84ce)))) (q (q (q (w 0x174c06f882f076e 0x137421c88c11422 0x12e473a84db0b0a 0x6439988c314ba) (w 0x25cc38e851f0e1a 0x38c6d98ad681bf 0x35f22b6c98504ce 0x7920ebc1d701c6)) (q (w 0x24ba0f2c9471862 0x356e42482671b66 0x36ce0df80450379 0x7964a381e51862) (w 0xfd46118e49048d 0x263c34682330cba 0xec41bb8a1f0ee6 0x84c16688031d4a))) (q (q (w 0x2c3d5899103ca 0x172438e84ef131a 0x4641b087390bce 0x23045148267020e) (w 0x1c3428f871d0e66 0x24bc00c85e703ee 0x15b442480df1ab6 0x7de0b9820083cb)) (q (w 0xd846da83050426 0x7dc51f8db28403 0x7960f289848adb 0x25ca618c1f7033d) (w 0x35400541e583ca 0x18e41988b189ab7 0x113c16b809c9633 0x28fc618819b0762))))) (q (q (q (q (w 0x30fc4c64c3183ee 0x261406f81e51b67 0x209478d8f0283cb 0x3340eb80f30f7a) (w 0x1dc422e888f0076 0x284427887391452 0x1c3400c87331182 0x75e25c871d0a3e)) (q (w 0x223c0eb812d1225 0x99c0f280df1b66 0x1bcc322862e83af 0x1ce45148771063e) (w 0x1bcc3228e86863f 0xe0c09882e71e0e 0x20a4147803b0e1a 0x28a43b8845d1026))) (q (q (w 0x1c7428f8a1109e2 0x1174409831f0972 0x28a426e84f10ee2 0x16742c58a5d1422) (w 0x66444788c31182 0x12e439c8c030e66 0x6428f871d0e1a 0xb9c06f8db285cf)) (q (w 0x25cc4c281e503ae 0x1684100892e81bf 0x1f5c4c689470b06 0x174c2f38751149e) (w 0x1f1478741d78032 0x75c6d941e58b3e 0x80600c85d301c6 0x8044248f1703ad)))) (q (q (q (w 0x38ec543824e83af 0x75c6d942018432 0x642e980df04ce 0x1b409d816283af) (w 0xa8e09b82a28c8b 0x79607c80eb03c9 0x75e4b981d71309 0x26340fd8b6f1c81)) (q (w 0x75c06f8267040e 0x2c03682008faf 0x3914412c1030226 0x1344305888f0252) (w 0xec2414c73109de 0x1de2527c305048a 0x13541eb8813154e 0x306c54688f10b16))) (q (q (w 0x293c19883611842 0x14c03e845d051e 0x58c0b384f119c2 0x394c5088a2916ba) (w 0x230c46088cb0252 0xb9c399888f06ee 0x1c3425c87391806 0x20a400c851f0e3a)) (q (w 0x99c06f81d70fae 0x134476a896685cf 0x30fc02c873109de 0x75c3eb882905ce) (w 0x91a0ebc26701be 0x75a173c22f00da 0x261406f8267104a 0xedc5b840df92e6)))))) (q (q (q (q (q (w 0x39c07987c483af 0x3ce3f980de81cf 0x1de61828c071631 0x261a3ebc6970ee5) (w 0x1de2412c98d17ce 0x285439c870d0432 0x147c38687331186 0x1de613380190e3a)) (q (w 0x20a649788931329 0xf6427b80310821 0x232c5ae88c11422 0x251c0f9882487b3) (w 0x20a42cf83d9131a 0x1c3439984b909aa 0x179c2e9871d0a3e 0x3cc13380190bc6))) (q (q (w 0x3c7c13344118ef2 0x230c52e841109ae 0x1c3425c871d0e66 0x3c7c26e44118a3e) (w 0x230c52e84b90822 0x1c7428f870d0e66 0x2124497441184ce 0x1de63748c608b3f)) (q (w 0x1934630837b0455 0xf5c6fa868f0dd2 0x3c744c88dcf131e 0x2c10c802f00da) (w 0x28a444c8059132a 0xecc08981031182 0x297425c80e309ba 0x147c38e87331186)))) (q (q (q (w 0x20c78648498e1a 0x20c2b18d2092cf 0x251c4c3800b03e6 0x1ffc2cf8849131a) (w 0x66426e84391026 0x38c08781030226 0x230c52e84b90822 0x147c38680df0e66)) (q (w 0x17742f385d30e3a 0x3cc13380190bc6 0x1f8478d834481e7 0x1ce4601813506f6) (w 0x28a465088c30fa2 0x284425c84f10076 0x147c38687331182 0x104600c888f0e3a))) (q (q (w 0x99c3ef80f91051 0x33420884f10076 0x284425c882f111e 0x147c38687331182) (w 0x3cc0a480190e3a 0x3c8463147ff81be 0x75c0f284d71522 0x1ffc0ab837d0e7e)) (q (w 0x2d7451488c314ba 0x1044278803b1196 0x12e4417888f019a 0x1c3439988c11422) (w 0x52400c871d0a3e 0x5a20f2c0df01e6 0x794305856916a2 0x4a439884ef09a2))))) (q (q (q (q (w 0x100413380f3111e 0x12e439c8dd083cb 0x2002208c71d0e1a 0x251c0f981630c8a) (w 0x52409487df0196 0x4c41288c628fbf 0x26343ef87d106fa 0x382445e42518076)) (q (w 0xedc20182510c16 0x7940cc84dd0872 0x297439884ef09a2 0x232c5338a291186) (w 0x230450884b909e2 0x1c7428f870d0e66 0x37c079888f0252 0x1fea0f2c2670032))) (q (q (w 0x167c424892f1de2 0x43c4608a11105e 0x38c26e81990872 0x1ccc4618a5d0972) (w 0x1c3428f871d0032 0x100e6bb892e84a3 0x99c06f825103c9 0x2634352898683cb)) (q (w 0x794094826704a3 0xe922cfc0f3111e 0x6bc05c87df9dc6 0x34a41be816f092a) (w 0x3a1c09a87e910b6 0x11543f08d43100e 0x39140e288bd101e 0x35dc21985910b0a)))) (q (q (q (w 0x1344066859f0c16 0x1fc4419873109de 0x32844658a67119a 0x13c401d81291452) (w 0x1ccc4608a110972 0x223c38e851f0e1a 0x52400c80df01e6 0x94205cc1e504ce)) (q (w 0x1fbc3ef41358252 0x34a41be87770d36 0x22f422a8e870002 0x182c2c28e45038a) (w 0x66426e8439026a 0x1cc427784d10172 0x230c52e88cd1066 0x28a465088cb14ce))) (q (q (w 0x12e4278803b0252 0x1c3439988c11422 0x3cc447871d0a3e 0x99c0a4801901be) (w 0x37944c3400183ca 0x26344a381f30173 0x16343cf89cc826b 0x2412128c16b0ac6)) (q (w 0x94410288fd107a 0xad44c68b5107a2 0x349c5ff8343074a 0x318c22e81c71d0e) (w 0x55c1be873f0eee 0x20cc27781350fa2 0x4a45148ca1119a 0x284425c84f10076))))))) (q (q (q (q (q (q (w 0x147c38687331182 0x10e400c888f0e3a 0x43c0cc84dd0806 0x29740f2800101c6) (w 0x99c4658a671186 0x37c39984b901e6 0x1c7428f870d0032 0x3ce4498ad68003)) (q (w 0x25cc06f80010fe5 0x24545ec89208003 0x105403287a30f3e 0x167421a87d3124a) (w 0x3f441687e30f76 0x137407a80ed01f6 0x29745088b5d116e 0x230446588c907b2))) (q (q (w 0x1c3425c87331186 0xbc402c851f0e3a 0x642ee85d30002 0x8c4119835c81bf) (w 0x55e3d18984826b 0x19477985a7057a 0x1eec4ca84150fa6 0x3ec07e859d086a)) (q (w 0x22dc26e87e301da 0xf6452e8a1116ba 0x230c46088cb1192 0x1c7438684b90e66) (w 0x177400080590a3e 0x37c2e9898d0292 0x1c3425c8ac30032 0x2032c51f0e3a)))) (q (q (q (w 0x38c41240df8616 0x1ccc4618a5d09ba 0x2ad44c681f30e1a 0x1c7425c8065128e) (w 0x179c2e980010a3e 0x19602c895f0032 0x79678382e50821 0x19140b182a31001)) (q (w 0x19341428e72840b 0x18bc19c87530d8a 0xb9437982f70eda 0x404005802f03ae) (w 0x2f841078205021a 0x13dc09487ab1322 0xedc185898503ca 0x251c0f985c900b2))) (q (q (w 0x1f3c2e9898d0bce 0x22645088a15119a 0x204c46488b71182 0x17742f187391ca6) (w 0x30244978f050ff2 0x6439988c314ba 0x428f871d0e1a 0x19426a85830972)) (q (w 0x3540868a3080cb 0x261c4128de5040b 0x179c4a381f300ca 0x302449785d3131a) (w 0x6439988c314ba 0x428f871d0e1a 0x8a441240658972 0xbcc19c80e30de6))))) (q (q (q (q (w 0x19460d81991c16 0x230450a8e531132 0x12e439c87331186 0x428f871d0e1a) (w 0x251c0f985e30bba 0x642e9898d0bce 0x265406f815680cb 0x174c4c680650453)) (q (w 0x1a5c36240658032 0x40328ab484a3 0x3c6a032c05912be 0x135c07680fd0f7a) (w 0x2e44c6426789ba 0x4b425389130176 0xf8418583831d9e 0x79441c8823063e))) (q (q (w 0x3c6c2c988071026 0x1ce472981290b16 0xecc14783d11812 0x28a4670845d04ce) (w 0x297450884f10076 0x12e4386851f0e3a 0x3b407e881c8173 0x306c26d8e0b0e82)) (q (w 0x338401d828f0172 0x28545088a2909e2 0x223c46188c114ba 0x12e439c8c030e66) (w 0x6428f871d0e1a 0x24e205cc0650002 0x2e411440bb9562 0x26140fd8e44825b)))) (q (q (q (w 0x299c26e8e4701c6 0x232c0948a5d1422 0x223c49788c31182 0x4b44c685950e66) (w 0x12e427784d10292 0x147c38e870d0e62 0x455a80650002 0x8a6036800a83cb)) (q (w 0x3624133c6bf0015 0x24bc78c80cb03f6 0x16142ca84f11e0e 0x26144c685691422) (w 0x37c09688c10252 0x13442008733111e 0x1c3439884b909de 0x160c032851f0e3a))) (q (q (w 0x37e05c899503ca 0x284427883d10841 0x12e42b187331182 0x19428f871d0e1a) (w 0x261c04181e50766 0x37a425a412d81be 0x3a1c611823308a6 0xad61e88987131e)) (q (w 0x3b7c6a1828b1db1 0x1adc15a83dd1a4e 0x434080800b193e 0xc2c4c281fb1c8a) (w 0x226451484f10076 0x24bc46081291422 0x16142ca8733111e 0x134406f812d131a)))))) (q (q (q (q (q (w 0x1c3439884b909de 0x1dac02c851f0e3a 0x2e403280010032 0x455a81e50872) (w 0x1bb40d5884a8173 0x20bc42981d71e22 0x28a407684d7076a 0x2844278803b1bfa)) (q (w 0x147c38684db0e3a 0x2ec72240df8972 0x390409480e301f6 0x13bc268888f0332) (w 0x206a05dc0010e62 0x37c4c380bb03fa 0x24bc278803b1c02 0x38c07d8a5d1422))) (q (q (w 0x66446188c10252 0x643868733111e 0x2e4188891300ca 0x12e438e851f0002) (w 0x1b241bb80fe8003 0x164000895e8033 0x16621a840c8003 0x1962032c10f1041)) (q (w 0x158439a40b99c7a 0x7f42b281668177 0x3fe5b986c881bf 0x299c5008d5909e1) (w 0x4b639084b910e2 0x207a0ccc1c91979 0x79614781ab84d6 0x12e46bb859519ad)))) (q (q (q (w 0x1ce41a38bc4856b 0xc7e2e48c4e85e7 0x378a1a1cbe50fa1 0x18b45b343838ace) (w 0xf6632583a58dd2 0x19521f0c2151735 0x2d6463644038d46 0x78c71a441184ba)) (q (w 0x10d6162824e8867 0x11562ea81d11a21 0x3b9a24acd011465 0x1a464044a787a2) (w 0x117c1e98d688b1b 0x18f41758c6a87a7 0xcc4182880305fa 0x13445a687590ce6))) (q (q (w 0x169e1b78c168b3f 0x264a317cb9b04b9 0x2a8441e469b8002 0x200c31746bf8106) (w 0x93c14a8b151bd6 0x864041862f8496 0x7fe0ff83b08de7 0x43c06f86450459)) (q (w 0x15940f98d6b03e6 0xc0469a8c5c8fa7 0x43c3e981fd01be 0x1aa467a47d38aca) (w 0x1f8603b82288fbf 0x164c1d9867305f1 0xcc44c6863b0c72 0x8646be87d3180e))))) (q (q (q (q (w 0xbe608784b909de 0x2c123e9cdff1615 0xbe434d47e383c6 0xdd43d3868a85f3) (w 0x18e4174827d0892 0x35f460383010c76 0xf5c1ec47ef8432 0x92c4c782270e46)) (q (w 0x217403688991b9e 0x38c0898bd50016 0x8646eb85a10fde 0xf6625c8987125e) (w 0xf623f7cb850c71 0xc1217cc69b05f2 0x1f1a1ecc10f109e 0x1ffe04487f98dee))) (q (q (w 0x265217cc2f91329 0x1fe217cc2f90e22 0xbe43fccbb90106 0x1d9431c42f98d36) (w 0x18ba400c305180e 0x375c3f0862f8432 0x1ffa17cc2f9101f 0x146c4d78dd70fc2)) (q (w 0x26ba3fcc7f90a3a 0x14743fc86f30f36 0xbe634d82f90a36 0x26444c7868f1d6d) (w 0x1fe64ca8987131a 0x2d843e38b890c71 0x1a2a3ffc2190c62 0x18e413e84490f4a)))) (q (q (q (w 0x86460383050c76 0x18e40148b849027 0x393c0eb481b8c76 0x2974438802f09ba) (w 0x41c44d88a10016 0x39442f185dd1abe 0x2f1c347889d125e 0x265c4c887110e72)) (q (w 0x1c8c07184b9132a 0xcc44c38913131e 0x1c1431688030f4a 0x8643c788131036) (w 0xc023ffc4d10ffe 0x204e37b86fb1036 0x1cd42b5879b0ffd 0x13bc26882191026))) (q (q (w 0x35423ffc2f90d36 0xcd4514834506f6 0x221c442812f0256 0x7846628d1116aa) (w 0x164c38887210972 0x2a02095c5d30e72 0xcd617f830505d2 0xb3c2c64345909e)) (q (w 0x26843c889e08b1b 0x18e41df8dc2903f 0x1bdc752863b1043 0x2ee10c80bb0f4a) (w 0x301c3e3c4190f8d 0x208e39a82190fba 0x20a631887c716c1 0x208a416c6751a15)))))))) (q (q (q (q (q (q (q (w 0x208e10c83010df6 0x89c3ae86b90c91 0x2045c8824b0662 0x263c249872311f2) (w 0x221c46e88290c3a 0x2abc39a89911132 0x1c943c6885d14ba 0x164c4cb83a509b6)) (q (w 0x12e44ca87110256 0x208c4c681e101c6 0x4ae48982190176 0x1ce446e81070b3d) (w 0x1ec4938aaf0016 0x8043c884db00e2 0x247448a87110b26 0x38c05d8219124a))) (q (q (w 0x2a6c68a43a59046 0x32644a0820113fa 0x167e2c98595134e 0x174c44381df1d55) (w 0x2044cb8a5d11f2 0x1c44100879109b6 0x38c25c8995130a 0x2ec411898d0b3e)) (q (w 0xbe425c812b074a 0x2a095c69b0ffe 0x41c49743a590ee 0x22c1b641078016) (w 0x29740c784d9011a 0x2244443812f0fda 0x1c842e98d771a22 0x78425c899711f2)))) (q (q (q (w 0xbac17e83310b2a 0x41c0c281230196 0x3a7a045c0e309a2 0x22c4c2800b06c6) (w 0x1e6c489898d074a 0x1e14038807b0102 0x100410c812b0c5e 0x22e17c869b0ffe)) (q (w 0x247448b879b0175 0x22c290851b0a3a 0x31fa045c69b05f2 0x2366a48d4d0d1a) (w 0x2ee496836912e9 0x1e0a045c08b12e5 0xf3c58841078d5a 0x1a041df863e8257))) (q (q (w 0xbe63188d9c825f 0x206a1b6c5790b81 0x9421d2cd7d1006 0x11a41ff4251855e) (w 0x2a2cfc421084a 0xc2449145c1809a 0x70470887828c93 0x86c1e2863e8fff)) (q (w 0x4dc6b5800a9047 0x7b60f685650276 0x18e422488a70d15 0x37ea414c81b0c76) (w 0x251c47a892f03da 0x12e439c8625130e 0x20be4cb81290116 0xbce07182f3125d))))) (q (q (q (q (w 0x182c0f9882503da 0x12e431289471bf6 0x265c094808b0e2a 0x37d20f6c82f0802) (w 0xc2449348258ffa 0x4040868266905f 0x23d449780df03fa 0xbca06fc5650e72)) (q (w 0x261c6f286a503fa 0x22c38a84b901be 0x7b44cb808b1bf6 0x37e4ca869b0f1e) (w 0x7b610d83c51a71 0x11fc12682ab17b5 0xf4400584230096 0x2bec0fe84fb1d16))) (q (q (w 0x1f4411e88e7125e 0x1a3c51989470bce 0x146425c89911cf2 0x265404187210252) (w 0x147439a898703da 0x265c29089130a32 0x265462a894684cf 0x261c4b38de503fa)) (q (w 0x265c29089130a3a 0x264c3c787a504ce 0x254206fc00101be 0x2d52133c9db0c4a) (w 0xbce22a81d10dc2 0x13ee5a48b3b1401 0x253c179895b0e42 0x12e427782670b26)))) (q (q (q (w 0x164c2e984fa84cf 0xbce2ea82f289f7 0x18964c38651125d 0xec46c8e010f99) (w 0x12e41ce80171692 0x19462c983410e2a 0x352a352c5d51b25 0x194427d47cd8baa)) (q (w 0x2a6227dc3410e2a 0x3ec15a42918522 0x284c50042b58e2a 0x1ef46a18abd0fce) (w 0x164407680fd1bfa 0x1f46184891c8ca3 0x26323f3c1e71d29 0x352411c483381be))) (q (q (w 0x93c12584350d9e 0x4dc00580770436 0xe6c3d882670276 0xa5411c42678252) (w 0x1b3e127824b086b 0x4ec367821b1465 0x28cc4a3483d928e 0x20f43188e370436)) (q (w 0x1c943c6873502b6 0xbcc34d80df04ce 0x20cc1a084b90b26 0x244c04587150252) (w 0x265a133c08b0612 0x58a179c30909f6 0x21bc071884717a6 0xf5c25c88811492)))))) (q (q (q (q (q (w 0xc43f188f889f7 0x69407180d11b1a 0xc4374882481a3 0x13c42098759157a) (w 0x284444c884711ba 0x288442e8863155e 0x12e40f384fb01a2 0x24bc18485930476)) (q (w 0x1f4c1da83b71a82 0x22c38a834107ae 0x3443e6894681a3 0x3462c984b907ae) (w 0x5d40b884cf1b8d 0xbbe0f381bd05de 0x4c439d8f071bfd 0x11545aa8b4b110e))) (q (q (w 0x251c2ea81d11782 0x1df43bd877f05de 0x24bc068898f1a92 0x26444c3848d1a82) (w 0xbc425c84ef09a2 0x1e342c983410e2a 0x22c17987251772 0x1a94177894681a3)) (q (w 0x1df43bd877f125e 0x23746a488f514ce 0x1d644c78997130e 0x1b8439087231772) (w 0x13bc26880d10e2e 0x22c1a0871505e2 0xc2413389130b26 0x265434d808b1066)))) (q (q (q (w 0x99e28d898c81a3 0x15b2068c0df01a2 0x38da06fc2cd075a 0x30444c642ef8c62) (w 0x115606882f38d36 0xb341d681f70341 0x13ee1788ba0899f 0x162c54c456d922a)) (q (w 0xcc463346a58b3a 0x1f4e06889848ef7 0xbbe10d82ef0d9d 0x1b3e2468be313e5) (w 0x1ce432b86b90ea9 0x58c5f488048fc7 0x296434a883e900b 0x73c0998b3f1bf2))) (q (q (w 0x2fa4402894b1cd2 0x209639c85930972 0x1ce432b86b91699 0xbba419c5930972) (w 0x4ec09b800b00ee 0x26e2177c4ef129e 0x2fa450a88eb0fc6 0x21ac43881c5091a)) (q (w 0x28046888a5501c6 0x164c25c82ef17ee 0x264438a89130252 0x1a6c3e987910f4e) (w 0x53a177c08b08aa 0x124c402414f8f22 0x295407181c5091a 0x164c25c8bf71a22))))) (q (q (q (q (w 0x28a434686568fc7 0x3af43fc88851a92 0x1fe62c9860b0802 0x28a444388330c29) (w 0x12e426d885d14ba 0x38c31248058b26 0x39b4412483381f6 0x3b407d80fd1066)) (q (w 0x1f8c3fc880501c6 0x353c36147e38e2a 0x53c3f189968ff3 0x1f4c3d387910116) (w 0xbbc48984550d36 0x1a6c3e987a71322 0x1ba4233414f932a 0x22741eb89f305df))) (q (q (w 0x2012233c68f0ba6 0x124c30e47e38ba6 0x1f8c4cb480583be 0x265407a87151322) (w 0x1f4c3c887a7029e 0x53e34d84550116 0x1c8422ac95d1309 0x53e068869b029e)) (q (w 0xbca3e9c7a91319 0x346068814f0a36 0x53e26d8a5f0c29 0x265a179c723131d) (w 0x1c9c05c48258f1a 0x20ce10682f68173 0x10ac2d8809d099d 0x7dc53f84790c0e)))) (q (q (q (w 0xb3416b83a901be 0x7ec74a83690562 0x11e618489a481bf 0x1972267c46d085d) (w 0xd420643fb87f6 0x5a2d8c651082a 0x1e6c4c6465185ea 0x20f6068869b0cbb)) (q (w 0x1a6c41e85d31799 0x78c5af483f81a2 0x3af42c181b29093 0x7bc6c686251466) (w 0x244c497894700fa 0x5c4c8884911f2 0x34434d879905ea 0x22c07d80e3107a))) (q (q (w 0x20fc5008a11110a 0x13542d8484b8e42 0x2fa44cc848d1d7a 0x24544d189311d96) (w 0x284442388851096 0x1e643ce8a0110de 0x20fc41e80d10d36 0x22c07d80e30e42)) (q (w 0x251c6c688f88b63 0x2214424812901c6 0x380401d84f11422 0x194420384b90e42) (w 0x1a6c3cc82f11322 0x22c41f883d01a2 0x1a6c3ce89850b62 0x39f434d45b181a2))))))) (q (q (q (q (q (q (w 0x1214148484781a2 0x321419e81b10eee 0x74400b837d1056 0x4340d942918e42) (w 0x263a0d9c07d1466 0x261c233848d011a 0x23e42ba81b30706 0xa44489892f128e)) (q (w 0x34434d88471092 0x16142c885950b06 0x21cc3f8883d17ee 0x2844442886f116e) (w 0x13741d9887111d6 0x20fc500886b14ba 0x22c38a84b90e42 0x1a6c3ce89850b62))) (q (q (w 0x19f4128408d81a2 0x186c6348485101a 0x164469d88851162 0x6241c3833d0666) (w 0x12e40e8801706fa 0x3443a8808b0e2a 0x946390883f107a 0x124c15e80ff1091)) (q (w 0x62401d81d681ff 0xf4c65a8b070196 0x23e4029800b03c6 0x12e46c681630c8a) (w 0x12343f3883f0e2a 0x24bc0f38383130e 0x9444a3808b056a 0x32e41e869b0252)))) (q (q (q (w 0x35245f683f51bd1 0x57c0058233049a 0x263c73c80cb0202 0x1f9c1c1898708ce) (w 0x244c497894703ce 0x12e415a899104a2 0x1a6c3cc87850116 0x16c4390883d01a2)) (q (w 0x1e744c2808d0252 0x1e144cb80d10d36 0x22c184869b01a2 0x23451a80d0811b) (w 0xbbc278408d8d36 0x1c8434783d715fe 0x1b0c5b9861a8197 0x11dc23d839681a3))) (q (q (w 0x2bbc5f642518d56 0x1ad415082a5054e 0xbbe785895e8523 0x25ca199ca8512e5) (w 0x944148433d86c6 0xe0e25488f88523 0x160c3b18e4b09ad 0xe5e3918e50870f)) (q (w 0x1a6a1e9c6611321 0x28d44c94467946a 0x12a609484f488ef 0x28cc2bac06f02c5) (w 0x39bc74345b18016 0x185424588590d7a 0xec5088a29110e 0x103c5fb885d14ba))))) (q (q (q (q (w 0x1c5425c80fb168a 0x103e2ca85d30e42 0x1aae1e282230c75 0x257a3f3c04b0cb1) (w 0x2a1c126483d861e 0x211e10c82f8907f 0xf845438b7f0491 0x212e3188e3b0432)) (q (w 0x214e4af866d1939 0x21664b4866d13b9 0x214e23b885308cd 0x216e1e2821b1b79) (w 0x344206fc13b01bd 0x73c31a81291bc2 0x1bd447c841f00a2 0x251c67286b508f6))) (q (q (w 0x12d432c82d70582 0xfbc1198c2301be 0x1e8c3d084ef1b9e 0x14604186310f16) (w 0x21ac2c1876315d5 0x4a406d88bf033e 0x13bc26881011c8a 0x2a06fc70d0972)) (q (w 0x174c06f885b00a2 0x18c43d1871d0972 0x2634207892f03f6 0x1d4464f89870f46) (w 0x1e2c4cb8973146a 0x214c23b89131096 0x103c488405188ce 0x2484493891d1216)))) (q (q (q (w 0x25dc207893281bf 0x20c4d989af1372 0xd8c5bf824d01be 0xd9c1d6835706d2) (w 0x119c429898f00a2 0x1463c587a30f42 0x327206fc8870c29 0x119c23b80510cd6)) (q (w 0x432f8c9e80a3 0x146028875108ee 0x25ca1abc6650001 0x212c4fb43678622) (w 0xd9c028440f92be 0xc64207446788ee 0x11dc000805108ce 0x8641d240518f42))) (q (q (w 0x1460288984874b 0x2f22207c3bf165d 0x74c49c42cb8596 0x119e0b88a7e83a7) (w 0x352218ec3930639 0x35244c742918522 0x1421c9c68d0d1e 0x1b6c66f46f5969e)) (q (w 0x25ca429ccd90ec7 0x1c8c62046f58dea 0x22ec1d08b1a90e7 0x33e24680f7019e) (w 0x2e4a447c6911d51 0x15fc0c14893821a 0xfd61fa86588aff 0x2cc05782a707f5)))))) (q (q (q (q (q (w 0x226e0128c7887f7 0x2fd213fc45104fd 0x6144c048a18a92 0x22f63908e6e9177) (w 0x3382488c5471d31 0x1c2c5a049698e32 0x269e3898e0a9303 0x34624e6c65f1899)) (q (w 0x1c7c50f4a138e16 0x28863898be0943f 0x1042527c71f1d8d 0x1c4c2f64411909e) (w 0x29562ed8d788bdb 0x37fa415c1d11055 0x241a84a598e22 0x946353825086a3))) (q (q (w 0xfe21fdc29f07f5 0x12fc0c443f98d46 0x2276330889c8313 0x7da422c52b1089) (w 0x148c36741f783d6 0x32e33080ca8d9f 0x30c23b6c76f0ed9 0x7a40d9476f83d6)) (q (w 0x297e3908d3a8367 0x2a6a53fc8e31571 0x16f469f4a8186de 0x2a361b7811d060a) (w 0xd422c6c1e90b19 0x4041514351885a 0xfe615083f88547 0x29fa0c4c51b0311)))) (q (q (q (w 0x12e466c4a7f8e22 0x257c46380509523 0x2a9e18980509543 0x261c0288ded118d) (w 0x76c2ca88529563 0x2ab44c8892f0d1e 0x244c2b387350f32 0x14425c85d3154e)) (q (w 0x2ac44c789870e42 0x257c5e686f51e16 0x16541c988528deb 0x2a9e2e9898c90a7) (w 0xae44c68393019d 0x1e6455389910cde 0x2772553c0511d2e 0x257a4eec66f0cd2))) (q (q (w 0x1bd65e686f5154e 0x2a9e4b9830900a1 0x2ac60f38a3302d5 0x137459384a71a89) (w 0x23ac52e8afb14ce 0x251c69488e511ce 0x263c4c881ed1562 0x2ee42b380830f32)) (q (w 0x261c489892f1bda 0x2a9c02884b9056a 0x1e6c4c689730e2a 0x18ba0f6cbcd0dea) (w 0x2a044fe800b00e2 0x214c49744a786de 0x174c39084b9094e 0x263402881e11cfa))))) (q (q (q (q (w 0x129e3cd8bcd130e 0x129c4c386f31225 0x15aa0f6c6f503da 0xf4c73c44a78f36) (w 0x23425388538f32 0x52420084ef09a2 0x2754148894693fb 0x282c4248d450252)) (q (w 0x217452e8a11110e 0x1dac390839b09de 0x26444c6848d0ba6 0x186c1d187768523) (w 0x22dc44288eb0d8e 0x19cc4378a1110e2 0xecc2028d4d16ae 0x12344c7829109ba))) (q (q (w 0xad433083930ba6 0x25cc4c8898d0e2a 0x13bc268856b0f32 0x14442984010972) (w 0x2344fe88531816 0xad637a81ed179a 0x200439a815f094d 0x57e31782191026)) (q (w 0x1bd40f68401056a 0x1e6c13384ef09a2 0x22a434e41ed9326 0x311c4b642b59c26) (w 0x10160ba81bc8747 0x129e0ed81e11215 0x2a84290851b1239 0x355439089e08a43)))) (q (q (q (w 0x186c4428a1109ea 0x1a7625c84ef129e 0x7140fc8b6f1a21 0x1fc0b4816d0252) (w 0x198c34780ff11f2 0x12e44af898f1322 0x38c4cb85d305e6 0x1443cc8ded0ace)) (q (w 0x99c29081ed131a 0x146c28e89ae80ff 0x19bc15c80ce81ff 0x174c4c389910726) (w 0x1e644af80ff00a2 0x1fe03f898d132e 0x275c28d8c5100a1 0x1fe3c2807f12da))) (q (q (w 0x33e3028395020d 0x1441cd807f0745 0x59a03fc98d0a36 0x3ec49741079466) (w 0x1fa1d1c97304cf 0x101c0f6407f9d2e 0x7e43f5869c8a43 0x26341d186251322)) (q (w 0x1e146f6840101f6 0x4a45f481c50f32 0x38c03f808302d2 0x25cc290856703da) (w 0x2e234ec9870c4b 0xe1c0f381350c8a 0x18c41d18291128e 0x148407184b909de))))))))) (q (q (q (q (q (q (q (q (w 0x3ec312805100fe 0x1e645e6871503da 0x263209ac98f0d3a 0x7b402881350ca2) (w 0x1a743cc83d3179a 0x1e6c4b9807f011a 0x4d428d865c826b 0x7b407180f2826b)) (q (w 0x57a079c07f026a 0x1fc26884ef0de6 0x1fe4c980f3026a 0x247a079cb150669) (w 0x25aa09ac90f0cce 0x27820afc65f0cce 0x2a0f6c9710cce 0x27bc028429187de))) (q (q (w 0x16021c3c07f0a3e 0x2254028417b82f6 0x13c21d1c07f0a3e 0x203c3f943d38c86) (w 0xe1c03f851f00a2 0x197c4d840518746 0x131c541407f9366 0x9c27643878212)) (q (w 0x68a1d1c3cd16da 0x2bc2290c0910236 0x11ac06346258c62 0x10ba328c0ad0382) (w 0x109232ec5ad0b72 0x1e744c9469d893e 0x266a379cba10d8f 0x86c5b646f58616)))) (q (q (q (w 0x1cfc2bb47eb8c62 0x202a2bbc5dd097e 0x1bca19bc3370692 0xd9e489834986ce) (w 0xa4a379c10915e9 0x19ac361428d851a 0x1cfe29688e08527 0x11e2400c3c7085d)) (q (w 0x10ac30444798622 0x1c0c20746098852 0x177425f84f49093 0x1ef4099889690a7) (w 0x1dc460984f08267 0x133e21f84ce90e3 0x26344c9889502ad 0x22a42af8ad49153))) (q (q (w 0x187c0e048a986ce 0xf046ea8ad28c3f 0x131427248e18cfe 0x20c56645ad8b5a) (w 0x6e457681c0921f 0x26ba328c0ab0ca2 0x14a448b496b8a52 0x1574539496d8a5a)) (q (w 0x1fe702807e92e3 0x26c24fec0d50241 0x26ce4ee89b30cc6 0x247a4b5c52512d5) (w 0x24ba4eec93b03aa 0x166430e4a0b83aa 0x131c1384a73890e 0x157465984e702ca))))) (q (q (q (q (w 0x16f46598a3302cb 0x9ec67f4a838222 0x76447740c5818a 0x21f405d427b9216) (w 0x257c3988c528177 0x12a625b84a890fb 0x32e44e86eb0195 0x2276758855d1d01)) (q (w 0x2a861e0855d09c9 0x4ca553c11709d5 0x16a2098c8970262 0x12a40b24133902a) (w 0x58a0b2c55d09ce 0x166430a44a980ce 0x1a3436c45a98916 0x5960888164902b))) (q (q (w 0x327a558c3c1191d 0x2b0e3a88ab98d6e 0x30944cb4acd93de 0x21c2577c5d315db) (w 0x1b7c4428a111452 0x1c74689861b0db6 0x251a438c48d0a4a 0x7640e48c711c72)) (q (w 0x263c005823510e2 0x32c10f822304ba 0x2a1438282e905d6 0x3ac44978997060a) (w 0x14943c5899106c6 0x45c4f78aef159a 0x29dc5694871951a 0x3ac44388707130e)))) (q (q (q (w 0x21f408b8c4706c6 0x244c4af873100a2 0x256a438c95f0632 0xec243ec9430392) (w 0xb5c03e865117f6 0x5ac08a8a328ca3 0x7240418e0d128e 0x714497898714ee)) (q (w 0x252c0b2892893df 0x24bc541898682cb 0x6ce0d98d8c9253 0xac4126823117f5) (w 0x8cc06d81468563 0x263c03e84b502c6 0x7140d281cf11f2 0x29841e08ddc94ef))) (q (q (w 0x3772541c7a11332 0x2902542c3c10aba 0x37640418cb31462 0x7da518c9330aba) (w 0x68c0cf86f30132 0x28c408883690c8a 0x11fc542409982ca 0x160c2de86151266)) (q (w 0x16b424e842e82cb 0xf042ae8a850946 0x27ba24ec93311e2 0x261a518c051030a) (w 0x73c24e81111562 0x261451881650132 0x1e844bf4099838a 0x3444b41659c4e)))))) (q (q (q (q (q (w 0x297a006c1291466 0xddc51f8a0704be 0x117c404800d0ca2 0x307447c89471df2) (w 0x28a450884ef0ea2 0x25140d988f6801b 0x25d20d9c5bd151a 0x97e35b880f02ca)) (q (w 0x2644689870f12e5 0x2614438871d1c4e 0x203c44a449d9586 0x53224ec871093a) (w 0x2c0c18045085a 0x58c1d880db064e 0x148403e82d70f42 0x24b447b85bd033e))) (q (q (w 0x25e405d8d7d12ea 0x182c0d281c9039e 0x5944d1414d838a 0x1f416b82b082cb) (w 0x2ec3b7892c8563 0xac447b81d912f2 0x25f431887eb07c2 0x25d43c589830196)) (q (w 0x53412f8165128a 0x2b0a05dc0510802 0x5964c8849d03a2 0x18840cf868d14ed) (w 0x26143c58369132e 0x44446883d107ae 0x594246892f0b7a 0x23044648a29116e)))) (q (q (q (w 0x7240a6870f0e66 0x1c7402884ef03a2 0x71420088710a4a 0x1624006414d893a) (w 0x71430581d90b52 0xd72006c48d0c2a 0x251c0fb864504ae 0x24bc0888369033e)) (q (w 0x123430a8583001a 0x232c53389851936 0x1c7438787331182 0x12740e288710a4a) (w 0x389c4c2400d829a 0x21c4292800d0176 0x6cc497400d893a 0x76c0f1830b12f2))) (q (q (w 0x14424e814d001a 0x389c4cc400d90e2 0x2a144c340bb92ee 0x5963178972829b) (w 0x3443880bb0106 0x186c23f814c8367 0x1c3c39988cb14ce 0x21c4292871d0366)) (q (w 0x18bc44a414d801a 0x21c40a689870106 0x4444f7414d801a 0x252a0d9c1c51c1a) (w 0x7140e881db1252 0x2844533809883ef 0x1c3c39988c11196 0x5340d981f70176))))) (q (q (q (q (w 0x149438e8051001a 0x441dd400d90e2 0x251a04cc413081a 0x53600680bb8baa) (w 0xf3414d82e70015 0xe5437d8b170f06 0x8646eb80f30602 0x2e043a18973152a)) (q (w 0x17244388051029a 0x342e98997001a 0x3ce0408200801b 0x107a006c00d1225) (w 0xc44006414d8782 0xc5c4c241b392e6 0x97e006878b03ef 0x14945af80f311f1))) (q (q (w 0x3ce7598987130a 0x2adc52d86db0e65 0x3cc44288891452 0x21c4292871d132e) (w 0xc5c12f8c9d0366 0xc5c57640f3801a 0x3ce00680f30ba6 0x263c0d9884b10e1)) (q (w 0x3ce00681f701e6 0xb5c005858d1b55 0x23e42de85210de6 0x26144978f19128e) (w 0x7540f081c510e2 0x3407981df0396 0x12842d6842e801b 0x266454183c10936)))) (q (q (q (w 0x27d43d0891514c2 0x34332887100a2 0xf04148842081e7 0x1fac2ae80831bb2) (w 0x326c335898f130e 0x3cc1b3800d10e2 0x261a079c349130a 0x3ca0d9c9910cd6)) (q (w 0xf0478e40f3912a 0x21c44078219122e 0x2b0a12fc00d0cca 0x97e079825f062e) (w 0x21c4423880f123d 0x2b0c18b825f01e6 0x247c32f892084bf 0x19ac1e089868523))) (q (q (w 0x97c4fb899116c2 0x36006887101e6 0x11a4217884912e1 0x20c54285ad0842) (w 0xa44079c3c10aba 0x19944dc425f80fe 0x197c4d042b193c2 0x344c643279346)) (q (w 0x106a1aece970693 0x249a1ddc4250086 0x179c42843e1952e 0xf5c7278eb4893b) (w 0x16260ab83488a43 0xadc40386791399 0xe411580370ff6 0xf5c22f8aa90c9a))))))) (q (q (q (q (q (q (w 0x1a3c45e88990e3a 0xe61bd83791452 0x2472115c30b0b11 0x19943cf89af01e6) (w 0x1de41cb425f84be 0xde65f58396856f 0x15641f08e1f1305 0x86470e8a4686f7)) (q (w 0xe21f0c977151e 0xe5c36e8733118a 0x1a3c294871d1132 0x3c241cf862a8073) (w 0x1a3c01c88b11b82 0x14a406585e70b92 0x226451482b68073 0xde463042b78d1e))) (q (q (w 0x230439986db0dba 0x26443478039056e 0x1e241bd83e10a52 0x1442ac80f30b12) (w 0x97c115823b0e3a 0xd243cf85b5001a 0x1e8c50e403986ba 0x162201cc3490072)) (q (w 0xe64c78039062e 0x3601c800d1151 0x2c400823307e9 0x341437c84c7098a) (w 0x45c3f5863115fa 0xd242c487f30ab2 0x3601c835d001a 0xe64eb85231369)))) (q (q (q (w 0x3ce50888990a41 0x8ae0ed81e311e1 0x245a11dc8c712bd 0x2eb212fc5230a4e) (w 0x16fa15bc16d1a6a 0x152428643498afa 0x1e4772435d8bea 0x130c2a0850c86f3)) (q (w 0xe7e3508c1886f7 0x2a1f0c80109c9 0xd345aa43f599a6 0x162633780f68a43) (w 0x2c422c6c43b0cf5 0x2ad44b945a98dee 0x18861f2850c8b6b 0xaa315c7191a11))) (q (q (w 0x2742317c63904ee 0x152431046518e32 0xe043eb46218be6 0x34e4381850c8cf3) (w 0x11a4217467b8c76 0xd76396835c8d43 0x1b763ad86db0eb9 0x1d0e2eb86950eed)) (q (w 0x37ba3adc6611d25 0x233a353c6a707e2 0x1c1c6c8475d8a7a 0x1e7e1118e5c8ef3) (w 0x1432407c11d1ac9 0x2622423c6fb0e0e 0x32a424c98b00a2 0xd0400b484b8ba6))))) (q (q (q (q (w 0x214639d882c802f 0x21c62cd8c8b1a59 0x212a428c73d10a1 0x1774439484b8a46) (w 0x7c58944bf897e 0x15446cf83f490e7 0x22561f5872f14d6 0x2eea44bc5531749)) (q (w 0x22a61eb848d0a46 0x17aa02cc43900b1 0x3b477745eb949a 0x231656784da917b) (w 0x25a22ecc5d90c29 0x19d450248c7948a 0x51428b48cf876a 0x222436d8cf091a3))) (q (q (w 0x1b6e38c861719be 0x32247bc5b709d9 0x10fe1e7844b087e 0x203a462c70d1189) (w 0x162c3ac480f8b6e 0x233e2ce88ce9253 0x196432982a10d69 0x25162c98614925b)) (q (w 0x312a4b8c55b09c9 0x172c30a4975844e 0x156447b4977891a 0x1b8437584f691ef) (w 0x14438889e889ef 0x135c594875a92fb 0x2c424bfc4b90a3a 0xd3c3ab498395be)))) (q (q (q (w 0x13a24e6c80d105a 0x1bc443049d1822a 0x1c443df82f70dda 0x1442c989ec8ddb) (w 0x1c043af82fe8f7f 0x15c39180f28ebf 0x1a456040f380ba 0xe7e1f8839e90c3)) (q (w 0x2fa4f6c3c11b01 0x2b4a237c0c908de 0x175445449ed93da 0x1c5c665883093df) (w 0x1f9e3f3823693eb 0x281e2dd85af085d 0x3352518c57d0305 0x19dc36e4a45898e))) (q (q (w 0x166c72c4a47869e 0x79c1514a4d8e16 0x6741b981a28547 0x29360ec8a4c86e7) (w 0x250a1e1c3c313a1 0x16bc27349d18222 0x23de08888f694bf 0x208c212849f1625)) (q (w 0xd8c6e1449f878a 0x18c436083249047 0x9c06c800a864b 0x29863cd899481b3) (w 0x29de0b5806d1d2d 0x5b4273801f1761 0x7f42db88f71a6a 0x226c228863e8b6f)))))) (q (q (q (q (q (w 0x10b42e244518142 0x174c65d489b8852 0x2a0e06a8e2491ef 0x160c2cd897909cd) (w 0xa9c05b497989a2 0x2a1609e816a816f 0x33740a181410015 0x2a5e0028120951f)) (q (w 0x21ca422c2bd1089 0x86c31c863b0892 0x164c3888a9090e7 0x164c58f86149523) (w 0x12343614aa98e22 0x19bc15986ca9563 0x293629c8a4c8567 0xe7a436c86d13fd))) (q (q (w 0x1a046a6439f8e5e 0x33bc6e283fc9583 0x2de23d80b69587 0x2b3626185470a19) (w 0x2b62462cd071189 0x72436d4acf8926 0x2ac06246db8bb6 0x2902062c2c703ea)) (q (w 0x72c30d41f5827a 0xa8432c4ad98bb6 0x1ad439783eb0c62 0x117420646af8d5e) (w 0x1dc62eb84810ee2 0x103420a803507c5 0x175c240861487c7 0x1d540f2896895bf)))) (q (q (q (w 0x230418d8a151452 0x1ccc6018c1b1186 0x238a0f2c7190e72 0x1ad425a47718ee2) (w 0x2bb61fb8d7e91c7 0x53603883e90299 0x322577c1151851 0x398257ac20305ba)) (q (w 0x362a57ec7190bb6 0x2caa585cd991ab6 0x2454b417782ee 0x2c5e3858eac952f) (w 0x148258cc48119d5 0x148639c859b0e26 0x141e28085070f05 0x1ad258dce7b09cd))) (q (q (w 0x7c47224b1f854a 0x9422583ce9657 0x31941c48efe804b 0x2a8c328438983d2) (w 0x2cbe0ed8e148ca3 0x13cc27886ef0bbd 0x2bca59dc8991422 0x2db400544cd899a)) (q (w 0xf2c31e4af3965a 0x14fc4d64b2d8446 0x1cfe39f89cf12da 0x2a5a4b6c0250c79) (w 0x131427484e50b5e 0x12ec2c5884c935b 0xde62ae8378909b 0x181a0d5c31b0355))))) (q (q (q (q (w 0x213a303c4290856 0x35f443a86550462 0x18c410c881b1026 0x12a609d84a89683) (w 0x38a25a7c3fd0a25 0x285402c8981086e 0x1ccc4658b5d1186 0x33825a8c70b0e32)) (q (w 0x25f25afcd51051e 0x1cc4328497d8e1a 0x57e0af88588ca3 0xc9201cc96b0071) (w 0xbb40bb43258c82 0x1cfe0a4873e82ef 0x191242cc1f91125 0x47c3cf464583e2))) (q (q (w 0x224e3898ecc8f3f 0x19424b5c7111d41 0x146c548465193ea 0x4b628d812c93eb) (w 0x3ca24fc07b093d 0x158c21140f380c6 0x8644b94a918106 0x7cc24a896696e3)) (q (w 0x21d224ac5631d2e 0x2d0440d86a3068a 0x19ac4c789910c62 0x25cc4c38b710cca) (w 0xd161cd830b09a2 0x216e549885b0015 0x216c11c86bf13ed 0x864125824f052a)))) (q (q (q (w 0x265c74b80831bae 0x12544978947047a 0xc2c4ca897300ca 0x40288e97068a) (w 0x1eac14840658fe6 0xa4671d835f16fe 0x93c1488041102d 0x38ec10c8a870492)) (q (w 0x19474b8001122a 0x2dfc3d589f68523 0x93c020881706be 0x86471d8a870492) (w 0xa4400081f71d2e 0x1944c242918b6a 0x261c332898e80cb 0x12563d581b2868b))) (q (q (w 0x27dc12d849911c5 0x3014026883f1522 0x127c745800b0f2e 0x1eac04185631ce2) (w 0xa440328207092a 0x19600080511d2e 0xdca100c0830401 0x2b02148cdb1114e)) (q (w 0xf4c6704495877e 0x2d8410c87ee87a7 0x16944c044998c62 0x1ce4385882d139a) (w 0x127e3e0887b084e 0x158e4df866712c9 0x13d22dac25710bd 0x337c473814b15f6)))))))) (q (q (q (q (q (q (w 0x174c390868f14b6 0x121c769414b8a4e 0x266c032899c89eb 0x44c72646bf934a) (w 0x1ae422c88ae8f83 0x25a430a8bff051e 0xf1431d47ef9806 0x1cbc3188a64902f)) (q (w 0xd5404981a090b7 0x36520d0c38d147e 0x36e242fc72d0bea 0xa9435848758212) (w 0x50c1f981c108fa 0x116c22e8968854b 0x116422b896888b7 0xa2c147864c88b3))) (q (q (w 0x1ac60f384048517 0x21ee26285ab1ac5 0x86471d8a870491 0x238e0718b9c914f) (w 0x8dc21480050255 0xf6211bc631125a 0xdca4b2c411043e 0x353431c8025042a)) (q (w 0xaa2148c6310522 0x12611a84b50092 0x38721b9c6070381 0x181e08b8aef003a) (w 0x75a254c1ef0951 0x136426d84bb097a 0x4fc2a88dda83af 0x4e42658c0092cf)))) (q (q (q (w 0x167424b49698a9a 0x61c0f244978b16 0x161c2bb86171836 0x14944658a67156e) (w 0x73c30e41878ba6 0xc7c36441e58926 0x22dc4658a670c2a 0x223c1cb431f9192)) (q (w 0x15de1018ada872f 0x17022c5c7211ded 0x16760b588b91d16 0xdc21e4c3c909d9) (w 0x17061be81d10bb6 0x16fa227c44f0335 0x2bc22dfc429085a 0x26963818d81003a))) (q (q (w 0x22124e6c6eb1639 0x2d643c140f381e6 0x6ac3ac46b38d66 0x299639c870b1302) (w 0x1234548c59b1ad9 0x2b0634685889527 0x1c3438d85351a05 0xa14144864c95b7)) (q (w 0x185421b875495df 0x172476744378b2e 0x2c7664a8a9895e3 0x8e2159c6770565) (w 0x17420a4b418082 0x2e06395870896e7 0x1b163ab82610d89 0x3b12075c0eb1039))))) (q (q (q (q (w 0x310c40c4b8588ea 0x12b423583509713 0x19c06380bf088a 0x40c17f4351814e) (w 0xba417f446b85d6 0x31c22280a09723 0x111612b82c7052e 0x25ca5c9c81912e5)) (q (w 0x10e45ba4b9b9c76 0x28fc40c8c3c96eb 0x18c469e438d871a 0x200c6f383049033) (w 0x2eb62ca89c4973b 0x2dda5d8c2ed184d 0x1dcc2308a990fae 0xabc5bb47d793fe))) (q (q (w 0x1ae406f42af9532 0x164c26d8b4d14ba 0x1c74294873281bf 0x2f0609f8aec9777) (w 0xd345a286eb1641 0x18744438a5d0e22 0x1bc6904bc58b26 0x26425e9c22d1793)) (q (w 0x164c26d4bd58f4e 0xc9634f832497b3 0x27d211cc29d0471 0xec40e429d8ba6) (w 0xdc41a58339051e 0x37e468880ed01fa 0x1c8459f873911ee 0x12e438a85d3053a)))) (q (q (q (w 0x17e46e9434b8b26 0x259c005481d8e5a 0x2f6e1f4841a92cf 0x85c59586450459) (w 0x7c46164be1860a 0x15446164be38aa2 0x2f9e6b7864e97cb 0x25f5c5311a61)) (q (w 0x1c6c4e54bed82be 0xd3446249cb8e3a 0x1fbc0d3884c97eb 0x300c3a08617086e) (w 0x230451487390bb6 0x260413588cb14ce 0x1c3439988c3142a 0x69e2c985310e32))) (q (q (w 0x2a620ccc59b0331 0x2faa3a0c37f0702 0x10dc3f7484d8e1a 0x28545148a671302) (w 0x230c46088cb030e 0x306c399834f0676 0x1ce438587190a4a 0x87471541878b36)) (q (w 0x300c3bd8c1a843b 0x164c2cd89348ef7 0x14f429889188fdf 0x2ffe00d800a97ef) (w 0x21c12684171c91 0x10a442a892d1bd2 0x1ea43c88b11131a 0x18c456a8ba10f4e)))))) (q (q (q (q (q (w 0x21e489872705e2 0x2d4c4c4855f09c6 0x38c10c89730e26 0x105e4ca85191316) (w 0x138c4c4871116a5 0x239452e84171b7a 0x1ce439083931c62 0x26444ca898d132e)) (q (w 0x1e9c3ce87a90f22 0x2b5428c898b01c6 0x93c3698b12882f 0x112440d88490832) (w 0x18c46de863909c6 0x29644c44b1395aa 0x18dc47283b309c6 0x215434686cd1c62))) (q (q (w 0x20944c687390e42 0x2b5428c86310f4a 0xc24605898c9803 0x138c4c486ed0b26) (w 0x30261a0851901c6 0x24b409280091d35 0x164c4c6878f0aca 0x1c9c07189890dda)) (q (w 0x25cc56a85190c62 0x242af80868013 0x30046048b110852 0x262c31889950682) (w 0x83420b898515aa 0x2c4c10c8973004e 0x21242af83668013 0x2b5458982190012)))) (q (q (q (w 0x1e9c3c886b48013 0x18e41e3868a810f 0x262a092c6311b7a 0x11ec5d944178cae) (w 0x95e12b8ce50d6a 0x1e9436688551319 0x2d9406146b58c62 0x82c6f582df0016)) (q (w 0x9745ce8a9d0142 0x10a4236847b04a2 0x196449682a11922 0x4a43758b2707a2) (w 0x28445148a6f1c62 0x186c1be8885128e 0x265c39085d31b9a 0x7843c28a8d0f3e))) (q (q (w 0x182c28c87270736 0x123448988550d1a 0xd9c71087991322 0x2b542af85451316) (w 0x54a050ca350c62 0x261c05088490aa6 0x372c11d415395aa 0x28442485530c62)) (q (w 0x1e744c28ad5130e 0x153c42440a182a6 0x152c42441538ab6 0x54c050898d0aae) (w 0x12645cf40a195aa 0x18c43d48873130a 0x244c2ab85610142 0xbbc56a898d0aca))))) (q (q (q (q (w 0x105a105c98d0f4a 0x244c52c896111ca 0x8644b983090682 0x261431b86390766) (w 0x390c4cb87a70d9a 0x2844ca8ad50a32 0x18c410588550d1a 0x221c711829084a3)) (q (w 0xecc1e78a59088e 0xa4216fc4990b26 0x19cc2268a17038a 0x24bc16f8d4d1622) (w 0x12344b98d410682 0x262c00489870932 0x1c4428c89611bda 0x21cc10589950b26))) (q (q (w 0x264431880a115aa 0xa464c2898904a2 0x18c45b087c70931 0x28a432b899685bf) (w 0x2d4c4c2885d0f22 0x244c203898b0612 0x1c4428c85670a9e 0x154c203441792e6)) (q (w 0x20fc0298e4916d6 0x24b412d823107a2 0x14643938791010e 0x26444c3848d0b26) (w 0x105c1e784290766 0x82c42a868d05be 0x94456a8873132a 0x96e31880a11312)))) (q (q (w 0x25cc4c282911bf5 0x18c4128887305be 0xa4656a80a11312 0x262c30e85091669) (w 0x174c1538a67128e 0x2c7c46e85c90bb6 0x1d5450c8087125a 0x2c4439c86730852)) (q (w 0x1e4412d89971a9a 0x105c4c3848d0522 0x944439899105be 0x1c9c4c487110b26) (w 0x2844ca8ad50a32 0x18c410588550d1a 0x10f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,220453289377796),(3,117658348609669),(4,1121523315170943125),(6,139102516093015),(11,4686035998006323879967),(12,7464404635824395861757095815282751),(16,66800826099900788803485832),(18,116561655931021),(21,1062973768954380456),(27,2140029502325107515398),(28,1117015866312695895),(36,8781690615065086386311),(40,16979255381),(42,17114341500),(44,99135754550050072937701446),(47,812122821762932697843678519313),(50,123703179010133),(53,8892303531561723240583),(63,1080990367828877417),(67,136904701542569),(68,136905708282009),(69,761165517469425716),(70,761165517536550997),(71,15089778950056423038980),(74,72845344589573134576918664),(76,6653432566578523140756518742859846),(80,16980582631),(82,869283245211238424),(90,549707643026093256057979797638),(91,131402243891334),(92,75264155684703896891342982),(93,86867928932439),(98,515044718680813029445344657553),(101,38387564200847579227545673),(103,9408965512752537133215),(104,2292184664666116030829683314130976),(108,98417364869254),(110,1843241),(111,170161456540444273722491937936570172719124),(114,2515249074903823188992562502352900),(115,1842018978516606982),(116,16711852118),(117,210467337800197687965095346180),(119,954848886466486293),(121,874017103607259134218628964361),(123,111225344864159682557190192),(127,1008916273667170389),(131,7969714103204348854404),(146,9298240004068071538852),(149,76171182090807096301387908),(150,1062190940680720776838831611925),(151,132504910110884),(152,8052963399303364421297108674666500),(153,37480131907821365579317276),(154,8486258962214796730392),(165,21103969166862767283573406774688161813),(166,7859249837935705792647),(167,2352999702804366491168061698736148),(169,139104932798665),(171,16980385856),(175,1080990365681393769),(178,139099563425844),(187,968376734893375635),(189,75566055071195379099197599),(195,21104030033898921098614673870168686621),(196,35062427847049946270531604),(200,435803256654214220941869826184),(201,17114603584),(204,314474553190431069633096441885),(208,544751955003740626332433989777),(211,314474553374930040517063843871),(213,32945590051500394952376348),(214,16712081532),(217,131954818097257),(233,8264843959344669401113),(235,6896306495139223013308140112478214),(242,106389641527147773028458513),(246,9371981909726180876393),(250,7969961819875954598024),(251,12885893145),(255,7121298999746992775313),(256,905329640121639065),(258,716158662683582613),(261,16711999584),(264,869294245563105428),(270,846776247359053957),(272,129755526832261),(276,761192459464155268),(277,702640713217089569),(278,716156463525970052),(283,5152356035465117503244301392986280),(284,126456656355462),(285,11275534401),(286,38388006850642804872568861),(287,12953043056),(297,1432213955031851038),(298,213858904293420),(299,628946084324486453285314863249),(303,900803494868099159),(307,85767611654165),(308,869283249036443676),(312,905307647540011140),(317,5756068777312087449624),(319,130302598054029),(323,14093884496544902029359),(325,108203214755541697383882799),(326,69791933985249925317984317072556285966),(329,111225640025578960065265737),(331,7047444454062500708488),(334,38388006895679902000087060),(337,8191345248066774179987),(338,345766766297050945559740203866483701432455),(343,269898132273188613892830797868),(344,9371981927318366920809),(345,111225787599515054718165033),(346,2271904729128305565936462770585606),(347,7969880736940317376658),(356,132504104681649),(357,72845455265533977341075592),(371,6494042136800291659911),(375,1376352),(377,15436013655),(380,139104396042404),(390,10200981545),(398,140200551743647),(399,4204037599480646630904705795870343019765563440),(402,1148554810352263294),(403,8855473088856117289024),(404,812122821762973238486863757380),(405,16711868629),(409,135802303709236),(410,846776247426293908),(411,1819487788119474205),(414,139101174472756),(417,2576175540340142186356811485421599),(418,126457259958377),(420,9298167940976408625307),(421,314474552489414261887409233952),(424,39881383628527908515178591336019402887),(426,106115557081245),(427,544992185599828041),(430,9408852905719624179910),(435,16980017304),(438,8265145769249046364316),(440,2576168112700238546999185020272672),(441,5152286701150219508270539199398030),(444,959377231817392261),(445,9076811516241478590662),(449,123709085523984),(450,106115690905630),(451,1139529467276009619),(452,58337201659966613343051918),(453,140200686117036),(454,869299743590965396),(457,1121466133787828321),(459,487303126885849985666127102890798314111020),(462,38388006895679902000398401),(463,132506655056079),(465,1017934476562047109),(466,954873084783272105),(477,972891882211803271),(481,7969952822025367265413),(484,8117540287063461625989),(489,520008283728189317666372485627078737846354),(492,815247201072816281),(496,8117549295912521187534),(497,54504960150234700260387877024921362500),(506,7969930299079226704006),(508,596759340149382546285063635079),(509,609136323133382041685091147919),(513,9076883578784056729766),(514,67103463518288104782012566),(519,139103389196489),(520,9408654724793481027741),(523,616559731206235304823517618261),(531,224306412503116),(537,106389051208817216156344337),(538,126455716831366),(539,7708187196958725059795520710180941),(543,524947030216791854562606645380),(546,3914977999496187675971710406951044),(551,66800715545543184231907476),(552,774709306331340932),(554,16711139392),(556,14093884498194371059791),(557,14093884498194371043399),(559,124826276857160326758129737),(562,968384434159108228),(563,57429843203459589640183950),(565,103366240968851),(567,7637744768020833730696),(568,9076770979996205965462),(571,16979525696),(572,136352327180313),(586,132506654974153),(587,309518863286488021993932832784),(588,8523350635138126258308),(590,314473344264638476052802560022),(591,4237314471934856119136044651306018708541358126),(594,8117436686676624883865),(595,702645111263600673),(596,716156463324733575),(601,1080987069898621072),(602,130857387475110),(607,103367843513966311968006217),(614,9076816018189959184531),(615,131406270963909),(620,12544200349672429617172),(623,2352999702199755993894608833871892),(633,12617996333166656798742),(634,106389051190801168647921696),(635,12618126937555850543126),(636,108313439240333),(637,12885336089),(639,900799097895395409),(643,77078245444445487419154622),(647,999917878962077846),(650,1013428127551529110),(656,314474552489441284032781615133),(682,1085491219550249096),(689,8486457129394494054484),(694,105563317338165),(698,7416311777694326096007),(699,7969898769480768733329),(703,1004404982089474194),(708,111225344864155832655675433),(709,945889557857643573877366472783),(710,1639371844329447468),(718,65289410746611903988179080),(719,69521204585161854402232454),(723,1139510222534189209),(724,1135042911891194052),(726,1139531116745236676),(728,60754426109895166410244228),(730,1135012671898640540),(731,8302007727797335957652),(735,1135030266232471759),(736,314473646569853337156956200991),(737,1135030266232471708),(739,2454463750953809599533818548191264),(748,106389051208817216626221087),(751,7261830582517546880698291272876055),(754,59243416400319521383055493),(757,29017724957496355706208286),(758,14020088505352482988085),(759,38084668604606074516504606),(771,7969952806079227306117),(772,1008928926440464542),(783,68010084096022781824778382),(784,9076811512392852299977),(786,127007888842916),(789,13872523567109692366921),(791,1062973768954347661),(793,9335178526013210984613),(802,7121204408210355814535),(804,1116976278525190197),(807,972895731307806868),(808,76774759484807189300715639),(811,14093884498193632993367),(813,35062427820024499074736153),(814,139103053717710),(828,115457101795695841719476255),(829,8191327264457342091428),(830,4575283472122610548780),(836,14130642861308592717904),(845,136346421878869),(846,8302007723402242588808),(848,119860794851527),(850,37782363340203724858834988),(851,1148544913740849359),(853,124258304303237),(855,9372026984761090752713),(856,67103463518287554891948182),(857,5172623587974540044265836049186988),(858,136905372836071),(861,63474551769297054193658676232479154225),(863,9150598488138068787264),(864,136905774579814),(866,63145794036039534116643755205296193581),(867,16980123768),(871,279805582297442758076450619465),(877,2576165634402566604937207688192029),(878,1711436585126035516),(881,36573843412016810471006228),(883,1720444882952634419),(886,309512818362206001125912772628),(889,66498779238544706425299091),(890,954868682239672373),(900,1126035162276708530),(923,10201538601),(927,1117010368754556953),(928,38386715538020300621185055),(929,14093884491595690663998),(930,1139531116677685405),(931,9335160511064274591891),(935,217707194990636),(941,812122821726039217393512292420),(942,1117009262330716185),(943,139105066721428),(945,2576158208878172437911143644332064),(950,8377635460247557398709697350615090),(951,477901681024119830797096222852),(952,2341898636784074730485737110994914867697741227612937699332),(955,1720444884026638398),(956,972894631259168916),(957,32071195498580538706124423652719689816),(975,14295670917),(987,106389936675054051691593757),(988,213856219611140),(989,216055242866692),(990,218254266122244),(991,9371513496330056687701),(992,7969808684294551576709),(993,222652312633348),(994,224851335888900),(996,126035128795223068785541180),(997,2109610786955935926285395390889992),(998,2393564521407059343750802237300767),(999,3547445),(1000,1008889885857685557),(1001,16711688288),(1002,124255820685381),(1003,519972560685230351204896658078686977146924),(1004,3547409),(1005,15717068780756244143063044),(1006,107764287611028),(1007,1148554809681133743),(1008,92919001399433),(1009,2576175539736601658792478325252116),(1010,9371648620262064889941),(1011,9076838540037124849815),(1012,3350811),(1013,127007888580741),(1014,3547421),(1015,954848891298914397),(1016,3547423),(1017,10201538625),(1018,3252517),(1020,111229698309275175898185797),(1022,3252519),(1023,42374213577184149730500987348122329238),(1024,119861063303365),(1025,124807187701924),(1026,106389641527147773028409361),(1027,216060075294796),(1028,217709342736460),(1029,222105241501740),(1030,224854020571180),(1031,1013428127954018461),(1033,1112505669616312484),(1034,1085497266528452719),(1035,124258304163973),(1036,132506654777517),(1037,1017930077441392789),(1038,1148538315999994006),(1039,1121522759509000256),(1040,76171182090801048517583012),(1041,8855504620655411175605),(1042,16712081534),(1044,5111761499651504259858722649800861),(1045,314466089676631058707153936406),(1046,37783101318059662709833774),(1047,1143997876692066357),(1048,139653412757623),(1049,93093376058321316285399060),(1050,3252549),(1051,106390084249006641569308697),(1052,3252551),(1054,11275280437),(1058,314470925933311835586848563217),(1059,999917878962077875),(1060,16980295892),(1061,4685981958111478079561),(1062,299617156656100326264434589725),(1063,103915996954781),(1064,4612240023311276949550),(1065,103367843581520306378563606),(1066,1121527164602957921),(1067,1085491218744549509),(1068,8117414155484079988869),(1069,127008023060646),(1071,9408852906269715611783),(1072,1040428282288414855),(1074,124257968619629),(1076,99517748904069),(1078,2576175540340363448195508410384416),(1080,63140865388220205712173265938026971165),(1082,990910679572783251),(1083,99517144924307),(1084,959350843269857414),(1085,123709756711113),(1086,9371657643955940237345),(1088,103366958002694580072947734),(1089,117108257235078),(1094,17114800192),(1095,34156250045217882449068076),(1097,1711436585125765173),(1098,69823399128566814393819289),(1099,16711868569),(1100,3383655),(1101,1135030266232430748),(1102,7859218306690127929497),(1103,3481959),(1104,1040455223679312073),(1106,810733705034899477),(1107,106115020169382),(1108,279805582297442755326731616278),(1109,139642339319839),(1110,132505782591689),(1111,33854018585804027250196524),(1115,3481969),(1116,7969898751339095335045),(1117,725165861937610782),(1118,1787975784867209222),(1119,12618117933655130808342),(1122,309521583664725558138837106708),(1123,2576175541247943486331990578020440),(1127,7708157486397560836224291328073801),(1128,4990022472863264961729953019347078),(1130,38388006850642804537008153),(1131,106389641527147772021833753),(1133,7969952822025031950489),(1136,9335137987568781041812),(1137,720660062145798165),(1142,954848893111279751),(1146,37783433260371048564957213),(1147,2576175539736011340464121482543136),(1159,8892235973167320187033),(1160,968391028141875336),(1172,114852565098911131306205244),(1173,113260906135695),(1186,106390084249006641569767504),(1191,1144031963700273247),(1196,140202833281145),(1198,16711688318),(1201,1035937876733272169),(1202,9408654724792608596121),(1203,7933005263191407739012),(1204,1148541614467260563),(1205,1711436585126027349),(1206,8707881132868349755533),(1207,111225344837137533896097839),(1208,9187469457737461080260),(1210,7261516148468168042114743429423177),(1211,871543943390394558302225358921),(1212,534854480019500388186961190964),(1213,9408965504507206557855),(1214,136347294294101),(1215,2353039319605706712966174352154692),(1216,14020097521899533074524),(1217,1135039062661013700),(1234,64383085325809398305849481),(1235,14020088513049064284205),(1238,66196658576715274691739783),(1241,1080990367828746281),(1245,8781690619463803961513),(1252,1008923978503233625),(1253,126458199482487),(1254,15385147571205036466236),(1256,9371905340287721914396),(1258,725163654659670032),(1260,12886147193),(1262,8486204919017993150497),(1270,65289853477487868126593156),(1271,279805582297411222430007156758),(1272,954873080286290009),(1273,103366958043230825345597513),(1274,37782510954693660795731988),(1275,131956831363177),(1276,314470925933343368481358725158),(1277,99517413433477),(1278,6641530511650326749316),(1279,14093884498194169839678),(1280,103367511432038939215175702),(1281,6383316631413488566420),(1282,7708157486397560813708492415868996),(1283,121510330744989),(1284,110511187443849),(1285,85768416796697),(1286,869294245831483545),(1287,9408879927867479834831),(1288,3383639),(1289,113643639274794003492175945),(1290,3416445),(1291,2535588435190149223542019976560672),(1293,2535603292888878138225496202870816),(1294,105563317805080),(1295,14093884498193834369086),(1296,14020088513050473570349),(1297,9408839395470833500310),(1298,9408812373322977501337),(1299,99516071190662),(1300,3383679),(1301,3137917),(1302,14056991008397483294782),(1303,67103352950413652806238343),(1304,995397782834733202),(1305,87421443301508),(1307,7969952822025367494789),(1308,2535603292889062655211326757535792),(1309,2576175539736601708340871393149008),(1310,8302007698110253547656),(1311,106115691282591),(1312,7969862721992052097160),(1313,977347095474798616),(1314,972894630655205523),(1315,14020088508101261893661),(1316,287233222348656069942127542292),(1317,69823731201487537983512728),(1318,309521584181288440345229762577),(1319,14093884496543895789647),(1320,65287639638491247896166430),(1321,77076142159802075190575246),(1322,106390158108042179712901137),(1323,3137889),(1324,126035128817741066922393660),(1325,14093884496544566927454),(1326,3416405),(1327,8080646798916378140820),(1328,16711950460),(1329,108203214782563847118676038),(1330,63140905975324750946952262498361131036),(1331,3514721),(1332,9076838540038265684103),(1333,1040449724912705683),(1334,3449173),(1335,945889557857576023181557948438),(1336,990910129817165977),(1337,106389051190796770332639261),(1338,1013428127148482695),(1339,8302007698660009361543),(1340,9408852905719019782279),(1341,8523368653936024158343),(1342,17114603644),(1343,56494725339962520523142921374530584580),(1344,139100368904339),(1345,968391031363133587),(1346,7969961801734012739720),(1347,106115355779241),(1348,7969952819276588228756),(1349,999917878961823879),(1350,139102516584605),(1351,8523395679932774604932),(1352,106390084249003342497554457),(1353,871547570758171728896317431833),(1354,84122639433780),(1355,810733705035423879),(1356,3320765255823988736044),(1357,103366241001619),(1358,117110606307475),(1359,117110136283270),(1360,990909030104375449),(1361,139654620700759),(1362,972890232944377992),(1363,8117526774614708363417),(1364,309521885637935051963451965500),(1365,29319661241973535297241117),(1366,1139546507558756505),(1367,3514709),(1368,111225344864161882050404425),(1369,1085473624411111560),(1370,10201538613),(1371,3449209),(1372,16174252096),(1373,123709890928846),(1374,1783478785128718412),(1375,9335052421375286984858),(1376,111229993457173206344794153),(1377,5172623584951930333818784113606856),(1378,869294245496037512),(1379,968358042658717828),(1380,118207768879236),(1381,7969862734086948462728),(1382,9076798001594171441305),(1383,106389641527148872808505361),(1384,14020097521897922011165),(1385,972894631594893460),(1386,16711999704),(1387,85772108210197),(1388,106390158035979637335777305),(1389,1693419987257696329),(1390,7708246618080573864564416605519932),(1391,106390158035981836896297033),(1392,116561655111769),(1393,869298093920936096),(1394,86321931657350),(1395,1121512863904202816),(1396,7969714102104837128325),(1397,1032513327725815201844110729298),(1398,8523368657784918950023),(1399,108203214755541697383768111),(1400,14094316844858378952807),(1401,1017930625921990790),(1402,72845455346594921403482248),(1403,136905708183753),(1404,968391031027835033),(1405,3449175),(1406,314473344264683517546634403869),(1407,2576168111189302633407583976308806),(1408,3449161),(1409,2109610787560546446077945300156424),(1410,2109610786955935926285395525107720),(1411,2109610787560398836092710112460808),(1412,12885893173),(1413,9187478466036428349572),(1414,15839543365),(1415,3320792278522472734724),(1416,1135039062660972740),(1418,139100905971886),(1419,14020097521899533074492),(1420,106389051190797869844267039),(1421,66498779337617298539855896),(1422,63140865388213858150558444841800679468),(1423,1144046262788145343),(1424,2535603292888472287334577115463712),(1425,14020088509750529646652),(1426,314471832406338143370275766292),(1428,2793801),(1429,41210611658986027037979724266419175572),(1430,1062973770632175749),(1431,309521886338924840862033125405),(1432,139103389196452),(1433,106115020243117),(1435,108312969494662),(1436,812122821762973238486863740936),(1437,68627358603005040672876071147077681192),(1438,3320765255824928448516),(1439,314466089824209518745889587232),(1440,126455515504777),(1441,15168208933),(1442,102762273731957281459183645),(1443,841867537073921337796724432978),(1444,14020097521899197399100),(1445,2393564522011669832017055712854048),(1446,309521886043754414385807376404),(1447,4990042280206309504228332823298182),(1448,314474553374930035568724746310),(1449,841837009926003066741935742996),(1450,2535603292888472296343975930331168),(1451,12618144956902162473030),(1452,140204578291884),(1453,841837009925958029095454613524),(1454,3514697),(1455,115457101809206639326847023),(1456,127006747828393),(1457,15348632374980956061728),(1458,1108012517093875847),(1459,559598468327831592215935361044),(1460,7708157486397560741648699153154068),(1462,124259109470341),(1463,85768417288277),(1464,11342749748),(1465,812120101089506725772176596997),(1466,14020088513050675093573),(1467,4132561614353581309996),(1468,1085497264380436561),(1469,11073388584),(1470,124257967702056),(1471,1040433780048076967),(1472,1148555359436816562),(1473,812122821504678280811744927752),(1474,126457260597391),(1475,103366240927878),(1476,515041393987199099582081540232),(1477,990910679573217413),(1478,2292179711696774792755625400336416),(1479,16712081472),(1480,103366643851412),(1481,106115557081140),(1482,2352999700990719471290939779293204),(1483,12885237785),(1484,12886278169),(1485,106115422822452),(1486,977398229745705124),(1488,12886376473),(1489,1139548159443697837),(1490,16711876823),(1491,86867257270295),(1492,77078245480485829578571935),(1493,140196055031861),(1494,9298113844446847803421),(1495,136905708183705),(1496,75564874335441878003196051),(1497,62870636653085369849487502),(1498,9408812373322977427551),(1499,9371846778646742966353),(1500,136905708085401),(1501,13872496542763149090889),(1502,990910679572783237),(1503,972894631460675720),(1504,8523368657784918974599),(1505,9408947493956987871391),(1506,309514329519480530407497400349),(1507,314474552157359355011298205716),(1508,7969898751339229552775),(1509,4868332964281059952614886513688712),(1510,16980582526),(1511,120960709206217),(1512,7969709598505209872532),(1513,65289410570970968496464004),(1514,16711688304),(1515,38388006895680449608409117),(1516,841837009926003066741801500692),(1517,7969930302377963323527),(1518,314474552673922235021151223861),(1519,1108009767241474203),(1520,337597330710413533495830976553295348441236),(1521,7933005281335228752025),(1522,968384432951263385),(1523,65289927318511757412171910),(1524,9187383865151929393300),(1525,2454463750953809599534917858099229),(1526,8855473075661977608277),(1527,66497856833787026402869393),(1528,77077544414117043620905126),(1529,103064763441275221303656456),(1530,2535600813381431772273353108463636),(1531,954846692007223385),(1532,15101075576),(1533,139101174472878),(1534,1144046262788087982),(1535,81923415285894),(1537,38388007003775639510253630),(1538,972869339471618183),(1539,124806717800596),(1542,108203399286036679835312198),(1543,114852565098911130903347229),(1544,16711950400),(1546,972865490711134341),(1549,38388007003775639376035900),(1551,9076766473646993752159),(1555,75564874335441879278280861),(1557,103366240837765),(1559,8855473099851636269140),(1561,1035937873579024425),(1562,138552693170293),(1563,12885893161),(1564,9408852906269715513494),(1565,9113664467040757555333),(1567,15101075580),(1570,15100477504),(1571,16644571177),(1572,127008023036070),(1579,138548934615101),(1580,309519165997544756919897989124),(1581,1080973869852729385),(1582,7896021713497137275014),(1583,14093884498192089202719),(1586,106115355779217),(1588,1837530776884428881),(1591,968373436358566035),(1593,106113676836880),(1594,2576175540340474259280834415018016),(1595,106390158035981287140532256),(1597,65289669037080275546341511),(1598,9408812373322977894601),(1601,106389641527145573804253216),(1602,14093884494344268242975),(1603,7969961827575153287318),(1604,14020088509750529458235),(1605,14020088509750529450013),(1606,9408965508355497582782),(1608,1139542110049312935),(1609,14020088509750529368109),(1611,108203214755541699262603271),(1613,16980123760),(1615,8322416704),(1617,69277554966592),(1618,130857387614409),(1619,9408924972110828986569),(1620,990910129816895557),(1621,122609975935006),(1622,7748752016770491319457928652120096),(1623,106114751266832),(1624,623989487689483388551901184148),(1625,990909029500002437),(1627,972894630990749843),(1628,102763306875729497698246724),(1630,2576175539736011340464119670374431),(1631,1824027674583752780),(1632,1783495277937418316),(1633,1121517267924459668),(1635,138000857333908),(1636,138544975421525),(1638,869294244891959444),(1639,981902929958609095),(1640,968391031363379333),(1641,972891882211819653),(1644,2352999702804366491168061698342932),(1645,65289669010057028514799751),(1646,8523395679932774531204),(1647,2576168112700718175857000131002400),(1649,62870636662092569238446220),(1651,7140220300586809573380627290947616),(1652,62870636590033325060661384),(1654,8117526774614708363397),(1655,1148538315999994054),(1657,2535600813381616266737337235669021),(1659,981886983952621719),(1660,106389641527148872808988745),(1661,13909281932424078098464),(1662,12986944728737324933137),(1664,7969898762884168753285),(1668,13872496543862660702281),(1670,13154680941),(1671,1013431426824708302),(1672,2393564522011669832017055712542742),(1673,299617157098894243277373513760),(1675,13023946316472826789976),(1677,7969808679346279424133),(1678,4990042280206309504225034221305990),(1679,75264118746180302954217619),(1681,972864940955279495),(1682,108203214796074095909396553),(1683,14093884491596093440062),(1685,2292184663456931934276724996833312),(1687,8855513613009849483408),(1689,106692315812004387575529560),(1690,972865490711117959),(1691,7969880755084138324101),(1692,16577495204),(1694,132506319233197),(1697,1837521980522930254),(1699,15839584420),(1705,9076770979996407218326),(1707,111225861386504544165945392),(1710,16711868617),(1712,7121298999747663880337),(1715,812122821762932697843544301585),(1719,887312492832915590),(1720,66498779337639292866560134),(1721,66498779337642041645703302),(1722,12544222866020157857817),(1724,106389641527148872540086289),(1725,1148544913740783817),(1726,103366241099924),(1728,950367285595668612),(1729,7969862721992052097172),(1730,7933005268139210096788),(1731,129756667912356),(1735,15385021453371428806681),(1736,972894631594926228),(1738,9076798002144061571207),(1739,8191327264457945768071),(1741,74357461301979076927676551),(1742,139104396001444),(1744,1139528917520589001),(1745,106389641527148872540037137),(1746,74357129229057803783684231),(1747,9335025395928627650713),(1748,1139528917520195737),(1750,8892303534860459868296),(1751,12987449133546267705432),(1755,968373436022988947),(1757,972894630990479507),(1759,1071983719337238694),(1761,1135039063399170237),(1762,9076798003793396162695),(1764,17114800344),(1766,314470019017617729175188652064),(1771,99517144965267),(1772,117111478493331),(1775,959366238378950809),(1784,314474552895283167754157989920),(1785,61147063979169079650284075099575926860),(1787,2576175540340953888138649525747744),(1788,2576175540340953888138649257287712),(1789,10201079861),(1790,1842018980395655174),(1793,123709689569481),(1794,1080990362527146057),(1795,999917878961578119),(1799,106389051217824415410806801),(1803,2292169806060655839924442538180616),(1804,106390158035981836895911967),(1805,9187437930889862357145),(1806,116010624778388),(1810,118211795820692),(1811,959372835650085017),(1814,559598469213288835045818826837),(1815,1121513417351659673),(1817,117110136447123),(1820,7121289985950399848601),(1823,6235720156976914792583),(1826,5030592243528567645568295047970964),(1828,963883583378350217),(1830,7969754636150751002757),(1834,7969961813278951940243),(1835,8301994206003069091976),(1837,8818336396986193051784),(1839,711654512695975969),(1841,17046642807),(1842,16644751479),(1843,77078245480481981489201327),(1844,1080973868241920017),(1845,7464233777429770646554098381996108),(1849,38386900045993434027507756),(1851,14497276024),(1855,16711123056),(1857,136903762026520),(1858,1108016365720846471),(1861,972865490711109768),(1862,20106967047813608239363025499005911069),(1863,102767402269087193088303124),(1864,8301994206003068993669),(1867,1843368),(1870,7932820615056929751176),(1873,8191327264457341788313),(1874,135802303979684),(1875,1035941177416278183),(1877,106390084249006641502658592),(1879,2631795569790340080593519741298911393153196114),(1880,959370086871089305),(1883,314474552969101674194794111049),(1884,2576168111189302646918382388240409),(1885,106390158035981836896362576),(1886,106390158108042179981795401),(1887,7969952812676565639318),(1888,111225344855152481960271920),(1889,7969714099905612619911),(1892,812120101089506725772176728089),(1895,14093884498193834369118),(1896,13577312605488242360365),(1899,933444573054567718107344601165),(1901,99516339626118),(1902,108203399286036679835312166),(1904,6936696433977169444957),(1908,111225344837124888237309997),(1909,74357129229057799958372487),(1910,7121298999746992791705),(1917,12953043068),(1918,6678405983748827086872),(1920,11275280409),(1925,786473),(1930,140203907670214),(1932,139100905013276),(1934,139104395755684),(1937,106389051208817216625811473),(1938,17114341488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc05c82a106a9 0x24bc16b886104ae 0x20dc47c8c73128e 0x23ac5338da315b2) (w 0x264432b85d3091a 0x1e443d389970012 0x1a3405089950a32 0x1fac318820b10aa)) (q (w 0x156c4c3855f1226 0x2b5404385451316 0x18e410c8ba08173 0x182c05087b10d9a) (w 0x244c318820b10aa 0x2e456a80870abe 0x244c05c8ba084a3 0x2e656a80870abe))) (q (q (w 0xcd431c827d0249 0x1e343ef80b90432 0x284318800904a2 0x2656a80870a8a) (w 0x2612043cb2909b1 0x257c3c880b9860e 0x257a092c9730012 0x2e64b980090172)) (q (w 0x244c4c38cfd18e5 0x156c27182750346 0x18e4015862f0abe 0x164c33989890c6e) (w 0x1c4c3ac87570b06 0x2ac2015c92f12e6 0x26242ad89870cde 0x2622128c5930ea6)))) (q (q (q (w 0x3af44c3855b082e 0x1e9c4c8802b04a2 0x244af8ad50172 0x23a445b85d30e72) (w 0x285456888eb14ce 0x2154346865711ca 0x4944cb89730c62 0xae10580a1132a)) (q (w 0xac4c585530619 0x244af8ad512e6 0x72c0e089468057 0x2c1458f82a7038a) (w 0x292c280850917fa 0x8dc246866f07a2 0x1c9c3c887a71322 0x215430580a10a32))) (q (q (w 0x18c2a286310416 0x154c489854f130e 0x2e64004895f15aa 0x2456a85531226) (w 0x209435a8eae8173 0x21543468ad50a32 0x265438886310416 0x22ca092c4b90142)) (q (w 0x28e42c4867315d6 0x264415c848d0cde 0x2b5428c8987024a 0x18c410588550d1a) (w 0x2654388800912be 0x262c4c484b90142 0x2411d41258172 0x2b5409282378ace))))) (q (q (q (q (w 0x8ee2af823a824b 0x2456a8985024a 0x1c440968b52824b 0x159c2ad89131312) (w 0x29745338ebd130e 0x195c2e988e511d6 0x1e443d389971322 0x8dc4c2412d8a32)) (q (w 0x1a3405c898b025a 0x2b54105863110aa 0x251a11bc0a1132a 0x76c0e8892f12ca) (w 0x15ac246866f1a56 0x182c28c8237130e 0xc944c882b90d52 0x257c0928739132e))) (q (q (w 0x262c09689850012 0x2154346802b0172 0x2844ca820b0c62 0x4b44c2823b15aa) (w 0x265456a80b91316 0x82c42a868d0142 0x2e6205cc0090c62 0x157c48980090f22)) (q (w 0x1fe459c412595aa 0x2154346848d0cde 0x2e4412e412d8c62 0x26443518d3d109e) (w 0x23a458088b7025a 0x4944cb865711ce 0x244c4c3898b00c6 0x157c2ad8545023a)))) (q (q (q (w 0x164c2cd8989125e 0x265456a85190172 0x82c42a868d0142 0xac004895f0c62) (w 0xae266842e8013 0x2d4a050c3091241 0x2e6293871301ea 0x195a092c5fd0809)) (q (w 0xf2c217412d9452 0xd8c65e89948417 0x76429042378662 0x217406f812c8477) (w 0x1c5428d80b901ea 0x2e639c85d30972 0x2c8206fc7110fc5 0x28c40cd412d8dc2))) (q (q (w 0x95e597892e84a3 0x1c4425c851b17b1 0x66a12dc051132a 0x42c18142758692) (w 0x34dc4b9427d85d6 0x25cc08e8ccc8523 0x10bc50383c8854f 0xc96116816685bf)) (q (w 0x108425a84cf0845 0x25cc10c8b9c866b 0xd2609f800a8433 0x2f9c4b9436399ba) (w 0xd8c09c8cdc8793 0xf2e09e8c8686c7 0x29ea202c4c514bd 0xbfc4b9440796ca)))))) (q (q (q (q (q (w 0x105e39c85c085ff 0x7bc6918d1b0649 0x11ee0ed8b94864b 0x6fe0558395037d) (w 0x6fc0cd80930821 0x133e7018cd2899b 0xcd601f804b0669 0x1406299853b1355)) (q (w 0x10ba284ce691209 0xbb4015453b99de 0x153e004898e8057 0xf4a2e0c1cf0c31) (w 0xf4e38f8a111452 0x14cc25c814b01bd 0x135a0a5c7390b26 0x135e25c851b0b26))) (q (q (w 0x265230cc6f90e69 0x882317c05116b6 0x17ec0bd422184e6 0xd844b9417b8992) (w 0x17ee3448ece86c3 0x193a337c6eb19bd 0x174430a4689879a 0x4f46c14485890a)) (q (w 0x1b3637f84e88d6b 0x14c42c981a71835 0xf2e1f283ca834f 0x25ca393c80f12e5) (w 0x43c4b9411d823a 0x105e38f8416821f 0x1d4e21685f91585 0x139a175c2eb12e5)))) (q (q (q (w 0x28ac56846198c32 0xa1c364476f9d9e 0x6d40d047c78d2e 0x68651f82d31766) (w 0x6d65ba84890829 0x1c4443388df16d1 0xb4c3f6818e85a7 0xdac4b9418f8b42)) (q (w 0x84e109897285a7 0x25ca17ec2fd12e5 0x27ec4b943018602 0xd4e1a9897286d7) (w 0x25ca1afc35f12e5 0xc0c4b94117822e 0xc1618289728607 0x25ca090c2f10241))) (q (q (w 0xbc409341198232 0x40e0818972824f 0x25ca085c10b12e5 0x47c4b941138226) (w 0x85e10b8972823f 0x25ca174c2e912e5 0xd6c4b9435986b2 0x87e10f897286b7)) (q (w 0x892111c22312e5 0xbec4b9422585e2 0xdbe1b7897285f7 0x25ca3efcacb12e5) (w 0x213c4b947e3958a 0x1fb661589728fd7 0x25ca3fcc8db12e5 0x2c544b9480f95f2))))) (q (q (q (q (w 0x213e4348972907f 0x25ca401c80312e5 0x31bc4b94855980e 0x219e62e897290c3) (w 0x25ca434c87712e5 0x28dc4b94873996e 0x236e648897290ef 0x25ca46fcd0112e5)) (q (w 0x35f44b948e99ae2 0x24b66b78972920b 0x25ca4b0cdb712e5 0x289c4b949659ae6) (w 0x28666ef897293f7 0x3602252c4a512e5 0x33444b94a2785e2 0x28c653889729457))) (q (q (w 0x25ca51acdd712e5 0x389c4b94a379c5e 0x292e72a89729473 0x25ca52fce3312e5) (w 0x33b44b94a71953e 0x2a7e752897294f7 0x2292506ca0d12e5 0x3bf44b948a585e2)) (q (w 0x2b0e5b089729563 0x25ca3eec7dd12e5 0x8444b944118822 0xf661ec89728423) (w 0x25ca409c81312e5 0x2a6c4b945a78b4e 0x2a3654689729537 0x25ca1d2c3a512e5)))) (q (q (q (w 0x2a044b94aad955a 0x1aae35589729503 0xd9a562ceb112e5 0x22744b9436785e2) (w 0x1e7e3cf8972913b 0x25ca4fec2f113f9 0x386c4b94aa7954e 0x208e41189729597)) (q (w 0x25ca3afc75f12e5 0x2a744b94a45948a 0x2b565968972953b 0x25ca56ccaf312e5) (w 0x34f44b944998932 0x26b617889ac95d7 0x2a5a579cedb12e5 0x2e1c4b94a9785e2))) (q (q (w 0x1f063e0897295f3 0x25ca453c8a712e5 0xbc44d24b13998e 0x2c5670e8972934b) (w 0x25ca303c60712e5 0x2f944b94b1f97c2 0x2ca65f18972964f 0x25ca596cb8912e5)) (q (w 0x2e744b9438d871a 0x9f613e8972966b 0x25ca10ec21d12e5 0xbc44f6446b88d6) (w 0x806100897285e3 0x25ca11bc23712e5 0xc944b948199032 0x13362668972864b))))))) (q (q (q (q (q (q (w 0x26fa4b9cb3312e5 0x205a4f6c9c30012 0x16845fa48178c62 0x17a42f087409667) (w 0x1d065cd8a868bc3 0x116c2094b538762 0x4342f2445988b2 0x2d6e2d088c48bcb)) (q (w 0xc0a463c719118d 0x5fa181c2e906b2 0xaf4436457d8afa 0x130c1f042bd86fa) (w 0x1c0c56943e18a82 0x10940218a7115b2 0x2e4a5b0ca450836 0x215431d40c5818a))) (q (q (w 0x16de2ac85b696d3 0x3a8a5b5c6e11db9 0x1c0c6bd4b758c06 0x14361f5872f0a1a) (w 0x6fe26681bf0fd5 0x133636f86eb165d 0x145236fccdb1aa5 0x16cc2d5842f1506)) (q (w 0x381c5ff4515979e 0x130c1e08ad3083a 0x10bc7018ccf0be6 0x2f3c2d985ab0a92) (w 0xcf417f45158a2a 0x2f4c4fd81668b57 0x2a0e0f888df1792 0x27a1d5c3ab0f05)))) (q (q (q (w 0x80c1af827f15aa 0xc14016885503f6 0x88c46f8079078a 0x27e0288994805b) (w 0xc0213fc6af1949 0x14740654ad58df6 0x1c441a68c0e970f 0x19e638c86789713)) (q (w 0x68a5c8c1c91c31 0x94612c836504a2 0x2f7c28b813d19ed 0xefc340863684b3) (w 0x2e66011809c972b 0x13a401382790449 0x1bdc37c8d390c6e 0x2e765b8863e844b))) (q (q (w 0xb1e16382030761 0x169a5cfc8ad0849 0x1c60a4ba196e2 0xdbc08782fe800f) (w 0x2f4e1748bf09767 0x265253dc3cd14f5 0x2efa5f0c92f069a 0x2efe6ec8a090aba)) (q (w 0x25ba5f1c4410b89 0x110c350496f855a 0x15741e086370842 0x376450484c50e06) (w 0x31ec21746a1977e 0xf0443d85b31c06 0x3764005806f1542 0x16ce2ae86a10786))))) (q (q (q (q (w 0x16a439a85770f69 0x11a4026865d0962 0xf0c6ec800b0b66 0x2a8422083c10aba) (w 0x2c03784210d42 0x1a842ae83c31bb2 0x2c03784250782 0x15741e183c11bb2)) (q (w 0x9c421244698d42 0xf0c6ec800a84e3 0x932258c55d0d42 0x89439a45778dae) (w 0xf0c13887f90aee 0x108402786a11bb2 0xf04234855d00de 0x2c22112c4b11326))) (q (q (w 0x13c35087f9121e 0x157403784690842 0x89441e82250782 0xf042ae86a10ff2) (w 0x157435083c30016 0x1b4431b42259bb2 0x264a234c3c104e3 0x89455a44b18e6a)) (q (w 0x11a437b84b10aef 0x2b4a20dc3c10836 0xf0403d801b134a 0x15dc6ae899288d3) (w 0x10a424a83fe8963 0x226c3d584788b53 0x12c420d847987fe 0x1a862bb82251246)))) (q (q (q (w 0x23dc06c8b81132d 0x15ec29381d515a6 0x2aec21789d7098a 0x1c4c1a686a107ce) (w 0x106c2d4858313d2 0x273c49f82251246 0x8941b384b10aee 0x189478e847881b3)) (q (w 0x8941e0892301b2 0x36625885770836 0xffc3d287991135 0x106c25880d90012) (w 0x2e542aa85c481b3 0x2384178870300e2 0x1454b89ad15a6 0x36611283c101b2))) (q (q (w 0x1c0c26383a30241 0xf0406c84e509da 0x36b421740d9844a 0x289c0058b9500e2) (w 0x2ef443a8703098a 0x48606c83c109ca 0x289c005849b0299 0x5361e084c7085e)) (q (w 0xbc6217849b17b5 0x53456981090015 0x4842dd85af05e2 0x2e7a0a6c3c101b2) (w 0x4842d7814d08d2 0x2a06cc3c101b2 0x101438182f10d56 0x291408e8a8915a6)))))) (q (q (q (q (q (w 0x2a090c3c101b2 0x5361e080d9148a 0xbc617884a10775 0xd9e355870310ed) (w 0xd9c1e082f10299 0x1c2c2e3414d81b2 0x249409a827b0a4a 0x3c0409ac91b123a)) (q (w 0x21ec09082251326 0x12ac23f85830b5a 0x365473286310776 0x29141b3800b0dee) (w 0xf0406c84e50af2 0x4d213dc14d098a 0x2e9c4c541359396 0x2e7436a824c85e3))) (q (q (w 0x1cd4021804f04f6 0xd9c00583bb0dee 0x9ee1e080d9148a 0x257c4c983190269) (w 0x1cd413d842100e2 0x89437b86311b2a 0x160c2d6887b0242 0x11fc26284e50af2)) (q (w 0x53400583bb0956 0xf0406c8a4506ce 0xd9c00583bb04e2 0x3661e080d9148a) (w 0x1d52090c2350805 0x8bc00541358e16 0x864453810b1726 0x3c040fb879f0fba)))) (q (q (q (w 0x89448980d90782 0x156c4c98225156a 0x42c18040d981b2 0x4260848dba829b) (w 0x8665088a2914dd 0x2a11acdc30609 0x9c67128a2b0216 0x9ee2e9868f1bed)) (q (w 0x1b743ac86b91819 0x226453184f086cf 0x174434883dd1422 0x28442e98a6e8747) (w 0x174c0c343bb9452 0xd601a87c487cf 0x32a1ffc5db1909 0x12344a240cb8a56))) (q (q (w 0xa4e24682928837 0x11a6033813f02c5 0x1c7c143828516d5 0x8f611e809e850b) (w 0x170c012844704e9 0x1c5445e81d684eb 0x3bc4528918850f 0x11e617585aa81df)) (q (w 0x11f2250c2170609 0x7bc1a8447d8d1a 0x5fe40e817e8963 0x24a2262c01b0c9d) (w 0x3c01a44ed8e76 0xc7a007c415081a 0x2dfc453403596b2 0x13c63f184159736))))) (q (q (q (q (w 0x2502295ccc91311 0x26222aac7ef175a 0x26044cb457796de 0x7645e2457b932a) (w 0x9d613a81a28b53 0x28122d6c4931e45 0x262a2d7ca5d142a 0x1a864c4869180ca)) (q (w 0xfac1ae46b9931a 0x15341038e4c86bb 0x19be3378cd88da3 0xd841a9857d12c1) (w 0x203c518892d0016 0x15f608b85470d6a 0x15e4199833d0b89 0x81c0218e071aa6))) (q (q (w 0x4fc69a81691d7e 0x203c2238547022e 0x93c4af46d59462 0x44c11183048daf) (w 0x26343688e968e77 0x2a368c98b0226 0x1f762a682071496 0x26323f1c3610609)) (q (w 0x1b464c586d10fba 0xbfa0b2c06f02c9 0x153453b47058e0a 0x1b4409f898d040e) (w 0x181c2be46d19316 0x20f638382fe8fbb 0xf4409c84cb183d 0x12345c1800b0c2a)))) (q (q (q (w 0xe2a43aca6716ba 0xbac1804877843e 0x43c3f1487b8206 0x7c2be83ce8fc7) (w 0x2d946a3863b0d02 0x264461986310e5e 0x29ac00543cf8cda 0x1bc43d800a914b)) (q (w 0xf3e4af83cf00f2 0x8dc1a9817f03d9 0x254c50682ff038a 0x40c17589611496) (w 0x14c42c98b290272 0x1f7445285630016 0x199c385855100de 0x5fe1e7801d12be))) (q (q (w 0xbfa0f6c671130d 0xbac4cb8c1b0662 0x2c29587950206 0x257c0f687510afa) (w 0x4b211bc9870a72 0x24bc2478a4d03b2 0xcc440788f90fde 0x1fb400f80730fc6)) (q (w 0x4b629c870b003a 0x232c3ac86e11a11 0x265c396887511ba 0x264457c83311836) (w 0x8dc29589890206 0x14e4096857d0016 0x14c3858751130e 0x2a096c95f03da)))))))) (q (q (q (q (q (q (q (w 0x1c1c60f42378206 0x43c50686150666 0x2934465892f14ce 0xf3e247871b15b6) (w 0xf3c5268361125d 0x23e4624898f0e36 0x27c44c3852b1312 0x1b5403380410086)) (q (w 0x257c0f6812d027e 0x2ed44cb412d8ea2 0x1c6c49781a717d6 0x263c0e281fb128e) (w 0x132c5358a4b0d6a 0x26240bf82370272 0x15f42a8870b0016 0x262c096806f00f2))) (q (q (w 0x199c4c7406f8da2 0x1b9425b8beb15da 0xfb428785c919b2 0x40c54a800b0a62) (w 0x15440b480e30226 0x5fe1af821c825b 0x4fc00581130059 0x166c0e4812d0272)) (q (w 0x1c2c4af892f128e 0x262c2a881f50fbe 0x263a016c06f0da2 0x7b4399412d8e36) (w 0x297455b84db0dca 0x2a10ec8871112 0x32aa11bc1d7005e 0x230c315892f0392)))) (q (q (q (w 0x261c240823714ba 0x87430b861503da 0x257c4c585c9152a 0x40c08980e30e16) (w 0x45c3f7802d13e2 0xa321e7c6d1021e 0x11842c68253055a 0x209c40581c908c6)) (q (w 0x4d42e386151146 0x12043dc80030f86 0x1b9437584bd15be 0x136426d81d7076e) (w 0x2adc52e8a15116e 0xcec38588c31192 0x2b02001c8c5069e 0xe2c1d887830556))) (q (q (w 0x1bfc383899112e6 0x57428b88b70f2a 0x2f6466e83f710c6 0x1c5c372812d1cc6) (w 0x4fc49780030e66 0x1c2c4c5839b005e 0x38c46283310226 0x1b4408781170fde)) (q (w 0x8740f689fb130e 0x45c4f8810f0fde 0xe368870b01c6 0x29c1a883a90381) (w 0xf3c001898884a7 0xe016895f022e 0x15f2146c6d51311 0x151c407828d0522))))) (q (q (q (q (w 0x88c3f1428d9312 0xf3e27f85088523 0x11864c3848d1321 0x2c0e48291125d) (w 0x4f409c813f128e 0x118430e81c502c6 0x164c4658a670f2a 0x8445898e668523)) (q (w 0x263c0bf838b0446 0x4e409f85050016 0x846396816302da 0x63415d80610179) (w 0x1f644c8892f11f2 0x18745908891043a 0x8440e281fb0406 0x164c298870b08c2))) (q (q (w 0x1b8438d8795130e 0x14c438582910e66 0x2f64af81ed051a 0x251a0c6c1f11d39) (w 0x2f40c68997034e 0xb4001828d03da 0x257c368898b00de 0x68c342809c8007)) (q (w 0x172430a85830ed2 0x58c53380430a2e 0x2c399813f1196 0x1c1c111821f079e) (w 0x2ab473187a10ebe 0x7ec5408bb30b4e 0x1c34298833d021e 0x17242bb8614805b)))) (q (q (q (w 0x299c0b180430a2e 0x1ccc00588cb027e 0x398c38382eb0446 0xcf42d583050666) (w 0xb4386853109a2 0x2b7c484406f879e 0x16542e381d703b2 0x232c52e8a67125e)) (q (w 0x398c4c387331186 0xbc1e7870d0a62 0x38c08981030016 0x262c0018995005a) (w 0x3a34497409d8da2 0x2740378e63038a 0xb43868531079e 0x262c3688003132a))) (q (q (w 0xb600189950f42 0x1be4a58b911265 0x123449e8b9112a9 0x2edc651406f80de) (w 0x176c4a3406f80de 0x171c30a887d013b 0x232c533839b00de 0x398c29887a10e66)) (q (w 0x1b4400189950e1a 0x2f6101825280df 0xdb20d3c10308f1 0x29c05e80210882) (w 0x182c2c1806f027a 0x2c234806709a2 0x1e840d3833d0e76 0xc4ca802d0406)))))) (q (q (q (q (q (w 0xbf2010c98b0da2 0xba41968bdf0c66 0x31940dc84fd0a06 0xd4405380bd0752) (w 0x2c09f806702d6 0x1e840d3833d0e76 0x15dc03740a78406 0x13443058021014e)) (q (w 0x262c00189950da2 0x2a42224021805a 0x1403383510732 0xa5c12e40678406) (w 0x1fb40bf80230762 0x11a4174800b18ca 0x840878bb30b4e 0xcf44c5802d0406))) (q (q (w 0x860018995034e 0x45c2a386d50791 0xc4ca833d1312 0x19b464d40239316) (w 0x16540f2402d92be 0x1be484895b1286 0x7ec1348a5511e1 0x124c47940a78406)) (q (w 0x29c2ca85c71722 0x1ccc4658a6700de 0x398c01687a11322 0x7140fd81f10406) (w 0xb63868531164e 0xb401087a118b5 0x26544af86d10046 0x26543c5898b0006)))) (q (q (q (w 0x36c1a440038006 0xba43a5832f02c6 0xe2c1d88a87048a 0x7ec3f184a10426) (w 0x1e0a010c10f06c2 0x14145c983ad1cb6 0x3934250838b1626 0x2c0bf821700ee)) (q (w 0x8e3968139027e 0x1b403b88690015 0x25ca011c02302c6 0x91c02785170e0e) (w 0xe2c3c083a90426 0xeb4173402d8e5a 0xb45a98b9305f6 0x40c005813f00da))) (q (q (w 0x2622011c0230226 0x1fa016c6e509b6 0xb41af85c7082a 0x18744438a5d074a) (w 0x2412037c9f1079e 0x1c2c03780e3075e 0x8c1018201038a 0x1e2c4ca80210fde)) (q (w 0x2dc455940219472 0x1b443ca80208047 0xa010c98b0006 0x29e0018b711566) (w 0x1b4054ca350015 0x29e00180a700ee 0x38fa0bfc60b0f59 0xcf4250800b027e))))) (q (q (q (q (w 0x165449941b9834e 0x2e842bb41ed9356 0x8463988a3902fe 0x87625083491b09) (w 0x87408981650015 0x2a520b2c1a7067a 0x28e4071806f0e1a 0x714101890500df)) (q (w 0x8760b2833d0422 0x1be0878e5f00dd 0xb5c1d88b9b00cd 0x43c305833d00de) (w 0x19e0d381130016 0x1a1c401896d0501 0x1d0419e8e390426 0x59410e81b900ce))) (q (q (w 0x5fa033c2111472 0x8405380670e62 0xe368898b0006 0xc010c8971325) (w 0x1f8412740039316 0x19e16c8a3516e2 0xbf2037c4650a25 0x2c545a740a78e0e)) (q (w 0x140b4801d00f2 0x226469240798226 0x285c374888510a2 0x255c05e890682cb) (w 0x18742e481c903b2 0x278c246860b0836 0x80c76140bd927e 0x69e39d800a82ff)))) (q (q (q (w 0x144a0dcc46b0015 0x4fc0b48043107a 0x13d42f786168423 0x291c64580ea843b) (w 0x237c00540eb8e22 0x1c4428d88f6848b 0x9a609d857484a7 0xa3629285d31805)) (q (w 0xc2778a39163d 0x342b48d348523 0xba416487ad0016 0x7c410f82ff1c72) (w 0x16c4182800309de 0x264c39d846b03e2 0xaee38082fe852f 0x227217dc7911325))) (q (q (w 0x299c6bc432d8782 0x232c11288fd1296 0x149472f87331a26 0x44c4870b0e3a) (w 0x974163898d0cda 0xc3cb821f0716 0xc1417d82ff05d2 0x2644197c90512be)) (q (w 0x87c1c587830b92 0x1e5418282bb0666 0x280c6328b988693 0x18242bf83b10336) (w 0x9dc128419b8f02 0x7ec0cd87830716 0xaec199800309de 0xbac17483050f2e))))))) (q (q (q (q (q (q (w 0x21dc182419b85fe 0x26540cd834884a3 0x4ec0d3419b8f16 0x2ea4175818114a6) (w 0xb8414c82bb0666 0x1cc43cb829104da 0xba41828d610f2a 0x66c77682fb05fe)) (q (w 0x2004275418184a2 0x9a469a8569140e 0x18140c0873b0016 0x1e0c0cd81f11752) (w 0xccc00184ef04a2 0x1c1c39887970576 0x60617d82ff05d6 0x3bb46b0826d1a5d))) (q (q (w 0xc143cb82910722 0xbec17f82e90e62 0x2a9a0cdc1810f2a 0x69e31b8b11089a) (w 0x26344a381e511f1 0x20042c0858303cb 0x1ccc4658a67034e 0x1c7439882250072)) (q (w 0x57e0af89950e16 0x57c4de85d51299 0x24145f68991065e 0xec44ca81fb02fa) (w 0xa6c356878b0efa 0x1c1412e82c70d52 0x1c1c00187970576 0xbec17f82eb05d2)))) (q (q (q (w 0x87c0cd81810f2a 0x57e1828877060a 0x1b1c001800d1311 0x5f64ca8003013e) (w 0x264a0c0c333175d 0x69e425819b8a9e 0x2ee44d842518006 0x146c13d426d8012)) (q (w 0x6040e4859b1356 0x9b45dc894b1266 0x264c00187210666 0x26444cb898d04a2) (w 0x1eb2128c17d02be 0x5f43a882510e62 0x113c252417d82be 0x157c095842b0306))) (q (q (w 0x1cec0058d350ace 0x1eb417f846b05d2 0x5f40fd815f0e0a 0x14454689888307) (w 0x5f6001817d0306 0x60e30584ef0d71 0x9b600182519326 0x34d40b3886705fd)) (q (w 0x5f4103800309de 0x15642b2826c84f7 0x34d20bec17d04f6 0x97409d80af0c3e) (w 0x1cec10f838d0016 0xc1417f82e905d6 0x912057c17d03e2 0x4aa122c2690ace))))) (q (q (q (q (w 0x58c01e838d06e6 0x60439d800b0276 0x2bc14b879d048a 0x5f40f882ff05d6) (w 0x57c382800309de 0x57c3d38296807b 0xa344c940af807a 0x4ae4c3898f0cd2)) (q (w 0xe64571898d0806 0xba416483b106ee 0x28e4562899712be 0x1c1419984ef0ad2) (w 0xf43d0899502be 0x6e20bec003015e 0xc1400e817d1a6a 0xddc3f3812a82fb))) (q (q (w 0x2634164804d0762 0x265c4af82e910ce 0x5b42b48a39158a 0x2bc3d3817d02c6) (w 0xc27787a1132a 0xf40af87050666 0x337c2578814809b 0x1de44bc842d0c6a)) (q (w 0x1d443838cb109d2 0x26344a789890e72 0x7c40fd81c509de 0xe4551804d0406) (w 0xf417482c90006 0x2be182815f132e 0x61a095c04d02b2 0xddc0d580491866)))) (q (q (q (w 0x1ce41b88b551436 0x24ba024c2830e16 0xfe402481598b36 0x1cec10f800b04ba) (w 0x257c4c6894f1326 0x4ac0b485691472 0x714277839b132e 0x2a8c02681f103f6)) (q (w 0xbac001803902be 0xf418282e90592 0x219c090825c8073 0x5a4482821f12c6) (w 0x13444c985690002 0xccc00184ef0072 0x7c401e83050e0a 0x265201cc2e9009a))) (q (q (w 0xf401c80498f42 0x2d944b1403985fe 0xbfc04280af0002 0x1c141998003120a) (w 0x7402681610406 0x1244c983050072 0x7601e87a7007a 0x117400083d3115d)) (q (w 0x9ac14788850636 0x3aac1298b3f1326 0x71463a8df11bf2 0x1ef201cc5930972) (w 0x6ac01d874f01f2 0x334135828f0636 0x37e41298b3f1a22 0x12e463a829d1be2)))))) (q (q (q (q (q (w 0x283472f404d8b26 0x2be16482dd05d2 0x540c5803b0fb5 0x1d645008b57019a) (w 0x285457d825b09ae 0x1dd447288e714ba 0x13405783b106ee 0xe6c4be85930072)) (q (w 0x1e9c35b80030292 0x8944c440398e72 0x26344a78aa30072 0xf400e87a7052e) (w 0x265c00184ef02be 0xcb44e1403982be 0x1e9c00185250a36 0xf400e8039131a))) (q (q (w 0xf43d5803d0092 0x297c3038228803b 0x1ea41288e570ab2 0x21c201cce970006) (w 0xf62cd86dd090a 0x232c50a8a67125e 0x27b2026c7331186 0x28a43ac8a5b0e16)) (q (w 0x2b3c4438885142a 0x23fc3f787390ba6 0x2057c935138e 0xe44c640cd8cda) (w 0x21a4173814681f3 0x13bc51c8e4516e2 0xebc1d680390006 0x48600e8b930f22)))) (q (q (q (w 0x1494385866d0099 0xcc4090895f1322 0x3e419e899506c2 0xc27787911cca) (w 0x743ca8b930506 0x2c0a026c7911326 0xecc4c3848d0a46 0x160c4398a451366)) (q (w 0x1c30c800b00a6 0x157c4af8d3502da 0x3e44a783af1472 0x1eb4004800309de) (w 0xcf402680390d6e 0x296c4c74007803a 0x1ce43ac88d31452 0x1fbc4c48711132e))) (q (q (w 0x1adc3d68009000e 0xcf44ca83610662 0x1344a7801d0072 0x1e00184ef01f2) (w 0x4864c887a71325 0x6644a34007800e 0x265c292870b125e 0xc07c804d000e)) (q (w 0xcf44ca83610662 0x26ec4df4007803a 0x13cc34683d10c86 0x234c50883bb117e) (w 0x1fbc0948c1b0eb2 0xcc42778a391656 0xe41a9835f06c2 0x1cc42e98739000e))))) (q (q (q (q (w 0x7419e89950e16 0x312026c0030a4a 0x3aec24a88f908fe 0x24bc4c78a6703b2) (w 0x19c433388dd130e 0xcc447b8c1b0eb2 0x1494385873906c2 0x1eb4026895f02b2)) (q (w 0xcf44ca83610e62 0x1dac003801d0072 0x181c042404d8006 0x2a0c1928d3502da) (w 0x1c00e83af0abe 0x2aa405789c0810b 0x59c09b8245079e 0x3adc4d540af864a))) (q (q (w 0x261a062cc2f13da 0x3145ea8aa9091a 0xcc405785671366 0xc2e98739075e) (w 0x26544af87a70012 0x264c0428361067a 0x743b58007009a 0x146c54189aa815f)) (q (w 0x21405785190a46 0x1c02689930006 0x360c3e0822c809b 0x1c322801d075e) (w 0x2be10b824e810b 0x31609b815b0016 0x3140b180770151 0xeb40268645010a)))) (q (q (q (w 0x136003801d075e 0x279c4dc86610115 0x1e9c5f48ae7103e 0xc1cd80090f22) (w 0x2ba042c01d075e 0x2145958a3300ee 0xe400184ef1472 0x1e003801d075a)) (q (w 0x232c50a8a670079 0x1c2c33687331186 0x2e4c1418f250a4a 0x1c4af84ef1cca) (w 0xcc419e8995009a 0x1344cb8003003a 0x264c00e8361125e 0xe44c6804d12ba))) (q (q (w 0x45c0c18002800f 0x763d48993000e 0x24bc54a81c90539 0xe608780e3131a) (w 0x25444a6851b01bd 0x1360f88bc8807b 0x45c07180390079 0x1e744ca804d132e)) (q (w 0x7400187910ace 0x1c08981030016 0x198c34d80028073 0x1c08b89890072) (w 0xf642489948073 0x1a01cc03912bd 0x199c000404d952a 0xe44af80030242))))))))) (q (q (q (q (q (q (q (q (w 0x80400381171312 0x28a414587d68073 0x177433a8e731132 0x2d341a7833b10ba) (w 0x18bc1eb8b870cc2 0x24e44d785a1178e 0x12e4391873901be 0x21607f809f0e22)) (q (w 0xacc4b78c8b1019 0x23741da842712be 0x172c2e8808d116e 0x19844318aaf12fe) (w 0x26e412d848d0d9e 0x2144ed89430f7e 0x27c38884b90f22 0x1c08780e301fe))) (q (q (w 0xc0268039003a 0x1c443f78b24810b 0x2145ea408b813e 0x27ac1588000810b) (w 0xf4c00089b4811b 0x27c04585d307ae 0x22e12d885d0972 0x258c011c06d0045)) (q (w 0x26d4005800100fe 0x1c08181130006 0x21402680390c82 0x2c03380bc8153) (w 0x44c334866512be 0x7401c80ff0206 0x96c52e8887010a 0x1c440548a490252)))) (q (q (q (w 0x13404f81170fde 0xc00380e3021e 0x2c3ca80bc80cf 0x292409480670002) (w 0x2974443808b011a 0x44c071825b0fde 0x1c0818117021e 0x3fc04f87110c82)) (q (w 0x740018039009a 0x275a01cc0a9010a 0x214054803906ae 0x76001801d009a) (w 0x257c011849900fd 0x44c20086710016 0x8e0038103022e 0x3344af806d09e1))) (q (q (w 0x80403f40398006 0x2644066895f0072 0x1c08181130016 0x744c740398006) (w 0x19cc6578b78809b 0xa740ec86571d76 0x24bc78a89970af6 0x2abc514888711ba)) (q (w 0x96c3f7885d14ba 0x1adc28f809f00a2 0x43c07183ef131a 0xc0328007022e) (w 0x257a01cc039009a 0xe44c3404d80da 0x40c089800b0046 0xc34d8993000e))))) (q (q (q (q (w 0x153c00381171312 0xee426b4003803a 0x122c6fe8a5d1076 0x296c2fd83df11ca) (w 0x12e438a884b15fe 0x3f42e987390b26 0x244c7851b01be 0x2f543c88003132e)) (q (w 0x262a003c7a9131a 0x4e468f401d912e 0x72011c5530012 0x1e744ca4007800e) (w 0x26da003c0070073 0x212c4c74067844a 0x1e0038988810b 0xf3c2e0408b844a))) (q (q (w 0x160c03e894b11fa 0xadc273816d026e 0x24cc0fd8ebf0222 0x1bdc37c8ad10c6e) (w 0x23ac39a8a1514ce 0x212c2e9865711ca 0x1adc003855f0006 0xe4339808b0d1e)) (q (w 0x1862046c7d3003a 0x24e2054c0070abe 0x1984361848d0f52 0x160c05481111266) (w 0x22c43ab8755069a 0xc01c871311a6 0x1ea44a840a9800e 0x195c528813b015f)))) (q (q (q (w 0x2c2c005898b00da 0xe41cd8105022a 0x2ba036c0070abe 0x34d40b3800b026e) (w 0x157c0a480a51c9a 0x174c00e40a5800e 0x3b3c2e4806d014a 0x22c04680a91452)) (q (w 0x7601c87390d1e 0x3b3c00e85db0fa5 0x22c04680a91452 0xbbc34780390e72) (w 0x1b61958006803b 0x212c045c225130d 0x1c00e806d1316 0x16da003cbd50a9e))) (q (q (w 0x1c4ae401d8222 0x26443c38994800f 0x1c3c6898a4d00db 0x24bc47c89870e36) (w 0x264c1a2898f131a 0x288c6a985c908ca 0x4fc00380030e5a 0x2bf464f408d8016)) (q (w 0x24bc47c8987149a 0x1c3c1a2898d128e 0x3afc001839b0ca2 0x264c0b5820702fe) (w 0x265c0038d5308ca 0x81c75f817f011a 0x2c09f816b038a 0x383a052c1f51222)))))) (q (q (q (q (q (w 0xd144c385391a2e 0x23e438785db044a 0x1c5c4c9898d128e 0x81c0468997014a) (w 0x3afc0b5817f038a 0x1c001800b027e 0x2c5e081f51222 0x92c4af408d9222)) (q (w 0x2a616a8280814b 0x2c82057c0f116b5 0x28ea05ec59b03aa 0x2472062c6750b2e) (w 0x2872066c4a703a6 0x78448140f1862e 0x78c48e40f991de 0x3442440ff83ba))) (q (q (w 0x84c6a341159316 0x3c04339898f082a 0x171c699871b156a 0x14bc246871111ae) (w 0x1fcc4c2866b1312 0x4863a8852b0292 0x10041b083a51e01 0x1fcc4c28ab50257)) (q (w 0x4840ea892f0292 0x4ee0a48ab48243 0x75449783110255 0x2614386852f0b8e) (w 0x1e2c731412b9312 0x261409089950256 0x524335848d0fe6 0x264c77d81f68243)))) (q (q (q (w 0x5664c987190257 0x1bac02b805d0ee1 0x230c52e84dd1672 0x232c5ae88c11452) (w 0x19ac386852f0e66 0x1da437e8b0c82b7 0x3c04561898e82bf 0x57c33982930d1e)) (q (w 0x57e2c189930766 0x1740a88ce701c9 0x57c59c815b00ae 0x22dc09d836f0256) (w 0x232c4648b5d14ce 0x161429581590e66 0x4842bb85930b22 0x264c335870d0a5e))) (q (q (w 0xc48940579312 0x3962a883ca80bb 0x365a090c74d02f5 0x3fc07c412b8c02) (w 0x3fe1ce809e81f3 0x1d4a08dc11b05bd 0x17fc286413b8e5a 0x5662ae83c282a3)) (q (w 0x32e2039c0730bc9 0x1c44276415b8e22 0x58647a809e82bf 0x27a0bdcbdd013d) (w 0x27d404f417d91aa 0x6063908b5e82ff 0x27a0c1c52f09e9 0x1c445ec40b98172))))) (q (q (q (q (w 0x62e38588c6830f 0x106a0ccc7230745 0xa2414241ab8a5e 0x74e38885ae8373) (w 0x125a0ecc711119d 0xd2c04f41dd8b26 0x8061d78b2c83e3 0xaf20dfc1e9037d)) (q (w 0x1c8c59d41cd839a 0x87e05882a48407 0x257a114c263055d 0xb3c4af422d859a) (w 0x92e168895e848b 0x257a109c21312bd 0xb5c4af424f8582 0x94e16c895e84a3))) (q (q (w 0x257a131c2db12bd 0xb144af42418482 0x9b6161895e84d3 0x257a121c24312bd) (w 0x2044af407d80fa 0x20e041895e8103 0x257a03bc07712bd 0x1a44af407580ea)) (q (w 0x1c6038895e80d3 0x257a10bc21712bd 0x8c44af422f845e 0x8ce119895e8463) (w 0x257a10ac21512bd 0x1ec4af421b8436 0x926124895e80f7 0x257a123c24712bd)))) (q (q (q (w 0x20c210424d849a 0x160c75d427b8aa2 0xa261eb8202850b 0xdac58980cf0821) (w 0x1c4d0428b8232 0x972146c009123e 0x962125c24b04d2 0x6f437e86ff170a)) (q (w 0x180c09287ff0382 0x4960f3813d0e5a 0x108a0dec5930bd9 0x9b467142598106) (w 0x182c35c8992851f 0x19d476042918f52 0x21fc40885a5057e 0x265a12ac80d04aa))) (q (q (w 0x98412a42978f2e 0x10e43658ec91ace 0x260458b85a30912 0xdfc429882d093e) (w 0x117c5ae88b70d2e 0x8646018a151422 0x230c46088cb1192 0x251c0d98a130bce)) (q (w 0xa5c4c389951322 0x1e8c3d5860b0736 0xbc4732898b09a2 0x8663d4873f0522) (w 0x264a148cb7b054d 0x20b210cc7a90432 0x2f8458b87590b1e 0x1a5450a801d125e))))))) (q (q (q (q (q (q (w 0x62c461838106fe 0xc2f38bbb1806 0x6cc294870b0e72 0x244c35c8991128e) (w 0x262c4c38995132e 0x1eac305821917f2 0x3a4210cc7970f46 0x8644c6429980ee)) (q (w 0x179c38c81a91a26 0x13bc08a899518be 0x19ac5dd88c11452 0x16c12a41a98e1e) (w 0x1d5421b81b5069a 0x1c3c4168a99162e 0x2884335830f0616 0x6a4429405b8e72))) (q (q (w 0x1d3c098805b130a 0x265439c81811442 0x299c45b8c85022a 0x2844514845f16ba) (w 0x230446588c9142a 0x19ac5dd80011186 0x13bc38c870f0a52 0x251c4c385e70616)) (q (w 0x4c6026808c80b7 0x1abc236840707e9 0xfac3978ca50c62 0xfbc11984b48353) (w 0x8661e6880e836b 0x1094495844b0185 0x128c2148263049a 0x95613186d68187)))) (q (q (q (w 0x44c0aa870700dd 0x1be235830505fa 0x2db214dcd1d1aa5 0x107214ec6310436) (w 0x1bdc4c142a597c6 0xabe1e0873516c2 0x702158c04d14a1 0x4c20e0c50f170a)) (q (w 0x213a098c0050986 0xaac12642b38226 0x2dec51b42b7844e 0x44c10b83048577) (w 0xafe5bd8300857b 0xa6a160c4cb08c9 0x7c262429b8986 0xafe17582be8587))) (q (q (w 0xb1636b84350149 0xb1e33a80590269 0x6d212ac07504a9 0x84c36b41b58d3e) (w 0xb26117804104ba 0x100a166c0d91371 0x2dec31f42cf8462 0x215c53a800a85a3)) (q (w 0x200434082d085ab 0xb26164824885af 0xb6610a86831a8d 0x1c3424681db0b8d) (w 0x26244c88577125e 0x26344c28ae1130e 0x1a1c10a863885b7 0xb7e03b800a85bb))))) (q (q (q (q (w 0x9e436b42e1809a 0x24ac05f427384e6 0x1b5c126827708de 0x263205fc07d048a) (w 0x2dec2d3427793e2 0x1fc4c7871b05b6 0x9e639887b51612 0x261c4c880571225)) (q (w 0x9e402bc731131a 0x2624000898a84f3 0x3b426a800e85cf 0x9861308ee8801f) (w 0x2b72177cb7b048d 0x22cc45a8a15156e 0x98c03e86d685e3 0x123c17dc8f916f6))) (q (q (w 0x26542c9870d0b8e 0x261c096830b0f0e 0xbea18dc27904ee 0x9e418d81e30616) (w 0x38c13a4279868a 0x9452c84d90662 0x9d62c98a5d0766 0x1b5a13cc27901e1)) (q (w 0xc0c13482c905be 0x2dec43d810f07b2 0x9e613c898885f7 0x2612181c4810bb1) (w 0x29f413cc98d04f2 0x28bc16f816c8637 0xb7e2a6810f03fa 0xecc42a88650db9)))) (q (q (q (w 0x1f240718b7b142a 0x2b6c2d08b5b1186 0x14d44c78c57125e 0x1fc4b482df0ea2) (w 0x9e42fa831b1612 0x9e4032898b01e2 0x19cc42a863c80cb 0x1f2436e80e30766)) (q (w 0x24c45bd85a116b6 0x24544b48a7d05be 0x28542fa853500fe 0x7dc4d08adb1186) (w 0x217c5bd80a685bf 0x25a42a682bd0016 0x7dc16f8331122a 0x9e439880650d7e))) (q (q (w 0x1e4c4c489871612 0x29e02a806584f2 0x1ba437182f50eb1 0xf6c20980330c96) (w 0xc0c2e78809050e 0x164c24681ab03b2 0x285452e898d1322 0x2d7446088991186)) (q (w 0x1c6c39988cb14ce 0x3ec59940338e1a 0xce01980028357 0x1dac1c28125128d) (w 0xcc4c74125925e 0xc0d58125130e 0x93c01a403380fe 0xd61d882ab045a)))))) (q (q (q (q (q (w 0x9dc0328033014d 0x93c208403380ae 0xe440f583b1045a 0x1943ca8032814f) (w 0x3232019c0650f2e 0x93c07b8b590d1a 0x1961d882ab045a 0x2ba2019c0331311)) (q (w 0xd14000412583f6 0xce4c480331316 0x154445c8e8b12cd 0x9e6298898c84ef) (w 0x20fa16fc2f504b5 0x1b5c03780a5052a 0x2c9c2a8808316f6 0x2c2401980f10e5a))) (q (q (w 0x5462c406f932a 0x29640af8b5b0dba 0x23e40fc8c57125e 0x185c30e84570926) (w 0x230c50a898d0a56 0x7143a888cb14ce 0x3c413c8401164e 0x1ccc584803300de)) (q (w 0x1b409682790e1a 0xb1410b800a802b 0x2312036c13f0272 0x5a4071810f18ae) (w 0x1d44041855100da 0x1d444c6852b01e2 0x9e45848033002a 0x1e41604015930a)))) (q (q (q (w 0x39409e8b75144a 0x5aa037c5510e5a 0x1e6041855100da 0x5600080151315) (w 0x20c5bd8a750589 0x54019891301cb 0x2a160c3171612 0x25a4089815514f2)) (q (w 0x55603681688227 0x24540418b270226 0x7dc58480330a92 0x1a2a00ac0150582) (w 0x18e41df841904e6 0x262a089cb7b16fa 0x27dc00ac001002a 0x154408781548583))) (q (q (w 0x2c240198a1d0106 0x30c667825882ab 0x1b440e82090956 0x20c2a8806f00f2) (w 0xcc1608155143a 0x2c8c0c3406d9612 0x1be2c98a5d142a 0x3c2036c1f700d9)) (q (w 0x1b40198b0901ca 0x1e43c9832680f3 0x3c200ac01500da 0x9a436b406d85f6) (w 0xb04584806c80f3 0x17540e1894680db 0xc84191817f0b92 0xba418082fd01c6))))) (q (q (q (q (w 0x98c125804b0456 0x29436b82c5008e 0x2dec041898d1316 0xcc160806d01e2) (w 0x1a844c280151612 0xb1200ac989002a 0x9da027c0a5009e 0x152036c08303f6)) (q (w 0x1b413c892f0356 0xcc00a89910cbe 0x263c4c8865f05ce 0x1b655a80150f2e) (w 0x7fa061c9f705cd 0x31f429d40e584a2 0x44c38383bf08ca 0x2a6c17e8b7d0d56))) (q (q (w 0x5565bd83611006 0x5fe12880810dad 0x232c533880511f1 0x5fc4c685551226) (w 0x26445bd878b02aa 0x5403680030066 0x9e4386812d0e66 0x1b61b080a68067)) (q (w 0x543cb89f70065 0x543ca89890186 0x19641fb80b6802b 0xb9a019c92b0caa) (w 0xb840b540a78366 0x9ec1e288a4816f 0x30e42d823307d6 0x1d1c005821b102d)))) (q (q (q (w 0xb74217825d0992 0x8c41198631081e 0x2a94217415590b6 0x20c2a88cef02a2) (w 0xcd4005415187d6 0xd7461c84cf0996 0x61e2a488a107d6 0x154444a8cef1159)) (q (w 0x1c0c1f5869f1b7e 0xbd401641ff994e 0x22cc1788a1314ba 0x1df43bf8065006a) (w 0xd5424680150e56 0xb60fd80150d52 0x1e0c283850b02d5 0xec4116824316b2))) (q (q (w 0x34cc13a8d0c806b 0x85405f81e5110e 0x1d4413c838b0722 0xd2032c1fb0b26) (w 0x1954329823106aa 0x19401681fb0e56 0x15c0d5892f0c62 0x544c889870366)) (q (w 0x164c13c8b090e1a 0x2ad2016c98d1756 0xb600a802d02a2 0xb401ac09f1315) (w 0x23e40e78b4a80cb 0x93432c825107a2 0x238c68841e58baa 0x12e424981cf029e)))))))) (q (q (q (q (q (q (w 0x2fc1c5414f8baa 0xd540a788f901ca 0x1cac0d281e50462 0x2fe0fd84b90e1a) (w 0x9741aa8bb10015 0x93c10d83ef16b2 0x9340528659045a 0x2a0a7c6310e56)) (q (w 0x97461382ed102e 0xec4116824116b2 0x53c119823106aa 0x7ec05f8385128e) (w 0x2fe31880830ed6 0x8342d6817f11f1 0x24bc03786ed110e 0x164c05f826717c2))) (q (q (w 0x39944c58991014e 0x1c3400a8731131a 0x1d4401682791612 0xb82016cab500ca) (w 0xb2032c16d026e 0x2c243cb8b090f2a 0x9743548e84805b 0x1c1417482130016)) (q (w 0x2ecc54085a7057a 0x2fe395836f021e 0x29743188b7b168d 0x76c372861d110e) (w 0x2fc497857705b6 0x26340d98987091a 0x1c3400a8995130a 0x15c016899104f2)))) (q (q (q (w 0x18c46bd8154817f 0x265400a80bf0e56 0x206c2248234817f 0x18c45bd86390c76) (w 0xb400a8751026f 0x5444ec40bf817e 0xc0205fc015017e 0xb3c40d825d05d2)) (q (w 0x53e318881916f6 0xb405f872b03fe 0xbf205fc9d9002a 0x18c45be415185d2) (w 0x1c403d800a82ab 0x24c12280c883cb 0xecc0e941e983d2 0x1bf44bd41d38ce6))) (q (q (w 0x9320ffc72b059e 0x8d6134822b8462 0x9ca120c0bf0069 0x1fcc34582438106) (w 0x2dec31c863b0892 0x2452122c7510c62 0x11240fb868b0486 0x18c45bd86390c76)) (q (w 0x9043a880a7048a 0x2fe05f802d002a 0x54016872b029d 0x974015800a8483) (w 0x125440b82cf1af6 0x1cac318881916f6 0x54120802b836a 0xc1205fc0bf005a))))) (q (q (q (q (w 0x18ec40d84491046 0x6d63188b7b0c72 0x90600a802d017e 0x14ea121c055017d) (w 0x18ec0898d7b0892 0xfac3188b7b0c72 0x1e5412082430ea2 0x44e00a802d017e)) (q (w 0x79208ac1151329 0x1a2c4b9827305d6 0x2dec31c863b0892 0x90408a87510c62) (w 0x44c00a802d017e 0x4da05fc0bf0f2a 0xb405f8789030e 0x1a4405f4113802a))) (q (q (w 0xac0a740bf8226 0xb400a80bf0e56 0x9b4154402b9312 0x1aa411883950156) (w 0x2fe2248dc2805b 0xaa089c30f0055 0x1cdc0898003186e 0xc623402b8056)) (q (w 0x56c3ea896a8227 0x206a0adca1514ba 0x2bcc57c41879006 0x6fa121c3610483) (w 0x311a0dfc5fd02ea 0x1744c2424580ba 0x9de19c8c8884eb 0x45c3b382110791)))) (q (q (q (w 0x2c24108c5471462 0xac39687310f6a 0x50e0a18da484f3 0x3c64c2827901e1) (w 0x1d603480750015 0x2c0ca82c302d9 0xafc22385c50792 0x28c408b813b1b2a)) (q (w 0x130c3968547101e 0x1e1c1858a1d0277 0x6564c2802b01e2 0x9e6753804b0a2d) (w 0x10320cac1f70329 0x263c4c38c5706ce 0x285444c8b5d1322 0x1ccc46188c11196))) (q (q (w 0x1c2c393807f025a 0xecc2738583132a 0x130c42f8a710c9e 0x2a13dc02b0a82) (w 0x245415ec9690432 0xf443c48b0904f6 0x3c42a0885f06f6 0x3c601584c30e5a)) (q (w 0x151c566813107f9 0x3c4396802b156a 0x5b436683aa84f7 0x4e419482e10766) (w 0x14441e884731106 0x244c2a38acd0262 0x1cb44c8898d130e 0x3c4015827b0986)))))) (q (q (q (q (q (w 0x4b439988cb16ba 0x3c43cb807f0e1e 0x93c1c586b284f7 0x10c17742c1845a) (w 0xbba021c3fd1d4e 0x10c28b8279007e 0x3dc259847c84f3 0xfc17782ab04a2)) (q (w 0xfcc28b804b008a 0x1fc01584c30e5a 0x3c413d805c808b 0x3c207bc31101e3) (w 0x15602a827b83ee 0x2342161c10b057d 0x1cb4160804304f2 0x323216dc02b0986))) (q (q (w 0x2c4c239835f0716 0x47c10b8517060a 0xb6c022800b028a 0x524261872d0586) (w 0x9ec07b879701e2 0x284c46488b70056 0x1e5c4c6812d00aa 0x7c31b40f184f6)) (q (w 0xa8436182470ce6 0x21545c987830d1a 0x47c10b83051626 0x9e428b81410016) (w 0x130c39682c10086 0x10e1c8802b00fe 0xf445388ca90651 0x2c4c0678b92828b)))) (q (q (q (w 0x2c08f821711d2 0x226c0a285170282 0x1cb42468043008a 0x1e2c3cb807f0986) (w 0x3dc078806d0056 0x22dc4658b5d04f6 0x4b402a8a131192 0xc1403a8200808b)) (q (w 0x124408f82171206 0x9e4021800b08fe 0x1e5c261872d0582 0x29ec00540438056) (w 0xb0c02181431136 0x284c46488b7008a 0x4b4078806d00aa 0x1e2c3cb84c30e5a))) (q (q (w 0x2644015827b01ee 0x8944894043930e 0x10c188802b008b 0x10c2a18d9504e2) (w 0x10e01584c30e5a 0x1560218539130d 0x1544c6830b0325 0x245c108813a80ab)) (q (w 0xac4c6853d0a72 0xaf44ac406d8e5a 0x14646ca805500da 0x1cb401584c30086) (w 0x263429e804480ab 0x10c01580550a2a 0x1ec10d86d68087 0x151c14e8362808b))))) (q (w 0x15655a802b0086 0x2632036c54706c5 0x14c123407b8a7a 0xa44497407f8556) (w 0x33e0e588d70b36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,12953264180),(3,16711688345),(4,2040039),(6,139102516093015),(7,67963434172373460693781134889156255765),(10,1148544363044741160),(11,4686035998006323879967),(12,7464404635824395861757095815282751),(14,123709353599129),(16,14429659256),(17,1121514518138265747),(18,116561655931021),(21,17114497145),(22,9408879905323732836392),(25,74357461319993475168714895),(26,14362312789),(27,2140029502325107515398),(28,16711688316),(30,14363033724),(33,77077876473537964987588648),(34,110512730841128),(36,16174817404),(38,84121834545192),(39,1035937326709145640),(40,16979255381),(42,77077876437505313369137192),(43,8855446078258771329145),(44,99135754550050072937701446),(45,60452120723882431667167285),(46,12952436760),(47,812122821762932697843678519313),(50,65287897933450026016735272),(51,1135024214354395208),(52,79723788034088),(53,8892303531561723240583),(54,8523395679382884524164),(55,1032479775975951629076266450964),(56,110510113611816),(57,7231862353554964619397),(58,80274080735272),(59,84121834528808),(60,1085463728470687784),(61,123153423212569),(62,84122371432488),(63,747687701385641993),(64,110510650499112),(65,110511187370024),(66,8486074293187987038281),(67,12138371980050819481620),(68,136905708282009),(69,14295441480),(70,534855084593347402509719765124),(71,15089778950056423038980),(74,72845344589573134576918664),(76,6653432566578523140756518742859846),(78,86869942214751),(79,8322211925),(80,1080947480969355317),(82,91270472073256),(83,1080981572541808761),(84,72846488364282292471103628),(87,309521583664707542089382207513),(90,549707643026093256057979797638),(91,7969714099905612628008),(92,38387564173822132971020313),(93,86867928932439),(94,2535603292888472269315779217039385),(95,1135039063399112893),(97,1040449724912705576),(98,2576175539736601690325922725101645),(101,38387564200847579160322073),(102,1008892088639037473),(103,479152967234883702611874649272390508601369),(104,2292184664666116030829683314130976),(108,16174981321),(110,1843241),(111,314474553079750605192651513876),(114,7121298999745717608488),(115,1842018978516606982),(116,16711852118),(117,63140865380786217730234581425758191620),(119,954848893110493205),(121,874017103607259134218628964361),(124,1008889889078911009),(127,4685909891720541683777),(129,84122639949876),(131,7969714103204348854404),(132,972894630990553235),(133,117107988783156),(135,86321931657268),(137,136349709926441),(138,14362312825),(139,117108257234996),(140,86321663090740),(141,8043753310768690602117),(142,117108525670452),(143,117107988668468),(144,990912328974688415),(146,7969862720892540354693),(147,7822122130718134927413),(149,972895730904850567),(150,15436030071),(151,132504910110884),(152,65289927318514504312086568),(153,37480131907821365579317276),(154,14020088513051010891868),(155,76171182113325094168592424),(165,314474553079777631738218061849),(166,959364588171845684),(167,74357830277391297825636392),(168,103366643712052),(169,139104932798665),(170,127006746771496),(171,16980385856),(172,959382182840967301),(173,126038855361805472653574229),(175,1711436583985127484),(176,4501397413886855389213),(178,2163977251044033984646576214705994504262269571654343835680),(187,968376734893375635),(189,38387158345452511361024053),(190,4685864854623078293529),(191,905329638980591656),(192,14093884498192559169583),(193,12986944723789791436832),(195,7822320310543424069684),(196,35062427847049946270531604),(197,38388007003778938716274776),(198,7932969233844632977544),(199,309511609325593316669022961676),(200,435803256654214220941869826184),(202,5172583969057284454204847432867880),(204,1022572628441514911766288195663),(205,983142),(208,544756488549490769625015885969),(211,4686013488806427811913),(212,76775645023134608787054738),(213,37783396443445744883900445),(214,16712081532),(217,131954818097257),(218,72544072527512889412976680),(220,115465624213968196416708655),(222,114852565035850290759737397),(223,77077101390495557019115572),(224,4665503919507254166315983365726358),(230,2576175540341064555076347834392593),(233,126039261338793882034045013),(235,6896306495139223013308140112478214),(236,940937193163751225972681711689),(238,37783064352511172675223568),(242,110510717607976),(244,62870525909568882736169000),(246,7822320292946741272648),(248,38386973837479377619034144),(250,7969961819875954598024),(251,12885893145),(255,77077913371529709350019112),(257,8377363106487111451338147499655208),(258,716158662683582613),(261,119860593467525),(264,9335160505017161687092),(265,95118829191208),(266,11611185192),(268,968391028141760564),(269,11074052136),(270,3925102673373073479327319482048721845156577310),(271,42207857213995476752897974104795373703),(272,107764019208325),(273,11074052148),(274,14295834777),(276,32946549349754469469339697),(277,1040428282690994216),(278,106114751766568),(279,96218475716648),(280,127005338427432),(281,127004801294376),(282,1085494515534463016),(283,56495151379512290357000186244283047956),(284,126456656355462),(285,314474552489441284032781590545),(286,4685864854623413854237),(287,12953043056),(288,103364630200372),(289,106113409269812),(290,136342931841048),(291,792724804889280552),(292,96768164659240),(293,132503634845736),(294,96768164429864),(295,106114751782952),(296,106114751537192),(297,132504104607784),(298,1085457679881642024),(299,386275075690429627804764799041),(300,7969930299079226761256),(301,1531277205459083284),(303,900803494868099159),(304,13577312602188096708653),(305,132503030603816),(307,85767611654165),(308,132503030849576),(310,97318524297256),(312,968391031362994228),(313,130303738839080),(314,4295393304),(315,14020088509750529450037),(318,959370085729984564),(319,9372026980363044241609),(322,106393626158978431892250704),(323,8052958439684968077836288243703814),(324,8377363106487111451338147499679784),(325,631423776611140964169152503860),(326,136896043286552),(327,62870599701049876713406504),(329,111225640025578960065405001),(331,15101075582),(332,8301994206003068969000),(333,609136020532996767301737037958),(334,127007888285736),(337,8191345248066774179987),(338,41875225674211459761850737610986848392),(339,959372834509135924),(343,76171514195253017483747380),(344,534836343918515799165768106014),(345,97866803617844),(346,2271904729128305565936462770585606),(347,74770079350823),(349,1121513415471693864),(351,81373725884456),(354,1035918083376594984),(355,517283698603256940415338371092176792264774),(356,6862981519123384008744),(357,72845455265533977341075592),(358,1144046810798473288),(359,9076883578784056729640),(360,129755525840936),(361,103915459944500),(362,8892344071655152361618),(363,72845824371577529225871400),(364,132506654711848),(367,12544222867120810598453),(368,84122438541352),(371,117661972242536),(372,12550823988),(373,12013690932),(375,792724803009544232),(377,15436013655),(380,139104396042404),(381,1085453832127152168),(382,103366039732276),(383,103366039601204),(384,97867541938228),(386,103365100077108),(390,10200981545),(398,140200551743647),(399,4204037599480646630904705795870343019765563440),(404,812122821762973238486863757380),(405,16711868629),(411,1819487788119474205),(414,139101174472756),(417,2576175540340142186356811485421599),(418,126457259958377),(425,106115557187636),(426,106115557081245),(428,103916399468596),(429,139100906020916),(432,106115556941876),(439,139100905775156),(444,959377231817392261),(449,123709085523984),(450,106115690905630),(451,1139529467276009619),(452,58337201659966613343051918),(453,140200686117036),(457,1121466133787828321),(459,487303126885849985666127102890798314111020),(463,132506655056079),(487,1080973871396167761),(489,8376949640860924514815124446044242),(492,783716505653289012),(496,8302025744948517314766),(497,54504960150234700260387877024921362500),(499,2576175541247426891916886722117661),(509,609136323133382041685091147919),(511,14093884494344469569567),(514,986407079945412756),(523,314474552710815725917550682143),(531,224306412503116),(537,106389051208817216156344337),(543,524947030216791854562606645380),(552,774709306331340932),(554,16711139392),(556,63477289743554284053985877395667230728),(557,14093884498194371043399),(560,131954817900625),(562,968384434159108228),(563,57429843203459589640183950),(568,9076770979996205965462),(571,16979525696),(573,2352999700990719471290941993885716),(590,314473344264638476052802560022),(596,716156463324733575),(600,4868332962466785702914012541493383),(601,1080987069898621072),(602,130857387475110),(607,103367843513966311968006217),(614,37782510954694210417598493),(620,12544200349672429617172),(623,2352999702199755993894608833871892),(633,12617996333166656798742),(635,12618126937555850543126),(636,108313439240333),(637,12885336089),(640,954873078675611673),(647,999917878962077846),(650,123709488275657),(656,314474552489441284032781615133),(661,138552692973661),(679,2039910),(682,1135023664799686749),(694,105563317338165),(699,116558702321757),(708,111225344864155832655675433),(709,945889557857643573877366472783),(718,65289410746611903988179080),(719,69521204585161854402232454),(724,309514329519480530407497375761),(729,123709353959577),(730,1135012671898640540),(735,1135030266232471759),(737,1135030266232471708),(739,2454463750953809599533818548191264),(751,7261830582517546880698291272876055),(752,4685900878472496381983),(757,29017724957496355706208286),(765,2576175538829538359203331123642448),(784,9076811512392852299977),(786,127007888842916),(789,13872523567109692366921),(804,1116976278525190197),(811,14093884498193632993367),(813,35062427820024499074736153),(814,139103053717710),(823,172883050861806457100675712488001159561236),(828,115457101795697490986917919),(829,8191327264457342091428),(830,4575283472122610548780),(836,972895731307413637),(846,8302007723402242588808),(850,37782363340203724858834988),(851,1148544913740849359),(853,124258303909940),(856,67103463518287554891948182),(858,7969961819875954598036),(860,117661972242528),(861,63474551769297054193658676232479154225),(864,136905774579814),(866,63145794036039534116643755205296193581),(871,279805582297442758076450619465),(875,96768030212136),(877,2576165634402566604937207688192029),(878,1711436585126035516),(879,4990007617582904262690735348285575),(883,1720444882952634419),(886,309512818362206001125912772628),(889,66498779238544706425299091),(890,954868682239672373),(898,124807187431476),(900,1126035162276708530),(929,14093884491595690663998),(930,1139531116677685405),(941,812122821726039217393512292420),(942,1117009262330716185),(945,2576158208878172437911143644332064),(950,8377635460247557398709697350615090),(951,314474553079777631738687561757),(955,1720444884026638398),(957,32071195498580538706124423652719689816),(975,14295277620),(987,106389936675054051691593757),(989,216055242866692),(994,224851335888900),(995,7748791630851748451635522590867503),(997,2109610786955935926285395390889992),(998,2393564521407059343750802237300767),(999,3547445),(1000,1008889885857685557),(1010,9371648620262064889941),(1012,3350811),(1013,103915527053364),(1014,103363288014900),(1015,954848891298914397),(1016,3547423),(1017,10201538625),(1018,3252517),(1020,7969952822025031721012),(1022,3252519),(1024,119861063303365),(1025,124807187562548),(1026,106389641527147773028409361),(1027,216060075294796),(1028,217709342736460),(1031,968391031027605556),(1033,1112505669616173108),(1036,132506654711860),(1037,1017930077441392789),(1040,76171182090801048517583012),(1042,16712081534),(1044,5111761499651504259858722649800861),(1045,314466089676631058707153936406),(1046,37783101318059662709833774),(1047,1143997876692066357),(1048,139653412757623),(1049,93093376058321316285399060),(1050,3252549),(1051,106390084249006641569308697),(1052,3252551),(1055,139100905914420),(1058,314470925933311835586848563217),(1059,999917878962077875),(1060,16980295892),(1061,4685981958111478079561),(1062,299617156656100326264434589725),(1066,124805576818740),(1068,8117414155484079988869),(1072,968361341596360756),(1078,2576175540340363448195508410384416),(1084,959350843269857414),(1085,90170222338100),(1088,103366958002694580072947734),(1089,117108257235078),(1094,17114800192),(1095,34156250045217882449068076),(1097,1711436585125765173),(1099,16711868569),(1100,3383655),(1103,3481959),(1108,279805582297442755326731616278),(1109,139642339319839),(1115,3481969),(1117,725165861937610782),(1119,12618117933655130808342),(1131,106389641527147772021833753),(1133,1139542110049198132),(1142,954848893111279751),(1147,2576175539736011340464121482543136),(1160,968391028141875336),(1198,16711688318),(1202,66498779337642040034902068),(1208,9187469457737461080260),(1210,7261516148468168042114743429423177),(1211,871543943390394558302225358921),(1212,534854480019500388186961190964),(1213,9408965504507206557855),(1215,2353039319605706712966174352154692),(1216,14020097521899533074524),(1217,1135039062661013700),(1235,14020088513049064284205),(1252,1008923978503233625),(1253,126458199482487),(1254,15385147571205036466236),(1256,9371905340287721914396),(1258,725163654659670032),(1260,12886147193),(1262,8486204919017993150497),(1271,279805582297411222430007156758),(1272,954873080286290009),(1273,103366958043230825345597513),(1275,131956831363177),(1276,314470925933343368481358725158),(1278,5756068781163868618805),(1279,14093884498194169839678),(1283,121510330744989),(1285,85768416796697),(1287,9408879927867479834831),(1288,3383639),(1289,113643639274794003492175945),(1290,3416445),(1291,2535588435190149223542019976560672),(1292,959364588171894836),(1294,105563317805080),(1295,14093884498193834369086),(1300,3383679),(1301,968391031362986036),(1302,14056991008397483294782),(1304,990910129816936500),(1305,87421443301508),(1309,2576175539736601708340871393149008),(1310,8302007698110253547656),(1311,106115691282591),(1312,7969862721992052097160),(1313,977347095474798616),(1314,972894630654926900),(1318,309521584181288440345229762577),(1319,14093884496543895789647),(1322,106390158108042179712901137),(1323,3137889),(1326,3416405),(1328,16711950460),(1330,63140905975324750946952262498361131036),(1331,3514721),(1332,9076838540038265684103),(1334,3449173),(1336,117107988676660),(1337,106389051190796770332639261),(1338,1013428127148482695),(1343,56494725339962520523142921374530584580),(1346,7969961801734012739720),(1349,999917878961823879),(1350,139102516387892),(1351,8523395679932774604932),(1352,106390084249003342497554457),(1353,871547570758171728896317431833),(1355,702645114753835061),(1356,3320765255823988736044),(1357,103364630306868),(1358,117110606028852),(1359,135802303840308),(1365,29319661241973535297241117),(1367,3514709),(1368,5608481308422950846488),(1370,10201538613),(1371,3449209),(1372,16174252096),(1374,1783478785128718412),(1375,9335052421375286984858),(1379,968358042658717828),(1380,118207768879236),(1381,9187437930889862127668),(1384,14020097521897922011165),(1386,135800693096500),(1387,85772108210197),(1388,1017930623573082164),(1389,1693419987257696329),(1391,106390158035981836896297033),(1392,116561655111769),(1394,86321931657350),(1397,132506319167540),(1399,108203214755541697383768111),(1400,14094316844858378952807),(1401,86321663098932),(1402,72845455346594921403482248),(1403,136905708183753),(1405,3449175),(1406,314473344264683517546634403869),(1407,2576168111189302633407583976308806),(1408,3449161),(1410,2109610786955935926285395525107720),(1411,2109610787560398836092710112460808),(1412,12885893173),(1415,3320792278522472734724),(1416,1135039062660972740),(1418,116009483796532),(1420,106389051190797869844267039),(1421,66498779337617298539855896),(1422,63140865388213858150558444841800679468),(1424,2535603292888472287334577115463712),(1431,309521886338924840862033125405),(1432,139103389196452),(1434,977398229745565748),(1435,108312969494662),(1438,3320765255824928448516),(1440,126455515504777),(1441,15168208933),(1442,102762273731957281459183645),(1444,14020097521899197399100),(1445,2393564522011669832017055712854048),(1448,314474553374930035568724746310),(1450,2535603292888472296343975930331168),(1452,140204578291884),(1454,3514697),(1457,15348632374980956061728),(1458,1108012517093875847),(1459,559598468327831592215935361044),(1460,107763146588212),(1463,85768417288277),(1465,812120101089506725772176596997),(1467,4132561614353581309996),(1469,11073388584),(1470,124257967702056),(1476,14020088513048594522141),(1477,990910679573217413),(1478,2292179711696774792755625400336416),(1479,16712081472),(1480,106390158035981836895903773),(1481,106115557081140),(1483,12885237785),(1489,1139548159443697837),(1490,16711876823),(1493,140196055031861),(1495,136905708183705),(1501,13872496542763149090889),(1504,8523368657784918974599),(1505,9408947493956987871391),(1506,309514329519480530407497400349),(1509,4868332964281059952614886513688712),(1510,16980582526),(1511,120960709206217),(1512,7969709598505209872532),(1513,631419243840446817494164095028),(1514,16711688304),(1515,38388006895680449608409117),(1520,138548934582325),(1521,9298167940976811319452),(1527,66497856833787026402869393),(1529,103064763441275221303656456),(1531,954846692007223385),(1533,139101174472878),(1537,38388007003775639510253630),(1538,972869339471618183),(1544,16711950400),(1549,38388007003775639376035900),(1559,8855473099851636269140),(1562,138552693170293),(1563,12885893161),(1565,9113664467040757555333),(1567,15101075580),(1570,15100477504),(1571,16644571177),(1579,138548934615101),(1588,1837530776884428881),(1594,2576175540340474259280834415018016),(1595,106390158035981287140532256),(1601,106389641527145573804253216),(1609,14020088509750529368109),(1611,108203214755541699262603271),(1613,16980123760),(1615,8322416704),(1617,69277554966592),(1621,122609975935006),(1622,7748752016770491319457928652120096),(1625,990909029500002437),(1630,2576175539736011340464119670374431),(1631,1824027674583752780),(1632,1783495277937418316),(1633,1121517267924459668),(1647,2576168112700718175857000131002400),(1652,62870636590033325060661384),(1657,2535600813381616266737337235669021),(1660,106389641527148872808988745),(1661,13909281932424078098464),(1668,13872496543862660702281),(1671,1013431426824708302),(1673,299617157098894243277373513760),(1681,972864940955279495),(1682,108203214796074095909396553),(1683,14093884491596093440062),(1685,2292184663456931934276724996833312),(1689,106692315812004387575529560),(1692,16577495204),(1697,1837521980522930254),(1699,15839584420),(1707,111225861386504544165945392),(1710,16711868617),(1722,12544222866020157857817),(1731,129756667912356),(1735,15385021453371428806681),(1736,972894631594926228),(1738,9076798002144061571207),(1741,74357461301979076927676551),(1742,139104396001444),(1744,1139528917520589001),(1747,9335025395928627650713),(1748,1139528917520195737),(1751,12987449133546267705432),(1761,1135039063399170237),(1762,9076798003793396162695),(1764,17114800344),(1766,314470019017617729175188652064),(1785,61147063979169079650284075099575926860),(1789,10201079861),(1790,1842018980395655174),(1794,1080990362527146057),(1795,999917878961578119),(1799,106389051217824415410806801),(1803,2292169806060655839924442538180616),(1814,559598469213288835045818826837),(1820,7121289985950399848601),(1828,963883583378350217),(1839,711654512695975969),(1841,17046642807),(1845,7464233777429770646554098381996108),(1851,14497276024),(1855,16711123056),(1857,136903762026520),(1858,1108016365720846471),(1861,972865490711109768),(1863,102767402269087193088303124),(1884,2576168111189302646918382388240409),(1885,106390158035981836896362576),(1887,7969952812676565639318),(1895,14093884498193834369118),(1896,13577312605488242360365),(1899,933444573054567718107344601165),(1904,6936696433977169444957),(1909,74357129229057799958372487),(1925,786473),(1932,139100905013276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c17f870517a5 0x3c61538361023a 0x34cc3398b7b1a8d 0x3c4497859b01ef) (w 0xac11983f7019e 0x3c607b861c819f 0x160c2cd8965125d 0x12340e580cf01e2)) (q (w 0x261c4c68995128e 0x1ee015807b0986 0x2c067c23314d1 0x20043a4870905d6) (w 0x2dec31886a70c76 0x1cb40218055053a 0x2c22021c02b0986 0x65202ac0430f2a))) (q (q (w 0x1e54015804301b2 0x8240b640f18086 0x2cdc202807704aa 0x364415f842f0016) (w 0x2f044078117141e 0x3de3ca84c30a8e 0x10c07b87951439 0x3c43ca81f70056)) (q (w 0x97207bc04300aa 0x3dc0ff8bc31032 0x1cb402a80f10d3e 0x10e02187930086) (w 0x30dc0214055861e 0x10c18c805500ba 0x244443c816c8087 0x16e451889d880ab)))) (q (q (q (w 0x17fc2fc842f0f16 0x2eac4ca802b0086 0x2560fc809481e3 0x3de75f811b158d) (w 0x17fc2e48cf3125e 0x10c2fa898d0bf2 0x23209dc02b0a8e 0x23e4497807d0236)) (q (w 0x4c409d81cf0392 0x6cc48985390a8e 0x130c3b5898d1956 0x17e42ff85f50056) (w 0x2c2407884010086 0x3de2a380f68237 0x71472f807d00a9 0xc4408d40558a8e))) (q (q (w 0x364208dcb090f2a 0x4ee2618547022e 0x17e4217811b13b2 0x50601580430bfe) (w 0x1760a0811b00b9 0x264403d812d1a25 0x10c30185f50b92 0x3c438587510802)) (q (w 0x6cc02e81410236 0x32ac02e84010396 0x10bc16b80430ed6 0xac02185ff0bf2) (w 0x17d44c6405d8236 0xc3c02ec05d0086 0x1ec09d891280f7 0x10c2ff85f9085e))))) (q (q (q (q (w 0x17602e83190056 0x1ee4928da1122d 0xde4659850b0549 0x1ec3c5806681e3) (w 0x17fc2fc842f0056 0x261a033c05d0086 0x3c4005407b80ba 0x1ec1de80831222)) (q (w 0xac2a3813101ee 0x17fc2fc842f0bea 0x19c55a87510086 0x1b7a033c30f1612) (w 0x474538846517c6 0xef46c88a4509ca 0x3c62a18a2b1b42 0x1cb4033813b122e))) (q (q (w 0x10bc2fa802b0986 0x17402185ff0bf2 0x3c403d405d8622 0xac261872d00ba) (w 0x17fc2fc842f0bea 0x320c6f940438086 0x176c2eb894d12a6 0x22dc2b88745132e)) (q (w 0x232c533848d1192 0x20c43998d13132a 0x26444f8870f0086 0x19e3a887ac80bb) (w 0x2dda03dc60b0e62 0x172078c981134e 0x265a02ec04300f6 0x68405a40f78086)))) (q (q (q (w 0x4f40ba8d9b0d62 0x171c2e48583013a 0x123407b87191a26 0x7ec264842d0e1e) (w 0x34c0b7411b8e5e 0xddc05181b1035e 0x1f412880e51796 0x186c21383cf0fd2)) (q (w 0x176c1ff8b190306 0x25543f88a2914ce 0x1c6446688c11196 0x279c31583690e8a) (w 0x10c08d89c113ca 0x15c421689f10c16 0x17458481fb030a 0x28e73185c680bb))) (q (q (w 0x10c398806700b9 0xc2c498405d8c16 0x1f944e340678b2a 0x16546f9893a81a7) (w 0x22dc4658a670306 0x19f208dc48d1192 0x24d41498ed10b32 0x34c2eb811b185e)) (q (w 0x22dc2468d130b8e 0x1c3c41887331192 0x46c3f785c68237 0x10c4188991091a) (w 0x46e2b889f10e1e 0x1c3c02180d30145 0x86c40d40a393e2 0x264033818d0c62)))))) (q (q (q (q (q (w 0xf4402c8cc1106a 0x5e428b82e10016 0x2afc04e813d1b36 0x17242c1855516ba) (w 0x1ccc68985c71196 0x1c3c24680a30e32 0x46c39784c913e2 0x242a02cc05d1322)) (q (w 0x165448689250e8a 0x344c2e385db0b26 0x249c4908719091a 0x10b425680591232) (w 0x27c4387860b0086 0x12346f989a080b3 0x254a02ec8c9116e 0x232445b85731be6))) (q (q (w 0x344c2c885930bb6 0x20c4399848d0b8e 0x6ea033c70f0086 0x2c425983890322) (w 0x634086800b043e 0x19c09e82a305c2 0x164418588bb00ba 0x1724229860b0b26)) (q (w 0x3dc2ed85830ae6 0x27c424685c70e66 0x1c3c02188311a26 0x10f403d813280bb) (w 0x3dc02e8c2f0526 0x171c4648573116e 0x10c41887331a26 0x61422989f10e1e)))) (q (q (q (w 0x1a34329405d891a 0x4f428b8e6b0e06 0x12342c98591013a 0x22dc2b985c90e5e) (w 0x171c07b89891192 0xfc473187331a26 0x27c4387804300ba 0x247a02ec48d08a6)) (q (w 0x232445b848d1be6 0x10c49389190c56 0xecc10d867a80cf 0x19041f88a8f07c6) (w 0x2434660883900ce 0x15cc2ed85930b22 0x344c2e38b5d0b92 0x15bc31587191196))) (q (q (w 0x123402e8919124e 0x182c02184ef0e62 0x264422989f10e1e 0x279c24680a280bb) (w 0x15dc2e3407b8086 0x26638c870f091a 0x2b44d18251018d 0x2554185807d03de)) (q (w 0x171c5c8847f079e 0x2704490893d0b2a 0x1ccc4658a670132 0x10bc02e807b0e32) (w 0x261c4f8870f00b2 0x10c73140598622 0x1c6404e8d1280bb 0x22dc6f9409d8e1e))))) (q (q (q (q (w 0x12344c780a39192 0x1c3c38c87330862 0x1f140178ae48163 0x39ac3b682e502c6) (w 0x19041f183b709a6 0x4f415182e10162 0x230427788bb013a 0x22dc2c185db0b92)) (q (w 0x20e465f830b1192 0x12342e385931982 0x175c21885cd084e 0x1ccc4658b5d1a26) (w 0x2cc204ec70f0e32 0x26c0d180270c62 0x7ac0338369151e 0x15bc4868915124a))) (q (q (w 0x182c3988593013a 0x176c2e685d70b92 0xc2c24685c70b06 0x1c3c38c8d1313e2) (w 0x262402c843101ee 0x9e4c383111322 0x25c0558bfb1c71 0x94406480c700cf)) (q (w 0xc2c03e81ef1346 0x279423f83cf12aa 0x16540d585c71722 0x2644e08921127a) (w 0x1c6439988cb14ce 0x1644f8870f00f6 0x32203dc311004e 0x26641288bcb00ce)))) (q (q (q (w 0x252c03e81ef0616 0x26dc2ed847f079e 0x245c0d5884d0b8e 0xc4449981ed0e32) (w 0x9c03d89ab1372 0x182c02180590852 0x328a013c9f10e1e 0x1c3c2e385930616)) (q (w 0x58a02cc05d0d6e 0x2024143802f15ca 0x15c421740678b9e 0x19c4ad821d015a) (w 0x32406380911592 0x1f40fc8263012a 0x123c240860d1212 0x10c277805908fe))) (q (q (w 0x299c0c188c314ba 0x1c3c02e87331196 0xc2c35b8ca280b3 0x185c247848103ba) (w 0x232c53380590c36 0x271c493805d0e66 0x1adc4f8870f0086 0x8541404059804e)) (q (w 0x19e1858ab880bb 0x1c6438785c70b26 0x974080817680f7 0x98c0f48ce90596) (w 0x27544a488fb00fa 0x3c40244095830a 0x297435b84db0dd6 0x1c6439988c3142a))))))) (q (q (q (q (q (q (w 0x2bd2024c5d70e1e 0x58c4798ac90122 0x2460c289d5031a 0xa8c0b885bf0169) (w 0x1dc17088f31592 0x124071809100fa 0xbc18580950f42 0x29743058cc1050e)) (q (w 0x299c0c18c771186 0x1c3c38c87331196 0x183423f85d70b92 0x61403d848f13aa) (w 0x1640138ab50bb6 0x774033404993e2 0x186c30b848f0902 0x299c01386b70092))) (q (q (w 0x16438c87331196 0xc444c489f10e1e 0x2dbc30e4049930e 0x16631588cb14ce) (w 0x230c50a873901e1 0x19c2e685d70c56 0x60c35b80590c1a 0x3dc31588cb14ce)) (q (w 0x1664f880270092 0x77449887a11281 0x185c185848f0902 0x299c02c861b0f6e) (w 0x27c407b862b1196 0x16602480270d6e 0x2b444e287a10de9 0x1c6439988c3142a)))) (q (q (q (w 0x24d402189c70e1e 0x12401389f100b2 0x43411b4027930e 0x12638780e30202) (w 0x3c31d82611065 0x263c6a186311532 0x1ddc69387430d2e 0x39421f83770dce)) (q (w 0x23e403e825110b2 0x3c644c88a5507fe 0x1c3c4c28947132a 0x1f3c38c818513e2) (w 0x2d744608a29119a 0x232445b88cb14ce 0x16142c985830c56 0x183c30981c50b22))) (q (q (w 0x1a34742400f804e 0x263c3978e6b0c62 0x16646488b70146 0x6340cf817105c1) (w 0x16142c9805880cf 0x1a5400c40598b22 0x19c57280590e86 0x26144ca8f191322)) (q (w 0x22dc4608a29030a 0x164c2c1862b1192 0x184c18581c5001e 0x14aa007c02701ee) (w 0xc2c00cc9850f42 0x1bec28b400f801e 0x132c0b883d101c2 0x4f402982e10826))))) (q (q (q (q (w 0x176c4c28947031a 0x2ae202cc5c90c22 0x11844c282530ef6 0x71402480590c2a) (w 0x2b7c5ae88c314ba 0x3dc31588cb14ce 0xc2c4f88027001e 0x262418889871226)) (q (w 0xbdc3188b42801f 0x1f1c3478337131e 0x1e8465f89911cd6 0x1bc437583b3076a) (w 0x6ac5a284d9132a 0x261c4978267130a 0x230c52e88cd0f9e 0x232445b88c11452))) (q (q (w 0x175c38787190e66 0x3dc30786110b9a 0x27c4013800f0616 0x26542468c9a804f) (w 0x15dc4c281ab0c2a 0x9c4f88987125e 0x1c6439988cb14ce 0x3c185870f01ee)) (q (w 0x6ca007c98913e2 0x18fa00cc00f0032 0x1a0c10a80a9004a 0x176c4a380259c72) (w 0xd541d8837718ea 0x18c40fd8995059e 0x261412987a10e5e 0x1c644f881b3068a)))) (q (q (q (w 0xc2c489800f0032 0x299c6d7402781ee 0x23e4475807d018e 0xcc2ed81cf13fe) (w 0x1cbc0e28719128e 0xd1431881b3073e 0xd541d88377004a 0x1cbc3188995059e)) (q (w 0xd144c282530f42 0x640e289f10366 0x9c00780f70616 0x23e200cc3111226) (w 0x1b5c205807d0b52 0x23641068a6d09b2 0x327c568834d0dda 0x15dc4c2866b04a6))) (q (q (w 0x6cc49782671226 0xc2c07b89f1130e 0x3e188800f0032 0x262200cc1fb0761) (w 0x2f344c9400f801e 0x2da012c593132a 0x79c09e85530046 0xce1cd84fa804f)) (q (w 0x3732024c1e71509 0x1244a385db03a2 0x154c011868f05c2 0x264c0048913131e) (w 0xcc246852f0802 0x244c01389468047 0xcc011837d1326 0x8e4c88401004a)))))) (q (q (q (q (q (w 0x964c381530e69 0x8e01189930e52 0x8c013c7991325 0xce38087688047) (w 0x1922024c309122d 0x16601189c31b52 0x16419580231311 0x247c33089168047)) (q (w 0x19e33f86d880b3 0xa6a03dc0230aed 0x225c4fe8a97179e 0x130c2a28cc31716) (w 0x264c004872900f6 0x2c6a011c5830046 0x130c27789230222 0x166c49f89c30612))) (q (q (w 0x8c2c189e90b26 0x330c0888dfa80f7 0x2462c1859b125e 0x24418488971249) (w 0xc1c011807b0a56 0x24ec088891e8047 0x2464e8892680f7 0x8e01188970fa1)) (q (w 0x8c04ac54b1749 0x1e742b640239326 0x263204cc023012f 0x264c04c832b0a56) (w 0x17c42f983e08133 0x2761db8b728137 0x26604c80951325 0x8c051c0071309)))) (q (q (q (w 0x29fa011c0991326 0x21c04e409994ba 0x24c02e4087876e 0x18fc110868a80bb) (w 0x4141704045808a 0x4f452086b50127 0x59c08082e0813b 0xb8409240a982d6)) (q (w 0x2b605481391592 0x2c65278a5715bd 0x154424d83e504b1 0x9dc0ec8a98816b) (w 0x2de38a8a5d142a 0x19ba03fc22700fd 0x39aa063c5db0396 0x247c02c868f1a4a))) (q (q (w 0x1b9437784bb0612 0x297444c88b709b6 0xed444388851116 0x1c5424684df0c3a) (w 0x264c2a289888193 0x3d40f080c881a7 0x1d4428c80091226 0x8c06980a10092)) (q (w 0x152c3e840499326 0x25c41789930092 0xd3405e40499326 0x2f144ef40978e26) (w 0x39aa050c9dd1276 0x22dc0dc8ed1016e 0x17341da88991452 0x221c442888b0bae))))) (q (q (q (q (w 0x235c33784df1a56 0x1c7c347848d0e2a 0x28450580b78cc2 0x3a3a064c009091a) (w 0x19cc46c820d14da 0xd3451d8ad10dda 0x1984064890b124a 0x24011848d0142)) (q (w 0x35d2050c7151326 0x122c5368013167a 0x1bb40c784570b9a 0xd3466f809711b2) (w 0x1c7c39c8ad103aa 0x26c44db89330d1e 0x2401180a1122e 0x262407789911326))) (q (q (w 0x2864c985190a8a 0x944072805d147d 0x251c339898511f2 0x1fdc10786ed0662) (w 0x31451d8677197e 0x21c0ef89950bf6 0x1c7c33080b7018e 0x146407a854f0d1e)) (q (w 0x2624489848d0e2a 0x2844c889870a8a 0x1ec2011c9930046 0x264c2a580230736) (w 0x264c2a5898d0092 0x2fcc26c4023932e 0x8e18680228093 0x8c4c9879109f5)))) (q (q (q (w 0xaac5c640239226 0x8e0118e7680bb 0x21e2f98d0f0135 0x11c2010c0210045) (w 0x702011c00b027e 0x26e09e85f703e6 0x2e3c4c98d5d0041 0x2d0436b40219326)) (q (w 0x37ec01040a18492 0x251c00b89948043 0x264c44b8020816f 0xf742f18afe8043) (w 0x25ec37e83fa818f 0x2fbc1c540c98e56 0x394115835481a7 0xd9427c40e184a2))) (q (q (w 0x131c37984eb033a 0xb840b140ef82e2 0x1b3c4e6888681e3 0x2c1a07ac48d0c2a) (w 0x123c080c3d70cd2 0x2d2a030c1e300c2 0x4160ed859b099a 0x436691888302d9)) (q (w 0x46e158888302cd 0xf1410d869d0089 0x18e4116868a808b 0x166c59041258dae) (w 0x385a096c713069a 0x212c4c341338b36 0x26844258998827b 0x1ba407941419346)))))))) (q (q (q (q (q (q (q (w 0x69c4c541439c2e 0x261c4cb89910042 0x1e4448a4145931a 0x5143c2899282a7) (w 0x5be010898a828b 0x43603e855f0219 0x7545488143012d 0x19841eb848d0a46)) (q (w 0x223c36440978b36 0x19dc33a8229116e 0x4b450b888b0e7a 0x1c4c281db0c3a) (w 0x172c2e880971226 0x1984389859b01ea 0x263c4ca8be1091a 0x240b785231322))) (q (q (w 0x2a4204bc1451326 0x166c2918b0501e6 0x25c49740f383aa 0x3d60f7810c812f) (w 0x25e4c68097130d 0x4364ca830908ed 0x249c4ad80f51211 0x1c49340f5938e)) (q (w 0x22c489412d9352 0x10040a2c9890287 0x25c0b7810d013e 0x5d6051891282e3) (w 0x24920bbc7851329 0x23dc4cb4179844a 0x166c1a687130a4e 0x4b42e9876e8307)))) (q (q (q (w 0x26444468183051a 0x4c132808e8307 0x1bb4249848b18d2 0x3ec5558189031e) (w 0x166c1a687130a36 0x23e0c189928027 0x3ee1cd87510f61 0x264c2008a431b91)) (q (w 0x23c18489910026 0x5c404b808f01f6 0x76c0ba401382de 0x24bc4c9801303aa) (w 0x264c5308013931a 0x25e6228012811f 0x3ee4c980071225 0x25a0b8cdc90259))) (q (q (w 0x29844c941758612 0x28f404981668307 0x6260f98c3b1466 0x27e4436807d056d) (w 0x73445581c711f2 0x2ebc0c489470bce 0xbcc19f876b1226 0x6262ab854f0012)) (q (w 0x6240c6c78f132d 0x1ce40b089888313 0x60c06e8189031a 0x262c04b80131326) (w 0x26444c3802102ea 0xc242d9891282c3 0x5d604b81610026 0x8f44a38a331479))))) (q (q (q (q (w 0x244c4c48083008a 0x1d442b0878f132e 0x264c0ba816f0612 0x25c04781610026) (w 0x4e497801301ba 0x369a047c84b1319 0xe44c240978df2 0x20ac4a941619326)) (q (w 0x4a40f3848d0a46 0x2bdc0b4816d1362 0x1e1437c82e113c2 0x1ec2af8da7070e) (w 0x274c4ef8309123e 0x260a0bac1850012 0xf0421289710e06 0xb840b641838ab6))) (q (q (w 0x256c2af82a303ce 0x6143c289270122 0x22a42e481898b7a 0x3d20c7c84b13de) (w 0x3d60e881e30f0a 0x6220c7c84b031e 0x1eea0c4c5c90baa 0x1fec3ad84c10022)) (q (w 0x28441448b0113e6 0x186c01888851112 0x123433083d7160e 0x62407a81918a46) (w 0x9207ac84b031e 0x3d45218913012e 0x4c4c58175013e 0x84086898d1326)))) (q (q (q (w 0x194054402582c2 0x5dc3d8406583ce 0x5841cd8993004a 0x26da012c161060e) (w 0x27c4c4409782f2 0x94010803c81eb 0x964c98a611322 0x5bc0cd813d1319)) (q (w 0x25c42dd8b10807b 0x1bdc37c87510782 0x4c01e855b0e6a 0x264a01ec993004a) (w 0xf64c2803d12ba 0x281a086c1911151 0x60c210859f07d2 0x241e0810903ca))) (q (q (w 0xc2401e41098ab6 0x157c032403d9322 0x2448f807b12a6 0x3a0c4c9407b830a) (w 0x444032413d807a 0x244032895a82c3 0x2466e48185124e 0x17542e98993027a)) (q (w 0xf4010898b131a 0x74408641758026 0xa34425817082ef 0x245c003899882e3) (w 0x1cd20b8c171000f 0x1ee03d80170d82 0x1ec0bb884b0121 0x4c4c98171130e)))))) (q (q (q (q (q (w 0xf44c680251316 0x42409e81750042 0x943a880131326 0xf4489407b8042) (w 0x1ec18389930146 0x264c608803d9322 0x74489407b8612 0xf601e801300f6)) (q (w 0x26aa03dc08f0a9d 0x153c03d89af0296 0xf4012899308aa 0x28c0a9407b82de) (w 0x1c146884b025a 0x8403d898d1316 0x19dc0de407b9326 0x1bb4557820f11ba))) (q (q (w 0x23e2c9834104b6 0x9dc33b86e9072d 0x285444f81bd0eb2 0x19841a0886b10de) (w 0x1c4c246897f076a 0x164c25c86cf0b96 0x1d6437485de8123 0x210c4208a151132)) (q (w 0x24444080310826 0x1fd43fe808f1bfa 0x172c2e88abd084e 0x25fc36783b5076e) (w 0x148c4c484b90b26 0x1c4c33083d7091a 0xf44c387230682 0x262c4c6802500f6)))) (q (q (q (w 0x1ec183819b0042 0x262405c84548063 0x26340b7803d1326 0x122c1ef809880f7) (w 0x3f42fd8aff11ca 0x174c063865701da 0x12e439c868f01be 0x2612047c5930a36)) (q (w 0xc2403dc07b01f6 0xf601e89888123 0x1d4404ccdc90f61 0x2448f85670736) (w 0x2e66fd807a8147 0x2e42b38dc9132d 0xf44c980a3011e 0x844c6898b00f6))) (q (q (w 0x9401884010122 0x264c60880319322 0x2a4102806480f7 0x23e184807a80cb) (w 0x251c2b281fd00c9 0x14741a180659226 0x261c39184b907ae 0x5bc047803d0a9e)) (q (w 0x4c012803100f6 0x634018403d9326 0x108a01ec03d1326 0x179c2ce81cd0706) (w 0x244c03281fd0106 0x63439085610682 0x264c0b7803d0612 0x9403d80310026))))) (q (q (q (q (w 0x4e4c8803101ba 0x960098b8f1325 0x6b44c940318612 0xc4489403d8026) (w 0x1ee0b0892e80cb 0x174c08280650abe 0x262c391803d07ae 0x265c0cd80211326)) (q (w 0x265c05b80251312 0x4c4c980250f32 0x4c3c68025060e 0x364003403d9326) (w 0x1e4c980130062 0xf400985d30599 0x25a032c0211316 0x264c00980310f32))) (q (q (w 0x251c597807a811f 0x265c48980170e72 0x1c032808f0e26 0x2624018803d1486) (w 0x1e00989930f1a 0x5e018803d0285 0x1c00b83071335 0x4c35b899317aa)) (q (w 0x26343d28012800f 0x264a003c0071326 0xf600980178f4a 0x1961eb80ff132d) (w 0x7c45a483a11459 0x164c38a87390ba6 0x262c003809f0682 0x1c8c3c689970042)))) (q (q (q (w 0x262c00989930336 0xf44c680250042 0x148c28d8144800f 0x4c4c987a5131a) (w 0x1c01080311316 0x4e29c898c800f 0x864898311000d 0x25da012c30b000d)) (q (w 0x4458740318b0e 0x263a01ec4130023 0x3dc4c5407b8e5e 0x103421d86dc811f) (w 0x1882048c4870b2e 0x1cbc13f81a90996 0x1eac4c240978a92 0x21a054c0250147))) (q (q (w 0x1b614e806d0be2 0x21e4c680a91321 0x1adc4c580c30365 0x263c0108007010e) (w 0x2de0ab8994810f 0x14d40d580ad125d 0x2dc4c38989040e 0x842a68007130a)) (q (w 0x2b605680208173 0x30c03680250171 0x263c010898b010e 0x28cc08d406d931a) (w 0x26144a382070532 0x2632043c0210ab2 0x69402d40a98152 0x263400380871322))))))) (q (q (q (q (q (q (w 0x89403680250152 0x24c0b5405b8042 0x2612049c02102ce 0x263402d8025052e) (w 0x2a635c800680b7 0x16e03684ef00b6 0x265a036c0251309 0x3b8418f40b98f2a)) (q (w 0x26440d9894702e6 0xf3c12e8b590e56 0xaac127822d0f5a 0x1cc41c2801901ca) (w 0x190402d860b000e 0x39200cc02103f6 0x33e447c858301a6 0x14944c389911c1e))) (q (q (w 0x175401081fb000e 0x64533864100b6 0x261c4c88a131196 0x8408880b9132e) (w 0x1c74320805b0a4a 0x660368007001a 0x281c0db80ef01e1 0x44401680b30192)) (q (w 0xe3c154802103f6 0xb6354824f0462 0x383c47c807d01c1 0x299c01689470baa) (w 0x261c4c88a131196 0x16c29284ef071e 0x84003871d0c82 0x2e400c8355132e)))) (q (q (q (w 0x28cc0b1401980da 0x251c2588883053a 0x7140e4807d04a2 0x123452685c711f2) (w 0x1c3c4c389910366 0x1c7429280210c16 0x190402d859b000e 0x1b400c892f0172)) (q (w 0x344ca8021044a 0x66003808f000e 0x36c2048285033d 0x8cc094814709e6) (w 0x23e403e824d02c6 0xb6451f89471c1e 0x239c4758afb14ce 0xec41bb89ff1806))) (q (q (w 0x1c29284ef0e32 0x190402d80190ba6 0x7ec088898704a6 0xaa2016c06d0042) (w 0x12d47248475074e 0xd5411a86a30462 0x94c277892f005a 0x182c39887ad00da)) (q (w 0x64003800d0ed6 0x220a016c64100b6 0x1f412681630466 0x23e414e82531466) (w 0x306c0e281b3128e 0x166c1a6823b0a42 0x1c292802d17ae 0x190402d80190ba6))))) (q (q (q (q (w 0x84112806d0042 0xb6003800d132a 0x262a03ec1fb0159 0x1f4497402d805a) (w 0x261c4a3853917ae 0x1c0168547013a 0x261400c864100b6 0x1b5a056c021004a)) (q (w 0x4e412982e1166e 0x197457e84711322 0x36a427484e7125e 0x220c4ca8987128e) (w 0x130c098807b013a 0x1c3c056802d0a8e 0x64320805b000e 0x8940108025130a))) (q (q (w 0x30c00740198042 0xb616f8758804b 0x265a03dc8d310ba 0x2b600380190056) (w 0xb2059c0191311 0x1c3878a5d142a 0x10244c3402d8b26 0x164c01688871d76)) (q (w 0x182c4e489950e72 0x16c056817b0032 0x1c05980010c82 0xad2000c0b300a2) (w 0x6042c5803b0d7a 0x239445f8ebb0cae 0x14ac016886b110e 0x182c4e489950e72)))) (q (q (q (w 0x12e400382e70ba6 0x1004424898902f6 0x64320805b0002 0x64012898b015a) (w 0x84003864100b6 0x192c64b80368003 0x324c37484f715de 0x165c16388930d96)) (q (w 0x664194803d0876 0x1e544c88031091a 0x14a4000898f07ae 0x226450888c3142a) (w 0x232c5338b5d1182 0x1c3c5dd88c9116e 0x1e5c4c64019800e 0xd144cb89870032))) (q (q (w 0x1c26880011396 0x894003811500da 0x201a00cc98b0042 0x80c50887fb097e) (w 0xf5c460869916a2 0xd144c387330316 0x1c3c29285d3131e 0x21a012c001000e)) (q (w 0x24c0948987093a 0x16c4c682070ab2 0x44e5870f004a 0x1b41cd80070032) (w 0x89400381150042 0x265a00cc98b0042 0x1c0008019002a 0x96000898e802b)))))) (q (q (q (q (q (w 0x14ac25c83d300f5 0x174c012898905ce 0x64003870f0a4a 0x2a400a87390ea2) (w 0x262c00381150032 0x5403e8020802b 0x130c0ac808c8033 0x7242ed884d1312)) (q (w 0x640fa892f128e 0x441885510106 0x10c4cb802100da 0x33ea012c007002a) (w 0x139c39985db0b06 0x4c4418055128e 0x130c098809d1b52 0x9400789870a8e))) (q (q (w 0x1b400088310e1e 0x5402189970042 0x1482016c60b000e 0x1544a3892f0bb6) (w 0x4c404e80130032 0x9400789870a8e 0x84036802d132a 0x1c00a8043132e)) (q (w 0x2f5c64f400f8c16 0x7d4298892f128e 0x154404189890032 0x199432f83450116) (w 0x84036839b001e 0x1c00a8043132e 0x49a007c001131e 0x14540b68e8b008a)))) (q (q (q (w 0x1e8c10380830f56 0x3c4c6854d0032 0x4e0368021002a 0x4c414c8ac70125) (w 0x26342a6806d040e 0x960108015001e 0x2adc56d8013130d 0x944c48b8911b2)) (q (w 0x2dc00c8739125e 0x263c007898d0a9a 0x84036839b132e 0x1c00a80430002) (w 0x230451484588003 0x2007c8cb16ba 0x8a000c007061e 0x45c5bd82bf15aa))) (q (q (w 0x410c84c30a8e 0x28c432e8113000f 0x439482108027 0x4e4ca80010026) (w 0x4c4ca800d1315 0x6600082ba802b 0x8e08980219326 0x2404580851321)) (q (w 0x8a012c0271326 0x262c0128bcd0002 0x4c00a80211e16 0x2d940054013932a) (w 0x11246e18125153a 0x18c46a3829d16fa 0x560008b7b0e5e 0x150c1f680710841))))) (q (q (q (q (w 0x8600083c104e2 0xbac13e87610e11 0x33c56c40238002 0x1cbc3188d470046) (w 0x42618b7b1c0a 0x96127825c8047 0x9a4117806905dd 0x138409540278002)) (q (w 0x42c08f800b0cba 0x4c489402d8002 0x172401f8eea806f 0x93c11780d1048e) (w 0x2e8c019825d0ce6 0xbf41748701153e 0xce0008b7b067a 0x160c01686db128d))) (q (q (w 0x3404784c30066 0x2c0118a8d125e 0xcf454e8305023e 0x26440108987091a) (w 0x8e0008b7b0f42 0x1a343478e85131d 0x1e8c4c681d50046 0x2a7c4c8811f0016)) (q (w 0x1e8454e83051006 0x7dc497853f067a 0x2dec0108987011e 0x2a3400680370632) (w 0x3608a8001132a 0x2bda011c11f0d11 0x45bd83c11a72 0x360068992805b)))) (q (q (q (w 0x432019c141133d 0x3344c789910ba6 0x244c38033131a 0xb44c5879d179a) (w 0x2a34009832b0f32 0x400689950f36 0x4c5cb80368027 0x3600689950f3a)) (q (w 0x10bc00585791b89 0x28c410c8ad510f6 0x2dec08b80070a8e 0x1e000813b0002) (w 0x417d8aeb06e9 0x91c02581688027 0xf34137800b009a 0x21ec3fc82e906ea))) (q (q (w 0xc1458a8301003a 0x343a881170ab2 0x18e200ec00116f6 0x2fc31d40339006) (w 0x2dec00687511a8e 0x93c5c940378002 0x381c5458a9f048e 0x27ba01dc0011b2a)) (q (w 0xbac0a6403d83a2 0x10e00082a6807f 0x116221804f083d 0xfa011c0010045) (w 0x2d94092403f8002 0x2df456c8449153e 0x1d443188d47006e 0x45bd803f001a))))))))) (q (q (q (q (q (q (q (w 0x1e00389128097 0x104c3ad80910021 0x12340cc803107ae 0xdc4c881b3131e) (w 0x263417483310026 0x7450c830510aa 0x1d4426881170006 0x14a42008b7b001a)) (q (w 0x2d744618a151182 0x244c00088cb14ce 0x46003898b0286 0x21540d982e90025) (w 0x45c0018a19060a 0x45bd800d0ea2 0x10040088bbb1226 0x1c2c003898b0286))) (q (q (w 0xe0008245001a 0x9243cf80410015 0x9ac5bb40078dae 0x32b460d89810b9a) (w 0x20dc54981d514e6 0x230c50a87390b36 0x232c53388c11452 0x1c64385853f0e66)) (q (w 0x263c578803a8023 0x8c4c880150016 0x444c685410f56 0x14fc39988c11452) (w 0x1c642618021130e 0x1c2c3a8808f1316 0x10c497803f001a 0x1a2a008c00116f6)))) (q (q (q (w 0x18940f28273008a 0x1d4406c83c11b0e 0x45bd803f001a 0xf9c549823e8027) (w 0x14b439988cb14ce 0x56000871d0e16 0x2dec01f8253000d 0x25d412340078002)) (q (w 0x9443cb8075132e 0x263c1eb805f11f2 0x263400389910096 0x2d740098987002a) (w 0x1ccc46088cb1132 0x24bc008871d0a5a 0x3438581f70086 0xc645bd803f062e))) (q (q (w 0x6ca008c0030002 0xc640fb8013000e 0xe4c980030022 0x16d46e186d30141) (w 0x34e431c811d078e 0x1cd454f86f715aa 0x24006875116f6 0x18e2003c0010006)) (q (w 0x2da442a83c71b86 0x46000800d0ea2 0x2a7c1d683530591 0xa009c0010e6a) (w 0x9c00840158f22 0x33407c811d0fd6 0x2dec01f800b0032 0x7600080030f3e))))) (q (q (q (q (w 0x1fac1ac82690591 0x41449780218002 0xf5c42585d31322 0x2df431680f28047) (w 0x138c330848d125e 0x9e0088991023a 0x251a018c8250005 0x41420b89d5020e)) (q (w 0x174c291897900c2 0x1cd43cf898d0df2 0xbcc00680310f4a 0x263c0a183d7022e) (w 0xc489855f0012 0x2ec08040318002 0x59c02981c503ce 0x1a01bc52302d2))) (q (q (w 0x2dec01f800b0026 0x1e00080030f3e 0x343a8855b055d 0xa009c0010006) (w 0x84485403b81d2 0x212c2e98921020a 0x19cc02e402187ae 0x16d431f859b0142)) (q (w 0x138c02c848d1216 0x1e340088921023a 0x247c48b8021124e 0xbcc006839b0ea2) (w 0xec016825f0012 0x1e7c01f800b0032 0x1c5bd8b35003a 0x46000860b0006)))) (q (q (q (w 0xf5c4cb878d004d 0x444c789870046 0x2cd43cf825f0016 0x640168007007e) (w 0xec179800d16f6 0x4600080030012 0x4a4519803d128d 0x714099892e8033)) (q (w 0x5a40b3803700a6 0x12341eb86690a46 0xf3458a8aca803b 0x157c00e80190446) (w 0xc44898991022e 0x441898143131e 0xc004800d0076 0x1e9c001400d8002))) (q (q (w 0x265a008c00d130a 0x26444c3884b002a 0x263c4c280110026 0xc004800d0076) (w 0x1c2ab898c801b 0x34785800d0006 0x1e2f380ca8007 0x2ac423f870d08f5)) (q (w 0x19c491891917ee 0x92400588db0206 0x38c01482690592 0x21541d9883f06b6) (w 0x19fc6ce82d11006 0x360008b7b0006 0x92c60281210411 0x294162842f00d6)))))) (q (q (q (q (q (w 0x20c097804f0dae 0xbec5bd80b50186 0xb12008c5510002 0x1eba009c00b00ee) (w 0x56006860b0736 0xc0444380e300dd 0x92c48382e90866 0x4c02686d704c6)) (q (w 0xd1c4da814f0a5e 0x21ec2e1893f0022 0x248c388859305f6 0x54015872d1386) (w 0x182c001800d132a 0x44c58b7b0736 0x341cd87b2801b 0xac4c9400d8c16))) (q (q (w 0xe6c6238003001a 0x462e481c2801b 0x36000800d04e9 0x200c0268079107d) (w 0x21ec17c8d9d0026 0x95a00ac00116f6 0x6629285d30e72 0x544ca8c35132e)) (q (w 0x34001802b05f6 0x3d200ec3150002 0x8c405240218006 0x6404189f707b2) (w 0x8438580a705ce 0x45bd84ef0006 0xc54001802b132e 0x264c489800d003a)))) (q (q (q (w 0x9bc1398032801b 0x660008b7b0dae 0x36000800d04e9 0x7600681490fe5) (w 0xd8454d87ed0015 0x444a340218002 0x75439c8cbd16aa 0x48c14f80d701aa)) (q (w 0x28411c83310036 0x2d9c318880310aa 0x104010892f15ae 0x2dec12982490dae) (w 0x2624006875d0292 0x265439c80030a56 0x265c00683190002 0x1c3400e89850056))) (q (q (w 0x26143d080031312 0x640124011803a 0xbf403882e90dae 0x45bd83610486) (w 0xecc0aa89f68037 0x24bc2bb865b0b8e 0x23e40ef84930036 0x398c3ae8b7b02fe)) (q (w 0x52402b89910056 0x26143058011001a 0xc4c4870d003a 0x3600683190002) (w 0x418288031c59 0x7607381d68023 0x8631d81d30c71 0x264a011c7630cdd))))) (q (q (q (q (w 0x9673f800d801a 0x2f42013c0031311 0x2cbc519892f021e 0x105c39c85d3128e) (w 0x1aac13a898f132e 0x262c39a851b0dee 0x242b388970f1a 0x9401385930e22)) (q (w 0xa64898001001a 0x2484016c5670131 0x343058bd50052 0x261a012c0250ea2) (w 0x9c13a898f00ca 0x2444b898b0f1a 0x244c000800d004a 0x6b400640259322))) (q (q (w 0x41ac8150804f 0x46400f8b688053 0x92c16486d70016 0x45bd88610052) (w 0xc60c38304803f 0x1ce447b83310021 0x1e346ae89971316 0x1d44295800d16f6)) (q (w 0x400189890e22 0x261429981e10626 0x940018bd51312 0x23e2019c027001a) (w 0x16d424780a104c6 0x251c198801f1642 0x15ac39c84170022 0x1e344098735132e)))) (q (q (q (w 0x261c004898f16f6 0x262438887510a56 0x182c00687a7130a 0x78418980010006) (w 0xcc28087a7130a 0x5240068003004e 0x2dec008401f804a 0x7c4c840118002)) (q (w 0x40018030803f 0x10645798b68804b 0x9e0008b7b00e2 0x18e420c827306e9) (w 0xc1442a8b6905d2 0xc60008b7b0602 0x5740378b630181 0x1144174830101c6))) (q (q (w 0x11c1ec825d05c6 0x1b5c00c80a5052a 0x21ec0098005009a 0x7c1cd86b70012) (w 0x345bd85930e22 0x2152002c0010a32 0x221c010806f01c6 0x245c246861d0043)) (q (w 0x1cd41988519000a 0xc5bd8813004a 0x164c388801f001a 0x2dec01240058002) (w 0xa2c10540338002 0x43c0df822300e6 0x28cc23340378002 0xc7405580370016))))))) (q (q (q (q (q (q (w 0x12a412082d30fd6 0x1b5a01bc001021e 0x15ac136886100ea 0xcc40987350fd6) (w 0xee000800316f6 0xf541db80eb03ad 0x29743888e170f96 0x164c30e8887142a)) (q (w 0x2124016403d891a 0x1adc3058003112e 0xe6c489800d003e 0x32016c00104ea) (w 0x2c7201fc913112e 0x2e3450a86930cee 0x187415c88871a56 0x17443308ae1000a))) (q (q (w 0x9d425c86cf0b96 0x2124295897f076a 0x27c3888009131e 0x1234006803f1316) (w 0x261c0018989003e 0x23e2002c001005a 0x76c0f1892f006e 0x265c4a38725000a)) (q (w 0xf5c425852b0f9a 0x262c42482f30972 0xb45708987007e 0x262413a8913131e) (w 0x7c00680090006 0xa5412e40058002 0x9c36b8019014a 0x1cd40008b7b0052)))) (q (q (q (w 0x201404088f88033 0x1bc4768887058a 0x1cd456b8c570062 0x1c444cb87250032) (w 0x262c01a852b0296 0x5245bd8d5d1092 0x244c7801f0736 0x1400189890a66)) (q (w 0x141898001001a 0xecc6c788868033 0x24bc2bb863f11ae 0x78400f836f0eca) (w 0xcc4c38989000a 0x4001801916f6 0x1c4401088d6804f 0xcc401389950a56))) (q (q (w 0x7c0f08b7b0066 0x1400189890a66 0xc4c0008019130e 0x124c05e4019800a) (w 0x5fc19889371202 0x1ce44ce80110036 0x1c445bd85330296 0x46ae80350b26)) (q (w 0x235c0b28b208043 0xec4a44027891a 0x9c0ef81cb11f6 0xd843f589990506) (w 0xcc19881490c16 0x2f449740278002 0x261c0138331091a 0x8438887390022))))) (q (q (q (q (w 0x265c4ca852b0e3e 0x263c00f87910f3a 0xc4c485330012 0x3400c8985000a) (w 0x262c0a580348023 0x14aa010c009131e 0x644c280030f3a 0x1aec2c44027801a)) (q (w 0x21744318a29116e 0x109c4a3801d03d6 0x28ec0588eb90b9a 0x1c4439c80c50bf6) (w 0x90c01780270072 0xe4c331853306c2 0x1234004898f0e3e 0x26240108d5d130e))) (q (q (w 0x644c2801f0006 0x40028011001a 0x22dc01e8e6a803b 0x173444583db055a) (w 0x385c69583b50bae 0x754024802311ae 0x74497857715ae 0x35744c3848d00c6)) (q (w 0x5241c9871f0042 0x1400189890a66 0x263c00f80110cc6 0x26144ae800d0012) (w 0xbf2002c00d0032 0x4182400d8002 0x6600082ea8023 0x1faa00ec0010679)))) (q (q (q (w 0x4401401f8002 0x8e00088548043 0x204a013c001153d 0x435540298002) (w 0xbe0008a64805b 0x21ea018c00116f5 0x417d40358002 0xe600082b2806f)) (q (w 0x6d201dc001026d 0x413a403d8002 0x6000814e807f 0xc401a8a750025) (w 0x9c4108d388027 0x22437b8029004f 0x2020c0310006 0x1d9401240018006))) (q (q (w 0xea012c0311a8e 0xd1460d403b8006 0x261c01485350002 0x24bc62b82d50b42) (w 0x5401b8995006a 0x264c00189890062 0x144c689910f4a 0x144c680dd1226)) (q (w 0x1e944c9839b03ee 0x28c002898d1322 0x6002898d1322 0xc00086b9002d) (w 0x6002898d1322 0x44cb802b002d 0x140018991131a 0x6c01681228003)))))) (q (q (q (q (q (w 0xe400540158006 0xf442878847027e 0x1dcc2e486e90c8e 0x2264514868f1a4e) (w 0xcc401086388017 0x5e09a87590ce6 0x57c0ad83310041 0x20b4362402d942a)) (q (w 0x355a01bc7110d4a 0x1bdc01340398906 0x9e2b080310e6a 0x20a2009c0970025) (w 0x65c01140438006 0x1adc0094023851e 0x2544c9802b0002 0x4e0018005131a))) (q (q (w 0x435b80250075 0x22ac04d8946804b 0x944c7800b06ee 0x6cc29a87331182) (w 0x23c3868013130e 0xd44c9802b1cc6 0x435b8031012a 0xfc27780031312)) (q (w 0x144c689130a9a 0x2e002898d01ba 0x1c3439c85a1002d 0x8400c80148027) (w 0x265400e8011001a 0x262400d892f0026 0x28540fb80310006 0x25c4fb87331186)))) (q (q (q (w 0x398c0a480010d6e 0x1c34277808f0056 0x263404a89930a6e 0xc4c4800b000a) (w 0x17a401b802e801b 0x3b3c016867906fe 0x1e8c4ca8739143e 0x26340018989030a)) (q (w 0x1a3c4c28a15000a 0xd3c2f040118002 0x287c7678ed7015e 0x28a429b870d0e72) (w 0x24bc61f868f1182 0x261401e898f0022 0xc4002898d062e 0x230451488c30a6e))) (q (q (w 0x6cc68488c9116e 0x398c4c480010d6e 0x464c380030056 0x263404a83171325) (w 0x1932009c00b000a 0x116c007803900fe 0x764016868f0bd6 0xf44ca898f1d9e)) (q (w 0x4400989850f46 0x285444c8a29116e 0x230c46088c914ba 0x344c381b31a12) (w 0xac731808f0a6e 0x1adc01880951326 0x263400189890002 0x37400584ef000a))))) (q (q (w 0x23e2005c005131a 0x211400f80430046 0x1c4c2892f128e 0x265c3d4862702fa) (w 0x1e3c19886290c46 0xa448989870e6a 0xc402080270066 0x21244c680010d6e)) (w 0x244c789891316 0xc00586b91326 0x144c680dd000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h114 h116 h122 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,Z819,Z1818,Z2426⟩,⟨⟨Z186,Z3752,Z186,Z186⟩,Z1128,Z2016,(R u114 Z2791 114)⟩,⟨⟨Z486,Z3908,Z486,Z486⟩,(R (R Z1338 u92 92) u122 122),Z2201,(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),Z4048,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1573,Z2325,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3604,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z928 114),(R Z1868 u116 116),(R u128 Z2471 128)⟩,⟨⟨(R Z298 u69 69),Z3791,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1168 85),Z2049,Z2838⟩,⟨⟨Z506,Z3936,Z506,Z506⟩,(R u85 Z1475 85),Z2227,(R u57 Z3011 57)⟩,⟨⟨Z721,Z4072,Z721,Z721⟩,(R u28 Z1612 28),Z2348,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,(R u101 Z1933 101),Z2594⟩,⟨⟨Z401,Z3858,Z401,Z401⟩,Z1213,(R u57 Z2080 57),Z2869⟩,⟨⟨Z551,Z3959,Z551,Z551⟩,Z1513,Z2250,(R u57 Z3118 57)⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,(R u114 Z1752 114),Z2377,Z3323⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,(R u21 Z1078 21),(R u37 Z1972 37),Z2653⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,Z1231,Z2156,(R u57 Z2919 57)⟩,⟨⟨Z609,Z4019,Z609,Z609⟩,Z1538,Z2266,Z3193⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,(R Z1788 u33 33),Z2398,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,Z827,Z1824,Z2430⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,(R u21 Z1133 21),Z2023,(R u114 Z2798 114)⟩,⟨⟨Z492,Z3917,Z492,Z492⟩,(R u28 Z1406 28),Z2205,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z678,(R (R Z4054 u27 27) u91 91),Z678,Z678⟩,Z1582,Z2333,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,(R u65 Z70 65),(R u65 Z70 65)⟩,Z955,(R u101 Z1889 101),(R u128 Z2480 128)⟩,⟨⟨Z332,Z3821,Z332,Z332⟩,Z1180,Z2055,Z2850⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R u85 Z1488 85),Z2231,(R u121 Z3028 121)⟩,⟨⟨Z730,Z4078,Z730,Z730⟩,(R u128 Z1641 128),Z2354,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1937 101),Z2616⟩,⟨⟨Z405,Z3862,Z405,Z405⟩,Z1217,(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,Z1517,Z2254,(R u121 Z3143 121)⟩,⟨⟨Z781,Z4124,Z781,Z781⟩,Z1756,Z2382,Z3331⟩⟩,⟨⟨⟨Z173,Z3716,Z173,Z173⟩,(R u21 Z1084 21),(R u101 Z1985 101),Z2657⟩,⟨⟨Z465,Z3884,Z465,Z465⟩,(R u121 Z1268 121),(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R Z615 u92 92),Z4027,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1542,Z2270,(R Z3209 u122 122)⟩,⟨⟨Z805,Z4165,Z805,Z805⟩,Z1798,Z2402,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z908 u17 17) u50 50),Z1842,Z2444⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,(R u21 Z1145 21),Z2030,Z2812⟩,⟨⟨Z498,Z3923,Z498,Z498⟩,(R u28 Z1410 28),Z2219,(R u57 Z2952 57)⟩,⟨⟨Z702,(R (R Z4061 u27 27) u91 91),Z702,Z702⟩,Z1589,Z2340,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,Z1905,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,Z1192,Z2061,(R Z2854 u117 117)⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,Z1500,Z2235,Z3052⟩,⟨⟨Z749,Z4107,Z749,Z749⟩,(R Z1653 u92 92),Z2365,(R u128 Z3314 128)⟩⟩,⟨⟨⟨Z139,Z3666,Z139,Z139⟩,(R u21 Z1044 21),(R u101 Z1941 101),Z2639⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1221,Z2117,(R u128 Z2899 128)⟩,⟨⟨Z576,Z3972,Z576,Z576⟩,Z1521,Z2258,Z3158⟩,⟨⟨Z787,Z4132,Z787,Z787⟩,Z1765,Z2387,Z3341⟩⟩,⟨⟨⟨Z177,Z3722,Z177,Z177⟩,(R u85 Z1105 85),(R u101 Z1995 101),Z2667⟩,⟨⟨Z472,Z3896,Z472,Z472⟩,Z1288,Z2191,(R u57 Z2928 57)⟩,⟨⟨Z645,Z4033,Z645,Z645⟩,Z1546,Z2276,(R Z3232 u64 64)⟩,⟨Z809,Z1808,Z2409,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z924 114),Z1859,(R Z2459 u64 64)⟩,⟨⟨Z290,Z3784,Z290,Z290⟩,(R u85 Z1158 85),Z2042,Z2823⟩,⟨⟨Z502,Z3929,Z502,Z502⟩,(R u28 Z1414 28),Z2223,(R u57 Z3000 57)⟩,⟨⟨Z715,Z4067,Z715,Z715⟩,(R Z1605 u91 91),Z2344,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z988 u81 81) u91 91),(R u37 Z1910 37),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,Z1200,(R u57 Z2067 57),Z2862⟩,⟨⟨Z542,Z3952,Z542,Z542⟩,Z1507,Z2240,(R u57 Z3106 57)⟩,⟨⟨Z771,Z4113,Z771,Z771⟩,(R (R Z1735 u33 33) u50 50),Z2372,Z3318⟩⟩,⟨⟨⟨Z151,Z3689,Z151,Z151⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R Z2644 u116 116)⟩,⟨⟨(R u65 Z440 65),Z3876,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1226,Z2139,(R Z2908 u116 116)⟩,⟨⟨Z598,Z3979,Z598,Z598⟩,Z1532,Z2262,(R Z3181 u64 64)⟩,⟨⟨Z792,Z4139,Z792,Z792⟩,Z1774,Z2391,Z3399⟩⟩,⟨⟨⟨Z182,Z3737,Z182,Z182⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z2769⟩,⟨⟨Z477,(R (R Z3902 u27 27) u91 91),Z477,Z477⟩,Z1319,Z2195,(R u121 Z2937 121)⟩,⟨⟨Z657,Z4039,Z657,Z657⟩,Z1557,(R u101 Z2304 101),(R Z3236 u64 64)⟩,⟨Z814,(R Z1812 u97 97),Z2420,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3512,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z820,Z1819,Z2427⟩,⟨⟨Z187,Z3756,Z187,Z187⟩,Z1129,Z2017,(R u114 Z2792 114)⟩,⟨⟨Z488,Z3909,Z488,Z488⟩,(R Z1339 u122 122),Z2202,(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),Z4049,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1574 u27 27),Z2329,Z3263⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z929 114),(R Z1869 u116 116),(R u128 Z2473 128)⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,(R u85 Z1169 85),Z2050,Z2839⟩,⟨⟨Z507,Z3937,Z507,Z507⟩,(R u85 Z1481 85),Z2228,(R u57 Z3013 57)⟩,⟨⟨Z723,Z4075,Z723,Z723⟩,Z1614,Z2349,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R u101 Z1934 101),Z2600⟩,⟨⟨Z402,Z3859,Z402,Z402⟩,Z1214,(R u121 Z2093 121),(R Z2880 u64 64)⟩,⟨⟨Z556,Z3960,Z556,Z556⟩,Z1514,Z2251,(R u121 Z3132 121)⟩,⟨⟨Z776,Z4121,Z776,Z776⟩,Z1753,Z2378,Z3325⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,(R u21 Z1080 21),(R u37 Z1973 37),Z2654⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,Z1232,Z2158,(R u57 Z2920 57)⟩,⟨⟨(R Z612 u92 92),Z4022,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1539,Z2267,(R u128 Z3198 128)⟩,⟨⟨Z797,Z4162,Z797,Z797⟩,(R Z1791 u33 33),Z2399,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3524,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z829,Z1830,Z2435⟩,⟨⟨Z258,Z3761,Z258,Z258⟩,(R u21 Z1140 21),Z2025,(R Z2803 u117 117)⟩,⟨⟨Z495,Z3918,Z495,Z495⟩,(R u28 Z1407 28),Z2214,(R u57 Z2947 57)⟩,⟨⟨Z683,(R (R Z4055 u27 27) u91 91),Z683,Z683⟩,Z1583,Z2335,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z957 u17 17) u27 27),(R u101 Z1891 101),Z2483⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,Z1182,Z2056,Z2851⟩,⟨⟨Z516,Z3943,Z516,Z516⟩,(R u85 Z1490 85),Z2232,(R u121 Z3036 121)⟩,⟨⟨Z736,Z4103,Z736,Z736⟩,(R u128 Z1642 128),Z2356,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1938 101),Z2618⟩,⟨⟨Z406,Z3863,Z406,Z406⟩,Z1218,(R u121 Z2106 121),(R Z2885 u64 64)⟩,⟨⟨Z566,Z3969,Z566,Z566⟩,Z1518,Z2255,(R u121 Z3144 121)⟩,⟨⟨Z784,Z4126,Z784,Z784⟩,(R u114 Z1757 114),Z2383,Z3333⟩⟩,⟨⟨⟨Z174,Z3718,Z174,Z174⟩,(R u21 Z1085 21),(R u101 Z1986 101),Z2664⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,(R u121 Z1271 121),(R Z2168 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z616 u92 92),Z4030,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1543,Z2271,Z3211⟩,⟨⟨Z806,Z4166,Z806,Z806⟩,Z1799,Z2404,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3560,(R u1 Z41 1),(R u1 Z41 1)⟩,Z920,Z1843,Z2450⟩,⟨⟨Z287,Z3769,Z287,Z287⟩,Z1154,Z2031,Z2813⟩,⟨⟨Z499,(R (R Z3924 u27 27) u91 91),Z499,Z499⟩,(R u28 Z1411 28),Z2220,(R u57 Z2953 57)⟩,⟨⟨Z705,(R (R Z4062 u27 27) u91 91),Z705,Z705⟩,Z1595,Z2341,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,Z972,(R u37 Z1906 37),(R u114 Z2574 114)⟩,⟨⟨Z346,Z3827,Z346,Z346⟩,Z1195,Z2062,(R Z2855 u117 117)⟩,⟨⟨Z530,Z3949,Z530,Z530⟩,Z1501,Z2236,(R Z3073 u64 64)⟩,⟨⟨Z761,Z4110,Z761,Z761⟩,Z1712,Z2366,(R u128 Z3315 128)⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,(R u21 Z1050 21),Z1958,(R Z2641 u116 116)⟩,⟨⟨(R u1 Z417 1),Z3873,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2122,(R u128 Z2900 128)⟩,⟨⟨(R u28 Z577 28),Z3974,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1527,Z2259,Z3178⟩,⟨⟨Z789,Z4134,Z789,Z789⟩,Z1770,Z2388,Z3352⟩⟩,⟨⟨⟨Z178,Z3724,Z178,Z178⟩,(R u85 Z1106 85),(R u101 Z1996 101),Z2753⟩,⟨⟨Z474,Z3897,Z474,Z474⟩,Z1294,Z2192,(R u57 Z2929 57)⟩,⟨⟨Z647,(R (R Z4034 u27 27) u91 91),Z647,Z647⟩,Z1548,(R u37 Z2278 37),(R Z3233 u64 64)⟩,⟨Z810,Z1809,Z2413,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z925 114),(R Z1865 u116 116),(R Z2460 u64 64)⟩,⟨⟨Z291,Z3786,Z291,Z291⟩,(R u85 Z1159 85),Z2043,Z2824⟩,⟨⟨Z503,Z3930,Z503,Z503⟩,(R u21 Z1449 21),Z2224,(R u57 Z3001 57)⟩,⟨⟨Z718,Z4068,Z718,Z718⟩,Z1606,Z2345,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u37 Z1911 37),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z376,Z3831,Z376,Z376⟩,Z1201,(R u57 Z2070 57),Z2863⟩,⟨⟨Z543,Z3954,Z543,Z543⟩,Z1510,Z2241,(R u57 Z3111 57)⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,(R (R Z1737 u33 33) u50 50),Z2373,Z3319⟩⟩,⟨⟨⟨Z154,Z3690,Z154,Z154⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R Z2645 u116 116)⟩,⟨⟨(R u65 Z443 65),Z3877,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,Z2140,(R u57 Z2915 57)⟩,⟨⟨Z600,Z3980,Z600,Z600⟩,Z1533,Z2263,(R Z3182 u64 64)⟩,⟨⟨Z793,Z4140,Z793,Z793⟩,Z1775,Z2392,Z3412⟩⟩,⟨⟨⟨Z183,Z3742,Z183,Z183⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z478,Z3903,Z478,Z478⟩,Z1331,Z2196,(R u121 Z2938 121)⟩,⟨⟨Z660,Z4041,Z660,Z660⟩,Z1562,(R u101 Z2310 101),(R u128 Z3239 128)⟩,⟨Z815,(R Z1813 u97 97),Z2421,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3515,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1821,Z2428⟩,⟨⟨Z190,Z3758,Z190,Z190⟩,(R u21 Z1130 21),Z2019,(R u114 Z2796 114)⟩,⟨⟨Z489,Z3914,Z489,Z489⟩,(R (R Z1340 u92 92) u122 122),Z2203,(R u121 Z2943 121)⟩,⟨⟨Z671,(R (R Z4050 u27 27) u91 91),Z671,Z671⟩,(R Z1576 u27 27),Z2330,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z930 u81 81),(R Z1870 u116 116),(R u128 Z2477 128)⟩,⟨⟨(R Z326 u5 5),Z3816,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),Z2053,Z2842⟩,⟨⟨Z509,Z3938,Z509,Z509⟩,(R u85 Z1482 85),Z2229,(R u121 Z3026 121)⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,(R Z1630 u64 64),Z2351,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1027,(R u101 Z1935 101),Z2606⟩,⟨⟨Z403,Z3860,Z403,Z403⟩,Z1215,(R u121 Z2096 121),(R Z2881 u64 64)⟩,⟨⟨(R Z559 u91 91),Z3964,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1515,Z2252,(R u121 Z3137 121)⟩,⟨⟨Z777,Z4122,Z777,Z777⟩,(R u114 Z1754 114),Z2379,Z3327⟩⟩,⟨⟨⟨Z162,Z3713,Z162,Z162⟩,(R u21 Z1082 21),(R u37 Z1974 37),Z2655⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,(R u57 Z1245 57),(R Z2164 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,Z1540,Z2268,(R u128 Z3199 128)⟩,⟨⟨Z798,Z4163,Z798,Z798⟩,Z1796,Z2400,Z3430⟩⟩⟩,⟨⟨⟨⟨Z35,Z3525,Z35,Z35⟩,Z883,Z1839,Z2437⟩,⟨⟨Z262,Z3762,Z262,Z262⟩,(R u21 Z1142 21),Z2028,Z2806⟩,⟨⟨Z496,Z3919,Z496,Z496⟩,(R u28 Z1408 28),Z2217,(R u57 Z2949 57)⟩,⟨⟨Z688,(R (R Z4056 u27 27) u91 91),Z688,Z688⟩,Z1587,Z2336,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,(R (R Z962 u17 17) u27 27),(R u101 Z1895 101),Z2488⟩,⟨⟨Z335,Z3824,Z335,Z335⟩,Z1189,Z2058,Z2852⟩,⟨⟨Z519,Z3944,Z519,Z519⟩,(R u85 Z1493 85),Z2233,(R u121 Z3037 121)⟩,⟨⟨Z747,Z4104,Z747,Z747⟩,(R u128 Z1647 128),Z2361,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1939 101),Z2619⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1219,(R u121 Z2109 121),(R u128 Z2887 128)⟩,⟨⟨(R u28 Z571 28),Z3970,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1519,Z2256,(R u121 Z3150 121)⟩,⟨⟨Z785,Z4129,Z785,Z785⟩,(R u114 Z1758 114),Z2385,Z3337⟩⟩,⟨⟨⟨Z175,Z3719,Z175,Z175⟩,(R u85 Z1103 85),(R u101 Z1987 101),Z2665⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,(R u121 Z1280 121),(R Z2169 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R Z617 u92 92),Z4031,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1544,Z2272,Z3225⟩,⟨⟨Z807,Z4167,Z807,Z807⟩,Z1800,Z2406,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z922 114),Z1844,(R Z2456 u64 64)⟩,⟨⟨Z288,Z3773,Z288,Z288⟩,(R u85 Z1156 85),Z2034,Z2814⟩,⟨⟨Z500,Z3925,Z500,Z500⟩,(R u28 Z1412 28),Z2221,(R u57 Z2956 57)⟩,⟨⟨Z713,(R (R Z4063 u27 27) u91 91),Z713,Z713⟩,Z1599,Z2342,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,Z981,(R u37 Z1907 37),(R u114 Z2586 114)⟩,⟨⟨(R Z349 u69 69),Z3828,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,Z2063,(R Z2856 u117 117)⟩,⟨⟨(R Z533 u27 27),Z3950,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1504,Z2237,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z764,Z4111,Z764,Z764⟩,Z1723,Z2367,(R u128 Z3316 128)⟩⟩,⟨⟨⟨Z148,Z3670,Z148,Z148⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R Z2642 u116 116)⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,Z2135,Z2901⟩,⟨⟨Z592,Z3977,Z592,Z592⟩,Z1529,Z2260,(R Z3179 u64 64)⟩,⟨⟨Z790,Z4137,Z790,Z790⟩,Z1771,Z2389,Z3380⟩⟩,⟨⟨⟨Z179,Z3733,Z179,Z179⟩,(R u85 Z1107 85),(R u101 Z1997 101),Z2767⟩,⟨⟨Z475,Z3900,Z475,Z475⟩,(R u28 Z1300 28),Z2193,(R u121 Z2935 121)⟩,⟨⟨Z648,Z4035,Z648,Z648⟩,Z1550,(R u37 Z2290 37),(R Z3234 u64 64)⟩,⟨Z811,Z1810,Z2414,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1866,(R Z2461 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3787,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),Z2044,(R Z2829 u53 53)⟩,⟨⟨Z504,Z3931,Z504,Z504⟩,(R u21 Z1456 21),Z2225,(R u57 Z3002 57)⟩,⟨⟨Z719,Z4069,Z719,Z719⟩,Z1609,Z2346,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 Z1007 28),(R u37 Z1913 37),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z379,Z3833,Z379,Z379⟩,Z1202,(R u57 Z2074 57),Z2865⟩,⟨⟨Z545,Z3957,Z545,Z545⟩,Z1511,Z2242,(R u57 Z3112 57)⟩,⟨⟨Z773,Z4115,Z773,Z773⟩,Z1749,Z2374,Z3321⟩⟩,⟨⟨⟨Z156,Z3707,Z156,Z156⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),Z2646⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,Z2141,(R u57 Z2916 57)⟩,⟨⟨Z604,Z4017,Z604,Z604⟩,Z1536,Z2264,(R Z3184 u64 64)⟩,⟨⟨Z794,Z4150,Z794,Z794⟩,Z1782,Z2394,Z3420⟩⟩,⟨⟨⟨Z184,Z3746,Z184,Z184⟩,(R u85 Z1111 85),Z2009,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z479,Z3906,Z479,Z479⟩,(R (R Z1336 u92 92) u122 122),Z2197,(R u121 Z2939 121)⟩,⟨⟨(R Z665 u69 69),Z4043,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1563,(R u101 Z2311 101),(R u128 Z3245 128)⟩,⟨Z816,(R Z1814 u97 97),Z2424,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1822,Z2429⟩,⟨⟨Z191,Z3759,Z191,Z191⟩,(R u21 Z1131 21),Z2022,(R u114 Z2797 114)⟩,⟨⟨Z491,Z3915,Z491,Z491⟩,(R u28 Z1405 28),Z2204,(R u121 Z2944 121)⟩,⟨⟨Z674,(R (R Z4053 u27 27) u91 91),Z674,Z674⟩,(R Z1578 u27 27),Z2332,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u128 Z2478 128)⟩,⟨⟨Z331,Z3820,Z331,Z331⟩,(R u85 Z1171 85),Z2054,Z2849⟩,⟨⟨Z510,Z3939,Z510,Z510⟩,(R u85 Z1487 85),Z2230,(R u121 Z3027 121)⟩,⟨⟨Z727,Z4077,Z727,Z727⟩,(R u128 Z1636 128),Z2353,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2615⟩,⟨⟨Z404,Z3861,Z404,Z404⟩,Z1216,(R u121 Z2100 121),(R Z2883 u64 64)⟩,⟨⟨(R Z564 u91 91),(R (R Z3965 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1516,Z2253,(R u121 Z3138 121)⟩,⟨⟨Z780,Z4123,Z780,Z780⟩,(R u114 Z1755 114),Z2381,Z3328⟩⟩,⟨⟨⟨Z172,Z3715,Z172,Z172⟩,(R u21 Z1083 21),Z1983,Z2656⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,(R (R Z1256 u17 17) u27 27),(R Z2166 u122 122),(R u57 Z2922 57)⟩,⟨⟨(R Z614 u92 92),Z4025,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1541,Z2269,(R u128 Z3200 128)⟩,⟨⟨Z804,Z4164,Z804,Z804⟩,Z1797,Z2401,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3539,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z906 u17 17) u50 50),Z1840,Z2439⟩,⟨⟨(R Z270 u5 5),Z3763,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1144 21),Z2029,Z2811⟩,⟨⟨Z497,Z3922,Z497,Z497⟩,(R u28 Z1409 28),Z2218,(R u57 Z2950 57)⟩,⟨⟨Z697,(R (R Z4058 u27 27) u91 91),Z697,Z697⟩,Z1588,Z2339,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,Z968,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z343,Z3825,Z343,Z343⟩,Z1191,Z2059,(R Z2853 u117 117)⟩,⟨⟨Z521,(R (R Z3945 u27 27) u91 91),Z521,Z521⟩,Z1496,Z2234,(R u121 Z3039 121)⟩,⟨⟨Z748,Z4105,Z748,Z748⟩,(R u128 Z1648 128),Z2362,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1940 101),Z2636⟩,⟨⟨(R u1 Z411 1),Z3866,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1220,(R Z2112 u97 97),(R u128 Z2894 128)⟩,⟨⟨(R u28 Z573 28),Z3971,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1520,Z2257,(R Z3155 u117 117)⟩,⟨⟨Z786,Z4130,Z786,Z786⟩,(R Z1760 u97 97),Z2386,Z3339⟩⟩,⟨⟨⟨Z176,Z3721,Z176,Z176⟩,(R u85 Z1104 85),(R u101 Z1988 101),Z2666⟩,⟨⟨Z471,Z3895,Z471,Z471⟩,(R (R Z1282 u81 81) u91 91),Z2170,(R u57 Z2926 57)⟩,⟨⟨(R Z643 u5 5),Z4032,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1545,Z2275,Z3228⟩,⟨Z808,Z1801,Z2408,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,Z1853,(R Z2458 u64 64)⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,(R u85 Z1157 85),Z2035,Z2815⟩,⟨⟨Z501,Z3928,Z501,Z501⟩,(R u28 Z1413 28),Z2222,Z2999⟩,⟨⟨Z714,(R (R Z4064 u27 27) u91 91),Z714,Z714⟩,(R Z1601 u91 91),Z2343,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z983 u81 81) u91 91),(R u37 Z1908 37),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨(R Z352 u69 69),Z3829,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1197,Z2064,Z2859⟩,⟨⟨Z539,Z3951,Z539,Z539⟩,Z1506,Z2239,Z3105⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,Z1727,Z2368,Z3317⟩⟩,⟨⟨⟨Z150,Z3680,Z150,Z150⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R Z2643 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,Z2138,(R u128 Z2905 128)⟩,⟨⟨Z593,Z3978,Z593,Z593⟩,Z1530,Z2261,(R Z3180 u64 64)⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,Z1773,Z2390,Z3390⟩⟩,⟨⟨⟨Z181,Z3735,Z181,Z181⟩,(R u85 Z1108 85),(R u101 Z1998 101),Z2768⟩,⟨⟨Z476,Z3901,Z476,Z476⟩,Z1313,Z2194,(R u121 Z2936 121)⟩,⟨⟨Z656,Z4038,Z656,Z656⟩,Z1553,Z2299,(R Z3235 u64 64)⟩,⟨Z813,Z1811,Z2415,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z927 114),(R Z1867 u116 116),(R u128 Z2467 128)⟩,⟨⟨(R Z297 u69 69),Z3789,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1167 85),Z2048,Z2837⟩,⟨⟨Z505,Z3933,Z505,Z505⟩,(R u21 Z1458 21),Z2226,(R u57 Z3010 57)⟩,⟨⟨Z720,Z4070,Z720,Z720⟩,(R u28 Z1611 28),Z2347,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1012,(R u101 Z1932 101),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z400,Z3854,Z400,Z400⟩,Z1203,(R u57 Z2076 57),Z2866⟩,⟨⟨Z547,Z3958,Z547,Z547⟩,Z1512,Z2243,(R u57 Z3117 57)⟩,⟨⟨Z774,Z4117,Z774,Z774⟩,(R u114 Z1750 114),Z2376,Z3322⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,Z1076,(R u37 Z1971 37),Z2652⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1230,Z2143,(R u57 Z2917 57)⟩,⟨⟨Z606,(R (R Z4018 u27 27) u91 91),Z606,Z606⟩,Z1537,Z2265,(R u128 Z3188 128)⟩,⟨⟨Z795,Z4152,Z795,Z795⟩,Z1785,Z2395,Z3424⟩⟩,⟨⟨⟨Z185,Z3749,Z185,Z185⟩,(R u85 Z1112 85),Z2011,(R u114 Z2790 114)⟩,⟨⟨Z480,Z3907,Z480,Z480⟩,(R (R Z1337 u92 92) u122 122),Z2198,(R u121 Z2940 121)⟩,⟨⟨(R Z668 u69 69),Z4046,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1569,(R u101 Z2317 101),(R u128 Z3246 128)⟩,⟨Z817,(R Z1817 u97 97),Z2425,Z3505⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
