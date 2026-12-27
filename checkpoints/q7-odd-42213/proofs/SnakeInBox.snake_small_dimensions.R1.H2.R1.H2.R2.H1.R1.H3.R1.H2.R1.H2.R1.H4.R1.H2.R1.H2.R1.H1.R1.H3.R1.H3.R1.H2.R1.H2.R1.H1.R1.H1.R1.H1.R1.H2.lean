import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2613713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 14362632278) (lf 1302559) (lf 1302559)) (lf 16845856923) (lf 6376087635)) (node (node (lf 110510650499207) (lf 3473717) (lf 110510650499207) (lf 110510650499207)) (node (lf 29139809902597) (lf 15772155968) (lf 29139809902597) (lf 29139809902597)) (lf 1630279) (lf 123710025212121)) (node (node (lf 46730922074131) (lf 3342691) (lf 46730922074131) (lf 46730922074131)) (lf 1433773) (lf 15906513101) (lf 136904835670185)) (node (node (lf 118208171532423) (lf 105563317338136) (lf 118208171532423) (lf 118208171532423)) (lf 29140480991253) (lf 990910679573217476) (lf 7986667575))) (node (node (node (lf 1409359877) (lf 3211543) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749213) (lf 105564391079976) (lf 35736342749213) (lf 35736342749213)) (lf 4362592311) (lf 53332555767837)) (node (node (lf 42333143965709) (lf 3350935) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628003282983) (lf 1925315) (lf 56628003282983) (lf 56628003282983)) (lf 127007486173319) (lf 15906660517)) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 15906218125) (lf 14966989007) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 92369446043676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 8191327264458147414166) (lf 1007707))) (node (node (node (lf 13221798021) (lf 3211553) (lf 13221798021) (lf 13221798021)) (node (lf 87046201075363972919820304) (lf 13087703092) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 860289795624386718) (lf 139103322218653)) (node (node (lf 113810124972175) (lf 3195211) (lf 113810124972175) (lf 113810124972175)) (node (lf 127005875298439) (lf 123159530176596) (lf 127005875298439) (lf 127005875298439)) (lf 99135754527527676485861384) (lf 56631493189671)) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 53331750363153) (lf 974899)) (node (node (lf 32437673631771) (lf 10940039198) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161174) (lf 53332287332377) (lf 8255299679))) (node (node (node (lf 13356032135) (lf 3522857) (lf 13356032135) (lf 13356032135)) (node (lf 123708011454621) (lf 117659958689846) (lf 123708011454621) (lf 123708011454621)) (lf 1614019) (lf 6376054815)) (node (node (lf 7674638256168252850312) (lf 3490135) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 89464347826477860678582308) (lf 15033303136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1794253) (lf 66527500755017)) (node (node (lf 47832446984199) (lf 116557896908816) (lf 47832446984199) (lf 47832446984199)) (lf 106114751733905) (lf 14430150867) (lf 1728691)) (node (node (lf 1286173) (lf 11274616867) (lf 1286173) (lf 1286173)) (lf 66524816023605) (lf 136903762043033) (lf 8389599297)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 86441664369572614550798358) (lf 15436374118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 14967070931)) (node (node (lf 84122371432581) (lf 3408183) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119098552453) (lf 13422362691) (lf 95119098552453) (lf 95119098552453)) (lf 47833655336967) (lf 123709890961617)) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 15906611405) (lf 876643)) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93089501971846011145191444) (lf 990910679573102740) (lf 16577781975))) (node (node (node (lf 2483200005) (lf 3473689) (lf 2483200005) (lf 2483200005)) (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 4228309039) (lf 68725718556701)) (node (node (lf 918828891648401540) (lf 3293509) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 56628540203047) (lf 16644595832) (lf 56628540203047) (lf 56628540203047)) (lf 8486466154191170060422) (lf 15906414757)) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (lf 4228259887) (lf 16040714439) (lf 7449927727)) (node (node (lf 119307817394327) (lf 10469531676) (lf 119307817394327) (lf 119307817394327)) (lf 93694038668630720082395158) (lf 9076798001593970114710) (lf 2072701))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 106113677910173) (lf 123157382692916) (lf 106113677910173) (lf 106113677910173)) (lf 4362477601) (lf 8265136760400524181660)) (node (node (lf 927837191354310790) (lf 3342667) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 128106595131529) (lf 108203214782563847118569510)) (node (node (lf 47830433718291) (lf 83572547584016) (lf 47830433718291) (lf 47830433718291)) (lf 26941189333009) (lf 123709085573265) (lf 811059)) (node (node (lf 87421711769747) (lf 105563719991326) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 53332287234073) (lf 1024121))) (node (node (node (lf 22541666164743) (lf 3260715) (lf 22541666164743) (lf 22541666164743)) (node (lf 123708011454609) (lf 15772074038) (lf 123708011454609) (lf 123708011454609)) (lf 1613893) (lf 123710025162911)) (node (node (lf 3422740499) (lf 3277149) (lf 3422740499) (lf 3422740499)) (node (lf 89464347826477860678565896) (lf 15435956326) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1925339) (lf 66528037642281)) (node (node (lf 100615582834835) (lf 9664552976) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 14430134419) (lf 8389566549)) (node (node (lf 51131384602653) (lf 12214255651) (lf 51131384602653) (lf 51131384602653)) (lf 35737953443865) (lf 136903762026697) (lf 8121098337)))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 917539) (lf 122606218043535) (lf 122606218043535)) (lf 33538661785629) (lf 16846119067)) (node (node (lf 110511187435657) (lf 3359035) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342749829) (lf 14362001475) (lf 11342749829) (lf 11342749829)) (lf 98531217785703672605851654) (lf 1013431976714764448)) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (lf 3020201997) (lf 5436465223) (lf 1925347)) (node (node (lf 13745439023113) (lf 10201423896) (lf 13745439023113) (lf 13745439023113)) (lf 93091568025196665124454420) (lf 103366625961301253300994070) (lf 113643491687329514818043960))) (node (node (node (lf 10000343173) (lf 3391773) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 11275165736) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 123709890977949)) (node (node (lf 17043571204103) (lf 3293511) (lf 17043571204103) (lf 17043571204103)) (node (lf 100617059377319) (lf 117661166649416) (lf 100617059377319) (lf 100617059377319)) (lf 40136939708425) (lf 129757540286628)) (node (node (lf 99516339626117) (lf 3473785) (lf 99516339626117) (lf 99516339626117)) (lf 7449468967) (lf 8781650092566125265038) (lf 7584211025)) (node (node (lf 720660063086346376) (lf 117658213859356) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730989123407757334) (lf 66526426882133) (lf 16980590828))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954585) (lf 12080513076) (lf 123705863954585) (lf 123705863954585)) (lf 106115624206496) (lf 53332690001999)) (node (node (lf 82209907429028706310520840) (lf 3424597) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 57727112241189) (lf 14362173526) (lf 57727112241189) (lf 57727112241189)) (lf 8560262142083443769480) (lf 8781695141208057757862)) (node (node (lf 30238247673863) (lf 10939924496) (lf 30238247673863) (lf 30238247673863)) (lf 35737416572945) (lf 941365585509941392) (lf 2023651)) (node (node (lf 120407060603027) (lf 116558836432926) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 119311441764553) (lf 991345))) (node (node (node (lf 22541666164741) (lf 3522861) (lf 22541666164741) (lf 22541666164741)) (node (lf 417827) (lf 12885450816) (lf 417827) (lf 417827)) (lf 117111747322053) (lf 1004422578034032798)) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (node (lf 1044931881915941000) (lf 1925232) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6241787981) (lf 15638257865)) (node (node (lf 118208171548823) (lf 138548129792016) (lf 118208171548823) (lf 118208171548823)) (lf 92484965266054652776169490) (lf 102762974726248130400632900) (lf 991351)) (node (node (lf 85837127663781805736230924) (lf 1597475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4094124083) (lf 123709622395033) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3391763) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843072142) (lf 16912449571) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 95509714830349899919622172) (lf 68725718605909)) (node (node (lf 7379454313395251101828) (lf 3309885) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6641602578041397330052) (lf 15435874371) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127008023060679) (lf 1859683)) (node (node (lf 83417800140907063963435012) (lf 3457393) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686285) (lf 5302181903) (lf 16980484301)) (node (node (lf 84626873552489231146975240) (lf 138548666662936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12148162708) (lf 103367511432038389123694614) (lf 136905708339416))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 35736342700049) (lf 138549740404776) (lf 35736342700049) (lf 35736342700049)) (lf 106115691307167) (lf 139103322218709)) (node (node (lf 9961593105864873598982) (lf 3457353) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 127005875314855) (lf 13422690376) (lf 127005875314855) (lf 127005875314855)) (lf 99135164195684672269221896) (lf 61029942616103)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702671) (lf 53331750395977) (lf 958563)) (node (node (lf 972865490711134344) (lf 10469900316) (lf 972865490711134344) (lf 972865490711134344)) (lf 135802505322647) (lf 53332287348761) (lf 1007711))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (node (lf 106113677893785) (lf 12214362166) (lf 106113677893785) (lf 106113677893785)) (lf 565315) (lf 6376087639)) (node (node (lf 97317584773257) (lf 3359063) (lf 97317584773257) (lf 97317584773257)) (node (lf 57727112241161) (lf 138552827412566) (lf 57727112241161) (lf 57727112241161)) (lf 876635) (lf 1908841)) (node (node (lf 47830836371475) (lf 105562780467216) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 5839167571) (lf 2056403)) (node (node (lf 981871590655615122) (lf 10604077086) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 136904298930391) (lf 925761))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466531) (lf 117660629778496) (lf 1466531) (lf 1466531)) (lf 13490495621) (lf 6510338129)) (node (node (lf 12013756563) (lf 3162467) (lf 12013756563) (lf 12013756563)) (node (lf 483375) (lf 16913358972) (lf 483375) (lf 483375)) (lf 7315628109) (lf 128108608430249)) (node (node (lf 100615985488019) (lf 10939990040) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 102762974726246480931749908) (lf 974935)) (node (node (lf 990879889489084564) (lf 13423108168) (lf 990879889489084564) (lf 990879889489084564)) (lf 12819325107) (lf 8265118743802991411352) (lf 3260675))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 52229017165847) (lf 15033172003) (lf 52229017165847) (lf 52229017165847)) (lf 1126004372998078618) (lf 8255135771)) (node (node (lf 92919001325703) (lf 3506485) (lf 92919001325703) (lf 92919001325703)) (node (lf 10773096719422698307588) (lf 12885819456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 47834058006599) (lf 123710025212113)) (node (node (lf 29139004465171) (lf 3359079) (lf 29139004465171) (lf 29139004465171)) (lf 1532077) (lf 14832738501) (lf 1117020816129196200)) (node (node (lf 118209782210711) (lf 10201096216) (lf 118209782210711) (lf 118209782210711)) (lf 33538930286629) (lf 990910679573217428) (lf 16712130791))) (node (node (node (lf 2483101701) (lf 3277079) (lf 2483101701) (lf 2483101701)) (node (lf 53328528793629) (lf 11274838056) (lf 53328528793629) (lf 53328528793629)) (lf 34638576148511) (lf 68725987057693)) (node (node (lf 9887797121271134789636) (lf 3547567) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 30239321546759) (lf 917571) (lf 30239321546759) (lf 30239321546759)) (lf 127008023044231) (lf 15906709701)) (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 1062946280693858444) (lf 16040730831) (lf 7584211047)) (node (node (lf 84628054252200188107194376) (lf 98966515908636) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772698647) (lf 9076798002144061571222) (lf 1007675))) (node (node (node (lf 7231862348606289805445) (lf 3244321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 87046201075363972919787536) (lf 109963242962996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1581121) (lf 139103053717709)) (node (node (lf 113811198713999) (lf 3244363) (lf 113811198713999) (lf 113811198713999)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 128107132035271) (lf 108203214782563847118798918)) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040583343) (lf 62127843385361) (lf 1007715)) (node (node (lf 50029859676187) (lf 92369580261406) (lf 50029859676187) (lf 50029859676187)) (lf 1107986125593821334) (lf 66526426865737) (lf 8255168575))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106113677861009) (lf 123157516910646) (lf 106113677861009) (lf 106113677861009)) (lf 1630403) (lf 123710025195735)) (node (node (lf 7674638256168252833928) (lf 3539287) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 89464347790445215167578120) (lf 136354475212896) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1695939) (lf 66527500754985)) (node (node (lf 84022336846697872777953286) (lf 117657408552976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 797232803100295312) (lf 14698586323) (lf 1126035161941164210)) (node (node (lf 33537051025421) (lf 11275624488) (lf 33537051025421) (lf 33537051025421)) (lf 31339638497305) (lf 123709622493385) (lf 8389533793)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614550765582) (lf 1925155) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221977645) (lf 16846151899)) (node (node (lf 92919001325701) (lf 3473719) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611218085) (lf 13423370312) (lf 11611218085) (lf 11611218085)) (lf 56629748359175) (lf 123709890961569)) (node (node (lf 46731190542357) (lf 3506535) (lf 46731190542357) (lf 46731190542357)) (lf 3288703013) (lf 14832738445) (lf 1007723)) (node (node (lf 7896026205551422750854) (lf 117657945423896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93091568025198314593337380) (lf 1761367) (lf 16577781943))) (node (node (node (lf 4630683653) (lf 3490073) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293663) (lf 117659019165736) (lf 53330676293663) (lf 53330676293663)) (lf 4228309023) (lf 105181121531399715726917660)) (node (node (lf 918828892453732493) (lf 3342661) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 56628540137479) (lf 16912449603) (lf 56628540137479) (lf 56628540137479)) (lf 8486466157489704943750) (lf 129757943185604)) (node (node (lf 99516071190661) (lf 3375481) (lf 99516071190661) (lf 99516071190661)) (lf 7449485359) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 119307280507017) (lf 13087506460) (lf 119307280507017) (lf 119307280507017)) (lf 93696104730989123407855654) (lf 1777753) (lf 8389369917))) (node (node (node (lf 2617434119) (lf 3260709) (lf 2617434119) (lf 2617434119)) (node (lf 123705863954589) (lf 126455917625396) (lf 123705863954589) (lf 123705863954589)) (lf 106115624206496) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 17044108140551) (lf 85771570872336) (lf 17044108140551) (lf 17044108140551)) (lf 62125695688745) (lf 123709085556937) (lf 679987)) (node (node (lf 102815008792731) (lf 10603749406) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 66526963769369) (lf 1024113))) (node (node (node (lf 40133852209159) (lf 3309867) (lf 40133852209159) (lf 40133852209159)) (node (lf 1335331) (lf 12214730806) (lf 1335331) (lf 1335331)) (lf 46734412161093) (lf 123710025097375)) (node (node (lf 5570224147) (lf 3293533) (lf 5570224147) (lf 5570224147)) (node (lf 792726454291169416) (lf 136354877866086) (lf 792726454291169416) (lf 792726454291169416)) (lf 1053962173398220994) (lf 62129453998121)) (node (node (lf 118207768879251) (lf 15771762704) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 8043744303020015894674) (lf 8389566517)) (node (node (lf 85835946946058649289785356) (lf 12215148598) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524816023593) (lf 119311307448473) (lf 8121098305)))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 1335408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570810925) (lf 9224371956933029675162)) (node (node (lf 110512261177481) (lf 3178813) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 118211393167559) (lf 1013431976714698912)) (node (node (lf 46731190509573) (lf 3285391) (lf 46731190509573) (lf 46731190509573)) (lf 4094009357) (lf 6376005711) (lf 2056427)) (node (node (lf 18143619751945) (lf 15771828248) (lf 18143619751945) (lf 18143619751945)) (lf 93091568025198314593222676) (lf 103367511432038939215151126) (lf 136905708339416))) (node (node (node (lf 11074084997) (lf 3440925) (lf 11074084997) (lf 11074084997)) (node (lf 35736342732817) (lf 15771959336) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405471) (lf 139103053766869)) (node (node (lf 25840603766799) (lf 3342663) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218610196615) (lf 123158724870216) (lf 96218610196615) (lf 96218610196615)) (lf 57729259986953) (lf 129757942939812)) (node (node (lf 117108525670533) (lf 3506553) (lf 117108525670533) (lf 117108525670533)) (lf 91277957943850287122137102) (lf 1712209) (lf 7583965233)) (node (node (lf 7969714099905612644488) (lf 123155772080156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730988573316399126) (lf 48934106603545) (lf 16980590812))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 106113677910161) (lf 136351522422836) (lf 106113677910161) (lf 106113677910161)) (lf 106115624206496) (lf 6510338135)) (node (node (lf 82209907429036952849072140) (lf 3473749) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339370061863) (lf 15772336214) (lf 31339370061863) (lf 31339370061863)) (lf 8560262142083443753096) (lf 9076843046387410583718)) (node (node (lf 47830433718279) (lf 92368640737296) (lf 47830433718279) (lf 47830433718279)) (lf 62126769446953) (lf 1008921229322158224) (lf 2023635)) (node (node (lf 102815008776339) (lf 117658348077086) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 136903762043093) (lf 991329))) (node (node (node (lf 40133852209157) (lf 3440943) (lf 40133852209157) (lf 40133852209157)) (node (lf 811043) (lf 13087801408) (lf 811043) (lf 811043)) (lf 13758963909) (lf 1843297)) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (node (lf 385069) (lf 16643981419) (lf 385069) (lf 385069)) (lf 6241755205) (lf 15638257833)) (node (node (lf 100615582834823) (lf 85772107743256) (lf 100615582834823) (lf 100615582834823)) (lf 12282405043) (lf 102762089264516544363790356) (lf 8121147479)) (node (node (lf 121506840682651) (lf 1335363) (lf 121506840682651) (lf 121506840682651)) (lf 8254890043) (lf 136904298930329) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3490067) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 16912769148) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 51133398294557)) (node (node (lf 7379454317793297612932) (lf 3326269) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368103) (lf 15436636262) (lf 1368103) (lf 1368103)) (lf 118210990497927) (lf 13060772241828601151522)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 7449862223) (lf 16980484269)) (node (node (lf 84628054144109948558278664) (lf 86871887822876) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 99517749035156) (lf 119311441649815) (lf 16712007896))) (node (node (node (lf 13221601413) (lf 3490079) (lf 13221601413) (lf 13221601413)) (node (lf 53328528744465) (lf 100067638165556) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309471) (lf 123709890928797)) (node (node (lf 87420906365063) (lf 3490121) (lf 87420906365063) (lf 87420906365063)) (node (lf 100617059360903) (lf 136352864600136) (lf 100617059360903) (lf 100617059360903)) (lf 99135754491495030974873608) (lf 57731273252903)) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 44535388905489) (lf 958547)) (node (node (lf 972865490711117960) (lf 136349911810076) (lf 972865490711117960) (lf 972865490711117960)) (lf 135801968320663) (lf 66526426882121) (lf 909407))) (node (node (node (lf 11208351879) (lf 3375401) (lf 11208351879) (lf 11208351879)) (node (lf 123705863938201) (lf 13087719478) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 52232909938719)) (node (node (lf 7674566190327676371080) (lf 3408215) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31338833158153) (lf 126458870415456) (lf 31338833158153) (lf 31338833158153)) (lf 12175328519692063703106) (lf 66528037642343)) (node (node (lf 47832446984211) (lf 9664225296) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783057) (lf 6107603027) (lf 2056371)) (node (node (lf 981886983952629915) (lf 10604118046) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136281) (lf 123709622509721) (lf 794689))) (node (node (node (lf 40134926082057) (lf 3375413) (lf 40134926082057) (lf 40134926082057)) (node (lf 1859747) (lf 123158187999296) (lf 1859747) (lf 1859747)) (lf 14295867589) (lf 53332555735073)) (node (node (lf 14161240211) (lf 3195235) (lf 14161240211) (lf 14161240211)) (node (lf 876591) (lf 16643981424) (lf 876591) (lf 876591)) (lf 6241755149) (lf 16712016073)) (node (node (lf 118208171532435) (lf 92369177608216) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 102762974726248130400518164) (lf 974903)) (node (node (lf 990879889489084556) (lf 14227767331) (lf 990879889489084556) (lf 990879889489084556)) (lf 12819325083) (lf 9150562459341049888920) (lf 3293443))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 52231030448159) (lf 15033720928) (lf 52231030448159) (lf 52231030448159)) (lf 35738222026805) (lf 14967087323)) (node (node (lf 110511187370119) (lf 3522869) (lf 110511187370119) (lf 110511187370119)) (node (lf 10773132750418740527108) (lf 136352327729216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 46731190509587) (lf 3408231) (lf 46731190509587) (lf 46731190509587)) (lf 1532079) (lf 15906480325) (lf 893035)) (node (node (lf 118209782145159) (lf 13087473688) (lf 118209782145159) (lf 118209782145159)) (lf 31339638464533) (lf 972894631594852500) (lf 16712130775))) (node (node (node (lf 4630585349) (lf 3375385) (lf 4630585349) (lf 4630585349)) (node (lf 18144022437905) (lf 13087604776) (lf 18144022437905) (lf 18144022437905)) (lf 4228341815) (lf 68725718556749)) (node (node (lf 86321394720901) (lf 3178821) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628540153895) (lf 1597552) (lf 56628540153895) (lf 56628540153895)) (lf 7896134315035445444742) (lf 15906709669)) (node (node (lf 86321931657349) (lf 3506547) (lf 86321931657349) (lf 86321931657349)) (lf 1433647) (lf 14027448463) (lf 7584210991)) (node (node (lf 84122774184073) (lf 100066027552796) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 9076770979996205891734) (lf 16980599003))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 88521357631641) (lf 116560312827956) (lf 88521357631641) (lf 88521357631641)) (lf 35738356260897) (lf 139103053717661)) (node (node (lf 113810124955783) (lf 3260747) (lf 113810124955783) (lf 113810124955783)) (node (lf 8486322024707362447522) (lf 15772319828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 128107668906183) (lf 108203214782563847118798886)) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 62128917192721) (lf 1007667)) (node (node (lf 10404368998033204142098) (lf 98966650126366) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107989974220062870) (lf 48933972287513) (lf 7449862207))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (lf 1728707) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3178845) (lf 1543675923) (lf 1543675923)) (node (lf 89464347826474012186542088) (lf 138553498501216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1794255) (lf 57731273269289)) (node (node (lf 84023517546408279781031942) (lf 123154966773776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 14295916691) (lf 8121131093)) (node (node (lf 51131384569883) (lf 12080021539) (lf 51131384569883) (lf 51131384569883)) (lf 66524279119913) (lf 136904298930389) (lf 8389533761)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 122606352326811) (lf 1335403) (lf 122606352326811) (lf 122606352326811)) (lf 35738221977629) (lf 14967070875)) (node (node (lf 110511187370117) (lf 3506487) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517145063557) (lf 14227767363) (lf 99517145063557) (lf 99517145063557)) (lf 56630687948871) (lf 1013431976714764496)) (node (node (lf 29138736029701) (lf 3539303) (lf 29138736029701) (lf 29138736029701)) (lf 4094042157) (lf 15906480269) (lf 1941739)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (lf 93091568025198314593337364) (lf 52232641372183) (lf 16577650871))) (node (node (node (lf 4630814725) (lf 3522841) (lf 4630814725) (lf 4630814725)) (node (lf 18143888220177) (lf 123156577386536) (lf 18143888220177) (lf 18143888220177)) (lf 4228243487) (lf 123709890978005)) (node (node (lf 918828892453707908) (lf 3211591) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 88858040197222780681601030) (lf 16913031292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1646665) (lf 129757943185572)) (node (node (lf 117108257235077) (lf 3408249) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 14966972559) (lf 131407143362735)) (node (node (lf 119307817394325) (lf 109961632350236) (lf 119307817394325) (lf 119307817394325)) (lf 93696104730989123407855638) (lf 53332287348821) (lf 139105067180253))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (node (lf 88521357598865) (lf 12080472116) (lf 88521357598865) (lf 88521357598865)) (lf 12953567408) (lf 1826911)) (node (node (lf 26939175854089) (lf 3375445) (lf 26939175854089) (lf 26939175854089)) (node (lf 31338833174565) (lf 123159664394326) (lf 31338833174565) (lf 31338833174565)) (lf 7969930299079227113608) (lf 9076870068535266394310)) (node (node (lf 30238650343447) (lf 86871082516496) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 123709085556881) (lf 111830139851395718072385586)) (node (node (lf 120407194837147) (lf 13087522846) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 66526426767385) (lf 1024097))) (node (node (node (lf 40134925950983) (lf 3326251) (lf 40134925950983) (lf 40134925950983)) (node (lf 303139) (lf 136351656640566) (lf 303139) (lf 303139)) (lf 46734143692805) (lf 122610245099679)) (node (node (lf 82814444134824463330082835) (lf 3342685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1044931881915957412) (lf 138553901154406) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1679437) (lf 66527500509225)) (node (node (lf 87421443301511) (lf 9664593936) (lf 87421443301511) (lf 87421443301511)) (lf 3959873587) (lf 1744981) (lf 7852433461)) (node (node (lf 85837127663781805736280084) (lf 12885426211) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 136903762026649) (lf 8120967233)))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 16643981347) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 1810525)) (node (node (lf 110512261243017) (lf 3244349) (lf 110512261243017) (lf 110512261243017)) (node (lf 12148121765) (lf 15033172035) (lf 12148121765) (lf 12148121765)) (lf 127007486189767) (lf 1013431976446263456)) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 90673421238059478307602444) (lf 6375989319) (lf 1941613)) (node (node (lf 31337759285257) (lf 10201464856) (lf 31337759285257) (lf 31337759285257)) (lf 99517816152213) (lf 103367511405016791359471638) (lf 16712122600))) (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 53328528777233) (lf 11275206696) (lf 53328528777233) (lf 53328528777233)) (lf 106115691372719) (lf 139103053766813)) (node (node (lf 43432789811215) (lf 3375433) (lf 43432789811215) (lf 43432789811215)) (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 57729259970569) (lf 1892455)) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 53331750412361) (lf 111225344864161882050265136)) (node (node (lf 972865490711134356) (lf 126454307012636) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642841239) (lf 53332287348809) (lf 139105000063196))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 123705863954577) (lf 138550545711156) (lf 123705863954577) (lf 123705863954577)) (lf 12953452704) (lf 53332690001951)) (node (node (lf 82209907429036952849072136) (lf 3490133) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 26940786663433) (lf 14362214486) (lf 26940786663433) (lf 26940786663433)) (lf 647245) (lf 9076870068535266164902)) (node (node (lf 47832447000599) (lf 98965710602256) (lf 47832447000599) (lf 47832447000599)) (lf 62125695639569) (lf 1008921229187940496) (lf 2023603)) (node (node (lf 120407194820755) (lf 123155906297886) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 119311441764505) (lf 991297))) (node (node (node (lf 22541666230281) (lf 3178801) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351843) (lf 109964048269376) (lf 1351843) (lf 1351843)) (lf 14295834821) (lf 6510338141)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 483373) (lf 16644923512) (lf 483373) (lf 483373)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 118207768879239) (lf 86871619387416) (lf 118207768879239) (lf 118207768879239)) (lf 12550840499) (lf 102762974726248130400632852) (lf 8121147447)) (node (node (lf 121506572230805) (lf 1597603) (lf 121506572230805) (lf 121506572230805)) (lf 8254873627) (lf 136903761928345) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3522835) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18144022470681) (lf 98967321215016) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211759) (lf 53332555767885)) (node (node (lf 15944059559941) (lf 3162431) (lf 15944059559941) (lf 15944059559941)) (node (lf 30239724216359) (lf 1925187) (lf 30239724216359) (lf 30239724216359)) (lf 127008023109831) (lf 1892579)) (node (node (lf 117108257235091) (lf 3506545) (lf 117108257235091) (lf 117108257235091)) (lf 11611185293) (lf 100949364644900102929432590) (lf 139104127393965)) (node (node (lf 84628054252200188107210772) (lf 10469269532) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 99517749035156) (lf 135804250415255) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3522847) (lf 11074183301) (lf 11074183301)) (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (lf 105015642808479) (lf 139103322218701)) (node (node (lf 96216999387271) (lf 3539273) (lf 96216999387271) (lf 96216999387271)) (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (lf 99135754527523827993837576) (lf 61029808365639)) (node (node (lf 7822230220957885309074) (lf 3359103) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226791) (lf 62127843418129) (lf 958515)) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 48934106505241) (lf 909375))) (node (node (node (lf 11208417415) (lf 3408169) (lf 11208417415) (lf 11208417415)) (node (lf 106113677893777) (lf 109963377180726) (lf 106113677893777) (lf 106113677893777)) (lf 680003) (lf 6376054863)) (node (node (lf 7674638247921714299016) (lf 3424599) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 57727112224777) (lf 15033262176) (lf 57727112224777) (lf 57727112224777)) (lf 1695949) (lf 62129454243913)) (node (node (lf 47830836371463) (lf 13087408144) (lf 47830836371463) (lf 47830836371463)) (lf 106114751766697) (lf 5704933395) (lf 1859795)) (node (node (lf 981886983818403986) (lf 136350046027806) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542185) (lf 136903762043081) (lf 8389599345))) (node (node (node (lf 79791760533807327459983364) (lf 3391797) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (lf 14295801989) (lf 6510321697)) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 876603) (lf 16912449648) (lf 876603) (lf 876603)) (lf 14027432133) (lf 16712016041)) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 121510599237781) (lf 7986798679)) (node (node (lf 990878240020267148) (lf 14228414548) (lf 990878240020267148) (lf 990878240020267148)) (lf 16845889723) (lf 6376104027) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 17044242358287) (lf 15435874339) (lf 17044242358287) (lf 17044242358287)) (lf 33539064504349) (lf 14832853147)) (node (node (lf 110512261111943) (lf 3359031) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517413531813) (lf 138551351017536) (lf 99517413531813) (lf 99517413531813)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 46732801122323) (lf 3424615) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064430754) (lf 13758931085) (lf 909419)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661720085) (lf 990909030104334484) (lf 16712130743))) (node (node (node (lf 4630618117) (lf 3408153) (lf 4630618117) (lf 4630618117)) (node (lf 35736342749209) (lf 109962437656616) (lf 35736342749209) (lf 35736342749209)) (lf 34638307647519) (lf 51132995575837)) (node (node (lf 112711552868493) (lf 3260741) (lf 112711552868493) (lf 112711552868493)) (node (lf 56627600613383) (lf 16643981379) (lf 56627600613383) (lf 56627600613383)) (lf 8486430125394151096454) (lf 15637979301)) (node (node (lf 99516339658901) (lf 3539315) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 14966972615) (lf 7449927759)) (node (node (lf 119307280507029) (lf 105563585773596) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 9076798002144061472918) (lf 16980598971))) (node (node (node (lf 1543577607) (lf 3195173) (lf 1543577607) (lf 1543577607)) (node (lf 88521357631633) (lf 117659824472116) (lf 88521357631633) (lf 88521357631633)) (lf 35738221944865) (lf 139103053652125)) (node (node (lf 113811198828687) (lf 3293515) (lf 113811198828687) (lf 113811198828687)) (node (lf 8486285992611741450374) (lf 14227996756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 128107132035269) (lf 108203214755541699262988326)) (node (node (lf 30238247673875) (lf 3539327) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 123709085573321) (lf 811091)) (node (node (lf 10404369013426501148690) (lf 100066161770526) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653868811560468630) (lf 66526426865689) (lf 14093861976347205419070))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 13745036271623) (lf 13745036271623)) (node (lf 123708011454617) (lf 12214689846) (lf 123708011454617) (lf 123708011454617)) (lf 1859779) (lf 123710025162959)) (node (node (lf 3422724115) (lf 3244381) (lf 3422724115) (lf 3422724115)) (node (lf 89464347826477860678582280) (lf 15435915366) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1794243) (lf 66528037642313)) (node (node (lf 87421443301523) (lf 126453501706256) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 14698602707) (lf 8121131061)) (node (node (lf 33537319477269) (lf 12080930868) (lf 33537319477269) (lf 33537319477269)) (lf 66524279119897) (lf 123709622493337) (lf 8389402689)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 105014032031895) (lf 1925283) (lf 105014032031895) (lf 105014032031895)) (lf 68723839311925) (lf 14698569883)) (node (node (lf 92919001391241) (lf 3522871) (lf 92919001391241) (lf 92919001391241)) (node (lf 12148088997) (lf 14228676692) (lf 12148088997) (lf 12148088997)) (lf 56630687883271) (lf 8302034753247350751392)) (node (node (lf 46730922074117) (lf 3178861) (lf 46730922074117) (lf 46730922074117)) (lf 4094009381) (lf 1695823) (lf 1958123)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 93091568007182266614972436) (lf 103367511432038939215151174) (lf 2039929))) (node (node (node (lf 9463472261) (lf 3277083) (lf 9463472261) (lf 9463472261)) (node (lf 35736342732825) (lf 126455112319016) (lf 35736342732825) (lf 35736342732825)) (lf 96111964126363120197550110) (lf 139103322218715)) (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 88859811120685952352403462) (lf 116561655005256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535120453701) (lf 127558517031076)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 3154436111) (lf 16040714383) (lf 131407344681134)) (node (node (lf 119307280490633) (lf 116558702215196) (lf 119307280490633) (lf 119307280490633)) (lf 93696104703966975552176150) (lf 48934106603593) (lf 139105000063196))) (node (node (node (lf 4765048839) (lf 3326245) (lf 4765048839) (lf 4765048839)) (node (lf 106113677910169) (lf 15772057652) (lf 106113677910169) (lf 106113677910169)) (lf 12953567392) (lf 6510338139)) (node (node (lf 82208726765350394861289480) (lf 3391829) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 22542605918217) (lf 126458199326806) (lf 22542605918217) (lf 22542605918217)) (lf 8560262138234951729288) (lf 9076870068535266394278)) (node (node (lf 47830836387863) (lf 9663963152) (lf 47830836387863) (lf 47830836387863)) (lf 62125695672361) (lf 123709085524113) (lf 2056439)) (node (node (lf 102814874558611) (lf 109961766567966) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 123709622509781) (lf 1024065))) (node (node (node (lf 13745036271621) (lf 3457325) (lf 13745036271621) (lf 13745036271621)) (node (lf 319523) (lf 138550679928886) (lf 319523) (lf 319523)) (lf 11953832472922519257092) (lf 122609976598687)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 1044928033423917192) (lf 917611) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5436448837) (lf 16712016103)) (node (node (lf 100615985504407) (lf 136349106503696) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 51132995510293) (lf 2023543)) (node (node (lf 85837127663781805736280076) (lf 12886237248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228358203) (lf 136904298930377) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3358995) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104910) (lf 16644333688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 95509714830349899919687708) (lf 53332555817045)) (node (node (lf 6198790635083801870468) (lf 3277117) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12148056197) (lf 15033983072) (lf 12148056197) (lf 12148056197)) (lf 113812943986823) (lf 1013430876934635680)) (node (node (lf 46732801122309) (lf 3375473) (lf 46732801122309) (lf 46732801122309)) (lf 11879686309) (lf 7449731143) (lf 13429788191944845393964)) (node (node (lf 31338296188937) (lf 136349643374616) (lf 31338296188937) (lf 31338296188937)) (lf 12148162724) (lf 103367511432038939215052822) (lf 16712122584))) (node (node (node (lf 10000375941) (lf 3359007) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293661) (lf 136350717116456) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 123709890928845)) (node (node (lf 9961448981879765196806) (lf 3408201) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 100616656707719) (lf 13422649416) (lf 100616656707719) (lf 100616656707719)) (lf 99135754527527676485877828) (lf 57731273482279)) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (lf 12819243183) (lf 62127843434569) (lf 974965)) (node (node (lf 972861642219094152) (lf 10469859356) (lf 972861642219094152) (lf 972861642219094152)) (lf 105015642742935) (lf 66526963769431) (lf 16980476124))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454623) (lf 105565330604086) (lf 123708011454623) (lf 123708011454623)) (lf 1597507) (lf 6510338127)) (node (node (lf 82209907429036952849055752) (lf 3539285) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31338833174537) (lf 136353804124246) (lf 31338833174537) (lf 31338833174537)) (lf 745551) (lf 9076870067985174806694)) (node (node (lf 30238650327059) (lf 100065222246416) (lf 30238650327059) (lf 30238650327059)) (lf 91882494649641645491191824) (lf 1728595) (lf 2056419)) (node (node (lf 120409073901723) (lf 126454441230366) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 123709622509769) (lf 925793))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368227) (lf 116561118134336) (lf 1368227) (lf 1368227)) (lf 117111478853765) (lf 53332690051105)) (node (node (lf 14161207443) (lf 3539297) (lf 14161207443) (lf 14161207443)) (node (lf 876589) (lf 16912449643) (lf 876589) (lf 876589)) (lf 5167947789) (lf 136904835915945)) (node (node (lf 118209782161559) (lf 10200834072) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 102762974708232082422267924) (lf 974951)) (node (node (lf 121506572181645) (lf 13422362659) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124558541550665754) (lf 9150593986187843240136) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 18144022470673) (lf 100066832859176) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211743) (lf 68725987057749)) (node (node (lf 24740957921293) (lf 3211583) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841275035655) (lf 1597547) (lf 25841275035655) (lf 25841275035655)) (lf 118211393151111) (lf 15638225061)) (node (node (lf 99516339626131) (lf 3539313) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 14027448519) (lf 1135037413930401964)) (node (node (lf 84628054252196339615170568) (lf 10940022812) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12148048020) (lf 9076798002144061571270) (lf 1024123))) (node (node (node (lf 13221666949) (lf 3178785) (lf 13221666949) (lf 13221666949)) (node (lf 87046201075363972919820312) (lf 12080144436) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 864796144299262110) (lf 123709890863261)) (node (node (lf 113809185431687) (lf 3162443) (lf 113809185431687) (lf 113809185431687)) (node (lf 127005338427527) (lf 117661971955796) (lf 127005338427527) (lf 127005338427527)) (lf 99135754527527676485877768) (lf 61029808365607)) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11745419407) (lf 62128917192777) (lf 974931)) (node (node (lf 17044376608787) (lf 10603487262) (lf 17044376608787) (lf 17044376608787)) (lf 1107989974220161190) (lf 66526426882073) (lf 778303))) (node (node (node (lf 13355901063) (lf 3457321) (lf 13355901063) (lf 13355901063)) (node (lf 123705863938193) (lf 116560447045686) (lf 123705863938193) (lf 123705863938193)) (lf 811075) (lf 52232641437727)) (node (node (lf 7674638256168252850316) (lf 3473751) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 57728186064937) (lf 15772418144) (lf 57728186064937) (lf 57728186064937)) (lf 1679555) (lf 62129454243881)) (node (node (lf 47832447049751) (lf 109960827043856) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 5839151123) (lf 1859763)) (node (node (lf 981886983952621714) (lf 138549069316126) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542169) (lf 119311441666201) (lf 8389599329))) (node (node (node (lf 84122371432583) (lf 3424565) (lf 84122371432583) (lf 84122371432583)) (node (lf 29140078370853) (lf 12885778496) (lf 29140078370853) (lf 29140078370853)) (lf 7822338331541218279556) (lf 106389051217826615441096736)) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 10994736881380318609442) (lf 138555109113976) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 14832771277) (lf 15638012073)) (node (node (lf 100615985488007) (lf 100065759117336) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 119311307415701) (lf 7986798647)) (node (node (lf 990879889489035404) (lf 14362001443) (lf 990879889489035404) (lf 990879889489035404)) (lf 12550824091) (lf 8255152219) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0624385b50b1d 0x2c0e03f80890039 0xef61de87550789 0xe7a1e2c3730781) (w 0x164a146c131051a 0x17c2984b058ab2 0xcec0ef866b0432 0x72583c305066e)) (q (w 0x1642584c085011a 0x23642c8c5970e7e 0x165e0d08825100e 0x2a2585c6550b72) (w 0x16e42c84b0d8a0e 0x4441c64b0f8caa 0x2c4e1b3876d1623 0x22d458ac93f11b1))) (q (q (w 0x1b9425e8591162f 0x1d241d74b19890e 0x200c484888d0d8e 0x164446f88e11002) (w 0x1e0424386e5054a 0x200e49f88869003 0x6741d68b1b904a 0x2c7e0888b1d86ce)) (q (w 0xbfc214829d0755 0x1fdc42288670506 0x243f787f50fe2 0x16cc0ce4b218ef6) (w 0x2c544124b2382aa 0x16f40d08593164b 0x19942754b2780ee 0x1d2c2c94b298cd6)))) (q (q (q (w 0x1d642c14b2b8e82 0xd9c1d64b2d8f5e 0x16bc2ba4b2f82be 0x4ac00e4b318ab2) (w 0x24fc49e4b338236 0x59c0b6801c927b 0x16bc0af8594966b 0x169a59bc5590f02)) (q (w 0x124c2d0c5a10ea6 0x4241c64b398cce 0x2c3e0a78b0e9677 0x2cf63cb874f0f5d) (w 0x2b94543825713bd 0x2d0612881b8967f 0x2d0e2198439060d 0x2aca5a2c24f0371))) (q (q (w 0x2aea5a3c5f50be6 0x2d1e5a38ae30be2 0x265c4c385ef1319 0x24ec4184b49968e) (w 0x2d2e09785829063 0x2d3646c893f1199 0x2b8c4ee82571509 0x21fc4978832969f)) (q (w 0x99c12789d490ff 0x28b25a9c1b916a3 0x15da5aaca290bce 0x1d942d8858f169a) (w 0x24843a64b578ab2 0x1c043cd4921900e 0x2d6e37a879296b3 0x27225a9cb5314f5))))) (q (q (q (q (w 0x6e45a9826704a2 0x242448d88de96a7 0x2d7e401887a96bb 0x23c45b0c93b119d) (w 0x288437e8a8496c7 0x2d9e37d899696cb 0x1bfc3554b69930e 0x2db61e7838e96d7)) (q (w 0x71a479c8f511e5 0x16920e3c60307ea 0x2d8c33f43f58932 0x11c623885808c07) (w 0x2d8e53a85f114f5 0x2dbe4e785f113a9 0x266a5abc77316ad 0x20840b14b7184b2))) (q (q (w 0x2dce3aa83989043 0x2db25bac35d060d 0x1cf41c44b6d86ce 0x24fc48b43898726) (w 0x4bc56443939206 0xa3c1cb4b7794a6 0x29440978ac696f3 0x21ac47788c696f7)) (q (w 0x1e5a5bec2ff09b6 0xadc1e14b7f8f0a 0x2e063c38796856f 0x725c1c3770731) (w 0x1cec2bd4b858246 0x18543d945738ae6 0xbfc3ff886c8af7 0x21f449d892c90db)))) (q (q (q (w 0x2e262b08582970f 0x160a5c5c7a7060d 0xc5c1834b8d8c8a 0x2e4649d887c971f) (w 0x2e4e50b8aa90039 0x2e5646a88f51105 0xf245cbc577071e 0xef25ccc76d06ce)) (q (w 0x23d446a42b18562 0x29241338a3c91ab 0x2b341338a789737 0x96c12c8a7a973b) (w 0x2e862a384ea973f 0x2e8e12d824513a9 0x2e9613a827705dd 0xc1a5d3cb611259))) (q (q (w 0x10e42198ba98636 0x2eae33485a08867 0x2bea5d6c93f1205 0x1d2c2bb4baf8fb2) (w 0x21ae43582fe9763 0x1eca5d9c6070d21 0x1d3c3d94bb58c82 0x27044e6801c976f)) (q (w 0x5c40ba816b139b 0x27ac3c683c29773 0xe625ddc27704f2 0x5a400e4bbd86e6) (w 0x96422a4bbf82e6 0x2e1609b8b849783 0x6ca5e1c4750b09 0x14043554bc58122)))))) (q (q (q (q (q (w 0x2f2621083aa978f 0x223c2cc880511c5 0x2f3623a86ae9797 0xe325e7c5e90f31) (w 0x24bc46e4bd18e96 0x1f5c4ca4bd39286 0x2f5e03c894897ab 0x219c5ecc9290fe9)) (q (w 0xc7c38f4bdb8012 0x230a5eec6ab0d5e 0x2f6626d800917b2 0x163a5efc3730735) (w 0x2f8e3bc8be18ca6 0x2f96467893b116d 0xf245f3c3670755 0x2fae10d821897d3))) (q (q (w 0x1ff25f4c77b17d1 0x23d447047fd8ffe 0x11ba5f6c88d0fff 0x22fc5f7c7f1114a) (w 0x47c5c14bf189b6 0x2fce1bc83069707 0x25f25f4c42117d1 0x1aba5fac97f078a)) (q (w 0x1e943b14bf784fa 0x188408a857497f3 0x1e0c3ca4bfb8eda 0x2b525ffc6cb17fb) (w 0x1e042c74c018fc6 0x30163f18a829807 0x15d2601c5591805 0x174c3c94c078ab2)))) (q (q (q (w 0x302e5f685909813 0xf34597c781165d 0x303e5f683ae981b 0x30460aa83670b22) (w 0x22ea585c14f1615 0x201441648bb91ea 0x304e1248454905b 0x2260ac10b1345)) (q (w 0x2f823fac7f70fea 0x15643bc8575169a 0xcf419a844c8fef 0xe3c3a5857497c3) (w 0x306619a8450982f 0x1d40d04c1b867a 0xaf45f983c0983b 0xdcc1cb4bf384ee))) (q (q (w 0x21864028860983f 0xc1a447c805111d 0x1bac25f4c21856a 0xd9c1c74c238a7e) (w 0x2212612c111079a 0x2f6c17f4805900a 0x2f6e14a8c1e910b 0x12f2433c86705fd)) (q (w 0x230c26d4c2780f6 0x30a648d89189187 0x21f643e893b104d 0xe62615c10b1359) (w 0xf4c51d4c2d807a 0xf3451e4c2f87be 0xe3a617cc2f14ae 0x2c7a618c76d0222))))) (q (q (q (q (w 0x30ce3bd814d0856 0x20a445cc91b1171 0x30560888c14986b 0x15da1bec0f906f9) (w 0xd941ce4c3797ca 0x1ec03b89529873 0x30f638d86ac9877 0x30fe3bd814d0761)) (q (w 0x22620cb61104d 0x30fa3f8c7f10fde 0x1f5c57e4c438856 0x311e58a887a988b) (w 0x20a442fc91b10bd 0x245f787ee9893 0x2fbe59285948fdf 0x15643c081551646))) (q (q (w 0x313660785949897 0x672627c1450b21 0x30c2628c5751882 0x287a629c26d04e2) (w 0x288262aca5707d2 0x315662a83d307ae 0x2f8a585c2291615 0x1d041d44c578ab2)) (q (w 0x53c4e343a98762 0x1d063eb8a508763 0x2a0a62cc7d715a9 0x31763ed8c5b8fae) (w 0x304262fc367075d 0x11f43574c118f02 0x43608681a298c3 0x201e4038887075d)))) (q (q (q (w 0x682631c35f01bd 0x11f42c44c65986a 0x31a623a858098cf 0x3f2635c6531455) (w 0x18843fb4c6d8392 0x15ac3b14c6f8eda 0x31be08a8c6e98e3 0x221c639c93f10b5)) (q (w 0x31d62fa8792910f 0xeca626c7811899 0xffc3b14c77911e 0x2540dd4c798802) (w 0xecc5f6859498f7 0xa5c1cd4bed8f02 0x3de07b856a98fb 0xe322b5c21b0d25))) (q (q (w 0xf346084c7f96be 0x32062f987989823 0x320e215815f17d9 0x7219fc33f0191) (w 0x307c1cc80ef007a 0x118c13b8373190b 0x31240d14c8780c2 0x322603d86eb05ce)) (q (w 0xb9a625c5b31895 0x1e6a645c6eb00f6 0x323e2f78c8d8df6 0x53c1de84371389) (w 0x1d0c3e34c91828a 0x1c8c64ac6c31927 0x271464cc661192f 0x9a4227841b086e))))))) (q (q (q (q (q (q (w 0x242c25f854312aa 0x24bc47a88b51286 0x236446e88e1127e 0x121c5288c910b2a) (w 0x291c522877d0ab2 0x1e5c2d585d90bca 0x292c52186e500f6 0x32463c383e3147a)) (q (w 0x1d8a64dcbdb060d 0x13a43888aa101ee 0x540c440f78e26 0x179407b8c9b0032) (w 0x10c421a87970bb2 0x3de1b98787086e 0x10ec388cc991391 0x1c42550c77d0836))) (q (q (w 0x2a0c5508c9b087a 0x24bc47a89431216 0x121c2ca88dd11c2 0x29e453b877d0ab2) (w 0x1e5c2d585d90bca 0x27bc20d81450f0e 0x1642388ca751502 0x2a862de84870cc2)) (q (w 0x165464cc7470d85 0x29d43728710993b 0xf0c1df80f714fa 0x6343c38c9106e6) (w 0x1f2c5354711991e 0x2692650ca6f193f 0x9840cd8ca38216 0x18a45984ca58436)))) (q (q (q (w 0x1e5c3a98580994f 0xe5a654c5e50c72 0x1d54655c7b10d4a 0x32b63cd87970e9e) (w 0x271a657c0ef0275 0xd7c3e38b430cc2 0x150c36189570e86 0x17645bf47438e46)) (q (w 0x95c1d88ca49963 0x106c3a18a6a994b 0x329425f844f08aa 0x209445a89431216) (w 0x238449f892f11ea 0x29a44f588d911ba 0x298424385bd0efa 0xe5a3a1ca5d1962))) (q (q (w 0xc6c3d8875b062e 0x113c22a8b43194b 0x53c4e382571967 0x327c53787430b2a) (w 0x1e5c2f28a5f0ab2 0x16f43be8a6913d6 0x29746588a61090e 0x2a84592819a8e87)) (q (w 0x271c0a7821d196b 0x32b4345844f1686 0x190407f831f134a 0x1ec43d98399072e) (w 0x29842de8a6913d6 0xa545a14cb79962 0x32ee1cb844f1973 0x1d54650ccb71941))))) (q (q (q (q (w 0x1b9403d87430e9e 0x28ec62a8a6514ba 0xf8c1648c8f0e22 0x1f2c57d471187ae) (w 0x307a65ecaff196f 0x32fe1b98c2d985a 0xef40bc817f003a 0x5fe5548a17086e)) (q (w 0x4ec660c261089d 0xe6465f80ef1987 0x15d2662c373077a 0x10d464d4cc78c52) (w 0x15b46628cc98862 0x2a1450b8af5031a 0x25bc2a780dc998b 0x1ec03a80af1576))) (q (q (w 0x20e40cd820b00ca 0x237449f892f104a 0x70c5be40dd91b2 0xa5418341c38382) (w 0x333621884351997 0x29b460f8a1715ea 0xfb41f18a5307ae 0x18dc3168ba0999f)) (q (w 0x178c23a8581099a 0x1ec2de8cb49743 0x14c3a98ba11576 0x87466783bd077e) (w 0x3fc09a8b851376 0x2aa450b8af50732 0x27740a7837315d6 0x294c1eb8a6d02fe)))) (q (q (q (w 0x331456483ed07c6 0x29b41f18a53150a 0x32d61eb83ed0e22 0x2e4c1838293183d) (w 0x6140be8431086a 0x2b5c3c683c3077e 0x294c5368373196a 0x1c4457a8a17150a)) (q (w 0x1c461eb83ed07c6 0x1f1a65ac5470999 0xefa5e9cb0517a6 0xdcc3c58cd19992) (w 0x285c5428a5314da 0x3dc1df4cd395ea 0x335e2f2879699ab 0x1e0c377869d0da5))) (q (q (w 0x336e5f284c099b3 0x33561b98cd50785 0x334a66ec6670b3d 0xfb41f1871119b2) (w 0x32c4523471187ae 0x624077839899a7 0x95c2274cdf831a 0x1741db8cdf19c3)) (q (w 0x326a671ccb106e6 0xf1419e8ce58862 0x32c45698ce319cf 0x29e2671c78704ee) (w 0xf8c6698ce31962 0x198c2cf4ce98e22 0x32fc5294ceb8ace 0x5f42b485a499db)))))) (q (q (q (q (q (w 0x9dc6734cef8f1a 0x2e4a673c78d15ea 0x339c02e8cf182fa 0x1692673ca5319da) (w 0x2b5a343c5a90d0e 0xf8c6748a8519ce 0x2e4a673c71107da 0xdcc66f8179185a)) (q (w 0x19845a74c2d80ba 0xf042c58c2c99bf 0x15945c94c2d86e6 0x9dc5c2839899d3) (w 0x31cc46c4ced9552 0x1b9455082e319e7 0x53c5d08abb00f6 0x307c13e8ce113ba))) (q (q (w 0x2bd414d8ced00aa 0x2e8657583731552 0x4c0058cc30731 0x2d342ba4cc386e6) (w 0x2f845424ced960a 0x33de3308b0499eb 0x330c67accf5058d 0x30b43a9878b1742)) (q (w 0xb245428a53199e 0x9dc1f683e3031a 0x257a5d0cce70e22 0xb1a616c07b00ea) (w 0xb245f08cc38dde 0x333e3c3879504ee 0xc1c38984e918e1 0xdcc60f82950d3e)))) (q (q (q (w 0x1e1c3cb85e50f2a 0x17415d83c50862 0x9dc6678013002e 0x242a15dc7870b16) (w 0x13a647086c911ea 0x27140a78aa10e46 0x1a7e243877d086e 0x1e1c638c6ef0f29)) (q (w 0x33e623486b0999f 0xc5c18d8a431632 0x53c03a85ab0bde 0x25543308797060e) (w 0x9a43af8379138a 0x113422783c104ae 0x33ee5258a4f0f0e 0x17bc521869f14a1))) (q (q (w 0xf8c3ca87970db2 0x17467d869f8f0e 0xa6c1648a4b058e 0x33ee5f083e304ee) (w 0x33ea67ec7cb14a1 0x33ee3c382bb18e2 0x121c67fc7230d91 0x1bbc53e8a830efa)) (q (w 0xb8c42d893f1206 0x1b642f78a7500f6 0x9f43c387950f2e 0x1bec53a4d01983e) (w 0x28f414d8d009a07 0x1c446738ba119f6 0x2d742ca4ba187c6 0x31c453e4ce78d92))))) (q (q (q (q (w 0x9dc5f082c49a03 0x31c2162c2c918aa 0x29b41628d058f06 0x1c445d083d707da) (w 0x1c463c38cd4858b 0x63438882bb19c5 0x12fc61a819a8577 0x1b643a18a649743)) (q (w 0x1bbc3ca8797098a 0x1e5c2628a5d00f6 0xfb45368a3b0f2a 0x3282262c3e307ae) (w 0x1bec3a1ca5d00f6 0x1e0c53287550e9e 0x1e6c2f787429943 0x1d543c18a651942))) (q (q (w 0x29b451d84c50e9e 0x13161f183d707da 0x33423a1c6fb14b9 0x10c46654ca186e6) (w 0x321c1e2839719a3 0x2bd41b98ca1057a 0xf0a643c2bb142e 0x328266ac05f00c2)) (q (w 0xb1a650ca1715ea 0xb246438ca117c2 0xdcc66a82bb142e 0x3bc01e8b92990f) (w 0x32861b98399183e 0x321a671c5290e5d 0x2df2643c4c507da 0x33a2394c7270e52)))) (q (q (q (w 0x11d41cd8585052e 0x2e1650b8b850bc6 0x2bea674c7470d8d 0x321c1624d078dbe) (w 0x33140308cf4990f 0xef267aca170592 0x285c684caf51992 0x33d45644d0b8576)) (q (w 0x118c6858061170a 0x37267ac2bb06e6 0xc7418b89bb043a 0xe6460f80ff026a) (w 0x53c3308aa1060e 0x2b2420d8431086a 0x5fc66283bd13ba 0x2aec25485bd00c2))) (q (q (w 0x2bd41b9846319ea 0xaec56b8aeb142e 0x12a45c28ac881bb 0x3741dd805f198a) (w 0xaec643878b0f1a 0x131423183ed06e6 0x17bc3cb40dd858a 0x334c67d8c9082ff)) (q (w 0xb14262878702fe 0xfb41f180dd14a6 0xb1466784c48577 0xfb41f180dd14a6) (w 0x2c5c25e40dd8576 0xeee34e86ce8577 0x12b425285290dde 0x28f41b98cd508c6)))))))) (q (q (q (q (q (q (q (w 0xfb4542878707c6 0x13162c582c918aa 0x29d2550c5ef16b5 0x2a143c38aa1098a) (w 0x13161648c5507da 0x29e437785d90f31 0xb2462a8787098a 0x1e52262c3ed150a)) (q (w 0x2a143c384c50d96 0xb2406e8c5507da 0x17bc25444c5858a 0x13143cb84630bb2) (w 0x31543c3837319aa 0xb1406e8a85147a 0x37616483e307da 0x340a162c60703b9))) (q (q (w 0x1540dc44a9890e 0x6dc12d8140898b 0x4c00580550372 0xf0c1e0833d058e) (w 0x2cc45a685948d97 0x15643be84870b5e 0x321e2f98796970b 0xe62648c0dd1302)) (q (w 0xcc1cd4cc5824e 0x2cd467ac12b0376 0x1d2c2cc4b3584a2 0x33ee44588df0766) (w 0x222c3e387450765 0x2424497891b1286 0x12a43644745920e 0x198454187230e8a)))) (q (q (q (w 0x2cd44e4842b0953 0x17cc4f78a73028a 0x57c25449078db2 0x2a0a254c6d90856) (w 0x1b6445a84bf0a86 0xfec1624b3594ea 0x193434882190426 0x2cd449f88d90b1e)) (q (w 0x25642ac85af090e 0x1fc0288a7714ea 0x2ccc08d812f010a 0x9445a081b500ca) (w 0x331448384a91392 0x295c15283cb147a 0x1dbc3c2878714f2 0x27bc5398c910eaa))) (q (q (w 0x3744c085f314fa 0x3744c085f30f36 0x84e3e5899880a3 0x25d4162c2571975) (w 0x1c8c673815f0953 0xa943be899312f2 0x242c3634b3592fe 0x3246470874911ea)) (q (w 0xf2c4be8b351329 0x16ac3aa878712fe 0x1e3c5a484870dca 0x17944c485590ce6) (w 0x1e542f985d91316 0x13a42c74b358f36 0x10dc4ba86610e46 0x9a434944e98efa))))) (q (q (q (q (w 0x150c30a864d1292 0x12fc2ba858f0a66 0x246c45a88cd11be 0x15644818909127e) (w 0x307c4be838519fe 0x16ac13e82cd05b6 0x19cc3c78b49090e 0x2624658898b0efa)) (q (w 0xc1a166c7970bca 0x9a4229833506be 0xde417180791292 0x24fc1e083bd10b6) (w 0x1b246738903028a 0x264c4bc84e90e46 0xb6e3be84870b56 0x150c4a48269089d))) (q (q (w 0x236449f88b5097e 0xe161de81450b2a 0x23d44a1890b192d 0x163c46e88e1125e) (w 0x106c21b89750cc2 0xb5c1c244e98efa 0x1db45fa42d78536 0xb6c67382cd028a)) (q (w 0x2654274872305ae 0x16ac59a86d90742 0x19cc3c78b49090e 0x32c44c585590efa) (w 0xb363cb85e51312 0x339c0af8ce112e9 0x265216bc5590efa 0x1c8c4ca42db8f96)))) (q (q (q (w 0x16ac36c82d7070b 0x19cc3c78b49090e 0xb5e15285e51312 0x1df42ca8c9117d9) (w 0x26543d8821289d3 0x32ec22a875b0636 0x57c4ba82571686 0x25f416b841b09d2)) (q (w 0xb344bf82a50796 0x262c4c484870ab2 0x32c42d585e51692 0x1b643c786730f2e) (w 0x84e4c98979166a 0xb3636c83850d91 0x10ac0af866119f5 0x242448d84a905af))) (q (q (w 0xa944c98979059a 0x121c5b442cd92fe 0x25fc1e5897d059a 0x1dbc3c287871316) (w 0x2cd43c782130eaa 0x1f2c37d8abc8427 0x18f42a58696859b 0x12a637d8a42870b)) (q (w 0x17cc2548cad0599 0x12a63a286c4859b 0x121c16686fb1571 0x1f2c6568ad8859b) (w 0x17cc1668a4715aa 0x84c59a83cb0f0a 0x121c3a142cd81ba 0x37459a82cd14c2)))))) (q (q (q (q (q (w 0x1a52166c7870f0a 0x12fc2c785330c9a 0x24ec03288b711b6 0x2cc40a288cf0372) (w 0x15643b68115170a 0x32b451d47458b5e 0x190452f89a50e8a 0x185413385f30c72)) (q (w 0x1d143e58a6e8e8b 0x1e14530876f0db2 0x1e1c53586fb14ba 0x16bc46f858e8e8b) (w 0x246452f891b0ab2 0x1c5435187351952 0x14cc3e58a6f167a 0x1d1434886970c9a))) (q (q (w 0x1bec52e8a6b0e46 0x17cc59a86d914c2 0x1dbc06e821304ce 0x14416687870f0a) (w 0xb5c16289de8e8b 0x2b6452a8a1b15f2 0x1e143aa874f0f62 0x1cd438a89091236)) (q (w 0x240c49f89170a66 0x1b643b787230d92 0x293c59489c4922f 0x17cc16b8cad1482) (w 0x1c8c36489091236 0x291a48cc6d90ede 0x17cc31e8919195a 0x32ec4ef49198f0a)))) (q (q (q (w 0x295450d8af905ae 0x1a5434b891915b2 0x1b24484891b122e 0x99c2f986d90e46) (w 0x245e3c2876f0eaa 0x242248cccad14a1 0x246457e49439236 0xeca48bc5f3122e)) (q (w 0x1b1c3a487471796 0xb5c215891b1212 0x1b6456a815f0cc2 0x242615287850ede) (w 0x99c5788cbb13b5 0x24263e587551212 0x33f448487cb1425 0x1d1415283cb122e))) (q (q (w 0x3741098b35059a 0x19a434a42cd80a2 0x24260bb8bba8e8b 0x245e33186310d21) (w 0x70a481cc731205 0x2cc44249198166 0x82c0e081bf0162 0x1e5a0e0c21f0412)) (q (w 0x37410985f3059a 0x1f2c574405180a2 0x292c1e58a648427 0x2bb43cb8787195a) (w 0x1444c785f30426 0x19844ef405181ba 0x1bbc3cd42cd95b2 0x6e401881b4949f))))) (q (q (q (q (w 0x6d408d8b029653 0x293a581c2650372 0x2eee0288b358be6 0x113c22a835f1685) (w 0x2fd63ad83989797 0x185407f8c738f66 0x142648c5710aee 0x33a42ca40519a0a)) (q (w 0x32ee3e48998992f 0x4ea67dcb151255 0x113c3d982610c72 0xe6407787c91332) (w 0xefc1de874f197e 0x25fc1b9843517c2 0x340e1f2897d07b2 0x1ecc31c86410275))) (q (q (w 0xc1a685c00b0026 0x342c65d4d0d8862 0xdcc3a783991a1f 0xf944be83d912fe) (w 0x344e23484cc9a23 0x25fc1f28bdb12f9 0x340c4c9830707b2 0x34441df843112f2)) (q (w 0x25f41ec897f06e6 0x32141de4d1187ca 0x34446728c8586e6 0x25fc4c9898512f2) (w 0x340c1f2897d07b2 0xf64672897e9a23 0x25f44bc8d031326 0x1a2c2d14d1587ca)))) (q (q (q (w 0x3cc66a801c9a2f 0x265a2d3c5a30b4e 0x3bc1e24d159a2a 0xb1c00e8d198f16) (w 0xf143a78d0e9a37 0xe6401e8d1b00ba 0x340c6888d15183e 0xf644be897f06e6)) (q (w 0x26144c0899707ca 0x14406e82c912f2 0x343e5d385749a07 0xb0a688c267089d) (w 0xe640d8837300aa 0x22dc67c84c09a2b 0x1da459888cf1276 0x1bac03c85430c52))) (q (q (w 0x1ec457d896f15fe 0xc1c22a831b06be 0x1d6c3af8375072a 0xdfc5bb80ff15ea) (w 0x2b5c2d581271376 0xe5613381b90bb6 0x185431487b315fd 0x22341d9873d1662)) (q (w 0x238449f88f5119a 0x57c3308b0511b2 0x2d0c18389dd07fa 0x2bd420d8455062e) (w 0x29b41ca83970f02 0x26ec1bf8b7701fe 0x176c56b85ab024e 0x2d2467282670372))))))) (q (q (q (q (q (q (w 0x345459980550372 0xa6c13382c90ce6 0x238619e8af51552 0xcf41db805d0585) (w 0x34563ee8a6a99cb 0x2be268dc7d114d5 0x1c4e389870d0f62 0x307c22a8317060e)) (q (w 0x99c68ec7c915f3 0x2b542438ab89a3f 0x346c2188d1e9a43 0xcf467288e107b2) (w 0x3322470c2c91a22 0x5cc6424ce595a6 0x29846728c85877a 0x339656b8a9307b2))) (q (q (w 0x2a3c6424d1f8bb6 0x10c421a8d1c990b 0x2b241ec8a5f190a 0x179c1338d1f0ab2) (w 0x10c41338af8990b 0x326a68ec7c9086a 0x326e21a843115ea 0x69c1cc4d1f9a3a)) (q (w 0x23841b98d1f077a 0x2bd41ec8a689a3f 0x349614a839e9a47 0xd8c27580bf01b5) (w 0x1c643178689015a 0x4ac0d78b331a4f 0xff41cc87b10f66 0xcdc652830706ea)))) (q (q (q (w 0x99c68a8a6f08aa 0xcdc5c74d2994b6 0xe7c1ba8455171f 0x34a40938d2b8732) (w 0x34a613382c907b2 0x3fc0938cc71375 0x6bc1ca4d2d8ed2 0x2d0c6928439034e)) (q (w 0x1ecc69387b0872b 0xcdc6528b8f07fa 0x34b457f8455072e 0x2c1446c893f119a) (w 0xb144ee815f0cc2 0x179c56485ab04ce 0x4ac0938a6d0f02 0x6be5548b33035e))) (q (q (w 0x115419b83950881 0x99c16481af06ea 0x19cc6948b491a56 0x347c6888d2304ce) (w 0x2bfa0d7c8e1190a 0x6bc67242c58f96 0x16120d7c8e10bb6 0x34742274395825e)) (q (w 0x152406d48d984ce 0x13ac056805906c6 0xcdc18d81a51666 0x113c695863d0c5e) (w 0x2ed43d987b108aa 0x2c0c1b141a584ce 0x329418383fd034a 0x34ac22a812b066e))))) (q (q (q (q (w 0x296c53781a5889e 0x69457f48e184ce 0xb2447083d91552 0x348c0c681af04ce) (w 0xe5a0d2c44300a2 0x150c26048e18ebe 0x110c0288cb6990b 0x34763af839a99cb)) (q (w 0x1a5a68fc5610729 0x1ff40044d238a02 0x7c404f81c28ffb 0x2baa04fc21f03da) (w 0x106c2274d25854a 0x33941ec8d149a4f 0x30641df41a5834a 0x1546844c19886a))) (q (q (w 0x4ac5998bbf0372 0x2efa599caa904ce 0x99c59981b519ea 0x6340d78aa906e6) (w 0x6be0d2844300a2 0x6960d788d90349 0xd1c0d7c26708a9 0x13a20d2c1a511b3)) (q (w 0x57c4ed4b33890e 0x2c406a4ce594d6 0x34261a083be8163 0xdcc1e2833d0785) (w 0x34565d78a84867b 0xcf41834d29834a 0x34be3a787a71a5b 0x2a0a698c7c9150d)))) (q (q (q (w 0x6941f58d338fa2 0xb4c4834d299a52 0x2eec53c8a7d14ae 0x34005818a920f) (w 0x34de3ec8a6a9a6b 0x6944838d3987a2 0x1dbc3aa8cb10f36 0x34a43cb87870f06)) (q (w 0x34ee1aa8a82920f 0x2eec5818d3d92b2 0x241c69481a514e6 0x2c0e61b84bc920f) (w 0x1e5c3c38d39120d 0xd444b649079a52 0xcd41de4d2986a6 0x34fe6998a849a73))) (q (q (w 0x6960d289070be6 0x6941f585f3175d 0xd544ca41a5920e 0x33341df49079292) (w 0x9a44834d4180ba 0x35161a384551a87 0x26026a3c3470899 0x69468183ed1a8a)) (q (w 0x35245c08a849a93 0x1c8c2438ce69a97 0x17c66c4d4d8ef2 0x353400e8a7d00ba) (w 0x32fc1cc8a8301de 0x29e453b8a750ab2 0x16ac2ec85e50bde 0xb7c5398a851a96)))))) (q (q (q (q (q (w 0x35240d28d0305a6 0x2bf26a7c14506e6 0x259a6a8c97106aa 0x32824b3cae906aa) (w 0x2bd41b983971a82 0x11321dccd470772 0x340c1a383b901ee 0x3de6a78d49034a)) (q (w 0x332a1dcc7cb1505 0x3cc3b14ccb8876 0x29f4160869d003a 0x10fc0a783fd1a9a) (w 0x2a0c6658a731392 0x29e453b8a750ab2 0x16ac2ec85e50bde 0x2ef465f83971a96))) (q (q (w 0x260468182d305be 0xf0c1e28a81034a 0x2a143c3833d06e6 0x2aea16fc0f71a92) (w 0x326c6a3443f8b7a 0x2ae41aa895e9937 0x4ec0098cc29997 0x32fc1cc845504c2)) (q (w 0x2e043ca833d0bca 0xb7c64d87110f0e 0xd1c164837301ee 0x3de6a481a51a06) (w 0x29b216fcc551301 0x114a388c99707ae 0xd545354c9b9686 0xd1c22a826912ae)))) (q (q (q (w 0x3dc16f8d4507ae 0x3de0d282c91a06 0xefa16fc6ef131d 0x1f644ca4cc380ba) (w 0x69407b83e91a07 0x6962d78b0481ef 0x24226a0c5431291 0x1f2450d49098742)) (q (w 0x35262f98b809a8b 0x352e13a8279072d 0x35244f540f781ee 0x160a6a7ca1712f2) (w 0x1f445284d538c72 0x355e07b83e51aab 0x29546acc7dd14a1 0x357632686909ab7))) (q (q (w 0x726afc0550039 0x1d841bd85a500ae 0x2ca46af4d618f1a 0x1a743584d5f8372) (w 0x29c2a68c629ac7 0x13ac19f84990132 0x199c1838cef058e 0x10d46af80550cc6)) (q (w 0xf0c2d384370862 0x6e45948d610782 0x1e342ed8177036a 0x1db408a8cc680ab) (w 0x12045848cb4814f 0x16642d58abb08d2 0x23742ba8b310af2 0x20e449f892f119a))))) (q (q (q (q (w 0x13ac08a81c1106e 0x190431e862f1376 0x2bd457987b70c2a 0x1db450a8aa71552) (w 0xc6c4b782c50ab2 0x2bec183830906be 0x113c20d8431086a 0x2bd43bc866108aa)) (q (w 0x294c1ee8a8504ce 0x27740b4814501ee 0x2aa45df801f02de 0x1a74366433f9aae) (w 0x162431c8cbc8b4f 0x179c09681bb006a 0x2aa45df833f1592 0x294c1ee8a8504ce))) (q (q (w 0x114a19fcd5701ee 0x33b241bc4351a72 0x2740e048dd8ab2 0x87c419883903e2) (w 0x11a437884ca813b 0x1db446885791613 0x35c29e81c291a3 0x82410581e30166)) (q (w 0x87c4088839013a 0x70c3928332813b 0x7b40f882070142 0x1b642d340b3843e) (w 0x233c49d885d05c6 0x2cc1c18b090af2 0x24bc4198873013a 0xa6c34a852b11a2)))) (q (q (q (w 0xf0c36584950a8e 0x4c1bd850f0132 0x26ec275876d0ab2 0x18f43178ac90282) (w 0x1edc30a86390c82 0x2a9c5548af30592 0x2bec20d8347142a 0xc2421b89dd0cc2)) (q (w 0xc1c1af896f0636 0x2bd441b844f0862 0x6d407f8b2908aa 0x2a1413381b900ca) (w 0x355c07b8a5307ba 0x2766ab8cbd067e 0x121c2348d6315d5 0x24ec45b84bf0982))) (q (q (w 0x26ec08a8b31119e 0x1db43db86150c82 0x1bac03c8543058a 0x16ac2f38b471592) (w 0xd7c18d896f013a 0x10c45c78afb060e 0x2bd43398455089e 0x2a14133833f106e)) (q (w 0x355c07b8a5307ba 0x2ce58b84be813b 0x6ec06bc0350b09 0xb120e1c753025a) (w 0x2bec183831b0f62 0x2bd422a844f0862 0xcfc04e874f106e 0x294c1ee8a8504ce))))))))) (q (q (q (q (q (q (q (q (w 0x163a04ecd5701ee 0x10dc1de41e3890e 0x27402a8ad6840f 0x294c1ee8a8504ce) (w 0x3dc1648af51552 0x20f202acd491aae 0xf6451d409d9146 0xf2c53642e394a6)) (q (w 0x1152171c2e307ca 0x2e6c51e8333868e 0x28ec1e88bbb0ce6 0xcfe07b805505c6) (w 0xf745dd88d914ad 0xf2c02a80f705c6 0x1a8c3d74055867e 0x25f41f68a5285c7))) (q (q (w 0xf941f18996867f 0xd54528433f867e 0x28f406e826912aa 0x292a1c1c0f707d2) (w 0x28ec2298ccf0d3e 0x374169834707ae 0xcfc4be83e9147a 0x25f41c180f700aa)) (q (w 0xcfc66980f700aa 0x14206ec0f700aa 0xcfc1ee89811a86 0x15406e83e301ee) (w 0x2604028834708aa 0xf8c07b833f07ba 0x353a028c0dd00aa 0x279c1f283e30796)))) (q (q (q (w 0x2bf2028c0f700a2 0xe6a02ac7e10fd6 0x162459687610d52 0x4bc2f386391696) (w 0x1bb43748ab881bb 0x277c0af8a6e81ef 0xe0e3ab86b085a7 0x34ac3ad870d0f61)) (q (w 0x299229ec44f0732 0x1eca34fc9d702be 0x62a365cca51716 0x2c320c5c37306ee) (w 0x118c25547258076 0x129e23184a68957 0x11fa252c4630949 0x175c59c447f88c2))) (q (q (w 0xb0e13b82c29023 0x1cba163c277058d 0x1c3438f472f8e1e 0xa6613a82988e1b) (w 0x302238fc7870789 0xffc1be48338f0a 0x20e63c3879486fb 0x2e3a41ec5d51a3d)) (q (w 0x1c3c671487384ea 0x1c5e38287168e1f 0xaba156c26f0559 0x9c41b842af84de) (w 0x11be22c846e86e3 0x1caa248c45b0921 0x1c2434d472b8e0e 0xa0e13682828d37))))) (q (q (q (q (w 0x2c4a142c26d0509 0x1d9c5b648cf879a 0x23663b68c2491a3 0x2a82497c5ad18ad) (w 0x1df45804aa18f06 0x2c063bd8bc89553 0xb5a584c769198d 0x16b43fb42d78ef6)) (q (w 0x2c361e68c328fef 0x2f2a589c78b17e5 0xf3458f4b1784a6 0x2cb63be8ce6963f) (w 0x353259cc7771929 0x1c1c3944b4b8dba 0x2c1e19c8b068e53 0x2c82254c77f0951))) (q (q (w 0x1fec0044b2184da 0x1fce3f980088ff7 0x3b2004c7f90011 0x206407647f9902e) (w 0x206640d80ec902f 0xbfa076c81d01d9 0x219417f481b90c6 0xbfe43482fe903b)) (q (w 0xc52431c86f0629 0x21dc1b8431590e2 0xdc643c837090cb 0x136a1fbc89107ed) (w 0x230426d4869917e 0x21c646284da90df 0x136a43bc8c709b5 0x232c28e44db9192)))) (q (q (q (w 0x21e647e869a8a3b 0x1a6a448c9010d35 0x23fc34d48bf91f6 0x1a6e47c869a9183) (w 0x1d32462c9230e99 0x24943a648c7924e 0x1fe649f87f88e9b 0x205a1fbc93f07ed)) (q (w 0x24ec46248179276 0x204e48d8812918b 0x1472431c91b10c5 0x23d4415451d9236) (w 0x20ee47a883a9057 0x20d240cc8f51031 0x228c40a48359146 0x3b645180ec902b))) (q (q (w 0x227218ac8a30629 0x24dc428489d926e 0x206e49b881a90a3 0x1a6a434c93710d1) (w 0x24e4423469b926e 0x1fce49c87f2908f 0x21ba40ec9391039 0x24e445f486f9272)) (q (w 0x212649488489147 0x22ba42ac92910a9 0x24a443c48af9252 0x212e489884a90f3) (w 0x22453c913114d 0x244c17f40099226 0x21c6489887085ff 0x22c2454c8ef1151)))))) (q (q (q (q (q (w 0x23bc47548b191de 0x1fee47787fa917f 0x213a43bc8ef10ed 0x228442c484f9142) (w 0x226e450889a90b3 0x72271c4e30039 0x118400e446588ca 0x22864f8801c88c3)) (q (w 0x72464ca9f0039 0x118c00e445788ae 0x119e233801c88c7 0x7226fc4df0039) (w 0x289400e44e789ce 0x23ae545801c9197 0x72477ca8f0039 0x2ab400e48f594e6))) (q (q (w 0x23ee552801c91f3 0x7247eca930039 0x2a6c00e48ff94b6 0x244e4c2801c9203) (w 0x7248dca970039 0x257400e49239482 0x764d5801c924b 0x13aa00dc01b09d5)) (q (w 0x44275492793ea 0x5e00b84ea8023 0xdf2275ca0f124d 0x9ac450437d84f2) (w 0x232650688c89143 0x119a22bc9f308ad 0x9cc448446784f6 0x230613988c09123)))) (q (q (q (w 0x228a34dc2730d35 0x9cc43c48a384e6 0x232e4f188ca90f3 0x23ba475c9f911d5) (w 0x27bc47a48ef93fa 0x23e650d88f891eb 0x23f247dca1311f5 0x27ac47f48fd9402)) (q (w 0x2406504890091ff 0x246a489c9791225 0x279c491491b940a 0x24964a889249247) (w 0xef200ec99f0039 0x16b463749279626 0x24de0098b069253 0x24e61b583691109))) (q (q (w 0x24ee1c4838d0502 0x4400b801b1725 0x5a4230493f95ea 0x5a45c9495182e6) (w 0x1e2c369495d82e6 0xeb24cfc2b9130b 0xf3c59749ab911e 0x2e1c1c649f18856)) (q (w 0xa3c1bb839a93eb 0x290c2438a4a941f 0x157c24487f4944b 0x21da520c5930b22) (w 0x292a52dc65f0cb6 0x133a539ca510e46 0x5a40b9895108c6 0x1dcc2d88b049517))))) (q (q (q (q (w 0x2a4e2b28460951f 0x1fe61b581bf0ff1 0x2d410489190415 0x31fc59749198416) (w 0x107c1e48a9786ce 0xd6c1af8d0c883f 0xe5a54dc455089e 0x156c5ec4a9f807a)) (q (w 0x31042b94aa58aba 0x42c583c1a3155b 0x2ec41c64b138c42 0x2e2a5b6cb9116c2) (w 0x2e2e3db87b30636 0x2e3e3c285d30f2d 0x221615082a71109 0xd7e1af835b060d))) (q (q (w 0x16925d8c1470fe9 0x9b41704bbb8eb2 0x185c26d4bbf84de 0x2bd41af896e9793) (w 0x27ac1af4af5942e 0x208a534c95714d2 0x1c5a0b2c1650012 0xeb2488c8771222)) (q (w 0x2f660a38bcb86de 0xeb25f9c4370781 0x200c2ba874b0e7e 0x674413882516c2) (w 0x1e9c3d94c09829a 0x30ce15286c6984b 0x315e091813708ad 0x11c2631c4970999)))) (q (q (q (w 0x6c47a4c6f8c86 0xeba64ac011002e 0x1c8c3614cb58546 0x334e21b844a998f) (w 0x8225d8c1511761 0x6045c94ce3813a 0x6146784ce782f6 0x117422c857099db)) (q (w 0xd5c40d887499df 0xdb421283aa86af 0x30e613e8c3890eb 0xea2678c7490d8d) (w 0xb92194c329064e 0x1b1a686c26f04da 0x43c0d14d1f809a 0x12c68f4d2b80e2))) (q (q (w 0x1cfe39f87909a3f 0x68469cc82d1269 0x1ec1724d438f22 0x353e3ad87b29a9b) (w 0x1ec25f4d57873a 0x358602084609abf 0x15d26b2c02905c9 0xf12075c10101d6)) (q (w 0x217c1734d678f1a 0xba26b5c8291ad3 0x35826b6c1a31892 0x5142d04d6184ea) (w 0x2a065408c949adf 0x1f7e3f687df150d 0x32562c285030c95 0x23f26b8c01b08c5))))))) (q (q (q (q (q (q (w 0x2b4c00d8011002e 0x35ce21a844c95a7 0x33b63c68ced0b45 0x1b1a6bac1231785) (w 0x156c2b84d77854e 0x349636b8d249af3 0xb926bdc90305cd 0x1e9449f4d7d854a)) (q (w 0x68458d8c429aff 0x31241724d81829a 0x361614f82e69b07 0xea26c3c88f1219) (w 0x230a6c4c1a11636 0x160a327c6570c9e 0x68232bc5610ba6 0x25b26c5c2e71892))) (q (q (w 0x35c26c6caf1162e 0x30ca6b8c4930936 0x5c47d4d8f8efe 0x118a6c8caf10036) (w 0x2fe42754d938246 0x119e233846304f2 0x1b4c36683410585 0x134401a84ca97f3)) (q (w 0x34ee1a88d3a9b2b 0x16126cbc8030751 0x2a7c1cc4d998246 0x126c0c285a0953f) (w 0x36762b484649b37 0xb926cfc14d13a5 0x42c5844da1910e 0x36966778a8c9b47)))) (q (q (q (w 0x38c05d80a511e9 0x12dc5444da781c2 0x23726d4c45b08b2 0x2ffc3674dab8eca) (w 0x3d40ef4bff8d9a 0x36be2f087969b5b 0xbc0564db18f0a 0x1a5206fc0df01c2)) (q (w 0x36d63358db38a8e 0x28d26dbc5f31919 0x1640644db98fb2 0x7dc05640598a5a) (w 0x38418c80370a16 0x34d40a040c981b6 0xcdc652836281c3 0x4ac0dd41f788aa))) (q (q (w 0x1f4451a4319811a 0x36dc6ddca370a17 0x36f66dc8a209b6f 0x1a143d94dbf84ce) (w 0x50400980989b83 0x2ca40da81b91b87 0x371e21b844e9b8b 0x3226e4cd491b75)) (q (w 0x5c03f80bf0a92 0x4ac22788cb03ee 0x278c519853d0236 0x28d26e5c63d0c5e) (w 0xe8c5d686c90e46 0x2cc42438b85119a 0x1dbc36c8a2b145e 0x1e5c3cd8cb10f06))))) (q (q (q (q (w 0x1db408a8a370be6 0x26846e58a1d079e 0x36dc51386150c82 0x1e5a1d1cdc9143e) (w 0x1b2a6dbc5f3176e 0x28742278455066e 0xe8c6db8a37079e 0x372450f89e31466)) (q (w 0x2cf43518ca88747 0x28741e78a370f36 0x28a45aa863901ba 0x372450f86730746) (w 0x28e206ecdbf1b7a 0x37651a80dd0f96 0x28d21d1c7cb1469 0x1c6c3d84b3d8fae))) (q (q (w 0x32a638d87b696ab 0x1ec26dbc0890375 0x10ce609844f0866 0x1e626dfc08508c9) (w 0x149c2534dc98df6 0x5b40dc4dcb8b46 0x2a3a6e6c07f049a 0x2cf45164dcf82be)) (q (w 0x6ea06ec0dd1ba3 0x1aba6e9c1b500a6 0x1d443574d1d9a3a 0x375e6748aa89bab) (w 0x113a6ecc6e71469 0x2c540d241f783ee 0x1aa635485869bb7 0x28ba6eec6ef145d)))) (q (q (q (w 0x1a943d84ddf9a0a 0x1bbc34e86aa9bc3 0x34261a18d089bc7 0x16926f2c13718f9) (w 0x1df45824de78ac2 0x4dc09188ca9bd3 0x1e1c661871e9bd7 0x1741634cc386e6)) (q (w 0x3bc02e88ca9bdb 0x2ffa6f7c3c1077e 0x2ffe3c186ef0d3a 0x29040a481530ff9) (w 0x1b0a520c8c309b6 0x37ce2c88df196ba 0x2f3a6fac6fb0f29 0x2d743634df78df6))) (q (q (w 0x37e62b0858096bb 0x1e626fdc77911b9 0x112a6fec6fb0bba 0x2ef26ffc25306be) (w 0x38061b98a9f1bde 0x3212634c5e318d1 0x2eb464e4c8580ee 0xe8c51c4c9d962a)) (q (w 0x110412b84549c07 0xc061808303194a 0x268403b810b0335 0x86c134826112a6) (w 0x2cf451680dd12f6 0x874057820a8883 0x2b44d0809b01b6 0x1a243208d0b153e)))))) (q (q (q (q (q (w 0x1b2c1fe83f90c7a 0x11540fb833706be 0x20b404e84410a7a 0x270c33081a511c6) (w 0x28cc20d83011686 0x17bc51385ab13c6 0x28ac0aa83a10ef2 0x25ec59e8a2d1962)) (q (w 0x19846ed409b81ba 0x95c22089c3104a 0x36e3bc8b3d145a 0x36c227809b1c05) (w 0x16ac06e897b02aa 0x32c451585ef144e 0x115204dcb3d145a 0x270c439814f01b6))) (q (q (w 0x307c70084370862 0x289c04d8a1f0f0e 0x28cc65885ef1456 0x2cf451680dd12f6) (w 0xc7c696409b8b56 0x1ecc3db874f0f4e 0xcf466841f7983e 0xf6c50f8c1f1c02)) (q (w 0x3744bd809b146e 0x2372180ca3313c6 0x1e34515814f0cc2 0x7dc51c86290602) (w 0x268409d89c301de 0x28cc13082570d16 0x16ac59e8a2d13c6 0xdcc54f87710eca)))) (q (q (q (w 0xf6c50f8bbd01fe 0x25ec514809b146e 0x10c443941f781ba 0x7dc22784550603) (w 0xf6c50f8c1f1466 0x25ec514809b146e 0x28cc666409b81ba 0xb1a0fbcc1f13c6)) (q (w 0x4c07783bd066a 0x11343c582610276 0x2a7c0fb8e01089e 0x28b406e8373177a) (w 0x32b470141f7967a 0x7dc50f83db146e 0x26e06e897b0136 0xe646f58d0b1c05))) (q (q (w 0x37466b874f0eaa 0x7de04d8b3d145a 0x28da180c301183d 0xc0450f83db03ee) (w 0x25ec519844f08aa 0x22d425f433d81ba 0x150c3918c9d07f3 0x28d42de848700ee)) (q (w 0x28bc36c86fb144e 0x335c515879b0f06 0x53451b8cb10bca 0x25ec50f83db0ef6) (w 0x270c59e8a2d01ba 0x1b2e31c87b68883 0x278c5198cc90881 0x95c13489530136))))) (q (q (q (q (w 0xcf659e8a2d067a 0x28e47008639176d 0x28dc1ed87c9143e 0x3744bd833d03ee) (w 0x26e04d8b3d145a 0x11520fbc1e50411 0x37ec06d86151716 0x17645138a2b029e)) (q (w 0x278c51987970bde 0x335c51481110eda 0x28dc59e8a2d0f0e 0x10dc4e1843507ce) (w 0x26c50e83cd143e 0x1e5c2d580dd12f6 0x287c3c383a31472 0x28741f38a37079a))) (q (q (w 0x36e06e897b0136 0x36c3308cb11455 0xf9c51b8b3d145a 0xf3450f84371386) (w 0x3744bd809b143a 0xef414d8cfe81b7 0x2c545d68595028a 0x9a454d433d8efa)) (q (w 0x121c19e83f88747 0x254c03b85431bba 0x28d436c85590746 0x17643ca8a271456) (w 0x36c3cb85ab0bde 0x287c3c38cd71452 0x28741f383cd146e 0x25ec4f18a330136)))) (q (q (q (w 0x36f459e8a2d01ba 0x36e2ac8b4a8137 0x37633385470d19 0xcf62fe86010ae9) (w 0x110613782710755 0x21ca300c1550b29 0x28ce22a844f07f6 0x1d8a59ec8031255)) (q (w 0xfc2c14cc98d3a 0x308c5514ccd8b02 0x8a40d088291172 0x116c0e689cb029a) (w 0x176454a85ab14b2 0x260c2ee8a8900f6 0x8c45894c238bc2 0x2a3403d8c231352))) (q (q (w 0x174c5448a951306 0x16ac2ee85d90bc2 0x2ab40ce4b1388b2 0x308e1338690955b) (w 0x2c4e3c28b130f2d 0x2c4c1eb8daf1305 0x256a589c78514b2 0x20b40cd80771bfe)) (q (w 0x8c4310857311ae 0x75c10789a90216 0x51407a8187039a 0x260c22c8a9d13e6) (w 0x129c37b879483af 0x2a5454681d70b52 0x17642f085d31512 0x13945bf85ab0bba)))))))) (q (q (q (q (q (q (q (w 0x288c3c2860d0c1e 0x1f6c53841d79626 0x17643cb41d783ae 0x75e3c281d7152a) (w 0x83e30f876919dd 0x15b4589c5f90f2d 0x3582668c673031a 0x33fe1cf839906ee)) (q (w 0x34b64d481cd1395 0x1eca6d7c1090339 0x23126dec6070c22 0x117c1b3876b0f3e) (w 0x116c22e860111b6 0x8c46964ddb8f02 0x33fc2c34d2d8452 0x2aac6ed8a3f18ae))) (q (q (w 0x183c6688a8d1b7a 0x2a4454485bd0c0e 0x179462b858299a3 0x1a4c29984b89b7b) (w 0x116422d807b0973 0x116422d84b89bb7 0x377637e82ee8973 0x1cf4626829b051e)) (q (w 0x1940cb81930aee 0x86c6ed8a230972 0x236c5b0815508b2 0x16f430088df1172) (w 0x64e3c0845b08ba 0x26a40e8828d08ad 0x14f20cbc19d0216 0x15dc3b48aab04d2)))) (q (q (q (w 0x65c1e9819514e2 0x1ec03b8a2312b6 0x2a3422c845d13e6 0x65630786071b7a) (w 0x12f40cbc6d90f29 0x2aaa146c45908b6 0x15dc3b484b98f66 0x64c146819501fe)) (q (w 0x184422c8dbd151a 0x554303860d0c1e 0x236c5b088e3105a 0x16f430088df1172) (w 0x2a543c0845b08ba 0x2a342f285828327 0x15da0cac0ff0222 0x1a442f28a8d0eda))) (q (q (w 0xf340ca819d0436 0x334454a8193147e 0x238c46d882d16c2 0x116c54485bd0c02) (w 0x1834307845908ba 0x2a440aa87810c0e 0x17bc10d86908327 0x181c2f78690832b)) (q (w 0x131c3c9428d8c1a 0x1f9455544c78b02 0x312c08589a9176a 0x116c55184c7151a) (w 0x6542f7860f0c22 0x1a341e9860d0c0e 0x334630686070bde 0x312c1eb8b591445))))) (q (q (q (q (w 0x131c4d48a8d0216 0x334453882610d1a 0x116c2f78195051a 0x656303860d0c1e) (w 0x15ca146c5e91999 0x115a263c10b0c42 0xa342c18cd181e2 0xa36303860f0bd2)) (q (w 0x2a346dec20f0971 0x180446d8b61051a 0x64c0ca8a950b72 0x181c308845d08b6) (w 0x37220c9ca910f02 0x14fc55141958bea 0x1b646edc4b70a7f 0x37ae45c845908b6))) (q (q (w 0x2a242da88df0f2a 0x2a242da8be3032a 0x260c22e845b032a 0x29640eb8a910326) (w 0x160c6668cd0832b 0x3346303860f0bda 0x260c2f981951529 0x1e5c52c81d70326)) (q (w 0x65612886908327 0x117422d85b30c01 0x17cc0ca4dff8f02 0x2a546ff8983032b) (w 0x2c8a700c45b125e 0x260c1e9822f0216 0x20b43ed8a95032a 0x7344d48e0111c6)))) (q (q (q (w 0x1a42700c6070c1a 0x89c54a89830be6 0x274104821b0456 0x57c330859911c6) (w 0x117422d8e011396 0x1e04303860d037a 0x283c6b04e018842 0x288c62b85870736)) (q (w 0xd9c1528c57947e 0x223c6b0c3ad0752 0x5541e9860111c6 0x334454489830b7a) (w 0x10847008a8d051a 0x181c307845d08b6 0xf3462b4e018f02 0x256a62bc75507ae))) (q (q (w 0x34b43298b27162e 0x115c66685e5152a 0x358421589cb03aa 0x1804471888f18ae) (w 0x2a244c185bd02aa 0x27cc22d828d19a2 0x181c307845d153a 0x2a647008a710f02)) (q (w 0x12e20eac7550f06 0xa3622e810b1612 0x303451f81310731 0x7444e584570856) (w 0x2d8414689a9039a 0x37fc47188db111e 0x74630386110b66 0xa363b4862919dd)))))) (q (q (q (q (q (w 0x36f2307c5f31845 0x16b45f188db16c2 0x7444c1860f152a 0x380453881d5151a) (w 0x64c3aa87831532 0x117422d81d71522 0x181c306861114b2 0x7465ca838c8327)) (q (w 0x64c55387dd1545 0x64e30386110972 0x238a0eac28f073d 0x9440ec41d799c6) (w 0x75c2cc44b984b6 0x115a0ebc45d08b6 0xe7a307c01b0022 0x204454446119466))) (q (q (w 0x99c0da4a339522 0x2e5608a838c964f 0x26a262bc31f0531 0x1e241fa4cd18392) (w 0x117c22d8c3287eb 0x18e435486ca9867 0x33be20d83ac99c7 0x238a696c7d11545)) (q (w 0x33444e549ab9356 0x35863ac87b299a3 0x115c2f28639199a 0x57c32a81d69b7b) (w 0x38063ed8a9483af 0x36a23dac7190f69 0x22e437d8a890a7e 0x116422e857111a6)))) (q (q (q (w 0x248229fc6d90eda 0x117c22e879d0ef6 0x6ca701c7b31b53 0x381609281ff005e) (w 0xf4c117810b1559 0x17cc548898302aa 0x381e22c85ab0bb2 0x29c4704c7d91545)) (q (w 0x4c40f986109c17 0xdf63ad837d0f66 0x1e5c3ca85ab0a7d 0xfec0ef84330e9e) (w 0x7cc54a8a8d089e 0x27cc30a86410c8a 0xcdc5c5453f953a 0x77c1248c13089e))) (q (q (w 0x27cc29f87b30f4e 0x23342bb41df953a 0x11743b681111b52 0x28fa29fc36708b2) (w 0x2a741be8a9f03be 0x2a9c70584570326 0x152434a41df9a5a 0x15b4670864886fb)) (q (w 0x1bf43cd44578a12 0x36a63eb8aa28c23 0x1804706cb250339 0x36a454a4e0f82aa) (w 0x115c5468dbd1b53 0x10041fd87b30f62 0x382c0ef81dd03b2 0x77e6968aa70326))))) (q (q (q (q (w 0x161406c84c90131 0x113c3cd81b70c22 0x2c3a06cc5ed089a 0xf3408485b91c1a) (w 0xe645c78a3f1522 0x88e0a6822308b6 0x2a243c284930b49 0x16ac2dc85c91522)) (q (w 0x168c29385a48803 0x364111898288af 0x28ca06cc639152a 0x116c5568c4b0b8a) (w 0xe6451f422388b2 0x87411183cd1467 0x260a111c10b029a 0x2a3432482231a22))) (q (q (w 0x73c4e589a901b2 0x3c400683fb03a6 0x185407c80f501f6 0x36654e85090036) (w 0x2ea20e7c5f3164d 0x27cc2278455066e 0x93c0ed41d3953a 0x383a111c1d304b2)) (q (w 0x10045c78a910f02 0x42412b8a950c92 0x7cc1e689a903b6 0xe640e98a3f0436) (w 0x260c284845d08b6 0x1e042ca41d38446 0x168a0f9c45d08b6 0x74a111c7850ba6)))) (q (q (q (w 0x1ec4284801b01b2 0x3ec0788a9d0f66 0x380206cc0f901ea 0x17646d441d38cce) (w 0x29c43c281d30b46 0x2a7400d80f501f6 0x1ed428487b083a7 0x2f120e9c1d30803)) (q (w 0xf245194509849a 0x8ac11b8cd08f6b 0x256c335837c8457 0x86c11082331396) (w 0xe3443f81ec8443 0xd9c206876d022a 0x2a341108399147e 0x2a5432086391352))) (q (q (w 0x1ed40de86150fb6 0x7b63d980f101f2 0x28ca0ebc78103ad 0x88644783ad06ce) (w 0xe645468bfb147d 0x8840aa89830bda 0x117447188db16c2 0x26a454a85ab0f02)) (q (w 0x17b432487b28443 0x72411086011306 0x2a5411581d71396 0x1e040de845d08b6) (w 0x7b42d584210f6a 0x3c407c84010036 0x381c4d441bd953a 0x1ecc54686150c82))))))) (q (q (q (q (q (w 0x6c0f681bd0bca 0x29c40e98a910802 0xe3206cca9d01b2 0x1eda0dec92110f6) (w 0x75e31e81d38e32 0x237c2f48deb1511 0x16ac4948be3151a 0xe643cb8795147e)) (q (w 0x2a320f6c45d08b6 0x8862d585e50a7e 0x354c54685b30a7d 0x2a540e789830442) (w 0xe6451f874f03da 0x8863a7879683db 0x1784546853f1305 0x2a4411085ab0ba6))) (q (q (w 0x3d407d89a903da 0x38245388399147e 0xeb207dc0f101f2 0x7b61b3814d079a) (w 0x2a34110c6450cad 0x7b444488c50eda 0x117c22e8db11306 0x17b43cb422b86ce)) (q (w 0x1db44c18a8d0467 0x236c44788c5181a 0x57c330859911c6 0x272c215822b1522) (w 0x28fc1b380fb0392 0x1d3c3ce877b0732 0x117c22e845b01b2 0x6c206cc0f901e2)))) (q (q (q (w 0x15e207cc24d011e 0x3640ef40fb8c2a 0x34b4553819314b2 0x64e64a858281b3) (w 0x30ca0efccd91531 0x6d2115c77f0dca 0x1f3c538423784b2 0x100636e8aa2849b)) (q (w 0x2a8a29fc5f30f35 0x364324caab0f96 0x1ed66138a2281b3 0x16f43918df103e5) (w 0x1e0c5488a9902aa 0x117c22d87971962 0x10ac0f641f38ef6 0x21fe3778a9883db))) (q (q (w 0x2a424f9c8bb0979 0x17c2d14a339962 0x1f645384aad8b3e 0x60424f85a0961f) (w 0x260c6138a888303 0x2dfc2d585e10bba 0x288c619890b1176 0x1bf436c845908b6)) (q (w 0x2ea652c86ef1532 0x2ab25e2c7850f29 0x32563c285610ba6 0x2f12668c7850f31) (w 0x14ac3974ba99752 0x344636986cd057e 0x2ea652c877b1751 0x1a425adc78316b5))))) (q (q (q (q (w 0x4442bb4da98496 0x36f622c845d0eda 0x116c663c6dd198d 0x17bc544878108be) (w 0x260c6ff88df1286 0x2a8c2f28a8d0be6 0x37c66568deb952a 0x1b2a700c79d1189)) (q (w 0x183400b8e078e32 0x260c4e581950cd6 0x223c1d7815502be 0xa946198051121a) (w 0x1e0454e86fd1446 0x18e46f88a3f06ce 0x2a6455186dd152a 0x38245db87929c13))) (q (q (w 0x2a5431c8a991bd6 0x15dc70188cc9c13 0xd9c22c845d01fe 0x380e51f8a8d0eda) (w 0x19344c181951395 0x116c6018dff166e 0x96c0dd41958b5e 0x45451189a90106)) (q (w 0x36f42bb822b1306 0x236c46f8b611286 0x116422e8e03032a 0x1db42d78a951bd6) (w 0x6566f88a3f151a 0x5144c184b90431 0x19ac58a8b851bfe 0x233406283fb022a)))) (q (q (q (w 0x7640ee89a9002e 0x181c320863d1b4a 0x16bc3b681950c2a 0x37c451f8e09151a) (w 0x2a5454c8013153a 0x65603b81a0818b 0x31654880c50c91 0x2eca1fdc88f1601)) (q (w 0x323454444b98c1a 0x341454c8deb018a 0x296406c8ba91522 0x1ecc0fa8398818b) (w 0x1c043ca874f0eaa 0x30cc36f8aa281b3 0x28fc4d480d91446 0x83c6de84c71556))) (q (w 0x236c46f8b611286 0x17a44c18a8d0c02 0x116c64685ab0bea 0x2a443c0845908ba) (w 0x341454c8a591752 0xd9818a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(40,15099961385),(42,16912425025),(44,1004398385019674767),(77,11274756136),(78,3547423),(79,25942836127355921462632720756362311845709443399697),(83,102763306749625409194074141),(88,673463561658670725436381659143),(89,103669226351082535891025928),(98,1121496373176041539),(100,66800826099900788803485832),(107,7969952822021810364549),(108,1121506820348928067),(109,279805581965369835703056515094),(110,8302025743849005637833),(111,515044718053547161499015979150),(112,4340960596770880803947945057755282),(117,841834288957424684238159142931),(118,130869245464505973024653331),(123,109959283810345),(124,6235715653377287422097),(125,102766848650588350994481172),(134,693273020434118520414937350149),(178,1744450650320982405170890815881220),(191,136905708282057),(192,8191327264457945768071),(197,7896021713497137275014),(201,623989487689483388551901184148),(202,693273021061321329719944331281),(203,16712122473),(210,103367511432038389325045782),(215,123708011577497),(222,20273120547284908781218140492195577876),(224,3189150858733221330172583010611119795462086660),(225,9113664467040757555333),(227,1270082716897075218),(231,9187491964736656031892),(232,103065206037019005284663316),(233,16980345037),(234,12148088980),(235,16980385997),(239,1121505170007310403),(241,846786653983331405525146026057),(246,11437512780696078508057),(249,5050877129613108048451701886607385),(251,5801001907481576369783034735730710),(259,869295344537821334),(265,15436062822),(272,9335174015816043831444),(273,9187478466036428849302),(277,13208332667674329276457),(281,136905708183705),(283,7969862720892540469396),(294,12885925955),(321,1315075283132653572),(322,1315079681447600132),(326,12544348968460132835357),(332,810742502202318980),(342,10846928735012546469894),(343,10847144912193109417990),(344,855784546259771542),(347,9076622340864785694855),(349,103669226351078687398985736),(353,819750800968704134),(354,138555109081201),(355,1035923583082487942),(358,1135024764445753439),(361,9297978755151536250903),(363,15643230826159879274527),(365,10201571352),(367,1121524410521272344),(369,1139548160316375237),(383,14794766160564486242338),(384,8633945526239795519665),(394,130870204740245898366582796),(396,7969898762884168753285),(404,11437233557518913232918),(409,12953321521),(414,102762974739760578751537172),(415,1116991673835397161),(427,2271892338242268744948661323317264),(431,8633945523490613641361),(440,14905230450026009223186),(446,8302034751047723122833),(449,138004548583588),(450,9335065929974206242976),(452,11363464596172608667668),(457,3023207),(458,7969952822025031950489),(465,8634089642527382847633),(468,11437260579666835849238),(472,6715326459403781218327),(476,12885925952),(477,1108016365787996326),(478,104465886920854),(482,1107989974220185750),(506,8523368657784919367830),(507,124826092160020613624643610),(508,124523196739434889154707464),(509,15975173132598267756582),(512,57731273269315),(527,287228385649131817761157406740),(537,626473226376073843717709226141),(543,9150485846462082768921),(544,11437512784544570728483),(555,9076770979996205965462),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,5132058759699407531524040141357188),(567,1459208065542299652),(568,8117540287063797637321),(575,954875284611965060),(584,12027736546106405347334),(594,963883583378350214),(595,1035941177416278150),(596,2231322579063310946018978504687638),(597,1035945575865442438),(604,1013430327178428571),(610,7969745628951496278151),(621,15053020595190753755202),(623,923326993851793540),(625,932334193106534532),(627,986377388634980484),(628,17282053251296826546188019068156821526),(629,119860593524899),(644,65289410566464070132859025),(645,11275280424),(654,128452427041132916653998094),(670,9334921795541790883988),(671,136904768757913),(693,1013431976714698785),(697,12544200349672429617172),(701,16980590685),(712,12617996333166656798742),(715,1906764406486890619787100750528520),(720,999917878962077846),(723,1108016365787996358),(768,846786653429897554816791928857),(769,103064505213886385210654752),(775,8634058124478225891395),(776,16711876777),(807,14610298741271156064322),(811,1121517267924459668),(835,74357239909522245437104278),(845,213861857517634),(847,8486322015906839584791),(852,8744747599968431546516),(869,139104060448981),(902,138554371571884),(903,16040648878),(904,9150404799263056273449),(905,1925244),(907,1639378441399271468),(911,1121500773102297238),(914,108313439240333),(916,274853821881965740856030101538),(917,13503521126143398363182),(919,16040706222),(927,113643491678315717419753528),(928,12080390196),(929,1121524412534292534),(930,8302007728900270194847),(934,129359564235807841105625138),(986,6653046329286266052565656219967513),(1007,138551350992993),(1015,188188649182078803550041849860),(1016,14351864145614343290884),(1017,14499438098204019703812),(1018,14647012050793696116740),(1019,35062427851553545898213396),(1020,1022563257384520706310814203923),(1021,14942159955973048942596),(1022,15089733908562725355524),(1023,3514711),(1024,2089320948503085798942478038278166),(1025,3383607),(1026,3547445),(1027,124825944559043676800860182),(1032,1013428127551529110),(1033,3481873),(1034,3547409),(1035,126033542186047456325828627),(1036,129660319644891343849947155),(1037,14352044302795457003554),(1038,14499618255385133416482),(1040,118476722705714804257079302),(1045,3514649),(1046,3547417),(1048,3416349),(1049,136904768676053),(1050,3547421),(1051,869295345141809302),(1052,16712007863),(1053,3514655),(1054,968391031027835033),(1059,3219749),(1060,3252517),(1061,3285285),(1063,3350821),(1064,3186983),(1066,3252519),(1068,3350823),(1071,3481897),(1072,3547433),(1073,128452353101016640017170444),(1074,14757656497436332810258),(1075,14610298719827390726178),(1076,14352044320389790793794),(1077,14905446625006743552034),(1078,15089914065743839068194),(1079,14499618272979467206722),(1080,14794766178158820032578),(1081,1053947328648847525),(1082,11437512782895303286822),(1083,14942340130748496445506),(1084,218259904028738),(1086,2531609),(1087,136904834859075),(1090,17614360195764927671581866039235985412),(1091,2548009),(1095,3547447),(1096,224307217981506),(1101,3350845),(1102,3187007),(1104,80273342496803),(1105,216060880773186),(1107,3285317),(1108,3318085),(1111,3252551),(1112,3318087),(1116,3481929),(1117,3514697),(1119,3318109),(1120,222108194725954),(1121,14610298737421724516418),(1122,126035018231867610875183154),(1123,130568490055422470280331314),(1124,80273342496875),(1125,756685010740740136),(1127,11363577188362450542617),(1128,11363739315200122454036),(1130,3514709),(1132,11363577185613537116185),(1134,2393611563733162676467502080507924),(1136,15235195044),(1141,900800198816596040),(1143,954843394345042004),(1145,3514721),(1146,864771401797632064),(1148,1134987379439861884),(1149,80273342496880),(1150,963850593599782998),(1151,819735405523927094),(1152,1035908187637710950),(1153,2941225),(1155,684626311486185496),(1156,118209782243481),(1160,307042076882473917298936135724),(1161,684627416702812184),(1163,8302021240249377882269),(1164,26125523834744210752942738446213621525698821931025),(1165,1008886589873487968),(1168,124826092412252981700476978),(1169,810728206269186100),(1170,657604719426961424),(1171,8634116662475879710870),(1172,3579060210201176481821),(1175,1540284404713824326),(1179,4564081965550534640428572447301767),(1180,2150098842092411620113824656441348),(1181,28135200106132086874089517689335148249828580032518),(1182,3383679),(1183,1117012568181407864),(1185,3481959),(1192,7268841412844082880644),(1198,9150409303414520447096),(1203,1035907085977919529),(1218,8560329705973257527462),(1231,8560329705973257527465),(1237,103669742742809814099181590),(1254,711649014467035166),(1272,11437526309087281061919),(1273,129661131472793214655168520),(1274,113945538413550667857018900),(1287,99517144924307),(1298,8486403092793753395252),(1305,136904297857091),(1312,255925562459833196645845100537817212301548029609189380),(1319,16711999704),(1325,122407650373614628820762655),(1332,7121280982050014674960),(1337,126455917699124),(1344,981897982156210240),(1349,4706053878899433496267874852995204),(1351,12618117933655130808342),(1353,7859263343234412232836),(1355,2352974934330993490893130210467860),(1357,8633945521840339550353),(1359,12148162693),(1360,136904701649097),(1362,2150145892881844370974053398265860),(1364,103366958043230825345597513),(1366,9076798002144061571207),(1385,981902380337037398),(1402,9150454357554480742416),(1404,477901076967092444546320302204),(1408,11437274090465718059046),(1409,19275915527383199544317861489042161672),(1410,103367511432038939215175702),(1411,1866199586675050582155596822380552),(1412,102763306749625409193877524),(1413,29319661174406345270697992),(1414,26599504225741491178561561),(1415,12885827651),(1416,762606126184779812882075762713),(1417,75264709078018909728735384),(1418,3383639),(1419,1053948426549715089),(1420,2089320948503085798949074168365064),(1421,2547993),(1422,19607897943394122334570776875350802452),(1423,2393542236369772647757286555721750),(1424,3456759796463128548495021526289922327622762500),(1425,693272719272588296476533399572),(1426,2810137),(1427,8302007716801951219860),(1428,972865490711134341),(1429,12617996333166656643094),(1430,2231322579062941979623303044972566),(1431,93694961032856553415680031),(1432,102762974726247580644745236),(1433,17282053251296826546201529867038933014),(1434,136904701649049),(1435,103366367693365725098336287),(1436,945894392933638166542572634174),(1437,762606125262424593148619759641),(1438,3088695),(1439,9297884160865784561694),(1440,8302007698110253547656),(1441,8633945526239057166495),(1442,7969862721992052097160),(1443,977365239832772680),(1444,977347096280104984),(1445,279805581965369834053789073430),(1446,2810197),(1447,9150310206077084893214),(1448,869283249036984350),(1449,65287639638491247896166430),(1450,16980590765),(1451,36573474423088291454156820),(1452,136903694819497),(1453,136904701575369),(1454,103669742931986839857840166),(1455,2548021),(1456,3416405),(1457,8006751703237483102272),(1458,1049444274347180072),(1459,1049449224297447448),(1460,1049422284114690072),(1461,1062973770363863209),(1462,8458052033411365059301916618956820),(1463,8006598580850152505374),(1464,7121168378863580069916),(1465,16577372308),(1466,70729281728435107755532450),(1467,9150274193224595308596),(1468,12148162729),(1469,689132664120836148),(1470,2150158270771006118241827568320546),(1471,16711876823),(1472,16711876791),(1473,12147990675),(1474,287233222348656069942127542292),(1475,3088693),(1476,990910679707459732),(1477,9335106464567996563618),(1478,9335025395928627650708),(1479,16711868629),(1480,3416373),(1481,1116972980930379896),(1482,762606126184779812882075762717),(1483,19275591001400993670928681107156402196),(1484,1785062519713513864012229450694676),(1485,6641553030194527731764),(1486,7895931627206777421888),(1487,725165861937872960),(1488,17281748995341499459303909360840900616),(1489,725165861937872926),(1490,127554691555464),(1491,3088725),(1492,136903627554883),(1493,8302007728899599098006),(1494,3383655),(1495,16643981377),(1496,119988322814686348131360772),(1498,139104999973021),(1499,16980566236),(1500,968358042658701342),(1501,9261373529272213880982),(1502,12282405012),(1503,10920940896786848227363),(1504,106114684526745),(1505,972894631594893460),(1506,16712007895),(1507,1044959372391325892),(1508,1010191112170177323790292844610),(1509,93696104730989123407626259),(1510,1044959372659728548),(1511,1121531562716471497),(1512,93091568128783305247465492),(1513,2474746158743703565119202219507734),(1514,10201341976),(1515,5608458756888971116553),(1516,93696104730989123407650835),(1517,12282405037),(1518,9298212983020935807172),(1519,100617461989524),(1520,12953444519),(1521,12618009843965539008582),(1522,2793801),(1523,93696104730989123407880230),(1524,1396151622304178214),(1525,8191210140077483212833),(1526,1785067471473744778998824801976342),(1527,84931392655893696445202454),(1528,262470492037476336092465086468),(1529,9076667379610442522774),(1530,16845807764),(1531,127558517030949),(1532,609136625549358428175966994566),(1533,102762273731957281459183645),(1534,16712007911),(1535,16712057063),(1536,117656133574742),(1537,103366625961301253502320695),(1538,105561505669184),(1539,102762974726248130534875156),(1540,157906306158329487247986210662206088093716),(1541,11474298200596664598550),(1542,93694961032856003525468185),(1543,103669742715787666243502102),(1544,232759326963731764562383650841),(1545,106114684543133),(1546,810733700538114069),(1547,56498437090246746967971529794016018452),(1548,9076667379610442653856),(1549,106114617499808),(1550,693273020434064477219409018897),(1551,12282405028),(1552,70730683680981960566825122),(1553,8302034753247350628505),(1554,16980345019),(1555,812120101089475198925517692953),(1556,3481969),(1557,7379400237759766667285),(1558,900799093062967305),(1559,864791196093325337),(1560,93090424309049696622772249),(1562,2695449),(1563,99438428704291852191825940),(1564,99515734843429),(1565,756683907134595081),(1566,1139538264241578148),(1567,93694038668630719277031449),(1568,2793753),(1569,11437233557518174904345),(1570,16912449633),(1571,2810165),(1572,2433305),(1573,215427259092119380839597547540),(1574,1785067471473744751977227037753366),(1575,12618253041644019048518),(1576,19275672138467955724196192034754838548),(1577,11363577186163292921881),(1578,864791195288018969),(1579,1067452079008948356),(1580,14362091606),(1581,12885696576),(1582,1572961),(1583,93696104703966975753502742),(1584,1044959372659425413),(1585,65289669037080275546341511),(1586,99437395542479395497361416),(1587,990910679572709509),(1588,1013430876733325513),(1589,963862685744357416),(1590,63475173286816934754680979),(1591,9335025395928628043977),(1592,16712122599),(1593,139102986346644),(1594,1121531562716373145),(1595,130870573684138420438614038),(1596,1108009767241474203),(1597,7969898756287098986644),(1598,99517748904069),(1599,93998262389909286474366996),(1600,1121531562716569753),(1601,217903744076384856869003640863),(1602,812122821762932697843544301585),(1603,136905708282009),(1604,18777130473263230519975806581998821396),(1605,732894658104826098746225115161),(1606,16711876809),(1607,16711950537),(1608,841875697950393032850553847876),(1609,14093843957549911228478),(1610,1121518367436087431),(1611,59489889687644719326815724927050891286),(1612,108203214782563847118676038),(1613,70729281683396361897377951),(1614,8376927353406708660923870835425302),(1615,12214837302),(1616,9150409318807683252344),(1617,6715317451105014849557),(1618,139100369068205),(1619,841837009925958029095454613524),(1620,16980345005),(1621,1139548160316055730),(1622,139104932790453),(1623,7822122132367738052740),(1624,16711950551),(1625,76473192036146036128088223),(1626,767558489734897463723628347399),(1627,16644022392),(1628,70729281750955304311603359),(1629,138548666638360),(1630,16913465464),(1631,12282404997),(1632,123708011692189),(1633,1121500773102297223),(1634,99517748977817),(1635,108203214796074095909347398),(1636,1126035162276708530),(1637,900799095143538729),(1638,990910679573217413),(1639,16711999671),(1640,136904768684247),(1641,869295345208918175),(1642,1107994922022486151),(1643,136905708282069),(1644,136904701427878),(1645,103064763441275221303656456),(1646,74357239914028594649227462),(1647,74959341208183481526050880),(1648,123708011692191),(1649,9335065928325274050708),(1650,819742001116930071),(1651,9150553421901131186296),(1652,108203214755541698256355366),(1653,9076811514592278274246),(1654,614085362838499057492575682680),(1655,93698798207825464135139350),(1656,108203214755541697383784486),(1657,2810153),(1658,7969808689242353901701),(1659,103367511405016791560478742),(1660,129757540024389),(1661,3088727),(1662,12080619572),(1663,108314043252870),(1664,1121531560031207488),(1665,10201079832),(1666,2040039),(1667,1116958685332824105),(1668,1108016912255041711),(1669,9335178524909135634567),(1670,10920940896786378416136),(1671,113945538557683450266664980),(1672,74357498236005669179801735),(1673,7969930299079226622021),(1674,16644571256),(1675,609134509597110200597730304150),(1676,8523251546600475107475),(1677,12214804534),(1678,1044942877837525140),(1679,108203214755541699262603271),(1680,963880278937100359),(1681,8744770121815262077088),(1682,41211057931422660685249863994376003623),(1683,12953321535),(1684,79169199677481),(1685,693273021504043192437245681669),(1686,991299),(1687,626473528607483721824894992534),(1688,138551350992960),(1689,12885893184),(1690,963870386419851397),(1691,12214345782),(1692,3088665),(1693,105556404936721),(1694,864770297587703849),(1695,16644571200),(1696,5608458778881888428056),(1697,20106967047813607907177487843408920584),(1698,16912769145),(1699,12953567281),(1700,136904298651801),(1701,1482915),(1702,732891938021731961982089986073),(1703,16980345011),(1704,1134986279256465449),(1705,9335065929974743187604),(1706,12080586804),(1707,1139531664151838868),(1708,98964436099124),(1709,138550545686580),(1710,1013430876934242399),(1711,812120101089506725772310945817),(1712,16980345043),(1713,129757875830948),(1714,732891937394475107831146151941),(1715,968378385771700374),(1716,128452205509049651562856456),(1717,84930876002923001273434120),(1718,17281748935912820717339926705188536328),(1719,999917878962077719),(1720,579421832775745762476176982148),(1721,106115154444463),(1722,7969952822025367494803),(1723,886400735277397600362400391175),(1724,102762974726249779869425732),(1725,108504929485408270180204552),(1726,732891939128536614101445804040),(1727,9335183041156771053688),(1728,217894373905014535678849130504),(1729,84930876002919152781393928),(1730,732891937394506637977682247687),(1731,2941239),(1732,1785005566613209172068741805162504),(1733,17281748935912820717348933904443293704),(1734,869283799195582480),(1735,108202698242201285109932073),(1736,981897982155718768),(1737,64382642513860942950875268),(1738,8560262142083443769477),(1739,15237289858851003482134),(1740,7969952822025031950483),(1741,8191327264457543311495),(1742,968389929234120836),(1743,7895918079571503816727),(1744,93997819650028871591690248),(1745,102763306749625409193877529),(1747,34563822548854970544230584226231156800),(1748,8302034753247350349981),(1749,2454463744304274829260443430862868),(1750,981886983952621719),(1751,693273020434118520415205924886),(1752,16711868569),(1753,8302034751047723458720),(1754,8302007724501753921695),(1755,7969714099905478402181),(1756,11274821672),(1757,16644374568),(1758,12544182333623444611097),(1759,63778253305456582278062212),(1760,1139548159779528865),(1761,4300366066397728973297321344311428),(1762,35893456252259126297394106196317880464),(1763,106115154313375),(1764,136905708208329),(1765,4990042280206309504225034221305990),(1766,972864940955279495),(1767,103367622112502831582208031),(1768,15033761832),(1769,972865490711117959),(1770,135805256892580),(1771,487341176321185540725606491530273262977062),(1772,756671264898752552),(1773,812120101421584147896102060099),(1774,1121489227089215624),(1775,136900472782888),(1776,139105000038565),(1777,136905037242564),(1778,117110136520837),(1779,9076770979996407218326),(1780,103366958029716727928627222),(1782,1035923583082487959),(1783,609123930057148854216512536616),(1785,19608344260406572436277187413438677014),(1786,16712122569),(1787,136905708183753),(1788,990910679707459780),(1789,287230502265566441726428758036),(1790,136905708200137),(1791,12617964806318655463449),(1792,126039777491838627939500082),(1794,66498889792906709446082693),(1795,139103322153165),(1797,1572931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613713,get4 s2613713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d422e845b17c5 0x116422d8dda83eb 0x7d446f88b90802 0x3640faca890b6a) (w 0x341454c8ba91522 0x174463740c5818a 0x1bb43c840d98ac2 0x10066968aa6841f)) (q (w 0x1d6455640c5818a 0x348c3db44c78e9e 0x18361b388c48c0f 0x1332324c3670719) (w 0x5c3074ba988e6 0x18bc309460f953a 0x1d942d88790953b 0x30ce2b28bc29767))) (q (q (w 0x14f2637c69d0d5d 0x7442bb4d2384ce 0x198c333860e9b4b 0x19ac332860e9bb7) (w 0x37c655684629bd7 0x1604701c7590f5d 0x12aa704c4fd0a02 0x134c2658785010a)) (q (w 0x383655086fb1902 0x2aac34a82670499 0xa32126c68d0c7a 0x1dbc2d7858f169a) (w 0x32c43cb8a891522 0x2a3455589a91c1a 0x18dc31e863f0a06 0x193426e845d08b6)))) (q (q (q (w 0x9443384b4d849a 0x138426e86971962 0x1e4a126c24d169a 0x32c43384b4d8dfa) (w 0x28ca338ce0b04ae 0x15e44668b151bfe 0x2aac4d487690216 0x18dc31e863f151a)) (q (w 0x19c434b8a338c2a 0x138426e845908ba 0x1a32338c24d1306 0x9344c186711466) (w 0x2a9c52c845908ba 0x10841d6424d9a5a 0x34b43cd8aa68ce3 0x95c6f586949467))) (q (q (w 0xa9453882d71396 0x2c3a6f5c45b0fb2 0x19ac4e54b0f84ce 0x18142cc860f02be) (w 0x2c3c34a86970c9a 0x2d6454481f31306 0x32c45488deb1446 0x1b0c48589430ffe)) (q (w 0x117422d877f0e46 0x34b45538a5908be 0x21fc51986d9049a 0x2a8c6968aa71466) (w 0x34b43cb8aa683e7 0x8ac14d81de849b 0x22d44308bad05ce 0xd5403c84bb117a))))) (q (q (q (q (w 0x2a8c544895b0dd6 0x183c2a385490a3e 0x144299845908b6 0x24145b0828c83bf) (w 0x3234544822b0b5e 0x18b43188a8d1352 0x1e0c3098a911532 0x29643a787530f0a)) (q (w 0x9346968aa7018a 0x34b45538a5903be 0xe4c39a41df83e6 0x1bac1aa87230456) (w 0x15245518a8912b6 0x184c38a860f0a8e 0x14cc0628a590f5e 0x8ac03c8d7a818b))) (q (q (w 0x2a244ad86eb06aa 0x183c2a385491546 0x2a6415280c50c5e 0x9343a787530f06) (w 0x2a9c52c81df1556 0x31602881f31a5a 0xd9454c87831991 0x223c1d483ad054a)) (q (w 0x57c215859911c6 0x182430586651396 0x1484548860f0f02 0x144062864d1bb6) (w 0x2a9c52c845d08b6 0x288a062c1f31a5a 0x34b455380c50c22 0x8ac6f18a98818b)))) (q (q (q (w 0x1e425d88b5175a 0x288c375845908b6 0x34b45538a590c22 0x2a2428084fd0a66) (w 0x15344ad8aa30a96 0x30f2062c1f3018a 0x331c54c41df862e 0x7ce22f845b0f06)) (q (w 0x1e5436c86fd0f69 0x22e44a18aa303e6 0x2a243c0860111be 0x17cc2f78a911306) (w 0x2a9c06285ab0bb2 0x116422e845b1a5a 0x1e146fe40c594b2 0x3143eb8a9483e7))) (q (q (w 0x8ae2fa879a818b 0x936357857f0735 0x2a8a146cc41033d 0x148426640c5818a) (w 0xe4e0ba85a1010a 0x12ee12c812703f1 0x13f609785d51711 0xb9a2eac4751bf1)) (q (w 0x159c2d146098536 0x1abc62b86aa8c17 0xae4177460f8eba 0x18c608e8c328c27) (w 0x5cc3dac0850371 0x10045c080c490ff 0x1e4467d859492b7 0x26a63b9845d08b6)))))) (q (q (q (q (q (w 0x10062008ccf0189 0x17d454a81f51521 0x34b455385f30bc2 0x7d64ad84011532) (w 0xf0a200c6390b01 0x4bc1cd495b8572 0x28ce23c89509397 0x372252cc7870465)) (q (w 0x1e62544c5f50f0e 0x2540dc4a8d8f0e 0x1aba587c5f11533 0x3fc1cc457f8afe) (w 0x314619c3731713 0x2b642d78aca98af 0x1f9457f4cc7957a 0x2c8a664cafb150a))) (q (q (w 0x2cac1d74ccf8222 0x4400d88ee9a5b 0x3672562cac5002e 0x1e242d085a30946) (w 0x35ee19d872e8947 0x36761478375072d 0x2dd26edc48d125d 0x1e2c1df4b7586b2)) (q (w 0x31d63c18c749bc7 0x1b3c36887890949 0x10942148b7c9bd7 0x37f62f287929bf3) (w 0xab2020c0410531 0xab636186c70662 0xeb26ffc69d133d 0x1ff239bc73d0e6e)))) (q (q (q (w 0x244a705c107022e 0x264c00880170036 0x151c2a580169327 0x1b843738ae89c1b) (w 0xf9c3b387909c1f 0x2cae59583ac9c23 0x2c5440181550f02 0x26e43228ac69c27)) (q (w 0x364270ac1090222 0x36ba6c8caf10022 0xbc1754e17843a 0x24e41c6402f8072) (w 0x24e63798dfe85d7 0x11c26ffc7570f61 0x13c2ca44718c6e 0x24ac4478b15075e))) (q (q (w 0x124270cc161126a 0x240c5df45118a22 0x284424383530d8e 0x9bc36c86ef140e) (w 0x15643004e1b84e6 0x22344bb89fb0ffe 0x2c0424385f30bca 0x1e0c3ed8a071406)) (q (w 0x1e042d5827104de 0x22343ff81a49c3b 0x387e3c08b2f02be 0x1e42710c6fd13c1) (w 0x37da711c19d1a72 0x1f645084df78f0e 0x389e21a8e2593da 0xc1c21887d913d9))))) (q (q (q (q (w 0x389c1cb82951422 0x389e1b98a0b04d6 0x330c0778cbf1141 0x22865de8e270e3e) (w 0x1e1c713c6fd0f29 0x38ae6588a029c53 0x281a716c6fb13ed 0x121c5854e2f8dde)) (q (w 0x11a43594b0b80f6 0x1df424386c68d67 0x38bc718c27304de 0x5dc2d24e2f975a) (w 0x38d639186c49c67 0x1a9e4e586a70729 0x284215bc185056d 0xa3c60f49cb8fba))) (q (q (w 0x38e63f48a109c6f 0x284271dc355177d 0x38fe50a8e3d8fa2 0xd4c50848a19142) (w 0x34e669c81a29c83 0x27b21ddc2bd0775 0x1c8c5084e419c82 0x38e45014e438d8a)) (q (w 0x391603a81a29c73 0x2efa4e5c9cb1431 0x13f2723c6e906a6 0x250c3624e498c72) (w 0x38fa726c88b1c97 0x2cf41d74e4f995a 0x3946138826f0f22 0x99c22a8d9d16e9)))) (q (q (q (w 0x391c5084e5393da 0x2ecc1fd89349c8f 0x114c72389ec9cab 0x11045df841b068e) (w 0x26fc447886104a2 0x39445d9815f126a 0x27a43ba83d90dda 0x3952723c7651142)) (q (w 0xf543ba827104de 0x39463738a1087ab 0x278472883d51ca5 0x27a4505826b1c8e) (w 0x17cc50a85ab1142 0x179c4fd85f113ee 0xf5672785db13fe 0x156420d848717d9))) (q (q (w 0x5544fd844f13ee 0x16ac2f2868b0bde 0x1e6c3d989ff140e 0x1e543a787850f06) (w 0x22844f4827104de 0x38f450a83d512ee 0x17bc70e89f697db 0x32c43cd879513fe)) (q (w 0xf544bb8e1d87a6 0x27a436c8bed13da 0x391e71e8a151142 0x27a45f68e1d13d9) (w 0x28541ea89771142 0x1bec50a4bed9c7a 0xeba70ecbed1c7a 0x27fc3c08e4f82aa))))))) (q (q (q (q (q (q (w 0xb9442d88031962 0xf5c70e89f700f6 0x27a4136827104de 0x28541ea89771142) (w 0x2fb47108e471c7a 0x17e21eace3d142a 0x1e6c3a88755049a 0x162c37e828f0f2a)) (q (w 0x9361ea84ad031a 0x9344ff87851c4d 0x237c4a18e42849b 0x281c2ac86530b26) (w 0x27fc3c189fb02aa 0x7cc3ca85ab0bd2 0x9344fb870116b2 0x22844f4827304de))) (q (q (w 0x2de2126c3d51406 0x38763ca8bed8eaa 0x281a126c24d0db2 0x1dbc3bf87950dee) (w 0x38c436e8a109c7b 0x121c60188df1286 0x281c4fd89f70ca6 0x1e0c2d585ed0bea)) (q (w 0x27fc37e87950f36 0x38f412689771b62 0xf5450188a113d2 0x5542f68976849b) (w 0x1ffc497859113f6 0x1b942438e311216 0x2c12497c6530b56 0x27ec1eb8155181e)))) (q (q (q (w 0x27dc2fa85e912ee 0x27fc5038653125e 0x16ac3b787850f06 0x9c4137879b0f2a) (w 0x38f614a8c3c925f 0x280c450892f13d1 0x24be12689e107aa 0x217c172807b1c59)) (q (w 0xf5c0aa83af1116 0x2784136827104de 0x1e0449786d9049a 0x82a721c8a113d2) (w 0x253c0af8655019a 0x86c1278263137e 0x27a422684550836 0xd1c1ea8a031142))) (q (q (w 0x20ec1728bbf1c82 0x9bc445888d10be 0x1b6412689e104da 0x3367218977125e) (w 0x2c06138826f1601 0x27b4720c24f089d 0x57c20d89bf1602 0x9bc06683af0882)) (q (w 0x22844f4878104e2 0x32ca066ce4312ee 0x2c06505826b049e 0x27b4580842b137d) (w 0x22844f480cd07a2 0x390c4bb824d13c2 0x27ec3c182329967 0x27dc71881a5140e))))) (q (q (q (q (w 0x22344a187ff0df6 0x195465983b31116 0x27b458089bf02be 0x390c4bb80cd07a2) (w 0x27a4138826f0f02 0x27841ea8a031142 0x33649786d9049a 0x28445d6877f1c69)) (q (w 0x3434377885b140e 0x27dc4bb807b07ae 0x9cc13781f31b62 0x9344f088a113d2) (w 0x3344ff892f0db2 0x15842e88bc2819b 0x28541ea8e38834b 0x34445fc40cd819a))) (q (q (w 0x281c3b78c70849b 0xf5645089e90efe 0x2862497c50508fd 0x38ac580c0cd0f9a) (w 0x27ec06d89f69967 0x17942f78155140e 0x1e6c4bb87830b56 0x3436137853f0f2a)) (q (w 0x57c4a78b17137d 0x223c43083af1c76 0x27dc0288e31121a 0x1bbc37d89e1140e) (w 0x9ac138826f0dfa 0x343436c83d51416 0x22844f48cb313fe 0x1f3c4f643d59422)))) (q (q (q (w 0xf560668a1907aa 0x280a450ce2f10b5 0x38d21eac3d51602 0x301a580c27304de) (w 0x5142d44c078c3e 0x285406689ca9967 0x15946ba40cd87aa 0x272e1278c9a87ab)) (q (w 0x2f0a64dc22d0345 0x1f2c5084d0d8bd6 0x35d61a384509a23 0x3536136826f1a99) (w 0x1e6a715c5e50f35 0x2c045034e2f8bd2 0x2fa44f64b018f06 0x27841f18d4c9c6b))) (q (q (w 0x27947188a070dee 0xf347274e39819a 0x3344f2827104de 0x391e2f6879a9c87) (w 0x14fa727c3cf0f21 0x2d7c7214e518dfa 0x3344f2826d11b2 0x2d7e2f7879284db)) (q (w 0x17da63dc5f118f5 0x394e0da81b1012a 0x388271cce3913ed 0x1f0c6014e5587c6) (w 0x223c46287ff0882 0xf2c48689051216 0x281c4f084871c62 0x9cc13886ef0dfa)))))) (q (q (q (q (q (w 0x3344f2876d0db2 0x351a139c5591c7e 0x21842208bbf0836 0x3344f283cb111e) (w 0x38fc1398e2c9a8f 0x2674127843284e7 0x121c6418929137e 0x17cc2fa8a0313ee)) (q (w 0x1e6c3a78783140e 0x9c413782730f2a 0x3344f28a0b04d6 0x344450c8e3f0ab2) (w 0x27da135c26d12ee 0x351c71a426d9c36 0x2784580890d111e 0x1e6c5ac86d91422))) (q (q (w 0x3344f2826f0f2e 0x25dc4fb8d4913d2 0x16b42d985af1406 0x3892138ce3f0b56) (w 0x2842135c27104d6 0x1b6471c42718fae 0x217c3cb87950bde 0x314c43d8881175a)) (q (w 0x280c6a4805112ee 0x1e1c71489e104e2 0x279471f826b13d2 0x38ac4fd426b819a) (w 0x121c608427184d6 0x281c4fb89770ca6 0x16ac2f485ed13d2 0x1e543cd87870f06)))) (q (q (q (w 0x27ec06689e504de 0x9be1388a0304d6 0x9ba138c7590b0d 0x8cc4fd42738dfa) (w 0x9b2219c78704d6 0x3532136c26f0df6 0x1e5c2f489f71142 0x9ac4fd827313c2)) (q (w 0x25dc3c3826f0db2 0x10cc4bb8e550866 0x9ae13780cd13ca 0x3344f283cb1c41) (w 0x253c13184528867 0x38ec4bb841b068e 0x21847218441177e 0x27b4718890d111e))) (q (q (w 0x9b45088a0713ee 0x9cc4f086ef0df6 0x1b6413589e90866 0x2540d9426b84de) (w 0x9be290869684db 0x2312139c2671846 0x10f410c44338f42 0x9ac71f40bd817a)) (q (w 0xeee3c583ba84d7 0x281c3b986ef1429 0x1dbc3ca826b0efa 0x9ae1358773142a) (w 0x11061358bc513fd 0x3344f283e318a5 0x9ac5c789fe8a43 0x253e37e84409143))))) (q (q (q (q (w 0x27dc1f186eb1a99 0x27942f085dd12ee 0x284413589ff019a 0x253c4f0888110be) (w 0x9ac5bf89fe819b 0x36c44ff40cd819a 0x1484710426b84d6 0x22844fd826b12ee)) (q (w 0x6ea066c441019a 0x33471f426b8116 0x11061a38bc0819b 0x354a290c63d0c0d) (w 0x260a303c5610b9e 0x117c46041f583ea 0x21e622f88789143 0x1a6a448c45f1121))) (q (q (w 0x117c451469b88be 0x166108805888bf 0x7d2108c5610445 0x17442ea42239b7a) (w 0x17562f586308ba3 0x3822318c7731765 0x1e3415b48a389fe 0x230637a8c74856f)) (q (w 0x18023fcc1030ff1 0x175c06e46018f02 0x25de1e68cce929f 0x2db249bc4e5126d) (w 0x1c1448849838eda 0x24463b98daa8e0b 0x36a4ceca131b19 0x1df464e40db8b5e)))) (q (q (q (w 0x27863c08e18937f 0x34b2123c2471b4d 0x13742a949e58f02 0x340a145538aaa) (w 0x1d4436a413d827a 0xfac04d41438da2 0x15562d8891087d7 0x1b4651b80871725)) (q (w 0x15c2143c287183d 0x1b45528e0b1792 0x12dc25e85390a6a 0x136a36ac0cd022e) (w 0x1aa2488c6170c3a 0x1ecc3db8d570eb2 0x261a09ac1350c8a 0x27d2354cc2d17ae))) (q (q (w 0x27a63b38e1107ce 0x15c24f6c8911241 0x3343f749f599b6 0x27de32089a68fdf) (w 0x27ee3d286350f65 0x1a9a282c5050f6d 0x17b43cb87530eaa 0x200c58a89e48d4f)) (q (w 0x27fe0918a0e93cb 0x121c0cf8b250c01 0x2c12501c15500f6 0x2e12503c19d164a) (w 0x121c3614a0b82aa 0x28560aa819e9423 0x1f2457e4a1987b6 0x2cf41d64b018fa2)))))))) (q (q (q (q (q (q (q (w 0x4c0058140967b 0x1df4243859496db 0x2ece09b8d9296ff 0x2efe0ad836f075d) (w 0x3343f8881f0231 0x300c28984be8233 0xc2c142481f8906 0x2f260958db6978b)) (q (w 0x2f5e0b5811b0369 0x30465478cfb0c61 0x314e3b9877514c1 0x314c536878115ad) (w 0x15142a08ab898a7 0x4400d892498eb 0x1a424b5c96b002e 0x58408c426f84de))) (q (q (w 0x100264ec15502b6 0x15c2d04ccf8b9e 0x196c2c94cfb80a6 0x22cc2484d11829e) (w 0x14454c809a9a5b 0x19745be4a998be2 0x2c426a3c0cd0cb2 0x15240084b1186d2)) (q (w 0x3340e04d4d8a9a 0x27e066809e8383 0x24ea394c0cd0e51 0x334442493b819a) (w 0x1fc606687f0910b 0x1fca004c0cd0011 0x33455247f3819a 0x1ff606687fc954b)))) (q (q (q (w 0x1fea3fac0cd0fe9 0x33443547fb819a 0x2466066891890d7 0x219a436c0cd10d9) (w 0x33440d4867819a 0x2076066881c9037 0x59217fc0cd05fd 0x3345be4165819a)) (q (w 0xd5e066835696fb 0x29025d8c0cd1761 0x3346fc4a41819a 0xbae06682ea9b1b) (w 0x2a32066c0cd1c15 0x17b45634a8d8dfa 0xf7404d4d93932a 0x334637d8cd09b4f))) (q (q (w 0x1bdc3808d2115d1 0xae437986ce9b57 0x1fc44044db78d3a 0x1e040aa8a069013) (w 0x1f643ed8ae09b7b 0x4400b891a9bf3 0x136a56fcadf0036 0xf941074e098ffa)) (q (w 0x382e3a486c4841f 0x24ac4478bad075e 0x5f42d14e19926a 0x265270dc5690f1a) (w 0x8340ff4e218fa2 0x140c28241fd83fa 0x140e3ba8e4e841b 0x1eba282c5bb0b1d))))) (q (q (q (q (w 0x35044c34e258eb6 0x8745864d41932a 0x273c4d68aaf1c57 0x266a716ca5d1486) (w 0x26a718c225045a 0x17145644e35867e 0x4244d74e398b9a 0x176c34b4e3b8222)) (q (w 0x1be43674e3f84ce 0x7fa721c75f0eaa 0x9dc6104e4f8642 0x39562d98b049843) (w 0x128e25184a70b41 0x1dc432e84830a09 0x122406688908a0b 0x1fcc4104e57890e))) (q (q (w 0x39660a78a069043 0x39408c4e5b844e 0x1db42068b949cbb 0x397e2358e08972b) (w 0x11fc01a803f0375 0x256e3c5895a9cc3 0x1e041e681550759 0x53c2c94e6386ce)) (q (w 0x305a732c7790cc2 0x24d4496880516c2 0x33fc3b083949ccf 0xe560978dd30732) (w 0x33fe46188af0921 0x6ea734c8791185 0xb9a735c1b901de 0xa945f34e6d910e)))) (q (q (q (w 0x30fe1528c3e9cdf 0x682738c2a51b11 0x4440cf4e73844a 0x39de416819e9ceb) (w 0xf0273cc7491421 0x385a6f6c3bf1bda 0x5542c84e7b9056 0x34b63fe8d2c8b23)) (q (w 0x313a73ec29b1885 0x1e2c36b83c70902 0x1ab402086aa989f 0x39fe028809a8083) (w 0x1312740c05d0585 0x158466744c580ba 0x18e42b08ccc999f 0x3a161b983be9d07))) (q (q (w 0x193a743c5ab0f35 0x121c6eb464f8fea 0x1f6404807c9baf 0x20262478161192d) (w 0x2eb464bccf10755 0x1d541cb4cf1911e 0x2c545d68dd69d13 0x18603084a69baf)) (q (w 0x1c4e57887cb0e25 0x36e152815501b5 0x219a578c27d05d1 0x194c2c84bb19762) (w 0x3a2e0a38b208b23 0x67a746c8850d8d 0x230a747c1490202 0x3a463fa86590cba)))))) (q (q (q (q (q (w 0x2c42749c07b0981 0xa8c3fa4e9587de 0x54c3fe4e9790ce 0x153c2fd4e998292) (w 0x2c8274dc6930d22 0x2a40ff4e9d8502 0x3a863c583c69d3f 0x319a751c6410f6d)) (q (w 0x5843fa4c678266 0x1a40a9819e9d4b 0x3aa602782e69d4f 0x3972755c4910092) (w 0x1dcc608858f009a 0x24ac58a85b10ab2 0x35e272ec1f50c62 0x22ac26d846f0bfa))) (q (q (w 0xbf443289209af3 0x23a431542fd8e16 0x135c315486590e2 0x16540348ea89d5b) (w 0xbf2754ce990ffa 0xd1c30442fd8e12 0x277c6698437077a 0x26f41248a6f150e)) (q (w 0xf12304ca8713be 0x2a1c4ef878b086e 0xaba757caed14de 0x3ac617282e9064e) (w 0x2ef460f803d0275 0x3ad62a786929d67 0x19447118e991221 0x1d942ba87730cee)))) (q (q (q (w 0x24b45b085590b62 0x1a40cf46518c62 0x13e02782e49d6f 0x3ae60a980690b2a) (w 0x1d6c5da865314c5 0x3aee5de89a5073a 0x20647a8081048d 0x248414282f506e1)) (q (w 0x214c42685ff1d62 0x224403d84831482 0x3a643f787f30ff6 0x116c0a9814902aa) (w 0xbf42798b150b1e 0x54c0a481550012 0x91e58a858f08b6 0xa1417382f3055d))) (q (q (w 0x34ca157ceb1178a 0x86c19943718faa 0x34ac75fc2e91d7b 0x1fbc760c025005a) (w 0x24d4430882d090e 0x116c60881530292 0x24ac58a87730b1e 0x1d942ba857709e6)) (q (w 0x24b45b085590b62 0x1b4a761c3ed0c62 0x3b041234ec58e9e 0x2184416837f1d86) (w 0x24ac3b98c11126a 0x16c43b285750aee 0x18c44968b610ab2 0x121c3f74ec187da))))) (q (q (q (q (w 0x116c0a98149048e 0x91e2798b150b1e 0x2d0c0678a6908a1 0xbcc13c83750172) (w 0xa14188839d0612 0x20541bf827d178a 0x2ef44e38249126a 0xccc17440cf8e26)) (q (w 0x269412480cf0613 0x12344068bbd138e 0x214c3fd884d055e 0x24d4430845b0fe6) (w 0x1dcc2d8858f06fe 0x18c44958b150ab2 0x42c087818f0322 0x53c1b88ec101fe))) (q (q (w 0x30440aa814902a6 0x144c26d40cf87da 0x243f782fd1abe 0x5240aa84591d32) (w 0x197443443118b1a 0x18ac472844914fe 0x112469886770f52 0x29d475a895894d3)) (q (w 0x29a4117822d14f6 0x11b422c86150c9a 0x94430802d05d2 0xc4469586770436) (w 0x15dc19e8ea709e6 0xdfc49589331176 0x15d449a882d0ee6 0x2d842ac85b10eca)))) (q (q (q (w 0x33c1f68631125a 0x24d44308ebe94d3 0xb46958a690c62 0xdfc3b98311004a) (w 0xcf449988bb1256 0x24d44168ea7019e 0x1d942ba857709e6 0x24b45b085590b62)) (q (w 0x25a2534c3ed0c62 0x2fc455b8add1d6a 0x1c403a821b0cee 0x67c711851500f6) (w 0x11642798a690b2a 0x15d42bb833d0c2a 0x16c42ac87730eca 0x24b45b08935105a))) (q (q (w 0xfb4318892b162a 0x35e2534c0cf0c9a 0x1ff44968b610cba 0x1564495800905fa) (w 0x43c08087650ee6 0x12f41bf815502a6 0x18c449988bb0ade 0x16340c885b107da)) (q (w 0xc1c05e80a89af3 0xc740e481cb11ea 0x7fc1cf81f90072 0x272453d89a70496) (w 0x2f638989ef14ae 0x35e4276861d0faa 0x3fc067864d0c2a 0x29a40a781450216))))))) (q (q (q (q (q (q (w 0x19641884d7982aa 0x2a1a75ac37f02a6 0x29ec4d380bd0c82 0x3fc32687c90faa) (w 0x194c0aa814f028a 0x35e42b88eb509da 0x16c42ac87730eca 0x22ec4968b611256)) (q (w 0x33c1f686311266 0x2f6534810f0216 0x35e6124826113a9 0x35d275ac65d09b5) (w 0xa5412482e91686 0x271c4d2827504fa 0x110c3048bbd1d76 0x24d443087c90e26))) (q (q (w 0x33c1f680bd0c62 0x5540a2810b01fe 0x315c5348191029e 0x2f1475c40bd94d2) (w 0x18264278ea90ffa 0x212c00482851d71 0xbde58a82f705fa 0x2a042a789370101)) (q (w 0x73405488f5060e 0xa5c14a837506ee 0xe7c1cc81f903fe 0x269c53d8a750496) (w 0x20638989ef1392 0x13b42788e930faa 0x42c07f89331176 0x18c4534856f0c2a)))) (q (q (q (w 0x29fa125c5b107da 0x92c26d862b0fc2 0x23b42ca85150216 0x1d9405e89a90c12) (w 0x2c54534810f0202 0x18c449a88611256 0x15642d8837f07da 0x19d406785fd0ee6)) (q (w 0x92e0678661019e 0x1fec429884d055d 0x190404042fd8fe6 0x13b423587c9150e) (w 0x269c53f865909b6 0x145408580ff14f6 0x26a430480cf0b2a 0x29a40878101017a))) (q (q (w 0x24d4430892b162a 0x92c2b8877306fe 0xfb4318892d16c2 0x1f542d887650ab2) (w 0x2043f48a828103 0x34c2040c0810fda 0x19d62a786930c82 0x68410d822512b2)) (q (w 0x29d44d38935105a 0x24b45b0857108d6 0x1d942ac83ed0c62 0x97c33a47e18b62) (w 0x29d43f0807512b2 0x269c53d84db08d6 0x21844d4860914fe 0x2d842b8837f126a))))) (q (q (q (q (w 0x16c46888765125a 0xfb4318892b162a 0x19543ea85590ee6 0x42c326824b0102) (w 0x14545348101021e 0x2c542d880bd0b2a 0x1dcc1f686311256 0x23fa040c0cf0ab2)) (q (w 0x7e40e486931c1a 0xa5c124824b8e26 0x29745378ebb13f6 0x2ef44e389a514c6) (w 0x193417b84db0c4a 0x15641bf8b150c12 0x18aa17bc5fd0c2a 0x3ae233ac8ed0f92))) (q (q (w 0x24d443089e11872 0x382a3f0c92b162a 0xa941d483af0f8a 0xbdc3f0c7e11a5a) (w 0x165428a8bad111e 0x24ac58a87651352 0xfb4318893510c2 0xbde3b985590b62)) (q (w 0xbdc74984f10ce9 0x24cc45d856f0bfa 0x26a4304810b01fe 0x2c5408781010eca) (w 0x18c449a88611256 0x15642d8837f07da 0xa5c12542f78ee6 0x3aec4fd82490c82)))) (q (q (q (w 0x271c4d28a6314ba 0x1f845de864d14de 0x14545d6888f0f92 0x24ac58a89a90b2a) (w 0xfb43188773126a 0x92e2d887650ab2 0x136c33ac7d115dd 0x15c4125846b0cb2)) (q (w 0x3fc4968b6105ee 0x18242ca85150216 0x43c08087651352 0x24d4430892b162a) (w 0x16c41bf83ed0c62 0x2b72125c7730ab2 0x2f1417342f78d1e 0x1984125460985ca))) (q (q (w 0x29a405e80810ca6 0x12c43f74081819e 0x12c45f840bd804a 0x16540cf8515004a) (w 0x19dc01281a2819f 0x15d449a882d0ca2 0x24b45b085590aee 0x92e3b285b10c62)) (q (w 0x13cc72a833d019d 0x19462ac85750aee 0x142a33bc7d51441 0xcc417340818102) (w 0x106417f88968663 0x1f860f4838885ff 0x28f23f4c7ab0711 0x212e08887ed8faa)))))) (q (q (q (q (q (w 0xd24173832f01a1 0x17fc490836910d6 0x18ac051824109b2 0x1c1c21787c68147) (w 0x2904588870b05f6 0x9fc051861b03d2 0x12bc24188a11d62 0x2f43f781a3090e)) (q (w 0x2014430882d048e 0x55449e8935102a 0x23b43fd8443029e 0x227c42988411d32) (w 0x5243f8880b0fe6 0x2c543b9858f08b6 0x13cc60881531256 0x16c43b285750aee))) (q (q (w 0x18c44968b610ab2 0x4446aa40a38f92 0x334c4e240a38146 0x18aa17dc21b1476) (w 0x226440d88bf09b2 0x7a418684191126 0xbec618838906d2 0x3562197c3470886)) (q (w 0xba4193832f0fd2 0x15dc279802d05ca 0x43c0388d2b0aea 0x5540a783710146) (w 0x16c42ac87651822 0x24d44028861105a 0x38d4318892d16c2 0x28e3c7818d0102)))) (q (q (q (w 0x2c545268311019d 0x2482067c4591d4e 0x2f4385870906d6 0xc462ca819f0ca2) (w 0x144c10d82f709b5 0x357c2fd81a30a66 0x3a643f784ad00f6 0x6342c581490b1a)) (q (w 0xc4422c8ea70c9a 0x3a9c58a856d019e 0x13cc22c8615067a 0x1d942ac85750aee) (w 0x24d441685b10ee6 0x22ec495892d16c2 0x20471a86311266 0x33e051878f031a))) (q (q (w 0xbde06780811095 0x151c2a780110151 0xc8438c87a50bf6 0x1ecc34981ff0d22) (w 0x1c4c13086411d46 0x3fc60a8d5b0623 0x28c2b6858b0c9a 0x292417b878f031a)) (q (w 0x33e04080cf0222 0x286417d84491479 0x67c0518d2b0406 0xb41748347105a) (w 0x2d842ac810f0aee 0x21843b285b1125a 0x20471a8631126a 0x33c038878f031a))))) (q (q (q (q (w 0xbee53f8d4685ef 0x146c42986c31d61 0xba41938b7d103a 0x3a84573432f85ca) (w 0x299c4ec86c3086e 0xc3417d832f0e0e 0xd943a48369088e 0xc9c17b8c310712)) (q (w 0x163417282e90536 0x80c279802d028a 0x15dc19e8a19033e 0x43c0388d2b0aea) (w 0x28c06780050002 0x16c42ac87730eca 0x24d44028861105a 0x24ac5d6892d16c2))) (q (q (w 0x6340408e350c62 0x218412340058f1e 0x30444958773126a 0x16c43b285750aee) (w 0x18c44968b610ab2 0x28c33e8d2a8147 0x24d441687650aea 0x15642d8892d16c2)) (q (w 0x13bc3f740a38c62 0x123448885710cfe 0x214c42682af090e 0x64474c87f30ff6) (w 0x2934051810f031e 0x2d8449a88610eca 0x55449988f3125a 0x116c60881530292)))) (q (q (q (w 0x15643b985b10b1e 0x28e318892b162a 0x3a643f7848309b5 0x33e22d81530292) (w 0x63e05e867d0345 0x4442ba85770c3a 0x5240a9845b0146 0x1dcc3b28c110b1e)) (q (w 0x24d441685b10ab2 0x24ac58a892d16c2 0x38d400286530c62 0x163c7818d0102) (w 0x14842a840a38cee 0x80e34b819184de 0x90451c85fb0196 0x186c30c8841095a))) (q (q (w 0x15b406787f30fde 0x28c4511818d0b16 0x54c0a484f30c2a 0x53c4e182570886) (w 0x306c1e340cb945a 0x1ecc228874f1716 0x1eac51c40cf8e26 0x30c41c48365019e)) (q (w 0x2f40d180cb005a 0x270c0518257086e 0x5240a9814f143e 0x30442c7814502aa) (w 0x24d4402882d0ee6 0x278c511892b162a 0x15d42bb84f30c2a 0x16c43b28a1d0222))))))))) (q (q (q (q (q (q (q (q (w 0x18c44968b610ab2 0x1e3c0c680811c6a 0x18aa051c005145a 0x4341c4822f081e) (w 0x3a644728025005a 0x194432e84db10d2 0x201441687731442 0x288c4958b15126a)) (q (w 0x15d42bb84f31462 0x444051833d0ab2 0x24b45b08005143a 0x6340408e350c62) (w 0x32e3b285b10f1e 0x1e2c465805b078d 0xab44d08a2f0392 0xe241b2874903d2))) (q (q (w 0x94016810d1862 0x288c42c8e99003e 0x287c0a981450222 0x3ad40a789c302aa) (w 0x95c21b82150432 0x53c2c68a1f1386 0x32c328814502aa 0x28b4051864d067a)) (q (w 0x24d4402882d0ee6 0x288c4958bad162a 0x15d42bb84f31462 0x1d940028a1d0222) (w 0x24b45b085590b62 0x6340408e350c62 0x54c0c7405b8f1e 0x92c608858f0292)))) (q (q (q (w 0x15d42bb84f300b6 0x28745118a310222 0x20b45b08b15000a 0x18c449a892d1256) (w 0x1e3c0c680811c6a 0x16c42ac87730eca 0x20604288f880b7 0x230c4228855055d)) (q (w 0xe9430440a390d2 0x216415740cb9242 0x63e34d8891108a 0x63c49085ff0145) (w 0x32a051c2fd01d2 0x32e448884d0bfe 0x124449088b11141 0xb920c7c4d70bfe))) (q (q (w 0x121c15287ef005a 0x120c7044215817a 0x17c4284424788da 0x213c36086088497) (w 0x3a42ff88ab1242 0x13cc3f78bf108de 0x106c22642f7809a 0xbee3b985ff0f8e)) (q (w 0xd1c3e881af15c1 0xbdc17ec02d05d2 0x304449a88610eca 0x2c542c7848d090e) (w 0x1dcc2d886311256 0xbcc21742f78ab2 0xd1c170828505ea 0x1b0435e82fb0f8e))))) (q (q (q (q (w 0x22ac490889d109e 0x3a40ac85ff114a 0x9405e8bf108de 0x1d94243848d05ee) (w 0x13cc49e893510c2 0x24ac58a858f009a 0x15643b985b10c62 0xaba142c4431822)) (q (w 0x22944558851109e 0x28a157c2fd08de 0x1d94157846d0906 0x218449585590ee6) (w 0x1342798631126a 0x110c3d98eae8147 0x27142f88b44855f 0x1e741578a491486))) (q (q (w 0x564452869b1242 0x12c405e846f01d2 0xa140518065004a 0x13cc30a81450eca) (w 0x24ac58a858f009a 0x15643b985b10c62 0x1ecc58040a39822 0x33fc28b87c70f3a)) (q (w 0xb941d383a5031e 0x24f43b987ef005a 0x56c10a80bd0c2a 0x32a074c4f3009a) (w 0x11b412387fd0ff6 0x56c10a80bd0ab2 0x28c07484f3009a 0x163c49a88610eca)))) (q (q (q (w 0x16c4318892b162a 0x7d460885590ee6 0x38841b8805b0f92 0x2d842ba857700b6) (w 0x16c43188765125a 0x1fac57740a38ab2 0x113c3d388728197 0x1ecc22a80e9872e)) (q (w 0x33144db8b0915ee 0xd940658a7f04ce 0x264456e8a4d1242 0x16c051870b0e12) (w 0x24b45b085750c2a 0x16c4318892b0eca 0x28e38985590ee6 0x32e24682a116f9))) (q (q (w 0x28a0c7c3f31241 0x1f4457040a38fa6 0xabe3898d2e850b 0x10c421a8277060d) (w 0xbd638983c10786 0x14417bc7d30509 0x189c70440a38146 0x359217dc1130c36)) (q (w 0xa417442fd8042 0x1c24490432f8042 0x1d94648440f8e16 0x111e2ac85b1085f) (w 0x3fc3e48bbd14dd 0x32e2224c37f0146 0x2cfc1cf844b04ea 0xe846e787c905a6)))))) (q (q (q (q (q (w 0xcbc1a384470892 0x15bc07f805b1cba 0xdc42218c110146 0x2d8449a886106fe) (w 0x18c44958b15125a 0x15bc21744478e26 0x2af2217c5590b62 0xbec0da84830be2)) (q (w 0x2b944cc8af704ce 0x1342238629085e 0x3945b08b150b1e 0xdc4496892b028a) (w 0x15643b986311822 0x3fc02d81f50b62 0xa12217c37f0146 0x1caa217c42f00a2))) (q (q (w 0x135c3d087c70fa2 0x11264268608888f 0x14f2225c7d51a61 0x298c13384d79a96) (w 0x388226ccbbd12fe 0xd24433450980b6 0x17dc042891a8a37 0x272c0da81b10526)) (q (w 0x352c0d789d5049e 0x1c4c1cc8377073e 0x6c41338ada8527 0xcd403282a50dae) (w 0xd8c17482e10676 0xa4c1a3831706be 0x9f43aa875f06ea 0x14246a5839f0732)))) (q (q (q (w 0x15b43c784d91b9e 0x28c07f805b0b16 0x2184608814506fe 0x2c542c78481126a) (w 0x1dcc2d886311256 0xa4e38983710ab2 0x121c2fbc7c91579 0x19430482cb1d62)) (q (w 0x99c0da81b10be2 0x13449a8861028a 0x18c44958b150b1e 0x30442ac87730b62) (w 0x19de3e48ae48597 0x2f7c16942cb8596 0x194174827d0f92 0x21840a282670362))) (q (q (w 0xb2c33b8631126a 0x214c1bf88210402 0x32ec3fd884d0fe6 0x16c458a858f009a) (w 0x7d460885590ee6 0x111a100c6311256 0x1824123829d074e 0x24d4430846b090e)) (q (w 0x21343fe8915127a 0x2c542c7804d0ff6 0x1dcc2d886311256 0xb2e2fb8c110ab2) (w 0xb2a2fbc7c915ed 0x6d40d885f100ca 0x15c4608814504ce 0x17dc2d8855916c2))))) (q (q (q (q (w 0x19dc3b28631125a 0xdc41498cbb0402 0x3945b085710056 0x1d943188c11125a) (w 0x16c0fa85b10ab2 0x10bc1bf80a301fe 0x29ec26c86768403 0x80402883eb07b2)) (q (w 0x16c1bf80a301fe 0x9fc20583888147 0xa4e05187ec8403 0xb2e13f830d0711) (w 0x111a1f5c7d514fd 0x2c8412382f9084a 0x9fc48a87ef042a 0xd9c0ad88d10ffa))) (q (q (w 0x24d44028861111e 0x2c542c7804d127a 0x13cc60887731256 0x16c43b285750aee) (w 0x18c44968b610ab2 0x395c3d08920842b 0x41c2ac846b048e 0x17fc72b8920885f)) (q (w 0x15c426084f10c56 0x6c45b18065085e 0x15644d38b9f036a 0x334476811501fe) (w 0x7d43b283670faa 0x24b45b0814500b6 0x163c02689331176 0x30442ac85b1162a)))) (q (q (q (w 0x1dcc318892b07d6 0x145c39542938526 0x1e8c1d587c7054a 0xbe617c842506da) (w 0x33a1f5c0a31aa9 0xa0410a44479a9e 0xcc226cc8d1042b 0x219c21687c70656)) (q (w 0x17fc13f892106d2 0x121c1238eb11122 0x24d443087ef017a 0x15d42bb84f3127a) (w 0x1fd44968b610eca 0x1343f988530ffa 0x18c44958b150b1e 0x30442ac87730b62))) (q (q (w 0x163c02681f51042 0x16c4318892b162a 0x2f660885590ee6 0x29ac3a7875b05e9) (w 0xcae3db871b0f66 0x185460881450fa2 0x15642d887650aea 0xcc6318892d16c2)) (q (w 0xd9c468840f0429 0x15643b987650662 0x24d4402892b03ea 0x190419542158c62) (w 0x51408a87d11372 0x121c758432b9822 0xcae19582148663 0x34e17480d300f9))))))) (q (q (q (q (q (q (w 0xc4e0fa830d0626 0x106421287a30f8d 0x34b428b85190626 0x7d43fa88950a22) (w 0x9fc189838a8a23 0x10a421288670172 0x13542778d2d1cde 0x334455842f08de)) (q (w 0x41c08b87f5101e 0x15641b3840f03ea 0xbe63e882f88a2f 0x14661b3827f1641) (w 0x24842ffc79d0f65 0xc3417082a51122 0xbe428c838b0832 0x103c28b85710c2a))) (q (q (w 0xcac6e78367047e 0x1fd448a8843112a 0x45408b8107019a 0x16c0fa8765042a) (w 0x20544028861111e 0x24f44968b61126a 0x24ac58a858f009a 0x15643b985b10c62)) (q (w 0xdc422187a91822 0x1c6c358421587d6 0x85610a82848657 0x356a1f5c7fd1121) (w 0x371a34dc2150146 0x1f2453789df167e 0x10620acc1590886 0x3ac406587c90c36)))) (q (q (q (w 0x219c40d88551126 0xba41b483270596 0x941c7838905ca 0x24d440288610502) (w 0x24ac58a858f009a 0x15dc2798c110ee6 0x15642d887650aea 0x32e318892d16c2)) (q (w 0x110c06581590179 0x17dc60881f50896 0x13c43d088c2817b 0x395c2b884c11242) (w 0x19455e8483085e 0x99c0da81b10be2 0x3fc2ac8ae51332 0x7d408b81070fea))) (q (q (w 0x5143b283810f92 0x17dc49988bb16c2 0x163c05e844b009a 0x18c4496892b162a) (w 0x1dcc2ac85b11822 0x1941988abc8197 0x99c0da81b10be2 0x32c3e48ae51332)) (q (w 0x41c3f988530896 0x7d405e80ff022e 0x13449a8861028a 0x15642d88b150b1e) (w 0x1dcc318892b1822 0x24d440284d8817b 0xa4c4cc40cb8c62 0x8542fb80bd0196))))) (q (q (q (q (w 0x56602d81f50d36 0x29447c80bb00c5 0x18540fc81ff0392 0x12c403c857112e2) (w 0x19414d82a50a22 0x106418682e905c2 0x5641338443047e 0x2b944cc89df137a)) (q (w 0xbe428c838b0f92 0x22cc48a8843112a 0x45408b80cd0fea 0xd9c0ad80cb01fe) (w 0x1a6c2fb80bd1b9e 0x163c240804d042a 0x20545b08b15127a 0x5144478861100a))) (q (q (w 0x304449a892d1256 0x15643b987650c62 0x13602d81f50b62 0x13402883e51491) (w 0xc34170404d8146 0x28e21083a70832 0x11ba026c7d30099 0x23a443488a70906)) (q (w 0x296279862b11ca 0x2ee24184871cd1 0x219a05ec8a11241 0x1c5a065c34f0696) (w 0x1864461415989f2 0xd3428d42158c4a 0x2acc32089ac8527 0xbe64fb8a7a8597)))) (q (q (q (w 0xa4c193807d05c9 0xc9e0fa87f510ce 0x1fba198c4d51d59 0xe062ba857709e6) (w 0x12c64ef86411335 0x135608b828111a1 0x7ba069c1f501a5 0x19044db44d98486)) (q (w 0x1224123451195ba 0x574066424788d6 0x11ac12384db0b2a 0x197c32d81070ab2) (w 0x146e128899a82bb 0xb92027c049009d 0x13c2ca804b008e 0x276c5a88dc6809f))) (q (q (w 0x19844ca8a8314d6 0x13402d87d50ca6 0x1a6e03282e68bef 0x1af613f84110711) (w 0x1fc22fbc7d10bed 0x294472859502b6 0x2062360c4f30c56 0x101c0f2851902b6)) (q (w 0x103c26a888f1266 0xe344f087731256 0x16c43b2857506ce 0x23444968b610ab2) (w 0xf943188935100a 0x1c5c32986c08e2f 0x2d842ba8577067a 0x201426a8b15125a)))))) (q (q (q (q (q (w 0x1dcc495840f126a 0x18c41b389e10eca 0x1c5e1f285590b62 0x1e761d782a51a59) (w 0x57c32f815d0b2a 0x57608383670ab2 0x2c8421287a307ed 0xe1e1b3827f070e)) (q (w 0xa9473787c50d91 0xbcc05c831287ef 0x224449083f30832 0xe1c1c582f387ee) (w 0x71426d846b09de 0x8fc28b86590cba 0x103c5d68b1502ba 0x33408a855906ce))) (q (q (w 0x20bc3f88893107e 0x41c3f9880d0012 0x1f0c4f6415d83ea 0xc4e1d783ad054a) (w 0xc4c2c684b705e5 0x8fc0e283870716 0x18ac19884f10cc2 0x1f540ae85710bfa)) (q (w 0x2d8440a8861111e 0x24cc45d8bad125a 0x1d943b9892b081e 0x20fc06688ed022a) (w 0x2441787f11126 0x1c5c08387f3101a 0x24d440284d5009a 0x16c4318836713c2)))) (q (q (q (w 0x7d42fb83e50ab2 0x16343ce415d80b6 0x134329815c838b 0x8fe2fe862a82bb) (w 0x16520aec7c902b9 0x208c28a865f02c6 0x1564066800909b6 0x58e083811703ea)) (q (w 0xbce244806d0979 0x2922198c2a50d91 0x2f21c3ca63183e 0x213205ec7c10e46) (w 0x12fc304846f1152 0x144c2ca80470096 0x16521f9c0010a2a 0x122403686090096))) (q (q (w 0xfcc43b8bf1109a 0x1d5c35543f38002 0x135608282fa88df 0x2ec28ac7c31241) (w 0x56c1b78595075a 0x11b432e84db0ffa 0x28f461185f11486 0x25f452683f30faa)) (q (w 0x19340fa87731492 0x2c5449a8861111e 0xcf449988bb1256 0x15d42bb84f30c2a) (w 0x2d842ac85b10eca 0x145e1ec8631125a 0x145438bc15b1795 0xe942ca451586de))))) (q (q (q (q (w 0x11b401282e50922 0x145449087fd005a 0x197458a85591142 0xb401282e48f3b) (w 0x1e723e0cbbf0ffa 0x22b43e082a50bfe 0xfcc43b886f09b6 0x197458a81f50ab2)) (q (w 0x1ecc07481ae8bff 0x276453f836504a2 0x17fc4c8840f15ba 0x223c3b985170faa) (w 0x22ec495893510c2 0x13cc30a833d1266 0x16c43b285750aee 0x18c44968b610ab2))) (q (q (w 0x3a6389866107b2 0xc341a6824303d5 0xb4012802705d2 0x71c3ea87fd1a8e) (w 0x22843ce85150f46 0x20bc3e0829d054a 0x21c426d8841115a 0x1974432887710de)) (q (w 0x19840748af707e6 0x15d42bb833d09e6 0x16c42ac87730eca 0x20d4430888f03ea) (w 0x2c544968b61126a 0x18c449988bb1256 0x91c696402787b2 0x8426040e98056)))) (q (q (q (w 0xd36024860883d7 0xd342ca45178546 0x211c3f981610546 0xa6638d8298869b) (w 0xc1a2ffc46b0921 0x1c4c5a143078e26 0x1fa638989268f3b 0x21ca3f5c71317b9)) (q (w 0x1c4c58b47ed8e26 0x4638980108fe7 0x2e2a405c7131535 0x1c4c1af480f8e26) (w 0x5e389801686bf 0x35c200dc7130035 0x1c4c1d148198e26 0xc0638983008747))) (q (q (w 0x3832411c71316e9 0x1c4c6a6483f8e26 0x212e38989ca908f 0x14f2389c7131841) (w 0x2b744ec8a7f04a2 0xd5a428ca0d1322 0x212419482930616 0x13c28b8eab06da)) (q (w 0x22b4074824713c2 0x21844478559069a 0xac4958b15126a 0x22c42ff887681d3) (w 0x3a400385151142 0x7d42ac8a5110a2 0x3fc49a888f1256 0x3a62c6865d0cb2)))))))) (q (q (q (q (q (q (w 0x3aac1b688490195 0xd5e45689e10a2e 0x9c33087d101d1 0x1dcc2d883d90c62) (w 0x13c40f540e98eca 0x219464e8a4303d7 0x28f461182fb0be2 0x7d4524897d149a)) (q (w 0x58407286150f52 0x19343b9859518e6 0x24cc45d892b162a 0x57401380ff0faa) (w 0x13432e8659000a 0x24b45b085710c2a 0x1ea42fb83d90c62 0x16c43b285590592))) (q (q (w 0x1e8c1b6892085f7 0x22b4458886b08be 0xcbc2488329069e 0xd5c696432f8002) (w 0x2184447832f069a 0xcbe4958b15126a 0x135443281eb0231 0x2ba20f5c1f505e6)) (q (w 0xe743db86a50da6 0x1ecc3a787570eb6 0x8401482e50536 0xa624080ff07b2) (w 0x2124194830b10cd 0x13c28b8eab06da 0xd3469688ad13c2 0x1dcc0f5832f0052)))) (q (q (q (w 0x24d4430888f03ea 0x24cc45d892b162a 0x15c430a865d0cb2 0xf64318892d16c2) (w 0x16342d887650ab2 0x19843ea885105f6 0x1ea42fb802701fe 0xb24002804d02ba)) (q (w 0xb5416788628053 0x22c420b84910982 0x13e4278889b10da 0xa7421288a109f6) (w 0x1c5c28a88650626 0x1c08280e7177e 0x7d43b988510052 0x24d444789311256))) (q (q (w 0x1f5433089331176 0x140ae802701fe 0x2d842b8865d0cb2 0x17dc1ec8631125a) (w 0x16c43b285590f52 0xb2402682fb0b1a 0x7ac3df87168053 0x28f461185f11486)) (q (w 0xa4524897d149a 0x1d942ac85710c2a 0x223c32685b10ee6 0x22ec4968b61126a) (w 0x9c1ec86311266 0x1f54002815d0bee 0x13432e86590f52 0x21d414940298592))))) (q (q (q (q (w 0x7d43fa807d05aa 0xa4c18684d880fb 0x24843d181c7064e 0x2f1403e8609074a) (w 0x2114004882f0fea 0xc52073c1f50fe2 0x2e443580d303ce 0x1f0c1d5829d059e)) (q (w 0x218444789210f46 0x34e0fa87fb102a 0xe94170827d0739 0x34412141e786ca) (w 0xa7418780b903de 0x71c17482e71642 0x79c49080d30f46 0x11ac27a84f701ce))) (q (q (w 0x1d9442884db09de 0x20d4430888f07b2 0x1ff42b780ff102a 0xac0728009105e) (w 0x21044488d5503ea 0x32741a687fd101a 0x3a42ca80e502c2 0x1dcc2ac80290056)) (q (w 0x24d443081f50b62 0xf64318892b162a 0x5742fb8661004e 0x19643d487d5000a) (w 0x26164804d0cba 0x7141d587c50661 0xb8413e839d06ca 0x214426d846b00fa)))) (q (q (q (w 0x196407f87d50cc2 0x211430487c10cba 0x2c545d688090fe2 0x2efc0fa85b11256) (w 0x241528773111e 0x1340ae80270056 0x18c449a8861000a 0xb243d485f707b2)) (q (w 0xa6164815d1aaa 0x46426a88511499 0x2024014857105fa 0x197400482a5177e) (w 0x9c33087d501fe 0x16c43b987650ab2 0x140fa815d009a 0x2d8449a8861111e))) (q (q (w 0x24ac5d68b15125a 0x1ea42fb83d90c62 0xb2402686530592 0xa61b6818e8013) (w 0x2e616486530099 0x3460fa80e51041 0x165402580470c11 0x13e0278bc51d56)) (q (w 0x1452069c2c90bed 0x136c46187fd10f2 0x2bdc32c865d07e6 0x1dcc3b285590f92) (w 0x140fa815d0b62 0x223c00482c9009a 0x24ac58a893510c2 0xf6431889331176)))))) (q (w 0x23e2015c02b01a6 0xc646e981b502ce 0x2b9459f8abd0be2 0x1f241668a551332) (w 0x1342c5802b08d6 0x24164800502ba 0x15c0b901fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,9334597494032388759593),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,1382810916256399660752292451317475624519663636),(20,1022574140041488761575499587639),(21,20106683059411697638445642656881295381),(23,792726454290980997),(32,8707908162161353261224),(38,50779349004306307181355049),(39,140707012146982236573416229369196788237977527175569806854520365060),(40,15099961385),(42,16912425025),(44,122607224676495),(45,6198651001501764984857),(48,1035941177416278183),(62,28317910111544645109352843012252004534598605258756),(64,76169742915970285777748092),(77,11274756136),(78,3547423),(79,3166850113202627131669033295454382120826470417),(81,28867958016372050401421255762971216944763167277079),(82,168797668211071234015058216751266124759044),(83,102763306749625409194074141),(88,673463561658670725436381659143),(89,103669226351082535891025928),(92,4464580493531111137321),(93,262473212563341868572330221634),(94,8377635457527474304576781707526194),(98,1491011),(100,66800826099900788803485832),(101,14610330271413866733609),(102,15089819494550180372486),(103,5131994381678839567990076715827350),(104,16321605477540953281576964),(105,4464580488033418526761),(107,7969952822021810364549),(108,1139528917520589001),(109,279805581928467333758104969241),(110,8302025743849005637833),(111,515044718053547161499015979150),(112,4340960596770880803947945057755282),(117,841834288957424684238159142931),(118,130869245464505973024653331),(123,109959283810345),(124,6235715653377287422097),(125,102766848650588350994481172),(134,693273020434118520414937350149),(154,139102516584605),(158,954862087519273109),(161,1071984270166769830),(172,1639378441399410732),(174,50779349004302458756177961),(177,255925562459834557775312784293786685898727817321029638),(178,212945636025492529259076435972),(191,136905708282057),(192,8191327264457945768071),(197,7896021713497137275014),(200,626465670073296026854137004176),(201,623989487689483388551901184148),(202,693273021061321329719944331281),(203,16712122473),(210,118211795820692),(215,123708011577497),(222,20273120547284908781218140492195577876),(224,389300641935207681905832873525591345864708),(225,9113664467040757555333),(231,9187491964736656031892),(232,103065206037019005284663316),(233,16980345037),(234,12148088980),(235,16980385997),(239,1139538264241610925),(241,846786653983331405525146026057),(245,1105408829318073050565784380119144531600612677600560966884648443617298),(246,11437512780696078508057),(249,16711868617),(250,548888),(251,5801001907481576369783034735730710),(254,8228238736214193242252),(256,93089686439286747905204244),(257,76472860116369143298785424),(259,869295344537821334),(262,16980222149),(263,930967483902603376592316440617),(264,1121518367436087446),(265,15436062822),(266,119688268305299409180672066),(272,9335174015816043831444),(273,1531272257522393141),(277,136904768561305),(281,136905708183705),(283,7969862720892540469396),(287,105181121531400815439872028),(291,2150158273491421285300415744196626),(293,68009493660596985775947921),(294,609136625549358441920936198312),(309,7969754636150751002757),(310,65289410611503914898604180),(311,1013430876934627488),(312,1130524467044843668),(313,8302025743848468652185),(321,1315075283132653572),(322,15033376864),(323,100617462063273),(326,103064173001319434529439752),(332,9335119953376042066052),(342,59488916131983744046680402108340305926),(343,76473819180408546650243222),(344,855784546259771542),(347,968374537145360519),(349,103669226351078687398985736),(353,819750800968704134),(354,138555109081201),(355,1035923583082487942),(357,9335047906772287815708),(361,9297978755151536250903),(363,15643230826159879274527),(365,10201571352),(367,1121524410521272344),(369,1139548160316375237),(373,3434472669205577010997255577311419462680887300),(378,9076667379610442629270),(379,1835129),(380,9335047902374241239068),(382,89464347826474012186419205),(383,307041168638452088749129302044),(384,869299743725363377),(387,102266259734690),(388,732918839831168037335341498376),(392,42041865961419791052419105605586976916),(393,4605659275829367098529023150736095785142001686),(396,7969898762884168753285),(405,1139534963693428900),(408,886400735498763035595321565225),(409,12953321521),(414,102762974739760578751537172),(415,1116991673835397161),(431,869296994543485073),(440,1572985),(446,8302034751047723122833),(448,462803294603477711304008013758753784512516),(449,138004548583588),(450,9335065929974206242976),(451,1008896482927362100),(452,11363464596172608667668),(457,534855084371945943980223701127),(458,972894629648400537),(465,1013416031312691345),(468,11437260579666835849238),(472,6715326459403781218327),(476,12885925952),(477,1071984270166646959),(478,104465886920854),(482,1107989974220185750),(490,972894630990749843),(501,3763581683684949934084),(506,8523368657784919367830),(507,487335859409202401062040981222302608171049),(508,124523196739434889154707464),(509,15975173132598267756582),(512,9335065929974743187652),(519,15237542093418975084594),(527,287228385649131817761157406740),(535,309054070091606238576129392018052980165356859148115974),(537,126034870648897925869617202),(543,9150485846462082768921),(544,106113409425457),(547,626464157919780220700839903382),(548,8194826371812669375923766975070212),(549,16913006713),(555,9076770979996205965462),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,5132058759699407531524040141357188),(567,138004548878532),(568,8302007727800893153481),(575,954875284611965060),(593,4503229787095005882048728666259588),(594,963883583378350214),(595,1035941177416278150),(596,2231322579063310946018978504687638),(597,1035945575865442438),(600,8302030215556687446044),(604,1013430327178428571),(605,8117436686676624883865),(610,972869339471618183),(611,1130525566757953671),(618,262471398990104467994314973190),(619,1139516820744831124),(621,15053020595190753755202),(623,923326993851793540),(625,932334193106534532),(627,986377388634980484),(628,17282053251296826546188019068156821526),(629,119860593524899),(638,990910129817165977),(641,113643491678315717419524149),(642,12618117929806504517705),(644,6198790622437203173461),(645,11275280424),(648,1139532208941039644),(650,562197980131838572073769046041090108874771),(652,3456759796463128548495021636956875970997960708),(653,8301759998481479745564),(654,128452427041132916653998094),(656,1139534415280054432),(670,9334921795541790883988),(671,136904768757913),(681,123159329702032),(682,36573474445607390108893204),(693,1013431976714698785),(697,12544200349672429617172),(701,16980590685),(703,8560307183028324827285),(712,103366736641765694752874521),(715,1906764406486890619787100750528520),(720,999917878962077846),(723,1108016365787996358),(744,120960709206217),(746,117111478493331),(763,50779349004302458756186153),(768,103366404595866019574505497),(769,103064505213886385210654752),(771,1139534415213011092),(772,6004316231097974687095264643186692),(773,9076798003793396162710),(774,1032478869355459468289500438581),(775,8560239617486827618436),(776,16711876777),(777,8560329682331811217544),(792,13872496536164938457144),(804,93091568025198314727579668),(807,262472608284849956897687650308),(808,255945842735248666623579872223413935090926749535617044),(811,1121517267924459668),(824,93696104744499922289967126),(826,991339),(827,138553498476640),(835,74357239909522245437104278),(845,89465565527763906139070502),(847,8486322015906839584791),(851,1121524414615560345),(852,900803498021822473),(857,129757942677573),(862,93089354384378223936118804),(864,17174910554113994490621983065613084087114950193636715194793988),(869,139104060448981),(872,74960817064825511073480744),(874,2084439384913644601597975004565513860915542125198881136661),(898,37480722203628425615786028),(902,138554371571884),(903,16040648878),(904,9150404799263056273449),(905,1040433780048076967),(907,93696104843582412694151187),(911,1121500773102297238),(914,108313439240333),(916,33551491928950896100589612),(917,13503521126143398363182),(919,16040706222),(923,11437508280944943357974),(927,113643491678315717419753528),(928,12080390196),(929,1121524412534292534),(930,8302007728900270194847),(934,129359564235807841105625138),(974,869299742987010207),(986,7969898751338826875015),(1007,138551350992993),(1008,762599173791374336295316987924),(1012,1040435979809554582),(1013,1135034664614461636),(1014,105015844151461),(1015,22972247214609227875139588),(1016,1751936540138848260),(1017,106113745019025),(1018,1787965337157812228),(1019,35062427851553545898213396),(1020,124824616379946375282081811),(1021,1823994134176776196),(1022,1842008532686258180),(1023,3514711),(1024,2089320948503085798942478038278166),(1025,3383607),(1026,3547445),(1027,124825944559043676800860182),(1028,59489889687644719326815724926044258311),(1029,869295344269394065),(1031,1139531663883485346),(1032,1013428127551529110),(1033,3481873),(1035,126033542186047456325828627),(1036,65894390187793823386845316),(1037,1751958533056086060),(1038,1769972931565568044),(1039,56831149707673279064043743775665086472),(1041,869296994543542434),(1045,3514649),(1046,3547417),(1048,3416349),(1049,136904768676053),(1050,3547421),(1051,869295345141809302),(1052,16712007863),(1053,3514655),(1054,968391031027835033),(1055,1013429776953188487),(1059,1013429776952729733),(1060,3252517),(1061,7121235940555177058457),(1063,3350821),(1066,3252519),(1071,3481897),(1072,3547433),(1074,2515281263158786803703400460992540),(1076,14352044320389790793794),(1077,1819512527466643500),(1078,1842030525603495980),(1083,14942340130748496445506),(1086,2531609),(1087,7969898763983680381063),(1090,2150190453584585897409895756611588),(1091,2548009),(1095,3547447),(1096,27381252195),(1105,1139529467276435661),(1111,3252551),(1116,3481929),(1117,3514697),(1120,136904701452441),(1121,14610298737421724516418),(1122,126035018231867610875183154),(1123,130568490055422470280331314),(1124,80273342496875),(1125,756685010740740136),(1127,11363577188362450542617),(1128,11363739315200122454036),(1130,3514709),(1132,11363577185613537116185),(1134,2393611563733162676467502080507924),(1136,15235195044),(1141,900800198816596040),(1143,954843394345042004),(1146,864771401797632064),(1148,1134987379439861884),(1149,80273342496880),(1150,963850593599782998),(1151,819735405523927094),(1152,1035908187637710950),(1153,2941225),(1155,684626311486185496),(1156,118209782243481),(1160,123314344747336099095494722),(1161,684627416702812184),(1163,8302021240249377882269),(1164,3189150858733424164177580376726053472253952017),(1165,1008886589873487968),(1168,124826092412252981700476978),(1169,810728206269186100),(1170,657604719426961424),(1172,3579060210201176481821),(1175,1067469673342738564),(1180,127006882062505),(1181,3434472669205577010997255577311419464090288134),(1183,1117012568181407864),(1185,3481959),(1191,1013430876867518665),(1192,7268841412844082880644),(1197,1040432131183288470),(1198,9150409303414520447096),(1203,1035907085977919529),(1205,981897982155816976),(1211,84628017489329076144701465),(1217,1032468592268291441402105470996),(1218,8560329705973257527462),(1225,981897982155882520),(1230,106113543307280),(1231,8560329705973257527465),(1237,103669742742809814099181590),(1247,1022571721747150195846537592854),(1254,711649014467035166),(1264,933433389199311043900706537479),(1266,1022566885453503851782761398294),(1268,2454463747326441678224943078383636),(1272,11437526309087281061919),(1273,129661131472793214655168520),(1274,19275915537287626663686616996913905672),(1277,16980336797),(1279,117110136447123),(1281,17115595513202265719068957569800413204),(1283,19608019702233996569353263451172159508),(1285,2353014557480190524965911041089556),(1287,99517144924307),(1288,886400735498763035597200875593),(1290,693273021577830176428195479560),(1298,8486403092793753395252),(1305,7416478427374018568343),(1319,16711999704),(1324,136903493345433),(1325,122407650373614628820762655),(1337,126455917699124),(1344,981897982156210240),(1348,136902688039065),(1349,4706053878899433496267874852995204),(1350,136903694672041),(1351,12618117933655130808342),(1353,7859263343234412232836),(1355,2352974934330993490893130210467860),(1356,8301940144665598804025),(1358,76473782476094126723580058),(1359,12148162693),(1360,136904701649097),(1362,262468981064678267941168398340),(1364,103366958043230825345597513),(1366,9076798002144061571207),(1378,981901280825409620),(1385,981902380337037398),(1391,1008926177124515936),(1400,89466598545432033873960968),(1402,9150454357554480742416),(1404,477901076967092444546320302204),(1408,2064505),(1409,19275915527383199544317861489042161672),(1410,103367511432038939215175702),(1411,1866199586675050582155596822380552),(1413,255044967753976253774043537433),(1414,26599504225741491178561561),(1415,8301940149613870915734),(1417,75264709078018909728735384),(1418,3383639),(1420,2089320948503085798949074168365064),(1421,2547993),(1422,19607897943394122334570776875350802452),(1423,2393542236369772647757286555721750),(1424,3456759796463128548495021526289922327622762500),(1425,693272719272588296476533399572),(1426,2810137),(1427,8302007716801951219860),(1428,972865490711134341),(1429,56830784658964547859598668365763633174),(1430,2231322579062941979623303044972566),(1431,93694961032856553415680031),(1432,102762974726247580644745236),(1433,17282053251296826546201529867038933014),(1434,136904701649049),(1435,103366367693365725098336287),(1436,945894392933638166542572634174),(1437,762606125262424593148619759641),(1438,113945612209534162084184086),(1439,9297884160865784561694),(1440,8302007698110253547656),(1442,7969862721992052097160),(1443,977365239832772680),(1444,977347096280104984),(1445,279805581965369834053789073430),(1446,136905708208297),(1447,9150310206077084893214),(1448,869283249036984350),(1449,65287639638491247896166430),(1450,16980590765),(1451,36573474423088291454156820),(1452,136903694819497),(1453,136904701575369),(1454,103669742931986839857840166),(1455,1121531562716569801),(1456,3416405),(1458,1049444274347180072),(1459,1049449224297447448),(1460,1049422284114690072),(1461,1062973770363863209),(1462,954862087519248519),(1463,8006598580850152505374),(1464,7121168378863580069916),(1465,16577372308),(1467,9150274193224595308596),(1468,12148162729),(1469,689132664120836148),(1470,262470492037476332793191841836),(1471,103366958002694580072947734),(1472,16711876791),(1473,12147990675),(1474,287233222348656069942127542292),(1475,3088693),(1476,12148162581),(1478,9335025395928627650708),(1479,16711868629),(1480,3416373),(1481,1116972980930379896),(1482,93090424349583742737989661),(1483,19275591001400993670928681107156402196),(1484,1785062519713513864012229450694676),(1485,6641553030194527731764),(1486,7895931627206777421888),(1487,725165861937872960),(1488,17281748995341499459303909360840900616),(1489,725165861937872926),(1490,127554691555464),(1491,3088725),(1492,7969930301278451712136),(1493,8302007728899599098006),(1494,3383655),(1495,16643981377),(1496,2150098843603716468584700197396484),(1497,7859209291242790887558),(1498,139104999973021),(1499,16980566236),(1500,968358042658701342),(1501,9261373529272213880982),(1502,12282405012),(1503,93696104843579114092019731),(1504,106114684526745),(1505,972894631594893460),(1507,1044959372391325892),(1508,7969808679346279424133),(1510,1044959372659728548),(1511,1121531562716471497),(1512,93091568128783305247465492),(1513,2474746158743703565119202219507734),(1514,10201341976),(1515,7969961813278951940243),(1516,93696104730989123407650835),(1517,12282405037),(1519,100617461989524),(1520,12953444519),(1521,12618009843965539008582),(1522,2793801),(1523,93696104730989123407880230),(1524,1396151622304178214),(1525,8191210140077483212833),(1526,16577372329),(1527,84931392655893696445202454),(1528,262470492037476336092465086468),(1529,9076667379610442522774),(1530,16845807764),(1531,127558517030949),(1532,609136625549358428175966994566),(1533,102762273731957281459183645),(1534,16712007911),(1535,16712057063),(1536,117656133574742),(1537,103366625961301253502320695),(1538,105561505669184),(1539,841837009926003066741935742996),(1540,157906306158329487247986210662206088093716),(1541,11474298200596664598550),(1542,93694961032856003525468185),(1543,103669742715787666243502102),(1544,36573843389496063554945046),(1545,106114684543133),(1546,810733700538114069),(1547,56498437090246746967971529794016018452),(1548,9076667379610442653856),(1549,106114617499808),(1550,693273020434064477219409018897),(1551,12282405028),(1554,16980345019),(1555,812120101089475198925517692953),(1556,3481969),(1557,7379400237759766667285),(1558,900799093062967305),(1559,864791196093325337),(1560,93090424309049696622772249),(1561,12282404885),(1562,2695449),(1563,99438428704291852191825940),(1565,756683907134595081),(1566,1139538264241578148),(1567,767553956484439344097144332313),(1568,2793753),(1569,11437233557518174904345),(1570,16912449633),(1571,2810165),(1572,2433305),(1573,215427259092119380839597547540),(1574,1785067471473744751977227037753366),(1575,465545827166514644037136952800634645184599),(1576,19275672138467955724196192034754838548),(1577,136353804632183),(1578,864791195288018969),(1580,14362091606),(1581,12885696576),(1582,1572961),(1583,93696104703966975753502742),(1584,1044959372659425413),(1585,65289669037080275546341511),(1586,99437395542479395497361416),(1587,990910679572783237),(1588,1013430876733325513),(1589,963862685744357416),(1590,63475173286816934754680979),(1591,127558852575396),(1592,16712122599),(1593,139102986346644),(1594,109957673000977),(1595,130870573684138420438614038),(1596,1108009767241474203),(1597,8301940149613870915732),(1598,99517748904069),(1599,93998262389909286474366996),(1600,1121531562716569753),(1601,217903744076384856869003640863),(1602,812122821762932697843544301585),(1603,136905708282009),(1604,18777130473263230519975806581998821396),(1605,732894658104826098746225115161),(1606,16711876809),(1607,16711950537),(1609,14093843957549911228478),(1610,1121518367436087431),(1611,59489240650537402473281080076882337830),(1612,108203214782563847118676038),(1613,693273020434010430175254290440),(1615,12214837302),(1616,9150409318807683252344),(1617,6715317451105014849557),(1618,139100369068205),(1619,841837009925958029095454613524),(1620,16980345005),(1621,1139548160316055730),(1622,139104932790453),(1623,7822122132367738052740),(1624,16711950551),(1625,9076798001593970114583),(1626,767558489734897463723628347399),(1627,16644022392),(1630,16913465464),(1631,12282404997),(1632,123708011692189),(1633,1121500773102297223),(1634,99517748977817),(1635,9298122900031526633561),(1636,138555109671032),(1637,900799095143538729),(1638,990910679573217413),(1639,1139534415213011140),(1640,136903694934217),(1642,1107994922022486151),(1643,136905708282069),(1644,136904701427878),(1645,103064763441275221303656456),(1646,74357239914028594649227462),(1647,74959341208183481526050880),(1648,123708011692191),(1649,9335065928325274050708),(1650,819742001116930071),(1651,9150553421901131186296),(1652,108203214755541698256355366),(1653,9076811514592278274246),(1654,614085362838499057492575682680),(1655,93698798207825464135139350),(1656,71952842199210164903807937833893027878),(1657,2810153),(1658,7969808689242353901701),(1659,103367511405016791560478742),(1660,129757540024389),(1661,999917878961578119),(1662,12080619572),(1664,1121531560031207488),(1665,10201079832),(1666,2040039),(1667,1116958685332824105),(1668,1108016912255041711),(1669,9335178524909135634567),(1670,959382182840967316),(1671,113945538557683450266664980),(1673,7969930299079226622021),(1674,16644571256),(1675,609134509597110200597730304150),(1676,8523251546600475107475),(1677,12214804534),(1678,1044942877837525140),(1679,108203214755541699262603271),(1680,963880278937100359),(1681,76472859994752709356101780),(1682,41211057931422660685249863994376003623),(1683,12953321535),(1684,79169199677481),(1689,12885893184),(1690,963870386419851397),(1691,12214345782),(1692,113944505377854945593819144),(1693,105556404936721),(1694,864770297587703849),(1695,16644571200),(1696,900803498022150168),(1697,20106967047813607907177487843408920584),(1698,16912769145),(1700,136904298651801),(1701,1482915),(1703,16980345011),(1704,1134986279256465449),(1705,9335065929974743187604),(1706,12080586804),(1707,1139531664151838868),(1710,1013430876934242399),(1711,812120101089506725772310945817),(1712,16980345043),(1713,129757875830948),(1715,968378385771700374),(1716,128452205509049651562856456),(1717,84930876002923001273434120),(1718,17281748935912820717339926705188536328),(1719,999917878962077719),(1721,106115154444463),(1723,886400735277397600362400391175),(1724,869283249305419806),(1725,16040706225),(1726,732891939128536614101445804040),(1727,9335183041156771053688),(1728,217894373905014535678849130504),(1729,84930876002919152781393928),(1730,732891937394506637977682247687),(1731,2941239),(1732,1785005566613209172068741805162504),(1733,17281748935912820717348933904443293704),(1734,262470492037476332793527459884),(1735,108202698242201285109932073),(1736,119860593524848),(1737,1121515611743748120),(1738,8560262142083443769477),(1739,15237289858851003482134),(1740,7969952822025031950483),(1741,8191327264457543311495),(1742,12550840489),(1743,7895918079571503816727),(1744,93997819650028871591690248),(1745,102763306749625409193877529),(1746,19275591001400993670946697155134767124),(1747,92363339276341),(1748,8302034753247350349981),(1749,9187528005079620517959),(1750,981886983952621719),(1751,693273020434118520415205924886),(1752,16711868569),(1753,8302034751047723458720),(1754,8302007724501753921695),(1755,1108016365720494249),(1756,11274821672),(1757,16644374568),(1758,1906764406487444022121956890583060),(1759,63778253305456582278062212),(1760,1139548159779528865),(1761,4300366066397728973297321344311428),(1762,35893456252259126297394106196317880464),(1763,106115154313375),(1764,136905708208329),(1765,4990042280206309504225034221305990),(1766,972864940955279495),(1768,15033761832),(1769,972865490711117959),(1770,135805256892580),(1771,8376927351593283010995480424947750),(1772,756671264898752552),(1773,12618036870511105581135),(1774,1121489227089215624),(1775,136900472782888),(1776,139105000038565),(1777,1040435979809603750),(1778,117110136520837),(1779,9076770979996407218326),(1780,103366958029716727928627222),(1781,589329584920792348176835461254),(1782,74357424264358147099312296),(1783,609123930057148854216512536616),(1784,4990022473165680938140083596443780),(1785,19608344260406572436277187413438677014),(1786,16712122569),(1787,136903493492919),(1788,1835073),(1789,287230502265566441726428758036),(1790,1121531562716569813),(1791,16980476131),(1792,126039777491838627939500082),(1793,139104060408019),(1794,66498889792906709446082693),(1795,139103322153165),(1796,262470492037476332790507159556),(1799,126451958227017),(1800,113643491687322916674248729),(1801,1022566885453503855081363529753),(1802,9335047858390890127381),(1803,693273020434118519865450110998),(1804,7646760607675248525644175455338518),(1805,999917878961954963),(1806,136904768397481),(1807,1906761930002459846718472539512863),(1808,10201538584),(1809,20106967047813607907177487843408920596),(1810,139104060407987),(1811,16712122537),(1812,16711606441),(1813,26599504225741491111436313),(1814,4300366067002634613973448747712537),(1815,136904768659657),(1816,711654505246302225),(1817,74356907868128918665355417),(1819,12282405033),(1820,1117009261793714201),(1821,954848886466486293),(1822,1139538264241643693),(1823,8302025743298779947161),(1824,106115624067225),(1825,8781690621112601616550),(1826,693273020434064477219409002513),(1827,136904768659609),(1828,9335065929424987136153),(1829,128452722261108885795127334),(1830,93998336402091954316001318),(1831,8744747577974843482260),(1832,136904298537113),(1833,5030592243528567645568295047970964),(1834,103367511432038389324652566),(1836,19608019702233996569353263451574837268),(1837,19608019702233996569393809042360705044),(1839,17614096571487847391846150224063021060),(1840,65289816597521516652134553),(1841,11437373172956055117849),(1842,12617969311018800898073),(1843,7646755650474334818982092440109076),(1845,972865490711109768),(1846,93997819650032720083730440),(1847,767558491468922935149192454185),(1848,17115595451297405072822095441796710408),(1849,693273020434019437374643249160),(1850,693273021504043199033845661704),(1851,130869466852455905547681800),(1852,886400735498763035596462563379),(1853,1062179152141161841785389129750),(1854,11437733457627709693977),(1855,15100870713),(1856,819750800968704151),(1857,9335065929974877429893),(1858,1107989974220185766),(1859,16712007769),(1860,16577372324),(1861,28317776252625949069271216343367043711735101964292),(1862,32702415023542671729326757736682564768141433520132),(1863,693273021577960781367145029640),(1864,262472003526792244403747471364),(1866,762606126184793325330426667033),(1867,17613609726801645310645872814238875652),(1868,15089828501747556081668),(1869,5030594721826793206153853552230545),(1870,28317776252625949069271217250282800885585921851398),(1871,544755278848768290661585780868),(1873,139104060448925),(1874,119989097627488584571437060),(1875,693273021577830168731614085127),(1880,49187399129987718734583325122975825926),(1881,7822243745500931227794),(1883,693273020434064473370916978695),(1886,12952412193),(1890,9261310487124506099878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac16486610099 0x13540f5804e8057 0x213c45781050226 0x1dcc26d88c310ca) (w 0x218400281f502ba 0x22ec4958b15126a 0x2d842b885fd1266 0x1d942ac8631125a)) (q (w 0x13e164804d0b62 0xc74054835f1095 0x7fc1cf81cb0072 0x26f452a8d4b0976) (w 0x2cfc02784ed0c4e 0x1f244cc8a8713be 0x24164815d000a 0x15c430a80b901fe))) (q (q (w 0x18c44968b610056 0x1d942ac80d307b2 0xb24026865d0b62 0xe6164804d0cc2) (w 0xd943148cc5136d 0x2644526840f15ee 0x2d8401585710072 0xf64318892d1256)) (q (w 0x1dcc3b2855901a6 0xb240ae80050b62 0x95c4ba402b8012 0x26ca01ccb51131a) (w 0x2af2027c25904ce 0x6c42f8814516fe 0x211430480650376 0x2efc17e88090fe2)))) (q (q (q (w 0x223c4308b15175a 0xa9431889351256 0x2b943308b3f07b2 0x2e43e485f71332) (w 0x1dcc2ac80ff0056 0x7d40ae804d0b62 0x2600482c9000a 0x17da015c0111245)) (q (w 0x2432987c9004e 0xb240ae804d000a 0x13542bb40058faa 0x4400d88fe8013) (w 0x23e2026c83f004f 0x20fc00880b98036 0x2402069c54b0a8e 0x396008801b002e))) (q (q (w 0x39e54182491371 0x3842074c1bf01d9 0x2604076c1111a1e 0x278208cc765147a) (w 0x3340aec367079e 0x26cc12b899a831f 0x5c01541c59af2 0x9d41cd402b8036)) (q (w 0x45402741c784f2 0x6c46541cb9736 0x93c5b841e78022 0x11546ce882283d7) (w 0x113c218882283df 0x15640c7424388aa 0x1242ca418f8b62 0xa3c37f8d1c8093))))) (q (q (q (q (w 0xb363798c6e8527 0x2e600880170171 0x21aa136c5f104d9 0x292216ac4050816) (w 0x1652179c98d0222 0xacc17742fb8912 0x26540888a508567 0x25cc08a897c85fb)) (q (w 0x58417d430d982a 0x2e8c28d89b285f7 0x6400789cc862b 0x20fc04688ca863b) (w 0xc9e2f8868f0366 0xca6485806513e5 0x1dcc3b281550ca1 0x53c70b432f8b62))) (q (q (w 0x7ac12289c8869b 0xd5e12b89c6848b 0xf9c0a7821d1c45 0xb43f743a58ee6) (w 0x10f421d830687b3 0x105e130824287e7 0x3b221dc50d0151 0x45c06840ed8eca)) (q (w 0x5541ed8c1081a3 0x117e0168380887b 0x4400d80170039 0x12ee651897e8923) (w 0x13564dc810b1329 0x220e4c1c903f1 0x1d942ac8483048e 0x3a2004c61b0b62)))) (q (q (q (w 0x117c1c740e986d6 0x1c6c055445f8aee 0x79a021c0430e32 0x5c01340ab802e) (w 0x79e2188306804f 0x1be44ad875f133d 0x13be002850a89b3 0x752197c3db065d)) (q (w 0xd5c53144f581fe 0x5541ed8e2286af 0x25e40f744f786ae 0x13ee5de8a6289f3) (w 0x20b45b08b15065d 0x18c449a892d1256 0xe841ed80c5065f 0xe471b84f68a2f))) (q (q (w 0x16c43b987650436 0x146e4f581ee89ef 0x146a2fbc275183d 0x13d428dc4f71c6e) (w 0x145c27787d30cc2 0x198427a84f709f2 0xcba27bc4ef0fa6 0x13dc699432f87b6)) (q (w 0x3fc188830c89ef 0x145e52484f98ada 0x145c19782431475 0x25f452a89c504ae) (w 0x28fc4f38a49147a 0x13bc3c7858b09ee 0x1f24330864d0fa6 0x13d627a84ee865f)))))) (q (q (q (q (q (w 0x13d427787d30a35 0x145e71b897e89ef 0x1e9c18388231ae5 0x2c0414387b30a37) (w 0x1f4430a8a6b0bee 0x13dc28b814f1bf6 0x13d427785b10eca 0x10f471044f5865e)) (q (w 0xcbe699832f09ea 0x355227ac2570485 0x208c178432f865e 0x13de1478d9d0dfe) (w 0x115428bc35d0f39 0x10d40f345ff9c82 0xcbc13382f683cf 0x18266a581ee865f))) (q (q (w 0x355469984ef065e 0x13be2f8887e865f 0x11b42bb80210979 0x1a3e2368e5e8043) (w 0x1be65318c7b14b9 0x12242ca80470979 0x24cc45d892b162a 0x24b45b080208ebf)) (q (w 0x10ca010c9331176 0x1c3c6db44339122 0xaa3e0c78b1272 0xcba3e1c6650cd6) (w 0x282427a432f8faa 0x1ecc225480994fa 0xae44ad82070eb6 0x20560b787d51012)))) (q (q (q (w 0x15dc364804b01a1 0x22d45b08bad137e 0x121c29984b7116e 0x2b8412888150d26) (w 0x6343e887bb13b6 0x16c43b987650ab2 0x1984329864d065e 0x4444ca40d18c2a)) (q (w 0x24b47088994902b 0x1f4440a857716c2 0x16c43b987650ab2 0x17fc52b4821865e) (w 0x271c53182510faa 0x2084068882f93d6 0x2a0a068c6610ca6 0x210615c8821840e))) (q (q (w 0x2102425c4871012 0x2082420c16f0fa2 0x210440486c90536 0x276c570816f1096) (w 0x1f4433086530ee6 0x13d44ba48098f76 0x202408c8979131a 0x3b4330865306fe)) (q (w 0x18c41f088cd175a 0x15c45b0892d065e 0x16c43b2855901a2 0x9442ff41198ee6) (w 0x298c4bf8a571013 0xf8408c89eb138e 0x15c45b0892d0c62 0x1d942ac80d101da))))) (q (q (q (q (w 0x194c19785b10ee6 0xc540d840d18cc2 0x2ae208cc0ff022a 0x2b840b78251161e) (w 0x198432987d113b6 0x13d44c040d181a2 0x20864bc897507c3 0x15dc5b0892d1c22)) (q (w 0x15643ea87d1102a 0xcbc2d887730eca 0x3842420c0d10cc2 0xbcc4c68577174e) (w 0x344420837f0eca 0xcbc2d887730ab2 0x6c2068cd1b0ca6 0x58c27884c100ca))) (q (q (w 0x7341938a270ebe 0x18544d081c903f2 0x15dc2b880ff022a 0x24cc5b08b151176) (w 0x5bc128892d1256 0x287c51689c30c62 0x34402d809b0a12 0x16c43b987650ab2)) (q (w 0x194c326832f000a 0x2a0a02dc6590cc2 0x1f543e88a1309ea 0x58e3e889da81a3) (w 0x2ae2068c0d10cc2 0x344142416f8fa2 0x1984329882f0ca6 0x7364bc83e081a3)))) (q (q (q (w 0x9401687e10219 0x1d941f386511d32 0x15bc19785b10ee6 0x197432c84f309b6) (w 0x24d4402882d08b2 0x24ac58a892d16c2 0xcbc2d887731c22 0x434410898c821b)) (q (w 0x194c27988650faa 0x116432e86590cc2 0xc9e3e480d100b6 0x194c4c687d50399) (w 0xc9c076866112ea 0x15643b985b1065e 0x1f2443241cd81a2 0x25fc076810d09e6))) (q (q (w 0x1dcc2ac80d1039a 0x1964329832f0b62 0x16e02d84590cba 0x287c1288dc71441) (w 0x142451689c30faa 0x14329866100b6 0x34615d858e80b7 0x342076c43310c9)) (q (w 0x1f4c57040d1890e 0x99c5098242821b 0xc720e6c7d106e2 0x81e00a8277040e) (w 0x81c15dc4f513b5 0x5145418995029e 0x30441f38994863b 0x7343ea87d1063a))))))) (q (q (q (q (q (q (w 0x346c17b805b065e 0x10ca02dc0050a16 0x736236868f0ffa 0x10ea18ec3151ca5) (w 0x3e472781ff001e 0x2af41658ea30bfe 0x9b44d689cf14ea 0x264a07cc315063a)) (q (w 0x19ac33281fd0a1a 0x266427c86411d46 0x26344ba8981061a 0x3e607f856d01f2) (w 0xe147028e4f1d3d 0x17c41258ea30c82 0x13c426d41fd849e 0x1a3c01084b70ffa))) (q (q (w 0xf62010c9331176 0x92e2bb838f09e6 0x92c08a80f91469 0x143c7858b0042) (w 0xe84062815d06fe 0x1f544f88b61100a 0x19643e987d10f92 0x1c5c49685590cba)) (q (w 0xeb42c681451cc6 0x1dcc1b383cf0f7e 0x16c2818935111e 0x8619787650b62) (w 0x270c51c81fd1459 0x289c4d08a830a12 0x1a3c07f811501f2 0x51401085710aea)))) (q (q (q (w 0x1efc38b83ad1cc6 0x1e3c2c586590cba 0xf3c1bf80050ee6 0x3142ac815d06ce) (w 0x27c44968b610742 0x16c42818935111e 0x1f5402d832f0eca 0x863e987d10f92)) (q (w 0x19426084f101d9 0x1dcc0c7856f0232 0x1f2449988bb06ce 0x242438505028a) (w 0x2c54601892d16c2 0x56c2ac815d1256 0x3141e780211822 0x223c4f887d30742))) (q (q (w 0x1d942d88503126a 0x15dc4ca805b065e 0x1dcc2828487039a 0x3142ac815d06ce) (w 0x1f444968b610742 0x24ac58a8c03087a 0x56c2d887650a06 0xcbc1e780211822)) (q (w 0x45407c400980b6 0x162c12580ed86fe 0xe8406283670ab2 0x1e3c0048a3516c2) (w 0x24b42ac815d000a 0x24d444789f1100a 0x1f4c3e887c90faa 0x16c43b28503087a))))) (q (q (q (q (w 0x84608815b028a 0x2602d832f079e 0x15d421780ed1469 0x30440a280090ae2) (w 0x1f4c010843d1806 0x27c43ea87c90fa2 0x24ac4478b61162a 0x5740628935125a)) (q (w 0xe841e783670a06 0x15642c5832f00b6 0x16c43b987650f1e 0x90a002c675000a) (w 0x2f7c4f3400984b2 0x1c045af402184ea 0x26ec085899680b7 0x3e62f78b5881db))) (q (q (w 0x5764d9810b1319 0x390c1de83430e1d 0x63e15c84d912b6 0x7f64cd810b12e9) (w 0x15da125c4f310c9 0x2ff2136cb610d1e 0xa2c61e431d8dee 0x15242a6893e864f)) (q (w 0x15dc6208b22865f 0x2d7430043d98ab2 0x10ce335893e87c3 0x2d8441587ff0ca1) (w 0x6ba21dc889111a 0xc1a21ecd9d1046 0x30f418344b78e36 0xbc419a8d9d11c2)))) (q (q (q (w 0x25437f833585de 0x1b4415944d9851e 0xddc01f8461060e 0x23841cb86af187a) (w 0x285c1648d9d073e 0x23e2159c6ff051e 0xcd2278c08b0106 0xbba19ac28f174a)) (q (w 0x223c67742ef8536 0x141673b88e289f3 0x24ba284cbf51769 0xfe35786ad007e) (w 0x142e3a887550736 0x15be24782ab09d1 0x18c63b4861f18a1 0x1b463d9874f0f29))) (q (q (w 0x8ec4a58b831249 0x9f4177475f8462 0x15dc011828c85df 0x1f860a18aea851b) (w 0x1cda410c0250aed 0x36a2417c8251006 0x251459c48418c82 0x163c46f87ff1286)) (q (w 0x1c9e246865d0e4e 0x2b82425c005196d 0x2b82427c787190e 0x213c53548518fca) (w 0x2166714897e90a7 0x37ea431c7cb10a5 0x3bc15748658cc2 0x2ef454f87b30276)))))) (q (q (q (q (q (w 0xabe143841706e6 0x29b2433c7d91509 0x1e52437c0051c6e 0x21c637e828f0a16) (w 0x38a4531887381f2 0x2bea437c56d10de 0x21e600288758fae 0x1f5c535487f9c52)) (q (w 0x21be437887f112b 0x33da43fc005175d 0x1dc0cd8825162a 0x185443248978b66) (w 0x6fc05a8e0890cb 0x824105806f00ce 0x189c416809d0336 0x2c146fd88e30c36))) (q (q (w 0x3143c0842b0cc2 0x2d60aa85b30742 0x25bc44b82b31575 0x984134815501da) (w 0x7bc4cb821b169e 0x2bfc43f8a85087a 0x285c43787811096 0xfa0dfc00515c6)) (q (w 0x6fa104c1d511c2 0x2bf20dfc00510ea 0x1c042fc420b8fb2 0x2af43e58ab89097) (w 0x225e3e58ae090df 0x15b4438489995ca 0x22762fa8b589137 0x6fc44d87011c39)))) (q (q (q (w 0x226e3e68afc837f 0x33f452a489f8fae 0x39e41d648a1837e 0x238c46f888f1286) (w 0xaa452c78116fe 0x1e72015c62f0c7a 0x229e3d8844f0e36 0x10ac59c48a984ae)) (q (w 0x251445489c50cc2 0x180446f87ff1286 0x323c29f8a2512fa 0x16ac53987d71492) (w 0x1e543cd8a4b0e9e 0x28ec3ec8a3d063a 0x228452886fd1072 0x15640df8a5313ce))) (q (q (w 0x1ac0cf41bf800a 0x134c28f84aa9143 0x10ec73144ab899e 0x197434748ab82aa) (w 0x20ac46a8650915b 0x194643d8883162a 0x22c60aa88af919e 0xa4423c86130955)) (q (w 0x25437f895d02e6 0xa4423c8dd48957 0x22fe66a84629167 0xfe2465c29b075d) (w 0xfe63918487137e 0x1bcc1d782ef11b1 0x2a9c3b6843b0ca2 0xbbe1b383cd0222))))) (q (q (q (q (w 0x22be088876d115d 0x2114141802d0519 0x24e4575428d9036 0x19434784bc9037) (w 0x239666c8ada908b 0x180a474c76d1b49 0x26ec4b78bfb0a82 0x180e10d825904c6)) (q (w 0x2b8a479c0051979 0x8944b749278fc6 0x8144478c0c925f 0x15d446e8c5111ae) (w 0x53c088876d0ab2 0x5543c088ae840b 0x24de71488f2915f 0x24e63be878114c9))) (q (q (w 0x23cc3e78e511301 0x24f47288998927b 0x1db4458493d91e6 0xcb414648b18222) (w 0x104c46c8e63075e 0x22c4328843b0812 0x295c3c0836702aa 0x24dc0628c2f0f9e)) (q (w 0x1db41bf82c90ab2 0xa360df893d0222 0x36f447684f3047d 0x11144368c5107b2) (w 0x101421d8e63083a 0x554457840d0816 0xf7c7148a6f0f02 0x4441468aab150e)))) (q (q (q (w 0x1db42ac8673127a 0x214211fc8f3037e 0x29ea146c23f0fce 0xa3611f828d180a) (w 0x2a1c11f87db15c9 0x1bdc574423f851a 0xb6c29f8898851b 0x184216dc8f30dfa)) (q (w 0x1f3416d441d9692 0x1bde0e2844e85b7 0xeb420a841b0856 0x5541e6843b115e) (w 0x38a40628c9f06ce 0x444479823f0eda 0xb6e3bc81bf05b6 0x214653180f914b9))) (q (q (w 0x22be20d821b089d 0x2b9216dc7cd05b5 0x266472888ed988a 0x25da49bc2db11e6) (w 0x38a45378e63115e 0x24f646b888f105a 0xf3413e86511861 0x29bc6ea836702aa)) (q (w 0x11a437e8e290f2a 0x1db42ac893d0aee 0xb6c55588f3047e 0x6fc49b81110ef2) (w 0x123c2468e08847f 0x23cc002841c85b7 0x8fc2d985af0b5a 0x2c8401184bc847f)))))))) (q (q (q (q (q (q (q (w 0x102c202888f1172 0x15dc47488d711a6 0xf241b3876d1732 0x2e445b0845e880b) (w 0x18745f8445f8eda 0x117c2bb85750006 0xa0a30ec76d16c2 0x102e1c6838f0816)) (q (w 0x292479c617048d 0x15dc2ba8595005a 0x2d843ff8b95071e 0xeb4444888d1722) (w 0x2961b3876d0ab2 0x67a49bc9ab1609 0x54c41388db0092 0x206e240881a8093))) (q (q (w 0x24f6317863d127d 0x99c2ff866113b9 0x25de4cb8a17150a 0x1a446da862f127d) (w 0x26a655d8b49070a 0x26ae155848f1899 0x19c61b383c90ce1 0x2b8c55d8b490709)) (q (w 0x36d4332893e9397 0x27b612785fe93c3 0x1e0432c84210149 0x14bc10c40a58792) (w 0x265c12889a88a5f 0x4544dd49a995c6 0x26a44e589e093e3 0x265c1288abb1692)))) (q (q (q (w 0xd6440749a995c6 0x7da4f9cbc113c3 0xb6c59c41f783d2 0xb41668aeb0e46) (w 0x2bec0fb839104fa 0x15dc279861b08d2 0x26ec08a80e91bf6 0x2a9c3b6855913e6)) (q (w 0x27421581bf06ce 0x236c5b088e3100a 0x1ffc4a288df1286 0x90c536815f160a) (w 0x99c3bc85ff13ba 0x25dc5428a17132e 0x1411f8ae310fe 0x19044f88dfa85b7))) (q (q (w 0x29b40af82db0c2a 0x99c2ff89dd0486 0x2b8c43f8a8512ee 0x285c11f81bf0eda) (w 0x2bea16dc005132e 0x1954478867f0a8a 0x18844ee896f16c2 0x86c127826317f6)) (q (w 0x156400482431376 0x21d416d4009942e 0x198472d42db800a 0x197c12545458ef2) (w 0x11bc3d745ff8cb6 0x233a237c71908e6 0x24dc22288e3100a 0xf7c0888dbd1caa))))) (q (q (q (q (w 0x11160aa83670f02 0x19c03780770fdd 0x3a45b0819b0aee 0x189c47188db105a) (w 0x15643bc8dfb1caa 0x19e0a781110eda 0x26ec16d8aa7037e 0x86c1d1896f082e)) (q (w 0x13d44ee86610486 0x1443f8a85142e 0x11ce3d287b280df 0x24fa32dc411119d) (w 0x152c2a3865f88e6 0x15b434886930bf6 0x95c326818d0b16 0x106c22847ef95c6))) (q (q (w 0x223c4b78e6306c2 0x15d44dd88d7045a 0x1fbc30a864118a2 0x4443b6855904ae) (w 0x1fbe1e6815515c6 0x17fc74d892f07b1 0x162c2b681e104c2 0x1934571818d154e)) (q (w 0x196c43543d98c2a 0x296c21184271722 0x385c3138b1f104e 0x8141ec89bb043a) (w 0x1ea43b687ef13ba 0xf340aa8111154e 0xbfe18782fe840b 0x236419681e907de)))) (q (q (q (w 0x223c40283af119e 0x395446e893711c6 0x5541e682051b7a 0x1bc5368c5306ce) (w 0x1ea43b6858b15c6 0x6fc16d8111047e 0x21d4002887f150a 0x18544fa406f800a)) (q (w 0xb6e0aa80a483d3 0x26521ecc7a10d1d 0x17cc56d4423909e 0x2654213c31d0f36) (w 0x1ffc2ca8b7f1b56 0x15642c58671111a 0x4442118a6b0ef2 0x14ec0f481c88bff))) (q (q (w 0x246c4b289b313aa 0x22c041808f0be6 0xc5408c81b500ca 0x265408a80ff0eda) (w 0x5140b080cd09b6 0x19840fa85590bfe 0x108c53586590cba 0x1bc0df81110ca6)) (q (w 0x238c44786708107 0x20c34782fb02c2 0x7d408387790ab2 0x108c53586590cba) (w 0x1bc0df81110ca6 0x25cc42089748107 0x227455c408f85e6 0x140418b49011e)))))) (q (q (q (q (q (w 0x444037823f06fe 0x194c32681bf022a 0x352456d40838cc2 0x17cc34a408f94ca) (w 0x20e3ec80828393 0x6d40f4c5f315c1 0x265408a80ff062a 0x108449b814502be)) (q (w 0x108c53583670792 0x6fc088877900de 0x2992041c7d90106 0x20a17dc31d1c52) (w 0x1a3c20240838fb6 0x56c2c6831583ea 0x197432c80a502c2 0x8fc3d481bf0ab2))) (q (q (w 0x109a202c1f50106 0x1afc5f4453b851a 0x223c4a288c50f8e 0x238c46d87ff0f42) (w 0x121c3938c03062a 0x24dc0b0815b0a76 0xf242108ab9080a 0x63444e885306ce)) (q (w 0x1bc0df876d0ab2 0x29aa18ac0830ef2 0xf260378423080a 0xa34202c83914d5) (w 0x8bc125428d80de 0x2d840ce82230aee 0x2e1447188db105a 0xf7c3b6855916fe)))) (q (q (q (w 0xab43a4840a8847 0x1cc3fd884d10ae 0x20145d688b9097a 0x15dc46b88cd11a6) (w 0x54c1ef876d0d1e 0xa3424384230292 0x1ea40df82c90ab2 0x8fc55180830ef2)) (q (w 0xb6c1e486590cba 0x20c3d481bf0792 0xfaa146c23f1546 0x1db447481bd08da) (w 0xab618a8994837b 0x111418ace2914d5 0x1bc0df828d055a 0x2b8402d8ab8851b))) (q (q (w 0x111202dca6b0f0e 0xa34156805b05b6 0x2a8c04187a9037e 0x20e3ed823f00de) (w 0x20a11fc7011071 0x394453140838fb2 0xa3642c8e270f0e 0xa34156ce291129)) (q (w 0x23141ec8570851b 0x1c9c06686bf1222 0x320c21582ab1672 0x194c1b387810eda) (w 0x237c4a188db16c2 0x15645f187ff128a 0x2a0a16dc107090e 0x27cc54143c993da))))) (q (q (q (q (w 0x57c16d88dd0c2a 0x7d43b683c913b6 0x1e043eb8a130ca6 0x1f5c4dc828d037e) (w 0xb6e24381bf1252 0xb6c1e4c7d715d1 0x2ae216dcbd5063a 0x102e44e83df8fae)) (q (w 0x2f52211c79d089d 0x107216dc2db0816 0x3a4136453b8f1e 0x1c9c47188db0c36) (w 0x10ac59b8b850ade 0x22a44ba826d82be 0x25cc1868e270e9e 0x6fc3b6837f0ab2))) (q (q (w 0x121c4bc878103ea 0x208a2ffc31d131e 0x9845da84550f4e 0x26044c685ff0c4f) (w 0xa3416d853b12f2 0x45413689d48bff 0x14fc50289b313da 0x6fc3b685590dfa)) (q (w 0x9b6243878103ea 0x29ec2f98b650f35 0x17fc3c782c904da 0x9b614682db0a76) (w 0x237c38a8c290e69 0x2cdc2a187230f62 0x27544b28ae10f4e 0x121c4f686271046)))) (q (q (q (w 0x189e5e08361068e 0x321c32dc74f1769 0x29ea313c627140a 0x14ec13686271ca2) (w 0x9b62ff828d05b6 0xb6c13686fd084d 0x9f46ee426d8bfe 0x67c46c829b00ca)) (q (w 0x223c4168805075e 0x4442ac859311c6 0xa361e6815506ce 0x304c16dc517089d) (w 0x194c14645178492 0x1012313c77d0bff 0x162c49487d71b56 0x269411f89ac8ce3))) (q (q (w 0x271c11f89ce8d7f 0x145c10389ea8fdf 0x81e0a2814f0fde 0x1d3c3cb884b0f29) (w 0x81c46e86150f66 0x162c2b686710d7e 0x19cc088818d0eda 0x8fc53a42078ca6)) (q (w 0x189c3be820714ae 0xab631382ac840f 0x2a322ffc7810bfd 0x2992313c8391096) (w 0x189c18e82ad0bfe 0x15b42c5818d0ce6 0x1db42bd88dc855b 0x25922ffc7810222))))))) (q (q (q (q (q (q (w 0x1db4628822d0fe6 0x15ec50283cd0222 0x5542ac89d51366 0xb6c22a457b8cc2) (w 0x27e44e782db84ae 0x15ea35fc5ef0ce3 0x1afc50289d50a2e 0x19843cd87950e9e)) (q (w 0x1c043388ab28a2f 0x398a28bc6610a2e 0x121c21d8c4b115e 0x1e04088876d0a2e) (w 0x3140df83cd02aa 0x2edc71345178742 0x29d4505857b8c2a 0x1db428b8a7b01f2))) (q (q (w 0x1e0414682ad0222 0x275a28bc1bf04da 0x2b6c50482db0cc2 0x1e04146851714fa) (w 0xc740df826d055a 0x145e7148850851b 0x271a313c62714c5 0x38a44f546719c52)) (q (w 0x2d842bd85748d7f 0x1db42ac858f11b6 0x15ee24387790222 0x198433886bf05b5) (w 0xa3431385170af6 0x9b40c681bf055a 0x20e2136c56d0b16 0x1e3c1368a5716ca)))) (q (q (q (w 0xa3417d828d0592 0xa362fa8c8c84db 0x1462156ca2712f6 0xd1c17082fb8502) (w 0x106c212844d0a2f 0x117c444885d1cde 0x1de42ac815b02c2 0x14661e582a506ce)) (q (w 0x6d22bdcc0f0b25 0xc344d685f503d6 0x221c737462781fe 0x113c032841b05ce) (w 0x2f0412c81b1068e 0x3fc08a862717aa 0x15ec0a2815f0a32 0x194c15682a50796))) (q (q (w 0x1de41bf81f50ab2 0x323c51642ad86ce 0x189e1568519944e 0xb94212830b1d39) (w 0x21740328e6f05ce 0x2d4422f81b91112 0x5140ad815f02c2 0xa941b387790ab2)) (q (w 0x13cc5f8430b8796 0x117c2ba85770006 0x2224246865916c2 0x26ac1d78c4d0af6) (w 0x7d42ac8b690616 0x2d241b387790eda 0x26aa185c3cb054a 0xccc173448d82c2))))) (q (q (q (q (w 0xebc338c88b10be 0x6d40dd814500ca 0xc2c07f8b690396 0x1e6c31382a50796) (w 0x9b43c782ad1692 0xab61b3877906fe 0xf2c19887bd1cdd 0x237c4478943146a)) (q (w 0x15643eb8be311c6 0x270a185c4870ef2 0x278c0af8627914e 0x28b4643874f04ce) (w 0x1afc69388a48d7f 0x28b41338a350e46 0x1afe2ac809b12f6 0x2c545d683f70b1d))) (q (q (w 0xfde1e587791006 0x1e5c50285f312f1 0x1ecc19b874f101e 0x15d430a8455089e) (w 0x110417347bd8eda 0x4640e780651366 0x203a08cc11501fe 0x304c220c44f066e)) (q (w 0xbcc4ba89730c82 0x1ef408a811912f2 0xe41fb885b119a 0xf2c6268c83028a) (w 0x121c18586bf054a 0xdfc1368559055a 0x2cd4516411986ce 0x370a156ca2f12f6)))) (q (q (q (w 0x1a7c5da830b8fe6 0x1e0c0dc8b291412 0x321c2f981cf0e9e 0x341456d469f828a) (w 0x235c27c844e8d7f 0x15b4133869f0f7a 0xd9c1d0837f0ab2 0x263a156c2ad0796)) (q (w 0x1afc15684f99a0a 0x2ed44da42ad895a 0x1afc643874f0f06 0xab615684f9022a) (w 0x1e8458a824717c5 0xe3447481bd10f6 0x6f63bc876d0ab2 0x2f8c2ba88f30aed))) (q (q (w 0x21ec4418b1511aa 0xa417d44f98ab2 0xf2c46b88cd111e 0x1d343ff858e8053) (w 0x106430b87a3048e 0xa45fd85750aee 0x1ff43f888911126 0x13e41c7830f0502)) (q (w 0x1db40ad8161037a 0xd9c1e586530ef2 0xbfc1c741bd8ab2 0x10a44718805071a) (w 0x24dc5828621084a 0x1de43b681bd11ba 0x6f61e5865306ce 0x10bc26d85390981)))))) (q (q (q (q (q (w 0x22e45f1881f0f42 0x23344698b151242 0xd9c3bc876d0ab2 0xa743954419819a) (w 0x1e841d587c70fae 0x73434788891282 0x73648a89110ae2 0x120c29a80b30b1d)) (q (w 0x1064227841b039a 0x15640f581b100ca 0x194c1b387790eda 0x41c08a80ff0796) (w 0x584066815f028a 0x17e4527898e8167 0x15b444880b30363 0x33433984ad0b16))) (q (q (w 0x113a059c1f502c2 0x73620d842b03d6 0x4540d880b3126e 0x194c6ef83cb037a) (w 0x15b425682ad0ce6 0x7d413687a90b16 0x2ce08c83670ef2 0x1e0c56d8c8f1569)) (q (w 0x6c63c78b490f2e 0x28bc51388c112f5 0xa041f58028837b 0x235c402838d071e) (w 0xc22014c3cb06ce 0x15dc0f58025005a 0x21740148bfb0702 0xf2c1b3876d08be)))) (q (q (q (w 0x26b446089b48053 0x1de42ac8028805b 0xa60b0815f02b6 0x261c4c786f517f9) (w 0x24dc31081cc83d7 0x1de43b6802911ba 0xa61e5865306ce 0x8dc2fa8d051569)) (q (w 0x113c20d8937028a 0x3fc08a802d04b2 0x6f41e581eb0052 0x46405981b10ca6) (w 0xd9c3bc81f504da 0xb65ea8b488053 0x2ce15184891899 0x109417d80a30715))) (q (q (w 0x223c43088051cde 0x235441040a386ce 0xb84172888300fa 0x39bc21282fb071e) (w 0x7d422f888910ba 0x1f615283670eda 0x31b208ccd0514f9 0x1e4c47a860f0eaa)) (q (w 0x6cc37d8085011a 0x29d42b885f508d2 0x238c6ed8aa91222 0x28c4e4824511ae) (w 0x194c2bd814502be 0x26043bc876d06fe 0x269c06680ff054a 0x45c3f88893022a))))) (q (q (q (q (w 0x28841e5848d03ea 0x336083855906ce 0x2a04243854b14e9 0x272447186651806) (w 0x19342bd815f0146 0x17cc348826f0d2e 0x33453d82f9173e 0x41c4d387f11126)) (q (w 0x1db43d48115022e 0xd9c1e5848d0ef2 0x260408c82a50ab2 0x9b40148a2103ea) (w 0x15dc0f286c08147 0x205c3ff838d0aea 0x223432c8b9116c2 0x56c5df857b1112))) (q (q (w 0x1de43b685590006 0x1994540400386ce 0x1854290869104de 0x23344e4857504a2) (w 0x1f424383f71906 0x316c53d85f30006 0x46424682a50146 0xa44c08a210796)) (q (w 0x9b43d4855906ce 0xe3bc876d03ea 0xa63c382df0f29 0x15b43398b670bf1) (w 0x28e3c7858b00fb 0x1904066c44108a9 0x28c179811984c2 0x1e5c4bc837f061a)))) (q (q (q (w 0x28e4bf87870f2a 0x1e543cb878f00f9 0x1c1203ec58b0f0e 0x9fc235865d0cb2) (w 0xba42bb858f0e6a 0x21845b08b15123a 0x22f445b88b51176 0x241c6a08723097e)) (q (w 0xe8c24386a9132a 0x26345a480510bde 0x1e5c01480a300fa 0x25e44bd897f0f0e) (w 0x7d43c787a90ab2 0x2992014c7790eda 0x1f63ca8bfd0f0e 0x1ac4051c46913e9))) (q (q (w 0x1f5c3778ae88363 0x1bbc04741b380fa 0xc014807d0366 0x1e1c52e408f84da) (w 0x6ce3cd87950bea 0x6f60d986fb07bd 0x1ac20e6c78714d5 0x1fb438d81e59bfe)) (q (w 0x964227843103ce 0x29ac4dc8a131782 0x2d8445c86d508d2 0x2aa451a88db11be) (w 0x194c0de84870fae 0xa43b681f50ab2 0x454047826d0006 0x298c5da89a483d7))))))))) (q (q (q (q (q (q (q (q (w 0x34211bc74f0f0e 0x1e43308dff19f2 0x25943f689d50e36 0x202c218843703ce) (w 0x3464d98bc1089e 0x2d1c5028a63145a 0x72c11b8797190e 0x1e3c2ac811503d6)) (q (w 0xc014877906fe 0x113a0e5c08f04da 0x2f0412c880f086a 0x185453589b91426) (w 0x121c3eb89290fee 0xc014876d037a 0x6f60e5808f04da 0x6cc3cb87870e85))) (q (q (w 0x1ef20d9c78f1692 0x271a0f5c8db16c2 0x73c59481b90616 0x2dfc2c781450cc2) (w 0x321c11b81e103d6 0x298c4f582670be6 0x1de41bf85590ada 0x7ae0d98487095a)) (q (w 0x28143bc804f01a1 0xd7c3528042809f 0xde4712891b08a6 0x5cc0b481a9034e) (w 0x106c1de83bf0356 0x2ce430a84690536 0x25142ba85770d92 0x237c3ff8b611286)))) (q (q (q (w 0x1de42ac858f11b6 0xe46e34043940a 0x784021866113aa 0x1e545708723009e) (w 0x35243c38a2d0f2e 0x6f40d9848703d6 0x1564014808f0396 0xa6001876d04da)) (q (w 0x3524021cc5b14f5 0xc014898114ae 0x261c5b98df48007 0x13e3ad8de08053) (w 0x1e3c4be802d1959 0x32b43eb8b46805b 0x1e3c1468a431572 0x17e2016c003005a))) (q (q (w 0x31cc5b987970d16 0x23e4bc897d0a7a 0x13e1cf804f0731 0x13c068c7411491) (w 0x73a027cc870f2a 0x1f5c5a58a49028a 0x292c51d82a514a2 0x1e0c2ac8b73143a)) (q (w 0x15b4047804f0f0e 0x1e72027c4ad0b16 0x23e22a844f194a 0x19cc4bc89750072) (w 0x25fc20d8e8482d3 0x1b241988b390536 0x237c3ff8943128a 0x121c0b486610b1e))))) (q (q (q (q (w 0x1bbc4ca898f0e46 0x162c3cb87950bf2 0x5ce3bc897b095a 0x17e45a5815f02d1) (w 0x25fc65682a5132a 0x5cc3c18787131e 0x12b42c5897b12fa 0x5ce30a880e82d3)) (q (w 0xc1c3d383751955 0x3440d3cd4b194a 0x1e542278455066e 0x6ae3cb8c87035a) (w 0x2d2c453815f1389 0x294406882a504ce 0x28744f38a4b1476 0x6ce1e486be81a3))) (q (q (w 0x29ac67282a509d1 0x57c5a541bd946a 0x298c51689d5054a 0x6cc24381bd0fae) (w 0x6b4453844f0836 0x3446a58cad0be6 0x1e1c3c1874f0ab2 0x13c0b480d18356)) (q (w 0x9b42ac856d005a 0x321c02140038006 0x197432c8844805b 0x1ffc4e4858f1682) (w 0x57c0b0815b1176 0x2cb42f9890b028a 0x1c8c1528a7b0662 0x29f452b84870fae)))) (q (q (q (w 0xb43b787830f0e 0x2884541828d14ea 0x9b42ac80031302 0x19f46fd400383ea) (w 0x1db432981551b7a 0x8ec60e402d8222 0x53c1148a06809f 0x29440168a6a82d3)) (q (w 0xd7c22841ab8fae 0xb61e6802c835b 0x6aa0d9c23b1c89 0x9b450f83e306fe) (w 0x371a016c003005a 0x26a0d5c9db01ce 0x1bec2fc41cb87c6 0x15b40f5c7970f2a))) (q (q (w 0x19cc001818d0b16 0x1d2472588de848b 0xa940aa857b160a 0x15645258a3b14e6) (w 0x1db445542ad8ef2 0xb3c0cf42df8222 0x15ec47188d9105a 0x5541b38b050ca2)) (q (w 0xc26088876d0ab2 0x3362185c5051609 0x163c17284810536 0x21ec4408b1510be) (w 0xba442a80ca8717 0x1c8439a43eb9d62 0x1fd436687150196 0x11b424084af0f6e)))))) (q (q (q (q (q (w 0x2cc42bb858f0c2a 0x21845b08b15123e 0xda41f5885d10b6 0x1db42ac838b1862) (w 0x54c184869d0d6a 0x44403d830b0292 0x67c18988248717 0x236413f82cf10da)) (q (w 0x19442128429075e 0x5541b382df0876 0x4443b687790ab2 0x30b44fc83a2859f) (w 0xb3c184431380f6 0x3143bc8a63059f 0x30c41b480ca8613 0x32e430880505d2))) (q (q (w 0x1a546da862f0099 0xd5c4e383850d22 0x72c0bf8308809b 0xb3e3bc82ce85d3) (w 0x22121f5c50516fd 0x9fc3648b391d2a 0x32c4a189450e46 0x237c3ff8a6b100a)) (q (w 0x1fd43bc858f11c6 0x1db42438b0308da 0x1ec1f5814902a6 0x44406282cf14ba) (w 0x196434744198ab2 0x52458184190cba 0x121c03d83eb02a6 0xb3c532841994ba)))) (q (q (q (w 0x4443b6855905d2 0xba60628c710396 0x254c3d3841b0359 0x1dc3d9821b1cc6) (w 0xfac30a8c4b0876 0x5fc5138a0b090e 0x278c5168a1f02aa 0x156406282e9145e)) (q (w 0x72c088876d0ef2 0x94c40541ad98e2 0x53c330830a85d3 0x10dc670442f8ef2) (w 0x273a22fc9d70883 0x1c8c4ed44838882 0x113c20d84371672 0x250c4a281a30436))) (q (q (w 0x238c46f87ff105a 0x117c24184870b1e 0x117e21787790ab2 0x259c1b580bd0e69) (w 0x2ba41d18247095e 0x1de42ac8a09156a 0x120a05ec6590eda 0x243c0ac80bd07d6)) (q (w 0x92c43488770d7a 0x15dc2ba859509e6 0x2d8458a8c290446 0x209c41288291722) (w 0x1de43d48559033e 0x444189842f0eda 0x1a3a05ec6590cba 0x120c581815988b2))))) (q (q (q (q (w 0x2f40a981490b1a 0x10bc22f865d0cb2 0x15b46fa85f90626 0x1db40c685590b16) (w 0x1e5c63881cb0222 0x11044e140bd835a 0x254c5138077085e 0x278c51683a30bde)) (q (w 0x72c0d68797017a 0x36c52840bd8222 0x6b65258a3b1486 0x14f4639868b0f2d) (w 0x92e07f81ad1a96 0x290a22fc07b07d5 0x12265258a3b1406 0x9a422a835b034d))) (q (q (w 0x332c6b5819e89b7 0x297455a8155054a 0x69a27cc18d0d52 0x95c22a844f0872) (w 0x271c06d89da834f 0x10bc27c81a713ae 0x12243ca84db0d52 0x37d45898c710496)) (q (w 0x6342ac858b0ada 0x10ac452424b817a 0x28bc51a89c30e46 0x17bc51386ef034e) (w 0x287c3ca81550f2e 0x15641258a1d145a 0xf5c53141a7817a 0x69c04d824b9cfe)))) (q (q (q (w 0x1d6c60c880e834f 0x2ed4320826108aa 0x42c5de80211346 0x11044e2402181fe) (w 0xbd47518cae8913 0x307c65f82950d4a 0x10bc2448373177a 0x1e540c6856d0626)) (q (w 0x8601087970bde 0x37bc244c29503cd 0xdcc5de8c1f197e 0x8227cca1d13c6) (w 0x69c0f584f91cfe 0x162c2b68245017a 0x86001818d04da 0xb601087870059))) (q (q (w 0x229a05ec6530559 0x29944eb8dbd0436 0x237439e857a834f 0x9162ac8155054a) (w 0x3fc0b481a7112a 0x352c3d983990c2a 0x1d543a78779017a 0x2f632987870f06)) (q (w 0xc05e83d71129 0x2f601680210f0e 0x5a40d3c21b0c4d 0xe640aa80ff140e) (w 0x287404d89e3143e 0x9b4329802d017a 0x1d543a787790006 0x271a016c0210f0e))))))) (q (q (q (q (q (q (w 0x9a05ec3571b6a 0x271c05e804d0cca 0x198410e8a06809b 0x13205ec779029e) (w 0x156420c404d870a 0x31416781110eda 0xd5c2f7804c855b 0x8dc53280bd055a)) (q (w 0x3143c18309059e 0x44401680210f0e 0x13613680030396 0x17fc33088a91385) (w 0x278c5168a1f02aa 0x1d3c001826d009a 0x13601680210f0e 0x1f0c6da802b0d21))) (q (q (w 0x360c59142ad870a 0x229c4b2821b00ea 0x91433089d50fe6 0xe5c30a80ff04fa) (w 0x292415287b30732 0xc263bc8a0515b6 0x1066330842b126d 0x3fc453842f13ad)) (q (w 0xe6403d8cad0d16 0x292c5048ab50f66 0x276c06d89ce89f3 0x3fc12288a70cc2) (w 0xe6465686150d16 0x13e40d68d4b0f66 0x1d3c3bc8309191e 0x6b63c387830eaa)))) (q (q (q (w 0x32b434588a7138d 0x27ac3d9810b017a 0x6b451d823714c6 0x843c3874f0006) (w 0x9b4125804d005a 0xb401087870006 0x229c05e89c2835b 0x32b434589a101fe)) (q (w 0x28b43d98bb50732 0x6b450e809b13c6 0x1d3c3aa802d009a 0x86001826d0042) (w 0xb61df8be11bd9 0x24ea026c65502d1 0x39fc0f541698d7a 0xd9c21d83ae835b))) (q (q (w 0x316a0f5c1550eda 0x17bc34b42378042 0x86c4ac8a750a9e 0x281c30a807500f6) (w 0x92e3bc8dfb0616 0x91c5fb836b1861 0x1a742bb859508d2 0x29f45b08b150dde)) (q (w 0x67c1f58827104a 0x1564328824b0cb2 0x1de4088876d14e2 0x121c680430980f6) (w 0x29d44668b150b1e 0x2fdc1c544f982fe 0x11a454186ef0d3a 0x5fc53a84f90aee))))) (q (q (q (q (w 0x29ec3bc8a711442 0x8413681cb046e 0x15643b680030222 0x22141f7838c8717) (w 0x1b0c3648b390e92 0x32c4a1894504fe 0x238c46f87ff100a 0x29f439184870b1e)) (q (w 0x15dc23687f50716 0x1db42ac8a8309f2 0x5240a98a710ef2 0x5fc53a807b0612) (w 0x72c510823714f6 0x84001811104da 0x16343478b028197 0x524065865d0cb2))) (q (q (w 0x29d403d830902a6 0x29c4510855902fe 0xc0e581110eda 0x8411b8a7b04da) (w 0x3fc2848a7a8197 0x28f4001810b134e 0xc2611b80210196 0x91c05d851514ad)) (q (w 0x15dc2ca883908d6 0x29f45b08b150dde 0x67c1f58827104a 0x5fc21d8a7500f6) (w 0x316c53d824b0cb2 0x2ee3bc8a710ab2 0x120452b88cb19b1 0x2c5437785951072)))) (q (q (q (w 0xfac4128a7d1006 0x5fc53a807b033e 0x2ec39e87d714f6 0x288400185590612) (w 0x1de40108a8304da 0x92e5ed83f28177 0x53c52b89c90e3e 0xc05d814502aa)) (q (w 0x840658a3d13de 0x6342c5856d035a 0x7aa05dc26d0006 0x34ec6b440cb8222) (w 0x6744ac882900ea 0x2a720d6c21b04aa 0xe1454086650972 0x27242f781ad1b6a))) (q (q (w 0x36c08580bd14ea 0x29ec5da8a83134e 0x31541528155046e 0x1e0c3c38a7d14ae) (w 0x288405d874f0ea6 0xe13680030042 0x8600187d715dd 0x1bbc518845f15cd)) (q (w 0x1e542f78ab71c4e 0x264408885590f2e 0x11044ec40bb990e 0x26440aa814f14ce) (w 0x144463940db990e 0xfaa0d6c0ff0216 0x136c5188ae7185a 0x2adc0d688710dde)))))) (q (q (q (q (q (w 0x15b43ca87970bde 0x36c64389910ab2 0x2ec52641ad95ba 0x8456e80db035a) (w 0x39fa05dc00314fe 0x2ec0108add1c4e 0xe9c3e340218006 0x24144a085930d8a)) (q (w 0x1db430640bb91b6 0xa3c0688ab681b7 0x1d541cc8e89051a 0x1e1c53380db149a) (w 0x156438587090ede 0x276410d842281a3 0x6b6506804d1b7a 0x6b41eb828f1461))) (q (q (w 0x3a244c880ff063e 0x29343d880d116e6 0x156432980bb01b6 0x1d3c38487070e16) (w 0x299c3c18ae70ede 0x95c34840d18f0e 0x2adc4ec86150bde 0x284432686610aea)) (q (w 0x103c48280bb119a 0x1db41b380db022a 0x1c24383870b0ab2 0x6b62f98cac8177) (w 0x2f4a0f5c2570845 0x7ac4ec86610856 0xc7c0d6899102aa 0x2ec5268e890f62)))) (q (q (q (w 0x34456e8bb5136e 0x1e0c3c38ae714ce 0x29fc010874f0ede 0xc506870b0e0e) (w 0x8617d838e8007 0x2a0a05dc1970005 0x203405b40d18dbe 0x1874187851d103a)) (q (w 0x236c46f861711b2 0x19ec1f782a90d76 0x2c146fd86510476 0x22c4246857b126e) (w 0x15641b381551b7a 0x444026876d0ca6 0x17bc52e40b78ef2 0xb4446c419794c6))) (q (q (w 0x1e040aa80cb0ca2 0x2a0a065c1110eda 0x17d451342378dba 0x14fc4c7426d92f6) (w 0x1e0c1e442d195b6 0x26542fa8ab88613 0x1b643cd86df0dca 0x9b436e8a348717)) (q (w 0x114c1b0894884db 0xf6211ac21b046a 0x15c428780db020e 0x364415586b70fee) (w 0x191c31a8c830c2a 0x26e44ed8b6113e6 0xd9c49489ed11b6 0x284c5358be30eda))))) (q (q (q (q (w 0x102c36e848714a2 0x9b45ea85f510e2 0x15b4184879b0716 0x1dbc00186d90ab2) (w 0x41e05d8787018a 0x2d2436e81e91329 0x1e3c08382d10f36 0x2ec3c180030db2)) (q (w 0x275c7158a4a820f 0x1bac51788a910e2 0x26d46478ab515d2 0x28241848adb176a) (w 0x1e0c3a7856d14ca 0x32c53541e98f0e 0xb2406281cb0197 0x17bc3298ae084db))) (q (q (w 0x185407f8ab9048a 0xf5c52886d10732 0x29ac3cd876f0eaa 0x1b6436f86e504da) (w 0x312a122c1e90f0e 0x106c35d844f0436 0xf3421d8e63075e 0x4443b6815506ce)) (q (w 0x1b74103819684db 0x1dbc1368a1f14d6 0x1e6c0f48787018a 0x2ec08382450db2) (w 0x69c6de41978006 0x17bc5168c6b009a 0x3fc51a86dd144e 0x26c4f18a1d0732)))) (q (q (q (w 0x1dbc3aa874f0b16 0x29220d3c6d90f36 0x1b7452185ef0fae 0x2de436c879b14a2) (w 0x69e3aa8003034e 0x69c50f8b791475 0x41c0f48245032e 0x2ec3c387550006)) (q (w 0x65e11b8a74820f 0x29f40018981051a 0x7a605d81070f06 0x1e0c53e80d10005) (w 0x15ea068c0bb020e 0xd9c1e680b70d72 0x2de32981550ab2 0x21c07f875f0335))) (q (q (w 0xcd41cd80650126 0x20b405b8a3d051e 0x29ec3298b0511c6 0x65c25680f91166) (w 0x7a40aa80d11442 0x3140838a7d14ae 0x1d543b787830f0e 0x24e00186d90176)) (q (w 0x17d455b86dd15dd 0x1b645fe879b15ce 0xebc35d8600816f 0xf3406d888911b6) (w 0x5543be855906ce 0x69c36f8aee8177 0x1e543c38a670176 0x2dc4c88bfd15ce)))))))) (q (q (q (q (q (w 0x24c385870914fe 0x1062001c0030db2 0x1efc582409382be 0x18844dd40b7875a) (w 0x79a05dc60304b2 0xc43c40d183be 0x65e1b38092820f 0x34622780d108a9)) (q (w 0x5cc46e419b8d3a 0x14f422780ff066e 0x65c39e8a53035e 0x66c536815f0126) (w 0x26a437889dd0cc2 0x99c3bc8a171576 0x28a0b9c99715c6 0x1ac403c85430c2a))) (q (q (w 0x1c6c18b896f101e 0x11540f587f3066e 0x65c4ee8a17089e 0x1bc51b80510ab2) (w 0x6c2051c76d000a 0x203c38d83170c2a 0x113c22a833703ce 0xe8c4b780790a86)) (q (w 0x1db457d80a314da 0x1de434e8a170ab2 0x99c002806f146e 0x24c39e8dfa8147) (w 0x277430a866102be 0xcdc0f58a6d101e 0x113c65280ff0602 0x28c52981af0a7a)))) (q (q (q (w 0x2b8c028826702e6 0x285c4cb8779020e 0x140378a3715d6 0xa6435740a38006) (w 0xc43a41078d56 0x2b8c73f8172834f 0x6c632089f282e7 0x77e7358d350282)) (q (w 0x25463d8b0f0486 0x2d2413389a902e6 0x162c2b681a715c6 0xdfc5758a17132e) (w 0x2b8a0d3c0031576 0x1bac57d41e984ce 0x8de13e82cc840f 0x15dc0fb84690722))) (q (q (w 0x6c44dd811511ba 0x236c04e880516c2 0x10ac1b38b0511c6 0x25dc4ee8a6d02be) (w 0x1bac51b89ed0486 0x21d4571826715f6 0xc50b89970ab2 0x28c0d387790eda)) (q (w 0x5ca04ec00315d6 0x2bec3eb8ae3087a 0x1aba0b9c997142e 0x2baa0d3c479052e) (w 0xc04e8a5302e6 0x754147803e82e7 0x1b643758a370d3a 0x294c0b98afb095a))))) (q (q (q (w 0xc2b68aeb013a 0x1ba44ca409d8146 0xf3c0cb417392f6 0xd6422642458ee6) (w 0x272136c7c103ce 0xf9404d42999c42 0x1e9431787b285a3 0xe146da8d910613)) (q (w 0x2b840cb85f113b6 0x3dc513438b94d6 0x99c0cd838a8723 0x1f4c3e88a1315c2) (w 0xb4414c87730db2 0xb46051809d0722 0x2dbc5a981df18f5 0x2545d289ed13aa))) (q (w 0x77c587438b8db2 0x91453186f90be2 0x162c2b682430716 0x2545d289ed06fe) (w 0xa4454541df8db2 0x298c0c786130352 0x77c1338039048a 0x63e36c8095174a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9335173945988599160896),(2,66527433515093),(4,337592179323068694298475816767710649032757),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,231997675077267043264122381347815193878437490644369414),(19,981897982156128310),(20,9187293783812727177240),(21,9335065932723052249140),(22,74357424277872794607698088),(23,792726454290980997),(28,869283245211238424),(31,8560307180278673342613),(32,8707908162161353261224),(33,15033958464),(36,8437774575567944380423557481660423),(38,2393564520198096621626530120015892),(39,693275741697817789794676293649),(40,15099961385),(42,16912425025),(44,122607224676495),(45,9187239718623476514870),(48,1035941177416278183),(51,127960793235006601610436158447578691870737),(55,74959636293042663672438869),(62,136904767750198),(64,76169742915970285777748092),(65,51081027056884454653599809),(71,9334921795541790883999),(73,292180448849497572301842300959),(77,11274756136),(78,42040750168889118979217929388201345048),(79,3166850113202627131669033295454382120826470417),(81,42040750134226193416317474376438513688),(82,11327819759494235004262847072837808996139206361108),(83,102763306749625409194074141),(85,981897982156013608),(88,673463561658670725436381659143),(89,14623272726313823702562154865357930503),(90,157908632287039699130606385771434486169617),(91,56830784658962734433966747776725696534),(92,1135026966690889852),(93,2765555129358877155019942786770485262017962037),(94,217903744187002257720928837652),(98,1491011),(100,66800826099900788803485832),(101,2029520277181068101373644883052395802011181081),(102,1139531664957128864),(103,5131994381678839567990076715827350),(104,76473118397795127472177312),(105,9298172442926567202940),(107,7969952822021810364549),(108,1139528917520589001),(109,1032478869355378396349382189109),(110,8302025743849005637833),(111,515044718053547161499015979150),(112,4340960596770880803947945057755282),(114,1035947774888738918),(115,725166958697775132),(116,1072080858955935917306779172883),(117,841834288957424684238159142931),(118,9150287705672744869909),(123,109959283810345),(124,136904298799273),(125,102766848650588350994481172),(131,76473118397796776538341508),(134,15033376880),(140,1139534413736198301),(154,139102516584605),(158,954862087519273109),(161,1071984270166769830),(172,262470492295739760873408970758),(174,8264843990133075779605),(177,10604191774),(178,212945636025492529259076435972),(180,3434472669205577010997255577311417814017540102),(183,13422764104),(185,756688308402987032),(191,136905708282057),(192,8191327264457945768071),(197,7896021713497137275014),(199,12706270088726089696428188230950445930400492721280073555419160),(200,626465670073296026854137004176),(201,623989487689483388551901184148),(202,693273021061321329719944331281),(203,292180448849497572301842325535),(205,76473118420313125609029792),(210,118211795820692),(211,1044959371854258309),(213,7121267432760642093084),(214,1139547610023370905),(215,123708011577497),(216,76472859994746112286367897),(217,693275741697817789794676277265),(222,247753480111252732016303281947980430098494),(223,761165517469425716),(224,389300641935207681905832873525591345864708),(225,9113664467040757555333),(226,869283245211238428),(227,12148039828),(228,9187491980683265704089),(229,92362802372633),(230,136905774465078),(231,9187491964736656031892),(232,103065206037019005284663316),(233,16980345037),(234,12148088980),(235,16980385997),(241,846786653983331405525146026057),(242,139104060211364),(243,869299743725289634),(244,9150454343808974782560),(245,1013416030574493855),(246,11437512780696078508057),(247,869294245227544736),(249,16711868617),(250,548888),(251,708130115659372115451963482134),(254,5829873772402676318229),(256,93089686439286747905204244),(257,76472860116369143298785424),(258,1551071080619429330016025696210261100809305871380765909017),(259,1116958685332578345),(260,8560244123285545361572),(261,16912449601),(262,16980222149),(263,930967483902603376592316440617),(264,1121518367436087446),(265,15436062822),(266,119688268305299409180672066),(272,9335174015816043831444),(273,1531272257522393141),(277,136904768561305),(281,136905708183705),(282,477902285376272578382578032664),(283,127006747729957),(287,136902688039081),(289,869295344739172512),(290,36573253062159405932781599),(291,2150158273491421285300415744196626),(293,860288146289737887),(294,609136625549358441920936198312),(309,7969754636150751002757),(310,8523265057398753403042),(311,1013430876934627488),(312,1130524467044843668),(313,8302025743848468652185),(321,1315075283132653572),(322,15033376864),(323,100617462063273),(326,16711753881),(329,905331289389080724),(332,42040750248117281493482266981745295384),(342,626465669925654504324447068212),(343,42041399453616483581702653415620100248),(344,855784546259771542),(345,9335169504517687681144),(347,968374537145360519),(349,68009198620786994378047518),(353,819750800968704134),(354,138555109081201),(355,1035923583082487942),(357,9335047906772287815708),(358,127006747730084),(359,17614056011622515607518179158158286873),(360,23112570639091235882132575174512323370364724224024),(361,9297978755151536250903),(362,14905446628856040955950),(363,15643230826159879274527),(365,1013416030373167263),(367,160630891242694577270320359909100408447001),(369,1139548160316375237),(372,869295344269385873),(373,3434472669205577010997255577311419462680887300),(375,185596734216215796676968820579504261180734236495388694),(377,8264952076524132671509),(378,9076667379610442629270),(379,1835129),(380,9335047902374241239068),(381,421967748591690496642458695917587398803462),(382,810731503327289365),(383,307041168638452088749129244700),(384,869299743725363377),(387,102266259734690),(388,16980386011),(389,19608019702233996569353259602680119304),(390,810733705034899477),(392,42041865961419791052419105605586976916),(393,68009456920247711045984265),(394,136900539973686),(396,7969898762884168753285),(398,16711999657),(403,1139538264241578153),(404,108506147186711909504696388),(405,1139534963693428900),(407,9150598490336890331256),(408,886400735498763035595321565225),(409,12953321521),(410,1139538261221646472),(414,102762974739760578751537172),(415,1116991673835397161),(422,693273021577830175329086578713),(427,7121262956101197283358),(431,869296994543485073),(440,1572985),(446,8302034751047723122833),(448,462803294603477711304008013758753784512516),(449,138004548583588),(450,9335065929974206242976),(451,1008896482927362100),(452,11363464596172608667668),(456,900812292571865160),(457,534855084371945943980223701127),(458,972894629648400537),(465,1013416031312691345),(466,20106926453279003920802055338839973908),(468,11437260579666835849238),(472,6715326459403781218327),(476,12885925952),(477,1071984270166646959),(478,104465886920854),(482,1107989974220185750),(490,972894630990749843),(495,13422567496),(496,160630559239959010684460686724348699263001),(501,17115595513202265719068941075850887176),(505,860288145685758111),(506,8523368657784919367830),(507,68623504908037309383305790953674416169),(508,2292169807873896990894045488398344),(509,15975173132598267756582),(512,9335065929974743187652),(514,136904767832118),(523,8301904128514037399709),(526,9187239723021523025944),(527,287228385649131817761157406740),(531,9187523476739907698784),(535,217903744187002257720660361224),(537,74961702855362755492569208),(541,3467926510924654673666570325428976252306505748),(542,8301904127414525771929),(543,9150485846462082768921),(544,123708011634847),(546,232759326963799324054486687769),(547,626464157919780220700839903382),(548,8194826371812669375923766975070212),(549,16913006713),(555,9076770979996205965462),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,5132058759699407531524040141357188),(567,1139538263839187145),(568,8302007727800893153481),(569,16980345051),(575,954875284611965060),(577,8301935659209925918750),(580,7121303500598176686242),(584,981897982155915292),(593,4503229787095005882048728666259588),(594,963883583378350214),(595,1035941177416278150),(596,2231322579063310946018978504687638),(597,5030572436487533314169617637367928),(600,8302030215556687446044),(603,1139541010336301218),(605,6715317487940734992405),(610,972869339471618183),(611,1130525566757953671),(618,702645112270397461),(619,1139516820744831124),(620,9334957824339279626393),(621,9335101963718222061713),(623,923326993851793540),(625,932334193106534532),(627,986377388634980484),(628,17282053251296826546188019068156821526),(629,119860593524899),(631,8301940157310452310151),(632,9297920205609078169724),(634,8301904128514037399711),(635,7416460411876467294344),(637,1008905832266203190),(638,990910129817165977),(641,113643491678315717419524149),(644,1139534412930850964),(645,9113736524087724253348),(648,1139532208941039644),(651,231996579631211779956112978608272136035334740787740678),(652,1121488672635027496),(653,76473819225445642435633314),(656,1139534415280054432),(663,72241509008692407438663830),(669,1121489222390841368),(670,9334921795541790883988),(671,136904768757913),(674,217903744187042803861604737044),(681,123159329702032),(682,36573474445607390108893204),(693,1013431976714698785),(695,2109625641027444646747068654862343),(697,12544200349672429617172),(701,19608019702233996458672811654976421910),(703,8560307183028324827285),(712,103366736641765694752874521),(715,1906764406486890619787100750528520),(720,999917878962077846),(723,1108016365787996358),(744,120960709206217),(746,117111478493331),(763,12282405027),(768,103366404595866019574505497),(771,1139534415213011092),(772,106115020169376),(773,9076798003793396162710),(775,8560239617486827618436),(776,16711876777),(792,20771155045774004339565094713826656276),(804,93091568025198314727579668),(807,262472608284849956897687650308),(811,1121517267924459668),(813,139104798646429),(815,9335169514964726153336),(824,770057041009729445582315241480),(826,991339),(827,138553498476640),(835,74357239909522245437104278),(845,89465565527763906139070502),(851,1121524414615560345),(852,900803498021822473),(857,129757942677573),(862,93089354384378223936118804),(863,136904230879328),(869,139104060448981),(872,139104932921564),(891,869299188129841180),(902,138554371571884),(903,16040648878),(904,9150404799263056273449),(905,1040433780048076967),(907,93696104843582412694151187),(911,1121500773102297238),(914,108313439240333),(915,292185285143085369020371296318),(916,33551491928950896100589612),(919,16040706222),(923,11437508280944943357974),(927,113643491678315717419753528),(928,12080390196),(929,1121524412534292534),(930,8302007728900270194847),(974,869299742987010207),(986,7969898751338826875015),(992,127005875355817),(1007,138551350992993),(1008,74962182511230070920511590),(1012,1040435979809554582),(1013,1135034664614461636),(1014,105015844151461),(1017,106113745019025),(1018,1787965337157812228),(1019,35062427851553545898213396),(1020,124824616379946375282081811),(1021,1823994134176776196),(1022,1842008532686258180),(1023,3514711),(1024,2089320948503085798942478038278166),(1025,3383607),(1026,3547445),(1027,124825944559043676800860182),(1028,8301904120816986218649),(1029,869295344269394065),(1031,1139531663883485346),(1032,1013428127551529110),(1033,3481873),(1034,684608721716158485),(1036,65894390187793823386845316),(1037,9150409312208532848711),(1041,869296994543542434),(1045,3514649),(1046,3547417),(1047,10367597124669789364246),(1048,3416349),(1049,136904768676053),(1050,3547421),(1051,869295345141809302),(1052,16712007863),(1053,3514655),(1054,968391031027835033),(1055,1013429776953188487),(1056,9335065933273478979741),(1059,1013429776952729733),(1060,3252517),(1071,3481897),(1072,3547433),(1073,1121480428244172854),(1074,547204559459925722623266439188),(1075,136352327729265),(1077,1819512527466643500),(1079,16913072200),(1080,1121512868871053481),(1081,1121520016501940393),(1082,16643981409),(1083,14942340130748496445506),(1086,2531609),(1090,2150190453584585897409895756611588),(1091,2548009),(1095,3547447),(1096,27381252195),(1099,15033409632),(1100,16913268832),(1101,16912351329),(1103,2064481),(1104,693273021061321325871452291079),(1105,1139529467276435661),(1106,149741523498464220750431028799845119221782),(1107,9335178507317620768927),(1110,17614197995917986568886079444981268486),(1116,3481929),(1119,74356280534697629862477956),(1121,14610298737421724516418),(1122,126035018231867610875183154),(1123,130568490055422470280331314),(1124,80273342496875),(1127,11363577188362450542617),(1128,11363739315200122454036),(1132,11363577185613537116185),(1134,2393611563733162676467502080507924),(1136,15235195044),(1138,9187487463886679752800),(1141,900800198816596040),(1142,16913268860),(1143,954843394345042004),(1146,864771401797632064),(1148,1134987379439861884),(1149,80273342496880),(1150,963850593599782998),(1151,819735405523927094),(1152,1035908187637710950),(1153,2941225),(1156,118209782243481),(1161,684627416702812184),(1163,8302021240249377882269),(1164,3189150858733424164177580376726053472253952017),(1169,810728206269186100),(1170,657604719426961424),(1171,1117015861279785073),(1179,19608019702233996569380298245089411094),(1180,126456051982423),(1181,3434472669205577010997255577311419464090288134),(1182,9335169517714511872120),(1183,1117012568181407864),(1185,3481959),(1191,1013430876867518665),(1192,7268841412844082880644),(1197,1040432131183288470),(1198,9150409303414520447096),(1205,981897982155816976),(1217,1032468592268291441402105470996),(1218,8560329705973257527462),(1225,981897982155882520),(1230,106113543307280),(1231,8560329705973257527465),(1236,76473708391824173130383384),(1247,1022571721747150195846537592854),(1253,626472620843104238246224789528),(1254,711649014467035166),(1264,9335043399329806360738),(1266,1022566885453503851782761398294),(1268,2454463747326441678224943078383636),(1270,869287647687991449),(1274,19275915537287626663686616996913905672),(1277,16980336797),(1279,117110136447123),(1283,19608019702233996569353263451172159508),(1285,2353014557480190524965911041089556),(1287,99517144924307),(1290,693273021577830176428195479560),(1305,7416478427374018568343),(1319,16711999704),(1324,136903493345433),(1348,136902688039065),(1351,12618117933655130808342),(1353,7859263343234412232836),(1355,2352974934330993490893130210467860),(1356,8301940144665598804025),(1360,136904701649097),(1362,262468981064678267941168398340),(1366,9076798002144061571207),(1378,981901280825409620),(1385,981902380337037398),(1391,1008926177124515936),(1400,89466598545432033873960968),(1402,9150454357554480742416),(1404,477901076967092444546320302204),(1408,2064505),(1409,19275915527383199544317861489042161672),(1411,1866199586675050582155596822380552),(1413,255044967753976253774043537433),(1414,26599504225741491178561561),(1415,8301940149613870915734),(1418,3383639),(1420,2089320948503085798949074168365064),(1421,2547993),(1422,19607897943394122334570776875350802452),(1424,3456759796463128548495021526289922327622762500),(1425,693272719272588296476533399572),(1426,2810137),(1427,8302007716801951219860),(1428,972865490711134341),(1429,56830784658964547859598668365763633174),(1431,93694961032856553415680031),(1432,102762974726247580644745236),(1433,17282053251296826546201529867038933014),(1437,762606125262424593148619759641),(1438,113945612209534162084184086),(1440,8302007698110253547656),(1442,7969862721992052097160),(1444,977347096280104984),(1446,136905708208297),(1447,9150310206077084893214),(1450,16980590765),(1451,36573474423088291454156820),(1452,136903694819497),(1453,136904701575369),(1456,3416405),(1461,1062973770363863209),(1462,954862087519248519),(1467,9150274193224595308596),(1469,689132664120836148),(1470,262470492037476332793191841836),(1471,103366958002694580072947734),(1472,16711876791),(1474,287233222348656069942127542292),(1475,3088693),(1476,12148162581),(1478,9335025395928627650708),(1479,16711868629),(1480,3416373),(1481,1116972980930379896),(1482,93090424349583742737989661),(1483,19275591001400993670928681107156402196),(1486,7895931627206777421888),(1488,17281748995341499459303909360840900616),(1490,127554691555464),(1492,7969930301278451712136),(1493,8302007728899599098006),(1494,3383655),(1495,16643981377),(1496,2150098843603716468584700197396484),(1497,7859209291242790887558),(1498,139104999973021),(1500,968358042658701342),(1501,9261373529272213880982),(1502,12282405012),(1503,93696104843579114092019731),(1505,972894631594893460),(1507,1044959372391325892),(1508,7969808679346279424133),(1510,1044959372659728548),(1511,1121531562716471497),(1512,93091568128783305247465492),(1514,10201341976),(1515,7969961813278951940243),(1516,93696104730989123407650835),(1517,12282405037),(1520,12953444519),(1522,2793801),(1523,93696104730989123407880230),(1524,1396151622304178214),(1525,8191210140077483212833),(1526,16577372329),(1527,84931392655893696445202454),(1529,9076667379610442522774),(1532,609136625549358428175966994566),(1533,102762273731957281459183645),(1535,16712057063),(1536,117656133574742),(1537,103366625961301253502320695),(1539,841837009926003066741935742996),(1540,157906306158329487247986210662206088093716),(1541,11474298200596664598550),(1545,106114684543133),(1547,56498437090246746967971529794016018452),(1549,106114617499808),(1551,12282405028),(1554,16980345019),(1555,812120101089475198925517692953),(1556,3481969),(1557,7379400237759766667285),(1560,93090424309049696622772249),(1561,12282404885),(1562,2695449),(1563,99438428704291852191825940),(1565,756683907134595081),(1566,1139538264241578148),(1567,767553956484439344097144332313),(1569,11437233557518174904345),(1571,2810165),(1572,2433305),(1573,215427259092119380839597547540),(1574,1785067471473744751977227037753366),(1575,465545827166514644037136952800634645184599),(1576,19275672138467955724196192034754838548),(1577,136353804632183),(1580,14362091606),(1581,12885696576),(1582,1572961),(1583,93696104703966975753502742),(1584,1044959372659425413),(1585,65289669037080275546341511),(1586,99437395542479395497361416),(1587,990910679572783237),(1588,1013430876733325513),(1594,109957673000977),(1595,130870573684138420438614038),(1596,1108009767241474203),(1597,8301940149613870915732),(1598,99517748904069),(1599,93998262389909286474366996),(1600,1121531562716569753),(1602,812122821762932697843544301585),(1603,136905708282009),(1604,18777130473263230519975806581998821396),(1605,732894658104826098746225115161),(1606,16711876809),(1607,16711950537),(1609,14093843957549911228478),(1610,1121518367436087431),(1611,59489240650537402473281080076882337830),(1612,108203214782563847118676038),(1613,693273020434010430175254290440),(1615,12214837302),(1616,9150409318807683252344),(1618,139100369068205),(1619,841837009925958029095454613524),(1620,16980345005),(1622,139104932790453),(1624,16711950551),(1625,9076798001593970114583),(1626,767558489734897463723628347399),(1627,16644022392),(1630,16913465464),(1631,12282404997),(1632,123708011692189),(1633,1121500773102297223),(1635,9298122900031526633561),(1636,138555109671032),(1638,990910679573217413),(1639,1139534415213011140),(1640,136903694934217),(1643,136905708282069),(1644,136904701427878),(1645,103064763441275221303656456),(1646,74357239914028594649227462),(1647,74959341208183481526050880),(1649,9335065928325274050708),(1650,819742001116930071),(1651,9150553421901131186296),(1652,108203214755541698256355366),(1653,9076811514592278274246),(1654,614085362838499057492575682680),(1656,71952842199210164903807937833893027878),(1657,2810153),(1658,7969808689242353901701),(1661,999917878961578119),(1665,10201079832),(1666,2040039),(1667,1116958685332824105),(1668,1108016912255041711),(1669,9335178524909135634567),(1670,959382182840967316),(1673,7969930299079226622021),(1674,16644571256),(1675,609134509597110200597730304150),(1676,8523251546600475107475),(1677,12214804534),(1679,108203214755541699262603271),(1680,963880278937100359),(1681,76472859994752709356101780),(1682,41211057931422660685249863994376003623),(1683,12953321535),(1684,79169199677481),(1690,963870386419851397),(1691,12214345782),(1692,113944505377854945593819144),(1694,864770297587703849),(1695,16644571200),(1697,20106967047813607907177487843408920584),(1698,16912769145),(1700,136904298651801),(1701,1482915),(1703,16980345011),(1704,1134986279256465449),(1705,9335065929974743187604),(1706,12080586804),(1707,1139531664151838868),(1710,1013430876934242399),(1711,812120101089506725772310945817),(1712,16980345043),(1713,129757875830948),(1715,968378385771700374),(1718,17281748935912820717339926705188536328),(1719,999917878962077719),(1723,886400735277397600362400391175),(1725,16040706225),(1726,732891939128536614101445804040),(1727,9335183041156771053688),(1728,217894373905014535678849130504),(1730,732891937394506637977682247687),(1731,2941239),(1732,1785005566613209172068741805162504),(1733,17281748935912820717348933904443293704),(1734,262470492037476332793527459884),(1735,108202698242201285109932073),(1736,119860593524848),(1737,1121515611743748120),(1738,8560262142083443769477),(1739,15237289858851003482134),(1740,7969952822025031950483),(1741,8191327264457543311495),(1742,12550840489),(1743,7895918079571503816727),(1744,93997819650028871591690248),(1745,102763306749625409193877529),(1747,92363339276341),(1750,981886983952621719),(1751,693273020434118520415205924886),(1752,16711868569),(1753,8302034751047723458720),(1756,11274821672),(1757,16644374568),(1758,1906764406487444022121956890583060),(1759,63778253305456582278062212),(1760,1139548159779528865),(1761,4300366066397728973297321344311428),(1762,35893456252259126297394106196317880464),(1763,106115154313375),(1764,136905708208329),(1765,4990042280206309504225034221305990),(1766,972864940955279495),(1768,15033761832),(1769,972865490711117959),(1770,135805256892580),(1771,8376927351593283010995480424947750),(1772,756671264898752552),(1777,1040435979809603750),(1778,117110136520837),(1779,9076770979996407218326),(1780,103366958029716727928627222),(1781,589329584920792348176835461254),(1784,4990022473165680938140083596443780),(1785,19608344260406572436277187413438677014),(1787,136903493492919),(1788,1835073),(1789,287230502265566441726428758036),(1790,1121531562716569813),(1792,126039777491838627939500082),(1793,139104060408019),(1795,139103322153165),(1799,126451958227017),(1800,113643491687322916674248729),(1801,1022566885453503855081363529753),(1802,9335047858390890127381),(1803,693273020434118519865450110998),(1804,7646760607675248525644175455338518),(1805,999917878961954963),(1807,1906761930002459846718472539512863),(1808,10201538584),(1809,20106967047813607907177487843408920596),(1811,16712122537),(1812,16711606441),(1813,26599504225741491111436313),(1814,4300366067002634613973448747712537),(1815,136904768659657),(1816,711654505246302225),(1817,74356907868128918665355417),(1819,12282405033),(1820,1117009261793714201),(1821,954848886466486293),(1822,1139538264241643693),(1823,8302025743298779947161),(1827,136904768659609),(1828,9335065929424987136153),(1830,93998336402091954316001318),(1831,8744747577974843482260),(1832,136904298537113),(1834,103367511432038389324652566),(1836,19608019702233996569353263451574837268),(1840,65289816597521516652134553),(1841,11437373172956055117849),(1842,12617969311018800898073),(1843,7646755650474334818982092440109076),(1845,972865490711109768),(1846,93997819650032720083730440),(1847,767558491468922935149192454185),(1848,17115595451297405072822095441796710408),(1849,693273020434019437374643249160),(1850,693273021504043199033845661704),(1853,1062179152141161841785389129750),(1854,11437733457627709693977),(1855,15100870713),(1856,819750800968704151),(1857,9335065929974877429893),(1859,16712007769),(1861,28317776252625949069271216343367043711735101964292),(1862,32702415023542671729326757736682564768141433520132),(1863,693273021577960781367145029640),(1864,262472003526792244403747471364),(1867,17613609726801645310645872814238875652),(1873,139104060448925),(1874,119989097627488584571437060),(1875,693273021577830168731614085127),(1881,7822243745500931227794),(1883,693273020434064473370916978695),(1886,12952412193),(1890,9261310487124506099878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273c121824514b9 0x27e455989ed04ce 0xa6416887d3031e 0x2b6a0d4c0a3013a) (w 0x1ba457441df8fa6 0x77a168ca2f0523 0x914532824304ce 0x282416889ed13ae)) (q (w 0xa6404e80a30352 0x77e3748a128353 0x2545d2429993c6 0x1ba450e438b93f2) (w 0x219440743a794a2 0xcdc4ed80ff19ca 0x7ac29e844f0336 0x38f45708267035e))) (q (q (w 0x1d943e987d10d3a 0x5cc1d38d4b0db2 0x5ce0d4809d0146 0xbb20cdce6b01c1) (w 0xa3c19388230e26 0x35541d3c69d1b3a 0xe2c4bc43c98db2 0x6a41e4809c8717)) (q (w 0x28c36c81730716 0xa4426c8a2e82e7 0x263c5048ab51496 0x6a404e80a302e6) (w 0x9141368a6a82e7 0x1a744f6832713b6 0x6a636c89951426 0x6a45288a13074d)))) (q (q (q (w 0x1b9c51a8e0f0db2 0x27405181730dda 0x28e3748aee813b 0xe9c52687d3031d) (w 0x264450680a31462 0x2bcc00286d915ce 0x5ce04e8ab70006 0x140b986e715dd)) (q (w 0x276001809d15e6 0x65c4ee87d71351 0x1bc51b877d0796 0xf0a0b9cafb15e6) (w 0x1d5c3ad86b11466 0x1c6c16387b10e9e 0x10c40f384350fda 0x99c277844f08aa))) (q (q (w 0x285c35a87d715c6 0x2bec579806f1576 0x5ce0b98a6d132e 0x198421587490951) (w 0x39fc4ee809302be 0xa943eb8ae31352 0x2bcc0378a370efa 0xd8a0c7cafb0e46)) (q (w 0x113c1de826317c2 0x257414a81e7089a 0x285c5de8c1f0256 0x6a40c78a6c8353) (w 0x2bcc037817314a6 0x66c54c4173932e 0x2d241338c7b0362 0x15b40cb887515c6))))) (q (q (q (q (w 0x294c55d80950b16 0x265c4f689dd0742 0x240f4418f942e 0x294c0c78a6d0486) (w 0x5cc6838a3709b2 0x285c4cb809d0efa 0x432004c0031576 0x914535824304ce)) (q (w 0x2ae44ed84d914a2 0x265451a838b13da 0x1b8c36d80050db2 0x2604e8009000a) (w 0x27a086c87515c5 0x2ea04fc1f10142 0x15641338ae30ca6 0x29b43308e1e8143))) (q (q (w 0x285c3ce81e713ba 0x1acc4fa40bb8836 0x1edc03c85430c2a 0xc0c18b831b15ea) (w 0x1f5c5718e7f0176 0x113c22a8afb0e06 0x12b435a85590142 0x28637282c90eda)) (q (w 0x1bc05dc6dd15f5 0x2404e80a1146e 0x286001899715e6 0x29b44ee815f1149) (w 0x3294180841b0f3a 0x99c0d78e7f089e 0x2bec39187d715c6 0x1b941648a170ab2)))) (q (q (q (w 0x28dc05d81be82e7 0x2740508a5302e6 0x28600189970012 0x28405dc6e10009) (w 0x2772004c09d0012 0x9841248ae3009a 0x235c41681b2813b 0x2d3c1298bfb12de)) (q (w 0x2744dd80bd13ba 0xdfc19f81110ab2 0x10ba050c779031a 0x10dc4b789dd00ea) (w 0x106c16f8a6d1016 0x2bcc3bc80a1089e 0xcfc0888a17154e 0x24050c18d06fe))) (q (q (w 0x194c10241738006 0xbba0c7c77915e6 0xf340c7830b00ca 0x1de4579811102aa) (w 0x26ec033896e8337 0x2d3c13082690cc2 0x21d41218ae30436 0x2a9c0cd806794da)) (q (w 0x28dc0048003142e 0x5ce0018aeb02e6 0x3b413087d715c5 0x194c66f41a9831a) (w 0x50a0f4c21b1b7a 0x24fc60d833b092a 0x3a8c3208719101e 0x50e3788a1713f6)))))) (q (q (q (q (q (w 0x9241b2809313b9 0x14f41cc8a6d0e22 0x285c07f80ed177a 0x3bc3f441f18ef2) (w 0x7a45368bbd1d66 0xc2b6844f013a 0x2763bc8009031a 0x115457181431375)) (q (w 0x27740f4804d017a 0x2740f3879d14da 0x24378869d1c7a 0x1363bc8003142e) (w 0xbd46f1805d1941 0x307c3c5829503ce 0x7c4026871106e6 0x2aec50b8009031a))) (q (q (w 0xc0b98a5315d6 0x1341598a36809b 0xc55d817314a6 0x240508a52809b) (w 0x1c8c57d405d8006 0x237c3a489430d8a 0xc2ac8de90af6 0xa9400481550efa)) (q (w 0x3fc18880ec813b 0x39341d740a18ada 0xea20a1c73d0e72 0x1c8c0a1843b0f7e) (w 0x194c57180a115f6 0x554152809d0c9a 0x2bcc004818d0b16 0xc683877d154e)))) (q (q (q (w 0x86c72c8b4e813b 0x79c3eb844f02e7 0x307c50b829515f6 0xc004818d03e2) (w 0x27745a78dc683d3 0x29b40f486530cc2 0x1743be8003013a 0x7a673f810c813b)) (q (w 0x27600182c9013a 0x236c35b8e010f65 0x37ec6f4857b0c2a 0x1df42ac815506ce) (w 0x90a102c1110eda 0x814536887502e6 0x2bcc037877d142e 0x5ce00481110006))) (q (q (w 0x2b8c4ee84f514d9 0x5cc3298661031e 0x5ce0018a170012 0x5cc0c7c2b314a5) (w 0x816001809d146e 0x2a9c00483cd00cd 0x8140c78003142e 0x2aec001809d146e)) (q (w 0x281a026c04d0006 0x90c158821b028a 0x88c1b58380813b 0xb744028b611862) (w 0x238c46d807100d2 0x1dcc2ac8a8f0616 0x44400283ed0eca 0x19ac29786cc831f))))) (q (q (q (q (w 0x18f43178d91092a 0x1a7412b8437088e 0x1b64148878b13b6 0x2d5a102c6e30dd2) (w 0x2b82122c45b08b2 0x9b63748205840a 0x29ac07b87d30409 0x63c0a28155029e)) (q (w 0x63e00281df0dd2 0x932102c6e914a1 0x11bc3a78d91092a 0x27ec1888641176a) (w 0x1b64148869d1372 0x2ef437186e90592 0x15b43e98ae101ee 0x42c00286e90b16))) (q (q (w 0x63c102818d01fe 0x344535418f800a 0x1ecc1c08757177e 0x1a416c888f16c2) (w 0x236c30a821b00e2 0x1554503830b11c6 0x1d943b98559151e 0x77c37483ed0db2)) (q (w 0x120a034c245000a 0x77c3748ae104da 0x1ba40aa8a6b0fa6 0x140348145029e) (w 0x3140654069831e 0x1a7412b80d08197 0x194c57080cb13b6 0x1b6414880a30cc2)))) (q (q (q (w 0x77c37186e907da 0x7aa051c069000a 0xa4434e86d91c7a 0x77c3748ae10dc6) (w 0x1984051820513b6 0x1437480690ca6 0x4400b88ea80d3 0x2f44ed40a38036)) (q (w 0x2f620b84f51372 0x106c065c9e108a1 0x155449b821b0c2a 0x29ac0aa83671b7a) (w 0x44451a8ae1017a 0x2944034877307ce 0x53c1ab40d18fa6 0xabc535418f82aa))) (q (q (w 0x42c2aa80b50c2a 0x276c4b689b9029e 0xb6c13482610436 0x2bbc51a8ae103de) (w 0x6342b680d10fa6 0x1f4450980690eca 0x2b8416d89da816b 0x194c3308069146a)) (q (w 0x36c5264069816a 0x1a63e88068816b 0x1a4068c7d11425 0x1360018009009a) (w 0xe22034c1e70139 0x66c575409d90fa 0x2400183cd02e6 0x294c02e8a3700ce))))))) (q (q (q (q (q (q (w 0x240018aa7142e 0x12d42598b5680bb 0x5541ed80050616 0x10ec38488c480cf) (w 0x1efc3dc8e631112 0x1564088836700ce 0x5541ed87650ef2 0x1a2033c3a1018a)) (q (w 0x29ac34e87c1064e 0x28d450987791c1e 0x1437386d90dda 0x29ac05e8ae080d3) (w 0x19c50980690ca6 0x28d452883e70222 0x17400286ed0dce 0x24fa02ec04d0012))) (q (q (w 0x2b8c290864104de 0x27ec57d81a90fae 0x12b42fd830b01da 0x1de40c6858b0ada) (w 0x19e1eb815500f6 0x2c542ba873d016d 0x209c4128b611006 0x284348819f0c2a)) (q (w 0x19843298ae3169e 0x17ec2ac80670c9a 0x6342c5856d095a 0x13403d80030ef2) (w 0x19e00483d702aa 0xd1c10d81e91ad9 0xa540f3844d089e 0x9f403d82c9142e)))) (q (q (q (w 0x19c53681f1183e 0x134004818d040e 0x822004c00300ba 0x1bc36c8067851e) (w 0x12b42b68009146e 0xc579805d009a 0x15b40338a348013 0x1b6437386ed095a)) (q (w 0x13402e8009000a 0x240018d3e8013 0x261e786488007 0x3a32026c41f13b9) (w 0x163a02ec36b06d2 0x2c540248e8f1d22 0x235c4668b61105a 0x22b2024c7790ab2))) (q (q (w 0x15642ca858f02a6 0xe341b582470ef2 0x209c4128b91162a 0x1db4117861b0346) (w 0x1be100893a80d3 0x2ae44ca8a8914d5 0x2de3d384b68143 0x1eba05ec78702fd)) (q (w 0xa06dc7190c8e 0x7340bf41738fb6 0x2bbc5518ae1059e 0x5cc0018da70fb2) (w 0x6a63ec8ab88337 0x6a20cdc0030336 0xc0cd8b49191a 0x66e0b9851902e6))))) (q (q (q (q (w 0x29420e6c7d90005 0x73452841df8fb2 0x2dc3db419b8336 0x218434d40b78f66) (w 0x78e3be81e2839b 0x2cc20f4cdf90005 0x209c5b0898300d2 0x103403d822f0346)) (q (w 0x2bbc55189b9132a 0x78a034c7d90eda 0x18ac43d8659162a 0xb544738b3100de) (w 0x11b43fd87f50092 0x2c0c0a9814908d6 0x121c03d832507d6 0x2ba44ca80b70dca))) (q (q (w 0x15645098aef1546 0x7843b680030f52 0x19cc32080030fb2 0xa941fd88e28093) (w 0x2ba453581e306ce 0x1a4432687d900df 0x1242f98d4904b6 0x1262ac80030c82)) (q (w 0x2e52034c0690005 0x121c1b383f710f6 0x2ba44dc8a6b0dca 0x1a46a487d90ab2) (w 0x369c0f48d050092 0x1f6417e40498006 0x96c6ae40698006 0x1f644dc806f0c82)))) (q (q (q (w 0x341403485f31a92 0x1564024811503d2 0xc6dc80031b4e 0x1be23481068093) (w 0x39520f0c641016d 0x1240ef41ef964a 0x35fa024c0030336 0x2d244e587b304de)) (q (w 0x2b8c4cb825b0c82 0x7c65d780028337 0x1b417342018092 0x2ce0b080b2840b) (w 0x2efa104c5cf1d05 0x1d9c28142458f02 0x9b63c08716849b 0x2a92004c7670011))) (q (q (w 0x1d9c107429188ba 0xabe1eb8c3e841f 0xcc2158c77f1cdd 0x16e42c842b38efe) (w 0x3a608180e8858f 0x375a081c76d1ccd 0x116c12342cf8efa 0xb560b0856e848f)) (q (w 0x24a16cc7770e4d 0x1de40cb40938f02 0x50e3bf8142832f 0x37ca16ec5f715f1) (w 0x16cc50342df8efa 0xbf608483a485df 0x18c2180c5bd07d5 0x8c411a43118b82)))))) (q (q (q (q (q (w 0xcc610f8918846b 0x1e6a17dc3cb05f5 0x17943a985810d46 0x335c3a786390f5e) (w 0xac61e582b0867f 0x285217ec5bf05f9 0x3bc1e0435780f6 0xe6414a813b07e6)) (q (w 0xdcc3c38c1f197e 0x1ec0aa830086d7 0xe0635287b68603 0x6a21c5c641183e) (w 0x1e1c0018df902fe 0xe9e69b8002874b 0xf260018aa11bf1 0x13421ecc7d915d1))) (q (q (w 0x194240894b0a9e 0x67c3008239045e 0x223441587ff1646 0x2ed41ec82a50752) (w 0x7a42f7817f0e9e 0xf442ac83c90df6 0xe9c0aa80030842 0xe9e0d48002845f)) (q (w 0x1d3c3c9422f845e 0xc1158d028793 0xe9c1d2822f0df6 0x8ac6dc80028457) (w 0x284c1b589da8457 0x20e41c587d9031a 0xc1f485450ada 0x8be0018d3703d2)))) (q (q (q (w 0x12041238cd915cd 0x1cdc300829b0aee 0x200c58a83a904da 0x209c412865916c2) (w 0x5541ab83010616 0xfa403d822f0842 0x8be3bc80030ab2 0x8bc0018d491a05)) (q (w 0x91e0018d3703d2 0x1e0c3778c811a05 0x9b60f48003045e 0x238c0a281cd1681) (w 0x121c0f18801037a 0x1f641d08ae9054a 0xca20e6c4210ab2 0x56c36481b902b2))) (q (q (w 0x121c16a8251028a 0x2ba44ed88a5054a 0x19743ec87bb15de 0x15640e686610cb2) (w 0x23ea0e6c4210ef2 0x5146e681b50236 0xa9424384e9037a 0x34a457482651792)) (q (w 0x1e6c36c81cd06a6 0x7a41368d030be6 0x156412383a10842 0x2ba20dec22f0006) (w 0x37e20e6c6eb0dca 0x36e400181bd1cfe 0x6f600180490456 0x1b643808ab70105))))) (q (q (q (q (w 0x5cc3ec805a8457 0x231a02dc1bd0006 0x294447870b0e12 0xd9c3b684451cc6) (w 0x31421087790ab2 0x2960aa87db0742 0x312c41286bb1b2d 0x292c156821b1646)) (q (w 0x271455085ef037e 0x15140528a491486 0x1ea40aa83d30fb6 0x1e6a117c0030842) (w 0xc11581731692 0x16e0de805b045e 0x21c400180f91bf1 0x16e0de805b0ada))) (q (q (w 0x29aa117c6dd1329 0x20c41c807d0dba 0x20e453342478006 0x2940ef4247848e) (w 0xc37e87a9048e 0x2bbc3eb8adc814b 0x109c18e898e848f 0x2644041822f0ce6)) (q (w 0x1bf405281e90a7e 0x21c400181bd00b6 0x15b40de805b095a 0x1ecc23480fa80b7) (w 0x9f43c9874f1baa 0x22245c88b61071e 0x2d6c56d80838562 0x1bec531842106ce)))) (q (q (q (w 0x26341ee876d1512 0x15645168ab31492 0x16b42d985af0b56 0x3ee6478986814b) (w 0x20a050c7d90141 0x1564050842106ce 0x2a841ec876d1cfe 0x2942d785b31b72)) (q (w 0x1bec0ef805b0b56 0x14843d280a28107 0xb2c12d826f176a 0x22245c88b95135a) (w 0x10845278ab50562 0x289c5218a5d06ce 0x39fc07d8d490106 0x16cc2d785ab014a))) (q (q (w 0x2632041c05b0b5a 0x3ec050cab3051a 0x16c2d785b30b5a 0x3ee3a1853e814b) (w 0x324a0dec6fb1d0d 0x198444784a9128e 0x106c4e782b102be 0xa94391844f114e)) (q (w 0x1b643a78ab51572 0x99c29f8797149e 0x289c53a89f91486 0x2946a480fb037a) (w 0x16ac04180a10ef2 0x16c2d685b30b5e 0x16ac6468ab28107 0x2940d685ad0b5e)))))))) (q (q (q (q (q (q (q (w 0x2632041c05b0106 0x16cc2d7898701f2 0x15244af40a18b5a 0x16b42d7853a814b) (w 0x16e041805b0b66 0x20e3a7875b078d 0x7c207dc6650865 0x16c0f841df8b66)) (q (w 0x235c67888cc845f 0x9b66c386c684cb 0x344a156c8071049 0x25bc2bc80910a9e) (w 0xb5602d8bae8123 0x132423c89510371 0x1ec43ab8c3d0d62 0x10c40f387ed0e36))) (q (q (w 0x285c180c455089e 0x265c1338abb0b56 0x16b457182d5150a 0x16c11785af0b66) (w 0x7dc0e080908617 0xa04240819b1376 0x1ffc1c7859904fe 0x22345c88b611076)) (q (w 0x57c54b8b2f1112 0xc2c53683670856 0x2a9c57985590eda 0x28dc55d89970b56) (w 0x277433087791cfe 0x16cc2d68ae31352 0x24602d822f0b5e 0x3240dc80590d29)))) (q (q (q (w 0xd8c40780850a9e 0x113c08d83371726 0x6bc29e8319194a 0x2a14133809114a6) (w 0x265c2d58a1705aa 0x2aec2d68ae30b66 0x16602d822f0b5e 0x246206819b1375)) (q (w 0x1320e0c4ab161d 0x29b43b689a90122 0x16bc55d80590382 0x16cc4cb85ad15c6) (w 0x294c2c5822f0b56 0x384587404d80b6 0x20240d881bb1cd6 0x162c0e0804d150a))) (q (q (w 0x2b8c2d58a170ada 0x2aec02c80950b5a 0x8bc2d989970b5e 0x99c68a404d80b6) (w 0x265c2d68ae3009a 0x136402d822f0b66 0x2aec2d98997142e 0x16402d822f0b5e)) (q (w 0xf843a48c4c809b 0x263202cc1550f02 0x7a402dc5b30b5a 0x16bc5594091851a) (w 0x24604881e90b5a 0x24457185ad02e5 0x38661589868123 0x3fc2848bbd0975))))) (q (q (q (q (w 0x1a4c10d8d8882e7 0x1b3c293851f0536 0x2fe20d8c72d0d9a 0x6c400b801b08ce) (w 0x39fc21081a900f6 0x55432083a10006 0x7066d083a88363 0xf620fbc5490d25)) (q (w 0x1ec0e681c1054a 0x5540d884210352 0x1d5c4fd80031cfe 0x36e45da874f0eb2) (w 0x1c6435281e11a06 0x9d413e829702fe 0x2ed46ab874f0f6e 0x26e20d8c0030c82))) (q (q (w 0x1b9459941c18fb2 0x42c0e0422f854a 0x5cc0d88d030006 0xc048804d01fe) (w 0x352469b40498092 0x9443ec8ce482e7 0xf620d8c145036a 0x3fc2ac81b1045e)) (q (w 0x5cc0d48db90842 0x17cc6a4828d149e 0xc048804d0092 0x26b408a8a428093) (w 0x6c632d879682e7 0x6c4186828d02e5 0x16ac048804d0b5e 0x340c4c041738092)))) (q (q (q (w 0xa607f80288363 0xa20d4c1a914e9 0x16cc2d78173035a 0xa6048804d0092) (w 0x12601481df132d 0x237c4478943192d 0x16bc0cd417391c6 0x294c08a89bb0402)) (q (w 0x6340488673009a 0x2a120cdc0290092 0x66c57d87d91a46 0x24402680ff0092) (w 0x222a014c029142e 0x1a402640499852 0x7a2034c0290142 0x24601480691ca2))) (q (q (w 0x2442d685af0839 0x1a60148069031a 0xcd423c808708c1 0x3fc0e38293141e) (w 0x1a4001822b009a 0x1f6c55940918052 0x21c2048c0030122 0x1a42b68091095a)) (q (w 0x42c4da40918052 0x21cc04840a1931e 0x1a601480690ada 0xa403485ab0c21) (w 0x24638e801080d3 0x294a0cdc06903e1 0x96c4dd811509b2 0x265c5718abb18f6)))))) (q (q (q (q (q (w 0x66c2d985ad0b5e 0x3fc0148069142e 0x1b8c51a4029809a 0x37641c8404d8db6) (w 0x1f54001406981ee 0xc1a001c0290b62 0x1d5c3d9419b984a 0x2ae436d8ab48383)) (q (w 0x2b1c6fe8ae0838f 0x15945c641df95f6 0xba44ea41e98242 0x2814116821d12ca) (w 0x80632287b683e3 0x8ae228835b101d 0x9de13c82770785 0x862149c71b0d95))) (q (q (w 0x2b1216ac66b0182 0x79a185c62f0c7a 0x342438743298e36 0x7043ad86cf133e) (w 0x18e415c878b0f66 0x101c208886a8573 0xd4e1b4838c866b 0x164c39d855f0041)) (q (w 0xe840628653084a 0xd9c3c083af0546 0x12f4005806e8043 0x120429484a50dd6) (w 0x1bbc66c81df0d9e 0x1be25687830d3a 0x77e3c186f5179d 0x15aa1adc5bf087d)))) (q (q (q (w 0x6c23043698a66 0x11f423d84eb002e 0xe2e13080cc86d7 0x1c941c8c1e70455) (w 0x1ecc13881ff1c9e 0x9c632282611d46 0x1c921d2c6730ded 0x7fc727879d0456)) (q (w 0x26cc50289d5038a 0xec60aa83b0874f 0xf46214829d17cd 0x1fa20b0c1611969) (w 0x16dc43a43d383ce 0x1f5c146899487b3 0x16d41ef85b907b2 0xf76353879a87b3))) (q (q (w 0xf8631985630b01 0x23ea1f2c7d310e9 0xa944f243e9823a 0xa94156819c87d7) (w 0xfaa1f6c15506ce 0x39ec44643eb82be 0xfce0af8e63079a 0xfb6084823107d9)) (q (w 0x10ac0af8c0b165d 0x223c58a8b2a87ef 0x1dcc3c889351256 0x50c70c879087f7) (w 0x13e0aa804e8287 0x102e4b780771575 0x161a04dc3cb0135 0x4400b84650272))))) (q (q (q (q (w 0x1c641b584eb0036 0xfce21583f2881b 0x384a207c1e70059 0x2e444018b150042) (w 0x357a010c827104a 0x2740d144199172 0x107632287b2813b 0x9b220fcc65097d)) (q (w 0x9b662683af0e8e 0x23ec63a8dcd12d9 0x6d40e184bf023a 0x22d45a2824f00ca) (w 0x2004167814519ca 0xa941468ab91a42 0x1e6c3c186d915d2 0x162c4ca8d930466))) (q (q (w 0xe8454186530006 0x17a437d83c8859f 0x20044dc8ab9083a 0xd5a1e4c15507da) (w 0x860aa86530042 0x1c6439687a51b21 0x26e402080b7083a 0x8470a81091952)) (q (w 0x1bbc5ff869d1572 0xb3c1e48ae903be 0x2bbc32987790136 0x20a2010ca351426) (w 0x25b40d185410832 0x6ac17481090462 0x2ba46908b0b13b6 0x72c55c807b0dde)))) (q (q (q (w 0x1e544ca85e90db2 0x29ac3c382330f2e 0x284c5418a350042 0xf941ec858b0fae) (w 0x2d62010c6731bf2 0x364c30840418bd2 0x8d46d741ab8006 0x398c20e841b1372)) (q (w 0x389c447882d0e9e 0x5541e682c711c6 0x2ba42c580411a42 0x2a0c0d5818d063a) (w 0x843eb86731bf2 0xc541ec83e50e82 0xf943a080210fae 0x6ae2f683dc8043))) (q (q (w 0x1ec4008679083d 0x8d61eb8155090e 0x16602c874b04d9 0xb2167c57d0701) (w 0xdcc3c38c1f0912 0x2ba40e6823514d6 0x8c42f48ab91a0a 0x2a0c51a89b9195a)) (q (w 0x1f6c3eb8bd51426 0x4d41f283d90356 0x15f4368402d8042 0xb40ea86fd195a) (w 0x1602010c3e50042 0x10ac1fd402d8eb2 0xf6c0eac15f0cc2 0x6561168194846b))))))) (q (q (q (q (q (q (w 0xc562df85bb130d 0xb7a1c0c66107ed 0x55402c42df890e 0xf261428ae280b3) (w 0xa9402c43d98042 0xa94243805887bb 0xfde31c847287db 0x1f441fb8e071b21)) (q (w 0x179c13943f787b2 0x85c07a81dc84e7 0x7ac4ed40f58432 0x26542df8a13046a) (w 0x33a0eeca510ece 0x68c0cf821b028a 0x42413889b8819f 0x29ac0f380cf01fe))) (q (q (w 0x384449a882d03ba 0x284c73f877314a2 0x1d6c365871b0b7e 0x31a455c807b00d2) (w 0x28d431c87b30eb2 0x348402c40cf932a 0x355a02cc58b054a 0x18e43d9875919c6)) (q (w 0xafc25086d683bb 0x103c53542358e5a 0x138c11a8ae900b2 0x33c0ee81370246) (w 0x1e9c634830700d2 0x1c6c3a787590eb6 0x16fc36587b30382 0x1dcc51a8a13132a)))) (q (q (q (w 0x1f4431c82731cfe 0x1661ec83f706e2 0x294453582fd0575 0x71a067ca131372) (w 0x105c06741c79c1e 0xdfc3b387d114d6 0xa3c3ad8396819f 0x1e7406542bb8f66)) (q (w 0x1c6c0ea89db04ae 0x1b2c3b383e7019e 0x34415d87d114a2 0x9cc02c8e210b7e) (w 0x32e1ec863907ee 0x71c39682b50d9d 0x1e9c38d8c69060e 0x1ecc0e0874f0eb2))) (q (q (w 0x34406586d90d96 0x1641ec863907ee 0x3bc09c405986e2 0x2aec1ad82de8197) (w 0x2aec1ad83ec819f 0x31fc73141d58f02 0x1a5c451865e857f 0x18e42f3826704e6)) (q (w 0xfcc5a780cc85bf 0x18e4010838b1376 0xb7c4cb835b142e 0xf6457d87d9150a) (w 0x1aba17ec05914a6 0x1a64399885b15e2 0x33c1fc89bf08d2 0x3ec4ee814f1632))))) (q (q (q (q (w 0x1ec73f835b0c9a 0x2aec2438723146e 0xfe40a28446819f 0x277434984370a66) (w 0x2a1457d8a17169e 0xda42cb40fb9576 0x3ec330814f07f2 0x1ad42438703019e)) (q (w 0x39fc1ad86390042 0x2a1416f899700f6 0x2aec1ec8afb0fb2 0x313a067c059146e) (w 0x79c49f82bd0e5a 0x1d6c3d387a5060e 0x2c5436587b30e36 0x285c31c834d104a))) (q (q (w 0x198434e8e7f132e 0x2e4c11a893e81f7 0x2dc09081330f4a 0x285c31c841d04e2) (w 0x332090c78b0d3a 0x26ec07d8b4f0c72 0x29b40678aeb0242 0x285c0108a5305fa)) (q (w 0x2a1416f899706b6 0x1641ec8afb0fb2 0x7540678a6c81f7 0x24fc183823515d6) (w 0x1e9409b8b930e36 0x1b2c0e0874f0f4e 0x3ec3d981dd0246 0xb7c4cb8a170c72)))) (q (q (q (w 0x39fc57d87d9150a 0x381c02c8a3707b2 0xb6c4ee40cf87b2 0x285c243838101f7) (w 0x3b12090c3cd150a 0x98420e80b71836 0xfcc1c089bb0902 0x1a741e68a170c72)) (q (w 0x2bac37980fb81f6 0xd6c55d8a170242 0xaec52982df132e 0x206a090c639150a) (w 0x1dc2a18ba107f2 0x26ec4b7814f0212 0x105c10d8269169e 0x4ce5428a170486))) (q (q (w 0x294c099812114d9 0x265c1ad80cf0576 0x18e40108abb05be 0x2bec3ec8a8507b2) (w 0x358463440cf80b2 0xf6431c80cf0243 0x294c07d8a6c819f 0x2bac1ad82bb0572)) (q (w 0x1bac36e8997146e 0x285c31c8abb05be 0x48436c8a8515f6 0x16457d87d9019e) (w 0x114a02cc3d90c72 0x33e20d84250a2e 0x58415882450072 0x250c447886105ae)))))) (q (q (q (q (q (w 0x26c1b386c9121a 0x298c24382a50e46 0x8cc52c876f0d7e 0x28b456e8a95131a) (w 0xa940378ada8073 0x200c45c83af0536 0xc2c588251052 0xd9c3c08a2d0f1e)) (q (w 0x1204472406f9492 0xe9c33083811002 0x2dc60d87590b0e 0x86c4d98201083a) (w 0xd5c0d080ff0212 0x16f4502815500de 0x29240e58a2d00f6 0xba40a789d481f7))) (q (q (w 0x150c3988965137e 0x209441488b91abe 0x48624385bd140a 0x4ce08481f10345) (w 0x2f843ad8435077d 0x4cc4d9841d016e 0x298c3c386bf0242 0x1ec2de8a0501f6)) (q (w 0x2b8401c81cb145a 0x8452480591566 0x554037835681f7 0x72c516807b0b7a) (w 0x484099406f9492 0x4240378a630d7e 0x72c07d86451366 0x292401c85bd00f6)))) (q (q (q (w 0x28b45708ab300b2 0xf5c1ee40398042 0xb3c41c406f8efa 0x1bc53184fb070e) (w 0x263435f85ab090e 0xe41bf81ab195a 0x29ec5598059145a 0xd8422940398042)) (q (w 0x27544b2879d04a6 0xf341f98825032a 0x292439189bf1366 0x16ac0aa841d064e) (w 0x1d3c3a88bed090e 0x1afc3cd8a63131a 0x1bf47148e470f2a 0x281402c8a7b0072))) (q (q (w 0x37e40108ae11566 0xe42f48c8c8073 0x1b7435f403980b2 0xe402c802115c2) (w 0x1bc7178ab280df 0x16401080390db2 0xe63ac84008043 0x1be3d282e307c1)) (q (w 0x1b2c3d986a30071 0x380c20040398c72 0x3ee31c836b081a 0x36c00b84eb08c9) (w 0x10040f48c670eb2 0x36e31c836b01f6 0x73455c86df1569 0x16419f802081f7))))) (q (q (q (q (w 0x1663a58b7e8043 0x4862de878107d9 0x1f5c56341338dca 0xc0108ac1026f) (w 0x7363e88ac682c3 0x75601080031592 0xb5c3a788a713a1 0x26244a18c8704ce)) (q (w 0xa9409087230d92 0x1bac73f89fd090e 0x2abc0b081d5158e 0x8400187791452) (w 0x7766828ac28243 0x8400181d50242 0x53c22089d08243 0x2b0c4b0854307f2))) (q (q (w 0x16ac68283a300f6 0x297c6a48b811312 0x27f456386eb0242 0xc5148161155e) (w 0x2b1a090c1d50042 0x4840eaca770fb2 0x732090c0030042 0xe020f4c0210006)) (q (w 0xb6c56189d1090e 0x75400189fd063a 0x297c4c485bd079a 0x1bf47148a450a7e) (w 0x4840f48ac910e2 0x840018aaf02c2 0x7a46478ac88243 0xc010812102c2)))) (q (q (q (w 0x11d42f585808043 0x5861608de28243 0xb623a802d0f65 0x50a0eacd4b13cd) (w 0xfa20a1c723054a 0x56c75241e9825a 0x8ce0aa8dae83e3 0x26e211ac6ff1799)) (q (w 0x1192138c9ad0dce 0x121c61342b98022 0xb7e096860e859f 0xb8e1f381091c45) (w 0x284c528843d1505 0x4400d88c885d3 0x173c2cf42fd802e 0x19d457943278ac2))) (q (q (w 0x91e6588246869b 0xd321b4cd390f21 0x18f417e4247848e 0xdac2c042fd8c5e) (w 0x91e1238ad0869b 0x15d21c0c5570b51 0xa7474b438797a2 0x162416f8580853b)) (q (w 0x7b63bd81ec85bf 0x29a014c0291979 0x29e3b4811503a2 0x746140846d172d) (w 0x2b521c5c7510fd5 0xf6653c83a78fb2 0x2b521eec14d1c45 0xf9e00183e18fa2))))))))) (q (q (q (q (q (q (q (q (w 0xfa62e385c3130d 0x1d8a1f6c021157d 0x253213dc27904f6 0x2562113c239044e) (w 0x89e11389c9044a 0x28744aa82690485 0x1dc41b4807b00ee 0x27144f389a3043a)) (q (w 0x1d41b442399486 0xd5464443f38ee2 0xfe63748ad487ef 0x307c14a81e7089d) (w 0x1036411844c87f7 0x1e340778d0b11f9 0x2f841df83bd0e9e 0xa540f3844d06c6))) (q (q (w 0x2ef460f803d06e6 0x841dec5f70746 0x1066249859e881f 0x173c10481391aa5) (w 0x9bc275441d8ac2 0x107431c8261041a 0x28044fe85cf199e 0x32c4564441d8032)) (q (w 0x8420fcabf039a 0x33b433380da8843 0x2b5c2b085cf0412 0xc9c70d8df08847) (w 0x173c10480db0cce 0x108a193c78d0ac2 0xc24193833f07c2 0xc24207841d0842)))) (q (q (q (w 0x1c6c28d43278042 0x38dc20e86cb0f66 0x18e419380210612 0x2b1418581d2864f) (w 0x3acc0be82f4881f 0x107a143c373050e 0xa1a193c021064e 0x10c40ed42878f1a)) (q (w 0x15a40be83c101fa 0x1eda07ec78d06f6 0x169434284630122 0x2462eb88110b46) (w 0x199c2d1868b1951 0xc24048868700c2 0x2aea030c2430f1a 0x2d52048c5c71c72))) (q (q (w 0xbd41e180610eb2 0x3f43c682b712b6 0x186184841709ea 0x1d846e08d170f65) (w 0x90c3c680610eb6 0xde41da840c80c3 0x1134201882283b7 0x105c0ec87b10652)) (q (w 0x76e0ed830909ea 0x118c144802f0645 0x1a1434587ad0b3e 0x79c1db8ca90eb2) (w 0x76c3d38823089a 0x3f40c282430f1a 0x18418484f5082e 0x1862b68090805f))))) (q (q (q (q (w 0x105c143813d005d 0xda2017c3270ada 0x285a048c6e700ee 0xbe658802f01a2) (w 0x171456b80bd1561 0x2b5a068c0030b8e 0xc71480fd87c2 0x353a017c02f064e)) (q (w 0x2f8422783bf0d16 0x1a2c407413d886a 0x76e09e844d089e 0xd1c0ac85430161) (w 0x15742ad850f15aa 0x15cc2ba8ad308aa 0xc2430a863d0d16 0x28041d18963048e))) (q (q (w 0x1db452340b18006 0x32a434580b105ba 0x209c4148b611026 0x10c409e87a90346) (w 0x76c21b89d303ce 0x34405e8ab10626 0xbc73f898b1456 0xc50087871702)) (q (w 0x2ef452340b1864e 0x4f600180ff0222 0xc9c001802f0779 0x1dc41fc879083b7) (w 0x1db4515882b1266 0xe8a143c003148e 0x68c03a89631402 0x34473f81db050e)))) (q (q (q (w 0x262c09e80b115ae 0xc9c001802f1456 0x274c21b83a48163 0xe8c4b18225045a) (w 0xc500898b0162 0x12c406640b1864e 0x1ea410d8225045a 0x32a40f340d1886e)) (q (w 0x199c2eb8418827b 0x9f43b68c1683b7 0x1d5c1de86b114a6 0x2c1c234871b0f62) (w 0x2e445b0813d0c2a 0x78407681a3104e 0xc9c00180d11962 0x79c058802f1cfe))) (q (q (w 0x3612068c075086a 0x11ac0ac8b7d0692 0xe340ed84071576 0x1d2c2ab855d0ab6) (w 0x2d8442f86bd0aea 0x2c1c41388291722 0x26ec287822d0346 0x2a9c30a8641127a)) (q (w 0x4f6088876d00ea 0x1d6c4078be1077d 0x2c43c687b3089a 0xef452940d181a2) (w 0xc12380d1027a 0x1e340178e7f064e 0xe8c0588cb112de 0x3460588cb1142e)))))) (q (q (q (q (q (w 0x101c1aa888505cd 0x2bac192809f15f6 0x100c38d86f1060e 0x20c450b8aa70f62) (w 0x1ec41948b910d7a 0x209441487f910be 0x25bc03a8199104e 0x2d3c00f8d9514a6)) (q (w 0x3acc0ec821b04d2 0x1d643b0855708ca 0x386c34a81450306 0x204424981db1b36) (w 0x3b428786670a8e 0x1854320893d1376 0x15b418484430ce6 0x1e3473f8003048e))) (q (q (w 0x34403085ab142e 0x2c4658802f146e 0x74c49f413d864e 0x184184813d01ba) (w 0x28dc06885ab064e 0x3460588cb1005e 0x175c23780dd127d 0x28dc57d86eb1576)) (q (w 0x3654232413d8db2 0x124c0ed8d9b1c36 0x199c3c685d70a8e 0x81e1038aba850f) (w 0xc2409e893d050e 0x265c0688a170db2 0x2c4658802f146e 0x7e40c18dac81a3)))) (q (q (q (w 0x440f3813f088e 0x15b418484eb0036 0xc01783bd0162 0x1c6c38c8261064e) (w 0x4f63d987a71d46 0x7ec0fc80370151 0x147c2d481831b5a 0x4f433386930a92)) (q (w 0x1c6438d87590f4e 0xc2475182610f66 0x253201bc0b10f1a 0x388c718894b1c2e) (w 0x38843c88935105a 0x16a40a281830ee2 0x147c3c687b30eb2 0x39fc34980690a92))) (q (q (w 0xc3406883e90eca 0xc01783bd006e 0x4f60588667064e 0x4fe61d86a9144d) (w 0x1a471081f986d2 0x86c134877103f7 0xfa43b28e7f027a 0xef401b830d01a2)) (q (w 0x4f61938003005e 0x7ea144c1d31325 0x1c64248896b045a 0xfa43b282890f6e) (w 0xe420fdc771061a 0x1edc38c871b09d6 0xc2409e81fb04d2 0xef401b80d11cfe))))) (q (q (q (q (w 0x4f61938003005e 0x95c21b8183088d 0x287452186ed0472 0xc3409e897d13ce) (w 0x1d940588e7f006e 0xbc1de80d107d2 0x255201bc3270006 0x10dc0c1822d05aa)) (q (w 0x1ec11c836904ae 0x290c4d187710dda 0x39fc4be8a1d0056 0x3441f487650162) (w 0xef401b8641061a 0x4f61938003005e 0x2d84498873f0ae9 0x7ee3b2885d10be))) (q (q (w 0x874112835f1295 0xf1c0b2827b06f2 0xb9c14d804b0106 0x20b41d08369033e) (w 0x12e1a38791126a 0x1144025807b02dd 0x88c2ba85570aba 0x24b40818b610502)) (q (w 0x7ec3b287710f22 0x1044141404b87d2 0x156c46189e91092 0x15d4236846b0e96) (w 0x24b40818b610ae6 0x288c28787710f22 0x1d9405589a1144e 0x26b410e89ce8107)))) (q (q (q (w 0x24d4416819f00f6 0x1dc411cc7911c46 0x60e3b281450306 0x20c3b8831306d1) (w 0xc24123863d027a 0xc3430a87651cfe 0xbc1de80370c82 0xc9c06883e90006)) (q (w 0x1c6c6b189d684f7 0x27040b281e71a3e 0x5620b2c4370742 0x52c16584910a1e) (w 0x156c13d8165043a 0x15d407584690e8e 0x9f414082230ae6 0x24ac0818b61175a))) (q (q (w 0x1dc43c88239125a 0x20c0c1804b086e 0x39fc12383090ce6 0xfa43b280b10f1a) (w 0xc3431e861501a2 0xbc1de80370c82 0x12e09e83270006 0xa7c173834b1329)) (q (w 0xe3443b806d066a 0x11ac3a5855b0522 0x2d8414085730aea 0x24d44968103100a) (w 0x25cc3b8850f0f22 0x7d44bd89871326 0xfa403481fb0eca 0x1dc40fc406d9cfe))))))) (q (q (q (q (q (q (w 0x1b4025821b04d2 0x1904186813d00d2 0xef401b86150c7a 0xc123830907d2) (w 0x3443b2802f1cfe 0xfcc4b54037864e 0x5142ab8c508097 0x37440881db0c2a)) (q (w 0x12c055406d8bae 0xef418681d700da 0xbc73f80030612 0xdc3b280b10f1a) (w 0x86c06883270b8e 0x36ca025c26104d2 0x39ca036c5d70cce 0xe8c492407580ea))) (q (q (w 0x51441689cd00ea 0x167c2d289350cd2 0x1dc440c84650f22 0x13ac00b801b0022) (w 0x12c1c2806d0156 0x1e340178e7f0612 0x2c401b85d70eca 0x12e06883270b8e)) (q (w 0x364403ac63d08dd 0x2aa041c6d90dd2 0xa64143808300ea 0x34401783090db2) (w 0x3882017c0b1006e 0xbe068802f0096 0xfb201bc9091401 0xe141848ac500da)))) (q (q (q (w 0x18e401785f104ce 0x17c413383008097 0x12c0018037005e 0xc4fe404b805e) (w 0x1e3471940759402 0x1004562800315a6 0x44230846308ca 0x12c13784eb0036)) (q (w 0xc242f884ef070a 0x80a025c02f04ce 0xbc1d1804b04ce 0x2c600180fc8107) (w 0x352404185db07da 0x242403a40d1805e 0x34601780d101bb 0x179c0418021006d))) (q (q (w 0x2c201bc02f01a2 0xfea041c02f1a92 0x99c01b863901ba 0x20c55f40b1805e) (w 0x20e01b86390042 0x20c2ed81771b89 0x37412183a30162 0x12c01b86390c82)) (q (w 0x6ea017c02f04ce 0x3a0201bc1410132 0x1d7436b404b9836 0x5ba041c7890b3e) (w 0x1d742cf40b18b86 0xf4068c6af1baa 0xcc06840dd8e06 0x20c38180dd0376))))) (q (q (q (q (w 0x1a5428f85230096 0x5ac01b80110cce 0x32c47308dc502ea 0x18f42ed8267005e) (w 0x129a01bc62f0c82 0x31da025c51f002e 0x2ee415289350856 0x1dc42e1820f06ce)) (q (w 0x4405580e5004e 0x18f449e802b0146 0x93206ec1450c5e 0x148456240b18162) (w 0x176c348866304de 0x64471f40eb84ce 0x294a07ec2670bb6 0xdc07e413d9aaa))) (q (q (w 0x5063e88d90806f 0x198c07e832f0a9a 0x99c71f869104de 0x37207ecdb10bb6) (w 0x1194251859f0f12 0x5c00d84eb08c6 0x176c2a48683108e 0x2c8206ec62f0c7a)) (q (w 0x241518157080e 0xa0413f8be7075a 0x24d4081888f100a 0xd9c08a842b049a) (w 0x1dc42e189cd0dda 0x4405580270922 0xbf405180170036 0x1a543a28667127a)))) (q (q (q (w 0x176c133802f018a 0x18f430a8e7f1b62 0xda004c62f0c82 0x15b46d8802f01ba) (w 0x199c01540dd81fa 0x3f406e86950012 0xda004c5db04ce 0x18e4185866706fa)) (q (w 0xae00485db04ce 0x6c2758461199d 0x15344238ac5002e 0x3ac4518550806f) (w 0x1a441378663006e 0x99c004802b1c7e 0x127c03140098bb6 0x5d4262807f017e))) (q (q (w 0xae2ed840f11de 0x39201bc66706f9 0x7ec6f582e1054a 0x9c03485c30586) (w 0x35ec05180170156 0x1a840158037127a 0x136c3d8839704fa 0xc1c1b183fd06ea)) (q (w 0x185431780ff0256 0x1484066853d066e 0x7541a38ca5089e 0xdfc72481af17ae) (w 0x99c0178e7f0012 0x1152004cdb10bb6 0x1482013c26706c2 0x24fa015c2670bb6)))))) (q (q (q (q (q (w 0xc246d8802b0282 0x18e36c80d08057 0xd9c1e78b3d0161 0x7343b88d1b0147) (w 0x106c2d0814500c6 0x1fec2ae80e88163 0x247c41a809f066a 0xaac3d887150e6a)) (q (w 0x20c57587230552 0x2bcc2d081450536 0x1cd204fc21f15f6 0x1ec457587150e46) (w 0x1241d940bf859a 0x2bec1b3809f017e 0x29b44b789dd1376 0x51406280b11592))) (q (q (w 0x34436c841b0b42 0x294c3e882e88093 0x36c401784430092 0x185428780270c12) (w 0x9bc31c8e610c82 0x16840b885230a66 0x2422a8347089e 0x99c34a851f09ba)) (q (w 0x9e2ed802b0cce 0x1dc4536877f15d5 0x3fc1fe82cd004e 0x7c135803d1046) (w 0xbc2718455089e 0x9bc31c8e611b62 0x5ac0ba800909ba 0x99c34a851f0b42)))) (q (q (q (w 0x7e2ed802b0cce 0x1dc4031842b0145 0x279c50b89c113fa 0x16840a2827513d6) (w 0x147c2d08171003e 0x199c31c86951cc2 0x182401584dd04de 0x176c133802f0012)) (q (w 0x1f4449f40099b62 0x1b42ed8309070a 0x36446d882670012 0x1b42ed8309070a) (w 0xb8a004c2670012 0x25ac480822d0db6 0x153c6c88789028a 0x1d142cf85a10922))) (q (q (w 0x273433482571082 0x244c2eb830903da 0xbc47f877b0012 0x95c30480aa803f) (w 0xbc0a281870286 0x61a013c6db0ef6 0xfd42cf802b8cd2 0x1822024c5d70f12)) (q (w 0xabc3a780ab1b82 0x27340c3842b0b4a 0x2448983090cd2 0x3642031c02f11fe) (w 0x248c03185a1004e 0x24042eb8309003e 0xbc47f83db0092 0x364200fc0091226))))) (q (q (q (q (w 0x200c49587910db6 0x171c1ed8765003e 0x2b1447f877b1226 0x24042eb83090802) (w 0x7e01780090092 0x1e142cf802b0b49 0x1184271801f127e 0xc2440c8009005e)) (q (w 0x171c711401f8bae 0x134435187b0804f 0x131c015ccfb099a 0x7c41f80170cce) (w 0x7e2eb83091032 0x1b44088257030d 0xaa024c01509d6 0x119441f80170cce))) (q (q (w 0x12440c801f0eb2 0x175c1848009005e 0x152c0298ba8803f 0x2eea015c49b0bae) (w 0xac38c87af0e9e 0xae2eb863d0936 0x30c4467830f0661 0x22244468b911076)) (q (w 0x248c1e6836703da 0x9d40a6842b1aae 0x23bc4e68925003a 0x137c48988ff1192) (w 0x984326813b0056 0x152c346825704d2 0x13b431e80d9070a 0x2401780c5003e)))) (q (q (q (w 0x171c3c8401d8bae 0x6c008801c803f 0x12600581868057 0x14e01087cd15fd) (w 0x18e181830506c5 0x167a04fc2db1cfd 0x2b2a051c7550ec2 0x2ae56387e30042)) (q (w 0xafa058c0ef0311 0x8452340bf86ce 0xcfc658807481a3 0x23d43ec8a1280eb) (w 0x37600a800f0032 0x1d603a87cb1435 0x846a240e99426 0x846d888fc81d7))) (q (q (w 0x3c00c87cd1436 0x1f4c50b8979002a 0x3f40748a0481fb 0x23f40048d4481d3) (w 0x28140748b9301d6 0x54007801901fa 0x180206ec0dd12f2 0x18ec2c440e9988e)) (q (w 0x3f612b874481d7 0x2812081c4ff0d21 0x1a4203ac7d700ea 0x1f445c941418c5a) (w 0x6400780750287 0x17642cf4075802a 0x5c45d5414b8f0a 0xd0439741578bb6)))))))) (q (q (q (q (q (w 0x39d20b2c6d30d9a 0x32c456f416f80f6 0x137c27384e30fae 0x1fb422a417780ea) (w 0x5dc0a14183889e 0x843e588f88287 0x137c271814315a6 0x1faa0a1c07509ce)) (q (w 0xf8c0b741778df6 0x3ae2f380ea82df 0x2ab20c3c6671559 0x8457f41898cc6) (w 0x6be0108cc88323 0x132c0fdcbc70fd5 0x83e09685848407 0x46e08d812b11f9))) (q (q (w 0x226044807f11f9 0x4ae6c880110285 0x87e2a5883f0036 0x16cc2ac80e9119d) (w 0x29e20a80a681d3 0x317a111c5e51701 0x19b43054239854a 0xa94243826c8487)) (q (w 0xab40d042478f02 0xc1a035c06b0556 0x41a135c2f506f2 0x1ec6be403d807a) (w 0x1e2424e8cdc820f 0x9ee0108b0084db 0x83a141c5651b31 0x4a4075420f88ee)))) (q (q (q (w 0x1594091858281d7 0x250c67485988247 0xa9437282d702e6 0x19843bc8e7f1472) (w 0x2bb20afc48702be 0xcfc1054287949e 0xcfc1338a870513 0xb9c48182b28523)) (q (w 0x2bf46a887230533 0x1e0c5768487054a 0x2af429f87970db2 0x21403f8e7f1472) (w 0x19408e88f909e2 0xa440dc81b51652 0x2af203fc33f0be6 0x57e215815f051a))) (q (q (w 0x2bb40b689df0c22 0x1e5c56c878300fe 0x47447c85f31b62 0x2a4a08ec33f025a) (w 0x374c0dd8583006a 0x3ae12d863b01d6 0x59c37e815f13bd 0x16145768dd308c2)) (q (w 0x1d4c3c1811d00fe 0x1e5c56c8a6f0386 0x36c45c0853f04ce 0xcfc50d8289150e) (w 0xc34583407f8be6 0x57e2de82ce823b 0x96e26e84e50c95 0x4640c84930021))))) (q (q (q (q (w 0x5da0d2c0ef0349 0x1d4c3a8847108ea 0x4e6005813882ef 0x80641986a30401) (w 0x47630a86410239 0xfda068c0d114a9 0x32c40684289845a 0x1f2c068c7411492)) (q (w 0x16b46fd429194a2 0xa7214fc6530ed2 0x17745ac42a986da 0xabe3c485a68557) (w 0xade245848502b1 0x1e142f081710c15 0x174c2b0859e82e3 0x2346df42bf8f0a))) (q (q (w 0x35e09680d68587 0x325410880ef08c5 0x4c09c4211857e 0x333410886568273) (w 0x1cba15fc5610ba6 0x141c23f42cb8686 0x1d6c1df403b8076 0x4fe09f819e859b)) (q (w 0xf1a02ac02100a9 0x1e2c15e83bb0686 0x3ce0798bbc859f 0x1d8c1fe8d191779) (w 0xdcc34e878b01e6 0xaf45ed830681e7 0xf1a15ec0f30032 0x14a41b980ef0596)))) (q (q (q (w 0x1a7415e86cf130a 0xa541ce42cb8f16 0xb74684830685bb 0x3cc15e86cf0596) (w 0xdcc34e878b0032 0x69c01f8c7c81e7 0xb0427142bd852e 0xaf445f86d302ca)) (q (w 0x3cc1b9869d0f16 0x1d603a8a1282cb 0x3184230416582ca 0x118c14b82bd8d5e) (w 0x1a7436786cd0582 0x1e2c0b2807501e6 0xb860a188fa8597 0x1c3a15ec2bd052e))) (w 0xb044c2805f059e 0x3cc1b9869d057a 0x17e165816500ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16979255381),(2,66527433515093),(4,1139534415212847257),(8,8043748802220925706402),(11,119860593524871),(13,119860593524883),(14,76472860093842898354847876),(15,930967483902603385389214793753),(16,2072663),(19,20106967047813607796497023401151610900),(20,136347495620693),(21,626465669999504545310672756929),(22,1139531666501050569),(23,139103321989303),(27,8302007728900203085969),(28,1139538813930635477),(29,116561655931021),(30,626467785914751193402093904021),(31,8560307180278673342613),(32,136903493492905),(33,15033958464),(36,6715326495144419672197),(37,8486484173537817460935),(38,92367097765991),(39,5679314875989667099701046549880849),(40,15099961385),(41,136347495702615),(42,8120885313),(44,103366958002694579468787734),(45,1008889885388103765),(46,32702415023542671729326757736682542253991788879876),(47,127558852468917),(48,1117002664724045849),(49,102816216842384),(51,1044951675205755049),(52,109962438058089),(53,160630392782161486840649955701680819585031),(54,1013428127551529120),(55,9335101960971188109525),(58,163),(62,136904767750198),(63,1121520016568819836),(64,76169742915970285777748092),(65,71939609662750368669941926),(68,7895895594564756512854),(71,9334921795541790883999),(72,164716274055711358896932414646899735429137),(73,26599578147827425648984095),(77,92362802389045),(78,1785000614852978234564148115701768),(79,1013416029903380537),(80,8486204919017993052181),(81,999917878962077875),(82,8301976199304294498320),(83,309511609325692409056575504413),(85,116554742816852),(88,7895918115861831000198),(89,1785067471473855432441669295087623),(90,8458210500013480715471594657038391),(91,139102986289314),(92,1135026966690889852),(93,544992185599828041),(94,136904298799287),(95,2352974934330993490893130210418708),(98,1491011),(100,66800826099900788803485832),(101,6641530511650326749316),(102,1139531664957128864),(103,1900515981800990661580313696411565985683051305165111050246),(104,136901278269492),(105,9298172442926567202940),(107,7969952822022145908869),(108,1139528917520589001),(109,626465669999509052758724870296),(110,1335320),(111,515044718053547161499015979150),(112,7379400274594278998037),(114,1035947774888738918),(115,725166958697775132),(116,26297272838395678129823769),(117,68010047306118525212631188),(118,9150287705672744869909),(122,549711270910478344857154977934),(123,109959283810345),(124,136904298799273),(125,126457259827241),(126,8302007728900270465183),(129,8302034751047857709216),(131,6003850765341599136528846695989273),(134,16644833400),(140,1139534413736198301),(141,7896021699202881994838),(142,2821350558467927265668715135320580372308369416),(144,990909030104375449),(145,990910679572979859),(149,981897982155833478),(153,31133049917339089525612569),(154,139102516584605),(155,14227873876),(156,810733705035423879),(158,16644472884),(159,46527036750386583579809805618376785940),(160,8302034752697594978464),(161,80273342496881),(165,9187491980683735875782),(171,1013428126947205273),(172,262470492295739760873408970758),(174,8264843990133075779605),(175,812120101642940573180854870041),(176,1040435979809603719),(177,10604191774),(180,3434472669205577010997255577311417814017540102),(183,693273021504119760228584726550),(184,9187478468235585904793),(185,6957158679337665959704388629356582),(187,76171514226783162879090889),(191,136905708282057),(192,8191327264457945768071),(193,106115355680928),(195,74357239914028594649227399),(196,74357239927539943622721671),(197,7896021713497137275014),(199,58337386136381010359820311),(200,136347764326487),(201,623989487689483388551901184148),(202,693273021061321328070676889617),(203,26599578147827425649008671),(205,1139531663682142370),(210,968391031363133587),(211,1044959371854258309),(212,13423345736),(213,136903493329049),(214,1139547610023370905),(215,136352327729239),(216,12886147096),(217,693275741697817789794676277265),(222,16711753817),(223,761165517469425716),(224,16980402396),(225,9113664467040757555333),(226,869283245211238428),(227,126457259958377),(228,9187491980683265704089),(229,92362802372633),(230,14228070484),(231,9187491964736656031892),(232,157905641483476941663405030148112050716677),(233,16980345037),(234,1335348),(235,16980385997),(237,9076811512392852299977),(238,136903425572948),(239,136904701550793),(240,1139534412461129885),(241,103366958029716727928602697),(242,139104060211364),(243,869299743725289634),(244,959350843269759088),(245,1013416030574493855),(246,1396146124611641369),(247,84931392682915294410383382),(248,14647106643980540108804),(249,16711868617),(250,548888),(251,8302034753246746378385),(252,18270643936148570696208414634542029035292711919636),(253,1135034664614502596),(254,5829873772402676318229),(256,9335174015816044159133),(257,76170886942904115770474692),(258,732891938021731965830582026247),(259,1117002666804584489),(260,1139534415213011077),(261,16912449601),(262,16980222149),(263,7969952822025367265413),(264,75263823593770421912248452),(265,15436062822),(266,119688268305299409180672066),(271,1013429776953229513),(272,9335174015816043831444),(273,136904298897591),(275,864777999537676313),(277,76472675527316920062967953),(279,2089306092920198452038083394478102),(281,5679292592765584805315171336822809),(282,1017930627264356516),(283,127006747729957),(284,767558491468895913001538101270),(287,136902688039081),(289,9076784491345179041942),(290,11437373169657520111635),(291,17282053251296826214083571497975488534),(293,860288146289737887),(294,13872496536165005320245),(301,1135030266232430748),(306,6916593860130362618856494126784550),(309,74356059173766546995822742),(310,8523409190731657134287),(311,1013430876934627488),(312,900805695502098460),(313,8302025742199201210521),(315,135252212474006),(317,991319),(321,972894630655205523),(322,15033376864),(323,1135044009791553638),(324,18777130473263230261707873802910859281),(326,16711753881),(328,16711581748),(329,139103322153133),(332,18278994567678179387066090858771431432),(334,2150098843603716459575852614696964),(335,37782510945686461540909076),(340,2150098842696874520912291057254404),(341,136903627710633),(342,84931392511760914035556374),(343,1071984270166909126),(344,11437445230550093045801),(345,108202919607636518030991401),(347,262474421489152474352848510994),(348,65894242622850079749456006),(349,139102986346665),(350,70126036425336046155350150),(351,9187478468785342161058),(353,7785431311701242953865),(354,138555109081201),(355,12618009843414642122777),(358,1130538759152394406),(360,1035920281392980070),(361,9297978755151536250903),(362,68009715161141307633746065),(363,15643230826159879274527),(364,31435871735624144177979454),(365,1013416030373167263),(366,99517749108884),(367,574470677118448066485179187353),(368,9798992004),(369,20106967047813607907163977044795269142),(373,3434472669205577010997255577311419462680887300),(375,2393557092255555536847344857432084),(377,8264952076524132671509),(379,1835129),(380,9335047902374241239068),(381,51509734935509093791522631834990166022),(383,307041168638452088749129244700),(387,102266259734690),(388,16980386011),(390,810733705034899477),(392,2535541386516779351824868166516756),(394,900803496478711895),(396,7969898762884168753285),(398,16711999657),(405,1139534963693428900),(409,12953321521),(414,102762974739760578751537172),(415,139104932864213),(422,8117549295912521187534),(425,93091568025199964062130196),(427,5679292592766211999118377204523028),(429,1117002664724062233),(431,869296994543485073),(436,20106967047813607907177487843408904200),(437,119861063303365),(440,1572985),(448,9076798001593164415059),(449,138004548583588),(451,56498437090246746967971531993240739860),(452,11363464596172608667668),(453,1135042911354323140),(457,534855084371945943980223701127),(458,972894629648400537),(467,14362001473),(468,11437260579666835849238),(472,819741999438700567),(476,12885925952),(482,1107989974220185750),(484,16644833376),(488,93696104703966975753576489),(489,8523265057398753345686),(490,972894630990749843),(492,14362869846),(494,164716274055689075975598083999846201761812),(495,13422567496),(496,14362288214),(498,2031713),(499,139102583201877),(500,900803496478711893),(501,8376890210369236453171560085528607),(502,139102583947348),(512,9335065929974743187652),(514,136904767832118),(517,9150485859658302169097),(528,139103322144852),(541,3467926510924654673666570325428976252306505748),(544,123708011634847),(548,8194826371812669375923766975070212),(549,16913006713),(555,9076770979996205965462),(560,887298196832829572),(595,1035941177416278150),(611,1130525566757953671),(618,702645112270397461),(619,1139516820744831124),(625,932334193106534532),(632,9297920205609078169724),(635,7416460411876467294344),(638,990910129817165977),(645,9113736524087724253348),(648,1139532208941039644),(656,1139534415280054432),(670,9334921795541790883988),(671,136904768757913),(681,123159329702032),(697,12544200349672429617172),(703,8560307183028324827285),(720,999917878962077846),(744,120960709206217),(746,117111478493331),(771,1139534415213011092),(772,106115020169376),(776,16711876777),(804,93091568025198314727579668),(807,262472608284849956897687650308),(811,1121517267924459668),(824,770057041009729445582315241480),(827,138553498476640),(852,900803498021822473),(869,139104060448981),(902,138554371571884),(911,1121500773102297238),(916,33551491928950896100589612),(923,11437508280944943357974),(930,8302007728900270194847),(974,869299742987010207),(986,7969898751338826875015),(1007,138551350992993),(1008,74962182511230070920511590),(1017,106113745019025),(1018,1787965337157812228),(1019,35062427851553545898213396),(1021,1823994134176776196),(1022,1842008532686258180),(1023,3514711),(1025,3383607),(1026,3547445),(1029,869295344269394065),(1032,1013428127551529110),(1033,3481873),(1034,684608721716158485),(1041,869296994543542434),(1045,3514649),(1046,3547417),(1047,10367597124669789364246),(1051,869295345141809302),(1052,16712007863),(1054,968391031027835033),(1055,1013429776953188487),(1056,9335065933273478979741),(1071,3481897),(1072,3547433),(1073,1121480428244172854),(1075,136352327729265),(1079,16913072200),(1080,1121512868871053481),(1086,2531609),(1091,2548009),(1095,3547447),(1096,27381252195),(1099,15033409632),(1100,16913268832),(1101,16912351329),(1103,2064481),(1104,693273021061321325871452291079),(1107,9335178507317620768927),(1116,3481929),(1122,126035018231867610875183154),(1127,11363577188362450542617),(1128,11363739315200122454036),(1132,11363577185613537116185),(1134,2393611563733162676467502080507924),(1136,15235195044),(1142,16913268860),(1148,1134987379439861884),(1150,963850593599782998),(1153,2941225),(1163,8302021240249377882269),(1171,1117015861279785073),(1180,126456051982423),(1182,9335169517714511872120),(1185,3481959),(1191,1013430876867518665),(1225,981897982155882520),(1230,106113543307280),(1268,2454463747326441678224943078383636),(1277,16980336797),(1279,117110136447123),(1285,2353014557480190524965911041089556),(1319,16711999704),(1391,1008926177124515936),(1408,2064505),(1411,1866199586675050582155596822380552),(1413,255044967753976253774043537433),(1414,26599504225741491178561561),(1418,3383639),(1421,2547993),(1422,19607897943394122334570776875350802452),(1426,2810137),(1427,8302007716801951219860),(1428,972865490711134341),(1432,102762974726247580644745236),(1437,762606125262424593148619759641),(1440,8302007698110253547656),(1446,136905708208297),(1447,9150310206077084893214),(1452,136903694819497),(1456,3416405),(1461,1062973770363863209),(1462,954862087519248519),(1467,9150274193224595308596),(1469,689132664120836148),(1471,103366958002694580072947734),(1472,16711876791),(1474,287233222348656069942127542292),(1475,3088693),(1476,12148162581),(1479,16711868629),(1480,3416373),(1486,7895931627206777421888),(1488,17281748995341499459303909360840900616),(1494,3383655),(1495,16643981377),(1496,2150098843603716468584700197396484),(1497,7859209291242790887558),(1498,139104999973021),(1502,12282405012),(1505,972894631594893460),(1510,1044959372659728548),(1514,10201341976),(1515,7969961813278951940243),(1516,93696104730989123407650835),(1517,12282405037),(1520,12953444519),(1522,2793801),(1523,93696104730989123407880230),(1524,1396151622304178214),(1525,8191210140077483212833),(1526,16577372329),(1527,84931392655893696445202454),(1529,9076667379610442522774),(1536,117656133574742),(1537,103366625961301253502320695),(1539,841837009926003066741935742996),(1540,157906306158329487247986210662206088093716),(1545,106114684543133),(1549,106114617499808),(1551,12282405028),(1556,3481969),(1560,93090424309049696622772249),(1561,12282404885),(1562,2695449),(1563,99438428704291852191825940),(1569,11437233557518174904345),(1572,2433305),(1576,19275672138467955724196192034754838548),(1577,136353804632183),(1580,14362091606),(1581,12885696576),(1582,1572961),(1585,65289669037080275546341511),(1588,1013430876733325513),(1594,109957673000977),(1596,1108009767241474203),(1602,812122821762932697843544301585),(1604,18777130473263230519975806581998821396),(1605,732894658104826098746225115161),(1607,16711950537),(1612,108203214782563847118676038),(1613,693273020434010430175254290440),(1615,12214837302),(1616,9150409318807683252344),(1618,139100369068205),(1619,841837009925958029095454613524),(1622,139104932790453),(1624,16711950551),(1625,9076798001593970114583),(1627,16644022392),(1630,16913465464),(1631,12282404997),(1632,123708011692189),(1633,1121500773102297223),(1635,9298122900031526633561),(1638,990910679573217413),(1639,1139534415213011140),(1640,136903694934217),(1643,136905708282069),(1645,103064763441275221303656456),(1651,9150553421901131186296),(1653,9076811514592278274246),(1657,2810153),(1658,7969808689242353901701),(1661,999917878961578119),(1666,2040039),(1670,959382182840967316),(1674,16644571256),(1677,12214804534),(1680,963880278937100359),(1682,41211057931422660685249863994376003623),(1683,12953321535),(1684,79169199677481),(1690,963870386419851397),(1694,864770297587703849),(1697,20106967047813607907177487843408920584),(1700,136904298651801),(1704,1134986279256465449),(1705,9335065929974743187604),(1707,1139531664151838868),(1711,812120101089506725772310945817),(1712,16980345043),(1715,968378385771700374),(1719,999917878962077719),(1723,886400735277397600362400391175),(1728,217894373905014535678849130504),(1733,17281748935912820717348933904443293704),(1734,262470492037476332793527459884),(1735,108202698242201285109932073),(1736,119860593524848),(1737,1121515611743748120),(1742,12550840489),(1743,7895918079571503816727),(1745,102763306749625409193877529),(1752,16711868569),(1757,16644374568),(1761,4300366066397728973297321344311428),(1763,106115154313375),(1764,136905708208329),(1765,4990042280206309504225034221305990),(1768,15033761832),(1769,972865490711117959),(1770,135805256892580),(1778,117110136520837),(1779,9076770979996407218326),(1787,136903493492919),(1788,1835073),(1789,287230502265566441726428758036),(1800,113643491687322916674248729),(1802,9335047858390890127381),(1808,10201538584),(1811,16712122537),(1812,16711606441),(1813,26599504225741491111436313),(1814,4300366067002634613973448747712537),(1816,711654505246302225),(1819,12282405033),(1821,954848886466486293),(1832,136904298537113),(1834,103367511432038389324652566),(1842,12617969311018800898073),(1845,972865490711109768),(1846,93997819650032720083730440),(1848,17115595451297405072822095441796710408),(1854,11437733457627709693977),(1855,15100870713),(1861,28317776252625949069271216343367043711735101964292),(1873,139104060448925),(1875,693273021577830168731614085127),(1883,693273020434064473370916978695),(1886,12952412193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ce18a85cd1561 0x2b5a0b2c35b15ae 0x2f6c0f341af835e 0x1d41b981610583) (w 0xb2e1b88d1482c3 0xa5417080ef07a5 0x2ef460f8161052e 0x17c03a86ef0596)) (q (w 0x47c09882e080bf 0x2624001898a81df 0x28a40018a2a823f 0x58614a832a8263) (w 0x1aa41738d291a79 0xba63e98676859f 0xbd657d892715fd 0x26e456a8559014d))) (q (q (w 0x28da17ecac715fa 0x2b5a034c069040e 0xda103cac90006 0x95c047430184d2) (w 0xd8c19c80f4811f 0x42464d406380c6 0x13e1eb804e81eb 0xa5c1cc83770285)) (q (w 0x1341684143873e 0x5c63368170809b 0xb520b2c18d02c9 0xf5c099425584aa) (w 0xb463c38bf28267 0xf420c4c5670311 0x18cc03742d58796 0x7e3b2801e80df)))) (q (q (q (w 0x5ba0afc6e502bd 0x16e4027416f8b8a 0x5ce3bf8172809f 0xd5a132c77f04c9) (w 0xf34119430387ae 0x2fe1e680be8467 0x41a0bbc5e902ed 0x1d9c17141078dca)) (q (w 0x9e3b2802685c7 0x4fa123c6e5048d 0x45c0e8413f831a 0x2462e68090822f) (w 0x472035c15100d5 0x16cc21d411d831a 0x7e60c681f883a3 0x13da182c0031601))) (q (q (w 0x2d45334095812a 0xeba05ac70b0e12 0xe320e8c36703a2 0xc2e1b383cd0ed6) (w 0x2262189c64103fd 0x2cea18ac2670006 0xeb2192c76b082a 0x1e42193c3f107de)) (q (w 0x67a194c7650b86 0x1d12038c071021e 0x2ba2081c6690206 0x2b3a195caeb0fa2) (w 0x12c0a5432f8042 0x394333894f0d1a 0x1edc3ac87190bb2 0xcbc3208309176a))))) (q (q (q (q (w 0x167c2a584a681cb 0x1d3c26e868d098e 0x394195414b8eb2 0xcae0108a3881cb) (w 0x176c565830515b1 0x349c1d6432f8bce 0x19940a0433186ce 0xcd64178c088283)) (q (w 0x1dc6428c35033d 0x55441c8a6e866f 0xd0656c853f1332 0x331c2de807f1331) (w 0x28e437e83408687 0xd267288a388683 0x23621a5c0f91471 0x389c6ea8a6f04fa))) (q (q (w 0x15dc23486fd1c52 0x20145b0876d0222 0x1b7447188db037e 0xd5e55e855916fe) (w 0x28e41ab831d15d9 0x2b2c1a4834b1332 0xc7657e8ad90682 0x28e418e85e50c21)) (q (w 0x3e41a18abc863b 0xc7656c8a39063a 0xc743c285d91699 0x8bc143431d9472) (w 0x1a42117c5af0ab2 0x341457643418c76 0x1d1428f80b88687 0x17cc0ab81710206)))) (q (q (q (w 0x82c543410384a2 0x78c67982e682af 0x29bc1438171854a 0x1bac03c864d1a92) (w 0x2bf46a889710d22 0xc74028854d09fe 0x156466382510be6 0x2b6455e807f1596)) (q (w 0x121c14c42878206 0x2bb453782a50e46 0x25c403c8a4f1a92 0x2e42a48afd1aa2) (w 0x2af43cd82870db2 0x17cc18e805101a6 0x154203cc10315b2 0x286c1058a870fe6))) (q (q (w 0xa3403c84e109ca 0x2d045948dc280f3 0x331c46e8145036a 0x29543b68115051a) (w 0x2b643bc831d0592 0x2b2c30a864d0206 0x2e431f89bd0c6e 0x1a5c0e486650cd6)) (q (w 0x34e2f9825100f2 0x5c208ac28d0131 0x21455e8cc71aa2 0x1441648065022a) (w 0x2b2c2ac864d063a 0x199433580b90c6e 0x2b6403c86970392 0x29bc3cd86d90206)))))) (q (q (q (q (q (w 0x9443aa8cf51a92 0x34c3cb878315da 0x5b447c40798be6 0x33d403c8e6b1682) (w 0x17cc06987970eaa 0x1fcc0ab407984a2 0x8ba03cc0791436 0x277c53782d30856)) (q (w 0x1e418e8ad91a92 0x2af42f9807f1596 0xea203cccb1051a 0x2b6205ccc8b110e) (w 0x1e44cc81331962 0x323c55e40d3863a 0x277a069c34301a6 0x5140a783c50496))) (q (q (w 0x67a081c9991436 0x2dfc58a88251712 0xdcc02f8aed0206 0x29bc3c3805101a2) (w 0xc7455e807b01a6 0x15642d580791332 0x179456585d915b2 0x2dfc592816e80bf)) (q (w 0x144c0ac40d18ab2 0x15dc0f18d5f067a 0x20a45b08b151172 0x1b942ac8827104a) (w 0x30dc0af4103890e 0x19740ac41158ab2 0x2c5459881e30bfa 0x156445b88b516c2)))) (q (q (q (w 0x90430d8b3082af 0x163c46d87d916c2 0x14dc2a181590cb2 0x19cc0ab8d5f15fa) (w 0x121c3be86e50ab2 0x1ec57b81030346 0x11b43fa884300a2 0xc7403c8999022a)) (q (w 0x5240a9814f1556 0x16ac18e8aed01a2 0x266408885d915b2 0x1794565876d00f2) (w 0x1ad4377807c80f3 0x17c55e80d300f2 0x17e0698a6f1702 0x17c06980bd14dd))) (q (q (w 0x158c3168c6880bf 0x1f641182ec80f3 0x1f205ec7d315c9 0x2bfa03ec28f1b3a) (w 0x742069c05f060a 0x1db43be8155054a 0x20604680808207 0x4563b683e318a1)) (q (w 0xbba069c0d311d9 0x2c9a0a4c111029e 0x2bfa0abc0bd065e 0x2b2c0ab815f8356) (w 0x1f4c0af415781a6 0x99c57280d31596 0x34c1ca8aca82db 0x1d8467a416d82da))))) (q (q (q (q (w 0xcbc05e40d781ae 0x34c565815f02da 0x34c0d58aca817b 0x5b402a8afe82db) (w 0x5d40b588f880ab 0x2f402a8a8682d7 0x6ec06b816b15b2 0x179c02ac12f036a)) (q (w 0x99c22540d795ca 0x2b9402f8aff01ae 0x6dc1ea808081af 0x181467d4081825e) (w 0x158401a81930132 0x55c56c84fd107a 0x35c339826304b2 0xd609781b700aa))) (q (q (w 0x15606b87df02bd 0x6da01ac081006a 0xd409789ff09e2 0x20f423e816a806b) (w 0xd402a80bd15b2 0x2bfc3e980d6806b 0x56201ac0350bda 0x15cc2ba855b0aba)) (q (w 0x5d42ef87b480ab 0x2c046d88afe8103 0xd456580d315b2 0xee01d8322806b) (w 0x2282039c0730981 0x35e02a80bd82a2 0x55e03b82251a85 0x2b5209ec2910279)))) (q (q (q (w 0x17c476415f8f96 0x24cc39b879082d7 0x1dd4412882b1006 0x6240c3801682db) (w 0x23842bf839e82e3 0x64e1b782a8830f 0x2b520d5c28d1571 0x1f3457041b783e6)) (q (w 0x187c619829e8393 0x2b54563800301a6 0xb444ed41d195c2 0x2b2a0f1c145029e) (w 0x34a105cad901a6 0x2b54117c0030f9a 0x9062f785dd15c2 0x1f34125cc8f15c1))) (q (q (w 0x4f41208cad15fa 0x17a4656889a8483 0x904563824b04a3 0x1002120c13d1572) (w 0x2b1c02f875308ea 0x2e44081832502fe 0x2bbc15283af1112 0xd9c08485ef1546)) (q (w 0x16cc17e417f82aa 0x2ba40ef8021158e 0x162c4ca836702fe 0x323c55c417f9372) (w 0x5fe3c0817e84b3 0x2f0c5e6803d0405 0x39542408ac708ea 0x1d443a98653058e))))))) (q (q (q (q (q (q (w 0x22343ff86fb1b92 0x28d41bf82a5075e 0x5543c083670396 0xf45278ae8807b) (w 0x334456a8b8114d6 0xcc201ecb59132a 0x80e1e6878102aa 0x29aa131c701080a)) (q (w 0x223c03a82031016 0x34c30f857511ae 0x2b542ac8ae10006 0x25b456381110eda) (w 0x98c51a81cb0366 0x15d446b888f105a 0xc06985590c3e 0x2b54563876d0222))) (q (q (w 0xf42d585dd0bd2 0x2b1a01ecae1132a 0xf2101cab91bee 0x9040d58ab904b2) (w 0x187c0aa829e807b 0x21f407a42598222 0x16cc6fd4263864a 0xc44d42878222)) (q (w 0x3e45708251158e 0x19540f7804e851b 0x92412e89db12da 0x156457e831109aa) (w 0x5541288ac70006 0xa3451a83d70f02 0xf412589950436 0x2ae40db81ab1572)))) (q (q (q (w 0x2b540f181d083df 0x2e042f785dd0bd2 0x2ae40f78a6b06e6 0x276a0e8c1ab132a) (w 0x6cc0a7896d04a6 0x8fc51a81cb022a 0x187c60388d7105a 0x444001855915fa)) (q (w 0x80c2dc821b0eda 0x6ac4ca8ab9007a 0x4520e5c1d1027a 0x53c31485590b66) (w 0x276c57e8ac70212 0xbc66b8a351372 0x2b8407c826104ae 0x2ae401e821b0396))) (q (q (w 0x74409e81ab132a 0x45655c81b70f0e 0x2bf20e5cb0d13b5 0x104563800304b2) (w 0x3e457082ab15aa 0xf34130817e8083 0x5fe4ca8041146a 0x2e44192802115f9)) (q (w 0xd9c1e68233104e 0x2ba20f1c995027a 0x209456383eb03be 0x25b432a804f0292) (w 0x26e4073825d13b6 0x5fc57085b903c6 0xf3410d84430f02 0x4545358041146a))))) (q (q (q (q (w 0x6ac4ca81d1027a 0x2ae40db803d1572 0x3644a78d90807b 0x2c04020c3090c72) (w 0x171c56a8ae1158e 0x3642027c5bf0b96 0x175c184806d0a42 0x86c12b81ca81b3)) (q (w 0x2b540208ac701b2 0x2c043e98ae10042 0xf455c8afb009e 0x4561308340809f) (w 0x2c04010804115a9 0xc9c19682fe8083 0xf920a4c3af075a 0x24580417f807a))) (q (q (w 0x9ec56a41b795c2 0x13c4ca817f036e 0xb82027c03d15f6 0x20618c8bd70102) (w 0x2dec1ea8dd305c1 0x20456a8305158e 0x4f413385f10632 0xf413d8afa8103)) (q (w 0x2b5406c8b00836f 0xf457d8ab9036e 0x13473e807c81b3 0x13636c83db00ea) (w 0xa6c30a81c10da5 0x200c2158c431812 0x12640a6819d104a 0x1f2457e804d0f12)))) (q (q (q (w 0x67436c88251006 0xc1426a8ad5004e 0x10456387650b8e 0x98412b89db029a) (w 0x4f43ba80d90436 0x13c040899507b6 0x9e01e8afb1572 0xf401383e515c1)) (q (w 0x1060bf8ae0804f 0x29ac026c02f1601 0x5f4170404f95f6 0x13c020407d830a) (w 0x2662013c03d004e 0x188c4d7403d806a 0x841f040418c3e 0x20601884e2809f))) (q (q (w 0x2b9206ccbe50ae5 0xc566417d80be 0x6de2a6869682ff 0x72e4d780031361) (w 0x16020e8c5bd0605 0x262a0efc5610ba6 0x14fc56641e38042 0x364c3cb41ef9316)) (q (w 0x5fe0bf8ac08407 0x3141d681930751 0x51422b42338742 0x92e0aa8d9e847f) (w 0x152c2a3883f0571 0x94e3e783b884a3 0x5e00d80170255 0x5a095c25f036d)))))) (q (q (q (q (q (w 0x97c0958917006e 0x4ae1148b0c806f 0x5a0dbcb6100a9 0x29ea12cc6350c8e) (w 0x1f6453d425d9bf2 0x2234415819e84bf 0x18cc3218016851b 0xa661e68b1c8523)) (q (w 0x5340f68b1b02dd 0x67443e830a853f 0x1f2c02f42a9879a 0x16143a987988557) (w 0xae623a86fb0bea 0xb1e0018ca701a5 0x5f2164c78519d5 0x1f2c19542d18f96))) (q (q (w 0xb4c5c78a2a85a7 0x32c409842d3946a 0x28d43e582d31472 0xa441b581de8263) (w 0x4c60988dd085a7 0xf72176c1291a19 0x5340ab42ef8eea 0x124c1c942fd8eea)) (q (w 0x17ac23a82de85ff 0xc0e3b5864885bf 0x4f2098c1311b75 0x1c7c09e4127824e) (w 0xc661bb813c8623 0x5a18eccbf0279 0xe5c09e41d383a6 0xc961cd813c8647)))) (q (q (q (w 0x4f2193c3990279 0xe7c09e412f825e 0xcb61b9813c8657 0x4f2197c3750279) (w 0xa5409e428f851e 0xa5e14b813c852b 0x4f219ecca50279 0x238409e43419942)) (q (w 0xd2629e813c8687 0x4f20c5c18b0279 0x359c09e434b878a 0xd6e5de813c86af) (w 0x4f21b1cc1f0279 0x330c09e436b9aae 0xdbe26b813c86db 0x4f209ac1350279))) (q (q (w 0xdfc5b643739766 0xdde1bf8e2c86eb 0xc32179c37f05e5 0x38dc09e430d86fe) (w 0xdee304813c86f3 0x4f21bec50b0279 0x6b409e438590e2 0x19e033813c835b)) (q (w 0x4f20d3c1a70279 0xaec09e439197da 0xe4e656813c8577 0x32a06dc37f01b5) (w 0x48c09e40cb86fe 0xa0e141813c8247 0x4f208ec37f0239 0x23c09e42c18582))))) (q (q (q (q (w 0xaf615e813c811f 0x4f205ac37f0169 0x3bc09e42dd85ba 0x4e61bf813881df) (w 0x4f20a1c1430279 0x58409e43959bca 0xd601a813c82c3 0x4f201ec03d0279)) (q (w 0x61c09e411b8236 0x25604a813c830f 0x30c209ec37f05bd 0x9401185770e96) (w 0x960ee8ac88047 0x374a0eec02915ad 0x54475b42df86ea 0xdfe13f838886eb))) (q (q (w 0x2ec21c4c07701e9 0xb561b383af05aa 0x2b321cbc7470d89 0xe5c2ba43998fae) (w 0xbee21282fa872f 0x322a146c28d075d 0xac4445885f0666 0xa941e6844f0836)) (q (w 0x258a199cd05159e 0x322c566835504d2 0xac4445885f0fae 0xe6e15283cd0836) (w 0xf345f3842505a9 0xe6216ac28104fe 0xccc1cecab1191e 0x2b3c1cd839c8667)))) (q (q (q (w 0x322c1ce439b9a0a 0xccc1cd844d068e 0x2b4416a888b10be 0xa941e6877f1522) (w 0x2b62199cd05159e 0xccc56a439b8f96 0xe7662c8acc8667 0xccc46c8abf067e)) (q (w 0x274a199cad50736 0x18442fc82db1c56 0x6345008abf0b8a 0xcfc1cc439f9562) (w 0x217c16a81068733 0xccc43d88811006 0x1dfc5488ad1054a 0xe8e1e68d05159e))) (q (q (w 0xb6c30883990bf1 0x28ac0c68a0115b2 0x274c3e58ab10746 0x2b5443d880303da) (w 0xcfc07c839e8733 0xe7e50081191362 0x28ac1998c8f0731 0x57e0af8ad9073e)) (q (w 0x2b5a199cc59159a 0xe6656683e11a92 0x7bc2f283330709 0x38a437e861114c2) (w 0x274a07cc0f90ce6 0x2b3a199c9d10006 0x87a1cfc0250006 0x15646d1421f8a8e)))))))) (q (q (q (q (q (q (q (w 0x15841a643a38b66 0x1d745e143a58b9e 0x134c02b8373057a 0xeba02bc2830996) (w 0x179c07542839cda 0x6c0d2881081d7 0x6e2e886370c5a 0x2f0c2668cfb0101)) (q (w 0x2a0a040c56108ea 0x199c04041a5804e 0x1d400b821f0022 0x174431b862d0bae) (w 0x171c2b940118036 0x34a00dc9d103fa 0x1f4401340818006 0x87e3aa832481a7))) (q (q (w 0x152014c3050051 0x2d841c342bd890a 0x1e5a1b9c76d1722 0x200c5f4821f843e) (w 0x298415282e710b6 0x341456785f31a92 0x39fc515806506a2 0xd9c1aa828286a3)) (q (w 0x514152877f15aa 0xe640e78a61043e 0x258c372835114f2 0x2245158e7f1562) (w 0xc4019808b011a 0x2b3c56685f300ca 0x2b62019c00d1a0a 0x2e441c68415114e)))) (q (q (q (w 0x1d3c15283af1112 0x280430887971456 0xd9c6828acf0efe 0x19cc1cc8a610be6) (w 0x3e404d40898eda 0x46c4d88abf0112 0x34d407f8125025a 0x2ca453081bb028a)) (q (w 0x19cc53c8b9d0732 0xcc1d3800b0be6 0x19c4158400b8ce6 0x2643f989d30856) (w 0xb7c47e8e6b00ca 0x2b6403f81ad0232 0x1b641528ad50f96 0x99c0f78a61191e))) (q (q (w 0x2b3c0c68a010732 0x2c2f986731a0a 0xf6473f8a2b15ae 0x2e56b85f30c22) (w 0xcbc0c14033873a 0x2261f0803280ff 0x2b5a045cb010589 0x22c027808d8042)) (q (w 0x1bec2b084ad004e 0x175416185eb09a6 0x6ba013c07508ea 0x134c37d802706e2) (w 0x15842ea82c308ea 0x96a013c0750bd6 0x13fc325408b8042 0x4f437d82f48133))))) (q (q (q (q (w 0x158c01382510132 0x1c3207cc0750baa 0x8d45b5828b0a02 0x46e013875d08ea) (w 0x3e409482b905e9 0x158c03a802704a2 0xba207cc11b0baa 0x17542b1807504a2)) (q (w 0xca07cc0f9004e 0x1584027811b8042 0x9ec1f040f981f2 0x4bc15c8125821a) (w 0x1584013825101f2 0x9e2ea80750ac6 0x18dc41f8c63002d 0x214090847500f2))) (q (q (w 0x9c10785d505c2 0x181404c40798bd6 0xbfc2d084cd0522 0x2142f581750936) (w 0xf8401082e88133 0x175417080790132 0xbb409085eb041e 0xbd207cc475004e)) (q (w 0x147c148838b1b92 0x11d42f580790986 0x9c09084ff01f2 0xa443f18afe825b) (w 0x22c09ecafb15c6 0x21409684cf0df6 0x1e404c80f90066 0x17ac10785d505c2)))) (q (q (q (w 0x11d401382ed0242 0x1bec24b813c8117 0x3e404584d3099a 0x1754170808500f2) (w 0x4842f5820f08ea 0x92c5304027804e 0x55415440798762 0x22e3508324810b)) (q (w 0x26614d82a50fc1 0x3e657187e30321 0x5a203ec07d06ad 0xc406441218542) (w 0xa5c1b540318182 0xb240c484a68193 0x12a096c7850bb2 0x1d642cf868d0296))) (q (q (w 0x52e3e78080827b 0x4b668284e50259 0x33420b4c2970649 0x12b406941758bae) (w 0xbbc03d8a5c81a7 0x5a0c4c21d06d2 0x18f431780550a1e 0x62471041af8c2a)) (q (w 0x39fc09880d301ee 0x34e3b88765005e 0x16a44c9849d0095 0x1d643d285d70a02) (w 0x1edc34886930e9e 0x1d2c2ba86150f66 0x25fc1d483ab028a 0x1bb4102404b805e)))))) (q (q (q (q (q (w 0xc5c1c188a68313 0x6ee0f584550e36 0x7ae38d829503c9 0x58c03a84690375) (w 0x1bb403d83690436 0x1dc43b28e7f0262 0x1d40f5879c8377 0x388406981ba83d7)) (q (w 0x7e4116895e8377 0x9345c388d083df 0x874447814883f3 0x7e417789e9126a) (w 0xd9c0a683db049a 0xc1f3800a8293 0x2c01383ec8017 0x5d44cb402783c6))) (q (q (w 0x69401380090fa2 0x167a013c443095a 0x1edc3a787590d0a 0xc2401541e38f62) (w 0x3600680488057 0x200c0f6801b13b9 0x664413882516c2 0x132c268846900ca)) (q (w 0xe4437f83cd1c76 0x1a8c268401b831a 0x76c00d8097099a 0x74009856902ea) (w 0x86c1308615001a 0x253c18080fd028a 0x124c2a3881100da 0x6341d087190056)))) (q (q (q (w 0x362eb8011004e 0x175c24981e300d9 0x18f43db4011801a 0x3600680110056) (w 0x840af4011809e 0x4410380270027 0x81c2f78393001a 0xb2006c00d0022)) (q (w 0x3600685e30c72 0x4c40348e110131 0xebc14d834506b2 0x20ac20d88031266) (w 0xc1c0ce8299104a 0x314c0b280750023 0xe419f871b0f4e 0x149c03c86cb0f66))) (q (q (w 0xe84333852d0a56 0x86c1e68367001a 0x6e31c826f04ae 0x1e9c62981650021) (w 0x1ecc01c833f0e36 0xd9c00683a10d96 0x1e403a83cd0c72 0x4612b821b0742)) (q (w 0x82400ec0cb0b41 0x1494291851f0022 0x984139801b0d1a 0x4607f863904de) (w 0x18e40088d610b05 0x17942e7808c8023 0x442e7804f0022 0x160c28f801c8023))))) (q (q (q (q (w 0x15842e781150d1a 0x844c586670412 0x4631c82730022 0x6e7108009009d) (w 0x4408f8cb1132d 0x2408d401d8036 0x4c00dc01b003a 0x2362009c011040e)) (q (w 0x19040fb401d85aa 0x87411289bb12de 0x3632013cb0d0436 0x321418784f30c36) (w 0x233c46c80550756 0x2e445b088031172 0x1ac41388251052 0xe84062822d0712))) (q (q (w 0x1db43bf83cd06ce 0x25ba015c6dd0222 0x2bec152802b0fe6 0x9c4ee82db0262) (w 0x2bcc03081191376 0x32c45648abb142e 0x143c00680130cce 0x2b3a009c01b0022)) (q (w 0xae0018d051962 0x199c2d48759114d 0x20944018330805b 0x4c4016814502de) (w 0x2d3c16d801b079a 0x12743bd802713ba 0x2bac03086670f12 0xac1038abb142e)))) (q (q (q (w 0x110c3398013004a 0x4e00d8011001a 0x25a2013c011039a 0x19cc0d785110712) (w 0x1fcc05e80cd0222 0x24d4496882d16c2 0x1dd41e686e7003e 0x44400985cd0ece)) (q (w 0x71a015c01b004e 0x8b41b486d9055e 0x148c28f896d00ee 0x173434989b90a92) (w 0x8dc46c402d8cce 0x1bb451a81c708d2 0x209c1b4811d1722 0x25b403b80f5045a))) (q (q (w 0x1dd41e6800d1372 0x44400985cd0ece 0xb43f9801b004e 0xf3400681190056) (w 0x6c08887670eea 0x58c009802707ce 0x276a015c01300ea 0x95c016c94d0122)) (q (w 0xf34015821b04d2 0x44400987670eea 0x782015c01b004e 0x8743698271056a) (w 0x2c343c4849d0d3a 0x1b9c51a8075038e 0x173400686d90dda 0x4c01383e70036))))))) (q (q (q (q (q (q (w 0x144434940398056 0x25a410d821d0a92 0xe40a482fd05de 0xf9c08886670056) (w 0x1ea433985cd004e 0x1dd400d83cd0886 0x26b2013c0130ece 0x3401389f90232)) (q (w 0x8b43f9895e8057 0x171c0a489cf13f2 0x4443b38775156e 0x2abc3d484430036) (w 0x9c00680130022 0x8c74540398056 0xe41b482e3008e 0x20145b0802b080e))) (q (q (w 0x24d4496830f111e 0x31400f89e903f2 0x1dd41e683670742 0x4c2e38ab70ece) (w 0x340138aaf0222 0x1a2011c01b0022 0xae4fc878f05b6 0x98411280a50d25)) (q (w 0x273c1bb8b0d0c82 0x171c33380230056 0x4c0138aaf07ce 0x341d080110036) (w 0x4e3e881a48023 0x6e2e7830901b5 0x8e71d830d1311 0x9e02780110035)))) (q (q (q (w 0x84015c33f15ad 0x6e008801b004e 0x440eb8309002d 0xd2409783ec8023) (w 0x24133800b03aa 0x1b64033400b8022 0xe638c8016804f 0x114411580630cd6)) (q (w 0x4d403a82930f3a 0x18e43d987a50d96 0x11e008825706f6 0x108400886390575) (w 0x10ac0b681a08093 0x1ec03c80f3043a 0xac4d889d30dda 0x341d08ab11316))) (q (q (w 0x11c00881350016 0x1240988e7f0042 0x5c4230402b8842 0x8242e7820d0246) (w 0x1d6403a802b199e 0x108431c87b30e9e 0x9b409e402b8022 0x11e3ac874f0cce)) (q (w 0x1261f48061132d 0x1dd4177802d139d 0x11c0e9402d87b6 0x11e184800d0f66) (w 0x4ec13c82750649 0x3fc0b4404f89c6 0x388449a882d033e 0x1243ba87650f22))))) (q (q (q (q (w 0x20c57540618d52 0xd546c5829b054a 0x26ec57d896f045a 0x5ec1708061132e) (w 0x28c2d086a9028a 0x148c28f813100d2 0x3f404f818106f6 0x44658804904ae)) (q (w 0x1904006800b0056 0x5c180866700ea 0x186023863d0612 0x87421583350329) (w 0x277455d896f01da 0x18e02489971376 0x67c718810b1295 0x1e4449a882d1a86))) (q (q (w 0x18c3ba8e210eca 0x12428f85a1028a 0x5340fe406b8d52 0x1d947108d4306d2) (w 0x1b635480490eea 0x265c4ee814d00c5 0x1ac34a821b00da 0x340988e7f00d2)) (q (w 0x1854658802b0016 0x5c18086670c82 0x184023863d0612 0x2e8424080a280d7) (w 0x19c14786d90646 0x102c076814d0a86 0x277455d8afb12de 0x19e024856d132e)))) (q (q (q (w 0x42c0a681571295 0x1dd401681fd01c2 0x9c71083db0eca 0x1ac1bd821b00ce) (w 0x5c333830100c2 0xc2402386410c7a 0x4465880490ada 0x9e006800b0056)) (q (w 0x441bd868b0575 0x3124645402d804e 0x3940a282a5033e 0x148c28f86d70b52) (w 0x2bec33383550d26 0x1d3c3ac8c1b002e 0x27ec05b81c10e32 0x1243208ea30f66))) (q (q (w 0x1ec50b8e7f0056 0x32c455d800b132e 0x11e0168131001a 0x3224291851f1a49) (w 0x199c1aa8c1b0d26 0x1c6400b8afb0336 0x7043a787a50e36 0xac02487b30f6e)) (q (w 0x285c0168e7f0262 0x26ec116800d1576 0x32c40058997008e 0xa5c673806280c3) (w 0x1eb42d486b1028a 0x19e30a87570eb2 0x1cd405787210a61 0x1c542a1835501aa)))))) (q (q (q (q (q (w 0x19a035c7b115f6 0x2aec03d806b0e9e 0x25bc4cb89bb045a 0x12fc2a18afa80cf) (w 0x15cc23480670902 0x18543408689127a 0x204c45c8c2900c2 0x68c413882916c2)) (q (w 0x12402389bb045a 0x265c03d8e7f004e 0x32c44b781311576 0x44005802b005a) (w 0x3240544047801a 0x1904751850d0642 0x11c07f80ed0626 0x44005802b1962))) (q (q (w 0x2f641518158808f 0x3604287861b1006 0xcdc412877b0856 0x1c6400b8afb00c6) (w 0x1edc0a681a30f4a 0x2d3c4dd80ed0f66 0x86c13082570d16 0x1242218673008e)) (q (w 0x2bcc73f80270056 0x2aec005899700f6 0x25bc0168131001a 0x30c18340479962) (w 0x582030c4dd01be 0xd7c03082950076 0xee3d887570f4e 0x874604882f033d)))) (q (q (q (w 0x106c3ce89dd029a 0xc40ec4061942e 0xc627280f10276 0xec38d8061089d) (w 0x185432089bb01da 0x15b433385490d26 0x285c73f802b0092 0x2aec005899700f6)) (q (w 0x1a402382690262 0x340088cb1005a 0x1edc3d28038808f 0x11c49e80398f66) (w 0x5402740479962 0x26b2007c019001e 0x1d944c380e103de 0x11c3e884d4802b))) (q (q (w 0x66005802b0c82 0x6402a82a30311 0x340058cb10092 0x218428786150eca) (w 0xca44968b61126a 0x4c4376802b1cfe 0x660238775005a 0x35c02a82a30095)) (q (w 0x340058cb10092 0x1a0434586150eca 0x24d4416888f004e 0x39fc194892d16c2) (w 0xb409886ed0056 0x1354025c0470eea 0xd1c1a784510836 0x9c345802d0262))))) (q (q (q (q (w 0x2c01586410a1e 0x4040828972809f 0x1aa2003c00700aa 0xb94056806501c6) (w 0xc9416e827d052e 0x2312030c3ab06ca 0x12743c488910702 0x64c05087fd0f46)) (q (w 0x18415282a3053a 0x5141d080c501fe 0x114420d804b0466 0x18f400c8347009e) (w 0x9c34486810d16 0x1c49a8861111e 0x39fc194892d16c2 0x1dd401681310dda))) (q (q (w 0x1d9430a86410a1e 0x446588049008e 0x1e005802b001a 0x154087811312e5) (w 0x32c402480070002 0x18543b2800d0016 0x24b45b0850f0c82 0x1bb40158e7f0652)) (q (w 0x11c3ba802d0262 0x42c0dd85728003 0x2d840008991136e 0x1243768329125a) (w 0x39fc098800d1962 0x18540238775005a 0x6005802b0c82 0xffc018808b18f1)))) (q (q (q (w 0x114410b859d06be 0x7ac060803b04aa 0x155c03489cf002a 0x15cc2ba846901a6) (w 0x1d9473f8cb10092 0x1a24340868b0c2a 0x190400789ad01c2 0x3dc00f40078ada)) (q (w 0x261c0038b61125a 0x2c008800d0002 0x39fc09880270056 0x5c0238775005a) (w 0x1b2000c63d0c5e 0xe2003c26904ae 0x984003400f8002 0xac005800d0436))) (q (q (w 0xb473f81311962 0x7fc0504007808e 0x388405486cd020e 0x1a4c2a485230a3e) (w 0xc7c14b86a5000e 0x2c07f836b04fa 0x1ecc3a781c10f6e 0x24d443080110002)) (q (w 0x1bb40158e7f0652 0x11c3ba802d0262 0x56007866709ba 0x147c7108cb3027d) (w 0x12400386930a92 0x1d3c006800b1962 0x20b400087b30eb2 0xac73f8329126a))))))))) (q (q (q (q (q (q (q (q (w 0x1dd401681310dda 0x540078667008e 0x622180470026 0x39fc215807b1ce1) (w 0x2ac42e283850262 0x1e46828acf001a 0x4640e5821d0742 0x23c199800b023e)) (q (w 0x280400883e7040e 0x4015856d0006 0x53421582988003 0x4c2003c77b0452) (w 0x1d2c628400d86f2 0xa3c098400f8e7a 0x40178a608023 0xb840bc80b08027))) (q (q (w 0x2b3200ac36d0622 0x1f643eb8a790026 0xbc4098401395aa 0x7e160807c8033) (w 0xae0448db10791 0x2401a8cb1196d 0x22401580091602 0xae0448db107ca)) (q (w 0x4c2016c0350042 0x1f2c0e44031969a 0x2b22016c02d0073 0xac2c587c903ba) (w 0x6d40c583268077 0x99c015858b1ba6 0x17cc01d4047805a 0xd2401a80470bce)))) (q (q (q (w 0xb4133832b04ea 0x93c03f8326805b 0xd2016c32b005a 0xa4015403b8f96) (w 0x11e3f181a48053 0xd2024c00501f1 0x13452f800b0f92 0xac016812f060a)) (q (w 0xacc3e282648017 0x2c545d682a51806 0x6fc46681311cfe 0x26e43b485af058e) (w 0x1b642438a6b158e 0x352429f805f0482 0x49c07f802b035a 0x2c57d802d025e))) (q (q (w 0x162c103803a8097 0x12c005812f0056 0x6b4155400b805a 0xea005c04b0016) (w 0xaa01dc5f50726 0xec36f800b0092 0x1243ee8b768093 0xd201dc02d0076)) (q (w 0x4c4015803b0042 0x1263e580808077 0x12b4221803b0349 0xee0c680dd012a) (w 0x4bc01580ab1581 0x124025c00b005a 0x1043fb40498056 0x3fc57080810ed2))))) (q (q (q (q (w 0x12c016812f024e 0x1240d584870016 0x71c00240418056 0xec35a802b1576) (w 0x12a002c0410096 0x2b8a01dc02b045e 0x104002803b0176 0x16015800b0096)) (q (w 0x9401087dd0069 0x4bc01480050056 0xb40148b7b005a 0xe7c10980348017) (w 0x34143c7858b025e 0xac002802d0016 0x4c404d8246800b 0x1f34431400b86ce))) (q (q (w 0x1ea47288898804b 0xbec15840298f9a 0x2e4405a8803071e 0x194173885d10b6) (w 0x56c0e781b901fe 0x7d4152800b028a 0x1e041d0876d031a 0x2cc29f86d90be6)) (q (w 0x141b3809b0ab2 0xd1c109802b8262 0x1f3418a8d051826 0xb601480250072) (w 0xb6413282151661 0x73c22980ff0836 0xac0a281f1068e 0x2e152800b090e)))) (q (q (q (w 0x6340fa89b5136e 0x29c3e683151a0a 0x45c01c853f0db2 0xa404d83670262) (w 0x142ac876d004a 0x275c4ec800a8057 0x7d408b802b005a 0x15643b68d05031a)) (q (w 0x24c09887cd062a 0x141b380290136 0xe429f86d9004a 0x963e581aa8017) (w 0x16bc012400b8016 0x36c4019400b8016 0x2e3c7800b004b 0x2c3c780810049))) (q (q (w 0x1e3c6d8811a8017 0x2c563402582d6 0xae3e580248053 0x1f3401240298052) (w 0xac6828ae8805b 0xe609480ea806b 0x250c2cc87471b1d 0x198421582d702e6)) (q (w 0x4c473f89db054a 0xb840a2861102ce 0xcc3bb8dd3036a 0xd46588d210f1e) (w 0x99c0e181ab095a 0x63400582030bda 0x88c535853f0db2 0xac014802d15c2)))))) (q (q (q (q (q (w 0xac412280ce8017 0x21ec440880310be 0x7d402882a50606 0xcc1338aef006a) (w 0x14fc36c878f1962 0x26e420a822314d6 0x3740168ae10072 0x3fc0028025031a)) (q (w 0xa400581e9008a 0x1bf4098400b8056 0x2b8429f800b004b 0x2b7a005c02b005a) (w 0x4a014c66f0cda 0xe8c04040218042 0xa633480288057 0x9aa016c3d7020d))) (q (q (w 0x1704095403584ee 0xee1eb83748073 0xa1a020c5bd01a1 0xf5c05c40458eda) (w 0x12e1e581028093 0x4c2026c35d0261 0xd84098404f86b2 0x186380813080bf)) (q (w 0x4c2031c6ff0261 0xb041a54065810e 0x1a62d58dc880cf 0x2aca035cdcb1bcd) (w 0x16c566878500d2 0x171c57185c5031a 0x15c3a881fa80b7 0x15e23a86fb1b92)))) (q (q (q (w 0x16ac1428cd115c5 0x16fc0de8ae280d3 0x2b32034c069159a 0x17342de8ae3171e) (w 0x16c56080691566 0x263400583c880b7 0x37e402dca7b00b6 0x186030879a80d3)) (q (w 0x1e52035c56100d5 0x10241a9406d804a 0x123c5f78ea680ef 0x297a03ec77d02a6) (w 0x1fe53b8001005e 0xdc4000802f1a35 0x4cc535408385ee 0x20e0418b00810f))) (q (q (w 0x2260a0866b002d 0x62045c637002d 0x5a046c31b063e 0xfa047c54d0a92) (w 0x3bc0a1403f8686 0x4e42e8806a8123 0x174c32b8ccd0196 0x1ae3c28d050ac2)) (q (w 0x2ebc049ccb11bf1 0x217c16a802c812b 0x1ddc43d88811006 0x804035402d854a) (w 0x276a035c61503be 0x33201cca6b0072 0x14c204bc07501ce 0x154c33782190b36))))) (q (q (q (q (w 0x8ac00b83390676 0x1edc21c871908a2 0x1d44fd80b70492 0x18543eb80968133) (w 0x1ecc5f082cc8137 0xe404fc0b7086a 0x188404d87d700ea 0x10c3c28615026e)) (q (w 0xe65ea809500d6 0x26e3c28075013d 0x68c063814517d5 0xa4183879d02de) (w 0x1c6438d882b002e 0x1edc44687a50f4e 0x23644ea82d50f66 0x2acc03d802d053e))) (q (q (w 0x26c53182a503e6 0x2b041798a9515ba 0xf8c6828adb0eee 0x16c0368075131a) (w 0x185403580430072 0x227c00bc785012a 0xa444b817c8053 0x9242274017802e)) (q (w 0x104c1bf4029886e 0x5e00b810c8073 0x16e000802f14d9 0x254542806b858a) (w 0x199c1d2409b802e 0x26c57d409f8cc6 0x28602d8cbc8137 0x79a039c46d00e5)))) (q (q (q (w 0x28e03a8455009a 0x26a052c78500d9 0xb1200bc0171962 0x2a140868afb0012) (w 0x10a004c017012a 0x5c004800b012a 0xada004c0091962 0x43200bc55d0ab6)) (q (w 0x1ca021cafb00d6 0x2222035c46d01b2 0x10c5424073836e 0x25603a83068087) (w 0x1fca04dc0750f39 0x1d440540a980ea 0x2b603a82108157 0xafa057c0750581))) (q (q (w 0x1d403340b180ea 0x7e03a801e80cf 0x10a02bc07500ad 0xa441a64043975e) (w 0x1d62b084570486 0x924026809b089d 0x294021404d9826 0xa40548956814b)) (q (w 0xb540a880728053 0x1574245864e80e7 0x23dc2ba8d5f0cfe 0x20a44168b611172) (w 0x2c1c0d1846b104e 0xa32059c06b00f6 0xa9446c850f00e6 0xb612c8367005a))))))) (q (q (q (q (q (q (w 0x276c4dc80970052 0x16ac11482310476 0xf8c5778aa30eda 0x3414574877700f6) (w 0x35da014c7db1572 0x2eb42ba80550e8e 0x209c412853516c2 0x2c1c0d180b3095e)) (q (w 0x226a039c77700f6 0x1cc11e8a830052 0x2bbc55c881507c6 0x1f5c4ca8ae91546) (w 0x174c2d581370eda 0x15ca014cd0501f6 0x32642ba40b399b6 0x209c4128b61175a))) (q (q (w 0x2d658381a3095e 0x22e42ba80171abd 0x2cc413882916c2 0xa9400e401780f6) (w 0x76402888f0eee 0x10c438d818303c9 0xd641b844f006a 0x22f446b82bd1abd)) (q (w 0xd4531803b003a 0x5bc0d181450436 0x2a540598469002e 0x4446828adb15ba) (w 0x5e3b6807b07c6 0xa9c36489031915 0x14dc2b98055095e 0x740558a62806b)))) (q (q (q (w 0x259410d803511ae 0x5c3998543016a 0x16ac3c287d914f6 0x44456e8a9501f6) (w 0x2acc4c6807b07c6 0x1c8c2e98ac10eda 0xa456d877715c2 0xa444c8d050bb2)) (q (w 0x10c00480a50bb2 0x3fc70a8656802f 0x10c3c280308053 0x51403a4035802e) (w 0x1c15289db051a 0x1e3bb83e306ce 0x1e140038b8114d5 0x3414574807b0b92))) (q (q (w 0xb453540078052 0x26e45418b81012e 0x8a4118823d13b6 0xf8c2e4877700e6) (w 0x2a8c6828ae900f6 0x2b1c088876d15de 0x1f5c68280fb000e 0x2401a8bd5113e)) (q (w 0x1e1ef80170086 0xa613080a31981 0x3fc08482211365 0xa3411f82d2805b) (w 0x1e4c1b382a500de 0x15843c28b8114c6 0x341456d806907c6 0x341456d8777005a))))) (q (q (q (q (w 0x18e404f80ac805b 0xb46a9803b8412 0xb603d88990ac2 0x156333808b013d) (w 0x1c00b8cb10059 0xb42016c0350086 0x265402a80b10c72 0xb44c6812d131a)) (q (w 0xe5a016c043000e 0x7415288d7121a 0x298a00ec76d0eee 0x1c8c179801d1702) (w 0x2b7456d8ae11582 0x341407d8069152a 0x1c00b80091962 0x260168043006a))) (q (q (w 0x2e044bf802705a1 0x240d88995131a 0x260218007002e 0x2e0452e802710dd) (w 0x5c0048ab30352 0x10c6d88043000e 0x2b5a003c04303e6 0x2b8a004c00700a6)) (q (w 0x1f6454280090142 0x64456b400995f6 0x9fc5d6805c802f 0x27441287490502) (w 0x1ec116838904c6 0x7620a81090dca 0x241440281210d8d 0x29c1b988d70e92)))) (q (q (q (w 0x1db420a86290056 0x9e04085590222 0x1f1c3d5842d05d5 0x1c401c80770e52) (w 0x1ffc4168805128a 0x3994312861911c6 0x53c3cf8661008a 0x4442ac807d0ed6)) (q (w 0x2c5402c838c8057 0x67c41388251722 0xd60038020805b 0xd601a889f1131) (w 0x5f201cc78700d9 0x1e6a021c0070042 0x4c1cd4045804a 0x10a029c00715aa))) (q (q (w 0x2401a80438ce6 0x1662f2804480ab 0x20ac11c81d11569 0xc2c43d88831006) (w 0x18dc044405d82aa 0x50404786950d2e 0x255c0138a5f0bca 0x740c7815300f2)) (q (w 0x16f403d8487005a 0x299c52e8a6514ae 0x1c02880fb00ba 0x24e406281090ce6) (w 0x1dac0048d0500a6 0x17c4b6401d882a 0x106c10d822d08a6 0x2a0c2de80bf010a)))))) (q (q (q (q (q (w 0x743e581a514d6 0x42402a876b082a 0x1fa00ec03500a6 0x19cc040817d067e) (w 0x2402987cb004f 0x53c22089da805b 0x88c5638629170a 0xb457481a51506)) (q (w 0x14c00e80270ed6 0xd40048d050212 0x9e0218008803b 0x9a016c0331315) (w 0x2652019c0350f96 0xcc021ca830016 0x15200ec009003a 0x1f3c01340538fca))) (q (q (w 0x18200ec01d006a 0x323c00440278bde 0x17bc0bb8dc880bb 0xd402e801c80bf) (w 0x6c01789a4803b 0x17c4d6401b8396 0x88c4d280590266 0x2c4b98d05136a)) (q (w 0x282c3d580e8805f 0x269202ec4870ed6 0x9c4d6805d0072 0x2c4b98d05136a) (w 0x266c0e28dc6804f 0x4cc02089a5029e 0x2c4b98d05136a 0xe464789ac8073)))) (q (q (q (w 0xbc4d78023004e 0x19cc005801b137a 0x2e00480071362 0x26e40058053134d) (w 0x2b62005c035003a 0x1f9c02140138026 0x88c04380588037 0x2ae46828ae90086)) (q (w 0xcc0038ad50f9e 0x7602a8009006a 0x7425687cf0349 0x65a00ec0550066) (w 0x13453589db079a 0x276a011c5b30052 0x12c0158a6b1b8e 0x2bbc551802300a2))) (q (q (w 0x4446828ae90efa 0x1f3c54182610b66 0x1c56a801d158e 0x2c02a80350066) (w 0x52c021400b8012 0xcc56a8ac70016 0x1e0048007003a 0xe001807f02fd)) (q (w 0x1a004c07f1595 0x2456040078106 0x2e02780948013 0x760418b8f15fd) (w 0x317412e803b0c0d 0x7a011c01d0596 0x7e0038363052e 0x74011805b0219))))) (q (q (q (q (w 0x5a00ecb8f0106 0x840b5801d0106 0xc7400a4017803a 0x56003835b015e) (w 0x5a00ec3430d59 0x20c57d40238fce 0x20c65b8016804f 0xa2015c0450053)) (q (w 0x1f2c00b402f971e 0xbe0178ad50067 0x940158011030d 0x5a015c0070052) (w 0x1f8c02140358f9e 0x15a01cc029002e 0xa400b87a90bd2 0x1f2c021403b800e))) (q (q (w 0x21ba020c029002e 0x5c3d481330076 0xd4015802f0082 0xa468280170426) (w 0x32015c017193e 0x2e04014400d800e 0x174c600402f8056 0xbe0148017005e)) (q (w 0xd65748b0b13b5 0xd201dc047002d 0xdb417081790fc6 0xe462d80af00ce) (w 0x5c01780230076 0xcb41ca87871a0a 0x1c015800d0052 0xcc1118ae08047)))) (q (q (q (w 0x8e014802b0046 0x14444b87cd002d 0x5c011802b001a 0x44046801c801b) (w 0xcbc00c800b000e 0x44048832300ca 0xab2005c00700c6 0x2b1a007c19d001e)) (q (w 0x36c44ca4017801a 0x1e3c00b8081005a 0x661f2801b07ca 0x6e04081f30025) (w 0x2b1a00ec03f0655 0x6943f3800d0036 0x2644dc401b895a 0x2b1c33986150c42))) (q (q (w 0x39c1b74023801a 0x1c54180ff0216 0x1fec42f84488053 0x1ac414814702a2) (w 0x8c01481b3001e 0x36044ed899d18ea 0x1b643cb877f0b82 0x2ae403d83d70f2a)) (q (w 0x2a0c03682a50036 0x4c3c28afd0fb6 0x2ba40068ac70102 0x276a007c0071a0a) (w 0x3c11d8229133a 0x29ac3e687db1506 0x3e1f280c50032 0x94003800d0039)))))))) (q (q (q (q (q (w 0x3a00cc0070022 0x204009400f8fae 0x304c19e809a8037 0x760038249089e) (w 0xcaa011c0070645 0x1c18c4029800e 0xb600383408057 0xd2a017c0070685)) (q (w 0x1c1be4033800e 0xe600381a6806b 0xf201dc007015d 0x1c008403d800e) (w 0x1600380048023 0x1e0418cb115f5 0x2040078ae115aa 0x14129403f802e))) (q (q (w 0x2b8201fc03f132a 0x17640184041801e 0x1c02040318f0a 0x340a58ac6800f) (w 0x4401280348083 0x694256813300da 0xc1457d8d0515d2 0x2b54020800d158e)) (q (w 0x1e535803f000e 0x1c4c6800504bd 0x1f640034025801e 0x18c01c813a806b) (w 0xf22005c00d0016 0x8c015800b0032 0xd453d802f0052 0x63400780070022)))) (q (q (q (w 0x7cc571400b804a 0x122008c00f0106 0x5342158d811d7a 0x259200cc07b07ae) (w 0x2a44d9815d0512 0xa9400c89d5003a 0x20c5718d0515b6 0xd453d80111566)) (q (w 0x1c572800b07ae 0x3c034800d1582 0x1c3e58025031a 0x2c0bf88988017) (w 0x219a005c00f001a 0x20c3e58aff0002 0x460058031000e 0x401a8cb11509))) (q (q (w 0x66041800b007a 0xa3200ec17d15fd 0x1b243a484811ade 0x23c3a240238d8a) (w 0x21840d182cf0436 0x42c011890d105a 0x1443348841134e 0xa9418485d9031a)) (q (w 0x453a807b0b8a 0x269c17c80368047 0x27246c0821d044e 0x29d42e2807b0046) (w 0x5d415287230dbe 0x45428a7d0bb2 0x6401a8009003a 0x1c007800d0106))))) (q (q (q (w 0x2c00880510ef6 0x740008a848013 0x2468280350106 0x1c3e5800b001e) (w 0x1f2c010820a8003 0x60038001001a 0x298c0418cb114d9 0x6a003c001001e)) (q (w 0x340038a5f193e 0x1f6401340018002 0x1f3c00d40078126 0x1e3ec8007002e) (w 0x1e3401981850059 0x20c5428ad70076 0x492004c0070002 0x32da005c0090b16))) (q (q (w 0x19cc001820b0106 0x34004858b0016 0x32c453d4003800e 0x1c0018a7918ba) (w 0x2412980808013 0x1e006800714ee 0x4003801f15a9 0x1c00f80128013)) (q (w 0x2600487cb0002 0xc00080050029 0x4858b000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h63 h64 h92 h94 h114 h120 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z3998,Z724,Z724⟩,(R u85 Z1493 85),(R u37 Z2287 37)⟩,⟨⟨Z174,Z3568,Z174,Z174⟩,⟨Z897,Z4074,Z897,Z897⟩,Z1765,Z2462⟩,⟨⟨Z463,Z3774,Z463,Z463⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2693⟩,⟨⟨Z556,Z3925,Z556,Z556⟩,Z1296,(R Z2164 u122 122),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,Z4019,Z780,Z780⟩,(R u63 Z1560 63),Z2342⟩,⟨⟨Z262,Z3613,Z262,Z262⟩,⟨Z943,Z4094,Z943,Z943⟩,Z1810,(R u114 Z2574 114)⟩,⟨⟨Z492,Z3833,Z492,Z492⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2806⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,Z1341,Z2218,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3470,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z801,Z4037,Z801,Z801⟩,(R Z1605 u127 127),Z2371⟩,⟨⟨Z335,Z3663,Z335,Z335⟩,⟨Z982,Z4115,Z982,Z982⟩,Z1844,Z2610⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,(R u85 Z1168 85),Z2029,(R u57 Z2922 57)⟩,⟨⟨Z621,Z3962,Z621,Z621⟩,(R Z1390 u92 92),Z2236,(R u63 Z3225 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3515,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z819,Z4055,Z819,Z819⟩,(R u101 (R u65 Z1692 65) 101),(R u63 Z2401 63)⟩,⟨⟨Z404,Z3722,Z404,Z404⟩,⟨Z1011,(R Z4137 u120 120),Z1011,Z1011⟩,(R u101 Z1891 101),Z2655⟩,⟨⟨Z532,Z3907,Z532,Z532⟩,Z1225,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨⟨Z671,Z3981,Z671,Z671⟩,Z1407,Z2259,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z747,Z4004,Z747,Z747⟩,Z1507,(R u101 Z2313 101)⟩,⟨⟨Z178,Z3574,Z178,Z178⟩,⟨Z921,Z4079,Z921,Z921⟩,Z1774,Z2472⟩,⟨⟨Z471,Z3789,Z471,Z471⟩,Z1076,(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z560,Z3929,Z560,Z560⟩,Z1309,(R Z2169 u122 122),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z784,Z4023,Z784,Z784⟩,(R u63 Z1571 63),Z2348⟩,⟨⟨(R Z296 u69 69),Z3639,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z954,Z4098,Z954,Z954⟩,Z1815,(R u114 Z2586 114)⟩,⟨⟨Z498,Z3854,Z498,Z498⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u63 Z2824 63)⟩,⟨⟨Z598,Z3947,Z598,Z598⟩,Z1362,Z2222,Z3158⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z806,Z4041,Z806,Z806⟩,(R u64 Z1626 64),Z2377⟩,⟨⟨(R Z352 u69 69),Z3670,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z989,Z4121,Z989,Z989⟩,Z1860,Z2619⟩,⟨⟨Z516,Z3895,Z516,Z516⟩,Z1188,Z2046,(R u57 Z2927 57)⟩,⟨⟨Z645,Z3966,Z645,Z645⟩,Z1395,Z2241,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨Z149,Z3522,Z149,Z149⟩,⟨Z823,Z4060,Z823,Z823⟩,Z1712,Z2415⟩,⟨⟨(R u1 Z420 1),Z3746,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1015,(R Z4150 u120 120),Z1015,Z1015⟩,(R u101 Z1901 101),Z2665⟩,⟨⟨Z541,Z3912,Z541,Z541⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R u57 Z2952 57)⟩,⟨⟨Z687,Z3985,Z687,Z687⟩,Z1411,Z2263,(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,(R Z4009 u120 120),Z768,Z768⟩,Z1517,(R u101 Z2322 101)⟩,⟨⟨Z185,Z3589,Z185,Z185⟩,⟨(R u114 Z925 114),Z4083,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1788,(R Z2484 u128 128)⟩,⟨⟨Z475,Z3816,Z475,Z475⟩,(R u21 Z1082 21),(R u37 Z1959 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z567,Z3934,Z567,Z567⟩,Z1313,Z2192,Z3076⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,Z4028,Z790,Z790⟩,Z1580,Z2359⟩,⟨⟨Z305,Z3649,Z305,Z305⟩,⟨Z967,Z4104,Z967,Z967⟩,Z1822,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z502,Z3862,Z502,Z502⟩,(R u21 Z1142 21),Z2009,(R u64 Z2867 64)⟩,⟨⟨(R Z612 u92 92),Z3951,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1366,Z2226,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z810,(R Z4046 u120 120),Z810,Z810⟩,(R (R Z1656 u94 94) u128 128),Z2387⟩,⟨⟨Z376,Z3710,Z376,Z376⟩,⟨Z993,Z4127,Z993,Z993⟩,Z1869,Z2643⟩,⟨⟨Z520,Z3899,Z520,Z520⟩,Z1199,(R Z2060 u120 120),(R u121 Z2936 121)⟩,⟨⟨Z651,Z3970,Z651,Z651⟩,Z1399,Z2251,(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨Z155,Z3534,Z155,Z155⟩,⟨(R u21 (R u1 Z847 1) 21),Z4065,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1749,(R Z2434 u127 127)⟩,⟨⟨(R u65 Z437 65),Z3759,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1041 u92 92),(R Z4155 u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1907 37),(R u114 Z2676 114)⟩,⟨⟨Z545,Z3916,Z545,Z545⟩,Z1256,Z2138,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z697,Z3990,Z697,Z697⟩,(R u21 Z1452 21),Z2267,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3403,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z775,Z4013,Z775,Z775⟩,Z1524,Z2335⟩,⟨⟨Z190,Z3603,Z190,Z190⟩,⟨Z930,Z4089,Z930,Z930⟩,Z1799,Z2488⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,(R u85 Z1105 85),(R u37 Z1971 37),(R u114 Z2796 114)⟩,⟨⟨Z586,Z3938,Z586,Z586⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2196,(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z794,Z4032,Z794,Z794⟩,Z1587,Z2367⟩,⟨⟨(R Z326 u5 5),Z3656,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z971,(R Z4110 u120 120),Z971,Z971⟩,Z1840,Z2601⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,(R u85 Z1158 85),Z2022,(R u57 Z2916 57)⟩,⟨⟨(R Z616 u92 92),(R Z3957 u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1386,Z2230,(R u64 (R u63 Z3214 63) 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z815,Z4051,Z815,Z815⟩,(R u37 (R u1 Z1666 1) 37),(R u63 Z2394 63)⟩,⟨⟨Z396,Z3716,Z396,Z396⟩,⟨Z999,Z4131,Z999,Z999⟩,(R u37 Z1885 37),Z2647⟩,⟨⟨Z525,Z3903,Z525,Z525⟩,Z1213,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨(R Z666 u69 69),Z3975,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1403,Z2255,(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨Z160,Z3560,Z160,Z160⟩,⟨(R u85 (R u65 Z873 65) 85),Z4069,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u114 Z1754 114),(R u64 Z2443 64)⟩,⟨⟨(R u65 Z449 65),Z3765,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u21 Z1050 21),Z4159,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1913 37),Z2683⟩,⟨⟨Z550,Z3921,Z550,Z550⟩,(R u121 Z1274 121),Z2142,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z720 u94 94),Z3994,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u85 Z1484 85),Z2271,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z731,Z3999,Z731,Z731⟩,(R Z1496 u94 94),(R u37 Z2296 37)⟩,⟨⟨Z175,Z3569,Z175,Z175⟩,⟨(R Z906 u50 50),(R Z4075 u120 120),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1770,Z2463⟩,⟨⟨Z465,Z3784,Z465,Z465⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R Z2698 u120 120)⟩,⟨⟨Z557,Z3926,Z557,Z557⟩,Z1299,(R Z2166 u122 122),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z781,Z4020,Z781,Z781⟩,Z1565,Z2345⟩,⟨⟨(R Z272 u5 5),Z3620,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z944,(R Z4095 u120 120),Z944,Z944⟩,Z1811,(R u114 Z2579 114)⟩,⟨⟨Z495,Z3835,Z495,Z495⟩,(R Z1128 u94 94),(R u101 Z1987 101),(R u63 Z2811 63)⟩,⟨⟨Z591,Z3944,Z591,Z591⟩,Z1349,Z2219,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨Z87,Z3471,Z87,Z87⟩,⟨Z802,Z4038,Z802,Z802⟩,Z1606,Z2372⟩,⟨⟨Z336,Z3665,Z336,Z336⟩,⟨Z983,Z4117,Z983,Z983⟩,Z1850,Z2615⟩,⟨⟨Z511,Z3883,Z511,Z511⟩,(R u85 Z1170 85),Z2030,(R u57 Z2923 57)⟩,⟨⟨Z622,Z3963,Z622,Z622⟩,(R Z1391 u92 92),Z2237,(R u63 Z3227 63)⟩⟩,⟨⟨⟨Z139,Z3517,Z139,Z139⟩,⟨Z820,Z4056,Z820,Z820⟩,(R u101 (R u65 Z1698 65) 101),Z2409⟩,⟨⟨Z405,Z3724,Z405,Z405⟩,⟨Z1012,Z4138,Z1012,Z1012⟩,(R u101 Z1894 101),Z2656⟩,⟨⟨Z533,Z3908,Z533,Z533⟩,(R Z1231 u120 120),(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z679,Z3982,Z679,Z679⟩,Z1408,Z2260,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z749,Z4006,Z749,Z749⟩,Z1511,(R u101 Z2316 101)⟩,⟨⟨Z181,Z3577,Z181,Z181⟩,⟨(R u114 Z922 114),Z4080,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1775,Z2474⟩,⟨⟨Z472,Z3791,Z472,Z472⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z564,Z3930,Z564,Z564⟩,Z1310,Z2170,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z787,Z4024,Z787,Z787⟩,(R u63 Z1572 63),Z2353⟩,⟨⟨(R Z297 u69 69),Z3641,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z956,Z4099,Z956,Z956⟩,Z1817,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z499,Z3858,Z499,Z499⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z2829⟩,⟨⟨Z600,Z3948,Z600,Z600⟩,Z1363,Z2223,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z807,Z4043,Z807,Z807⟩,(R (R Z1653 u92 92) u94 94),Z2379⟩,⟨⟨Z353,Z3684,Z353,Z353⟩,⟨Z990,Z4122,Z990,Z990⟩,Z1865,Z2630⟩,⟨⟨Z517,Z3896,Z517,Z517⟩,Z1189,Z2048,(R u57 Z2928 57)⟩,⟨⟨Z647,Z3967,Z647,Z647⟩,Z1396,Z2242,(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨Z150,Z3524,Z150,Z150⟩,⟨Z830,(R Z4061 u120 120),Z830,Z830⟩,Z1723,Z2417⟩,⟨⟨(R u1 Z421 1),Z3747,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1036 u92 92),Z4151,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2666⟩,⟨⟨Z542,Z3913,Z542,Z542⟩,(R u57 Z1245 57),Z2112,(R u57 Z2953 57)⟩,⟨⟨Z692,Z3986,Z692,Z692⟩,Z1412,Z2264,(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,(R Z4010 u120 120),Z772,Z772⟩,Z1518,Z2325⟩,⟨⟨Z186,Z3598,Z186,Z186⟩,⟨Z926,Z4084,Z926,Z926⟩,Z1796,(R Z2485 u128 128)⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,(R u21 Z1084 21),(R u37 Z1960 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z576,Z3935,Z576,Z576⟩,Z1314,Z2193,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z791,Z4029,Z791,Z791⟩,Z1582,Z2361⟩,⟨⟨Z308,Z3651,Z308,Z308⟩,⟨Z968,Z4105,Z968,Z968⟩,Z1828,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z503,Z3863,Z503,Z503⟩,Z1154,Z2011,(R u64 Z2879 64)⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,Z1367,Z2227,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z811,Z4047,Z811,Z811⟩,(R (R Z1657 u92 92) u128 128),(R u63 Z2388 63)⟩,⟨⟨Z377,Z3712,Z377,Z377⟩,⟨Z994,Z4128,Z994,Z994⟩,Z1870,Z2644⟩,⟨⟨Z521,Z3900,Z521,Z521⟩,Z1200,(R Z2062 u120 120),(R u121 Z2937 121)⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,Z1400,Z2252,(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨Z156,Z3539,Z156,Z156⟩,⟨(R u21 (R u1 Z849 1) 21),Z4066,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u114 Z1750 114),Z2435⟩,⟨⟨(R u65 Z441 65),Z3762,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1044 21),Z4156,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1910 37),(R u114 Z2677 114)⟩,⟨⟨Z546,Z3918,Z546,Z546⟩,(R u121 Z1265 121),Z2139,(R u57 Z3002 57)⟩,⟨⟨Z701,Z3991,Z701,Z701⟩,(R u21 Z1456 21),Z2268,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z777,Z4014,Z777,Z777⟩,Z1553,Z2336⟩,⟨⟨Z191,Z3604,Z191,Z191⟩,⟨Z936,Z4090,Z936,Z936⟩,Z1800,(R Z2511 u50 50)⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u114 Z2797 114)⟩,⟨⟨Z587,Z3940,Z587,Z587⟩,(R (R Z1338 u92 92) u122 122),Z2205,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z795,Z4034,Z795,Z795⟩,Z1591,Z2368⟩,⟨⟨Z331,Z3658,Z331,Z331⟩,⟨Z979,Z4111,Z979,Z979⟩,Z1841,Z2604⟩,⟨⟨Z507,Z3875,Z507,Z507⟩,(R u85 Z1159 85),Z2024,(R u57 Z2917 57)⟩,⟨⟨(R Z617 u92 92),Z3958,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1387,Z2231,(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z816,Z4052,Z816,Z816⟩,(R u37 (R u1 Z1672 1) 37),Z2395⟩,⟨⟨Z401,Z3718,Z401,Z401⟩,⟨Z1003,Z4134,Z1003,Z1003⟩,(R u37 (R Z1888 u5 5) 37),Z2652⟩,⟨⟨Z528,Z3904,Z528,Z528⟩,Z1216,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R Z668 u69 69),(R Z3977 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1404,Z2256,(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨Z161,Z3563,Z161,Z161⟩,⟨(R u85 (R u65 Z875 65) 85),Z4070,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u114 Z1755 114),Z2450⟩,⟨⟨(R u65 Z450 65),Z3767,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1052 21),(R Z4162 u120 120),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u37 Z1914 37),(R u114 Z2687 114)⟩,⟨⟨Z551,Z3922,Z551,Z551⟩,(R u121 Z1277 121),Z2143,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z721 u94 94),Z3995,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u85 Z1487 85),Z2273,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z734,Z4000,Z734,Z734⟩,Z1501,(R u101 Z2304 101)⟩,⟨⟨Z176,Z3570,Z176,Z176⟩,⟨(R Z908 u50 50),Z4076,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1771,Z2465⟩,⟨⟨Z466,Z3786,Z466,Z466⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z558,Z3927,Z558,Z558⟩,Z1302,(R Z2167 u122 122),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z782,Z4021,Z782,Z782⟩,(R u63 Z1566 63),Z2346⟩,⟨⟨Z284,Z3632,Z284,Z284⟩,⟨Z945,(R Z4096 u120 120),Z945,Z945⟩,Z1813,(R u114 Z2580 114)⟩,⟨⟨Z496,Z3840,Z496,Z496⟩,Z1129,(R u101 Z1988 101),(R u63 Z2815 63)⟩,⟨⟨Z593,Z3945,Z593,Z593⟩,Z1355,Z2220,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z804,Z4039,Z804,Z804⟩,Z1609,Z2374⟩,⟨⟨Z344,Z3666,Z344,Z344⟩,⟨Z984,Z4119,Z984,Z984⟩,Z1852,Z2616⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,Z1180,Z2031,(R u57 Z2925 57)⟩,⟨⟨(R Z640 u5 5),Z3964,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1392 u92 92),Z2238,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z821,Z4058,Z821,Z821⟩,(R u101 (R u65 Z1703 65) 101),Z2412⟩,⟨⟨(R u1 Z408 1),Z3742,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1013,Z4139,Z1013,Z1013⟩,(R u101 Z1895 101),Z2657⟩,⟨⟨Z538,Z3909,Z538,Z538⟩,Z1235,(R u121 Z2100 121),(R u57 Z2949 57)⟩,⟨⟨Z681,Z3983,Z681,Z681⟩,Z1409,Z2261,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z754,Z4007,Z754,Z754⟩,Z1512,(R u101 Z2317 101)⟩,⟨⟨Z182,Z3578,Z182,Z182⟩,⟨Z923,Z4081,Z923,Z923⟩,Z1782,(R Z2482 u128 128)⟩,⟨⟨Z473,Z3792,Z473,Z473⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z565,Z3931,Z565,Z565⟩,Z1311,Z2188,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z788,Z4025,Z788,Z788⟩,(R u63 Z1573 63),Z2356⟩,⟨⟨(R Z298 u69 69),Z3644,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z957,Z4100,Z957,Z957⟩,Z1818,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,(R u21 Z1140 21),(R u101 Z1999 101),Z2851⟩,⟨⟨Z604,Z3949,Z604,Z604⟩,Z1364,Z2224,Z3192⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z808,Z4044,Z808,Z808⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2382⟩,⟨⟨Z359,Z3707,Z359,Z359⟩,⟨Z991,Z4124,Z991,Z991⟩,Z1866,Z2641⟩,⟨⟨Z518,Z3897,Z518,Z518⟩,Z1194,Z2052,(R u57 Z2929 57)⟩,⟨⟨Z648,Z3968,Z648,Z648⟩,Z1397,Z2243,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨Z151,Z3525,Z151,Z151⟩,⟨(R u21 (R u1 Z836 1) 21),Z4062,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1727,Z2421⟩,⟨⟨Z429,Z3749,Z429,Z429⟩,⟨(R Z1037 u92 92),Z4152,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1905,Z2667⟩,⟨⟨Z543,(R Z3914 u120 120),Z543,Z543⟩,(R u57 Z1248 57),Z2117,(R u57 Z2956 57)⟩,⟨⟨Z694,Z3987,Z694,Z694⟩,Z1414,Z2265,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z773,Z4011,Z773,Z773⟩,Z1519,Z2329⟩,⟨⟨Z187,Z3601,Z187,Z187⟩,⟨(R u114 Z927 114),Z4085,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1797,(R Z2486 u128 128)⟩,⟨⟨Z478,Z3825,Z478,Z478⟩,Z1102,(R u37 Z1969 37),Z2753⟩,⟨⟨Z579,(R Z3936 u120 120),Z579,Z579⟩,Z1322,Z2194,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z792,(R Z4030 u120 120),Z792,Z792⟩,Z1584,Z2365⟩,⟨⟨Z309,Z3652,Z309,Z309⟩,⟨Z969,Z4107,Z969,Z969⟩,Z1834,Z2594⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,(R u85 Z1156 85),Z2016,Z2882⟩,⟨⟨(R Z614 u92 92),Z3954,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1379,Z2228,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z812,Z4048,Z812,Z812⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2389⟩,⟨⟨Z378,Z3713,Z378,Z378⟩,⟨Z995,(R Z4129 u120 120),Z995,Z995⟩,(R u37 Z1873 37),Z2645⟩,⟨⟨Z522,Z3901,Z522,Z522⟩,Z1201,(R Z2063 u120 120),(R u121 Z2938 121)⟩,⟨⟨Z657,Z3972,Z657,Z657⟩,Z1401,Z2253,(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨Z158,Z3545,Z158,Z158⟩,⟨(R u85 (R u65 Z862 65) 85),Z4067,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u114 Z1752 114),(R u64 Z2438 64)⟩,⟨⟨(R u65 Z443 65),Z3763,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1046 21),Z4157,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1911 37),Z2681⟩,⟨⟨Z547,Z3919,Z547,Z547⟩,(R u121 Z1268 121),Z2140,(R u57 Z3003 57)⟩,⟨⟨Z704,Z3992,Z704,Z704⟩,(R u21 Z1467 21),Z2269,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3410,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z778,Z4017,Z778,Z778⟩,Z1558,Z2340⟩,⟨⟨Z258,Z3606,Z258,Z258⟩,⟨Z941,Z4092,Z941,Z941⟩,Z1808,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z489,Z3831,Z489,Z489⟩,(R u85 Z1108 85),Z1983,Z2799⟩,⟨⟨Z588,Z3941,Z588,Z588⟩,(R (R Z1339 u94 94) u122 122),Z2206,Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z796,Z4035,Z796,Z796⟩,Z1596,Z2369⟩,⟨⟨Z332,Z3660,Z332,Z332⟩,⟨Z980,Z4112,Z980,Z980⟩,Z1842,Z2606⟩,⟨⟨Z508,Z3880,Z508,Z508⟩,(R u85 Z1166 85),Z2027,(R u57 Z2918 57)⟩,⟨⟨Z618,Z3959,Z618,Z618⟩,(R Z1388 u92 92),Z2232,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3509,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z817,Z4053,Z817,Z817⟩,(R u37 (R u1 Z1677 1) 37),(R u63 Z2399 63)⟩,⟨⟨Z402,Z3719,Z402,Z402⟩,⟨Z1005,Z4135,Z1005,Z1005⟩,(R u101 Z1889 101),Z2653⟩,⟨⟨Z530,Z3905,Z530,Z530⟩,Z1219,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨(R Z669 u69 69),Z3978,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1405,Z2257,(R u64 Z3275 64)⟩⟩,⟨⟨⟨Z163,Z3564,Z163,Z163⟩,⟨Z883,Z4072,Z883,Z883⟩,(R u114 Z1758 114),(R u64 Z2451 64)⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨(R u21 Z1057 21),(R Z4163 u120 120),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 Z1932 101),(R u114 Z2688 114)⟩,⟨⟨Z554,Z3923,Z554,Z554⟩,Z1282,Z2156,(R u57 Z3013 57)⟩,⟨⟨(R Z722 u94 94),Z3996,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u85 Z1488 85),(R u37 Z2278 37),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z735,Z4003,Z735,Z735⟩,Z1506,(R u101 Z2311 101)⟩,⟨⟨Z177,Z3572,Z177,Z177⟩,⟨Z920,Z4077,Z920,Z920⟩,Z1773,Z2468⟩,⟨⟨Z469,Z3787,Z469,Z469⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z559,Z3928,Z559,Z559⟩,Z1305,(R Z2168 u122 122),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z783,Z4022,Z783,Z783⟩,Z1570,Z2347⟩,⟨⟨Z289,Z3637,Z289,Z289⟩,⟨Z946,Z4097,Z946,Z946⟩,Z1814,(R u114 Z2583 114)⟩,⟨⟨Z497,Z3841,Z497,Z497⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u63 Z2823 63)⟩,⟨⟨Z595,Z3946,Z595,Z595⟩,Z1358,Z2221,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z805,Z4040,Z805,Z805⟩,Z1620,Z2375⟩,⟨⟨Z346,Z3668,Z346,Z346⟩,⟨Z985,(R Z4120 u120 120),Z985,Z985⟩,Z1856,Z2618⟩,⟨⟨Z515,Z3886,Z515,Z515⟩,Z1182,Z2042,(R u57 Z2926 57)⟩,⟨⟨(R Z644 u5 5),Z3965,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1393,Z2239,(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z146,Z3521,Z146,Z146⟩,⟨Z822,Z4059,Z822,Z822⟩,(R u101 (R u65 Z1704 65) 101),Z2413⟩,⟨⟨(R u1 Z414 1),Z3745,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1014,Z4148,Z1014,Z1014⟩,(R u101 Z1898 101),Z2664⟩,⟨⟨Z539,Z3911,Z539,Z539⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u57 Z2950 57)⟩,⟨⟨Z683,Z3984,Z683,Z683⟩,Z1410,Z2262,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z762,Z4008,Z762,Z762⟩,Z1513,(R u101 Z2320 101)⟩,⟨⟨Z184,Z3579,Z184,Z184⟩,⟨(R u114 Z924 114),Z4082,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1785,Z2483⟩,⟨⟨Z474,Z3810,Z474,Z474⟩,(R u21 Z1081 21),Z1958,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z566,Z3933,Z566,Z566⟩,Z1312,Z2191,Z3052⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z789,Z4027,Z789,Z789⟩,Z1574,Z2358⟩,⟨⟨Z300,Z3645,Z300,Z300⟩,⟨Z962,Z4103,Z962,Z962⟩,Z1819,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z606,Z3950,Z606,Z606⟩,Z1365,Z2225,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z809,Z4045,Z809,Z809⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u63 Z2385 63)⟩,⟨⟨Z374,Z3708,Z374,Z374⟩,⟨Z992,Z4126,Z992,Z992⟩,Z1868,Z2642⟩,⟨⟨Z519,Z3898,Z519,Z519⟩,Z1195,Z2055,(R u121 Z2935 121)⟩,⟨⟨Z650,Z3969,Z650,Z650⟩,Z1398,Z2250,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨Z152,Z3531,Z152,Z152⟩,⟨(R u21 (R u1 Z842 1) 21),Z4063,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1735 u50 50),Z2426⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1039 u92 92),(R Z4154 u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u37 Z1906 37),(R u114 Z2675 114)⟩,⟨⟨Z544,Z3915,Z544,Z544⟩,(R u57 Z1251 57),Z2135,Z2999⟩,⟨⟨Z695,Z3988,Z695,Z695⟩,(R u21 Z1449 21),Z2266,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3401,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,Z4012,Z774,Z774⟩,Z1523,Z2330⟩,⟨⟨Z188,Z3602,Z188,Z188⟩,⟨(R u114 Z929 114),Z4086,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1798,(R Z2487 u128 128)⟩,⟨⟨Z479,Z3826,Z479,Z479⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R Z2778 u50 50)⟩,⟨⟨Z582,Z3937,Z582,Z582⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2195,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z793,Z4031,Z793,Z793⟩,Z1585,Z2366⟩,⟨⟨(R Z321 u5 5),Z3653,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z970,Z4108,Z970,Z970⟩,Z1839,Z2598⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,(R u85 Z1157 85),Z2017,(R u57 Z2914 57)⟩,⟨⟨(R Z615 u92 92),Z3955,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1384,Z2229,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z813,Z4050,Z813,Z813⟩,Z1659,(R u63 Z2390 63)⟩,⟨⟨Z379,Z3715,Z379,Z379⟩,⟨Z997,Z4130,Z997,Z997⟩,(R u37 Z1879 37),Z2646⟩,⟨⟨Z524,Z3902,Z524,Z524⟩,Z1206,Z2064,(R u121 Z2939 121)⟩,⟨⟨Z660,Z3974,Z660,Z660⟩,Z1402,Z2254,(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨Z159,Z3559,Z159,Z159⟩,⟨(R u85 (R u65 Z868 65) 85),Z4068,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1753,Z2439⟩,⟨⟨(R u65 Z447 65),Z3764,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1048 21),Z4158,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u37 Z1912 37),Z2682⟩,⟨⟨Z548,Z3920,Z548,Z548⟩,(R u121 Z1271 121),Z2141,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z715,Z3993,Z715,Z715⟩,Z1470,Z2270,Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z779,Z4018,Z779,Z779⟩,Z1559,Z2341⟩,⟨⟨Z261,Z3608,Z261,Z261⟩,⟨Z942,Z4093,Z942,Z942⟩,Z1809,(R u114 Z2571 114)⟩,⟨⟨Z491,Z3832,Z491,Z491⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R Z2803 u120 120)⟩,⟨⟨Z589,Z3942,Z589,Z589⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2217,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z800,Z4036,Z800,Z800⟩,(R Z1603 u127 127),Z2370⟩,⟨⟨Z333,Z3661,Z333,Z333⟩,⟨Z981,Z4114,Z981,Z981⟩,Z1843,Z2607⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,(R u85 Z1167 85),Z2028,(R u57 Z2921 57)⟩,⟨⟨Z619,Z3961,Z619,Z619⟩,(R Z1389 u92 92),Z2233,(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z818,Z4054,Z818,Z818⟩,(R u37 (R u1 Z1678 1) 37),Z2400⟩,⟨⟨Z403,Z3721,Z403,Z403⟩,⟨Z1007,Z4136,Z1007,Z1007⟩,(R u101 Z1890 101),Z2654⟩,⟨⟨Z531,Z3906,Z531,Z531⟩,Z1222,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R Z670 u69 69),Z3979,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1406,Z2258,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z172,Z3566,Z172,Z172⟩,⟨Z894,Z4073,Z894,Z894⟩,Z1760,Z2457⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4165,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1933 101),(R u114 Z2689 114)⟩,⟨⟨Z555,Z3924,Z555,Z555⟩,Z1288,Z2158,(R u57 Z3014 57)⟩,⟨⟨(R Z723 u94 94),Z3997,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u85 Z1490 85),(R u37 Z2284 37),Z3328⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
