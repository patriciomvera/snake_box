import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2570541 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 56630687899719) (lf 128108474212521) (lf 3342701)) (node (lf 12147925125) (lf 16040845519) (lf 9445818464107210014896) (lf 126457259802696)) (node (lf 89464347826477860678565896) (lf 8120901705) (lf 1153058410315186392) (lf 89464347826477860678565896)) (node (lf 1098981675319574692) (lf 1876069) (lf 3522845) (lf 1098981675319574692))) (node (node (lf 4764803079) (lf 1035945575865450695) (lf 68726792429645) (lf 3187075)) (node (lf 1777801) (lf 131955422773452) (lf 2056437) (lf 138552827412566)) (node (lf 7315267629) (lf 16846151899) (lf 1711436586065690716) (lf 7315267629)) (node (lf 8389107765) (lf 108203214755541699262988326) (lf 3547567) (lf 8389107765))) (node (node (lf 2751537157) (lf 7969930299079227113608) (lf 62129856897071) (lf 1376296)) (node (lf 55528894275589) (lf 121510330785941) (lf 16712114405) (lf 139654889193596)) (node (lf 12819226791) (lf 139103053717709) (lf 14093884496544365527102) (lf 12819226791)) (node (lf 2105535) (lf 57731273498665) (lf 3391829) (lf 2105535))) (node (node (lf 13825851535) (lf 14832738501) (lf 1080995317645164718) (lf 131953475846196)) (node (lf 56627600613383) (lf 9076798002144061571270) (lf 17114800375) (lf 56627600613383)) (node (lf 16174686381) (lf 69825364418639) (lf 17249050873) (lf 16174686381)) (node (lf 117111747322053) (lf 66527500509225) (lf 3490145) (lf 117111747322053)))) (node (node (node (lf 9798992004) (lf 56630687883271) (lf 136904835670185) (lf 3408241)) (node (lf 954862087049461892) (lf 5436465225) (lf 9445818463007429755056) (lf 139651399532616)) (node (lf 128104447385737) (lf 136903762043081) (lf 8389615707) (lf 128104447385737)) (node (lf 1098981675319459988) (lf 13134568226422339960868) (lf 3522857) (lf 1098981675319459988))) (node (node (lf 10134560903) (lf 1646665) (lf 132507057823949) (lf 3416479)) (node (lf 12483518610) (lf 5704933395) (lf 2056439) (lf 136354743648356)) (node (lf 11611185293) (lf 6241869909) (lf 141304224653533) (lf 11611185293)) (node (lf 139100906021045) (lf 127008828350631) (lf 3211591) (lf 139100906021045))) (node (node (lf 110512261111943) (lf 8560262142083443753096) (lf 13503521126143398363182) (lf 125355600674856)) (node (lf 125905692598437) (lf 8117540287063797563540) (lf 16980549845) (lf 125905692598437)) (node (lf 16040452239) (lf 138553297895628) (lf 9445881521099734106302) (lf 16040452239)) (node (lf 2105521) (lf 66527500755017) (lf 3539285) (lf 2105521))) (node (node (lf 10403094675) (lf 15906480269) (lf 62129856913489) (lf 1638472)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 17114783959) (lf 127005338443943)) (node (lf 12550840499) (lf 139652943790286) (lf 3162371) (lf 12550840499)) (node (lf 125907571875973) (lf 128108608659625) (lf 3391845) (lf 125907571875973)))) (node (node (node (lf 11074084997) (lf 127007486189767) (lf 9150634525732254580904) (lf 3252619)) (node (lf 14429642899) (lf 7583965261) (lf 1007715) (lf 131955623329876)) (node (lf 1044928033423917192) (lf 14564368585) (lf 17114833147) (lf 1044928033423917192)) (node (lf 12819341499) (lf 9003074085041039229124) (lf 3326251) (lf 12819341499))) (node (node (lf 13355835527) (lf 99135754527523827993837576) (lf 139104127590605) (lf 3539325)) (node (lf 1279072875734843412) (lf 14295916691) (lf 2056419) (lf 136354877866086)) (node (lf 8707709976289488437388) (lf 8389369941) (lf 9445872513900345131196) (lf 8707709976289488437388)) (node (lf 139100905971885) (lf 8781695141208057757862) (lf 3424585) (lf 139100905971885))) (node (node (lf 13490266249) (lf 1794255) (lf 132507192058031) (lf 138549740404776)) (node (lf 99517413499013) (lf 9003002018649834291348) (lf 16443416757) (lf 99517413499013)) (node (lf 7583703087) (lf 778331) (lf 9408965512754617893054) (lf 7583703087)) (node (lf 55530505183301) (lf 62129454227529) (lf 3473751) (lf 55530505183301))) (node (node (lf 46732801122323) (lf 7449747535) (lf 13577312604388730732592) (lf 1884262)) (node (lf 126455515512999) (lf 48934106603593) (lf 1693419988264484920) (lf 126455515512999)) (node (lf 33538930286613) (lf 193520355475544) (lf 3326211) (lf 33538930286613)) (node (lf 125908377182341) (lf 136904835915977) (lf 3539301) (lf 125908377182341)))) (node (node (node (lf 13221666949) (lf 127007083520135) (lf 62129722662989) (lf 3449251)) (node (lf 1237129) (lf 925777) (lf 811059) (lf 125358687682646)) (node (lf 1433773) (lf 104576584825608357357961242) (lf 17114816699) (lf 1433773)) (node (lf 68723570860085) (lf 1892455) (lf 3506485) (lf 68723570860085))) (node (node (lf 7305658333200028598407) (lf 128106595147913) (lf 1135039063399170220) (lf 3441023)) (node (lf 29140078370853) (lf 12544200349672429731908) (lf 1859763) (lf 138554572243056)) (node (lf 7449468967) (lf 1024093) (lf 9445872510601273245884) (lf 7449468967)) (node (lf 17114325179) (lf 1908841) (lf 3244363) (lf 17114325179))) (node (node (lf 13691363460) (lf 7315497029) (lf 140203773452495) (lf 116560312827956)) (node (lf 1026915284316102788) (lf 103367511432038939215151126) (lf 8121147479) (lf 1026915284316102788)) (node (lf 132503030849705) (lf 8523604047) (lf 141304358969585) (lf 132503030849705)) (node (lf 55531042086981) (lf 57731139051561) (lf 3375457) (lf 55531042086981))) (node (node (lf 46732801122309) (lf 14966989007) (lf 132507192074417) (lf 2080894)) (node (lf 26940786663461) (lf 66526426882121) (lf 9445854497302812360920) (lf 26940786663461)) (node (lf 11363464594523139899412) (lf 1859683) (lf 3514795) (lf 11363464594523139899412)) (node (lf 1026937276964839556) (lf 132506789388489) (lf 3457383) (lf 1026937276964839556))))) (node (node (node (node (lf 1106053) (lf 47833655336967) (lf 136905372803273) (lf 3244399)) (node (lf 14295408773) (lf 14966972559) (lf 8892402629997261095088) (lf 131954818023496)) (node (lf 97318121824421) (lf 119311441764553) (lf 1153058410180968664) (lf 97318121824421)) (node (lf 1098981675319574676) (lf 13134568226422340206660) (lf 3227941) (lf 1098981675319574676))) (node (node (lf 2617434119) (lf 963883583378350214) (lf 13429734148748914294828) (lf 3219847)) (node (lf 118757323341960) (lf 1728595) (lf 2007267) (lf 139652339056726)) (node (lf 7315365933) (lf 14967070875) (lf 1711436586065690684) (lf 7315365933)) (node (lf 8389107757) (lf 131407277777095) (lf 3178821) (lf 8389107757))) (node (node (lf 4899282953) (lf 8560226109437932765320) (lf 69826572574799) (lf 109962437656616)) (node (lf 10773132750418941878276) (lf 121510599237829) (lf 16712114389) (lf 10773132750418941878276)) (node (lf 16040452263) (lf 121510666338508) (lf 14093884494345342271550) (lf 16040452263)) (node (lf 1548465) (lf 66528037642343) (lf 3424597) (lf 1548465))) (node (node (lf 1225023082331209736) (lf 15906480325) (lf 1144046262788145326) (lf 136351522422836)) (node (lf 1324083581899038726) (lf 8191327264458147414166) (lf 16712130791) (lf 1324083581899038726)) (node (lf 16174686377) (lf 140202699612375) (lf 17249050865) (lf 16174686377)) (node (lf 125907840344261) (lf 132506789404901) (lf 3514795) (lf 125907840344261)))) (node (node (node (lf 4630683653) (lf 12027664488512367419398) (lf 9150666052579048063176) (lf 3457393)) (node (lf 1237015) (lf 7583965263) (lf 1007735) (lf 117661971955796)) (node (lf 792726454291169416) (lf 14564384969) (lf 8389615675) (lf 792726454291169416)) (node (lf 66524279119913) (lf 130307766132901) (lf 3162411) (lf 66524279119913))) (node (node (lf 11208302727) (lf 57729796874311) (lf 132507057823917) (lf 3441021)) (node (lf 14631002258) (lf 5839151123) (lf 2023651) (lf 138553766936676)) (node (lf 15906218149) (lf 8389369947) (lf 141304224653501) (lf 15906218149)) (node (lf 12685058221) (lf 131407143297191) (lf 3227975) (lf 12685058221))) (node (node (lf 11342520453) (lf 181425459019852) (lf 13503584177088541343790) (lf 126455112319016)) (node (lf 99517145063557) (lf 9003002018649834406036) (lf 16980549813) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 1826911) (lf 9445881521099733975230) (lf 8781505959783715618958)) (node (lf 140750240579760) (lf 66527500754985) (lf 3359063) (lf 140750240579760))) (node (node (lf 12013723795) (lf 8707854109071898083468) (lf 13577312605488510992464) (lf 1736788)) (node (lf 127004935774343) (lf 9076798001593970114710) (lf 16577781975) (lf 127004935774343)) (node (lf 12148170899) (lf 6376104017) (lf 3187075) (lf 12148170899)) (node (lf 125908377247941) (lf 136905372803303) (lf 3424613) (lf 125908377247941)))) (node (node (node (lf 13221568645) (lf 113812943986823) (lf 9150666052578913616040) (lf 3375481)) (node (lf 14429642887) (lf 663629) (lf 1007699) (lf 136353669906516)) (node (lf 1044931881915957384) (lf 16711885013) (lf 16980599003) (lf 1044931881915957384)) (node (lf 9224227824150620029082) (lf 9003074085041039229092) (lf 3391797) (lf 9224227824150620029082))) (node (node (lf 11208417415) (lf 99135754527527676485877768) (lf 139104127590573) (lf 3359103)) (node (lf 1279072875734794252) (lf 14698602707) (lf 2056403) (lf 138553901154406)) (node (lf 1433647) (lf 761941) (lf 9445872513900345000124) (lf 1433647)) (node (lf 1564735) (lf 9076843046387410583718) (lf 3457353) (lf 1564735))) (node (node (lf 900812293645844612) (lf 14631420108) (lf 140203907735759) (lf 139649252048936)) (node (lf 125906229502117) (lf 1761367) (lf 2023543) (lf 125906229502117)) (node (lf 7583703085) (lf 6376054863) (lf 141304359002361) (lf 7583703085)) (node (lf 55531042054213) (lf 62129454227497) (lf 3490135) (lf 55531042054213))) (node (node (lf 3556941829) (lf 7449731143) (lf 132507192107241) (lf 1966192)) (node (lf 126455112851590) (lf 66526426882133) (lf 1693419988264353848) (lf 126455112851590)) (node (lf 11363464596172608782372) (lf 193520355475536) (lf 3350935) (lf 11363464596172608782372)) (node (lf 954875284611965060) (lf 136904835915945) (lf 3359079) (lf 954875284611965060)))) (node (node (node (lf 13221798021) (lf 127008023109831) (lf 62129722662957) (lf 3473785)) (node (lf 1777815) (lf 132505178595529) (lf 679987) (lf 126458199326806)) (node (lf 1532077) (lf 14967087323) (lf 2072701) (lf 1532077)) (node (lf 8389107771) (lf 61029942616135) (lf 3522869) (lf 8389107771))) (node (node (lf 1122313) (lf 128107132035269) (lf 1135037413527748780) (lf 3473791)) (node (lf 29139809902597) (lf 12544200349672429731860) (lf 1728691) (lf 139654083887216)) (node (lf 7449600047) (lf 68725718556749) (lf 2089087) (lf 7449600047)) (node (lf 17114325167) (lf 62129454243941) (lf 3293515) (lf 17114325167))) (node (node (lf 13691617421) (lf 14027432133) (lf 140203773452463) (lf 117659824472116)) (node (lf 1026919682631049348) (lf 103367511405016791359471638) (lf 8523800679) (lf 1026919682631049348)) (node (lf 16174686383) (lf 778319) (lf 17249067257) (lf 16174686383)) (node (lf 55531042021381) (lf 66528037642313) (lf 3408225) (lf 55531042021381))) (node (node (lf 12147925139) (lf 16040730831) (lf 132507057856689) (lf 116561655005256)) (node (lf 22542605918217) (lf 5973385289) (lf 1153058410315284712) (lf 22542605918217)) (node (lf 11363464596172608667668) (lf 6913040483) (lf 3547567) (lf 11363464596172608667668)) (node (lf 1630279) (lf 132506789388457) (lf 3506535) (lf 1630279))))) (node (node (node (node (lf 1204357) (lf 56629748359175) (lf 136905372803241) (lf 3342703)) (node (lf 14295670933) (lf 16040714383) (lf 9445818464107209818288) (lf 136352864600136)) (node (lf 92919941079177) (lf 136903762043093) (lf 2056315) (lf 92919941079177)) (node (lf 1098977826827436180) (lf 13134568226422340206628) (lf 3227943) (lf 1098977826827436180))) (node (node (lf 4764917767) (lf 1035941177416278150) (lf 13429788193594314162220) (lf 3375485)) (node (lf 483355) (lf 5839167571) (lf 2007251) (lf 126459138850916)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 1711436586065559612) (lf 15906250925)) (node (lf 12685107381) (lf 131407277777063) (lf 3227973) (lf 12685107381))) (node (node (lf 11342520455) (lf 8560262138234951729288) (lf 69826438291535) (lf 116559507521576)) (node (lf 99517413531813) (lf 121510330671253) (lf 16712114357) (lf 99517413531813)) (node (lf 12819226767) (lf 138553297944788) (lf 140203773386943) (lf 12819226767)) (node (lf 17248526513) (lf 62129454243913) (lf 3473749) (lf 17248526513))) (node (node (lf 1543675923) (lf 15906611405) (lf 1974385) (lf 138550545711156)) (node (lf 1324114368627269638) (lf 9076798002144061571222) (lf 16712130775) (lf 1324114368627269638)) (node (lf 3959857203) (lf 140202699579599) (lf 17249018097) (lf 3959857203)) (node (lf 125908377215173) (lf 136904835916005) (lf 3539297) (lf 125908377215173)))) (node (node (node (lf 4630814725) (lf 12027736546106405347334) (lf 9150666052579048063144) (lf 3482023)) (node (lf 5838659603) (lf 663631) (lf 974931) (lf 125358553464916)) (node (lf 1044931881915957412) (lf 16711885015) (lf 8523833435) (lf 1044931881915957412)) (node (lf 171527639564328) (lf 128108474179749) (lf 3244331) (lf 171527639564328))) (node (node (lf 13355786375) (lf 57729796874309) (lf 139104396091597) (lf 3473789)) (node (lf 14631256219) (lf 14430150867) (lf 2023635) (lf 139653278580836)) (node (lf 15906349229) (lf 761947) (lf 139104127525053) (lf 15906349229)) (node (lf 16980091061) (lf 9076870068535266394310) (lf 3342663) (lf 16980091061))) (node (node (lf 13490004101) (lf 1695949) (lf 140203907735783) (lf 131952670539816)) (node (lf 125906229469349) (lf 9002984002601856041108) (lf 16443547861) (lf 125906229469349)) (node (lf 1450033) (lf 6376087639) (lf 9445881521099197104318) (lf 1450033)) (node (lf 1613893) (lf 57731273269289) (lf 3408215) (lf 1613893))) (node (node (lf 7748434236364146507923) (lf 1695823) (lf 13577312605488510992432) (lf 1753174)) (node (lf 127005338427527) (lf 1777753) (lf 2039929) (lf 127005338427527)) (node (lf 1482805) (lf 1585318752055656528) (lf 3227907) (lf 1482805)) (node (lf 117111747289221) (lf 132506789404873) (lf 3457381) (lf 117111747289221)))) (node (node (node (lf 11074117765) (lf 127008023060679) (lf 1941613) (lf 3408249)) (node (lf 117657878806662) (lf 7583965257) (lf 1007667) (lf 138552693194836)) (node (lf 1044931881915941000) (lf 16711885001) (lf 16980598971) (lf 1044931881915941000)) (node (lf 1548349) (lf 9003056068993060733092) (lf 3424565) (lf 1548349))) (node (node (lf 13355901063) (lf 99135754527527676485861384) (lf 1135039063399366828) (lf 3383707)) (node (lf 4228079639) (lf 14430134419) (lf 2056371) (lf 139653412798566)) (node (lf 3288719399) (lf 8389369933) (lf 9445872513899808129212) (lf 3288719399)) (node (lf 8523341883) (lf 9076870068535266164902) (lf 3490121) (lf 8523341883))) (node (node (lf 368653) (lf 6241787981) (lf 140203907735727) (lf 1474612)) (node (lf 125906229436549) (lf 103367511432038939215151174) (lf 8523817079) (lf 125906229436549)) (node (lf 7583703081) (lf 8523604055) (lf 141304359002353) (lf 7583703081)) (node (lf 46734143692805) (lf 66527500738633) (lf 3391835) (lf 46734143692805))) (node (node (lf 5704425477) (lf 7449862223) (lf 132507192107185) (lf 2031736)) (node (lf 126455515504774) (lf 5973401673) (lf 13872496543862660726840) (lf 126455515504774)) (node (lf 11363464596172608782356) (lf 193520355442768) (lf 3416479) (lf 11363464596172608782356)) (node (lf 1026932878649892996) (lf 128108608430249) (lf 3408231) (lf 1026932878649892996)))) (node (node (node (lf 7231862348606289805445) (lf 118211393151111) (lf 68727060930637) (lf 3506553)) (node (lf 1220745) (lf 132505178579145) (lf 13651140118577370775602) (lf 131955757547606)) (node (lf 1532079) (lf 14832853147) (lf 68727732019293) (lf 1532079)) (node (lf 4094074925) (lf 108203214782563847118798918) (lf 3326265) (lf 4094074925))) (node (node (lf 2751537159) (lf 128107668971721) (lf 1957999) (lf 3506559)) (node (lf 55528894308389) (lf 12544182333624451366932) (lf 9224480056518695862450) (lf 138555109113976)) (node (lf 11879702695) (lf 8389369941) (lf 14093884496544902529118) (lf 11879702695)) (node (lf 139650796044462) (lf 66527500755045) (lf 3342667) (lf 139650796044462))) (node (node (lf 113811198697607) (lf 14832771277) (lf 140203773255855) (lf 125356405981236)) (node (lf 1368103) (lf 103367511432038939215052822) (lf 8523800663) (lf 1368103)) (node (lf 11879686313) (lf 1040479) (lf 17249067249) (lf 11879686313)) (node (lf 11953868503918762827780) (lf 66528037642281) (lf 3440993) (lf 11953868503918762827780))) (node (node (lf 14295408787) (lf 14966972615) (lf 141303419347121) (lf 117661166649416)) (node (lf 89464347826477860678582308) (lf 8120901717) (lf 1153058410315284696) (lf 89464347826477860678582308)) (node (lf 103915996881045) (lf 15504023779) (lf 3383707) (lf 103915996881045)) (node (lf 47834058006599) (lf 136904835899593) (lf 3178861) (lf 47834058006599))))) (node (node (node (node (lf 1204359) (lf 56630687948871) (lf 132506789159081) (lf 3375473)) (node (lf 117110136283269) (lf 1712209) (lf 9445818464106941382832) (lf 138551887888456)) (node (lf 128104447402149) (lf 14564384981) (lf 8523849851) (lf 128104447402149)) (node (lf 9002857884217955877012) (lf 13134550210374361710628) (lf 3457321) (lf 9002857884217955877012))) (node (node (lf 4765048839) (lf 1035945575865442438) (lf 139104396091621) (lf 3391869)) (node (lf 745499) (lf 6107603027) (lf 2007219) (lf 131956697071716)) (node (lf 12684992677) (lf 1810525) (lf 1711436585126035516) (lf 12684992677)) (node (lf 16980091067) (lf 128108608413863) (lf 3342661) (lf 16980091067))) (node (node (lf 13490004103) (lf 8560262142083443769480) (lf 69826438291503) (lf 117659019165736)) (node (lf 95119098552453) (lf 9003002018649834406084) (lf 16980549861) (lf 95119098552453)) (node (lf 16040583343) (lf 138553297944780) (lf 9445881521099734106334) (lf 16040583343)) (node (lf 2105533) (lf 62129454243881) (lf 3490133) (lf 2105533))) (node (node (lf 3422724115) (lf 14832738445) (lf 62129856946257) (lf 139650057355316)) (node (lf 96218610196615) (lf 9076770979996205891734) (lf 17114783975) (lf 96218610196615)) (node (lf 3557187603) (lf 122610177982670) (lf 1157564759124410608) (lf 3557187603)) (node (lf 117111478853765) (lf 128108608659657) (lf 3375461) (lf 117111478853765)))) (node (node (node (lf 10000343173) (lf 118211393167559) (lf 8855486620552901755048) (lf 3391859)) (node (lf 5838659591) (lf 5436448841) (lf 974899) (lf 126458065109076)) (node (lf 8560081976655523119240) (lf 136903762026697) (lf 8523833403) (lf 8560081976655523119240)) (node (lf 4228358203) (lf 130307497435301) (lf 3309867) (lf 4228358203))) (node (node (lf 10134610055) (lf 99135754527527676485877828) (lf 139104396091565) (lf 3506557)) (node (lf 4093812749) (lf 14698586323) (lf 2023603) (lf 131956831289446)) (node (lf 15906218125) (lf 68725718605909) (lf 9445872513900345131228) (lf 15906218125)) (node (lf 16980091053) (lf 9076870068535266394278) (lf 3408201) (lf 16980091053))) (node (node (lf 110512261111941) (lf 1794253) (lf 132507192058063) (lf 136350717116456)) (node (lf 125905424130181) (lf 9003002017000365523092) (lf 16443547829) (lf 125905424130181)) (node (lf 62125695688745) (lf 8523604059) (lf 9445881518900173848766) (lf 62125695688745)) (node (lf 46734412161093) (lf 66528037642341) (lf 3424599) (lf 46734412161093))) (node (node (lf 1220629) (lf 5436465223) (lf 13577312605488242360368) (lf 1867876)) (node (lf 95668787273862) (lf 5973401685) (lf 1693419988264484952) (lf 95668787273862)) (node (lf 29140480991253) (lf 1585318752055656528) (lf 3252619) (lf 29140480991253)) (node (lf 125907840311429) (lf 132506789404841) (lf 3506533) (lf 125907840311429)))) (node (node (node (lf 11074183301) (lf 118210990497927) (lf 68727060930661) (lf 3424633)) (node (lf 1237141) (lf 663625) (lf 811091) (lf 139652204838996)) (node (lf 163831125229612) (lf 1117012018962530504) (lf 17114816731) (lf 163831125229612)) (node (lf 4094124085) (lf 9003074083391570215076) (lf 3473717) (lf 4094124085))) (node (node (lf 13356032135) (lf 128107132035271) (lf 1080994217999302828) (lf 3408255)) (node (lf 1351717) (lf 1744981) (lf 1859795) (lf 136355548954736)) (node (lf 7449485359) (lf 761933) (lf 9335178535360133824700) (lf 7449485359)) (node (lf 8523341871) (lf 9076870067985174806694) (lf 3195211) (lf 8523341871))) (node (node (lf 630797) (lf 7315529805) (lf 132507191861423) (lf 109963242962996)) (node (lf 810742502202318980) (lf 103366625961301253300994070) (lf 8121147495) (lf 810742502202318980)) (node (lf 11879702697) (lf 778327) (lf 17249067261) (lf 11879702697)) (node (lf 55530236715013) (lf 66527500738601) (lf 3318163) (lf 55530236715013))) (node (node (lf 5704687637) (lf 14027448519) (lf 132507192074449) (lf 2064508)) (node (lf 1384489) (lf 8120901719) (lf 1693419987324829752) (lf 1384489)) (node (lf 11363446580124630417428) (lf 193520221225040) (lf 3449251) (lf 11363446580124630417428)) (node (lf 1026937276696404100) (lf 136905372803301) (lf 3424615) (lf 1026937276696404100)))) (node (node (node (lf 1105927) (lf 127008023044231) (lf 68727060930605) (lf 3539321)) (node (lf 1777813) (lf 114912791199944) (lf 2023669) (lf 136353804124246)) (node (lf 12483674284) (lf 14967070931) (lf 68726792364093) (lf 12483674284)) (node (lf 68723570810925) (lf 108203214782563847118798886) (lf 3350935) (lf 68723570810925))) (node (node (lf 40134925950983) (lf 8560262142083443769540) (lf 69826572574823) (lf 98967321215016)) (node (lf 55528894341157) (lf 12544200349672429617172) (lf 16980582645) (lf 139654620758136)) (node (lf 16040468655) (lf 139103053766869) (lf 14093884496544902398014) (lf 16040468655)) (node (lf 1564861) (lf 57731273498697) (lf 3375445) (lf 1564861))) (node (node (lf 13825597574) (lf 15906513101) (lf 1144046262788341966) (lf 126455917625396)) (node (lf 56628003282983) (lf 122609976533143) (lf 7986798679) (lf 56628003282983)) (node (lf 132503030833321) (lf 69825364451415) (lf 141304224751857) (lf 132503030833321)) (node (lf 11953940561512800755716) (lf 62129453998121) (lf 3473761) (lf 11953940561512800755716))) (node (node (lf 117110136283283) (lf 16040714439) (lf 9445818464107210014928) (lf 125357748158536)) (node (lf 89464347826474012186542088) (lf 66526426865737) (lf 1121531563521933528) (lf 89464347826474012186542088)) (node (lf 846776247694688404) (lf 15436906723) (lf 3522833) (lf 846776247694688404)) (node (lf 56630151028807) (lf 136904835899561) (lf 3309933) (lf 56630151028807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b0e18082fd0cf5 0x1b1610082f505a9 0xb52363c2f70cd9 0x19ca364c20706a6) (w 0x1b3633886cb8786 0x1b3e17e82f70d15 0x5fe0bf84a70311 0xb62368c5070a7d)) (q (w 0x124c15c46d3854a 0x6ec08f46d58a42 0xfd412146d78372 0x11c02680088487) (w 0x1b6e31485e88db3 0xb5e16e848d05ad 0xb7629c84a10a69 0x14d6274836505c1))) (q (q (w 0x189a29cc6350b95 0x1b7e2ed86dd8c52 0x1b8e1b886e18a42 0x151a372c421066a) (w 0x7d2373c4ad0966 0xb1c16584270032 0xabc26485130a5e 0xb4425282c88dd3)) (q (w 0x1324288852e8593 0x1bae27482e485a3 0x1bb603d80810011 0x1894377c6350c65) (w 0xb8c25682e88de3 0x21c0f382cc85c7 0x148436e860885d3 0x109c32e46f388d6)))) (q (q (q (w 0x14ba332c6610cca 0xdec1ce46f58952 0xc4c18a867a8def 0x1a1418886928df3) (w 0x18d430946f98df2 0x155c29946fb8c66 0x21416546fd8a22 0x172c31a85be8dff)) (q (w 0x156c2b086c08e03 0x140c24f85008e07 0x6b426586fc8a07 0x1c1e31a85d88e0b) (w 0x18642ca47098c66 0x1c3610b80388e17 0x1c0c35e85570d7d 0x17e430685d08e07))) (q (q (w 0x1c4620485028e1f 0xe1a389c6750cd2 0x1c4c3204715892e 0x1c5e31485c08e27) (w 0x10041c847198bb6 0x1c1e38385ca8e37 0x1c1c16a471d86de 0x17862f185e08e3f)) (q (w 0x170a390c21505cd 0x1c641b745c38c32 0xb1a391c2fd057e 0x1444298472583c2) (w 0x1bfe26886fe8e4f 0x1ca633483110cd5 0x140a395c6350c49 0x12bc0c1472d8806))))) (q (q (q (q (w 0x1cc60ae811e8e5f 0x198e32b83150cc5 0x1cce19384150a6d 0x1cd633d80850cad) (w 0x17cc39bc6350c0d 0x1954042866a8e73 0x1cf621382dc8e77 0x1a4a39fc4b50a61)) (q (w 0x16ea3a0c4bf0992 0x45c125858f0bae 0x6bc22a811e8e87 0x102427f4745834e) (w 0x1d260b181ca8e8f 0x12023a5c2170011 0x6b4299474d88aa 0x15cc2c8474f8996))) (q (q (w 0xab41654591822e 0x1d4e36b81ca8ea3 0xe1a3aac1ad018a 0x137435f47578932) (w 0x91412d82468eb3 0x1d6e314859284b7 0x1d762e385e30b31 0xc5434f475f82ee)) (q (w 0xc3433e47618616 0x17123b0c7610d0a 0xaf43b1c5ed0c1a 0x1c641bb4765870e) (w 0x1da619183688ecf 0x171a3b3c767057d 0x154c27d476b8bc6 0x58c08a476d89c2)))) (q (q (q (w 0x1dc620a82dc8edf 0x17ca3b9c6190c2d 0x143429f47758c6a 0x85c06e80388eef) (w 0x1dee21384808ef3 0x13f22c7c58f022d 0x1cdc319477d89c2 0x1cde07581128c67)) (q (w 0x984129477f87ea 0x1e0e0a384608f03 0x145c3c2c5470a96 0x57406281148f0f) (w 0xcc0ab81128f13 0x1ac0b48095023e 0x58c089406b8f12 0x84433e478b880e))) (q (q (w 0x1c2c315478d8436 0x1e3e30c862a8e17 0x1492385c70b0a49 0x1f400447918672) (w 0x19b23cac0830f27 0x130c27f4797842a 0x1e6e0f882cc8f33 0x19aa3cec48b0a49)) (q (w 0x1a5a3cfc66905f6 0x1e643cf47a18ab6 0x138c1d3879705da 0x1e5c177866a8f2f) (w 0x1e8e13184388f2f 0x138c17687990f2d 0x7941ca4797874e 0xce438581728f4b)))))) (q (q (q (q (q (w 0x18642e7470b8342 0x16c23d3c2d50c72 0x8cc3d4c5dd0c32 0x1eb628885468f57) (w 0x10c2bb85b10465 0x18442b645b18bba 0x1ec6000858d0f5f 0xe441ca812b0871)) (q (w 0x49409581148f67 0x6c408f47b58872 0x1ebc2dc41a98352 0xdb23d7c24b0002) (w 0x189c29246e18dc2 0x1b7c29247b78aea 0xb523ddc3770f73 0x1efe26e87bd86aa))) (q (q (w 0x1f062e086290b5d 0x10c41c847c3845e 0x1f1e384853e8f8b 0x1b22b8c5730ae1) (w 0x11f43d1457382d6 0xe4c08a8395024a 0x125c1c1447d819a 0x15d42e085e90572)) (q (w 0x18f42f0836c8bd3 0x1484233853c8f47 0x1764312863906da 0x172c2e7857d0aee) (w 0x178c2e9457d85aa 0x3f605e80fc8ba7 0xaea3e4c5070a41 0xdda3e5c33300ee)))) (q (q (q (w 0x1c7c1b847cd8dbe 0x1f3e38c83708e3f 0x1f4633784170ce5 0x11fa3e9c7b906e1) (w 0xdc23eac487024a 0x1f5421d47d78e0e 0x146408f47d588fe 0x16d62f185b48fb3)) (q (w 0x19a22f1c29906e9 0x74c15c47db842a 0x1f7e26284fa8fbb 0xafc3f0c5c30c55) (w 0xe5420a81cd0a42 0x124c15d47e38726 0x18ac2e387e58a4a 0x16542cc85770af2))) (q (q (w 0x15bc2b680008aef 0x15be26083908adb 0x137415d87010f79 0x4f40e54579854a) (w 0x126c15d45958282 0x97c21d459982ee 0x1a0a2e3c481090e 0x19723dec67f082e)) (q (w 0x18123f3c65703a6 0x74c33446058b22 0x96429047e98cde 0x7de00d81f68fd7) (w 0x47a2c4c57b0b11 0x159433047ed81d2 0x8ca3f7c65d082e 0x166a119c29507be))))) (q (q (q (q (w 0x75433f457b8af6 0x1ec408b41db83b6 0x15d42d7822e8b37 0x198431383d1052a) (w 0x1fbc3f385650a42 0x14823d8c3310cae 0x1ea41bb47ef882a 0x1fc62bb81748f53)) (q (w 0xa540e987c3057d 0x1a2435d86ad07a2 0x1fce14a822e8f87 0xaea2c6c58d022d) (w 0x1fde29087f58fc2 0x92a3fcc4910705 0x69408f45b98b72 0xae424985248ff7))) (q (q (w 0x17062ba85c10c4e 0x177c305c60d0c15 0x1ffe1bb84710ffb 0x20060e983d1045d) (w 0x200e2a985590d71 0x200c360855f0d75 0x200e36d85ae8d83 0x16ca402c1270305)) (q (w 0x10cc1c945b38c1a 0x15ac2b48000900f 0x15ae30685868ad3 0x1efa2c3c33306e1) (w 0x15223ebc3550fae 0xa943df48098a22 0x203634e86bb1017 0x13fa407c2950d39)))) (q (q (q (w 0x7c41ca4811861e 0x205600d80089027 0x5d440bc4950a49 0x15d62ba85930c4e) (w 0x164e10d880f0f19 0x194a3c6c34b0dd5 0x13ea407c64706aa 0xccc2bc48198ac2)) (q (w 0x206e19987d68af3 0x1e622bcc0770af1 0x138c40c47998626 0x19da40ec677074e) (w 0x1aea40ec81d097e 0x1dc3f8481f8aca 0xa543ed47f18342 0x176c405836d0cda))) (q (q (w 0x148431386290b9a 0xd742b287d10ce6 0x19e4283833103f6 0x130440e87970cd6) (w 0x6843e948218986 0x209620b85209047 0x13fc413c30d0cd9 0xe9c27183551053)) (q (w 0x1814224482b9042 0x664138813b0c0b 0x14f4368812308ce 0x18e4290852506da) (w 0x18d430c86250bb2 0x137440585cb0b9e 0x20a42e7c3310a0e 0x7ec27183991056))))))) (q (q (q (q (q (q (w 0x20744108797074e 0x20a63cc866a9043 0x208641083a709c6 0x173a415c4e30f31) (w 0xc5427f45cf86aa 0x107c0cf8522905b 0x156c4108678833f 0x208626284fe883f)) (q (w 0x13fc26087b10cb9 0x7ec2ad86670a0e 0x19623d8c30d1042 0xc3441087b10f32) (w 0x1e5c1d384e3042a 0x20923d8c41f103a 0x13742be482f8c5e 0x199c330850706aa))) (q (q (w 0xcc4152855b0aca 0x1e5c0fd865b0cb2 0x1e643d8841f103a 0x1f2220fc4e3074e) (w 0xa543d986890f7a 0x176415c836d039a 0xcc428d86250b7e 0x1efc33c457d88ca)) (q (w 0xa942be86350b96 0x93426281fb06ae 0xdc41083150446 0x15f43eb881e8afb) (w 0x15f619881fb054a 0x19b232cc1ab0ff5 0x107c3cb83a90afa 0x20743d884e3074e)))) (q (q (q (w 0xe9c3cc866b0ab6 0xce43e943a989c6 0x1a6220fc3550a0e 0x202c3b085931002) (w 0x18a42d785cd101a 0x7ec28385250c4e 0x1dc3e1457d8662 0x7ec198857d0cce)) (q (w 0x141c19c86e08afb 0xd5414a84170b27 0x19ec34686970d22 0xa943eb46278d16) (w 0xcc40d0865b0cce 0x151c3ea86270afa 0x88c126827d04ee 0x1284260830d062a))) (q (q (w 0x1f7c3cc84fb0a02 0xdc0fd84e309da 0x146c3cb83ab074e 0x11b21d3c3a9103a) (w 0xb221d4c53d0c66 0xab416643ab839a 0x15f619e87f08a03 0xe122f3c6350bcd)) (q (w 0x18d60bb86278932 0x120232dc4c31021 0x6023b0c48704be 0x12a425785310716) (w 0x1e5e262850309fa 0xaea3d8c43f0a79 0x29c3a147b3867a 0xdf41d940a5814a))))) (q (q (q (q (w 0x1f0e2628654814f 0x17aa3e0c7c10469 0x1c0415d47d58f1e 0x1cac2f947f18da6) (w 0x1cae3fa85248be7 0x46c0b480d90301 0x1fee05b817e8feb 0x202e22284470e85)) (q (w 0x17aa406c3f109fd 0x1d8c1c145eb8c32 0x207620a85309023 0x13f22fcc60d0bf1) (w 0x105c291481f8f86 0x17b630685ec9063 0xf94306c4c109fd 0xfac281483389c6))) (q (q (w 0x14cc25a8182906b 0xaf4193806f106f 0x20741c448398572 0x6240c180b7096a) (w 0x185e3c786168313 0x2076277878f8a4a 0x14e4309483b8a0e 0x1bee37d84ee907b)) (q (w 0x20f6277883d05b1 0x1bee26a86fb0da1 0x5fa41fc1cd070d 0x1a02007c00f0022) (w 0x3ba420c3e10796 0x14c2421c1410066 0x10fc3474845884e 0x179c2e548478d22)))) (q (q (q (w 0x8040e982db070e 0xb41d945cb86f6 0x212604282cc8bcf 0x212e25184b90301) (w 0x213625184b90309 0x213e26882ad1091 0x2428c13f0a91 0x15405240018ae2)) (q (w 0xeca02ac0b10166 0x2961be83e309d6 0x1a9a058c0430469 0x11aa2b8c3dd07ae) (w 0xe3406c48538c12 0x215e1bd839e90ab 0x252402c8050309 0x1fea42cc0050006))) (q (q (w 0xdec1d047fb832a 0x217626f820110b7 0x17da42fc7d90a91 0x69c08f45f78c32) (w 0xa943f84619835e 0x218600982cc8fe3 0x19d2431c20105a9 0x1d62432c6550316)) (q (w 0x11543ec475989b2 0x1a0a3ecc54f0a96 0xe5a433c3e107ba 0x153a434c52f0962) (w 0x2522a6c54d0952 0x4a406c409582d6 0xc1c427454f802a 0x1dfe024877e909f)))))) (q (q (q (q (q (w 0x201a3d2c4cd0f49 0x13344094807898e 0x212626888489027 0x1b1242ec3bf10b9) (w 0x137c36446c589be 0x21a626388688d93 0x173a41dc4d51075 0xce441145cf85de)) (q (w 0x11f6262847c9047 0x62241cc4cb1071 0x137c2e541898996 0x45e2c581168b97) (w 0x92a2c5c5b70495 0x16f412545b78b76 0xc662ea83188497 0xc6224ec60f0939))) (q (q (w 0x18a424e43198c52 0x16062d08580893b 0x45a2bfc5a10afd 0x188c2c541178c42) (w 0x160e30885828b17 0x16922c2c6110b09 0x18442d545a18c22 0x16ae2eb85b68b4b)) (q (w 0x15e22cec59f0b39 0x93c374457985de 0x11f61ff847c8b3f 0x18d22dbc3bf0b95) (w 0x2f41c445bb817a 0x2f43ab81728b7b 0xf841eb867e8b97 0x59c0b2859a8bab)))) (q (q (q (w 0x5ec0ba80bb0baf 0x201400880d88c1f 0x1b6c2e54611830a 0x189c0b945cb8eb6) (w 0x18c4315857b0bd6 0x2f41e984170a46 0x10dc09685328c43 0x3340b581848c47)) (q (w 0x195c100865e8c53 0xaac101856c8c6b 0x197a155c2d905ae 0x1a2216bc661087e) (w 0x612374c6ad03a6 0xf3c32e486b8196 0xf3c35d486d8cc2 0xf3c339486f8d5a))) (q (q (w 0xf5435648718cde 0xf6c33f48738d12 0xf543344875879e 0xbcc36948778cde) (w 0xf3c35746d389b2 0x188c2974879877a 0x1bfc15880088c47 0xb1c131862290f7)) (q (w 0x165c2f6838490fb 0xf4c31081730922 0xb3a2cbc417017a 0x12542cb487f839a) (w 0x5c0c045978c42 0x1fd63fa81690c43 0x1b741c284910a41 0xa9c3d748818db6))))) (q (q (q (q (w 0x1ea411a48838552 0x5fc05b8386846b 0xafc15c806f092e 0x221609584368f53) (w 0x1ea638b86db0f51 0x604442c2651109 0x12a425785310a66 0x130c18284fc910f)) (q (w 0x3842cd488989ca 0x14442a5459b81be 0x5c09580d89117 0x14cc25a81810306) (w 0x1fd40c1488d85ba 0xd3c3bb47f582d2 0xa2c148824a8eef 0x106620c846a8517))) (q (q (w 0x11c2447c4b305cd 0xdc2399c3770e66 0xca41a787770e12 0x15ae2b5861a8653) (w 0x222a448c34f06e1 0xc9c3b8489389d2 0x225e1b18252912b 0x14ca448c32d1121)) (q (w 0x83c29a489984ca 0x227619f82529137 0xe72392c3410e49 0x14fa44fc37b087e) (w 0xcc4440453f836a 0x142c29248a1882e 0x79c12448a38336 0xba626882e8914b)))) (q (q (q (w 0x224a453c5570e4d 0x158c453842f0dae 0x13ac10a82e09153 0x109609084249157) (w 0x2c0ee80010b4d 0xab418182e48b4f 0x22be2aa87ac915b 0x22a633c88a90ce5)) (q (w 0x22c621081d90bd1 0x215a459c0250741 0x186a09ac137026a 0xdec27a83850bda) (w 0x9d41ce413789ae 0x8e01188b284eb 0xe0a459c44d090d 0xa242dc48b586f6))) (q (q (w 0x9941b28252916f 0x1bf439388a90636 0x19dc33c84cb035a 0x22e62b186729153) (w 0x12d429948bb8cee 0x16443004187830e 0x132c0c34425884a 0x1646226854c830f)) (q (w 0xfb4300c2150759 0x135c42d48bd889a 0x22fe20a852e90b7 0xd641ba82710a79) (w 0x230e21780d89183 0x231615683030e41 0xed2080c56b0201 0xe222b5c4e9089a)))))))) (q (q (q (q (q (q (q (w 0x9841a348c7816e 0x17e430d48c9859a 0x6c421787269197 0x17fc21141b18996) (w 0x105424448cd8b56 0xbac25b83ac919f 0xbae1f68215089a 0xeb442184b10aa1)) (q (w 0x13ac226856b05d6 0x1eac1bb42eb842a 0x150c24585408ad7 0x157436b87d88a83) (w 0x56c36b885e8a87 0xbaa3d5c55d02c2 0x1f541c142eb87da 0xfb422687608fb3))) (q (q (w 0x217e2ae844d0f56 0x22ae18182ad1155 0x234614d829d04a5 0xb2c166826103e9) (w 0x2356002807f11a7 0x14c246bc5150a61 0x236608f81a9085e 0xd7446dc5070fa5)) (q (w 0xb2c3c082cc91bb 0xd641a785aa8f03 0xd641a785b891bf 0x23862a98726869f) (w 0x47a471c34104a5 0x1b5a472c16102b6 0x12d40c241b18362 0x23a6198867691cf)))) (q (q (q (w 0x14c2475c21f05cd 0x1702476c4b5110a 0x17a22e0c7a9032a 0x94a2f4c331082e) (w 0x1ff41b947a9841e 0xba2238c47111df 0x142429048f1855a 0x96c0fc824491e7)) (q (w 0xeb40a180ee91eb 0x96c15048f78766 0x4c11f48f9848e 0x7e411f48fb848e) (w 0x23fe03f82cc91fb 0x24061b887190575 0x1eb2310c6210305 0x23823c1c8930f06))) (q (q (w 0xad400449039132 0xdc4384853c920b 0x241e283853c8e13 0x10b6216834105a1) (w 0x14c431088c30301 0x118a484c4a9095e 0x7fc13a490b84f6 0x744210838284eb)) (q (w 0x108613181f483a3 0xb82105c0270415 0x13a445e490d86c6 0x1234249881c917b) (w 0x122c3b984ee903b 0x1f4e1b887d30bba 0xe9e1d683a7075d 0xc3427e490f89c2))))) (q (q (q (q (w 0x93c1a2491189ca 0x178430e43458692 0x140a489c3710693 0x1cb248ac4030aca) (w 0xbf42c3472d861e 0x10fc28386f28b0f 0x10fc28383a8922f 0x130c16643a989b6)) (q (w 0x246e02380089233 0x14ba48ec3c909dd 0x18bc3ce491f884e 0x1c5c30a876b09de) (w 0x248617f84ee8f3b 0x248e273844d0f55 0x179a492c02d0449 0x156c3be45e78056))) (q (q (w 0x249e36f83728efb 0xb661b8870705b1 0x1f4a383c2010e3d 0xdd2494c3390342) (w 0x24b6277892b8692 0x24be32483cf0c99 0x18640e58475114d 0x208a498c80908aa)) (q (w 0x18da411c35d0a0e 0x68436885070f6e 0xd2427747b78672 0x24d62ab88089267) (w 0x24b61ed82951259 0x24de25f856109f9 0xdda49cc3fd0c19 0x161a3fec46f0ffa)))) (q (q (q (w 0x122c277493b9266 0x177436e87730a42 0xf24325493d8bb6 0x2424443493f8c86) (w 0x215600d88549213 0x5fa4a0c7d50a4d 0x77a4a1c01b038e 0x149a0efc5690b46)) (q (w 0x201406c45698f9a 0x13440c140d9830a 0x1f361ed864c8b47 0x1f724a2c4e309f5) (w 0xe4a4a3c6c50e02 0xfdc27d494986fa 0xf941be856e9297 0x253626e86d08adf))) (q (q (w 0x252a4a7c2ad05cd 0x6c4498494b8abe 0x254e143848492a3 0xf3c49e4955882a) (w 0x1f1c1b84957882e 0xf941be83a692b3 0xf9427d495b89c6 0x110c29e495d89c6)) (q (w 0x11ee23d81ca8887 0x1ec2387c70f0739 0x1bd44a547b189b6 0x11aa37ac4c1084e) (w 0x18ce21f87b10c66 0x257e1fe830909fd 0x2152406c3091019 0x74c3b24805900a)))))) (q (q (q (q (q (w 0xbec0e982be90ab 0xdec1dd838492c3 0xb1c00c82ca92c7 0x20524b3c4c312cb) (w 0x25a60bf818302d6 0xeb24b5c4550a99 0x84627384590422 0x151a4b6c0cd02fd)) (q (w 0x18a24b7c4e7089a 0xa5c11a4629899e 0x25c627582e6846b 0x35a4b9c61509e1) (w 0x14405149758256 0x1c86275872092ef 0x23f24bcc1e50599 0x6bc29848fd91f6))) (q (q (w 0x25ee21984c70a22 0x25f6172827d05cd 0xb94173827d06d1 0xb2c13082cc92ff) (w 0x232646482ca9303 0x60a4c1c21b0a69 0xfac27c4985898a 0xd4172498789c6)) (q (w 0x874171498985c2 0x9e41598252843b 0x91c12d82e705c6 0xac01984e50612) (w 0x263601982e69317 0x1d1a3c2c4e10f09 0x114089498f862a 0x25e626689789323)))) (q (q (q (w 0xc0c392c4c90e49 0xc9c1b84993855a 0x265e10c8244932b 0xe7248fc4c7123d) (w 0x2622465c4f11196 0x12224ccc4a90966 0x794164499b82c6 0xad4036499d810a)) (q (w 0x1b6048807b02d6 0x87246bc42711ad 0xac44bc421d8126 0x26861be8394933f) (w 0x1532422c4c71089 0x9024d1c27904f6 0x4b421c49a5809a 0x26a61598988934f))) (q (q (w 0xeca390c2b50e41 0x85427288f71316 0x14430848f787e2 0x262e14d84868c23) (w 0x10424d5c4570901 0x9e412049ad81ee 0x26be04982e3008e 0xdc23cdc0830f35)) (q (w 0x89417049b186ae 0x26041a382510636 0x26d64d184849367 0x1d424cec3111339) (w 0x252a3a8c085060e 0xacc172494b8982 0xe544ba8390936f 0x267a4bac4a5096e))))) (q (q (q (q (w 0x1554297499f80fa 0x26e62638511084e 0x26ee25f855309f9 0x26f6261831309f9) (w 0x22fe1c18327117d 0x13ea4dfc16f0939 0x6124e0c4bf0abe 0x28a4e1c08509a2)) (q (w 0xda24e2c0130032 0xfac4e049c7849e 0x33403d81849393 0x184405149cb899e) (w 0x3962c280e48c23 0x24124e6c12901ad 0x13ac17182e5043e 0x273e09f8462920b))) (q (q (w 0x274606681690301 0x44a398c1570e61 0x13fa4e9c0e902b2 0x27562718315097e) (w 0xb1600c82c503f1 0x1f3e19987cf0f95 0x8c24ebc4e70759 0x3ee42e820101f6)) (q (w 0xed2118c4eb1189 0x1b8a462c44d09ce 0x35a371c3310a0e 0x4e407149d98036) (w 0x1c22071c39d0742 0x277619889db8a0e 0x15ce158807f0ae5 0x277e1e483db0d5d)))) (q (q (q (w 0x14bc0968191023d 0x175c0ba41918a66 0x13a4159890c8baf 0xc4c03e82cc8567) (w 0x1e42486c4ad093e 0xdd23c8c5070342 0x85405349e1852e 0x219c2b883cb0d5e)) (q (w 0xa1423040a78772 0x9bc10642858292 0x16de15285b693c7 0xe124f2c35d06e1) (w 0x21c43549e7882e 0xc0c478408789a2 0xba618882e890d7 0x612478c5a50c05))) (q (q (w 0xc0c4bc49e98976 0x139c40449eb855a 0xdf430049ed889a 0x27be26289108c03) (w 0x14f24f8c26303e5 0x27d628389f386aa 0x24824fbc55b0fbd 0x74c1ea85c10c2a)) (q (w 0x157422685c693f3 0x133c0d289d093f7 0x262e229898a93fb 0x1dc24ffc2f709e5) (w 0x1d8c3ee4771832a 0xeae03783aa9403 0x113427d84a3121d 0x2252487c55907d6))))))) (q (q (q (q (q (q (w 0x2443904895832a 0x280e00d81f28e43 0x2382162c2610589 0x155c4bd48e1897e) (w 0x27b62aa89ec92f7 0x267a4ddc4e11375 0x13443a8499f8622 0x27de27089f68ea3)) (q (w 0x1c82487c4e7121d 0xef442d47218616 0xe9e27183a690b7 0x235a406c4e31019) (w 0x131431048d7898e 0x1bd62af86f4940b 0x27524e9c3ef13a5 0x133c4e849d587e2))) (q (q (w 0x167e19f859e93a3 0x4da44fc3bb113d 0x134446a4137877a 0x240e288890291ab) (w 0x1d52053c3dd014d 0xbc42db47558aae 0x221e24f88868b6f 0x217a454c8bb1151)) (q (w 0x13a43c1485f89ce 0x242624f89088f07 0x250a446c4cb1119 0x15740d849438032) (w 0x236626588d88363 0x2542496c3011259 0x155c49849518aba 0x27e617f89f89263)))) (q (q (q (w 0xec61d884ab0769 0x227a1dac16b1395 0xac446a489f89b6 0x154e2a9890291ab) (w 0x22c2481c4dd13e9 0x132c4a848b18676 0x91400c88f492a3 0xf2c1eb86a49397)) (q (w 0xdec05e838693eb 0x24fe420893e940f 0x16f24dfc9bf0579 0x1b6c2e587dd112a) (w 0x62c27a86150e2e 0x106c225489587aa 0x5da225c6030b1a 0x1f0415c46038182))) (q (q (w 0x270620289c08f83 0x17b407dc0fb070d 0x16fc2e287750b66 0xdec17882a50fba) (w 0x282e13182dc9413 0x12bc42488051385 0xc4c04284fd095a 0x20161308a0289fb)) (q (w 0x109c37a83910726 0x125424d872a8deb 0x6c1c681f48e57 0x21244e1c981071b) (w 0x15a2501c08509a2 0x22506c295082e 0x8041ce4a0f808a 0x1da2509c37b1423))))) (q (q (q (q (w 0x1da617382e504fa 0xdda50ac3d70ca5 0x28662778a178692 0x1e00380030111) (w 0x22626f820105b5 0x77c125832f0571 0x1fac15c41df8002 0x92e36e87170676)) (q (w 0x42c32c80e91365 0x259405181c310b2 0x12bc025800309a2 0x214065817f035a) (w 0x1fae04384bb05d2 0xb0c00e826700b5 0x26ce19c88dc84cf 0x19ba50dc6a10d46))) (q (q (w 0x8bc2da85fb10ba 0x26cc34445fb8402 0x26cc35a4a1d8d0e 0x286c50e85fb0d66) (w 0x15242058485050e 0xee406e80e90286 0x26ce14b8a188bf7 0x7b421d85fb0cb1)) (q (w 0x99c16781cd03e2 0x70c0e3810b022a 0x12bc02584d1037e 0x6b40d58195096a) (w 0xba404280cb02fe 0xc1c17680870976 0x50c08540878626 0x21e04387ea83db)))) (q (q (q (w 0xb3a133c347059d 0x24b435d45fb83ea 0xd5c35147eb8df6 0x1fac3444a1b86ba) (w 0x24b434347eb8df6 0x19e23f5c7eb0d72 0x1fae3f58a1d89aa 0x105c2b4c3390ad1)) (q (w 0x1af435486f9052a 0x19f250fc2ed0d6e 0xd5c34c869d141a 0x1a0a506c3390fa6) (w 0x21d643a86a707aa 0xbb450f8677141a 0x287e19c87d2941b 0x70c08580e70cb1))) (q (q (w 0x334510c009008a 0x2882511c087076a 0x287a510c18502d6 0x286c0d68677032a) (w 0xee42a48a258cea 0xe8c13f8220944f 0x264451381490072 0x12b4259800901ce)) (q (w 0x115c11080388747 0xc6c2fd41498292 0x2892513c367049e 0x52c02e8a270a9a) (w 0x39c268840b0292 0x274c506405d8772 0x24073899100ba 0xc4417682b70746)))))) (q (q (q (q (q (w 0x6b40ca8313060e 0x69404387310cb2 0x26c0e381bf1446 0xc742fd405d810a) (w 0xac42b980ad049e 0x21c04284d100ba 0x288c04d81a50622 0x99e0fa826680bb)) (q (w 0x1721d1c4d90cd9 0x2644004405d8142 0x13440c1816b0ae7 0x222fdc157010a) (w 0x2140c1816b01ce 0x116c2a84a0d89a2 0x28961a58a1b1447 0x19d4499c93306e1))) (q (q (w 0xe8c33a4a2985da 0x286c36b8a249457 0x159a512ca2b1452 0x93429b8a271446) (w 0xc9c16781f504c6 0xee420581c1144a 0xc440438a0d0bf6 0x12bc4b68313060e)) (q (w 0x13440c184bb096a 0x21402e817f018a 0x3140c18169023e 0x1344042805d02fe) (w 0x1fac19c86bc8817 0xee451483270e9e 0x6cc36b85fb1436 0x1cc408f81cb0b2a)))) (q (q (q (w 0x12d418882ed010e 0x5fc062818302d2 0x1344042805d1456 0x102e20583070626) (w 0x1a1a2fdc33f11c5 0x17841ba82970672 0x19d449984ef0c3a 0x2407389910772)) (q (w 0x21c2b1855d1436 0x28ac0b5831105da 0x5a408f83070626 0x31420581630306) (w 0x174268808502fe 0x93412882668d0f 0xe600480390442 0xc9c33a8a1b1265))) (q (q (w 0x274c1dc80390e9e 0x28436b81450226 0x1a1c0e585950136 0x28ac2058163023e) (w 0x12ec0b58169018a 0x25b40c1817f096a 0x21c04284d100ba 0xc4c183831105da)) (q (w 0x176073810a8073 0x26f438884ad1405 0x70c0e381130216 0x7d44c78674828b) (w 0x12bc25d8981059a 0x214268896d0306 0x99e4a089628443 0x41c08481450ce9))))) (q (q (q (q (w 0x51604380390442 0x2352205c0870ae5 0x334089840b00a2 0x23e2205c0390386) (w 0x23242e38251044e 0x2354048814301d2 0x15ce004811f0562 0x41405181c70066)) (q (w 0x3340a281c30816 0x6b40d5808509a2 0x21c01c8221034a 0x1cc402e811e828b) (w 0x6140b58009008a 0x8840d581a5028a 0xe4043808509a2 0x1344510817e80bb))) (q (q (w 0x15ca0a2c087010a 0x13440d681a5038e 0x40c06280cd010e 0x4140518033020e) (w 0x40e01c8085028a 0x60c4b4884f0129 0x41405180330206 0x51401c808509a2)) (q (w 0xa6420b89168207 0x1a6434e86a10d36 0x286c33c893305ee 0x13b451581cb0dae) (w 0x105c4408852820b 0x24ca083c69d0532 0x15ce17b822186ae 0x41e2768a2b020e)))) (q (q (q (w 0x13b451585730d41 0x41c2b986988d0f 0x7040a5843d0d0e 0x1ac3bf83b9020a) (w 0x31405b8731023e 0x1e2c37f832702d2 0x40c4c080cd03ea 0x28c0498a2b005e)) (q (w 0x12ec1668009008a 0x21c0c1816b0072 0x13b42688085028a 0x1b1c499406b80ba) (w 0x286c0e489910772 0x28ac03588a70a62 0x1e2c05184370126 0x240fa8327008a))) (q (q (w 0x5ac4c082cd0dfe 0x13440c184b50976 0x13b401c8087010a 0x51406280cd00ba) (w 0x10f40a5406b8206 0x1a64350811f020e 0x13b45158220820b 0x286a082c10505ee)) (q (w 0x12cc256834b0a96 0x15ce17b883c820f 0x41c2b983390d41 0x41419386ff0546) (w 0x1f4a343c4ed1456 0x1a8433e83390602 0x280c15181070ae6 0xbc51586870f16))))))))) (q (q (q (q (q (q (q (q (w 0x31405b84ed0126 0x6b40e181a5032a 0x6fc1dc80cd00ba 0x424051808b038e) (w 0x514081806b0816 0x412017c039010a 0x23243c5825100be 0xc9c15888d50122)) (q (w 0x6fc017887b0012 0x102c1dc81090146 0x1ac0d681a50386 0x2dc06680c50206) (w 0x21c01c805d028a 0x1a0a017c08509a2 0x110a01cc299052e 0x16ea02ec493091a))) (q (q (w 0x1e3c279405f8db6 0xcc01b82e280d7 0xa401682e28067 0x96420d87428053) (w 0x14f2043c387070a 0x832081c50d06be 0xf6c27b41058b5a 0xdd412a8370820f)) (q (w 0x51618d83668213 0x13fc12ac4e30ce1 0x19bc1de867086bf 0x110e18d83688817) (w 0x4522d6c3e70c01 0x19e2300c40900a2 0x1a1e27d867d89c2 0x1efa34ec37b10a9)))) (q (q (q (w 0x98450546bd85ee 0xb7428983428f1f 0x2f40bb47eb8a62 0x1d163a2893482ef) (w 0x1444404849f0a5d 0x135426b86b4907b 0x21563f683b090a7 0x24c01980290e19)) (q (w 0xd4c1a685b890f7 0x4be097805a91ab 0xb2247cc1cf0f5d 0x79c04189418622) (w 0x15ec38b8598937b 0x88a2ccc61f0c2a 0xf8c1d74a03805a 0x283625d88489417))) (q (q (w 0x8362dc85a50419 0x257e27284c112bd 0x412510c4e70a91 0x27641c840018002) (w 0x139c49a41058726 0x24403e80a2926b 0x6403480089447 0x20fe41f82ce80d3)) (q (w 0x59e0b281670b35 0x30e06185830b19 0x160e24f84af0301 0xdc22cdc0371319) (w 0x5ea4c6c33105de 0xd541b64a25816e 0x28a614a82f5144f 0x28b61c18803045d))))) (q (q (q (q (w 0x28be29087e10fb9 0x1e9e26d87a70f61 0x18e424b85f71421 0x10fc26d87b10f4e) (w 0x2f40b94a118402 0xdec05e89e69463 0x5e00b80d693cf 0x28ce1ac84450a79)) (q (w 0x386070820910b5 0x176137805d05a9 0x66628581990a45 0x92a285c5070f61) (w 0x12441cf424b854a 0x28d621f87b110b7 0x25da51bc0830145 0x74c38a49778616))) (q (q (w 0x28e603c856c8e2b 0xd8416a8273120d 0x28ee37e867886c3 0x215a013c02701fd) (w 0x7f43d740f981f2 0x37c3a140ff83aa 0x3942c641fd840e 0x61c20a88c681cb)) (q (w 0x1054235418785ba 0x215e1f688c48f5f 0x2316137827308d5 0x24ea29fc50f0a7d) (w 0x275a463c4d905e6 0x28f61f1844d06fa 0x21a251fc7170f95 0x109c39e8195144a)))) (q (q (q (w 0x73c10180fe90d3 0xb6c010802681ff 0x544e64021811e 0x155c33c4015872e) (w 0x80e1ab88c6804f 0xb6e05c819d02f5 0x282a463c44d1441 0x2736273837d089a)) (q (w 0xe42505c74f0ca9 0x3fc0004a2187c6 0x10cc06b40018016 0x3fe1be8a2081af) (w 0x149a219c17f0ca9 0x10ca3fdc8810ff6 0x5fa510c527032a 0x115432c4a25835a))) (q (q (w 0x185436e87fa9483 0x72a3fdc41709de 0x1c040444a419482 0x1d540b487308e03) (w 0x132c0d6817f0306 0x155c0d887488eab 0xe9408541b1835a 0x574062878908c2)) (q (w 0x221c21b85470232 0x2741a182510362 0x1c143aa88a704ca 0x155c28884cb035a) (w 0x25ec3988752874b 0x155c0d683a513fa 0x11861bd8384874b 0x38a397c49f0e5d)))))) (q (q (q (q (q (w 0x12540b940238046 0x1d4e1f489a081c7 0xe22071c0e30a49 0x3343a94389882e) (w 0x57c08f4753899e 0x1364499415f82b2 0x202414083669343 0x142418c48099116)) (q (w 0x90420382a08633 0x11042374509848a 0x132c0d688369487 0x10043988114906f) (w 0x42a522c0cd13fa 0x1cc4073c0e7008a 0x7560ea88f8948f 0x23e607583e90221))) (q (q (w 0x1f8a524c5850b71 0xde61d0849106f2 0x201a1d0c3f31289 0x11441d747e38192) (w 0x101c0ac81149497 0x58c520854c82b3 0x115c2424a418aba 0xa9438087dc949b)) (q (w 0x109c1fd83928e03 0x201e403811e949f 0x201a528c2030ce9 0x4f40d489d11096) (w 0x10040d4c111022a 0xb62403c0cd00a2 0xd541b8408b8116 0x156434349d18662)))) (q (q (q (w 0x1fe44124559880a 0xe0433987d10ff3 0x27442ac867894a7 0x176c2f6862f14a6) (w 0x1f742e085c50ed6 0x19dc33487e90662 0xe0452884c5054a 0x27460258a0e8ab3)) (q (w 0x98c27d85650871 0xe541c984af025a 0x13144b6884d030a 0xde2096c0cd07fe) (w 0x19c406e84df0402 0x1143ba88f90222 0x2043d980090b7e 0xed419e812d00de))) (q (q (w 0x19a433783ff019a 0xe4a096c4c5054a 0x4b4528437993e2 0x922096c6770ab2) (w 0xdc07a455983f2 0x61409e89cb11f3 0x14420486010222 0x263c27184af062a)) (q (w 0x9dc2ac4601898a 0x44a2acc8f5049a 0x156411380370392 0x11f430080cb11ea) (w 0xc5425584e30a06 0x4b4204898f00a2 0x294426282d3056e 0x11f604f8936825b))))) (q (q (q (q (w 0x289423e81ad0b05 0xe1c40188009397 0x2062401c37b0402 0xa54401867107e6) (w 0x131433487e90ce6 0x1d8c41c48039382 0x10dc47041898312 0x1c643ee47638aa6)) (q (w 0x1f7438c8a2891c3 0x272c05b88028e33 0x1cba4e0ca51025a 0x270609689c1035a) (w 0x138c152869d0ce1 0x270403788030cd2 0x294409689cb016e 0x3340d4469d8cde))) (q (q (w 0xed4401c9d10353 0x4b4528869d07fe 0x2706152881a8d3b 0x182c2ed82870e65) (w 0x7342e287170492 0xdec19987650576 0xa944e086b50d82 0x206c35646c18a36)) (q (w 0x534037817d0d82 0xdc01a81130c22 0x23d42ac81fb044e 0x140c30080b70196) (w 0x12a425784e10352 0x263c028831513aa 0xadc096869d0812 0x294426282a505a6)))) (q (q (q (w 0x804516412d85de 0x10142af850282fb 0xe4c00c89f08ab3 0x7e41214019872a) (w 0x4fc4e7890b049a 0x3ac3bf82190762 0x204415c413f8092 0x1dac248882e8487)) (q (w 0x180620b82b90486 0xae2308c4bf0ed9 0x4b432a469d917e 0x1b0604f8754825b) (w 0xed61da83fb1005 0xd0a399c8591389 0x1dfe132876d8636 0x664b6884b0031))) (q (q (w 0x1c42121c1d30485 0x11542e34803862a 0x173438b89be9023 0xbc415280890b6e) (w 0xe1a2dbc37b03a6 0x1b6c24e82bd02de 0x9dc113416f8e2e 0xe5224ec2450492)) (q (w 0x200240dc49f0956 0xa944a348018b5e 0x44409e80f4905f 0xffc306413d822a) (w 0x18060e986008c1b 0x1c7614a871d0d89 0x141c48184670fed 0x286a3fbc331054a))))))) (q (q (q (q (q (q (w 0xdb2425c55b05a6 0x1c5c37785db0fee 0xcc415282bb0b7e 0x19e445fc0770fef) (w 0x29442ad812d1096 0x19dc52885650ce6 0x1b14248870e9097 0xd54387ca110402)) (q (w 0xd543fb490b887e 0x212e177884a8fef 0x16dc380851d0705 0x173436d837b03a6) (w 0x25521c1c2a50112 0x240c290836d087a 0x140a28ec50706aa 0x137c338470187e6))) (q (q (w 0x8c0e88a48928f 0x13ea0e8c353069a 0x26fe1ff89558982 0x19e2300c3310c01) (w 0x14744e0c671121e 0x176c3b5862f02c6 0x1f742df86ef0e2e 0x212c33982a50662)) (q (w 0x1806152860114a2 0x20ba2c2c58511a9 0xdec100838303a2 0x1dd409680f709be) (w 0x1f742e285ed0b7e 0x7463008331054a 0x7441c1c8030cd1 0x14720e8ca511096)))) (q (q (q (w 0x174c36e85d90c7a 0x19c228ec5cd0a72 0xe0c1aa82a50d8a 0x19bc26083a10a3a) (w 0x1a1a28ec1630662 0x74433785d38982 0x14744258a51080a 0x14760e88a511096)) (q (w 0x22fa300c3ff0a05 0x1474096867306aa 0x7460e8866e8a3b 0x212c0e883ff0ba5) (w 0xbbc33b851d14a2 0x146c1aa870283a3 0x1d9424c81788a3b 0x8ba2e9c2bd0eba))) (q (q (w 0x1584528475d850e 0x10fc38741d183a2 0x1b6c34e470f89ba 0x16dc2e685050e2e) (w 0x74c26f82a50112 0x141434e408986f6 0x74c38b86db02de 0x8042bc416f86f6)) (q (w 0x12fc1d086710b6f 0x8c14785848d3b 0x17342fa822f0d8a 0x2240e9816f0b5e) (w 0x4b407b82a506f6 0x19bc10084df03a2 0x1a7434383ff0ce2 0x4b40e884bf0742))))) (q (q (q (q (w 0xaea011c1d10706 0x16f2044c0bd0ebe 0x13e20b7c2dd082a 0x8be27183f1062a) (w 0x19a2147c9450ce1 0x8be25f8671045e 0x19ba1ffc8e106d9 0x2c227cc67107ca)) (q (w 0x17142d980b1852e 0xdd22c2c1d3057a 0x192c1f5864d052a 0xaf438b85db0b0a) (w 0x12fc14782a503a6 0xa3a15ec22f06aa 0x1a92147c4bf09f2 0xa3a27cc3eb07ee))) (q (q (w 0xa3e0118077057a 0x140c15ec3150cd1 0x17d61fe86688b0b 0x1a1e33783f70ce5) (w 0x40c29e850f03f9 0x19cc20d843f146a 0x281c201838503b2 0x13743208669017a)) (q (w 0x1bbc2f6837b06aa 0x15e42df85c50eea 0x161401182a50f96 0x19a41fe866e83b3) (w 0x16dc2c281d903fb 0x25ec36b41d9851e 0x1eaa20dc54b051f 0x28042de447988f2)))) (q (q (q (w 0x1c9c37e8415064e 0x116c2a4450f83a6 0x8ca2c2c6190dae 0x11cc3c245b78086) (w 0xd0c128831b0a8e 0x12fc39385530dfa 0x17d420744738a22 0x11cc0d786d71262)) (q (w 0xc54344822f0732 0x12fc15b893709f6 0x143c337422f8cfa 0x11cc1f28641054a) (w 0x174a287c4bf056e 0x1a922a9c1d3017a 0x17160d785110b0a 0xa54445834b06dd))) (q (q (w 0x176c1f286af0dae 0x1f2c19987170b8a 0x6bc25f84fb09f2 0x154c2c2864a8b8b) (w 0x143c0ca81af0b8a 0x144425f84fb054a 0x12fc23984fa8a1f 0xb5451f85cc8aa7)) (q (w 0x6bc36b888b0696 0xe6426f82010aa6 0xa9415b86790a1e 0x19f40118077045e) (w 0xa0444541d983b2 0x24da117c5110a92 0x6b432a450f857a 0x171648486548b0b)))))) (q (q (q (q (q (w 0x174e18a83fd0a05 0x161428785c50cd2 0x1c62287c1d90046 0x198419985c5854a) (w 0x23b44c245f58cba 0x12fc2fa883702fe 0x6260e981888beb 0x13e61f584f90cbe)) (q (w 0x1b6c2d985f901f5 0x1efc1bd85cd0ba2 0xa9431f865d0fce 0x19ba07dc2010452) (w 0x17d427c80fb0312 0x13e625f84fb054a 0x5fc4c2838b0e7d 0x242c33045b3897e))) (q (q (w 0xf942d985d18cbe 0xa9426e84f91296 0x1ab227cc4bf09f6 0x13e433381890b66) (w 0x62625f84fb054a 0x171432f83eb0cc1 0x174207dc65d01f6 0x137407d894b07ca)) (q (w 0x6240d686670666 0x3ee25f82a509f6 0x3ec0c4c72f0ca9 0x282432f40fb8b0a) (w 0x242432e87e70c7e 0x242c33944f98452 0x13e442286790ce2 0x12fc1528533064e)))) (q (q (q (w 0x11f427184d30952 0x8c28780fb0b0a 0x27c512402383b2 0x1c9c1f287630256) (w 0x198c0d6895108e6 0x138449b84bf09da 0x27c21940fb8c22 0xf9448787630256)) (q (w 0x24dc25f87270aa6 0x11ce15b861109c2 0x116c330871d0cbd 0xd5c19985491262) (w 0x6bc0d686190dae 0x144427080fb08e6 0x12fc15282b70046 0x94a011c56103b2))) (q (q (w 0xb6c30740fb8636 0x5ec3b885ba83b3 0x11f621786d688e7 0x8c1dc84bf1031) (w 0x13ee18a864289f3 0xf041dc85030706 0x15840118255077e 0x12fc37a450f89f2)) (q (w 0xc54341867f0aa7 0x140c25583c7079a 0x19321e6c3b90ac2 0x192418a83c50aa6) (w 0x19ca27dc3b909f6 0x19bc2a98383078a 0x140c1e684fb062a 0x8c1dc82b704aa))))) (q (q (q (q (w 0x143c2b084f90956 0x27b423e87268047 0xe0e227848684ab 0x27640f981af0f1d) (w 0xf8c1c883930036 0xf361be84c7084e 0x19d2227c02314a1 0x40c10640238046)) (q (w 0xdb4148805d08d2 0xe4406b839480bb 0x1bbc2ed805c81af 0x16fc38b80250a72) (w 0x1dc3e585790fe2 0x1761aa84dd054a 0x17206bc4c701ad 0x11f4240405d8666))) (q (q (w 0x40e491844d13da 0x4fe03d813f0011 0x354106c78f03e5 0x13ee14b836e89f3) (w 0x78c129829b0911 0x143e1c8851311ca 0x154e32183cd0ba9 0x19022bcc4510c31)) (q (w 0xf5c32045b38316 0x15c449745bb8cde 0x171643386428ae3 0x174633983dd0c81) (w 0x17d615283550f9d 0x143a2fcc7310225 0x131c42288d70962 0x2854356450f884e)))) (q (q (q (w 0xee42a9850f0206 0x194c1ee86ba8aa7 0x222c11780fa8c1f 0x1bf43938265051e) (w 0x15c4263860f09ce 0x109c35640fb8aa6 0x194c22883d70902 0xee447281030c32)) (q (w 0x116c49a4553834e 0x183c14786190c23 0x3ee07d85530ae2 0x1f3a2a9c1030cf1) (w 0x2022331c2a506ae 0x1bf433ec88b0636 0x1a7626384e7051e 0x69c30c88e50e99))) (q (q (w 0xf743578427108a 0x1b1628883b913ea 0x1bd632e83d70c7d 0xca441c82730001) (w 0x19438b86ef0a82 0x24042ed85d9004a 0xd5416c83710fae 0x6cc000c4d9054a)) (q (w 0x239419383298396 0x1bd426587f5111a 0xe4427c86568a83 0xdf4213850f0726) (w 0xee415b8541098e 0x15063318023089e 0x1c6633083dd0c7d 0x8c22785410ba1)))))))) (q (q (q (q (q (q (q (w 0x239422884808a83 0x1bd438c8619084e 0xee42a081a7035a 0x15063318023089e) (w 0x72c0d983330001 0x198c01186550003 0x4322e8c54102c6 0x3343f187310fda)) (q (w 0x21c437ac37d13fa 0x8c2e883b90caa 0x174622785410cc6 0x1fb432b80510bf1) (w 0x1c660d781a7035a 0x113c1dc85410ba2 0x143c35745418cc6 0x17461dc89f507ba))) (q (q (w 0x21c419981630651 0x6b42e8864b100e 0x113c2a086810cbe 0x1ab2194c6630046) (w 0x1a24329850f07ae 0x1c122a0c3b90206 0x183c14784e70cfa 0x150607d85410ae2)) (q (w 0x174635a86c50c95 0x174407d81ad0a81 0x199c34e886c81f7 0xe943bf87268a83) (w 0x132c37a886f0e0a 0xb4c15b85530a82 0x21e435243a58772 0x1a0432f88070362)))) (q (q (q (w 0x1c641d245418d6a 0x198c19480fb0a82 0x113c1dc82d3056e 0x6b427c40fb8046) (w 0x109c1e683930722 0x193432484c706fa 0xe42194c3b9127e 0x293c21380cf041a)) (q (w 0x1972106c4c706fa 0xadc0b1820d0002 0x198437a88748003 0x61dc85f50002) (w 0xee4081820d10e5 0x21d434e86ba841b 0xb4c15b8001041a 0x97413d829e8003))) (q (q (w 0x109c39e84890902 0x44ef86a502c6 0xf6c1ea83290772 0x615b822907c2) (w 0x215413b89910445 0x58c30c8451090e 0x8360d381af0fda 0x433882d30ce6)) (q (w 0xf841ed83d50652 0xee415b80fb0452 0x22e2000c023089e 0x1aba07dc64107ba) (w 0x113a194c64b07ba 0x3ee000802301f6 0x195428d805d1175 0x60a1d2c5570cf2))))) (q (q (q (q (w 0x21d41dc8621027e 0xf363f685f8827f 0x1443c4813f02d2 0xe9426586f510ea) (w 0x155c2b18023056e 0x113c1dc80fb0002 0x1a2402e8656827f 0x1fb408980510d06)) (q (w 0x6bc0e281a7035a 0xee407d8671027e 0x42ab8563089e 0x3ee2ed836c80bb) (w 0x402e83db1171 0xf32000c44f0046 0x1bbc51a405d80a2 0x143c324413f8eea))) (q (q (w 0x12220e2c6430c9a 0x109c39e87eb04ba 0xadc0b1866f098e 0x80c1dc81c50ce6) (w 0xf2c1e183bd1176 0x428d80230406 0x17e40a18480838b 0x2cc02b8054874b)) (q (w 0x160429c86c900af 0xccc3e585c90b7e 0x18640998077054a 0x2ce00081c5032a) (w 0x14430c87310749 0x195c31f86610cca 0x6b40d3851b0166 0xf0c1e583b9038a)))) (q (q (q (w 0x40118203077a 0x8c10183c31176 0x80a059c0010a36 0x405980230792) (w 0x6bc36b86108003 0xfe428740238c32 0x1a9c1e186a48167 0xe962bc8480838b)) (q (w 0x621e6c8d711c9 0x78c3e24019819a 0xe0e14d8382889f 0x118227cc42f023d) (w 0x49c1c944618782 0x12a42558845020a 0xfdc2af8427098e 0x15061f189488a1f))) (q (q (w 0x154e29784b10209 0x10f421f895b0ce1 0x172626f88628af3 0x4ba01fc03f0465) (w 0x13ac2d6412f84d2 0x9a61e08a068467 0x288a2d6c30b10f5 0x135448345d1860e)) (q (w 0x48609084248beb 0x13f2212c4df1425 0xeec4f344fd8986 0x184626d8a328c1f) (w 0x172081c55d0205 0xcf4395405d87ea 0x4fe26d813e8c43 0x15ca00cc4cf0031)))))) (q (q (q (q (q (w 0x11440a4457389b2 0x18fe26d8a348293 0x1c3a32ec3c51421 0xe8c499465f878a) (w 0x77e44181de8747 0x1092331c4d913fd 0x50c0a443bf877e 0x10961e787fa8293)) (q (w 0x2722332c1d31129 0xc54281467d89c6 0x145427c469d8806 0x19e227cc53305ba) (w 0xbbc00046af9376 0x278c47884488003 0x1b1644c87268893 0x261a37ac0770cad))) (q (q (w 0x1754321470f8abe 0x19241de864a8e33 0xf2c326471d93ea 0xf54324472f8786) (w 0x1ad2324c5d50e32 0x171235ac6530796 0x19ca2e2c8670f9a 0x49c082471987ba)) (q (w 0x22093c37d0a82 0xe6c16a473f8432 0xf541de868085ab 0x19fc1e486a48e9b) (w 0x21e40e2474d8e9a 0x1a0c1e18680838b 0x1d6c36d84728d07 0x1d6c02f4473817a)))) (q (q (q (w 0x1d7e289862280bf 0x1af23b1c0230df9 0x9be13788c10926 0x77624c81dd070d) (w 0x204a1c3c5610741 0x163a1d0c37d019e 0x1d5a0cec197033a 0x306060860303ae)) (q (w 0x94a0ebc3f10cb5 0xa5449541eb83d6 0x93c1b34107820e 0x23c155458f849a) (w 0x224445b408f8ada 0x1d0a301c10906ea 0x6542e54337866e 0x189e3138a308cb7))) (q (q (w 0x1bc43f46bd817a 0x132423985cb0eaf 0x172c1d5817a8ecb 0xc4c27189368757) (w 0x1dc6000866a8b97 0x19d23bfc4c70a81 0x70c526478585ee 0x140a3c4c6190a5a)) (q (w 0xabc16344fd89fa 0x9523c7c4c9067e 0x11f40e542558046 0x254c1b7447d914e) (w 0x22d23d5c3270a5a 0xb1c3378415039a 0x17843d589b905a2 0x13d430a861d0db6))))) (q (q (q (q (w 0x1dec20547bf8992 0x26d41b347c58772 0x1f362a6833f0a5a 0x108406d809d02b1) (w 0xb4416389650596 0x115425687cd1372 0x6fc0d786190e8a 0x1f9e264816308fa)) (q (w 0x11543a284ad0f7d 0x69c30c86d711ca 0x2f409b47bf835e 0x2114453866f082a) (w 0x16cc32083cb0f7e 0x132416983570fce 0x19c426c851102da 0x1efe028878a826f))) (q (q (w 0x49e21383e3024d 0x1ca41bd829702f9 0x1d340e686710cde 0x20f44dc82cf082a) (w 0x24c422a84ad0f9a 0xc44264800105a6 0x69c39886d70c32 0x5f633981af013e)) (q (w 0x5f4339816308f9 0x268c14f417d8992 0x26e420887e7890e 0x1b5c47284550f9a) (w 0xb4c0d781a70c32 0x1ca23e6c42d0622 0x15341a5836f052e 0x10bc36b847d08ea)))) (q (q (q (w 0x1f3437e88a7064e 0x18742f084c90002 0x16cc188893f09ea 0x5f60be867309b2) (w 0x13240be82550ce5 0xdbe3ab85bc82fb 0x11d61518497107d 0x211432a81b11211)) (q (w 0x1b5c404447d8a22 0x229c19f842f08fa 0x132416985850dfa 0x1cf41618390885f) (w 0x1324213837d07c6 0x46408d81bc8587 0x11f618989368237 0x1bf60d786d70e89))) (q (q (w 0x14bc4b38421058d 0x11ec29844218992 0x1eac14385b088f7 0x186410084570f12) (w 0x19c4320866911ca 0x12a423d81a704a6 0x8061698a1b0772 0x11842f785e109f5)) (q (w 0x2f40df8531082a 0x19bc33886410cd2 0x1c3c1698a1b0402 0xc9c2cf85030992) (w 0x12a425684210682 0x143c189872d08fa 0x654298420188fa 0x115e18985588843))))))) (q (q (q (q (q (q (w 0x13f223dc30f0e21 0x7342de44fb8626 0xb3c037886889fb 0x5c167450f8992) (w 0x23945264017872e 0x60a2acc1a70c32 0x21fc0c345b1810a 0x1d3c25981ad0992)) (q (w 0x13e630c84f8830f 0x1f8c0af89ab023d 0xfec21384b10a2a 0x16f6188872482bf) (w 0x140a341c9df0d05 0x5f409b470f8626 0x190c3a7c2f50e8b 0x132412a846509da))) (q (q (w 0x13b43a786808c87 0x1d5e264825508ca 0x172409c82750895 0x15b417c83bf10ba) (w 0x19c0b2800b0b4e 0x654518817b0936 0xe1412c8415114e 0xdec05e80e104d2)) (q (w 0x187c2bd853b0002 0x1dd429c86150db6 0x2e26c84f10c26 0x1d5c005874f0cfd) (w 0x119427685b30c86 0x10bc2648255127e 0xb4c50d89e08017 0x1364279861d0bc2)))) (q (q (q (w 0xbdc00585b30cd2 0x2144ca818680cf 0x19542f0835501c3 0x13bc30e86150db6) (w 0x19c33c864107ae 0x2e26c82f70016 0x185436d80e10ca9 0xf5c277861d0bc2)) (q (w 0x2e005866e80cf 0xdc42d3832702dd 0x189a070c0010212 0x14cc1688195082a) (w 0x4e628880bd0992 0x13b426482550e89 0x169c32d416f88ca 0x15cc010806501c2))) (q (q (w 0xc9c239806f08ea 0x1324000810906e2 0x185436d861f0b12 0x18742f086130a72) (w 0x2f426c83d709de 0x3860b786788043 0x3840b7c42f0cf1 0x5be0b6816e81c3)) (q (w 0x8611483550041 0x820c3c5fb09f1 0x136403340218b66 0x384320802106aa) (w 0x9ba005c66f0016 0xbdc005402189b2 0x1194276817c8017 0x49c033c13705ee))))) (q (q (q (q (w 0xbdc21384c90e4e 0x10bc33340e18cf2 0xdd2070c16f01c2 0x143c0f58559050e) (w 0x18742f0861f0af6 0x1cf428984b3084e 0xd5417b84f7123e 0x18d43ae413781c2)) (q (w 0xfe40e684850cae 0x49c2a9801711ca 0x109c26481ad035e 0x145425984b10e7a) (w 0x14f421e8137123e 0xd5426c891f0a0a 0x16d430986ef01c2 0x5e17b84f70c3a))) (q (q (w 0x1212093c5590bf5 0x141429e843d079a 0x49e2138127108a 0x49a09bc4d906aa) (w 0x5c193836d050e 0x184c30e86ef0bc2 0xd5417b84d909ee 0x6b4082401781c2)) (q (w 0x247c39e84b1035e 0xa1c09b4105884e 0x187437785e106da 0xbdc26c84f30c26) (w 0xee4082832706aa 0x2c26480e1002e 0x3860d68864802f 0x13b407041278c82)))) (q (q (q (w 0x6cc3e341378c82 0x19020b7c1cb06e2 0x12d42d8817d90ca 0x13b42648137108a) (w 0x19ba005c00b002e 0x65435e86ad0272 0x185436d861f0af6 0x10542b882f709ee)) (q (w 0x19ba00bc6410caa 0x187c2bd81950d7a 0xbdc27b86150db6 0x178c33041378ae2) (w 0x178432081370273 0xbdc27b84150c3a 0x5e00b83550ae2 0x1ab432987650ccd))) (q (q (w 0xeb4076822284ab 0x9be2de8413075e 0x94c3d886190c96 0x1a9a13ac2d30c9a) (w 0x65409b876508ce 0x17841aa83750c2a 0x15c417b84f70c3a 0x6543b2866e826f)) (q (w 0xb5c1378618875f 0x10f413a83af04a6 0x144c12a83550a7a 0x12a425884b30a0a) (w 0xb4c00b82d10a5e 0x65426c84ed0992 0x13dc30986ef0c2a 0x2c0d6857105ee)))))) (q (q (q (q (q (w 0x17842f1864c802f 0x4e2137c3550c3a 0x9bc30e85e1026e 0x1bbc1aa84d90a7a) (w 0x185425982550c26 0x188c2828511032a 0x15c427b84c9049a 0x2c00b81ad05ee)) (q (w 0x15341a58370802f 0xdc209bc1bb08ba 0x17ec30c8137101e 0x153209bc32705a6) (w 0x6bc30c86d708ba 0x59409980868377 0x2f451886190932 0x6ec35686670d76))) (q (q (w 0xd4c1a6819504a6 0x187c2bd834b06aa 0xbdc27b86150db6 0x13dc30e85e106e2) (w 0xd0409b81ad05ee 0x178400b8327067e 0x15c417b84f70c3a 0x13b443240178016)) (q (w 0x13b40938016810f 0x16cc1b78472802f 0x28ea093c6db0992 0x136411041378992) (w 0x4dc19381bb85ee 0x178c35341378ae2 0x49c09c422186aa 0x12cc16e84150442)))) (q (q (q (w 0x13bc30e85e10c2a 0xd5426c857105ee 0x12d42d884c90a66 0x4dc32084c90a66) (w 0x2682093c00b002e 0x49c193835505ee 0x2c00b81370ae2 0x49e0058672802f)) (q (w 0x178a09bc311058d 0x13dc09cc61d0bc2 0x3841ab83dd05ee 0x386320812709da) (w 0x1ffa110c29906ed 0xa3c0e5814d0532 0xc9c393841505ee 0xf7426485110a66))) (q (q (w 0x5c0708641024e 0x124c32f41278cf2 0xc4450642558cba 0x79409b426f8b62) (w 0x14cc2598039026f 0x17841b88375064e 0x136427984c90c3a 0x49c070835505ee)) (q (w 0x11c200bc00b002e 0x14c420a829902aa 0x16c441b84b5064e 0xd542648087010a) (w 0x5c320867307ba 0x2e07081270016 0x23a00bc0dd027d 0x2a043c2ab011a))))) (q (q (q (q (w 0xa64339408d8ac6 0x18742f08375011f 0x2342b880e189ee 0x21432a412785ee) (w 0x9e1aa802684eb 0xdd2093c00b024e 0x1bbc29c82f70042 0x8630e85e10c26)) (q (w 0x7944ce89bd01ad 0x35e1be83910a52 0x382155c43d0905 0x23401380e185ee) (w 0x79406b42d78016 0xee426485c50652 0x190416b83cb0ac6 0x250206bc1270016))) (q (q (w 0x24b4339412783ca 0x35a16bc08d09b2 0x265206bc4ed02fa 0x1ca430e86ff0bc2) (w 0x6b42d884ef0976 0x132400082d701ae 0x2c01382f709b2 0x2e320808d0e32)) (q (w 0xc9c243845109f1 0x158c1ba8371050e 0x158c17b8066804f 0x41c33940678cf2) (w 0xcb4145408d85ee 0x30206bc37506e2 0xfbc01340c180e6 0x58c17b84c900ce)))) (q (q (q (w 0x30404340278016 0x19e29c86030cde 0x5ec0b9807303b9 0x1d0c2d0819d017e) (w 0x19bc44885b90b56 0x19c27c81330a7e 0x841b88109064e 0x1b6c30f857b0002)) (q (w 0x158c30e85e10c2a 0xbdc27b86130dde 0x1784264802709b2 0x195417b84f70c3a) (w 0x86070800b005e 0xdd414385631335 0xbdc27b861d0bc2 0x84005842707f6))) (q (q (w 0x19e0178654804f 0x922013c0270119 0x79418880510802 0xa1c043c66900e7) (w 0x18742f0800b06ea 0x9c01082f709ee 0x18742f089e08043 0xbdc26c802789de)) (q (w 0x2fe0178656811b 0x1444de80db02b1 0x158c27c81190cd2 0x2c04780c18992) (w 0xc9c1ba816d011a 0x13bc30e85e106e2 0xa1c04382f709b2 0x13bc30e85e106ea)))))))))) (q (q (w 0x30406b8672810f 0x17841b88327005e 0xbdc26c84ef0c3a 0x3dc0c6859d011a) (w 0x1952010c0210016 0x84017c4010352 0x23400580bf00a2 0x2c17b84d9010e)) (w 0x21811a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(3,116560313360519),(5,1139527814988374103),(7,103366240837765),(10,604186074244249544311061151885),(11,124827752659750363341840478),(12,70126147101307335890870441),(16,9335011834545096605783),(17,140204712976573),(19,4464643547774654808137),(20,999917878961578119),(23,9335083936123962064948),(25,999917878961823879),(28,16107765841),(31,99136086568917154765545479),(42,85837127744870790365298708),(43,10478165007917723795476),(46,1040442027324833961),(47,1032474637598514405937420509204),(51,14295572532),(52,108312298430598),(53,309521886523486856091791753272),(54,118209647952019),(57,1031441426616492201),(68,16783369646371238462501565343279161364),(69,45641303545442595213336658),(74,963869838073323654),(82,8892371100950437871782),(83,74357793311820262300000297),(88,12101532535098123517993),(89,9445872508951535886524),(97,17531343052985563626119172),(108,73752887527039391577047172),(113,940927521757099717952000139300),(114,3763397025106856566790),(115,792729753027379335),(124,7261394825205866787613916289900581),(125,1873549128207368272),(126,732891939054749636707565772838),(127,9003096605238333579460),(128,113945095673674101466365960),(129,1148557009375527143),(130,633901773675301929082827800744),(139,213858904293420),(141,17047216301),(144,37480832969660160073408558),(147,1031445275242733716),(150,761165517469425716),(151,1941645),(154,108203214755541699464142895),(155,9003042553245503996105),(156,207265525907544),(158,8560325171035266678918),(159,124826276857169123925016614),(162,122610379309262),(164,596759340149382546285063635079),(175,77380587638373577205080233),(179,31131795439656287464644612),(183,5192762377187021017056296347336792),(187,93091014604860055328464916),(191,103366241058964),(195,77380587606848378739736750),(196,135802303709236),(200,77380587633871626241040558),(204,1711436585125765173),(207,14020088513050473570349),(216,1148557009375109289),(221,66527433556055),(226,1080990369707925609),(232,1157518019946799189),(234,27203967239142594794635270),(235,1121531562649362633),(236,762589200153362521102720598022),(237,1026930671908069381),(239,462804790228369313125336558615152981753860),(245,1031444175731146949),(246,8818336396986193051784),(251,1026937276696404133),(254,136904834842696),(256,348491351847973354374536786016954743447605),(257,66527433515093),(261,12027664488512367419431),(262,5192923329041046992430379384152233),(264,9408884439714182586569),(270,999917878962151559),(272,193521630543960),(279,9445881522749001294014),(280,1040449725718405270),(281,1071983720276877513),(282,3837337146880715948040),(289,2190757759251544686370865824809033),(293,126035128930331057741013069),(298,38387564200847579227545673),(301,8560262140434176327816),(307,309519165960709828213360525348),(308,13134545706772720951337),(311,9002970485204964573365),(314,14295408692),(322,131957436235919),(327,140204712960191),(341,8892393620597372223599),(345,1148538315999994054),(350,16711884872),(353,633901773564576426994223980732),(354,125359158239381),(356,990910679573102740),(360,9445881522748330311893),(362,6936876271849708409218719309029458),(364,35666780080896968118386710),(365,11363446580124294914068),(369,999917878962077846),(372,959382182841196677),(373,77077913371529712034717864),(396,126035128804232467466305562),(404,8855473075661977755750),(411,3431499764561286119468),(418,16913244372),(420,3088737),(423,217711825903692),(431,1121530463204868198),(432,7748727257969816292311925057536079),(444,4949482416688578056022604863799428),(449,77380144830941916221218992),(451,1139547611298848937),(452,107599010140684363212816420),(454,1049450876786745509),(464,8560329707623531487365),(465,7895751456283513552984),(466,633901773564598946642567602352),(467,1121527164670107874),(468,314474553079800153585719427120),(469,4650124638327832933150651936424333198844305444),(472,1071984270166769830),(474,1139543212245295273),(486,9445872508951535780017),(511,250092301087005032379742552137),(517,126459139006569),(524,111225344864159682825683021),(525,77380661434362020241383646),(527,572025878059081788),(528,9445872513900345131069),(530,3671482606295977325805707260035160),(534,9445881522748665798861),(537,103365100077108),(545,139652943814862),(548,2271904729128305565936462770585606),(551,76473561146694288360972489),(555,1139547611097374889),(560,13134568225872583925796),(568,34156139369259239916306480),(572,1148553161084838065),(573,1153058408100339881),(574,139104933036245),(590,574473699433001609407595872390),(636,9445872510601608790190),(637,1153058408100176040),(638,107601666449312979251273769),(640,9002984003701568995476),(641,140754200363224),(644,534852364178171346622323433608),(645,14093884498193834369118),(654,1157564200508973143),(666,9408812373322977894598),(668,3383639),(671,1720444884563509307),(672,9003096605238333579428),(673,1148553161084747948),(679,125355601207437),(692,563009332955447356),(693,31435465907250673673093128),(694,218254266122244),(695,1121526065091354820),(696,1080989266169765993),(698,126035128795207673676472340),(699,93394131665628081068408852),(700,1121522209820385391),(701,3547445),(702,4612082381927599218738),(703,3547409),(704,3547421),(705,135802303979684),(706,16980090932),(707,193522167431253),(708,3547433),(709,216060075294796),(710,217707194990636),(711,14967029965),(712,9445881516150925017278),(713,4686036004055584276560),(714,140750106255527),(715,37783101282014371540017193),(716,933434598162037657476048125972),(717,9076770979996205637767),(719,77380587593325485431103688),(721,959370086871089300),(722,3252551),(726,999917328266281095),(729,92367097372725),(730,3514697),(731,12101573067494769868841),(732,217709342736460),(733,125355600846953),(734,1139527817807634633),(736,8458212976799737115084156371116100),(737,3449173),(738,1080973873006977129),(739,633901471333153050184327233708),(740,103366958029716727928602697),(741,139104932913365),(743,38388006918197900137250869),(744,118211795378312),(745,140754200338633),(746,1026930674324283433),(747,6247130727656345772875136406437892),(752,3514721),(755,9076843046387410083975),(756,1032479775865302696978427846724),(757,3449189),(758,3481957),(761,3121511),(762,14093884498194371297374),(763,3449191),(764,1044937379474096264),(765,139103053717710),(768,1153058409174204585),(770,33854018585804027250196524),(773,3481969),(774,1121531562515169449),(775,107599010140683813456879657),(776,1720444884832018511),(779,3121529),(780,16980091054),(784,4612082381927867637780),(788,1031423831812767891),(793,314473646385435442613838397520),(799,945894393560867997995703713830),(804,1026930677478531177),(812,12685058222),(817,206716306907192),(818,348491183016871430970723607028318358380585),(830,139104932995303),(833,1080990367828877417),(835,136904834941028),(846,140754200436937),(855,139104932790398),(858,9371981909726180876393),(864,1148557007764496553),(865,116561655308377),(866,77380661434362020106969276),(867,14362288217),(868,12618036865563303231567),(869,131949516365927),(870,131956831363177),(871,117661972242521),(872,14093884498194169839678),(873,12618117933655130808342),(874,940937193163728710173769506884),(875,17114325164),(876,13490077833),(877,3416421),(878,3416445),(879,3121505),(880,37783433354951589817417808),(881,4686036004055584276565),(882,4612235513113573261389),(883,1153061708313116883),(884,9371972920119111884869),(885,9408839395470833500310),(886,12147925126),(887,3383679),(888,3137917),(889,309521886228302930912586989648),(890,900818887225442325),(891,108203214782563847118823494),(892,119305065365576),(893,38388007003775639510253630),(894,1148557009711145149),(895,990910679573217461),(896,1153058409308422313),(897,141295700902008),(898,140204712886453),(899,292184982579607086984906555465),(900,38387896309803696905748568),(901,4612235488371809861668),(902,64987179143083960426365063),(903,140754200363221),(904,1153058408301666473),(905,1153040259916300328),(906,107598235323379625314820132),(907,3416405),(909,73753182891143743537709225),(910,1035953269896061033),(911,35666780080896968118386758),(912,127008023060627),(913,36573474445606290262097940),(914,9335025395928628043977),(916,14563311688),(917,37782326460230224746799124),(918,1153058409979486409),(919,1080956277666685031),(920,12483698857),(921,118761618710661),(922,900801844728102964),(923,8560329678483520290951),(924,3023207),(925,9999908916),(926,9445872508951536042172),(927,1040442028197036164),(928,139104663568468),(929,3320765255823988736044),(931,9187586568370605596841),(932,1153054008510218409),(933,968384434159108228),(934,1035953272043544681),(936,120960709206197),(937,1040457421158785193),(938,1148557005348479124),(940,139654620700759),(941,3416373),(943,633901773675297423283573186764),(944,9445818464106941358256),(945,1148557009576845532),(947,3394597273064379547668),(948,76775866316508948799381654),(949,3514709),(950,122610379292876),(951,1085495064887853192),(952,16980279383),(953,3449209),(954,3383655),(955,1720444884563484734),(956,64987179071021967939264551),(957,77380587593335931865440432),(958,140204444647640),(959,9335137998565105508516),(960,73752518749803148616515732),(961,633902378470248625024578281678),(962,16643727447),(963,633902378211994207992644591822),(965,1085478022457639048),(966,9408812373322977427551),(967,1139531116745236676),(968,208915733127221),(969,117107988676740),(970,14295408774),(971,77380587629359780008001717),(972,136905708339413),(973,9003042551046480740485),(974,103065538353158300222816316),(975,14228717657),(976,1157562007659987028),(977,1724930340504141904),(978,8560320698775009566884),(979,2576168111189302633407583976308806),(980,981902929958609095),(982,9445881522749001547998),(983,13577871053491706593360),(984,14093884496544566927454),(985,12544348968460132958228),(986,76171182140357687318487176),(987,4686036009553142202421),(988,1589839396126556220),(989,4612235508165368217660),(990,8855464086055177527368),(991,132504641413286),(992,2109598406346506581414622848909320),(993,16712114228),(994,633901773564607952738619170921),(996,1711437685778645084),(997,1531272257522516021),(999,423386749189374005),(1000,131956697178221),(1001,37783396443449043888832572),(1002,3121509),(1003,4685887374272294961222),(1004,14056905430107817787460),(1005,127008023044168),(1006,102762421323925919114084425),(1007,1153058410315186357),(1008,3121493),(1010,940937193163656650380506791956),(1011,5192928280801425499378465564508336),(1012,125357748035653),(1013,77380587606845629893542076),(1014,1040433780048076967),(1015,1711498158918287452),(1017,99136086640982995342245956),(1018,9003038032051945513128),(1019,38388006967738045928480788),(1020,7708197100478707265419444872773700),(1022,34156213156234434974449712),(1024,1030000268566479168381408321606),(1025,140754200109225),(1026,995412079304810661),(1029,38387490413869084560539692),(1030,1121530463137751241),(1032,5192928284126082183796330581057708),(1033,8560320698775009263749),(1034,108312969494662),(1035,1711436584052031539),(1037,1112516666678870180),(1038,37783396443447944108728380),(1039,1153058410315055156),(1040,1121531562716496053),(1041,69827377692725),(1042,14020088513050473963612),(1043,16711884886),(1044,136905708339284),(1045,136904768807125),(1046,1121531563521933513),(1048,14020088513050473963580),(1049,136904701681880),(1050,1153058409979633880),(1051,1153060607593193620),(1053,38388007003775639376035900),(1056,1035937873579024425),(1057,105014636109975),(1058,9445872513900143747260),(1059,8855473099851636269140),(1060,972894631594852533),(1062,124806717800596),(1063,118211795779765),(1064,77380661420849018577494191),(1065,139653412757623),(1067,9408924972109151125670),(1068,14362534021),(1069,108203399286036679835312166),(1071,1148550411634450633),(1072,73752444949314401467441285),(1075,1080973869852729385),(1077,968391031363379333),(1080,131956697145449),(1081,9371972920119112179817),(1082,1080989268317249641),(1083,125357748330601),(1086,348491185633614272747359012979740235178194),(1088,126035128867289459990429732),(1089,3136320334185749331972),(1090,1080994217999442085),(1091,77380587620358628872519861),(1092,140754200223957),(1094,77380587534779238151790760),(1095,9261373529272213880982),(1097,9445881522747390746814),(1099,1148540514956067020),(1101,9408812373322977894601),(1102,1139532216055480524),(1103,13208440776058035019846),(1104,126035128889807458127224868),(1105,208915598639163),(1106,70125667490469417988456581),(1107,1148557009576886460),(1108,968373434143703152),(1109,1040453574143418569),(1110,9076798001594171465878),(1111,9408979023553701462238),(1112,126035128849273411341033549),(1113,77380661380308928101482672),(1114,13134568226422474448964),(1117,17247993968),(1118,9408924972110828986569),(1121,76473450488747290592059524),(1122,13577312604388730724423),(1123,9445881521099398504638),(1124,76171329628733088586154132),(1125,299617156877492785295015854136),(1126,33853944789827131569438764),(1127,9445818460806795624557),(1128,132505782591689),(1129,604183655912936430039030988932),(1131,9445872508951535780027),(1132,77380587633869974691815598),(1133,4686035996358868664380),(1134,572025878327525436),(1135,222659628228684),(1137,1139532216391082190),(1138,16174760113),(1139,1130537659036631188),(1140,16912195669),(1141,74357461274957479163379847),(1143,202866204311632),(1145,1711436585126035547),(1146,574473094970082794893887996036),(1147,9187519004480523280552),(1148,126457193283751),(1149,8560262142083443769477),(1150,574473094970082798742581878982),(1151,73752444949314404689027219),(1152,3468402265407330336788),(1153,1720444885033402455),(1154,8523395679932774531204),(1155,14093884498194169970782),(1158,1121532111197077651),(1160,140754200461527),(1161,207264250822744),(1162,136905372664009),(1163,314474553079800153585719410768),(1164,9187451443338951557268),(1165,110510717608068),(1166,13872496543862593617993),(1168,13872496543862660702281),(1169,140203907670193),(1170,1035941177416278153),(1171,209463274078288),(1172,4612231011163213332533),(1174,545000433681940553),(1178,1148557009174192318),(1179,139104933036248),(1180,1121531562515169481),(1181,4464643547774654808149),(1182,106692315812004387575529560),(1183,1035937876733272169),(1185,141300466098309),(1187,15436013655),(1190,14093884498192559169598),(1191,9076770979996407218326),(1192,1148557009711145141),(1194,1153058410315186405),(1195,106692315812007136153272408),(1196,38387896309794900678475838),(1198,1153058410180960485),(1199,136904567349449),(1200,12544240884268099248148),(1201,13134590746619634556964),(1202,9003002018649834406021),(1203,9187469459386929922181),(1204,9002898420463094104198),(1205,9445881516150320775343),(1206,1031427680908943508),(1207,9445881521099398504670),(1208,8523368657784919343254),(1209,1873563973359304760),(1210,70126147096801536703266948),(1211,968384432145875092),(1212,8449581680390569533588),(1214,9076770979996205965462),(1215,76775866325516698145931414),(1216,9002984002601856114836),(1217,9408879927867479834831),(1218,1121499673456427156),(1220,9076798002144061571207),(1221,77380661380308926490812592),(1222,1585335794620096597),(1223,1121531563521679529),(1225,1139528917520589001),(1227,70126220906298579530875015),(1228,1130525566757953671),(1230,1031445275242733749),(1231,125908377215123),(1233,1153061706366836926),(1234,7969930299079227113605),(1235,1135039063399170237),(1236,9076798003793396162695),(1238,9150634525732254580777),(1239,65289927291497307614773383),(1240,193520221225047),(1241,4464643547774520590409),(1243,9076798003793396162710),(1246,120960574890117),(1247,1153058410315161769),(1248,136905371926630),(1249,4949484888639168088682494141178004),(1250,118760477474949),(1251,139652943691981),(1254,1148550411634647206),(1256,11342594185),(1257,1085494515534733448),(1259,9408911461862038323398),(1261,38388006990268139163058264),(1262,38388006990268139163025493),(1264,193520355442761),(1266,193522570068056),(1268,1098994319703179412),(1269,1031442526463664276),(1271,140754200223925),(1273,14093884496544902529111),(1274,1035953266741813289),(1275,140204444549301),(1276,448172077617814162800445661257),(1277,631425591254555267487008948396),(1278,125906632220841),(1281,963883583378350217),(1282,1121499673456427141),(1285,1153060609606778932),(1291,207264116572240),(1292,4464643547774520590416),(1293,17047404639),(1294,17046642807),(1295,4612231011163213332540),(1296,114854004062047419906097204),(1299,12987079835627641561168),(1300,12987079847172782088265),(1301,16644751479),(1303,2535603290470768222057908778188873),(1304,93091014622876103306788905),(1307,972894627567829125),(1308,14647097629632178044934),(1310,1148550411634647238),(1312,9408924967160610463913),(1313,111225344837137533896097839),(1314,1031434827734524040),(1315,837765749301084295),(1317,74357830281905344559308966),(1320,136346421878869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570541,get4 s2570541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82043c34909ed 0x12dc227402186ae 0x23e20087a4811b 0x1e2c122814311f1) (w 0x1ca43e281e500a2 0xe641dc840b0cd2 0x40b185630792 0x8436580210016)) (q (w 0x167c0af88e2817f 0x83416188450e7a 0x158c1dc822910ee 0xe0c4e981868183) (w 0x19c4060866900a2 0x132416981630ac6 0x30600580210772 0x91206bc0bf0ce6))) (q (q (w 0x1444cf81e50e7e 0x21c433483a10622 0x2c06b83db0ce2 0x2fc06080210772) (w 0x19cc1ed86688017 0x94c04685bc8043 0x1cc3c7824504ee 0x794264831100a2)) (q (w 0x2fe0418974811b 0x306124802d047d 0x1ac435b851d04a9 0x158c28d87030d0a) (w 0xbd434240d78ac2 0x35e06b856101c3 0x2c06b870f0ce9 0xbd429d8200820f)))) (q (q (q (w 0xc4c32a86690d5e 0x41c208840f0abe 0x4260058674820f 0x2c06b810709f6) (w 0x35c2e5810881af 0xf440e985e881af 0x4260268a36820f 0xb820acc3cb1195)) (q (w 0x23ec004415f894a 0x5f626a84f282e7 0x2fe16480bf058d 0x61e34f80010e81) (w 0x1a8a0c6c1d31169 0x12dc1db419d89aa 0x220d4c4eb05c2 0x9dc12941dd8126))) (q (q (w 0x83625f89108403 0x223a0afc49f02bd 0xc7c1b4428b8952 0x275a161c2e305ce) (w 0x18216bc4590436 0x3e41c240618506 0x18dc31c86db0bee 0xdec285843f0752)) (q (w 0xdc4e640f9882e 0x12ec4c04283947a 0x12ec17042dd894e 0x1dc43364349895e) (w 0xd4e1488418869b 0x95617a835504a9 0x225a1b7c0130f69 0x166c0b9437586ca))))) (q (q (q (q (w 0x85427587210616 0xe0e1fb895482e7 0x21121c8c4270efd 0x28e21d0c5110aaa) (w 0x159434e43a980e2 0x3e61e080f8875f 0xdb21dfc81d0575 0x41c07d435b86b6)) (q (w 0x1b5207dc2950662 0xe720e7c1cf083a 0x165a105c39f0416 0xcac479439d8b66) (w 0x3ee17d80fa8783 0x118a0e7c33b039d 0x50e1d983ad0286 0x1d1a182c3051231))) (q (q (w 0x134416343098612 0xece198836c8677 0x2002209c3150ef9 0x1ada083c295020e) (w 0x1244121441987be 0x20c16642438926 0x2443cd8008883b 0x12ac18382e51312)) (q (w 0x1482217c4b70946 0x2142d1444b8486 0x26041c6891888a3 0x5e21c6c4c502fe) (w 0x28c222ec5770e56 0x11ce3ad86dd102e 0x38e3ad86dd01c5 0x1c5c36d87150571)))) (q (q (q (w 0x75e27181d688eb 0x25d2241c9c30599 0x15941c1449b83ca 0x126e24d89788707) (w 0xc12287c4951061 0x23ac4294305855a 0xa04170451589a6 0x23fa1d6c4eb075a)) (q (w 0x26ca158c2b109a2 0x404278451d8672 0x14a618688208203 0x15ec316850f02f1) (w 0x105c4b185f10bda 0x4442cd813c82f3 0x4f60f3841c8223 0xd1a20ec09105cd))) (q (q (w 0x236a287c24d04a2 0x9e4150454d86aa 0xd3c28687b08aa7 0xd3e2d485a50b16) (w 0xe4c1ca826306dd 0x15943964263819e 0x14361dd88b486df 0x156619882a51201)) (q (w 0x157e19887b906d9 0x13fa121c243145d 0x15ce27183a70946 0x82a2bbc29508d5) (w 0x1dd4377820b869e 0x162e24b87d8869f 0x10422cbc4c112b9 0xf32244c489089a)))))) (q (q (q (q (q (w 0x14720adc15b0c32 0x10a407f43cd8602 0x21c1bb41eb83d6 0xab418382e0810f) (w 0x28f414182228b3b 0x16862ae896e8447 0x9ec13b86e70a69 0xefe3ce83be8a6b)) (q (w 0x56a2d1c29906e5 0xccc50c415b8ac6 0x13a4147822e8b4b 0x155c274841a845f) (w 0x8be2ab822e8837 0x25922d3c0470481 0x9344e345a98bf6 0xd9427488ae8b57))) (q (q (w 0xa241b645b188a6 0x13a42a1435986b2 0x87e10f89708b7b 0x11aa2e5c08310c1) (w 0xd7449645e38e72 0x1a419245e989aa 0x15742c84069858e 0x10b62aa842c858f)) (q (w 0x152c0c881470f59 0x64626485550a22 0x14410a83f511e9 0xb9c11c89248aab) (w 0xf8427b423992fa 0x5600a826a8b23 0x1f220cec7590339 0x7bc1cb45ed8c2e)))) (q (q (q (w 0x18820f7c4cf01aa 0x1a121cbc57d00ee 0x10662e2864f0832 0xc66153832f0631) (w 0x422197c77309e5 0xa7412441098622 0x3fc40283908afb 0x4ec48340ff884e)) (q (w 0x12fc0c34391929a 0x676276819c830f 0xe1a194c72f0651 0xbdc0704387897e) (w 0x8362b0820c81c3 0x113a25fc4e50a51 0x133409b444f898e 0x107615a841c826f))) (q (q (w 0x2ca294c3650a69 0x158c27c40b38ac6 0x9be268826e89f3 0xeb21e7c3cf09dd) (w 0xbec083421b8436 0xeb628a819c820f 0x4121cbc1a1072d 0x3dc1ce41058ac6)) (q (w 0x14561778558873b 0x2fa23ac1d308e9 0x135c0ac40bf899a 0x14d617f866482b3) (w 0x156633483c90ce1 0x19da2e2c1fb1479 0xb5448345f18002 0x180e2ac820285ab))))) (q (q (q (q (w 0x133c3a980cd06f1 0xf84334437986fa 0x188e43b82028c43 0x1ae19882fd00d5) (w 0x189e34783cb0c89 0xc2627284c50611 0x18b620285650fbd 0x209231ac0010d19)) (q (w 0x9c430246438a0e 0xdb4405813b08ce 0x5fa138c6fb0bea 0x1cc408644678102) (w 0x20b2086c0cd13fa 0x52a322c4e307e2 0xf8c07683b10062 0x192e2ae88b28763))) (q (q (w 0x2142e5801113d1 0x1284473408589a2 0x193626a89208b97 0xaec15382a903a9) (w 0x2dc13341d5857e 0x105c0c18185032a 0x1784195837084cf 0xa9e1aa82f70c3a)) (q (w 0xe22154c4dd06c1 0x37c1cf432b839a 0x12842a343618882 0xe7e3f085268713) (w 0x63622587d50319 0x41c1a581fb02bd 0x22c051415f81f6 0x135c17f891c8117)))) (q (q (q (w 0xdb412b85208883 0x9443c34257866a 0x5ac03d898486db 0x56c3fa88e48897) (w 0x194e0b181ad0996 0x80232bc73d1119 0x100438d824504be 0x196632c86548cb7)) (q (w 0x18d232ec9fd0ca9 0xbe427746358016 0x24c10f465f89b2 0x1f2c24987ba8cc3) (w 0xddc2ed87170342 0xebc33946658662 0x1e5c44346678cd2 0x1a7649b81ad0ac2))) (q (q (w 0x3d21b6c36306d9 0x128c47b469f8282 0x14561aa85148d47 0xc9c28f84fd0591) (w 0x8542d380088593 0x26da27ec30b0e42 0x8fa2d3c4e906c6 0x25a4280423f8426)) (q (w 0x2444bb46af89a2 0xbf449d46bd80f6 0x1c14442817e8d97 0x29120bfc1ad114e) (w 0x123419746d580a2 0xbf42c387cf0bba 0x136426b869a865f 0x121421484108dcf))))))) (q (q (q (q (q (q (w 0x6841df4411890e 0x18742f089e4877f 0xbf426a86fb89de 0x6643a147198662) (w 0x1c9e46c86548333 0x17843e4825704e1 0x187415386dd0dde 0x68c0cd86150c26)) (q (w 0x135417b883b09de 0x119a0cdc3390a0e 0x156c23140d181a2 0xc4c41941a38aca) (w 0x9c4186834c84e3 0x138c4df42719066 0x280a231c565054f 0x47407485f9061a))) (q (q (w 0x138c2ad81a30286 0xe9c18a81f3049a 0x118c41982a704c6 0xf941be84c104e2) (w 0x10541ae86e081d3 0x3a433c856f0a0e 0xc5433482950ab6 0xcc415384630ce6)) (q (w 0x19dc41982ed0cd6 0x3a6419831304e2 0x19aa08ec55b0b2d 0x68e29283310626) (w 0xc3c33483df0aed 0x98e198851f0cd6 0x68c1318a290579 0x190441985650ce6)))) (q (q (q (w 0x18ec305850701d2 0x18dc36e863d0bc2 0xdf41d3843d1206 0x19dc08e867907ca) (w 0x20cc413859704e2 0x105c1e8824281d3 0x19b415282bd023b 0x138c41482ed061a)) (q (w 0x68e074866f07e6 0x138c0d183311051 0xe1c339867707e6 0x57c3ed81428347) (w 0x1bbc481866d0436 0xcc421e86430c4a 0x130c33c83a70cd6 0x19dc2ad84a3094a))) (q (q (w 0xe641c3870106be 0x3a433783f309c6 0xb820a1c1a30ce6 0x57e0fd834b0546) (w 0x220402f806f0591 0x4720d1c0bd0db6 0x1a8c406421b8662 0x156c48186788487)) (q (w 0x10f405e88a10c6e 0x131428185730caa 0x19a41f88645062a 0xf4c19882ef023a) (w 0x19bc0008677054a 0x19cc0a1864101d2 0x41c0af821a84c7 0x83433b40fb81f6))))) (q (q (q (q (w 0x19a43cf80fb020f 0x98c3368243061a 0x19cc0a184e3056e 0x41a0afc0e90cde) (w 0x1b743be86790c86 0x259c19383730bb6 0x19bc04980910012 0x19cc14a84c301d2)) (q (w 0xab418981d70cd2 0x234a10dc15f0cd6 0xc12121c2ad0f26 0x87c12189c50106) (w 0xc4c0eb84c301d2 0x1df433c4243855a 0x130c121821b06ba 0x86e0af866b0626))) (q (q (w 0x1df433c83550b25 0xbd418982950986 0x19b406b8677082e 0x50c074866f0436) (w 0x19ac0eb86690ce6 0x1d6c1d5414382be 0xc9c239415f817a 0x237433b415f82be)) (q (w 0xffa0d6c195035a 0x122c3dd41d785f6 0x90e41a81428437 0x1bbc23f843d13e5) (w 0xae451785bf082a 0x8a43cf82a509ba 0x141c33581d30662 0x98c14381d684c7)))) (q (q (q (w 0x90c41382a506aa 0x3a4337814307d6 0x50c2b2866b0662 0x3a60a183991382) (w 0x3a40a183eb1055 0x3a60a184650cce 0x50c074867d0ced 0xa9417787b281d3)) (q (w 0x1fe20a1c0010cee 0x75e20b86db0dba 0x662121c9430ca9 0x7744824199833e) (w 0x98e3578654833f 0x241207dc2fb01f5 0x16ba0cfc19f0122 0x1952138c0b108ea))) (q (q (w 0xcc42e042a7930a 0x234c25d80d88573 0x190c2c5811c81b3 0xd943d6411d882e) (w 0xf4408e42bd88b2 0x17ec3b1411d83a6 0x14ac48a89a68593 0x206c1c9858303c6)) (q (w 0x1c442608409019a 0x77a182c9390956 0x1e403887170496 0x1fdc31b8209040e) (w 0xa9417789030f4e 0xd7c336857906ae 0x199c26083810812 0x19dc335850712be)))))) (q (q (q (q (q (w 0xc1432a86010ac2 0x14e437782d480e3 0xa441a7407989b6 0xeec41286f30c4a) (w 0xdec26d843f082e 0x178c10541df8a0e 0x18440ef833506d6 0xeec1bd84db0a16)) (q (w 0x6620efc4170a0e 0xd4c23688c5026a 0x17dc30583c1113e 0x18dc31c863b0dba) (w 0x1a2c184865503be 0x3a434783bb09b6 0x195209ac4170a0e 0x158435583091046))) (q (q (w 0x1bc04541998e22 0x1a6415283550fee 0x1aac19880510332 0x1a9426d87110ac2) (w 0x1b743c8408b81d2 0x81e28586370333 0xc2432a820986ba 0x1a9404582ef0d32)) (q (w 0x1c442b080e90d56 0x2dc4b186708117 0x17ac07480510222 0x141c20b85210c56) (w 0x102427284ff094a 0x77e21f81de8223 0x1bbc07481110d36 0x199c20b85210c4a)))) (q (q (q (w 0x11a40e841118a0e 0x4441778903144e 0x189431786ef0bc2 0x141c20b83310a42) (w 0x22c33b87110cce 0x1c442b0866700e2 0x9240e6850c8117 0x18cc31b82870db6)) (q (w 0x105c28383bb0a16 0x1a54028813506aa 0x22c34788470d1a 0x199c48a87110ac2) (w 0x1c620480e900e2 0x208424e80030935 0x3a448c84ad0db2 0x267c0f283fd062a))) (q (q (w 0x132403482ca8117 0x1d7a034c513067e 0x1e8c2854111849e 0x34c0d58180826b) (w 0x82e27d865483a3 0x77e0ef86f10c85 0x1c22088c33f0221 0x9744de424b8926)) (q (w 0x121428287ee849f 0x12cc16642918a8e 0xc643a142d58942 0x17841988370860b) (w 0xd7417e817d0c3a 0xc6610789ae861f 0x2fa082c0ff0209 0x195205fc31103ca))))) (q (q (q (q (w 0x5ac32a426784ce 0x7ae26681ea82d7 0x1952118c0930461 0x60432a40c5818a) (w 0x6160c286548303 0x19520c1c1830ca9 0x6ac32a41a5834a 0x1ee03d86548357)) (q (w 0x195203fc07f0ca9 0x132c32a40818102 0xd3e2688654866b 0x19521a9c4cf0ca9) (w 0x5a432a40cb8196 0x336066865482d3 0x1952069c0d30ca9 0x5b406d40d581aa))) (q (q (w 0xd7e37f865481b7 0x19521b5c8210ca9 0x212432a400f801e 0xe1e427865486f7) (w 0x19521d3c84d0ca9 0x18a432a4095812a 0xf0645486548757 0x19521e8c7050ca9)) (q (w 0x267432a43d392a2 0xf964b6865487bf 0x19521f5ca050ca9 0x1b432a43f192d2) (w 0xfce4f7865480db 0x25d21ffc6ed0ca9 0x21ac32a440982da 0xba6174865488c7)))) (q (q (q (w 0x1952236c7510ca9 0x27dc32a447393f2 0x1e0b6800688eb 0x1952212c4250ca9) (w 0x291432a447f9482 0x127641b86548937 0x1952252c7550ca9 0x1b0432a41b18362)) (q (w 0xed61da86548957 0x1bd200cc0190ca9 0x114432a44c182da 0x9be137865488a3) (w 0x195225fc4bf0ca9 0xe3432a433b8676 0xac61588654871b 0x1952262c62d0ca9))) (q (q (w 0xde432a41ef83de 0x560b6801486f3 0x1952184c3090ca9 0x172c32a410d821a) (w 0x119e23386548997 0x1952042c0850ca9 0x194c32a40d181a2 0x134632b8654899f)) (q (w 0x1952225c44b0ca9 0x1b5432a44db8d7a 0x6b60d6865489c7 0x19520bfc17f0ca9) (w 0xae432a44fb8d3a 0x36606c86548573 0x2fa0e8c1d10ca9 0x3a434740bf82da)))))))) (q (q (q (q (q (q (q (w 0xcf41df416d8d26 0xc7618e80ac867b 0x216a1dfc3a70729 0x269427e44ff8916) (w 0x210c2a844fd842a 0x84422c83f50352 0xb8425b84b305c6 0x1e420d4c21509d6)) (q (w 0x226a108c339124e 0x185222cc2ad0606 0x13ea285c4f10aea 0x30a286c6930df2) (w 0x22040eb88a3001a 0x176c0a981510dba 0xa6420b85a308e2 0x151c0e08550801b))) (q (q (w 0x26641ff82668187 0x28820a8c4a1096a 0xffc00486dd0196 0xa1423585ad0c12) (w 0xd2c0a880c3087a 0xa6434b84e9001a 0x1a4420b833903be 0x3dc1cc82d30452)) (q (w 0x1a4c1de830b09b6 0x23d2006c68d0612 0x5460658009042e 0x340b18407022a) (w 0x36185805109b6 0x6ac09781ef00b5 0x7a4219801d074e 0x185200ec0d5009a)))) (q (q (q (w 0x6840c584f101c6 0x145c1b1854680b7 0x2c1a640e389d2 0x127c2578184825f) (w 0x75e062843282a7 0x5dc0b2816701c9 0xf42c4857b01fa 0x13c4080861f0082)) (q (w 0x63201ec0bd07ae 0xcc417d83c5082e 0x39605b845c8083 0x3f62b284050a05) (w 0x106198804103bd 0x19d4080c00b0cd9 0x594157834682cb 0x84c3ca8127055a))) (q (q (w 0x9241fe824d0482 0x7944cf86d90622 0xd413a80a282cf 0xf9c1568167044e) (w 0xc440f282410492 0x28a0c6c99f0db2 0x89c01a83110582 0x90412483e7055a)) (q (w 0x59c36c831103ca 0x12542914035933e 0x19da0f7c1750cee 0x1bc0f782278342) (w 0x185436e861f0af6 0xab437385b309e2 0x5420a84310cea 0x94c0c68035024e))))) (q (q (q (q (w 0xee41fe83e702ce 0x79426680730492 0x1b6415784b70622 0xff433a4015933e) (w 0x7940418409006b 0x63612e834682cf 0x540c68167024d 0x97c21c4167855e)) (q (w 0x23c38d80c911a2 0xabc25b81e5099a 0x52047c167002a 0x175a0b3c2af031a) (w 0x2e405d849906c2 0x290a05cc17b02ea 0xce42ba40bb829e 0x13c430a814f8342))) (q (q (w 0x21a0bac6e70b66 0xcb419b408785ee 0x2ec0cb808702f7 0x182c16d86c90172) (w 0x186c2bd85390eea 0xbdc279861f0c26 0x1a8435c86510d66 0xf9c00f86e702ea)) (q (w 0x2403783b907f2 0x59c4de8127017e 0xa1c15682a30b66 0x21e047899f002a) (w 0xc440f284cd0cb5 0x267c36c82af096e 0x113c100408f802a 0x11ba05cc4b7048a)))) (q (q (q (w 0x55421f835511de 0x193c35b86b1017f 0x1c0c3d641278cda 0xff40b241678d7e) (w 0xc440f280870172 0xabc00a86d9055a 0x59a043c08f133e 0x634193851b024e)) (q (w 0x2c0c640b9850e 0xee41f380b90cda 0x9ec13b8279048a 0x97404582530536) (w 0x23c04383df04ea 0xabc15686d9002a 0xc444cf81e5095a 0xa84080850e802b))) (q (q (w 0x53c350408784ba 0x1ae414c8a188117 0x13c430a82f7029e 0x84c2fd808b0b66) (w 0x185419380870482 0xc4437385b309e2 0x265a043c04700de 0xc6c0c6408f87ce)) (q (w 0xc6417182410bf6 0x11c1888093042e 0x2e419480868173 0x40612e82a0810f) (w 0x100404680730a1e 0x25e41bd808700e7 0x267c0048047011e 0x4dc2668311027a)))))) (q (q (q (q (q (w 0x4da043c1e5002a 0xa82039c01500e6 0x5409b825d04ee 0x15c0ca88a6811b) (w 0x10542c0860b0176 0xdcc23885e50bbe 0x49c35f815506ae 0x193c080826d0a1e)) (q (w 0xee41fe86b70d62 0x1bc143808d048a 0x11c047832712f2 0x2405c80870cda) (w 0x1334188813d133e 0x1cc0f28015026e 0x15c01a824880af 0x267c0048047010e))) (q (q (w 0xc44266813d03ca 0x246c1244035802a 0x19d41d7803480af 0x21e50b84f280e7) (w 0xfe412280370f7d 0x7941888047006a 0x22c1e58972806f 0x21c17b86470d36)) (q (w 0x85c01b85b30dce 0x94c0478245067e 0xc9c4bc806f008e 0xa6c09b825d050e) (w 0x133409e83f900ae 0xdec0398035133e 0x240f28311002a 0x267c1888015027a)))) (q (q (q (w 0xa6c11f4015899a 0xa74060403584a6 0x1b5c3a44035806a 0x17b40be40378aba) (w 0x1ce0b584bc80af 0x22043c0ed1495 0x1fe4f5846300fe 0x22e1aa843f13b5)) (q (w 0x237c3bb813b0be9 0x17f42ff88cd022e 0x135428f842306b2 0x23e1ae853e811b) (w 0x95c0c781230119 0x1b44035833100ae 0xeca02bc2ff0a0e 0x9ac3d4406b852a))) (q (q (w 0xea40ea408d846e 0x94c14e81728173 0x215c45e8365096e 0x85418582eb0566) (w 0x46c0e540bb87da 0x211446185308183 0x45e065843281db 0x6f208dc43104a5)) (q (w 0x169c0564127828e 0x19743f6810c826f 0x23a4335410d87d2 0x53e199866a828f) (w 0x59612682510685 0x8820b3c24b1201 0xc74036417392ae 0xd3c1f88009034a))))) (q (q (q (q (w 0x5d613a838708da 0xc6c0c48585068d 0x28c0168029129e 0x98418382750126) (w 0x5fa014c46d070e 0xfca0bec33507a6 0x454320417f8ab6 0xcd42c28182832f)) (q (w 0x7be0fc831883cb 0xbc0fc83190a11 0xbe02382170006 0x16141e88265114d) (w 0x132c2a44201866a 0x128c25c8182846f 0x2160428174847f 0x7ca125c3cd0d11))) (q (q (w 0xe54214801302ea 0xdf427585e70a82 0xee42ea884106a6 0x22009c3dd0ce6) (w 0x5ac0c241f38e42 0x1c74004835300f6 0x4c026804703e6 0x4dc35a40138c82)) (q (w 0x1b40c181ad034a 0xd4c048807b02d6 0x1c7400482fd0662 0x11c04281f30c4e) (w 0x4e00980110616 0xce414b821b0799 0x14c180800f032a 0x21632086210cd2)))) (q (q (q (w 0x1fa4239848d0f81 0xf3209bc6690cde 0x5543fe418589ae 0x2941db8673087a) (w 0x29614b84eb06fa 0x4dc05281850ce1 0x19a40a3866b052e 0xa4015802d0d86)) (q (w 0x146c3208621010a 0x1e3433c402b8076 0x19c426b87190d96 0x4c04882b50e42) (w 0x5d418580090cd6 0x19b40158047009a 0xae1e586708027 0x123415186cb043e))) (q (q (w 0x85c171834b1202 0x1ec39d800905fa 0xc2c051806f0102 0x2160d580d0805b) (w 0x135c365834b0a86 0x13a433980bb0ce2 0xbf438c867902e6 0x74335866f0b76)) (q (w 0x24c004808108c6 0x190419c802d0122 0xb641d86ac803b 0x4e009801d0cd9) (w 0x123426b87b30d1d 0x177438b877309de 0x135c338401d8bb6 0x123431084ee814b))))))) (q (q (q (q (q (q (w 0x177438b87730576 0x1cec1b880bb8bb6 0x1b0c03786410696 0x34613a83390026) (w 0x75424682891431 0x5ce30a87170576 0x13bc052809f1209 0x19b400f809302e6)) (q (w 0x19a419c806f0102 0x9d4361862107fe 0x190413a80d10cd6 0xa433540d18026) (w 0x152c0d6867882e7 0x19a40a984cb0602 0x5d400d8243037e 0xc1c1c3817304c6))) (q (q (w 0xab446483390636 0x19ac1a7846d060e 0x4ac244401b8a36 0x584219829101a6) (w 0xa1c2de855d0356 0x13a41b883770696 0x18742f086150dba 0x5cc01c837682e7)) (q (w 0x5ce198861d0bc2 0x2bc0aa804300c5 0x179405d857f0ce6 0xbf401c83770f76) (w 0x15aa031c6690662 0xa5c02181370b8a 0x135c334867100c6 0x13b40b984ef0916)))) (q (q (q (w 0x188400d833105fa 0x1c6433c40438c82 0x34400d86210086 0x4e320866d0026) (w 0x18742da81d30161 0x1ab419989e48037 0x6c337404385fa 0x190450e84ef0cd2)) (q (w 0x28742d2401b85fa 0x1042031c03905fa 0x72c07f825d024e 0x109c46b84d10fd6) (w 0x6c0318563099e 0x19dc2c2833509da 0x79200dc2b70026 0x119a031c07b02d6))) (q (q (w 0xa413140af81aa 0x19ac058c275060e 0x19b400986770b0a 0x19cc05985ba8177) (w 0x3462c2864107ba 0xc9c33c82fd0df5 0x34450e856309a2 0xccc11040d58b0a)) (q (w 0x19cc277861d0bc2 0xbf450e80d101aa 0x219c082884081a3 0x34400d83b90baa) (w 0x2c419a86410176 0x19b400986770b0a 0x21404f819e8037 0x224c20d86d702fa))))) (q (q (q (q (w 0x594129876d06da 0x155c1e885110402 0x2c400d84e907a6 0x19b400986770b0a) (w 0x94c3b689b68027 0xf44100809702ca 0x13a403384a50956 0x2c61a587d28037)) (q (w 0x2ee24682bb0cd5 0x13bc1dc801910e9 0x177438b87730176 0x1b0c01c83770bb6) (w 0x7600e83708033 0x3617e800d0d1d 0xb8c0e2834b003a 0x19c3a5849b0aaa))) (q (q (w 0x21d200ec0a300de 0x6ac50c8683021a 0x176c38b80190176 0x66361803906ee) (w 0x152450c845b0d05 0x71c3dd85050916 0x24f205dc1950cb2 0x2ec1f288750fa2)) (q (w 0xe41bb801900de 0x6fc0eb40bb8d86 0x6405d806f0dae 0x7604b801c8177) (w 0x6fc06280850866 0x14418584db0dae 0x6c33b83390176 0x72068c06709d2)))) (q (q (q (w 0x14418584db0102 0x70c0f68548803b 0x45c2658659038e 0x25dc04980090196) (w 0x136c02880d1003a 0x6c33b83390176 0x54200dc4e900ce 0x144203876f0936)) (q (w 0x1d3205dc4db0616 0x65432c80b113a6 0x33401b85bd0672 0x1b0c0d88677018a) (w 0x346033801b0176 0x1a7c219809f0065 0xdc41a5847f037e 0x294277861d0bc2))) (q (q (w 0x42c1dc83ef0672 0x19dc0b180d10ede 0x6c05d86c30362 0x34600980670cda) (w 0x8940dc8519118d 0x10742d3897d015a 0x24415a806d0142 0x13a406880450012)) (q (w 0x19c00d80bb0aba 0x2c2056c66d0026 0x1dbc0ca83390772 0x32c02581170b7a) (w 0x1b0c0568081010a 0x6c0d886770176 0x6e00980670cda 0x1ab434b87dd0d11)))))) (q (q (q (q (q (w 0x20ec3ce80ad903a 0x6541dc83fb0672 0x20406581170ede 0x2b2058c0670d86) (w 0x76c44140ad9076 0x141c4588611003e 0x1a0400482bb057e 0x147439a86890cfe)) (q (w 0x654219806f00f6 0x184c38b86ef015a 0xfec05284ef0c2a 0x2c4361876f07de) (w 0xce400d866d0176 0x1a22056c01300ce 0x11cc02140b193ca 0x18742f080b10cd6))) (q (q (w 0x287419c86c309de 0x19c05d80ad019a 0x10e009801b0cda 0xee408a80cd10ed) (w 0x19b405d81630086 0x26ca021c01300ce 0x1cdc3a640ad87aa 0x241ae86cb0772)) (q (w 0x34634686ad0163 0x2b433d80b10d11 0x18c05d86c301a2 0x287403383b502c6) (w 0x25fa058c0cb0cee 0x25c25484b30a26 0x32e24e8a0b013e 0x50425a81690e4d)))) (q (q (q (w 0xc9c058810b0302 0x16142b181cb0196 0x19b40218677066a 0x10e00981630036) (w 0x5ba058c0630011 0x135428381ad06ba 0x21cc374823481a3 0x1b0c06886970d12)) (q (w 0x4161d5800881ab 0x2415a876900d9 0x41406a81c70312 0x26405080b10cee) (w 0x19c05d8163013a 0x19b402580450076 0xee021801b0026 0xc9c0a385630195))) (q (q (w 0x4c033866d0076 0x7744bb403b8036 0x16ac1714043822e 0x25c004874b005e) (w 0x19c0a7402f8102 0xc2c017804280db 0xbe031858500ce 0x19c00cc06f0031)) (q (w 0xf9443a8a18812f 0x1b401c8a1d012e 0x19c01786c30b0a 0x1b450e8a18812f) (w 0x1cc432e803910ea 0x92a04cc0670d86 0x19c361887501a2 0x19c00c83e4813b))))) (q (q (q (q (w 0x1b0c41d824a8033 0x6540d5810d0d06 0x19c04c809d0032 0x19dc276856700da) (w 0xb200cca1d012e 0x1740e2800d084a 0x10c0ca81ab034a 0x14424d801d0ce6)) (q (w 0x19dc50e801909b6 0x6c01d806d012e 0x36336801300ce 0xd7432186df0b45) (w 0x1afc3548677028e 0x14424d802f0ce6 0x1a02009c0670612 0x1a2433f80e903be))) (q (q (w 0x245c34740198d0a 0x6e14a841701f6 0x1a9417d835d0269 0xa54033801b0d1a) (w 0xee4272830d01d2 0x3ec356401b897e 0x13941f9801b0f42 0x47200dc067061a)) (q (w 0x1a4c35f86a905f6 0x4c03380190036 0x2792009c66d001a 0x74c1dc82b90bb6) (w 0x1a9c35d84bf05f6 0x4c35b86670d22 0x4e033800d0cda 0x19d418684e50c19)))) (q (q (q (w 0x4e336800d0026 0x4c33b820d0ce9 0x1a4a009c66d001a 0x51c033820d0666) (w 0x19c006866d0026 0x19d427284c48027 0x4e006866d0026 0x5d200cc00d0ce9)) (q (w 0x74c138401b8052 0x240200ec3d905f6 0xa60a3866b0f3e 0x4c2016c1690325) (w 0x164016811f01a6 0x16ac19183210296 0x1054018836908be 0x166c173897d05ca))) (q (q (w 0xbe24982a30a42 0xa9c05184bb0471 0x12fc272830d01d2 0x176c36e802e8077) (w 0xe40a383730052 0x52c0e8811e8053 0x2ac25d802d0062 0xcc4cc82e308be)) (q (w 0xd2c10e89a91312 0x1f0c272895f0052 0x6c106867701d2 0x1bc0e081c9061a) (w 0x112c00480930076 0xa61f981c70aca 0xb8c16185ab03dd 0x24c014840f0e96))))))))) (q (q (q (q (q (q (q (q (w 0x6c0e3844b0012 0x3a425f84e5061a 0x90200dc3f30aca 0xa616f85ab0aa6) (w 0xa41a483250119 0x103c21a854f0152 0xec25a84bb02d2 0xfac0578467001e)) (q (w 0x21400280e9097e 0x90c1c383450102 0xc341f98565041a 0x641f9801b038e) (w 0x19d2002c66d0026 0x34336800502fe 0x360ab80e6800b 0x2d4139813b0609))) (q (q (w 0x1b942ed8123036a 0x1c2416c871f0a9a 0xcc44c686e312b2 0x141c3ac82ef054a) (w 0x1532007c6bf06aa 0x12d40c1401385de 0x51c21240198942 0x80a00dc68d0d22)) (q (w 0x1b3c26c801b10e2 0x31401b401b85a6 0xf5c33980298c82 0xf5c014402d8406) (w 0xb434883570746 0x51c337800505a6 0xa600282d30d9e 0x1401484650035)))) (q (q (q (w 0x79433b84510866 0x19d2016c18306a6 0x21440e5402f854e 0x103a018c6d7023e) (w 0xc5401880d3018a 0x3a423a877d0ab6 0xa7a019c169094e 0x30c242858f04f2)) (q (w 0xc941358252806f 0xdc2a2845308ee 0xd1409581290152 0xe0c1e981f70396) (w 0x100c23c83130062 0x11d43be855b0066 0x12ec0b4816b0cea 0x14169802f094e))) (q (q (w 0xbe21980190312 0x314226871d0375 0x5a42ae803101a6 0xbc002802d0032) (w 0x19dc19c84330312 0x9ba019c18907a6 0x120424280370476 0x34c09580290066)) (q (w 0xf4c2ae88e50062 0x62400282d308ca 0xb40b484330032 0xcac1674029805e) (w 0x109430a83270db6 0xce26c82f7079e 0x15c433786730036 0x146c05b80d3018a))))) (q (q (q (q (w 0x19c1f2801a806f 0xbc00280290a36 0xbdc09c84ee8077 0x14021c3dd09b2) (w 0xd5c01d8641005e 0xc42ab86770ce6 0x5a400280190312 0xc6014802f005a)) (q (w 0x34c0be80370ced 0x10cc0c480050062 0xbc01684bb094e 0x2c33540298052) (w 0x954286402d800a 0x19d2017c00502da 0xb40c4802f08fa 0x142f880290cf2))) (q (q (w 0x11f4348402f8cee 0x17c4016802f0d6e 0xb60c480050cee 0x6243cc83130719) (w 0x19c2017c4510976 0x95433a803181d2 0x3e40fe4037800a 0x263c18a864106d6)) (q (w 0x22a01dc7c309ba 0xbc19c867b05de 0x13740c480310076 0xdc33a800506aa) (w 0xb401486730cf2 0x12ec019866e806f 0xd3c03384510ae2 0xdc21980b70036)))) (q (q (q (w 0x1401686730a36 0x19e41aa80428037 0x19cc00d83e50c82 0x6e0148005006e) (w 0xaaa016c6230cd5 0x9441c78709053e 0xb3416e83390906 0x146c25d84a71192)) (q (w 0xb4c50d866b0a0e 0x239400280e10eb2 0xa433c801b02d2 0xb434940338866) (w 0x26c42c803311a6 0x12ec253800505a6 0x192419c83a2806f 0xec4420819a8077))) (q (q (w 0xce428389590366 0x34c004811f0292 0x286c33a803b015e 0x28c18b80670c82) (w 0x1d641698679006e 0x5ac00280e10052 0x6c219816911ca 0x254043811e806f)) (q (w 0xf9406983b9127e 0xc5c31182030146 0xb4c01b82b70cea 0x10cc11f8189000a) (w 0x19ea01bc1690036 0x19d40058635015a 0x158c2998845064e 0x129c01b86770be2)))))) (q (q (q (q (q (w 0xa43ac801b0032 0x1aa201bc00501c2 0xb4007c693001e 0x11440c1867706a6) (w 0x14014803703ca 0xd3c03380d8806f 0xee42f3893e8077 0x60c02980330406)) (q (w 0x624002835307ca 0xdc00880a1047e 0xec01640338866 0x10cc00880050066) (w 0xb633a80370142 0x18c2b189d101d9 0x440168677066a 0x6c00c8433006e))) (q (q (w 0xb628389588023 0x141c50d814712b1 0x6cc3b886770cf2 0x207c47282ed0396) (w 0x15940178169128e 0xb4c00880e9054e 0x6c0148189000a 0xbe198802c8023)) (q (w 0x63c139839b0c09 0x6dc00783a30246 0x1b8c4ee80130fae 0x19ac1528331005e) (w 0x1d6423283e500ce 0xebc00282d31436 0x3e014801b0022 0x9cc10180790c09)))) (q (q (q (w 0x48c09d85d9031e 0x263400987d70cea 0xa9401686e313ba 0x1d42b6402f8662) (w 0x4ec0c780250b1a 0x1f5c16c80650246 0x145437189dd0026 0x4e19882a5005a)) (q (w 0xebc232802f0009 0x19bc1eb83a2805b 0x19ac00a83390cea 0x1d640078641005a) (w 0x6c00883af1436 0x19e400282d30052 0x1e14002400f8052 0x6c008800f075e))) (q (q (w 0x3b4174834c801f 0x5a40de85950f7e 0x133c0f281cb0976 0x3c33b83350ac6) (w 0x6400282d30022 0x3e00d80290866 0x461dc881110e9 0xefc39980e70011)) (q (w 0x441a980cd0756 0x1416982030772 0x19d400781ab0b0a 0xc5c00781c30cb2) (w 0x4615b800505a6 0x239422a87610fcd 0x1b5c32c83b90832 0x1400886750406))))) (q (q (q (q (w 0x4600781a50356 0xce433883570e0d 0xbbc15285850cee 0x19a400280e9128e) (w 0x104a008c00f0022 0x71410140198f86 0x14271805d0cea 0x6e00c81a50356)) (q (w 0x190452883dd0ce9 0x1400c86730036 0xa600c86748037 0x121c20a82870ad1) (w 0x65432c84550902 0xb4c36785850cee 0x80c47283b9000a 0xadc008801b0052))) (q (q (w 0x4600781a5000a 0x268c14f80150cd5 0x11542e38761090e 0x16140d586590dae) (w 0x6944728011001e 0xd7c335401b801e 0xd9c14f831f047a 0xa62c789a3028a)) (q (w 0x10ec1c58153046d 0x25ac2c78029090a 0xb4c32c86d708aa 0x3c2c281ab000a) (w 0x694472801b0022 0xbdc50f401b801e 0x654339835707ba 0x19c32085850cee)))) (q (q (q (w 0x3c008801b0cd6 0x19c1058675000a 0x168a008c0110cd6 0xce428383550f72) (w 0xf7450c401b8d2e 0x28ac14c867505ee 0x19dc19c800505a6 0x19c10586410b0a)) (q (w 0x19dc0ca80050036 0xf74101401b8b0a 0xd5414c855e8053 0x6c33c82ef0a0e) (w 0x161433b8195000a 0x107a00dc00f0022 0xbdc2c28677032a 0x3c0088679000a))) (q (q (w 0x19c105402d8cea 0x286c009866a805f 0x4e17a867905a6 0x3a43338947005e) (w 0x14008801b005a 0x71c00785850cee 0x145439d400f801e 0x13ec33b867900de)) (q (w 0x11940028019062a 0x29440024011801e 0x9d43358011078e 0x3a008c641001e) (w 0x199c33a401b8e76 0xf2c101402d8452 0x443208005005a 0x4600782750cd6))))))) (q (q (q (q (q (q (w 0x6c016840b0259 0x442718399000a 0xbe1e18202805b 0x1ab2019c12d0009) (w 0x1aa400c831500e2 0x1401780330776 0x138c114800f04ea 0x9d4335802d0022)) (q (w 0x176c1104011801e 0x1df400986688033 0x137c0078275013e 0x1400d85f10022) (w 0xd5c2e440138f86 0x50c016c5bf0a72 0xbbc152800f00de 0x1dba017c0050036))) (q (q (w 0x1d3449f8045019a 0x2410183b90d06 0x1ec04080050d0a 0x6c0088399001e) (w 0x1a92008c02f0026 0x1dbc08980cd01d6 0x4e022801102c6 0x4c341837910e9)) (q (w 0xf541f080090c82 0x1ec13a80810452 0x62009c3b9001e 0x1bc19987b30e2e) (w 0x17c417982a5001e 0x19c200dc673000a 0x3ac3df402f8022 0x28f428a86788067)))) (q (q (q (w 0x86401985f10b76 0xbc002800f00de 0x114320401b8036 0x4c00d8668805f) (w 0x3c03d80810012 0x19ac0028a510cea 0x44018800f04ea 0xaec0d0839e800b)) (q (w 0x26fc40184c10f7a 0x1194270855b000a 0x1f54307400f8cce 0x11943e8866f0a4e) (w 0x1432086670662 0x1428d82268023 0x156c2e980310022 0xbbc198800f0cd2))) (q (q (w 0xb43d9400f854a 0xc4152800500ee 0x19e2007c00f05e2 0x1f2c3b5862f0f22) (w 0x3c152800505de 0x461ae8210801f 0x19e405e855b0e25 0x89c03b804102f2)) (q (w 0x19a44af86710cde 0x146c07480050cce 0x13b4007866d061a 0x1414a86648027) (w 0x7200dc01305f6 0x1194343401d817a 0x140c3208331003a 0xc34002856501fa))))) (q (q (q (q (w 0x19cc009800f0cda 0x41c336400f8036 0x14ba007c00f0be2 0x1ccc0fa401390fa) (w 0x10dc0ae80c08037 0x36c523401d8a5a 0x14c40d781a70c32 0xb340418795003a)) (q (w 0x180400983410036 0x13b40c3800508ae 0x12a42b08313020e 0x19dc23e84e1095a) (w 0x19cc12a86708037 0x35c1fb86690cf2 0x41c33680e90036 0x11f427085610e1e))) (q (q (w 0xa1c05f401b8cee 0x2402382130482 0x138433c8313121a 0x168a00ec0e90ce2) (w 0x9a42f7802d8bc2 0x19bc1938005039a 0x3a43388357003a 0x4f438783b90cda)) (q (w 0x11ec32082290cce 0xc9c088872504a6 0x6c1b780150026 0xc4c23e84a9095a) (w 0x41c27681870ac2 0x6e007866b0cee 0x12007c00f0cd5 0x19a200ec01b0412)))) (q (q (q (w 0x19c2018c66f002a 0x1200ec0e9003a 0x222433682f51046 0x199c00d800f0aca) (w 0x19e400e8673003a 0x3c26183130efa 0x68419c8526801f 0x7621686768037)) (q (w 0x135c49683cd0ce6 0x19d42ac86710cd2 0x25f4129834b0e96 0x13a42d386eb129e) (w 0xce0048093001e 0x19dc45d859f0ce5 0x156433483cd0bd2 0x1d2c1b48675075a))) (q (q (w 0x3c4c4894f12fa 0x2404980330cf2 0xc0401340378ba2 0x482013c5590cd2) (w 0x96424a803d0f62 0x9a402f817705b6 0x36c00686410b66 0x1b6c00281190266)) (q (w 0xcfc16280348077 0x19cc01ac4f9080e 0x1c3406e80f10c7e 0x14fc33b803b00c2) (w 0x1b743ba86ef0f22 0x187c30a86130af6 0xc433880a300de 0xb8c00a840b0452)))))) (q (q (q (q (q (w 0x141ae80270e96 0x24049800f0cea 0x1ebc29b403b8ba2 0x10fc09f83270c0e) (w 0xd433982990b46 0x160402a403d8c32 0x6dc318828d0526 0x1edc3c882110672)) (q (w 0x1061ae8677044e 0xd7403087790079 0x46406d800c807b 0x5c2ec400d800a) (w 0xd401e870d0ce6 0x16cc020800d00c2 0x102c171803b09e2 0xd7401380150e96))) (q (q (w 0x12a426986750ce2 0x1bc0198679006e 0x1400480930146 0x9a006c5d1001e) (w 0xd2c3a58675143a 0x127c0198989129e 0x240498661001a 0x121a006c5d1001e)) (q (w 0x1134111892304ee 0x5e1f1855d147a 0xd9416b84b10b41 0x96c129402784a6) (w 0x264c03487a88067 0x1b1201ac217055a 0x4bc33640378a22 0xf620386408077)))) (q (q (q (w 0xaf2020c24d03d5 0xc2c18c404389ce 0x14e1b281a8808b 0x17c202ac3110279) (w 0x131c07f40598b9e 0x17e288841a80bb 0x13f2030c4dd0721 0xbec03540638616)) (q (w 0x3e007867480cb 0x57a009c4c90025 0x31c32040678346 0x1ae0b1864080d3) (w 0x1902036c3e90c81 0xfd4320407187de 0x146028864080eb 0x1902025c04b0c81))) (q (q (w 0x32432040498092 0x206067864080f7 0x1902027c04f0c81 0x3dc0794085821e) (w 0x22e07b80ee810f 0x912046c0f70819 0x22a04ac30b00a2 0x125c1c2408b8282)) (q (w 0x25e38b86db0576 0x32033c41700cd 0x19c30a4099805e 0x14c159803280cf) (w 0x14e2cd80f48067 0x1b41be80811025 0x2060c6824080db 0x26204dc1f10a01))))) (q (q (q (q (w 0x15f204cc003055a 0xb2204ec1e307f2 0x13a437e40438086 0x222050c3a1013f) (w 0x166427a848f091a 0x62c1eb80770666 0x212044c2fd017a 0xf42de806b00d2)) (q (w 0x14a4243404f809e 0x2cc02e406988a6 0x17621383a50e7a 0x21605e87150a69) (w 0x1760ad83e300b9 0x17ec1b1811b05a1 0x10a054c22f00be 0x127c1c440438992))) (q (q (w 0x2b628b82528157 0xbe017804b0011 0x12e092812b032d 0x2be33582030cd9) (w 0x2862058c28906b5 0x1a0c3398295029e 0x2ce33480a50d86 0x19ba05ac0770679)) (q (w 0x19dc03b828f12c2 0x2ee2ae80050396 0x53c05d809f0ced 0x19c204fc0b300d6) (w 0x27c3b5861d0882 0xf2405a409f8cd2 0x1b0c3388669000a 0x19b204fc66b013e)))) (q (q (q (w 0x27e335809f0c06 0x1f92059c1710285 0x2ee19887170dba 0x19dc365834b00bd) (w 0x19cc1e182fd016a 0x19cc1e180af09ae 0xd2c3c140bf8ce2 0xa8c1b885571136)) (q (w 0x53c05a87cb0cee 0x178430a871705fa 0x135c27780c18c3a 0xc2c05f81c505fa) (w 0x7140578671013e 0x1b3405740bf817e 0x19ac05f8004818b 0x94c1b18542817f))) (q (q (w 0x1ac4c5809d00f6 0x276274855d007a 0x185414388cf012d 0x102c33784ef1432) (w 0x1dc0a780b7013a 0xf4028830b032e 0x2fc2ae806b013e 0x39204bc0a505fa)) (q (w 0x1440cb8077044e 0x17c4000809d828e 0x27c01e80970cda 0x19ac17e80bf00d6) (w 0xc2c0194097800a 0xce10a807500a2 0xa5403b814f0ecd 0x27e33986690fd2)))))))) (q (q (q (q (q (q (w 0x53c21e814d0ff9 0xa3c01189350396 0x19dc04f82950aae 0x25c33986690042) (w 0x8405a409f85fa 0xd0a04fc09f05fa 0x17c3b1803706c6 0x8e2ab8023098e)) (q (w 0xce04b8033013d 0xce01985f10cd9 0x1dc11380bb0031 0x146c17e86730662) (w 0x38c01340198066 0x21da013c44d0aba 0x19b4101809d002e 0x40c3b080270cee))) (q (q (w 0x1ac038844d0aba 0x6617e80970032 0x9a019c877015d 0x157422680710ec2) (w 0x64002402780d6 0xd2c19740198cd6 0xfe102803e806f 0x19a402f80850cdd)) (q (w 0x13dc30a86db0aae 0x135c1ee80190316 0x640c580370032 0x9ec18588fc810b) (w 0x1eb4046824d041e 0x64276805f0f06 0x21401b855709d2 0x19b433880190316)))) (q (q (q (w 0x16e201bc6730002 0xfc05883510172 0x19dc1988065039e 0x18742f085b50dba) (w 0xf7427b86150e2e 0xdc33480190316 0xf7406084f6806f 0xdc18580190316)) (q (w 0xbf43398671018a 0xfe044866e806f 0x8e00c80370046 0xbf40c583970ced) (w 0xa433680190046 0x8e00286730032 0x19aa014c4d70a15 0xf0433640238046))) (q (q (w 0x8c232853b0be2 0x64050803e806f 0xde33b80370046 0x1400c818b072d) (w 0x22a01bc2fd006e 0x19b201fc9cd0506 0x6201bc203006e 0x9f4056405f8056)) (q (w 0xb1c42f8a3d118e 0x196334866f0aba 0x17c032803f0cdd 0xdc1eb83e10046) (w 0xb8200cc66b0032 0x13a44c98375006a 0x902011c303055a 0x6343a580090092))))) (q (q (q (q (w 0xab4231833b0562 0xd612981e10606 0x10b42d8889d0321 0x264112403789d2) (w 0x13a400c83070b3a 0x73416a80c2807f 0x7ec13f87950fe6 0x19a4183859d0132)) (q (w 0x6401f84e90ce6 0x294277861d0b6a 0x8c33b403f8d06 0x6a024c019007e) (w 0x17e00c80150fa2 0x29427786150dba 0x126366803f0092 0x1d2c28b837f00e5))) (q (q (w 0xd3c231803500fe 0x26241708049006b 0xfc18184590046 0xfe00c82ad09d2) (w 0xfc024c3010cd1 0x17c2f986f680cb 0x29411486710062 0x10f400c80230cee)) (q (w 0x2402a84a10186 0x7ec4c482e50122 0xfc15682ed05c2 0x714274801900ca) (w 0xd400c8065002a 0xb8403284590046 0x13a401f82ed1312 0x16a2011c019055a)))) (q (q (q (w 0xab4183819f1306 0x155c02140358992 0x1f441138568807f 0xfc45580390cee) (w 0xc1c011819f00da 0x8c45580490032 0x19a2011c0050032 0xdc33b80a5079a)) (q (w 0x1d2a01bc0190046 0xb84029804f0122 0x46401b8303115a 0x8c15684e90a86) (w 0xde01180270032 0x10ac03d842f0725 0x641dc874d099a 0xe601184e90a86))) (q (q (w 0x6401c80150815 0x8e0118027006e 0x19cc33483010b6d 0x13c430e85b503f6) (w 0xc1c4c48087014e 0x8c0c580a5055a 0xde27480190b3a 0x13404681010491)) (q (w 0x116400a89bd03ce 0x26240488009006e 0x13a4276830705ca 0xde0118019055a) (w 0x164201cc4cd0135 0x19a4337830100ce 0x19dc433818b0ce6 0x67c0418039006a)))))) (q (q (q (q (q (w 0xdc4558023060e 0x26b403440358032 0x38c3c04037844a 0xdc22689830156) (w 0xe42ae854302c2 0x262404880090106 0x13b4183859d05ca 0x8c00c82ad09d2)) (q (w 0x1bdc3374037806a 0x154055843d0ce2 0x1dd404880090aba 0x27d40fd84f10c26) (w 0x22b44c482e1014a 0xdc18188ab002a 0x8c0c582ad09d2 0x8e0028019006a))) (q (q (w 0x62009c0a90025 0x155c0094035860e 0xab4288842d0682 0x6401a86770027) (w 0x8c1b2836304a6 0x8c1a58928806b 0x8401cc301006f 0xe201fc0350452)) (q (w 0x9c01a82290ab2 0x9d44c04027807e 0xe61a782ad060e 0x8c1b2836304a6) (w 0xda013c0270032 0x9e180802707c2 0x94c00c803f0071 0xde011836506c6)))) (q (q (q (w 0xd941b1801d04a5 0x9c01b80190046 0xd8c12980190072 0xa200ec02306ca) (w 0xb9c10b86810672 0x20c00486610126 0xab4274806f00fa 0x9e176801d0032)) (q (w 0x4244de82df0101 0xde00e86688053 0x1442e880290011 0xc1c04c803703c2) (w 0xd941b182530032 0xa601a851b0046 0xfe247848b0e15 0x10642080410ba9))) (q (q (w 0x1c84031824f0011 0x78418382ad0cc2 0x13c4016861c8087 0xe74352833909ae) (w 0x94c021818b0696 0x54011836506c6 0x19cc01b81a10032 0x2f401f805a805b)) (q (w 0x9c4c084cd0cfe 0xab40d083391252 0xd941b182530696 0xc1c0c5801d0046) (w 0x57c337401d8032 0x62c05284f10c2a 0x7400a885f044e 0x4c0148035005a))))) (q (q (q (w 0xd941b18253060e 0x27d2009c0190046 0x19cc020801510be 0x94c00c801307ba) (w 0xa4011836506c6 0xd8c12980190072 0x19e4009c02306ca 0x13541ae86ca803b)) (q (w 0x72011c67b0d12 0x18742f0858706ba 0x1a5a013c01d0c9a 0x17844f0801306ba) (w 0x1a5c26a84ef0c3a 0x8c36180270026 0x22ec02e40238026 0x8b433240278cee))) (q (w 0x1e4431585c3057e 0x1dc0a783db004e 0x19a443b80210ab2 0x19ac011801d0d86) (w 0x7fc24881588047 0x1202013c611088a 0x1ac22689fb0096 0x298aba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,52),(3,116558232870965),(5,139102516093015),(6,7969961830874493288580),(7,120),(8,69827377627189),(9,17114521721),(10,15369674953),(11,9408924972111030304968),(12,17114497145),(13,208915598770229),(14,14429438073),(16,131954818097257),(17,968390481539964981),(19,945824577873379274534167183401),(20,631425591254555267487008620584),(21,126451958226985),(23,9799016488),(24,14295007304),(25,1026938377013362809),(29,16980295801),(30,132506789158952),(34,968387732828618887),(40,13490004008),(42,1098995421161267333),(43,34897589212001704645225126876896920219632198557752),(44,4685932409718678536245),(48,14093884498192559169583),(53,16174686248),(56,132506789404712),(58,128108608430120),(60,8376949640860924514815124446044242),(68,544991085953720361),(70,9150666052579048063017),(71,210015244697659),(74,8560257634635324358696),(75,1148544363044741160),(76,972895731307307048),(87,117661972242536),(89,12544177830023414620213),(161,186922815889428),(163,16913170525),(167,1736797),(179,314472437348872306549546721300),(189,418877650191630380),(203,1044931881580167208),(204,229256698241077),(206,139652339015799),(236,762589200153362521102720598022),(249,1040449724912550020),(257,66527433515093),(259,4686036006804967374901),(275,16911933493),(280,1040449725718405255),(281,1071983720276877513),(308,13134545706772720951337),(325,1130522268155822230),(340,945889557857643573877366472783),(353,76775866316508948531298454),(365,11363446580124294914068),(369,999917878962077846),(391,572025880273657912),(407,544987237663047733),(422,16980295892),(486,563016481794490441),(487,13872496543863264813144),(517,126459139006569),(528,9445872513900345131069),(545,139652943814862),(548,2271904729128305565936462770585606),(560,13134568225872583925796),(639,13208422760010325221414),(640,9002984003701568995476),(684,126457259958377),(701,3547445),(725,17047478477),(752,3514721),(756,69827109462089),(765,139103053717710),(779,3121529),(784,109959283810345),(805,9408924972660920287408),(815,1693419987324821577),(816,1040450275608510599),(817,206716306907192),(867,14362288217),(869,545000433077960789),(870,131956831363177),(871,117661972242521),(873,12618117933655130808342),(877,3416421),(878,3416445),(887,3383679),(907,3416405),(908,572025880273813589),(912,127008023060627),(913,36573474445606290262097940),(954,3383655),(957,77380587593335931865440432),(968,208915733127221),(970,14295408774),(1000,131956697178221),(1034,108312969494662),(1041,69827377692725),(1065,139653412757623),(1083,125357748330601),(1106,70125667490469417988456581),(1109,1040453574143418569),(1117,17247993968),(1153,1720444885033402455),(1154,8523395679932774531204),(1161,207264250822744),(1191,9076770979996407218326),(1214,9076770979996205965462),(1240,193520221225047),(1246,120960574890117),(1266,193522570068056),(1292,4464643547774520590416),(1294,17046642807),(1295,4612231011163213332540),(1299,12987079835627641561168),(1300,12987079847172782088265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x19b2016c4eb0ce1 0xec33b401d803a 0xde0cc8614806b 0x111c06f84ff0a79) (w 0x2540f381f28073 0xee03a82150462 0x2862014c0290cf1 0x192c00b828710ee)) (q (w 0xb4c038806b0cf2 0x5e00784d905ee 0x136433480210799 0x5e19c8017001e) (w 0x1f4400d8617079d 0x1d401486730062 0x5c114801500a2 0x3c00584d905ee))) (q (q (w 0x74007800b0cee 0xbdc4114017801e 0x2c33b8017001e 0x86336801b801e) (w 0xa633483011045 0x65a01fc017001e 0x1c4035802f102a 0x17a44be86730122)) (q (w 0x132416682cb0bf6 0xb43ca86770cd2 0x8418382ad0132 0x5c1cc800f007e) (w 0x5c01d866c802f 0x2cc29240178036 0x5c00c86788037 0xe0402b4021801e)))) (q (q (q (w 0xcc33481471452 0x1b7437785e10cd6 0x13cc30a86130c3a 0x3c3678019033a) (w 0x5c33b802106aa 0xbe00b866a805b 0xcc438b86dd0035 0x289c11586688037)) (q (w 0xb4198801b0bb6 0x5c36786770a0e 0x80c1cc802100b2 0xbc000800f005e) (w 0xb6187800e8003 0xaa401284690891 0x1b4c513890300c2 0x6c2e685db0c6e))) (q (q (w 0x19dc2838147005a 0x3c05783550d9e 0xd343358059054a 0xe6400082290037) (w 0x63368021002e 0xd740a780770e45 0x25412381cd050e 0x1d410a866b003a)) (q (w 0xb4c011830b00a2 0x600780170002 0x178417c83391361 0x19a4007865f0c3a) (w 0xd400780010ab2 0xd5c50f4017801e 0x89c010c00f0d8e 0x54007800b0816))))) (q (q (q (q (w 0x3c01a80170002 0x25c33c400b8cda 0x5e00780010016 0x198a012c0010ce1) (w 0x184c292814302e2 0xa9403c86250b7e 0x9433580af028e 0x2c00782f706aa)) (q (w 0xd400b85070a36 0x32005c66d001e 0x19ac15684c900aa 0xc2c028835d0d96) (w 0x4c33c800110a6 0x244a00bc00f0016 0xb2c277835d064e 0x26426483010f2a))) (q (q (w 0x8c3348307055a 0x19e40008853002e 0x5e007800b0026 0xab401e88a50019) (w 0xa1c103866b0ce6 0x144008835d0e32 0x2c00986790616 0x19dc0008671001e)) (q (w 0x5c33b8029002e 0x3c00580130cf2 0x22ec21e877a801b 0xd7441181670cee) (w 0x19ac17e8077029e 0x102c366803100d6 0xee41de83c90786 0x4c33c8853001a)))) (q (q (q (w 0x4338800f0016 0x90413c84428003 0x85445581e7137a 0x3602681f28017) (w 0x54003c0070145 0x461858093008e 0x73400bc2690cdd 0x9618580010a02)) (q (w 0x105433b88bb0841 0x2f4230879103b2 0x3c000818b0cde 0x253c24f802500de) (w 0x185436e86db0af6 0x44145801f0c3e 0x184c3ba86ef0072 0x2874000818b09e2))) (q (q (w 0x24c171834b0026 0x1c007830b042e 0x11941858093008e 0x19c400782d3003a) (w 0x19c400b8000800f 0x1c0468245039a 0x13b402382170022 0x13c430a86db0616)) (q (w 0x40c58013143a 0xd741974007801e 0x62c00a80118cd6 0x140200ac00f0002) (w 0x19dc33584c90f2a 0x9a40e687910112 0x1b6c18580150cde 0x287427886150dba)))))) (q (q (q (q (w 0x3c000818b0026 0x19c400782d3003a 0x8cc0fc4007800e 0xb0c2d58281008a) (w 0xc0498231120a 0xe10a84eb0616 0x2c000818b0021 0xc00687210012)) (q (w 0x3c009830b000e 0x1e00782d3003a 0x2e00780010056 0x3412281e90cdd) (w 0x1c8410a80030012 0xee418580130016 0x3c000800707ae 0xb2c03782da8007))) (q (q (w 0x13244f2832702f6 0x19e4000818b055a 0x3a003c00f0026 0x1a004c0030046) (w 0x23c01c8009060e 0x19dc180802706ba 0x1bbc3ba861f0af6 0x13c430e85e10c26)) (q (w 0x19e4000818b143a 0xc334800f0026 0xdc27840078ce2 0x19e4003800b943a) (w 0x3c000818b0026 0xb2c19389e4800f 0xab426486610f2a 0x19dc1808009060e)))) (q (q (w 0x2874278861d0bc2 0x19e400380010316 0xc334800f0026 0x40c5800a800f) (w 0x1c00780130cf2 0x3c00080030c42 0x1e00780350007 0x19b400381a10041)) (q (w 0xf8401840078006 0x4007800707ae 0x2e001866c8013 0x1c1e583e10035) (w 0xc00780090002 0x2400c86790016 0x5001e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h32 h58 h64 h80 h91 h92
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u8 := (R (R (R Z3902 u27 27) u72 72) u91 91)
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u48 := (R (R (R Z4056 u27 27) u91 91) u112 112)
  have good : Claims4 f s2570541 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1773,Z2689,Z3817⟩,⟨(R u76 Z499 76),(R u101 Z1998 101),Z2907,Z4107⟩,⟨Z1015,(R u48 Z2240 48),(R Z3103 u92 92),Z1015⟩,⟨(R Z1336 u92 92),Z2541,Z3458,(R Z1336 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1812 u97 97),Z2770,Z3866⟩,⟨(R u80 (R u76 Z609 76) 80),(R (R Z2061 u72 72) u112 112),(R u121 Z2931 121),Z4131⟩,⟨(R u21 Z1080 21),(R u101 Z2316 101),(R (R Z3179 u58 58) u64 64),(R u21 Z1080 21)⟩,⟨(R u14 Z1519 14),Z2618,Z3620,(R u14 Z1519 14)⟩⟩,⟨⟨(R u8 Z153 8),Z1866,Z2813,(R (R Z4018 u27 27) u91 91)⟩,⟨Z903,Z2150,(R u121 Z2974 121),Z4167⟩,⟨(R u85 Z1166 85),Z2372,(R Z3235 u64 64),(R u85 Z1166 85)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z2651,Z3708,(R u96 (R u80 Z1642 80) 96)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),(R u101 Z1936 101),(R Z2855 u117 117),Z4046⟩,⟨Z946,Z2217,(R u121 Z3026 121),Z946⟩,⟨(R u96 Z1223 96),Z2399,(R u96 Z3303 96),(R u96 Z1223 96)⟩,⟨Z1749,Z2667,Z3762,Z1749⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1785,Z2693,Z3827⟩,⟨(R Z510 u78 78),(R u48 Z2016 48),Z2911,Z4113⟩,⟨Z1031,Z2257,(R u57 Z3111 57),Z1031⟩,⟨(R Z1340 u92 92),(R Z2567 u58 58),Z3515,(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1818,Z2791,Z3875⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u57 Z2074 57),(R u121 Z2935 121),Z4145⟩,⟨(R u85 Z1108 85),(R u48 Z2330 48),Z3198,(R u85 Z1108 85)⟩,⟨Z1533,Z2636,Z3644,Z1533⟩⟩,⟨⟨Z177,Z1870,(R Z2829 u53 53),Z4026⟩,⟨Z922,Z2165,(R u121 Z2978 121),Z922⟩,⟨(R u85 Z1171 85),(R (R Z2381 u78 78) u112 112),Z3259,(R u85 Z1171 85)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z2655,Z3715,(R u96 (R u80 Z1652 80) 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1941 101),Z2865,(R (R Z4053 u27 27) u91 91)⟩,⟨Z969,Z2221,(R u121 Z3037 121),Z969⟩,⟨(R u121 Z1268 121),(R (R Z2432 u79 79) u112 112),Z3317,(R u121 Z1268 121)⟩,⟨Z1754,Z2677,Z3776,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1797,Z2697,Z3854⟩,⟨(R u76 Z542 76),(R u48 Z2025 48),(R u57 Z2923 57),Z4120⟩,⟨(R Z1039 u92 92),(R u76 Z2264 76),(R u121 Z3132 121),(R Z1039 u92 92)⟩,⟨(R u85 Z1475 85),Z2588,Z3525,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1842,Z2796,Z3879⟩,⟨(R (R u14 Z694 14) u16 16),(R u121 Z2100 121),(R u121 Z2939 121),Z4151⟩,⟨Z1128,(R u48 Z2341 48),Z3206,Z1128⟩,⟨Z1544,Z2643,Z3654,Z1544⟩⟩,⟨⟨(R u76 Z187 76),(R u101 Z1895 101),Z2839,Z4032⟩,⟨Z926,Z2169,(R u121 Z2982 121),Z926⟩,⟨(R u8 Z1192 8),(R u48 (R u15 Z2386 15) 48),Z3263,(R u8 Z1192 8)⟩,⟨Z1724,Z2659,Z3721,Z1724⟩⟩,⟨⟨Z469,(R u37 Z1961 37),(R Z2885 u64 64),(R (R Z4058 u27 27) u91 91)⟩,⟨(R (R Z984 u81 81) u91 91),Z2225,(R (R Z3074 u58 58) u64 64),(R (R Z984 u81 81) u91 91)⟩,⟨Z1300,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3327,Z1300⟩,⟨Z1758,Z2681,Z3783,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1801,Z2765,Z3861⟩,⟨(R u80 (R u76 Z596 76) 80),(R u48 (R u8 Z2031 8) 48),(R u57 Z2927 57),Z4125⟩,⟨(R u85 Z1060 85),Z2299,(R u121 Z3144 121),(R u85 Z1060 85)⟩,⟨Z1507,Z2594,Z3569,Z1507⟩⟩,⟨⟨Z139,Z1854,(R Z2803 u117 117),Z3883⟩,⟨Z894,(R Z2138 u58 58),(R u121 Z2943 121),Z4163⟩,⟨(R u21 Z1142 21),(R u48 (R u14 Z2345 14) 48),Z3210,(R u21 Z1142 21)⟩,⟨(R u96 Z1583 96),Z2647,Z3665,(R u96 Z1583 96)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R u37 Z1911 37),Z2849,Z4039⟩,⟨(R Z932 u81 81),Z2193,(R u57 Z3002 57),(R Z932 u81 81)⟩,⟨Z1215,(R u48 Z2390 48),Z3295,Z1215⟩,⟨Z1729,Z2663,Z3758,Z1729⟩⟩,⟨⟨Z479,(R u101 Z1986 101),Z2892,(R (R Z4064 u27 27) u91 91)⟩,⟨Z990,Z2231,Z3099,Z990⟩,⟨(R Z1313 u58 58),Z2488,Z3337,(R Z1313 u58 58)⟩,⟨(R Z1763 u97 97),Z2685,Z3789,(R Z1763 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1774,Z2690,Z3821⟩,⟨(R u76 Z500 76),(R u101 Z1999 101),Z2908,Z4110⟩,⟨Z1016,Z2251,(R Z3104 u92 92),Z1016⟩,⟨(R Z1337 u92 92),(R Z2562 u58 58),Z3491,(R Z1337 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1813 u97 97),(R Z2776 u53 53),Z3868⟩,⟨(R (R u76 Z615 76) u92 92),Z2064,(R u121 Z2932 121),Z4132⟩,⟨(R u21 Z1085 21),(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64),(R u21 Z1085 21)⟩,⟨(R u14 Z1520 14),Z2626,Z3632,(R u14 Z1520 14)⟩⟩,⟨⟨(R u8 Z160 8),Z1867,Z2814,Z4022⟩,⟨(R Z904 u17 17),Z2154,(R u121 Z2975 121),(R Z904 u17 17)⟩,⟨(R u85 Z1168 85),(R (R Z2377 u78 78) u112 112),(R Z3236 u64 64),(R u85 Z1168 85)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z2652,Z3710,(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R u101 Z1937 101),(R Z2856 u117 117),Z4047⟩,⟨(R (R Z957 u17 17) u27 27),Z2218,(R u121 Z3027 121),(R (R Z957 u17 17) u27 27)⟩,⟨(R u96 Z1226 96),Z2420,(R u96 Z3305 96),(R u96 Z1226 96)⟩,⟨Z1750,Z2674,Z3763,Z1750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1787 u33 33),Z2694,Z3829⟩,⟨Z512,(R u48 Z2019 48),(R u57 Z2919 57),Z4114⟩,⟨(R Z1036 u92 92),(R u76 Z2258 76),(R u57 Z3112 57),(R Z1036 u92 92)⟩,⟨Z1409,Z2580,Z3517,Z1409⟩⟩,⟨⟨(R u65 Z117 65),Z1824,Z2792,Z3876⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u57 Z2080 57),(R u121 Z2936 121),Z4146⟩,⟨(R u85 Z1109 85),(R u48 Z2332 48),Z3199,(R u85 Z1109 85)⟩,⟨(R u96 Z1537 96),Z2639,Z3645,(R u96 Z1537 96)⟩⟩,⟨⟨(R u76 Z181 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2830 u53 53),Z4027⟩,⟨Z923,Z2166,(R u121 Z2979 121),Z923⟩,⟨Z1180,Z2382,Z3260,Z1180⟩,⟨(R u96 (R Z1654 u92 92) 96),Z2656,Z3716,(R u96 (R Z1654 u92 92) 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1957,(R Z2880 u64 64),(R (R Z4054 u27 27) u91 91)⟩,⟨Z972,Z2222,(R u121 Z3039 121),Z972⟩,⟨(R u121 Z1271 121),(R u48 Z2437 48),Z3318,(R u121 Z1271 121)⟩,⟨Z1755,Z2678,Z3778,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1798,Z2699,Z3858⟩,⟨(R u76 Z547 76),(R u48 (R u8 Z2026 8) 48),(R u57 Z2924 57),Z4121⟩,⟨(R Z1040 u92 92),(R u76 Z2265 76),(R u121 Z3137 121),(R Z1040 u92 92)⟩,⟨Z1496,Z2589,Z3564,Z1496⟩⟩,⟨⟨(R u65 Z128 65),Z1843,Z2797,Z3880⟩,⟨(R (R u14 Z697 14) u16 16),(R u121 Z2102 121),(R u121 Z2940 121),Z4152⟩,⟨Z1129,(R u48 (R u14 Z2342 14) 48),Z3207,Z1129⟩,⟨Z1553,Z2644,Z3656,Z1553⟩⟩,⟨⟨(R Z190 u72 72),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2840,Z4033⟩,⟨Z927,Z2170,Z2999,Z927⟩,⟨(R u8 Z1198 8),(R u48 Z2387 48),Z3291,(R u8 Z1198 8)⟩,⟨Z1726,Z2660,Z3722,Z1726⟩⟩,⟨⟨(R u14 Z476 14),(R u37 Z1970 37),Z2886,(R (R Z4061 u27 27) u91 91)⟩,⟨(R (R Z986 u81 81) u91 91),Z2226,(R (R Z3075 u58 58) u64 64),(R (R Z986 u81 81) u91 91)⟩,⟨(R Z1310 u58 58),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3328,(R Z1310 u58 58)⟩,⟨(R Z1760 u97 97),Z2682,Z3784,(R Z1760 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1808,Z2766,Z3862⟩,⟨(R u80 (R u76 Z598 76) 80),Z2043,(R u57 Z2928 57),Z4126⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3158,(R u85 Z1062 85)⟩,⟨(R u14 Z1510 14),Z2600,Z3570,(R u14 Z1510 14)⟩⟩,⟨⟨Z141,Z1856,(R Z2804 u117 117),Z3884⟩,⟨Z897,(R Z2140 u58 58),(R u121 Z2944 121),Z4164⟩,⟨(R u21 Z1144 21),Z2346,Z3211,(R u21 Z1144 21)⟩,⟨(R u96 Z1588 96),Z2648,Z3668,(R u96 Z1588 96)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R u101 Z1932 101),Z2850,Z4040⟩,⟨(R Z934 u81 81),Z2194,(R u57 Z3010 57),(R Z934 u81 81)⟩,⟨(R u96 Z1217 96),(R u48 (R u15 Z2391 15) 48),(R u96 Z3297 96),(R u96 Z1217 96)⟩,⟨Z1732,Z2664,Z3759,Z1732⟩⟩,⟨⟨(R u76 Z488 76),(R u101 Z1987 101),Z2898,Z4103⟩,⟨Z992,(R u48 Z2234 48),(R Z3100 u92 92),Z992⟩,⟨(R Z1314 u58 58),(R u57 Z2490 57),Z3339,(R Z1314 u58 58)⟩,⟨Z1765,Z2686,Z3791,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1775,Z2691,Z3825⟩,⟨(R u76 Z501 76),(R u101 Z2000 101),Z2909,Z4111⟩,⟨Z1018,Z2252,Z3105,Z1018⟩,⟨(R Z1338 u92 92),(R Z2563 u58 58),Z3501,(R Z1338 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1814 u97 97),(R Z2777 u53 53),Z3873⟩,⟨(R u15 (R u14 Z621 14) 15),(R u57 Z2067 57),(R u121 Z2933 121),Z4141⟩,⟨(R u85 Z1106 85),Z2325,(R (R Z3181 u58 58) u64 64),(R u85 Z1106 85)⟩,⟨(R u96 Z1527 96),Z2627,Z3635,(R u96 Z1527 96)⟩⟩,⟨⟨(R u76 Z175 76),Z1868,Z2823,Z4023⟩,⟨Z920,Z2161,(R u121 Z2976 121),Z920⟩,⟨(R u85 Z1169 85),(R (R Z2378 u78 78) u112 112),Z3257,(R u85 Z1169 85)⟩,⟨(R u96 Z1647 96),Z2653,Z3712,(R u96 Z1647 96)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1939 101),Z2859,Z4048⟩,⟨(R (R Z962 u17 17) u27 27),Z2219,(R u121 Z3028 121),(R (R Z962 u17 17) u27 27)⟩,⟨(R u57 Z1242 57),Z2425,(R u96 Z3308 96),(R u57 Z1242 57)⟩,⟨Z1752,Z2675,Z3764,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1788 u33 33),Z2695,Z3830⟩,⟨(R u15 Z525 15),(R u48 (R u8 Z2020 8) 48),(R u57 Z2921 57),Z4116⟩,⟨(R Z1037 u92 92),(R u76 Z2259 76),(R u57 Z3117 57),(R Z1037 u92 92)⟩,⟨(R (R (R Z1415 u12 12) u27 27) u32 32),Z2583,Z3521,(R (R (R Z1415 u12 12) u27 27) u32 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1830,Z2793,Z3877⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u121 Z2093 121),(R u121 Z2937 121),Z4147⟩,⟨(R u85 Z1111 85),(R u48 (R u14 Z2333 14) 48),Z3204,(R u85 Z1111 85)⟩,⟨(R u96 Z1539 96),Z2641,Z3651,(R u96 Z1539 96)⟩⟩,⟨⟨(R u76 Z182 76),(R u101 Z1889 101),Z2837,Z4030⟩,⟨Z924,Z2167,(R u121 Z2980 121),Z924⟩,⟨Z1182,(R u48 Z2383 48),Z3261,Z1182⟩,⟨Z1712,Z2657,Z3718,Z1712⟩⟩,⟨⟨Z455,Z1958,(R Z2881 u64 64),(R (R Z4055 u27 27) u91 91)⟩,⟨Z981,Z2223,Z3052,Z981⟩,⟨Z1288,(R (R u48 Z2456 48) u64 64),Z3321,Z1288⟩,⟨Z1756,Z2679,Z3780,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1799,Z2753,Z3859⟩,⟨(R (R Z564 u79 79) u91 91),(R u48 Z2028 48),(R u57 Z2925 57),Z4122⟩,⟨(R Z1041 u92 92),(R u76 Z2269 76),(R u121 Z3138 121),(R Z1041 u92 92)⟩,⟨Z1500,Z2591,Z3566,Z1500⟩⟩,⟨⟨(R u65 Z129 65),Z1844,(R Z2801 u117 117),Z3881⟩,⟨(R u15 Z736 15),(R u121 Z2106 121),(R u121 Z2941 121),Z4153⟩,⟨(R u21 Z1130 21),(R u48 Z2343 48),Z3208,(R u21 Z1130 21)⟩,⟨(R u15 Z1569 15),Z2645,Z3658,(R u15 Z1569 15)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u37 Z1907 37),Z2841,(R (R Z4034 u27 27) u91 91)⟩,⟨Z929,Z2191,(R u57 Z3000 57),Z929⟩,⟨(R u8 Z1201 8),(R u48 Z2388 48),Z3292,(R u8 Z1201 8)⟩,⟨Z1727,Z2661,Z3735,Z1727⟩⟩,⟨⟨(R u14 Z477 14),(R u37 Z1972 37),Z2889,(R (R Z4062 u27 27) u91 91)⟩,⟨(R (R Z988 u81 81) u91 91),(R u48 Z2228 48),(R Z3076 u58 58),(R (R Z988 u81 81) u91 91)⟩,⟨(R Z1311 u58 58),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3331,(R Z1311 u58 58)⟩,⟨(R Z1761 u97 97),Z2683,Z3786,(R Z1761 u97 97)⟩⟩⟩,⟨⟨⟨Z87,Z1809,Z2767,Z3863⟩,⟨(R u80 (R u76 Z602 76) 80),Z2049,(R (R u57 Z2929 57) u58 58),Z4129⟩,⟨(R u85 Z1066 85),(R u101 Z2311 101),Z3166,(R u85 Z1066 85)⟩,⟨(R u14 Z1517 14),Z2615,Z3587,(R u14 Z1517 14)⟩⟩,⟨⟨(R u8 Z147 8),Z1861,Z2806,Z3885⟩,⟨Z898,(R Z2141 u58 58),(R u121 Z2945 121),Z4165⟩,⟨(R u85 Z1156 85),(R u14 Z2348 14),(R Z3232 u64 64),(R u85 Z1156 85)⟩,⟨(R (R Z1605 u79 79) u91 91),Z2649,Z3670,(R (R Z1605 u79 79) u91 91)⟩⟩,⟨⟨Z345,(R u101 Z1933 101),Z2852,Z4042⟩,⟨Z936,Z2195,(R u57 Z3011 57),Z936⟩,⟨(R u96 Z1219 96),(R u48 (R u15 Z2392 15) 48),(R u96 Z3299 96),(R u96 Z1219 96)⟩,⟨(R Z1734 u33 33),Z2665,Z3760,(R Z1734 u33 33)⟩⟩,⟨⟨(R u76 Z489 76),(R u101 Z1995 101),Z2900,Z4104⟩,⟨Z1011,(R u48 Z2235 48),(R Z3101 u92 92),Z1011⟩,⟨Z1331,(R u121 Z2516 121),Z3341,Z1331⟩,⟨Z1770,Z2687,Z3810,Z1770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1782,Z2692,Z3826⟩,⟨Z505,Z2011,Z2910,Z4112⟩,⟨Z1019,(R u76 Z2253 76),(R u57 Z3106 57),Z1019⟩,⟨Z1339,(R Z2565 u58 58),Z3512,Z1339⟩⟩,⟨⟨(R u1 Z104 1),(R Z1817 u97 97),Z2790,Z3874⟩,⟨(R u15 (R u14 Z622 14) 15),(R u57 Z2070 57),(R u121 Z2934 121),Z4144⟩,⟨(R u85 Z1107 85),Z2329,(R (R Z3184 u58 58) u64 64),(R u85 Z1107 85)⟩,⟨(R u96 Z1530 96),Z2630,Z3641,(R u96 Z1530 96)⟩⟩,⟨⟨(R u76 Z176 76),Z1869,Z2824,Z4024⟩,⟨Z921,Z2164,(R u121 Z2977 121),Z921⟩,⟨(R u85 Z1170 85),(R (R Z2379 u78 78) u112 112),Z3258,(R u85 Z1170 85)⟩,⟨(R u96 (R u80 Z1648 80) 96),Z2654,Z3713,(R u96 (R u80 Z1648 80) 96)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1940 101),Z2862,Z4049⟩,⟨Z968,Z2220,(R u121 Z3036 121),Z968⟩,⟨(R u57 Z1245 57),(R (R Z2430 u79 79) u112 112),(R Z3311 u112 112),(R u57 Z1245 57)⟩,⟨Z1753,Z2676,Z3775,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1796,Z2696,Z3835⟩,⟨(R u15 Z530 15),(R u48 Z2022 48),(R u57 Z2922 57),Z4117⟩,⟨Z1038,Z2263,(R u57 Z3118 57),Z1038⟩,⟨(R u21 Z1449 21),Z2586,Z3524,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1839,Z2794,Z3878⟩,⟨(R u14 Z688 14),(R u121 Z2096 121),(R u121 Z2938 121),Z4150⟩,⟨(R u85 Z1112 85),Z2335,Z3205,(R u85 Z1112 85)⟩,⟨(R u96 Z1541 96),Z2642,Z3653,(R u96 Z1541 96)⟩⟩,⟨⟨Z183,(R u101 Z1891 101),Z2838,Z4031⟩,⟨Z925,Z2168,(R u121 Z2981 121),Z925⟩,⟨Z1189,(R u48 Z2385 48),Z3262,Z1189⟩,⟨Z1723,Z2658,Z3719,Z1723⟩⟩,⟨⟨Z459,(R u37 Z1959 37),(R Z2884 u64 64),(R (R Z4057 u27 27) u91 91)⟩,⟨(R (R Z983 u81 81) u91 91),(R u48 Z2224 48),(R (R Z3073 u58 58) u64 64),(R (R Z983 u81 81) u91 91)⟩,⟨Z1296,(R u48 (R Z2457 u16 16) 48),Z3322,Z1296⟩,⟨Z1757,Z2680,Z3782,Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1800,Z2764,Z3860⟩,⟨(R u80 (R u76 Z592 76) 80),(R u48 (R u8 Z2029 8) 48),(R u57 Z2926 57),Z4123⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2270 u112 112),(R u121 Z3143 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u14 Z1506 14),Z2592,Z3568,(R u14 Z1506 14)⟩⟩,⟨⟨(R u65 Z130 65),Z1850,(R Z2802 u117 117),Z3882⟩,⟨Z883,Z2117,(R u121 Z2942 121),Z4162⟩,⟨(R u21 Z1133 21),(R u48 (R u14 Z2344 14) 48),Z3209,(R u21 Z1133 21)⟩,⟨(R u15 Z1573 15),Z2646,Z3663,(R u15 Z1573 15)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R u37 Z1908 37),Z2842,Z4038⟩,⟨(R Z930 u81 81),Z2192,(R u57 Z3001 57),(R Z930 u81 81)⟩,⟨(R u96 Z1213 96),(R u48 (R u15 Z2389 15) 48),(R u96 Z3294 96),(R u96 Z1213 96)⟩,⟨Z1728,Z2662,Z3756,Z1728⟩⟩,⟨⟨(R u14 Z478 14),(R u101 Z1985 101),Z2891,(R (R Z4063 u27 27) u91 91)⟩,⟨Z989,(R u48 Z2229 48),(R (R Z3078 u58 58) u64 64),Z989⟩,⟨(R Z1312 u58 58),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3333,(R Z1312 u58 58)⟩,⟨(R Z1762 u97 97),Z2684,Z3787,(R Z1762 u97 97)⟩⟩⟩,⟨⟨⟨Z88,Z1811,Z2768,Z3864⟩,⟨(R u80 (R u76 Z604 76) 80),(R (R Z2059 u72 72) u112 112),(R u121 Z2930 121),Z4130⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2313 101),Z3178,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1518,Z2616,Z3613,Z1518⟩⟩,⟨⟨Z151,Z1865,Z2811,Z4017⟩,⟨Z901,(R Z2143 u58 58),(R u121 Z2973 121),Z4166⟩,⟨(R u85 Z1159 85),Z2361,(R Z3234 u64 64),(R u85 Z1159 85)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z2650,Z3707,(R u96 (R u80 Z1635 80) 96)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R u101 Z1934 101),(R Z2853 u117 117),Z4043⟩,⟨Z943,Z2214,(R u57 Z3013 57),Z943⟩,⟨Z1221,Z2394,Z3301,Z1221⟩,⟨(R Z1735 u33 33),Z2666,Z3761,(R Z1735 u33 33)⟩⟩,⟨⟨Z495,(R u101 Z1996 101),Z2906,Z4106⟩,⟨Z1013,Z2237,(R Z3102 u92 92),Z1013⟩,⟨(R Z1335 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3399,(R Z1335 u92 92)⟩,⟨Z1771,Z2688,Z3816,Z1771⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
