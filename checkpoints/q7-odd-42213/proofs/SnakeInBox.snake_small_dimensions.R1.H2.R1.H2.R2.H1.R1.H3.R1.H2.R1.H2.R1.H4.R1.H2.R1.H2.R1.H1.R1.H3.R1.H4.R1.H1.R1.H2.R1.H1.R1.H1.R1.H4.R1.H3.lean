import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1865179 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16040960233) (lf 141838207991812) (lf 141838207991812)) (node (lf 16376045716) (lf 2089087) (lf 16376045716) (lf 16376045716)) (node (lf 15101206733) (lf 3342703) (lf 15101206733) (lf 15101206733)) (node (lf 8265136760400524181660) (lf 136351522422836) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 14295670933) (lf 8389599349) (lf 14295670933) (lf 14295670933)) (node (lf 139101174472861) (lf 3350935) (lf 139101174472861) (lf 139101174472861)) (node (lf 103367511432038939215151174) (lf 3506557) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 106390194929469984315408416) (lf 117661971955796) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 88521223397525) (lf 2023543) (lf 88521223397525) (lf 88521223397525)) (node (lf 125358017413317) (lf 3490121) (lf 125358017413317) (lf 125358017413317)) (node (lf 136904298930391) (lf 98966650126366) (lf 136904298930391) (lf 136904298930391)) (lf 108203214755541699262988326)) (node (node (lf 11812544648) (lf 1121531563521933528) (lf 11812544648) (lf 11812544648)) (node (lf 5436448837) (lf 3490139) (lf 5436448837) (lf 5436448837)) (node (lf 1810525) (lf 98967321215016) (lf 1810525) (lf 1810525)) (lf 15638241449))) (node (node (node (lf 4764917767) (lf 958547) (lf 4764917767) (lf 4764917767)) (node (lf 11437512784544167936022) (lf 70927023841401) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14698586323) (lf 3473779) (lf 14698586323) (lf 14698586323)) (node (lf 53332690001951) (lf 116561118134336) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 5838725143) (lf 7852564565) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 3227925) (lf 8523341855) (lf 8523341855)) (node (lf 9076798002144061571270) (lf 3441023) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1013430876934635680) (lf 136353804124246) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 53330676293661) (lf 991351) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661570236615) (lf 3342673) (lf 117661570236615) (lf 117661570236615)) (node (lf 136904298930389) (lf 1376296) (lf 136904298930389) (lf 136904298930389)) (lf 57731273498697)) (node (node (lf 163831125229612) (lf 136905574121688) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436465223) (lf 3490145) (lf 5436465223) (lf 5436465223)) (node (lf 68725987057749) (lf 125355600674856) (lf 68725987057749) (lf 68725987057749)) (lf 15638012073))) (node (node (node (lf 1543675923) (lf 679987) (lf 1543675923) (lf 1543675923)) (node (lf 532521) (lf 70926889394241) (lf 532521) (lf 532521)) (node (lf 102762974726248130400632900) (lf 3424633) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 123710025195679) (lf 126456722931776) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 14563844233) (lf 16712114405) (lf 14563844233) (lf 14563844233)) (node (lf 106115624304800) (lf 3244331) (lf 106115624304800) (lf 106115624304800)) (node (lf 53332287348821) (lf 1277980) (lf 53332287348821) (lf 53332287348821)) (node (lf 107598678076773038304280644) (lf 139653010145376) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 15100813471) (lf 974935) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 3473749) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904298930377) (lf 1736788) (lf 136904298930377) (lf 136904298930377)) (lf 57731273269289)) (node (node (lf 417811) (lf 16980599003) (lf 417811) (lf 417811)) (node (lf 14966989007) (lf 3375461) (lf 14966989007) (lf 14966989007)) (node (lf 68725718556701) (lf 139649252048936) (lf 68725718556701) (lf 68725718556701)) (lf 16980484325))) (node (node (node (lf 46732801187861) (lf 2007251) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228358203) (lf 3227907) (lf 4228358203) (lf 4228358203)) (node (lf 102762974726248130400518164) (lf 3375485) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140202699612375) (lf 123158724870216) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 118757994430600) (lf 16980549845) (lf 118757994430600) (lf 118757994430600)) (node (lf 46734412161093) (lf 3473719) (lf 46734412161093) (lf 46734412161093)) (node (lf 66526963769431) (lf 126454307012636) (lf 66526963769431) (lf 66526963769431)) (node (lf 134156258181349) (lf 138553901154406) (lf 134156258181349) (lf 134156258181349))) (node (node (lf 15101075617) (lf 17114783975) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443753096) (lf 3424599) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150593986187843240136) (lf 1884262) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 16712016103)) (node (node (lf 93091568025196665124454420) (lf 114852675792889672658288700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750412361) (lf 3359079) (lf 53331750412361) (lf 53331750412361)) (node (lf 139103053766813) (lf 117659824472116) (lf 139103053766813) (lf 139103053766813)) (lf 69826438291535)))) (node (node (node (node (lf 1409359877) (lf 15906709713) (lf 1409359877) (lf 1409359877)) (node (lf 134153036538004) (lf 115457138711704186634747998) (lf 134153036538004) (lf 134153036538004)) (node (lf 15101206729) (lf 3482023) (lf 15101206729) (lf 15101206729)) (node (lf 9298154428528259072156) (lf 138550545711156) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 116560313417877) (lf 8121131093) (lf 116560313417877) (lf 116560313417877)) (node (lf 139100905971869) (lf 3416479) (lf 139100905971869) (lf 139100905971869)) (node (lf 103367511432038939215151126) (lf 3359103) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1013431976714764496) (lf 126458065109076) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86441664369572614550798358) (lf 8523817079) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47834058006599) (lf 3244363) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101272279) (lf 116558836432926) (lf 15101272279) (lf 15101272279)) (lf 135255904026855)) (node (node (lf 15570698409) (lf 136905708437736) (lf 15570698409) (lf 15570698409)) (node (lf 14832771277) (lf 3318163) (lf 14832771277) (lf 14832771277)) (node (lf 53332555817045) (lf 105564391079976) (lf 53332555817045) (lf 53332555817045)) (lf 136904835899561))) (node (node (node (lf 1122313) (lf 974931) (lf 1122313) (lf 1122313)) (node (lf 532533) (lf 70927023841377) (lf 532533) (lf 532533)) (node (lf 14698602707) (lf 3252619) (lf 14698602707) (lf 14698602707)) (node (lf 69825498701855) (lf 117660629778496) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 5838659591) (lf 7852564533) (lf 5838659591) (lf 5838659591)) (node (lf 140200686117023) (lf 3440927) (lf 140200686117023) (lf 140200686117023)) (node (lf 9076798002144061571222) (lf 3506559) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 6913040483) (lf 125359358771296) (lf 6913040483) (lf 6913040483))) (node (node (lf 53330676293649) (lf 8523800663) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457663258823) (lf 3375445) (lf 126457663258823) (lf 126457663258823)) (node (lf 15101272277) (lf 1474612) (lf 15101272277) (lf 15101272277)) (lf 57731273498665)) (node (node (lf 7315365933) (lf 2056315) (lf 7315365933) (lf 7315365933)) (node (lf 6376005711) (lf 3514795) (lf 6376005711) (lf 6376005711)) (node (lf 53332555767837) (lf 126455112319016) (lf 53332555767837) (lf 53332555767837)) (lf 136904835670185))) (node (node (node (lf 1812111379) (lf 111830139851395718072385586) (lf 1812111379) (lf 1812111379)) (node (lf 991297) (lf 70926620958785) (lf 991297) (lf 991297)) (node (lf 102762089264516544363790356) (lf 3449251) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 123710025162959) (lf 136352327729216) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 87970997764232) (lf 16712114389) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115624206496) (lf 3309867) (lf 106115624206496) (lf 106115624206496)) (node (lf 48934106603593) (lf 92369446043676) (lf 48934106603593) (lf 48934106603593)) (node (lf 107598678058756990325784612) (lf 126459138850916) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 12953329821) (lf 17114800375) (lf 12953329821) (lf 12953329821)) (node (lf 99135754527523827993837576) (lf 3490133) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15101272265) (lf 1753174) (lf 15101272265) (lf 15101272265)) (lf 66527500738633)) (node (node (lf 1482805) (lf 2072701) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 3391845) (lf 14966972615) (lf 14966972615)) (node (lf 123709890978005) (lf 105565196386356) (lf 123709890978005) (lf 123709890978005)) (lf 15906676941))) (node (node (node (lf 46732801122309) (lf 2056439) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548349) (lf 3252619) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834406084) (lf 3391869) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1843297) (lf 125357748158536) (lf 1843297) (lf 1843297))) (node (node (lf 1269787) (lf 16980549813) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 3375433) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287332425) (lf 138548935098396) (lf 53332287332425) (lf 53332287332425)) (node (lf 134155989721284) (lf 139653412798566) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 55528894308389) (lf 17114783959) (lf 55528894308389) (lf 55528894308389)) (node (lf 181425459019852) (lf 3473751) (lf 181425459019852) (lf 181425459019852)) (node (lf 104576584825608357357961242) (lf 2031736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 15638257833)) (node (node (lf 12617949332) (lf 1139548161054703836) (lf 12617949332) (lf 12617949332)) (node (lf 53331750363153) (lf 3408231) (lf 53331750363153) (lf 53331750363153)) (node (lf 123709890928845) (lf 123157382692916) (lf 123709890928845) (lf 123709890928845)) (lf 69826438291503)))) (node (node (node (node (lf 2483101701) (lf 15906709681) (lf 2483101701) (lf 2483101701)) (node (lf 417815) (lf 115457138711704186634616894) (lf 417815) (lf 417815)) (node (lf 1728595) (lf 3359091) (lf 1728595) (lf 1728595)) (node (lf 1826911) (lf 139650057355316) (lf 1826911) (lf 1826911))) (node (node (lf 1237015) (lf 8389566565) (lf 1237015) (lf 1237015)) (node (lf 138551351550108) (lf 3383707) (lf 138551351550108) (lf 138551351550108)) (node (lf 103367511405016791359471638) (lf 3383707) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1013431976714764448) (lf 136353669906516) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1318945) (lf 8121147495) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 3293515) (lf 56630687899719) (lf 56630687899719)) (node (lf 14564384969) (lf 123155906297886) (lf 14564384969) (lf 14564384969)) (lf 135255501365446)) (node (node (lf 15570641032) (lf 136905708437720) (lf 15570641032) (lf 15570641032)) (node (lf 14832738501) (lf 3375457) (lf 14832738501) (lf 14832738501)) (node (lf 51133398294557) (lf 109962437656616) (lf 51133398294557) (lf 51133398294557)) (lf 16712016073))) (node (node (node (lf 11342585993) (lf 1007699) (lf 11342585993) (lf 11342585993)) (node (lf 434217) (lf 70927023611969) (lf 434217) (lf 434217)) (node (lf 119861130461395) (lf 3375481) (lf 119861130461395) (lf 119861130461395)) (node (lf 69825364418591) (lf 123158187999296) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 14429708439) (lf 7852433461) (lf 14429708439) (lf 14429708439)) (node (lf 17047216286) (lf 3490079) (lf 17047216286) (lf 17047216286)) (node (lf 9076770979996205891734) (lf 1179664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 194620404039779) (lf 126458870415456) (lf 194620404039779) (lf 194620404039779))) (node (node (lf 10805829789) (lf 1040503) (lf 10805829789) (lf 10805829789)) (node (lf 1646665) (lf 3391829) (lf 1646665) (lf 1646665)) (node (lf 136903762026697) (lf 1572928) (lf 136903762026697) (lf 136903762026697)) (lf 66527500755017)) (node (node (lf 7449600047) (lf 8523849851) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 3228003) (lf 6375989319) (lf 6375989319)) (node (lf 68725987057693) (lf 136350717116456) (lf 68725987057693) (lf 68725987057693)) (lf 1941613))) (node (node (node (lf 1220629) (lf 2023669) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 3162371) (lf 991273) (lf 991273)) (node (lf 102762974726248130400632852) (lf 3506553) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140202833862871) (lf 139650862661696) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 118757994446996) (lf 16712114357) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115489988768) (lf 3326251) (lf 106115489988768) (lf 106115489988768)) (node (lf 66526426882133) (lf 105563585773596) (lf 66526426882133) (lf 66526426882133)) (node (lf 107598678076773038304034852) (lf 138553766936676) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 15100813469) (lf 16712130791) (lf 15100813469) (lf 15100813469)) (node (lf 99135754527527676485861384) (lf 3359063) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16711950553) (lf 1835104) (lf 16711950553) (lf 16711950553)) (lf 66527500738601)) (node (node (lf 33538661834773) (lf 70926889492573) (lf 33538661834773) (lf 33538661834773)) (node (lf 16040714439) (lf 3457381) (lf 16040714439) (lf 16040714439)) (node (lf 139103322218715) (lf 109963242962996) (lf 139103322218715) (lf 139103322218715)) (lf 16980484301))) (node (node (node (lf 10182836931262867980292) (lf 2023635) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557138589) (lf 3293443) (lf 106115557138589) (lf 106115557138589)) (node (lf 9003002018649834406036) (lf 3416479) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 106390194929471084095537232) (lf 138551887888456) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 10604478619) (lf 16443547829) (lf 10604478619) (lf 10604478619)) (node (lf 46734143692805) (lf 3408201) (lf 46734143692805) (lf 46734143692805)) (node (lf 66526426865737) (lf 139648446742556) (lf 66526426865737) (lf 66526426865737)) (node (lf 1892455) (lf 139654889193596) (lf 1892455) (lf 1892455))) (node (node (lf 6912548903) (lf 2039929) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 3490135) (lf 1794253) (lf 1794253)) (node (lf 14967087323) (lf 2064508) (lf 14967087323) (lf 14967087323)) (lf 136904835915945)) (node (node (lf 16376103093) (lf 1139548161054703804) (lf 16376103093) (lf 16376103093)) (node (lf 12396576851988690042896) (lf 3457383) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139103322218709) (lf 125356405981236) (lf 139103322218709) (lf 139103322218709)) (lf 1648378493358686254)))) (node (node (node (node (lf 4630683653) (lf 130857723298000) (lf 4630683653) (lf 4630683653)) (node (lf 4228276247) (lf 1148555360443678942) (lf 4228276247) (lf 4228276247)) (node (lf 5839167571) (lf 3391859) (lf 5839167571) (lf 5839167571)) (node (lf 69825498701911) (lf 109964048269376) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5838659603) (lf 8389566549) (lf 5838659603) (lf 5838659603)) (node (lf 8523341871) (lf 3178773) (lf 8523341871) (lf 8523341871)) (node (lf 103367511432038389123694614) (lf 3408255) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1013431976446263456) (lf 139652204838996) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 53328528777233) (lf 8121147479) (lf 53328528777233) (lf 53328528777233)) (node (lf 47833655336967) (lf 3342667) (lf 47833655336967) (lf 47833655336967)) (node (lf 16711885015) (lf 138549069316126) (lf 16711885015) (lf 16711885015)) (lf 1908841)) (node (node (lf 127555161366664) (lf 136905708339416) (lf 127555161366664) (lf 127555161366664)) (node (lf 15906480325) (lf 3408225) (lf 15906480325) (lf 15906480325)) (node (lf 53332555767885) (lf 123156577386536) (lf 53332555767885) (lf 53332555767885)) (lf 16712016041))) (node (node (node (lf 13490266249) (lf 811059) (lf 13490266249) (lf 13490266249)) (node (lf 991285) (lf 70926889590881) (lf 991285) (lf 991285)) (node (lf 1744981) (lf 3408249) (lf 1744981) (lf 1744981)) (node (lf 123710025195735) (lf 125357211287616) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 14563942549) (lf 16980582645) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 3162411) (lf 1581121) (lf 1581121)) (node (lf 1777753) (lf 98965710602256) (lf 1777753) (lf 1777753)) (node (lf 1876069) (lf 136354475212896) (lf 1876069) (lf 1876069))) (node (node (lf 12953329823) (lf 7986798679) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453701) (lf 3424597) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711885013) (lf 1638472) (lf 16711885013) (lf 16711885013)) (lf 66527500754985)) (node (node (lf 12953460905) (lf 17114833147) (lf 12953460905) (lf 12953460905)) (node (lf 14027448519) (lf 3342691) (lf 14027448519) (lf 14027448519)) (node (lf 51132995575837) (lf 138549740404776) (lf 51132995575837) (lf 51132995575837)) (lf 1639370194458083372))) (node (node (node (lf 46732801122323) (lf 2056437) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120705077) (lf 3187075) (lf 8120705077) (lf 8120705077)) (node (lf 102762974708232082422267924) (lf 3187075) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 123710025097375) (lf 116561655005256) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 118757994446984) (lf 16980549861) (lf 118757994446984) (lf 118757994446984)) (node (lf 1613893) (lf 3506485) (lf 1613893) (lf 1613893)) (node (lf 53332287348809) (lf 125354795368476) (lf 53332287348809) (lf 53332287348809)) (node (lf 130307766132933) (lf 139653278580836) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 123708011454621) (lf 16712130775) (lf 123708011454621) (lf 123708011454621)) (node (lf 8560262142083443769480) (lf 3408215) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16711885001) (lf 1867876) (lf 16711885001) (lf 16711885001)) (lf 66527500509225)) (node (node (lf 29140480991253) (lf 114852675792889672658419804) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 3506533) (lf 1712209) (lf 1712209)) (node (lf 139103053766869) (lf 116560312827956) (lf 139103053766869) (lf 139103053766869)) (lf 1957999))) (node (node (node (lf 12147990677) (lf 137455464251602) (lf 12147990677) (lf 12147990677)) (node (lf 139101174472885) (lf 3326211) (lf 139101174472885) (lf 139101174472885)) (node (lf 1761367) (lf 3441021) (lf 1761367) (lf 1761367)) (node (lf 106390194929471084095537184) (lf 139651399532616) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 33537051025429) (lf 16443416757) (lf 33537051025429) (lf 33537051025429)) (node (lf 116561924391109) (lf 3457353) (lf 116561924391109) (lf 116561924391109)) (node (lf 66526963769417) (lf 1294366) (lf 66526963769417) (lf 66526963769417)) (lf 108203214782563847118798918)) (node (node (lf 22542605918217) (lf 113643749955258445950943320) (lf 22542605918217) (lf 22542605918217)) (node (lf 14631420108) (lf 3391835) (lf 14631420108) (lf 14631420108)) (node (lf 9224371956933029675162) (lf 2080894) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16712016101)) (node (node (lf 134153036538004) (lf 1139548161054572732) (lf 134153036538004) (lf 134153036538004)) (node (lf 15101206735) (lf 3178861) (lf 15101206735) (lf 15101206735)) (node (lf 139103322218701) (lf 126455917625396) (lf 139103322218701) (lf 139103322218701)) (lf 17114718439)))))
set_option maxRecDepth 65536 in
private def p1865179 : Prog := (q (q (q (q (q (q (q (q (w 0x4de06281370241 0x2a41dfc26d0509 0x41c09143c1849a 0x82c10682848787) (w 0xbce18e82f2878b 0xb521e3c09d00fd 0xaee15d83c9864a 0x62e0c5828b0781)) (q (w 0x3021e5c31d0635 0x9c413d811b03e2 0xf21e6c1090472 0x64406f40418082) (w 0x4cc08a4191832e 0xc941914197820e 0xf3e10a807e8647 0xf461c181f106f9))) (q (q (w 0xf4e0ab81550731 0xb2a1eac26f04fd 0xef21ebc2d5064a 0x99410d825304fa) (w 0x9a410a826687b3 0x9a611d83d484cf 0xc9417243db813e 0xa94182821285cb)) (q (w 0xbf418182da854b 0xf760f58266860b 0xb9c1efc31d0599 0xb9617282d485cf) (w 0x992174c2eb05d1 0xc4c16743e1845e 0xe1c0a9838c859f 0xf96137827c87c7)))) (q (q (q (w 0xe021f3c1e504cd 0x2d21f4c37502ae 0x40c0d443eb80de 0x8bc11c83a487db) (w 0xacc17182c487df 0x992162c06901b6 0x82408c43f184ae 0x2ac05941138226)) (q (w 0xa8415a40ab809e 0xbac15b40b380d2 0xc0c168411985a6 0x6cc08b82b585ea) (w 0x1fe051807e856f 0x19a169c2eb05a5 0xc4c188406780de 0xfd61ef830e87e7))) (q (q (w 0x57a17cc32505f1 0xacc03443f784e2 0x57407280de8567 0x3960d381a901e6) (w 0xcfa079c3f504bd 0x19a1fcc353005a 0x28405a406783d2 0xc4c18f40b580a6)) (q (w 0xff6097826687f7 0xa1a16cc31305b1 0x61c090431384de 0xaf2200c24b07ff) (w 0xa7a201c2cd063a 0xbac16e429f8542 0xb7612a82628543 0x98a202c23504c5))))) (q (q (q (q (w 0x2ec1c34407845e 0x9440904409871e 0xb940cf440b820e 0xb0617582c085cb) (w 0x2206c0bb0221 0xffa14cc29b0532 0x41c125811507ae 0x3de07b82068537)) (q (w 0xdf2103c23104c5 0xcba1ffc3750176 0xac4034432f81f6 0xb0e16180da8563) (w 0xc6c088820d04f1 0x6e2151c2a3059a 0xc0c15f431b83e2 0x103e2018116857f))) (q (q (w 0xa5614b82950001 0xa5e0c382e50801 0x64116816b0535 0xb960ab82668537) (w 0x99a01cc00f0071 0xc94178441182aa 0x104e0ef8262864b 0x4520a0c14107e1)) (q (w 0x52413243f182e2 0x76413142338466 0x100c06a441584aa 0x100e11a814081ab) (w 0x4520a0c14106f1 0xbea1bcc3c307ae 0x7ec1624417863a 0x40c06c41f983f2)))) (q (q (q (w 0x7ee0ec826681b3 0x49215dc2bb01a5 0x314099819707ae 0x49a0cbc107049e) (w 0xae416d80890422 0x2260548029031a 0x1f2108c1e5069d 0x31410842b9813e)) (q (w 0xb1412b8352858b 0xf5e15a81b0858b 0x302162c2c50821 0x8540d4811b0202) (w 0x85415c4419843a 0xc0c17e441b8696 0x106e20d835c883b 0x704166c4170599))) (q (q (w 0x5c41ab81150356 0x77c0998107044e 0x84108833106a2 0xd4c0408015003e) (w 0x95c1208215038e 0x4cc08b441780ba 0x107e066810707fe 0x37c0c880ff034d)) (q (w 0x5ce20c817b02e6 0x4cc10980850249 0xd040b98377020e 0xc0c16d83090112) (w 0x6ac11281c105fa 0x84406681df06fa 0x105c0a0838504da 0xb1402e808d0836)))))) (q (q (q (q (q (w 0x71c10a824104a6 0xd3402c81550822 0x99411a834a810b 0x64c0d3408982aa) (w 0x23404440ff81fe 0x2341c24085810a 0x21604283588113 0x7ea0a0c30305e9)) (q (w 0xc42042c08502aa 0x5ce12f827907f6 0x5ee110826d0512 0x97c09183c90619) (w 0x4520c8c135020e 0x9f20fdc25f07ea 0xc9416a421183e2 0x31405d81250366))) (q (q (w 0x91c0c842c58356 0xa7e14f80008323 0x9e212cc2590385 0x3cc1f842d582e2) (w 0x3ce1118107026a 0x3ca17ac40f01a5 0x2541c940f3848e 0x6ac0e042fd8122)) (q (w 0xd6a0e0c24f018a 0x2160488095010a 0x4720c8c2230321 0x41c1bc411d82fa) (w 0xc2601483468607 0xc461ce80bb0769 0x702192c01f078d 0x93c09b41c18392)))) (q (q (q (w 0xd0611383f0826f 0x20a0bdc24302f5 0x93c16240838476 0x614e80008487) (w 0x36a034c2af00d1 0xb7c0ad40db858e 0x56e170815a853b 0x6b2157c2ed0359)) (q (w 0xc1c10941ad85de 0xa7618e829c8427 0xab2109c31d0425 0xbac0ad42ad85d6) (w 0x1a618b806882b7 0xaba154c30b0551 0xb8c00042af8616 0xa6e098829a8003))) (q (q (w 0x90a06ec0dd0799 0x16c0da42438392 0xb1611e8080836b 0x35e08181e901ad) (w 0xb1e1ba80c506fd 0xf7c089801500f5 0x7dc0c2828685bf 0xb8e0f6827a85c3)) (q (w 0x7f2175c09f06b9 0x28c13441fd8602 0xace05382b284d3 0xa8a176c09d0661) (w 0x1ea151c2df0136 0xbcc0d842df813a 0xc06192833085df 0xa8a173c2e70229))))) (q (q (q (q (w 0x6640944225844a 0xa8e11183028333 0x5ce105820d02e5 0x992105c2530385) (w 0xda2106c257028e 0xba418a426583be 0x1a417f81ee8607 0x5360a683e680d3)) (q (w 0x1fe10a801f00fd 0x7be09a810703f5 0x97a086c10d043d 0x64c06541fb827a) (w 0x832095c12b025a 0x95c1f0412d846a 0x83620a836a8327 0x1032100c201050d))) (q (q (w 0x92c1df421f8452 0xa1e118841284af 0x2ec15b42ff84a6 0x4ec05d8112860f) (w 0x4ee08181a68227 0xa5a185c0590349 0x69214bc16b0092 0x1240cf405180a2)) (q (w 0x4c40c3828d02d6 0x84611b8210862f 0x47218ec06f0169 0x16401a411d8472) (w 0x94c131423982aa 0x64e0a38192868f 0x82e0ec81ff0415 0xfaa1bbc15707cd)))) (q (q (q (w 0x63c1fb4379813e 0xefe0f382668727 0xb8a0fdc22303f5 0x84a0d8c1b102c2) (w 0x8fc04042e380ee 0x764203423f8042 0xf360078036878f 0x704062805f01a5)) (q (w 0x5c00d829e80bf 0x5d40858392802f 0xa4c09c819e8037 0x96c08581988273) (w 0x2ce05981fc8217 0xf920ccc1070485 0x79c13141f583ea 0x89418781fa83fb))) (q (q (w 0x2fa0e9c0bb03a6 0x2fe0dc81bb03e6 0x3260e180f50191 0xe207ac15307d9) (w 0x3c0ac403982a6 0x87a0acc0350066 0x53c13341c3856a 0x3c607881a883e7)) (q (w 0xd42112c0a10421 0x94c20240218042 0x3760bb80dc8487 0x6620bbc22b0369) (w 0x91c0f741998266 0x5ce1048172836b 0xa8a0f7c21500f9 0x8ec03e4209848e))))))) (q (q (q (q (q (q (w 0x74e09e81d28457 0x6d20ccc2290331 0x4d410441b58446 0x58c0b380da8413) (w 0x59e171811682c7 0x3140df82e10241 0xbec16b8217042a 0xcf41928384842f)) (q (w 0xaba12dc253072a 0x1b404c82b103f2 0x9dc12b828300d6 0xf2c109829d0656) (w 0x4c1e182d70542 0x89c1268071004e 0x2641584013820e 0x95c141806b00da))) (q (q (w 0xa841e5832b04ee 0x31c015812505ae 0x93415382a9052a 0x1ac04c82b280db) (w 0xf2c195827704ae 0xac2038c2d70542 0xa9418c827700d6 0x9340438099014e)) (q (w 0x7401f815a83f3 0xcac109807501b6 0x6b40fc8285064e 0x1c409080c3018a) (w 0xac14c8001053e 0x1a2000c06d049a 0x95c0358099014e 0xa841e5832b04ee)))) (q (q (q (w 0x4c00083c305ae 0x4cc0838227049a 0x605c80bd0176 0x21c14f81ad0549) (w 0x95c06380c5004e 0xf2419181210246 0x408a4013849a 0x4c18c82cb04f2)) (q (w 0x4cc11380bb017a 0x1ac0594001820e 0x30c0628099014e 0x95c141827704f2) (w 0xf2419183210242 0x408882cb05a6 0x41c0998227049a 0x2ec06a81108003))) (q (q (w 0x101a009c1070266 0x28c115403f83ce 0x1ae096838a80d3 0x6ca036c2cd0381) (w 0xafc0a0805f80be 0x87c16582d105f2 0x8a40d58133020e 0xe32035c06b00e3)) (q (w 0x1024035816b010a 0x71c03483350712 0x7641c881e706c6 0x7941c381df071e) (w 0xc6c1c7406b847e 0x100416b83df043e 0xe1c062816b020e 0xe441ca838d0712))))) (q (q (q (q (w 0x4bc0aa814f02ae 0x99c1c5825504a6 0xcd4035812d04c6 0x6fa035c22f00d2) (w 0x68203ac1ab018a 0x492043c25f0606 0x7204cc24f018a 0x21a00ec295054e)) (q (w 0x2541a4408781f6 0x29e07881a48147 0x54c04283cd0691 0x2e60f383fc8167) (w 0xc1a05ec1e703e5 0x9541dd40c78356 0x30c06840d584a6 0x50c0d440c381f2))) (q (q (w 0x4400e40db80b2 0x9b40c380008023 0x21604283488003 0x26c175826d05a9) (w 0x5940b782c281e3 0x101a00ec299003a 0x7c05240f984a6 0x1c2052c07d0102)) (q (w 0x5a40e940fb83a2 0x35e00780d68247 0xf32092c01f02b1 0x240084141828a) (w 0x51600f82de8023 0x44409080070021 0xc3c18683df0792 0x91c111825f0322)))) (q (q (q (w 0x1ea003c135020e 0x54c09d401185d6 0x53e1ed834c8277 0x15e04e805707d5) (w 0xcfa033c00f00cd 0xd2404ec06f0156 0x3ac06840ab812a 0x2ac1a640eb81da)) (q (w 0x3b604783848157 0xd52055c0ab06bd 0x2641ac415b80b2 0xa416581db0792) (w 0xd3c037821f00c6 0x41c0ad83550072 0x56e00a80a3026a 0xa40ed819706b1))) (q (q (w 0x1bc09d8063069e 0x56c111835500b2 0x23c1bd415b8146 0x6240c2815a82cb) (w 0x7a406c40ab8156 0xf8c05b80d9801e 0xe3410f8111070e 0x2ae055834c82b7)) (q (w 0x5be0f0823d0375 0x18a0c4c2c506ad 0x28c037835703c2 0xae2055c34d0156) (w 0x24c05541978476 0x35e0a980d68157 0xd3206cc15301b1 0x5141a6409d813a)))))) (q (q (q (q (q (w 0xd720d0c0930662 0x6840b88093029e 0xd720a7c0ab02c2 0x53c1a541a187b6) (w 0x6b61ef8216829f 0x3b20a7c08f029d 0x5c419e8395028a 0x6ee049814f0156)) (q (w 0xcf404780690709 0x6ec1de80ab02d6 0x24c1ca40ab829e 0x53c05583b100b2) (w 0x24c1bc83948157 0x6ec1de809506e2 0x53c07680ab029e 0x4e402480068157))) (q (q (w 0x4d41118107022a 0x1140ac40078526 0xc5400a82e9033e 0x47c087825f036a) (w 0x4d4123822304ba 0x1260c880250336 0xd2a076c28f06b9 0x23c076814f832e)) (q (w 0xf6c1a540498092 0x5840b4808f06ba 0xd3405180ab0092 0x33c16480fc8093) (w 0x12c00b80e101d2 0x6d40ce8111000e 0xba418783df0272 0xf240908009062a)))) (q (q (q (w 0x4d4111825f061a 0xa4c0c88107048e 0xe0c0268124800f 0x47c1b783090676) (w 0x9a41a54009804a 0x5ac12e819b0012 0x1c0b0809502d2 0x12405582930322)) (q (w 0x1c0b58331021e 0x12404b80ab0092 0x260ad838e800f 0xe40c480bb069d) (w 0x2200bc35500b2 0x5c08880b702de 0xb5c00a83df0222 0x88c08383c30412))) (q (q (w 0x272004c135048e 0xcc2004c0090052 0x5840a281a102e2 0x1c0518009069a) (w 0x23c049834b0156 0x260b5833c800f 0xbb2003c00706bd 0xc3c1e5807b01e2)) (q (w 0x91c111828904be 0x4400bc007026a 0x7c1984011802a 0x1c14480f3002e) (w 0xbac11540078022 0xd2c1a6800706ba 0xaec09040078126 0x23c0034011818a))))) (q (q (q (q (w 0x26418281c0800f 0x77406481c4802f 0x1260a883dc8073 0x12e0f18231068d) (w 0xb9a026c1ad043d 0x25e083831702d6 0x1b61be806d083d 0x34a04ec1dd05b9)) (q (w 0x7840dc40ab8016 0x1c1ad40b783e2 0x33e0aa83be8193 0x202000c1690001) (w 0x94c0fe40e1846a 0xb92076c3bd01d3 0x5541f040f383d6 0x99c018806481fb))) (q (q (w 0x72018c0e103ce 0x34c10f80eb0006 0xf2416082d30816 0x9c01582f105ee) (w 0x31406381990366 0x2ec11481070356 0x761e983be8007 0x3da018c0310191)) (q (w 0x31403a80d103ee 0x78c11a80be81a3 0x38612a803e81a7 0xe04075c0cf06f5) (w 0x79c1c040f7800e 0xcbc0094121800e 0x192009c00b001a 0x89c0b480130242)))) (q (q (q (w 0xdf41ba80f70062 0xaec04c40138062 0x3de1ba837f058e 0x4e01880130705) (w 0xdec00082ff0709 0x4c1ba8383019e 0x4e00380310702 0xe02090c3d70221)) (q (w 0x1c1f4800707ba 0x4e00980cd0062 0x3dc00581e700c9 0x1c1c0810707fe) (w 0x4e60678380824b 0x4920a8c0070062 0x1c1c0801301c2 0x30c0b141258062))) (q (q (w 0xa7c1ef82bf043e 0x4400282d705b6 0x9440838003026e 0xc070837e8007) (w 0x61c09280270056 0xdec00383810026 0xffc1ba837d02a2 0x3a41c240058062)) (q (w 0xe04009822f000a 0xe040798031000e 0x2da002c031000e 0x1c1c08011845e) (w 0x160188013000a 0x4e11481b10221 0xc41c080b90009 0x41c0264005800e)))))))) (q (q (q (q (q (q (q (w 0x9d417740318356 0x41c0d58031042e 0x482026c0bb044e 0x2ec0d580d103da) (w 0xb4415f82cb05f2 0x192061c107043e 0xafc06283110156 0x41c1ce809905b6)) (q (w 0xefc0aa835481a3 0xac00140e98192 0xed41888003804e 0x3cc069839d01a2) (w 0xee40c38131021e 0xa2c0f38235013a 0x9e06480e9000a 0x30a015c29101d9))) (q (q (w 0xe7c1db816b044e 0x94c06a825b077a 0x4c411a81e7080a 0x94408780f301a6) (w 0x1401382350056 0xf3a013c0e90192 0x1ac04f83eb005e 0xa34015c3bf007e)) (q (w 0x1a400480c2805f 0x3541cf83b70452 0x4c40f3803f0486 0x94408780f301a6) (w 0x3240748027005e 0x2c0324009800a 0x9e1ff810701ee 0x1c1c0828b01d5)))) (q (q (q (w 0xdfc127804c805f 0xdf4129820b03fa 0x1241ba81330096 0x1c1c0802f070a) (w 0x93c01883e88093 0x7f4133837f06fa 0x5a40f3820b05fe 0x94c024837b0262)) (q (w 0x141c1802f070a 0x1600380090702 0xa017c0070271 0xdfc1ba802707fe) (w 0xbc1bd818706fa 0x8bc04e83bf025e 0x79c00280f9070a 0x55c00480070702))) (q (q (w 0x240038381077e 0x241c080050022 0xf7c0b34003800e 0x41c04c819905ae) (w 0x6ac05d8133045a 0x45c03b81b2800b 0x8b41ef82f30426 0x4604580028013)) (q (w 0x40c06b80e501b1 0x61458000804f 0x81a017c1dd04cd 0x33c1d6403183c6) (w 0x5400582f48093 0x55402c8239006e 0xde12a80388017 0xeaa01cc0cf0755))))) (q (q (q (q (w 0x83c03c404b8822 0x45c08c822d056e 0xf7c1798012809b 0x26400282d704d6) (w 0x6ac05d824f020e 0x241358012800b 0xc4a004c3df05e6 0x102c03a818503ee)) (q (w 0x2ec00482d705f6 0x94411781070356 0xca009c0c504a6 0x2401282bd0156) (w 0x41c0d580bb000a 0x2ec0044033818a 0xc7419b40098356 0x2405b8075871e))) (q (q (w 0x41c14d840105ae 0x3140018251045e 0xc4129835e80ef 0xd5c009835e8063) (w 0xd6400180770062 0xd3a018c22f013a 0xc6018807781e6 0xe41a280290009)) (q (w 0xca01cc22f019e 0xe402783570046 0x944039822f021e 0x78c20883548047) (w 0xe32011c0030046 0x740118039819e 0xc7401c401d8062 0x2740248031003a)))) (q (q (q (w 0xd9200ec031045e 0x86c112402386ee 0x7404680228063 0xda401882868047) (w 0xb5c004808d0666 0x8bc083829b0802 0x2a004c0c50496 0x41c00280bb004a)) (q (w 0x994062822d045e 0x2404683670822 0x832002c01d0046 0x1400e822f011a) (w 0x260468362800b 0x31a002c01d000a 0xeca005c22d00b6 0xd3a011c1d903be))) (q (q (w 0x99a018c3e102ae 0x28405a83d9040a 0x94c1cf833d02ae 0xe611782730062) (w 0xcc024c287076d 0x14c0ec83bb049e 0x6401c8015067a 0x5da019c22f04c6)) (q (w 0xf540f681610386 0xcc2029c0bb07ca 0x82c1b540798142 0x26402980228133) (w 0x8bc1318079045e 0x14e10280b48047 0xf5413781790219 0xcda03cc22f0662)))))) (q (q (q (q (q (w 0x4c03c80a1050e 0x47c08780330046 0x7400c8039020e 0x94c04483708027) (w 0x1cc00e80130033 0x6040ae82008027 0x8bc1f281f507aa 0x64018402384de)) (q (w 0x2c024403380e6 0x41c1b881d90776 0x2e11782630066 0x8b405d805b0099) (w 0xf9402980228073 0x8e07e822f04c6 0x41c01c828706ad 0xd2408780230136))) (q (q (w 0x7400980330016 0x14039801d0032 0x1400e8008800b 0xdd41f483e6800b) (w 0x22005c09f0013 0x2c018825d03de 0xdfa004c00504ba 0x17a005c1d90106)) (q (w 0xb6c17982bf083a 0x100411481ab05ae 0xd841bd837d07fe 0x4e06280cd020e) (w 0x8bc131800b0102 0xe12005c28701fa 0xdfa005c00b00f6 0xa1c00cc01303b2)))) (q (q (q (w 0x2c018c09f070a 0x2e117826301fa 0x3341be83ff00e1 0x9601282388067) (w 0x58401981af07a1 0x9f413f836106fe 0x86c1178273079e 0x5a019c00b04aa)) (q (w 0x41c1be8013004a 0x6bc1e881b88027 0x174009801783be 0x27c1b0838506fe) (w 0x9cc00582550066 0x641c2400b845e 0x98c143822f00fa 0x98c07e8031045e))) (q (q (w 0x1c41bf4013845e 0x7bc1be83ff06c2 0x9fc0b08211019a 0x4c12a821b045e) (w 0xdf4114806c8033 0xd841bf805d002e 0x4c12a8019013e 0x9cc004800b002a)) (q (w 0x26002801d045e 0x2e08782530045 0x24005809f0695 0x1ac1b94009800a) (w 0x101a002c0050012 0xd62004c005038e 0x55c1b2400b84aa 0x72c0e3826700ee))))) (q (q (q (q (w 0x24002800b0392 0x4e117831a8017 0x5e12a81c70766 0x7440ab80130735) (w 0xda200cc1c704ce 0xdf200ec1c70026 0x1d4062802b0536 0x55c129839b076e)) (q (w 0x7400981c704ce 0x140e380170032 0x12a004c00b0012 0x71c00580090026) (w 0x260648005800a 0xc6a002c00506b5 0x7541ab800b846e 0x192009c1c70692))) (q (q (w 0x22007c34f001e 0x18a002c0050026 0x240e3801380de 0x3c1a44005800a) (w 0x16002834c8013 0x77c005400f8122 0x3e00783488017 0x25a00bc153004d)) (q (w 0xa3c09140198262 0x6dc0a680c0803b 0x87408d80e704ce 0x86c0be827b0292) (w 0x3ea011c22f0466 0x9541e340258176 0xce41148018804f 0xa5a00cc3ad0766)))) (q (q (q (w 0x41c1d58337051a 0xc60e380108057 0xfa019c08b0009 0xddc1a7403980fe) (w 0x12e013837e8093 0x4400281c90116 0x22c1be404d800a 0x12402680050016)) (q (w 0x35401f404d801e 0xedc00280110392 0x1a40138018807f 0x34c01f80050392) (w 0xc4121810f019a 0x460028011000a 0xaa00cc0e10765 0x4400c80c50072))) (q (q (w 0x43c06680d3007e 0x104400280310486 0x3c0248031009a 0xddc1cc4011800a) (w 0x4404281310266 0x6405c80108033 0x2bc17e836c8023 0x441ad4019800a)) (q (w 0xdec04683668023 0x4c40998398804f 0x62007c377001e 0x21400783af0262) (w 0xdf200cc0f3001f 0xdd4005804b0392 0x3c00c80330006 0x202005c00f0172))))))) (q (q (q (q (q (q (w 0x2c0088015045e 0x24c002400b86b6 0x962002c00b026a 0x37a005c35f03fe) (w 0x6a405380dd0202 0x3e0a5817d01ea 0xd340a7808f06b5 0xd22008c35b0526)) (q (w 0xae1a58019811a 0x4611f8011017a 0x592007c059001d 0x441d7823f0022) (w 0x24c1a6400f801e 0x3e007835b0063 0x3c05e823f004d 0x3e00780230022))) (q (q (w 0x3e007800506a1 0xd2a008c0930711 0x19c1a7402380fa 0xce11f834a804f) (w 0x37201cc2190251 0x5d4028403f8206 0x6e01e801a8097 0x5d40d280550096)) (q (w 0xf4049838a807b 0x13600281750616 0x6c1d480cf0109 0x694002804d00aa) (w 0x4200dc04b02ea 0x5d40d1830b007e 0x1040af40118036 0x5d41388109023a)))) (q (q (q (w 0x68c1018260807f 0xf14093404184f6 0xaac15682d90656 0x63401480c50086) (w 0xe9c1d1803b0152 0x904129825502be 0xe940078041043a 0xfc1a183a1072e)) (q (w 0x9c401e801107de 0x12c0ba81a5008a 0x5d40d181030036 0x5fc08080da801f) (w 0x3e0c7800e8023 0x50c007801101bd 0x4610a8038801f 0x50c02c80ff001d))) (q (q (w 0x6e0f38062801f 0xd2a014c2350149 0xd3413980290116 0xee0ef83568073) (w 0xe601c819306b9 0x20401480050041 0xa601c8353046a 0xa41a5808b0699)) (q (w 0x22014c03106b6 0x260e381cd039e 0x641ad806f0035 0xd5a00cc029011e) (w 0x4012835f05fe 0x6002835d02d2 0xd22002c009000d 0x3bc065401b804e))))) (q (q (q (q (w 0x58409e817a804f 0x2c40d2834f0136 0x6140a180590276 0x240c583c106aa) (w 0xa0401680ad0512 0xd44002835307f2 0x6a016c029047e 0xfcc0fd801b812a)) (q (w 0xa411f83510652 0x16405940318512 0x50405140398052 0xd540c5833f009e) (w 0xd4c018802d0072 0xa411f8351000a 0xe61a582450012 0xd5c04d823d0045))) (q (q (w 0xd2c0b4801d02f6 0x7bc095403d827a 0xcc41a080f1020a 0x16401a8015003e) (w 0xf2c01e83550286 0x4f40fd830f07be 0xc40168039069e 0x88c12281bd0512)) (q (w 0xd4400283530012 0x7e014834b047e 0x42c00883250305 0x69c0d280e3004e) (w 0x8fc0a18059032a 0x26c0b940118052 0x541ef8023022a 0xd5c0c4830f047a)))) (q (q (q (w 0x5a4147801d03f6 0x33409e801106aa 0xd2c11f83510446 0x6c014401186ba) (w 0xd7400f835f0022 0xd4c0de82450012 0xd2c11f8351000a 0xddc1ad40058032)) (q (w 0xa400c814f000a 0xd3c012803a8013 0xd4c00183490012 0x5c4208812d038e) (w 0xd7411f83510602 0x53c002835b046a 0x2601480190696 0x44c1ab81df017d))) (q (q (w 0xa2c078831f059e 0xd740b88235044e 0x461a880cd002a 0xd4c00180010691) (w 0xd7c121812d038e 0xd4418080230022 0xd6c11a8081047e 0xd2c014814f000a)) (q (w 0x12400483550032 0x640a7800506b6 0x51401440018052 0x8840b680868007) (w 0x1609f828f008e 0x260ab8147006d 0xd6400581db0145 0xba005c2810002)))))) (q (q (q (w 0x101401540098012 0x26004825503b2 0xd2a008c12d0695 0x15c1a540158042) (w 0x760c4834a8037 0xd2a001c0030695 0x4c1a4401f8806 0x860e381d70027)) (q (w 0x26c198817102f5 0x8409e83eb0036 0xd44007835d010a 0x3e02c801f06b6) (w 0xd6a000c00106b1 0x212005c01f0016 0xd7c007834f002e 0xcc1aa80590016))) (q (q (w 0x1bc030400b86a6 0x84002400f8146 0xc198834f065a 0x3400580670492) (w 0x53c1ae80a3001e 0xe1a9801106b6 0x2002c03306a1 0x75400e40018012)) (q (w 0x71c0094009800e 0x41ad80070012 0x4a002c0050006 0x3241ad81c7012a) (w 0x400280150006 0x290032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1865179 : (runProg 5 (evenMask 217) (s1865179,get4 s1865179 0) p1865179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h76 h81 h91 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1865179 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z2886 120),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z3211,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R u120 Z2051 120),Z3825,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨Z2377,Z4047,Z2377,Z2377⟩⟩,⟨⟨(R u76 Z501 76),(R u57 Z2947 57),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1542,Z3328,Z1542,Z1542⟩,⟨Z2191,Z3878,Z2191,Z2191⟩,⟨Z2461,Z4114,Z2461,Z2461⟩⟩,⟨⟨Z698,Z2999,Z698,Z698⟩,⟨(R (R Z1761 u66 66) u97 97),Z3658,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2255,Z3964,Z2255,Z2255⟩,Z2618⟩,⟨⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R Z3099 u128 128),(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R u37 Z1906 37),Z3739,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2329,Z4017,Z2329,Z2329⟩,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u57 Z2917 57),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1367 27),Z3265,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2096 121),Z3839,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2389,Z4068,Z2389,Z2389⟩⟩,⟨⟨(R u27 Z531 27),(R u57 Z2954 57),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1572 27),Z3415,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2217,Z3883,Z2217,Z2217⟩,⟨(R Z2487 u128 128),Z4130,(R Z2487 u128 128),(R Z2487 u128 128)⟩⟩,⟨⟨Z793,(R u57 (R u27 Z3003 27) 57),Z793,Z793⟩,⟨(R (R Z1813 u67 67) u97 97),Z3696,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2261,(R u81 Z3982 81),Z2261,Z2261⟩,Z2650⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3104 u92 92) u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u37 Z1959 37),Z3762,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2341,Z4026,Z2341,Z2341⟩,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R u57 Z2928 57),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z3280,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2138,Z3860,Z2138,Z2138⟩,⟨Z2412,Z4072,Z2412,Z2412⟩⟩,⟨⟨(R u76 Z606 76),(R u121 Z2974 121),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1655 u92 92) u128 128),Z3521,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2224,(R u81 Z3942 81),Z2224,Z2224⟩,⟨Z2562,Z4140,Z2562,Z2562⟩⟩,⟨⟨(R u76 Z810 76),(R u57 (R u27 Z3015 27) 57),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1839,Z3712,Z1839,Z1839⟩,⟨Z2266,(R u81 Z3996 81),Z2266,Z2266⟩,Z2657⟩,⟨⟨(R u57 (R u27 Z1251 27) 57),(R u121 Z3137 121),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u101 Z1986 101),Z3775,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2348,Z4033,Z2348,Z2348⟩,(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z478,(R u121 Z2933 121),Z478,Z478⟩,⟨(R u21 Z1449 21),Z3321,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2143,Z3873,Z2143,Z2143⟩,⟨Z2420,Z4105,Z2420,Z2420⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R u121 Z2978 121),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1723,Z3577,Z1723,Z1723⟩,⟨Z2229,Z3954,Z2229,Z2229⟩,⟨(R (R Z2589 u82 82) u113 113),Z4152,(R (R Z2589 u82 82) u113 113),(R (R Z2589 u82 82) u113 113)⟩⟩,⟨⟨(R u76 Z822 76),(R u121 Z3036 121),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1870,Z3719,Z1870,Z1870⟩,⟨Z2270,(R u81 Z4004 81),Z2270,Z2270⟩,(R u120 Z2678 120)⟩,⟨⟨Z1313,Z3181,Z1313,Z1313⟩,⟨Z2016,Z3784,Z2016,Z2016⟩,⟨Z2365,Z4040,Z2365,Z2365⟩,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u120 Z2897 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1340 u82 82) u92 92),Z3232,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u120 Z2054 120),Z3830,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2380,Z4048,Z2380,Z2380⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u57 Z2949 57),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1545,Z3331,Z1545,Z1545⟩,⟨Z2193,Z3880,Z2193,Z2193⟩,⟨(R Z2482 u128 128),Z4117,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z747,(R u57 Z3000 57),Z747,Z747⟩,⟨Z1770,Z3665,Z1770,Z1770⟩,⟨(R u76 Z2256 76),Z3970,(R u76 Z2256 76),(R u76 Z2256 76)⟩,(R (R Z2642 u83 83) u113 113)⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R Z3100 u92 92) u128 128),(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u101 Z1933 101),Z3756,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2330,Z4019,Z2330,Z2330⟩,Z2688⟩⟩,⟨⟨⟨Z141,(R u57 Z2921 57),Z141,Z141⟩,⟨(R u28 (R u27 Z1395 27) 28),Z3267,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u121 Z2102 121),Z3854,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2392,Z4069,Z2392,Z2392⟩⟩,⟨⟨(R u27 Z532 27),(R u57 Z2955 57),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1589,Z3463,Z1589,Z1589⟩,⟨Z2219,Z3885,Z2219,Z2219⟩,⟨(R u57 Z2490 57),Z4133,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z797,(R u57 Z3011 57),Z797,Z797⟩,⟨(R (R Z1814 u67 67) u97 97),Z3707,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u76 Z2262 76),(R u81 Z3984 81),(R u76 Z2262 76),(R u76 Z2262 76)⟩,Z2651⟩,⟨⟨(R u21 Z1085 21),Z3105,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u37 Z1960 37),Z3763,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2342,Z4027,Z2342,Z2342⟩,Z2693⟩⟩,⟨⟨⟨(R u1 Z411 1),(R u57 Z2929 57),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z3283,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2139,Z3861,Z2139,Z2139⟩,⟨Z2413,Z4076,Z2413,Z2413⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R u121 Z2975 121),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R (R Z1657 u92 92) u128 128),Z3524,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2225,Z3943,Z2225,Z2225⟩,⟨Z2565,Z4141,Z2565,Z2565⟩⟩,⟨⟨(R u76 Z815 76),(R u121 Z3026 121),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1842,Z3713,Z1842,Z1842⟩,⟨(R u76 Z2267 76),(R u81 Z3998 81),(R u76 Z2267 76),(R u76 Z2267 76)⟩,Z2661⟩,⟨⟨Z1288,Z3158,Z1288,Z1288⟩,⟨(R u101 Z1995 101),Z3776,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2356,Z4035,Z2356,Z2356⟩,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z479,(R u121 Z2935 121),Z479,Z479⟩,⟨Z1500,Z3322,Z1500,Z1500⟩,⟨Z2164,Z3874,Z2164,Z2164⟩,⟨Z2435,Z4106,Z2435,Z2435⟩⟩,⟨⟨Z618,(R u121 Z2979 121),Z618,Z618⟩,⟨Z1726,Z3652,Z1726,Z1726⟩,⟨Z2234,Z3959,Z2234,Z2234⟩,⟨(R (R Z2591 u82 82) u113 113),Z4153,(R (R Z2591 u82 82) u113 113),(R (R Z2591 u82 82) u113 113)⟩⟩,⟨⟨Z898,(R u121 Z3037 121),Z898,Z898⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3721,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2299,(R u81 Z4012 81),Z2299,Z2299⟩,(R u120 Z2680 120)⟩,⟨⟨(R (R (R Z1335 u82 82) u89 89) u92 92),(R Z3205 u128 128),(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨Z2029,Z3786,Z2029,Z2029⟩,⟨Z2366,Z4041,Z2366,Z2366⟩,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u120 Z2898 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z3234,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2064,Z3833,Z2064,Z2064⟩,⟨Z2382,Z4049,Z2382,Z2382⟩⟩,⟨⟨Z512,(R u57 Z2951 57),Z512,Z512⟩,⟨(R (R Z1550 u86 86) u93 93),Z3341,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨Z2194,Z3881,Z2194,Z2194⟩,⟨(R Z2484 u128 128),Z4121,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z777,(R u57 Z3001 57),Z777,Z777⟩,⟨Z1773,Z3668,Z1773,Z1773⟩,⟨(R u76 Z2258 76),Z3972,(R u76 Z2258 76),(R u76 Z2258 76)⟩,(R (R Z2644 u83 83) u113 113)⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R Z3101 u92 92) u128 128),(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u101 Z1936 101),Z3758,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2336,Z4022,Z2336,Z2336⟩,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u57 Z2924 57),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z3274,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R (R Z2112 u73 73) u97 97),Z3858,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,⟨Z2401,Z4070,Z2401,Z2401⟩⟩,⟨⟨(R u76 Z545 76),(R u57 Z2956 57),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u93 93),Z3465,(R (R (R Z1605 u87 87) u91 91) u93 93),(R (R (R Z1605 u87 87) u91 91) u93 93)⟩,⟨Z2220,(R u81 Z3899 81),Z2220,Z2220⟩,⟨(R (R (R Z2511 u17 17) u33 33) u53 53),Z4134,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩⟩,⟨⟨(R u76 Z804 76),(R u57 (R u27 Z3012 27) 57),(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1818,Z3708,Z1818,Z1818⟩,⟨Z2263,(R u81 Z3988 81),Z2263,Z2263⟩,Z2655⟩,⟨⟨(R u21 Z1144 21),(R u57 Z3106 57),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u37 Z1969 37),Z3769,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2345,Z4031,Z2345,Z2345⟩,Z2753⟩⟩,⟨⟨⟨Z459,(R u121 Z2930 121),Z459,Z459⟩,⟨(R u28 (R u27 Z1403 27) 28),Z3317,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2140,Z3863,Z2140,Z2140⟩,⟨Z2414,Z4078,Z2414,Z2414⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R u121 Z2976 121),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3525,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2226,Z3946,Z2226,Z2226⟩,⟨Z2567,Z4146,Z2567,Z2567⟩⟩,⟨⟨(R u76 Z816 76),(R u121 Z3027 121),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1844,Z3716,Z1844,Z1844⟩,⟨(R u76 Z2268 76),(R u81 Z4000 81),(R u76 Z2268 76),(R u76 Z2268 76)⟩,Z2662⟩,⟨⟨Z1294,Z3172,Z1294,Z1294⟩,⟨(R u101 Z1996 101),Z3780,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2358,Z4038,Z2358,Z2358⟩,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R Z480 u12 12),(R u121 Z2937 121),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1538,Z3325,Z1538,Z1538⟩,⟨Z2166,Z3875,Z2166,Z2166⟩,⟨Z2456,Z4112,Z2456,Z2456⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R u121 Z2981 121),(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨Z1727,Z3653,Z1727,Z1727⟩,⟨Z2237,Z3960,Z2237,Z2237⟩,⟨Z2594,Z4167,Z2594,Z2594⟩⟩,⟨⟨(R u27 Z945 27),Z3052,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z3722,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2304 101),(R u81 Z4014 81),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2682⟩,⟨⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R Z3206 u128 128),(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R Z2034 u56 56),Z3789,(R Z2034 u56 56),(R Z2034 u56 56)⟩,⟨Z2367,Z4042,Z2367,Z2367⟩,(R (R Z2829 u53 53) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R u120 Z2906 120) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1353 27),(R Z3258 u128 128),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u57 Z2067 57),Z3835,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2388,Z4067,Z2388,Z2388⟩⟩,⟨⟨(R u27 Z528 27),(R u57 Z2952 57),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1571 27),Z3412,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2196,Z3882,Z2196,Z2196⟩,⟨(R Z2486 u128 128),Z4123,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z792,(R u57 Z3002 57),Z792,Z792⟩,⟨Z1774,Z3670,Z1774,Z1774⟩,⟨(R u76 Z2259 76),Z3979,(R u76 Z2259 76),(R u76 Z2259 76)⟩,Z2647⟩,⟨⟨(R (R Z1041 u82 82) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z1041 u82 82) u92 92),(R (R Z1041 u82 82) u92 92)⟩,⟨(R u101 Z1937 101),Z3759,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2340,Z4025,Z2340,Z2340⟩,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u57 Z2927 57),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z3276,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2117,Z3859,Z2117,Z2117⟩,⟨Z2409,Z4071,Z2409,Z2409⟩⟩,⟨⟨(R u76 Z604 76),(R u121 Z2973 121),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1606,Z3517,Z1606,Z1606⟩,⟨Z2223,Z3901,Z2223,Z2223⟩,⟨Z2541,Z4138,Z2541,Z2541⟩⟩,⟨⟨(R u76 Z809 76),(R u57 Z3013 57),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1819,Z3710,Z1819,Z1819⟩,⟨(R u76 Z2265 76),(R u81 Z3994 81),(R u76 Z2265 76),(R u76 Z2265 76)⟩,Z2656⟩,⟨⟨(R u120 Z1226 120),(R u121 Z3132 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u101 Z1985 101),Z3774,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2347,Z4032,Z2347,Z2347⟩,(R (R Z2776 u53 53) u56 56)⟩⟩,⟨⟨⟨Z469,(R u121 Z2931 121),Z469,Z469⟩,⟨(R u28 Z1407 28),Z3318,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2141,Z3866,Z2141,Z2141⟩,⟨Z2417,Z4103,Z2417,Z2417⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R u121 Z2977 121),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1712,Z3569,Z1712,Z1712⟩,⟨Z2228,Z3953,Z2228,Z2228⟩,⟨Z2579,Z4147,Z2579,Z2579⟩⟩,⟨⟨Z819,(R u121 Z3028 121),Z819,Z819⟩,⟨Z1869,Z3718,Z1869,Z1869⟩,⟨(R u76 Z2269 76),(R u81 Z4002 81),(R u76 Z2269 76),(R u76 Z2269 76)⟩,Z2667⟩,⟨⟨Z1296,Z3179,Z1296,Z1296⟩,⟨Z2011,Z3782,Z2011,Z2011⟩,⟨Z2361,Z4039,Z2361,Z2361⟩,Z2806⟩⟩,⟨⟨⟨(R u76 Z497 76),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1539,Z3327,Z1539,Z1539⟩,⟨Z2170,Z3876,Z2170,Z2170⟩,⟨Z2458,Z4113,Z2458,Z2458⟩⟩,⟨⟨Z677,(R u121 Z2982 121),Z677,Z677⟩,⟨(R (R Z1760 u66 66) u97 97),Z3656,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2240,(R u81 Z3962 81),Z2240,Z2240⟩,Z2615⟩,⟨⟨Z992,Z3073,Z992,Z992⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3735,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2325,(R u81 Z4016 81),Z2325,Z2325⟩,(R u120 Z2684 120)⟩,⟨⟨(R (R Z1337 u89 89) u92 92),(R Z3207 u128 128),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u120 Z2045 120),Z3810,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨Z2369,Z4043,Z2369,Z2369⟩,(R u120 Z2837 120)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1865179 ok1865179)
