import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 131955757547606) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 140202699514015)) (node (node (lf 95118293049477) (lf 3178857) (lf 95118293049477) (lf 95118293049477)) (lf 1433773) (lf 5436416071) (lf 1925347)) (node (node (lf 6641530511650192507012) (lf 100066027552796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320616) (lf 14698586323) (lf 2056403)) (node (node (lf 1269787) (lf 12080185396) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 9224371956933029675162) (lf 9335178535360133824700))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1409392645) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 16108052592) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208974138999439392) (lf 141302345490593)) (node (node (lf 82209907356971112272592904) (lf 3219847) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12685025453) (lf 1679437) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (lf 93089501971846011145191444) (lf 9003002018649834406036) (lf 7852433461)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311925) (lf 123709890978005) (lf 9445881521099733975230))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (lf 99517413531813) (lf 1153027620096835744) (lf 6778806309)) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 7449747535) (lf 7584210993)) (node (node (lf 118209782210711) (lf 12215148598) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407855654) (lf 9076798002144061472918) (lf 17114783927)) (node (node (lf 52231030448159) (lf 1597512) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472885) (lf 9298167940976811344076) (lf 1157564759124213952))) (node (node (node (lf 92918464454791) (lf 3227993) (lf 92918464454791) (lf 92918464454791)) (lf 100617059360903) (lf 112163408068740) (lf 843849)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 53331750395921) (lf 974931)) (node (node (lf 88520954929301) (lf 17046986878) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813337) (lf 6510288921) (lf 17114816699)) (node (node (lf 35736342749213) (lf 1925192) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 105015642808479) (lf 9371950412022486253726)) (node (node (lf 918828892453707908) (lf 3244397) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 99135164195684672269221896) (lf 68726792429613)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 14698569875) (lf 1728691)) (node (node (lf 87421711769747) (lf 12080414772) (lf 87421711769747) (lf 87421711769747)) (lf 12819325083) (lf 53332555816989) (lf 14093884496544902529118))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 138554572243056) (lf 319523) (lf 319523)) (lf 106115691323553) (lf 123709890896033)) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 14027432133) (lf 132507192058031)) (node (node (lf 118207768879251) (lf 116558836432926) (lf 118207768879251) (lf 118207768879251)) (lf 93091568025196665124454420) (lf 1761367) (lf 2023543)) (node (node (lf 33537051025429) (lf 139650191573046) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810909) (lf 121510733455517) (lf 141304359002353))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (lf 810742502202319010) (lf 1614019) (lf 1892455)) (node (node (lf 29139004465171) (lf 9664266256) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 14027448519) (lf 132507057660081)) (node (node (lf 7896026205551489900690) (lf 589859) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 105015642841239) (lf 48934106603593) (lf 974937)) (node (node (lf 88521357615247) (lf 819267) (lf 88521357615247) (lf 88521357615247)) (lf 103915996946589) (lf 53332690034775) (lf 3195139))) (node (node (node (lf 92919001325701) (lf 3178845) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 47833655336967) (lf 827465)) (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 132506252353743) (lf 679987)) (node (node (lf 119307817394327) (lf 13087604776) (lf 119307817394327) (lf 119307817394327)) (lf 4362543159) (lf 119311441764505) (lf 14020088513050675347548)) (node (node (lf 35736342749201) (lf 117661971955796) (lf 35736342749201) (lf 35736342749201)) (lf 69823216672815) (lf 123710025162959) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 106113677893785) (lf 876644) (lf 106113677893785) (lf 106113677893785)) (lf 7084410014100092207262) (lf 106389051217826615441096736)) (node (node (lf 87420906365063) (lf 3342703) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 1679555) (lf 132507057627309)) (node (node (lf 17044108140551) (lf 126454307012636) (lf 17044108140551) (lf 17044108140551)) (lf 12550840499) (lf 51133264076821) (lf 958565)) (node (node (lf 120407060603027) (lf 139650057355316) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 53332555767837) (lf 14093884494345342271550))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (lf 1466531) (lf 141300197728433) (lf 9445746397716005191840)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 15906480325) (lf 140203773452495)) (node (node (lf 100615582834823) (lf 126454441230366) (lf 100615582834823) (lf 100615582834823)) (lf 1098981675319574692) (lf 103367511405016791359471638) (lf 974903)) (node (node (lf 103914654638229) (lf 117660629778496) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187765) (lf 123709890928797) (lf 141304358904001))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (lf 56628540203047) (lf 1613893) (lf 1071983720075411622)) (node (node (lf 46731190542357) (lf 9664495632) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 18143619768341) (lf 15033720928) (lf 18143619768341) (lf 18143619768341)) (lf 135801968320663) (lf 53332287348761) (lf 8389615707)) (node (node (lf 7010483411371519295630) (lf 16107724912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7084401006900703232156) (lf 53332690001951) (lf 3293443))) (node (node (node (lf 756688309946753158) (lf 3375457) (lf 756688309946753158) (lf 756688309946753158)) (lf 92919941079177) (lf 127007486173319) (lf 598057)) (node (node (lf 117108525703317) (lf 15771828248) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 123709085556881) (lf 2007267)) (node (node (lf 119307280490633) (lf 123156577386536) (lf 119307280490633) (lf 119307280490633)) (lf 4362543157) (lf 119311374647448) (lf 14020088509751603462204)) (node (node (lf 53328528777241) (lf 15772319828) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 123710025097375) (lf 3522841)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677861009) (lf 17046683748) (lf 106113677861009) (lf 106113677861009)) (lf 35738356260921) (lf 12986944727638820388896)) (node (node (lf 783713206245908614) (lf 3539315) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094009381) (lf 1925327) (lf 69826572574823)) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 102762974726248130400518164) (lf 8389566549)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 68725718556701) (lf 140204578693311))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902597) (lf 1153027620231151792) (lf 106993846205060452603936802)) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 15906480269) (lf 9372022478413690945710)) (node (node (lf 118208171532435) (lf 138549069316126) (lf 118208171532435) (lf 118208171532435)) (lf 1098981675319459988) (lf 9076798002144061571270) (lf 7986798647)) (node (node (lf 8117414157133615939732) (lf 131954281152576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 139103053717709) (lf 141304224555201))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 55531042021381) (lf 843877)) (node (node (lf 46732801187861) (lf 10939990040) (lf 46732801187861) (lf 46732801187861)) (lf 26941189333009) (lf 8781650092566125265038) (lf 1007733)) (node (node (lf 84628054252200188107210772) (lf 1335403) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1107986125593821334) (lf 53332287332377) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 15033172040) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1564735) (lf 69825364451359) (lf 3449251))) (node (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (lf 92919873962120) (lf 1035941177349128326) (lf 876643)) (node (node (lf 99516339626117) (lf 86871887822876) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 5839167571) (lf 2023651)) (node (node (lf 972865490711134356) (lf 139649252048936) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362543129) (lf 104576584825608357357961242) (lf 9445872513900345131228)) (node (node (lf 35736342700049) (lf 123159664394326) (lf 35736342700049) (lf 35736342700049)) (lf 106115691372703) (lf 140202699612319) (lf 3227941))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 138552827412566) (lf 123705863954589) (lf 123705863954589)) (lf 105015911309471) (lf 9371954918371161194702)) (node (node (lf 112711552966797) (lf 3211625) (lf 112711552966797) (lf 112711552966797)) (lf 1417379) (lf 44535120453641) (lf 2056427)) (node (node (lf 7822122132367603810436) (lf 105563585773596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497320592) (lf 14295916691) (lf 2056371)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (lf 12685107379) (lf 1810525) (lf 9445872510601273245884))) (node (node (node (lf 2483200005) (lf 3178813) (lf 2483200005) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 16912449643) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421873) (lf 141302345474265)) (node (node (lf 82209907429036952849072136) (lf 3375485) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686285) (lf 6241787981) (lf 110620845065368920025317422)) (node (node (lf 47832446984199) (lf 105563719991326) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025198314593337380) (lf 9002984002601856041108) (lf 16980549845)) (node (node (lf 981886983818403986) (lf 15772074038) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311901) (lf 139103322218715) (lf 9445881521099197104318))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 581699) (lf 7315693637)) (node (node (lf 15944596496403) (lf 92368640737296) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 6375989319) (lf 132507192107217)) (node (node (lf 118209782145159) (lf 12886237248) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730989123407855638) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 86441664369572614550798358) (lf 14228676692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557073053) (lf 8265136760400524181660) (lf 1157563658807279808))) (node (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (lf 127005875364007) (lf 1630279) (lf 843817)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (lf 97318524493969) (lf 62128917192777) (lf 974899)) (node (node (lf 84122774184073) (lf 98967321215016) (lf 84122774184073) (lf 84122774184073)) (lf 3825655861) (lf 5973286937) (lf 16846119099)) (node (node (lf 53328528793629) (lf 16107044936) (lf 53328528793629) (lf 53328528793629)) (lf 35738356146207) (lf 123710025195735) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 131956428636256) (lf 123705863954577) (lf 123705863954577)) (lf 140200551833775) (lf 1843297)) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 745551) (lf 110016382146554406048989228)) (node (node (lf 7822230220957885309060) (lf 117658213859356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 8043744303020015894674) (lf 9224480056518695862450)) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (lf 12550824091) (lf 68725718605909) (lf 14093884496544902529086))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 811043) (lf 139654083887216) (lf 811043) (lf 811043)) (lf 141300197744817) (lf 141302345441489)) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 14832771277) (lf 140203907735759)) (node (node (lf 87421443301511) (lf 117658348077086) (lf 87421443301511) (lf 87421443301511)) (lf 93091568025198314593222676) (lf 103367511432038939215151174) (lf 1040503)) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570745373) (lf 139103053766813) (lf 141304359002337))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (lf 774711505958748292) (lf 1630403) (lf 7449927751)) (node (node (lf 46732801122323) (lf 116557896908816) (lf 46732801122323) (lf 46732801122323)) (lf 11745419407) (lf 14966989007) (lf 1153054011731837136)) (node (node (lf 7896026205551489900678) (lf 1335368) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 5973401685) (lf 64878971387960)) (node (node (lf 105014166282395) (lf 1597540) (lf 105014166282395) (lf 105014166282395)) (lf 139100905971885) (lf 69825498701915) (lf 3227907))) (node (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 827433)) (node (node (lf 117110136283283) (lf 123155503644696) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849681) (lf 123709085573265) (lf 111830139851395718072385586)) (node (node (lf 119307280507017) (lf 11274879016) (lf 119307280507017) (lf 119307280507017)) (lf 3825655849) (lf 123709622509721) (lf 14020088513050675347516)) (node (node (lf 53328528793617) (lf 123159530176596) (lf 53328528793617) (lf 53328528793617)) (lf 69823216672799) (lf 140202833862871) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 123705863938201) (lf 1925220) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751483038) (lf 12986944728738600517664)) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (lf 3288703013) (lf 1794253) (lf 1080994218401956012)) (node (node (lf 30238650343447) (lf 15771861020) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 102762974726248130400632900) (lf 958549)) (node (node (lf 120409073885339) (lf 105565330604086) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 53332555702301) (lf 141304358985951))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (lf 1859747) (lf 141300197728417) (lf 9445746397716005126304)) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 13758931085) (lf 140203773452463)) (node (node (lf 118207768879239) (lf 10604077086) (lf 118207768879239) (lf 118207768879239)) (lf 1098981675319574676) (lf 103367511432038939215052822) (lf 8523800663)) (node (node (lf 121508719763613) (lf 123158187999296) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 139103322218701) (lf 141304358772929))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811084653856798556166) (lf 46734412161093) (lf 1108012517094375590)) (node (node (lf 29138736029701) (lf 126453501706256) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 16040714439) (lf 1153054011731607728)) (node (node (lf 31337759301653) (lf 819235) (lf 31337759301653) (lf 31337759301653)) (lf 855784546461073558) (lf 5973401673) (lf 8389615675)) (node (node (lf 8191075032088930599054) (lf 17047249022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9298023808194401697964) (lf 69825498701903) (lf 3326211))) (node (node (node (lf 756688309946753156) (lf 3408225) (lf 756688309946753156) (lf 756688309946753156)) (lf 97318121808009) (lf 127008023044231) (lf 13282160192310947151912)) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 132506252353681) (lf 2007251)) (node (node (lf 119307817394313) (lf 11275108392) (lf 119307817394313) (lf 119307817394313)) (lf 3825639465) (lf 123159866687640) (lf 139105067180253)) (node (node (lf 35736342732817) (lf 131955623329876) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405471) (lf 140202833862815) (lf 3293467)))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 131956831289446) (lf 123705863905425) (lf 123705863905425)) (lf 11806208975238779568176) (lf 123710025212121)) (node (node (lf 927837190414786694) (lf 3252619) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234853) (lf 1794243) (lf 69826572574799)) (node (node (lf 47832446984211) (lf 10940039198) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 121510599237781) (lf 8389566517)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 68725718491165) (lf 140203773386943))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 1153027620231151776) (lf 1053968771877191842)) (node (node (lf 14161207443) (lf 83572547584016) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 118209782145171) (lf 139648580960286) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 8191327264458147414166) (lf 7986667575)) (node (node (lf 8117414157133615939724) (lf 138551351017536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 121510330736797) (lf 141303419248833))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707719) (lf 97926681079912863791333380) (lf 6913040457)) (node (node (lf 83417800140907063963435012) (lf 92369177608216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622097) (lf 1712209) (lf 958547)) (node (node (lf 84628054252196339615170568) (lf 1925283) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1107989974220062870) (lf 5973385289) (lf 16980599003)) (node (node (lf 1318945) (lf 819272) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 69825364418639) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 3195235) (lf 95118293082253) (lf 95118293082253)) (lf 96768366002312) (lf 1035945575395639430) (lf 1007723)) (node (node (lf 117108525670533) (lf 10940022812) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607913) (lf 5839151123) (lf 2023635)) (node (node (lf 972861642219094152) (lf 100067638165556) (lf 972861642219094152) (lf 972861642219094152)) (lf 3825541145) (lf 14967087323) (lf 9445872513900345131196)) (node (node (lf 53330676293657) (lf 14362116182) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117047) (lf 140202699579599) (lf 3309861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357598865) (lf 139652339056726) (lf 88521357598865) (lf 88521357598865)) (lf 140200551866551) (lf 8265145767599913156766)) (node (node (lf 918828891648401540) (lf 3260777) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 5436416069) (lf 1941613)) (node (node (lf 7822230220957885309074) (lf 13087506460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1466419) (lf 14698602707) (lf 1859795)) (node (node (lf 50029859676187) (lf 117659824472116) (lf 50029859676187) (lf 50029859676187)) (lf 12685107355) (lf 53332555817045) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 16913358972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691421857) (lf 123709890961569)) (node (node (lf 6493974569610265067656) (lf 3391869) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 6241755205) (lf 140203907735783)) (node (node (lf 87421443301523) (lf 13087522846) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025198314593337364) (lf 9003002017000365523092) (lf 16980549813)) (node (node (lf 981886983952621714) (lf 131953610063926) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 123709890977949) (lf 9445881518900173848766))) (node (node (node (lf 11208302727) (lf 3227987) (lf 11208302727) (lf 11208302727)) (lf 99517145063557) (lf 680003) (lf 7315693605)) (node (node (lf 29138736029715) (lf 98965710602256) (lf 29138736029715) (lf 29138736029715)) (lf 11879702671) (lf 7449731143) (lf 132507192107185)) (node (node (lf 6715326495144419672198) (lf 1335363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93696104703966975552176150) (lf 1777753) (lf 16577781943)) (node (node (lf 86441664369572614550765582) (lf 14362894422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472877) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 84122371432581) (lf 3440987) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298439) (lf 47834058006599) (lf 6912811049)) (node (node (lf 117108257235091) (lf 10201137176) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 53331750363153) (lf 1007699)) (node (node (lf 119307280507029) (lf 100066832859176) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 103971162662587912732344344) (lf 9372081034554964132026)) (node (node (lf 35736342749209) (lf 16912449608) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 140202833862875) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 139653010145376) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833759) (lf 53332690018337)) (node (node (lf 25840603766799) (lf 3211631) (lf 25840603766799) (lf 25840603766799)) (lf 1532067) (lf 12175328519692063703106) (lf 139104396091597)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 1744981) (lf 2007157)) (node (node (lf 120407194837147) (lf 131953475846196) (lf 120407194837147) (lf 120407194837147)) (lf 16845856923) (lf 68725718605853) (lf 14093884496544902398014))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (lf 1351843) (lf 141300197744801) (lf 9445746397716005191888)) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 15906513101) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 123155906297886) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 103366625961301253300994070) (lf 974951)) (node (node (lf 103914654638235) (lf 12885491776) (lf 103914654638235) (lf 103914654638235)) (lf 95507501207548606221221916) (lf 123709890928845) (lf 141304359002305))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (lf 810742502000967812) (lf 1728707) (lf 1108016365720846534)) (node (node (lf 15944596496389) (lf 117657408552976) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 16040730831) (lf 1153054011731837104)) (node (node (lf 7896026205551422750854) (lf 14228414548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 135802505322663) (lf 48934106603545) (lf 2056315)) (node (node (lf 122606352326807) (lf 15436636262) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971869) (lf 53332690001999) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 3211615) (lf 684626317392527492) (lf 684626317392527492)) (lf 1384489) (lf 127008023109831) (lf 925769)) (node (node (lf 86321931657349) (lf 10201366552) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 132505178595473) (lf 2023669)) (node (node (lf 88520954912905) (lf 116559507521576) (lf 88520954912905) (lf 88520954912905)) (lf 3825655833) (lf 123709622493337) (lf 14020088513050675216444)) (node (node (lf 53330676293663) (lf 14227898452) (lf 53330676293663) (lf 53330676293663)) (lf 69823216607263) (lf 123710025162911) (lf 3408153)))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 16107044964) (lf 123705863938193) (lf 123705863938193)) (lf 9371806279240076607646) (lf 12986944728738600452128)) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 1695939) (lf 1135037413930401964)) (node (node (lf 47830836387863) (lf 131951865233436) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 102762974726248130400632852) (lf 958517)) (node (node (lf 102815008776339) (lf 13087719478) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 68725987057693) (lf 141304358887615))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 141300197630113) (lf 9445746397715736690848)) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 118209782161559) (lf 15771877406) (lf 118209782161559) (lf 118209782161559)) (lf 1098977826827436180) (lf 122610110881991) (lf 8523800631)) (node (node (lf 6936696433977169445004) (lf 12885721152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472891) (lf 123709890863261) (lf 141304224686305))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 55531042054213) (lf 1108016365720617126)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715618958) (lf 16040845519) (lf 1153054011597390000)) (node (node (lf 31338296188949) (lf 1335396) (lf 31338296188949) (lf 31338296188949)) (lf 1107989974220161190) (lf 5973401625) (lf 8523833435)) (node (node (lf 8191210140627843104918) (lf 14227767368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401632412) (lf 53332689936415) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (lf 792726454291169416) (lf 1035945575865442498) (lf 893035)) (node (node (lf 117108257235077) (lf 138548666662936) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607917) (lf 1008921229322190992) (lf 2007219)) (node (node (lf 720660063086346376) (lf 126455112319016) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825639449) (lf 6376104027) (lf 141304224522429)) (node (node (lf 53328528777233) (lf 138552693194836) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117051) (lf 140202699612375) (lf 3522845)))) (node (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238779568160) (lf 123710025212065)) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315365933) (lf 1925339) (lf 69826572574767)) (node (node (lf 30238650327047) (lf 92369580261406) (lf 30238650327047) (lf 30238650327047)) (lf 33538661834773) (lf 9003002018649834406084) (lf 7852564565)) (node (node (lf 837756402579759250) (lf 123157516910646) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 105180088500219139439820828) (lf 9445881521099734106334))) (node (node (node (lf 2617434119) (lf 3244363) (lf 2617434119) (lf 2617434119)) (lf 55528894275589) (lf 9445602264933595480224) (lf 7315693667)) (node (node (lf 12013756563) (lf 85771570872336) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 5436465223) (lf 7584211053)) (node (node (lf 100615985488007) (lf 11275624488) (lf 100615985488007) (lf 100615985488007)) (lf 34638307680279) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 8117414157133615890572) (lf 139650862661696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138605) (lf 139103053717661) (lf 1157564759124345056))) (node (node (node (lf 79791760605864921497911300) (lf 3178841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875314855) (lf 117111747289221) (lf 925799)) (node (node (lf 83418980732527781374738436) (lf 98966247473176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605713) (lf 53331750412361) (lf 958515)) (node (node (lf 84628054252200188107210760) (lf 16107462768) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9076653868811560468630) (lf 5973385241) (lf 16980598971)) (node (node (lf 18144022470681) (lf 15435874376) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211759) (lf 69825364418591) (lf 3547567))) (node (node (node (lf 112710479126669) (lf 3228003) (lf 112710479126669) (lf 112710479126669)) (lf 96768365985928) (lf 4899528773) (lf 1941739)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 102157552558725185994768402) (lf 2023603)) (node (node (lf 972865490711134344) (lf 105565196386356) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228358203) (lf 14832853147) (lf 9445872513900345000124)) (node (node (lf 53330676293649) (lf 126458199326806) (lf 53330676293649) (lf 53330676293649)) (lf 106115691307167) (lf 122609976598687) (lf 3162407))))) (node (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 15033204832) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 9371954918371161129118)) (node (node (lf 918828892453732493) (lf 3178861) (lf 918828892453732493) (lf 918828892453732493)) (lf 1925293) (lf 5436416009) (lf 68727060930661)) (node (node (lf 7822230218758660702340) (lf 10469572636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691421747) (lf 14430134419) (lf 1859763)) (node (node (lf 10404224882845128286226) (lf 123157382692916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16845873339) (lf 68725987057755) (lf 69827243532351))) (node (node (node (lf 9463472261) (lf 3277119) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 141300197744829) (lf 141302345474257)) (node (node (lf 7674566190327676371080) (lf 3416479) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 7315628109) (lf 132507192058063)) (node (node (lf 100615582834835) (lf 10603790366) (lf 100615582834835) (lf 100615582834835)) (lf 93091568007182266614972436) (lf 9003002018649834291348) (lf 16443416757)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 139103053766869) (lf 9408965512754617893054))) (node (node (node (lf 13355786375) (lf 3277139) (lf 13355786375) (lf 13355786375)) (lf 99517413499013) (lf 811075) (lf 6778560549)) (node (node (lf 46730922074131) (lf 13087408144) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 7449862223) (lf 141303419363505)) (node (node (lf 7895918115861830975622) (lf 1597603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104730989123407757334) (lf 53332287348821) (lf 16577650871)) (node (node (lf 88521357615255) (lf 15033983072) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472861) (lf 1826911) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 3490139) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 56630687899719) (lf 925797)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 62128917192721) (lf 1007667)) (node (node (lf 88520954929289) (lf 105564391079976) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558553) (lf 123709622509781) (lf 2072701)) (node (node (lf 53328528793625) (lf 17046683720) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705591) (lf 123710025195679) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 15435874404) (lf 88521223381137) (lf 88521223381137)) (lf 140200551768223) (lf 12986944728738600517712)) (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (lf 1053944579064430754) (lf 1695949) (lf 139104396091565)) (node (node (lf 30238247673875) (lf 10469802012) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 48933972369429) (lf 1024117)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 68725987057749) (lf 14093884496544365527102))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (lf 1368227) (lf 106115557105825) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 14832738501) (lf 132507191861423)) (node (node (lf 118208171548823) (lf 10604019742) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 103367511432038939215151126) (lf 974935)) (node (node (lf 86322065875085) (lf 116561118134336) (lf 86322065875085) (lf 86322065875085)) (lf 95509714816837451367415836) (lf 139103322218709) (lf 141304358904033))) (node (node (node (lf 13355901063) (lf 3490133) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1859779) (lf 1108016365720846502)) (node (node (lf 29139004497941) (lf 123154966773776) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 14027448463) (lf 1085498367919390896)) (node (node (lf 1253401) (lf 14362632278) (lf 1253401) (lf 1253401)) (lf 135802505322647) (lf 6510288983) (lf 8523849851)) (node (node (lf 105014166282383) (lf 1925315) (lf 105014166282383) (lf 105014166282383)) (lf 139100905906333) (lf 69825498701911) (lf 3260675))) (node (node (node (lf 756683911430455428) (lf 3318163) (lf 756683911430455428) (lf 756683911430455428)) (lf 26940786663461) (lf 118211393151111) (lf 925737)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 132506252353741) (lf 2056437)) (node (node (lf 119307817394325) (lf 117659019165736) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542169) (lf 123159866687700) (lf 14020088513050138345532)) (node (node (lf 35736342732825) (lf 126458065109076) (lf 35736342732825) (lf 35736342732825)) (lf 96114251527134608856825886) (lf 140202833862863) (lf 3490073)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 16912449636) (lf 123708011454621) (lf 123708011454621)) (lf 1581121) (lf 12986944728738332016672)) (node (node (lf 113810124955783) (lf 3506547) (lf 113810124955783) (lf 113810124955783)) (lf 7315267629) (lf 1794255) (lf 1957999)) (node (node (lf 30238247673863) (lf 138548935098396) (lf 30238247673863) (lf 30238247673863)) (lf 12282388627) (lf 102762974708232082422267924) (lf 8389566565)) (node (node (lf 120407194820755) (lf 12214403126) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 68725718556749) (lf 141304358756543))) (node (node (node (lf 13221798021) (lf 3539273) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 869299194305052832) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 14832738445) (lf 9372026984762365821102)) (node (node (lf 100615985488019) (lf 131951999451166) (lf 100615985488019) (lf 100615985488019)) (lf 9002857884217955877012) (lf 122609976533143) (lf 7986798679)) (node (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399665309) (lf 139103322218653) (lf 141304224686273))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196615) (lf 46734143692805) (lf 9076870067985174806694)) (node (node (lf 29139004465157) (lf 86871619387416) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 16040714383) (lf 974965)) (node (node (lf 84628054144109948558278664) (lf 15436374118) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1107989974220161174) (lf 6510288981) (lf 8523833403)) (node (node (lf 8191210140627843104910) (lf 14362001480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298010295745849426076) (lf 69825498701855) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (lf 96768366002340) (lf 963883583311200390) (lf 909419)) (node (node (lf 117110136316053) (lf 139648178307096) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833297) (lf 1080978823360118928) (lf 2056439)) (node (node (lf 7969714099905612644488) (lf 131952670539816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362543145) (lf 6376087635) (lf 139104127525053)) (node (node (lf 53330676293661) (lf 139652204838996) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372719) (lf 122610245099679) (lf 3522847)))) (node (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 139653412798566) (lf 123708011454609) (lf 123708011454609)) (lf 11806208975238511067168) (lf 123710025179297)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 47830836371463) (lf 98966650126366) (lf 47830836371463) (lf 47830836371463)) (lf 33538930286613) (lf 8117540287063797563540) (lf 7852564533)) (node (node (lf 981871590655615122) (lf 12214632502) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977629) (lf 105181121517887267174711324) (lf 9445881521099734106302))) (node (node (node (lf 4764917767) (lf 3260747) (lf 4764917767) (lf 4764917767)) (lf 88255274378863047984037892) (lf 1153027620231053472) (lf 6778806341)) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 6376005711) (lf 62129856946257)) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (lf 93694038668630720082395158) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 1302559) (lf 589891) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 139103053652125) (lf 1157564759124345024))) (node (node (node (lf 84122371432583) (lf 3211609) (lf 84122371432583) (lf 84122371432583)) (lf 127004935774343) (lf 116561924366530) (lf 7584145481)) (node (node (lf 83418980840616371454885892) (lf 100065759117336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416572945) (lf 53331750395977) (lf 1007735)) (node (node (lf 84628054252200188107194376) (lf 16912769148) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 6510288969) (lf 17114816731)) (node (node (lf 18144022470673) (lf 876616) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211743) (lf 69825364353055) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (lf 10994736881380318609442) (lf 40136939708425) (lf 1958123)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607889) (lf 14430150867) (lf 2056419)) (node (node (lf 972865490711117960) (lf 13087703092) (lf 972865490711117960) (lf 972865490711117960)) (lf 4094124083) (lf 14967070875) (lf 9445872513899808129212)) (node (node (lf 88521357631633) (lf 15772336214) (lf 88521357631633) (lf 88521357631633)) (lf 140200686117039) (lf 140202699579551) (lf 3211559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28b60f083df0839 0x28be2af855713a9 0x27aa518c7130e95 0x27e2519c9e90a9e) (w 0x28ce51985570a96 0xd4e1a986fd06b5 0xcbe19786f50671 0xd6e07c82470792)) (q (w 0xcba51ac30f06ad 0x1e3251bc0f9048a 0x1cd41f58a398e9e 0x28f627c852e9477) (w 0x28fe15382a90369 0x29061fa83ff051d 0x290e37086e50f19 0x14b629986e10a59))) (q (q (w 0x14ce3c186ef0efd 0x1dfe2e885510a59 0xc1c39080d50649 0x1cfc2fd85388f07) (w 0x291e4588852948b 0x1fac40cc8b11031 0x35418381590686 0x292e2eb8a3a9493)) (q (w 0x21cc526c8a71149 0x29463098769149f 0x193a529c2d30135 0x295e37e8a558e0e) (w 0x296608c854d02b1 0x1e743d187410821 0x1bec380879c94b7 0x148401a846094bb)))) (q (q (q (w 0x297e28087230a3a 0x6dc0de83850349 0x298e52387ea94c3 0x29963c686e70685) (w 0x1f643ed88b5103e 0x14ba533c85710b2 0x147a534c6e30dd2 0x148228fc5270de6)) (q (w 0x149e39187790e02 0x484535c3070685 0x1c8c3ac877894db 0x4bc39f853c94df) (w 0x38c079801894e3 0x29d645888ae94e7 0x1db43c68a779146 0x29e63a787330bba))) (q (q (w 0x14ee29d86fb0a81 0x1de22a0c1150efd 0xff4147477f8dee 0x81c0be43f387e6) (w 0x29ee387874a87fb 0x29f63ac87ad0ef9 0x212253fc0f70a41 0x20aa540c8531162)) (q (w 0x228441d4a83914e 0x874103892c950b 0x2a263ac877c950f 0x2a2e1e0872514f9) (w 0x22bc546c8b110e1 0x14ac5408516951f 0x2a4627c87130a96 0x1f7e3ef88930dd5))))) (q (q (q (q (w 0xa3a449c7b30c61 0x15b44ea4a93881e 0x22744094a9593b2 0x27642b589d6952f) (w 0x2a6e40c880e9533 0xd5a54ec7150e95 0x212a54fc741081a 0x2a8e4398aa1914e)) (q (w 0x214a552c54f0e95 0x2a9e3088a8d951a 0x21d2554c363064d 0x2a0c408487590ee) (w 0x2ab63a383569557 0x2132557c74f0f11 0x17b429e4ab1913a 0x2ad637287889567))) (q (q (w 0x1dea55bc74f0f15 0x1c9c53f4ab98eb2 0x904509828e94ff 0xf843c64abb845a) (w 0x2a463978a90957b 0xd0455fc6dd0e95 0x22c44144ac186d2 0x2b163d58a889587)) (q (w 0x20a2563c659140d 0x3dc4844ac99032 0x1bf41994acb91fe 0x2b3e176828e959b) (w 0x25344f88a4113ed 0x2b4e1b1874a95a3 0x2aa256ac2fb0881 0x1b741904aa9860e)))) (q (q (q (w 0x3dc4c043218656 0x1c0c3bd432b93aa 0x1c8c4f64ad78dea 0x21bc4204ad98efa) (w 0x2b6e13f848d1016 0xf1433f86ad051d 0x96c1ac4add876a 0x2b86189833295bf)) (q (w 0xbec21c4ae381d6 0x2b9e120832e95cb 0x1df2574c7110e95 0x2bb63928aeb8782) (w 0x10fa28cc7130a31 0x2032577c2070802 0x1482406c27f0faa 0x1d041ab4af189fe))) (q (q (w 0xd4a57ac3fb15e7 0x1cc45694af784b6 0x904520843895f3 0x96c0294afb8782) (w 0xf34392877c95fb 0x2c063ae828e95ff 0x2be2538c5ff14e1 0x3c44c14af98e2a)) (q (w 0xcca565cacb01de 0xa7c1474b03861e 0x2c1e4538810960b 0x16fc584c68d0a65) (w 0x213c43b88148b7f 0x23b2586c3271617 0x181a587c8f30cce 0xdc43a54b118afe)))))) (q (q (q (q (q (w 0xf341994b138e2a 0x2c5e12a8352962b 0x22ba58cc405051d 0x21dc42748af9586) (w 0x261c10e897c9587 0x27ac10e89ae9637 0x2c7e17d827c963b 0x9e2310c6210ef9)) (q (w 0x1d2a590c22d045e 0x5da591c7130a96 0xe7c4834b258426 0x2ca62f6853a964f) (w 0xd623aac7550f19 0x1602595c6fb0e12 0x1cbc5914b2d8eb6 0x2cbe2d9862c9647))) (q (q (w 0x9fa598c74106b1 0x17cc31a480b9016 0xb2420a4b338412 0x97c13d4b358702) (w 0x2ce637a8778966f 0x64628481910b01 0x9f2284c2fb0da5 0x10fa59dc2ed0482)) (q (w 0xbc436a4b3d85f6 0x290c2974b3f8d1e 0xd0c3eb881a9683 0x2aa41b183071022) (w 0x9ea408c7310e2a 0x534147804d05c2 0x2cec59080b90622 0x844077817e8173)))) (q (q (q (w 0x246c49280189553 0x2d0e3a38358924b 0x2d1611782311282 0x2c5618787251629) (w 0x2d1e09881270031 0x11025a4c2fb04f5 0x275a5a5c211078e 0x2b2420e4b4d88da)) (q (w 0x2a5e54b88a8969f 0x16541d4876d064a 0x1db25a8c71b019e 0x16543b64b53952e) (w 0x29de53b876a96ab 0x10da5abc3e10681 0xd025acc2c90582 0x2d3e39a83e1169e))) (q (q (w 0x1074541ca831149 0x2d76076817e96b7 0x22325afc1ed11ad 0x2d86351848d150a) (w 0x22d45b1c89d10ad 0x2d9e3ac879c96cb 0xd0445a889d1039 0x226c3e5481d8f1a)) (q (w 0x1c2a5b4c005100e 0xf2c14747658eca 0x22943b64b6b8772 0x293c3b648a58fae) (w 0xc8a5b7c61916db 0x226c41e4b71860e 0x2dd62e7852a96e7 0x16ac2c04b778e66))))) (q (q (q (q (w 0xc1c1a045ab831a 0xa3a5bdc35f16f3 0x1e321ddc3bb079e 0x1f543e943cf951e) (w 0x1f5618980be8fa7 0xccc20182a7051d 0x2df61878a35066a 0x183a5bfc3150e15)) (q (w 0x292c2eb88b710ea 0x2e0e43b88589703 0xa3a570c0e715c1 0x3e458a4b85862a) (w 0x164406c8514970f 0x1d3c3b64b898e42 0x293e52786189717 0x184a5c6c3f10875))) (q (q (w 0x2aac20e4b8f9546 0x127a5c8c3251557 0x1b4c36684c90d22 0x2db43094b938896) (w 0x1b4c15286ca96db 0x2e5e5468612972b 0xd84536c73b14d9 0x1b2c5ca86949733)) (q (w 0x2e763b0828e9737 0x1fc2541ca830ed5 0x115428947f18fba 0x2e8606888fe973f) (w 0x14525d1cab11151 0x22a4427876d0dca 0x204c40a87d90fb6 0x1f343e580048fb7)))) (q (q (q (w 0x1f3638c87da8f97 0x1ba43ec884d0a29 0x1f343b683251152 0x2a045ba47d98e32) (w 0x1f6e27c87330a2a 0x204e16482c10871 0x1b3436984ad0d29 0x213e26d86d2909b)) (q (w 0x278a5bac18b03a9 0x1f625d2c9db0d0e 0x20344484ba78742 0x98c5c283569753) (w 0xc3c1984bab845e 0x3541b78ba6975b 0x20863ee8820974f 0xc9a5d7c259051d))) (q (q (w 0x2ec606a8361060e 0x9fa3eec7dd102d 0x1f34192481796d2 0xdbc1d086e716d3) (w 0x2e9e06a8719174e 0x9fa5d9c71916d1 0x2e8c28a4807900e 0x265a5dbc769176b)) (q (w 0x12325dcc96b04ba 0xec4147483d907a 0xf241db828e9777 0x2efe0c68580977b) (w 0x29225e0c2a70665 0x292639a811307d6 0x23225d0c0d51741 0x1462271c4e309ce))))))) (q (q (q (q (q (q (w 0xd1a3ebc7d71096 0x1e32425c7350226 0x2a843f64bc38dce 0x1f1c3e28004978b) (w 0x1f1e1f5884a8f8b 0x46452c8a630a61 0x184a425c4f90e76 0x4342964bc783e2)) (q (w 0x2e763418b9c9793 0x2f2e28a8bc502b1 0xe3a5e6cbc50a29 0x2e5c5bb4bcf862a) (w 0x1d643cf4b978b9e 0x2f4e27c8b7697a3 0xcfe1a386e3067d 0x2a21a3c1151241))) (q (q (w 0xc5c3854bd580f6 0x62405f4bd78a06 0x1e9a5edc0e917b3 0x9744b34bdd880e) (w 0x16f429049679326 0x2f860c681b897bf 0x2da25f1c1db02fd 0x2da638d83a901b2)) (q (w 0x2db2555caab0645 0x2f9638d83a903c6 0x2ea25f3c6870ed1 0xafc37586a30456) (w 0x1afc1cc831d0982 0x1e2451c8675053a 0x225c3b4876d0c1e 0x21dc4518871116a)))) (q (q (q (w 0x215c42c88b1113a 0x13e45e987db10a6 0x163c3a7871b0e66 0x130627f853c8733) (w 0x21b21ccc5cf0731 0x2923edc48d150a 0x1d845ee48538596 0x26e165809a90af)) (q (w 0xccc42cc3bd1775 0x227615383d490db 0xc9205dc0bb0a15 0x13fc29148b19536) (w 0x2da62cc8b68950b 0x2ea62ee83e50f19 0x1b325ddcba30ed9 0x2725eec6d3095a))) (q (q (w 0x15344254be98596 0x273c05d870a9097 0x2ee341849d0d02 0x2fae00a8011028d) (w 0x40a5f6c0d11201 0xa7c1984bef816a 0x2fc6152877b0e06 0x2b6a5f9c5990a29)) (q (w 0x104a0c1c183030a 0x14e20c2c281050a 0x141c29f4bf58bd2 0xcba5fbc7470276) (w 0x1e825fcc441053e 0x2fee3a383fb0bd6 0x2ff62a1861f0a7d 0x2ffe51e8a810a29))))) (q (q (q (q (w 0x30061e08a2510b1 0x300e1d983c3051d 0x55a602c5f30f41 0x1c7428b4157979a) (w 0x2ed65da876c979b 0x301e38c874f0b32 0x92c1984c0981a2 0xd62605c2850622)) (q (w 0x1ada606c04f00a2 0x1a8456d46b789a6 0x15f40d1469f8d3e 0x303e022817c8d43) (w 0x3cc0bf802b0669 0x28ee2ee8a3a9823 0x300a609c2e9087d 0x305621f844107ee))) (q (q (w 0xba41478c031719 0xfca5c6cc1505ea 0x305e21d844105ea 0x18d260cc4e90c69) (w 0x4d45a24c1b8bda 0x13a42f48634968b 0x13bc2da8636983b 0x178c2d28630983f)) (q (w 0x60e04681829843 0x195a611c59914f1 0x1ba612c69708c6 0x5e41ac80450052) (w 0xa40bc4c2782fa 0xe0444e4c2982fa 0x10fa44ec3350666 0x1c0c1994c2b8582)))) (q (q (q (w 0x160c060877d185b 0xa3a617c5130a2e 0x11041f883f705ea 0x98c1aa4c318876) (w 0x30d633188ee9867 0xe3a61bc3f1051d 0x2d9451e4c398316 0x30f633588ec9877)) (q (w 0x30fe3a083fb06a9 0x1302620c6250a79 0xac1974c438ace 0x1ecc5fd4c458052) (w 0x311e1bd8c3c97f7 0xccc14f80f30495 0x3126136830f175a 0xdac625c66f1349))) (q (q (w 0x10dc21d87bb1892 0x126c3b24c49843a 0x27723b2c44d089e 0x98c626c6710cc6) (w 0x2d1c2b68c10989f 0x313c42c89cf0176 0xc3c10e8351026a 0x31463a28c4c989f)) (q (w 0x312a627cc4f146a 0x2164160843f0f76 0x8741b58c4f1346 0x11413349a39892) (w 0x31261998175061e 0xb241a5804d04cd 0x313e33889969897 0x1a0c33e877b1449)))))) (q (q (q (q (q (w 0x2eb4220829f051e 0x15ac0be4a259802 0x1c2c539850b008a 0x1a0c24e8681139e) (w 0x3dc14f828f0a17 0x31245d6844101c6 0x27fa341c30f043a 0x15b42b589f11846)) (q (w 0x5f40228a729803 0x289c49a8c0102f2 0xefc42c89cf1226 0x289438786830722) (w 0x38c2854683843a 0x994626450b81ee 0x3124285876514e6 0xd3434187b9084e))) (q (q (w 0xc3c1fc83fb07e2 0xb24625836b189e 0x87413689a307b2 0x59405d886c8a17) (w 0x1d141aa835907ee 0x15b4285830f189a 0xb0c58240bb8ad6 0x1a0e1b58c4e82cb)) (q (w 0x4842ee8c3b1475 0x11c329486d8e76 0xce418881649227 0x1a0a19cc4410666) (w 0x1ee451240bb8176 0x24d61fb83f10ece 0x268e1878c5106b1 0x2d1c1a789cf0ec9)))) (q (q (q (w 0x30fc1f889351346 0xd3e10e830f1822 0x27323b2c0f70a45 0xd545a387450cc6) (w 0xc3c608834f06a6 0x1bfc3cf434f843a 0xcc249ac73d0cae 0x1d924d1c6f10e0e)) (q (w 0x1e7a4e6c72709fe 0x12b431b49cf858e 0x1f4e3e98004944b 0x14ea539c73d0c9d) (w 0xba442c4b058bc6 0xfdc61583549803 0x1bb41a8834e9847 0xfc40b243518d06))) (q (q (w 0x216421d8441065e 0x8740bc83511846 0xd3a1a8c683061e 0x272a1a7c6830a16) (w 0xbcc6138b470cd6 0x10ec22083f1051e 0x9b41a8885901e6 0xc3c1a786ed1846)) (q (w 0x284a1a7c21d0d06 0xd3e1a783518cd6 0x142e337866b1429 0xd3e1a78b478f76) (w 0xd4442c8c310a15 0x2d1c376830f1846 0x1a0c10e834f0176 0xd3e13283588177))))) (q (q (q (q (w 0x110421f83f710b1 0x2694090893686a3 0x2d1e3998ba88d07 0x29e2209c3810825) (w 0x102c58c4c2387ca 0xb3616683549633 0xc3c51a82c906b1 0x30ee27486d2984f)) (q (w 0x26d2624c7451865 0x1d1451a4c4b8cd6 0x28d46138412989f 0x2ec1bb8c4a8827) (w 0x2f065e083348177 0x314600480070299 0xd4a417c831105d 0x2c6451a4c538582))) (q (q (w 0x309c5be841298ab 0x3152209c30f0666 0x1d0451a4b7d8e82 0x2ec6234c5587f6) (w 0x311e5ce879e8177 0x522604c4f91811 0x10fa0a4c14b001e 0x40a0a5c20d07e6)) (q (w 0x2fca62bc00f000e 0x3166387854b09f2 0x25525a2c33b1689 0x2ee05d8c5b8cd6) (w 0x260262ec5af0a41 0x2ec62fc3730ce2 0xf141da828e8177 0x1c8406c8bf298c3)))) (q (q (q (w 0xa0414583d698c7 0x31841638bd098cb 0x31a6381879e98cf 0x314e1fb8c53087d) (w 0x148a5ffc4f917fd 0xfe41a94c6b805a 0x1fde41887f698db 0x25ea53bca771471)) (q (w 0x2ea21b5c37306d6 0xe8c4804ba98e9e 0x1ab45ce4c6f934e 0x241a638c7a50f42) (w 0x20ca639c9e50746 0x116e22d848d16e6 0x20ce187812d153d 0x1a9442b8a9318e1))) (q (q (w 0x30046184a938e7a 0xbd4220435186a2 0x101c3d04b73877a 0x1dea600cb9d051e) (w 0xccc19c87030cfa 0x1e9219cc3c10876 0x26823d1c7a30dee 0x5323d2c9310242)) (q (w 0x28e263ac30f0626 0xaa41254c778bba 0x135c5294c79805e 0x2fa60248be894a7) (w 0x31e204dc0490135 0x19fc35c4c79845a 0x1ad633f86b48d73 0x11e223ac44b08e9)))))))) (q (q (q (q (q (q (q (w 0x113c31d44798896 0x11de22584768c77 0x118222fc44908bd 0x8bc13344618892) (w 0x9ae117826a84cf 0x11ea134c22f04d1 0x19f4349447b8896 0x19f633e86948d27)) (q (w 0x932125c22d0495 0x8b4124424d845a 0x1a562b489cc8493 0x1ada0b2c22d02c9) (w 0x19d4345467f8cfe 0x8a611482528d17 0x11aa129c44509f9 0x19dc351446b8886))) (q (q (w 0x18e633c863889fb 0x1e0a113c227047d 0x1c845d8423f86c2 0x1a8e2a38bd28cf3) (w 0x1e3235bc7270ec9 0x1cd455e47658e56 0x273639a8b568f07 0x2ea255ec71917e5)) (q (w 0xf2c5f84b578e66 0x2ec63998c769753 0x2922533c73514cd 0x1d145d54a4986c2) (w 0xa1e1438b929757 0x30225c9c28d1815 0x126c52f4bd38a9a 0x2b063988ac094bf)))) (q (q (q (w 0xe6240ec7351039 0x16545f243998a8e 0x2ede38c8bb697cb 0x1d2a5f8c43118cd) (w 0x19dc34f4bf38e56 0x2bee1168afa8d3f 0x12604c725185d 0x1f2400247d18fa2)) (q (w 0x163e780048f93 0x9fa3e7c80304fd 0x202413f4803900a 0x201641c848c84ff) (w 0x1232404c83b0919 0x21042464839907e 0x1236421848c9077 0x94a41fc84504a5))) (q (q (w 0x218c2bc4253908e 0x210e43385789083 0x18e22bcc8650af1 0x21fc31c484590fa) (w 0x18e643d8638908f 0x1baa431c8950dd5 0x225c37548659132 0x210645388408dd7)) (q (w 0x1fba431c8a710c5 0x21dc42147ef90ee 0x1fd641887f49087 0x1ff23f1c8310fc5) (w 0x227c3e747fd913e 0x201644f88048f9f 0x200a3e4c8a10f91 0x228440448039142))))) (q (q (q (q (w 0x18e645086389013 0x1fe23f3c89b0fcd 0x226c43047f99136 0x20fe44d883e9063) (w 0x2212422c89b1089 0x223c0024861911e 0x9fe447827e800b 0x1fca41cc88f1071)) (q (w 0x21bc3e847f390de 0x20ee437883a8fa3 0x6224ac4950031 0x112400c444d889a) (w 0x112e22580188893 0x62227c44f0031 0x126c00c44918922 0x219e4b480188937))) (q (q (w 0x62437c9cb0031 0x270c00c48779382 0x21f64d5801890f7 0x6243fc9d30031) (w 0x271400c488593a2 0x22564ca8018911f 0x6244bc8e30031 0x25fc00c4899938e)) (q (w 0x227e46380189137 0x127a00cc9050031 0x251c24f4017802e 0x36006849e9143) (w 0x2282009c013093d 0x8cc31d449f92b6 0x113e119844e8c77 0x18e2423c22b108d)))) (q (q (q (w 0x8ac42246398456 0x211649e88668457 0x21da433c95510dd 0x253443d486f9296) (w 0x21ee4a1887c90ef 0x221243ec96110fd 0x253c447487f92ba 0x223e4a08894910b)) (q (w 0x226244ac8d9112d 0x24fc44d489792a2 0x226e460889e9133 0x2ea200cc8fb0031) (w 0x2eac1a9489f8e4a 0x229e2498a5e9143 0x2e2460c42317e1 0x49c43d40b9861e))) (q (q (w 0x19ac4ed487b8262 0x205a471c671118f 0xc9411c830b0612 0xac12542398642) (w 0x205e19a8bc10617 0x241609881270891 0x251e1ef81210685 0x256e12e87450ca5)) (q (w 0x22e44b4c8210685 0xfac51d836312ff 0x26563978121060e 0x26ae2f285ef0025) (w 0x1a4c4e0c2af0ef9 0x147c25887011387 0x16bc29387230a42 0x2f041ea8332938b)))))) (q (q (q (q (q (w 0x2bca4e3c7030ec2 0x154c4ea49cb9632 0x1c444f649d18a96 0xdc44bd49d38e26) (w 0xf7c4d44a3b86d2 0x91419a4a5f87ca 0x1c945d5c30f1753 0x2634333898897e3)) (q (w 0x28643338a2a9817 0x267c33389a4985f 0x279c3348a1898cf 0x24bc334892698ef) (w 0x199c33689da98f7 0x31fe334899698fb 0x19a44ea4c81933e 0x199c5144c8393da))) (q (q (w 0x152c51e4a29942e 0x152c4364c858e5e 0x271e37789c6990f 0x322632c86671435) (w 0x322e595825b0899 0x285a4e1c9c30ef1 0x18b2646c70f0e22 0x140c2244c8f89d2)) (q (w 0x249c1ef89969923 0x1c4438a89889927 0x147425889c2992b 0x1c8c5378759192f) (w 0x19a44c44c998b5e 0x19a44f24c9b9302 0x60c0e24c9d942e 0x23e0e2808f0386)))) (q (q (q (w 0xd7c18388b114d9 0x299c51e418387be 0x1a9412e864e8387 0x22c61ff843e838b) (w 0x30da460cc611182 0x110421d82e705e6 0x30de1fb843e94db 0x29b65368c6105ce)) (q (w 0x292460c8c10875 0xcc264fc2c3059e 0x2e4c1888ca18066 0x227c161828f1727) (w 0x328e19c84410876 0x32961978c790379 0xcc425a82ab0d25 0x1bdc37e877b0efa))) (q (q (w 0x1df41528b00994f 0x1b9c5d94b018a66 0x1d643d047d98fb2 0xf043928ca29767) (w 0xcc155824a9947 0x1df438183310666 0x2e4c1994ca98a66 0xb9c1474b938622)) (q (w 0x43c3e54cab85e6 0x1d562e58754995b 0x14fa657c0e710ed 0xc4461c4cb18e02) (w 0x32ce4e9874a9873 0x1d6c2fb85050b55 0x141c09c80be8b57 0x39c0c483130bef))))) (q (q (q (q (w 0x32de5478612996b 0x16162c285cb0eaa 0x43c3aac30d0685 0x5041fc83569973) (w 0x184a65dc747061e 0x10044904cbd8b96 0xfec49d4cbf9352 0x145265fccbf07f2)) (q (w 0x21c45508a751486 0x1df2660c61310e6 0x9fc4124cc38eba 0x143f443af875e) (w 0x1fa62c48cbc800b 0x21f2412c29f0495 0x32f6513800d0026 0x292662c7ad1765))) (q (q (w 0x32b2663c09100f6 0x50c43e4cad822e 0x208453a8a649993 0x288a532c87910e2) (w 0x288e33a867b0ed6 0x209a1d6c8230759 0xfbe1be83ef04fe 0x1182411c3d90879)) (q (w 0x6f429284b30062 0x1da2018c72701fa 0x1d4c3b648278cf6 0x1eb455c439b8736) (w 0x332e3d48b668ea7 0x31c2666c40d1765 0x1ec41fd8439077a 0x209e33a8826999f)))) (q (q (q (w 0x2c0a002c00501bd 0x1b4a06fc7250782 0x137441e4cd18d4a 0x1c941e08bac99a7) (w 0x335e1fd843899ab 0x269c4c987b71349 0x31c061859e99b3 0x20f441c87cb10d6)) (q (w 0xcdc381877c818f 0x19ec33b87888b3f 0x167e392859e8cf7 0x27d241cc6a50f45) (w 0xdc224486b8e4e 0xe5c1ed841c99b7 0xf6e131835c872f 0x219a66ec68f0495))) (q (q (w 0x337e00680170026 0x1e843d386a50f85 0x21ae392886a8f87 0x1492670c7471469) (w 0x336a671c4ff01fa 0x1442a14cdb845a 0x174c3c64ce586ba 0x33a61f1841e99cf)) (q (w 0x1712675c7570f15 0x2d9a676c523095e 0x1a3c55c4cef8d56 0xcca678c7250796) (w 0x1ea45444cf3860a 0x222c3454a898e4a 0x224427e488b9076 0x1aa4131864e99eb))))))) (q (q (q (q (q (q (w 0x33e633589fa99ef 0xfec66782f518e1 0x2212667c7b10e82 0x27fc00b800d0026) (w 0x33ee37f87a693ff 0x1e3e3c886df0f1d 0x31c23c8c41f115e 0x311a638c7b11482)) (q (w 0x1ec417a82e91482 0xefc07e8b02988f 0x29d43c64cfd8e4e 0x34061f4880a99ff) (w 0x1182681c6c50ef5 0x34162908523095e 0x2e2a683c00901d6 0x190c3b44b5b96b6))) (q (q (w 0x34265508a4d0a26 0x1dea65bccb71471 0xa3c5b58d0b8d1e 0x343e3a78b6c9a1b) (w 0x342304d118bae 0x148429184af1a27 0x345e37f864e9a2b 0x34663ce86ff0c99)) (q (w 0x20f2541ca830839 0x33022e9c5d30b96 0x32f268dc59101a2 0x1e2a65eca27002e) (w 0x17fc4934d1d8e6a 0xba41474d1f93ce 0x8b41984d2185ea 0x33c45204d238462)))) (q (q (q (w 0x34962c789a699e3 0x349e07e80ff0031 0x288400b801310fd 0x20a440c83429a53) (w 0x34b6075844a9a57 0x349a532c73514c9 0x1a0431d4d2781d6 0x184c55185148c77)) (q (w 0x328665083328d03 0x1132697c2d10d69 0x2a3c3c44d318a0e 0x1aac5cd4a8f8c26) (w 0x1a342dc8a6e9737 0xbac04980a89a67 0x30ce2048c329a6b 0x34de07e8bbd0665))) (q (q (w 0x1dec6508cdd0661 0x33a269cc6f70dfa 0x12c42304ce985b6 0xf7412883409a77) (w 0x9c05442518e72 0x175430b43418156 0x1ce612a83548bab 0x342269ec5f50a71)) (q (w 0x21cc3a586df0dc2 0x34fe3898bfe9a13 0x6926a0c3a10ed5 0x19844b54d43816e) (w 0xef45fc4d4592ea 0xce25fcc7b31482 0x351e3dc83398e4a 0x1de2310c61d0c41))))) (q (q (q (q (w 0x19b44bb4d498f6a 0x35362d7851e9a97 0x5f4084800f00dd 0xfec3a088c09a9f) (w 0x31846908c369183 0x25ca6a8cc31076a 0xd3a6a9c96b0cd2 0x4d40bc434f8e8a)) (q (w 0x352e6a5896a9aab 0x311e39e86a5188d 0x14fc2f4804708f1 0x4bc5594d578a7a) (w 0x1144894ab38ad6 0xd64022817a9227 0x184c546852e9ab3 0x10e43628752951b))) (q (q (w 0x1b165e886ad18c2 0x2f962eb874f17c9 0x25aa130c26106a5 0x22944594d5b8cda) (w 0x16541d48a390e9e 0x23063d688c0914b 0x35426aec7ad17a1 0x1940bf4d518f6e)) (q (w 0x4d4595853e9abf 0x358e26884789ac3 0x1944224d658a7a 0x814095817c9acf) (w 0x290421d4d6980be 0x34e46534d6b96e6 0xcd45e0824a9a73 0x5e4021817e8497)))) (q (q (q (w 0x2db43728a8c9adb 0x293e52787709adf 0x1c544b14d7189ce 0x35d62e387a09ae7) (w 0x34ea6bbc7270665 0x1e046bcc525006e 0x35ee19987030e12 0x5d238ec71d173d)) (q (w 0x28e25cfc0ed00ca 0xb441664d7d8e66 0x35fe27f853e859b 0x9a2362ccf10d89) (w 0xf3c3094d81809a 0x1e841668b9c9b07 0x2bc2166cb190f46 0x16bc2994d858ace))) (q (q (w 0x29b610f8a6c9b0f 0x2fca6c4c1431afd 0x15dc28a4d8b8e1e 0xdb43a54d8d8aea) (w 0x28c26c8c72f1b1f 0xdd43a54d938aba 0x15746cbc7131b2b 0x366e3988b129b33)) (q (w 0x367628e80350a41 0x336a6cfc06916b9 0x368619783330626 0x146606885910a31) (w 0x7626d1c6ad0f45 0x1cc43a54da585a6 0x36a62a2874a9b4f 0x36ae4e48669137d)))))) (q (q (q (q (q (w 0x36b62e881e31519 0xd8c54e4daf8242 0x29fe2b68a7e9b63 0x364a6d9c55d0e95) (w 0x15546c84d938e62 0x36de3988a7a9b6b 0x155c5894db986da 0x36f62b0874a9b77)) (q (w 0xda46d34dbf8e2a 0x370627986329b4f 0x1c3c6d34dc38f6a 0x371e2af8d9a9b8b) (w 0x369a6e4c54f1b89 0x1a943ce4da78a9e 0xda43a54dcb8e7a 0x13fc2b48a709b9b))) (q (q (w 0x373e2a9874a94e3 0x374635585ef0f45 0x14fa6e9c0d90649 0xf1c2994dd58e86) (w 0x376617d8b4a9baf 0x195a6edc20702f1 0x1bb453e4ddd8d62 0x378617d82769bbf)) (q (w 0x378e35586010f45 0x31724b4c96910b5 0x134429f4de58e46 0x13443034de78a7a) (w 0xd0a6f4c53d0a7e 0x37ae183811306c2 0x816102806b02e9 0x148a28cc5590a31)))) (q (q (q (w 0x14826f6c521095e 0x11b45224ced99da 0x37c6695841c9bdf 0xe361c683890f41) (w 0x14f26f9c74f0f05 0x14ea6fac539009e 0x4fc2a14df788de 0x37ee34684609bf3)) (q (w 0x34be3ce8d2f0f41 0xc1c38d835f0649 0x37fe031827a9bfb 0x1d2a55fcabf0685) (w 0x3c45ef4e018db2 0x13fc2b48bdf8e46 0x38161f984369c07 0x36d2703c1e70c25))) (q (q (w 0x1c046fa4e098e26 0x28942994e0b8dee 0x1ee410e8630944b 0x383e18383249c1b) (w 0x36e26dac70f1b69 0x79420e4e118ac6 0xc4c28380be9c27 0x148270ac12901c6)) (q (w 0xb2421f4e178a06 0xf845ad4e1984ee 0x37de0998df69c37 0x13413c4e1d8bd2) (w 0x2cb62f18b2c9c3f 0x1102575c7b915d5 0x1d7c2c04e2185f2 0x13343d14e238bca))))) (q (q (q (q (w 0x1c043bc4e258996 0x1c8c25484ad0a3a 0x38a610e86349c4f 0xd0a715c2090c11) (w 0x14146fa4e2d87c2 0x2e9e2ac8ba69c5f 0x38c62e783e114cd 0x3662679c0c119e5)) (q (w 0x7dc20e4d998e62 0x38d612b827a9c67 0x2bc271bc4790a71 0x14f2578c0f70ad2) (w 0x1d645fd4e398a0a 0x38f612e82789c77 0xd726acc1311ab1 0x1cbc5524e3f8e8e))) (q (q (w 0xd4a721c7151c83 0x1c8c28e4e4587f6 0x9741ac451d8b5e 0x3dc39383349c8f) (w 0xb401a817a9c93 0x1140238d60806b 0x124c3034d618e8e 0x13063a384c08c0f)) (q (w 0x33ba725c21302e9 0x10341ae4cef8bde 0xdd454e4e4d8e82 0x39461d0841c9c9f) (w 0x1ebc24784e91735 0x394e53483449737 0x4c006801710ed 0x101c61c49f193e2)))) (q (q (q (w 0x38c07988769873 0x14f42398d309cab 0x2b3a698c7430a76 0xb9413d4acf85c2) (w 0x1d141aa4e5784b2 0x2e240f18b8e9cb3 0x1cf43264b8f8b22 0x19443a184769cb7)) (q (w 0x1d145bf4e5d8c9e 0x1a9439e865496ff 0x163c3a78a509cbf 0x1d3c5474e618e32) (w 0x7b445f4e638b1e 0x7ec5af4e6583fa 0x1b7436b834296bf 0x4c00b88948daf))) (q (q (w 0x1f52733c8f1001a 0x2cb23eac50301d6 0x68a596c5a30a0a 0x1eac6024e698712) (w 0x286a735c7010df6 0xd0a736c6610cda 0x206408c873b14d2 0xe041474e6f948e)) (q (w 0x39c63be8779055e 0x34a6510800d1a51 0x9d2739c54f0c25 0x9d2013c02f004e) (w 0x34f273ac0330052 0x74a69ec73f0a0a 0xea45aa4e779cd2 0xde43a54b558e9e))))))))) (q (q (q (q (q (q (q (q (w 0x39ee2b781789cf3 0x39f609a856b0a75 0x39fe16984d70d69 0x2d1a740c72f1461) (w 0x2e0c45b874b0db2 0x1b6c3a54b478e56 0xde45a386db8a5e 0x2d1e2ee85550e56)) (q (w 0x3a0e060858317fd 0x3a162ca83a316d9 0x14fa39cc3f70e71 0x3fc5d44e87826a) (w 0x50c56f4ba98e4e 0x3a260798bf095bf 0x9e2745c6f3017d 0x2d1a746c2450052))) (q (q (w 0x2dc0a34b47822a 0x86c0554e8f84b6 0x2ad42974e9189e6 0x35866b0817c956b) (w 0x3a4e39285af15e1 0xcd24a9c66912a5 0x1a4c3bd4e958e12 0x254c4a44e978b66)) (q (w 0x254e103843a9293 0x3a66352873d17a1 0x118274dc24104ed 0x87421f4e9d800e) (w 0x1d3c2e787889d3f 0x3a8e2aa874a9d43 0x3a9632884c91cb9 0x304a702c2071c09)))) (q (q (q (w 0x35ac5b988591482 0x35ae1fd8b3c9827 0x3a9e32784d308ed 0x3aa6098806302e9) (w 0x1a4a753cea712b5 0x3182755c4b90562 0x65405f4ead8d5a 0x3ac626586369d5f)) (q (w 0x5fa759c3e50839 0x160c2994eb580d2 0x1b5426686b89d6f 0x13bc36a46b98d9a) (w 0x36fa75dc68d1d73 0x16cc5124dbf86ea 0x86c2798634944b 0x1c8c2b38c5c9d7b))) (q (q (w 0x1cac5894c5d89fe 0x3b0638a8bf29d7f 0x8aa216c42d06a5 0x111c423422b888e) (w 0x18e62238638908f 0x395274cc7a91d31 0x1c9c5784e5581ee 0x338e3938ce295e3)) (q (w 0x30ca0e2c73d0389 0x12ac7134c338e8a 0x36263a38d889c4f 0x2b7a575c72515d5) (w 0x169c4534adf8e8e 0x251e39d8946914f 0x341a4e3c759138d 0x7a46744d078e4e))))) (q (q (q (q (w 0x126624c8b9a99d3 0x2bea5aac71b16a9 0x1eac64c4afb8f5a 0x32663768ca69737) (w 0x34e2653c7271a6d 0x1cbc69f4d378dda 0x32a63928ca89a73 0x33c2609c7b11825)) (q (w 0xb8470c4cf18f62 0x29b63dc8a6c9a7f 0x3422686c7251a19 0x1d041664d098e2e) (w 0x386639d8e52859b 0x1f0a55ac7331569 0x7c468d47c38e7a 0x1b163d886c49a37))) (q (q (w 0x1c6038800700e5 0x1ce08280090215 0x41632886f90ca9 0x341a085c3771aa5) (w 0x1ccc75046518a06 0x341e2a58d388cab 0x346a452c71b1149 0x1c9436245598ab2)) (q (w 0x234432c88d28d8b 0x12bc25981ba9a37 0x12ce1208cd48377 0x167c29987011af1) (w 0x16f407e83cd15fe 0x31346a2459f8e46 0x34e675581bc95ff 0x17bc3ce4d458a66)))) (q (q (q (w 0x35e637786ed0d62 0x4341a48d751479 0x1a7c1154d758e06 0xa7415f837d100e) (w 0x209c3b48d7d0f12 0x29344318841116e 0x2cc51e88551706 0x1cd46d5830d0236)) (q (w 0x2ce4a484f90e32 0xa7415f837d100d 0x209c3b48d7d0f12 0x21545c18a4d116e) (w 0x1f1423481230a62 0x1cd46d587e50fce 0xdf4680422b9292 0x209c3b48d7d053a))) (q (q (w 0x21545c18a4d116e 0xa74403469f9292 0x22cc451867b0ed2 0xdf41f488630fbe) (w 0x1f9e4a48735067a 0x123406d81a91085 0x29344318827063a 0x1f9c3c688b3116e)) (q (w 0x14ac2328467108e 0x1f2c3e887d30d3e 0x1cd46d581230232 0x61a06dc9490456) (w 0x1a6c41d85790352 0xfa43e788870d16 0x35f43c4829d06fa 0x22dc3f988270ed2)))))) (q (q (q (q (q (w 0x2e0c5b1869f149a 0x2cc06d8a3d10aa 0x13e438c87351b56 0x115c22a854910da) (w 0x1f7a059c94908a6 0x46c19e87d3108e 0x14bc6be846908ce 0x36ac5238a750a56)) (q (w 0x145206dc9490e6a 0x228c424876d0166 0x1c6422a845701b6 0x13f2059c4f90a92) (w 0x203444888470d0e 0xdf41f4829d0dd6 0x1db42328467067a 0x35f43c4867b0ed2))) (q (q (w 0x29d4455852b0a5e 0x144c4248ac3148e 0x152438c87350166 0xc9a059c94909f2) (w 0x1eac5b340db847a 0x6a63d78dc0830f 0x3862115c4b10a65 0x18c218ec819148e)) (q (w 0x1d0466643278ae2 0x5645318a3c867b 0x1db45d18abc8af3 0x19ee38c86e70dd2) (w 0xac40b80630899 0x337a343c22d0e12 0x1d04385469f9426 0x1a3c1e585328dd7)))) (q (q (q (w 0x18c12d82788e17 0x4cc094887c8fcf 0x14f42688b108fe7 0x19ac4bc48278a7e) (w 0x21060318e349077 0x914120887d051e 0xc441898961144e 0x21f4031827c9087)) (q (w 0xc4c421832f01e6 0x3c00381089087 0x1cdc2338530908f 0x1cde07f8d2c88cf) (w 0x5e2431c0f31abd 0x5fa436c12901c6 0x344245bc56d043a 0x276c49387170b2a))) (q (q (w 0x25e64f2890713ce 0x1a4513c42f04f9 0x298e07b8245065e 0xbec50986671441) (w 0x2c4621f8a21959e 0x2c588843104f9 0x108c13e4ba3848a 0x108c1888ba28847)) (q (w 0x298c122832f1752 0x1492211c0f700d2 0x126c22485c58b8a 0xc4c70f8a638922) (w 0x1c9c19a82310e12 0x14925d1c3bf0782 0x17445024ccd88c2 0x173c49d4cdf8bae))))) (q (q (q (q (w 0x288266fccdf1256 0x26a2680c22d0762 0x37fa696c72b0e62 0x2e8c6afc04d1a02) (w 0x370607b842302d6 0x386650a866913c5 0x9645074e1f98fa 0x38d633486611576)) (q (w 0x241c60981e312f1 0x31ec13d8e3513c2 0xefc1d883c10722 0x4946808e1f045a) (w 0x15143938dc114c6 0x8b40b483bf0782 0x3dc211816b1746 0x34063308a1c92f3))) (q (q (w 0x25e42818d5f0899 0x108c07b8ba3045a 0x289c0ba497982d6 0x1c241898a6300c6) (w 0x3dc39383350462 0x289e1df83c10846 0x284c4f0c66913c1 0x2e8e420844c9427)) (q (w 0x2e8c420c84114c5 0x21641df83c10e4e 0xec42118a13159e 0x3dc4bc8a27045a) (w 0x124c2be8ccc9747 0x357e28187d50342 0x1c9c0ba82071746 0xefc1d8842301ee)))) (q (q (q (w 0x1c9c6af4ba392f2 0x1c9c3438a629abf 0x1712343c22d01ee 0x1acc08245c588c2) (w 0x2e946b888c89b83 0x323473689e513c6 0x1cbc398899a974b 0x2e962a28ba49ae3)) (q (w 0x38d64878669120d 0x7d468d4e53877e 0x1ef46e08ba51ca6 0x36925d2c3c10722) (w 0x180e3d886cf0c06 0x160c25a84ab174a 0x28a268dc48f087e 0x180c5d28e530b2a))) (q (q (w 0x346c29284b10952 0x10fc2e2848f08ee 0x1f546af819707e6 0x1ac03186870a06) (w 0x2b3c5d1817304e2 0x289c1168a1310b2 0xf041d883bf12f2 0x108c07b8727077a)) (q (w 0x194c73645c58ad2 0x348c6ff844b10de 0xccc18987070dfa 0x180e17080f70e4e) (w 0x95c12c8e6d10dd 0x1c9c07b83330626 0x25e635987a68fab 0x171421187d50c05))))))) (q (q (q (q (q (q (w 0xa3c4f08aba8c07 0xccc1888d230c06 0x3dc2e2832f0482 0x136c5c046038e4e) (w 0x32746408c7b0d9e 0x19f429285831086 0xccc384854508c2 0x3dc581832f0482)) (q (w 0xbec3d887b70e4e 0x19f46ff84908cfb 0x348c21b8b5905a2 0x1c9c07b83330626) (w 0x844420449185f6 0x1c2421187b70922 0xccc188828f0626 0x180c17d8a131c0a))) (q (q (w 0x348c07b832f0482 0x9ea248c5c50e4e 0x124456a881302e6 0x180c17d8a13051e) (w 0x348c19783110482 0x3dc39385c50666 0x17741f58b408923 0x19a44ec45c58242)) (q (w 0x12462488603940e 0x281a33ec25704e9 0x49444b47d58cd2 0x9ec6ff86869083) (w 0x1a1e1df83c10846 0x210e217827302fd 0x124442186510d0d 0x19f4147468781ee)))) (q (q (q (w 0x298c24e8063159e 0x8c4384831319da 0xef41e083b1077e 0x3dc393832f066a) (w 0x298a33ec4910846 0x1c9c1e08651089a 0x134554822d0846 0x3dc33e827102f6)) (q (w 0x1a5463a48438922 0x13442183331b42 0x9c40bf817b040e 0x19f424880f70e4e) (w 0x33b424e80b89087 0x4cc6b682070422 0x148c224806302f6 0xccc18984910e12))) (q (q (w 0x3dc33e822d0846 0x10d46ff40b98e4e 0x2d2434980b90ef6 0x148c2248d6d00c6) (w 0x1c0c38483131bda 0x108c07b87270666 0x19f4120822d0922 0x19f442186871086)) (q (w 0x22fc0fa88f88173 0x78c0f588bc8847 0x157c4eb44238846 0x3ac431844358a9e) (w 0x13bc2da86328923 0x19f62b3851c893b 0x106a2bbc57704a5 0xf8439a83071a56))))) (q (q (q (q (w 0x297c1b48a668d0f 0x11ae41a846a9087 0x184a41ac7ab0679 0x8e2251c6170946) (w 0x25243e242399292 0x1f264a487c88f8b 0x1f2a3e9c9490fa5 0x25243e847cb9292)) (q (w 0x202e4a4880a8fa3 0x2032047c949011d 0x2524403480d9292 0x1f3e4a487ce900f) (w 0x9fa401c9491005 0x252456d427f9292 0xebe4a483ae93c3 0x12063c949018d))) (q (q (w 0x25241f740059292 0x25264a48cac87df 0x384a302c57b0c09 0x1b8c5e14a2787ca) (w 0x18c12d827a94c7 0x1f4440082289553 0x20c6418883c9003 0x9d255dca5706b1)) (q (w 0x1f443fd4acf80d6 0x4642bc47fb844e 0x1f4c2464adb8e76 0x2e0632c88ee96b3) (w 0x23644788cf11d32 0x199c47948f191da 0x14f2478c8ed11e2 0x2e8e28387470276)))) (q (q (q (w 0x170a115c4af0455 0x2e963bd85330eb6 0x9da5e1cead1ab9 0x2ce263ac27b0056) (w 0x7745244b398e06 0x8742b586369493 0x2ebe1178bae995b 0x4d42604ced820a)) (q (w 0x346e2a68a3c8983 0x167640288690b39 0x21a669884790a75 0xc8c19280230ff5) (w 0x32ac03c80a48ff7 0xa9421e4d2b80ca 0x4542bc42a5855e 0xa0414583d09abf))) (q (q (w 0x17342e4883c9b4b 0x272c12a8b848b93 0x2c643d345cd86a6 0xac61588086970b) (w 0xf7c1a18ac91459 0x1c841cf8dd2945b 0x275c2ad89e89593 0x1d1472349d193a2)) (q (w 0xd8408c83429b83 0x11da6e9c3070e76 0x1c2435b4e13808e 0x3dc6b683331b42) (w 0x11cc6fc46b78e4e 0x391e09a83589bf3 0x2ce3a785cf0165 0x394e0be80b502fd)))))) (q (q (q (q (q (w 0xd5a736c6f30a85 0x22da6c0c3551b02 0x3d40bf4ea181ea 0x3ab639e879e9d57) (w 0x11aa758c1190a59 0x118c5e4446b8fa6 0x3b40ba47d386ba 0x3b0e08d852e9793)) (q (w 0x354a6aec73d1ab9 0x1346074ec58176 0x4a4072817a981f 0x2a963878aa49d8f) (w 0x20a436c8a750ec9 0x3b26395841f0e96 0x19f2765c36915d1 0x13fc6ce467d89fe))) (q (q (w 0x14f2766c5af0e46 0xc3c1aa4b2b9656 0x3b462c78e729d9f 0x3b4e034824504f1) (w 0x38da76ac6f506a9 0x4d41a94ed79bea 0x1bb437e83309db3 0x3b7602884789db7)) (q (w 0x1daa5d3c58f174d 0x25fc3c74edf8e9e 0x4641f08e3114d2 0x9da718c5cf0aa2) (w 0x173c3074ee1846a 0x3b9607881789dc7 0x34c24bfca6912fd 0x3b9e104812f1852)))) (q (q (q (w 0x363a758c5cf1d61 0x159c3174ee98e56 0x221a317c5b10bda 0x4dc5ed4eeb8f9e) (w 0x11e25edc503062e 0x7ec7284eed9b82 0x2f1e2ca8bc69ca3 0x3bbe11488030ffd)) (q (w 0x375a778c3f9087d 0x2f226ebc7b90b6e 0x29a44a34ef380d2 0xc8a534c5d10242) (w 0x1f7420d8b7904de 0x3b92137c82f1042 0xc5c5ec4ee58422 0x3bb6776854297b3))) (q (q (w 0x9a241ac5f31069 0x10340ec80490596 0x1262f982031c9a 0x1e8a134c5f30351) (w 0x240a77ac40d0f5e 0x3bde48c890118aa 0x264c49188351379 0xcc0814ef99366)) (q (w 0x32a277dc0df19aa 0x24b277ec3c10f72 0x285a77fc201042e 0x116a780c99f01be) (w 0x56c261801f08fe 0x129468d8d8d0a62 0x7e27c85150a2e 0xd643a28741143d))))) (q (q (q (q (w 0x249c41a89e682b7 0x20cc496445b932e 0x56c1178b7c88ff 0x3292252ca13061e) (w 0x179473345318792 0x36360778b149a37 0x2d6223fc47f1339 0x110222bc45708ca)) (q (w 0x24da232c3c10f72 0x23da5acc9a51066 0x23c646e88f511e2 0xa3a781c2650ca5) (w 0xd641f883f7045e 0x2cc2782ca1306ae 0x8742324f07861e 0x3c2e1fc843a9e13))) (q (q (w 0x3c3648083c71325 0x284c1fd89431631 0x165c2c5883c9e1f 0x281c2db890e8b17) (w 0x27642db89068b2f 0x114c23484569e23 0x76426b87a688af 0x1d041fd8cc488d3)) (q (w 0x8c41178354998b 0x8dc1d283209e27 0xe9618487de846f 0x1e8278ac6a51d59) (w 0x23aa78bc74107f6 0x1e1c3ef447f88fe 0x1cf435981868f0f 0x46e08d87549e33)))) (q (q (q (w 0x11aa186c30d0f0e 0x10ea22bc02508ae 0x1d56509821d17f2 0xa3a3c3ca131481) (w 0x284c1f9428f9426 0x29065098afa87e7 0x2132450ca131141 0x284c1dd484d9426)) (q (w 0x2bee5098bbc8777 0x300a42cca1310b1 0x284c60a4bbd9426 0x300e5098c1697f3) (w 0xd42549ca131525 0x284c0b243519426 0x2c665098b1882cb 0x52a60aca131861))) (q (q (w 0x284c630414b9426 0x2dae5098b6a982f 0x104a600ca131801 0x284c5be44139426) (w 0x272e50989ca96fb 0x328a006ca130019 0x284c5804c319426 0x31865098caa9603)) (q (w 0x5a009ca130025 0x284c4d540179426 0x328e5098d0c9357 0x31c2655ca131a29) (w 0x284c6894c719426 0x329e5098ca69a1b 0x3482362ca130d89 0x284c6094d139426)))))))) (q (q (q (q (q (q (q (w 0x33c65098cf09827 0x3542623ca13188d 0x284c4604d159426 0x2e365098b8c9183) (w 0x29b2166ca130599 0x284c7384a6d9426 0x35465098e049a43 0x33b25c2ca131709)) (q (w 0x284c6954ced9426 0x2ebe5098bae9a57 0x17325e1ca131785 0x7d430c45cd9426) (w 0x23ac10688d69427 0x1eec1a84a87950e 0x261c23f8a0c9c0b 0x39c6006889888ff))) (q (q (w 0x246278dc13d06a5 0x3c7648088f91066 0xeb278fcc3f111d 0x348c61843ad8f9e) (w 0x3c861e087250f9f 0x282a791c2fb1de1 0x2b52792c7b30f62 0x52a793c3bf042e)) (q (w 0x3ca63dd82fb16e6 0x10fc22083bd0f0d 0x21643c3843a9e57 0x3cae79582e105da) (w 0x23e2233ca8108cd 0x2a0677f890d041a 0x39c600b80131ce1 0x10ec22082ed0f0d)))) (q (q (q (w 0x441178f1e9dff 0x3c7e00a82310016 0x3cb61f98a21086d 0xccc52083111441) (w 0x1c941e08d23065e 0x3cbe1da8a209483 0x2112678ccf115c9 0x2c42422c00d002e)) (q (w 0xf141da8f318f0e 0x33c2799c7ad1dfe 0x1c941e08d230f5a 0x33c459d869299e3) (w 0x1d4c77f84b502da 0xf045458a411a46 0x3cca25ac7ad0e4a 0x1d7474b4753843a))) (q (q (w 0xb8444f8a211602 0x1c941e0846515aa 0x10ec1f88a209d2f 0x288461b4f358882) (w 0x30de79a83b5182e 0x2dac6d1c40f1b45 0x25c73b81d89e6f 0x1bb456640978256)) (q (w 0xd540e38e8e959b 0x17341478315071e 0xe843b845cd8e82 0x1fec149841a9cef) (w 0x7e445e4e8f8646 0x8c411683349e73 0x23cc06a898c9e77 0x235406c88dc9e7b))))) (q (q (q (q (w 0x3544764ba19742 0x25e27a0c9891e7f 0x5fa4bcc73d081e 0x237a7a1c56f00d6) (w 0x2a227a2c37906d2 0x3caa544c7a91e6e 0x3caa79bc7b3042e 0xde45914f478f66)) (q (w 0x2c6457d8ae69e93 0x96c5984f4b8816 0xecc1e18f309e9b 0x2bda1d9c7b31dfe) (w 0xbc414743c38262 0x3c7c4604af785ca 0x1d0478983b29183 0x8344904f1f87f6))) (q (q (w 0x1024201828e9e63 0x85c1e38f349e9f 0x3bc67978ef09ea3 0x1732478c8f111c1) (w 0xfec21c82e105da 0x5c00980188b9b 0x2fb446f4f2f801a 0x1c945b5877c97db)) (q (w 0x8bc59889409ea7 0x3e444a4b318462 0x3d327aac8d501ce 0x1ac4684f4d861e) (w 0xe7411d83229eaf 0x3d6618b8dc0873b 0x3d6e35282f10d99 0xa3a422c0131089)))) (q (q (q (w 0x34462c4f5d87e2 0x3d7e04980a698b3 0x256a7b0c30f1b81 0x8a27b1cdc10e0e) (w 0x97472c4f658576 0x62e0c58f2c9ecf 0xbe404241b98372 0x6e40da8437096e)) (q (w 0x26720c5c18b07e6 0x1ee474b41b99e62 0x8b466a895e9d2f 0x335612d8f1a92bf) (w 0x2bb2778cef11e69 0x30b639283c1185a 0x3bc2796c7b91ea1 0x3c9a778c7b9041a))) (q (q (w 0x4ac0ba4f278f76 0xbb41f94f3180c6 0x254e4a984411ea3 0xf141da8a210295) (w 0x3d727b4c7b912a6 0x348c74b4f5d87ee 0x1d146134f6b8e4a 0x4dc09e88969edb)) (q (w 0x1a7634e878a9edf 0x9d27b8c06910dd 0x264a7b9cb6b0586 0x8247b44f759ed2) (w 0x3dde14d83229ed3 0x3de647a8ef111c1 0x3dee3da84e90c65 0xa3a7bec7bb1719)))))) (q (q (q (q (q (w 0x3dd25bacf4f16ea 0x3de27bac2091282 0x3cb446a4f7991b2 0x9da7bfc8f511b2) (w 0x37627c0cc75049a 0x27944f189070f6e 0xb845de4dd9935a 0x8447c1cf3517f2)) (q (w 0x4b410481789f0b 0x9d41508b189f0f 0x19fa7c4c74106aa 0x370452b835305a2) (w 0x344233fc25d1ec6 0x3c142094f8b83c6 0xeb27c6c30f1782 0x1ce442c429d853a))) (q (q (w 0xcb61968f72875b 0x2d400381310205 0xccc5b5889c8e73 0xeb618783ac9ee7) (w 0x62a7c7ce1304f5 0x62e1df8a3715ce 0x30e2573c6a90c9d 0x296261cc28f173a)) (q (w 0x2f1627c8517178a 0x3e462e881ed1519 0x39c0c48e8b0665 0x13cc31b4e8b8626) (w 0x3e562f88f7a9f27 0x119e27c84670e39 0x2a843f78b83003d 0x331a38ec81b103e)))) (q (q (q (w 0x87474b481f80c2 0x2ce2c780b29707 0x331e0778afb065d 0x12b431b8e2b0c59) (w 0x270c3bc848f0926 0x36be39d8dae9c57 0x207a74bc1f91191 0x79c546481f85de)) (q (w 0x16942da80169f2f 0x3e5e2e88f969f33 0xcfa7cdc2bd0f15 0x85c7c140418082) (w 0x3e0e4af8942867f 0x61e358873d030d 0x21322bdc57b0b85 0x2ebc5734f9d8d5a))) (q (q (w 0x2bdc7c74f9f851e 0x3d8c18a8a5709a6 0x4127c7c25d1b82 0x1ac423b4fa18d2e) (w 0x20bc3ee8e8e9f47 0x1fbc561801e9f4b 0x7e4078815148e 0x21f211fc119047e)) (q (w 0x112a40ac12b024a 0x3bac3454c0d981a 0x195435f8bb69dd7 0x183c2c784f90e9e) (w 0x21245508a7510e6 0x173c2c784f90a2a 0x2ede204835c8d7f 0x183e28a8aa30c1d))))) (q (q (q (q (w 0x2e62551c4ef0c6d 0x2f2c42881c11042 0x1c8427c851517fe 0x2f2a0e0c11501aa) (w 0x4c443748518232 0x6340db4b99824e 0x354390823e9797 0xece10b83b2847f)) (q (w 0x110277fcbbd1dfd 0x3bfa7d3c211177a 0xb8421f4eff8422 0x9da77fceff07fe) (w 0x9327d4c22d045e 0x84477f4fab98ea 0xaec14c83ee9dff 0x118c7d04299868a))) (q (q (w 0xf0c2158aa88577 0xfbe4b48a3c8787 0x10ae183835f1c59 0x1cf4359840f17a1) (w 0x2aa61f98b1092d3 0x81c4a983c5076a 0x1a3c7ae843892a7 0x1d642e64b1185f6)) (q (w 0x3d4421d45cd986e 0x2c02716c20d0882 0x13545d94b018586 0x32a25d9c7590f3e) (w 0x3d461e08c310c4a 0x119421d889f07e5 0x3645868b8888cb 0x7742bc4b0d8e42)))) (q (q (q (w 0x77639981150bba 0x3e862ee83eb07dd 0x36061aa88131b01 0x1e1a11bc2370471) (w 0xaa405442398d1e 0x19e432385168553 0x216c42a87dd1542 0x1c8427c8119147a)) (q (w 0x1a3c58c451781aa 0x1a3c1f946479d32 0x2ae2390c77b0872 0x3e8242dce990472) (w 0x81c7854fa18242 0x84407783389e17 0x3e861838fa08673 0x1a9474c82390d99))) (q (q (w 0x1cbc3a54239988e 0x3ebe60b843c9f5b 0x3e8639783631f41 0x281a7d8c8e312d5) (w 0x354a7d9c9710cd6 0x316c49e437386e6 0x3ed61b98e8098b7 0x2672285c50b1a95)) (q (w 0x2452543ca871f42 0x248247ec8fd0cde 0x3e3a6a5c901171e 0x3ea412e827b02ce) (w 0x3a041b18d4a9f6f 0x3edc54384f90b9e 0x2d2c2948441043a 0x2a1e17d8fa912a6))))))) (q (q (q (q (q (q (w 0xf141da8baf1f01 0x2a1e18d82fb150e 0x387a7dcc3151cb1 0x2a1e4728fb5150e) (w 0x2c865908a2104f5 0x28227dac3731461 0x3e1410e8911171e 0x17747d089a1186e)) (q (w 0x255c7da89531262 0x239439784f9150e 0x20ee41d8a18950f 0x279a6aec6b31ab9) (w 0xbec7d48f858472 0x14ac2318f629f6b 0x341c523810d0d06 0x16445c485d11092))) (q (q (w 0x13e448a893701b2 0x17445c746838e5e 0x199c497890f1713 0x281a341c4f90d06) (w 0x1a0c683ca0b0cce 0x30bc77f8f33043a 0x1d4c505468392a6 0x3ed43414fbb9456)) (q (w 0x3ed6359864e8d07 0x1a0e7d8894b0d05 0x8744988b891411 0x3bfc79989531222) (w 0x287c4ab8c4d12ea 0x13e44728a870d06 0x262433589628d07 0x30242628456950f)))) (q (q (q (w 0x2a8453a878f0b0a 0x21cc438803f0162 0x2a343098b970d02 0x1c4c39784f90b9e) (w 0x2c410e89d88163 0x344c2c1843907b2 0x1f3c5c98ca903b6 0x239462d8a870e4a)) (q (w 0x23ca22bc6831b56 0x37a2c2c8db0cde 0x115c28547cf8182 0x115c1e08a8688af) (w 0x36bc4bd44578d06 0x23fc58d8fb70b22 0x254c5a58441123e 0xbec27c852911ba))) (q (q (w 0x2c42c88dd8950f 0x3c244ec81db0ece 0x2b5421c83d911ca 0x1aec3418dab150e) (w 0xbec7d4845705f6 0x1f3c4d24a8788ae 0x16440f18daf0d02 0x1f3e27c8937122a)) (q (w 0x36bc34080c11e01 0x24bc487859103c6 0x13e42e787cf0cce 0xce468387130ece) (w 0x26045878b8312a6 0x115c4a58683150e 0x115c1e0898088af 0x30ba22bc9dd0d06))))) (q (q (q (q (w 0x27747c28c0b096a 0x115c4788fb11296 0x281a22bc7670d06 0x3edc2ee8fa11a96) (w 0x2d2c2208c7b043a 0xbec7d488ed12a6 0x12d670f84f90a52 0x76c1ec85910161)) (q (w 0x2b5421c8a07121e 0x26244768b830672 0x387c6d582fb1f52 0x8e463b4339896a) (w 0x283c19c89551c3e 0xce6338866912e6 0x13244768dff08ed 0x305c35486d319da))) (q (q (w 0xf145d782fb1f52 0x49c4504477876a 0x2c347dd44b59eba 0x26941b183071f42) (w 0x37fc43f8235096a 0x288463a8277126e 0x257448a898d12a6 0x14a45d7847711e6)) (q (w 0xf1c1da83c509f2 0x25cc19c8a0f0782 0x115c338866d0cd2 0x25d43378a1a8673) (w 0x11de3db8e1e88af 0x12d64ef83398672 0xce425a86691421 0x12d632c89da8673)))) (q (q (q (w 0x4b462946838672 0x198434147cf840e 0x1d745e743398672 0x12cc7ae8e588d07) (w 0x3572478c30f04ba 0x286e60b83c50f0e 0x3a02543c4b31eb9 0x2c4475b4b0d86f6)) (q (w 0x54c0aa897b151a 0x3cf44b1874b06da 0x1cbc0a784f901aa 0x1cbc6ca41538e26) (w 0x3adc34041558e26 0x11044bd81db1622 0x263417d8e8106da 0x13e40a9815512c6))) (q (q (w 0x2c344b541538e26 0x31d4021806c9713 0x29b47c7827b172f 0x27745dc8c8113b2) (w 0x1cbc0a785290a2e 0x21ba5e7c9db05f6 0x302600b800d0026 0x2c345c484b5179d)) (q (w 0x24540ee8936896b 0x28520eecf2d1de2 0x7744d28b898a2e 0x35425a89771416) (w 0x2604586872f06ea 0x24ca0a9cb0d02a6 0x2a3405883f3022a 0x30b419785830482)))))) (q (q (q (q (q (w 0x2c61ec872f09f2 0x2d8c57387a51909 0x1e3420a88b51026 0x1bfc3a6875d07e6) (w 0x160c576870b0dee 0x13e405880c10d02 0x76c3c287130e5e 0x10e454383d915aa)) (q (w 0x4640e140b185f6 0xf64543899706da 0x1cbc6a982fb0872 0x7763898d908387) (w 0x26944788c891429 0x70e0e1897703ba 0x3040688f111859 0x46408a81b8896b))) (q (q (w 0x1a061b68c808373 0x54e58681c302a5 0x25740e1c2fb1f51 0x54e5868153127a) (w 0x25ea3d2c14f1e81 0x19fc4c548b582aa 0x24ce0868e8106ea 0x302a45ac1dd1169)) (q (w 0x24cc397857906ea 0x1e9445a8c3703b6 0x197435d87851aa6 0x23c450745798cce) (w 0x1aec2bc896b18ce 0x25540ee86670cba 0x54e58681530cce 0x15e64c582391321)))) (q (q (q (w 0x1e964d482391341 0x10e40ed8d5f197d 0x35428b87a5186e 0x1cbc32c857906ea) (w 0x76c411451785f6 0x4641838adb07de 0x265c4c48f4106da 0x14a428b89e70b9a)) (q (w 0x145e17d872f029e 0x46456d8cf307dd 0xf6454389a906da 0x2b54678843903b6) (w 0xbec39785170e4a 0xfbe4b582fb1f52 0x290228bc72f1711 0x145c4c68a8b1d06))) (q (q (w 0x28ac2e689a50232 0x14a41f7897712ba 0xfbe389872f029e 0x25ac63385cd185d) (w 0x1aec0a7852903ba 0xfbc333895507de 0x26020a9cb0d02a6 0x18a449643ef95f2)) (q (w 0x10e429986d507f2 0xbec4cb8b11182a 0x177458683ef1aa6 0x1a7a28bc1530b9e) (w 0x168c1f98b3f09d2 0x3aec1068327087a 0x25ac4ec892705f6 0xc34020846a8af3))))) (q (q (q (q (w 0x1fac31f84591032 0x29645e2884b07b2 0x12d456a81db0872 0x4646d5896b05f6) (w 0x1c4c39784f906da 0x10632c85db0b9e 0xbec4cb8a870871 0x15e428b80411aa6)) (q (w 0x2c340a785290a1a 0x54c2e785dd0b8e 0x282c71689368083 0x1774586804112ee) (w 0x24ba020c1530b9e 0x30b2186ca071de2 0x116606080d10b2e 0x7744b5830d18cd))) (q (q (w 0x2c3402086bb0cce 0x1060a985cf0bba 0x24fc186c3751645 0x12d43928d22896b) (w 0x77419c40418082 0x15e62e689e68a2f 0x8fc33c82991ba5 0x1c4c397801f0e3a)) (q (w 0xc1c6d5811906da 0x160c6ef87a0803f 0x1d646e981c107b2 0x265a00fc71d003e) (w 0x53c29485170af2 0x7067d883390082 0x199c4ab8dcb12b9 0x250408c801f0cb2)))) (q (q (q (w 0x1d64662837501aa 0x25144ac8961127e 0x171c389872f0382 0x7e19c804102a6) (w 0x21420a9ccf113cd 0x160c0ed80c106da 0x2a2c7998a4118ce 0x25ac0a98c2f0b9a)) (q (w 0x1c4c0a784f90a52 0x10400f87251a46 0x3e0200fc339161a 0xfbc640404184aa) (w 0x305c6a98a210082 0x12d41e083b5078a 0xce400f83c1161a 0xce40aa8980803f))) (q (q (w 0x23c40ee8cd882a7 0x199c644850b12ba 0x7c3db83390ece 0x1974507415582a6) (w 0x319c47881c1942a 0x5540ee896b1a46 0xce40a98725161a 0x54c1e0801f0f6e)) (q (w 0xce41868c9a803f 0xf042e780b082a7 0x2f1423e884a8163 0x267c1b680b108b2) (w 0x283c56a88f103b6 0x25cc4aa89c9142a 0x19b433887130782 0x54c23b86610cd2)))))))))) (q (q (q (q (q (q (q (w 0x2852058c01f0672 0x25cc0a98a1919e2 0x2c4338866d0cd2 0xe0472c401f803e) (w 0x9ea058caf70706 0xd8c707415384aa 0x7763478f5a82ab 0x1cf41478baf1f69)) (q (w 0xa6633489ac847f 0x19844d6430d803e 0x26b21c1c9b70673 0x11664dc83ef8cda) (w 0x7e00f830d1369 0x32f2186c6691369 0xa3a23bc6a50d4e 0x33dc29984b58d1e))) (q (q (w 0x145e3be86ff0eba 0x16022bcc7451575 0x165e37986ef0326 0x1b2a2edc68d1979) (w 0x22bc531463f8d5e 0xf845a7841d0cf3 0x1e960f7890c8e3b 0x1e0a411c24f0575)) (q (w 0x33dc147478394ea 0x2f42425c6ff0eba 0xb1418046b58d6a 0x270a162c0ad014e) (w 0x2ecc35a4851895a 0x22d61c083d08d6b 0x2eda428c8510ef1 0x19e45c848f184c6)))) (q (q (q (w 0x23c63a288f08cf3 0xac22bfc57f0349 0xc3c5d442b18972 0x13062b484c08973) (w 0x33ba499c5671d99 0x1ed475d493d8f56 0x25662b48ec6928b 0x9a2520c72b155d)) (q (w 0x1cec08d42698416 0x18be101862e8237 0x10aa52cc2171e3d 0x1c540aa442b8e6a) (w 0x298e3a28cf682ab 0x2e1206dc71f01b5 0x1d1c5954aaf8e82 0x11ae221846a9577))) (q (q (w 0x3ac2252c7850949 0x1c445f34ad58aa2 0xe7638f839c95b7 0x3df2586cafb1871) (w 0x1ec46b54b2b842e 0x230619d88c0967f 0x39da5b1c71b1a81 0x15242334b858e36)) (q (w 0x8e63d8823888cf 0x171233dc5990cf5 0xd7c34345c58e66 0x2e260058d2a8d0f) (w 0x39425dbc5ed1dcd 0x1ecc3aa4bc586de 0x25967ba89648eab 0x2c4204bc00f012d))))) (q (q (q (q (w 0x3cec2094b118f6e 0x2f3e1b38e308827 0x3d425f3cf3b1ee5 0x1eb42e64c398f72) (w 0x31362a88f968b9b 0x35d2421c33b1085 0x77c0474c5b8dfa 0x1c941e68ae0811f)) (q (w 0x1c942de8d7a95c3 0x32f61e680fd065e 0x3daa552c72f1549 0x7fc40f4cbf8782) (w 0x2e2610c8b88903f 0x25a5dbc56b176d 0x8347944097892e 0x62e100818a998b))) (q (q (w 0x3132100c735179d 0x1e144214bcf822a 0x115622a8bcc9087 0x32a2203c4071945) (w 0x1dea5e6c3cd0b6e 0x1d7425a4c4d8556 0x1b4a25ac77d0a66 0x168c7154ca98d5e)) (q (w 0x1a642354cef8eb6 0x17cc544446b8d36 0x25a42038e988d33 0x1072203c7a90eb2) (w 0x7ec46a46798cf2 0x80c319469b83ee 0x241c06c898092d3 0x1ad41c084109513)))) (q (q (q (w 0x87479044119b4a 0x244432d890e8d6b 0x2dac57b81528cb7 0x54e3928b030772) (w 0x247648e866b125d 0x25c64b886631411 0x3a02581cc3511b5 0x30d62a5801f0216)) (q (w 0x25da46dcc3d11b5 0x354a4bbc65d0cc6 0x77458c4c3d91c6 0x8fa0eec7a91d32) (w 0x71211fcaf7050e 0x287a0eec1dd0466 0x262a57bca190cb2 0x28224c4c9890cb2))) (q (q (w 0xf643c74ac7958e 0x414383869706ba 0x14bc231810d0ca6 0x1d145238a7516ee) (w 0x2c4c64d4cf38b9e 0x152c00f8cf78e5e 0x35061bc88dc9a57 0x2ba26a5c2bd1001)) (q (w 0x2e044764d5d86f2 0x357e1b48c809703 0x35ae476866911c9 0x35d62a5801f1e92) (w 0x1c945b58cc3051d 0x219c3348b989987 0x36460938d7b8262 0x3656334865913b9)))))) (q (q (q (q (q (w 0x276c6e9c661141d 0x36447b08d959b2a 0x34ac61a8d751d12 0x25843528a72986b) (w 0x1d2a539c22f0466 0x33b2695c7131abe 0xa2c3548e571c26 0x2554334894a9aeb)) (q (w 0x7c3978d2a9bb3 0x113a00fcc350a96 0x30d60098017001a 0x1df20e0cc890381) (w 0x3502644c6ff0de2 0x16e44224d2b86e2 0x1aa43694d418b4e 0xce019851e9bbf))) (q (q (w 0x1c8c3ac89c114dd 0x1d2c38a89809383 0x8c411783589c1f 0x35cc3388e0e9c27) (w 0x2540ec4d738e96 0x2c042204e0f8be2 0x154c4724b018876 0x31d4155824c9c57)) (q (w 0xb0c1474e2d84ee 0x38c66908e988587 0x394612e87451d4d 0x1f4a73bcc950e95) (w 0xf6434b810514ae 0x33cc3728a430f12 0x29d452387450b9e 0x16bc2db89088fa7)))) (q (q (q (w 0x113c225895a99e7 0x1c2464b8b3892b7 0x12a42304b398e06 0x15543978e769d03) (w 0x3a0e1ba8c9a9cef 0x19b44794e779cee 0x3a9e1f286789d13 0xf6432b87071cb1)) (q (w 0x2ad452184630d2e 0x291c53a852f0a5a 0x39dc6b54eb18e8a 0x1cec40c8abe9d6f) (w 0x2afe1b685550232 0x2b5418e88231569 0x13ae27589f0863b 0x4645238a750639))) (q (q (w 0x22e43c6431d8b9e 0x153c57c478d9042 0x135426886569047 0x1bdc37f875b0c12) (w 0x370e10a8dc295ab 0x343400b844d0a49 0x3aee24f8013001a 0x3902580c2171601)) (q (w 0x1ee45804ec7992a 0x1ccc5a04b01878e 0x3b363978a9c9683 0x4641a34ee786ea) (w 0x3c062aa8ee6868f 0x36ac3e287e501b9 0x1f1627d8ec281bb 0x128c30b87e919a5))))) (q (q (q (q (w 0x93c15d8b768fcb 0x29d44e68a430f1e 0xf842e78819148e 0x1fa6612852a8577) (w 0x1e3a4e6c1271eb1 0x3b223f4ca430fd2 0x2dde2ee83e503c2 0x2142612cecd1815)) (q (w 0x1ee4706863715aa 0x1c8c07a816110f6 0x4b412e856d0b5e 0x27143dc845890f7) (w 0x3b1433f837110f6 0x309475b85290ada 0x29a33fcc0b1a0e 0x210c36d487b8122))) (q (q (w 0x182236dc5dd0242 0x210e706849119de 0x264c4b2821d0f72 0x16bc3918a3b06c6) (w 0x26724b2c36b0ada 0x210a4b2c96506c6 0x25f458d87b91ed2 0x261c2d7856d1476)) (q (w 0xdac6a98965127e 0x3adc294867f184a 0x344ad436b8e46 0x229c277849f0026) (w 0x15b42d786370922 0x3eda33fc9cd0f6a 0x97433f85170162 0x1d143da85af0e46)))) (q (q (q (w 0x1134224851c8163 0x4c0068017093e 0x18dc24888a709de 0x11263da856d0b5e) (w 0xd8c4c989430161 0x3b14224821d06e2 0x3adc2948ecd0a2f 0x203467a467f86d6)) (q (w 0x25967ae88a09087 0xbec4ce8fb71a29 0xdc41b983631366 0x14a433f8951153a) (w 0x19fe1b5872f1d6e 0x25ec16f80b112c5 0x24fc29486db16ee 0x82448f821b118a))) (q (q (w 0x3adc224821311fe 0x3b140588a3a85bf 0x261c2248b1b05be 0xdac33f893f1322) (w 0x2c675b85290e5e 0x260a16fc4610a39 0x2c44fb87331626 0x36c44cc436b803e)) (q (w 0x1ccc00f894d186e 0xdcc6b9451d8f72 0x27ac1b589af0a3a 0x2c44c189f70e66) (w 0x3afc58e436b803e 0x27dc4c18eb706d6 0x305a058c01f0162 0xdae21f84410592))))))) (q (q (q (w 0x216a06bc0d701b5 0x389427a40db9436 0x2b743d144f58da6 0x21146a085f914fa) (w 0x10046f18d330e46 0x29f42d3869e8a3b 0x26d233fcd330e46 0x1c241aa46db8532)) (q (w 0x19844f3485b8df6 0x2ebc71686cc918b 0x184423b884e92c7 0x11de2c185a70b72) (w 0x36e3c28a7301b5 0x213e3918d951c3e 0x261e39180db1311 0x19644b9866513b5))) (w 0x25ce4c38cf10ccb 0x283c678866b12e9 0x1c8c06d89731316 0x1b7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,16979255381),(19,792726454290980997),(24,66498779337639292866658461),(25,8117540287062857785477),(26,972885831676248197),(32,6752319075679391285417),(36,5172583969358076896419974768468118),(56,92369178460297),(57,954862087519273109),(71,389300641935232441916208542080267184160785),(75,67103020661321796974485639),(77,113260906021007),(88,76776124638460726039216215),(89,38388006895679902000422967),(92,8265100717857529208985),(93,15099961385),(99,168797668150216573936684183442075429158916),(107,93091014604860055328366597),(109,77380661434357070224171060),(110,25388475337673277540712452),(111,1139516820879220884),(130,130857387475110),(133,11274821689),(141,11437373172956122243091),(164,963870386419859607),(165,77379554359460933129224351),(169,626470504411357775936588251272),(170,1387141674270367764),(171,19275672138467955724088101795205906440),(173,6752310062980900307046),(178,105015844151461),(193,287228385649131817761157406740),(194,1144019871287582878),(195,9408979015306290381007),(197,58337349278957948676317332),(200,9224371956933029240979),(212,77077913344508114605703313),(220,58337386136381010359820311),(221,7564052382712339865754),(224,1966310),(225,132504104542371),(226,9408924972110828724393),(238,9408979020804250853545),(256,38387453493357689371549721),(258,6235715653377287422097),(275,10773348923201055662084),(276,10847144907794660253702),(277,1153060606586691772),(283,3434472669205577010997255577311417814017540102),(284,9408979020804250935458),(287,348491517758056674542501813002600841552034),(292,98967590600869),(293,9002826357370625622148),(294,98967590576260),(296,93695551342177711003418671),(297,14757800630218742456338),(304,855784546259615879),(307,819750800968704134),(308,9408924968811890991249),(309,1035927981531652230),(311,589388667972923711196955085386996326481961),(319,1806001728584532012),(323,77380144857956366622785709),(327,102266259734690),(332,12885729344),(334,269902967459890680502558244892),(338,9445800424966601416864),(340,62870636653088118829883534),(344,130302598054029),(349,68626080833480815151158021762232803378),(353,860289795288826018),(354,4868293345967529398097962876371080),(358,77380661294713593589498018),(367,76472860098353096193310852),(389,94569275629705),(390,12885499968),(398,8377207132993263568256593849409561),(400,11363464596172608667668),(403,633893310382813301946463813784),(405,689132662241689652),(406,5131922579947303091869184766943368),(407,103366241058964),(412,12885745728),(414,9445881522747390484639),(415,77379554359464781218594973),(416,7674638256168252850309),(419,819741999438700567),(423,1040432131183132807),(424,77380144655275140729553056),(425,104465886920854),(429,99517413433477),(437,77380587377129060528570528),(441,11274756149),(449,15436611648),(454,9445881518899099820187),(459,96718677547955176494858271),(460,314474552673922235021151223861),(461,14020088509750529450013),(462,93091014645394101443641389),(466,1022575349041176426090307477557),(470,74356059200793093166407842),(471,307041168527758110209454997532),(473,9408852893622244491421),(477,1139514621251829917),(481,9482495749231448629383),(487,13023973340269748404286),(493,74357461157846294518423702),(503,12885827648),(505,869299742987010207),(510,7969862721992052097160),(515,77078356138428422857965727),(520,2854842515468004553090506548517137812328530076),(521,628947897897755379059177734292),(529,711654512695975969),(533,11437553318590417379350),(534,9482495749231247368342),(538,14362091609),(548,9335137992516583030937),(549,896305396087570564),(550,950348591616016516),(551,124804368744580),(554,102762421305909871135760404),(555,131956831748198),(556,16107700288),(557,9335065880487256309790),(559,14228750533),(560,13691822212),(562,5192923324203904674261184871137439),(563,31133566511758590756855830),(564,5172633493307947841262007134445718),(565,314470926228392185669124931588),(570,126458200178887),(571,32155890861071079123389780829997177244499103645728),(572,126457663250566),(573,126458200121478),(575,67704494910301063121977368),(582,15053020595190753755202),(584,9445746396616225054880),(586,932334193106534532),(588,1148556459619655887),(589,986377388634980484),(590,77380144799411770892746909),(591,119860593524899),(593,12986944728738331992096),(594,9408663735841026392166),(601,9334921796642577686697),(602,633901773675301922483006193826),(604,959367338091946117),(608,999917329071923353),(625,79172421296209),(629,68010121088617062100770900),(634,5192928280801425463349667874341008),(638,13503521126143398363182),(644,9445818464105330647209),(645,1966248),(651,5132046386646576252016588604514357),(652,12544222866020157857817),(654,42540468506036744627096395482983030824),(655,990910679573102740),(659,77380587570808037050065044),(662,12617996333166656798742),(664,66497598579374392717058196),(665,1153060608667254972),(669,999917878962077846),(672,12618009843414641926169),(684,314471832406347149468475039769),(699,14757823148216879308818),(700,1071983717189468310),(701,8265145769249046364316),(703,1004404982089474194),(706,131952670867480),(709,119688268305299409180672066),(715,9039904516195933970589),(718,2150173130585465956269840052797468),(719,1153060607123431581),(725,1139531116677685405),(735,9445872508949925167261),(738,115465033918149040544342047),(740,119687567288493311217205314),(742,5172640911275706999898107370815640),(745,119688342092277903713206338),(746,106389051190798420002734111),(749,76776124683528066582560894),(763,7932901679850289528979),(769,1835104),(770,8265145769249180598430),(771,9371954918370355814558),(775,2352999702804366491168061698736148),(784,76473782561664169179316385),(791,8302003224201131188381),(796,216060880781411),(797,1884387),(799,9445818463005819134127),(803,77078356138431724748464290),(808,118761551470739),(810,14093884498193632993367),(813,126454306775068),(818,1376359),(828,21103847425351937794003856275733217300),(829,37782178872753091688767508),(830,1139534415213011140),(831,5192928284428313553119501467746404),(832,12214280217),(833,9334908288592877379738),(835,38385793119740276307787798),(837,13429734148748914294828),(841,131957301805228),(842,968391031027835033),(844,631425893485978639896442847391),(845,702645111263600673),(846,115457101795695841719599151),(847,119860593524836),(848,995397782700515474),(849,12618144956902162473030),(858,77380587521253595392835737),(859,7969952809929397239961),(860,77380624486822979638263982),(863,2576175539736601658792478325252116),(866,77078356160951919358419106),(875,11437508280944943357974),(877,1572928),(885,77078245471472032650027186),(901,9445872508950931742893),(910,314465182133594509959883964448),(912,42540427933790804815425656034757460127),(923,7859209291242790887558),(924,7822243731756700311687),(937,77078356066349937293803673),(938,631417429234187251788138356884),(946,1720444884831944766),(959,9445872512251077689564),(961,15237582629113283747895),(963,1148524020670759074),(966,11474446838078146068542),(967,1720444884026638398),(968,314470018906806646048475709472),(977,1153061708313116862),(978,8264843959344669401113),(993,631425591586592153365460287678),(994,103367511432038939214929939),(995,93696436745360301518741529),(996,1769950938648330244),(997,1787965337157812228),(998,93394131665628081068408852),(999,9445602261084432228505),(1000,1823994134176776196),(1001,8377207149920770869201004862832727),(1002,15033172041),(1003,15384998937023700566036),(1004,309512818362206001126114238484),(1005,12950091770787864870978),(1006,3547445),(1007,124826092412252981700476978),(1009,3547409),(1010,539065757810709554696403300039671404560413),(1011,824251651548455047),(1012,4259907880075743530455019578709165151586279486),(1015,3514649),(1016,3547417),(1017,9371914347487110922366),(1018,3547421),(1019,3547423),(1020,3252517),(1021,3434472668208656014158568672651578567322386438),(1022,3186983),(1024,252559716987521837668862312452),(1025,1769972931565568044),(1026,14352044320389790793794),(1027,1783483730447679532),(1028,14499618272979467206722),(1029,1819512527466643500),(1030,1842030525603495980),(1032,2287643992258964013076),(1033,1153027620096827559),(1034,9371662145907978174590),(1035,9002826357370625622153),(1036,3383607),(1038,314473645684251975838515740710),(1039,6383334645262242160775),(1040,3547447),(1041,53332152868917),(1042,97318054699140),(1043,5152341173534668555026307715653782),(1047,3547457),(1048,12728730841903350251586),(1049,1148518522441425049),(1050,1148557008301383839),(1052,9445881516150925017278),(1053,17047027838),(1054,14610298737421724516418),(1055,14647120165776485146642),(1056,67705712652168438530211936),(1057,277332120402588641210264829996),(1058,981897982156013608),(1059,954862087519248519),(1061,626473529050466815860840693922),(1062,9445868005352512290988),(1063,1153061709319676097),(1064,77380587633871627583455441),(1065,53199193175658590463164552),(1067,9408947493956987871391),(1068,869298644079460514),(1069,116011228913830),(1072,3285353),(1073,7969808679346279424133),(1074,130568490055422470280331314),(1075,80273342496868),(1076,549710667369995814319500083332),(1077,134702322122836),(1078,7969961813278951940243),(1079,80273342496840),(1082,3514721),(1083,954843394345042004),(1085,62870046294216368882516103),(1086,1143994578694602878),(1087,1080944183911415920),(1090,963850593599782998),(1093,2271899778577775274351287710793772),(1095,819735405523927094),(1097,77077323035185857238147232),(1098,684627416702812184),(1099,1008886589873487968),(1100,810728206269186100),(1101,657604719426961424),(1102,623995531359238162279860240532),(1103,1153060604975915181),(1104,1040435979809554582),(1106,314474553264218049226603929629),(1107,139102919524565),(1111,3137857),(1112,9445881489758954578080),(1114,7084410015749225414812),(1115,8301994206003069091976),(1120,1148557006153900192),(1122,17046683751),(1123,589865),(1133,11275534360),(1137,41),(1144,8523220018653901873302),(1150,131952670900252),(1154,7268841412844082880644),(1161,1108012517093875847),(1166,11275583518),(1170,711649014467035166),(1177,1139534415213011077),(1178,77380661366797577248817318),(1182,9408979023553701355727),(1186,1139543211977056432),(1187,93694961046367352297766943),(1188,14647012062339038109700),(1193,77380587377125211902304409),(1196,968391028141875336),(1197,69822218352273219801628804),(1199,869295345544487036),(1201,5192893617573372682423985964941481),(1202,8523265057398753345686),(1203,8523260544995784310824),(1204,77379554490089513994674333),(1208,126458870956128),(1211,16107503719),(1212,9408965504507206557855),(1215,63643727174469558561684245861741551638),(1220,15436513332),(1226,4686035992508094652447),(1233,124807187701924),(1237,1148541615004549255),(1248,9445881522747256512685),(1249,77380587633871627583455436),(1251,9408969986663605567636),(1253,9408663734191759048854),(1254,1040432130579177619),(1255,77380661420849018577494191),(1256,14363033689),(1257,1736821),(1264,262470492037476332793191841836),(1272,981901280825409620),(1279,981902380337037398),(1289,106389051208817216625811473),(1296,869296994543542434),(1297,1711506404651393084),(1298,77380587521266241387331744),(1299,96718751334932021088870425),(1300,16913399932),(1302,2393485283571957786742675004956694),(1303,14227873881),(1304,64877092315192),(1305,123159665344601),(1306,1107989974220185750),(1307,846776247090651269),(1308,14093884498194169839678),(1309,100067638255673),(1310,103367511432038939215175702),(1311,6383316631413488566420),(1312,1720444885033402462),(1313,1720444882952806462),(1314,9408812373322977894598),(1315,3383639),(1316,314463369482712331315488989209),(1317,14093884498192760234015),(1318,3416445),(1319,2535588435190149223542019976560672),(1320,2535603292888878138225496202870816),(1321,131401304367238),(1322,1108016365720461478),(1323,130857387319462),(1324,9408852893623184072861),(1325,5192928283521508548468786924470430),(1326,1153061708313116883),(1327,1144014365272825887),(1328,544759509646406076895413289100),(1329,1085494518957400239),(1330,106692389477358200485765142),(1331,103670074928321627548999702),(1332,6937351636592926365221033232228383),(1333,93696104730989123407880214),(1334,9335065917328345809041),(1335,9445881522748330311893),(1336,1148536116774953113),(1337,132506654630014),(1338,3383679),(1339,2576175541550174941234547688718396),(1340,314474553190408551085338230815),(1341,68727396302904),(1342,9408979022452780179644),(1343,8302025742199402438809),(1344,869283245211238428),(1345,2535603292888877994092713793224736),(1346,9002984003701568995476),(1347,76471679394125893476884642),(1348,810733700538499093),(1349,1148557007965921461),(1350,2393564522011669832017055712542742),(1351,2576168112700718175857000131002400),(1352,3468379745758919294996),(1353,633902378027486230457500319903),(1354,977365238222061640),(1355,3121461),(1356,977365238222078024),(1357,2548021),(1358,64877092077621),(1359,1148518522240098454),(1360,3416405),(1361,77380144799410672119685280),(1362,68725987008568),(1363,103668968123693699798007840),(1364,633883637647874614081497596063),(1365,2352920464969264934159934936088608),(1366,968378385771675798),(1367,77078245444448234050519202),(1368,3449173),(1369,9076811512392851906713),(1370,945889557857576023181557948438),(1371,14093884498194169970750),(1372,9445881522748867313852),(1373,8191327264456335212694),(1374,102763306749625409193877524),(1375,1860034479021023257),(1376,11437377678205419708454),(1377,3514709),(1378,9408979022453115945148),(1379,15436873824),(1380,93090424349583742737989661),(1381,689132662241525788),(1382,135802303979668),(1383,6494015113553259995281),(1384,7822288786995836600404),(1385,531488533610160181),(1387,1153060608666992819),(1388,77380587633858429953278036),(1389,14020088513050473963612),(1391,968374537145360519),(1392,139100368904339),(1393,1098995419684708499),(1394,9445818439365111021737),(1395,9076883578784056729766),(1396,64877964755000),(1397,9335178524913699397813),(1398,9445872513898734166197),(1399,9445881489758954447001),(1400,990910129817165977),(1401,1148522370866495638),(1402,1148524020133937302),(1403,17047535742),(1404,5906030645),(1405,851279847053607069),(1406,59848580340445931772117127),(1407,1884328),(1408,76473561115164140952109213),(1409,126455112728600),(1410,8302021240249378193558),(1411,3416373),(1412,9445872508950931939516),(1413,2793781),(1414,77075699505508196780597405),(1415,16107372568),(1416,626470506403660189539518193826),(1417,64877092151349),(1418,1139511323186667668),(1419,855784546259771542),(1420,1148522920622260386),(1423,1085473624411111560),(1424,869296994006646920),(1425,5839167544),(1426,68010047053911997807755400),(1427,702601128650973237),(1428,8302007728899599098006),(1429,8892344059559316570269),(1430,1139534415481462938),(1431,77380587521269540660576461),(1432,140198672515126),(1433,77380661308242536426627225),(1434,9371806280889343991966),(1435,1040428282288341127),(1436,633901773675297418885258191027),(1437,869294245496037512),(1438,9445818439365110866080),(1439,9408924951217222000800),(1440,945889557857503962288917823510),(1441,968374537145335958),(1442,118209782243481),(1443,572004985794191385),(1444,1085473624411127944),(1445,9445872482559699689625),(1446,1040445326731427912),(1447,314456417236916848212670988320),(1448,309521885637763895933809172505),(1449,11400650854583918886972),(1450,14020097521897922011165),(1451,14093884498192089227295),(1452,77077876252823643182514206),(1453,2576175539735826751411898984890400),(1454,7969714102104837128325),(1455,711652310518341665),(1456,2271904730338006202848682145497134),(1457,14020088513050138124341),(1458,3137879),(1459,9445881522749001547998),(1460,37782178872750892799901725),(1461,1139514621721690274),(1462,2535603292888472296343975930331168),(1463,2535603292888472287334577115463712),(1464,93091568025198314727579684),(1465,9445818439364506919072),(1466,4503148070659668846165739286274198),(1468,93696104730989123407880230),(1469,93696104744503220824875046),(1470,9408663735841026490518),(1471,75566866777478066511241399),(1472,15436283928),(1473,76472859994752709825937561),(1474,14020088505352482988085),(1475,1139511323186667653),(1476,58337533764408135539343493),(1477,14020097521899197399100),(1478,77380144655275139454468253),(1479,240188780625134525140777033757),(1480,2352920464969264934159934936055828),(1481,1098981675722252456),(1482,1153054011731607725),(1483,53198971810221708677349513),(1484,824242854582845512),(1485,77078356133921527044939986),(1486,1148555905367113890),(1487,5903665252851260727429),(1488,810733705034899477),(1489,999917878961954963),(1490,5192923329947888899567644306800796),(1491,4612122914324849532953),(1492,959366238378991749),(1493,9002835366219214913669),(1494,1098981675453816996),(1495,1040433780048076967),(1496,14093884498192089202719),(1497,9445881522749001294014),(1498,2535603292888287801877792377241620),(1499,8523409190178344132761),(1500,1040423327975784488),(1501,12581242475301330190396),(1502,869298643609600157),(1503,75566055071195379098968221),(1504,1098977826827509908),(1505,631425893670518123384773517474),(1506,96718677692073663508422681),(1507,106390084249006641569308697),(1508,5903665252851260653701),(1509,66499000473372251483439244),(1510,9445872500152221368477),(1511,35666890761360860283920409),(1512,9445881522749001547966),(1513,38388006850642804537008153),(1514,62870636653085369849487502),(1515,75566940623001156706558099),(1516,63475357754257671850197139),(1517,959367336615452819),(1518,1153054011731583152),(1519,9335025395928627650713),(1520,66499000599473590939918484),(1521,972861642084778017),(1522,38388006895680449608409117),(1523,604172774658078561908974387348),(1524,113260906135695),(1525,963859941059395735),(1526,6715317487940734992405),(1527,7822122132367738052740),(1528,9334876759545986842757),(1529,69826773712952),(1530,74357239914028594649227462),(1531,972895730301067411),(1532,77378373722804218773110941),(1533,9408965501208202059959),(1534,74357239909522245437104278),(1535,2393611563733162676467502080507924),(1536,633902378211913112409670434975),(1537,77380144655277888233537695),(1538,77380661420849020926410911),(1539,314474552157359355011298205716),(1540,119860593524808),(1541,16107601972),(1542,74356280534697629862477956),(1543,972869339471618183),(1544,73752444805181622010978437),(1545,9408924951217087725728),(1546,77380144655277889642840224),(1547,1139516821281816738),(1548,77380144799411771631329440),(1549,77379554463065167451390111),(1550,77380144799408473029337248),(1551,77380144799408472357863581),(1552,77379554476576516559077533),(1553,314474553190408551085539557407),(1555,1107986125795221654),(1556,972865490711134341),(1557,9445602264932722991264),(1558,9445872497404247711892),(1559,17047617662),(1560,77380587377131809374748832),(1561,1040432131183337631),(1562,124809201172684),(1563,77380587377132908953485472),(1564,76472860102845698757951650),(1565,9445818464106471612592),(1566,168),(1567,1148524020133937318),(1568,609134509597110200597730304150),(1569,9076811516241478590614),(1570,103366240837765),(1571,9408924972108614082722),(1572,1040435979809603759),(1573,12885426217),(1574,77380587633871624093409445),(1575,1040435979809628310),(1576,963870386419851397),(1577,9445602261084432236694),(1578,1148524020133961878),(1579,954848893111279751),(1580,12544348967910376710169),(1581,56829689748068423390672078615454867541),(1582,1139534415213011092),(1583,12080062505),(1584,869296994543485073),(1585,102763306749625409194074141),(1586,1135011022027219100),(1587,16107618358),(1588,9445881518900173586611),(1589,73752444949314401467441285),(1590,869295344537821334),(1591,9297978754048064987190),(1592,77078097884006443927306402),(1593,1134992872836702269),(1594,96768366002309),(1595,2080894),(1596,11275640973),(1597,1294366),(1598,113),(1599,12214640694),(1600,1490998),(1601,1736788),(1602,1540282755446382614),(1603,4686035992510107934751),(1604,1153060608063275196),(1605,63777589254200074196631684),(1606,2064501),(1607,77380144799411771899838671),(1608,7859263343234412232836),(1609,819741998432395327),(1610,1474677),(1611,42540427933790804778730343865813475538),(1612,9445872512250808860853),(1613,1474612),(1614,2064508),(1615,7047444454062500708488),(1616,1098981675319574661),(1617,633901773896662832675353378978),(1618,66497856869820221669744788),(1619,7859128224801036189853),(1620,9445818447612588982447),(1621,73752518749803148616515732),(1622,77379554481079565961142425),(1623,64079746868077093224218708),(1624,9261373529272213880982),(1625,116556152111160),(1626,968373436358566035),(1627,2576175540340474259280834415018016),(1628,93696104730989123407650835),(1629,968380035039142047),(1630,139102516584605),(1631,9335065917328211648672),(1632,21103847432788343848839105142306635796),(1633,77380587498728999716487330),(1634,72846082535908822301819039),(1635,6678505071188846551193),(1636,76774722469722402436710526),(1637,9408979023553701462238),(1638,73752592523266994902040708),(1639,77077913330981370322133154),(1640,9445881516150924902576),(1642,855784545857036423),(1643,9445881489759759950000),(1644,9482446177196128600118),(1645,108312969494662),(1646,9335137999110632939652),(1647,1144031963700273247),(1648,968378385771700374),(1649,8117535783463230546077),(1650,4990022472863264925714901640593543),(1651,115457101795695840645996606),(1652,11806208971939372064785),(1653,14093884494345342009403),(1654,8781690619463803961513),(1656,9408979020801700700329),(1657,1139534415614607388),(1659,98961952792641),(1660,14362001449),(1661,9408947493957323702462),(1662,959372835784401053),(1663,15237582629114894598206),(1664,138553901154377),(1665,633901773896676373714697683121),(1666,9002984002601855647876),(1668,106692315721923597861298232),(1669,77380587633871627650302125),(1670,119860593524933),(1671,2576175539736011349473519827648544),(1672,2576175539736011340464119670374431),(1673,1085473625552068770),(1674,9335137974922383736992),(1675,1130538762374013094),(1676,77380661402830224773333190),(1677,77077323039681759478480920),(1678,14093884496544365264951),(1679,1004420922859913246),(1680,633901773896676362166604251298),(1681,134153036538019),(1682,9297978721614351212598),(1683,959366236432547868),(1684,1080983771162443888),(1685,98966247579705),(1686,17047142519),(1687,633902378359595187678180262094),(1688,69823657410009289765077124),(1689,9445881522748665798861),(1690,72845455265533977341075596),(1691,9445872512247319142568),(1692,72544293924463971663061140),(1693,15906414724),(1694,1148538315999994054),(1695,9445602256685983105184),(1697,981886983952621719),(1698,633901773527633376707089768596),(1699,76472859994752709356159124),(1700,76473782561672966145056988),(1701,274853518764904977228000968708),(1702,9335065929974743072916),(1703,294039193212828857576277033660397229572228),(1704,58337607564905675761115289),(1706,7969961814378463568020),(1707,609136020865042665328319053961),(1708,74356907723996135383269511),(1709,11275214888),(1710,531480287273033753),(1711,12214345785),(1712,65289927183388373549236359),(1713,126458804101254),(1714,609136020532996765652402487430),(1715,50780529785106249844572200),(1716,972864940955279495),(1717,1245208),(1718,972865490711117959),(1719,170160791926406762045179126039182974386198),(1720,14362787959),(1722,72846303991427043289301161),(1723,959370086871089300),(1724,9445881518349948297423),(1725,824242854582960260),(1726,14093884498192559169598),(1727,9076770979996407218326),(1728,5192905994554511962466671706652840),(1729,2576168112700238546999185020272672),(1730,9003024538847128756372),(1731,9445872506202488479932),(1732,7969961830873688367239),(1733,69827377692728),(1734,1139511323186667673),(1735,531488533610160153),(1736,100615582834820),(1737,46733002727449),(1738,230),(1739,531473140246028313),(1740,46732935602201),(1741,48382874148917),(1742,9003002018649834406021),(1743,7969754636151019479173),(1744,9002898420463094104198),(1745,9445881516150320652447),(1746,864795044384989340),(1747,522470888927928375),(1748,119304931409976),(1749,67),(1750,2393564521407059343750799619760150),(1751,240188176162233725025578639389),(1752,64877092069429),(1753,531488533408841753),(1754,68725315657753),(1755,68725382774839),(1756,68725382766617),(1757,531478088048451637),(1758,531488534214148121),(1759,64877696032793),(1760,1040432131183288470),(1761,76473450434700800018325649),(1762,68725382848567),(1763,436889300391878709),(1764,563003285574262839),(1765,9445881521099398504670),(1766,531488533610242103),(1767,531488533543198776),(1768,9445881516150522241214),(1769,15435857993),(1770,8523368657784919343254),(1771,1139540463197888669),(1772,163),(1773,7969862721992052097172),(1774,77078097838972647616594086),(1775,9445818460257039810735),(1776,1085473624411127972),(1777,9445881516149314142367),(1778,9335065929974743187604),(1779,9076770979996205965462),(1780,5152341173534742346508954449985686),(1781,93696104730988573517668377),(1782,9002984002601856114836),(1783,9408879927867479834831),(1784,2393485284176568275008928950255638),(1785,14093884498192558989367),(1786,9076798002144061571207),(1787,8191327264457945718919),(1788,74357461301979076927676551),(1789,1139543212782297220),(1790,93091900089111838659616788),(1791,792726454291079303),(1792,67627884675128),(1793,1139528917520195737),(1794,72846082535909922618753184),(1795,106389051217826615440695321),(1796,47834460512281),(1797,1130525566757953671),(1798,76472860125378542650794137),(1799,68009715161141307633746065),(1800,68724376133657),(1801,135252212474006),(1802,968373436022988947),(1803,9003002018649833898131),(1804,1966192),(1805,2576175539735826751410799204818976),(1806,8302007728900203028615),(1807,240),(1808,9445602263832808652945),(1809,9408852908469007302810),(1811,9445872495206566863053),(1812,77379554490087314971697305),(1813,83568857112600),(1814,1067452079545852070),(1815,9076798003793396162695),(1816,42540468506039465854104868389240815778),(1817,96717644530288698296041501),(1818,1277980),(1819,609136020754362200886062203014),(1820,9076798003793396162710),(1821,9408979012007084171447),(1822,1040432130579267720),(1823,7932955736241568268438),(1824,63778184683576),(1825,53332152877109),(1826,1148524020133838998),(1827,9076766458802244731033),(1828,959366238378950809),(1829,8301741982433502462088),(1830,9408663734191356371094),(1831,64877092053017),(1832,8523413693229625057414),(1833,972865490711109768),(1834,815235655193903188),(1835,1085494515534733448),(1836,1040435979809603750),(1837,1148548762367180998),(1838,8781690634858308878470),(1839,1148550411634393254),(1840,314474552895283167754157989920),(1841,2576175540340953888138649257287712),(1842,711647912471830561),(1843,981897982155882520),(1844,981889732597473426),(1845,9408979012006815711391),(1846,9076901588234025877654),(1847,1022566885453503855081363529753),(1848,981897982156111924),(1849,12986944728738600509472),(1850,792726454291046533),(1851,12080308249),(1852,531488533610242073),(1853,67707742059733873673289876),(1854,8302034750497363517593),(1855,131957436235919),(1856,14027366532),(1857,12080062489),(1858,2535603292888472296341775363342365),(1859,74356907868128918665355417),(1860,131951596478488),(1861,6936791010669057196179),(1862,815244452427899013),(1863,239480563460393099428661136892216743034526909128130566),(1864,72846082459332233862955144),(1865,9335065929424987136153),(1866,1098994319703179412),(1867,648557933122297881),(1868,1148557009375518910),(1869,815248301188522150),(1870,13691822215),(1871,9445746381771072995481),(1872,8301994206003068993669),(1873,531488533543059481),(1874,8781690634858510205062),(1875,21103847425351937720198863931708792852),(1876,6752269527285920596103),(1877,7969952794534355206277),(1878,9445881521099197178046),(1879,63475505413779753958277267),(1880,68626080972150954960494630187058257942),(1881,96718751334932021088878623),(1882,7969754636150751002757),(1883,12080840791),(1884,9445818463006959968432),(1885,73752592545786642441011348),(1886,77380144799411771630887057),(1887,69824894476341),(1888,69824894402613),(1890,15100870713),(1891,98962556772408),(1892,314465182982167258647262265376),(1893,531480287273033783),(1895,1107989974220185766),(1896,106390084249006641502658592),(1897,815244452427931781),(1898,1108020211259728038),(1899,74357424408491479600349390),(1900,968378385771577497),(1901,135802303979684),(1902,126457663250599),(1903,14020097521899197530172),(1904,96768366002213),(1905,106390158035981836896362576),(1906,7969952812676565639318),(1907,48384350527513),(1908,572020930256494617),(1909,277331515939669825596911108140),(1910,40878264097695866861752284599723147398),(1911,262474118076930293647676858374),(1912,76472859994753809337565343),(1913,6235720159176139391109),(1914,77077913403056559163367583),(1915,54709649397322185169092636),(1916,76471642207855933670211614),(1917,626461740068109465145184551058),(1918,9335065932172424028328),(1919,77380661164101506740494489),(1920,5838905369),(1921,9076838540037124972679),(1922,9076667379610442629270),(1923,1148518522441482390),(1924,9335065917328211706009),(1925,9445602263833748168857),(1926,9334903781686459678748),(1927,1148522920622260288),(1929,135252682399907),(1930,9445881521099398504638),(1931,9445881521098123124919),(1932,9408979015306290380975),(1933,855784545655709831),(1934,54709649410832983379918876),(1937,77380144655275139924230303),(1938,1157565304919687264),(1939,8892344059559182409885),(1941,77380661164108104280064160),(1943,981897982155915292),(1944,6235720160275651002503),(1946,77378373745326065670439072),(1947,77077322904560024413290653),(1948,5756032705080064180249),(1949,134152566628500),(1951,684602124646391829),(1953,554661822953380429376729022609),(1954,100065759207481),(1955,77077322904560024413290656),(1957,631407152995754114171500994708),(1958,9408663735840825065607),(1959,860288145685758111),(1961,77380587633858429484122274),(1962,6678405983748827086872),(1963,761192458859872272),(1966,869299743725289634),(1967,62870599701049876713406600),(1968,1040432131384615062),(1969,1040440377856041110),(1970,10847144917140509089798),(1971,1040435979809603753),(1974,1040432131384664214),(1975,8264965591174996852832),(1976,6235688627930359971912),(1979,762606127070223528420134240301),(1980,557128332270384145815134797848),(1981,76473450434700800018735264),(1983,557131355101487052448212418584),(1985,824258248550875200),(1987,8302007711304795758740),(1988,5172482445580949881309593787973768),(1989,2576175539736011340464119670366237),(1990,628947897897714845561744703636),(1991,72846303991414398502846614),(1992,2393564521407059343750801901477910),(1993,77380144799410672119316625),(1994,76473450434699699634307231),(1996,1013431426018943123),(1997,115457101795695838296924199),(1998,77380661429853468113625260),(1999,609139345632452554493869236386),(2001,9408915964910768808070),(2002,39553181639612989217880187736529055189983259934726),(2003,77378373691277921869865113),(2004,11812544675),(2005,6641620594639198535845),(2006,63777580703800),(2007,633901771793504319193440600224),(2008,1376328),(2009,15033761888),(2012,1040435980078080166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56423b80c11859 0xdb473787eb10e2 0xbec57288f707b2 0x20ec1e0860b0172) (w 0x78c09088c5143e 0x11de4c8859f1232 0x39c414785f91b45 0xf041e283b5127e)) (q (w 0x14721dac4011bc6 0x39c424f8cf10cd6 0xed453e867f0b4e 0x10043918d331bc6) (w 0x2ecc1e08c98876b 0x2a2c2d385b91a52 0xed620083b5131a 0x1c0c28ec2410661))) (q (q (w 0xbec572872107e6 0x258441d867f8782 0xed639183b51322 0x1c8640c8a4714d1) (w 0x105614082850829 0x23161e287871785 0x25ce3ac840f1a41 0x29bc4e184b10a3d)) (q (w 0x11224bac7590e46 0x17946e54987843a 0x12d660b84b4938b 0x10250dc0cf02a9) (w 0x38aa020c28105f6 0xf041984a698aaa 0x361a537c22d0462 0x16bc3918ac50bb6)))) (q (q (q (w 0x149c3468eba8bb7 0x38c2293c8a70e46 0x369463b8d950eb2 0x112445382130bb6) (w 0x35ac2d787230ada 0xdd41bc897c8bb7 0x240758ccc94fb 0x2a2e2808e23033a)) (q (w 0x2b5634f86691811 0x1c8c69986991516 0x1c2c661828b0b3e 0x14922cfcc770b5e) (w 0x13640d8847b1d3a 0x3dec69082cf116a 0x17bc37d873d0f46 0x2b1449e86ab1382))) (q (q (w 0x123c2d787230eb2 0x1a662948c7709d2 0xf4452d82031ef5 0x1d6456286ab0bde) (w 0xa0c144828d12c2 0xf462d787230d32 0x35343848ba908c1 0x16bc2b68a7f01ee)) (q (w 0x330c1728ca888c3 0x136234cc70b09d2 0x296c7bd81cf08f6 0x1aac2f787a30e7a) (w 0xa344b08759127a 0xf4434c80110512 0x73e27485af0a52 0x16bc3918d9d05bd))))) (q (q (q (q (w 0x15b407b897485bf 0xc0c13a43d18b5e 0x3694126841104be 0x5b437d844d0436) (w 0x18dc07880f501ca 0x15b459989751736 0x1d6442889c1158a 0x24fa181c5af0e46)) (q (w 0xc0c48d89430306 0xf4456283910676 0x1c8c3ac88511666 0x16bc2b689750182) (w 0x2bcc59883028307 0x3c40b08183116a 0x2ce44ba8637192a 0x2704562856d07a2))) (q (q (w 0x16bc391875910a2 0x14743498d868307 0x16bc4e187030782 0x87468a43038e46) (w 0x61e2f7818687a3 0x1d0417d88c519ad 0x1a663858cc28823 0xed466f84771275)) (q (w 0x18621dac6bb0a52 0x137e26f84778b26 0x164e18d80db0db5 0x2d02428c1f111f1) (w 0xfac0908a6712fe 0x246419e8900916b 0x184c1ec83ce867b 0xbac14743cf8872)))) (q (q (q (w 0xa96152869285d7 0x110e22184450a55 0x10fa04ac09503ad 0x23547ae82e70432) (w 0x78c0f384231e1a 0x305c1e283c7037e 0x14ae0968c6c85cf 0x356a462cd23127d)) (q (w 0x1d14326493d8cde 0x3dc0968f8c92eb 0x27065ac898c92ff 0x290c3c482bf09f9) (w 0x1aa425a46e58dca 0x184c26d85830da6 0x213a3c4c7b70c2e 0x270e57b884f8f6e))) (q (q (w 0x1edc2a780db0769 0x10fc1678c1681b7 0x1ac10c80ab0882 0x30dc49042cf85f2) (w 0x76c20b82e712a6 0xb9c710842285cf 0x812173c1db12a6 0x240445e88f9025a)) (q (w 0x2d2c3db82e6876b 0x254a173c7b705f6 0x247c49f898d0f6e 0x2e44da491f8172) (w 0x296e64a87111487 0x8b41178acf1135 0x2a2e00a800b0022 0x2b164c080b91359)))))) (q (q (q (q (q (w 0x1ea46e589c31359 0x32f44834acf8eb2 0x120c2964add9302 0x120e26f85c90c2e) (w 0x14b425e8589018d 0x31e30b86130946 0x31c2e484e108ed 0x1f243f0848300ba)) (q (w 0x17600e80c30f96 0x12061c7b70cfd 0x7401d805d09f6 0x5740ac852f0a5a) (w 0x1edc57240058886 0x70200ec3c1150e 0x28aa01dc649109e 0x17632e86491386))) (q (q (w 0x1cbc45a83631311 0x265a063c6490a9e 0x31c49344438cc2 0x198461e89530886) (w 0x19844a588e50f6e 0x2692063c03b00ba 0x1974221c98d1b62 0x11dc06389ac88ef)) (q (w 0x31e330854f0e5e 0x26f201dc03b00b9 0x173c01d89b9159e 0x197433080c70b8e) (w 0x302c52d8ad28077 0x153c305872f18ce 0x252a02ec84f187a 0x17475b40c78cda)))) (q (q (q (w 0x287c1b188b480bb 0x1cbc4d0898b1262 0x26446d889a888ef 0x17146d8891e8907) (w 0x30f42a7860b0e5e 0x291c53a84831902 0x337c23b878910e2 0xbec3db8fa912a6)) (q (w 0x1cbc39185290d76 0x11de61e8eb70a9e 0x11dc2a7872f0885 0x2b1201dc03b00ba) (w 0x153c305872f1b62 0x19b44cb866d187a 0x264a01dceb70076 0x1cbc01d897d1b62))) (q (q (w 0x3b1a01dce770a9e 0xee01d805d9476 0x23b2221c7a90b25 0x19246ca44779486) (w 0x173c45a89268907 0x26d44aa8a190186 0x153c397872306da 0x2b1447244bd987a)) (q (w 0x182c23bc4770cd2 0x138601d831b187a 0x30c2e788b51261 0x13ee4db8957143e) (w 0x185c57484870979 0xc743f5887102ba 0xdb42a7872f0b9e 0x36c4de44bd8232))))) (q (q (q (q (w 0x1c8c1b684fb097a 0xc6c61e854f0e5e 0x291c53a8b4081b7 0xd1c3c483d910e2) (w 0x30c17d8ae50b9e 0x33644d489a10782 0x138406d89411326 0x153c39187670886)) (q (w 0x120c35d803b187a 0x1cbc5748a0e81b7 0x12f61b484438a9e 0x2ba41c8858315b1) (w 0x20a4438841d1ce6 0x13862a7872f003e 0x171c270872118f5 0x29cc6e583d9080e))) (q (q (w 0x1d643d484bd1d32 0x101e1b4854f0f0a 0x9ec27dc4e51ead 0x2074438824f0c2e) (w 0x1b6447689db0576 0xb5c7208ae90dba 0x31dc2e783e11d92 0x30f41b4854f0e5e)) (q (w 0xec1b484070886 0xaee64080db0906 0xf642e38e6f09c1 0x1d643d48e991b96) (w 0x12203c3790a9e 0x299453387eb0cee 0x173c1f0831d0402 0x1cbc6ae40058232)))) (q (q (q (w 0x1450c81198a9e 0x7c3b384bd080e 0x30f4136854f0e5e 0x267a002c3790636) (w 0x4644cf420195d2 0x120c06d82bb000a 0x23ca002ce1f0076 0x31ea01dc8ef0cba)) (q (w 0x254c63b8cdf116a 0xbec3db884f1f52 0x30f42a7872f0a52 0x3adc64d83630db6) (w 0x182c18d847681b7 0x36e61e80db0233 0x36c4a082e71325 0x1461e81191d6e))) (q (q (w 0x26d44aa80c281b7 0xdb45744119925e 0xb9e2a7872f0577 0x25044c980c31241) (w 0x3adc0f3811905ce 0x30f439180db029e 0x17602e80db800a 0x2b7408cc669121d)) (q (w 0x7dc02e831b197a 0x1670f800501b6 0x176483866d1229 0x256c63a82fb0db5) (w 0x273412e8f8f0262 0xb946ef40db9bb2 0x7436d42e78d32 0x1d9c06d8eb71f06))))))) (q (q (q (q (q (q (w 0x30f40028d950a52 0x36c2a78cf681b7 0x3764098895a863b 0x1b1c6814407939a) (w 0x9ec0a9832d1096 0x13c0218185020a 0x7743a2895b027a 0x9741878e591ec2)) (q (w 0x441198e5082a7 0x1c8c2b9865102a6 0x12e47b084070972 0x105c3058529063a) (w 0x30f40028d9501b6 0x2c841f88fb8800b 0x160028e1e81b7 0x54e3d589731cd5))) (q (q (w 0x176a0eec13d06b9 0x167a18ec7b5039e 0x73e18e87b5039e 0x2afa0c1c7ab0305) (w 0x14301431d87c2 0x73c453849e865b 0x60c3d581871a66 0x15b40a78d950f0a)) (q (w 0x12c43c04183865a 0x73e13281dc830f 0x776146828b0d31 0x35d2203ca6f1285) (w 0xb9e34c82e709d2 0x3524346846111b2 0x1ed42d7870b0e46 0x29fc46c8cc28887)))) (q (q (q (w 0x1bdc37f870115ce 0x1c2c0ee8baf0886 0xb9a221c7b50b5e 0x3b3a173c7b50e16) (w 0x18b2230c25d0e8a 0x1a9c274864d09a2 0x379429386fb0e0a 0x19e223bc7b50b5e)) (q (w 0x17741f28553164e 0x1b6c0c18c770162 0x82463d84770182 0x112428b81db0426) (w 0x325464d856d130e 0x365400285291d6e 0x110c61e8e1f065a 0x387c1968d950a52))) (q (q (w 0x37641734005987a 0x30f4002814f1d6e 0x16bc6ca85291c3e 0x19b45054005865a) (w 0xb9e03188968307 0x2692196c66d1371 0x7dc55544438cda 0x7f445e4449873e)) (q (w 0xb4437447783ee 0x22d225ec17f1ada 0xe4c19144e18bba 0x20043ff823d1006) (w 0x48c1ce871f0452 0x1f745bd811b0686 0x48e1af83071042 0x331c171885304e9))))) (q (q (q (q (w 0x83c0058077048a 0xa1c14742e380d6 0x1d7c3b08a630c9a 0x1a946238ead0dfe) (w 0x2a0a1cec3fb0f62 0x19a44ef45178742 0x159c29c45279422 0x1cb4589452f89fe)) (q (w 0x164e37985388b13 0x145a2cfc72b1b65 0x1e4228bc1e507ca 0x163406e45c58d2e) (w 0x36ac3e5883d0b16 0x162e3dd8f2281bb 0x99a2e4c1fd0c2d 0x146327864d00a2))) (q (q (w 0x300c0a583b11a25 0xb24615426796e6 0xe140d6819c8bb7 0x32ca33cc1c7016e) (w 0x239c4d783790aaa 0x19fe397801f000a 0x71c71c87290e95 0x158c4e98379165a)) (q (w 0x275447389af13d2 0x834104867f114e 0x36ca363c5a30c62 0x1b7638988e906f2) (w 0x1ca43958c051409 0x1c864d886dd0e17 0x275c3c0c66913f5 0xb54008828e8f13)))) (q (q (q (w 0x14ec3a18edd08f2 0x1b0c3c484971c72 0x72c0e484f70d92 0x124c24b8199038e) (w 0x82c10682090cfe 0x1df4157862d0c62 0x7263ad85a30ef2 0x54c502872b0db9)) (q (w 0x2cb42c0894f1362 0x82433f875b0392 0x168c31886c7041a 0x72c29e872082a7) (w 0x1bb43798581038e 0x82433f86c702a6 0x168c318875b041a 0x7262ae8cb282a7))) (q (q (w 0x6720e5c6671401 0x199c4fd42d5851a 0xdd41b188de8cff 0x23741b6897a8d8f) (w 0x3c23c46c78d8e 0xe1433c819d0a76 0x1b766fa8478870b 0xe143be86ed1dad)) (q (w 0x32046d88c9a870b 0x2a2440889808e43 0x1e464d68c931772 0x1e442ad8d2d0e41) (w 0x3a9401c826d046a 0xac4361849b00a2 0x14cc146828b03ba 0x5840b3819d1912)))))) (q (q (q (q (q (w 0x43405b8679026a 0x1d0c6e58e391bea 0x54c2828b2d070a 0x13dc22f82131c1a) (w 0x125c31686310436 0x143424985a30eb6 0xa3a028c01f0f12 0x11e47528a63045e)) (q (w 0x38e429c8df5028a 0x14cc376868f0d86 0x64c0d68c890efa 0x18c424b8505165a) (w 0x1d6c0c881530c5a 0x7c3c441ad8b46 0x18c411081ad03bb 0x18b4279805102a6))) (q (q (w 0x156c47241ad8b46 0x1b2421c426d8aba 0x5140ce853307e2 0x38e46fa80b70cf2) (w 0x141459683850e86 0x54c316875b092e 0x1e242d18631042e 0x146028801f035a)) (q (w 0x6b600f867f1401 0x67429982850d25 0x1d0c71c80b70cf2 0x6b42828b2d070a) (w 0x125c02884f7042a 0x18c4316875b0926 0x320a028c1530b46 0x26c2028c051114e)))) (q (q (q (w 0x27ca0a9c9af000a 0x2920d6c9d50cda 0x19644f6428d813a 0xe163368a008563) (w 0x260a33fc1db064d 0x1cbc00288e71c9e 0x1b0e02885450f12 0xd540e386fb0b01)) (q (w 0xc3c7a78255162e 0x107418e88288d93 0x27ba18ec37907c2 0x27dc4bc87218562) (w 0x27b218ec005063a 0x1b243c8c96d0cd6 0xf2c1c8831d1332 0x1df4002894d16d6))) (q (q (w 0x1d6c2d1876710d6 0x27dc78c8720863b 0xc9a364c005168e 0x19fc3648929063a) (w 0x144a688e716d6 0x21ac3be8aeb02a6 0x1d6c2d187670d86 0x19fe3888bf2863b)) (q (w 0x3b7218ec31d0f11 0x159c64146c391e2 0x320a18ec051063a 0x14418e86c98ada) (w 0x15ac3c08a98863b 0xc7400f80510c16 0x15141bc8bf28e43 0x14441a8a050e26))))) (q (q (q (q (w 0xc7400f872111d2 0x1f8610683268f57 0x14342d187ab1362 0x1eae390831d003e) (w 0x1fae10683f90549 0x3be44da8a7d0cfd 0x182c34787eb11c2 0x1b6a3f5c33b037e)) (q (w 0x1fae3f58533078a 0x1ffe69587131b51 0x28645648b0b08a9 0x1cac4c8845b067a) (w 0xcec0df86e30dc2 0x1fac69587ff106a 0x1442a285a30926 0x1c842d5831d1742))) (q (q (w 0x168c3ad8f53051e 0x37643d58b2d0332 0x150c361835c867b 0x1bcc37684090282) (w 0x10241ab435d8dea 0x11540e3832688ab 0x1bcc37a858106ba 0x168c3ad84970dda)) (q (w 0xcf4390831d0a1a 0x7c6cb88e8838f 0x26c2193c01f130a 0xc9c1aecaeb1cf2) (w 0x15140a088e90e16 0xc9e2048713003e 0xc74390833d184e 0x116e3ad85a300a2)))) (q (q (q (w 0x6346d2820d18a5 0x116c22a87090b02 0xcf40e383270efa 0x168c028831d0e42) (w 0x1f846d243278eb6 0x1604474818d06ba 0xc9c37d87290e8e 0x1c8419e81c70efa)) (q (w 0x1442a285a30eb6 0xc74389801f0a1a 0xde41b68992838f 0x7e40f288be863b) (w 0x305c33c8b16864f 0x2dc776433d884a 0x2b7c3498285033a 0x1df42998b110dea))) (q (q (w 0xb5219ec747067a 0x50c67242d5802a 0x117c12480390936 0xa141c4838b010e) (w 0x14143a38493033a 0xf6c147403985aa 0x1a3c70f40879eba 0x11e404383c50a66)) (q (w 0x2dc0cd80bd0a86 0xcf40388039001e 0x87c10b807305aa 0x2bb42498497041a) (w 0x1d6c3a38b2d0b46 0x1442b3856b0a0a 0x14ca0cec7b90bc6 0x21c124c68f078a)))))))) (q (q (q (q (q (q (q (w 0x66c05e854308f2 0x1c401c800f016e 0x1d1c249849709ee 0x1d6c57680730a0a) (w 0x159c2b58b2d14da 0x178c2d1863300a2 0x3eba01cc7b9186e 0x38fa038c09318c2)) (q (w 0x1c404d8a5314ae 0x7642a1804b08f2 0x125c0cc83f90282 0x10f2025c5050e8e) (w 0x1c6689868f1eba 0xa41fb80070519 0x1a4c03d8c61020e 0x1c427b8d39054a))) (q (q (w 0x6441e38dd70326 0x124c24b804b0072 0x15ac596875b15da 0x1ee431980510ace) (w 0x21201cc5e30b46 0xf1c6a281bd1b86 0x2c08381c705aa 0x124c01c8283002a)) (q (w 0x2cb43ad85a315da 0x178c02885670ad6 0x23a201cc19d0f72 0x1bb476a404b86ea) (w 0x21632c89fc80e3 0x1e22043c5e51e2d 0x1464140398072 0xe601c801f0137)))) (q (q (q (w 0x2f6002801f10ed 0x27ca083ccf912dd 0x6464b683d10cde 0x14473855515d1) (w 0x30dc61841938e5e 0x140c989ec8337 0x64e3dc8c371d8a 0x12d20cec0051299)) (q (w 0x16bc3dc801d0082 0x288421c40418e46 0x12cc64c8f04838f 0x76618783c1003a) (w 0x2d40ec866b12d9 0x85c3dc80df1df6 0x144f6819d0326 0x2e8c77d41939d6e))) (q (q (w 0x30e42d7861d13d2 0x257c0cd8bcd1dfa 0x66e0c987b90ece 0x1e4433e8d3b1b0d) (w 0x1d1c09d8f05078a 0x41c18b80090f72 0x1c8c3c8419d8326 0x24cc0808de48507)) (q (w 0x41c080c4ff0ace 0xa0c3c885af1602 0x41e0cd8193033a 0x85c1158491093d) (w 0x19f408085af078e 0x544a7894d0ace 0x66c083819d8f72 0x72a083c0390326))))) (q (q (q (q (w 0x27ec083894f0082 0x8ac18140418326 0x1d9c4af83c1003a 0x8ac00b419b8f72) (w 0x2e8c1ab85e9084a 0x30dc08083170276 0x19f40cd819d067e 0x1ee402087470ace)) (q (w 0x10608381930072 0x12cc77d813b1e09 0x1046414101861e 0x4063a381008083) (w 0xd5c05f83f10341 0x1d1c18b85070276 0x64e58881c0820f 0x17a429e86250a66))) (q (q (w 0x30dc3a38bfd1dba 0x64c3bd419b8f72 0x10940cd87010de6 0x1d1c6e0835706b2) (w 0x305a0c9c7b9186e 0x1df20cdc425162e 0x1c240cd86211882 0x1d1c0c987030dea)) (q (w 0x71a0c9c7b9186e 0x28820cec3150692 0x9da0e3c439071e 0x3d74214834b0556) (w 0x67c61b877b038e 0x67401c8ef1067e 0x9c15941cb8f72 0x9e29c844b0486)))) (q (q (q (w 0x1c0430e86250ee6 0x8ac71685328457 0x288421c8f5d0696 0x30dc3a381cb0eba) (w 0x9a0e5c1430f72 0x38b4299861d0c4a 0x71c7ae84290696 0x6740e586ef0de6)) (q (w 0x41c0cf8c370e8e 0xe477887b9067e 0x9ea013c1930286 0x9540cecc7500da) (w 0x50c013842f182e 0x29b408080730326 0x14343dc833f186e 0x157476040278082))) (q (q (w 0x24fc4b0819386ea 0x105c3b380271f06 0x1a0a013ce3b0082 0x71e2148a21085e) (w 0x18843be86251575 0x96c0cd87030dea 0x1ee461b814315be 0x14ec26986d08397)) (q (w 0x187431286291cce 0x71c58885330b66 0x4040398107033e 0x105c7bc80410a1a) (w 0xe43b38f7f034e 0x9c46c87b9186e 0x31d41a5825d0076 0x30dc0cf81c70872)))))) (q (q (q (q (q (w 0x23640e588950f72 0x14340808073020e 0x69c20b8f790082 0xe43b380271efe) (w 0x305c12a8c748077 0x30dc0cf81c70076 0x23640e588950f72 0x14340808073020e)) (q (w 0x69c20b8f790082 0xe43b380271efe 0x3bec05a81d8804f 0x12c54e403b81be) (w 0x15742e68a050e56 0xcfc01d898511d2 0x7c3dc850d129e 0xc82025c0270082))) (q (q (w 0x5643f68b071dc2 0x66c12a810d06ea 0x12c1c8842f182e 0x3442ae803b130a) (w 0xcfc61b890b03b6 0x1ee4013894f11d2 0x9e020801f0a1a 0x30f201dc72b1409)) (q (w 0x2d144a74027804e 0x12e00b81088083 0x1ce4a7801f1299 0x346013894d0321) (w 0x253c33783d11401 0x3a1a080c02712de 0x4d430441078e8e 0x289460b87cf18a6)))) (q (q (q (w 0x18c4248863709ee 0x87446080390f72 0xe60138a6d07a2 0x7c500866d1531) (w 0x30dc01c856b01a2 0x8743dc860b07a2 0x2d1403940d1804e 0x34601380d100e7)) (q (w 0x15b401c80050081 0x40201cc02701a2 0x16bc0398c37003e 0x9c10e87b90072) (w 0x1cc61b86b48083 0x8743dc80390b5e 0x197c4f740d1804e 0x27544f989d10162))) (q (q (w 0x27a2058c529003e 0xf4406880b10082 0x230401c85af00e6 0x1063058027043a) (w 0x4d40bc8c291a9d 0x29b406880410ad6 0x16bc2db8073186e 0x1ee4013821d0072)) (q (w 0x14e43828656804f 0x4c23c40398e86 0x19c442240418992 0x39d404440739812) (w 0xb3c1b58c9f09e2 0x2d2c0bf83c5182e 0x1ac220843f1516 0x8743dc809f05f2))))) (q (q (q (q (w 0x11e45828016813f 0x258c423810902c6 0x32fc2b5898704f6 0x2d2c2ed828b0502) (w 0x1ee4170843f05a2 0x12a058c21d187a 0x13dc65685af0b46 0x27c10e8cbf0162)) (q (w 0x30f41708b4b0ad6 0x1bb43bf404b8f72 0xb442ed8d16813f 0x8743dc82e1087e) (w 0x1de4378864e8163 0x141c04f8d570162 0x12b408481291ca6 0x12c2d98cad1c4e))) (q (q (w 0x2d2c2ed856b197e 0x1ee4170843f05a2 0x552025c21d187a 0x21dc40d80d9160e) (w 0xd8c6f283070686 0x113400c88990e6a 0x43409487f3111e 0x9c02581791ada)) (q (w 0xa243a98cbf0ad6 0xf6422083911696 0x30f43dc82e1087e 0x39d475a404b843a) (w 0x1ee417085db0096 0x12e61e856b043a 0x305a028c5e300a1 0x1ee42b58a251bb2)))) (q (q (q (w 0x19b4694409f843a 0x302460b844105f6 0x144025809f093e 0x15ac61e821d0f72) (w 0x27e37685928097 0x12c10e8c1d1c3d 0x512025c7b90ad6 0x1bdc65840b18bda)) (q (w 0x406003814481a3 0x4262a6859917fd 0x58e3b786d90ee1 0x646358846d1cb5) (w 0x2e620cdc3a91435 0x36547b0825d1da6 0x71e1fc8aac833f 0x72e39380fd1b09))) (q (q (w 0x2b020ecc3791b79 0x1c2429c422b856e 0x113429c42838dfa 0x7c4cc42898896) (w 0x2b2c199428d9336 0xa9618d83910746 0x15e2167ccff1051 0xa0413188a105a2)) (q (w 0xb5605a814684c7 0x256a181c20d0b15 0x97413c87e700d2 0x1a4173433d939a) (w 0x7c00289ea85cf 0xd762b586348693 0x17821b5c4a70b39 0x1984437438b8fb6))))))) (q (q (q (q (q (q (w 0xf1e008800b002a 0x4d42608d630a7d 0xf462b484ff0e8e 0x23121edc4c908f1) (w 0x10f649f83c10e4a 0xd763d985eb06b9 0x441188d270669 0xf9c6754455845a)) (q (w 0x117e1b18a6a88b7 0x306a248c5b10a3d 0x14e40a283db041a 0x12ac31843db8a7a) (w 0x12b6336886e8937 0x178c259c5a10c61 0x8b41188e488a9b 0x164e0a08e4c8b17))) (q (q (w 0x1e8a0e5c5b10395 0x11e41ed84d307f6 0xf6e3d985eb0e7e 0x16762b5812f1651) (w 0x173618383a11be1 0x176e21d81650881 0x12422f0c30f0dd5 0x82404b44918ada)) (q (w 0x17a46fa40978be2 0x18a62f18df48c43 0x396a31ac21d1125 0x1bfc3af8761047e) (w 0x8fe3d78dcb0d4a 0x346a337c25b04e9 0x61a33cc4cb09de 0x61e37886ff095e)))) (q (q (q (w 0xc3c62a804d187d 0x1a0e7b08084895f 0x1a4e07180f31109 0x2212358c1311e99) (w 0x1a0c35ac1270262 0x3dc6bb468393f6 0x1a471e80848d87 0x3bc72546eb93f6)) (q (w 0x1bae37586828e0b 0x261437582450d05 0x23a41b4899b06e2 0x2212341c10b06f2) (w 0x2ed2375c06300d2 0x1f3419486e70dd2 0xaac35c43298e32 0xca155c281053e))) (q (q (w 0xe845554033806e 0xc5414746b98e36 0x135429d46e79e0a 0x4ec66444d389a6) (w 0x16ec2d4800c89ab 0x1d0c2368bf48dd3 0x14fc021827a8e17 0x1c863a1847304be)) (q (w 0x2b92394c5ad1545 0x2dc0da47538f76 0x15f40d2476f816a 0x1dce68987bc8ee3) (w 0x14823bfc5e31c71 0x3c424847918b52 0x7bc0678b908923 0x1e2a3d1c30706be))))) (q (q (q (q (w 0x29d406e8df3098e 0x20a401180c9007a 0x1ae45c88df10b36 0xd7c5a78e1b083a) (w 0x1e8c39a874f060e 0x3761d1871b07c2 0x32423d1c5ed10d1 0x35b40bf8521005a)) (q (w 0x1eae10985b10922 0x14fa3dec7af19a1 0x173c68747cd8252 0xb4e169809c8f9f) (w 0x3e4a3edc3e516b5 0x299430a421b8436 0x1f86168828e8c2b 0x34c409f81390511))) (q (q (w 0x4fe2aa8bf28273 0x1b5436982af0fc1 0x50462147e18702 0x11cc6c447e78e8e) (w 0x8444588fa68fd7 0x1aa6354884c8fe7 0x11e23ffc319017d 0x150a408cd3d1c5e)) (q (w 0xb4a41ac1410e8e 0x15a429c42d389ae 0x372a26bc74309fe 0x297452248458f62) (w 0x3472264c4cd0992 0x840af44cd87c2 0x3ba2010c0570142 0x123c30340578ac2)))) (q (q (q (w 0x17ec39f8cca8143 0x1cfc63846078d56 0x212e2398dd4908f 0x1d1c18b813b06b1) (w 0x163c27c8bce909f 0x224e07a8c6a90a7 0x14f244cc0f11649 0x6542fb48a18e86)) (q (w 0x17de2eb8e06832b 0x1ca215ec2bd1015 0x16a45df480b8f76 0x22c62d48bca914f) (w 0x3b7a2e9c5d30fc9 0x1d7c69747e58e1e 0x20e63d88838916b 0x2d9a460c7a91a65))) (q (q (w 0x1d643d08d2105a2 0x137626e85d4918b 0x175639187a91189 0x107e1f08367083d) (w 0x2392462c2071cf5 0x23664c0890701de 0x21da457c8af0839 0xb0a479c131024e)) (q (w 0x9d4161c3810542 0x24fe2b188e6923f 0x3a1201dc72f0075 0x12b443f494183ee) (w 0x1d142398f02895b 0x253e063895c90ff 0x254e534856313ad 0x23e20e7c745039d)))))) (q (q (q (q (q (w 0x4c41a7495583ca 0x257e0a1834e92b7 0xc3c5e089cb0825 0x39c07c84ac8827) (w 0x233c0f4892c92c3 0x2da406c867a92c7 0x237462c88fe8cf7 0x377247fc98f1306)) (q (w 0x11c6132874508e2 0x200c22284470749 0xa5c27e888d1012 0x15d415c86c1094e) (w 0x2e2c5b18a23098e 0x22b43b2878b0836 0x2c1c3ee8a751056 0x1c3c3b3872b101e))) (q (q (w 0xe961d083710e9e 0x25fa222c31502c9 0xa72223c7271066 0x1ee4232429d86fa) (w 0x255a232c20d0782 0x25743c283c714e6 0x29cc4ae43c7818e 0xf1c3c340c7818e)) (q (w 0x6a610a81a889fb 0x8561a18f650689 0x29ba22bc97708ad 0x1c9420345758e4a) (w 0x70e0e1894e880f 0x1ad222ac72708a9 0x1c9c57146b5826a 0x1d962f687e68d83)))) (q (q (q (w 0x254a0cac3190329 0xa145c44319829e 0x200e2ba8b828fcf 0x383a28ec3bd0a39) (w 0x81c79848098416 0x1f1639d87c4911b 0xd7200ec5750039 0x1d7c043435d843a)) (q (w 0x71e0a081c6810f 0x1f32282c5050c51 0x1cd422d45758a0e 0x13262fd84c888b7) (w 0x229a314c56d1131 0x1edc25a47cd8a02 0x10463d68410896b 0xe72270c73309c1))) (q (q (w 0x1d0c09c439d8e82 0x1f8616187e08273 0x19ea44cc1311ac1 0x19d414e467b8752) (w 0x19de33b8842853b 0x99a421cf3b1f19 0x3cec20942678f76 0x229e1408d748827)) (q (w 0x8aa370c6e10dc9 0x1c64084422b87d2 0x1b9639987d28213 0x3ac228bc71b0a2d) (w 0xf6c23d47d38e66 0x48e39d812287b7 0x27920cfc19f1301 0x4c47b0447b9a02))))) (q (q (q (q (w 0x273464d8ed310ce 0x36540cf866904ba 0xde46b5419f9902 0xdc41b4819f12a7) (w 0x24c432c892e833f 0x67e0cf8ec492af 0xeb432c87451221 0x25761df8901121e)) (q (w 0x269c23d87450759 0x7c1c8895d17a6 0x3d741208de092bb 0x28a423d875304ba) (w 0x288474d496d934e 0x97423083f11eba 0x1774084496f8386 0x24045f68921068e))) (q (q (w 0x1cbc6338f27198a 0x2ec45b28c848213 0x255c1ec85dd022a 0x25bc0e08cc50ea6) (w 0x70c4ae896d0212 0x35ac1b68ec5003e 0xe0a084c19f0db6 0xbc422c411588c2)) (q (w 0x9dc4b38382868f 0x45458c8241068e 0x250c18e89bd06da 0x2ee76280bb11c2) (w 0x4564b783fb15ed 0xd1e4d4836d11ed 0x55c4d385991ded 0x1c4c00f836d0372)))) (q (q (q (w 0x55e0ed854b09f2 0x6e611f86790f79 0x3041358157161e 0xcbc13b8055008a) (w 0x10a41208b3b0292 0x1e1c20083ff084a 0x4541a38f371e8e 0x42405d81c30c16)) (q (w 0x5267628529033e 0x2e045878c470371 0x2ec1a38ec50386 0x55e340819f0212) (w 0x2bdc3a987410759 0x5240ab896f0382 0x3b1408480bb0386 0x191447640bb833e))) (q (q (w 0x2b0c19488ab02c6 0x235455e85990752 0x23dc46e83b31742 0x152c27c801f11ea) (w 0x42676281c30176 0x9747b38c5b1c89 0x2124523898907f6 0x264452c87b311fe)) (q (w 0x4241b6837512f6 0x152c00f850d0e5e 0x2eea084c0bb1d8a 0x1d3c63185990752) (w 0x5261ba88f511aa 0xdd40a48b2b161d 0x7c0e181091936 0x3b142a584f90e26))))))))) (q (q (q (q (q (q (q (q (w 0x2382084c0bb0d8e 0x67c05d810914fa 0x4260cf86da8177 0xa9c1b1833d1901) (w 0x229c42c828f1936 0x11043f0838109d2 0x387c3dd82fb087e 0x3b140e1821d1b2a)) (q (w 0x2c8c29480bb0212 0x1ebc3af89c48177 0x16942f389688213 0x55e1e38b188293) (w 0x193a0b1c6410fbd 0x1cf437f8b9d0582 0x6e62778ad4833f 0x241a11fc4e909b1))) (q (q (w 0x3425643478cb6 0xf1e17d8c3c8767 0x41c44744299c3e 0x27b2083c44b089a) (w 0x11664fd844d803e 0xc9225dc6910975 0xc9618383610e36 0x26c21b0cf5d06a9)) (q (w 0x2b6a26cc9af0176 0x25bc4cb46418e9e 0x1d2c4b5836d1b2a 0x9b433488e50cd6) (w 0x3ad233cc72b0e1a 0x7d446446c781e6 0x1d4e1b9867a8e1b 0xdfe1bf837d0685)))) (q (q (q (w 0x37d23efc0f3065d 0x30223f0c73f0bd6 0x361a447c5a10b5a 0x3a470b48a78f6a) (w 0x17b424d8c1a81d3 0x5f402387a28937 0x16742b582091852 0x144f747a3825e)) (q (w 0x1d1c4d048ab803e 0x22ae45589fc91bb 0x1bdc2478e0b1c6d 0x131452048f78e02) (w 0x50c71f44c38986 0x12ce2f384b2898b 0x160204fc6dd013d 0x204a0c6c18d0b4a))) (q (q (w 0x42c3a5458198ca 0x1d7c2fc87a08217 0x1a8c24086108bf3 0x21245508a4710e6) (w 0x1a8a308c5cf0a8e 0x144c23e8485154e 0x173c2a384f90c22 0x224c3848c1088fb)) (q (w 0x1b763d88cd08c23 0x23fe28085a114fd 0x3dc449802b1d29 0x38c60649438e4e) (w 0x37324aec30f01e6 0xc3c5a149698e26 0x25ce2de8ce292db 0x147a06dc25d01b5))))) (q (q (q (q (w 0xbdc175445d88ba 0x27e379809e85d7 0xf940f685d71b05 0x123c24b85c085ef) (w 0x25e62aa8d8a92ef 0x2fca4bdc5e91cf9 0x2e745bf437786ee 0x1ec477f497d851e)) (q (w 0x22d624b88b492ff 0xf043928b931a25 0x38046c1498185f6 0x26162f78c189307) (w 0x5524c3cc131935 0x18d20aac0d90752 0x216464d49898bca 0x26361e08c9a9317))) (q (q (w 0x17be2f285ef13fd 0x4a4c7c0051939 0x1532282c5050c42 0x1d7c3d0454d8ace) (w 0x16444fa46218e7a 0x26463528ef48f43 0x104a4e1c7b5165d 0x11324e2c6f30df6)) (q (w 0xe1c147444d800a 0x272e6468ee8870f 0x222a2d4c5a917c1 0x1e2c26389e10d3a) (w 0x144eb469d9472 0x27862d6845c9117 0x326a425c1331095 0x59c30849c7938e)))) (q (q (q (w 0x3922308c72702d6 0x49425649ff861e 0xf044c084409403 0x14562c785149437) (w 0x3602511c74f14ed 0x632512c3fb073a 0x17d471c418d8bce 0x16645a945e78e7e)) (q (w 0x55638a81550752 0x2802514c36d1b15 0xcbc12288c5111a 0x29061b68aa49477) (w 0x290e3938da11509 0x175c36c878d0dad 0xdb4398805707d6 0x25bc0e040578226))) (q (q (w 0x4ec25641138a16 0x1604373478d8286 0x3d743a38ce106a6 0x15542ae89e88b03) (w 0x281405d89f6948b 0x29665228d8a94a7 0x296e48580bb1211 0x2976022804306a5)) (q (w 0x27f64fe80bb13dd 0x25aa531cccf1935 0x2cfc7d84a658cc6 0x123c3dd86330c12) (w 0x18262d684ef0926 0x27943878ec50e95 0x9745cb4a67804e 0xbec7c78a6b81b6)))))) (q (q (q (q (q (w 0x87410f8a6914ce 0x1cbc4a58d950c12 0x362c4f3460993ae 0x18cc2a285f314db) (w 0xc0c1068ec50e52 0x9c4f287bb0c12 0xc0e4f185ad09de 0x1cbc4a58f8f14cd)) (q (w 0x18264eb821d14d2 0x299c30482fb14d5 0x87410f8a691b2a 0x3d72304c9d70e5e) (w 0x97421f8de1054e 0x29b2319c2fb1e6a 0x37446044a6787f6 0x29b4043c7bb010e))) (q (q (w 0x2394534837514ce 0x326c4eb802713ca 0x1eec181860906a2 0x28a181c94b13c6) (w 0x3b1411b808d05b2 0x394437806312d6 0x5f40bc80550182 0x23c086811f1852)) (q (w 0x18dc46484db03be 0x1fdc3ee87e30436 0x29e445c85830b36 0x249c4f385dd1472) (w 0x3d741fc83fb0522 0x1c3c4ef89bf07b2 0x326c397802713ca 0x182c2868a9506a2)))) (q (q (q (w 0x30541c88b2b120e 0x3ec202ac7bb1296 0x18241818055167a 0x1564f187bb13ae) (w 0x3074394854d1811 0x9740ce408d8ace 0x30f417d8d950e42 0x13fc046821d043e)) (q (w 0x278c3dd80550ace 0x308460f8c0880ab 0x20e2046c7bb042e 0x279c4ee83fb0bd6) (w 0x25ac7628d8b0cc6 0x2ec4eb802713ca 0xf6c29c408f84da 0x2e8c41c87011c16))) (q (q (w 0x1d1c1fd85eb17f6 0xeb47418a7a8147 0x19e428e411f8e56 0xdd433d419d861e) (w 0x276c0ce821b9936 0xbec08f84391eba 0x252c3dd8907011e 0x279c13688e50e8e)) (q (w 0x275405d89d70146 0x232047c02713ca 0x1eec0478217183a 0x2364ea80bb13ae) (w 0xfec2f5849d010d 0x3b1453682170f76 0x252c4f187bb067e 0x2ec4eb802713ca))))) (q (q (q (q (w 0x21e02a89d504da 0x2754013875313c9 0x187c6678a6c811f 0x3b140478c9b1c0a) (w 0x9b401389e51296 0x3d72046c08d13aa 0x335c21c89e7033a 0x1d1c4a583ad13b6)) (q (w 0xbec10d80bb13ae 0x9b40438907011a 0x27944f187bb11ca 0x21e02a89d5004e) (w 0x302417a82af1d71 0x307460a877f0b02 0x87459581350ad6 0x2ec4eb8747010e))) (q (q (w 0x1eec4a5805513aa 0x1d4a02ac9e3004e 0xa9c4f28c9b067a 0x155c4a583c5077a) (w 0x1d3c06f8c9c810f 0x33046c180c11512 0xfec4f3872b0bae 0x10e449381db07b2)) (q (w 0x155c3898f0b0882 0x3652046c9070b22 0x241c17a808d010e 0x1cbc27c8dac810f) (w 0x4d409689d7124e 0x2362c88557021a 0x3d8c1e180690895 0x21c61e89cd01b6)))) (q (q (q (w 0x21e6ca894b12ca 0x21a047c5d71471 0x36a043c907011a 0x2361e189cd1ee2) (w 0x8445c68d95187a 0x27644a589e3010e 0x234319408780aa 0xdcc533408d9296)) (q (w 0xc3c43f8c9b086a 0x9941a783530e0e 0x2792051cb9910de 0xdcc4a58d1514da) (w 0x10d208fc9e3011a 0x3e2a0cec5451aaa 0x241c49383910b2a 0xc3c67e84470d86))) (q (q (w 0x3d40ce811f1936 0x275402a89d90146 0x27943878745010e 0x278c046894b1a2a) (w 0x317c53340a393ce 0xd5c0ce84270d82 0x28c18b812701ca 0x1d1404389d50f62)) (q (w 0x27644a58d1513ca 0x278c046896b00aa 0x3d4072886e8147 0x151421a819d1132) (w 0xe744f3872b14f6 0x28c1a88c9b06e6 0x278c68a89e5011a 0x275402a89d91296))))))) (q (q (q (q (q (q (w 0x342c4f2408d810e 0x1bd41ec8425114a 0x9941a783530e06 0x252c5cc886f12ca) (w 0x249c2eb8211120e 0x224c0bd40a3840e 0x222c2b484ff026a 0x2a1208fc0f50e46)) (q (w 0x4d41ab80350dea 0x22942a2843507b2 0x3d408f89e517ca 0x10b208fc5d70e56) (w 0x2e6443780a304ca 0x249c3a2872b023e 0x28e1088907040e 0x252c051839d13cd))) (q (q (w 0x21642128c488147 0x279208fc30f0d86 0x222c01d8cdf114a 0xd5c4ac89e707b2) (w 0x49c4e6806f15ea 0x28c004800f062e 0x864483811f1936 0x1d1404682070422)) (q (w 0x1544ec894b13c6 0x21e6ca808713aa 0x241c7278cfd1935 0x360c2c7859513aa) (w 0x79c1ec85610e9e 0x1cac1fc89270bae 0x326a046c3fb13ce 0xdd43a680a39946)))) (q (q (q (w 0x14cc2c189831b06 0x27943db868f078a 0x79c2eb872b011a 0xfec1fb892713ce) (w 0xf641f88f5d07f2 0x326a046c5611296 0xdec1ba896b003a 0x1cac57489da803b)) (q (w 0x2764472801d0ac2 0x104453289dc803b 0x252c00e89e71d32 0x7647289d9011a) (w 0x1cb44f3839d13b9 0x158454e894b0e56 0xc8208fc8e506ea 0x6761d387e50536))) (q (q (w 0x278a10dc5611b15 0x21c02a89d9023e 0x1b8c36f8b50823f 0x365211bc3751b7e) (w 0x1ec4512426588c2 0xdec10d89e70e82 0x252c1df826512d6 0xa6e18789d9011a)) (q (w 0xbfc21c83ad1879 0x333c62a81cd0446 0x7363a087b11826 0x86c1bd826512d5) (w 0x326c14d81cd13ce 0x23400e89e5023e 0x252c4ec808711ca 0x1f7a00ec05513c6))))) (q (q (q (q (w 0x16544844087848e 0x45441d408d8b1e 0x2bdc230883a822b 0x155c4734115822a) (w 0xd244fc411f8ac2 0x86e3958e4e839b 0x1882111c44d13f5 0x7c4fc42658bca)) (q (w 0xf046888c9c8537 0x102c62442af8722 0x11b42fe854285b3 0x28f401f846a85ff) (w 0x173c39986a30caa 0xfe478d403f8a8e 0xcf638c86be8607 0x3219fc7710369))) (q (q (w 0x3a9a1a4c5b50b4a 0x11b4082435183ca 0x3e465741058d4e 0x151c28a43739212) (w 0x7c64e871909f2 0xeb612c8ae686f7 0xf0618980eb066d 0xf0e12c82e104ed)) (q (w 0x11721e2c70b1955 0xfa1edc00d0dd2 0x2ac43e28513004a 0x228c4548a4714ea) (w 0xfe15b8122804b 0x13e42c787190049 0x2cc2e78547067a 0x2ce5268b84804b)))) (q (q (q (w 0x27aa15bc1330959 0x14494429b8536 0xd94137433d803e 0xadc698426f860e) (w 0xd965218c9a856f 0xade15b81291a61 0x175c1f581e31b05 0x9432043f18e6a)) (q (w 0x14043c840258b1e 0x24c20781d687ef 0x3414384824a83af 0x29c15180888497) (w 0x4c1d940898156 0x16d47cc85a5014f 0x29e00b80a68157 0xa8e4d7801f1361))) (q (q (w 0xf0a1c9c3931721 0xa0412c82e11f56 0xb861ef85cc84b3 0x1c6c3b58a970649) (w 0x1daa1d9c0cf0752 0xe9e38d83a71eee 0x2e421e1c1ef1e71 0x2fca207c30707c2)) (q (w 0xefc64d44118aae 0x109e35b8c9a877f 0x376a163c2c70681 0x328464d442d825e) (w 0x11763008468888f 0x66a208c7130821 0x326a234cdeb1536 0x3f464d41cb8396)))))) (q (q (q (q (q (w 0x11ae27789c281fb 0x1f62077c0ef1935 0x17d440845018742 0xc4c64d4513892e) (w 0x1d442c38b6c8627 0x9263db82488a2b 0xeea2a3c49d13e1 0x27c42df807d1a6a)) (q (w 0x13cc3da8f950292 0x69c679820b129a 0x82e27884ea80fb 0x132203ec07d0359) (w 0x326a1ddc35d0f66 0x91c64d43c98792 0x9061208c9a848f 0x326a198c3311935))) (q (q (w 0xd6c64d4335866a 0x13ae51a8c9a86b7 0x326a199c3331935 0xef464d43b18762) (w 0x3de07b8c9a877b 0x326a19bc3371935 0x28dc64d432f865e 0x3e607c8c9a8b03)) (q (w 0x326a073c0e71935 0x3ac64d40e381c6 0x3ce0798c9a81d7 0x326a07fc0ff1935) (w 0x1c9c64d45878e4a 0x9161228c9a8b7f 0xf5a187c30f1935 0xc4464d43d78636)))) (q (q (q (w 0xede1db8c9a8623 0x9321dcc3b91935 0xc6c1e9424d8636 0xf361e68c9a87a7) (w 0x326a1e5c3cb1935 0x2cec64d45dd962a 0x17f65d68c9a8bcb 0x326a300cb871935)) (q (w 0x315464d460995f6 0x18ce6228c9a8c3f 0x326a320c8331935 0x227c64d46558d2a) (w 0x19e65e08c9a8cc7 0x326a33dc89d1935 0x2df464d469596d6 0x1ade6138c9a8d47))) (q (q (w 0x319235fc9a31935 0x32d464d46e98636 0x1c965f88c9a8e43 0x326a393cb931935) (w 0x21ac64d474d902e 0x1d4e6708c9a8ea3 0x326a06fc0df1935 0x194464d40318062)) (q (w 0x1dfe65d8c9a8ca3 0x326a3c8cca71935 0x1b1464d47c59a4e 0x1f6669b8c9a8d8b) (w 0x326a3f2cca51935 0x29fc64d47f795da 0x205e70a8c9a9023 0x326a419ce931935))))) (q (q (q (q (w 0x3a3464d48399caa 0x21665788c9a9077 0x326a05cc0b91935 0x218c64d486b90da) (w 0x1cde39b8c9a90c7 0x326a25cc4b91935 0x3c2464d486d9db6 0x224e6c68c9a9117)) (q (w 0x326a252c4a51935 0x3c1c64d47558eaa 0x210e4218c9a9133 0x326a44ecc4f1935) (w 0x3d8464d489f9eaa 0x22a67b68c9a914b 0x326a4a5cb0d1935 0x3a2c64d496597ce))) (q (q (w 0x260e7958c9a92d7 0x326a4d1ccbf1935 0x14c464d49c39a8e 0x27367a58c9a8a63) (w 0x326a4f8cf1d1935 0x2b3464d4a25985a 0x62e0c58c9a946b 0x326a51bcf3b1935)) (q (w 0x331c64d48039006 0x290e65e8c9a947b 0x326a532cae11935 0x330c64d46c38d86) (w 0x147628e8c9a94cf 0x326a230c4611935 0x101c64d40c38186 0x1a6634c8c9a880f)))) (q (q (q (w 0x326a171c2e31935 0x99c64d42a5854a 0x162e2c58c9a84cf 0x326a22ac4551935) (w 0x178464d47058e0a 0x1ac63588c9a8bc3 0x326a360c6c11935 0x119464d44af895e)) (q (w 0x104e2098c9a88cb 0x326a4b7c96f1935 0x23fc64d496192c2 0x1b1e3638c9a91ff) (w 0x326a4b6c96d1935 0x1f7c64d497392e6 0x29a65d58c9a8fbf 0x326a4aec95d1935))) (q (q (w 0x27fc64d49439286 0x28ee51d8c9a93ff 0x326a50dca1b1935 0x45464d46938d26) (w 0x44e0898c9a822b 0x326a4e2c9c51935 0x21c64d43c18782 0x18463088c9a810f)) (q (w 0x326a1b9c3731935 0xabc64d49819302 0x92e1258c9a855f 0x1d2a12cc31b04b1) (w 0x484170431b9ae2 0x24a42708ad085c3 0x131c1c544e193d2 0xe2e3a7878b1472)))))))) (q (q (q (q (q (q (q (w 0x131e09e81371109 0x15fe0d2857f1169 0x1eaa3c5c9cd08c1 0x191435c47ab8ada) (w 0xf84183835f1506 0x1c5e1d0874f0e2e 0x41e6ec81071129 0x1272535c36d133d)) (q (w 0x2914514449d8406 0x5242f9854694db 0x8644c341498f5e 0x1d7c2fa879c8a8f) (w 0xd8c1a24a6f8e7e 0x38444ea4345860e 0x24cc6fd867c94e7 0x128c41e48a7914e))) (q (q (w 0x34e06981510f96 0x8520a8c01f1939 0x1bf419a410f821e 0x154c6e242158dda) (w 0x49c0358d668947 0x1f2e73d817f1ada 0x183c24284811521 0x5442c7854909f2)) (q (w 0x226c6cf88c2890b 0x4340938a8d03d6 0x8440bc8d6d0f96 0x452307c5d10a52) (w 0x78c086847d0c3e 0x152427c8b8f1b5a 0x5442c785d10e5e 0x243c30788ec822b)))) (q (q (q (w 0x454294856f0e5e 0x17442c784850182 0x15240a884f910a6 0x143405d872f0e26) (w 0x2ec50386690ce2 0x6f208acc810cd2 0x12ac31a433f867e 0x103a23ec5eb06ba)) (q (w 0xdfc1d7440f86be 0x20bc410841d0856 0x37c21bfc3e10e6a 0x1a2a1d7c307073e) (w 0x1c6c3b68b63094e 0xba421c44858742 0x10d457c42e98f62 0x140e2818d048a93))) (q (q (w 0x183e5e882c30d99 0x5fa30fc3130665 0x834133463581de 0x19c61d18e1a84cf) (w 0x2b92345c03b1539 0x33ea3e5c7b109fa 0x2c643cf46f98df2 0x1dd431f86948f3f)) (q (w 0x1d4e3c687528c7f 0x29d452385cf1569 0x27e376809e907b 0x1722461c7af1ba1) (w 0x1b7c5b145c989ca 0xe842108a9d052e 0x2d5c1f288ae852f 0xf941678eb28843))))) (q (q (q (q (w 0x167e389859e915f 0x29de03b80f90379 0x14e431688f70081 0xf422f40418e02) (w 0xf84719445f96f2 0x18b62d98b088a73 0x30ea080c0090201 0x365470f84290d4e)) (q (w 0x251253cc7b911ef 0x3024214ce1f0852 0x144eb856700a2 0x36644724a7d8f72) (w 0x275400f89d70096 0x12d253eca7914fa 0x1a7c2d18dd904b2 0x30f417d89450cd2))) (q (q (w 0x31ea12cca7914fa 0x165c0cc890f1492 0x92412c86f11f3e 0x168c2f18b2d18ee) (w 0x1d0c6ec869f0472 0xbec4a2866914f2 0x29f42ad8e1f187a 0x12c4768c831b2a)) (q (w 0x320a0ccca7d0cd2 0x34320ccc19903ba 0x19f42b380510852 0x1ee433481990446) (w 0x24fa0ccca7d14f2 0x9b44ea42398ab6 0x274427042398472 0x270c21d866301ee)))) (q (q (q (w 0x200c4458ec508ca 0x12c10e81dd087a 0x9660cc898d0f72 0x263445380050f11) (w 0x9b670f8c830332 0x1bdc2f4870b0081 0x2c406840418e02 0x5c24f844b0512)) (q (w 0x387c3468505001a 0x14cc37b87010082 0x9644c6833b0fee 0x1063dc80510332) (w 0x66430e89a31879 0x51443440b18082 0x4c0068017093e 0x8c41168336802f))) (q (q (w 0x1dea0a2c4950206 0x2634199423199ba 0x10a618982898b0e 0x14244c687d90a79) (w 0x141c21480b509a6 0x2c400b84e90332 0x96402880410b66 0xcca232c7b90676)) (q (w 0x40c0a2846f0506 0x6642c3898d08ca 0x5c2db826d0a1a 0x14402085b30162) (w 0x40e19d82590f72 0x1b4a0a2c245065d 0x2c08084d31302 0x2c400b84e90206)))))) (q (q (q (q (q (w 0x1440cc82590676 0x2e02085b30f72 0x8344d18c1d00e5 0x1ee402881990016) (w 0x29a005c0410b66 0x1042d9800b11ee 0x9ea005c7b900a2 0x2884533806d1026)) (q (w 0x1c0c3ae851d088e 0x189451287f718ae 0x101c4d18217043e 0x161c4c687b9082e) (w 0x96413681990a1a 0x9b40ee8c3d0016 0xc4c12280bc8017 0x161c41c8333065e))) (q (q (w 0x143c04017803e 0x10433484588083 0x147c48289c48083 0x27fc07b88110066) (w 0x20a436c87828067 0x29d47cd8b7880db 0x1ce1f487351032 0xc3c3a089cd06a9)) (q (w 0x2f648f83548163 0x72080c0291509 0x1b6426641038cd2 0x1cc441088b90e96) (w 0x87e692899883bb 0x96604687a1122d 0x9b63278fa30ca5 0x266a141c4e71425)))) (q (q (q (w 0xfa64ce89990176 0x101e2b5821d1d69 0x174a22cc66b08b1 0x56426f80591292) (w 0x1663f7887502be 0x56624784970b85 0x119600580271335 0x30f2020c04113ad)) (q (w 0x101c61e446f84fa 0x101e3c480f30c06 0x21ac247c66910cd 0x21ac437856b043a) (w 0xcba24bc21d0ad6 0x188445a449f877e 0x180a25ac73f108e 0x101e2038789092e))) (q (q (w 0x344050857b0fed 0x1c1c19940a18a76 0x18c61e40d18de2 0x4cc269c17d092f) (w 0x101c301821d0ad6 0x1c2419944078f12 0x3bc24f44df8de6 0x21e1de808689c3)) (q (w 0x286a273c669125d 0x38c21445058f6e 0x262c72b8d948853 0x387c11682410f96) (w 0x142661e8e1f163e 0x3c5228ec48f10dd 0x68423c83f50ec2 0x5cc2ba85e71bce))))) (q (q (q (q (w 0x141c40b898712fe 0x18c28e80150252 0xbec577873f0a12 0x1e2461e8e1f0f62) (w 0x9140348b1e87eb 0xfd661e8e1f07ea 0x38d2284c245163d 0xec46a88c7b07e2)) (q (w 0x36c5d7874f1902 0x179413d8d9518ee 0xbec1fa808d1f52 0x182c61e80b9145e) (w 0x4cc28e40db880e 0x3bc10881750252 0x1e2461e850901b6 0x142659b8d9481b7))) (q (q (w 0x1424437453390ce 0xbec21485330cd2 0x37a2284c245193a 0x58437b87010eb6) (w 0x58651287f702de 0xb2438183110145 0x10e428482750662 0x161c4c6843d0f6e)) (q (w 0x30f417d80db193a 0x1edc22580a081b7 0xf3a050c43d0852 0x1d3c63d82af0bae) (w 0x28bc63b870f0e56 0x141c413881682df 0x5bc2198a350a3a 0x59c0b980a1193a)))) (q (q (q (w 0x76c108820702da 0x18c30580b905f6 0x3e7c6ca40a180d2 0x10dc120838902db) (w 0xbec51a832f01a2 0x5be0718817002a 0x5bc63d82af18ed 0x28430580b9145e)) (q (w 0x9040b642af8e1e 0x18c157851c82db 0x1e2461e80db00d2 0xabe64e840707ea) (w 0x62e6ec80ef0315 0x2032164c66909f5 0x12340d5845b00ea 0x277c48388c916c2))) (q (q (w 0x172c3fa8a750592 0x128445688a3097e 0x30d43b68b6f16da 0x2ebc1d681050e9e) (w 0x365463b86490e86 0xef44c582b51902 0x5bc0c081970722 0x1aec6d58817032a)) (q (w 0x28403580b9145e 0x1dfc64e870f0c16 0x147407180150316 0x1e2420383f5055e) (w 0x30f406d806900c6 0x243c0fa8f5680eb 0x19a43868906820b 0x416035818b020a))))))) (q (q (q (q (q (w 0x63c51a80d102d9 0x38c40b83bf09c2 0x41428e8423002a 0x1ac034806300ea) (w 0x1e242038c3d01b6 0x1d421e850480eb 0x30f420387890142 0x141203ac0db07ea)) (q (w 0x10f43db80c302c2 0x163c64140a18b0e 0x1d42c180a1193a 0x182c61e80b90f12) (w 0x241a03ac3f5080e 0x387a050c9d50b22 0x18c256407580ea 0x346071861e8187))) (q (q (w 0x249a06dc1350d6d 0xc441c741059496 0x11c26f853e82c3 0x30f20b6c13302f6) (w 0x8b46a8816f8482 0x6061978825065e 0x90451d82fb1aa1 0x8b403a85290172)) (q (w 0x6060c0818b865e 0x16fc00287270ee5 0x35440bf843b0ade 0x604043863307e6) (w 0x62c03a8529040e 0xcca043c32f045a 0x24ba0c0c6ef0e06 0x261c70f418b8cce)))) (q (q (q (w 0x656197822d0422 0x30f40cbc2410f95 0x720d5c66913c6 0x24bc6d7899f022a) (w 0x243c27c8987040e 0x9640d589ed142a 0x3eca08ac22d00ea 0x28cc08a8a0b032e)) (q (w 0x65463e80750a52 0x1b0c197822d0eaa 0x273c21c41158512 0x1ec40b78787051e) (w 0x45451a81810622 0x45670f832f045a 0x6564f585d11251 0x1d40cbc0bb1905))) (q (q (w 0xac25641ab8d86 0x21a0facd6d02fe 0x2e461e4087822a 0x14a415ac56f055f) (w 0x321c64042c980ea 0xe3e6418c7718f6 0x35b40bc851d024e 0x45403a82c9084e)) (q (w 0x387c1168505193a 0x21e197802b010e 0x14a404382b502fd 0x34141c7408780ea) (w 0x454294816918a2 0x1bd403a8087040e 0x5ea0b4c30f0e12 0x1d42948169056a))))) (q (q (q (w 0x32740a8809a82d3 0x30f204dc07502d2 0x49c28e8145828a 0x15bc0bd838f1ab2) (w 0x26c14486c3193a 0x21c1038a350a52 0x92a04dc075022a 0x1ba0b4c5bf0172)) (q (w 0xc3c6ac8f050482 0x1be197802b146a 0x81c08a8169071d 0x1bc197802b00ea) (w 0x86404d817302ce 0x18c00b406f810e 0x32742c387b70462 0x1d404d802b00de))) (w 0x5e70f8181065e 0x321c61e80b913d5 0x1d4506892d133a 0xdf))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(5,139103321989175),(6,119860593524869),(9,119860593524871),(11,8265010643114323509300),(12,702641815212294172),(14,106115153920072),(15,16979255381),(16,46528496885785876302787246916483792901),(18,314474553079768624538963320887),(19,139103321989303),(24,66498779337639291457347636),(25,4564086919728764849666207499100212),(26,972885831676248197),(28,71939609662750368669941926),(29,17047404663),(31,39553070138615071318836463084618319788577432862759),(32,16980295766),(36,5172583969358076896419974768468118),(37,1139534415212847257),(40,9445872500154771898583),(42,1013416031312281672),(43,572010482681241625),(44,39187928892550783437865392025170413367859817422868),(46,16107405340),(54,11843381716801947181111),(55,5152286694802510260947306744119348),(56,134702926586022),(57,124826276897675129070723119),(58,106113140441140),(62,76472860080309007312625748),(66,126458199318614),(68,515044717463179285298995593348),(70,954848891298914397),(71,115457101809206639527968799),(74,67103020796430335752749201),(75,8301967165713808564359),(79,9039940546092263465166),(80,954848889419833416),(81,633901773896662832674883518516),(83,131956026753228),(85,1080987620459790493),(88,631404734627538493006247264308),(89,15385147566806989807669),(92,8265100717856723771444),(93,15100207189),(94,4989940759148084847494068526399624),(97,8855198347840048930948),(99,15503483006),(104,1098981673440272436),(105,263407354616386068016471487694240978560891386668924934),(107,93091014604860055328366597),(109,9076766458802043297844),(110,314474552821352054828417941533),(111,1139516820878950452),(113,84122639949876),(115,86321663205428),(116,9003002018649833971859),(117,117107988783156),(119,86321931657268),(121,84122639835188),(123,117108257234996),(124,86321663090740),(126,117108525670452),(127,117107988668468),(128,73752444958323253210849413),(129,106115153920101),(130,115458245516350257065689143),(131,65289927016740892275294232),(132,1148550411634614491),(133,756669616369631297),(135,421998986504385680278815897381602733481990),(137,131954348843060),(140,10469580828),(141,11437373172956122243091),(143,116558433886297),(145,4828255632155160073100154185134072239816556584),(156,69823657410009289765150852),(159,572020930189393945),(162,103364026212404),(164,42374030983495771923015084542874853460),(165,77379554359460933129224351),(168,8322211925),(169,1139528366354497600),(170,4612235504314862706717),(171,140200551833772),(172,1008927826794635420),(173,6752310062980900307046),(176,9224227824150619832372),(177,1022575349041176427739574845477),(178,105015844151461),(182,609131789255612997773428842548),(183,11611185204),(192,138001326964788),(193,131956428505161),(194,1144019871287582878),(195,1139535514053419196),(197,10604126238),(198,9224385467181551575197),(200,1148544913740849359),(201,69824693051417),(202,8265096195010676318292),(203,15101231191),(204,1139534413735321653),(205,11363757329598631878681),(206,940927521831035310835316924436),(207,77078282337941328869294242),(212,77077913344508114605678737),(213,8301904131263420375092),(214,16107864148),(220,1085491219885859022),(221,7564052382712339865754),(224,1966310),(225,12953395363),(226,9408924972110828724393),(227,968380035039117471),(228,954827997893296153),(229,1013428127953821748),(230,139103255052384),(231,8523251546600273862791),(235,77077212143019243320066193),(236,531488534214221849),(238,93998668443476482444427319),(250,72543518913499502723891346),(256,819720009273507894),(258,6235715653377287422097),(261,8302016734450324480084),(266,135800693096500),(269,69824894378009),(271,9298113876332685008950),(273,16980295780),(275,10773348923201055662084),(276,10847144907794660253702),(277,93696436889480988293734447),(283,563003283292266521),(284,14228324441),(287,72846562295392469364818062),(288,95119098552372),(290,92919806599220),(291,95118829854772),(292,1139543211641413805),(294,94569074032693),(296,93695551342177711003418671),(297,14757800630218742456338),(300,1135023664799686749),(304,855784546259615879),(305,127005875363990),(306,9445881510652964200638),(307,8892344059557907259444),(308,9408924968811890991249),(309,1035927981531652230),(310,77078097838972648086093958),(311,8782575547291691768124030245576745),(319,1806001728584532012),(321,106389641527147773028442129),(323,77380144857956366622785709),(326,1139528367697477686),(327,102266259734690),(331,7708107968794956187154791180640288),(332,12885729344),(333,1139533865390080096),(334,32945590051500394952376348),(337,1139528367697559616),(338,604168542015505107841442095156),(340,62870636653088118829883534),(341,9445877012551230136485),(343,1008923427472613428),(344,14227923028),(347,594281042514392541241344729220),(349,531480287272951833),(350,14905469169393964777511),(353,105016045478050),(354,4868293345967529398097962876371080),(355,72240992355726661814173829),(358,77380661294713593589498018),(359,11843381719552337100862),(361,131402243891334),(362,7895918115861831000198),(364,1148544910854865071),(367,9335065929974743187660),(368,2535593380602265058317868655181855),(369,6235706646177697013812),(371,8264902537481343279200),(372,9408924951217691918511),(373,1085469776657268881),(379,314473646569853337156956200991),(383,74357461270451130555687062),(385,869295344537821319),(389,94569275629705),(390,12885499968),(391,12282388532),(392,12550823988),(393,12013690932),(396,14362026009),(397,963870383600762936),(398,105565330546713),(400,11363464596172608667668),(402,93091900066591091609247764),(403,711647910324084761),(404,309512818362206001125912772628),(405,689132662241689652),(406,131954280833088),(407,103365100077108),(408,1098981675118133300),(409,1098981675118002228),(410,1098976176620339252),(411,9002857882567748780084),(412,12885745728),(414,139098824826910),(415,465521675725584822268471689356),(416,7674638256168252850309),(418,11437512780696078565398),(419,15436316700),(420,1013431426018943109),(423,1040432131183132807),(424,21103847425351937720198863931641634836),(425,104465886920854),(429,95118292983860),(430,9408852905719489896601),(432,74356059173768746019111074),(434,65289927318511755197464628),(437,2211045119104011747347490360803356),(441,7822090597270244720668),(443,572020930256576553),(445,1531277205459083284),(447,4828284219529459777915237605325971874923118614),(449,15436611648),(450,131955757334601),(451,1130507421997170850),(453,4259615217133325877717608864581077478777798686),(454,9445881518899099820187),(457,2352920464969228040671787516952596),(459,96718677547955176494858271),(460,314474552673922235021151223861),(461,14020088509750529450013),(462,9408924972108614131874),(466,93394205601230858849075253),(467,940927521757234823741596647469),(471,2393485284176420696551638926860310),(472,106115557187636),(473,37783433354930146722947097),(474,418470887030793752442518601744),(475,103916399468596),(476,139100906020916),(477,77077323008161510090875033),(478,106115557072948),(479,106115556941876),(480,9002970478055991173172),(481,702640711069343769),(482,4949479939599278535764892458827924),(483,16174817457),(484,103915459944500),(485,139100905906228),(486,139100905775156),(488,8486470664936548933766),(489,9298023808194401632309),(491,9298010295745312423989),(493,65894427121817113412665477),(500,963886880704430134),(503,12885827648),(504,314473645795067565861780054045),(505,869299742987010207),(507,9002997515050206601364),(510,7969862721992052097160),(519,314471831225602389870454767636),(520,69825498619960),(521,74357940782199408342237236),(522,1144019320927789214),(527,96718751334929271772938265),(528,314474552120375782776435376159),(529,711654512695975969),(533,11437553318590417379350),(534,7969961819875954598036),(538,14362091609),(542,139101174259764),(545,131953609744438),(546,860288146155643045),(547,1098981675117879348),(548,2352999694038547350184795199275037),(549,896305396087570564),(550,16979361879),(551,124804368744580),(554,117108927528988),(555,16108011688),(556,139102583947305),(558,631424986976000288374280937622),(559,93696104730989123407880199),(560,1040435979809529908),(562,1139534415145738326),(563,31133566511758590756855830),(564,309520675420667692544063414297),(565,9335137992517187469517),(567,11812503688),(568,9408879933364500881543),(570,126458200178887),(571,702640713217089569),(572,126457663250566),(573,16913318012),(574,77077323008161509956657305),(575,67704494910301063121977368),(577,103),(578,7708216907519667890909367100678188),(583,80273342496841),(584,1013427027301343385),(586,932334193106534532),(587,10268778631),(588,1148556459619655887),(589,77379554463065167250063519),(590,77380144799411770892738717),(591,869284898573287476),(593,562997787076599863),(594,9408663730891747278900),(598,131951194325124),(599,1148524020133584948),(601,77379554476576516424859807),(602,5192928275058326803366934371205282),(604,959367337286344756),(605,72845898136035275568423052),(606,65289262997015079949582408),(608,999917329071923353),(609,1720444885033148487),(610,7932955736241568268423),(611,7896030709700805820502),(612,9445881502405955821775),(614,14093884496544365289527),(617,972865490711134343),(618,9371914363979785339006),(619,8523395679382884892825),(620,1013427578131185728),(622,106389051190797869844267039),(625,79172421296209),(627,10603798558),(629,1107989974219931700),(634,5192928280801425463349667874341008),(638,140200686117036),(640,309512818362206003874893307924),(641,9002984002597694890116),(645,1966248),(649,9408947489558740271319),(650,309520072249205631669158510624),(651,2576175541549805776640902447751193),(652,12544222866020157857817),(654,9798992004),(655,990910679573102740),(659,107),(661,869295344537821337),(662,12617996333166656798742),(663,9076811516241478590662),(664,66497303408946816979468340),(668,792320012116377257676275900445),(672,12618009843414641926169),(675,77077913200359936684597300),(676,117654254182453),(678,9445746396066402181280),(684,314471832406347149468475039769),(698,9076770979995400216723),(699,14757823148216879308818),(700,1071983717189468310),(701,8265145769249046364316),(703,5192928282312656551855949192847506),(704,846769649215381556),(706,131952670867480),(707,16980549684),(708,56630754943029),(709,117108928356404),(713,9408807852129016660127),(718,1013428126947205273),(719,69824693075993),(724,66196547783641049131622548),(725,1139531116677685405),(735,16443416628),(738,591773725641465189799872036896),(740,106389051217824415411085329),(742,2535593373953062369972965936988182),(746,631425893670518139329705582754),(749,9445602263833949544608),(750,1139511321575981108),(752,77078245471472032650027060),(759,9408852910117939150934),(763,106390158035981836895903769),(764,9445881518898898518175),(766,1098981675453677620),(768,1139511321575858228),(769,1835104),(770,8265145769249180598430),(771,1148557009375387855),(772,851275997957562420),(775,5192928284428498146678623201370274),(776,7859002109165579575348),(778,21103462059577629325639993877820866582),(788,8301994186211859808392),(790,9445872508951267483836),(791,8302003224201131188381),(793,103363288014900),(794,7969714102104837128244),(796,216060880781411),(797,1884387),(799,5132046388157585925557391514157108),(800,1148518520964980788),(803,77078356138431724748464290),(808,118761551192116),(810,968391031027605556),(813,126454306775068),(818,1376359),(823,6752301057431852613767),(824,2576175539735826751408600114266141),(827,33854018585804027250196524),(828,1098976177224319028),(829,623995531359238160629116338228),(830,1139534415213011140),(831,69825767079992),(832,12214280217),(833,117653516066873),(835,38385793119740276307787798),(837,1144031959002316853),(841,7895895596213285339188),(842,1139514621251829812),(844,77380587593326032367927348),(845,702645111263600673),(846,285857938298936282707408083334315654616395251412582444),(848,995397782700515474),(849,9408663730892552978484),(852,77380550699843932397101228),(856,9408663729242681434164),(858,824242854582845526),(859,1107986125392363572),(860,309504657153562302308401053728),(863,124807187562548),(864,117110606028852),(866,77078356160951919358263348),(867,7969754636150750879796),(868,123709622001748),(875,11437508280944943357974),(877,1572928),(878,9408924972109620846768),(880,945896811412502722554310058062),(882,1022608294668062850242853929047),(883,74356059173766546995822742),(884,1135011021691519029),(885,7895967656007152246870),(892,1148548762098712766),(898,8301741982433502363700),(901,8523409190731657134287),(907,38388006913682203868569632),(910,314465182133594509959883964448),(912,968361341596360756),(914,9334876752947507666996),(916,77380144799408472895103136),(923,7859209280796557885492),(924,7822243731756700311687),(934,9002812841072843104308),(936,134698496589876),(937,8855405533766356074548),(946,1013428127954034847),(951,6936696433976968110220),(952,995397782834733202),(959,968380035038961716),(960,14362001481),(963,1148524020670759074),(964,1753174),(965,631419242253896213419093295156),(966,1080982120351064196),(967,1720444884026638398),(968,7859114711802325475380),(975,633902378359595186575514108066),(977,8302003220349753483417),(978,8264843959344669401113),(981,73752776990681340564414612),(990,9408924972110761820336),(993,631425591586592153365460287678),(994,959348643239198748),(995,93696436745360301518741529),(996,1769950938648330244),(998,9224371956382870790301),(999,2576175539736011340464121482543136),(1000,1823994134176776196),(1001,8377207149920770869187810119311382),(1002,15033172041),(1003,15384998937023700566036),(1005,2576175539735826751410799204630559),(1006,3547445),(1007,846766900167876660),(1008,9408852906269715611783),(1009,3547409),(1010,66497856811269028266016820),(1011,7121222419309793493125),(1012,4259907880075743530455019578709165151586279486),(1013,8523368657785120546951),(1015,3514649),(1016,3547417),(1017,77380661164105355031191705),(1020,3252517),(1021,3434472668208656014158568672651578567322386438),(1022,3186983),(1023,7748474768760792842387),(1024,252559716987521837668862312452),(1026,14352044320389790793794),(1027,1783483730447679532),(1028,8301967182756440096913),(1029,72846082639509208333557920),(1030,1842030525603495980),(1034,9371662145907978174590),(1035,968358592548855860),(1036,3383607),(1038,314473645684251975838515740710),(1039,6383334645262242160775),(1040,3547447),(1041,53332152868917),(1047,3547457),(1048,12728730841903350251586),(1049,9335065929424986906676),(1050,8191322758108935544991),(1052,689132665597231156),(1053,761199606491029556),(1054,124826276843654475745517590),(1055,14647120165776485146642),(1056,67705712652168438530211936),(1057,76775866442592142153121844),(1058,9408965510005369061569),(1061,8523368657784918974599),(1062,9445868005352512290988),(1063,118209782268051),(1064,5829873742162616893465),(1065,37783285731455555479003161),(1067,9408947493956987871391),(1068,990910129816936500),(1069,116011228913830),(1072,3285353),(1073,7969714099905276977204),(1074,130568490055422470280331314),(1076,549710667369995814319500083332),(1077,7969961801733610037300),(1078,135802303840308),(1083,954843394345042004),(1085,62870046294216368882516103),(1086,1143994578694602878),(1087,1040455773166428295),(1090,963850593599782998),(1094,7121204408210355814535),(1095,1013431426489106504),(1097,1139511321576022068),(1098,684627416702812184),(1099,1008886589873487968),(1100,1148518521434718260),(1101,657604719426961424),(1102,1040435979809374260),(1103,5608481308422950846488),(1104,8523395679932775022742),(1106,1040432130579152948),(1107,9335137992516717682876),(1108,1040432130981806132),(1109,139103657705574),(1111,2576168112700127735912759235444767),(1112,66196547657539709675143308),(1115,8301994206003069091976),(1120,1148557009375371469),(1121,1148550411231813822),(1122,554661822953488515218030117012),(1123,589865),(1132,671075930386694168),(1133,11275534360),(1134,1112515566226948150),(1137,41),(1144,8523220018653901873302),(1145,7822243730107432730708),(1150,131952670900252),(1151,1013430326977044532),(1154,7268841412844082880644),(1161,1108012517093875847),(1166,11275583518),(1170,711649014467035166),(1177,1139534415213011077),(1178,77380661366797577248817318),(1182,1376369),(1184,309521886338924840862033125405),(1185,7969952790684990742580),(1186,1139543211977056432),(1187,93694961046367352297766943),(1188,14647012062339038109700),(1189,77075441242078467832651828),(1191,1966243),(1193,10201079865),(1194,5829873724570430832665),(1195,15436333086),(1196,968391028141875336),(1197,1040432131183157383),(1198,74356280534688833165500468),(1199,1040449723704950919),(1200,1080950232232017972),(1201,8264852992934283845665),(1202,604172774658065048909860995124),(1203,8523260544995784310824),(1204,531473140246126647),(1205,6936691930377273630772),(1206,968374536339898420),(1207,1040437629076971572),(1208,126458870956128),(1209,9335020892328060756020),(1210,1071983720075411639),(1211,1135030266232471759),(1212,572025877991718937),(1213,8302003220901925413017),(1214,5172618633494152180603390147264674),(1217,77380661164101506740518964),(1218,77380661380305078804144288),(1219,9408924951215812640820),(1220,77077323026178108227592345),(1221,869298643609600052),(1222,139101174472756),(1223,14295203927),(1224,77077913371531361771774111),(1226,4686035992508094652447),(1237,1148541615004549255),(1248,77077876126700309735440414),(1250,7785390790849267400756),(1251,9408969986661927780404),(1253,1134976930991759385),(1254,631407152995700067127346233396),(1256,14363033689),(1257,1736821),(1264,8302007727800557142149),(1272,47153752236140336288874524),(1278,1035951623716372582),(1279,959367336950964276),(1280,8855153311844110745732),(1296,869296994543542434),(1297,314474553264303625318252920892),(1299,96718751334932021088870425),(1300,572025878058819609),(1302,2393485283571957786742675004956694),(1303,14227873881),(1304,64877092315192),(1305,123159665344601),(1306,135802303709236),(1307,134151358545972),(1308,14093884498194169839678),(1310,6420205617060791918644),(1311,6383316631413488566420),(1312,563003285574180889),(1313,139102516387892),(1314,117661971980313),(1315,3383639),(1318,3416445),(1319,2535588435190149223542019976560672),(1320,2535603292888878138225496202870816),(1321,1144038014773264510),(1322,1108016365720461478),(1323,130857387319462),(1324,7896161296496068067353),(1325,1013427578130890780),(1326,104465886683271),(1327,1144014365272825887),(1328,544759509646406076895413289100),(1329,77077913330981370321977396),(1330,139098758209588),(1332,9002835359620735737908),(1333,100062269480985),(1334,7896161296496068059161),(1335,1153061708313092311),(1336,1148536116774953113),(1337,954831846116876313),(1338,3383679),(1339,66497856775238581174181940),(1341,68727396302904),(1344,869283245211238428),(1345,2535603292888877994092713793224736),(1346,9002984003701568995476),(1351,2576168112700718175857000131002400),(1353,633902378027486230457500319903),(1356,977365238222078024),(1359,1148518522240098454),(1360,3416405),(1362,68725987008568),(1364,633883637647874614081497596063),(1365,2352920464969264934159934936088608),(1367,77078245444448234050519202),(1369,9076811512392851906713),(1371,14093884498194169970750),(1372,9445881522748867313852),(1374,102763306749625409193877524),(1376,11437377678205419708454),(1379,15436873824),(1381,689132662241525788),(1386,14631420108),(1387,1153060608666992819),(1396,64877964755000),(1399,9445881489758954447001),(1402,1148524020133937302),(1403,17047535742),(1404,5906030645),(1406,59848580340445931772117127),(1407,1884328),(1409,126455112728600),(1411,3416373),(1417,64877092151349),(1419,855784546259771542),(1420,1148522920622260386),(1425,5839167544),(1434,9371806280889343991966),(1443,572004985794191385),(1444,1085473624411127944),(1445,9445872482559699689625),(1446,1040445326731427912),(1449,11400650854583918886972),(1450,14020097521897922011165),(1451,14093884498192089227295),(1454,7969714102104837128325),(1455,711652310518341665),(1457,14020088513050138124341),(1464,93091568025198314727579684),(1466,4503148070659668846165739286274198),(1469,93696104744503220824875046),(1472,15436283928),(1477,14020097521899197399100),(1480,2352920464969264934159934936055828),(1482,1153054011731607725),(1484,824242854582845512),(1487,5903665252851260727429),(1489,999917878961954963),(1490,5192923329947888899567644306800796),(1491,4612122914324849532953),(1499,8523409190178344132761),(1502,869298643609600157),(1506,96718677692073663508422681),(1507,106390084249006641569308697),(1508,5903665252851260653701),(1514,62870636653085369849487502),(1515,75566940623001156706558099),(1516,63475357754257671850197139),(1517,959367336615452819),(1518,1153054011731583152),(1519,9335025395928627650713),(1521,972861642084778017),(1522,38388006895680449608409117),(1524,113260906135695),(1525,963859941059395735),(1526,6715317487940734992405),(1527,7822122132367738052740),(1529,69826773712952),(1531,972895730301067411),(1532,77378373722804218773110941),(1533,9408965501208202059959),(1536,633902378211913112409670434975),(1538,77380661420849020926410911),(1539,314474552157359355011298205716),(1542,74356280534697629862477956),(1543,972869339471618183),(1547,1139516821281816738),(1550,77380144799408473029337248),(1552,77379554476576516559077533),(1553,314474553190408551085539557407),(1556,972865490711134341),(1559,17047617662),(1561,1040432131183337631),(1566,168),(1567,1148524020133937318),(1573,12885426217),(1574,77380587633871624093409445),(1582,1139534415213011092),(1587,16107618358),(1588,9445881518900173586611),(1591,9297978754048064987190),(1593,1134992872836702269),(1595,2080894),(1596,11275640973),(1597,1294366),(1598,113),(1599,12214640694),(1600,1490998),(1601,1736788),(1602,1540282755446382614),(1605,63777589254200074196631684),(1606,2064501),(1607,77380144799411771899838671),(1609,819741998432395327),(1611,42540427933790804778730343865813475538),(1614,2064508),(1622,77379554481079565961142425),(1625,116556152111160),(1627,2576175540340474259280834415018016),(1628,93696104730989123407650835),(1642,855784545857036423),(1645,108312969494662),(1647,1144031963700273247),(1651,115457101795695840645996606),(1652,11806208971939372064785),(1654,8781690619463803961513),(1666,9002984002601855647876),(1668,106692315721923597861298232),(1672,2576175539736011340464119670374431),(1673,1085473625552068770),(1674,9335137974922383736992),(1676,77380661402830224773333190),(1679,1004420922859913246),(1693,15906414724),(1695,9445602256685983105184),(1697,981886983952621719),(1700,76473782561672966145056988),(1701,274853518764904977228000968708),(1710,531480287273033753),(1711,12214345785),(1714,609136020532996765652402487430),(1716,972864940955279495),(1717,1245208),(1718,972865490711117959),(1719,170160791926406762045179126039182974386198),(1720,14362787959),(1724,9445881518349948297423),(1725,824242854582960260),(1726,14093884498192559169598),(1727,9076770979996407218326),(1729,2576168112700238546999185020272672),(1733,69827377692728),(1735,531488533610160153),(1736,100615582834820),(1737,46733002727449),(1738,230),(1741,48382874148917),(1747,522470888927928375),(1749,67),(1751,240188176162233725025578639389),(1754,68725315657753),(1755,68725382774839),(1756,68725382766617),(1757,531478088048451637),(1762,68725382848567),(1763,436889300391878709),(1764,563003285574262839),(1765,9445881521099398504670),(1767,531488533543198776),(1769,15435857993),(1772,163),(1773,7969862721992052097172),(1779,9076770979996205965462),(1782,9002984002601856114836),(1783,9408879927867479834831),(1786,9076798002144061571207),(1787,8191327264457945718919),(1788,74357461301979076927676551),(1790,93091900089111838659616788),(1791,792726454291079303),(1793,1139528917520195737),(1796,47834460512281),(1801,135252212474006),(1804,1966192),(1805,2576175539735826751410799204818976),(1806,8302007728900203028615),(1807,240),(1812,77379554490087314971697305),(1818,1277980),(1819,609136020754362200886062203014),(1824,63778184683576),(1825,53332152877109),(1826,1148524020133838998),(1827,9076766458802244731033),(1830,9408663734191356371094),(1833,972865490711109768),(1836,1040435979809603750),(1837,1148548762367180998),(1838,8781690634858308878470),(1839,1148550411634393254),(1840,314474552895283167754157989920),(1841,2576175540340953888138649257287712),(1842,711647912471830561),(1844,981889732597473426),(1846,9076901588234025877654),(1853,67707742059733873673289876),(1855,131957436235919),(1856,14027366532),(1860,131951596478488),(1863,239480563460393099428661136892216743034526909128130566),(1864,72846082459332233862955144),(1867,648557933122297881),(1871,9445746381771072995481),(1872,8301994206003068993669),(1873,531488533543059481),(1876,6752269527285920596103),(1877,7969952794534355206277),(1879,63475505413779753958277267),(1886,77380144799411771630887057),(1887,69824894476341),(1890,15100870713),(1893,531480287273033783),(1896,106390084249006641502658592),(1900,968378385771577497),(1902,126457663250599),(1905,106390158035981836896362576),(1906,7969952812676565639318),(1907,48384350527513),(1909,277331515939669825596911108140),(1911,262474118076930293647676858374),(1913,6235720159176139391109),(1920,5838905369),(1922,9076667379610442629270),(1927,1148522920622260288),(1929,135252682399907),(1930,9445881521099398504638),(1938,1157565304919687264),(1943,981897982155915292),(1951,684602124646391829),(1953,554661822953380429376729022609),(1954,100065759207481),(1959,860288145685758111),(1966,869299743725289634),(1967,62870599701049876713406600),(1975,8264965591174996852832),(1987,8302007711304795758740),(1988,5172482445580949881309593787973768),(1992,2393564521407059343750801901477910),(1996,1013431426018943123),(1998,77380661429853468113625260),(2002,39553181639612989217880187736529055189983259934726),(2006,63777580703800),(2009,15033761888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec2ed83110355 0xcbc70f8017043a 0x21e05d8074802f 0x15b432889430185) (w 0x2ec0d6409b916e 0x30f403a87bb0136 0x213432881ac8137 0x10fc0a582d1029a)) (q (w 0x14a411682731316 0x262a061c3bd131a 0x5e406181c31a7e 0x87403a8d6d02fe) (w 0x5c61e809b010e 0x1472043c0870d92 0x260c6b686c7002a 0x26347ce8e1e8137))) (q (q (w 0x37644c58017077a 0x15bc00b809b085e 0x143403a8529010e 0x1ab45ee84f48137) (w 0x262c28585471a26 0xef404d84fd1bb2 0x26e04380170762 0x35ba061c58b1299)) (q (w 0x1cec090870f1466 0x26640ca8929011a 0xe4403a852913d6 0xabc4c68c9d077e) (w 0x30c3c3843f03b6 0x5c04d8aef077a 0x77c4674115810e 0x52e211892d121a)))) (q (q (q (w 0x4541d88a211879 0x26e00b809b0186 0x1d429480b91e85 0x21c61e80c38432) (w 0x30f40e18aa8822b 0x81c00b83b1077a 0x1f3c157808c829b 0x327438783bf0722)) (q (w 0x59e03a854f131a 0x24ec2ca81211add 0x153c0b389a91232 0xe4403a852919be) (w 0x263464e870f077e 0x26c4c68c9d00de 0x21c08a814d0296 0x14a46b88017077e))) (q (q (w 0x1e14037409b80ea 0x21c00b898d193a 0x4563d88e1e80df 0x26c043806f141a) (w 0x45608a809a80df 0x4346b780c30845 0x30f405c8e7b011a 0x337c397870f0a9e)) (q (w 0x1d4294806f022a 0x263464e83bf0722 0x5c04d8433010e 0x192c67689ee80df) (w 0x3214296869708c6 0x1db44518a47107a 0x2e4462808d021a 0xef41df83910a52))))) (q (q (q (q (w 0x1d3c03780870762 0x263464e870f0b9e 0x30f403a854f002e 0x376c3638a00811b) (w 0x223400b809b0866 0x91413e40c380de 0x4940b584ad022b 0x5c04d84310186)) (q (w 0x2e403788c5111a 0x30e04380750a52 0x1ec440a80690229 0x14a405c88c50186) (w 0x26c218808700ea 0x23461e806f002e 0x23405c8fb2811b 0xb9c08a40b9810e))) (q (q (w 0x262188009187a 0x30f444688411189 0x1bc04680b90012 0x1d429480870136) (w 0x25bc6ca4009802e 0xa0a004cc3d0012 0x97c507401790e6 0x18c24182fb04f6)) (q (w 0x19a42478c3d1c3e 0x18e00480e301e6 0xbe4550801711a1 0x281c6ff8591157a) (w 0x3bc060825f121e 0x152c05d84f90012 0x70403a8c3d02a2 0x3cc25689e30cce)))) (q (q (q (w 0x5e031800901c6 0x249c103812b09a5 0x276405089971b5e 0x14a40a7856f11b2) (w 0x13e400480f701de 0x5c35d801d0a96 0x147403a80bb00c6 0x5e00480e301e6)) (q (w 0xcaa037c30f12b5 0x2600b800900c6 0x1f9c05684cf0139 0x19410c828105e6) (w 0x16d42778cac802f 0x1d664b877880c7 0x30f2043c0f10f55 0x212c6ca408d84f2))) (q (q (w 0x2765a48c3c8137 0x17ec0c886ff1089 0x208401f8b7a8143 0x2b62b189d8807f) (w 0x107205cc1350d45 0xaca061c3a106be 0x15ac1dd411585ea 0x1a5412a80bc829b)) (q (w 0x161c39284470052 0x1822014c245061e 0xc3c789835504aa 0x23bc3208930817b) (w 0x2e04320895682cf 0x12e457f416983da 0x23a444a80bb11ce 0x23ac0a0813d026e)))))) (q (q (q (q (q (w 0x1d0420684eb02d2 0x1ec3b7833e832b 0x58203dc2850792 0x6041478895016e) (w 0x2f412a807b0b02 0x227c4e680b109d6 0x19ba05bc8d50e82 0xd5458c82ef0482)) (q (w 0x2c0c05b825b00c2 0x235c0f081e91176 0x1d040ed830f032a 0x90413e40619bb2) (w 0x119a05bc06b05de 0x24bc49389290b32 0x249401484b9193a 0x1d040f081671256))) (q (q (w 0x49c08680b90d62 0x376432080b70d46 0xb8c492402980c2 0x296c486416191f2) (w 0x2fa4748416785c6 0x12b444b849505fa 0x12e40b3419580d6 0x49c014819502cf)) (q (w 0x2c6405c86a306aa 0x37643a0830f016e 0x184358864102d2 0x2f452d814a8053) (w 0x5d47c481350696 0x91425c80690fbe 0x1d040ed830f01e6 0x7a449240b78c82)))) (q (q (q (w 0x296c2b740b99136 0x104c0bc89cd0b7e 0x52a0b4c74109d6 0x5e44e681690ad6) (w 0x2e409384eb01c6 0x1d040ed8417016e 0x22fa05bc6b10c82 0x2dc05cc1f303c2)) (q (w 0x1843208dd90052 0x24ac05d89288053 0xa60148c3c80c3 0x64482849111e5) (w 0x232a05bc1270262 0x5fc05b88630c22 0x218c442414b9596 0x4d40a580bb119a))) (q (q (w 0x13aa0a5c1270262 0x1d0447c8169881a 0x65601481ef03ca 0x1240d5c6651261) (w 0xa40f28195061e 0xd6c07389248093 0xd6435189cd04b6 0x1242758a9f1c26)) (q (w 0x7943a0830f032a 0x5a449640498052 0x7940fd87410092 0x2f42c040498052) (w 0x24b47b7840d12e2 0x17f20b4c741121a 0x1ebc1208c050dde 0x160412a84ad1296))))) (q (q (q (q (w 0xc3c05e8f1306aa 0x5220cac40d0e82 0x9a427985b10176 0x226c25688851186) (w 0x17e40064149881a 0x17cc3d788c3093a 0x4dc0a4819508ae 0x5a43a08141027a)) (q (w 0x7ec0f281ef0092 0x10340ed802903f2 0x1e4412a80b0801b 0x6ac05d892901fa) (w 0x2c648d830f1256 0x1e9c31582d3058d 0xedc2bf875f0a26 0x6a40db8a610c12))) (q (q (w 0x1dc07c85eb14ee 0x24dc32f89268293 0xd2448d8b191186 0x3e403d8b190292) (w 0x2c409d8143124a 0x34193891b1262 0x7bc02481690e82 0x76c01481fb03ca)) (q (w 0xd0425c8300801b 0x1ebc3138e7f14b6 0x1d041478c0110ae 0x252058c5f311f6) (w 0x16b42d08f2f0346 0x75a04ac28514b6 0x2c20a4c28b0d42 0x10342f98149012a)))) (q (q (q (w 0x12e449e40958032 0x254134891514b6 0x50409e81370032 0x5a400683c311f2) (w 0x7ec0f281ef0092 0x360ed84170052 0x17cc4c881ef11f9 0x1614006840d08c2)) (q (w 0x103423085f31322 0x118461e4029801a 0x3eb2024c00d081a 0x24ac2aa833d191a) (w 0x1614762804903ca 0x186c311838c812b 0xbc3f281b5051e 0x28f4304835b03ea))) (q (q (w 0x256c07782d9095a 0x76c187894f012a 0x1e7a017c00d0e82 0x6d40c08d43050a) (w 0xb6451e860918f2 0x1d041878dd901de 0x20c27784ba812b 0x350c4d581bb0b6a)) (q (w 0x2c64202879d0792 0x13c32b89350dfe 0x2545f58147009a 0xbc35281090f5e) (w 0x124006874103b6 0x303441d8a68805f 0x71472f86f10466 0x13612e8741061e))))))) (q (q (q (q (q (q (w 0x1e6c3ca80ab0c61 0x1afc4ba857108e2 0x25840778241181a 0x2c64304879101f2) (w 0xb64026894f139a 0x76c187802f08c2 0xcba017c00d0e82 0xb64304876f18f2)) (q (w 0x5405a878b061e 0x5600681db005e 0xbe0f781e111ad 0x136017895511a9) (w 0x7a452d856d0295 0x5402681db03c2 0x15b443140838092 0x7cc05d88bf1252))) (q (q (w 0x76c4f8892b124a 0x37640414095809a 0x1344ad8127012a 0x1e14187833b002a) (w 0xb1200ac049001a 0x1ebc3f286330c4e 0xc3c16c82cd0c12 0x1ee03d80770f16)) (q (w 0x376444a889f1176 0x76c20b81e503d2 0x50c09d85eb001a 0x5409a804d005e) (w 0x3e403d402f8092 0x235c48d8925064e 0x4ec0a1804d005e 0x12400a81350bd6)))) (q (q (q (w 0x5600681db082e 0x2d7c49681e511d5 0x12609a8141005f 0x118403dc1fb1f65) (w 0x3400a802f081a 0xbc206846111b6 0x1dc2041c015001a 0x18140da87c3080a)) (q (w 0x6043f2897718f2 0x1e2c3048791147a 0x49c44980ef05b2 0xc3c04186411bb2) (w 0x12400681db082e 0x7dc00c4049802a 0x7b447c4083912e 0x78448640ab83ee))) (q (q (w 0x1904058c0ab08fe 0x543c2833b029e 0x1e9447540b58092 0x12405a81478d36) (w 0xa40a34015802a 0x1bbc22e4029809a 0x91c0de83370692 0x25840c484ad0102)) (q (w 0x26440ea8b750c12 0x23c472685f3045e 0x1d04187840d039e 0x124452891c8093) (w 0x340f281db002a 0x12445288da8093 0xa6014800d002a 0x2294014807b11b5))))) (q (q (q (q (w 0x11fa014c00d002a 0x2f5473288cf03d2 0x15f45f485c10956 0x14c40b28a3f12ee) (w 0x224c0778791147a 0x76c187833b0162 0x19040a788a50f0a 0x227444c8dd91152)) (q (w 0x5401484a5050a 0x3e62024c00d0c92 0x169431181a51af2 0x14c42098179147e) (w 0x22943a080ef147a 0xa146ec88a90c82 0x25203dc649094a 0x16fc2b58a5b03c2))) (q (q (w 0x27142098179017e 0x19043a087850676 0x12403d830f12b6 0x76c00680150052) (w 0x7844924081882e 0x25607980e30032 0x4240f0818b1381 0x16fc2b581a114b6)) (q (w 0x25420981790102 0x1294142804900f6 0x54014864112b6 0xcec3a0800d0c92) (w 0x360ed8417061e 0x15ac52d81e100c1 0x19445f40158ada 0xa647c892503e6)))) (q (q (q (w 0x7a400c80651179 0x5fc093802903c2 0xa60ed81791ada 0x25b402f80b914b5) (w 0x25439c8c0f02fa 0x76c00a802901ee 0x233405d88ca802b 0x3dc52d81f30053)) (q (w 0x10241ac86ed12ca 0xc3c02f8a5d008a 0x105c6ec87a3025a 0x301a024c015012e) (w 0x2bfa02fc4f90746 0x7cc014809115fa 0x1240ba80f714b6 0x25c1a787a308ea))) (q (q (w 0x4b46ec81db061e 0x2ec3494049802a 0x5f441c856b00c3 0x18203dc12d02ea) (w 0x38c0b88839020e 0x1860a7833b01e6 0x7cc01482051879 0x3e1c2b6856b14b6)) (q (w 0x4b4024807b00c2 0x42a00ac1db002a 0x1c3c0778f870a8a 0x21da024c893193a) (w 0x1bac77980bb1d52 0x340ed803b0092 0x3e1c2b5856d0e0a 0x3bc20b89c517b2)))))) (q (q (q (q (q (w 0x19e2024c015025a 0x1147a783590dda 0xc2a030c30f14ba 0xd6451e818504e2) (w 0x376418786b709d6 0xa40f48c7a80f7 0x15b4024806b0103 0x5407781790ad6)) (q (w 0x1ec3a28aff03b6 0x12400a800d082e 0x1ad405d80b680f7 0x1943088080812b) (w 0x376403d8135012a 0x1260248015034e 0x5d409a81970f11 0x76c024817f0ada))) (q (q (w 0x249200ac01501de 0x258a024c89703da 0x59c7d9407b9cca 0x1ec09a81e103da) (w 0x4b409881270092 0x58448e4049802a 0x1ec024892d03ee 0x540968131024e)) (q (w 0x233c0f9890c8093 0x85435b8a3d08ee 0x3cc0ba80650056 0x12400a8dd903b6) (w 0x1845ec889680cb 0x37640778175138a 0x233c1028fb28103 0x194040890d03e6)))) (q (q (q (w 0x5420b81db0092 0x27e402f8c9c812b 0x2a6202fc9eb0536 0x151402f85290cc2) (w 0x20c1a78d691412 0x25406080f701c6 0x20448681f3119e 0x76c187892d141a)) (q (w 0x12400a8417001a 0x198446c405f80ca 0xc3c1a78911029e 0x3bc071808301de) (w 0x7dc0328049002a 0xcec1da8c3c8103 0x17c04081fd03ee 0x25633088c88107))) (q (q (w 0x5d4035c06b1879 0x1845ec889a812f 0x2714041809700f6 0x17c0fe808102ea) (w 0x5420b8dd903b6 0x25a02fc0650092 0x7b403d890d01de 0x12402f81bf03c2)) (q (w 0x35ac00ac1db002a 0x167c494404983ca 0x17e1bc89391486 0x5446b83790b3d) (w 0x186024800d1276 0x24a40e589791255 0x235c02f837900c2 0x124006893b002a))))) (q (q (q (q (w 0x336c09e82608093 0x2f6c29282150812 0x16c407e84550f22 0x1bec37681a7061e) (w 0x1dc0158f5e80bf 0x7e443b88cb0416 0x540ed8d6b0176 0x1992030c137027a)) (q (w 0x1a0c52c4065962e 0x3d3c032806111d2 0x19e451b8c9d0c12 0xc3c2ee8a35042a) (w 0x1bdc0c686ed002a 0x294c3a289fd0df6 0x1d1c006804900be 0x131c05d837280c3))) (q (q (w 0x2ec4424065827a 0x13c443d407b86e6 0x20240e88013035e 0x1bdc0c6834d008a) (w 0x30f2009c0910df6 0x4c1a98f4f103e 0x35ac00881f90052 0x3e4073806500f6)) (q (w 0x76c3a3805f00c2 0x4e02481a7002a 0x167c03e8d8b1939 0x1245298029148a) (w 0x546b5837903f2 0x2f457f4029801a 0x1e441998c330812 0xa42df80fd08aa)))) (q (q (q (w 0x4c02481a7061e 0x20d46458c3c8053 0x13ac7a7835b181a 0x5042f687211c26) (w 0xc3c02480130052 0x22ec0fd88ce8027 0x7e40fe88ea8053 0x28342cf89ea8093)) (q (w 0x1e446b581fb06f2 0x1d1c0a08e130d6e 0x4c017800d061e 0xd3c4b8405f802a) (w 0xd6c4b58897103e 0x13ac35b8f4f0c12 0x292030c951061e 0x12e404982c10e9a))) (q (q (w 0x2c8c4f585bf0f22 0xd6c03b8f4f06aa 0xc3c0308f6f01f2 0x1d14563406192a2) (w 0x7ec1bc89f900c2 0x124014805f1ad6 0x540ed8013005e 0x2a40b285fc8027)) (q (w 0x3cbc52d807f0b7e 0x39a40e985f10bda 0x447a7813d001e 0xaa2007c0910806) (w 0x1141ac886d053e 0xc3c00784930112 0x447a7813d000e 0x13cc02e400f8122)))))))) (q (q (q (q (q (q (q (w 0xa8415680a88053 0xf0c0488029001e 0x3d3c0a381db03de 0x54009804d0022) (w 0x30f2007c0151ad6 0x4c026800f19aa 0x12e400c400f802a 0x460a0813714b6)) (q (w 0x28d400c8eaf07a9 0x296c3e284b90cf2 0x13ac37686fb0e8e 0x1d9c61e830f0022) (w 0x540a3804d082e 0x4600981ef001e 0x66485800514b5 0x643a3814109d5))) (q (q (w 0x51c0268011122e 0x460f780150026 0xde43b2859f1211 0x16fc3e2867a8053) (w 0x440148a5b0032 0x105c18781ef1232 0x4c0a3804d001a 0x546b5800f002a)) (q (w 0x3e3da862c801b 0x464cd80050519 0x8744c484b30829 0x2e7a009c5a10ada) (w 0x16fc1e04015841e 0xa62f585ee8033 0xf6a022c0091389 0x15ac23e404981f6)))) (q (q (q (w 0x1763988344809b 0x54202fc3ff05d1 0x10f436240618732 0x1de768815080cb) (w 0xd8203dc85302a1 0x384c373407d861e 0x96012815080ff 0x117a040c94f056d)) (q (w 0x1d043cf40838e62 0x24633a8eea8113 0xa9200bc007002d 0x1cc423440938742) (w 0xce0048032812f 0x12d2052c73d04d9 0x1d3c28b40a98f0e 0x2d639d82e08163))) (q (q (w 0xeba05bc35f0b99 0x1ea430740b986be 0x2fe3bb863e817b 0xd4203ac72300e9) (w 0xe1c0c040fb86de 0x41e38186ef0cf2 0x30f2085c2ed1879 0x90c61e412d85e2)) (q (w 0x4f617e8c3c826f 0x30f20a3c2e51879 0x19c61e406980d2 0x5261228c3c80cf) (w 0x30f20a5c2551879 0x97461e416184ae 0x59e12d8c3c82cb 0x30f20b4c2771879))))) (q (q (q (q (w 0x9ec61e417184ea 0x62633a869c8303 0x31da0c5c1650ca5 0x31a41aa418d8e82) (w 0x1d140c541958e82 0x31c225864c8317 0x21f422784ad0d4a 0x6860b28352818f)) (q (w 0x68e1ba871b17e5 0x69643e873d018d 0x14720d4ca6d13e9 0xae01581ab909e) (w 0x391a0d5c0690355 0x51c14741ad8e8e 0xe846fe41af825a 0x6de0b28c3e836b))) (q (q (w 0x5e20ddc0fd093d 0x1a475041bd81ca 0x394c6bd817c837f 0x6f609381bc8387) (w 0x7160e18a5d0a39 0x73e47a800511cd 0xd641ec87070fd1 0x5943e9810d06a6)) (q (w 0x74653a8a470e8a 0x70c0e9c4970a39 0x75e09b817083ab 0x77e0b3814306a5) (w 0x1472056c5610159 0x1ffa092c12b024a 0x5940d6412b831e 0x4ac0d786ce831f)))) (q (q (q (w 0x1e14352884b018e 0x5244ff40c78e7e 0x7ce09e846e8257 0x7d609881671c89) (w 0x1d4a0fccd651afd 0x13fc04d41fd87f6 0x60418a81ae8137 0x3aac0e14205835a)) (q (w 0x81e2688edc8387 0x7e2079c0f30289 0x11c6bf414589fe 0x4060168100808f) (w 0x6aa023c043008d 0x16fc42141f982ca 0xd6422281808417 0x4b40b4420f86a6))) (q (q (w 0x94401f8e8e842b 0x9bc041841b0236 0xdc439783dd060e 0xfe3ee8821105e) (w 0x5a08dc1650301 0xc5c57a401780f2 0x42c03481d680f3 0x1c2418b897d0a3a)) (q (w 0x7d40b286f50e0e 0x1acc52a41d7836e 0x1cf40eb81b702ca 0x1e6093807883af) (w 0x7d635281650af1 0x5a2107c20f0119 0x7ca116c3550586 0x11e4736406780ce)))))) (q (q (q (q (q (w 0xf440ac8ba50af6 0x12dc1ac816702ca 0x924347811515ae 0x1d1c1e384391eba) (w 0xf1c5a54115826a 0x262c0a5807c82b3 0x5bc27e407d877a 0x8be1fd81de83e7)) (q (w 0x1b4a118c2a70499 0x5a2119c6ab0992 0x52c0ca424182de 0x7cc19741958d5a) (w 0x1ba402f41f38872 0x2fdc1038ba280bf 0x1a40b981ab0a3a 0xaac08a4173892e))) (q (q (w 0x5640a58c1700fe 0x313203fc747026a 0x1c0c37a8f5d084a 0x1fc1ac8ed902e2) (w 0x345409a874702e6 0x11c0b8407f878e 0x1df405181610a36 0x3fc38183110a3a)) (q (w 0x64436832f0662 0x661e38723131a 0x28e2d985a315a9 0x26208ac5e9191d) (w 0x37dc2ce80390596 0x11b411f856b1d7a 0x9c4cb40398bd2 0x26620b0c00b0133)))) (q (q (q (w 0x5ce4d7800b004e 0x1cfc2f587e11c6d 0x1ef45ca819e840f 0x100400b419f8d4a) (w 0x29c27b82650152 0x15ac1ae804d0102 0x5e2f5894f029a 0x8740df80790389)) (q (w 0x1102026c3fb0ada 0x261456a4079843a 0x1ca41c083d70026 0x37643f980791d3e) (w 0xf1c2b68009043a 0x2f742748ad48027 0x1a9408483c70dba 0x13bc34886d08103))) (q (q (w 0x2a62b68e28814f 0x2b520a6c72915a9 0x1ca431884e90b42 0x2a62b6821d0152) (w 0x126c2598c1d15a9 0x7520e2c567041a 0x15b410e81bd037e 0x30742a6814c837b)) (q (w 0x5bc7ae41d58ace 0xf1c03e84390bfa 0x12cc2f88ad4841b 0x30840318ad4847f) (w 0x3a7a031c21d183a 0x1e40de8169166a 0x2a4394823f078e 0x1472121c21d0ada))))) (q (q (q (q (w 0x91e24b824580d2 0x5bc2fe4249862e 0x49c07184128497 0x9360a4833481c7) (w 0x25b2128c3751ad5 0x92a0a1c1670286 0x2222125c5870796 0x89e24282270ff2)) (q (w 0x4d428e82471791 0x95e1088b5c84ab 0xdea12dc5570c05 0x84c31a425d863e) (w 0x986094851c84bf 0x5c61a582c302e1 0xb4a132c0bb0f11 0x2fa4327865308e6))) (q (q (w 0x59452b81ac84d3 0x9b657c8c80835b 0x96c6ca86a5035a 0x2ae20d6ce1f1ad6) (w 0x1cf43d48647017a 0x193c3788c9d0d4a 0x1a9439e8c8102ca 0x180a05ec3711b26)) (q (w 0x37640d680bd174e 0x2f636d8d951c3e 0x46a0d6c1510f11 0x49c2028247035e) (w 0x59452b85791cb2 0x19a479f426f8d4a 0x1404640826f11ca 0x36546ec8ba70b1e)))) (q (q (q (w 0x2be41b881ad04b6 0x2f412d8e1f0c06 0x6440dc40bd8db6 0x17ac6e586ff033e) (w 0x29a0c8c1090f5e 0x1e740448029025a 0x1cf40b2864f0dfe 0x2c4a014c7af0d4a)) (q (w 0x35c46ec819113a2 0x2f40c880bb0052 0x13646ec8d951c3e 0x376470f80bd0322) (w 0x4dc0b440299b2a 0x295c359897d0216 0x1c442d8707034a 0x5940db822f109e))) (q (q (w 0x37643c28c6707f6 0x96c57c80291b2a 0x6dc383818a80e3 0x22402780a48113) (w 0x1c1c0b283fb06a6 0xa46ca8c67036e 0x1c612d8af900e2 0x1ec453780a115a9)) (q (w 0xe7464040898d4a 0xa46ca80711bb2 0x5a038c25b15f2 0x2fea00bc7b30102) (w 0x319a050c1b70e06 0x99405087b30102 0x2866ca802900e2 0x5c050823915f1))))))) (q (q (q (q (q (q (w 0x3654014807104ca 0xa6187818e802f 0x1bc40a4822d0bf9 0x213c0a1864f034a) (w 0x1a94640830f02ca 0x1cf46ec87851c3e 0x25a2038c0171b2a 0x3462050c73104b6)) (q (w 0x28436d40a58e7a 0x55c72c407180e2 0xc6c18781650496 0x54464e89b10d06) (w 0x96c00b87131b2a 0x3e4463d40a180e2 0x32040fa8641021a 0x163c3c4872f09f2))) (q (q (w 0x19e2053cd95002e 0x103402786f105aa 0x396472f864f1632 0x3204187816503ea) (w 0x5c39e8dd9014e 0x1c412d8d950d4a 0x3712027c0a11c3e 0x1b6c050804f04b6)) (q (w 0x2f74044404f8c06 0x1c61e387b10d4a 0x2266ca804f1c3e 0x2a840f980c106f5) (w 0x186452788730722 0x327426d86850b1e 0x1e2436e86cd03b6 0x1a94301898700ca)))) (q (q (q (w 0x22470f83c70f62 0x1cf46ec825b009e 0x5e00b87131b2a 0x376470f81910f11) (w 0x320c00b80bb1b2a 0x2940d78286802f 0x1cf42f988571526 0x13e3d781090d4a)) (q (w 0x101458c81af0481 0x19618781651cb2 0x2264c9800911bd 0x23b2050c13509d5) (w 0xd92052c9b50012 0x216407b877502da 0xd8c4c940a78ad2 0x169c56a40bd86e2))) (q (q (w 0x230430385d5025b 0xc3c12641378e7e 0x111c0fe416d8f1a 0x376439f830f00fa) (w 0x157c2b088e48317 0x265c6dc89e4831f 0x147407f816c833f 0x5940a1884f12da)) (q (w 0x7b405b416d8b7e 0x157c57c40b7821a 0x1764a4805c834b 0x1a4033822502fd) (w 0x2b5428e8cdb07ee 0x3dc6f78ded0ca2 0x13fc2b4884b0caa 0x2da033c0710b7e))))) (q (q (q (q (w 0x279205bc9271926 0x4dc4d389bb1b8e 0x376400b8e1f00e2 0x14f405b8996835b) (w 0x9b42a2855f0e92 0x6b400b84ff0e7e 0x6944d640b79b2a 0x1c405b8993035b)) (q (w 0x2de3018d951c3e 0x3204538818f15f1 0x2de3018017016e 0x19c6b580ad1b71) (w 0x2b46db4067802e 0x19c1b48a711ad6 0x2dc64e8c810db6 0x387c09b8d9500e2))) (q (q (w 0x89a05bcdd9002e 0x191411341b7949a 0x2aac5c88a830046 0x29343a586e30dbe) (w 0x180c1488bc51056 0x2b455783d9005e 0x1bfc37c85930742 0x295c64e86db1ad6)) (q (w 0x1c40b282510c9e 0x1cfc38a8d950d4a 0x130470f81370d76 0xbe6ec8017016e) (w 0x13fc20987370a85 0x93209bcdd90b7e 0x4dc09d851d01fe 0x298c2df830f0286)))) (q (q (q (w 0x1cfc00b80b7005e 0x8ca017cdd91c3e 0x1aac3ce8761035e 0x37640c840b7840e) (w 0xbc3d78567016e 0x5c27f873f1c3e 0x387a017c8e31bb2 0x1eb403a40b79182)) (q (w 0x13fc3ac88c10b72 0x3d607a851c80eb 0x35aa09bc95902fe 0x2dc56a4191863a) (w 0x5c01785fb0bea 0x69430140b7993a 0x6e601785eb1902 0x15a4772804904c1))) (q (q (w 0x108c035813683e7 0x2b1a09bc56903b6 0xf420fac02f0bd6 0x35ac0fecdd904de) (w 0x35ac24b8204840f 0x387c0dc8dd902ce 0x387c0dc8017040e 0x89e43f8d94840f)) (q (w 0x1e5c20281af17b9 0x89c38384c50f36 0xbc2fd85f515aa 0x34a113cdd902ce) (w 0x57c0ae80c50222 0xa5c24240c583ce 0x1fb43f78a4d105a 0x121c40280c5110e)))))) (q (q (q (q (q (w 0x19a41ba861709ba 0x1c3c2af83a10a2a 0xf8c04840c583ce 0x2f141cb829716c6) (w 0x21e4439882f149a 0x1b7c06281e706ea 0xc34334855f1626 0x2b5425086691392)) (q (w 0x171c1038c7b0d76 0xbc2fd85f50bfe 0x1f5470f8527016e 0x196a062c02f0bd6) (w 0x6545de8b81046e 0x1ec40fe843903ea 0x8bc1fd83c700e2 0x5c0dc8e1f018a))) (q (q (w 0x37b2062cdd9016e 0x16fc27f856901ee 0x6446db844281a7 0x34c05b81c102da) (w 0x17ec2fa8ad5018a 0x4462af8017005e 0x17ac64080671b29 0x44405b802f0bfe)) (q (w 0x3fc28e4067818a 0x13ac0ca813b020e 0x18ec2f087990f26 0x444033814300ca) (w 0x16fc01784ff0e7e 0x180c6ec8017018a 0x3a22033c02f0bd6 0x17ec2fa8ad501a6)))) (q (q (q (w 0x41e00b80c5005e 0x41c2af8db9016d 0x3142df818b18ce 0x365205bc067002e) (w 0x19c05b80c580e2 0xbc2f58182816f 0x1c40fa4107816e 0x19e03380b7020e)) (q (w 0x2de03383711359 0x12c406385371cb5 0x37b428f86f10952 0x13fc2dd804901e2) (w 0x15a42fd85f515aa 0x2772063cdd90d4a 0x191405940f18b12 0x30c2ca86b91056))) (q (q (w 0x32046498e35060e 0x36544ed826f018e 0x19c4d680b70bfe 0x23946ec8017005e) (w 0x5c70f88c113ca 0xbc2fd85f515aa 0x1d44f240b380ce 0x2b5400b88e50ad2)) (q (w 0x19c01785fb0bea 0x4a4123818080eb 0x17c0fe814504d6 0x5c2b4809b0fe6) (w 0xf1c3d887670e7e 0x1c45c08dd900e2 0x17e05980751c3e 0x2ac48181e31245))))) (q (q (q (q (w 0x347c0f689ac80e3 0x26c0f9813680eb 0x17c03a88e50ad2 0x17d42ff80170f0a) (w 0x17e033802f0bf6 0x5c02f80d311c9 0xbc2fd85f515aa 0x59472f405f80ce)) (q (w 0x387c460819f01e2 0x17ec2fa8ad50a6a 0x17c00b85eb015a 0x3a203ac067005e) (w 0x12472e851d0de2 0x241c35281650b76 0x67c11b80f1044e 0x1d470f88c113ca))) (q (q (w 0x17ec2fa8ad5135a 0xbc2f580ad00ce 0x387a024c05f002e 0x3652024c049018a) (w 0x387c460819f00ca 0x2b42fd85f515aa 0xbc02f80490bd6 0x27646ec8067002e)) (q (w 0xbe01785eb00ce 0x814024c84f048d 0x3b428e405f82ca 0x1d63db815880cf) (w 0x1472055c13502e9 0x1ac00a80ab01c2 0xd5c18b8254802b 0x234a059c74703be)))) (q (q (q (w 0x560b28167002a 0x31da033c0e100cd 0x59c03340b7805e 0x19e3a3820f0156) (w 0x36ea055cbf3016d 0x87a061c0b70e56 0x316633899300ea 0x2fe423d87b70381)) (q (w 0x3d7424b810b03f2 0x1b6c10880b300ce 0x37642c780c5026a 0x32dc03a847a818b) (w 0x31ec0fc85d70382 0x19c1ec83f9092e 0x4d436d82110166 0x1cac51780c51902))) (q (q (w 0x1d605b80c31ad6 0x31ec0f580950029 0x125c03581ab07f2 0x4d436d80670166) (w 0x1cac5178b131902 0x35ac03a81db016e 0xbc2cf8c76802b 0x5600a806786ea)) (q (w 0x1d61b887150155 0x376401787b700fd 0x71c124846e80ff 0xea41948c7b046a) (w 0x36403f847b17ca 0xf1c30583470b22 0x12408d407f9c3e 0x387c1e3807f02ca))))))))) (q (q (q (q (q (q (q (q (w 0x2dc64086db1ad6 0x19c517801500ea 0x566418a2f15f2 0x17a024c3090725) (w 0xae433b405f9bb2 0x14e4036840e80cf 0x1072036c39f06be 0x6c40ea4075859e)) (q (w 0x1fe62e88a70f6a 0x11ac028811515a9 0x163c4dd40958f6a 0x27ba055c9af1366) (w 0x37e2059ca1d0b1e 0x1eec03140b78e86 0x2d4c19240638ad6 0x376414740c38e36))) (q (q (w 0x31e6ec83f2818b 0x1e42069cdd90d29 0x376443440d99bb2 0x3b66ec8bb681d3) (w 0x1a62078cdd91e9d 0x376409c41079bb2 0x4466ec82ea8217 0x99a08acdd912b9)) (q (w 0x376404341399bb2 0x2fe6ec80be810f 0x75a019cdd90065 0x376413741599bb2) (w 0x57e6ec817082bb 0x620b6cdd9035d 0x376410640199bb2 0x1f66ec807c82e3)))) (q (q (q (w 0x13a0bacdd90459 0x3764032404f9bb2 0x60e072824680cb 0x62e09783fd085a) (w 0x91a01cc6a70071 0x3860be817901c2 0x18520cac56b1c39 0xf4777419f8bae)) (q (w 0x3e9408e83428357 0x1cd45c588ad1042 0xe841ef835f060e 0x67e1f5819e823b) (w 0x1b920d7c39f0a71 0xab41e941b18aa2 0x1f3445885a90ec6 0x2e2c1b5876a8373))) (q (q (w 0xaf43c741c78e9e 0xf43ab8a750fa2 0x20a411e823b0192 0x1b438e80b900ea) (w 0x7dc1cf81af0892 0x1c7c1f0835f060e 0xd64124820e80db 0x3d2064c74502ca)) (q (w 0x60c0e140e581ca 0x3d62b682091f0e 0x10820d7c127048d 0x154430141c383c2) (w 0x77e281851c83af 0x1620f1c55f0c05 0x17202ccdab03e2 0x1766d588071dde))))) (q (q (q (q (w 0x23720f5c8ab1439 0x11944d841ed8e86 0x5ce0b989f483e3 0x280a0a5c14b06a9) (w 0xbc4d441f183e2 0x1c1c4af41f39336 0x2740b4802b10fe 0x5b2015c165078e)) (q (w 0x3a046a486d50eba 0x19f42d789331a76 0x5b63c087230f6a 0x7d663b802f13f5) (w 0x158c38a8bf30cd2 0x7f62b18ee706ea 0x20fc2bb848b0dc1 0x1eec54081d4840b))) (q (q (w 0x742103c60b0db6 0x83649689310b9e 0x26dc4d989670361 0x13c63b41b18676) (w 0x159c2d78094809f 0x1eec10b81d4841f 0x4600889a6842f 0x3c120fec1fd1ad5)) (q (w 0x89e3a3813b062e 0x285a096c5b90259 0x27e2013ca07004e 0x66404c41f183e2) (w 0x180c0fe86db13ca 0xac4cb40998ac2 0x4f41104199935a 0x1fc0ea89450bda)))) (q (q (q (w 0x387c16f87b5041e 0x151411c807f89fe 0x2644f2841703ab 0x7f410d85610c06) (w 0x275c0fe802f13ce 0x276204ccf0103fa 0x5ca0b0c9ad02c2 0x7340f880bb000a)) (q (w 0x73601789e682e7 0x1584107c1a30131 0x7360e689d68437 0x732110c66703e9) (w 0x86e10d822d83fa 0x86a117c01713ed 0x86e04c8375154a 0x83e0fe820f0399))) (q (q (w 0x6664eb819913b9 0x6000800300b9 0x1760fe866713b5 0x21941298003021d) (w 0x220443086390ffa 0x812001c6731106 0x9fc43288910002 0x1a2431e880d100e)) (q (w 0x1cc1c583e70006 0x129c2c6881914ea 0xecc061880f0fba 0xdd438a83a90336) (w 0xc1c3a7872b137e 0x275c10389d48003 0x86c301855d03fa 0xc00081988007)))))) (q (q (q (q (q (w 0x83c2ae805d13c6 0x7f410d81cd0132 0xc02e89e28003 0x7f400080cf041e) (w 0x275410b89068003 0x1eec0e24003935a 0x15744d689d5124e 0x73202ec60313ae)) (q (w 0x19744f1805d0346 0x86c04c81fd0002 0x26b402a89968003 0x277c780800080bb) (w 0xc4eb400183fa 0xfac04b859f0c06 0x31f44f1819906ea 0x410d809903fa))) (q (q (w 0x25c2cf800280e7 0xdd44eb805d07d6 0x1cc32e860313c6 0x410d809903fa) (w 0x71a000cf01045a 0x1d452685d90bbe 0x2c41f2882b0cea 0xdd438a81e5144e)) (q (w 0x1cac06780d50742 0x2d3456a40738e9e 0x14bc10181b913c2 0x17b42b3810b0e86) (w 0x2774493890713aa 0x25e06081fd13ae 0x26fc04b80730399 0x86c04c876703fa)))) (q (q (q (w 0x3547808001082e 0x13a404f4097819e 0x13fc31885210f7e 0x159c31782030b62) (w 0x249c48389d50bda 0x1d9c3c2807313ae 0x420b821b0132 0x25c32480cf0182)) (q (w 0x7f478080d5137e 0x25e32c81f480e7 0x3c040fe80730399 0x71a039c21b0c06) (w 0x177c2ae8a4d137e 0x3afc41586750bb2 0x1c5451380b101f6 0x3a5a04fc3a106ea))) (q (q (w 0x265c3df840f09e6 0x17b43b285b10c62 0x27542b3862f0406 0x27c4eb8927120e) (w 0xe8420b87670e2a 0x62204fc1930f0a 0x2934190819d0c8a 0x1242ec8a75160e)) (q (w 0x1f6c414882b094e 0x289c05883e501f6 0x1cac1d083750e2a 0x265a024c1ef0e9e) (w 0x275c49389d50eca 0x27c0f7840f0092 0x86c0fe8715137e 0x3c0403981930742))))) (q (q (q (q (w 0x86c30180990002 0x231c0fe8f01039a 0x47c5f9400183fa 0x7f400088e48093) (w 0x1ce0a881ce8003 0x470f805f0f11 0xa04ccd9500bf 0x1f2411480d719d2)) (q (w 0x20bc41087dd0106 0x171c51c881d1172 0x2bc09480e91192 0x36ac123806900d6) (w 0x15ac3988363060e 0x217c3a783eb0002 0x3a42001c85d0ffa 0x7a438b406b827a))) (q (q (w 0x27c45b86da813f 0x387c000806b1192 0x15943a5406b93b6 0x1bc4134806b0006) (w 0x1c544ed888f0a42 0x1cc41b18e1f029e 0x2acc63d870b0a1a 0x32040178c770e86)) (q (w 0x39462e8c9d0132 0x42b584ff1096 0x18c4da40038f12 0x41d483a11c6a) (w 0xe9c3fd406b9c3e 0x20843ee8a4d0106 0x171c51c88b91166 0x1a4057812901d2)))) (q (q (q (w 0x46d58715048e 0x1d3c3988363060e 0x76c06e8e348107 0x27e00081770c52) (w 0x1a1c40d8293036d 0x8c04f810d0856 0x1c541d281b50646 0x28443a78363060e)) (q (w 0x8c45b89b48047 0xc334806b0106 0x31ec62e83eb193a 0x212c3858ab301ca) (w 0x1d0c04c8c8109fe 0x42b5802f18ee 0x58c45140038f12 0x1444065876d023a))) (q (q (w 0x6d46db83230a1e 0x31ec1f083a50742 0x38d403180ed0db6 0x36ac38a874f02aa) (w 0xd8c1838e1f0002 0xbc63b8c810e62 0xb5c0ed85c48047 0x25142e386370d96)) (q (w 0x2b5404a84ef0d1a 0x1441f080390146 0x327402587b50db6 0x15ac0018c830046) (w 0x32041b18e1f0002 0x1e240178c770132 0x1472001cd950c06 0x4a4099824704ae))))))) (q (q (q (q (q (q (w 0x31f4001402381c2 0x1e411882428007 0x12e1e387bb037e 0x38435a806916b9) (w 0x8c00040638002 0x91c5f184208047 0x4c40938c7b01ca 0xe8464080c901ea)) (q (w 0x3274000856d06e2 0x320c0018603000a 0x1ae00186030176 0x430181bd0db5) (w 0x1e4025899280f3 0x1e600087850c06 0x1e44d281bd1371 0x27203cc0010c06))) (q (q (w 0x13640b280c9035e 0x1ac03c89f307d2 0x430180bb0a52 0xfc091406b8006) (w 0x277c3228b63115a 0x36dc5b8855313b6 0x1c543a783a1074a 0xf841b180031b56)) (q (w 0xfe0018005193a 0x1eec405823f0151 0x15b436d8c7b043a 0x12c00040798002) (w 0x26ec4ca80788097 0x1e14301803f0096 0x3864001800500d6 0xc30180bb1906)))) (q (q (q (w 0x57463b403f98fa 0x1ae640804b8002 0x76c0a640799c3e 0x2d408487af0932) (w 0x13c64e8c7b18ee 0x2ec117856d000a 0xfc03c83710002 0x13e70f80030c06)) (q (w 0x26a4009c7b30025 0x8bc000804b1326 0x26940268a2a8097 0x6f41f7404d9372) (w 0x13c002804b009a 0x180c01f80bb045e 0x12e64080010006 0x436d801318ed))) (q (q (w 0xcec05d822f000a 0xfc027804b1c3e 0x5f201fc0030c06 0x12e00081790306) (w 0x1c541b88dcf13b9 0x136001803f0e5e 0x265450f80130381 0x12c4d081251262)) (q (w 0x26dc10e81bf037a 0x22ac0f5856d009a 0x14a4301803f13fa 0x1d2a001c0010006) (w 0x1cac1b88715086a 0x4d40fc817a8027 0x212c0728c81007f 0x4009856909fe))))) (q (q (q (q (w 0x1fac072803e8027 0x17c0f9404b8ad2 0x390432480030026 0xdc432480030e2a) (w 0x192472180028027 0x157c589404d86e2 0x1924001804d039a 0x2282026c0130e62)) (q (w 0x4a027c56909fe 0x434027405f9b36 0x7dc03680b90b8e 0x276c4ef8e03120e) (w 0x17c2af843513ca 0x192400180011b56 0x4c02683e10e62 0x19143068a22809f))) (q (q (w 0x2c4c2af89db0e2e 0x13c1d083a50646 0xdc432480030e2a 0x1341f08731060e) (w 0x69400140138026 0xa026c1cd0c92 0x208c026404f9046 0xcb2026c6490006)) (q (w 0x26f44d6899302ba 0x17e0008013009a 0x1ac6338159185d 0x136000804d00be) (w 0x1b6a027c649009d 0x13c640405f8026 0x3240d7811a809f 0x17c00083c7009e)))) (q (q (q (w 0x6b4001404f9c3e 0x8a02fc0130c92 0x10d448380238422 0x2be400085450abe) (w 0x1ae02f86490006 0x10d453a818b0209 0x29ec45185450abe 0x1924001806b16aa)) (q (w 0x17c02683630e56 0x1524001406d8002 0xb401b846e80f3 0x27943918a8503be) (w 0x26c0728af90abe 0xc1e380790ad2 0x402f806d0c92 0x1e63248078805b))) (q (q (w 0x12f40cf821909c5 0x2d346f38575021a 0x148c2908583025a 0x279449389e30e46) (w 0x39409b8af90abe 0x13fc04d87430316 0xc01680790ad2 0xd8c027804d0c92)) (q (w 0x69c000805f00da 0x12c4c9402d80d6 0x5ac04e404b9362 0xe140b280010192) (w 0x2f94485821100c6 0x275c0b2852b1256 0x1924001899b086a 0x13c016804b009a)))))) (q (q (q (q (q (w 0x240202fc0010026 0x24842af8be50046 0x62c072803f132e 0xc02f85690136) (w 0xb4025804d0c92 0x8e0008013009e 0x32404e80690d69 0x4c027802d0096)) (q (w 0x275c1c281650002 0x136027802d1336 0xf1c1238cdb08dd 0x19b46f389a50252) (w 0x1c8c2918521025a 0x39401f89a7132e 0x15a427f809b03da 0x12c3248023009a))) (q (q (w 0x4009804f005a 0xc00a80788027 0x26f2011c0130c92 0x5c01d89f71b76) (w 0xfe58989b0805b 0xa025cb130545 0xb60098649005a 0x2124026c25d0ed9)) (q (w 0x26bc05581d11146 0x173c5528b13017a 0x28cc00b803b0e2a 0x1d3c32480030c16) (w 0xfc0168013193a 0x182c51980170076 0x12c00986490006 0x182c51980170076)))) (q (q (q (w 0xb600986490006 0xfe009801718ed 0x182c51980170d15 0x12e00986490006) (w 0x32404e806911e5 0x26640b28c7d13e6 0x401680230026 0x2a84526804c8003)) (q (w 0x265a016c58f0e2a 0x43424083d90342 0x22cc6428ee31afa 0x163c016885510e6) (w 0x8c64e874f0096 0x173c009860b1466 0x1924001803f00c2 0x1e24000801f0002))) (q (q (w 0x19240018013002a 0x28bc5f940019b2a 0x647180008007 0x212c23685750a39) (w 0x4d410540138e86 0x43db8018802b 0x7e3a182fe8033 0x8e18980eb0669)) (q (w 0x8a016c0010375 0x72c4eb40238002 0xfe000890713b2 0x43a380f70029) (w 0x12e2eb88ae802b 0x447480091361 0xdb46db89f4809b 0x17e0008330809f))))) (q (q (q (q (w 0xcca030c0010669 0x41de40638002 0x1b6000833680d7 0x3f203cc001065d) (w 0x407540838002 0x26600080fe812b 0x16fa04dc0010b0d 0x4187409d8002)) (q (w 0x2a600083b8813f 0xf32055c0011319 0x42fe40af8002 0x2d600086008163) (w 0x195205cc0010c65 0x433c40bd8002 0x30e000867a8183 0x1c82064c00101a5))) (q (q (w 0x44e340cb8002 0x34e0008750819f 0xc206ac00101bd 0x432840318002) (w 0x36600080d881af 0x205a06ec001088d 0x442c40df8002 0x396000886a81c3)) (q (w 0x2992074c0011085 0x408340eb8002 0x3ee00081ca81eb 0x12ba07ec0010d81) (w 0x446c40ff8002 0x41e0008412820b 0x25ca084c0010539 0x408a410b8002)))) (q (q (q (w 0x4560008942821f 0x44a08dc00106c9 0x402241138002 0x4760008832808b) (w 0x39a08fc00111fd 0x441c40e78002 0x49e000877e8247 0x3da077c00101dd)) (q (w 0x41df40f78002 0x4de00089608253 0x4e207cc00101f1 0x405f41398002) (w 0x260008008817f 0x1ba068c00101a1 0x40a4406f8002 0x36000800c827b))) (q (q (w 0x5ba019c0010065 0x406d41498002 0x3ce00080f281b7 0x38a0a6c00104bd) (w 0x412540e38002 0x566000817082ab 0x1f20a1c0010285 0x4095407d8002)) (q (w 0x29600080a48257 0x29a044c0010111 0x403240a78002 0xa6000802880cb) (w 0x386a000c0010141 0x1c642cc83a303c2 0x3e607c851c8143 0x18a0aec36d0b3d)))))))) (q (q (q (q (q (q (w 0x5844f240638252 0x58e1bc8d8a82c3 0x89403684ed017d 0x1c0a2817d0dfa) (w 0x341408080bd006e 0x3dc27f80e1025a 0x13b43654007813a 0x1dd43bb82250d5e)) (q (w 0x46c08a817f0192 0x4b400381331a0a 0x13fc04e80f701c2 0xde0f189ac800f) (w 0xbdc025855f18e5 0x63c5f940bf8e9e 0x4ce47681018e22 0x45407981b302fd))) (q (q (w 0x3dc27f809d1a0a 0x2fa0a2c0e10ad2 0x19c205fc0e10b06 0x24bc49088f90e22) (w 0x3842c1872b017e 0x32346378b8a817f 0x297c047416b86d2 0xda4490408f8f0a)) (q (w 0x5ac4518a75011e 0x160c3958071017e 0xdc1f8407181c2 0x1c404489231206) (w 0x160c64e874f028a 0x444112403781c2 0x1ddc0bf84cb0da2 0x46c08a84d70152)))) (q (q (q (w 0x4c353846d014e 0x4b400387431096 0x3842b4803717be 0x402003c4ff01ee) (w 0x237c47088ed06d2 0x78c4f14007800e 0x26e4388836917e6 0x1e0038a15134a)) (q (w 0xda4388843517e5 0x1c4cd89b113f6 0xda400140078c06 0x26bc4f589990e22) (w 0x267a001c00713da 0x24ba003c0570cfe 0x2b4003801395d2 0x264c02b8922800f))) (q (q (w 0x1cac7a28006806f 0x180c0018037029e 0x4bc01a8d048007 0x27407b80bd0ad2) (w 0x320c6b5800789fe 0x32343a540358f12 0x1c664681d8806f 0x61c239891300a5)) (q (w 0x8456a851d0116 0x93c400801f0036 0x32e4560810d022e 0x20843f887e306fe) (w 0x2ba4508876707c2 0x6e16e82db0e86 0x2dc3838cdb00d9 0x118c2e386970c9a))))) (q (q (q (q (w 0x22e424485c9099a 0x13fc04e883710f2 0x7e3a184e508a2 0x7c417801b083d) (w 0x365433084e500b6 0x1d2c4ed88d10db2 0x42c01881ff15d2 0x32c2de80af0b56)) (q (w 0x7ec47181a70106 0x6ac36b401b89fe 0x7e1f0822b1582 0x77445c8ce700cd) (w 0xa541ca801f1042 0xf840fd841f083a 0x1d2c36c8ae91422 0x33401e8d4a803f))) (q (q (w 0x32e456086d7099a 0x20b440c8a7500b2 0x276c36c801f1052 0x1924574874b1422) (w 0x1c400d8d951c6a 0xc7410088e307c2 0xd43958dab015a 0xc74659401b8006)) (q (w 0xd4395801b0ac2 0x2b4574401b8006 0x266c4fd8367003f 0xc01a872b0036) (w 0xdb4056874a8037 0x6c4da89930e22 0x180c001872b006a 0x1e1400a81328007)))) (q (q (q (w 0x3f406e851c8037 0x1b640254021813a 0xe44009872b17e6 0x6c05681430042) (w 0x254c395800d013e 0x147200dc785002a 0xe2406f814301e6 0x36c0c280c50702)) (q (w 0x63a387850002 0x274c00089530091 0x26428e40018036 0x50c083801b812a) (w 0x320c0a08747013a 0x4f403040018002 0xa018c09d0132 0x1d1404240018002))) (q (q (w 0x27409586b5020e 0x23a201ac0f713f6 0xec3418035003e 0x1e1400089e913f6) (w 0x4ec08340018006 0x50c018851d012a 0x7e3a3809d013e 0x26c2000c0010c05)) (q (w 0xc00089af003e 0x96c5f9400198fa 0x1b6c6af80010e26 0xd64a984108007) (w 0xd401ec0291b29 0x1472001c0030002 0x180a01ac0eb016a 0x28c2001c6db0006)))))) (q (q (q (q (w 0x26c4519803b0d06 0x1e14000850d0006 0xe0048d6a8003 0x2ac1e387b70871) (w 0x1240a480c68093 0x4f403c40198032 0x50c03e80208093 0x4a010c09f0e8e)) (q (w 0x3204395836d00ae 0x122009c021015a 0x387a024c51d0132 0x4c05689cb0032) (w 0x8464080010006 0xd45f740138002 0x3540aa80dd1e0a 0x2404f87470286))) (q (q (w 0xdb465940198156 0x27d400c8999006b 0x2b439580d30026 0x28a2009c0010006) (w 0x860108c81015a 0x52409e82270a39 0x199c081404b8286 0x27b402b899900a7)) (q (w 0x49c027899880af 0x1d9c01080571252 0x400180ad0026 0x27404180628027) (w 0x12607e80488043 0x1f5a009c0130c05 0x184c52888730c86 0xd40018000809f)))) (q (q (q (w 0x4c12d850d0e56 0x29441f68108806b 0x79c2eb8d831a22 0x269c10f89210e9e) (w 0x1aec09b40578e56 0x50c025801d00f2 0x105c0d3812900ae 0x79c2eb804e80b3)) (q (w 0x2fb44d389210e9e 0x1c4c004801d133e 0x267a027c50d04b2 0x1aec02dc6670226) (w 0x1c4c2868059009e 0x39c07c404f8006 0x15c0a1804b00f2 0x12e20b81a70252))) (q (w 0xfb422983ab0121 0x1d3c3b4876d0cda 0x29342ac85190736 0x21cc4878a171542) (w 0x139c2eb85f70cd2 0x1434027804b04b2 0x25c0030e26 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123158188253270),(1,1581080),(2,16980287575),(3,118211795476633),(4,1581209),(5,139103321989175),(6,12281454625),(7,1139543211977056444),(8,117659959001142),(9,1008924522554507348),(10,1144032517147779225),(11,2089172),(12,9335151497817840165047),(13,14295408774),(14,106115153920072),(15,118211795746999),(16,117110941827229),(17,134154714120339),(18,38387564191842029173121079),(19,869295341718765664),(20,127008022913177),(21,1085494518219284663),(22,117110941712541),(23,2089175),(24,14295646341),(25,8302025743848871223449),(26,1008924522554507319),(27,138546384666680),(28,77380144826435018595885209),(29,17047404663),(30,14429905049),(31,959319502960001052),(32,16980295766),(34,950360136958001300),(35,9076770979996406718599),(36,14295728262),(37,5111699592673614199896548741652534),(38,117653516058648),(40,9445872500154771898583),(41,12953509989),(42,1013416031312281672),(45,131954348269622),(46,1013371493641879606),(47,134153036513444),(48,134152365310100),(50,140203907670199),(52,10268778629),(53,12953559213),(55,127005875183751),(57,83571205922840),(58,2576168112700127735913859015704608),(59,12986944728738264948768),(61,4353868498393769435161),(62,135252883775671),(63,76472860098354195906166936),(64,9445881516150925041857),(65,14295474325),(67,1099002018432000153),(68,100059853537304),(70,11141415048),(73,73751042726502088359551037),(75,8456560726),(77,2072821),(78,2007253),(79,1499315),(80,314474552046588804282506797085),(81,139103322218702),(82,6711410712),(86,15033114649),(88,134153036554404),(89,9298194957618987671645),(92,12617588869),(93,15100207189),(96,134152365383828),(97,76171329511625752029921428),(100,16980091054),(103,1148555906574942356),(104,134153036308627),(107,14497259667),(108,117109935161501),(109,1108003718115483801),(113,9076897068139576238227),(114,972895727750684819),(116,9372054009105486102676),(118,1040455223410417817),(119,10537345173),(120,105015642783903),(121,12617719941),(122,1153060609002799278),(123,14295441557),(125,123709488275613),(127,140200686051463),(129,106115153920101),(130,81918448336920),(131,9076897068139576213652),(135,1107994922022281365),(140,10469580828),(142,1139534415213011097),(143,123709756711065),(145,84122639843412),(146,87421443301508),(147,118210453495967),(149,117110270533765),(156,132506252222623),(158,1351813),(159,572020930189393945),(163,16174686383),(164,1417381),(165,1107989974220161199),(166,1013428673951506568),(168,8322211925),(169,1139528366354497600),(171,140200551833772),(172,9445840985404216975543),(173,6752310062980900307046),(174,69824693067801),(175,7047507517102942773384),(176,68176163962944),(177,572025878058901529),(178,15503646887),(179,12282290311),(180,11812520100),(182,9335137992516582424649),(185,1139528361791193152),(186,9076649365211933098148),(192,11812520072),(198,16577388670),(200,105565331324985),(202,1013428127551135879),(203,15101231191),(212,76170222797018131323084825),(216,68625939017571788040599808234536370201),(225,314474552120375782776435367965),(228,954827997893296153),(232,1022608294667887204909382828119),(233,84122438541444),(234,9335065929423577612377),(235,123151275712537),(239,9002984002597694783620),(245,126458199507046),(248,963838496421363776),(250,8456536150),(262,68625938995281311547162437695996354590),(266,132502762340516),(272,8456642646),(273,16980295780),(279,14228111444),(290,84122438541446),(301,15033114709),(305,127005875363990),(332,12885729344),(337,1139528367697559616),(344,14227923028),(349,531480287272951833),(385,869295344537821319),(390,12885499968),(396,14362026009),(412,12885745728),(443,572020930256576553),(449,15436611648),(482,4949479939599278535764892458827924),(483,16174817457),(522,1144019320927789214),(550,16979361879),(556,139102583947305),(577,103),(593,562997787076599863),(609,1720444885033148487),(618,9371914363979785339006),(654,9798992004),(672,12618009843414641926169),(719,69824693075993),(769,1835104),(797,1884387),(827,33854018585804027250196524),(832,12214280217),(852,77380550699843932397101228),(877,1572928),(901,8523409190731657134287),(964,1753174),(995,93696436745360301518741529),(999,2576175539736011340464121482543136),(1002,15033172041),(1040,3547447),(1048,12728730841903350251586),(1062,9445868005352512290988),(1064,5829873742162616893465),(1095,1013431426489106504),(1145,7822243730107432730708),(1184,309521886338924840862033125405),(1186,1139543211977056432),(1187,93694961046367352297766943),(1193,10201079865),(1213,8302003220901925413017),(1223,14295203927),(1300,572025878058819609),(1302,2393485283571957786742675004956694),(1305,123159665344601),(1312,563003285574180889),(1315,3383639),(1333,100062269480985),(1337,954831846116876313),(1338,3383679),(1341,68727396302904),(1345,2535603292888877994092713793224736),(1351,2576168112700718175857000131002400),(1371,14093884498194169970750),(1386,14631420108),(1396,64877964755000),(1403,17047535742),(1443,572004985794191385),(1451,14093884498192089227295),(1484,824242854582845512),(1507,106390084249006641569308697),(1515,75566940623001156706558099),(1529,69826773712952),(1553,314474553190408551085539557407),(1556,972865490711134341),(1559,17047617662),(1561,1040432131183337631),(1573,12885426217),(1593,1134992872836702269),(1595,2080894),(1597,1294366),(1598,113),(1599,12214640694),(1600,1490998),(1601,1736788),(1606,2064501),(1614,2064508),(1625,116556152111160),(1627,2576175540340474259280834415018016),(1666,9002984002601855647876),(1668,106692315721923597861298232),(1710,531480287273033753),(1717,1245208),(1718,972865490711117959),(1720,14362787959),(1733,69827377692728),(1735,531488533610160153),(1736,100615582834820),(1738,230),(1747,522470888927928375),(1749,67),(1754,68725315657753),(1762,68725382848567),(1764,563003285574262839),(1767,531488533543198776),(1769,15435857993),(1786,9076798002144061571207),(1796,47834460512281),(1805,2576175539735826751410799204818976),(1807,240),(1818,1277980),(1836,1040435979809603750),(1840,314474552895283167754157989920),(1841,2576175540340953888138649257287712),(1873,531488533543059481),(1893,531480287273033783),(1927,1148522920622260288),(1930,9445881521099398504638),(1938,1157565304919687264),(1987,8302007711304795758740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x12c04d80191901 0x320200cc25b0a1a 0x4c01a8019024e 0x14c4ce40138002) (w 0x40098a07006a 0x27ec39582ba8027 0x105c009804d015a 0x40c4fd40198002)) (q (w 0x644cd89fb0cce 0x3a2000c0130002 0x372464e4013826a 0xd64da844d0033) (w 0x14a41518a331d95 0x327400280010e66 0x1b6a025c001006a 0x12e02580011b92))) (q (q (w 0x13600281510561 0xd64030813d11e5 0x1bc0b287450246 0x1404f804d03d6) (w 0x54429480730022 0x12c0008c9d0136 0x4ac071851c8023 0x283c4cf806f0e8a)) (q (w 0x98c4ee404d813a 0x4ac06c86691732 0x3962027cc81013e 0x244404f81650186) (w 0x13402780539202 0x25043b3809d01ee 0x1d3c2a7870f0b9e 0x344388076809f)))) (q (q (q (w 0x283c4cf89ed03a2 0x342202bc5cf0e66 0x1dc65b87cf0832 0x173c39989ef0166) (w 0x166387854f0ece 0x744438807713a9 0x1ccc006866900b2 0x32042a780570b9e)) (q (w 0x1b6c2418d6b009e 0x4602580010022 0x32742268d5d02a5 0x75c0a887330a52) (w 0x362a027c0010022 0x58a02bc14f0322 0x1aa202cc00103ae 0x20c06c80c1028e))) (q (q (w 0x6c44388bc71206 0x173c04e8339136e 0x27c3b3800103ae 0x3c40a4821480c7) (w 0xe0c49181651cb2 0x26e403189af00f6 0x1ccc02b809f00b2 0x1f04000801103ae)) (q (w 0x463c2804f0ece 0x3272027c98f0001 0x44294804f08b2 0x153c00040578002) (w 0x164387837680b3 0x4602b80111896 0xa02bc7091a09 0x4402780011b6a))))) (q (q (q (q (w 0x294081808880b3 0x4f402b4063882e 0x27401680830042 0x19dc26185408043) (w 0xeac5238a75041a 0x2a3c43882bf06fa 0x16545e38cb70f9e 0x1d3c2e787330232)) (q (w 0x4330870f03ae 0x2142016c011003a 0x59c181802d03ce 0x320404f80310a3a) (w 0x15cc06b80210022 0x24294805900c6 0x8602780010022 0x8400081511905))) (q (q (w 0x39641fc8c7a805b 0x283c4f6816500f6 0x19843998669013e 0xc6da8c81003a) (w 0x440008021005a 0x461118a168007 0xc00085290cce 0x23b432e804c803b)) (q (w 0x8602580030cce 0x243c06c8c33141d 0x250404f865d125e 0x26d44cf870f168e) (w 0x75c333874f0b9e 0xc000804b0042 0x37244d74021803a 0xb40128034805b)))) (q (q (q (w 0xd62948a32805b 0x3473186bd1cc1 0x1ccc4da89ed133e 0xd4333802d0b9e) (w 0xc000801d0042 0x105c33380a4801b 0x840eb8a288043 0x340008003009e)) (q (w 0x3400186bb00b6 0xd670489ec805b 0x14a401a80250351 0x843b386bb00b6) (w 0xc006802d003a 0x276a000c6030002 0x156c4ed40038ac6 0x23b408e800d93da))) (q (q (w 0x276a00ec0010006 0x74659800102da 0x1cd400589b506d2 0x764fd8a150002) (w 0xc47680150019 0x25ec051400d8f0a 0x36c00980f5021e 0x43da809b0f0a)) (q (w 0x7c4cf40138e8e 0x26d400989531966 0x182c013800d0e56 0x27ec00e899f0002) (w 0x42006ca15142e 0xf12006c00d0a52 0x27427f80f7023e 0x35b412240138ad6)))))) (q (q (q (q (q (w 0x3bc00ac14d01ca 0x24bc050890f0426 0x4c4f6856b01da 0xda42418a0f0002) (w 0x27ec00680a511da 0x340018a28803b 0xa4507401d803a 0x744cf88ed0906)) (q (w 0x58c006402193f6 0x152012c0210006 0x267c01289b50cc2 0x2fca012c001003a) (w 0x3438780210006 0xde401589b48007 0x28540128a0f0006 0x8400e899f13f6))) (q (q (w 0x5fc03481248007 0x24bc104801d82f2 0x21c48783a30386 0x42b680a5013a) (w 0x2ec4f688ed01ee 0x8600680030002 0xe8c2c18c23125d 0x267c48780331f0e)) (q (w 0x3dc0108369010e 0x1c3c05288ed0ada 0x2ec4f6809d001a 0x32010c0030002) (w 0xc01085551b16 0x5643a28dd2801b 0x26d44cf87bb00aa 0x84006837906da)))) (q (q (q (w 0x405d89ed013a 0x1fa001c003142a 0x105c0208567023a 0x3ec04388e8801b) (w 0x4c4854021813a 0x20c42b240259222 0x166c2c686750bbe 0x386c54180750cd2)) (q (w 0x941d181e11b8a 0x1cac6d5860b1ad6 0x1d3c1f0850d0e22 0x8600080210cb2) (w 0x1e2400380131261 0x19640108d6b0002 0x4001800d193a 0x320400f8788800f))) (q (q (w 0x1472003c007082e 0x3cc0688ad5032a 0x1ed4028809b001e 0x30a40e9400d8ad6) (w 0x82409780e502fa 0xe456a400f8ad6 0x3240a389451b2a 0x15ac3da800d00a2)) (q (w 0x32740008d6b1c3e 0x84c00a400d8f12 0x31ec05081051c6a 0x15ac0018c830cd2) (w 0x3202007c001001e 0x1c0078013807a 0x1e6b58789001a 0x1c006c0090db5))))) (q (q (q (q (w 0x3e334805c800f 0x5603584150871 0x2792003c0071ad5 0x4574866903aa) (w 0x1cac003814f0006 0x167c0034021882e 0x14846fa801a804b 0x1c2c03a888f0b8e)) (q (w 0x365463981ef0e86 0x13fc2b380fb007e 0x19a40128a73013a 0xf8401087670e9e) (w 0x1c00180010c16 0x167c64140218e56 0x105c0108c81003e 0x182c0b04021800e))) (q (q (w 0x35c023851c804b 0x4f46ca8c830e86 0x1f1c12781690302 0x2adc2a288b91042) (w 0x31ec39583eb1b16 0x544268697004a 0x1eec0058139078e 0xcec00087850db6)) (q (w 0x1c001866902ba 0x4010800f0042 0x1e70f87890006 0x4c1b480090531) (w 0x172005c66911ca 0x19a4005837906da 0x1e2400080070006 0x2e04e8086800f)))) (q (q (q (w 0x8242b680f70039 0x560058c828027 0xc1404981c31c69 0x2d5c45c8821128e) (w 0x2740028c9d18f6 0x320c00080bb002a 0x70a00ec0010176 0x31ec64e80530746)) (q (w 0x105c04e800501ee 0x320c00080bb002a 0x5600080bb003a 0x2ec00a80131905) (w 0x35ac00486db0002 0x5600380030cb2 0x1c4400a813f000d 0x5cc64e40158006))) (q (q (w 0x31fa00ec5290c16 0x8600a800306d2 0x34140ef81310089 0x2746b580f70ada) (w 0x541bc809f0062 0x1a010c0210002 0x1e0108001032e 0x1c340800d1ad5)) (q (w 0x3c001400d802a 0x3419d80070002 0x4f40af400198fa 0x1e53580a48007) (w 0x276a006c07d0091 0x4400081f50946 0x267c0008a19005e 0x4c493400f8cb2))))))) (q (q (q (q (q (w 0x33c5eb401391ca 0x63408340158a3a 0xc46b580f71b22 0x86000809f013a) (w 0x105c010801715ed 0x96000800f0c92 0x105c00f86590021 0x102c0a5400f801e)) (q (w 0x52008c741013e 0x404b40158036 0x9e1bc8a7a803f 0x563a0809d0029) (w 0x3c00f8555004d 0x8ba007c0250e5a 0x941bc800f0392 0x2c2007c0010e5a))) (q (q (w 0x10c0ab814902be 0x540b3835906aa 0x27c04e803101b2 0x31da008c0110e82) (w 0xbc3c440158002 0x1400c401f802a 0x6600a8017003e 0x64301800b1c69)) (q (w 0x32046b58015002e 0x1ebc0618f148017 0x4845168e1f060a 0xe8c04e89dd0026) (w 0x33c1b48005193a 0x5c0d3841701ee 0x5c0028c8d1b9e 0x369c3018d6b06d2)))) (q (q (q (w 0x32340178d71001e 0x5c00f80050016 0xda005cc81002a 0xde400f80050aaa) (w 0x5c0178d710016 0x8400b400b802a 0x3ca009c001143e 0x35ac6c880690006)) (q (w 0x4c0b2815b1cb2 0x5a001c001013e 0x431d8a1f0022 0x2340ba80b88027) (w 0x5943a2809f027a 0x281401d8ea28033 0x2864388801909aa 0x30bc000837900ca))) (q (q (w 0x4c04f816502b6 0x2c20b800f0006 0x10c00d40038002 0x52402f806102be) (w 0xc00b8157013a 0x4c0b2815b1cb2 0x2c04f800f082e 0x10c0af40038002)) (q (w 0x274011805f0a3a 0xc4d6400b813e 0x2600488e4801f 0x32740048a41132d) (w 0xbc3c48005001e 0x4e000822f002a 0x19a42af80070e95 0x35c43c48005191a))))) (q (q (q (w 0x8bc00a8003005e 0x363a009c0010026 0x3c00489970632 0x1e240028c8d1ae2) (w 0x41178015005e 0x26001830c800b 0x3c943ea80811b29 0x19a450a400f802a)) (q (w 0x4c0028009001e 0x260098602800b 0x882007c01d03e1 0x1c75140198002) (w 0x64333870f014a 0x4c0018009001e 0x540178d71000a 0x3c3c0a4800a800b))) (q (w 0xc0b28e5906b2 0xe04f80310e82 0x18ec00880ff0019 0x8bc00287410006) (w 0x5a000c001002a 0xa80010a1a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h52 h60 h64 h92 h100 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,Z4129,Z806,Z806⟩,Z1589,Z2428⟩,⟨⟨Z290,Z3793,Z290,Z290⟩,(R u85 Z1060 85),(R u52 Z1824 52),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z506,Z3945,Z506,Z506⟩,Z1230,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z618,(R Z4038 u100 100),Z618,Z618⟩,(R u85 Z1475 85),Z2325,Z3209⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z824,Z4155,Z824,Z824⟩,(R Z1632 u64 64),Z2471⟩,⟨⟨Z375,Z3868,Z375,Z375⟩,(R u85 Z1104 85),Z1905,Z2824⟩,⟨⟨Z531,Z3965,Z531,Z531⟩,Z1309,Z2166,(R u57 Z2956 57)⟩,⟨⟨(R Z668 u69 69),Z4058,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1513,Z2356,Z3260⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,Z920,(R Z1658 u92 92),(R u52 Z2545 52)⟩,⟨⟨Z459,Z3899,Z459,Z459⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u52 Z2866 52)⟩,⟨⟨Z557,Z3986,Z557,Z557⟩,Z1363,Z2221,(R u121 Z3038 121)⟩,⟨⟨Z734,(R Z4080 u100 100),Z734,Z734⟩,Z1539,Z2376,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z173,Z3727,Z173,Z173⟩,Z979,(R (R Z1761 u100 100) u114 114),(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z486,Z3925,Z486,Z486⟩,Z1213,Z2026,(R u57 Z2921 57)⟩,⟨⟨Z592,Z4016,Z592,Z592⟩,Z1397,(R u60 Z2242 60),(R u121 Z3144 121)⟩,⟨⟨Z780,(R Z4109 u100 100),Z780,Z780⟩,Z1560,Z2404,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,Z4134,Z810,Z810⟩,Z1596,Z2434⟩,⟨⟨(R Z298 u69 69),Z3813,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),Z1840,Z2771⟩,⟨⟨Z510,Z3950,Z510,Z510⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z645,(R Z4042 u114 114),Z645,Z645⟩,(R u85 Z1487 85),Z2333,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4163,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1640,Z2476⟩,⟨⟨Z403,Z3876,Z403,Z403⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2839⟩,⟨⟨Z542,Z3970,Z542,Z542⟩,Z1313,Z2170,Z2999⟩,⟨⟨Z677,Z4064,Z677,Z677⟩,Z1519,Z2362,Z3292⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z931 u114 114),(R u101 (R u65 Z1692 65) 101),Z2594⟩,⟨⟨Z465,(R Z3906 u100 100),Z465,Z465⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z2901⟩,⟨⟨Z561,(R Z3993 u100 100),Z561,Z561⟩,Z1379,Z2225,(R u60 (R u52 Z3060 52) 60)⟩,⟨⟨Z752,(R Z4087 u114 114),Z752,Z752⟩,Z1543,Z2383,Z3319⟩⟩,⟨⟨⟨Z181,Z3742,Z181,Z181⟩,Z985,Z1774,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z492,Z3930,Z492,Z492⟩,Z1217,Z2045,(R u57 Z2928 57)⟩,⟨⟨Z598,Z4021,Z598,Z598⟩,(R u60 Z1401 60),Z2253,(R Z3179 u64 64)⟩,⟨⟨Z785,Z4114,Z785,Z785⟩,Z1571,Z2413,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z815,(R Z4142 u114 114),Z815,Z815⟩,Z1600,Z2457⟩,⟨⟨Z331,Z3825,Z331,Z331⟩,Z1076,(R u101 Z1890 101),Z2795⟩,⟨⟨Z517,Z3954,Z517,Z517⟩,(R u121 Z1268 121),Z2130,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z651,Z4049,Z651,Z651⟩,Z1500,Z2342,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z873 65) 85),Z1647,Z2484⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2849⟩,⟨⟨Z546,Z3974,Z546,Z546⟩,(R Z1336 u92 92),Z2194,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z709,Z4069,Z709,Z709⟩,Z1527,Z2368,Z3299⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,Z954,Z1712,(R Z2643 u116 116)⟩,⟨⟨Z472,(R Z3910 u114 114),Z472,Z472⟩,(R u85 Z1170 85),(R u101 Z1995 101),Z2909⟩,⟨⟨Z566,Z4000,Z566,Z566⟩,Z1387,Z2230,(R u57 Z3111 57)⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,Z1547,Z2389,Z3325⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3758,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1018,Z1810,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z498,Z3935,Z498,Z498⟩,Z1221,Z2052,(R u121 Z2932 121)⟩,⟨⟨Z606,Z4025,Z606,Z606⟩,(R u60 Z1407 60),(R (R Z2273 u100 100) u124 124),(R Z3184 u64 64)⟩,⟨⟨Z790,Z4119,Z790,Z790⟩,Z1580,Z2417,Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z820,(R Z4147 u114 114),Z820,Z820⟩,Z1607,(R Z2461 u64 64)⟩,⟨⟨(R Z347 u69 69),Z3841,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1896 101),Z2811⟩,⟨⟨Z522,Z3960,Z522,Z522⟩,(R u121 Z1280 121),Z2143,(R u57 Z2952 57)⟩,⟨⟨Z660,Z4054,Z660,Z660⟩,Z1507,Z2348,Z3253⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,Z897,(R Z1654 u92 92),Z2511⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2858⟩,⟨⟨Z551,Z3979,Z551,Z551⟩,(R Z1340 u92 92),Z2217,(R u57 Z3014 57)⟩,⟨⟨Z720,Z4075,Z720,Z720⟩,Z1533,Z2372,Z3306⟩⟩,⟨⟨⟨Z156,Z3722,Z156,Z156⟩,Z969,Z1732,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z478,Z3921,Z478,Z478⟩,Z1188,Z2009,(R u57 Z2915 57)⟩,⟨⟨Z588,Z4007,Z588,Z588⟩,(R Z1391 u92 92),Z2236,(R u121 Z3132 121)⟩,⟨⟨Z775,(R Z4105 u100 100),Z775,Z775⟩,Z1553,Z2398,Z3333⟩⟩,⟨⟨⟨Z285,Z3764,Z285,Z285⟩,(R (R Z1039 u92 92) u116 116),(R Z1814 u100 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z502,Z3940,Z502,Z502⟩,Z1225,(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨(R Z614 u92 92),Z4033,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u60 Z1413 60),Z2299,Z3205⟩,⟨⟨Z794,Z4124,Z794,Z794⟩,Z1585,Z2424,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z807,Z4131,Z807,Z807⟩,Z1591,Z2429⟩,⟨⟨Z293,Z3794,Z293,Z293⟩,(R u85 Z1061 85),Z1825,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z507,Z3946,Z507,Z507⟩,Z1232,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z621,Z4039,Z621,Z621⟩,(R u85 Z1478 85),Z2329,Z3210⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z825,Z4158,Z825,Z825⟩,Z1634,Z2473⟩,⟨⟨Z378,Z3873,Z378,Z378⟩,(R u85 Z1105 85),(R u37 Z1907 37),Z2829⟩,⟨⟨Z532,Z3966,Z532,Z532⟩,Z1310,Z2167,(R u121 Z2978 121)⟩,⟨⟨(R Z669 u69 69),Z4060,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1516,Z2358,Z3261⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,(R u37 (R u1 Z1672 1) 37),(R u52 Z2553 52)⟩,⟨⟨Z460,Z3900,Z460,Z460⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z2888⟩,⟨⟨Z558,Z3988,Z558,Z558⟩,Z1364,Z2222,(R u121 Z3039 121)⟩,⟨⟨Z747,Z4082,Z747,Z747⟩,Z1540,Z2377,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z175,Z3735,Z175,Z175⟩,Z980,Z1765,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z488,Z3927,Z488,Z488⟩,Z1214,Z2028,(R u57 Z2922 57)⟩,⟨⟨Z593,Z4017,Z593,Z593⟩,(R u60 Z1398 60),(R u60 Z2243 60),(R u121 Z3150 121)⟩,⟨⟨Z781,(R Z4110 u100 100),Z781,Z781⟩,Z1561,Z2409,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z4137,Z812,Z812⟩,Z1597,Z2435⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,(R u85 Z1066 85),(R u37 Z1879 37),Z2776⟩,⟨⟨Z511,Z3951,Z511,Z511⟩,(R u57 Z1245 57),Z2112,(R u121 Z2945 121)⟩,⟨⟨Z647,Z4043,Z647,Z647⟩,(R u85 Z1490 85),Z2335,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4164,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1641,Z2478⟩,⟨⟨Z404,Z3878,Z404,Z404⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2840⟩,⟨⟨Z543,Z3971,Z543,Z543⟩,Z1314,Z2191,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z695,Z4066,Z695,Z695⟩,Z1520,Z2365,Z3293⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z932 u114 114),(R u101 (R u65 Z1698 65) 101),(R u52 Z2600 52)⟩,⟨⟨Z469,Z3907,Z469,Z469⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R Z2906 u116 116)⟩,⟨⟨Z563,(R Z3994 u100 100),Z563,Z563⟩,Z1384,(R u60 Z2226 60),(R (R (R u60 Z3075 60) u64 64) u188 188)⟩,⟨⟨Z753,(R Z4088 u114 114),Z753,Z753⟩,Z1544,Z2385,Z3321⟩⟩,⟨⟨⟨Z184,Z3746,Z184,Z184⟩,Z988,Z1788,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z495,Z3931,Z495,Z495⟩,Z1218,Z2046,(R u57 Z2929 57)⟩,⟨⟨Z600,(R Z4022 u100 100),Z600,Z600⟩,(R u60 Z1403 60),Z2256,(R Z3180 u64 64)⟩,⟨⟨Z786,Z4115,Z786,Z786⟩,Z1572,Z2414,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z816,(R Z4143 u114 114),Z816,Z816⟩,Z1603,(R Z2458 u64 64)⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R Z2802 u114 114)⟩,⟨⟨Z518,Z3956,Z518,Z518⟩,(R u121 Z1271 121),Z2138,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z654,Z4050,Z654,Z654⟩,Z1501,Z2344,Z3240⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z875 65) 85),Z1648,Z2485⟩,⟨⟨(R u1 Z411 1),Z3882,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1128,(R u101 Z1938 101),Z2850⟩,⟨⟨Z547,Z3975,Z547,Z547⟩,(R Z1337 u92 92),Z2195,(R u57 Z3011 57)⟩,⟨⟨Z713,Z4070,Z713,Z713⟩,Z1529,Z2369,Z3300⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,Z959,Z1723,(R Z2644 u116 116)⟩,⟨⟨Z473,Z3911,Z473,Z473⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R Z2910 u116 116)⟩,⟨⟨Z568,(R Z4001 u114 114),Z568,Z568⟩,(R Z1388 u92 92),(R u60 Z2231 60),(R u57 Z3112 57)⟩,⟨⟨Z772,Z4102,Z772,Z772⟩,Z1548,Z2390,Z3327⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3759,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1027,Z1811,(R u52 Z2670 52)⟩,⟨⟨Z499,Z3936,Z499,Z499⟩,Z1222,Z2057,(R u121 Z2933 121)⟩,⟨⟨Z609,(R Z4026 u114 114),Z609,Z609⟩,(R u60 Z1409 60),(R (R Z2274 u100 100) u124 124),Z3192⟩,⟨⟨Z791,Z4120,Z791,Z791⟩,Z1582,Z2418,Z3447⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨Z821,Z4150,Z821,Z821⟩,(R Z1628 u64 64),Z2462⟩,⟨⟨(R Z349 u69 69),Z3854,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1898 101),Z2814⟩,⟨⟨Z528,Z3962,Z528,Z528⟩,Z1288,Z2156,(R u57 Z2953 57)⟩,⟨⟨Z663,Z4055,Z663,Z663⟩,Z1510,Z2349,Z3257⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,(R Z1655 u92 92),(R Z2537 u114 114)⟩,⟨⟨(R u65 Z447 65),Z3895,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1140 21),Z1957,Z2859⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,Z1341,Z2218,(R u57 Z3015 57)⟩,⟨⟨Z721,Z4077,Z721,Z721⟩,Z1536,Z2373,Z3310⟩⟩,⟨⟨⟨Z159,Z3724,Z159,Z159⟩,Z970,Z1735,(R u52 Z2650 52)⟩,⟨⟨Z480,Z3922,Z480,Z480⟩,Z1190,Z2011,(R u57 Z2917 57)⟩,⟨⟨Z589,Z4008,Z589,Z589⟩,(R Z1392 u92 92),(R u60 Z2237 60),(R u121 Z3137 121)⟩,⟨⟨Z777,(R (R Z4106 u100 100) u114 114),Z777,Z777⟩,Z1556,Z2399,Z3337⟩⟩,⟨⟨⟨Z287,Z3767,Z287,Z287⟩,(R (R Z1040 u92 92) u116 116),(R Z1815 u100 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z503,Z3942,Z503,Z503⟩,Z1226,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨(R Z615 u92 92),Z4034,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u60 Z1414 60),(R u101 Z2304 101),Z3206⟩,⟨⟨Z796,(R Z4125 u114 114),Z796,Z796⟩,Z1586,Z2425,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z808,Z4132,Z808,Z808⟩,Z1592,Z2430⟩,⟨⟨(R Z296 u69 69),Z3797,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),(R u52 Z1830 52),Z2753⟩,⟨⟨Z508,Z3948,Z508,Z508⟩,Z1235,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,(R u85 Z1481 85),Z2330,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z827,Z4159,Z827,Z827⟩,Z1635,Z2474⟩,⟨⟨Z400,Z3874,Z400,Z400⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2837⟩,⟨⟨Z539,Z3968,Z539,Z539⟩,Z1311,Z2168,(R u121 Z2979 121)⟩,⟨⟨(R Z670 u69 69),Z4061,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1517,Z2359,Z3262⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R u65 Z117 65),(R u65 Z117 65)⟩,Z923,(R u37 (R u1 Z1677 1) 37),(R u52 Z2554 52)⟩,⟨⟨Z462,Z3901,Z462,Z462⟩,(R u85 Z1158 85),(R u37 Z1970 37),Z2889⟩,⟨⟨Z559,Z3991,Z559,Z559⟩,Z1365,Z2223,(R u121 Z3040 121)⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,Z1541,Z2379,Z3317⟩⟩,⟨⟨⟨Z178,Z3737,Z178,Z178⟩,Z982,Z1770,(R u52 Z2657 52)⟩,⟨⟨Z489,(R Z3928 u100 100),Z489,Z489⟩,Z1215,Z2029,(R u57 Z2924 57)⟩,⟨⟨Z595,Z4018,Z595,Z595⟩,Z1399,Z2245,Z3155⟩,⟨⟨Z783,(R Z4112 u100 100),Z783,Z783⟩,Z1563,Z2411,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,Z4140,Z813,Z813⟩,Z1598,Z2442⟩,⟨⟨Z308,Z3820,Z308,Z308⟩,(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),Z2793⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,(R u57 Z1251 57),Z2117,Z2946⟩,⟨⟨Z648,Z4046,Z648,Z648⟩,(R u85 Z1493 85),Z2339,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z862 65) 85),Z1642,Z2482⟩,⟨⟨Z405,Z3879,Z405,Z405⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z2841⟩,⟨⟨Z544,Z3972,Z544,Z544⟩,Z1331,Z2192,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z700,(R Z4067 u100 100),Z700,Z700⟩,Z1521,Z2366,Z3294⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z934 u114 114),(R u101 (R u65 Z1703 65) 101),(R Z2641 u116 116)⟩,⟨⟨Z470,Z3908,Z470,Z470⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R Z2907 u116 116)⟩,⟨⟨Z564,Z3996,Z564,Z564⟩,Z1385,Z2227,Z3105⟩,⟨⟨Z757,Z4090,Z757,Z757⟩,Z1545,Z2387,Z3322⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3752,(R Z189 u100 100),(R Z189 u100 100)⟩,Z989,Z1808,(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨Z496,(R Z3932 u114 114),Z496,Z496⟩,Z1219,Z2047,(R u121 Z2930 121)⟩,⟨⟨Z602,Z4023,Z602,Z602⟩,(R u60 Z1404 60),Z2262,(R Z3181 u64 64)⟩,⟨⟨Z787,(R Z4116 u114 114),Z787,Z787⟩,Z1573,Z2415,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z818,(R Z4144 u114 114),Z818,Z818⟩,Z1605,(R Z2459 u64 64)⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,(R u21 Z1078 21),(R u101 Z1894 101),(R Z2804 u114 114)⟩,⟨⟨Z519,Z3957,Z519,Z519⟩,(R u121 Z1274 121),Z2140,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z656,Z4052,Z656,Z656⟩,Z1503,Z2345,Z3246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1652,Z2486⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u101 Z1939 101),Z2855⟩,⟨⟨Z548,Z3976,Z548,Z548⟩,(R Z1338 u92 92),Z2201,(R u57 Z3012 57)⟩,⟨⟨Z718,(R Z4071 u114 114),Z718,Z718⟩,Z1530,Z2370,Z3304⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,Z967,Z1726,(R Z2645 u116 116)⟩,⟨⟨Z475,Z3918,Z475,Z475⟩,Z1180,(R u101 Z1998 101),(R Z2911 u116 116)⟩,⟨⟨Z577,(R Z4002 u114 114),Z577,Z577⟩,(R Z1389 u92 92),(R u60 Z2233 60),(R u57 Z3117 57)⟩,⟨⟨Z773,(R Z4103 u100 100),Z773,Z773⟩,Z1550,Z2391,Z3328⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,(R Z1036 u92 92),(R Z1812 u100 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z500,Z3938,Z500,Z500⟩,Z1223,(R Z2059 u100 100),(R u121 Z2934 121)⟩,⟨⟨(R Z612 u92 92),Z4027,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u60 Z1410 60),(R u37 Z2278 37),Z3200⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,Z1583,Z2420,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,Z4152,Z822,Z822⟩,(R Z1629 u64 64),Z2465⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1901 101),Z2815⟩,⟨⟨Z529,Z3963,Z529,Z529⟩,Z1294,Z2164,(R u57 Z2954 57)⟩,⟨⟨(R Z665 u69 69),Z4056,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1511,Z2351,Z3258⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R u1 Z102 1),(R u1 Z102 1)⟩,Z903,Z1656,(R u52 Z2542 52)⟩,⟨⟨(R u65 Z449 65),Z3896,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R u52 Z2860 52)⟩,⟨⟨Z555,Z3982,Z555,Z555⟩,Z1353,Z2219,(R u121 Z3036 121)⟩,⟨⟨Z723,Z4078,Z723,Z723⟩,Z1537,Z2374,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z164,Z3725,Z164,Z164⟩,Z971,Z1756,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z481,Z3923,Z481,Z481⟩,Z1196,Z2016,(R u57 Z2918 57)⟩,⟨⟨Z590,Z4010,Z590,Z590⟩,Z1393,(R u60 Z2239 60),(R u121 Z3138 121)⟩,⟨⟨Z778,(R Z4107 u100 100),Z778,Z778⟩,Z1558,Z2401,Z3339⟩⟩,⟨⟨⟨Z288,Z3769,Z288,Z288⟩,(R (R Z1041 u92 92) u116 116),(R u52 Z1821 52),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z504,Z3943,Z504,Z504⟩,Z1227,Z2086,(R u121 Z2938 121)⟩,⟨⟨(R Z616 u92 92),Z4035,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3207⟩,⟨⟨Z797,Z4126,Z797,Z797⟩,Z1587,Z2426,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R Z4133 u114 114),Z809,Z809⟩,Z1595,Z2432⟩,⟨⟨(R Z297 u69 69),Z3810,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1064 85),(R u52 Z1837 52),Z2764⟩,⟨⟨Z509,(R Z3949 u100 100),Z509,Z509⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R Z639 u5 5),Z4041,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1482 85),Z2332,Z3227⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3610,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1636,Z2475⟩,⟨⟨Z401,Z3875,Z401,Z401⟩,(R u85 Z1107 85),(R u37 Z1913 37),Z2838⟩,⟨⟨Z541,(R Z3969 u100 100),Z541,Z541⟩,Z1312,Z2169,(R u121 Z2982 121)⟩,⟨⟨Z671,Z4063,Z671,Z671⟩,Z1518,Z2361,Z3263⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,(R u37 (R u1 Z1678 1) 37),(R u52 Z2557 52)⟩,⟨⟨Z463,Z3905,Z463,Z463⟩,(R u85 Z1159 85),(R u37 Z1972 37),Z2894⟩,⟨⟨Z560,Z3992,Z560,Z560⟩,Z1366,Z2224,(R u121 Z3041 121)⟩,⟨⟨Z751,Z4086,Z751,Z751⟩,Z1542,Z2382,Z3318⟩⟩,⟨⟨⟨Z179,Z3739,Z179,Z179⟩,Z983,Z1773,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z491,Z3929,Z491,Z491⟩,Z1216,Z2031,(R u57 Z2925 57)⟩,⟨⟨Z596,Z4019,Z596,Z596⟩,Z1400,Z2250,Z3158⟩,⟨⟨Z784,(R Z4113 u100 100),Z784,Z784⟩,Z1566,Z2412,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z814,(R Z4141 u114 114),Z814,Z814⟩,Z1599,(R Z2456 u64 64)⟩,⟨⟨Z309,Z3823,Z309,Z309⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),Z2794⟩,⟨⟨Z515,(R Z3953 u114 114),Z515,Z515⟩,(R u121 Z1265 121),Z2121,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z650,Z4048,Z650,Z650⟩,Z1496,Z2341,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z868 65) 85),Z1646,Z2483⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2842⟩,⟨⟨Z545,(R Z3973 u114 114),Z545,Z545⟩,(R Z1335 u92 92),Z2193,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z702,Z4068,Z702,Z702⟩,Z1525,Z2367,Z3298⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R u101 (R u65 Z1704 65) 101),(R Z2642 u116 116)⟩,⟨⟨Z471,Z3909,Z471,Z471⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R Z2908 u116 116)⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,Z1386,(R u60 Z2229 60),(R u57 Z3106 57)⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,Z1546,Z2388,Z3323⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3756,(R Z190 u100 100),(R Z190 u100 100)⟩,Z990,Z1809,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z497,Z3933,Z497,Z497⟩,Z1220,Z2051,(R u121 Z2931 121)⟩,⟨⟨Z604,Z4024,Z604,Z604⟩,Z1406,(R (R Z2270 u100 100) u124 124),(R Z3182 u64 64)⟩,⟨⟨Z789,Z4117,Z789,Z789⟩,Z1577,Z2416,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z819,(R Z4146 u114 114),Z819,Z819⟩,Z1606,(R Z2460 u64 64)⟩,⟨⟨Z344,Z3840,Z344,Z344⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z2806⟩,⟨⟨Z520,Z3959,Z520,Z520⟩,(R u121 Z1277 121),Z2141,(R u57 Z2951 57)⟩,⟨⟨Z657,(R Z4053 u100 100),Z657,Z657⟩,Z1504,Z2346,Z3247⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,(R Z1653 u92 92),Z2487⟩,⟨⟨(R u65 Z443 65),Z3885,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),(R u101 Z1940 101),Z2856⟩,⟨⟨Z550,Z3977,Z550,Z550⟩,Z1339,Z2214,(R u57 Z3013 57)⟩,⟨⟨Z719,Z4072,Z719,Z719⟩,Z1532,Z2371,Z3305⟩⟩,⟨⟨⟨Z152,Z3719,Z152,Z152⟩,Z968,Z1727,Z2646⟩,⟨⟨Z476,Z3919,Z476,Z476⟩,Z1182,(R u101 Z2000 101),(R u57 Z2914 57)⟩,⟨⟨Z587,Z4004,Z587,Z587⟩,(R Z1390 u92 92),(R u60 Z2235 60),(R u57 Z3118 57)⟩,⟨⟨Z774,(R Z4104 u100 100),Z774,Z774⟩,Z1551,Z2392,Z3331⟩⟩,⟨⟨⟨Z284,Z3763,Z284,Z284⟩,(R (R Z1037 u92 92) u116 116),(R Z1813 u100 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z501,Z3939,Z501,Z501⟩,Z1224,(R Z2060 u100 100),(R u121 Z2935 121)⟩,⟨⟨Z613,Z4030,Z613,Z613⟩,(R u60 Z1412 60),(R u37 Z2287 37),Z3204⟩,⟨⟨Z793,Z4123,Z793,Z793⟩,Z1584,Z2421,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z823,Z4153,Z823,Z823⟩,(R Z1631 u64 64),Z2468⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z530,Z3964,Z530,Z530⟩,Z1300,Z2165,(R u57 Z2955 57)⟩,⟨⟨(R Z666 u69 69),(R Z4057 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1512,Z2354,Z3259⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,(R u1 Z103 1),(R u1 Z103 1)⟩,Z906,(R Z1657 u92 92),(R u52 Z2544 52)⟩,⟨⟨Z455,Z3897,Z455,Z455⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z2862⟩,⟨⟨Z556,Z3984,Z556,Z556⟩,Z1362,Z2220,(R u121 Z3037 121)⟩,⟨⟨Z724,(R Z4079 u100 100),Z724,Z724⟩,Z1538,Z2375,(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z172,Z3726,Z172,Z172⟩,Z972,(R (R Z1759 u100 100) u114 114),(R u52 Z2653 52)⟩,⟨⟨Z484,Z3924,Z484,Z484⟩,Z1199,Z2022,(R u57 Z2919 57)⟩,⟨⟨Z591,Z4014,Z591,Z591⟩,Z1395,(R u60 Z2240 60),(R u121 Z3143 121)⟩,⟨⟨Z779,(R Z4108 u100 100),Z779,Z779⟩,Z1559,Z2402,Z3341⟩⟩,⟨⟨⟨Z289,Z3774,Z289,Z289⟩,(R u21 (R Z1059 u5 5) 21),Z1822,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z505,Z3944,Z505,Z505⟩,Z1228,(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨(R Z617 u92 92),Z4037,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u21 Z1452 21),(R u101 Z2317 101),Z3208⟩,⟨⟨Z805,Z4128,Z805,Z805⟩,Z1588,Z2427,Z3500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
