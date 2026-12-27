import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2512152 : Store4 := (node (node (node (node (node (lf 155653) (lf 7010591510958326464662) (lf 1892579) (lf 123156577386536)) (node (lf 1204243) (lf 9445602264933327044768) (lf 140203907735759) (lf 1204243)) (node (lf 53328528777241) (lf 15906480325) (lf 9445881521099734106334) (lf 53328528777241)) (node (lf 11879686309) (lf 9076770979996205891734) (lf 3244363) (lf 11879686309))) (node (node (lf 13221568645) (lf 16845889723) (lf 131407143297191) (lf 139650862661696)) (node (lf 10537345173) (lf 47833655336967) (lf 141303419347121) (lf 10537345173)) (node (lf 160531650748420) (lf 16040845519) (lf 3227907) (lf 160531650748420)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 3309935) (lf 16040452263))) (node (node (lf 22541666164743) (lf 1548461) (lf 62129453998121) (lf 22541666164743)) (node (lf 10256632912558071889926) (lf 963883583378350214) (lf 1859763) (lf 10256632912558071889926)) (node (lf 96218610196615) (lf 123709085573321) (lf 3211553) (lf 96218610196615)) (node (lf 106114751783081) (lf 14832738461) (lf 92369177608216) (lf 106114751783081))) (node (node (lf 110511187370119) (lf 140200686117039) (lf 16175177933) (lf 110511187370119)) (node (lf 88520954929289) (lf 745549) (lf 17248919773) (lf 88520954929289)) (node (lf 8560118005452542083208) (lf 14832836757) (lf 3178801) (lf 8560118005452542083208)) (node (lf 12685041813) (lf 140202699612375) (lf 126454307012636) (lf 12685041813)))) (node (node (node (lf 1204359) (lf 9076653869361651826838) (lf 129757943185604) (lf 105565330604086)) (node (lf 10403094675) (lf 178125984538628) (lf 140203773452463) (lf 10403094675)) (node (lf 35736342700049) (lf 6376005711) (lf 9445881518900173848766) (lf 35736342700049)) (node (lf 15906218149) (lf 14564384969) (lf 3211601) (lf 15906218149))) (node (node (lf 1105927) (lf 35738222026781) (lf 9076843046387410583718) (lf 131954818023496)) (node (lf 1253525) (lf 12027736546106405347334) (lf 8892402629997261095088) (lf 1253525)) (node (lf 1384613) (lf 62127843434569) (lf 3326211) (lf 1384613)) (node (lf 62125695688745) (lf 1567305453124927564) (lf 3219847) (lf 62125695688745))) (node (node (lf 22541666164741) (lf 35738356244535) (lf 15638257833) (lf 22541666164741)) (node (lf 100615582834823) (lf 1646665) (lf 17114783959) (lf 100615582834823)) (node (lf 127004935774343) (lf 132505178595473) (lf 3326245) (lf 127004935774343)) (node (lf 132503030849681) (lf 69825498701915) (lf 117657945423896) (lf 132503030849681))) (node (node (lf 92919001325701) (lf 1144019871287689390) (lf 1957999) (lf 92919001325701)) (node (lf 7969822190145161576596) (lf 1794255) (lf 140754267504828) (lf 7969822190145161576596)) (node (lf 483373) (lf 118761350267028) (lf 3350935) (lf 483373)) (node (lf 12684927125) (lf 1144037465621446862) (lf 1490998) (lf 12684927125)))) (node (node (node (lf 2483101701) (lf 12416639129) (lf 129757942939812) (lf 126456051843126)) (node (lf 1220629) (lf 13490495621) (lf 1974385) (lf 1220629)) (node (lf 10625612834976674545680) (lf 5302181903) (lf 17249067201) (lf 10625612834976674545680)) (node (lf 7449485359) (lf 14564270233) (lf 3195245) (lf 7449485359))) (node (node (lf 4764917767) (lf 12953559227) (lf 7584161895) (lf 131955757547606)) (node (lf 1237015) (lf 113812943986823) (lf 2056439) (lf 1237015)) (node (lf 1368103) (lf 62128917192781) (lf 3227913) (lf 1368103)) (node (lf 35737416605713) (lf 1810651) (lf 100065222246416) (lf 35737416605713))) (node (node (lf 40133852274697) (lf 69823350956079) (lf 15638012073) (lf 40133852274697)) (node (lf 118209782145159) (lf 468414498119122952) (lf 16577650871) (lf 118209782145159)) (node (lf 1384489) (lf 132506252353737) (lf 3309863) (lf 1384489)) (node (lf 132504104607917) (lf 69825364451415) (lf 139648178307096) (lf 132504104607917))) (node (node (lf 110512261177481) (lf 35738221944865) (lf 69826572574799) (lf 110512261177481)) (node (lf 119859250954395) (lf 6241787981) (lf 2089087) (lf 119859250954395)) (node (lf 3288703013) (lf 52232641372183) (lf 3293509) (lf 3288703013)) (node (lf 103366039732372) (lf 53332622934048) (lf 1835104) (lf 103366039732372)))) (node (node (node (lf 4630814725) (lf 864792845495894168) (lf 60480119693350) (lf 117660629778496)) (node (lf 10268876947) (lf 1630279) (lf 508967238281003056) (lf 10268876947)) (node (lf 123708011454609) (lf 14966989007) (lf 1157564758318907584) (lf 123708011454609)) (node (lf 11879702695) (lf 14967087323) (lf 3162479) (lf 11879702695))) (node (node (lf 13355786375) (lf 12953559197) (lf 7047274537) (lf 131956831289446)) (node (lf 47830433718279) (lf 127008023109831) (lf 2056419) (lf 47830433718279)) (node (lf 56628540203047) (lf 62127843385361) (lf 3162391) (lf 56628540203047)) (node (lf 62125695639569) (lf 15101304989) (lf 131951059927056) (lf 62125695639569))) (node (node (lf 79791760605864921497911300) (lf 106115691405495) (lf 200118431744044) (lf 79791760605864921497911300)) (node (lf 17593863946260) (lf 7969930299079227113608) (lf 17114816731) (lf 17593863946260)) (node (lf 468400752277356552) (lf 1728659) (lf 3244331) (lf 468400752277356552)) (node (lf 1499315) (lf 123710025195735) (lf 105563585773596) (lf 1499315))) (node (node (lf 113811198713999) (lf 35738154827808) (lf 13503584177088541343790) (lf 113811198713999)) (node (lf 88521223397525) (lf 14027432133) (lf 8523595838) (lf 88521223397525)) (node (lf 7315234853) (lf 51682885550102) (lf 3293511) (lf 7315234853)) (node (lf 4161200166) (lf 8302034753247350751392) (lf 100066832859176) (lf 4161200166))))) (node (node (node (node (lf 155655) (lf 9076653869361651925158) (lf 15906709701) (lf 126455112319016)) (node (lf 1543675923) (lf 9445602263833815416992) (lf 140203907735727) (lf 1543675923)) (node (lf 35736342732817) (lf 15906611405) (lf 9445881521099734106302) (lf 35736342732817)) (node (lf 12685025453) (lf 9076798002144061472918) (lf 3260747) (lf 12685025453))) (node (node (lf 11074183301) (lf 12550824091) (lf 9076870068535266394310) (lf 117661166649416)) (node (lf 10537345173) (lf 56629748359175) (lf 132507057660081) (lf 10537345173)) (node (lf 11611218085) (lf 8781650092566125265038) (lf 3252619) (lf 11611218085)) (node (lf 16040583343) (lf 1810525) (lf 3342703) (lf 16040583343))) (node (node (lf 40133852209159) (lf 1548445) (lf 7047028777) (lf 40133852209159)) (node (lf 10256777044238822162438) (lf 1035941177416278150) (lf 1728691) (lf 10256777044238822162438)) (node (lf 127005338443943) (lf 132505178595529) (lf 3326241) (lf 127005338443943)) (node (lf 132503030849705) (lf 1810589) (lf 100065759117336) (lf 132503030849705))) (node (node (lf 110512261111943) (lf 140200551866551) (lf 16175177901) (lf 110512261111943)) (node (lf 119307280507017) (lf 745551) (lf 17248788669) (lf 119307280507017)) (node (lf 8560118009301034123400) (lf 14832672917) (lf 3277117) (lf 8560118009301034123400)) (node (lf 12013838485) (lf 140202699579599) (lf 131951865233436) (lf 12013838485)))) (node (node (node (lf 9798992004) (lf 9076653868811560468630) (lf 129757943185572) (lf 109963377180726)) (node (lf 14161191059) (lf 13758963909) (lf 131407143362735) (lf 14161191059)) (node (lf 53328528744465) (lf 7449747535) (lf 9408965512754617893054) (lf 53328528744465)) (node (lf 15906349229) (lf 14564384921) (lf 3277149) (lf 15906349229))) (node (node (lf 2617319431) (lf 35738221912093) (lf 9076870068535266164902) (lf 139651399532616)) (node (lf 10537312389) (lf 12027736550504854511622) (lf 9445818464107209818288) (lf 10537312389)) (node (lf 11342749829) (lf 62128917192783) (lf 3350935) (lf 11342749829)) (node (lf 62126769446959) (lf 1567303803656044572) (lf 83572547584016) (lf 62126769446959))) (node (node (lf 40133852209157) (lf 69823350956091) (lf 132506789404841) (lf 40133852209157)) (node (lf 118207768879239) (lf 57729796874311) (lf 17114783927) (lf 118207768879239)) (node (lf 127005875364007) (lf 123709085556937) (lf 3162407) (lf 127005875364007)) (node (lf 106114751766697) (lf 53332690001999) (lf 123155503644696) (lf 106114751766697))) (node (node (lf 110512261111941) (lf 1581121) (lf 69826572574823) (lf 110512261111941)) (node (lf 7969822186296669536392) (lf 14631420108) (lf 140754267373756) (lf 7969822186296669536392)) (node (lf 163831125229612) (lf 120960373522580) (lf 3178821) (lf 163831125229612)) (node (lf 103366442500260) (lf 1843297) (lf 1572928) (lf 103366442500260)))) (node (node (node (lf 4630585349) (lf 12953526441) (lf 1892455) (lf 131953610063926)) (node (lf 15944596496403) (lf 13490495621) (lf 62129856946257) (lf 15944596496403)) (node (lf 10625756950164750401552) (lf 7449862223) (lf 17248952545) (lf 10625756950164750401552)) (node (lf 4228243495) (lf 1008925627905540248) (lf 3260781) (lf 4228243495))) (node (node (lf 4765048839) (lf 1548475) (lf 62129454243913) (lf 126458870415456)) (node (lf 30238247673875) (lf 127008023060679) (lf 2023651) (lf 30238247673875)) (node (lf 56628003282983) (lf 53331750395921) (lf 3326217) (lf 56628003282983)) (node (lf 62126769446957) (lf 14832853149) (lf 105562780467216) (lf 62126769446957))) (node (node (lf 40134926016521) (lf 69823216705591) (lf 132506789159081) (lf 40134926016521)) (node (lf 963853893275631750) (lf 468418346611163144) (lf 2089211) (lf 963853893275631750)) (node (lf 468400752277372964) (lf 132505178546321) (lf 3326247) (lf 468400752277372964)) (node (lf 106114751733905) (lf 69825364418639) (lf 1277980) (lf 106114751733905))) (node (node (lf 110512261243017) (lf 35738289143856) (lf 69826572574767) (lf 110512261243017)) (node (lf 51131384569877) (lf 7315529805) (lf 69826438225983) (lf 51131384569877)) (node (lf 4094042157) (lf 6308945990) (lf 3342661) (lf 4094042157)) (node (lf 103366442385556) (lf 53332622835744) (lf 1884262) (lf 103366442385556)))) (node (node (node (lf 2508919334607006007301) (lf 4228358203) (lf 57181517430822) (lf 123158187999296)) (node (lf 10268876947) (lf 47834058006599) (lf 508967238012370992) (lf 10268876947)) (node (lf 1008894837687255184) (lf 16040730831) (lf 3162371) (lf 1008894837687255184)) (node (lf 12819243183) (lf 16846135515) (lf 3211631) (lf 12819243183))) (node (node (lf 13355901063) (lf 1581245) (lf 57731273269289) (lf 139653412798566)) (node (lf 47832447000599) (lf 118211393151111) (lf 2056403) (lf 47832447000599)) (node (lf 10847144907794660253702) (lf 62128917192721) (lf 3277079) (lf 10847144907794660253702)) (node (lf 62126769446929) (lf 15101305037) (lf 139647641436176) (lf 62126769446929))) (node (node (lf 92918464454791) (lf 140200686117051) (lf 1974509) (lf 92918464454791)) (node (lf 13745371906056) (lf 8560226109437932765320) (lf 16846119099) (lf 13745371906056)) (node (lf 6789194545579406164104) (lf 14698602707) (lf 3260715) (lf 6789194545579406164104)) (node (lf 1532083) (lf 123710025162959) (lf 109961632350236) (lf 1532083))) (node (node (lf 44532435656713) (lf 9445602264933595545776) (lf 13503584176538181550126) (lf 44532435656713)) (node (lf 1318945) (lf 14832771277) (lf 69826371108926) (lf 1318945)) (node (lf 4094009357) (lf 9076798002144061571270) (lf 3342663) (lf 4094009357)) (node (lf 4161200150) (lf 9445746397716005191840) (lf 105564391079976) (lf 4161200150))))) (node (node (node (node (lf 141838207991812) (lf 9076653869361651925142) (lf 15637979301) (lf 131952670539816)) (node (lf 1812127763) (lf 1613893) (lf 132507191861423) (lf 1812127763)) (node (lf 53328528777233) (lf 1695823) (lf 9445881521099733975230) (lf 53328528777233)) (node (lf 15906250925) (lf 9076798001593970114710) (lf 3293515) (lf 15906250925))) (node (node (lf 13221666949) (lf 16845856923) (lf 9076870068535266394278) (lf 123158724870216)) (node (lf 10268876933) (lf 56630687883271) (lf 9445818464107210014928) (lf 10268876933)) (node (lf 11611218085) (lf 1712209) (lf 3260675) (lf 11611218085)) (node (lf 1450033) (lf 53332555816989) (lf 3252619) (lf 1450033))) (node (node (lf 40134925950983) (lf 12684992669) (lf 16175145191) (lf 40134925950983)) (node (lf 100615582834835) (lf 1035945575462789254) (lf 1126035161941164210) (lf 100615582834835)) (node (lf 100616656707719) (lf 114912858284177) (lf 3178789) (lf 100616656707719)) (node (lf 106114751783057) (lf 1826911) (lf 105563317338136) (lf 106114751783057))) (node (node (lf 84122371432581) (lf 140200551833775) (lf 1941709) (lf 84122371432581)) (node (lf 6789122479188201341064) (lf 181425459019852) (lf 15906611389) (lf 6789122479188201341064)) (node (lf 8560118009301034107016) (lf 120960776290500) (lf 3211583) (lf 8560118009301034107016)) (node (lf 12685090965) (lf 1008928926708973774) (lf 139648446742556) (lf 12685090965)))) (node (node (node (lf 872488965) (lf 12953526455) (lf 127558517031076) (lf 117659958689846)) (node (lf 14161207443) (lf 13758963909) (lf 1080995317645164718) (lf 14161207443)) (node (lf 53330676293657) (lf 6375989319) (lf 17249067249) (lf 53330676293657)) (node (lf 1433647) (lf 15101272265) (lf 3211615) (lf 1433647))) (node (node (lf 4764803079) (lf 1423171021246398492) (lf 9076870067985174806694) (lf 123159664394326)) (node (lf 1286293) (lf 118211393167559) (lf 9445818464106941382832) (lf 1286293)) (node (lf 1417381) (lf 53331750395977) (lf 3178761) (lf 1417381)) (node (lf 35737416605737) (lf 15101305051) (lf 85771570872336) (lf 35737416605737))) (node (node (lf 40134925950981) (lf 35738356211759) (lf 16175145161) (lf 40134925950981)) (node (lf 118209782161559) (lf 44535120453641) (lf 16577781975) (lf 118209782161559)) (node (lf 127005338427527) (lf 132505178579145) (lf 3211559) (lf 127005338427527)) (node (lf 132503030833321) (lf 69825498701911) (lf 126454038577176) (lf 132503030833321))) (node (node (lf 92919001391241) (lf 35738356260913) (lf 62129856897103) (lf 92919001391241)) (node (lf 7969822190145161560200) (lf 1679437) (lf 137454792966332) (lf 7969822190145161560200)) (node (lf 1433773) (lf 120960776175764) (lf 3195205) (lf 1433773)) (node (lf 103366442500244) (lf 53332689952801) (lf 1638472) (lf 103366442500244)))) (node (node (node (lf 2483200005) (lf 12953526425) (lf 61029808136231) (lf 139650191573046)) (node (lf 15944596496389) (lf 1679557) (lf 62129856716849) (lf 15944596496389)) (node (lf 106113677861009) (lf 4058707078566841466894) (lf 17248952513) (lf 106113677861009)) (node (lf 7449468967) (lf 1794139) (lf 3309933) (lf 7449468967))) (node (node (lf 10134560903) (lf 12685107357) (lf 62129454243881) (lf 131956428636256)) (node (lf 47830433718291) (lf 118210990497927) (lf 2023635) (lf 47830433718291)) (node (lf 56628540153895) (lf 62128917192777) (lf 3277077) (lf 56628540153895)) (node (lf 35737416572945) (lf 14832853149) (lf 109960827043856) (lf 35737416572945))) (node (node (lf 40134926082057) (lf 69823216672815) (lf 1080992019110232232) (lf 40134926082057)) (node (lf 1253401) (lf 468418346611146760) (lf 2056411) (lf 1253401)) (node (lf 468396903785332744) (lf 1761491) (lf 3162411) (lf 468396903785332744)) (node (lf 132504104607913) (lf 12913153249393756520526) (lf 92369446043676) (lf 132504104607913))) (node (node (lf 918828892453707908) (lf 35738289143840) (lf 69826438291503) (lf 918828892453707908)) (node (lf 2213753419977885646860) (lf 6241755205) (lf 8523726942) (lf 2213753419977885646860)) (node (lf 7315267629) (lf 6308945942) (lf 3162439) (lf 7315267629)) (node (lf 1499191) (lf 53332488618016) (lf 1966192) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 4228341787) (lf 495453140528185382) (lf 126456722931776)) (node (lf 10537312403) (lf 56630151028807) (lf 508966138500743216) (lf 10537312403)) (node (lf 1351717) (lf 14966972615) (lf 3187075) (lf 1351717)) (node (lf 16040468655) (lf 14832853147) (lf 3244399) (lf 16040468655))) (node (node (lf 13356032135) (lf 12953559213) (lf 7584161865) (lf 139654083887216)) (node (lf 47832446984211) (lf 127007486173319) (lf 2056371) (lf 47832446984211)) (node (lf 10847144912193109417990) (lf 101553310987325458780586000) (lf 3326231) (lf 10847144912193109417990)) (node (lf 91880723694654925561987088) (lf 15101304989) (lf 85772107743256) (lf 91880723694654925561987088))) (node (node (lf 110510650499207) (lf 106115691372719) (lf 16175177933) (lf 110510650499207)) (node (lf 17593863946248) (lf 8560262138234951729288) (lf 16846266589) (lf 17593863946248)) (node (lf 8560118009301034123428) (lf 14430134419) (lf 3309867) (lf 8560118009301034123428)) (node (lf 1466515) (lf 140202833862871) (lf 117658213859356) (lf 1466515))) (node (node (lf 44533509398537) (lf 9445602264933595545760) (lf 132507192058063) (lf 44533509398537)) (node (lf 18143888220177) (lf 15906513101) (lf 140204578824415) (lf 18143888220177)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 3162443) (lf 7315365933)) (node (lf 3691298838) (lf 9445746397716005126304) (lf 109962437656616) (lf 3691298838))))) (node (node (node (node (lf 1106053) (lf 9076626847213796245654) (lf 15906414757) (lf 139649252048936)) (node (lf 10134659219) (lf 178125984563269) (lf 140203773452495) (lf 10134659219)) (node (lf 53330676293661) (lf 5436465223) (lf 9445881521099197104318) (lf 53330676293661)) (node (lf 12684992677) (lf 15101272279) (lf 3342667) (lf 12684992677))) (node (node (lf 13221798021) (lf 1548349) (lf 8781695141208057757862) (lf 126457259802696)) (node (lf 10268876933) (lf 12027664488512367419398) (lf 9445818464107210014896) (lf 10268876933)) (node (lf 11342749829) (lf 53331750412361) (lf 3293443) (lf 11342749829)) (node (lf 35737416622121) (lf 53332555702301) (lf 3187075) (lf 35737416622121))) (node (node (lf 13745036271621) (lf 1564735) (lf 15638257865) (lf 13745036271621)) (node (lf 118207768879251) (lf 1035945575865442438) (lf 17114783975) (lf 118207768879251)) (node (lf 127005875314855) (lf 132506252353743) (lf 3309861) (lf 127005875314855)) (node (lf 132504104607919) (lf 53332690034775) (lf 109961363914776) (lf 132504104607919))) (node (node (lf 92918464454789) (lf 864796144299327662) (lf 1941677) (lf 92918464454789)) (node (lf 7969714099905612644488) (lf 1695949) (lf 140754267504860) (lf 7969714099905612644488)) (node (lf 385069) (lf 120960776290452) (lf 3326271) (lf 385069)) (node (lf 12416491669) (lf 1144037465621479638) (lf 1376296) (lf 12416491669)))) (node (node (node (lf 1409359877) (lf 12416639145) (lf 129757540286628) (lf 123157516910646)) (node (lf 7748434236364146507923) (lf 1646789) (lf 1144046262788145326) (lf 7748434236364146507923)) (node (lf 53330676293649) (lf 7449731143) (lf 17249067233) (lf 53330676293649)) (node (lf 4228259887) (lf 15101272217) (lf 3318163) (lf 4228259887))) (node (node (lf 2617434119) (lf 12953559227) (lf 1908841) (lf 126458199326806)) (node (lf 1220741) (lf 127007486189767) (lf 9445818463007429755056) (lf 1220741)) (node (lf 1351813) (lf 62127843418185) (lf 3211529) (lf 1351813)) (node (lf 62125695672361) (lf 15101305051) (lf 1179664) (lf 62125695672361))) (node (node (lf 22541666230281) (lf 69823350956087) (lf 16175145129) (lf 22541666230281)) (node (lf 118209782145171) (lf 468418346611163204) (lf 16577781943) (lf 118209782145171)) (node (lf 127005875298439) (lf 132506252353741) (lf 3227943) (lf 127005875298439)) (node (lf 106114751766673) (lf 69825498701903) (lf 131951596797976) (lf 106114751766673))) (node (node (lf 110511187435657) (lf 35738356162593) (lf 62129856897071) (lf 110511187435657)) (node (lf 102265051635858) (lf 5436448837) (lf 140753327849660) (lf 102265051635858)) (node (lf 12483674284) (lf 1761367) (lf 3227973) (lf 12483674284)) (node (lf 101167016476820) (lf 53332622934096) (lf 1753174) (lf 101167016476820)))) (node (node (node (lf 4630683653) (lf 12416524441) (lf 60480119693382) (lf 109964048269376)) (node (lf 1243008891726479364) (lf 1613957) (lf 508967238281003088) (lf 1243008891726479364)) (node (lf 123705863905425) (lf 14027448519) (lf 17248821441) (lf 123705863905425)) (node (lf 7449600047) (lf 6376104027) (lf 3342701) (lf 7449600047))) (node (node (lf 11208302727) (lf 12953559213) (lf 7047274569) (lf 139653010145376)) (node (lf 30238247673863) (lf 127007083520135) (lf 2023603) (lf 30238247673863)) (node (lf 56627600613383) (lf 53331750363153) (lf 3326229) (lf 56627600613383)) (node (lf 62126769446953) (lf 1843421) (lf 123154966773776) (lf 62126769446953))) (node (node (lf 79791760533807327459983364) (lf 11732696719070832541742) (lf 1941613) (lf 79791760533807327459983364)) (node (lf 13745439023113) (lf 8560262142083443769540) (lf 2056379) (lf 13745439023113)) (node (lf 468400752277372936) (lf 1794259) (lf 3195179) (lf 468400752277372936)) (node (lf 132503030800529) (lf 12913288357382577635406) (lf 100066027552796) (lf 132503030800529))) (node (node (lf 113809185431687) (lf 35738289045536) (lf 13503521126143398363182) (lf 113809185431687)) (node (lf 3394471141484863324172) (lf 7315628109) (lf 8523726910) (lf 3394471141484863324172)) (node (lf 4094009381) (lf 5839044630) (lf 3227975) (lf 4094009381)) (node (lf 34638307581975) (lf 9445746397716005191888) (lf 2080894) (lf 34638307581975)))) (node (node (node (lf 11074084997) (lf 12819341499) (lf 128108608413863) (lf 131954281152576)) (node (lf 1220755) (lf 56630687899719) (lf 141303419347177) (lf 1220755)) (node (lf 24741763391493) (lf 16040714439) (lf 3195139) (lf 24741763391493)) (node (lf 12819226791) (lf 16846119067) (lf 3285391) (lf 12819226791))) (node (node (lf 1122313) (lf 12953559197) (lf 7584161833) (lf 1122313)) (node (lf 47832446984199) (lf 127008023044231) (lf 1859795) (lf 47832446984199)) (node (lf 100617059377319) (lf 101553901283135817486237712) (lf 3178785) (lf 100617059377319)) (node (lf 91882494582086001678942224) (lf 1810637) (lf 1245208) (lf 91882494582086001678942224))) (node (node (lf 92919001325703) (lf 140200686117047) (lf 16175177901) (lf 92919001325703)) (node (lf 17593863929864) (lf 8560262142083443753096) (lf 16846266557) (lf 17593863929864)) (node (lf 8560081976655523119240) (lf 14161584277) (lf 3326251) (lf 8560081976655523119240)) (node (lf 12282388627) (lf 140202833862863) (lf 123155772080156) (lf 12282388627))) (node (node (lf 7674638247921714299016) (lf 9445602264933595480224) (lf 132507192058031) (lf 7674638247921714299016)) (node (lf 35736342732825) (lf 14832738501) (lf 140204578824383) (lf 35736342732825)) (node (lf 7315234829) (lf 9076798002144061571222) (lf 3195211) (lf 7315234829)) (node (lf 34088551759894) (lf 9445746396616225063072) (lf 117659019165736) (lf 34088551759894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184a31fc29f06e5 0x822320c6110862 0xbaa100c201096e 0x764102420987c2) (w 0x96c130816e8c87 0x13241f1837a84b7 0x12dc260842484c3 0x191e05d80d88c8b)) (q (w 0x7c2324c46b09ed 0x192e261835f0252 0xbac03a807700fd 0x12d425d850080eb) (w 0x1fe22d84e680ef 0x3be07c808901dd 0x3e627384bb06cd 0xe0a326c4d309cd))) (q (q (w 0xda21bec37d096a 0x17ea1c1c0af0522 0x13aa327c217042a 0xd9a328c4d30a22) (w 0x116c32646538152 0x195e310861f0cab 0x195630286550c0d 0x164a32cc5a90afd)) (q (w 0x134c27545938b3e 0x197611d86508cb7 0x13aa32fc5c50ba2 0x198628784d30482) (w 0xfca331c4310935 0x84c2e24665879a 0xd92333c64f0b82 0x134c27446698516)))) (q (q (q (w 0x19b612784f88cd7 0x5ba32dc50f0cb5 0x12dc0f6466f8246 0x19ce0e5816e8ce3) (w 0xa0a145c28b06d9 0x115c276467583aa 0x116c27746778746 0x19ee25e84e88cf3)) (q (w 0x1612006c00d01e9 0x5ac172855d0b1e 0x19f60a2820681eb 0x19fe04f81dd03d9) (w 0x13aa188c31106e5 0x14ac2af46818476 0xd541b3455f82d6 0x1a1626582048d07))) (q (q (w 0x8ec091825b04f5 0x1a2612184ea8d0f 0xd9a345c4d702dd 0x8442fc468d8786) (w 0x14ac29e468f842e 0x6060c0816e8a7b 0x7b2348c24f04ed 0x4fc10046938486)) (q (w 0x98e131816e8403 0xa3c0f884c306d5 0xeec1fb46958252 0x15762ae816a8777) (w 0x2a1dec3bd0d11 0x81a344c0cb018e 0x764349469789a2 0x324062800a8d27))))) (q (q (q (q (w 0xae415786228193 0xa2e1e0828a8d33 0x7e234dc0fb04f1 0xa3c206469d849e) (w 0x136e26d84c48d3f 0x5ba350c4d30a01 0xdca351c2330482 0x119420446a5879a)) (q (w 0x8d4122816e8d4f 0x14a62958528846b 0x13e2295c1dd011d 0xcd41fa46a9848e) (w 0x1ab605d83788d57 0x55a357c1a504f1 0x2c406e46b18882 0x1ad619d83f28d67))) (q (q (w 0x1235bc32507e9 0x9ea290c5230a42 0x372291c19f0332 0xd6c26d46b9809e) (w 0x1aee2af85a289b7 0x147a35ec0b101b1 0x11dc002859b0b52 0x1b0619284a88d7f)) (q (w 0x5ba361c1d903d5 0x110416946c58286 0x1b2602a86c7866a 0x5aa365c335059d) (w 0x15416845598ab2 0x16062c082e48d9b 0x7b2367c22f02dd 0x119c2054187830e)))) (q (q (q (w 0x43408085d88da3 0x147428d80048da7 0x147605883788a37 0x140a36ac0b701b9) (w 0x2ec30946d789a6 0x11dc12586ba8db3 0x1aee27a84f9032e 0x103236dc04b01bd)) (q (w 0xa5c1b646dd852e 0x17fc1e686068dbf 0x1b8e0db85e28dc3 0x1312372c35506fd) (w 0x1632111c2250446 0xf5c112c2e50cb2 0x163619a85f487af 0xdb232cc2370d9d))) (q (q (w 0x115c24c46cf850a 0x1ba61aa83688dcf 0x55a358c0550d61 0x11ac27a46eb80aa) (w 0x96412e816e8ddb 0x1bbe1ed837a84b3 0x1344067835d0701 0x15b62d4856c8de3)) (q (w 0x1bce01d803d040d 0x109237ac31f091d 0x7c0f746f78802 0x103a00fc0a501da) (w 0x11a427a46f983d2 0x1bf61c386e48df7 0x1bfe22184390c4d 0xdda380c45b09d1)))))) (q (q (q (q (q (w 0x66c0c04703853e 0x1c1601c84288303 0x7b40f981db0301 0x2a41b441818506) (w 0x1c2626081ea8e0f 0x7ba385c28505a9 0xd54383470d8982 0x14a629480048e1f)) (q (w 0x100422284cd0851 0x1c4e02982d48e23 0x9a238ac25d0cb1 0x9941314269843e) (w 0x1c5e09781ee84c7 0x140c38cc1a10405 0x99626584d304ca 0x764321819f040d))) (q (q (w 0x12c426b816f0e37 0x1c7e14c83728e3b 0x9a6321871b04d1 0x12620c3c18703dd) (w 0x98c321472188d6 0x76413481ec8e47 0x1c8e265872284d3 0x1c962d581b90b9d)) (q (w 0x1a8a393c29f05a1 0x16d2132c1d904ca 0xd9a394c6290372 0x1004211472b876e) (w 0x8601083688e5b 0x1cbe221843f0c51 0x1cc627384b9081d 0x60611d818104f9)))) (q (q (q (w 0x141e28384b10a11 0xc42284c38b0e1d 0x149c002431187a6 0x147e28f80048a4f) (w 0x5aa002c5250009 0x155c0b545258aaa 0x5ae2ad816a8aab 0xb922abc57d05c9)) (q (w 0x160c172455b8afe 0x15fe2c282e48afb 0x14e2172c58705c9 0x169c2a545398b4e) (w 0x15d62d385748a97 0x14922c1c5a70b31 0x169c2ab45258b4e 0x16162d485908aaf))) (q (q (w 0x155228fc5a90a3d 0x16a42ad45558b52 0x14c62d285308ab7 0x15ba2a7c5a50a9d) (w 0x16942bb456f8b4a 0x162cf80048aef 0x15f20b5c59f02d5 0x163c2b8457d8b3e)) (q (w 0x15e62c785788ae3 0x15fa293c58f0a4d 0x15a42b3457f8b1e 0x15262b485488acf) (w 0x14ca2a9c5690aa5 0x15a429b45338ad2 0x150e2b485428a6f 0x1d22b4c2130d0d))))) (q (q (q (q (w 0x133c2144007800e 0x1a122c3c14700eb 0x68c133458f84c6 0x99e26986a10a0a) (w 0x7642c8c12703dd 0x167e0a2800a8b33 0x13da2d2c34707ed 0x169e25c842d08d2)) (q (w 0x7aa2d4c10d0d55 0xcd416a40238046 0x13ac0c2868a8d0b 0x134c282418589de) (w 0x73c0e2816e8d0f 0x1a2e0598520839f 0xb92387c3c909f1 0x37a399c32b0662))) (q (q (w 0x14ec0614735812a 0x19dc24e40c3800a 0x159412b467787ea 0x6dc13c47378aaa) (w 0x1cee28885f68e73 0x16562bf859508b1 0x7ea39ec0410a51 0xf241f8473f8166)) (q (w 0x1d0e09e81528e83 0x1b0a3a2c66b0bed 0x4342f54747841a 0x1d2e01f81588e93) (w 0x158a3a6c4d709d5 0x14d20b5c22d02d6 0xe943a04535800a 0x1d3e11582788e83)))) (q (q (q (w 0x106a3a8c0af0015 0xac416c4753826a 0xf0c05683668eab 0x1d6618184ea8eaf) (w 0x149a334c3bf0cd1 0x1444343475b8126 0x1d7e08085d28ebb 0x1a2a3b0c20d0409)) (q (w 0x25c06d468b816e 0x1d9602a80dc8ec7 0x10623b3c4c90a15 0x13da3b4c46f0266) (w 0x17d23b5c18f0322 0x64427d476d8a2a 0x1444335418f831e 0x1dc604880de8edf))) (q (q (w 0x8623b9c55b0b11 0x1dd60f981f103b2 0x158219fc773067d 0xacc1bd47738a4a) (w 0xab417542b3899a 0x76410681ec855b 0x1de628686a08eef 0x2a3bdc3370c2d)) (q (w 0x25a3bec0d1019e 0xc420d40978a6a 0xc3418984168a6b 0x1dfe11d87768627) (w 0x160229ac02f0a69 0x8ec3614781864e 0x14543094783841a 0x24c1d547858c12))))))) (q (q (q (q (q (q (w 0x16042be85210b16 0x7c425e84ea8f0f 0x1e2e12584f88f13 0x1e3628685110c3d) (w 0x1e3431085150c79 0x1e3e28685f48f1b 0xb4a3c8c35506d5 0xc2c27a479380aa)) (q (w 0x1d823cac3cf07e6 0x20c04b476183b2 0x9e013800a8f2f 0x1b523ccc05501bd) (w 0x540aa479b8082 0x1e7e26887608f3b 0xdaa3d0c1c702dd 0xe123d1c355015a))) (q (q (w 0xf3c27c47a5807a 0x1ea61e185d28f4f 0x1eae12084630cd5 0x16b23d6c30305d5) (w 0x6b42ae47af8786 0x94413b47b1834e 0x11fc0a584248f67 0x83412e827a8f6b)) (q (w 0xad406883808f6f 0x98c28247b989a2 0x134c28687ab0f77 0x1ef61aa83848f57) (w 0x13b23dfc78b01e9 0x2b43bb47c189ae 0x4d40aa47c38472 0xe241aa82b28f8b)))) (q (q (q (w 0x1f1e26b84e88567 0x5bc351846309d1 0x1f2e14282d08f93 0x1f361e783c90afd) (w 0xf261e783c90b01 0x1e823e7c3a307e1 0xcdc1f941d183a2 0x1f4625e81ee8f43)) (q (w 0x1f4e05882990709 0x1d423eac3550705 0x93c0fd4751813e 0x1f6604f83688faf) (w 0x1232011c02303d9 0xd74005448d8346 0x11841df864c8fb7 0xd8e1b181f08fbb))) (q (q (w 0xfca3efc04301b9 0xfc0af43138626 0xc2c18384168fc3 0x6c413c430b8626) (w 0xc4e09f82028363 0xbaa3f1c3e106f5 0x14ec06047e5875a 0x42c3d04005800a)) (q (w 0x1f9e05f813a8f43 0x2a3f4c24f04e9 0x132c36b47eb80c2 0x1fbe28984e68fdb) (w 0x1c123f8c3b706d9 0x2c41ba4037806e 0x1fce28886d68e0b 0x105a3fac33507e5))))) (q (q (q (q (w 0x9f214ec46d053a 0x10dc30147f784b6 0xd407647f98bfa 0x119c27647fb81d2) (w 0x1ffe21887208ffb 0x4b4205480188ae 0x10f4302480388be 0x201e200840a900b)) (q (w 0xe0238cc1a30e31 0xa3c1b6480986aa 0x8fc1e186509017 0x11a40d28498901b) (w 0x204605d8374901f 0x204e05a80b90a51 0xc5240ac2e506ea 0xc46238829b0622))) (q (q (w 0xd9218ac35506c9 0x202a40bc38d051e 0xe1c3414819871a 0x20761db84ee9037) (w 0x19d240fc0bb06ed 0x100426246758426 0xd9401283669043 0x7b40ee80269047)) (q (w 0x43406c482583e6 0x194e1c78652904f 0x131c24382af0845 0x20a609481f2855f) (w 0x110c168482b842e 0x20be2668380905b 0xda2418c40706d5 0xf0c2764833851e)))) (q (q (q (w 0x134c11e84e8906b 0xc741c044e988ce 0xbfc1b4483786fe 0xae4130436986ce) (w 0x20e60da827684c3 0x20ee1bd803b06fd 0x141241ec45b0815 0x1022246c501091a)) (q (w 0xe24334483f851e 0x4c40ff484186aa 0xe2c051868c9087 0x12ec275484586aa) (w 0x212607f8274908f 0x202a425c04f01bd 0xd74047480b8152 0x23e063809903ba))) (q (q (w 0x20ca3e3c45b0f8d 0x1004206484d86b2 0x214628b8680909f 0x2a429c24f04e5) (w 0x12ec27348559076 0xbe417e836510af 0x6ec19c849a85f3 0x21661ad883a85fb)) (q (w 0x1c0242dc1b70935 0x102242ec4d30486 0x129a42fc28f0802 0x41c13a4861890a) (w 0x2196161837a90c7 0x1a0a405c3911015 0xc52341c0a90716 0xd6c1bf4315851e)))))) (q (q (q (q (q (w 0x21a625f840890cf 0x127204dc09b1099 0x19e2426c4ed08ae 0x1344105486b8a26) (w 0x116c28684e690db 0xedc1b2486f89a6 0xedc287864c90e3 0x21ce0a382068c9b)) (q (w 0x1b9243ac0a903dd 0x7640f746e589a2 0x4a404c81ee90ef 0x21e610781ec8133) (w 0x21ee107812910ed 0xdf41bf82bf0fb5 0x76c0f547db899a 0x704339487d8252))) (q (q (w 0x21fe26782028ce7 0xb7c18f8039058d 0x131c21142c785ae 0x220e12185d89103) (w 0xa722c3c4010b0d 0x4342df429d8866 0x5bc11a87c08867 0xd6404f852a8f83)) (q (w 0xd041a582ea8a57 0x12ec37c84ec8697 0x10f431c46f9897e 0x98c3f64885886e) (w 0x62c10f816e8fdb 0x1f8a443c4eb09ce 0x161a3f1c4c906b6 0xc1c15445878892)))) (q (q (q (w 0x222e1e683749113 0x19f22c8c0af0b21 0xe243ea467d81a2 0x223607f80d88fab) (w 0x167237bc14b0ded 0xedc341459d8aee 0x224626181ee911f 0x20ca449c12d0da1)) (q (w 0x13b244ac3550712 0x9e41d18457044e 0xcec08783f5093a 0xf1428341bb8376) (w 0x8dc12d489788d2 0x84c117887c9133 0x227607e80de9137 0x1caa44fc28f06d5))) (q (q (w 0x211e1c783b7108e 0xeaa450c31907fd 0x133c37b48a385e2 0xd541c3872a8def) (w 0x13a628884e8914b 0x26a18ac3890629 0x83c2cc409b8722 0xbe617d82f88b33)) (q (w 0x217217dc4d10cf9 0x85c04c467d8a1a 0x195e3c686568133 0x1eaa2b4c5110ad1) (w 0x12c42d347ab8996 0xc461e983108b4f 0xf4e1f382e907d1 0xf9e21384b30855))))) (q (q (q (q (w 0xc4204cc1dd0131 0x48c3c143118652 0x109e04a875a87d3 0x13bc3c484bb1061) (w 0x90c1e1842b89d6 0x1bfc3fc475b815a 0x1e2628786a08f07 0xdda180c30109dd)) (q (w 0x7e23fcc29f016a 0x64420c485d8436 0x22a602f800a914f 0x36a455c29f082d) (w 0x90427748ad8176 0x2f40fe48af88c6 0x22ce0ca847a9163 0x7ca0b8c1710241))) (q (q (w 0x85405481270476 0x22de1e685f6916b 0x1fd42fa48b98bde 0x5bc0a0815a9177) (w 0x774005805f0ce6 0x7cc0f78237045e 0x4a445a82150152 0x16bc08285d280bf)) (q (w 0xcec19b8628846f 0x228645083fa916b 0x165245ec38710e1 0x22fe24b849b02ea) (w 0x6c243cc1d910f1 0xf4427a41098212 0xf462bd82a88363 0xfc2460c4bf06d5)))) (q (q (q (w 0xf92461c3f305e2 0x154409d48c58732 0x15f42c548c78a4e 0x1afa451c8a31193) (w 0x18fc352830f0542 0x51c22484248d7f 0x69436048cb8802 0x16428d852c8d83)) (q (w 0x233619a849a8a5b 0x9d413c82490f61 0x1344067837e919f 0xbfc180437f86ba) (w 0x1ae035800a8603 0x1b9207ec0fd0ba5 0x83c36146e5819a 0x234e15f842891a3))) (q (q (w 0x23561e583c70b01 0x1c5a0c8c19108ed 0x142a052c0a50422 0x133c439471784c6) (w 0x235e1c8836c90e7 0x1642148c291014e 0x133c4654591841e 0x22b602a88ac9197)) (q (w 0xaa246cc6f30859 0xf9a2bbc5810aee 0x14a41e845818532 0x82c14c851c87a3) (w 0x7f228ec4cf085a 0x2f41ba48db8176 0x1fce26387f2817b 0x2a46ec05302ad)))))))) (q (q (q (q (q (q (q (w 0x1f5a012c0250112 0xd5445e40898176 0xedc1aa8822917b 0x238609a869c91bf) (w 0x238e12380b10415 0x7aa472c10d04ed 0x1540ac48e7896e 0x1ab61e686ac91d3)) (q (w 0xa22475c0b301b1 0xfd2476c5290ae6 0x23be19682d505ea 0xdca478c24b09ed) (w 0x13c19e48f3860e 0x23de02a82d491eb 0x23e624d8175092d 0x1572298c5310ab1))) (q (q (w 0xac0fe48fb8356 0xc34167402b8176 0x92c2ae48fd8612 0x2ac36f48ff84a2) (w 0x1b7e08383f48157 0x10660c981970831 0x23fa41cc10f1071 0x143c34349018456)) (q (w 0x14a415283769207 0x6dc2fa42a59026 0x241e1cb8786920b 0x1792441c23b1105) (w 0x19e403f824309a6 0x5540b881569213 0x242e0bb815882e3 0x1a4a0ffc41503fd)))) (q (q (q (w 0xa02349c0a10422 0x10a2140c2831132 0x1aa413e4899829e 0x81612c8204921b) (w 0x5623cec00f0f39 0xef200ac00f002a 0x134c30785d70a1e 0x160188004877b)) (q (w 0x1042487c2f708b1 0x9d2488c45b089a 0x6b43a749138452 0x39610a80e48e9f) (w 0x186a48ac4d505d5 0x1d7248bc5130a2a 0x18da12fc4cb04be 0x1d762f585110a2e))) (q (q (w 0x22e448cc5110bd5 0xa8402282d09237 0x247609a841c808b 0x1022480c90104ed) (w 0x1114204491f8972 0x6400981549243 0x1272491c8b10a52 0x10044904925836e)) (q (w 0x1d0e0bb87429243 0x125c23d81a90939 0x24a60fb8152924f 0x1c5a495c24d0ab9) (w 0x132c3dd47178e32 0x72c32c87f68f77 0x19ca0e0c2810382 0x7cc0f6856903b6))))) (q (q (q (q (w 0x14440e041cb8476 0xa0613288788383 0x7b425b81db04cd 0x112442742678502) (w 0x113c22d84108503 0x1fde23282ea8ad3 0x1c5e26984cb0e2d 0x75e0eb845302c5)) (q (w 0xc4a140c1290501 0x7340b7431384c6 0x97c2f541cd8386 0x213e09488d084bf) (w 0xf92414c2431051 0xf9634386d70642 0x1b5e2fc86930ba9 0x21ca237c46f0935))) (q (q (w 0x6ac13b487383b2 0x64c09d48d1849a 0x24be3bf860e925b 0x80612382010d45) (w 0xff6289834707f9 0x1262498c5870be5 0x116c48f493388e6 0xb3a48fc07f089e)) (q (w 0x81413442f185e2 0x1b420c3c1d9030e 0x1c40eb4125824a 0x75e23f842480e3) (w 0x70c102c4850955 0x1fa0e1c6a309ca 0x113c20544e58a26 0x119c0b7493588b6)))) (q (q (q (w 0x1c24368816e926f 0x5940cc86a310fa 0x1a4454416182c2 0x586094816080d3) (w 0x7b40f981db0cdd 0x113c034816082cb 0x100449a40698132 0x58c0cf85068cdf)) (q (w 0x8cc35181cd0906 0x24ca0cfc21704ce 0x11a41f342678356 0x1b46379800a8907) (w 0x120a43ec0c5040d 0x92449544838532 0x24ce0cd81849257 0x1414274c4e904b5))) (q (q (w 0x140c19086869273 0x42c35c450389a6 0x24ee085884a8d73 0xa4e149812f0819) (w 0xa341758343095d 0x24f620484d503a2 0x179a49fc72f0bf9 0x24f24a0c5f5087e)) (q (w 0x116c38087c70972 0x181c21f863c927b 0x1fce24487f29287 0x1944343839907c9) (w 0x10921ccc4c709d2 0x10fc2e743e58912 0x4a433746878b82 0x19cc362815c8cdf)))))) (q (q (q (q (q (w 0x100444d8129024a 0x180c21f86388ce7 0x8f412d87f29137 0x13c44e423d8cb2) (w 0x96e226893c809f 0x17a21f4c3e904b1 0x1f1c0e847f38176 0x5bc36283e4913b)) (q (w 0xa3435343e5898e 0x1a9e0a7800a851b 0x1ed2231c46302dd 0x133c27687c10972) (w 0x6840cc84a6927b 0x68607f85de8333 0xed626a83b509d9 0x201a241c1310905))) (q (q (w 0x12243f644a7888a 0x13bc26b89368913 0x126a11ac23509d6 0xaf421444f389e6) (w 0x16460ec85908fdb 0x292372c38b0dc9 0xe1c46f40a583b2 0x21ce1078872900f)) (q (w 0x1ed20e5c2130395 0x85c03447b5899e 0x5b60b6871680d3 0x229a339c4490ce5) (w 0xc2447941398272 0x13b426188308613 0xf0c38bc1ed097a 0x20c612180ad03e6)))) (q (q (q (w 0x118a339c2130ce5 0x118e27584ef09ae 0x1292453c1291269 0x12f410542c7858e) (w 0x5f424c48df8962 0x16762ce8476926b 0x1a8a3acc7590cd5 0x122632d86610912)) (q (w 0x198635181230d85 0x24de083810d0b79 0x251606e803f05b5 0x3724a3c1350c71) (w 0x1a8c0b249498056 0x10c421c860482cb 0x181c21c863a9297 0x1cbc402893e929b))) (q (q (w 0x7e424184fa8e5f 0x120e12783cd0d4a 0x13ea402c4b103ad 0x1304234820b048e) (w 0xa64058842907ce 0xf3426786a506ea 0x1a940028374927f 0x12ba002c3cd0906)) (q (w 0x12be13c81a50d6e 0x1ade351874d02dd 0x13aa3a6c0ff0c8d 0x10c42fa494f8972) (w 0x18a4218862692a3 0x1d04183833e92a7 0xdca4aac8c307e6 0xbaa444c5791112))))) (q (q (q (q (w 0x1a324abc3b1077e 0x194204ec09d06b2 0x7140c2423d847a 0xb34352418584fe) (w 0x19460a5816e838b 0x1eca249c49309e9 0x143431b468d834e 0x111c34f47b38a26)) (q (w 0xedc0c249598802 0x24cc141495b8a2e 0x66c0b7427d84fa 0xa0e19388148337) (w 0x3fc44688e304e9 0x37c0d287e091c7 0x6cc47f47e184f2 0x100409586dc9267))) (q (q (w 0x8ac47d82768257 0x82c47182470452 0x23ee44680b101fe 0x2576114822b0ab9) (w 0x24ce13a893304f1 0x9c611382711099 0x13dc2348581103d 0x20422c0c0bb1086)) (q (w 0xcc1bc4843879a 0xbaa019c0bf03fa 0xa542148425063e 0x135c26a836b0d8a) (w 0x112420084b10976 0x12f437d851c909b 0x161a28ec6a90972 0xa5417546a98e3e)))) (q (q (q (w 0x8d60a582348df7 0x1afa4afc10d04e9 0x20540d8870f04a2 0xa2235fc3cd064e) (w 0xe4c36749618ad6 0xb2402a84410d0a 0x1b3e05c87de8883 0x1f7e49981b71201)) (q (w 0x1b9a480c24b0f61 0x1d043c046e7832e 0x24923c0c8c307e6 0x139c1ff8457064a) (w 0x23760dc88dc92c7 0xf0c27582350a39 0x20ca11ac3cd0ba6 0x116c147844d10d2))) (q (q (w 0xec41ab83648a3b 0x16ec1a484aa90d3 0x259e080864692cb 0x25a6269823b0e01) (w 0x25ae0ea821304f5 0x1a4b6c363081d 0x2a40c040078072 0x135437d4181842a)) (q (w 0xd9248fc07f123e 0xc84255496f8976 0x8121fec34707fa 0x746118865903a2) (w 0x129422287270c75 0xa1437d8347090a 0x12ec40b862b06d6 0x3fc22180550ee2))))))) (q (q (q (q (q (q (w 0x19542e8862b0d6e 0x22bc24889090cae 0x8ec26a845b10de 0x12ec40b865310d6) (w 0x118a102c3b700fe 0x21840b742318cb2 0x12e426b8125039a 0xb121a3c44f08b6)) (q (w 0xb9c03c8323000e 0xd1c48f400785d2 0xb161c8866880f3 0xb9e1db83570ca5) (w 0x2142191c13511b5 0x1dc3294347876e 0xf7c1c783f70636 0x53415e842c80ef))) (q (q (w 0x22144a9414d8916 0x4a425e81ea857b 0xc6e11d82130d02 0xd061c6834107ed) (w 0x1de173807705d5 0xb9e32683df0fed 0x1bec3fb885710e1 0x24406d43df876e)) (q (w 0x122e45786b688c7 0xfd232bc95d119d 0x1ade1968669874e 0x195c12681a704ed) (w 0x195e04a8812834f 0x244a393c1070ba5 0xd643f5424b8496 0x17aa073c36701ce)))) (q (q (q (w 0x1fae2fb877192d2 0x39e1c8829101cd 0x24ea3afc75f0b7d 0x255435646578cae) (w 0x1ab605d83cd0d72 0x20e413c841912b9 0x41c2bf833f036a 0xc3c2ce82a88833)) (q (w 0x7e43528415032a 0x222c12780bf09f6 0x8ac08440bf879a 0x1d043ca833f01ea) (w 0xf343c583f31186 0x7e611d86788213 0xdac25583490df5 0x17142d980a90392))) (q (q (w 0x16ca187c6d3020a 0x12940e4844d0ef6 0xc3c1f983250956 0x7e43ad848b1106) (w 0x12ec26a84f508d2 0xf3422d807f0cf2 0x7444ab41c98fd6 0x11a444e84aa83a3)) (q (w 0x17ac22d81d109ea 0x7241d183ef064a 0x12aa0e4c7eb079a 0xfcc13c8325034a) (w 0x1cc40f4836a83a3 0x6940da8964861f 0xc3c37d848504f2 0x19542458909020e))))) (q (q (q (q (w 0x12ec437845b0922 0x19e4113807f09aa 0x11a439381d080ff 0x1fc3ad83cd09ea) (w 0x1fe22d8679044e 0x12ac17584810bed 0x9e41fa81a5064a 0x116c3d48107044e)) (q (w 0x1fc1d183bf0762 0xfc20dac45b0e8a 0xe8c0da83cd0e4e 0x17c40e4807f0786) (w 0x6d611d85ea80ff 0x17a208ac1150309 0x8342df85d312ce 0xdac1478392830b))) (q (q (w 0x4142d541c986ce 0x1c7c16c41d18b7a 0x12961c8806f0917 0x178a2cec75b0ba5) (w 0x65c24c46558eb6 0x1c7e2ca80f50d73 0x230c3ef87410afd 0x5ac2a887428e63)) (q (w 0x1a941ba80311112 0x1d1603f85f48e87 0x11a448e837103f9 0xb623bdc1350a0e) (w 0xa3c1c887df80de 0x16bc2f6875f063a 0xc94082836f118a 0xcd41d183c507de)))) (q (q (q (w 0xc761d183c507de 0x13a413f880f0a0d 0xf0c3358457063a 0x174c07d84d309d6) (w 0xc7626984eb0786 0xe64274877b0be5 0x1eec1e2836f0bd2 0x19ac23383f1078a)) (q (w 0x10fc26984eb0746 0x17ac0da85e70e8a 0x1d1421f831c8733 0x17ac1cc81b50bce) (w 0xe6619a870a863b 0x129218ec31d0bed 0x141e30b84a5851e 0x1c2e147839106c9))) (q (q (w 0x91c08a85b9116a 0xe8c27584bb09f2 0x3722dcc3f107e6 0x1e64048877f0db2) (w 0x24ea36cc62900aa 0x1dfc3ca833f0122 0x184c1f988c30e82 0x80a356c3cd0d5a)) (q (w 0x133c12c809f0d4e 0x1b6416486ac8ef7 0x16e42e7875b0bc6 0xc740da85e7079a) (w 0x4542da45b980fe 0x45627584bb0e16 0x243413d81cf0235 0x1d6c0e48091030a)))))) (q (q (q (q (q (w 0x135c27c8247022a 0x1ad41d184eb0976 0xdbc2dc87f507e2 0x4560da831d079a) (w 0x6020c2c96f09d5 0x534175418181f6 0x1d6c3af41c98016 0x4562f581150302)) (q (w 0x230c3a087950afd 0x9e413a81ad11fe 0x1ce42f34181879a 0x73e3a28227022a) (w 0x4540e781070b39 0x126444b83f0839f 0x19ac27584570746 0x9dc12385f709a6))) (q (q (w 0x134c2fb431d836e 0xc7408387a909d6 0x1d140e781150bce 0x10041578956863b) (w 0x1cbc269889b09d6 0xc7421789431296 0x1d0a03fc1cf00fe 0xcac24987310ffe)) (q (w 0x1fd413b83f3049e 0x1e2c0db87390d1a 0x17ca18ec3cd087e 0x11ac33685e9046a) (w 0xc7408383cd09ea 0x73c3a2807f0bce 0x24aa03fc5f1022a 0x45613c82750366)))) (q (q (q (w 0x7160e287351029 0x424128818f11c9 0xfcc3ca81c50213 0x181c37087411186) (w 0x41c1b784910a1a 0x257437384ec831f 0x41c13c88e5044e 0x25400680de839f)) (q (w 0x8d61988668801b 0xfac03f85150bd5 0xeae46483aa863b 0xb944458657067d) (w 0x230c1f98795038a 0x7161e681010e82 0x17d2073c70501cd 0x144445c433f863a))) (q (q (w 0x16761b7891a8927 0x173a2dac36f0925 0x14a20e2c78d038a 0xfba019c0bd0066) (w 0x1cd22dcc331074e 0x24c39e46578092 0x195c40980d901ba 0x1ab6080823505ca)) (q (w 0x1ab42e246b58ba2 0x1ab63c686b50a22 0x1ad61e683cb078e 0x1b661b7850d1171) (w 0x8ac34687410f7d 0x41c1e681810f2a 0x540d686ba8303 0x1e543cc86bf0c7e))))) (q (q (q (q (w 0xdd405a810d07e6 0x41c46146bf879a 0x18424546e7879a 0x12942dd40618016) (w 0x141c2d9448b8c56 0xdd40188576894b 0x122c283c6ed06e6 0xcec19584a50a22)) (q (w 0xe9419285f50fea 0xa22245c3f107e6 0xcd436382cf009a 0x11ec0b38594894b) (w 0x166c252829f124e 0x22fc2ab855b0ad6 0x246428c4577866a 0x122e24583eb0b6a))) (q (q (w 0x141c1f883a50d59 0x7141d283350656 0x141e24583f107e6 0x24c02082a507a1) (w 0x204c1bb80d901ba 0xf4617282a58cae 0x122e24586b50a0d 0x22ea283c73b0bd5)) (q (w 0x85441845b3863a 0x1782356c5db0b6b 0xb5c1b684470146 0x1ab6356828f0722) (w 0x171c05d87c30c15 0x1d2c16d46b58bb6 0xa3c4ac8447023a 0x4f4024815685b7)))) (q (q (q (w 0xb6c2e680bb1026 0x15442bd86ad0d6a 0x1bb424a88890552 0xa6401885b30bea) (w 0x6c41b98375032e 0x1e5428c88a30e1e 0xe8c192850709e2 0xc7424583f107e6)) (q (w 0x16741f5807f0bce 0x230a154c3eb00fe 0x28c1b6431d8b3a 0x1fc18e82a88917) (w 0x138440542a987d6 0x226c14784010812 0x187218ec42f0e5e 0x145422d861710be))) (q (q (w 0x764106877a892b 0x210c30945078eee 0x8ec14988930a0e 0x226c18e84010d0e) (w 0x1e3424a872f0c3e 0x10bc21f84390886 0xfac03f85e70552 0xa6e14d83728553)) (q (w 0xfbc2dc83a50aee 0x16d42f24507866a 0x7dc27c45078a0e 0xcc02686851246) (w 0xce188837505ca 0x1a1401f80a901c9 0x304000828901cb 0xdd405880330003))))))))) (q (q (q (q (q (q (q (q (w 0x15ac29d84a50542 0x16e41d285570afa 0xcd41f780d501f6 0x6bc0ab40338622) (w 0x6be28f8555009a 0x6bc2a088dd0221 0x6be05e81f704a6 0x14fc2b685390001)) (q (w 0x35407d81110a82 0x100422a40018162 0x115c08e840f0822 0x1c4c24e8159050a) (w 0x14e16481b900a6 0x3ec1d582f501c9 0xfbc18883750162 0x6bc00040e5866a))) (q (q (w 0xb8438781b1032e 0xdd4150805301ca 0xcd4283803306e6 0x179c06a82a90eda) (w 0xfac03f85150a22 0x1fc1b785111172 0x184a000c5eb07d6 0xf342f187c31022)) (q (w 0x18143c681c50b9e 0xfac03f85150002 0x1f0c40885f88067 0x170437081010baa) (w 0x4042df405386de 0x446056844081cb 0xfac1b785d10bca 0x6be19a83ef0746)))) (q (q (q (w 0xdb421184031069 0x2b423484b50976 0x8fc20084f50eae 0x175a0dcc5bd0b9a) (w 0x1c3c12380ad0ec2 0xbd41b283ab096a 0x23dc22080bb050a 0xdd414c80b10372)) (q (w 0x6bc18886ed06e6 0x14c19a83ef0746 0xdbc1c9807f0a22 0x11020d7c2c907d6) (w 0x1b241e1837108c6 0xf342e885e500aa 0xcc02980e5035e 0x4154807f0a22))) (q (q (w 0x1e12019c3eb06de 0x210c4498243127a 0x18fc30e84450802 0x1e3430f83cd08b6) (w 0xf0c08883c30b8a 0xcc2fd85c50da6 0xfac03f836f0002 0x28c07340018552)) (q (w 0xc943ef85ae8067 0xa6440583a307de 0x17b4147839106e6 0x124c15481050002) (w 0x14e1f5807f06de 0xa3c1c883c30915 0x1a92073c62b0bca 0x1bc1a282d90532))))) (q (q (q (q (w 0xa3c40587af12ae 0xe8c405406f8722 0x17b4037833b07de 0x144402980e7067e) (w 0xf3400083eb00fe 0x1fc288805301ce 0x62f5800107d6 0x1f0c029c7f306e9)) (q (w 0x407285d30b7e 0xdbc28888b90552 0x62f583eb00fe 0xfac03f85151281) (w 0x110c24a861e80df 0x1bc2fd843f0872 0xfac03f8001085e 0x1be09984788003))) (q (q (w 0x3963fa886f0be9 0x3942f381810bed 0x17d2072c6b70002 0x1adc43785e70aee) (w 0x3941e383cb079a 0x3961b780e51172 0xfc419a878f1171 0xdbc07283a307ea)) (q (w 0xfc2072c3eb00fe 0x1ae2088c3c7074a 0x8a42af81338b2a 0x1ccc19582770456) (w 0x230c1f981b70e72 0x604286862a835f 0x44446181af0c52 0x39607285ec8373)))) (q (q (q (w 0xe8c192829100c1 0xe4414783f107e6 0x1e3c03f40618136 0x2a428e409b87d6) (w 0xe441358519038b 0x8ac099895c83ef 0x6dc39c857f04ee 0x26c11a81338bce)) (q (w 0x39403083cb03ee 0x41f5807f0222 0x181c33686d681cb 0x6b4485827883ef) (w 0xb340fb85f70d76 0x39419383730c7e 0x182a0d6c3f30002 0x39c2ed80bf0d26))) (q (q (w 0x404d80e5035a 0x26e1b7809b1172 0x39e04d87f50bd9 0xeac17b89250bcd) (w 0xf1c2f6833507ea 0x404d80e70796 0x28c2e9409b81ca 0x1ea41c8828f06da)) (q (w 0x205204dc0e50136 0x18142e783270cae 0x63c2e040e58c52 0x195c14181b881cf) (w 0x143407381810ba2 0x230c1f9811101ca 0x18ec185841881cb 0x39c20481810802)))))) (q (q (q (q (q (w 0x17d4286845b089a 0x230c07282c9051e 0x26c1f5807f07e6 0x372072c0010222) (w 0x15432b82e51026 0x18ac2e881ad8d6e 0xf34088850d01ce 0x6b42e741b98796)) (q (w 0x4440dc86290c0a 0xf2c1e841ad8796 0xa641b889448373 0x105c037841a83ef) (w 0xc9415285a303ee 0x18ec0dc83a707ea 0x39c2e884090802 0x444286845b089a))) (q (q (w 0x6b416483cb079a 0x3940d6828f0bea 0x404d83eb00fe 0xde4016878680df) (w 0x34409888d01ba 0x257407a895f043a 0x15fc0e781ab0366 0x8d408885c10e66)) (q (w 0xfcc19583f10746 0x4ca006c111035e 0x1464269800d0796 0x4440378491046a) (w 0x413583eb00fe 0x53c1f3400d8136 0x23cc1d5406f888a 0x2a072c8c307e6)))) (q (q (q (w 0x173423485c300de 0x6c4336809d0156 0x171c2e885bd0c7e 0x230c35f85f680df) (w 0x1d5c25d8834813b 0x2742ed80ab8486 0xfac1b7839300de 0xdcc14c845b0746)) (q (w 0x13b2037c3f101ca 0x102425c88c103d2 0x1bc147844d1222 0xfc41d1850d08b6) (w 0xfac03f85e70bea 0x1be000800d0136 0x440bb853100ad 0x173420a815702a6))) (q (q (w 0x15e14c85c705b6 0x5dc02480150035 0x155428f828702f6 0x2ec12b85650ada) (w 0x12640cb8057016a 0xdd41b984570062 0x9dc113821b09da 0x134c2f381b70e72)) (q (w 0x1fd419d851909e2 0xe8c192806f0922 0x1fc1f883f31186 0x26c000826b07d6) (w 0xdc43e5836c802b 0x1543cc80dd0122 0xfac1b783930c56 0x230200dc3cd0ba2))))) (q (q (q (q (w 0x1134024c409015a 0x17941e1801b051e 0x17d41e6850d08b6 0x126409a88b28037) (w 0x159c2d0825702a6 0x15fc0b3817702fa 0xcc410d871f0e66 0x9dc11384d30cee)) (q (w 0x12440db87390a32 0xf2c1e385e70036 0x26c0068015079a 0x413583eb00fe) (w 0x5614d83aa801b 0xa5c04086a7127d 0x120c20480050bae 0x17942f084450802))) (q (q (w 0x53c49f401b853e 0x102404085e9004e 0x100425380050906 0x1342fb85f3088a) (w 0xbd416782d5053e 0x43408383ef002a 0x116c2f38001001a 0x161f5807f0a1a)) (q (w 0x56408e84a70be5 0xb342fb878b0f62 0x15fc1b9845b053e 0x40028327065a) (w 0xfac03f850d0bce 0x9bc08f8158800b 0x6c27c86bb009a 0xb8c083810d0bca)))) (q (q (q (w 0x184200dc63f06e6 0x54c08e84a70d26 0x11dc2d18553027a 0x13d4336825104de) (w 0xb8c22d801b09f2 0xdcc1ba80310c7e 0x400680050bee 0xfac03f850d0bce)) (q (w 0xe440e240058bda 0x95a002c5f5000a 0x243c0b481791252 0x166c2d185850ace) (w 0x65c1ba863f08f6 0x9c400a827305c6 0xfbc49283a305ee 0x6dc0838335119a))) (q (q (w 0x6e14788d6802b 0x41c2e980a30bda 0x146427884d3002a 0xfac03f826b0922) (w 0x400685e7000a 0x400681070f52 0x16000800d0866 0x115c00ac2431069)) (q (w 0x174c2f385f5124a 0xfb436c851909a6 0x9ac0068107000a 0x161f5807f0002) (w 0x324267821104d1 0x1024054860b052e 0x1e0c3158401017e 0x184221842f04d6))))))) (q (q (q (q (q (q (w 0x1fc28684910002 0x142f3845b07d6 0x178442f85da801b 0x10e4221800d020e) (w 0x1421780010bce 0x110c2f6400d88b6 0xf0c051801b0bce 0xc72006c005001a)) (q (w 0xfac03f800d1296 0x63c2ea400d800a 0x1fc00680010b82 0x1b9c0c0401b87d6) (w 0x15e2ed862b009b 0x10044a6804d0bc1 0x10bc02b828f0812 0x400d84430872))) (q (q (w 0xfac03f850d000a 0xe4c055401b88b6 0xa3c024404d86de 0x116c00d83c3009a) (w 0x34002842f07d6 0x13140f1889e801b 0x6c1ab82ea8037 0xa3420482af09c2)) (q (w 0x134c20084c712b2 0x1cbc28c889b051e 0xfac03f800d1296 0x14217800104d6) (w 0x100441f862a8003 0x116c370894d0886 0xf344a0842f0a1a 0x1fc1b780050002)))) (q (q (q (w 0x11fc118400187d6 0xfc419283a3095a 0x17da002c51507e6 0x592006c51512d2) (w 0xcc2e9401b842e 0x23444ae40338bda 0x17aa024c57f022a 0x1a42fa404d820e)) (q (w 0x202bc0010fea 0x41c030c5eb00be 0x220c415406f80ae 0x206000806f0152) (w 0x58204dc2171051 0x178403682170892 0xdcc14f809b0b5a 0x15c040810f0152))) (q (q (w 0xb7a02bc00100de 0x15c2f6406d88a2 0xe44039806c80df 0xc94037806d851e) (w 0x17b2037c00107e6 0x132040c32500da 0x136000806f00be 0x1be000808107e5)) (q (w 0xfbc2ed832500d9 0x3ec01983a30786 0x15c000804d00de 0x13643d860a8067) (w 0x45200dc0a90035 0x1be2bf805792ba 0x20c40c685d30d6e 0x2062fa801b042e))))) (q (q (q (q (w 0x1c041d18227095d 0x116c269886f0a1a 0xb3c00982888137 0x2042f5401385a6) (w 0xf2c000805f00d2 0x17a202fc033078e 0x7640b6408184be 0x54434785e90036)) (q (w 0x26e227809a813b 0xbd4009856f11a9 0xa7c4984013859e 0xcd41fa80130532) (w 0x17a4040809b0bea 0x17c01983c50002 0x702009c033116e 0x17e0a885eb0c9e))) (q (q (w 0x41c10b88310ba5 0x402fc0fb00be 0x4e01988b70026 0x67a04dc4bf0519) (w 0x17b403984530152 0x1ba051c26b0a1a 0x20c40c685d3046a 0x6e00d85f5042e)) (q (w 0x6a037c2350091 0xf2c1e280010146 0x1840098033078e 0xdbc45c800100be) (w 0x27400040138066 0x22e40098033078a 0x174a009c36f0066 0x16fc2f58101101a)))) (q (q (q (w 0xfcc16683788037 0x17e35b88d50067 0xde418383a50f0d 0x1861f983f11186) (w 0x18446a83330cd1 0x147c297805f00b2 0x17e00780930a42 0x36404881cb0bd5)) (q (w 0x192c1b640618176 0x27605683c30eae 0x42df801b00c1 0x4c2df401b8026) (w 0x28e1c9809c80c3 0x14b4079807d04f1 0xfcc1f88033012e 0x17a019c00f017a))) (q (q (w 0x1f606e800102a2 0x1f42fa867d0ba5 0x2ec41380dd0056 0x19da03ec01b00c2) (w 0x14cc2aa87330366 0xe4c16480590a5e 0xdbc2e98243013a 0x64c124815107d6)) (q (w 0x17c04b88b10e7e 0xcc1e3807d0376 0x209c06e802b001e 0x40a880610176) (w 0xae009801b09a6 0x2b412186950145 0x43408385bd0786 0xfac1b7801b0056)))))) (q (q (q (q (q (w 0x18200dc0130002 0x6c1b788b91022 0x90418986a28037 0xae26581d9041e) (w 0x17a2019c20f1061 0x18c03540598036 0x14e029806080bf 0x83c38d86610e45)) (q (w 0xdd405880530996 0x1c400340538002 0x148c0d1846105d6 0x8c445784ef09aa) (w 0x25ac0ea82130d02 0x199419287cf0476 0x19d43ad83d30236 0x182430987850476))) (q (q (w 0x41f5836f0c2a 0x25aa003c01b0026 0x17ac11d83e90a2a 0x8ec42740138002) (w 0x4009861f00d7 0x1852003c413000e 0x14c003801b0dda 0x1ae03580008027)) (q (w 0x1c03586ed0c41 0x1a52003c01300a6 0x182c2eb80ad0486 0x6c30a863f0212) (w 0x14c00383f10746 0x257a009c0610002 0x1ae10782270402 0x127c250859f02c5)))) (q (q (q (w 0x13ac276803f0a32 0x27c091871d01be 0x1ac43c86c30122 0x9ac1f5820f0b22) (w 0x1854376801280d7 0xdd41d180b100d6 0x4029800707e2 0x1a7a003c0610036)) (q (w 0x1af42c7401388a2 0x21e436180910246 0x6e10781d90056 0x22e4030800100b2) (w 0x1aa42f9836f000e 0x22e2003c0590002 0xdbc02c80070036 0x174a003c0610002))) (q (q (w 0x1c08080590066 0xdca003c00100c2 0xf3405f83f30596 0x1dc200dc6110c76) (w 0x8ec38440538a1a 0x1a409488a70b8a 0x244202cc1510cce 0x1a409485c7051e)) (q (w 0x18600384370002 0x70c24083190d41 0x21bc38089570966 0x428684d3114e) (w 0xa3c445862a80d7 0x405d81290ad2 0x1ac0308007086e 0x4a4147856880e3))))) (q (q (q (q (w 0x421b80710c16 0xf340024071800e 0x164000400583aa 0x210c006862080b3) (w 0x18540028610801b 0x14c02c800d0c12 0x1c4003842f0002 0x19bc248801a800b)) (q (w 0x1c4003800100d6 0x1c240094005800a 0x36094823b0426 0x104c21882bd0c3e) (w 0x187400682bc8037 0x19cc30f400d8036 0x10f433986168037 0x3409489590036))) (q (q (w 0x173a006c0070002 0x1a00dc5cd0862 0x582035c5f312a2 0x1c610b80991152) (w 0x1c42e3407d8b9e 0x1c6217807d087a 0x8cc0ed864b0989 0x25e26984c707ca)) (q (w 0x25c31540998c7a 0x1c44218099087a 0x100409589591126 0x4094806b0502) (w 0x182a04cc007085e 0x184c140843d051e 0x400280990c82 0x210c2f44005800e)))) (q (q (q (w 0x14e02c80530bee 0x403080690b99 0x19bc0028053021a 0x26c16240538002) (w 0x21a416e831705d6 0xa3c1c8807300da 0x36029800c80b3 0x10bc15e80590035)) (q (w 0x4ac4ac80708037 0x34086801b0252 0x10bc000800500a6 0x10dc2e34005800e) (w 0x4fc0ae400d8b9a 0x213c11986a3039a 0x10bc000820f0252 0x1e0358005000e))) (q (q (w 0x21ca00dc12912b1 0xc7c00d82c10076 0x1400388cb0b0e 0x1eca000c36f0002) (w 0x1804307891711c2 0x16000863300fe 0x1712003c1f90bf5 0x17ec304861d0646)) (q (w 0x144c40e823b0ca6 0xedc22d87ef0976 0xa14366401b800a 0x69407d83fc80a7) (w 0x144c127885304ea 0x18614f86cc80b3 0x17e4308860b0b86 0xc3c14286fb00b2)))))))) (q (q (q (q (q (q (q (w 0x1e0c00d82050ca6 0x89c25d84d5102e 0xedc289881d0fde 0x17c2002c45b000a) (w 0x109c480401b8002 0x3fc06f827504f2 0x1fc420380f880b3 0x844054838f10ea)) (q (w 0x1a60ec8513076e 0x1714187829f00a5 0x1c11d84bb0c2e 0x1a422d886b09ca) (w 0x6c28983b7000a 0x8ec3db40078f06 0x1c30e8231038e 0x6c28983b7000a))) (q (q (w 0xa1403085ec800f 0x154022805880a7 0x16fc02986270bc2 0x12ec18782850bce) (w 0x21ac2728205044e 0x1c3ad806908b6 0x144c1db80050f06 0x113416340058036)) (q (w 0xe341a8845b051e 0xdbc00d8513000a 0x19342328076800b 0x145c2f54007876e) (w 0x91c08c827e808b 0x1ffc27b81a50e4a 0x9f2029c65f08d6 0xa1407d840d03ce)))) (q (q (q (w 0x8ec4a780610f32 0x4644ad40698122 0x1ffc27b8729048e 0x14c034862b08d6) (w 0x115421585f50bce 0x8ec40e84570cba 0xedc42884bb0ca6 0x14e002872f0036)) (q (w 0x184405882590ec1 0x119c04888ad01b6 0x189c2e680550856 0x12ec32980530c06) (w 0x8ec428881d0962 0x14e2f5801b076e 0x185c034c46b1155 0x145c3ae861d0c3e))) (q (q (w 0x14397800100a6 0xbe448a40538036 0xedc45083ff12c6 0x21d4108861280d7) (w 0x1fc426188e1080e 0xe3c32980f90c7a 0xedc2e780a9000e 0x89c34d806a800f)) (q (w 0x6dc054838f108e 0x1e2f380070b7e 0x37414488130ae5 0xbbc2e980ff0cae) (w 0x179c02a80610f26 0x17b43ad829f000e 0x14c00d80050e5e 0x18140348606800f))))) (q (q (q (q (w 0x102425f887080d7 0x24941678457050a 0xfe41e2863e80db 0xc9419c85bb022e) (w 0xa7c1db838f00da 0x4dc00c88ec80db 0x1e4c3588159065e 0xa7c3fc805500c2)) (q (w 0x18403685d080c3 0x44a036c63d036e 0x9e4041808501ee 0x5f40bf80c10752) (w 0x165429e85430b16 0xbcc09b82e50afa 0xddc20e81b110b6 0x11ac3ff806105fa))) (q (q (w 0x23842fa81b70622 0x414f806b00da 0x562030c50f0e5e 0x5e419e827900f6) (w 0x156c2ca858902fa 0x1ffc42d82f30612 0x18ac23581b70362 0x143c03085fd0c52)) (q (w 0x11543978001000e 0x17cc029801b000a 0x162447a8158800f 0xc242ca855b02f2) (w 0x6c43ff849b05e6 0xd2c16f405388d6 0xb7c01c82d680c3 0xfdc1e286ec80d7)))) (q (q (q (w 0x1b62358497064a 0x21a4173834105d5 0x139c232838d051e 0x1ce1db88170976) (w 0x1cc03683470c41 0x252c27384570bea 0xedc40b84bb071a 0x1a6c4b1406d808a)) (q (w 0x61411385f5036e 0x12ec1c6828f1296 0x6c03683b7102e 0x1ce00280070bce) (w 0x1de40c80a90b9d 0x1be203dc0a90ba1 0x1dc0db807b1002 0xedc40b828f1032))) (q (q (w 0x14c2fb407780da 0x143c03b85f5036e 0x179c00d806d00e6 0xb2400280011296) (w 0x13da002c5f3000e 0x2ec127881f03fe 0x5e00b82d0800f 0x3fc446842700ad)) (q (w 0x15e07f85d280a7 0x144c1db807909c9 0x194c10b889080db 0x6c1db80a90252) (w 0x145c18d4073800a 0x205c25f801280ef 0x1ce03985be8027 0x1e61db80770bd5)))))) (q (q (q (q (q (w 0x4a4009407f8036 0x1204cc617010b 0xa7c40f407f80fe 0xcc1de86148137) (w 0x80413a40338ba6 0x1fcc427820f044e 0x1c0c058803301fe 0x132000c0010136)) (q (w 0x2142f640339032 0x600d83b70002 0x4a405680130bb5 0x1bb2009c091111a) (w 0xcc009841706e2 0x1c2fa846b00d2 0x6c03683b70002 0x6039807f000a))) (q (q (w 0x21a41ac805f00c1 0xaf41c6828f102e 0xedc0368001085e 0x62f980050036) (w 0x7ea002c94900a5 0x1602003c69d0fce 0x2e406e4013849e 0x174a026c0ff00b2)) (q (w 0x133c048822711c6 0x233a029c14b03b2 0x24c04a879b0a4e 0x179c2e980ff111a) (w 0x4740db88e880b3 0x7cc31e862b0c0e 0xedc02c82270cb6 0x143c24440599062)))) (q (q (q (w 0x9e202fc5f90c0e 0x89c2e980ff120a 0x109c36d852680c3 0x191c07f85da80d3) (w 0x53c47d4073915a 0x17e403484cf03b2 0x3fc4468647016a 0x17f430285d50052)) (q (w 0x1fe05680910ea2 0x12003c24f000d 0x1605d85e501fe 0x22344ae80b500d1) (w 0x182c034855c810b 0x2d411581ab10e6 0x9d413b80b10172 0x26e07f888d0496))) (q (q (w 0x276276840703e1 0x6c1db81b50855 0x2ae38b87748147 0x28e00d80450145) (w 0x5ba05ac297081d 0x135423284670392 0x214427784b109ae 0x1142f584010476)) (q (w 0xedc051809f015e 0x1a8a022c0010036 0x1bec04e800b029a 0x130c1ac8357052e) (w 0x194c3f884b50976 0xedc200838f0152 0x1cbc3f480588147 0x116c0cc88048173))))) (q (q (q (q (w 0x2f620084e5088a 0x175407f80bb0171 0x7d410c88310b82 0x11413580010146) (w 0x1b8c42940b98036 0x15405d8059009a 0x20c439780b90b7e 0x405181f50432)) (q (w 0x13600d804504d6 0x1a8c02685130179 0x6c1db8001044e 0xedc0fa82190156) (w 0x6c022826b0146 0x1b3c213404d8002 0x52c49988e300b3 0x181407f84cf03b2))) (q (q (w 0x17042ea805f0bf2 0x6c05185be80bf 0x17c03080ab8002 0x405183b7017a) (w 0x1a8c1218227009a 0x2d2026c01b008a 0x1842df405f825e 0x90c02685130bce)) (q (w 0x400d80450146 0x1544828158809b 0x1cbc08e85e70b7e 0xedc026886b0eea) (w 0x6c022826b0146 0x1d342ea404d8002 0x1cc2df40618b82 0x24400080a300c2)))) (q (q (q (w 0x6c022804d015a 0x52c38c88d880c3 0x1ce2e1800b099e 0x1e6407f80530bad) (w 0x79435185e700e6 0x244000840103c2 0x14e05680af013e 0x2ac03f80570f31)) (q (w 0x2b4030805310d6 0x28c1db804d0122 0x17b4000801b008a 0x1bec0a487ec808b) (w 0x12d41ac83570016 0x4ac200872b0fe2 0x1361c780a90892 0xdc322819d02bd))) (q (q (w 0x76c00586c502de 0x11201bc4b703ba 0x18f2029c01b00f2 0x90c2df8013000a) (w 0x24ca002c18d0892 0x185407f87e100b2 0x142e185d70c26 0x8cc12186a30d8a)) (q (w 0x10042248125044e 0x213404e80058252 0x14c02683b710f6 0xdc00d806d012e) (w 0x4ac09281290502 0x420080450892 0x1426784c480af 0x4a401b840b09be))))))) (q (q (q (q (q (q (w 0x162008449024a 0x6942d5805b02bd 0xde13a82730206 0x8a42aa854d000d) (w 0x93c13380370456 0x1c403e807b0b7a 0x1792003c12902a2 0x1c05d8013111a)) (q (w 0x52404884490826 0x94404287e0800f 0x184c30a80ff0136 0x213c00385c30bae) (w 0x2c0148149000a 0x24404f80ad06be 0x4ac036809700ae 0x102c22b8281024a))) (q (q (w 0x13422484010252 0x14c000801b008a 0x171c0098032800b 0xedc03b8099009a) (w 0x49400d80970c56 0x100402282810892 0x572003c0050002 0x3fc11381e50d5e)) (q (w 0x182a014c0ad0bb6 0x524014884f0026 0x18ac003809f0016 0x142e38099012e) (w 0x4a41408077009a 0x114224812b024a 0x4200801b076e 0xd2c15b82d6800b)))) (q (q (q (w 0x2064434809f0016 0x4bc00d83b7071a 0x144ac828f088e 0xe1c1bd40018002) (w 0x11f4396400586aa 0xe8411980ee800f 0xebc26a83570e56 0xebc1fd84d509d6)) (q (w 0x3743e982d28027 0xa600085ee8037 0x145c1ec83870025 0x2152019c0010bde) (w 0x201c1ef83db06fe 0x17bc2688355070e 0xce00085170066 0xde20086510859))) (q (q (w 0x13ea009c3d90025 0x2202022c3cf08e2 0x240a026c4870572 0x1462029c4c907ba) (w 0x15e27784ed09a6 0x116202cc0ad1035 0x822030c55f0b2e 0x116c253406d87c6)) (q (w 0x1ce17a82f080e3 0x1fa203bc22507a9 0x1dcc0de4079820e 0x1f612984f680f7) (w 0x16203fc3dd0df9 0xf6c41d40598772 0x25e1ec883a810b 0xae4262839f05d5))))) (q (q (q (q (w 0xd6411140998802 0xae4003409b8a56 0x27622e8408800f 0x372051c0550f89) (w 0x6a055c043005e 0x2e61e280b580aa 0x2ee26682b90ddd 0x1f6205ec0430da9)) (q (w 0x109c0d340bf86b2 0x39622188e88183 0x219a073c2ef0511 0xecc1b340ef87b2) (w 0xd6404f836681e7 0x31e063838081eb 0x227207bc8c710b9 0x1a07cc1c70cb2))) (q (q (w 0x21641614007899a 0x10c29041098fc6 0xe2c1bd410f8096 0xcd436f411186aa) (w 0x3e628a80f88227 0x45626484e90a05 0x45e28884c91271 0x1de208ac5110229)) (q (w 0x46624083e30992 0xaaa003c445000d 0x46e16782d5005a 0x1fa208fc2bf105d) (w 0x33c1034125821a 0x82095c4d103be 0x941d04021814e 0x5cc13b402586ca)))) (q (q (q (w 0x4ce1e48780814f 0x1e4209bc4d90919 0x14343ee414d852e 0x221c0d186a082b3) (w 0x57628684d30a0a 0x123a0b0c24f0c91 0x60c0cd41658346 0x22620b3c15b043e)) (q (w 0x82a0b4c4cf056e 0x133c0a586f70346 0xd6426b84c482db 0x5e60ec8401099e) (w 0x10040a5889302dd 0x117c0b2414b82f2 0x5bc0f384ff0816 0x5b41058207098a))) (q (q (w 0x5e40ec80870116 0x52c2128075063e 0x7c2045c4cf0802 0x5ee096840b0316) (w 0xb04262828d1229 0x5bc0b680cf011a 0x109418f808b02f6 0x240bc814b00ea)) (q (w 0x260ec8401099e 0xd5c37d809d05d5 0xec1058221098a 0x5bc0ec84210582) (w 0x133c20087b51006 0x4bc005408b88fa 0x1b74005408d829e 0x2360a7808d013b)))))) (q (q (q (q (q (w 0x1004004808b0852 0x4bc04e408b899e 0x234212409d8016 0x23626780090802) (w 0x4b40bd835f0819 0x1bd427f8263098a 0x1d401d816d0416 0x764200809d029e)) (q (w 0xee04684cf0012 0x5a403ac2930015 0x1004046803b0116 0x2404e403b8012) (w 0x15441640098802 0x133c15f88988117 0x26200803b0012 0xee00484450be9))) (q (q (w 0x83437980d3040d 0xdda046c1d9099e 0x6407385731026 0x6dc04580e50f26) (w 0x84443e86d081a7 0x188a052c1d9014a 0x52e2ff85c90116 0x23433f871510fd)) (q (w 0x17b2046c1d9041a 0x10bc2df85e701a6 0x29414c8449088e 0x133c004841f0076) (w 0xbc07f876281a7 0x5dc09e89330006 0x1264090819508f6 0x152c2c185490a6e)))) (q (q (q (w 0x15ac2b9857108ae 0x6419480e7081e 0x1ac44748793023a 0x52c0db8055050a) (w 0x34c2ff85c90c46 0x10bc200841303ea 0x29414c8449088e 0xec004841f099e)) (q (w 0x107c052808d0bd6 0x1eb2001c4cf0012 0x660a6805f0736 0xa541b583c101e1) (w 0x26c04c839f005f 0x6400580cf0a56 0xae41aa8751098a 0x10042678003057e))) (q (q (w 0xd54017400383b2 0xf0c02b4019873e 0x3c412284670efe 0x641758321006e) (w 0x1bc41c2839f070e 0x1114067852b0136 0xd5426280030012 0x66267840103b2)) (q (w 0xbe0a684dd00bd 0x21b419084fd02c9 0x3440a78385085a 0x2bc0174037899e) (w 0x2c04f8018805f 0xd542628037005e 0x11140ec8401099e 0x7c2001c0030012))))) (q (w 0xa2004c12d0482 0x4b43a340038006 0x17c200cc2590cb2 0x132403f402f846e) (w 0x6f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,87),(1,1892535),(2,1108009218291196102),(3,132506655056079),(4,11946795156),(6,1035937875659399192),(9,1153045214363582679),(10,16779149469),(11,3837251568588701106181),(12,106115691372718),(13,40878264097695863098152565067800059912),(15,7969822200041236013189),(16,972892978501722245),(17,103366442500229),(18,619037123143232548880705036422),(19,108312969494662),(20,214),(21,140200417616041),(23,123155772473377),(25,15101075639),(27,140202833797270),(34,572019281593229374),(36,279801652587471656091822325789),(38,9408884439714182652111),(39,184663529318678545),(41,140202833797310),(43,8855500128052712046780),(44,15101255837),(48,490934144717930540),(52,122406432604747098205863942),(53,8560262142083443753095),(54,140202699579596),(55,279803768650386846661162041373),(56,16175128740),(57,468425493705203782),(58,1044959371853971590),(59,3542202753600629358668),(60,4685909879624235933725),(61,19344953156848290564997136),(62,69826370822199),(64,140202631233590),(66,74357239914028594649227399),(68,572004985794387993),(69,328801260268757017),(71,118207836004499),(75,74357239927539943622721671),(78,127558516621446),(81,31435871668052554829561881),(83,292768064733552672),(85,328784215422476295),(90,40878264097695863098152565068404097049),(92,40878122108417200277344613688752209945),(93,8523409190731657134287),(94,328793011515498503),(95,14497120403),(96,160948829349896282064893943814),(97,3173083187703512612868),(99,74356907868128918665109651),(100,100615582834820),(114,328789163828871193),(115,178126320082948),(119,9076811514592278274198),(121,986407079744086164),(122,14765719699),(123,2068956826090948387987620001529860),(124,16174817457),(126,85764121763857),(132,5172623584951930333818784113606856),(135,1787969185918369801),(136,1108007568553853081),(137,4169401060404647960605),(138,140202162643137),(139,1148555358832877761),(140,140203907539151),(141,807168341448901064183173947460),(143,8523368657784918950023),(146,4685909879624235933721),(149,968375087236694163),(153,119688342051733960718024733),(155,633902378211994207992644591822),(156,468430989786751023),(172,17114734797),(174,1148553161084747996),(176,572019281995767863),(179,57733181584613656612864136),(181,274751466194173980),(184,10773366935950163247108),(195,9372053976120137269396),(200,13503521126143398363185),(208,8264843959344669401113),(211,14905261975772418277405),(232,5756068777312087449624),(235,74357830281905344559308966),(282,508960089374457885),(283,85771571437601),(286,140203236491457),(293,571992890763640861),(301,1153054009248456892),(304,9408879927867479834831),(305,140200551833772),(306,1153061705024471223),(325,972890232944042132),(329,127558517072005),(334,62129319829577),(342,981902929958609095),(345,127008492937417),(350,131956832010345),(381,7932928714643804070023),(384,140751247286460),(394,14765711561),(433,995403832162140324),(436,118761350340756),(446,999917878962077846),(449,118761350307973),(460,7268526128980571004936),(469,418884248603820060),(474,129757070459037),(477,9445746397715736690893),(491,4649007398023202455628),(531,1823973793681547270),(537,83569393803297),(567,4169432591649823129647),(621,9076816018191838306482),(633,38387564205351728073662512),(644,14430011545),(653,213856219611140),(658,213858904293420),(659,222652312633348),(660,224851335888900),(666,57181517045767),(679,3252519),(681,3350823),(683,213861052039244),(684,217707194990636),(685,216060075294796),(686,222105241501740),(696,3318085),(698,3187015),(700,3318087),(703,222657145061452),(710,131947905556553),(711,9408668240540568223894),(713,3285357),(716,100616656552069),(722,77380144799411771899838671),(723,9261305965378909757502),(724,4169401060404647960601),(801,1107989974287310998),(804,69826572509246),(810,140753595400220),(811,184665178854596613),(814,17114562753),(817,508967237945262128),(821,140754603049148),(824,135802304004244),(828,140753663393980),(829,140753327587507),(832,140754267373761),(833,14765711513),(834,4169432588350818648072),(836,118207768879236),(837,1787959290313760772),(838,571992889958408224),(840,571992890495336480),(841,12282208409),(843,7932928714643804045462),(844,1040445326731427912),(848,1153061708850118878),(849,1548462),(853,508960090381426720),(856,4169292949822187552793),(857,83015275585544),(859,436891499951816733),(864,8892402629997260054577),(865,103366442541220),(868,4169401049959085973529),(869,4169432588350818664516),(873,864776896871931929),(878,127558516768901),(882,122060220588185),(884,118761685811348),(885,3837251556495415623705),(886,69826572509278),(893,14631420101),(895,126457259827241),(896,140754267545788),(899,118761350267033),(900,124807187726500),(902,124806919127188),(903,69825498669118),(904,1085494518219325606),(909,1107986675685253270),(912,4685981960860727042096),(915,85768417058849),(917,123709555359892),(921,1837530776884428881),(923,4648863265240792809516),(924,508942496047636512),(927,34088551653395),(928,572010485097168925),(932,105559626096665),(935,292758717542432797),(936,1220742),(937,468430990793433129),(938,65289669037080275546341511),(940,1153061709118283964),(941,2097309),(946,328785314934104086),(947,9408965508355497582782),(948,508963939410108457),(949,8523227183),(951,140203571814588),(954,7084396493404397306004),(958,118209782145156),(959,12953510036),(964,1148553160883445982),(971,126113435359428612),(972,328785314934104084),(973,247720521641435143),(974,468396903785209861),(975,968380035508920470),(976,436900845800595473),(977,120960709066909),(978,74357129229057801099329671),(979,69825498570814),(981,140203907596471),(987,9445602263833748308143),(988,7969961829224622252167),(990,1108007568553853078),(992,1062970470016843933),(993,12953510045),(995,140753663131835),(996,1153058959735079086),(998,1824027674583752780),(1000,138001058660500),(1002,14430052485),(1003,69823350890518),(1005,8523395679932774531204),(1010,123709890871500),(1018,508960090515644448),(1021,7969822190145161560199),(1022,137453718962349),(1023,572019282331623472),(1025,132506722255021),(1027,15101255813),(1028,1108004270018969750),(1035,123709823795401),(1040,1126035162276708530),(1041,120960776290437),(1042,887312493034242182),(1048,1507485),(1049,118761350307988),(1051,9076770979996205965462),(1053,9076798002144061571207),(1054,132506722255012),(1056,14430085321),(1058,14429692057),(1060,292768064666312729),(1061,184665178586120209),(1063,12617965737),(1066,74357129233564152391417988),(1069,4169459613797343305769),(1070,33539064520742),(1073,436884902144081949),(1074,4990042282019735149658621567631494),(1076,14698610884),(1078,7932955736241568268438),(1081,127005875314838),(1083,101167352021140),(1090,131956831232073),(1094,292749920375586836),(1095,15101255833),(1098,14430052500),(1106,15101255828),(1117,1080917243191697440),(1118,15101255876),(1129,74357498236005668642668679),(1135,1130507972356915350),(1136,572013781887410217),(1138,436884902143983641),(1139,135802304004260),(1141,247715573369307155),(1143,3837359658831538552840),(1144,69826370871355),(1147,3837283095438514528281),(1148,508967238012370989),(1150,468426593351049284),(1151,1819524072808636460),(1155,235236717867562655174820413444),(1163,141303418191936),(1168,132506990731460),(1174,10847144917140509089798),(1175,1008912429335969846),(1177,14905541230836763295776),(1178,4169459613796068098093),(1179,702645111263600673),(1181,436871705521192977),(1187,8855473044871222468647),(1195,1810638),(1198,1819489987679600669),(1199,436884902144081945),(1200,213310356627460),(1206,8707881137815346888868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512152,get4 s2512152 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512152 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xee0fd892d03f9 0x31a02fc35b012d 0x97400c407f86ba 0x23628a825a8033) (w 0x1ba04bc43b0145 0xc3054099820e 0x13241ee883a8137 0x29626886108147)) (q (w 0x1072063c0010c5d 0xb42069c193032e 0x1c82073c2d301ce 0xeb440b413d886a) (w 0x130c00f414b86ae 0x76434b401f8042 0x149c21388ea8043 0x53607f8657034e))) (q (q (w 0x11c0df80450131 0x149c213856101be 0x1c3c3b5895d0a4a 0x8ac05b80b30d22) (w 0x43409287d70452 0x1f5c05b814d049e 0x169c34c82ea808f 0xe8c03984eb09aa)) (q (w 0x1244399851907ea 0x168c17682ab0322 0x15442a9855b0af2 0x1e9c098813b0a9a) (w 0xfac0b5885d11e2 0x22411384f104d6 0x1f5c05b81730e1e 0x49412786910ed6)))) (q (q (q (w 0x17cc2098047021a 0x2261e187a2808f 0xfca04cc6890fb5 0x237c2854125864e) (w 0x57408c89568277 0x11a4098813a8233 0x4ee26584170836 0x1ea09bc2e9026d)) (q (w 0x1ee24b849b02ea 0x17e02f808505d5 0x200a042c8ef0265 0x7f20a6c401088a) (w 0x1a2c3b2414f826a 0x4040428799012a 0x144c1dd408580aa 0x47e065811e82bb))) (q (q (w 0x7e07180e1003d 0xb5a070c3e1026d 0x209437440e38562 0x17d411d808c826f) (w 0x27c0f8408d8bda 0xd5c079416583ba 0x121c1f186a081e7 0x5b64ab823c82d3)) (q (w 0xd9a0bac55712c1 0x9626a83b1004a 0x5720bcc6fb06c9 0x1bec490415d869e) (w 0xf84084417b88b6 0x1dac24d410985d2 0x13cc13b417f88e6 0x57c0f381628303))))) (q (q (q (q (w 0x1dac4ae884882bf 0x58e07f824f0d22 0x5e2078c39d01e1 0x1ef20bcc38706aa) (w 0x21c42a41838992 0x13241aa88070e56 0xde1c3803707ba 0x15fc431874f11fd)) (q (w 0x17c0054087820e 0x62e1db8314830b 0x17c42f480330bd5 0x1bea019c25104aa) (w 0xe1c45e883701de 0x12dc0f740ef86aa 0x11440948410831b 0x2162218084831f))) (q (q (w 0xa20c8c1a908dd 0xd143aa419386aa 0x65e11b83f4832b 0xa3c1c881930e0d) (w 0x6660e883f48327 0x38e175834301c5 0x20cc07984bf00ea 0x2fc22680ad0516)) (q (w 0x2fc0054075851e 0xd3403540f3851e 0x12fc1c140e381c6 0x38c079419b8526) (w 0x38e226819b051e 0x1802079c1990b95 0x65c2ef85b7009e 0x1d40c9832501e6)))) (q (q (q (w 0xe8c41980910296 0x66c005806b06a6 0xa3c1b280bf089a 0x57a027c0e306ae) (w 0xf4027818f0946 0x66c005806b0072 0x38c1ab8833017e 0x16da01ec28f089a)) (q (w 0x3cc06f80fd046e 0x2440a580750326 0xd941a983250746 0xfc1ab883300d6) (w 0x38c005803d05ba 0xa3c05f844d0336 0xf41c48028807b 0xfe02e8194807b))) (q (q (w 0x2a027c77d0f3d 0x17644a87d5013e 0x125a016c02d0a51 0x1a40b1406b8652) (w 0x29c13a406981fe 0x29e09781f080eb 0x61205fc09103e1 0x201c1c3830101ea)) (q (w 0x12c425d8029117a 0x8ec28b83b70d02 0x2f439f806881c7 0x48c3be858e80d3) (w 0x76401586c30046 0x2f60b382028057 0xb54167800f0059 0x2cc05b851a801f)))))) (q (q (q (q (q (w 0x12c3458132805b 0x2ce06f80d90d6e 0x8e411780f1011d 0x142434188250016) (w 0x19c2047c0a9042a 0x3ac01c88090476 0xe2c05482150196 0x2dc14b808e816f)) (q (w 0x13a047c5ef0a12 0xc0c3b7404f8032 0x179a05bc23b0cba 0x130c0f640f18252) (w 0x3d62c685ec81e7 0xe0207ec0190f3d 0x32c075803901e6 0x3ce0c985ec81d7))) (q (q (w 0x182a047c001011d 0x9415641298326 0x9615a83551082 0x1ffc33182f300c1) (w 0x11ac324825104da 0x1a8c09f80bc8267 0x7642cc8023003a 0x16fa00ec127041e)) (q (w 0x17c205ec5d301fe 0x6842e5414b8866 0x1942d7415f926e 0x3142e9800b0206) (w 0x3ec07487fb01da 0x196108838f0152 0x84407d838f01d1 0x322062c0650142)))) (q (q (q (w 0x7e10880c5003e 0x3ec00f838f01d9 0x17c410880650142 0x17ca00fc6930e4e) (w 0x1962f384390006 0x2f400080590bdd 0x1df200fc01f0296 0x62c2f640a1900e)) (q (w 0x28410581310dd6 0x7c0ec8277048e 0x1942f381b709a2 0x62436140bd841e) (w 0x14c13182650cd6 0x21cc2f340538a1e 0x192413b85f3036e 0x7c0508643048e))) (q (q (w 0x2f402985f709a2 0x190c123864880a7 0xac00e85f70efa 0x1df4321402b89a2) (w 0x89c4728023048e 0xac2f38739036e 0x7c0ec80030be6 0xcac153402b89a2)) (q (w 0x15140c880d30aea 0x10409981210e6e 0x54c0ab801102ee 0x10fc472821b0dd6) (w 0x4bc05f4011836e 0x21b4058877d01b2 0x239412380110262 0xc2f98739044e))))) (q (q (q (q (w 0xac10785e7036e 0x7d41b780530be2 0x46014801f03b2 0x1e64015c03d0bd9) (w 0x12a424287c08083 0x23dc0728325034a 0xa1437d84050bda 0x4741e18089007a)) (q (w 0x179c12183b50eea 0x42f7845b0122 0x14d4061405381aa 0x24c01e85ed0eca) (w 0x17cc02985d30cae 0x7d404880030012 0x400f826b03b2 0x179c02080650bce))) (q (q (w 0x4600885f5003e 0x33c38d86a3109d 0x83c17d801d0016 0x42f784d10022) (w 0x201c312401183b2 0x20ec1bd800b004a 0x134c3ac401d86aa 0x10626480e0807b)) (q (w 0x422029c4c702d1 0x134c08b40658992 0x2f621a87688143 0x179a05fc1230bcd) (w 0x7542f340c583a6 0x33e22785e68193 0x179a069c4490bcd 0x112c2f340e188a2)))) (q (q (q (w 0x3b610985e681d3 0x179a033c0670bcd 0x18c2f3405b80b6 0x3ee09385e680c7) (w 0x179a081c20f0bcd 0x5042f34109827e 0x4860a185e6822f 0x179a091c1490bcd)) (q (w 0x5142f34127828e 0x4ce10b85e6825f 0x86209fc15b0bcd 0x3c4206414182a2) (w 0x11b40354143819e 0x100407d86dc80d7 0xa5c284414581a6 0xd401c8808828f))) (q (q (w 0xe61088186806b 0x4cc0ee80f103dd 0x54607888768293 0x45c1b08035027d) (w 0x76c00584eb0f92 0x7cc0f580af097a 0x8ec076816511ce 0x4840eb40358192)) (q (w 0x14c0b640c981d2 0x3a61ed85a480a7 0x45e06780f10821 0x13241ee80a310c9) (w 0xd9c1b487e48243 0x2fc36141538ea2 0x3ee07d81ee817f 0x40c09780d10041))))))) (q (q (q (q (q (q (w 0x40c12080be825f 0x55e3e88500817f 0x125c47c82f700c1 0x924126850b08d2) (w 0x170a0adc3c5048e 0x2a0b1c10d003e 0x424351407f80fe 0x98c3be82030046)) (q (w 0x76408180bf0b1e 0xf417540238992 0x8ec28881150082 0x1060808234807b) (w 0x2fe2e7843d0b8d 0x2c41be82990ea5 0x158c2c984588213 0x1264179817d045a))) (q (q (w 0x86c3b384690cc6 0x10fc39c8277048e 0x76c26d4115836e 0x10e4084814e82cf) (w 0x1df43a880a68213 0x5c2053c1d901a2 0x1e7401680d70a8a 0x34613185e8805b)) (q (w 0x2a427180eb026d 0x1324099838b0d06 0xc7c013815681af 0x1b417581111076) (w 0x2a409982ff0292 0x19406b85090d06 0x64c1c583550992 0xbdc14e83d6804f)))) (q (q (q (w 0xcd415e8469092e 0x9043fe4065872e 0xf14032876701a2 0x58c2d487f50746) (w 0x1844304860b0b86 0xdbc27886130c1e 0x2172032c4d3004e 0xeac0b58073082a)) (q (w 0x115c035849700de 0x9dc11381ab00ae 0xe5c0ad827500ea 0x134c3fa83f50746) (w 0x17340a58057866a 0xea035c4c90b9e 0x23e42ac854f0d16 0x924126850b08d2))) (q (q (w 0x3dc2ae403b848e 0x239403a85270356 0x12c01d873f12be 0xcd402b801b0086) (w 0x43426983550992 0xb3435981828077 0xec2fa40438532 0xaf4013806500d6)) (q (w 0x3d41f9404b8bda 0x9c02583c50296 0x2a013c5eb0be2 0x17a2025c05b00ce) (w 0x4e44ae403b8076 0x96012837a80af 0xd54264884100da 0x8c013805b8712))))) (q (q (q (q (w 0x9e26481188047 0x6c3cb8043002d 0xd5426480dd01be 0x76408180fa802f) (w 0xc7c3c440658efa 0x8c1c38121000a 0x202002c3550992 0xf4002402384d6)) (q (w 0x255c411400580b6 0xd541c5809904c2 0x14e2888052807b 0x1401ec03d0b7d) (w 0xacc2f885ed0076 0xee2f585f5000a 0xee01d80530009 0x8400580af00c9))) (q (q (w 0x49c081812f0256 0x28c05d81528043 0x234a029c355070e 0x774005805b8246) (w 0x103437d84d91042 0x5140788401009a 0x84029803b085e 0x9c1aa84c9000a)) (q (w 0x182408680b4800b 0x182c2e18023066a 0x861aa84c90c26 0x8e19a87490169) (w 0x1b2c30981090c71 0x4442848299050a 0x1422184c90716 0xcd44a3403b8b7e)))) (q (q (q (w 0x1d943cc80b5005a 0x1422183550992 0x13441886d2809b 0xec06a81410042) (w 0x5a01dc0050886 0x4343cc879b0182 0x5e00280550886 0xcd441886d30169)) (q (w 0x50401080170c3e 0x132401d803d01aa 0x9c002844306aa 0x98c09d40178bda) (w 0x24402180b10012 0x7c3cc80b501ba 0xc011861f0c72 0xd5426485bf00aa))) (q (q (w 0x1422181d90dca 0x1d3c39b4021804e 0x239405e81150436 0x18a43138739036e) (w 0x134c3d58003003e 0x1b9401086170b8e 0x14278801703ea 0xe2401240058142)) (q (w 0x17c41aa84c9000a 0x5e05580c2800b 0x22ea002c0370009 0xf741e285f10296) (w 0xf8c1f082eb02b2 0xefc34185eb000a 0xf8c1f082eb016e 0x17aa010c5ed000a)))))) (q (q (q (q (q (w 0x210401040238e4e 0x141f183e105d6 0x102a010c5f7000b 0x3a4175402581a6) (w 0x4e289815d0026 0x5e2013c1350c75 0x4c01bc3d907b6 0x20da009c387076e)) (q (w 0x9201dc00b0196 0xfc17540258802 0x4a42e1403d90d2 0x10e08080b2807f) (w 0x6a026c1731269 0x1fd200dc7a1078a 0x14e19a84430172 0x3e08d800f0af5))) (q (q (w 0x1862032c4cd0149 0xa64404406781c6 0xa1406d808b0162 0xe1c45288bd0122) (w 0x3ba035c4cd00aa 0x1b626888070efa 0x6e08583370035 0x1852010c0210bdd)) (q (w 0x1c42037c60d000a 0x55404581310532 0x1c4490811d050a 0x1c602a844308b6) (w 0x1ce31080050c31 0x18da00dc0510035 0x39a028c62d000a 0x15c4293810f0546)))) (q (q (q (w 0x1d621b855d0ab2 0x1d043e681250afd 0x22e08380818d6e 0x18b204cc00702f5) (w 0x38c31b406780ce 0x31a033c067000a 0x18f2050c6270316 0x185a051c631000a)) (q (w 0x38c312408d811a 0xcc27b40a58c2e 0x19c039403388ea 0x2ae036860a80cf) (w 0x14315818b0c6d 0x188c002862a8167 0x179400285dc816b 0x2e60828080816f))) (q (q (w 0x20f205dc1930c55 0x3c406781330e1a 0x175c47085e0817b 0x22c4ae80868183) (w 0xfd4196868d0e82 0x2114060810701e6 0x1a0c4ab83050746 0x17ac00285f7010f)) (q (w 0x23c0548099017a 0xea05ec6830762 0x3c40998149031a 0x51c1aa838b0152) (w 0x18dc47086328077 0x26405e861b0c1e 0xec00283b1111e 0x266047868312ae))))) (q (q (q (q (w 0x133408f82b900fd 0x2ec089863c80ff 0x21141b78087016e 0x21e00286830746) (w 0x187c19a802307e9 0xe8c42280870c2e 0x18ca011c08f0d06 0x183c31b863502c2)) (q (w 0x23c04c80230c36 0x1fc01d888f0326 0xd540a3868312ae 0xe2011c0050716) (w 0x1401184d1019a 0x5ba011c0290152 0x3240a186fb02ce 0x1334200814d000e))) (q (q (w 0x93c3248046800f 0x93c07f80688073 0xad403182dc8077 0xa3c02e838901c2) (w 0x1e402b8276808f 0x15e127815f0116 0x15c2e285150069 0x173425c80150b7a)) (q (w 0x1c41e85cb001a 0x3c4009845b019e 0x11c2e380050ba2 0x122003c0010b92) (w 0x1d6c2de815f0d6e 0x172c28c80450e1e 0x17442e2824f0b9e 0x3600085c9000a)))) (q (q (q (w 0x58441d84cd0b99 0xedc1c38751006e 0xd542e2800d114a 0x42e480050ba2) (w 0x2e403d400d8b9e 0x5fc03e88f90aba 0x16a01ac33508d6 0x16f401a85cd01a6)) (q (w 0x20c438488e70ea2 0x8ec07685cb03e6 0x2fc006826b01c6 0x174407880070b9e) (w 0x172402385c7000a 0x542003c0230002 0x36081812f0ea2 0x8c2e480070b86))) (q (q (w 0x137c41040078002 0x17b2022c1dd02ca 0xd8c2764047808e 0x93c0af82748093) (w 0x89c00a80130bd6 0x12e426080490476 0x116c08b80cf107a 0x56000802101e2)) (q (w 0x14643ad80390bc5 0x177a01cc26b07d6 0x174a024c5190eb6 0xe4024805780b2) (w 0xe613580050076 0x94022805b0139 0x10bc44284cd0802 0x82012c35501e2)))))))) (q (q (q (q (q (q (w 0x5401280010072 0x8600380470046 0x24c1e78175001d 0xd43a087f5012a) (w 0x176436980410086 0x187c28c83350eb6 0x174a007c3eb0002 0x20c40f980910086)) (q (w 0x3c4007823b01da 0x17aa007c025000a 0x3c01ac5f101c6 0x1c0238023002a) (w 0x1e9409f400f8042 0x31402583c50162 0x16ec00587f501b2 0x6c04880af0202))) (q (q (w 0x20c447381f3016e 0x19c11d80ed02ca 0x8400780730146 0x8c0238015004a) (w 0xd5400380f10002 0x25744994007800a 0x6042eb81ab0116 0x58c28c83f30eb6)) (q (w 0x9ac30983eb066a 0xcbc1ca8076801f 0x1bb416786fb11fa 0xdf403282990576) (w 0x223400580b100be 0xdc2eb8285052a 0xe1c45e8091013e 0x229440383b700b2)))) (q (q (q (w 0x141aa800f0c1e 0x2e309800100de 0xa4003800d0bd1 0x3601185be800f) (w 0x24401e893b0b5d 0x2104147805d0712 0x212a007c5ed112a 0x2b401e85b7005e)) (q (w 0xa3c02e83890122 0x560c588951082 0xdc05084cd0039 0xedc1c38161013e) (w 0x18a431280a5114a 0xac00780b3002a 0x1ee2007c007001a 0x171c01f805d0712))) (q (q (w 0x24ec2d8401d86aa 0x2443dc803d002a 0x2104147805d0712 0x23200ac355112a) (w 0x5430584910022 0x1c0078023003a 0xcc402680608043 0x216c3468739027a)) (q (w 0x11ac00f81b711e2 0xae057804e804b 0x18a401286170efe 0x189437f86270042) (w 0x2d4055809b0c16 0x8c007801d002a 0x1782007c0070002 0x214418802d026a))))) (q (q (q (q (w 0x4340a087990eca 0x560fa844304d6 0x50441880850bb1 0x2142f0401d83ea) (w 0x12e44b6811d012e 0x1d6c33c87010cf6 0x5400e85150476 0x3200ac5f708b6)) (q (w 0x23fc4af401d8022 0x1a34045874f12ba 0x20c42eb4021821a 0x8400880258282) (w 0x34038801504d6 0x8c0038005001e 0x12ac1a485b08023 0x4b40b784850f6e))) (q (q (w 0x12e44ab801b12da 0x1c0433d84ef0962 0x145407c823b0f8e 0x17aa00dc45b06aa) (w 0x1c400a801b0022 0x110c0068023000a 0x1ca008c00f000e 0x6c0088615003a)) (q (w 0x40118071002a 0x3c221800d000a 0x1a142fa4011800e 0x2142e98089050a) (w 0x195200ac44300aa 0x8428c84d100a6 0xd54135800b021a 0x5422183eb000a)))) (q (q (q (w 0x134436980528037 0x146430f86090eb6 0x761f5800506aa 0x1f0c04483990c25) (w 0x175c05380fc8043 0x20c00b8170805b 0x2043cc87650a8e 0x8401681010cae)) (q (w 0x5400d801d0476 0x5622180550002 0x1aac018830d120d 0x1adc3cc87650fea) (w 0x22405b81010cae 0x28c3648685050a 0x40118011002a 0x3c221800d00aa))) (q (q (w 0x20c42ef4011800e 0x7d4135803b0282 0x13bc25c896c802b 0x245c11d87010cf6) (w 0x25c08e80150c36 0x1b04072401788b6 0x121408e840511ee 0x1f040f882850df6)) (q (w 0xf0c1218089076a 0x26004845b0886 0x195c3a7824b00e9 0x24404180090bbe) (w 0x15400f879901ba 0x1c431980050c6e 0x9ea004c1d90026 0x3e411d820d0032)))))) (q (q (q (w 0x183c004861b122e 0x18dc3198033002e 0x44011801300e2 0x14003800f001a) (w 0xec02b80148013 0x3c0068023006a 0x92009c011000e 0x1ce200ac04900da)) (q (w 0x18d404180750452 0x37434686570c66 0x1d3c001806d0f32 0x110c02a800b003e) (w 0x1824036861a8007 0xe00280150006 0x38c307802b125d 0x4401180130006))) (q (w 0x24003800f001a 0x1ac4013806e8007 0x1440db806d00d6 0x2400180a300ce) (w 0x14007800d0022 0x1480070002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h44 h58 h60 h64 h79 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u90 := (R (R (R Z3964 u15 15) u26 26) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u106 := (R (R (R Z3970 u15 15) u42 42) u79 79)
  have u114 := (R (R (R Z3973 u15 15) u50 50) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2512152 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1388,(R u121 (R u114 Z2516 114) 121),Z4025⟩,⟨Z406,Z1657,Z2840,Z406⟩,⟨Z790,(R u101 Z1937 101),Z3258,Z790⟩,⟨(R u85 Z1103 85),Z2220,Z3665,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1488 85),Z2639,Z4078⟩,⟨(R u90 Z497 90),Z1774,Z2900,(R u90 Z497 90)⟩,⟨(R (R (R Z908 u17 17) u26 26) u50 50),(R u101 Z1998 101),Z3321,(R (R (R Z908 u17 17) u26 26) u50 50)⟩,⟨(R u85 Z1168 85),Z2325,Z3824,(R u85 Z1168 85)⟩⟩,⟨⟨Z149,(R u126 (R u90 Z1544 90) 126),Z2666,Z149⟩,⟨(R Z533 u15 15),(R Z1813 u97 97),(R u121 Z2943 121),(R Z533 u15 15)⟩,⟨Z968,Z2042,Z3470,Z968⟩,⟨Z1213,(R u106 Z2373 106),Z3922,Z1213⟩⟩,⟨⟨Z176,Z1588,(R u126 Z2793 126),Z176⟩,⟨Z596,(R u37 Z1875 37),(R u126 Z3198 126),Z596⟩,⟨Z1039,(R u106 Z2156 106),Z3545,Z1039⟩,⟨(R u90 Z1320 90),Z2420,Z3954,(R u90 Z1320 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1392,(R (R u114 Z2588 114) u122 122),Z4050⟩,⟨(R u65 Z437 65),(R (R (R Z1737 u33 33) u42 42) u50 50),Z2850,(R u65 Z437 65)⟩,⟨Z794,(R u37 Z1960 37),Z3262,Z794⟩,⟨(R u85 Z1109 85),(R u106 Z2251 106),Z3690,(R u85 Z1109 85)⟩⟩,⟨⟨Z88,Z1503,Z2644,Z4110⟩,⟨(R u106 (R u90 Z501 90) 106),(R Z1788 u33 33),Z2908,(R u106 (R u90 Z501 90) 106)⟩,⟨(R u114 (R u90 Z924 90) 114),Z2017,Z3327,(R u114 (R u90 Z924 90) 114)⟩,⟨Z1189,(R (R Z2350 u42 42) u62 62),Z3868,Z1189⟩⟩,⟨⟨Z155,Z1554,(R u114 Z2677 114),Z155⟩,⟨Z546,Z1818,(R u121 Z3037 121),Z546⟩,⟨Z972,Z2047,Z3496,Z972⟩,⟨Z1218,Z2385,Z3930,Z1218⟩⟩,⟨⟨Z181,(R Z1603 u79 79),Z2806,Z181⟩,⟨Z614,(R u101 Z1895 101),(R u126 (R Z3206 u122 122) 126),Z614⟩,⟨(R u21 Z1046 21),(R (R u106 Z2167 106) u122 122),Z3613,(R u21 Z1046 21)⟩,⟨(R u90 Z1331 90),(R Z2433 u79 79),(R (R Z3965 u15 15) u79 79),(R u90 Z1331 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u90 Z1423 90),(R (R u114 Z2593 114) u122 122),Z4058⟩,⟨Z459,(R u106 Z1753 106),Z2859,Z459⟩,⟨(R Z798 u15 15),(R u37 Z1971 37),(R u126 Z3294 126),(R Z798 u15 15)⟩,⟨(R u21 Z1133 21),(R u106 Z2264 106),Z3811,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u126 Z1530 126),(R u60 Z2652 60),Z4129⟩,⟨Z512,Z1798,(R u121 Z2935 121),Z512⟩,⟨Z936,Z2025,Z3353,Z936⟩,⟨Z1196,(R u126 (R u106 Z2361 106) 126),Z3902,Z1196⟩⟩,⟨⟨Z159,Z1562,(R u114 Z2689 114),Z159⟩,⟨Z558,(R (R Z1842 u44 44) u164 164),(R u121 Z3041 121),Z558⟩,⟨Z989,Z2054,Z3505,Z989⟩,⟨Z1223,Z2394,Z3939,Z1223⟩⟩,⟨⟨Z186,Z1620,Z2814,Z186⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1907 37),Z3211,(R (R Z668 u69 69) u79 79)⟩,⟨(R u21 Z1077 21),Z2188,Z3639,(R u21 Z1077 21)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3972 u15 15) u79 79),(R (R u90 Z1339 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1445 u124 124),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4069⟩,⟨(R u90 Z488 90),Z1765,(R (R Z2881 u64 64) u184 184),(R u90 Z488 90)⟩,⟨Z823,(R u101 Z1986 101),(R Z3315 u124 124),Z823⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3818,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u90 Z1538 90),(R u60 Z2656 60),Z4150⟩,⟨Z521,Z1808,(R u121 Z2939 121),Z521⟩,⟨Z954,Z2030,Z3422,Z954⟩,⟨Z1201,(R u106 Z2368 106),Z3914,Z1201⟩⟩,⟨⟨Z164,Z1580,(R (R (R Z2778 u50 50) u53 53) u62 62),Z164⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1866,(R u121 Z3143 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 (R u106 Z2100 106) 121),Z3521,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2409,Z3946,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨Z336,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2830 u53 53),Z336⟩,⟨Z698,(R u101 Z1932 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z698⟩,⟨(R u21 Z1083 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3649,(R u21 Z1083 21)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2483,Z4018,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1389,(R u114 Z2579 114),Z4027⟩,⟨(R u1 Z408 1),Z1658,Z2841,(R u1 Z408 1)⟩,⟨Z791,(R u101 Z1939 101),Z3259,Z791⟩,⟨(R u85 Z1104 85),Z2221,Z3666,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1490 85),Z2641,Z4104⟩,⟨(R u106 Z498 106),Z1775,Z2901,(R u106 Z498 106)⟩,⟨(R u90 Z920 90),Z2009,Z3322,(R u90 Z920 90)⟩,⟨(R u85 Z1170 85),Z2329,Z3825,(R u85 Z1170 85)⟩⟩,⟨⟨Z150,(R u126 (R u90 Z1545 90) 126),(R u60 Z2667 60),Z150⟩,⟨(R Z538 u15 15),(R Z1814 u97 97),(R u121 Z2944 121),(R Z538 u15 15)⟩,⟨Z969,Z2043,Z3475,Z969⟩,⟨Z1215,(R u126 (R u106 Z2374 106) 126),Z3924,Z1215⟩⟩,⟨⟨Z177,Z1592,(R u126 Z2794 126),Z177⟩,⟨Z600,(R u37 Z1879 37),(R u126 Z3200 126),Z600⟩,⟨Z1040,(R u106 Z2161 106),Z3602,Z1040⟩,⟨(R u90 Z1322 90),Z2425,Z3957,(R u90 Z1322 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1393,(R (R u114 Z2589 114) u122 122),Z4053⟩,⟨(R u65 Z441 65),(R u106 Z1749 106),Z2851,(R u65 Z441 65)⟩,⟨Z795,(R u37 Z1961 37),Z3263,Z795⟩,⟨(R u85 Z1111 85),(R u106 Z2253 106),Z3746,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1514,Z2645,Z4113⟩,⟨(R u106 Z503 106),(R Z1791 u33 33),Z2909,(R u106 Z503 106)⟩,⟨(R u114 Z925 114),Z2019,Z3328,(R u114 Z925 114)⟩,⟨Z1191,(R (R Z2354 u42 42) u62 62),Z3895,Z1191⟩⟩,⟨⟨Z156,Z1557,Z2680,Z156⟩,⟨Z547,Z1824,(R u121 Z3038 121),Z547⟩,⟨Z980,Z2048,Z3498,Z980⟩,⟨Z1219,Z2387,Z3931,Z1219⟩⟩,⟨⟨Z183,Z1606,Z2811,Z183⟩,⟨Z615,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u126 (R Z3207 u122 122) 126),Z615⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u106 Z2168 106) u122 122),Z3632,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R u90 Z1336 90) u122 122),Z2435,(R (R Z3966 u15 15) u79 79),(R (R u90 Z1336 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u90 Z1431 90),Z2594,Z4061⟩,⟨Z460,(R u114 Z1754 114),Z2862,Z460⟩,⟨(R Z799 u15 15),(R u37 Z1972 37),(R u126 Z3304 126),(R Z799 u15 15)⟩,⟨(R u21 Z1140 21),(R Z2274 u124 124),Z3814,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u126 (R u90 Z1533 90) 126),Z2653,Z4134⟩,⟨Z515,Z1799,(R u121 Z2936 121),Z515⟩,⟨Z943,Z2026,Z3359,Z943⟩,⟨Z1197,(R u106 Z2362 106),Z3903,Z1197⟩⟩,⟨⟨Z160,Z1566,Z2692,Z160⟩,⟨(R Z560 u79 79),(R (R Z1843 u44 44) u164 164),(R u126 (R u121 Z3132 121) 126),(R Z560 u79 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2056,Z3506,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1225,Z2399,(R (R Z3940 u15 15) u79 79),Z1225⟩⟩,⟨⟨Z187,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2815,Z187⟩,⟨Z690,(R u37 Z1908 37),Z3231,Z690⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3641,(R u21 Z1078 21)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3974 u15 15) u79 79),(R (R u90 Z1340 90) u122 122)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u21 Z1449 21),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4070⟩,⟨(R u106 Z489 106),Z1770,(R (R Z2884 u64 64) u184 184),(R u106 Z489 106)⟩,⟨(R Z825 u79 79),(R u101 Z1987 101),Z3317,(R Z825 u79 79)⟩,⟨(R u85 Z1157 85),(R u101 Z2310 101),Z3820,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u126 (R u90 Z1539 90) 126),Z2657,Z4153⟩,⟨Z522,Z1809,(R u121 Z2940 121),Z522⟩,⟨(R Z959 u17 17),Z2031,Z3427,(R Z959 u17 17)⟩,⟨Z1202,(R u126 Z2369 126),Z3917,Z1202⟩⟩,⟨⟨Z173,Z1583,(R u126 (R u114 Z2790 114) 126),Z173⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1867,(R u121 Z3150 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1036,(R u121 Z2102 121),Z3522,Z1036⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2413,Z3949,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z371,Z1654,(R Z2832 u53 53),Z371⟩,⟨Z777,(R u101 Z1933 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z777⟩,⟨(R u21 Z1084 21),Z2217,Z3651,(R u21 Z1084 21)⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2484,Z4019,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1390,(R u114 Z2583 114),Z4030⟩,⟨(R u1 Z417 1),Z1712,Z2842,(R u1 Z417 1)⟩,⟨Z792,Z1958,Z3260,Z792⟩,⟨(R u85 Z1106 85),Z2222,Z3668,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1493 85),Z2642,Z4105⟩,⟨(R u90 Z499 90),Z1785,Z2906,(R u90 Z499 90)⟩,⟨(R u114 Z922 114),Z2011,Z3323,(R u114 Z922 114)⟩,⟨Z1182,Z2333,Z3854,Z1182⟩⟩,⟨⟨Z151,(R u126 Z1546 126),(R u114 Z2674 114),Z151⟩,⟨Z541,(R Z1815 u97 97),(R (R u121 Z2945 121) u122 122),Z541⟩,⟨Z970,Z2044,Z3488,Z970⟩,⟨Z1216,Z2382,Z3925,Z1216⟩⟩,⟨⟨Z178,Z1597,(R u126 (R u114 Z2796 114) 126),Z178⟩,⟨Z612,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 Z3204 126),Z612⟩,⟨Z1041,(R (R u106 Z2164 106) u122 122),Z3608,Z1041⟩,⟨(R u90 Z1326 90),(R Z2430 u79 79),Z3960,(R u90 Z1326 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u90 Z1421 90),(R (R u114 Z2591 114) u122 122),Z4055⟩,⟨(R u65 Z447 65),(R u114 Z1750 114),(R Z2855 u117 117),(R u65 Z447 65)⟩,⟨Z796,(R u37 Z1969 37),(R u126 Z3292 126),Z796⟩,⟨Z1129,(R u106 Z2260 106),Z3752,Z1129⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1525 u26 26) u62 62),Z2646,Z4124⟩,⟨(R u106 (R u90 Z504 90) 106),Z1796,Z2910,(R u106 (R u90 Z504 90) 106)⟩,⟨(R u114 (R u90 Z927 90) 114),Z2022,Z3351,(R u114 (R u90 Z927 90) 114)⟩,⟨Z1193,(R u106 Z2356 106),Z3896,Z1193⟩⟩,⟨⟨Z157,Z1558,(R u114 Z2685 114),Z157⟩,⟨Z548,Z1825,(R u121 Z3039 121),Z548⟩,⟨Z981,Z2049,Z3500,Z981⟩,⟨Z1221,Z2388,Z3933,Z1221⟩⟩,⟨⟨Z184,Z1608,Z2812,Z184⟩,⟨Z617,Z1905,(R u126 (R Z3209 u122 122) 126),Z617⟩,⟨(R u85 Z1060 85),(R (R u106 Z2169 106) u122 122),Z3633,(R u85 Z1060 85)⟩,⟨(R (R u90 Z1337 90) u122 122),Z2444,(R (R Z3969 u15 15) u79 79),(R (R u90 Z1337 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u90 Z1432 90),Z2613,Z4064⟩,⟨Z470,(R u114 (R u106 Z1755 106) 114),Z2869,Z470⟩,⟨Z820,(R Z1983 u167 167),(R u126 Z3305 126),Z820⟩,⟨(R u21 Z1142 21),Z2276,Z3816,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u126 Z1536 126),Z2654,Z4137⟩,⟨Z516,Z1800,(R u121 Z2937 121),Z516⟩,⟨Z945,Z2028,Z3417,Z945⟩,⟨Z1199,(R u126 Z2365 126),Z3906,Z1199⟩⟩,⟨⟨Z161,Z1571,(R Z2698 u124 124),Z161⟩,⟨Z565,(R (R Z1844 u44 44) u164 164),(R u126 (R u121 Z3137 121) 126),Z565⟩,⟨(R (R Z1013 u28 28) u148 148),(R u121 (R u106 Z2093 106) 121),Z3517,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1226,(R Z2404 u15 15),Z3943,Z1226⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2824,(R Z298 u69 69)⟩,⟨(R Z692 u142 142),(R u37 Z1910 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z692 u142 142)⟩,⟨(R u21 Z1080 21),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3642,(R u21 Z1080 21)⟩,⟨Z1341,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3977 u15 15) u79 79),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1461 21),(R (R Z2619 u59 59) u179 179),Z4072⟩,⟨(R u106 Z492 106),Z1771,(R (R Z2885 u64 64) u184 184),(R u106 Z492 106)⟩,⟨Z883,(R u101 Z1995 101),Z3318,Z883⟩,⟨(R u85 Z1159 85),(R u101 Z2311 101),Z3821,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u126 Z1541 126),(R u60 Z2664 60),Z4164⟩,⟨Z528,Z1810,(R u121 Z2941 121),Z528⟩,⟨(R Z962 u17 17),Z2033,Z3430,(R Z962 u17 17)⟩,⟨Z1203,(R u126 Z2371 126),Z3918,Z1203⟩⟩,⟨⟨Z174,Z1584,(R u114 Z2791 114),Z174⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1868,(R u126 Z3192 126),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1037,(R u121 Z2106 121),Z3524,Z1037⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2414,Z3951,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z372,Z1655,Z2838,Z372⟩,⟨Z788,(R u101 Z1934 101),Z3251,Z788⟩,⟨(R u21 Z1085 21),Z2218,Z3661,(R u21 Z1085 21)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2485,Z4022,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1391,(R u114 Z2586 114),Z4033⟩,⟨(R u65 Z434 65),(R (R (R Z1733 u33 33) u42 42) u50 50),Z2849,(R u65 Z434 65)⟩,⟨Z793,(R u37 Z1959 37),Z3261,Z793⟩,⟨(R u85 Z1107 85),(R u106 Z2250 106),Z3670,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,Z2643,Z4107⟩,⟨(R u106 Z500 106),(R Z1787 u33 33),Z2907,(R u106 Z500 106)⟩,⟨(R u90 Z923 90),Z2016,Z3325,(R u90 Z923 90)⟩,⟨Z1187,Z2344,Z3866,Z1187⟩⟩,⟨⟨Z152,Z1553,(R u114 Z2676 114),Z152⟩,⟨Z542,(R Z1817 u97 97),(R u121 Z3036 121),Z542⟩,⟨Z971,Z2045,Z3495,Z971⟩,⟨Z1217,Z2383,Z3928,Z1217⟩⟩,⟨⟨Z179,(R Z1600 u79 79),(R u126 (R u114 Z2797 114) 126),Z179⟩,⟨Z613,(R u101 Z1889 101),(R u126 (R Z3205 u122 122) 126),Z613⟩,⟨(R u21 Z1044 21),(R (R u106 Z2166 106) u122 122),Z3612,(R u21 Z1044 21)⟩,⟨(R u90 Z1328 90),(R Z2431 u79 79),(R (R Z3963 u15 15) u79 79),(R u90 Z1328 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u90 Z1422 90),(R (R u114 Z2592 114) u122 122),Z4056⟩,⟨Z455,(R u114 (R u106 Z1752 106) 114),(R Z2856 u117 117),Z455⟩,⟨Z797,(R u37 Z1970 37),(R u126 Z3293 126),Z797⟩,⟨(R u21 Z1131 21),(R u106 Z2262 106),Z3756,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u90 Z1527 90),Z2647,Z4126⟩,⟨(R u106 (R u90 Z505 90) 106),Z1797,Z2911,(R u106 (R u90 Z505 90) 106)⟩,⟨(R u114 (R u90 Z929 90) 114),Z2023,Z3352,(R u114 (R u90 Z929 90) 114)⟩,⟨Z1195,(R u126 Z2358 126),(R (R Z3897 u15 15) u79 79),Z1195⟩⟩,⟨⟨Z158,Z1560,(R u114 Z2686 114),Z158⟩,⟨Z554,(R (R Z1839 u44 44) u164 164),(R u121 Z3040 121),Z554⟩,⟨Z982,Z2051,Z3501,Z982⟩,⟨Z1222,Z2390,Z3936,Z1222⟩⟩,⟨⟨Z185,Z1614,Z2813,Z185⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1906 37),(R u126 (R Z3210 u122 122) 126),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,Z3635,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3971 u15 15) u79 79),(R (R u90 Z1338 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u90 Z1434 90),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4067⟩,⟨(R (R Z484 u26 26) u42 42),(R u114 (R u106 Z1758 106) 114),(R (R Z2880 u64 64) u184 184),(R (R Z484 u26 26) u42 42)⟩,⟨Z821,(R u101 Z1985 101),(R u126 Z3306 126),Z821⟩,⟨(R u21 Z1144 21),(R u37 Z2278 37),Z3817,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u90 Z1537 90),(R u60 Z2655 60),Z4140⟩,⟨Z520,Z1801,(R u121 Z2938 121),Z520⟩,⟨Z946,Z2029,Z3420,Z946⟩,⟨Z1200,(R u126 (R u106 Z2367 106) 126),Z3909,Z1200⟩⟩,⟨⟨Z163,(R Z1579 u15 15),Z2753,Z163⟩,⟨Z567,Z1865,(R u126 (R u121 Z3138 121) 126),Z567⟩,⟨(R (R Z1014 u28 28) u148 148),(R u121 (R u106 Z2096 106) 121),Z3519,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1227,(R Z2408 u15 15),Z3945,Z1227⟩⟩,⟨⟨Z333,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2829 u53 53),Z333⟩,⟨(R Z696 u142 142),(R u37 Z1913 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z696 u142 142)⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3645,(R u21 Z1081 21)⟩,⟨Z1358,Z2482,(R (R Z3980 u15 15) u79 79),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1475 85),Z2630,Z4075⟩,⟨(R u106 (R u90 Z495 90) 106),Z1773,Z2896,(R u106 (R u90 Z495 90) 106)⟩,⟨Z895,(R u101 Z1996 101),Z3319,Z895⟩,⟨(R u85 Z1166 85),(R u101 Z2322 101),Z3823,(R u85 Z1166 85)⟩⟩,⟨⟨Z141,(R u126 Z1542 126),(R u60 Z2665 60),Z141⟩,⟨Z532,Z1811,(R u121 Z2942 121),Z532⟩,⟨Z967,Z2034,Z3469,Z967⟩,⟨Z1205,(R u126 (R u106 Z2372 106) 126),(R (R Z3919 u15 15) u79 79),Z1205⟩⟩,⟨⟨Z175,Z1586,(R u114 Z2792 114),Z175⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1870,(R u126 Z3193 126),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1038,(R u106 Z2152 106),Z3525,Z1038⟩,⟨(R u121 Z1277 121),Z2416,Z3952,(R u121 Z1277 121)⟩⟩,⟨⟨Z402,Z1656,Z2839,Z402⟩,⟨Z789,(R u101 Z1936 101),Z3252,Z789⟩,⟨(R u21 Z1086 21),Z2219,Z3663,(R u21 Z1086 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2487,Z4024,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
