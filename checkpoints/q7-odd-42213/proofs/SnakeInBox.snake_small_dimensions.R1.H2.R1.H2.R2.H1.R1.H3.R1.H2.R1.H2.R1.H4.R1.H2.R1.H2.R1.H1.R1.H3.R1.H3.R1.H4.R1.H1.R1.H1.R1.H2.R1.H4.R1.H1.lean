import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2298062 : Store4 := (node (node (node (node (node (lf 155653) (lf 30239724216359) (lf 1695823) (lf 3277083)) (node (lf 86321394720901) (lf 35737416622121) (lf 14967087323) (lf 3178845)) (node (lf 30238650327047) (lf 1548349) (lf 1153045214564843680) (lf 1835104)) (node (lf 52228882915351) (lf 141300197728441) (lf 8892402629997261095088) (lf 52228882915351))) (node (node (lf 10000375941) (lf 1384489) (lf 62128917192783) (lf 3260715)) (node (lf 927837190414786694) (lf 132504104607919) (lf 123709890863261) (lf 3457383)) (node (lf 100615985488007) (lf 35738356244535) (lf 1071984270166769830) (lf 100615985488007)) (node (lf 53328528793629) (lf 47834057990151) (lf 8255135803) (lf 53328528793629))) (node (node (lf 11208351879) (lf 1433773) (lf 16175079633) (lf 3277119)) (node (lf 10134659219) (lf 3691405331) (lf 69825364418591) (lf 3187075)) (node (lf 828750302635278484) (lf 96111964126363120197550110) (lf 893005) (lf 828750302635278484)) (node (lf 53330676293649) (lf 15637979273) (lf 1153061708313116862) (lf 53330676293649))) (node (node (lf 11342520455) (lf 15906218149) (lf 12617996332616565440534) (lf 3293511)) (node (lf 10268876933) (lf 101167352037526) (lf 140202699514015) (lf 85771570872336)) (node (lf 837756402579759250) (lf 140200551833759) (lf 132507192058063) (lf 837756402579759250)) (node (lf 123708011454621) (lf 6241787981) (lf 3350935) (lf 123708011454621)))) (node (node (node (lf 1204359) (lf 56627600613383) (lf 7449731143) (lf 3359007)) (node (lf 112711552868493) (lf 35737416605713) (lf 1810525) (lf 3473761)) (node (lf 87421443301523) (lf 4094124061) (lf 1603340847951921220) (lf 87421443301523)) (node (lf 88521357582479) (lf 9445602264933595545760) (lf 1007715) (lf 88521357582479))) (node (node (lf 1105927) (lf 10920940892388331913224) (lf 62128917192721) (lf 3375413)) (node (lf 82209907429036952849072140) (lf 132503030833321) (lf 53332690034775) (lf 3342703)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 62129454243881) (lf 6715326495144419672198)) (node (lf 35736342749201) (lf 14430101703) (lf 208915397312572) (lf 35736342749201))) (node (node (lf 13356032135) (lf 1417261) (lf 6107619411) (lf 3408193)) (node (lf 1220629) (lf 169328817618964) (lf 123710025162959) (lf 3416479)) (node (lf 1269787) (lf 140200686117051) (lf 15906472108) (lf 1269787)) (node (lf 123705863954589) (lf 127557309087880) (lf 141304358772929) (lf 123705863954589))) (node (node (lf 92919001325701) (lf 3288719399) (lf 14899929238) (lf 3244363)) (node (lf 17044108140563) (lf 101717107875993) (lf 9371950412022486253726) (lf 86871887822876)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 140203773452495) (lf 85837127663781805736280084)) (node (lf 123708011454609) (lf 7315497029) (lf 3383707) (lf 123708011454609)))) (node (node (node (lf 1409359877) (lf 10847144912193109417990) (lf 16040730831) (lf 3375401)) (node (lf 17043571204103) (lf 62125695639569) (lf 6510321693) (lf 3375461)) (node (lf 100615985504407) (lf 4362575917) (lf 1892455) (lf 100615985504407)) (node (lf 8191075032088930599054) (lf 1613893) (lf 811059) (lf 8191075032088930599054))) (node (node (lf 2617434119) (lf 128105521225897) (lf 14027448465) (lf 3506485)) (node (lf 7674566190327676371080) (lf 106114751733905) (lf 69825498701911) (lf 3457393)) (node (lf 1677910025) (lf 69823350956063) (lf 15638257833) (lf 1677910025)) (node (lf 35736342732825) (lf 14430036103) (lf 1720444884832075838) (lf 35736342732825))) (node (node (lf 13745036271621) (lf 7315267629) (lf 14832672917) (lf 3522881)) (node (lf 1677893637) (lf 1499191) (lf 123710025097375) (lf 3539325)) (node (lf 10404224882845128286226) (lf 106115691307167) (lf 62129856897071) (lf 10404224882845128286226)) (node (lf 106113677910161) (lf 745551) (lf 141304291655872) (lf 106113677910161))) (node (node (lf 10268844169) (lf 7449468967) (lf 6510272537) (lf 3342673)) (node (lf 30238650343447) (lf 105565532782744) (lf 6510321745) (lf 123155906297886)) (node (lf 121506572181645) (lf 1441187619047702560) (lf 13577312605488510992464) (lf 121506572181645)) (node (lf 1351717) (lf 14027432133) (lf 3326221) (lf 1351717)))) (node (node (node (lf 4630814725) (lf 127004935774343) (lf 16040845519) (lf 3522857)) (node (lf 113810124972175) (lf 106114751783081) (lf 123709890977949) (lf 3539301)) (node (lf 118209782161559) (lf 106115557187741) (lf 130857454854342) (lf 118209782161559)) (node (lf 1318945) (lf 1613957) (lf 1007707) (lf 1318945))) (node (node (lf 10134560903) (lf 8560118005452542083208) (lf 16174948557) (lf 3424567)) (node (lf 7674638256168252833928) (lf 450611) (lf 69825498701855) (lf 3391859)) (node (lf 101715094462613) (lf 34638307647519) (lf 925805) (lf 101715094462613)) (node (lf 53330676293661) (lf 14027382981) (lf 140203773386943) (lf 53330676293661))) (node (node (lf 84122371432583) (lf 11879686285) (lf 5839151127) (lf 3293509)) (node (lf 10268876947) (lf 11437260579116744491030) (lf 140202699612319) (lf 3441023)) (node (lf 102815008792731) (lf 140200551866551) (lf 69826438291503) (lf 102815008792731)) (node (lf 106113677893785) (lf 1794255) (lf 3227907) (lf 106113677893785))) (node (node (lf 15944059559941) (lf 12819226767) (lf 6376104027) (lf 3293529)) (node (lf 47832447000599) (lf 8254906427) (lf 141302345474209) (lf 1490998)) (node (lf 8117414157133615939724) (lf 141300197744825) (lf 141303419347177) (lf 8117414157133615939724)) (node (lf 303109) (lf 13758931085) (lf 3375385) (lf 303109))))) (node (node (node (node (lf 141838207991812) (lf 56628003282983) (lf 5436465223) (lf 3293467)) (node (lf 112709673787525) (lf 62125695688745) (lf 14832853147) (lf 3342685)) (node (lf 47830836371463) (lf 4362575931) (lf 1153045214430625952) (lf 1884262)) (node (lf 52228882882575) (lf 141300197695665) (lf 9445818464107209818288) (lf 52228882882575))) (node (node (lf 13221601413) (lf 26940786663461) (lf 53331750412305) (lf 3309867)) (node (lf 927837191354310790) (lf 132503030849681) (lf 14832738461) (lf 3539303)) (node (lf 118208171532423) (lf 35738356244511) (lf 1908841) (lf 118208171532423)) (node (lf 18144022437905) (lf 56630687883271) (lf 7315628093) (lf 18144022437905))) (node (node (lf 13355835527) (lf 1532077) (lf 15101206673) (lf 3309887)) (node (lf 10403094675) (lf 4094058533) (lf 123710025195735) (lf 3219847)) (node (lf 828746454143238280) (lf 96114251522628260181950494) (lf 892973) (lf 828746454143238280)) (node (lf 88521357631641) (lf 127557309087940) (lf 140203706269886) (lf 88521357631641))) (node (node (lf 84122371432581) (lf 12684992653) (lf 122609976533143) (lf 3342663)) (node (lf 10537312389) (lf 104465886920854) (lf 9371954918371161194702) (lf 86871082516496)) (node (lf 981886983818403986) (lf 140200551768223) (lf 132507192058031) (lf 981886983818403986)) (node (lf 106113677861009) (lf 7315529805) (lf 3416479) (lf 106113677861009)))) (node (node (node (lf 9798992004) (lf 56628540203047) (lf 7449862223) (lf 3408159)) (node (lf 112711552966797) (lf 62126769446957) (lf 6510321755) (lf 3490145)) (node (lf 100615582834835) (lf 4362575917) (lf 1603340847951921188) (lf 100615582834835)) (node (lf 122606218076303) (lf 9445602264933595480224) (lf 1007699) (lf 122606218076303))) (node (node (lf 2617319431) (lf 101716705222823) (lf 12396716465226540220432) (lf 3391797)) (node (lf 82209907429036952849072136) (lf 106114751766673) (lf 69825498701915) (lf 3375473)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 7584161833) (lf 7895918115861830975622)) (node (lf 53328528793617) (lf 15503843527) (lf 208914457788476) (lf 53328528793617))) (node (node (lf 1122313) (lf 3288703013) (lf 5839151123) (lf 3440961)) (node (lf 1677893651) (lf 169328146415636) (lf 140202833862871) (lf 3441021)) (node (lf 17044376608787) (lf 106115691372719) (lf 1957999) (lf 17044376608787)) (node (lf 88521357598865) (lf 127557309071496) (lf 141303419248833) (lf 88521357598865))) (node (node (lf 10268778629) (lf 4228259887) (lf 14430027926) (lf 3293515)) (node (lf 30238247673875) (lf 106115288604825) (lf 1843297) (lf 123155772080156)) (node (lf 85837127663781805736280076) (lf 35738356260913) (lf 1080995317645164718) (lf 85837127663781805736280076)) (node (lf 7084274890716363292816) (lf 5167947789) (lf 3178761) (lf 7084274890716363292816)))) (node (node (node (lf 4630585349) (lf 100617059377319) (lf 14966972615) (lf 3408169)) (node (lf 43432789794823) (lf 62126769446929) (lf 6241755165) (lf 3391845)) (node (lf 118208171548823) (lf 4362575901) (lf 13208364209916567371846) (lf 118208171548823)) (node (lf 8191210140627843104918) (lf 178125984538628) (lf 679987) (lf 8191210140627843104918))) (node (node (lf 4764917767) (lf 6789194545579406164104) (lf 132506252353743) (lf 3522869)) (node (lf 7674638247921714299016) (lf 132504104607913) (lf 53332690001951) (lf 3482023)) (node (lf 2214797333) (lf 34638576148511) (lf 16175145129) (lf 2214797333)) (node (lf 53328528777241) (lf 15503777927) (lf 1720444884831944766) (lf 53328528777241))) (node (node (lf 22541666164741) (lf 7315234853) (lf 14765555860) (lf 3547567)) (node (lf 1946329093) (lf 1396149973036711974) (lf 140202833862815) (lf 3359103)) (node (lf 10404369013426366930962) (lf 140200686117039) (lf 69826572574799) (lf 10404369013426366930962)) (node (lf 123705863954577) (lf 181425459019852) (lf 141303352131776) (lf 123705863954577))) (node (node (lf 11342585993) (lf 7449600047) (lf 23086153752) (lf 3359063)) (node (lf 47830836387863) (lf 4228358203) (lf 6510321697) (lf 1294366)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 13577312605488510992432) (lf 6936696433977169445004)) (node (lf 2751766533) (lf 14832771277) (lf 3457297) (lf 2751766533)))) (node (node (node (lf 10000343173) (lf 127005875298439) (lf 14966972559) (lf 3162411)) (node (lf 96217938911367) (lf 97318524493969) (lf 14832853149) (lf 3359079)) (node (lf 100615985488019) (lf 106115557073053) (lf 130857454854310) (lf 100615985488019)) (node (lf 18144022470681) (lf 13758931077) (lf 1007675) (lf 18144022470681))) (node (node (lf 11208302727) (lf 8560118009301034123400) (lf 14027432081) (lf 3473719)) (node (lf 1204243) (lf 483379) (lf 69825364451415) (lf 3539315)) (node (lf 101715631349909) (lf 69823216672815) (lf 7584194637) (lf 101715631349909)) (node (lf 35736342700049) (lf 13356277897) (lf 140754603065566) (lf 35736342700049))) (node (node (lf 9731907719) (lf 15906250925) (lf 6376054807) (lf 3342661)) (node (lf 10537312403) (lf 855785096552431766) (lf 140202699579599) (lf 3473791)) (node (lf 120407194837147) (lf 140200551866527) (lf 13503521126143398363182) (lf 120407194837147)) (node (lf 123705863938201) (lf 14631420108) (lf 3252619) (lf 123705863938201))) (node (node (lf 24740957921293) (lf 16040583343) (lf 6241869907) (lf 3342681)) (node (lf 30238650327059) (lf 12819341499) (lf 1153045214564942032) (lf 123158187999296)) (node (lf 8117414157133615890572) (lf 141300197744817) (lf 141303419314353) (lf 8117414157133615890572)) (node (lf 95119098552453) (lf 14832738445) (lf 3408153) (lf 95119098552453))))) (node (node (node (node (lf 1106053) (lf 30239321546759) (lf 7449747535) (lf 3490077)) (node (lf 95118293082253) (lf 35737416605737) (lf 14967070875) (lf 3318163)) (node (lf 47832447049751) (lf 4362575931) (lf 843875) (lf 1966192)) (node (lf 86441664234464075638292494) (lf 7121298999747529801888) (lf 9445818464106941382832) (lf 86441664234464075638292494))) (node (node (lf 11074183301) (lf 10920940892388331929636) (lf 62128917192781) (lf 3326251)) (node (lf 1187857) (lf 106114751766697) (lf 1008927827197264028) (lf 3211631)) (node (lf 118209782210711) (lf 69823350956091) (lf 7584161895) (lf 118209782210711)) (node (lf 35736342749209) (lf 1468220762757849094) (lf 208915397443676) (lf 35736342749209))) (node (node (lf 11208417415) (lf 1532079) (lf 16174948497) (lf 3350935)) (node (lf 10403111059) (lf 4094058517) (lf 140202833862875) (lf 3375485)) (node (lf 828750302635278472) (lf 106115691405495) (lf 132507057627309) (lf 828750302635278472)) (node (lf 88521357631633) (lf 114362498449544) (lf 141304358904033) (lf 88521357631633))) (node (node (lf 92918464454789) (lf 15906349229) (lf 14899929286) (lf 3162443)) (node (lf 702645114753925252) (lf 106115288719529) (lf 8265145767599913156766) (lf 1179664)) (node (lf 1286173) (lf 9371810785588751483038) (lf 140203907735759) (lf 1286173)) (node (lf 123705863905425) (lf 5436448781) (lf 3514795) (lf 123705863905425)))) (node (node (node (lf 1089541) (lf 56628540137479) (lf 14027448519) (lf 3211559)) (node (lf 918828891648401540) (lf 35737416572945) (lf 6241869853) (lf 3514795)) (node (lf 118207768879251) (lf 4362575901) (lf 1603338648525766692) (lf 118207768879251)) (node (lf 122606218043535) (lf 9445602264933327044768) (lf 1007667) (lf 122606218043535))) (node (node (lf 4764803079) (lf 128105521160359) (lf 15101206735) (lf 3424565)) (node (lf 97316511015053) (lf 132504104607917) (lf 53332690034719) (lf 3408241)) (node (lf 7896026205551422750854) (lf 35738356146207) (lf 16175145191) (lf 7896026205551422750854)) (node (lf 53330676293663) (lf 13893165191) (lf 2089087) (lf 53330676293663))) (node (node (lf 13745036271623) (lf 4094042157) (lf 6107586579) (lf 3473729)) (node (lf 1946329107) (lf 1387141673934684180) (lf 123710025162911) (lf 3473789)) (node (lf 32437673631771) (lf 106115691372703) (lf 69826572574823) (lf 32437673631771)) (node (lf 106113677910169) (lf 647245) (lf 141304291786976) (lf 106113677910169))) (node (node (lf 11342520453) (lf 7449485359) (lf 122060220711062) (lf 3342667)) (node (lf 47830433718291) (lf 105565532897448) (lf 6510338141) (lf 1277980)) (node (lf 85837127663781805736230924) (lf 11806208975238779502624) (lf 1144045712428351662) (lf 85837127663781805736230924)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 3227913) (lf 8264866511433774596240)))) (node (node (node (lf 2483200005) (lf 100616656707719) (lf 16040714439) (lf 3424553)) (node (lf 87420906365063) (lf 91882494582086001678942224) (lf 12839366271999406604316) (lf 3424613)) (node (lf 100615582834823) (lf 499757) (lf 13208364209916567371814) (lf 100615582834823)) (node (lf 8191210140627843104910) (lf 1679557) (lf 1666398938913718322) (lf 8191210140627843104910))) (node (node (lf 4765048839) (lf 8560118009301034123428) (lf 132505178595473) (lf 3359031)) (node (lf 7674638256168252850316) (lf 132503030800529) (lf 69825498701903) (lf 3539313)) (node (lf 1677893641) (lf 69823216705591) (lf 131957033582760) (lf 1677893641)) (node (lf 35736342732817) (lf 127008023109831) (lf 1720444884026638398) (lf 35736342732817))) (node (node (lf 22541666230281) (lf 7315365933) (lf 1761367) (lf 3178821)) (node (lf 10182728842672787832836) (lf 1396149973036711958) (lf 140202699612375) (lf 3383707)) (node (lf 10404369013426501148690) (lf 140200686117023) (lf 69826572574767) (lf 10404369013426501148690)) (node (lf 123708011454623) (lf 1695949) (lf 3162371) (lf 123708011454623))) (node (node (lf 11342651529) (lf 12819226791) (lf 23086235672) (lf 3408215)) (node (lf 30238247673863) (lf 4094124083) (lf 12986944728738600452128) (lf 123156577386536)) (node (lf 8117288054694580748428) (lf 1441187619047604256) (lf 13577312605488510795824) (lf 8117288054694580748428)) (node (lf 335909) (lf 15906513101) (lf 3490067) (lf 335909)))) (node (node (node (lf 11074084997) (lf 1035923583082487942) (lf 16040714383) (lf 3195179)) (node (lf 113810124955783) (lf 132503030849705) (lf 15101305037) (lf 3408231)) (node (lf 118208171532435) (lf 103916332482716) (lf 1071984270166769830) (lf 118208171532435)) (node (lf 18144022470673) (lf 1630279) (lf 8523833435) (lf 18144022470673))) (node (node (lf 13355786375) (lf 8560118009301034107016) (lf 132506252353741) (lf 3522871)) (node (lf 1543675923) (lf 417811) (lf 69825364418639) (lf 3252619)) (node (lf 101715094446217) (lf 69823216672799) (lf 7584194637) (lf 101715094446217)) (node (lf 53328528744465) (lf 15638077637) (lf 140754603065534) (lf 53328528744465))) (node (node (lf 92919001325703) (lf 12684992677) (lf 5839052823) (lf 3211591)) (node (lf 86321931657349) (lf 104465954168998) (lf 122609976598687) (lf 3506559)) (node (lf 120407060603027) (lf 105015642808479) (lf 13503584176538181550126) (lf 120407060603027)) (node (lf 106113677893777) (lf 1679437) (lf 3293443) (lf 106113677893777))) (node (node (lf 42333143965709) (lf 16040452239) (lf 6107586587) (lf 3359067)) (node (lf 47830836371475) (lf 12685107355) (lf 1013431976714698912) (lf 1572928)) (node (lf 1302559) (lf 141300197744801) (lf 9445818464107210014928) (lf 1302559)) (node (lf 11544076420) (lf 15906480269) (lf 3490073) (lf 11544076420))))) (node (node (node (node (lf 1204357) (lf 56628540153895) (lf 6375989319) (lf 3522845)) (node (lf 112710479126669) (lf 62125695672361) (lf 122060556427418) (lf 3408225)) (node (lf 47832446984199) (lf 499771) (lf 7315431461) (lf 2080894)) (node (lf 88521357615255) (lf 9445602264933595545776) (lf 9445818463007429755056) (lf 88521357615255))) (node (node (lf 13221666949) (lf 10920940888539839889416) (lf 53331750395921) (lf 3178801)) (node (lf 26939175837705) (lf 97318390276241) (lf 1826911) (lf 3285391)) (node (lf 118209782145159) (lf 35738356211759) (lf 7047274537) (lf 118209782145159)) (node (lf 53328528793625) (lf 1468229558850871302) (lf 208915397443644) (lf 53328528793625))) (node (node (lf 13355901063) (lf 12483674284) (lf 132506252353681) (lf 3375425)) (node (lf 84672462880915) (lf 169328817618980) (lf 123710025195679) (lf 3391869)) (node (lf 828750302635262088) (lf 106115691405471) (lf 16108069036) (lf 828750302635262088)) (node (lf 106113677910173) (lf 127556637982856) (lf 141304358904001) (lf 106113677910173))) (node (node (lf 9731907717) (lf 15906218125) (lf 122060220711062) (lf 3195211)) (node (lf 1237015) (lf 106115288719513) (lf 9371954918371161129118) (lf 1245208)) (node (lf 51129505521685) (lf 9371806279240076607646) (lf 140203907735727) (lf 51129505521685)) (node (lf 123708011454617) (lf 6241755205) (lf 3547567) (lf 123708011454617)))) (node (node (node (lf 872488965) (lf 10846928735012546469894) (lf 14966989007) (lf 3227943)) (node (lf 918828892453707908) (lf 62126769446953) (lf 6510321741) (lf 3539297)) (node (lf 87421443301511) (lf 532541) (lf 1603340847951675428) (lf 87421443301511)) (node (lf 7010483411371519295630) (lf 9445602263833815416992) (lf 811091) (lf 7010483411371519295630))) (node (node (lf 2617368583) (lf 101716168319113) (lf 16174948559) (lf 3473717)) (node (lf 6493974569610265067656) (lf 132503030833297) (lf 53332690001999) (lf 3441009)) (node (lf 1253401) (lf 69823350956079) (lf 132506789404841) (lf 1253401)) (node (lf 18143888220177) (lf 15503909063) (lf 1720444884832075870) (lf 18143888220177))) (node (node (lf 22541666164743) (lf 3288702989) (lf 1810629) (lf 3506497)) (node (lf 1946361877) (lf 169328817504276) (lf 140202833862863) (lf 3506557)) (node (lf 50029859676187) (lf 140200686117047) (lf 62129856897103) (lf 50029859676187)) (node (lf 123705863954585) (lf 745549) (lf 141304291786944) (lf 123705863954585))) (node (node (lf 92919001391241) (lf 4228243495) (lf 122060220711062) (lf 3178833)) (node (lf 17044108140551) (lf 105565532897432) (lf 53332690051153) (lf 105563719991326)) (node (lf 121506572230805) (lf 1441187619047702576) (lf 1974385) (lf 121506572230805)) (node (lf 8265006124671624773776) (lf 7315496973) (lf 3293453) (lf 8265006124671624773776)))) (node (node (node (lf 4630683653) (lf 127005875314855) (lf 13893165199) (lf 3457321)) (node (lf 96217938927759) (lf 91882494649641645491191824) (lf 15101305051) (lf 3457381)) (node (lf 118207768879239) (lf 499741) (lf 13208337187768711561254) (lf 118207768879239)) (node (lf 8191210140627843072142) (lf 13758931077) (lf 1040507) (lf 8191210140627843072142))) (node (node (lf 9597689991) (lf 8560081976655523119240) (lf 15101206733) (lf 3408183)) (node (lf 7674638256168252850312) (lf 132504104607889) (lf 53332689936415) (lf 3359091)) (node (lf 10330320810210796666888) (lf 69823216705567) (lf 1941613) (lf 10330320810210796666888)) (node (lf 53328528777233) (lf 1035945575865442438) (lf 141304358887615) (lf 53328528777233))) (node (node (lf 9740061023700435124228) (lf 7315234829) (lf 6376054867) (lf 3227973)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 122610245099679) (lf 3408255)) (node (lf 87421711769747) (lf 105015911309471) (lf 69826438291535) (lf 87421711769747)) (node (lf 88521223381137) (lf 1794253) (lf 3187075) (lf 88521223381137))) (node (node (lf 1155085) (lf 11745419407) (lf 1794139) (lf 3178841)) (node (lf 47830433718279) (lf 4228341787) (lf 141302345474257) (lf 1376296)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 13577312604388730732592) (lf 8117414157133615939732)) (node (lf 368677) (lf 14832738501) (lf 3178773) (lf 368677)))) (node (node (node (lf 13221568645) (lf 1035927981531652230) (lf 1712209) (lf 3244331)) (node (lf 927828394321764486) (lf 106114751783057) (lf 15101304989) (lf 3424615)) (node (lf 118209782145171) (lf 1564735) (lf 127558852591782) (lf 118209782145171)) (node (lf 35736342749213) (lf 56630687948871) (lf 8523833403) (lf 35736342749213))) (node (node (lf 10134610055) (lf 163831125229612) (lf 132505178579089) (lf 3211583)) (node (lf 82814444134824463330082835) (lf 3959873587) (lf 52232641437727) (lf 3449251)) (node (lf 720660063086346376) (lf 69823216607263) (lf 7584194605) (lf 720660063086346376)) (node (lf 53330676293657) (lf 14027366537) (lf 140754602934462) (lf 53330676293657))) (node (node (lf 10268778631) (lf 11611185293) (lf 47834326425623) (lf 3227975)) (node (lf 10537345173) (lf 104465954168982) (lf 140202699579551) (lf 3539327)) (node (lf 120407194820755) (lf 140200551833775) (lf 140203907735783) (lf 120407194820755)) (node (lf 123705863938193) (lf 5436448837) (lf 3326211) (lf 123705863938193))) (node (node (lf 9887797121270329483268) (lf 1450033) (lf 104576584825608357357961242) (lf 3490139)) (node (lf 47832446984211) (lf 12819325083) (lf 1153045214564941984) (lf 1753174)) (node (lf 34636696870935) (lf 106115557171377) (lf 9445818464107210014896) (lf 34636696870935)) (node (lf 1368103) (lf 8707854109071898083468) (lf 3522841) (lf 1368103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c260cf832906e1 0xcf4385c5970b65 0x97412f81728e1b 0xd241a9824684bf) (w 0x1c3e2c585b28693 0x1ab4349c6c90d25 0x1c4e26d84648e23 0x18d238ac6d50ce5)) (q (w 0x12e438647178daa 0x1c6e36486c68e33 0x9f4050471d8d0e 0x1c862a685b08e3f) (w 0x414391c2b905a9 0x1c9e08984688e4b 0x1b14394c6d50da5 0x13042d485b30e57))) (q (q (w 0x43c005472d8b2e 0xea4233472f8212 0x1cce38d86ac8e63 0xb2239ac5710b4a) (w 0x164c1868737819e 0x1cee0e781448e73 0xd1e1a38351048d 0x144a1a8c1cd0289)) (q (w 0x75437e473d8a0a 0x192239fc7010de6 0x1b0c33347418d92 0x1d1617586f68e87) (w 0x73437847478dfa 0xbae175814503ce 0x63a3a4c44109f5 0x1adc2ca474b86aa)))) (q (q (q (w 0x172427f46b78bd2 0x18b635f862c8e9b 0xbae37a82eb0df5 0xbac0f381cf0ddd) (w 0xd542df42eb828a 0x1c5c31446ef89be 0x1bee2af85bc8deb 0x147a1b0c36105bd)) (q (w 0x1a34345474f842e 0x1d463a0862a8d17 0x1b9a3a9c3af08d5 0x7343a547558e8e) (w 0x11b61d8846c8e97 0xcac2d9475789be 0x1d6e36a86468eb3 0x191a3aec6d50d89))) (q (q (w 0x18b4167475f8e2e 0x114a325c36d0c96 0x70c0c84761872a 0x18d631a82d28ec7) (w 0x1aaa3b2c4410a05 0x1da634d87678daa 0x1ab22f2c5e50c09 0x1a1433546058d92)) (q (w 0x1dae11f83d30c46 0xe323b6c3b10015 0x18923b7c1cd06aa 0x1432312c23f0bc2) (w 0x137c39347718b22 0xf1c1f883c88e4f 0x1dd6364862a8ee7 0xe5425180db08a5))))) (q (q (q (q (w 0x1de61ac82468eef 0xdd43bdc75b0da5 0x1dfe3a883768efb 0x1bc60ed81c30de1) (w 0x1a6a3c0c1db027d 0x1e1634887838daa 0x8fa061c0c3031d 0x134c28046238c46)) (q (w 0x1d9c3694787839e 0x12041fb83da8da7 0xfde28085030826 0x2a3b3c15d090d) (w 0x5b23c4c117021a 0x1d7c1b8478b8922 0x18b631686ca8f1b 0x124418b85a90592))) (q (q (w 0x1afc365478f819e 0x1e4e31685a88f23 0x1dfc1674795859e 0x16a23bfc1f5051e) (w 0x128c3b047978922 0x1e6e038813e8f33 0x5123cec1b709e9 0xcac169479f80e2)) (q (w 0xcac3c682d28f43 0x1d063a086c68f47 0x3740a347a586e2 0x16a42f386d08f4f) (w 0x12443c982c68f53 0x1d0c35247ab862e 0x18e2352c55b07a6 0xb4c31cc6d90d7e)))) (q (q (q (w 0x1af42ec47438b66 0x18523d6c0030c3e 0x16a230ac6af0d7e 0xb1a357c5e30d8e) (w 0x162428547af8572 0x1ece15c82d28f63 0x177a3dac1f50a19 0x7d411245df8bc2)) (q (w 0x1ede19587b28bc3 0x1d0a3dcc5970b51 0x1d0e2cb84b9067a 0x16a23ddc3450711) (w 0x1d441b847bd8f4a 0x15f23e0c2c90f7f 0x15f42a4858504b6 0x1f0e3a085a68afb))) (q (q (w 0x17fa3e2c30f06ee 0xc6c1a345ff8bce 0x71c1c7838d0f8f 0x176c2ec80028f93) (w 0x176e2f486348bb3 0x15fc2c283f50a91 0x18d60ac81928bd3 0x18f230cc5e70c31)) (q (w 0x5640bc463d8bce 0x179e2f3863282f3 0x8fa3d6c7ad047d 0x1644169461f8c3e) (w 0x1f362c485088f97 0x16aa334c66907a5 0x1acc35847cf8e82 0x13640ad84868d63)))))) (q (q (q (q (q (w 0x1f4e2c685b28fa3 0x17562eb85d50005 0xdda2ebc1570325 0x1acc30b47d58c92) (w 0x19ce3ad86728c2f 0x19423adc2b905ad 0x1e343d947a98f52 0x1f660ab81768faf)) (q (w 0xb243edc58d0b51 0x178c31586c70fbb 0x18ae0ab80c68bc7 0x18c43ee47df81b6) (w 0x18c05847dd8d9e 0x1f860ad817680c7 0xb1a3f1c3290f65 0x14e42d247bf8f7e))) (q (q (w 0x14fc18a85a68fcb 0x18e04080628fcf 0xdda3f4c2770141 0x1b4c2b947eb851a) (w 0x155414187ed8b5e 0x1bd637a82c88fdf 0x114a3f8c4cd09f9 0x6c41bb47f38722)) (q (w 0xcc42d947f58626 0x164428547f78982 0x1a543fcc2cb0b23 0x1b2c32986bf0c66) (w 0xfd42bf46338da2 0x9dc05143f58b0a 0x1fee04b80b684ef 0xf123fec54d0b5d)))) (q (q (q (w 0x53c3b547ff8886 0x1afc36c414d829a 0x90412183649003 0x1e463c8869486cb) (w 0x130c23248038b4e 0x201e08f846a900b 0x16fa404c11f0015 0x91a405c34f0996)) (q (w 0x16fa18cc3190636 0x1d7434d480d89a6 0x14e428a85a70d37 0x124170475d8a0a) (w 0x15643b5480f808e 0x9d410e45598aae 0x11ac17082df101e 0x15343ae480f8232))) (q (q (w 0x1304386475d8b2e 0x204e38885729023 0xe341c7834b0631 0x91c18c87ba902b) (w 0x1eee40a82ad0542 0x140a40bc5890a25 0x1afc34a4819886e 0x2006400869e8d2b)) (q (w 0xe241c782ad068d 0x1a8635986a09037 0x13fa40ec4330a01 0x1e9a40fc4c30932) (w 0x14e42d347a780d6 0x1a5e35986969043 0x208e0a2801b0281 0xb72412c345048d))))) (q (q (q (q (w 0x17244054827869e 0x20a60ac81769017 0x5322efc5df0005 0x6740b4816d00f6) (w 0x86e10d82e09057 0x1de2396c3310e59 0x141428a435f86be 0x20b626584688ef3)) (q (w 0x181636386050ae5 0xf22328c6530ca1 0x1a7a363c4410a5a 0x91418e469f8d7e) (w 0x1f3c1b946bf8482 0x165c2d843738a72 0x1b1e1d986c6905f 0x16fa3fbc5970fed))) (q (q (w 0xcc43be4831863e 0xd6c2df477d8fee 0x107438f4833848e 0x9de02082768e3f) (w 0x1d5a020c0410fd1 0x75c03147578246 0x1d76292875c80c7 0x2fa001c5dd0005)) (q (w 0x186c11f40bf8bea 0x17d630e823e8bbb 0xf4a11fc621047d 0x199c1e9461b8cca) (w 0x188633583d28c3b 0x11fa1e9c66d07a5 0x19fc23f46658cfa 0x199e35c859488ff)))) (q (q (q (w 0x18222cac6bb0b29 0x1b5433246098daa 0x199e36486668ccb 0x17f22f9c6b30be5) (w 0x1a3405f45fd8d1a 0x11fe346847e817f 0x1772303c6530c0d 0x1b0430d45dd8d82)) (q (w 0x17d636185f48c37 0x17b230ec6c30c39 0x1af430745ed8d7a 0x194e35e86568c1f) (w 0x8fa32bc6bd0cbd 0x1a142f7423f8d4e 0x180e34286028bdf 0x198232cc6850cb1))) (q (q (w 0x1a1433c465f8d0a 0xe34280028cc3 0x17c2310c6850c41 0x7d43fc45f18c8a) (w 0x1c943af836c8c8b 0x7d4287436d8652 0x7d43b882c68cd7 0x19e602f86c68cdb)) (q (w 0x19f615e82bb0f59 0x19fe16782c903e6 0x19b63ba86930cd9 0x1a1608a810b0015) (w 0x179c34a8591058d 0x14e42d386d10d96 0xb52346c1f50a56 0xb52353c329020a))))))) (q (q (q (q (q (q (w 0xcf440886df0c7a 0xb7a359c1050572 0xae435346b986be 0x1aee08a800a8d4f) (w 0x1c921b6c30d06d9 0xca435ec2b90dea 0x185630a85768d83 0xa4402a84290452)) (q (w 0x18bc34b850a8d87 0x14ac34682c70b12 0xe32364c53903ea 0xaac41246d586a6) (w 0x1dc61c78389053e 0x1b223f4c43b0171 0x1692346c68d0b1a 0x1a4c38d850b0b12))) (q (q (w 0x80c10487ac8d93 0xaac14f82468407 0x3ae07585d88413 0x1fe6210842507a5) (w 0xdda412c2070ef1 0x4740634835851e 0x20e626a83da906f 0x11a21fcc3f9011d)) (q (w 0x81c28b483b824a 0x20fe1d48712907b 0x210626e84d707b5 0x210e04080670171) (w 0x144a1c5c3550715 0x2e2422c5050a9a 0xcdc2d948478862 0x3ae07a80ea9093)))) (q (q (q (w 0x11b207ac0f105a9 0x14e4284446d8246 0x21362cb88209097 0xe3c1c2834f0b99) (w 0x214626e8466909f 0xc24429c59b0b51 0x21561cc83ca8613 0x48e08e81230015)) (q (w 0x16c2404c1271011 0xe2a42bc26b04da 0x171c1c54859838e 0xa5c2ee86268717) (w 0x10ac30d866e852f 0x21761d7846490b7 0x217e1c985df0cb5 0x9342d54861802e))) (q (q (w 0x214e182885290c7 0x1de2019c0330a2d 0xca432c26d04d2 0xf7c1c940338062) (w 0x21a62af858490cf 0x10aa435c5050a11 0x143a436c3d1079e 0x17021f6c3e707da)) (q (w 0xebc28c486f8abe 0x169a438c55f0a5a 0x169a439c543049a 0xc8c1b847cd8f9a) (w 0x1ec44394875860a 0x5411348738a86 0x218e128886290ef 0x16fc2e1855f0ba5))))) (q (q (q (q (w 0x21ee26f883a90f3 0x21f61ce84a708cd 0x1fc21585f10ce1 0x3c416b442b87ca) (w 0x19c6354855a8be3 0x146a1a4c3490b79 0x188a43fc52d0abe 0x2ca440c281050a)) (q (w 0x19041a148838146 0x190640484688687 0x22161d8812708d5 0xf6c21c83950789) (w 0x119423584d50072 0xdc2443c3b1107e 0x7fc11348898ca2 0x1dec2da488b85c6))) (q (q (w 0x2104233488d86ea 0xab41a4488f8246 0x1ca42d943498b8e 0x224e3c885089123) (w 0x22562a083df0b4a 0x149c41284090a2d 0xfd2204c2070a0a 0x157c1a4852d0abe)) (q (w 0x1a7428b48978b8e 0x2e40c480b29133 0x10bc21c83da8313 0x227631c87189137) (w 0xcac3d2c7a50f71 0x1a8e31e86a2913f 0x1ef2450c3630b7d 0xdc23dec4910626)))) (q (q (q (w 0x12ac33447c38f86 0xeac29044ab896a 0x176c30845218ac2 0x228e394870a8bb7) (w 0x15da452c5fd026d 0xa8412348a78a72 0xea41ed48a9855a 0x191c38b82d49157)) (q (w 0x22be1cb83ca915b 0xdda458c5990b49 0xc4429f87cf8f9e 0xea426e84649167) (w 0x22d602d83c889bb 0x22de1e4801f0785 0xf1213dc27b0ad5 0x10ec1e248b98072))) (q (q (w 0x1de411185729177 0x16ba45ec6b10a16 0x15942be48bf8b2e 0x159e2b385bc8afb) (w 0x223625c83311119 0xdd2460c39d0791 0xd41d248c390ca 0xc9c10582d2874b)) (q (w 0x231e10682d6918b 0x188c30f800301d6 0x101420185129193 0x233626a84649197) (w 0x233e2af852d0a31 0x51a468c30f0b4d 0x10b428048d381c2 0x1cd246bc4d111ab)))))) (q (q (q (q (q (w 0x1fb246cc54d0b2e 0x5023f6c54d0b2e 0x5c404748db81b2 0x2dc12c802107f6) (w 0x104c1db41718162 0x237e22883c491bb 0xd22470c1190281 0x1c7427a43498abe)) (q (w 0x14e444985aa8e3b 0x4642344893861e 0x165c35786d691c7 0x1abe24883170e16) (w 0x512472c11908d5 0x1640e588e7821e 0x23a62a685b480b3 0x212a3b7c5c70edd))) (q (q (w 0x1b4c2b8484b8a0a 0xe12369c54d0ffa 0x161a475c1d10412 0x20042d848ed8882) (w 0x1414292850a91df 0xc44431837691e3 0x23ce220850090c7 0x65a47ac30f0d19)) (q (w 0x114a47bc5c104fa 0x13f247cc0e30732 0x77e0ef88fb8886 0x23f62b483ab0a31) (w 0x4fc0a0807505d9 0x240626785c091ff 0x13842e049038aca 0x179c34c49058aca)))) (q (q (q (w 0x24261d4846a920f 0xb223cdc1cb0f35 0x3d2485c6b70c52 0x184c11440f58572) (w 0x1c4e1da8712921b 0x13fa456c8ad06e1 0x165c3ac490f893e 0x244619e80f48eb3)) (q (w 0x11e232804708d1 0x142628487110ae1 0x9ee2dd827b0b7d 0xb22388c4b10eb1) (w 0x17c09f49138572 0x245e0d28370922b 0x134427e49198652 0x24763ba82c89237))) (q (q (w 0x103e20784110b81 0xf1248fc3a908c9 0xcac16a492180d6 0xb52492c2b91247) (w 0x10bc2c2492781ce 0x24ae1d583c89253 0xb8a496c1b906e1 0x3840a1492f863e)) (q (w 0x24ce22083ca9263 0x1d8249ac05f0289 0x24de0708761893a 0x7e00f80270285) (w 0x139a013c03d11c9 0x1d40a2493987ae 0x5760ae80c69277 0xf1249ec30f06e1))))) (q (q (q (q (w 0x10cc2be493f80ce 0xeda2bec5c507aa 0xf0c1e58415007a 0xcd419d876a9283) (w 0x58e17f81629287 0x10b44a2c43707b5 0x252617d8246928f 0xb6c01f8111013d)) (q (w 0x8ca020c04105ce 0xb22012c0250036 0x58c0c8409f8cfa 0x165c18b879682c7) (w 0x94e12985aa8467 0x19f613e841d0ad5 0x1dd418a8253058d 0x100c1d342538e36))) (q (q (w 0x252e0cf83708f2f 0x2da4a6c1190ea5 0x5124a7c44703ca 0x79c1c64951804e) (w 0x255631e82d692a7 0x255e2e3855f0bd1 0x147a494c5651251 0x8f210cc2190766)) (q (w 0x3243f9495983f6 0x256e08687528fe7 0x25760f284470a01 0x1ff24afc4cb08c9) (w 0x149442248019002 0xdb60cf836c908b 0x22523dec1b90f79 0x6b4446489587c2)))) (q (q (q (w 0x21ce1258872911b 0x2092459c28b1165 0x1cc37248258a4e 0x18400549618dee) (w 0x30423549638dee 0x1ed628287b492cb 0xbcc05e80330f59 0x89416582c704d6)) (q (w 0x18642f387b305ae 0x259e10382b90c7a 0x259c112824d058d 0x81c15c86190bce) (w 0x9cc2ed822492cf 0x2094103852710ca 0xcc05e80028bb7 0xb2c28682d7002e))) (q (q (w 0x18443ba86930e2e 0x7d428282b90c26 0xb2a019c2070a4e 0xae42f389670022) (w 0x4c1f48392817b 0x2f434c850d0a16 0x188c32c8033044e 0x176c28282070a4e)) (q (w 0x1652019c1f50572 0xe4a226c5a1089a 0xfa42cac6690ca6 0x1684226885e8b43) (w 0x142c1f482510066 0x102405e86990a1a 0x145c113802d044a 0x2f628282070a4e)))))))) (q (q (q (q (q (q (q (w 0x14321f4c1f90595 0xb4a204c2cb120e 0x1452226c2f305ea 0xac107450d8f96) (w 0x127c0f085028057 0xb5a107c5cb0882 0x51a160c0ff0582 0x1ec441045a183ce)) (q (w 0x1ec629c88d88bb7 0x6de37181b70dd1 0x6dc0d081ab0dc1 0x1b861aa880c836f) (w 0x2522371c6930c89 0x5d40bb827904c6 0x11a213cc1930ec6 0xebc4024763823a))) (q (q (w 0x20961cc893e8f97 0x217e2ce84bb0b5d 0x219625d84bd0ed5 0x245a272c48109c9) (w 0x37400548d98662 0x12e4385491781ae 0x1204273493f8662 0x139e44486de8903)) (q (w 0x22260d68331127e 0x17ae02b85d50bd5 0xb2a49fc11f08d1 0x9940bd494983ea) (w 0x1a0424a496784ce 0xd7c2e146818c36 0xb543af870892d3 0x384229496b8652)))) (q (q (q (w 0x6c1e2496d8732 0xb524b7c39908a6 0xb824b8c2b901f2 0x3040a349738232) (w 0x81c3d94975828a 0x25e62cb872092ef 0xb1c19a82550065 0x1c5c3ba82b912ee)) (q (w 0x1a4c28586110f06 0x149c28281f50c26 0x25ee07085a084ab 0x140a112c2550449) (w 0xb9c470497d83d2 0x43406c814291c3 0x260608c814492ff 0x4fa4c1c0d70015))) (q (q (w 0x1cea4c2c1d7122e 0xc2c312473b8222 0x7d411243038606 0x119a112c527040e) (w 0x15443b549878226 0x23c43c280329313 0x1a3418a830703ea 0x1e344b847858a72)) (q (w 0x165c18788208f1b 0xcac4bc86d70e36 0x1e0c34a88bc9317 0x141436286cb0d9a) (w 0x15cc1b58720917b 0x1c6c35586db1042 0x14e434e87830d42 0x5021b5c5970a9a))))) (q (q (q (q (w 0x7d416346ab81be 0x263606588c88db7 0x16ba4c7c2bb058d 0xe4a25ac4b50aae) (w 0x127c3f8455781a2 0x1f7e08d87de9323 0x264e2cd83070b4d 0x24f24cac5970ff9)) (q (w 0xc943114997837e 0x205c3904999865e 0x205e22385828e43 0x17624cdc5890a29) (w 0x17dc06a499d820e 0x9cc28a40d58baa 0x88c163426f84de 0x18f42f3836f0f66))) (q (q (w 0x76435545d58ca2 0x1aae0e985028bef 0x8424cfc5430b4d 0x846113822904d2) (w 0x89a4d0c0550451 0x166c2d34035806a 0x7d418682ce9347 0xc2c0fb82ce934b)) (q (w 0x267e188899e934f 0xf0a111c2230ef1 0xc144d149a98a5a 0xb9c1a782de9347) (w 0xd141a582469357 0x21da4d7c2df135b 0x167c42448778022 0x26c62aa85b49093)))) (q (q (q (w 0x26ce2cf82f30b65 0x5024dac1db0ec9 0xa0c30f49b785ce 0xc1c4c74287850e) (w 0xc8c196861e931f 0xb4c17c86b69373 0xbe60e786e885a7 0x2fa35bc34f0b7d)) (q (w 0xb4a05fc14b01fa 0xa0c2bb40fd857e 0x188a169c5710aba 0x1cc1e2455d864e) (w 0x26ee282850a8dd3 0x65a4dec363048d 0x58e087809d02c6 0xb1a4dfc30f0b55))) (q (q (w 0x270e2d489c18b1a 0xd8e419836311ed 0xbe637882f90dd5 0x2ba287c5390a1d) (w 0xd5c1234097812e 0x10542dd40af86ba 0x9e21abc3b70826 0x7dc163427982ae)) (q (w 0xfc0c9435d8616 0x42608482788827 0xdba13cc5cb0f75 0x73c0a046eb90ae) (w 0x46c00546f18222 0xe5c1e241218242 0xe743a74857886e 0x1cce39988208e9f)))))) (q (q (q (q (q (w 0xf6a47bc49907b5 0x271626784c50942 0xf6a4e3c4d107b5 0xa4c1b949c989b2) (w 0x272e38a846086e7 0x1ad24e6c049043d 0x87c01249cf8ca2 0x15441058514804b)) (q (w 0x274613885b08aa3 0x23da419c8a11065 0x133c1ed44a18942 0x13844e448a1898a) (w 0x1bae19786ea91ef 0xf1c1e5840d076d 0x27262a5851c881b 0xeda3bcc8ef0ef1))) (q (q (w 0xd6c31a48ef9252 0x274e21983da8c6b 0x161a4eac43d0a05 0x56c0ba49d78872) (w 0x76418c838e82eb 0x27261ce89c893b3 0x276e0e0829306e9 0x91a4eec099016d)) (q (w 0x157214dc2a70536 0x1e0c05e42a78642 0x142c34c86910c32 0x157615c850503ea) (w 0x161207ec71701f9 0x26c12346918ac2 0x277e02f800a8137 0x20aa20ac4150789)))) (q (q (q (w 0xf12415c16d00fa 0x10bc34849e18096 0xa8e15187fa8d23 0x5ec0ad808b07b5) (w 0x1ac4ef47fb82ee 0x26ee29389ba93bf 0x26f24f1c77b0fa5 0x1c5c392435b86b6)) (q (w 0x204e40988f0937b 0x27964bb863911d1 0x1f024c4c54f1311 0x8c1fc49e393c6) (w 0x1486296852087f3 0x1b823dac5270f69 0x7244c846e18b92 0x279e0f288fa9323))) (q (q (w 0x2fa1b5c52506d5 0x78413c40bf8896 0x58e004816284f3 0x204a225c5270ab9) (w 0x7d405e455d8a4a 0x204e29488bc817b 0x4220b1c3d902c5 0x73c46b410981ae)) (q (w 0x1e0c30b80bc917b 0x27ae31c872493d3 0x64a4e3c4c7138d 0x7cc16549ed82b6) (w 0x27be0d486e483e7 0xdc246fc8df028d 0xe744f049e393c6 0x27c6282870293c3))))) (q (q (q (q (w 0xb7248dc42d1235 0x39c49249f386be 0xb3c0fc809e924b 0x1dd4371409f934e) (w 0x1aae22186aa8dc7 0x27d604080e302f5 0x13444fbc099032d 0xd0e11f834293f3)) (q (w 0x278a4fdc45b026d 0xaec16449fd8662 0x27fe22183ca8577 0x2a3ecc0db0fb1) (w 0x92c1bb4a0181b6 0x16ca185c30b059e 0x1e32501c63d0dbe 0xf6a3c6c329034a))) (q (q (w 0x16dc28d4a058ece 0x8043d9451b85c6 0x25405842018676 0xfc420883da8b6f) (w 0x19b43f982ce8823 0x19c631286708fe7 0x1b6a33fc0290cfd 0x34c1f44a078572)) (q (w 0xb3c15e88609413 0x283606c800a9417 0x1a844a480d30179 0x18dc31d87750c2e) (w 0x90c1b34a0f8572 0x21dc4a443678482 0x26ec34c86190bce 0xae429381f50896)))) (q (q (q (w 0x9a414b444b840e 0x28461c8866a90ef 0x2412483c907059d 0x10b427d490586aa) (w 0x285606080e49427 0x25c250bc43709f5 0x15b42c146f58dea 0xa4402a890c9433)) (q (w 0x10e0218196921b 0x26ea1bac28106e9 0x2640b849bb8a6e 0x1a46296869082e3) (w 0xf2a1bac32f06e9 0x282c3364a1b80e2 0x1cf2505c1f50db6 0x156a50ec54f073e))) (q (q (w 0x114a2adc5af04e6 0x153442f45af81be 0x287e0708a0c90bf 0x2672510c6850285) (w 0x10c4495499d81fe 0x277621889dc9257 0xf0a161c2c311e1 0x252a511c3cb007a)) (q (w 0x2674463494b861a 0xc84153861f0006 0x268614889a0918f 0xc341bb87510db5) (w 0x19b43ea47518372 0x167c19a85b28cdb 0x1f562e386fa8b3f 0xc3c3e14a25869e))))))) (q (q (q (q (q (q (w 0x289e265885c8f87 0x1f0a514c06b1261 0x13d23e1c1a50662 0x123406a44b7896e) (w 0x13f206ac5d90cd2 0x1d42515c4c7092e 0xfbc03f4a2d851e 0xbfc157824680ff)) (q (w 0x27e404c8191129e 0xa8e0f284330546 0xabe29c852b0ae5 0xbfe19d820b0ef1) (w 0x1ada219c9cf0ae9 0x132448f4575898a 0x235626488d48ef3 0x14623e8c49b0fa1))) (q (q (w 0x187a1dac569076a 0x7a405b491f90a6 0x1a7c111850a939f 0x1fb436b86d90d26) (w 0x14e428289950a9a 0x1fb61a682de8447 0x31a13cc2e704f1 0x224432349f9823e)) (q (w 0x28be18688889123 0x15c2518c30f1111 0xc641c449899312 0x3040954a3383c2) (w 0x1bd615c86f48257 0x16aa51ac30f06dd 0xe4428384530912 0x101e203876a8a0f)))) (q (q (q (w 0x206251bc62d0465 0x172c3b24819893a 0x149c1114a39893a 0x28ee18b868c8447) (w 0x144a446c54d1119 0xe4a1d2c515074a 0x22c2289c6250cb6 0x16441f445158916)) (q (w 0xfa60fc87750d26 0xae431489e90c5d 0x196e24f84528b23 0x15ca458c33d13c9) (w 0x14942a685970e66 0x125c27f47338a72 0xa4c0dd837693cb 0x20ee266883a93d3))) (q (q (w 0x22b251ec4430fe1 0x1ba251fc2b9061e 0x7dc4e046e98886 0x58a4e0c7e7062a) (w 0x11a0b1c4d1039e 0x130c02344c98992 0x1d360f3874c9483 0x22fa0d4c1a90ef9)) (q (w 0x26c4311477d8aa6 0x111c4be49b19332 0x9bc461497d8b96 0x16c2db48c38a0a) (w 0x1c6c3ed86da80b7 0x7043f545b78eea 0x1dd438d89c28db7 0x16262c485a88fb7))))) (q (q (q (q (w 0x1d6a3f5c4930ed5 0x774423475b840e 0x270e14f8318908f 0x1efa521c4d708d1) (w 0xa3c51a47bf861e 0x20862c68820946b 0x1a5c2f386cd058e 0x291629c88f10d32)) (q (w 0x291e251849b07b5 0x2752524c4c308d1 0xc5c16749d5893a 0x70c0844a4b819e) (w 0xc4c0da83768213 0x25461738950949b 0x179c36688210599 0x14e447886990d2e))) (q (q (w 0x196e06f865a859b 0xb3a410c49f09f9 0x1f02126c24d0496 0xb3e15c81b1019e) (w 0x3543ac840b0b61 0x5406680310e52 0x1f0445684930c8e 0x1e8c44f83710f7e)) (q (w 0xcac16785970572 0x171443440318626 0x102e2a289d681ab 0x12961ea83d90949) (w 0x1e8e06e806b027d 0x1e9213ec27d0145 0x1cac3f247a58662 0x6a2434c5970e1a)))) (q (q (q (w 0x16743fe41a9851a 0x197432b861d0956 0x39600280e48b3b 0x143631e869f0a19) (w 0x276230ec52510d5 0x1b6234fc1d90daa 0x14362d886df0a1a 0x1ca42cec59d0749)) (q (w 0x158c2f446d58f06 0x6522f4c3190636 0x270c3b846d982b6 0x107413e47fd902a) (w 0xefe1df845284fb 0x15343c187290e41 0x1c86214879c883b 0x24e23cec05f0789))) (q (q (w 0x156c2d9493987aa 0x270e08f82e08ab7 0x205e15b85cb102d 0x2e24ebca491155) (w 0x15c24ecc1e3056e 0x37c3c047698ed2 0x1dac18883408f03 0x16cc45f82731366)) (q (w 0x16ce31086430b2e 0x5d2072c00901c9 0xc640bc41758936 0x21ba0bcc29f0412) (w 0x1c6c3e6429f8b8e 0x20243a946438d26 0x45c48a47cd8732 0x2456089835090df)))))) (q (q (q (q (q (w 0xffa02dc43b00b5 0x1762041c39b0106 0x1772074c0e901de 0x86a077c32d0646) (w 0xa345264127824e 0xe5421c83ca8437 0x9ac1f1876a8647 0x214c1bb83710b56)) (q (w 0xf5c27143e390c6 0x9442d344e387aa 0x22fa429c31106de 0xf6a139c70b04e6) (w 0x652431c497093a 0x171c482419582b2 0x1fe12b807e920b 0x1fb212bc49d142d))) (q (q (w 0x74c51e47ed824a 0x45608a89509367 0x5e205ec2b90179 0x1344151417983ba) (w 0x20ae0ce882a8547 0x23ca4a8c7751415 0x285e2e58a0b83ce 0xbe627582f909f9)) (q (w 0x1e1a06ac34901a9 0x1dec46c47878b8a 0x15141ff477b8fee 0x15ac4b4408b8116) (w 0x1f9246cc243048a 0xc5c39b49698b2e 0xbd417982d48e6f 0x16e043805a85e7)))) (q (q (q (w 0x164400980110811 0x81c12a87af044e 0x460fa85050572 0x27b2009c4cb008d) (w 0x102626c82f58386 0x18c22c8c4c713c9 0xae43e048a5914a 0x27b624f81de93cb)) (q (w 0x1dd44a480d10179 0x18ec35086170c6e 0xfde1fb8932947b 0x121a527c49f11f1) (w 0x256224cc15b0932 0x2314463495980da 0x136626c85be918f 0x24d2528c52d076d))) (q (q (w 0x150c3e74935822e 0x1e1a188c2850622 0x37c0a347878882 0x99c1fe85488f9f) (w 0xff6258827284cf 0x2932529c5c50e91 0x78c3cf4a558526 0x22d61d988b48f3f)) (q (w 0x1966311865910cd 0xafe18282bf1159 0x22ba182c39b08a5 0x524063439b80da) (w 0xec40388984818f 0x295e195892c930b 0x29662e581d50ec9 0x15d252dc4850b85))))) (q (q (q (q (w 0x7244104a5d8b92 0x9ea530c4d314bf 0x564475427b87b2 0x165c3d54a6382e6) (w 0x133e267881c94cb 0x3523a6c4c50e99 0xf6a06ac4410a5a 0x1652264ca410992)) (q (w 0x1bc176481d802e 0x25a520c13f0282 0x1f8204bc31902f2 0xd1c0ca41798936) (w 0x20e23f0c2090556 0x1f341e3483989b6 0xc1624e830494cf 0xa5a473c05f11cd))) (q (q (w 0x38c500429780aa 0x804226829681c7 0x28f4008822704a2 0x149c225822504aa) (w 0x89610382b903ea 0x12aa128c37f0bd1 0x68c09b425581d6 0xa5e44e89108347)) (q (w 0x292a1bfc33d0de9 0x131c24c444d946e 0x23e426e8a468933 0x11b43b184ab8016) (w 0x131e0f0890e88db 0x17a648886390e19 0x12242d18a1108a5 0xebc3ce800a8e1b)))) (q (q (q (w 0x1354234479d92b6 0x243e1d683c2913b 0x208c005895b101d 0x203e08c89351276) (w 0x24ee024803b0789 0x6c1d785350795 0x10dc24e830512de 0x25642a443058732)) (q (w 0xacc29988ed0736 0xe6e22085cb05ca 0x215a4acc2ad0815 0x14035893314a2) (w 0xb6a42bc39707aa 0x201a01dc03b0072 0x28624ebc11f13ae 0x26b41a588a90a8a))) (q (q (w 0x26ba1a2c3d5068a 0xb9429989591012 0xadc4e7434b8b96 0x42c06c89b692b3) (w 0x28464c9876a939f 0xa8445483191051 0x122447c4829838e 0x10ce21983769433)) (q (w 0x1f14324858d1239 0x24762c688d08f8b 0x234251bc4c50b7d 0x18544d04a3d8c5a) (w 0x32438646158522 0x7d434986c90dc6 0x1c363f7876a8d93 0x164c2c58a3d0591))))))))) (q (q (q (q (q (q (q (q (w 0x24741644a3d861e 0x7d43ba87f2923b 0x1fcc24485b68fe7 0x1a4c38d85da94d3) (w 0x11041fb45db8a72 0x29ae187877a87ef 0x15224fec1a513f9 0xae45164a6d84ca)) (q (w 0x29be1878912945b 0xf2215fc321057d 0x10461e3851d0822 0x1c6c1b884f30f71) (w 0x1c4436f86d70ca2 0x41c00a800289e7 0xb1c164835d054e 0x179c3d982d70582))) (q (q (w 0x2842160c2b90c7a 0x45c00542c78fce 0x15a62b489008a3b 0x11a22eac2b90ba9) (w 0x434234451d8a3a 0x37c3cc451d8a3a 0x214608988508e23 0x14e432185070bb5)) (q (w 0x1ac42a45078e36 0x190e4a388b68bb7 0x104601c80450821 0x2dc0588259011d) (w 0xb3e18682ce811f 0xf7e33583df0aed 0x28fa42ac6e31219 0x18b448949018652)))) (q (q (q (w 0x9b4311462d8b4e 0x27044c985710aee 0x18ec3ba871b0d62 0x18b2136c5390c6e) (w 0x1bd22bbc0cf062e 0x1cac426490d863e 0xb22538c9951423 0xae401887b902ce)) (q (w 0x7e432c41678626 0xbfc369861d1326 0x1a4c2a6853911e2 0x1b5c38d85970fce) (w 0x266217fc525132a 0x23c42b9865f0496 0x1a5435883a512f2 0x1b2c36688cb0e52))) (q (q (w 0x14144b487350d8a 0x149429c854d06d6 0xcac51f424b8b2e 0xae419587c086d7) (w 0x1b1421286d4874b 0x14e429287e50e6a 0x15ce2cb85050a9a 0x123c27787690b39)) (q (w 0x14144ca84b50ae6 0x153429c85970a4a 0x15ce1c8861c89df 0x1af2206c3990819) (w 0x1a8c2f8459d863e 0x212a2a8c20b0aa2 0x1cac4b446598a4a 0x175a277c4ef0cbf))))) (q (q (q (q (w 0x71c1aa84df023a 0x11a447c88088d7b 0x1cd608c89aa8dab 0x2142270c4e113ed) (w 0x250c2d947698752 0xc6c04645b38e16 0xf5c0e3817902ea 0xc6e26f8832811b)) (q (w 0x1daa419c8a30c8d 0x230c366828b1346 0x192434e869706ee 0x149429c850710d6) (w 0x6e42c687c09097 0xc2a428c30d0f7a 0x2402185c1b1019e 0x237c3b2486b820a))) (q (q (w 0x1d960f384410b96 0x7ca451c4a307b5 0x165c3c741f381a2 0x1cc298892a8f1f) (w 0x125c0af84869187 0x1dc067816c82bf 0x20d437b48df8162 0x1c0c2b983c49203)) (q (w 0x1c1446f88c3082e 0x295437244178dda 0x181c34a8901082e 0x16ac36886cb0ca2) (w 0x14e427e848910c6 0x1bb40d883130e0a 0x192452a44178dfa 0x1bf437683130a0e)))) (q (q (q (w 0x2c0af83da8ae7 0x1c0c1cc83ab0766 0x148c29283cb0792 0x228437281eb0ae6) (w 0x85c28d415f8ec2 0x121c3c680c50df2 0x218c1ed800b09f6 0x24ac45a86f70732)) (q (w 0x2284291852b0796 0x146e51386ff0ec2 0x2c062892f1295 0x22d410b84870732) (w 0x1be443183db0796 0x240448c88c30a62 0x228428d85070c92 0x1bf40d883130ec2))) (q (q (w 0x7dc13787ea8a37 0x252c4498a1d10ea 0x190437f80cf059a 0x114c23b83910732) (w 0x6c43b0886307b6 0x246437c869d0a0a 0x1c0c29285070c92 0x212a449c6fd0626)) (q (w 0x1b342d58493091a 0xc4c29c861d0d2e 0xea41ab484b8362 0x114c1e284f9075a) (w 0x224c200884b0722 0x74c379851b0e06 0x1c14373841702be 0x1bf437687611142)))))) (q (q (q (q (q (w 0x14ac283864882bf 0x29403989611202 0x169c2c68736814b 0x295432487750e36) (w 0xc4c29c80a50dca 0x29637e86ed0362 0x1c0c28c854b0865 0x15cc1de83b90a4a)) (q (w 0x218c37284530526 0x57c20f842d0886 0x1bb418981b1014a 0x1bf438285390dce) (w 0x281410c800a814b 0x1874291870311fa 0x1bdc32486930a0e 0x23e429c868d13d2))) (q (q (w 0x1b9437e84530722 0x1d84450849f03be 0x1b9c37e80a5061e 0x33c2ce40a58e0a) (w 0x1be437f85bf062e 0x13ec2ba83b912be 0x1bb443183db08a6 0x17243b088a1098e)) (q (w 0x18c42f2882a82bf 0x33c37a89130672 0x1bfc35b86f9062e 0x100426386ed0ef2) (w 0x7a43728a130912 0x1bcc0af842d0a02 0x1d8445085c90dc2 0x2932052c6e7014a)))) (q (q (q (w 0x178c324415f8c92 0x7d442a41df906a 0xa4c3e289e88433 0x9ea189c30f0376) (w 0x140447989470f96 0x2514281427b8996 0xce646a84a1103e 0x1c1437b828f0fe9)) (q (w 0x24843ce43578dfa 0x30405243ad875e 0x20b40098a530016 0x7dc52240138996) (w 0x11c437f43b9862a 0x124438e8232877b 0x10b647c8a00882f 0x2472167c329059d))) (q (q (w 0x1d3a219c7750e36 0x1bfc07984610a62 0x230228cc4a70996 0x118429889610886) (w 0x12fe37284bf01e6 0x146425f885d0dfd 0xa2c41a89010ed6 0x9ac33a8a3d13d2)) (q (w 0x10cc32483710fea 0x166c2cc81b1019e 0x1c042cb87070926 0x179c36885ab0922) (w 0x1be42c6830d0e6e 0x171437d42cf859e 0xdc418f82cf0e0a 0x6c406784330c92))))) (q (q (q (q (w 0x1b442d584910e02 0xc342c687370bce 0x2782167c5970e0e 0x3cc09b8461072a) (w 0x132c45086ff087a 0x10f62e285bf094e 0x228446e83950dd1 0x4c1db44bf8996)) (q (w 0x9041fc8021078a 0x170c33e856b0166 0x110c4b080e5097e 0x1b943b58401014a) (w 0xd5c4f4828b106a 0x4bc167843d0e0a 0x17ec51e836902ca 0x9ac13f831f0cea))) (q (q (w 0x10cc32483710fea 0x166c2cc81b1019e 0x165c38384930912 0x1b442d584910e02) (w 0x163418687370bce 0x74c47d87008027 0x171438289e90dca 0x19241b8831f101a)) (q (w 0x12240d880cf0866 0x1c1c00986f309a6 0x16ac24887010b2e 0x163439b85e70da2) (w 0x132c5294013861a 0xd5e1208882859f 0x149c0ff87f31131 0xd2c1a286f705c6)))) (q (q (q (w 0x141453887050b96 0x202c21b83170e06 0x24fc25380c1000e 0x1d844b283af073a) (w 0x1ddc376880b0e0e 0x2c52786ec800f 0x202c383434b910a 0x25bc4028946876f)) (q (w 0x213434d884487f3 0x10f61d78703073a 0xf6c30983451115 0x118c02a81f50fe6) (w 0x1b9437b85230986 0x25f41cd893309f6 0x10f438284410b96 0xedc2d68779075e))) (q (q (w 0xd2c18b896d0dce 0x2c1cc84530036 0x221400583f9110a 0xd1400389d6868b) (w 0x1bcc4fe86e6800f 0x3641a2c30f0e0e 0x132c3b086fd0192 0x20ec49f89d7094e)) (q (w 0xd5c2a3434b800e 0x6c01080830536 0x2c18281eb11b2 0xb3c36a88e309fa) (w 0x221441d84cb144e 0x10dc1a580070ef2 0x14dc3e140838ec2 0x25b401086e707fe))))))) (q (q (q (q (q (q (w 0x1c1c379800b0b2e 0xe543b086fd0106 0x1c442883b086e 0x23642e740838696) (w 0xf2c0f580b30af6 0x13fa14dc4fb09fa 0x110c46c81eb0b9e 0x914051829b0882)) (q (w 0x121c00d802102c2 0xe641ed84530986 0x221441d8a4f12da 0x20c1a580070ef2) (w 0x1e1a588850016 0x20c00387cb07b5 0x1f2c38140078ef2 0x2a041c77907b6))) (q (q (w 0xfe406083c50072 0x1d843818753075e 0x20e0418437072a 0xec4122c8b908d5) (w 0x96c17780248537 0x1fc42a381d50482 0x84182812907fe 0x1c060800b12da)) (q (w 0xa6c3b080830a22 0x1be2012c437072a 0x129c382870705fe 0x1c012882d08d2) (w 0x25b450640258106 0xf2c2bc83fe8107 0x6e50a801b0042 0x1d643798a590df9)))) (q (q (q (w 0x18a438b87291222 0x10b437682b90e6e 0x1c37387070df2 0xa6c0418025059e) (w 0xb3e3b08437072a 0x30409489910035 0xb3c253825708d2 0x1d8414d80250106)) (q (w 0x6e0038437072a 0x11a40c3848707b5 0x1c1a012c01b0ef2 0xc4c21e86fd0dc2) (w 0x1bb43728539062e 0x13f422086e70e0a 0x11aa012c465004a 0x4a4041ca491156))) (q (q (w 0x1e00d80070992 0x20e00d80c10105 0x1c4d984cd0049 0x2a003c0c90106) (w 0x25b400d80258992 0x36c012408381b2 0x6c041800711f2 0x114c1cc800a800f)) (q (w 0x1e00d80070992 0x130c23480c5090d 0x6c3bc800707b6 0x125c3bc83da800f) (w 0x170a003c007093a 0x16ea00dc5bb06fa 0x40416b402589aa 0xc344564083840a))))) (q (q (q (q (w 0xa841c340c18572 0x1a844cd41878b8e 0x1edc2a6863b0a1a 0x1d7c3f142058656) (w 0xc3c3eb429b8e12 0x1ed400b80bc859f 0x178a00bc2b91292 0x4da05ec3170922)) (q (w 0x10bc48742ef82fe 0x10e4511430587b6 0x171c2b34305860a 0xd5e420846c8697) (w 0x240a1bec1d309f9 0x11c005439b8b8a 0x11e24d84d50ece 0x3021dbc4b91091))) (q (q (w 0x139a1fcc329020a 0xfe21ffc7f70662 0x5e41ed43f9833e 0x10f64008844886f) (w 0x1c5c39489d10f65 0x1cac3fb44638676 0x1a0c24a449d909a 0x226c1e244958c4a)) (q (w 0x8f611e86f6897f 0xf6a261c0950015 0x7344734435886a 0x17602e86f68993) (w 0x16aa266c4b9082d 0x11aa26ac3170922 0x14364bf84e78eda 0x8e437b4117822e)))) (q (q (q (w 0xc9414286248473 0xdd4181837106ee 0x120c1f983da850b 0x5ec0b988470172) (w 0xc0e04083810706 0x1b9a1baca030e45 0x1b9a0d2c6f3034a 0x1c0a0d8c6ed0362)) (q (w 0x120e38387050446 0x79c3a6859106cd 0x14cc37b4519892e 0x16e0e2805a8a37) (w 0x256208dc11b0c55 0xd4c0c34533888e 0xd2e1a9834a830f 0x1f820eec1dd0ff9))) (q (q (w 0xc3c2194353838e 0x4629380108867 0x25a2a3c5970dd5 0x714531409783a2) (w 0x7461c08250838b 0x29a2128c53b07bd 0xa9437b43df8d92 0xaa615486f6854b)) (q (w 0x1bda0fdc1fb0ded 0xac437b42998532 0xace15986f68563 0x1bda297c52f0ded) (w 0xb9437b45318a62 0xad615a86f685cb 0x1bda14ec29d0ded 0x8ac37b42318462)))))) (q (q (q (q (q (w 0x1be03786f68457 0x1bda039c0730ded 0x1a437b407580ea 0x19603286f680d3) (w 0x1bda030c0610ded 0x8b437b42e985d2 0x84e10986f6845b 0x1bda10bc2170ded)) (q (w 0x8bc37b406d80da 0x85610a86f6845f 0x1bda11ac2350ded 0x8dc37b423b8476) (w 0x876110821c846f 0xbc229ac2210a69 0x88417642f18442 0xbb6159823a8443))) (q (q (w 0xf1a28fc2170a3d 0x1a7a29dc0750a36 0x21cc43b45678e8a 0xc62114c229044e) (w 0xd3416d83850426 0xe322b5c2e5024a 0x270c005457385ca 0xbb200ec01d045e)) (q (w 0x1d411c422f85ca 0x7ec4d642ed85d2 0x15d6172823905ba 0x2a2bcc2e912e5) (w 0xa74123458d842a 0xec4472429d8552 0x1d408c8143122e 0x108425b459d85d2)))) (q (q (q (w 0x1036002840c8843 0x12de03a851b0791 0x169e10b82e5104d 0xde05c80370169) (w 0x5122d5c06912f5 0x2a30ec9750d76 0x2a01dc61d0076 0x260a33ec61d00ba)) (q (w 0x7644708823022a 0x24c208ac11905ce 0x14e41ef468380d2 0x1aee02e81168d37) (w 0x1b264428a0108a5 0xb2e06582bd0595 0x23e22b9c34f0ae5 0x20fc02386d5948e))) (q (q (w 0x1b8617387ba808f 0x20f2374c32913c9 0x1c5c3c182d708ba 0xae45038629040e) (w 0x20f222ec5270a0a 0x179c3c186d10b12 0xba41b045898c52 0x10fe21f80b286c3)) (q (w 0x1bae29883af14cd 0xb941a7880905bd 0xec401c846a8def 0x1743a282ea8073) (w 0x14013811685d7 0x1d1435d402785ce 0x15d40fe4005800a 0x85c11d8239054a))))) (q (q (q (q (w 0x21f420e41178a62 0x187211cc72911d2 0x9d410e43b191a6 0x47e08f89c305be) (w 0x55c0ac809b0015 0x8ea04dc193032e 0x178213ac2170a5e 0x9c614182af04e2)) (q (w 0x26aa157c3070575 0x85417042bb8216 0x14a41038204883b 0x22fc1378406840b) (w 0x14142ac85b10e7a 0x7dc285426f8b2e 0x150c40184078a86 0x11410e4575862a))) (q (q (w 0xacc15689f3135e 0x8761a78387030e 0x872156c5e7140d 0x854117421d85ca) (w 0xb722d8c0610a36 0x1afc0c345e18426 0x1d140f3838e830f 0x15a451b83da871f)) (q (w 0x1aee3a289528ad3 0xc7428c84cf07b5 0xe3c35d89d505f6 0xacc3a281e70d3e) (w 0xb9c2d5867c899f 0x251a28cc1e7139e 0x125e28084ff092e 0x2a280c8191142)))) (q (q (q (w 0x8f202ec05d00d2 0x1632034c25b04c2 0x26020fdc2e103f6 0x43c38f425b85d2) (w 0x1ae40fd823c821f 0x8742f0831883f7 0x245c47f421d869e 0xf6a2c6c7570226)) (q (w 0x17863b48113113a 0xba430ec7a70c39 0xf6a33ec1db00ea 0x10260e5840909c2) (w 0x7841c682991465 0x136420583da89c3 0x171c49483550636 0xaec08c81fa8637))) (q (q (w 0x161a0fdc2e500ea 0x111403980b304ce 0x24a418d80a303da 0x7b62e3851b0566) (w 0x1d92203c4071191 0x1d43a281e707ee 0x1dcc1ed43f78a36 0x14c403a88cd0e26)) (q (w 0xa7413a440b875e 0xb74085835900ba 0x42e10b82e905c2 0x171c01283b507b5) (w 0x1b400540258abe 0xfd4012429d80c2 0xacc2e3855f0a5e 0xd660e1858c804b)))))))) (q (q (q (q (q (q (q (w 0x9ee2e481e704f5 0xf6a033c0670605 0xeb428e88cd072e 0xea181c3af0e26) (w 0x62c0b943979046 0xed618785d48317 0x46403a8a290a19 0x1ddc45544d985d2)) (q (w 0x20fc36a80470eda 0x14762e385728a1b 0x15ce28d80750645 0x28522c6c3af1351) (w 0x1b41f983bf085a 0x1d4c1e383c30822 0x14c41dfc395075e 0x2141ad809a878f))) (q (q (w 0x149438140858102 0x10b43cc83da8137 0xd6e443883f008e 0x124437684890e0e) (w 0x1046419899687e7 0x8b4115856d07e9 0x8ae17182df0426 0xdac20880d104a9)) (q (w 0x6fc187832b074a 0x70c2ce88fe845b 0x1f7c005425581be 0x8b437c836b910a) (w 0x23e409182550dce 0x12241f98a310de6 0x1244376848f06d2 0x32437486f8845b)))) (q (q (q (w 0xf6c23587991012 0x1c1c41f850d008e 0x1c0a12ac889035a 0x137c3a9870714e2) (w 0x1bcc2368123094e 0x8b438288f904aa 0x1224248830f0dda 0xa2c00a898c845b)) (q (w 0x23143d78a6f0642 0x18f42f3899706ee 0xfce15c830f0ca2 0x139a057c0af05bd) (w 0x1c0c00886f90fbe 0x48c1ad87530e0e 0x95447a86f30e0a 0x95618786ed11f2))) (q (q (w 0xfd60fa89070f69 0x8b4244849104a9 0x9561568698845b 0x8b611680070e01) (w 0xcac38b89250471 0x24d44ba800a8473 0x1812208c0750f4e 0x93629f87e7049a)) (q (w 0x85c08b89c30539 0x1f643e3819288db 0x48c3a9419382ae 0xa5c17f86f30e06) (w 0x1c0c04d86d285ff 0xbfc37c82e508da 0x13c427688f90a72 0x1bb411686fd0912))))) (q (q (q (q (w 0x139e38285970922 0x4760e3811d0325 0x1c0c37c87cd0d91 0x13b447c822305fe) (w 0x1b9c244870509ce 0x64e38084910dda 0x23e408e876d08cd 0x1ddc4b18322823b)) (q (w 0x146c091811d1082 0x19404b422391f2 0x25e0e389f50102 0x8ba17fc1c70ad5) (w 0xf6a01ec215007a 0x10b41ca890902ba 0x221436488090016 0x8be37982970df2))) (q (q (w 0x1bf424488f90446 0x1c0424886ed045a 0x89436486f888cf 0x1d4c4208703072a) (w 0x1bf42448123023a 0x119c47c822f045a 0x1b9c24481930ade 0x47638084910dda)) (q (w 0x1c042488a190dd9 0x2c021846e8327 0xd5435e81c70246 0xccc391404389be) (w 0x3c4310876b04da 0xfa41578512845f 0x142435a86ad0bce 0x1544117854f0ae2)))) (q (q (q (w 0x26c06485050772 0x14e41e387990e06 0x13c441f804707b6 0x1bcc37b86f90572) (w 0x1bf438281930086 0x122c24786e7045a 0x1c1c38084910dda 0xd6c3764193823a)) (q (w 0x64c24487010922 0x1b920c9c11d0e0e 0x2c30a80391176 0x1ddc1ca853903ea) (w 0x143402383db0a56 0x1c14278883f11f2 0xd6c24886ed0912 0x124437686e70326))) (q (q (w 0x1224380811d0e0e 0xa944d64039800e 0x12e4458411d902a 0x11a424283da8327) (w 0x43402e422f9212 0x8b43a381470282 0x168c12a410d8072 0x1d4a12ac44b0f6a)) (q (w 0x954381896d0f12 0x114c37c8391021a 0x1bb406f81d9022a 0xe424487010922) (w 0xe6003822d0dfa 0x186a086c2e508d9 0x19543798421029e 0x1be41f5839310f6)))))) (q (q (q (q (q (w 0x244c3c581690cb2 0x179c30386950d16 0x7e436886cb0d9e 0x14e4166870709aa) (w 0xe422a870309de 0x8b618b80cf0366 0x179c368853909a9 0x95618b80cf1226)) (q (w 0x8b412a810d0df1 0x1c1438086e70dda 0x2040328846821b 0x71c04c81970246) (w 0xa9405740658562 0x9b617282ff024a 0x1c1401c845509dd 0x135c1df42cd8e06))) (q (q (w 0xbfe42e85311082 0xb3437382970de6 0x19452342cd8e02 0x137c1aa8043012e) (w 0x69c0de86f30dca 0xbcc28a89888087 0x18f438d85e30d62 0x13d434786870d12)) (q (w 0x3244b183c5083e 0xe543bb84a701ce 0x14e41dc83dd0f32 0x1b541ed846508d6) (w 0x10c023883f0a1a 0x1c0c38280390136 0x1c1c3738701021a 0xf1c1ed4043859a)))) (q (q (q (w 0x1c1c02180470e26 0x1192021c10d059a 0x19638388390a1a 0x221407184ef0f32) (w 0x1c0c382803908aa 0x10c37c82e508da 0x223a021c701021a 0x17aa04bc89b116e)) (q (w 0x4dc00788c900f6 0x82c10683330296 0x3d40b4816d01e2 0x17f42f286f30be2) (w 0x18a4318831b0e2e 0xc5c3c787370e0e 0xacc01c82b90a36 0x1ee37680cf0366))) (q (q (w 0x216a07ac2e50fd9 0x12d40a783e51056 0x1ca419f816902da 0x1b1420b86af0c0e) (w 0x8cc2cb84b90da2 0x61c0f6410d862e 0x1bcc08687070a3a 0x1be417285b101ea)) (q (w 0x15bc01c870300f6 0x1c040d980430566 0x1ee37386ed019e 0x9d411a81270039) (w 0x244c37c82e5042e 0xc5c11986d10bce 0x1ec012852f0e0e 0x1c0437386ed019e))))) (q (q (q (q (w 0x244a00ec0430566 0x22ac04b407b8f26 0x146c11184a30936 0xc1c18a861e812f) (w 0x7404b804281eb 0x20fc02388a2812f 0xa5c383810d86b6 0x1c0437380970de6)) (q (w 0x87204bc01d0086 0x9617285c7004a 0xf5449c86d50c81 0xf641d484be824f) (w 0x52e36a806d0732 0x2c11780db13f1 0x16c4093814b1012 0x25c37c826d004a))) (q (q (w 0x1c0a00ec043003a 0x1b441ed83f3078e 0x1c1c4df883f008e 0xe4187889f0a72) (w 0x1bf438286e7037e 0x227a012c701003a 0x201c14e4043861e 0x8b437c83af0dd6)) (q (w 0x25e38286e704aa 0x1bac381824b00c9 0x1e6432889e912c2 0x22144df80e30da2) (w 0x9437c830f0a72 0x115438280970dda 0x1c0400e86fd0072 0xc7c11540258dce)))) (q (q (q (w 0x24242e8884110a2 0x1be409282ff08d2 0x1c1c51783a50de6 0xc343808025037e) (w 0x1b9c067801d0dfa 0x3ac074834280cb 0xa540538079026e 0x93c30f85dd0c4e)) (q (w 0x5a40b6826b05ee 0x19242fd85e50fea 0x16b442880bd0fba 0xe418680cf00ca) (w 0x1c0400e86fd037e 0x196012856f0dce 0x1e9437c836b0de5 0x434383830f113e))) (q (q (w 0x9403286ed0296 0x7437e81bf0072 0x1bb200ec6e70e02 0x96382801d1476) (w 0x219c37981a709e9 0x143c3cc84a71082 0x1a5406480d110ba 0x13bc36586330e06)) (q (w 0x14e401c845512d2 0x10ec122812880cb 0x137c4048777072a 0x11ac23286d507b6) (w 0x1c1c2868047107e 0x9c407a865300ca 0x184c34386ad0dca 0x14e434d868d0d86))))))) (q (q (q (q (q (q (w 0x1b9c012852b03ea 0x96382801d0e02 0x604334842309e9 0x15403c813701d2) (w 0x148c11440478366 0xadc05985870096 0x28c02386e5088a 0x171c1a586ef0de6)) (q (w 0x11e03b856f0dfa 0x402982ef02a9 0x22042f7860300fe 0x11c428821b0fea) (w 0x16a41f785370b32 0x5a40b6830909aa 0x20fc44386970da2 0x1c1c31785e70bca))) (q (q (w 0x19242fd86130d0e 0x2f42268a4b0fba 0x6cc06781f5062e 0x1c0437380390dda) (w 0x12aa000c025003a 0x48a023c7df110a 0x1c0c3a984dd0daa 0x19602386f9044a)) (q (w 0xe4c484800d1011 0x11dc32987b507b6 0x22fc3b580f50ce2 0x13d42a0833f0846) (w 0x1a3c4a485a50fa6 0x1dd4349871b0e52 0x12e42fd85f90bfe 0x165c3ca8315060e)))) (q (q (q (w 0x2a006c03903ea 0x120436a842d13f2 0x49c2348909045e 0x3409b4079910a) (w 0xf14412804b0dca 0x1b541cc83a9085e 0x49c03c80e71012 0x1bcc0d382970df2)) (q (w 0x1b9c086870700ca 0x942b7801d0e02 0x10c37c400d8002 0x1bca021c039008e) (w 0x1c1c021807f9462 0x34021c1bf021a 0x401287010dce 0x89c1db8202801b))) (q (q (w 0x61204bc6130dae 0x24423e86110c12 0x20744308667044e 0x1ed416285410406) (w 0x1a4c2db83df131e 0x14142ba80970eea 0x148c02587030dca 0xf0c25f858d104a)) (q (w 0xf6420083a9085e 0x39c40486d50732 0x12e414b86f900f2 0x1942cb86f3034e) (w 0xe4086870703ea 0x32c068856f0e02 0x1b9c000800d0086 0x6012801d0e02))))) (q (q (q (q (w 0xc5c06788a51225 0x7602a81a2801b 0x205a012c0f10019 0x99401b80b504fa) (w 0xe341a689ad04c6 0x172c22381e90ee2 0x60038000806f 0x1332021c0d900b9)) (q (w 0x843c440658342 0xac43cf80b9028e 0x107c21486e503c6 0x64c379402180ea) (w 0x408c81130df2 0x12e44c386f28123 0x208c0054097894e 0x28e08981cd0992))) (q (q (w 0x15c4253854b0035 0x51c34386ad09ea 0x2c07085390a0e 0x1d4002809b12fe) (w 0x68403287070042 0x1d401089150de6 0x437e80390e8e 0x1bb451d8705062e)) (q (w 0x19437940058e0a 0x102c01080a30e0e 0x256c37e87050e8e 0x28ec382401b8002) (w 0x1bb4002801b0043 0x191c52b40058e02 0x26fa00dc30d0472 0x14e438480a38e82)))) (q (q (q (w 0x6c38387270de6 0xc3438280390136 0x1cc200dc7030002 0x136437c40a789b6) (w 0x1bb438080050036 0x6e37680210002 0x28bc3798841130d 0x14c420587730e0e)) (q (w 0x861d7800100ea 0x84516894d0df1 0x438080050036 0x203a002c7050dda) (w 0x1c002401b85ce 0x166c12987ac800b 0x3ec105864901a6 0x1c2437487bd0202))) (q (q (w 0x1bcc194896b0536 0xe401887070e4e 0x6e415c830d0002 0x22421f40218dda) (w 0x96c35c81ef0552 0x1aba044c11905d2 0x2ce37686f9067a 0x245437987070972)) (q (w 0x426c800100ea 0x61c443821e816b 0x1d411d80b503f6 0x4bc3aa851b0566) (w 0x2d637e8001000a 0x1bb437c83170021 0x1c1c38080b50e06 0x28a408f800a8173)))))) (q (q (q (q (q (w 0x2e41738119004e 0x1c0405a86fd0002 0xccc34e8032804f 0x150c4bb808312a2) (w 0x283c29383170a82 0x439386f30896 0x1cd437c82b90dda 0x437e80b5004e)) (q (w 0x1602013c7030e02 0x2bc2b685450552 0x146c17485790426 0xa12057c7690226) (w 0x11cc2db867b0c92 0x4097803908aa 0x2bc376830d0372 0x1be4521889b07b6))) (q (q (w 0x1bcc08987690042 0x400287071112 0x2be376830d0e06 0x1d8c21c88af0015) (w 0x146c26f87570bc2 0x2241ed40b580ea 0x15e4053889d04ee 0x2d401086f90232)) (q (w 0x1c0c000800500ea 0x1c0401380af06d2 0x252c07786768043 0x1f6c188864908e6) (w 0x4bc01c845503ea 0x1bb40dc830d0002 0x2bc01087270de6 0x863808001004e)))) (q (q (q (w 0x1bca013c1130ea5 0x1c1c04b80270166 0x40108701075e 0x233c0008021129a) (w 0x1c0028021075e 0x861a38388800b 0x400281d90821 0x1bf4000812f0eaa)) (q (w 0x25e2e385668113 0x64c379871106ad 0x1bf408a86f90112 0x1c143838001000a) (w 0x16744c586f8815f 0x2a059c0050002 0x17e02f813d0236 0x16c0ef81c10dc9))) (q (q (w 0x4fc0648917061e 0x1e8c40783db00be 0x1bcc0e187691486 0x814048888d0df2) (w 0x1c1c05780b3051e 0x438080050072 0x3c2ef405f8e0a 0x12b405580a907a6)) (q (w 0x13d410680fb0306 0x1a2c3f182d50842 0x193432787170be6 0xa4c4ed84290c8e) (w 0x3e19481ad0572 0x3c372898508d5 0x29c44e83db07ba 0x167437c80890072))))) (q (q (q (q (w 0x28fa007c001000a 0x6b4194800f01ce 0x1be41b483590de6 0x4002859d0112) (w 0x1e14382400f8e0a 0x1437e81150df2 0x17c380800f0002 0x17c00788f50e06)) (q (w 0x3e38087030e0a 0x17e00080df0009 0x21bc0058157106d 0x1bcc08987a300be) (w 0x76438087070e86 0x45437c82070572 0x404480050dfa 0x3c002810d0e06))) (q (q (w 0x1db43b9888e80bf 0x44c47f87a301ae 0x24600080050386 0x29e08080fb0bb1) (w 0x29c38d8253123d 0x1f0400a820b0c92 0x1efc1678a3f127a 0x1bcc0d68329061e)) (q (w 0x167437c82b90122 0x401c851b00ea 0x561b48701000a 0x1a4c30b86a1002d) (w 0x1e8431b863b0eea 0x1200bc2b9040e 0x1c1c00b86f9008e 0x1c0c007805f002a)))) (q (q (q (w 0x5c37c811900f2 0x5400080050e0e 0x43402f8703001e 0x1e0038005001e) (w 0x251a007c4b910d1 0x1bcc51887010f96 0xf2438383690122 0x1d4205894d0112)) (q (w 0x1c1d780010a62 0x40138006802b 0xe40078706802f 0x6c37c87010e0a) (w 0x1bcc000800503b2 0x1c441ed400f802e 0x140078713119a 0x3e00383af0002))) (q (q (w 0x1bf400a88f50e09 0x1e44287400f801e 0x165c29587e503ea 0x1c1401c827b0e0e) (w 0x251c1d68391002a 0x4003800f0f96 0x76c2e78338802b 0x54000800f000a)) (q (w 0x142658302800b 0x400787cb128e 0x249c2354005800e 0xebc38c86df0c7a) (w 0x253437c82b9067a 0x1c01386f30e0e 0x2a007c7010002 0x3c3e586790c86)))))))))) (q (q (q (q (w 0xebc002852d10e2 0x6000800712b6 0x1f240e382a50041 0x78408e84e0800b) (w 0xed436887b8800f 0x1ec2007c32b061e 0x1cc4ff40158a4a 0x122c247870c802f)) (q (w 0xef200dc5970962 0x9343b540218002 0xb1c36885e7055e 0x1d741348732804f) (w 0x1a040678317004e 0x149429c854d0b2e 0xf9c1f08508804f 0x149428280270073))) (q (q (w 0x9e383854d0a72 0x165c1cf84bd0879 0x1a4c1618666808f 0x11ec42f8a710dae) (w 0x141402380270976 0x165c00086ff0a72 0x6bc09b40278e0e 0xb84025896101ce)) (q (w 0xb9410b85ff022e 0x15dc42686f90da2 0x14e42cb80cf062e 0x1bcc24c894680bf) (w 0x1c1c25384c11042 0x104c216407383c2 0x27b4046815b0db2 0xc7c48d89c707b6)))) (q (w 0x3e42f483750de6 0x7842cb80010dfe 0xeec28f4079949e 0x45c030842d08a6) (w 0x1cc03c86f905ca 0x437f868107ba 0x14c438087070912 0x898dda))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,215),(1,222652312633348),(2,77378373745326614755123240),(3,77379554359465331913891880),(6,2029285979240723038216),(7,572007734573457449),(8,572013781551865897),(9,554002132156784665),(10,572019281995989072),(11,1044958821762605096),(13,172882219932034959418533443642066758631465),(14,84626320145663420233056273),(15,887310291930628229),(16,794649),(18,2029285980340503126024),(19,9371454952833637130265),(21,10846928735012546469897),(24,571992890495205405),(25,13208332659427186671657),(26,89464347894028006462652423),(27,72846082535910472508899473),(28,34156213174255431224893517),(29,57430765657760713921413252),(30,72846340817354050008834088),(32,62266801009150399167463567),(33,84122639867944),(35,572019281995948111),(44,828749752879423623),(45,923325345322639495),(46,84122438541352),(47,69822587097976564493819929),(48,9195020328),(49,7674552683927042113669),(50,572010484358963229),(51,636359517689497836690338881669),(52,8744801627218558124072),(54,9195003944),(55,84122371432488),(57,9371959405474019532887),(58,10268778536),(60,4564086916101249363402593745166361),(61,549489736101060628),(63,86869942214721),(65,11437229051169969790983),(66,631416521322206814367288270989),(68,42207674580663395315891107750280921113),(69,72845898136035275568423069),(71,515044717463179285298995593348),(75,77077913200367633534492712),(77,15435964521),(79,11363487116369298882566),(81,176478864769089),(82,1148549861475549332),(95,129660504112334830194294803),(96,2398355982997856165910),(97,57429880105953286979477646),(99,82473305399323),(106,1148550411634614465),(114,85772108734599),(119,1751935993403244575),(122,26575609902),(126,15237452002731508555814),(132,8191345248066774179987),(133,9408924972107942797352),(135,8818259823696691724431),(139,8523265057949247143976),(144,100615985488004),(149,7895918115861831000198),(166,23576857594774246954082331),(174,986374640124461203),(175,1873533182335492113),(177,8301967165713808564359),(179,14020912674527840231453),(184,547232369144430752099806093448),(186,8080394567646874599564),(188,8080520668986331078804),(195,9408924951217289158812),(196,62870636590030026458628232),(197,552178082938475752425625084044),(202,67102393593621030745907342),(210,86871619674145),(212,4685864843626686963729),(216,85772108046369),(219,711654512695975969),(226,3914975527546003476191639839580300),(232,72846340961469238487752861),(238,9445602261634724896913),(249,1387136175772475397),(256,1396185707164590121),(260,106115355779217),(263,132506252222621),(264,6004321182859828938078344638955526),(266,100616522227752),(267,127005875298344),(268,34156139369230098361384977),(269,1441187617638162449),(272,105565532897321),(280,128105521225768),(281,208915732897821),(282,8560118009300832780328),(283,8560081975006121230376),(285,8560118009300832550952),(286,8560118009300698333224),(287,220455974060076),(296,111234309995290302939004969),(297,229254348816429),(299,140752589668557),(303,6383316631413488566420),(307,1941645),(311,7748766872050298593676730391019564),(312,13578136765869318332457),(313,210015244501039),(316,8892344059559316529305),(323,1783487578738401321),(332,106114751782952),(335,9408924972110560370878),(337,596755108650574818371668418696),(338,106114751766568),(339,1819489987813892140),(340,132503030833192),(342,238048294395945),(343,20670013460),(344,106114751537192),(345,132504104607784),(346,132503030603816),(349,1148524020133732499),(351,292766415063351318),(352,15975272216738207817766),(355,940871306263837854014535991342),(357,169327206801427),(359,292768064330842144),(361,61151911480016112704235382378603331625),(370,106115288719400),(372,101717107744808),(373,477891102111388306520408391710),(374,8560113500203512963112),(376,105565532651561),(378,67103463518287554891948182),(380,68010268698597895616839708),(386,1085495068176449671),(389,11807303351596491186201),(392,414366902866223136),(393,4169450585153920466961),(396,106115557081245),(401,132506722082952),(418,9371657641754769235988),(420,1148550411634352305),(424,7121271962204766388360),(425,67102504229048926839382158),(430,169329153163309),(431,140200551833772),(432,9408663723745123418152),(433,77380661294707545067479190),(434,1144019871287582878),(435,1144019320927789214),(438,3210026233041032306717),(441,34155548897790901409284113),(442,4686022485557973016598),(446,8302034753246813479057),(447,38386604776479518051475476),(453,77077913200374231879385247),(455,77379554359467530467352616),(459,57430765657760713921446034),(461,1148550411231813822),(466,4685765761687045275668),(472,828762947488784520),(489,224306412503116),(497,7708107958821392034380084798783520),(502,1603338648190296100),(506,463908149041373204),(507,9445818456957498105896),(508,391848905400377373),(510,1720444883154165807),(511,4685864843627962040351),(515,3969954612755486158934914060533781474299756548),(516,631411082262823192958776557713),(518,1044961571749560453),(519,1153061706366836926),(522,1076474674043977864),(526,828762946817548328),(528,106389641527147772424486943),(533,33852911673054519103692804),(534,120956816367750),(537,229255422681108),(538,1085487370991141009),(539,62267206828500177541898388),(549,59380540563497),(558,463918594401951785),(561,1860056473280110639),(575,129661795582611912733114394),(577,1144046262183247913),(586,237712598388855291637267791900),(587,140752589668512),(590,4685981949313237352479),(592,123709890871453),(594,123160135065756),(603,1085481872694386728),(609,716152614832693380),(611,1153045214564720797),(612,869295893823824007),(615,633902378027459192917488508968),(618,208914457829405),(625,1144037465621446861),(626,8265145769249180598430),(633,38386973832963681820311607),(640,140754602959008),(652,1013416031312617512),(653,16175145000),(656,132506654990502),(664,15638257704),(665,8892344059556766269576),(666,131957033582633),(669,1085476375002030120),(675,14094753694018206924847),(680,2292169807874265781643837184401433),(683,1459208065340612629),(684,38387490413869084560539692),(685,945896811412547764048678862926),(686,4169459615997909925924),(692,9445881510652964077758),(697,132504909717544),(698,67077189419053),(702,1148550411701723343),(708,765078380150118639083020804137),(712,1153045214363123871),(714,405366852517666820),(719,1720444882952609847),(720,8301904129062719357064),(723,1148544911525994536),(725,8301904129062719234088),(727,120959433679001),(729,7748194933777994114737284164452382),(731,229254348898345),(747,67102393472023290916814995),(748,218254266122244),(749,127557308719237),(750,213858904293420),(751,224851335888900),(753,229254348898324),(754,3514653),(755,3547445),(758,3252489),(762,216057927548972),(763,869295893689606294),(766,3514649),(769,3318043),(771,3547421),(775,3252519),(780,3547433),(782,6789226065828391362696),(783,217707194990636),(784,222657145061452),(785,222105241501740),(786,224854020571180),(789,716158662482231443),(790,549498532194082836),(794,77077212197062438848536726),(796,3137847),(798,3547447),(802,13135468948547038421012),(805,19647332235245232410853396),(808,3547457),(809,3252549),(811,3252551),(812,195720653889604),(813,123708212748441),(815,210565000470620),(816,3318105),(818,124826092304153396034289690),(820,217709342736460),(821,1603340847951675433),(822,31434580359941347390857248),(824,33854018585804027250196524),(825,2810177),(830,1013410532009648168),(831,93092269001467617394106388),(833,828746454143115304),(834,100615582834820),(837,3514721),(838,7583793193),(840,1153054011261837488),(841,3416421),(842,3449189),(843,3481957),(845,229255758544937),(849,2941239),(850,33854018585810625662386222),(851,1396163717603188767),(853,1153045214430224529),(855,572010485298741277),(856,3481969),(857,69824827285535),(859,1153061707239137463),(860,1148519072331563158),(861,77379554359468629978980392),(864,3210026235790281138196),(867,1085494518889906311),(877,11806353092076122742801),(880,77380144655275139320225945),(881,1878060425221054484),(888,8301863596116719902868),(890,3210012724991398977556),(901,210015244501054),(903,1720444882952806462),(904,13758603417),(906,3383639),(907,3383607),(908,1720444883153903647),(909,3416445),(910,14056855885013754445856),(912,106389641527148872808505361),(914,1396163717401862175),(916,3383679),(918,4685887373721062572063),(919,87421443301508),(923,169328146358297),(924,1387154319324979225),(925,8301863596116719902856),(927,88517129011230),(931,101715093749800),(932,1153054010859307228),(933,77076142159802075190575246),(936,3578961111766444351517),(941,1396172513025007638),(944,15101173908),(949,3320765255823988736044),(951,77077913200372032856121497),(954,3416373),(957,4685864843627962032153),(958,1720444884227965007),(959,4169256927622238306324),(960,1013396238090027144),(961,3383655),(962,62129319632937),(963,1148550411231420569),(965,85837312131222542831747084),(966,3210026235790281138201),(970,549489736100904980),(971,1468229559052197894),(973,716156463458975889),(975,869295893421146257),(979,828750302903738501),(980,176479804293180),(981,549492484208885789),(983,169328817659940),(988,208915732856892),(990,549492485215731741),(991,292768063995281440),(996,9445602261634255151261),(999,828750302903738504),(1000,140202430685341),(1002,1148550411634352318),(1005,229254348898340),(1006,235301662851092),(1007,100615985537171),(1010,208915397484636),(1012,7563957791725995524232),(1013,28110846071286055890681885),(1015,314473646385435442613234032681),(1018,1441187618107924505),(1019,1720444882482896927),(1020,1837530776884428881),(1021,544755883902032456780040347796),(1023,1013418780964036744),(1032,1720444882482815007),(1033,14056927951404959326249),(1036,140752589529248),(1037,77380144655277889709932703),(1038,405366852517666837),(1040,1013431975908999325),(1042,114362498031749),(1044,72845898068465885511917716),(1047,210015244632126),(1048,140754602934335),(1050,11806425149670160670752),(1057,7674638256169058181253),(1062,208915733028924),(1063,594278925824170941534547869856),(1065,14020966714974589665325),(1067,8892344071105664983173),(1068,77380661164111953040498845),(1071,14093884491596093415511),(1073,15101305038),(1074,38386900045993434027507756),(1077,391848905400385567),(1078,1513271053555212304),(1082,1441187618846146591),(1084,9408879932265995960510),(1087,140203907670182),(1096,1445725307562344510),(1098,549496335721177165),(1099,1148550411634450625),(1101,16175022289),(1104,140202833862860),(1107,1657386792259289136),(1108,132504104681649),(1113,508957339790188576),(1114,1044962121102794887),(1118,1153045213557809305),(1119,210015244632158),(1122,11437445232199360462895),(1123,51509674140275880401838574466934915076),(1125,13208337187768711651407),(1127,140203907670214),(1128,208915397443649),(1131,1153045213557817503),(1133,828750302635278483),(1134,1035950524204638342),(1139,828750303037956231),(1141,58337681405932864185557137),(1142,9445818463007429894320),(1143,5192928280801204129447879286063238),(1144,1603343596999467044),(1145,1153054010859307168),(1146,7583834153),(1147,140202699489439),(1151,7084369467407848358036),(1154,1148550410023739551),(1157,4501446951832616583188),(1158,7047048082313669976084),(1160,1396185707164459033),(1163,86321931657350),(1169,11437553318590417354774),(1172,9445881516150992003248),(1174,11806353092076257116189),(1177,1085495068646211720),(1179,123708816695429),(1181,114362363994247),(1184,8818588628804915822788),(1185,38386715538020300621275180),(1187,15101280465),(1188,169328146456596),(1189,1441187619047464989),(1191,72846082459332233862955144),(1194,1950088878576943126),(1195,77077913376038257987813548),(1198,9445818456959444263057),(1200,9194242064),(1201,80273543823400),(1203,8744747577974843482260),(1204,208915733028956),(1206,14765203589),(1208,1396163717401862169),(1210,828750302635253896),(1214,1085491220019945617),(1226,1720444884228038750),(1230,1787976884513071108),(1231,208915397091373),(1232,89464680084040120937947153),(1234,1387144422109716500),(1235,169329153122324),(1237,1148524020133732502),(1238,106115691372716),(1239,869295895434592406),(1240,1000371008844342412366204846124),(1242,9445818456959310078105),(1243,7121267459154894831764),(1244,1783461190794838047),(1245,1603411766384336932),(1246,1860034479021023263),(1247,208914457788481),(1248,208927879733293),(1250,1148541615004688541),(1251,123710025072799),(1252,1044962118283944007),(1253,15237433991083321770006),(1254,1035937327917416615),(1255,869295344135118995),(1257,1085491219885859020),(1258,1153054010859167904),(1260,72845455346594921403482248),(1262,7637744768021773295752),(1263,10268852361),(1265,38386863053418398358962196),(1267,1013431976714248337),(1268,11806425149670160539665),(1269,1724926490199908383),(1270,123709957578897),(1271,79169199546399),(1272,1884259),(1277,84628312646228808489402376),(1283,169328817659945),(1284,169328146358277),(1285,9445818456959444590745),(1288,210565000470588),(1291,1085491220154163353),(1293,1044949475913834641),(1295,10268876934),(1296,6789226061979496546436),(1297,127557309071495),(1298,1148550411634352311),(1301,1013430326641557663),(1303,572010483352330269),(1306,1441214007528112169),(1308,1085491219013312672),(1309,7583637533),(1311,292768064330792982),(1312,58035154677005093749031057),(1314,62129319673892),(1315,14832746653),(1317,169327206834201),(1319,15100780677),(1320,8892380099902751432838),(1321,1148550411231936732),(1322,1441214007527841809),(1324,1085491220019945631),(1325,1148548761561579675),(1326,1148541614736023735),(1327,1013431975908991133),(1328,1148541613997547677),(1330,572010482345738269),(1332,229255154204713),(1333,572004985794191385),(1334,15906472125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2298062,get4 s2298062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2298062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2364b88639105d 0x4ac062825f0469 0xb841a689ad06f6 0x1b44b1806105ba) (w 0xb9410b8007022e 0x1e0f085310002 0x179c38d89c10929 0x1b7c36b833b066a)) (q (w 0x154c25e88bf06ea 0x1be407c8089079a 0x1bfc02f86ed000e 0x1c0438385970002) (w 0x1bf401080270e06 0x10b2030c6e70e0a 0x1e41ca87611446 0x251c37680070df2))) (q (q (w 0x18423b848d0976 0x1c0401387030a62 0x1b9c00086ff0042 0x1c1438386fd0912) (w 0x157414182c6804f 0x7d423c88130072 0x120c29c8505008e 0x1bfc38185290a9a)) (q (w 0x1c1c2cb87050002 0xe9c02780348073 0x89c0178184806b 0x7cc09a81330006) (w 0x54c23085931292 0xd042f380f30596 0xf741f680790d32 0x437f87070c42)))) (q (q (q (w 0x1bb40fa86fd0912 0x3e407b8210805f 0xbc23d84610262 0x1804253870b006a) (w 0x27b4306863f0cba 0x1b942fa823f0c46 0x1ab436b89a104e2 0x1a6c30586130cea)) (q (w 0x1c0451d86ed03ea 0x1a3418383150036 0x437f87070a72 0x1b8c2ab866a8037) (w 0x177436b86550d26 0x154c25e87ef117e 0xc1c18a801b079a 0x144429585390d1a))) (q (q (w 0x1b9c2cb80270072 0x437f87070e0a 0x11c435587008037 0x1b4432889e90dca) (w 0x1dec3798489109a 0x437f8707061e 0x6c37383690b9e 0x271c1be401b8e0a)) (q (w 0x250c2aa808c804f 0xc5418384bd10ca 0x127c4328078805f 0x1c0419a81f70ec2) (w 0x11c44b887af0192 0x437f807b08c6 0x8438040398b2e 0xe437c8007800e))))) (q (q (q (q (w 0x1b14373805f0dda 0x1f9436885e70c7a 0xe634687070b2e 0x2444017877d0b65) (w 0x1c373402f862a 0xe4c32980f4800f 0x1914335827101a2 0xbc37c80070a56)) (q (w 0x1ac401c83170dda 0x18642f387290d2a 0x1b1436586cd0c7a 0x1b9c29c87e50da2) (w 0x1c1c2cb80010dfe 0xbe38187050036 0x1c0424f807300f1 0x1bb400386f908e2))) (q (q (w 0x1b9c00086ff00be 0xf74003c7050e0e 0x27b2023c7050d1a 0x11842388701094e) (w 0x195c2ec803501ee 0xa1c068858f0dca 0x191428582cb1342 0x1c29581f504a2)) (q (w 0x11c18b83070dda 0x1c0c00086ff0dce 0x179c30c83dd079a 0x1a5436287150da2) (w 0x169436686b10d96 0x1c1437e802f0a7a 0x1e00d87070b2e 0xbe1e780390df9)))) (q (q (q (w 0x118407980ed02a1 0x180c2168029074e 0x3d431181770cae 0x9cc0a481e1093e) (w 0x1ca433284710e02 0x165c3f286c50e2a 0x112425d83d10dfa 0xc1c18080010dfe)) (q (w 0xbc18b86ed062a 0x6c3738703000e 0x1652003c7050e0e 0x196447888950032) (w 0x26c29c8505002a 0x265425e85110b2e 0x1b1436587290d2a 0x1c4b480010dfe))) (q (q (w 0x5638287070036 0x1c00a865f10bd 0x1c1c00d80010dfe 0x271c24b40078e0a) (w 0x11c438081d31032 0x27a437280010dfe 0x1cb436886f30ca2 0xda418787b90b9e)) (q (w 0x1bfc383801b000e 0x1e38286e70002 0x1bb42b483171219 0x29426382570192) (w 0x172400086ff0dce 0xf2a00ac6fd000e 0x3402580550a62 0x7840f486ed0dca)))))) (q (q (q (q (q (w 0x3e428083950332 0x251c2e480010dfe 0x1c0400a84c51142 0x1c37386f90042) (w 0x1b9a00ac7030dfa 0x14e410c40198042 0x7a429580c90dca 0x1b9c28080a50b4e)) (q (w 0x172400a87030e0a 0x1bf400380190e02 0x1a5c05f8406802b 0x18bc31883330e2e) (w 0x1cdc37a80510c52 0x1bb43728317001a 0x7840f480c90aa2 0x140405281990e7e))) (q (q (w 0x141423887010b92 0x144437e87050136 0x1bfc00a80f90572 0x3637380070002) (w 0x6e30986ad04e1 0xe541e1853505c9 0x8645088dd05be 0x4ac01085c90d6d)) (q (w 0x251c0ea81e101ca 0x172452e8501014a 0x144400080190e02 0x1be437e834f002a) (w 0x1bb2006c007001a 0xc4c00986e513da 0x29406485390c5a 0xc3c3c686f309a6)))) (q (q (q (w 0x1c1437386ff0df2 0x1c04000800d000e 0x5c443140138032 0x5626981d309fa) (w 0x85c45a812b05c5 0xe8c02b40218a62 0x1414522851703f2 0xac01087030136)) (q (w 0xa2c30f85ed0c1e 0xddc09b831f065a 0x694079887506e2 0x1a7422180150de6) (w 0x1b944b086490bf6 0x23d429c83130866 0xb4418780a50192 0x1c38286ff0026))) (q (q (w 0x1c04000800d0dce 0x1fec12340078032 0x99c2c085610ac6 0x5dc0bd889b02b2) (w 0x218a006c52d02f2 0x1cfc2e58a5911ae 0x1c0be80190e02 0x27341e440138dfa)) (q (w 0x1be4012804b046e 0x113c3a440158336 0xe1c1a7856d0832 0x904130801505ca) (w 0x25041ca854914da 0x83c37680130de6 0x1104159858511da 0x1bf400c87010b96))))) (q (q (q (q (w 0x1b9c00080070a36 0xb9410b8234802b 0x1524130837f0df2 0x218c3a484e907ae) (w 0x5406a86910e0e 0x1bcc28d82b311da 0xc5c06785cb0026 0x1bfc003820f0dda)) (q (w 0x6438086e70002 0x106c43140158dfa 0x14cc0f4897d092e 0x4dc00e804b0dca) (w 0x7d452586310bfa 0x1bb4067819b002a 0x6438085cb041e 0x1bf400986f301e6))) (q (q (w 0x1c37380010dfe 0x151c18587ea8027 0xc3c25d84bd0f72 0x193c2fc87290e36) (w 0x1dd406782af0bfa 0x17940b640158bf6 0x12f433484930fba 0xf4c03e830f0976)) (q (w 0x264431401d8bb2 0x1b940e98027011e 0x12ec2ef801c8043 0x1b1c4f8401d897a) (w 0x2ec15e800b1216 0x33c009830d000e 0x14400e40258dce 0x33c00a89fb009a)))) (q (q (q (w 0xe541cc80250042 0x130437984571266 0x27ec02585970882 0x1c2588701002a) (w 0x4c0d886ed019e 0x7600086ff0dce 0xfd43ca83e70b29 0x146c381805303ea)) (q (w 0x544fd801d0a5a 0x1bfc25d84bd0b2e 0xc340d880070002 0x1b9c37680cf0026) (w 0x1a5c4dd8582802b 0x192c381862f04fe 0x14b428d81f5134a 0x15941cd857d063e))) (q (q (w 0x171427d8863003b 0x1c1c23887010882 0x6c418680cf002a 0x1c00086ff0dda) (w 0x5625386e70026 0x1c04379844114bd 0x129c37f84b10982 0x860008007002a)) (q (w 0x1c04012c49f14a5 0x5401087070032 0x118200ac007094e 0x123407b876b0742) (w 0x1ce4185809f0a82 0x10cc2f187150c9e 0x17ec2fc85fd0eea 0x1c0a010c0cf061a))))))) (q (q (q (q (q (q (w 0x14dc2c085590a5a 0x152c13f8493091a 0x1fd43dc899f11a2 0x1ca432486d1117e) (w 0x110431487750bce 0x165c00380190e02 0x6c438389e3064a 0x1bb40678013061a)) (q (w 0x1fd2015c0150dce 0xb414a84610ce6 0x3dc3138137009a 0x269c4d2809f0bba) (w 0xc94010802b0e72 0x15bc38389e3065e 0x4c18681b1002a 0x437f86ed019e))) (q (q (w 0x5a010c0070dce 0x6c400e40178a36 0x1bb40678013061a 0x842e286e70882) (w 0x7600c8701000e 0xf2c3ff852d11b9 0x18c42fe81370096 0x3cc00b80e5134a)) (q (w 0x1bcc0f583950ec2 0x218c3a484d31142 0x842e28501003a 0x33c00c87010882) (w 0x437f86ed0362 0x1b9c0098369000e 0x146c17882da802f 0x271c1ca83051276)))) (q (q (q (w 0x208451581210016 0x1be418f8a4f0fbe 0xc3c1b483a513c6 0x72438380070882) (w 0x5c0098015068a 0x1d8200ec0190e02 0x127c013805b085a 0xd1400e81bb0dca)) (q (w 0x5c00a80130dce 0x1c00c87010882 0x146c17882dc802b 0x1be41af8a231276) (w 0x1d84360808b085a 0x298445086f3072a 0x110400a849f004a 0x1bfc18780190e02))) (q (q (w 0x4c1b480070002 0x271c4104015802e 0x29ac379401d8392 0x1c042208761003a) (w 0x437f87070032 0x32400b8013000e 0x92009c6e7002a 0x6438087611142)) (q (w 0x5c00a80c90026 0x3843974007800e 0x4e0e68351028e 0x16d40ff89c908c1) (w 0x1c5439482d90e1e 0xa6418c40158e2e 0x1c72002c7c9000a 0x1b9424884d50852))))) (q (q (q (q (w 0x6640ec81e30dda 0x2c43724017800e 0x13d43908077083e 0x1b3c303868b0f16) (w 0x12440d084d50da2 0x37c09686ed007e 0xec40a289750192 0x14e42598017028e)) (q (w 0x1bfc00380130de6 0x1bf438280750002 0x25a00bc0070e8e 0x287c51040198566) (w 0xf2c37c803d0732 0x1abc20f833d096e 0x1c03a86ed00ca 0x1bfc38384b30a36))) (q (q (w 0x7643e7401d8002 0x1d400986f3003a 0x1a42bf401d800e 0x171c159855f12ae) (w 0x14ec22884868043 0x11402481610286 0xd3c2dc821f0012 0x1a412e857f070e)) (q (w 0x8420681fd0486 0x8ec000857307b6 0xacc4948075047a 0x640c385c70a36) (w 0x1d4009801d000e 0x1bf40038747002e 0x5e2fb86ec8013 0x76004868d0e09)))) (q (q (q (w 0xd5444b88f7053d 0x1e9c34285f68043 0xae37681d9004b 0x13944b686851355) (w 0x42de85bf0aca 0x10da016c007069e 0x1bb40e8871101be 0x734010870714ca)) (q (w 0x1c17386f90572 0x1f54383402f8a5a 0x148401786f30e32 0xb5c16a81ff063e) (w 0x18a438187170e52 0x1be415c8a0708ba 0x1bfc0fa800705ce 0x236c005402f8002))) (q (q (w 0x4c264806b0e5e 0x112423f4035839a 0x1ca4465826f029a 0x1b3c19f83370f06) (w 0x8cc35788950d8a 0x15d4259849100ca 0x1be401585970a0a 0xd4379852708ba)) (q (w 0x437f8707000e 0xcf400a86288073 0x1a1200ac2b9140e 0x19c412489af0bb6) (w 0xcdc39488bf080a 0x1abc20f86c5067e 0x1bcc25980650466 0x437f8007006a)))))) (q (q (q (q (q (w 0x14b400a86f90056 0x15bc38380390e06 0xbc01a86f30966 0x5600086ff000e) (w 0x1c0c22e802d0df1 0x1c01a80010dfe 0xc7c4de402b8b8e 0x99450383870c52)) (q (w 0x28944ab857f0df2 0xac296855f0692 0xd437980150b8e 0x1bfc004801d005e) (w 0x1bf427580070002 0xaac1c18362802b 0x1c0c0e8800c8057 0x20a409f80110782))) (q (q (w 0x124437685af01be 0x73417386f90912 0xab4368400d800e 0x1be42cb800d0b52) (w 0xf6a006c00705ce 0x124437687110fa2 0x281c29385888023 0x117c07e8032805b)) (q (w 0xb4314869d0a86 0x281c2db844b0a0a 0x440108703040e 0x39c0068707120a) (w 0xb9c37c81050de6 0x7400380010dfe 0x3600480150dfa 0x1a92008c491002d)))) (q (q (q (w 0xe4211842708fe 0x1bcc27a817f08b2 0x17dc01a86e5036e 0x1c2c367868b0f3e) (w 0x1b143948273117e 0x1c07380110b52 0x1bfc38384b10b2e 0x1bf400e856f0002)) (q (w 0x260068009002a 0xbf43a588e70141 0x206c15b88a90542 0x171c0e6876f120a) (w 0x4144d586f88023 0x2400e80110de6 0x1bfc00a80e7001a 0x2637e80070002))) (q (q (w 0x361fe86390401 0x18d42e1810f0329 0x2b448b81c48023 0x23ac1a98635007e) (w 0x560ec8355070a 0xc5c12380110dd9 0xe141588299054a 0x1c0e683010e8e)) (q (w 0x1ab2008c6fd06aa 0xa4429588a70d36 0x4437280178852 0x12c438384b30de6) (w 0x2425380010dfe 0x21401587e88023 0x1c41aa81cd0812 0x5cc0ac8208803b))))) (q (q (q (q (w 0x1cbc033808110b2 0x73400a801d0272 0xc5c3768011002b 0x12c425987070de6) (w 0x1c00086ff094e 0x1c1400483010dfa 0x36407084c28023 0x863cd8197003b)) (q (w 0x1cba002c7470009 0xae04c843100c6 0x5e437283db0f36 0x1406f8711002e) (w 0x1c1418084eb0b9a 0x1bb400386fd039a 0x4a002c009062e 0x1bf4003874700ea))) (q (q (w 0x62a009c705002e 0x10ec02d80b1122e 0x1c400a88f7010e 0x1bb400280130dca) (w 0x1bf400381cd062e 0x1f3a002c0090602 0x5ea009c74700ea 0x1a2c27a848901be)) (q (w 0x6ac38582590dba 0x1b9418f89ad0852 0xb9c42781dd0712 0x1c1c2e686b30df2) (w 0x1bfc382830109d6 0x1437980110002 0x2418b86ed03b2 0x4a00ac0070dfa)))) (q (q (q (w 0x2418b86ed03b2 0x5da009c0070dfa 0x100452383db14b6 0x16b42b882d30a96) (w 0x1e5c2248460802f 0x198c35480170ff2 0x20c3928625063e 0x18dc33a86ad0036)) (q (w 0x14ac29c87850d36 0x1c1418080df0e22 0x76418a83070022 0x1bf400483170dda) (w 0x41415c8015000e 0x437f80050de6 0x1e9c01d40058026 0x1be417382bb069e))) (q (q (w 0x1bb40ec8015000a 0x2437e8007062e 0xcc351875a800b 0x1b7c0ff89548023) (w 0x44381855b0a42 0x5620082b90ade 0x39c09f862b13bd 0x1c440bc83db002a)) (q (w 0x1c1c00381d901be 0x1bb400283010dfa 0x1aa42cb84b1062e 0x1c1c009800d0c4a) (w 0xc1c18a80010dfe 0x27ac38c400d8012 0x1bfc00686f3067a 0xec2006c7070002)))))))) (q (q (q (q (q (q (q (w 0x4e17389cf13be 0x1bb40ec800d0df2 0x1c37e8009062e 0x24145238828801b) (w 0x291c4b340158716 0xd244ab857f1252 0x44381852d0abe 0x37c00a86f3020a)) (q (w 0x1b8437c80190dfe 0x400381d90b8e 0xc1c18a86ed001a 0x241808005062e) (w 0xc3c27940058dfa 0x1bfc38380050656 0x224451a40098002 0x85c170400d8b2e))) (q (q (w 0x10d4047401185d2 0x65c0c784e3090a 0x364070800b012a 0x277c09f40158396) (w 0x70c08887df01be 0xb6c18f86ae802f 0x50c06c800b042a 0x12c417480750d06)) (q (w 0x1bcc08880010dfe 0x1c3838005145e 0x8ca00cc0090df2 0xc3436d86490e36) (w 0x6e00c80050e0e 0x278c382831f0029 0x1c43cd80c90efe 0x44400c801b0dca)))) (q (q (q (w 0x6e41868a2f0de6 0x14275800702ca 0x2437c87070962 0x1fa00ac0010dfe) (w 0x1be400a86ed002e 0x1400387070012 0x231c29887028013 0x9fc0f880cd046e)) (q (w 0x1ebc1648a0903fe 0x179c160892d06ee 0x135436886510c7a 0xc3424885391166) (w 0x1be415c80010dfe 0x1c03a8705000a 0x17042078414802b 0x1cbc51f8399063e))) (q (q (w 0x174c47b83db01ce 0x1c440e187d111fe 0x1d400a86ed01be 0x14004836909d6) (w 0x1447a80070df2 0x21ac37940158e0a 0x437f80150033 0x1ef200ac0050df2)) (q (w 0x18843b582a70b36 0x5ac06681548037 0x1b442f386070592 0x150403e860309aa) (w 0xc3415c801b054e 0x57a00dc3270922 0x6c016c2530512 0x1cba00dc4910572))))) (q (q (q (q (w 0x840c48a1b0046 0x1b940e582b5088a 0xafc18f801b0043 0x12a4257845b0182) (w 0x1437c80010dfe 0x15cc47b807502fa 0x2400a851b000e 0x188c4628702805f)) (q (w 0x166c001871710fe 0x191c0ff81f703f2 0x1efc3de80ff020e 0x1bfc060892d059e) (w 0xc3437c82b90002 0x2400a80050dda 0xe744ce89ca8007 0x16a425b81f90d8a))) (q (q (w 0x1664224889b0f56 0xae400086ff08ee 0x1418680070df2 0x33446340338922) (w 0x179c2f187031412 0x1a3c34388790c7a 0xcc00d842309ea 0x241b484eb0c3e)) (q (w 0xc3415c80010dfe 0xc9c18f8491002a 0xb400286f90642 0x124400286f90572) (w 0xbc001831f0042 0x1d42b9851b11ee 0x5f400a80070012 0x287c0a340038dda)))) (q (q (q (w 0x1c40e5801b80b2 0x8843a8828d0dca 0x141b486ed0006 0xe00386f90572) (w 0xe64110851b0795 0x226c397806b0f4e 0x37c0e187d111fe 0x2400283690006)) (q (w 0x1bfc00c8015000e 0xe00286f90002 0x1f4447f802b07b5 0x1bb437980df0e22) (w 0x7040dc81ad0dca 0xda400380030332 0xd82001c009000a 0x94440e40158222))) (q (q (w 0x193433686930d62 0x20d43bf852b0c92 0x6e41868015051e 0x2400380170dda) (w 0x12bc2548003000a 0x437f84b30de6 0x112433240198e0a 0x10943fc814d0b32)) (q (w 0x108427a832d0c4a 0x1944345894b10ea 0x22cc36886c50d9e 0x28a010c49109aa) (w 0xa4c4b683770912 0x75c0a186e50d0a 0x1bfc01086ed01be 0x5437980190002)))))) (q (q (q (q (q (w 0x1d417483b10332 0x240018539061e 0x23d43828007000a 0x287a00ac705000a) (w 0x1a1400cc143083a 0x42c174851b081a 0x24001800100ea 0x2da010c007002a)) (q (w 0x4440e5813f003a 0x5fc20184608057 0x162c368816907c6 0x1f743ca85e70bca) (w 0x1f6c33a8649134a 0x286a016c30d03ea 0xe6441284a514a2 0x5aa017c44512da))) (q (q (w 0xf8c21586d10c0e 0x31a019c1850126 0xbc00580330d0a 0x34c2ec80290206) (w 0x21b401680c9019a 0x26e407784f50cde 0x111401586f30966 0xddc372827f00e2)) (q (w 0x182c343821b125a 0x124418887db0c92 0x13ac37681b9061a 0x1c2b780010dfe) (w 0x5401081f5000a 0x57400540298006 0x233c1d583b307b6 0x149c4b687030d0a)))) (q (q (q (w 0x842db8a690912 0x240018015061e 0xa438880df000a 0x1a1409f4009800e) (w 0x75c03884451086 0x1b6c1bb86e504fe 0x1bcc0d680090c92 0xa418780df002e)) (q (w 0xc00280070042 0x287c0a04003802a 0x79c0be872f05d6 0x1bf43a387010b56) (w 0x265088810800b 0x1c1c005c5c90a01 0x1bfc00286f30012 0x1c0f386f90002))) (q (q (w 0x1c0437e83170e0a 0x1682004c6ed0006 0x1bf43a380df00ea 0xc00480158e02) (w 0x141b34009800e 0xe3c35d82fb063a 0x1c00485cb0566 0x133c37e80030e02)) (q (w 0x1c0400380090b96 0x1c00a86fd0006 0x20641ed40058006 0x173c0e78591117a) (w 0x1bfc37683f90de6 0x1c04003800106d2 0x2637c80050006 0x295406484330c91))))) (q (q (q (q (w 0x279c39786e511fe 0xfe437981cf12da 0x41b486ff0df2 0x1c00187010a72) (w 0x8c41e540158e0a 0x1cbc372839913ba 0x194447f814714aa 0x26fc0b186d1143e)) (q (w 0x54244886309ee 0x134c38285010a72 0xfe437981cf00ea 0xda437f86f90dda) (w 0x243808001000a 0x2282004c0070006 0x5627f850307e2 0x22844f689ef10d5))) (q (q (w 0x1c38880010dfe 0x26c2010c0030e02 0x130423a859f0cc2 0x1b7c1ae80210e0e) (w 0x1a9c31b863d0eea 0x293c3c0872f0de6 0x1c04003812f0dfe 0x438282b90006)) (q (w 0x14003800900ea 0x7452040098df2 0x73c15a806f129e 0x26443184fc803b) (w 0x1bc4a7801d031a 0x6d43728447056a 0x73c3c387070062 0x2400283690df2)))) (q (q (q (w 0x7600380030e02 0x1bfc00e83f90de5 0x7637c80050002 0x271c0ba89d309f9) (w 0x127c0ed89370046 0x172010c0df0cb6 0x8439787810c56 0x1c06f80030e02)) (q (w 0x1c1c2e280148043 0x1a9c31e86df0fee 0x127c32d80210de6 0x1bfc00e86ed03b6) (w 0xc38080070002 0x1600480050df2 0x73c37880430761 0x1274379400985d2))) (q (q (w 0xba403a8018802b 0x13e441883728033 0x24dc4b688a10912 0x5438380190d0a) (w 0x6640f2830d0dca 0x146400483b10dfa 0x1c1417480010dfe 0x1c0433e86ed00ea)) (q (w 0x2600380050006 0x7f200ac5cb07ed 0x85417682db06ca 0x50c00a873b143e) (w 0x24cc00282e9003e 0xc380800700ea 0x23ba00ac0090a36 0x171435c841d0552))))))) (q (q (q (q (q (q (w 0xba40008011002a 0x110425b851b000a 0xc38080070012 0x441cc86848023) (w 0x2403a851b1266 0xc3808007000a 0x5bc04e8190800b 0x18dc3ba8a068013)) (q (w 0x271c379833d0e4a 0x172c51c8a0b062e 0x1400086ff03ce 0x1bb400380030e02) (w 0x1dd438d81668023 0x4437e89230c6e 0x245a00ac2b90dda 0xadc01b40098012))) (q (q (w 0x67c1ff401985ce 0x2754450895c803b 0x7e37281e50b8a 0x1bb43828a3b0009) (w 0x10406183968043 0x444173834d136e 0x1dd406489a48047 0x6d41bb86490ec2)) (q (w 0x13241bc82f48053 0xb606e89170e5e 0xb40a3838102ed 0x4244a389df02b6) (w 0xb60ed84ff09fa 0x2606e872f0011 0xc380849f0059 0x1cbc47f402d800e)))) (q (q (q (w 0x88447387a7122e 0x1c040ed8005005a 0x1a016c0070006 0x1bcc01689c70e22) (w 0x1bfc38386f90d66 0xb600187010002 0x6a437e82e70049 0x76c01680170de6)) (q (w 0x1400086ff0042 0x1c1c0018701000e 0x6d401840258dca 0xbc00886fc805f) (w 0x1c1c01286ed0dca 0x12243d4821a805f 0x110450b84fd0dfa 0x1bf414680288063))) (q (q (w 0xc44e384d10046 0xc5c2cb802f0df2 0x1c040038005039e 0x9437287070006) (w 0x4437c40238dda 0x6a437e81e70026 0x1c00280230de6 0x1bfc38380030e02)) (q (w 0x4601286e50002 0xdbc4ef831f0bad 0x1b440888651027e 0x3c3dc80090df2) (w 0x1224250828d061e 0x1450b82f90dfa 0x1c040ed81650882 0x260be80070006))))) (q (q (q (q (w 0x1c1c0048711138d 0xc38080110dca 0x1bf2004c007004a 0x2437981a9041e) (w 0x1437280250022 0x1bfc38380030e02 0x5c01640098002 0x46010800f800e)) (q (w 0xb9c37e83310019 0x130435986f90c3a 0x1c1401080110de6 0x437f8707000a) (w 0x1c0400481e500e2 0x271a006c0070006 0x285c4be89d907f6 0x6a008c0710886))) (q (q (w 0x1c400280110442 0x1c0400481e5001a 0x52008c0070006 0x1be400886f3020a) (w 0x3400086ff0e0e 0x44415188628023 0x6437e801d0de6 0x1bb4383800d062e)) (q (w 0x1c400880010dfe 0x1c00187010012 0xc8c2bd802a8027 0x1bcc0098503004e) (w 0x4400c86fd003a 0x110c37f86ed062e 0x240f2800d00e2 0x400380030e02)))) (q (q (q (w 0x3e00780118e0e 0x1c1c00786b30de5 0x245a009c0010dfe 0x1a1409f80c90cfe) (w 0x214c13f82811086 0x19442f3871b06de 0x1fdc19886df0dae 0x1be413c86fd061e)) (q (w 0x4400786f30026 0x1c40f2800d0b2e 0x1bfc38380090886 0x1c0400380050002) (w 0x79c00540098006 0x1bfc37c836d0dfa 0xc38080070002 0x23d437e400d8012))) (q (q (w 0x3c0ed800a801f 0x1401087050012 0x2e00380030e02 0x13ec43185650b75) (w 0x2c00484410b8a 0xb7a007c0030e02 0x32409d864b063e 0xc340ce81f50ec2)) (q (w 0x3c45088570d0a 0x1bf4146800d0002 0x1e1c379800503ce 0xc38080090016) (w 0x171428080070dda 0xc38080090016 0x240058007003e 0x23ca000c0030e02)))))) (q (w 0x40ed89b5138a 0x1c04004800b0b8a 0x70006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h59 h60 h64 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2298062 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z941,Z1958,Z3446⟩,⟨Z284,Z1187,(R u101 Z2304 101),Z3742⟩,⟨Z529,Z1500,(R Z2486 u108 108),(R (R Z4138 u60 60) u124 124)⟩,⟨Z737,Z1645,Z2908,Z737⟩⟩,⟨⟨(R u65 Z66 65),Z989,Z2019,Z3522⟩,⟨(R Z349 u69 69),Z1217,Z2370,Z3789⟩,⟨Z555,Z1554,(R Z2645 u123 123),Z555⟩,⟨Z781,Z1783,(R u57 Z3124 57),Z781⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1060 85),(R u100 Z2054 100),Z3610⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),Z2401,Z3866⟩,⟨(R Z614 u108 108),Z1574,(R u62 (R u50 Z2770 50) 62),(R Z614 u108 108)⟩,⟨Z797,(R u100 Z1860 100),(R Z3261 u125 125),Z797⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1109 85),(R Z2196 u59 59),Z3649⟩,⟨(R u106 Z500 106),(R (R Z1391 u89 89) u123 123),Z2428,Z3896⟩,⟨(R Z665 u69 69),Z1598,Z2838,(R Z665 u69 69)⟩,⟨Z819,(R u37 Z1907 37),Z3328,Z819⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z946,(R u37 Z1970 37),Z3460⟩,⟨Z289,Z1196,Z2329,Z3761⟩,⟨Z539,(R u62 Z1510 62),(R (R u50 Z2562 50) u58 58),Z539⟩,⟨Z755,Z1655,(R u57 Z2923 57),Z755⟩⟩,⟨⟨Z88,(R Z1015 u28 28),Z2031,Z3563⟩,⟨Z377,Z1221,Z2383,Z3825⟩,⟨Z559,Z1559,Z2654,Z559⟩,⟨Z785,(R u100 Z1796 100),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z785⟩⟩,⟨⟨(R u65 Z130 65),Z1076,(R u57 Z2076 57),Z3615⟩,⟨Z459,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2413,Z3875⟩,⟨Z618,Z1583,(R (R (R Z2804 u114 114) u117 117) u126 126),Z618⟩,⟨Z807,(R (R u100 Z1869 100) u108 108),Z3300,Z807⟩⟩,⟨⟨Z181,(R u21 Z1130 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3665⟩,⟨Z513,Z1428,Z2434,Z3940⟩,⟨Z694,Z1606,Z2849,Z694⟩,⟨Z823,(R u37 Z1911 37),Z3341,Z823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z962 u17 17),(R u101 Z1987 101),Z3508⟩,⟨Z305,Z1201,(R u62 Z2345 62),Z3775⟩,⟨Z544,(R u62 Z1515 62),Z2594,Z544⟩,⟨Z772,Z1712,(R u57 Z2927 57),Z772⟩⟩,⟨⟨(R u1 Z102 1),Z1033,(R u100 Z2044 100),Z3569⟩,⟨Z401,Z1225,Z2388,Z3829⟩,⟨(R u44 Z574 44),Z1563,(R u100 Z2683 100),(R u44 Z574 44)⟩,⟨Z789,(R u100 Z1800 100),(R (R Z3233 u59 59) u64 64),Z789⟩⟩,⟨⟨Z152,(R u21 Z1080 21),(R u106 Z2161 106),Z3619⟩,⟨(R u26 Z473 26),Z1341,Z2417,Z3879⟩,⟨(R Z639 u5 5),Z1587,Z2813,(R Z639 u5 5)⟩,⟨Z811,(R u37 Z1879 37),(R (R Z3313 u124 124) u126 126),Z811⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1142 21),(R u44 Z2230 44),Z3696⟩,⟨Z518,(R (R Z1446 u90 90) u124 124),(R u44 Z2446 44),Z3972⟩,⟨Z715,(R (R Z1629 u28 28) u64 64),(R Z2880 u64 64),Z715⟩,⟨Z883,(R u101 Z1932 101),Z3380,Z883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z972,(R u101 Z1998 101),Z3515⟩,⟨Z335,Z1213,Z2359,Z3783⟩,⟨Z548,Z1529,(R (R Z2641 u113 113) u123 123),Z548⟩,⟨Z777,(R u106 (R u100 Z1753 100) 106),(R u62 (R u57 Z3111 57) 62),Z777⟩⟩,⟨⟨(R u65 Z116 65),Z1039,(R u100 Z2049 100),Z3575⟩,⟨Z405,(R u57 (R u26 Z1239 26) 57),Z2392,Z3835⟩,⟨Z594,Z1570,(R u62 (R u50 Z2764 50) 62),Z594⟩,⟨Z793,(R u100 Z1845 100),Z3257,Z793⟩⟩,⟨⟨Z172,(R u85 Z1105 85),(R u44 Z2174 44),Z3639⟩,⟨(R u106 Z489 106),(R Z1367 u59 59),Z2424,Z3883⟩,⟨Z647,Z1592,Z2824,Z647⟩,⟨Z815,(R u101 Z1895 101),Z3321,Z815⟩⟩,⟨⟨Z258,(R u85 Z1169 85),(R u37 Z2278 37),Z3730⟩,⟨Z522,(R u21 Z1462 21),Z2477,(R (R Z4062 u60 60) u124 124)⟩,⟨Z721,Z1639,Z2896,Z721⟩,⟨(R u50 (R u26 Z903 26) 50),(R u101 Z1938 101),Z3432,(R u50 (R u26 Z903 26) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z943,(R u37 Z1959 37),Z3447⟩,⟨Z286,Z1189,(R u101 Z2311 101),Z3749⟩,⟨Z530,(R u26 Z1501 26),(R Z2487 u108 108),(R (R Z4151 u60 60) u124 124)⟩,⟨Z742,Z1650,Z2909,Z742⟩⟩,⟨⟨(R u65 Z68 65),Z990,Z2020,Z3524⟩,⟨(R Z352 u69 69),Z1218,(R u106 Z2373 106),Z3792⟩,⟨Z556,Z1556,Z2647,Z556⟩,⟨Z782,Z1785,(R u62 Z3178 62),Z782⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1062 85),(R u100 Z2055 100),Z3611⟩,⟨(R u65 Z437 65),(R u26 Z1293 26),Z2409,Z3868⟩,⟨(R Z615 u108 108),Z1579,(R u62 (R u50 Z2771 50) 62),(R Z615 u108 108)⟩,⟨Z804,(R (R u100 Z1865 100) u108 108),(R (R Z3263 u123 123) u125 125),Z804⟩⟩,⟨⟨Z178,(R u85 Z1110 85),Z2214,Z3651⟩,⟨(R u106 Z503 106),(R (R Z1393 u89 89) u123 123),Z2429,Z3897⟩,⟨(R Z669 u69 69),Z1599,Z2839,(R Z669 u69 69)⟩,⟨Z820,(R u37 Z1908 37),Z3331,Z820⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z954,(R u37 Z1972 37),Z3462⟩,⟨Z293,Z1197,(R u62 Z2332 62),Z3762⟩,⟨Z541,(R u26 Z1511 26),(R (R u50 Z2563 50) u58 58),Z541⟩,⟨Z765,Z1656,(R u57 Z2924 57),Z765⟩⟩,⟨⟨(R u1 Z91 1),Z1020,(R Z2034 u36 36),Z3564⟩,⟨Z378,Z1222,Z2385,Z3826⟩,⟨Z560,Z1560,(R u50 Z2660 50),Z560⟩,⟨Z786,(R u100 Z1797 100),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z786⟩⟩,⟨⟨Z141,(R u21 Z1077 21),(R u57 Z2080 57),Z3616⟩,⟨(R u26 Z462 26),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2414,Z3876⟩,⟨Z619,Z1584,Z2806,Z619⟩,⟨Z808,(R (R u100 Z1870 100) u108 108),Z3310,Z808⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1131 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3668⟩,⟨Z515,Z1437,Z2435,Z3952⟩,⟨Z695,Z1608,(R Z2855 u117 117),Z695⟩,⟨Z824,(R u37 Z1912 37),Z3351,Z824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z967,(R u101 Z1995 101),Z3509⟩,⟨Z318,Z1202,(R u62 Z2349 62),Z3776⟩,⟨Z545,(R u62 Z1516 62),(R Z2615 u59 59),Z545⟩,⟨Z773,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u57 Z2928 57),Z773⟩⟩,⟨⟨(R u1 Z103 1),Z1036,Z2045,Z3570⟩,⟨Z402,Z1226,Z2389,Z3830⟩,⟨(R u44 Z578 44),Z1565,(R u100 Z2692 100),(R u44 Z578 44)⟩,⟨Z790,(R u100 Z1801 100),(R (R Z3234 u59 59) u64 64),Z790⟩⟩,⟨⟨Z155,(R u21 Z1083 21),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3620⟩,⟨(R u26 Z476 26),(R (R Z1363 u28 28) u59 59),Z2418,Z3880⟩,⟨(R Z643 u5 5),Z1588,Z2814,(R Z643 u5 5)⟩,⟨Z812,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3316 u124 124) u126 126),Z812⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1144 21),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u60 60),Z3716⟩,⟨Z519,(R u21 Z1449 21),(R u44 Z2448 44),(R (R Z3978 u60 60) u124 124)⟩,⟨Z718,(R Z1630 u64 64),(R Z2881 u64 64),Z718⟩,⟨(R u26 Z897 26),(R u101 Z1933 101),Z3395,(R u26 Z897 26)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z982,(R u101 Z1999 101),Z3517⟩,⟨Z343,Z1214,(R u106 Z2362 106),Z3784⟩,⟨Z550,Z1540,(R (R Z2642 u113 113) u123 123),Z550⟩,⟨Z778,(R u106 Z1756 106),(R u62 (R u57 Z3112 57) 62),Z778⟩⟩,⟨⟨(R u65 Z117 65),Z1040,(R u100 Z2050 100),Z3577⟩,⟨Z406,(R u57 (R u26 Z1242 26) 57),Z2394,Z3841⟩,⟨Z603,Z1571,(R u50 Z2765 50),Z603⟩,⟨Z794,(R u100 Z1848 100),(R (R Z3258 u123 123) u125 125),Z794⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1106 85),(R u44 Z2177 44),Z3641⟩,⟨(R u106 Z492 106),(R Z1388 u89 89),Z2425,Z3884⟩,⟨Z648,Z1595,(R Z2829 u53 53),Z648⟩,⟨Z816,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3322,Z816⟩⟩,⟨⟨Z261,(R u85 Z1170 85),(R u37 Z2281 37),Z3732⟩,⟨Z524,(R u85 Z1475 85),(R Z2482 u108 108),Z4070⟩,⟨Z723,Z1641,Z2903,Z723⟩,⟨Z921,(R u101 Z1940 101),Z3433,Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z944,(R u37 Z1961 37),Z3456⟩,⟨Z287,Z1193,(R u101 Z2317 101),Z3756⟩,⟨Z531,(R u62 Z1504 62),(R u57 (R u50 Z2490 50) 57),(R (R Z4162 u60 60) u124 124)⟩,⟨Z746,Z1653,Z2910,Z746⟩⟩,⟨⟨(R u65 Z69 65),(R Z1011 u28 28),Z2025,Z3525⟩,⟨Z353,Z1219,(R Z2379 u126 126),Z3820⟩,⟨Z557,Z1557,(R u50 Z2648 50),Z557⟩,⟨Z783,(R (R Z1787 u33 33) u36 36),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z783⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1066 85),(R u100 Z2056 100),Z3613⟩,⟨(R u65 Z443 65),(R u26 Z1294 26),Z2411,Z3873⟩,⟨(R Z616 u108 108),Z1580,Z2795,(R Z616 u108 108)⟩,⟨Z805,(R (R u100 Z1866 100) u108 108),Z3298,Z805⟩⟩,⟨⟨Z179,(R u85 Z1111 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3661⟩,⟨(R Z506 u90 90),Z1425,Z2430,(R (R Z3915 u60 60) u124 124)⟩,⟨Z671,Z1603,Z2840,Z671⟩,⟨Z821,(R u37 Z1909 37),Z3337,Z821⟩⟩⟩,⟨⟨⟨Z35,Z956,(R u101 Z1985 101),Z3500⟩,⟨(R Z296 u69 69),Z1199,(R u62 Z2339 62),Z3763⟩,⟨Z542,(R u26 Z1512 26),(R (R u50 Z2565 50) u58 58),Z542⟩,⟨Z768,Z1657,(R u57 Z2925 57),Z768⟩⟩,⟨⟨(R u1 Z92 1),Z1024,(R u100 Z2042 100),Z3566⟩,⟨Z382,Z1223,Z2386,Z3827⟩,⟨Z564,Z1561,(R u100 Z2679 100),Z564⟩,⟨Z787,(R u100 Z1798 100),Z3211,Z787⟩⟩,⟨⟨Z146,(R u21 Z1078 21),(R u57 Z2083 57),Z3617⟩,⟨(R u26 Z465 26),(R (R u26 Z1313 26) u58 58),Z2415,Z3877⟩,⟨Z621,Z1585,Z2811,Z621⟩,⟨Z809,(R u37 Z1873 37),(R (R Z3311 u124 124) u126 126),Z809⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1133 21),(R (R Z2221 u108 108) u123 123),Z3670⟩,⟨Z516,(R (R Z1442 u90 90) u124 124),(R u44 Z2436 44),(R (R Z3958 u60 60) u124 124)⟩,⟨Z697,(R Z1627 u28 28),(R Z2858 u117 117),Z697⟩,⟨Z825,(R u37 Z1913 37),Z3353,Z825⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z970,(R u101 Z1996 101),Z3510⟩,⟨Z331,Z1205,(R Z2351 u42 42),Z3778⟩,⟨Z546,(R u62 (R u26 Z1518 26) 62),(R Z2616 u59 59),Z546⟩,⟨Z774,(R u106 (R u100 Z1749 100) 106),(R (R (R u57 Z2929 57) u58 58) u59 59),Z774⟩⟩,⟨⟨(R u1 Z104 1),Z1037,Z2047,Z3572⟩,⟨Z403,Z1227,Z2390,Z3832⟩,⟨(R u44 Z580 44),Z1566,(R (R Z2695 u114 114) u124 124),(R u44 Z580 44)⟩,⟨Z791,Z1808,(R (R Z3236 u59 59) u64 64),Z791⟩⟩,⟨⟨Z158,(R u21 Z1085 21),Z2170,Z3632⟩,⟨(R Z481 u42 42),(R (R Z1364 u28 28) u59 59),Z2420,Z3881⟩,⟨(R Z644 u5 5),Z1589,Z2815,(R Z644 u5 5)⟩,⟨Z813,(R u101 Z1889 101),Z3317,Z813⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1166 85),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u60 60),Z3718⟩,⟨Z520,(R u21 Z1452 21),(R Z2459 u64 64),Z4025⟩,⟨Z719,(R (R Z1631 u28 28) u64 64),(R Z2883 u64 64),Z719⟩,⟨(R u50 (R u26 Z898 26) 50),(R u101 Z1934 101),Z3408,(R u50 (R u26 Z898 26) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z985 u81 81),(R u101 Z2000 101),Z3519⟩,⟨Z344,Z1215,(R u106 Z2366 106),Z3786⟩,⟨Z551,(R (R Z1551 u90 90) u126 126),(R Z2643 u113 113),Z551⟩,⟨Z779,Z1765,(R u57 Z3117 57),Z779⟩⟩,⟨⟨(R u65 Z118 65),Z1041,Z2051,Z3579⟩,⟨(R u1 Z408 1),(R u57 (R u26 Z1245 26) 57),Z2399,Z3854⟩,⟨Z605,Z1572,(R u62 Z2767 62),Z605⟩,⟨Z795,(R u100 Z1856 100),(R (R Z3259 u123 123) u125 125),Z795⟩⟩,⟨⟨Z175,(R u85 Z1107 85),(R u44 Z2179 44),Z3644⟩,⟨Z496,(R (R Z1389 u89 89) u123 123),Z2426,Z3885⟩,⟨Z651,Z1596,(R Z2832 u53 53),Z651⟩,⟨Z817,Z1905,Z3325,Z817⟩⟩,⟨⟨Z262,(R u85 Z1171 85),(R u37 Z2294 37),Z3733⟩,⟨Z525,(R u85 Z1481 85),(R Z2483 u108 108),(R (R Z4076 u60 60) u124 124)⟩,⟨Z724,Z1642,Z2906,Z724⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u101 Z1941 101),Z3437,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z945,(R u37 Z1969 37),Z3458⟩,⟨Z288,Z1195,(R (R Z2325 u105 105) u125 125),Z3759⟩,⟨Z532,(R u62 (R u26 Z1507 26) 62),(R u50 Z2560 50),(R (R Z4166 u60 60) u124 124)⟩,⟨Z751,Z1654,Z2911,Z751⟩⟩,⟨⟨(R u65 Z70 65),(R Z1013 u28 28),Z2026,Z3545⟩,⟨Z365,Z1220,Z2382,Z3823⟩,⟨Z558,Z1558,(R u50 Z2651 50),Z558⟩,⟨Z784,(R (R Z1788 u33 33) u36 36),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z784⟩⟩,⟨⟨(R u65 Z129 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2057,Z3614⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R u26 Z1310 26) u28 28) u58 58),Z2412,Z3874⟩,⟨(R Z617 u108 108),Z1582,(R (R (R Z2801 u114 114) u117 117) u126 126),(R Z617 u108 108)⟩,⟨Z806,(R (R u100 Z1868 100) u108 108),Z3299,Z806⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1112 85),(R (R Z2218 u105 105) u108 108),Z3663⟩,⟨Z512,Z1426,Z2432,(R (R Z3937 u60 60) u124 124)⟩,⟨Z684,Z1605,Z2841,Z684⟩,⟨Z822,(R u37 Z1910 37),Z3339,Z822⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z957 u17 17),(R u101 Z1986 101),Z3501⟩,⟨(R Z298 u69 69),Z1200,(R u62 Z2343 62),Z3764⟩,⟨Z543,(R u62 (R u26 Z1513 26) 62),(R (R u50 Z2567 50) u58 58),Z543⟩,⟨Z771,Z1658,(R u57 Z2926 57),Z771⟩⟩,⟨⟨(R u1 Z100 1),Z1029,(R u100 Z2043 100),Z3568⟩,⟨Z400,Z1224,Z2387,Z3828⟩,⟨Z565,Z1562,Z2680,Z565⟩,⟨Z788,(R u100 Z1799 100),(R (R Z3232 u59 59) u64 64),Z788⟩⟩,⟨⟨Z149,(R u21 Z1079 21),(R u122 (R u106 Z2160 106) 122),Z3618⟩,⟨(R u26 Z471 26),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2416,Z3878⟩,⟨Z622,Z1586,Z2812,Z622⟩,⟨Z810,(R u37 Z1875 37),(R (R Z3312 u124 124) u126 126),Z810⟩⟩,⟨⟨Z184,(R u21 Z1140 21),(R (R Z2222 u105 105) u123 123),Z3689⟩,⟨Z517,(R (R Z1443 u90 90) u124 124),Z2437,Z3966⟩,⟨Z704,(R (R Z1628 u28 28) u64 64),Z2859,Z704⟩,⟨Z827,(R u37 Z1915 37),Z3378,Z827⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z971,(R u101 Z1997 101),Z3512⟩,⟨Z334,Z1206,(R u106 Z2356 106),Z3780⟩,⟨Z547,(R u62 (R u26 Z1519 26) 62),(R Z2618 u59 59),Z547⟩,⟨Z775,(R u100 Z1751 100),(R u62 (R u57 Z3106 57) 62),Z775⟩⟩,⟨⟨(R u65 Z115 65),Z1038,(R u100 Z2048 100),Z3574⟩,⟨Z404,Z1228,Z2391,Z3833⟩,⟨(R Z586 u28 28),Z1569,Z2753,(R Z586 u28 28)⟩,⟨Z792,(R Z1817 u97 97),Z3246,Z792⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1086 21),(R u44 Z2171 44),Z3635⟩,⟨Z486,(R (R Z1365 u28 28) u59 59),Z2421,Z3882⟩,⟨Z645,Z1591,Z2823,Z645⟩,⟨Z814,(R u101 Z1891 101),Z3318,Z814⟩⟩,⟨⟨Z247,(R u85 Z1167 85),Z2276,Z3725⟩,⟨Z521,(R u21 Z1461 21),Z2475,(R (R Z4031 u60 60) u124 124)⟩,⟨Z720,(R (R Z1632 u28 28) u64 64),(R Z2885 u64 64),Z720⟩,⟨(R u50 (R u26 Z901 26) 50),(R u101 Z1936 101),Z3412,(R u50 (R u26 Z901 26) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z988 u81 81),Z2011,Z3521⟩,⟨(R Z348 u69 69),Z1216,(R u106 Z2368 106),Z3787⟩,⟨Z554,Z1553,(R (R Z2644 u113 113) u123 123),Z554⟩,⟨Z780,Z1782,(R u57 Z3118 57),Z780⟩⟩,⟨⟨(R u65 Z125 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2053,Z3608⟩,⟨Z429,(R u57 Z1248 57),Z2400,Z3861⟩,⟨(R Z613 u108 108),Z1573,(R u62 Z2768 62),(R Z613 u108 108)⟩,⟨Z796,(R u100 Z1857 100),(R (R Z3260 u123 123) u125 125),Z796⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1108 85),Z2185,Z3645⟩,⟨(R u106 Z498 106),(R (R Z1390 u89 89) u123 123),Z2427,Z3886⟩,⟨Z657,Z1597,Z2837,Z657⟩,⟨Z818,(R u37 Z1906 37),Z3327,Z818⟩⟩,⟨⟨(R Z270 u5 5),Z1182,Z2299,Z3739⟩,⟨Z528,(R u85 Z1487 85),(R Z2484 u108 108),(R (R Z4130 u60 60) u124 124)⟩,⟨Z736,Z1643,Z2907,Z736⟩,⟨Z936,Z1957,Z3439,Z936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
