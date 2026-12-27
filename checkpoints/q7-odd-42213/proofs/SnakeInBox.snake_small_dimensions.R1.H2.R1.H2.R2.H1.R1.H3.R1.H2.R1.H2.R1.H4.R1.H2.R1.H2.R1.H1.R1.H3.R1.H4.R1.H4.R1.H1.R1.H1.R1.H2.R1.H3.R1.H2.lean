import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 53330676293649) (lf 15435915366) (lf 53330676293649) (lf 53330676293649)) (lf 105015911309471) (lf 7315693605)) (node (node (lf 11342651529) (lf 126453501706256) (lf 11342651529) (lf 11342651529)) (lf 96768365985928) (lf 1712325) (lf 141303419363565)) (node (node (lf 117110136348821) (lf 12214255651) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 6107603027) (lf 17114783975)) (node (node (lf 837756402579759250) (lf 15772074038) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107355) (lf 105181121517887267174711324) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 11806208974138999439392) (lf 925799)) (node (node (lf 113809185431687) (lf 123155503644696) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 7315529805) (lf 958515)) (node (node (lf 47832446984199) (lf 15436374118) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025198314593337364) (lf 9003002017000365523092) (lf 17114816699)) (node (node (lf 121508719730843) (lf 14227767363) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311901) (lf 139103053652125) (lf 3178773))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 99517413531813) (lf 1597507) (lf 68727060930637)) (node (node (lf 82814444134824463330082835) (lf 13087506460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040468655) (lf 5436465167) (lf 2023603)) (node (node (lf 7895918115861830975622) (lf 117659019165736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104730989123407855654) (lf 15101255833) (lf 2089087)) (node (node (lf 88521357582479) (lf 16913031292) (lf 88521357582479) (lf 88521357582479)) (lf 139101174472861) (lf 69825364418591) (lf 3195179))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059360903) (lf 954875284410613892) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 10603749406) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 62128917192721) (lf 7852564565)) (node (node (lf 88520954912905) (lf 12080414772) (lf 88520954912905) (lf 88520954912905)) (lf 35737953558553) (lf 9224371956933029675162) (lf 141304359002353)) (node (node (lf 53328528793629) (lf 131955757547606) (lf 53328528793629) (lf 53328528793629)) (lf 69823216705591) (lf 1585320401457348688) (lf 3227961)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 139653412798566) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 6912794663)) (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (lf 1417379) (lf 647235) (lf 132507191877809)) (node (node (lf 17044108140563) (lf 1597475) (lf 17044108140563) (lf 17044108140563)) (lf 3691421747) (lf 14430150867) (lf 16577781943)) (node (node (lf 981886983952621714) (lf 12885450816) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 139103053766869) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (lf 8265006124671490523280) (lf 106115691323553) (lf 925737)) (node (node (lf 113811198828687) (lf 15771828248) (lf 113811198828687) (lf 113811198828687)) (lf 15906218149) (lf 15906513101) (lf 1007699)) (node (node (lf 118207768879251) (lf 16107044899) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995749) (lf 12618104422856248672278) (lf 14020088513050675216444)) (node (node (lf 8117414157133615939732) (lf 15033172035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95507501207548606221221916) (lf 9298167940976408625308) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (lf 774711505958748292) (lf 811075) (lf 139104396091597)) (node (node (lf 10403111059) (lf 10469802012) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 14966989007) (lf 1859795)) (node (node (lf 1253401) (lf 11275165736) (lf 1253401) (lf 1253401)) (lf 93696104730988573316399126) (lf 1745049) (lf 14093884496544902398014)) (node (node (lf 122608365592731) (lf 123159530176596) (lf 122608365592731) (lf 122608365592731)) (lf 139100905906333) (lf 123710025162911) (lf 3326251))) (node (node (node (lf 92919001325703) (lf 86871082516496) (lf 92919001325703) (lf 92919001325703)) (lf 8486285992611741450374) (lf 14430101703) (lf 132507191861423)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 123709085573265) (lf 16443416757)) (node (node (lf 720660063086346376) (lf 131953475846196) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953542169) (lf 53332555816989) (lf 141304358904001)) (node (node (lf 35736342749201) (lf 126458870415456) (lf 35736342749201) (lf 35736342749201)) (lf 69823216607263) (lf 1585320401457250336) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 17046683755) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751483038) (lf 1108016365720846502)) (node (node (lf 95118293049477) (lf 92369177608216) (lf 95118293049477) (lf 95118293049477)) (lf 1925295) (lf 1794253) (lf 1153054011731837104)) (node (node (lf 30238650343447) (lf 14228414548) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 14430134419) (lf 8523849851)) (node (node (lf 51131384569883) (lf 123158187999296) (lf 51131384569883) (lf 51131384569883)) (lf 33539064504349) (lf 139103322218709) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (lf 417827) (lf 141300197728433) (lf 876643)) (node (node (lf 6493974569610265067656) (lf 86871887822876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488437388) (lf 15906611405) (lf 2023669)) (node (node (lf 118207768879239) (lf 17046683683) (lf 118207768879239) (lf 118207768879239)) (lf 1098981675319574692) (lf 14967038151) (lf 141304224653501)) (node (node (lf 1302559) (lf 15435874371) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 53332690034719) (lf 3326235))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 56628540153895) (lf 1859779) (lf 1080994218401956012)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 13893165199) (lf 2007157)) (node (node (lf 10330428900450345598996) (lf 139649252048936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855784546461073558) (lf 6376087635) (lf 141304358756543)) (node (node (lf 8191075032088930599054) (lf 131955623329876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356244511) (lf 140202699612375) (lf 3506485))) (node (node (node (lf 92918464454789) (lf 100065222246416) (lf 92918464454789) (lf 92918464454789)) (lf 2751782921) (lf 15503777927) (lf 9372026984762365821102)) (node (node (lf 117110136283283) (lf 15771877406) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 132506252353741) (lf 974935)) (node (node (lf 87421711769747) (lf 12214362166) (lf 87421711769747) (lf 87421711769747)) (lf 4362543145) (lf 68725987057749) (lf 141304224555201)) (node (node (lf 35736342732825) (lf 138553498501216) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 15101321377) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 139654889193596) (lf 106113677893777) (lf 106113677893777)) (lf 35738356260897) (lf 9076870067985174806694)) (node (node (lf 43432789811215) (lf 10201096216) (lf 43432789811215) (lf 43432789811215)) (lf 4094009381) (lf 1794243) (lf 1153054011597390000)) (node (node (lf 47830836371475) (lf 15033720928) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 12544308434414017740820) (lf 17114833147)) (node (node (lf 85837127663781805736230924) (lf 15772155968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 139103322218653) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (lf 1466531) (lf 1153027620231151776) (lf 1925347)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 1695823) (lf 2007219)) (node (node (lf 118209782145171) (lf 105564391079976) (lf 118209782145171) (lf 118209782145171)) (lf 1098981675319459988) (lf 15101255893) (lf 9445872513900345000124)) (node (node (lf 86441664369572064459407374) (lf 1925315) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115557138589) (lf 69825498701903) (lf 3211559))) (node (node (node (lf 22541666164743) (lf 3359103) (lf 22541666164743) (lf 22541666164743)) (lf 127005338443943) (lf 11953940561512599404548) (lf 69826572574799)) (node (node (lf 46731190542357) (lf 92369580261406) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 62128917192783) (lf 958517)) (node (node (lf 10268893333) (lf 13087703092) (lf 10268893333) (lf 10268893333)) (lf 1107989974220062870) (lf 14967070931) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 14362116182) (lf 1318945) (lf 1318945)) (lf 69823350956087) (lf 140202699579551) (lf 3424567))) (node (node (node (lf 11342520453) (lf 116557896908816) (lf 11342520453) (lf 11342520453)) (lf 96768366002340) (lf 1630405) (lf 62129856946257)) (node (node (lf 99516071190661) (lf 11274616867) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 15101206673) (lf 8523800631)) (node (node (lf 120409073885339) (lf 123157516910646) (lf 120409073885339) (lf 120409073885339)) (lf 4228358203) (lf 68725987057693) (lf 1157564758318907584)) (node (node (lf 53330676293661) (lf 1925220) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117047) (lf 9445746397716005126304) (lf 3293509))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 15772467302) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866551) (lf 6778560549)) (node (node (lf 15944059559941) (lf 131951059927056) (lf 15944059559941) (lf 15944059559941)) (lf 876591) (lf 1613961) (lf 132507192107217)) (node (node (lf 117110136283269) (lf 12215148598) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827497320616) (lf 5704933395) (lf 17114783959)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845873339) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 106115691421873) (lf 843817)) (node (node (lf 96217938927759) (lf 10201366552) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 6241755205) (lf 1007735)) (node (node (lf 84022336846697872777953286) (lf 1925155) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93091568007182266614972436) (lf 1761367) (lf 2072701)) (node (node (lf 121506840682645) (lf 14228676692) (lf 121506840682645) (lf 121506840682645)) (lf 33538661785629) (lf 9298167940976811344076) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3506547) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 565315) (lf 68727060930605)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 6375989319) (lf 2056419)) (node (node (lf 7896026205551489900690) (lf 123156577386536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 93696104730989123407855638) (lf 1761433) (lf 69827243532351)) (node (node (lf 122606352326807) (lf 17046683715) (lf 122606352326807) (lf 122606352326807)) (lf 103915996946589) (lf 140202833862875) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (lf 127005875364007) (lf 1630279) (lf 132507192058031)) (node (node (lf 46732801122309) (lf 13087522846) (lf 46732801122309) (lf 46732801122309)) (lf 97318524493969) (lf 12396716465226540220432) (lf 7852433461)) (node (node (lf 10805780629) (lf 126455917625396) (lf 10805780629) (lf 10805780629)) (lf 4362543159) (lf 1810525) (lf 141304359002337)) (node (node (lf 18144022437905) (lf 138552827412566) (lf 18144022437905) (lf 18144022437905)) (lf 34638307647519) (lf 12986944728738600452128) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 16107044971) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 86871619387416) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 12175328519692063703106) (lf 141303419347121)) (node (node (lf 30238247673875) (lf 1335363) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 14698586323) (lf 16577650871)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 121510733455517) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 1335331) (lf 141300197744817) (lf 1925227)) (node (node (lf 927828394321764486) (lf 131951596797976) (lf 927828394321764486) (lf 927828394321764486)) (lf 12684992653) (lf 14832738501) (lf 1007667)) (node (node (lf 87421443301511) (lf 16107462768) (lf 87421443301511) (lf 87421443301511)) (lf 103915996881045) (lf 12618104419007622332438) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939724) (lf 15033983072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 1826911) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (lf 810740302977712260) (lf 1614019) (lf 139104396091565)) (node (node (lf 12013723795) (lf 126454307012636) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 16040730831) (lf 1859763)) (node (node (lf 31337759301653) (lf 15771959336) (lf 31337759301653) (lf 31337759301653)) (lf 105015642841239) (lf 1843353) (lf 14093884496544365527102)) (node (node (lf 105014031999119) (lf 14227898452) (lf 105014031999119) (lf 105014031999119)) (lf 9298023808194401632412) (lf 140202833862863) (lf 3375413))) (node (node (node (lf 10268778631) (lf 10939924496) (lf 10268778631) (lf 10268778631)) (lf 8486322024707295297670) (lf 15503843527) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 10604019742) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849681) (lf 132505178595473) (lf 2023543)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 4362543157) (lf 68725718605909) (lf 141304358772929)) (node (node (lf 53328528793617) (lf 15033262176) (lf 53328528793617) (lf 53328528793617)) (lf 96111964126363120197550110) (lf 1585320401323032608) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 17047576702) (lf 88521223381137) (lf 88521223381137)) (lf 9371806279240076607646) (lf 1071983720075411622)) (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (lf 1532067) (lf 1925325) (lf 1085498367919390896)) (node (node (lf 47830836387863) (lf 14362001443) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 1744981) (lf 8389615707)) (node (node (lf 33537319477269) (lf 12885721152) (lf 33537319477269) (lf 33537319477269)) (lf 68723570860085) (lf 123709890928797) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 811043) (lf 141300197728417) (lf 1007723)) (node (node (lf 7674566190327676371080) (lf 10469269532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433647) (lf 14832738445) (lf 2056437)) (node (node (lf 118209782161559) (lf 17046986878) (lf 118209782161559) (lf 118209782161559)) (lf 1098981675319574676) (lf 14967038103) (lf 139104127525053)) (node (node (lf 52231030448159) (lf 15436636262) (lf 52231030448159) (lf 52231030448159)) (lf 139100906021045) (lf 53332690001999) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811084653856798556166) (lf 1613893) (lf 1135037413930401964)) (node (node (lf 46730922074131) (lf 139648446742556) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 16040845519) (lf 1024117)) (node (node (lf 10330428896601853558792) (lf 100067638165556) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1107989974220161190) (lf 104576584825608357357961242) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956091) (lf 122610245099679) (lf 3522869))) (node (node (node (lf 9731907717) (lf 105562780467216) (lf 9731907717) (lf 9731907717)) (lf 97318121824421) (lf 127008023109831) (lf 9372022478413690945710)) (node (node (lf 86321931657349) (lf 131951999451166) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766673) (lf 123709085556881) (lf 974903)) (node (node (lf 102815008792731) (lf 13087719478) (lf 102815008792731) (lf 102815008792731)) (lf 4362543129) (lf 53332555767837) (lf 141303419248833)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 17248821469) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 35738222010401) (lf 7584145509)) (node (node (lf 9961593105863934074886) (lf 13087473688) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315365933) (lf 1053962173398220994) (lf 974965)) (node (node (lf 47832446984211) (lf 819235) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 12544308438262509764628) (lf 16980599003)) (node (node (lf 88521223397525) (lf 131954281152576) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311925) (lf 139103053717709) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 1859747) (lf 9445602264933595480224) (lf 2056427)) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 5436465223) (lf 2056439)) (node (node (lf 100615985488007) (lf 11274838056) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 1761493) (lf 9445872513899808129212)) (node (node (lf 88521357615255) (lf 16107044931) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472885) (lf 69825498701855) (lf 3227943))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707719) (lf 13758931077) (lf 69826572574767)) (node (node (lf 46730922074117) (lf 98966650126366) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605713) (lf 53331750412305) (lf 8389566565)) (node (node (lf 88520954929289) (lf 116560312827956) (lf 88520954929289) (lf 88520954929289)) (lf 9076653868811560468630) (lf 14967070875) (lf 9445881521099197104318)) (node (node (lf 18144022470681) (lf 126458199326806) (lf 18144022470681) (lf 18144022470681)) (lf 35738356146207) (lf 140202699514015) (lf 3506487))) (node (node (node (lf 92919001391241) (lf 117657408552976) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 1712327) (lf 7584211025)) (node (node (lf 117110136316053) (lf 11275624488) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 16174948497) (lf 7986798679)) (node (node (lf 102815008776339) (lf 12214632502) (lf 102815008776339) (lf 102815008776339)) (lf 4228341787) (lf 68725718556749) (lf 1157563658807279808)) (node (node (lf 35736342700049) (lf 16107044964) (lf 35736342700049) (lf 35736342700049)) (lf 106115691307167) (lf 1053968771877191842) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 88521357631633) (lf 131956831289446) (lf 88521357631633) (lf 88521357631633)) (lf 140200551866527) (lf 1892455)) (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 114362498449544) (lf 132507192107185)) (node (node (lf 7822122132367603810436) (lf 12885426211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855234388183685070992) (lf 6107619411) (lf 17114783927)) (node (node (lf 981886983952629915) (lf 138550679928886) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325083) (lf 139103322218715) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 106115691421857) (lf 925797)) (node (node (lf 113810124972175) (lf 126454038577176) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 7315497029) (lf 974931)) (node (node (lf 87421443301523) (lf 1335403) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025196665124454420) (lf 12618104422856248672326) (lf 14020088513050675347548)) (node (node (lf 121506840682637) (lf 14362001475) (lf 121506840682637) (lf 121506840682637)) (lf 68723570810909) (lf 8265136760400524181660) (lf 3211543))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 99517145063557) (lf 581699) (lf 68726792429645)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (lf 11745419407) (lf 7449731143) (lf 2056403)) (node (node (lf 7896026205551489900678) (lf 11275108392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 93696104703966975552176150) (lf 1843413) (lf 14093884496544902529118)) (node (node (lf 87421577519247) (lf 17047249022) (lf 87421577519247) (lf 87421577519247)) (lf 139100905971885) (lf 123710025195679) (lf 3260715))) (node (node (node (lf 92918464454791) (lf 83572547584016) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 56630687883271) (lf 140203907735759)) (node (node (lf 83417800140907063963435012) (lf 116558836432926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849705) (lf 16174948559) (lf 16980549845)) (node (node (lf 10268876937) (lf 12080472116) (lf 10268876937) (lf 10268876937)) (lf 3825655849) (lf 53332555817045) (lf 141304359002305)) (node (node (lf 35736342749209) (lf 139652339056726) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672815) (lf 1585320401457348640) (lf 3211583)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 106113677910161) (lf 16108052592) (lf 106113677910161) (lf 106113677910161)) (lf 140200551768223) (lf 131407143297191)) (node (node (lf 112710479126669) (lf 10200834072) (lf 112710479126669) (lf 112710479126669)) (lf 1925293) (lf 1695949) (lf 141303419117745)) (node (node (lf 47830433718291) (lf 1597603) (lf 47830433718291) (lf 47830433718291)) (lf 12282405043) (lf 14295916691) (lf 7919796280)) (node (node (lf 33537051025429) (lf 116561118134336) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026781) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 303139) (lf 141300197744801) (lf 893035)) (node (node (lf 927837191354310790) (lf 138548666662936) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 15906480325) (lf 679987)) (node (node (lf 100615985504407) (lf 16912449571) (lf 100615985504407) (lf 100615985504407)) (lf 134702322458773) (lf 12618104422856248573974) (lf 114852565098911132447113276)) (node (node (lf 8117414155484147122316) (lf 819267) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 810742502000967812) (lf 1630403) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 15771861020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452239) (lf 14966972615) (lf 1728691)) (node (node (lf 31338296188949) (lf 131952670539816) (lf 31338296188949) (lf 31338296188949)) (lf 105015642742935) (lf 123159665344664) (lf 14093884494345342271550)) (node (node (lf 122608365592727) (lf 126458065109076) (lf 122608365592727) (lf 122608365592727)) (lf 1564735) (lf 123710025097375) (lf 3391797))) (node (node (node (lf 11342520455) (lf 92368640737296) (lf 11342520455) (lf 11342520455)) (lf 1384489) (lf 15503909063) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 126454441230366) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 16174948557) (lf 1040503)) (node (node (lf 17044376608787) (lf 139650057355316) (lf 17044376608787) (lf 17044376608787)) (lf 3825639465) (lf 51133398294557) (lf 141304224686305)) (node (node (lf 53330676293663) (lf 15772418144) (lf 53330676293663) (lf 53330676293663)) (lf 96114251527134608856825886) (lf 15101321437) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 138554572243056) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 1108012517094375590)) (node (node (lf 918828891648401540) (lf 100065759117336) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064430754) (lf 1695939) (lf 9445818464107209818288)) (node (node (lf 47830433718279) (lf 14362632278) (lf 47830433718279) (lf 47830433718279)) (lf 12282388627) (lf 12544308438262509879364) (lf 8389615675)) (node (node (lf 51131384602653) (lf 126456722931776) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860061) (lf 139103322218701) (lf 3547567))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (lf 1351843) (lf 869299194305052832) (lf 1941739)) (node (node (lf 7674638247921714299016) (lf 10940022812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 15906480269) (lf 2007267)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (lf 1098977826827436180) (lf 16577650887) (lf 9445872513900345131228)) (node (node (lf 86441664369572614550798358) (lf 1925187) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 69825498701911) (lf 3522847))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 55531042086981) (lf 1957999)) (node (node (lf 15944596496389) (lf 10603487262) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622097) (lf 16040714383) (lf 958565)) (node (node (lf 10330428900450345598984) (lf 105565196386356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1107989974220161174) (lf 14967087323) (lf 9445881521099734106334)) (node (node (lf 8191210140627843104910) (lf 139652204838996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356211759) (lf 140202699612319) (lf 3359031))) (node (node (node (lf 92919001325701) (lf 9664225296) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 127008023044231) (lf 1974385)) (node (node (lf 99516339658901) (lf 138549069316126) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 132505178579089) (lf 8523800679)) (node (node (lf 120407194837147) (lf 116560447045686) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 68725987057741) (lf 1157564759124345056)) (node (node (lf 35736342732817) (lf 15435874404) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372719) (lf 141302345474257) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 11806208975238779568160) (lf 843877)) (node (node (lf 87420906365063) (lf 116558433779736) (lf 87420906365063) (lf 87420906365063)) (lf 11879686309) (lf 5436448837) (lf 1007733)) (node (node (lf 47830836371463) (lf 1335396) (lf 47830836371463) (lf 47830836371463)) (lf 33538930286613) (lf 121510330785941) (lf 16980598971)) (node (node (lf 121506840682651) (lf 138551351017536) (lf 121506840682651) (lf 121506840682651)) (lf 35738221912093) (lf 121510330736797) (lf 3244303))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (lf 1351717) (lf 1153027620231053472) (lf 1941613)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 6376005711) (lf 2023651)) (node (node (lf 118209782210711) (lf 13087604776) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930775) (lf 14430150809) (lf 9335178535360133824700)) (node (node (lf 105014166282395) (lf 16107724912) (lf 105014166282395) (lf 105014166282395)) (lf 106115557073053) (lf 69825364451415) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 14295801989) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 100066161770526) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446957) (lf 62128917192781) (lf 8389566549)) (node (node (lf 10805780631) (lf 117659824472116) (lf 10805780631) (lf 10805780631)) (lf 31339772813337) (lf 14698569883) (lf 9445881518900173848766)) (node (node (lf 18144022470673) (lf 14362173526) (lf 18144022470673) (lf 18144022470673)) (lf 69823350956079) (lf 8265145767599913156766) (lf 3522871))) (node (node (node (lf 10268844169) (lf 123154966773776) (lf 10268844169) (lf 10268844169)) (lf 92919873962120) (lf 14027382921) (lf 7584194641)) (node (node (lf 99516339626117) (lf 12080021539) (lf 99516339626117) (lf 99516339626117)) (lf 132503030800529) (lf 132506252353681) (lf 7986798647)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 12819341499) (lf 51132995575837) (lf 3162371)) (node (node (lf 53328528744465) (lf 16912449636) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117039) (lf 6778806341) (lf 3227975))))) (node (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 138553901154406) (lf 106113677910173) (lf 106113677910173)) (lf 105015642808479) (lf 7449927751)) (node (node (lf 86321394720901) (lf 139647641436176) (lf 86321394720901) (lf 86321394720901)) (lf 1433773) (lf 647245) (lf 141303419363505)) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 5839151123) (lf 16577781975)) (node (node (lf 981886983818403986) (lf 139650191573046) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773776) (lf 141300197744829) (lf 827433)) (node (node (lf 96217938911367) (lf 10201423896) (lf 96217938911367) (lf 96217938911367)) (lf 11611185293) (lf 14832771277) (lf 974899)) (node (node (lf 100615582834835) (lf 1925283) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593222676) (lf 12617996332616565440534) (lf 14020088513050675347516)) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 9298167940976811344028) (lf 3375385))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (lf 99517413499013) (lf 680003) (lf 110016382146554406048989228)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 14027448519) (lf 2056371)) (node (node (lf 7896026205551422750854) (lf 126455112319016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730989123407757334) (lf 15101239449) (lf 14093884496544902529086)) (node (node (lf 105014032031895) (lf 117661971955796) (lf 105014032031895) (lf 105014032031895)) (lf 139100905971869) (lf 140202833862871) (lf 3309867))) (node (node (node (lf 9731907719) (lf 85771570872336) (lf 9731907719) (lf 9731907719)) (lf 6715398561535624495238) (lf 12027736546106338197510) (lf 140203907735727)) (node (node (lf 83418980840616371454885892) (lf 117658348077086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751783057) (lf 132506252353743) (lf 16980549813)) (node (node (lf 10805780617) (lf 15772057652) (lf 10805780617) (lf 10805780617)) (lf 3825655833) (lf 68725987057755) (lf 141304358904033)) (node (node (lf 53328528793625) (lf 15033204832) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 16913358972) (lf 123705863954577) (lf 123705863954577)) (lf 7084410014100092207262) (lf 1108016365720846534)) (node (node (lf 112711552868493) (lf 10939990040) (lf 112711552868493) (lf 112711552868493)) (lf 1532079) (lf 1679555) (lf 1153054011731837136)) (node (node (lf 17044108140551) (lf 14227767331) (lf 17044108140551) (lf 17044108140551)) (lf 12550840499) (lf 14698602707) (lf 2056315)) (node (node (lf 51129237069845) (lf 117660629778496) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311931) (lf 123709890928845) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (lf 319523) (lf 106115557105825) (lf 909419)) (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 13758931085) (lf 111830139851395718072385586)) (node (node (lf 100615582834823) (lf 16912769148) (lf 100615582834823) (lf 100615582834823)) (lf 846776247694688404) (lf 103367511432038389123694614) (lf 14020088509751603462204)) (node (node (lf 8117414157133615890572) (lf 1597540) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 69825498701915) (lf 3522841))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1728707) (lf 139104127393965)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 8781505959783715618958) (lf 16040714439) (lf 9224480056518695862450)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 135802505322663) (lf 6376104027) (lf 115457101795695841518534718)) (node (node (lf 7010483411371519295630) (lf 15772319828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356244535) (lf 140202833862815) (lf 3424565))) (node (node (node (lf 84122371432581) (lf 98965710602256) (lf 84122371432581) (lf 84122371432581)) (lf 3288670247) (lf 14430036103) (lf 8855513644349823500462)) (node (node (lf 117108525670547) (lf 10604077086) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 14027432081) (lf 974951)) (node (node (lf 10404369013426501156891) (lf 105565330604086) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825639449) (lf 53332555767885) (lf 141304224686273)) (node (node (lf 18143888220177) (lf 131956428636256) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405495) (lf 15101321425) (lf 3440961)))) (node (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938201) (lf 139654083887216) (lf 123705863938201) (lf 123705863938201)) (lf 35738356260921) (lf 1108016365720617126)) (node (node (lf 918828892453707908) (lf 105563317338136) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 1794255) (lf 1153054011731607728)) (node (node (lf 47832447000599) (lf 15033172003) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 12544308438262509879316) (lf 8523833435)) (node (node (lf 85837127537679366701088780) (lf 12885778496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221977645) (lf 123709890863261) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (lf 1368227) (lf 1153027620231151792) (lf 1958123)) (node (node (lf 7674638256168252850316) (lf 92369446043676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 8707854109071898083468) (lf 2007251)) (node (node (lf 118208171532435) (lf 100066832859176) (lf 118208171532435) (lf 118208171532435)) (lf 9002857884217955877012) (lf 9076798001593970114710) (lf 9445872513900345131196)) (node (node (lf 86441664369572614550765582) (lf 1597547) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557138605) (lf 53332690001951) (lf 3309861))) (node (node (node (lf 13745036271623) (lf 3539325) (lf 13745036271623) (lf 13745036271623)) (lf 96218610196615) (lf 55531042021381) (lf 69826572574823)) (node (node (lf 29139004497941) (lf 10940039198) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 1712209) (lf 958549)) (node (node (lf 10330428900450345582600) (lf 12080144436) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1107986125593821334) (lf 14832853147) (lf 9445881521099734106302)) (node (node (lf 8191210140627843072142) (lf 123159664394326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356211743) (lf 140202699579599) (lf 3408183))) (node (node (node (lf 10268778629) (lf 13087408144) (lf 10268778629) (lf 10268778629)) (lf 792726454291169416) (lf 8486466157489704943750) (lf 7584211053)) (node (node (lf 117108525703317) (lf 139648580960286) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 16175079633) (lf 8523800663)) (node (node (lf 102814874558611) (lf 117659958689846) (lf 102814874558611) (lf 102814874558611)) (lf 94298575369917379513745432) (lf 53332555702301) (lf 1157564759124213952)) (node (node (lf 53328528777233) (lf 876644) (lf 53328528777233) (lf 53328528777233)) (lf 106115691372703) (lf 17248821457) (lf 3227973)))) (node (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 11806208975238511067168) (lf 6913040425)) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 6241787981) (lf 958547)) (node (node (lf 47832447049751) (lf 15435874339) (lf 47832447049751) (lf 47832447049751)) (lf 93089501971846011145191444) (lf 121510330671253) (lf 17114816731)) (node (node (lf 86322065875085) (lf 139650862661696) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311917) (lf 139103053717661) (lf 3490067))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (lf 88255274378863047984037892) (lf 1153027620096835744) (lf 68727060930661)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 7449747535) (lf 2023635)) (node (node (lf 118209782145159) (lf 116559507521576) (lf 118209782145159) (lf 118209782145159)) (lf 93694038668630720082395158) (lf 1843415) (lf 9445872510601273245884)) (node (node (lf 122606352326811) (lf 16912449603) (lf 122606352326811) (lf 122606352326811)) (lf 139101174472877) (lf 69825364418639) (lf 3162411))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774343) (lf 117111747289221) (lf 140203907735783)) (node (node (lf 46731190509573) (lf 105563719991326) (lf 46731190509573) (lf 46731190509573)) (lf 35737416572945) (lf 53331750395921) (lf 8389566517)) (node (node (lf 10268893321) (lf 123157382692916) (lf 10268893321) (lf 10268893321)) (lf 3825655861) (lf 16846119067) (lf 9408965512754617893054)) (node (node (lf 35736342749213) (lf 15772336214) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956063) (lf 1843297) (lf 3211577))) (node (node (node (lf 11342585993) (lf 9664495632) (lf 11342585993) (lf 11342585993)) (lf 96768366002312) (lf 1630345) (lf 7583965233)) (node (node (lf 117108525670533) (lf 12080930868) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 5839167571) (lf 7986667575)) (node (node (lf 120409073868947) (lf 12214689846) (lf 120409073868947) (lf 120409073868947)) (lf 12685107379) (lf 68725718556701) (lf 3187075)) (node (node (lf 53330676293657) (lf 17046683748) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117023) (lf 7315693637) (lf 3293511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x286e0ef83d70839 0x28761b88363126d 0x287e4be86211305 0xd62510c6d70e19) (w 0x20b21a8c3510d82 0xce21acc7ab108e 0xf0c197c32f0d72 0xd52416c0fd048e)) (q (w 0x9141974a23861a 0x1c443a44a2581fa 0x28a637c83e7144f 0x69a515c4ff0a51) (w 0x1452516c2a5054e 0xa52517c7250d52 0x1d22518c3f307fa 0x149a519c6a50d52))) (q (q (w 0x1182293c52d0d4a 0x1acc39d452d8dd2 0x16dc293473b8e7e 0x1b8c06e83208e7f) (w 0xee41994a358612 0x28e642d8818946f 0x1e9c51dc85b0fa9 0x28fe2dd8a28947b)) (q (w 0x20ac520c851109d 0x29162f287251487 0x1b04523c6cb0c21 0x292e08b81509493) (w 0x126c04b80a10169 0x66c06281808143 0x66e51c87a68303 0x29363a486ab0685)))) (q (q (q (w 0x1e443c9885f0fb6 0x14a2527c81d103e 0xd0a528c6a70d5a 0x295608f8a538612) (w 0x295e37287190e69 0x213452cc85b10b1 0x1704394874914b7 0x14aa52ec7110dee)) (q (w 0x44c39f4a5f823e 0xfc41fd82948e7f 0xfee369870c87e3 0x1ce2530c54912b5) (w 0x203a531c7190eca 0x23a2532c81910b6 0x1ce2533c2210416 0x1b9c5314a698e32))) (q (q (w 0x216c4144a6b8776 0x1462537c85914db 0x1b5c2928a7194ca 0x20fc3574a7389fe) (w 0x15244e4483f8f2e 0x1f3a53bc54b14eb 0x14ec44e4a79908e 0x152c2a189d694f7)) (q (w 0x29fe51d87ca94fb 0xd42540c6d90e19 0x102c1aa4a838816 0x21444084a858e0a) (w 0x2632544c82b150f 0x29b440c4a8b8a92 0x1f541af834094db 0x2a3e1af8322951b))))) (q (q (q (q (w 0x1f2a548ca6d0a49 0x20c44174a938f2e 0xc8c5498a8c905f 0x2a4e3858354951b) (w 0x204a54ac7110e89 0x1aa43a24a97908e 0x2a6e3c988609533 0x20443c7882b0bd5)) (q (w 0x2a7e2a588e8953b 0x1cda550c7110e8d 0x15244ba4aa38e32 0x2a9e1ec8748954b) (w 0x1c32539c6f114e5 0x216c3f54aa98d42 0x2ab63b18a689557 0x22c2557c61d13cd))) (q (q (w 0x80c0e74ab1842a 0x22e407d88c29567 0x2ade3608332956b 0x1c3255cc2ed0529) (w 0xbec21f4abb86be 0x2a3e1848a8e957b 0xc7a55fc3cd083d 0x1cda18fc3270d42)) (q (w 0x272a193c6b90d8e 0x256a560c7390dca 0x2742561c6e70dca 0x2022562c96901f6) (w 0xa1424587c7104e 0x18dc3338294958f 0xd5a564c3af077e 0xc441994acb84b6)))) (q (q (q (w 0x10da567c0f1159b 0x11bc00b4ad185f6 0x2b56120832e95a7 0x1c3256bc6e50e71) (w 0xeec39c4ad98daa 0x146a56ec6e715b7 0xffc21e4adf8dae 0x1e343e44ae18416)) (q (w 0xd7c54647c9850a 0xd52546c3090de6 0x96c1a84ae38e0a 0x2aea573c3f715cb) (w 0x28c421b4ae98de6 0x1ce2575c3bb0482 0xa52576c3c70dce 0x1b645744aef8e3a))) (q (q (w 0x3d407b895a95d3 0xa7414a40f7956a 0x2bc642887cc956b 0x2bce2d086490e75) (w 0x22ac57ac6251145 0x2be618a801695ef 0x1b6457dc36b0e19 0x2bfe1e3833295fb)) (q (w 0xa52580c25506a1 0x2aac42c4b038806 0x146a582c41f1557 0x20c440a451b953a) (w 0x2c1e2b888ac953b 0x2c264af822112a9 0x263a569c44d15a5 0xa02585c9d70442)))))) (q (q (q (q (q (w 0x8dc13e4b0d85f6 0xa8c14a4b0f846a 0x1afc36683569623 0x2c563788a209627) (w 0xd5a58bc6cd0661 0x1f1c1424b198e0a 0x2c6e12f827e8f8f 0x1c242388af906ad)) (q (w 0xbc41404af984ba 0xbb41208280963b 0x2c8617d843c963f 0x2c8e32582f10d31) (w 0x2164592ca330a51 0x17a441487971032 0x134170827e90b3 0x32c1878147052a))) (q (q (w 0x5a0a3cb1f161e 0xd5a471c8d711c6 0x8e44818b278e16 0xaa43484b29846e) (w 0x1b9c57f4b2b8502 0x49c00b4aff861a 0x16d442c4b2d825e 0x2cbe17d827e90b3)) (q (w 0x2cb64e28b2d130d 0x2cc610a83c1087d 0x1ca41908a7910a5 0x1b7c06b8579074a) (w 0x179e0fb85e694f3 0x2cce16182bb0869 0x222a59ac6ad0641 0x211c40e4b3783da)))) (q (q (q (w 0x1d5259dc85f1673 0x211c3ec4b3d8e32 0x1f663a4834110be 0x1f0c59fc8450f05) (w 0xf1414a4b418006 0x2d161998b438766 0x122c0018b3f1009 0x1e3c4278728967f)) (q (w 0x2d265218728968f 0x21144024b4b8bd6 0x2d3e2da8524969b 0x1c41404b518dee) (w 0x5d42c6856080e3 0xed41e4829496a7 0x2d565378748876b 0x3323c5c78d0f15))) (q (q (w 0xa9414a478d8622 0x288c19a83330802 0xc4c3674b57861a 0x218441785e096b3) (w 0x207a5adca3f0b76 0x2d7e3ed8b5d9062 0xa52566c0ed1599 0x3f457f4b618626)) (q (w 0x1ca420c8a2696c7 0x20a4426885f0bca 0x206440e87970f22 0x1c4427f86f70a4a) (w 0x1c9220cc5710dba 0x1c6c3674b658e22 0x15cc070851696cf 0x290c2f54b698dc6))))) (q (q (q (q (w 0x2dae1f784389487 0x1792548ca910bc9 0x1bfc2924b6d9512 0x193424d4b6f89fe) (w 0x113434b8691098e 0x2dc627f8516898f 0x1a3a5b9cb490bc9 0x17925bac6970546)) (q (w 0x1bfc52a4b7794da 0x1c8414a4a5586ba 0x2dee5af834496f3 0x1eba5bec0cf0359) (w 0xef41f847af8f2a 0x2dfe103843f087a 0x22e25c0c4e10bd1 0x2a5c4294b8381b2))) (q (q (w 0x1ca43548516970b 0x1e4c4298815170f 0x1e4e3e787d10f22 0x1e0e3c287830005) (w 0x145a3c2c6dd0f25 0x214c35687911026 0x1b743c287290642 0x145c5328b4e8f23)) (q (w 0x10da3c9c4ff0dee 0x194a3e7c2c30576 0x204e34886970952 0x55240ac17303a5) (w 0xe6c3c84b4f80be 0x2e2e3e4883c9713 0xd52252c4a50e49 0x2e3611b826316c2)))) (q (q (q (w 0x2e225c7c30d0661 0x1f725c4c0dd06d2 0x96414a47dd8f2a 0xd7418483229723) (w 0x1e543e94b9381ba 0x1f4e17c84348f2b 0xc825a0cb410509 0xe6c3558b958f0a)) (q (w 0x37436e8b8906d2 0x2e2636e8b9486d3 0x145a3e1c7c30509 0x2e663928b97970a) (w 0x2e6e36e86a30d4a 0xa52402c8050915 0xec414a4b9d8756 0x1aa439443b18786))) (q (q (w 0x1e3c408884f0a2a 0x2e7e0ba8560909f 0x1f363e688510f51 0xc8a5d0c2a50665) (w 0x2e0a5d1c6e301ba 0x204456f4b8381ba 0x1aac3a4478f8f1e 0x2e9654387a89023)) (q (w 0x1df63bf877d0005 0x14aa3bfc5730a2d 0x1bfc08b8a4b0336 0x2a6c3a24ba789fe) (w 0x15cc2f24a9b903e 0x2eae0f985e49753 0x10625d6cb7b0a55 0x41c29344198b6a))))))) (q (q (q (q (q (q (w 0x18ee31d8b78975f 0x2de628b8ba502a1 0x10d25d8cba50a2d 0x211c3d54bb3841a) (w 0x2ed618983888f57 0x2dde2da8b7716a1 0x2d425dbc7190ead 0x1a9c19f4bb989fe)) (q (w 0x15cc45d433f868e 0x2eee08988dc868f 0xae432e83d31715 0x2d125dec7450e92) (w 0x2d1611b8267061a 0x1e5e3cb87d50689 0x17a23eac08b016d 0x25425dfc52714da))) (q (q (w 0x1b3a5e0c9410b6a 0x3325e1c50d062a 0x2f1e0778bc582e2 0x24e25e4c4050ebd) (w 0x1e4a5e5c96f04ba 0x2f3607086e30ae6 0x2e25e7c1ed11b1 0x1bfc5d64bd180f6)) (q (w 0xe940708b94975b 0x7845b94b958dbe 0x2f5636f83a517a7 0x2e2a5ebc63f0e49) (w 0xae4357865d0466 0x19e41c9831b097e 0x1d14513862d0536 0x210c39287290bc2)))) (q (q (q (w 0x20c4426882910be 0x207440f885b108e 0x13fc5dc87931032 0x15c438886df0dee) (w 0xb14058431b8b6a 0x1e4e3908bc88727 0x1bfc1a48b5f0a55 0x20761db8b9c9033)) (q (w 0x2f4240fc2a50795 0x7dc5b9484385fa 0x216e2bf8b94908f 0x2d7e2e083df0e91) (w 0x20625c5cb850e51 0x1a4240cc3e7023e 0x2b25cac6970952 0x3c0a04b9d858a))) (q (q (w 0xb9c40e4bc98026 0x22ea5e8c43d0872 0x30c0824bd981b2 0x1b1c14e833097b7) (w 0x2e25eec2a30e6e 0x15fc28b4bdf8146 0xa1c145841097c3 0x2f96336829497c7)) (q (w 0x10e4160829f0609 0xa741974be7887a 0x41c0a74be9887e 0x28ac532851697d7) (w 0xeec507881c97db 0x2fc6067833297df 0xa525f9c11311c9 0x1d625fac3ad077a))))) (q (q (q (q (w 0x2ec40a74bf78b9e 0x2e5e5cb87289763 0x2fe636e87110afe 0x9241984bfb81b2) (w 0xd5a5fec28b061e 0x19c25ffc04f00a2 0x155c0c344cf899e 0x28a62e08a289803)) (q (w 0x2fd2601c2e90879 0x301621e843f07ea 0xba414a8bf516d5 0x1cb25b5cc0505ea) (w 0xbd41f8472d970a 0x9a2603c439087e 0xd5411b82bb025e 0x1aac3a74c0986a6))) (q (q (w 0x303631f87269817 0x303e32a84630c31 0xcd4199837d103d 0x304615d843c903f) (w 0x304e1db881d07e2 0x10e421f82f307e1 0xb9c05182ce982b 0xedc40e8c1307e2)) (q (w 0x1b1c1994c13982a 0x158c0678739182f 0xa5260cc5150a32 0x10fc1f783f505ea) (w 0x98c1a94c1b8872 0x307e31188a4983b 0xe22610c3ef0529 0x2cec5154c2382e6)))) (q (q (q (w 0x309e31388a2984b 0x30a638283f906a5 0x30ae0128027065d 0x274a616c375184d) (w 0x99a617c6d30dae 0x30c6161834d009a 0x30ce50a8621140d 0x30d64e684ff13b5)) (q (w 0x28a255ac2bd1569 0x1bfc08f85c1184a 0x309602386149453 0xccc19c830f1569) (w 0x10c45ef4339887e 0x14545c28724986f 0x186436187569873 0xb043ab4c3b8e02))) (q (q (w 0x30fe518843d187b 0x25a620c4f70d2d 0xf9c52e4c43896a 0x1e2e3c58002988b) (w 0x1852623c7010c21 0x189c4bd4c498e0e 0x3136174881c9897 0xd4a627c3651895)) (q (w 0x27ea608c3f51822 0x314e3148c518c4e 0x207262ac26506ad 0x315e21f843d07ea) (w 0x31664c1811f11e5 0x2d7a62dc09d0171 0xdf42084c5d8dee 0x2c0e2048b028823)))))) (q (q (q (q (q (w 0x1d5c62fc2c706a5 0x318638287190812 0xc3451182c306ad 0x1aec38e829518c7) (w 0x319e3848c1c98cb 0x288a634c6271325 0x318c2084c6b8e12 0x2e8419a44119446)) (q (w 0xdc41b2896e9743 0x1fc63f987f098db 0x101c1a882c503ad 0x31c65818a2298df) (w 0x2d7c639cb3b0a51 0x31d637b87110b82 0xccc6318b570821 0x1c146384411861a))) (q (q (w 0xfe43828a2296af 0x30b62a58c2c98e3 0x31861868c611685 0x2fea63bc63b0ead) (w 0x12c0584bfb89fe 0x340a14c79808a 0xfc421e4143828a 0x1408241458422)) (q (w 0x13fc5f04c7b801a 0x189c48e4c7d8da6 0x3206313896098ff 0x320e1df83af0529) (w 0x321637180e117c1 0x321e64182c1176d 0x2fb2644c6c70ead 0x1fcc3da4bed89fe)))) (q (q (q (w 0xdb41ba88928f6b 0x2d7e3888b5e9917 0x32364c283a11175 0x1d743ac86670c75) (w 0x122c5a687f6991f 0xf7c58247f788b2 0x4b45424b0596be 0x47c4c24b4d861a)) (q (w 0x313460d4c9191ea 0xbd421f4c4d98ae 0x10143ac4c57876e 0x1cda649c63b052a) (w 0xccc19c86c70c6a 0x1d7219cc3bb0872 0x25f23adc75b0d76 0x289a3aec8ed023e))) (q (q (w 0xa9c1244c958b82 0x12c5ce4c978056 0x30c611b8c30973b 0x19ca64bc235192d) (w 0x113423b46738c6e 0x19be31b866e88ef 0x11822fdc4510bf5 0x112c29644618896)) (q (w 0x99e11b82668a5b 0x9a2135c23704d5 0x18dc3384269846e 0x194631a86508ce3) (w 0x922329c6350ca5 0x8d41254249846a 0x93611a824c8497 0x133a55ac2351569))))) (q (q (q (q (w 0x3d451b44cf8c6e 0x191e3168646946f 0x1162117c22f04a5 0x111423342538886) (w 0x119e317865c88b3 0x28d2116c22d047d 0x1b64547423f86ba 0x28d609d8ae68cbb)) (q (w 0x2cb2547c06d1635 0x1b8c5c94ae79266 0x2cb637687489637 0x2a32553c6f9154d) (w 0x1b745f04a8d8db2 0x2d7e37b8b5e9727 0x32525eec3c517b9 0x1be45274be18dee))) (q (q (w 0x2cae1788b2a949f 0x131a5c6c7091719 0xa4c5fe44c7851a 0x2ff61068c148527) (w 0x216257cc44d15f1 0x1be43ec48598de2 0x2f562bc8bd48fb3 0x2d125ccc6dd1731)) (q (w 0xdc43864b458dce 0x321e2188c86982b 0x1c32582c6f71609 0x8346094c958dda) (w 0x2bae11a8aea9827 0x3062050c0110141 0x1e240014c198dce 0x1e063c080028f13)))) (q (q (q (w 0x302001c7870005 0x1efc14240c18f3e 0x1e7e3e082848f0f 0x122a142c7c50509) (w 0x201c24547bf9006 0x1f16404848a8f83 0x154a245c80b0915 0x210435745539046)) (q (w 0x154e42885528d5f 0x1eb2357c8510d5d 0x20c406047ad9062 0x1ece3f987b28183) (w 0x1efa3c3c8490f0d 0x212c3c047bf9092 0x1e7e425879e8f03 0x1f823ddc8450f75))) (q (q (w 0x21143fe47e1908a 0xe41d80028fe7 0x1f02142c83b0509 0x209c3fc47c19076) (w 0x1ff641387fe8ff3 0x1f123c4c8270f11 0x1fa43d847c5904e 0x1e6e3f4879a8f63)) (q (w 0x5a3f4c9b9002d 0x113c00b4495892a 0x112e2258016889f 0x5a3ffc909002d) (w 0x110400b4803936e 0x113622680168883 0x5a228c451002d 0x126400b448f891e)))))))) (q (q (q (q (q (q (q (w 0x201e49e80168933 0x5a404c9af002d 0x262c00b480b9346 0x209e4e080169047) (w 0x5a418c9c5002d 0x269c00b483b937a 0x21164b980169083 0x5a424c9b3002d)) (q (w 0x26ac00b484b9136 0x226e4ac801690a3 0x5a43bc877002d 0x5424d40179182) (w 0x2306486849a802b 0x126a005c00b0935 0x249c46040118022 0x1fa649387e88937))) (q (q (w 0x1ffa2fdc23b0bf5 0x249440147ff8456 0x110648584409007 0x201a228c23b08a1) (w 0x2474404480791f6 0x202e488880a9013 0x209a411c9071045 0x24cc4184827925e)) (q (w 0x20ee495883a9063 0x2112420c9151081 0x248442448459206 0x212e447884a9093) (w 0x226a428c91910a1 0x21ac43b489b91fe 0x5e45a801690d7 0xd4243bc6e717b9)))) (q (q (q (w 0x108c64348c1971a 0x28600280a08847 0x208a0a3c30d028d 0x922484c12f024e) (w 0xcd45d0890d804e 0xf5c08f8342924f 0x256636d8c0c927b 0x9744b9c7090c29)) (q (w 0x268e3ee83429317 0x172c00849a790c6 0xab439c49ab8b86 0x9324d9c651135f) (w 0x97c547827d053a 0x2e841e58332936f 0x2b8a4dcc6c70e42 0x1b544e549bd9606))) (q (q (w 0xdac4a949c18dae 0x197c34849c586c6 0x1d64165840e971b 0xcd2207c719167a) (w 0x30361868bdd848a 0x18944b04c878dce 0x189450b4c9992d2 0x18944c14c9b93fe)) (q (w 0x285264fc97b193b 0x28aa650c9fd0c4a 0x1acc4dc4ca38de2 0x272c31289d09373) (w 0x18743128a04994b 0x2c4c12d844e994f 0x26ce4d987349627 0x32a636986d513f9))))) (q (q (q (q (w 0x32ae36a86d912c1 0x9f41a984031569 0x1c1432f8a4904fe 0x49c4034cad84ba) (w 0x293c5154caf825e 0x4bc093889a9963 0x32d612e86109967 0xff421e4cb78cbe)) (q (w 0x108e64184231973 0x10e417382f31841 0xfd421e4cbb887e 0x108e2118438997b) (w 0x1c2c09f8c7906ad 0x32fe017833098f3 0xa54149c293061e 0x10fc21c8877057a))) (q (q (w 0x325c0d74cc18672 0x2cfa662c32f1987 0x146a281c5030a02 0x194259fc57301b2) (w 0x33262588cc78552 0x1b0439b87390662 0xa8c5774ccb8d76 0x2e22577c73b0e72)) (q (w 0x1d623c8c7910d56 0x1b9c6604b898e32 0xaa41244cc18776 0x1b1c1988333005e) (w 0xcca666c73b0e72 0xa52149c30f0526 0x202a667c2f305ce 0x3540ab4cd181da)))) (q (q (q (w 0x16c62d885e499a7 0x1c3266ac30f1845 0x143c5a94cd79382 0x3322e9c71b0ba6) (w 0xc445a9c511026e 0x179266cc0ed02e2 0xc2c1a14cdb94de 0xd52085c10b19bb)) (q (w 0x1c2c186813d07ee 0x33862d785e499bf 0x2372671c7031711 0x23da672c98707fe) (w 0x339667283f707f2 0x5422d8c5650b61 0x145a084c0d30212 0x20a45438a591466))) (q (q (w 0xd0a673c5e51056 0x1c7439c4ce98d5a 0x17641ff8ce299d7 0xc3d14ced8eca) (w 0x1e8e2b48ce08007 0x25a670c29d0491 0x25a179c4af05e6 0x16ec3a64cef895e)) (q (w 0x40c2204cf187ce 0x12c439c4cf381e2 0x4400a882299eb 0x444184cf78016) (w 0x2ea67cca130016 0x2e2267dc08700e6 0x19c62d4cfd8eca 0x27404580b098b7)))))) (q (q (q (q (q (w 0x34061fb843499ff 0x16602c810f02a9 0x20c2087c13d11bd 0x1ed40da4d03827e) (w 0x1f7452c8a4c9a0b 0x17aa526c8331052 0x1c444ac4d078ae2 0x34263f183a892b3)) (q (w 0xde41f682850fcd 0xfb61e6843a850b 0x14523f3c7150e51 0x2a8a685c4470886) (w 0x1efc4064d0d8eca 0xc3419944e389c6 0x20363b08b3c8f7f 0xfe421b83b7191d))) (q (q (w 0xe3c3f34d0f8ed2 0xe00180e68fcf 0x39e02e80db02ad 0x145c56f84550a05) (w 0xee446845039a16 0xeec3df4d118776 0x11b46244d138dce 0x197c34b4c499412)) (q (w 0x1b9c1dd8aa29a2b 0x1b9c1dd8b8e9a2f 0x346e1fc84369a33 0x26144b7876f1305) (w 0x34c06885809a3b 0x20143e08783104a 0x26ec3b7898881a7 0x192c1f84581937e)))) (q (q (q (w 0xcdc36387388f83 0x18cc3178744904b 0x1d843b2899a9a3f 0x267c3b78a169a43) (w 0x1da450c4d239a42 0x348e6918a15133a 0x274a412c6e71049 0x11b43074d258dd2)) (q (w 0x1212694c65f1a4f 0x12fc3a24d2b89f6 0x112a25fc5b90bd2 0xf4420e4d2d8066) (w 0x3c4404438f871e 0x34be325824887a3 0x2c00a80111011 0x1d7c32f877a9a63))) (q (q (w 0x1b9c692477b8eb2 0x34ce3858a229a4b 0x2fba69ac103104d 0x185a5f7c3bb125e) (w 0x34b269bc7030cbe 0x266467b4d2d846a 0x221c17f8a1699ef 0x34ee08883449a73)) (q (w 0x2a8a69ec6651679 0x34fe37383c50c96 0x29a26a0c3070665 0x1132534c6e70ec2) (w 0x12845174d43802a 0x20f4233449d893a 0x33ec62d88088943 0x4245a04a2f89f6))))) (q (q (q (q (w 0x1ebc1c780e700b2 0x351616c82d30fe2 0x1f9c24e84bd158d 0x215c2f585e50b62) (w 0xb4c6a288171066 0x14da24ec57105b2 0x17643f3c75f1862 0x1b244fe849d11d6)) (q (w 0x1a5c30787610d86 0x27dc1368d370cbe 0xb4438389ad1236 0x351664a89fe893b) (w 0xb7c43f84fb093a 0x14ec4e589c118a6 0x27d42368993093b 0x2d026a3c6270c46))) (q (q (w 0x16408483db073e 0x107c210838f01ce 0x179441987f10f5e 0xb0c5a140598ae2) (w 0x27f43b08a69176e 0x16ac2ec88eb00b2 0x183c36186c90fce 0x24741368d370cbe)) (q (w 0x26b448d89f713f2 0x272c6a38d450e0e 0x11b4629853b1382 0x189c4c9862313ea) (w 0x27d4236849c81cf 0x1d5a084c6270c46 0x27f420f8761079a 0x23ac41980590fe2)))) (q (q (q (w 0x1f9c2d585d90bca 0x197c30786c30d92 0x246c4fb826d1a6e 0x272c6a28707135a) (w 0x158c084853b1382 0x11b4629899301ce 0x166313862313ea 0x2e3c2e8801104cd)) (q (w 0xa1c1db82a90fce 0x1b0c35a86c909ca 0x183c34b8b951026 0x34dc32f8a6b0d22) (w 0x39e23687070ed2 0xbd43618a310ead 0x1da432f80e70c1e 0x27046a2846d0e0e))) (q (q (w 0x27e448e826d0a76 0x34fc5ca85a281cf 0x1d54518855505ea 0x197c30786c30eae) (w 0x1f0434c41098ed2 0x4246a2449d8876 0x164073853b1382 0x27e448e8c530bbe)) (q (w 0x188c4fa846d0e0e 0xbfc51740598c4e 0x264c475887f19b2 0x7fc0f381fd1192) (w 0x189c02c81d903e6 0x197c308405998a6 0x198c131861081cf 0x1f063b08d3e8213))))))) (q (q (q (q (q (q (w 0x1643f3c62713b1 0x343c17a8c8e80b3 0x28be3b4870507f2 0x5400580111081) (w 0xfd421b4b4193be 0x35161fb84369a1f 0x197c29b86c90c1d 0x1b0c3af4d4788da)) (q (w 0x34dc6a3860f1862 0x351e23687070cbe 0x1d626a4c4ab035d 0x1c643b08d3f1606) (w 0x1d34351874a9a97 0x323a3a6ca590e97 0x31da6a6c7691462 0x1da417a82e91462))) (q (q (w 0xee408087be98ef 0x29643a44d4f8dd2 0x13ec106849c9aa3 0x2e5224ec76f05fe) (w 0x1da432f8c770cbe 0x355634287369aa7 0x1d3a6abc3cd086d 0xa4a3a7c6ab0caa)) (q (w 0x17fc39243838706 0x2a1c52085151ab3 0x336e66d8a269ab7 0x324a6aec4bd0bc9) (w 0x34fc6718b3d0596 0x358633186169abf 0xa545a1864b0e6d 0x35963888b729ac7)))) (q (q (q (w 0x1b0c3084d678b76 0x35ae2068c8e9ad3 0x28f60aa8a3d067d 0x35b62b980d919cd) (w 0x33e2412c3c71049 0x20a267cca13002a 0x4f4542474d8e9a 0x2f44165881c9adf)) (q (w 0x2ff61068bfd1826 0x17aa609c5710bc9 0x35ce2b78d7189be 0xa526bac5790bc9) (w 0xcc26bbc2f505d2 0x28c26bcc239046a 0x68c0824d3f9a7e 0x35f66bb84369af7))) (q (q (w 0x18526bfc219087d 0x26126c0c5370d92 0x40c00b4d838ae2 0x2ff443c4d858202) (w 0x361e48889cf11ca 0x36265068bfd1105 0x11be234846f1a85 0x283400a80111075)) (q (w 0x362e078844c9a87 0x3612526c6f91499 0xb1c1334d8581e2 0x17ea6c6c6150c1e) (w 0x2a2428b45fb8c72 0xcca6c8c5e51b1f 0x20bc2f24cbf997e 0x15cc57688ba9b27))))) (q (q (q (q (w 0x29bc3a24d958ac6 0xc346b74d978bca 0x19242cd8a569adf 0xbac05180b69b33) (w 0x30762038c1c85d7 0x366e08083b10665 0x35f26cec11111cd 0x34bc1984d7d8526)) (q (w 0x1aec3608737197e 0x367e26586709a5f 0x26826d0c65f128d 0x1eec1174da39a16) (w 0x35766ae85ea8f77 0x8e05c8023016d 0xd4a6d2c2db0841 0x97469b4da784aa))) (q (q (w 0x197c3074d3788da 0x34a63818d289b53 0x1c3435186a51ab5 0x20aa6d6c7ed1b57) (w 0x1bbc3864dab9b56 0x115c06d8ade9b5f 0x36c636b8bec81b7 0x169a6d9c0c90311)) (q (w 0x25122d3c5a90922 0x36d64a385a98c3a 0x47c49b8db78e12 0x36ee0fc8ba89b73) (w 0x25326dec0f50665 0xedc5f44dbf8c4a 0xce25f4c76b1462 0x18944a243398dce)))) (q (q (q (w 0x2eda6e1c94d1b83 0x1c142114dc58e0a 0x35dc65e442387f2 0x371e60d83af1906) (w 0x10f262ac70918a9 0x197c63b86111862 0x30c647d894b0e02 0x31de380865f18ed)) (q (w 0x201a612c0451849 0x1aa42944dc98016 0x179453685289b97 0x10dc3428d0c9b9b) (w 0x373e5db86671906 0x2f562dd871117a9 0x21726e8c26106a1 0x289c3888b47968e))) (q (q (w 0x2dca6e9c579074a 0x32141d28dd58d52 0x17944158a870dc6 0x18341344dd78ae2) (w 0x2eda306c051058e 0x1dbc6e34dd98eca 0x376e2b98ce69b8f 0x2964294833d0e91)) (q (w 0x2fd26eec6ff1472 0x2c5a61fc3bd187e 0xcbc0c085610d6e 0x1c7c329828b0552) (w 0x199400841818922 0x1b0436388070eaa 0xcbc19880f901d6 0x35f451882a90c9a)))))) (q (q (q (q (q (w 0x372258bc8fb1296 0x199432680150022 0x1ac435987551a9a 0x23ec4a58181162e) (w 0x354c32941818416 0xcbc4a382a90e02 0x2a1c28b80cf0c3a 0x2ea4522882b0d52)) (q (w 0x252c0ec81810b56 0x253c36b857311f6 0x10e20c0c63d128a 0x251a58bcc571462) (w 0x10dc63b8dc98c3a 0x377e4a588fb128a 0x10a430e8da10d21 0x252c58b81811bbe))) (q (q (w 0x204a0c0c94511f6 0xedc6d0c2e90cce 0x23ec4a58181103a 0x24d46df854b1286) (w 0x16dc6514181928a 0x4a46efc8d91282 0x328a6f0c107024a 0x1da44a64de3823e)) (q (w 0x25140c08de58c4a 0x4ac0988dde8303 0x34bc6654ddf820e 0xcd45d082489a5f) (w 0x2dcc3548dcc9bcf 0x24e45a68a1c9bd3 0x37b622e82489bd7 0x25444a68da9128d)))) (q (q (q (w 0x1c44312861d08c6 0x36a63788b731522 0xc642a48181127d 0x15241dc85a7116e) (w 0x2d3450e89390776 0x2f044a085b711b2 0x6062a585431286 0x60421c87691b85)) (q (w 0x2d3450e893907fe 0x250c5e085b711b2 0x6062a189410a96 0x252c5188de50871) (w 0x1c446ad4def91f6 0x253c3b78cc09be3 0x2544312894d1be2 0x1b5c47d894b1bde))) (q (q (w 0x13fc37885291036 0x4b45e74def928a 0x152c4a18a1d1b9a 0x1bc42a4893f09fe) (w 0x2f3e08385431282 0x37be19782471bdd 0xe2c1dd872f129d 0x29044a285ff1bde)) (q (w 0x14a440d8a870a2a 0x24e427f86d70de2 0x5a40838181179e 0x150c4a08549127e) (w 0x378c46c418180ee 0x52420a820b06ee 0x150c4a08549127e 0x189427d894c979f))))) (q (q (q (q (w 0x48c0d88945044e 0x62c5e7893906c6 0x1e943ef87a101ca 0x2fc3c0877d090a) (w 0x28e428a851708a6 0x20a4231803f150e 0x37342f28a911056 0x1b5c0a4893b11f2)) (q (w 0x1bc42a4893f09fe 0x250c18c85431282 0x76403b80190a96 0x82c6f54bcf8302) (w 0x2f3c5e085b711b2 0x25042a589430302 0x85466241818a86 0x2bfc1e38a1d1272))) (q (q (w 0x15c42b9894f116e 0x152c4a181810ac6 0x251a0c0c549127e 0x13402786150c42) (w 0x1dbc0358169129a 0x24e439c8807042a 0x1b0436386cb0622 0x2bfc1e38333143a)) (q (w 0x15cc4a788b70dce 0x152449f85630ae2 0x2f3e0c0854b1286 0x178422984d70909) (w 0x16dc54388290a2a 0x377c46c881b1472 0x1ac0b4812b009e 0x94a6efc4ff0dae)))) (q (q (q (w 0x1cba6f5c77d0fea 0x11fc6c64a439486 0x25343b48c309bdf 0x206c6f8862512a2) (w 0x251c6f781691bc2 0x1ad4373894f0c3a 0x251427f86d70d62 0x2f3c6ef8181100e)) (q (w 0x150c2a4893f1282 0xc446f3854b1286 0x25045e78ddf100e 0x250c2a4893f0a86) (w 0x22da618c1810a96 0x1efc51b838b108e 0x2172423cd13129e 0x25141e68a271ab6))) (q (q (w 0x21b442386b11446 0x25445e0807d0e22 0x344c6388169129e 0x201c1888c31024e) (w 0x24fc27f86d71bbe 0x150c4a086f10a92 0x2f3c0c0854b1286 0x145c00f8780908f)) (q (w 0xddc54387df0a2a 0x47c08c811d1056 0x23642db8dcd0bca 0x105442381d90416) (w 0x1b5c0a4893b11f2 0x1bc42a4893f09fe 0x250c18c85431282 0x116208ccbcf0a96))))))))) (q (q (q (q (q (q (q (q (w 0x18943108253090e 0x62c11384fb129a 0x1fd409180e50362 0x12143d287fb0f42) (w 0x7c05f87810efa 0x2a1c28a851708a6 0x2a444158463007e 0x24ec47c8dcd0bca)) (q (w 0x1bc427f86d71286 0x2d3446c411d83b2 0x89e4a08bc10b6e 0x24fc0a481670239) (w 0x4762a189410a92 0x253c4a283a11b51 0xd5c5d08b450d6a 0x252c3828b5718c6))) (q (q (w 0x10420b3c30d11f6 0x2d7c6dc894f0dce 0x48c072816712a2 0x1e043be87a50f42) (w 0x296428a8517003e 0x20ac414803f150e 0x8046e685e51522 0x201c03e80bd10da)) (q (w 0x89c08e8ddf02d2 0x24e450e8363195e 0x252c0c08bcf0232 0x52447d893b11f2) (w 0x152449f84ff0dae 0xc642a189410de2 0x1792072c54b1286 0x20ac50e81f9044e)))) (q (q (q (w 0x22dc2b98517150e 0x1b5c2a5894301ea 0x24fc2a1894109fe 0x46607280cf0a92) (w 0x27405c82f30165 0x135c43688d9090a 0x178423181f703c2 0x47645b85250bca)) (q (w 0x17ac3b484e11299 0x21b440e81f70872 0xffc0eb809d014e 0x16ac5e085b711b2) (w 0x20ac08c8939023a 0x145c4078a871472 0x3ac45b88070ae6 0x5640b280f901ea))) (q (q (w 0x252c07280cf02c6 0x1b5c2a5894311f6 0x1bc42a4893f09fe 0x370a053c5431282) (w 0xb143af82690cbe 0x2a0c0eb86c70096 0x2364105812d150a 0x2f042db8ce50e0a)) (q (w 0x25044a185ab0b6a 0x9a2072c9370a86 0x73c1aa82c50e12 0x78446c83f706a2) (w 0x3a406280c7116e 0x35dc4a640c7900e 0x251c0b984350c42 0x9841328ab317ea))))) (q (q (q (q (w 0x252c1fb83510096 0x18844a6411991f6 0x2e413282ff128e 0x22c05d405380a6) (w 0xd441f78295199e 0x21b4029804b013e 0x47408c88d903d6 0x135c2428031018e)) (q (w 0x14942f285e108c6 0x203c5438a391056 0x33c0ac81650a2e 0x13fc36b88fb1296) (w 0x25043788549127e 0x131422c40538a86 0x29643c0874b0ff6 0x339c01f882901c6))) (q (q (w 0x7ac5bb8dcd0bca 0xfdc1fc88d912a2 0x18143848355079a 0x36d427f893b11f2) (w 0x2f418a807d10da 0x1b5c657880702d2 0x14c6ef89350de2 0x152449f85431282)) (q (w 0xb9c26880ac813f 0x135c05980bb090a 0x14542f0808708a6 0x2a1c41488b710da) (w 0x206c51c80e103d6 0x14a46d88dcd11b2 0x1dc0b48107025a 0x1b5c0298ddf013e)))) (q (q (q (w 0x1bc42a4893f09fe 0x14e49a85431282 0x22dc4158a8716d1 0x14c0ec82150bca) (w 0x250427f894301ca 0x24d42a4893f0a86 0x1dbc6e14053926e 0x8546e38dc2813f)) (q (w 0x15c42b9894f116e 0xd7c49c893700a6 0x24fc053893506d6 0x250c47d894b0a92) (w 0x16ac3ac40538a96 0x31e3748332814f 0x10e2071ca4906a5 0x1b5c67340e587fe))) (q (q (w 0x47637b8a268233 0x201a091c2cb18bd 0x22420acc10301e2 0x24d20b3c05306e6) (w 0x333c182418186de 0x376421b82c10546 0x373a113c8fb1296 0xd9c49b42e79a7e)) (q (w 0x24d46a7893685e7 0x14c448836f06ce 0x19b46448c288efb 0x1df445b47a184c6) (w 0x1df62b88579127e 0x9a23d2c1671272 0x31dc21b47f5809a 0x18744a689470ed2)))))) (q (q (q (q (q (w 0x24dc1dc83f90c4a 0x252c1b78367126a 0x24e4029889111f6 0x6fc64747fb82ce) (w 0x1acc35c82250712 0xbfc6bb82f50d62 0x2c5c02984371afa 0xbca0dfc94b11f6)) (q (w 0x24e42ef81bf07f2 0x14c44887fb02ce 0x36844a641bf9b7e 0x20741db872f0c7e) (w 0x23ec4a581bf0716 0x20ac52086db0e46 0x22dc0f985e51bca 0x1e9402988910ff6))) (q (q (w 0x22440c081671272 0x298a0dfc94500a6 0x60a3d2c3c10b3e 0xe2406181a30aaa) (w 0x2e246e782270386 0xc342118d131a1a 0x29ac1fc870518e2 0x24d449b86e70776)) (q (w 0x1d9438c836f06ce 0x23ec4a581bf129e 0x59c49c80531122 0x30c0268806837f) (w 0x1792113c35506a6 0x158c387842396aa 0x79c154873b0e6e 0xfd41f788d9052a)))) (q (q (q (w 0x23ec4a583cd07ee 0x1fec69782268ff7 0x344c0df89510dda 0x32fc0b389391a32) (w 0xd9c49b830d0dce 0x14c448836f126a 0x27e0b38939013e 0x236443081e71b25)) (q (w 0x89e1e683f7144e 0x10d443682ff1299 0x17840ec81fd0cfa 0x290441787250bca) (w 0x1b4c388885d10c2 0x27c4a7877d044e 0x25443768367126e 0x22440b38939037e))) (q (q (w 0xbfc3ba47fb80a6 0x7f421c843510da 0x1df411385df03b2 0xd9c49b809f129e) (w 0x24e40df89510dda 0x211e029889102ce 0x136c323861d08cd 0x24fa26dc67709be)) (q (w 0x17fc1498b3f0dd2 0x136c4a280531122 0x252c17f8d7710da 0x22441b7893511f6) (w 0x19dc4a682b900a6 0x1a4c27d822489b7 0x253426d8647886a 0xea433b81b10316))))) (q (q (q (q (w 0x20dc3f1883507d6 0xde43cf87870fca 0x29145b9863d0536 0x1d1415c8655108e) (w 0x1df411387fb144e 0x27c4a787110da6 0x24e42ef894911f2 0x2544376836f02ce)) (q (w 0x22441b38937037e 0x7cc5b9409f80a6 0x22dc38886d30efa 0xe2c1dd83b9129e) (w 0x22441b78935013e 0x25440b3893900a6 0x19643a2409f837e 0x6fe151843682cf))) (q (q (w 0x24e2113c6f717d9 0x48c31d42a386e6 0xea6581875b0eb2 0x136e02982a31121) (w 0x2f042dd8cdf11b1 0x28bc6e1477d92a2 0x27c3be85ab11f6 0x24d426d8367126e)) (q (w 0x136e029889106de 0x136c3f1c53f1285 0x170451789508ff7 0x1bc40898db10b56) (w 0x15fc06c87fb1282 0x86c10888b711b2 0x37044a687731836 0x136c4a188fb1296)))) (q (q (q (w 0x1ba449f86e7129e 0x14c4488367126e 0xd4c1318dc88ff7 0x24dc3fd881d07ea) (w 0x1ac435c894506ce 0x14c44888fb1296 0x1884620894c8ff7 0xd4c13182bb128e)) (q (w 0x24dc26d89430246 0x36dc029889106ce 0xd9c49b83f5061a 0x252c40e80531122) (w 0x1dcc6e1483591f6 0x136c4a18835106f 0x211e1f78ab4906b 0x2e3a50ec2bb04d1))) (q (q (w 0x10fc1798847908e 0x14c448894b0872 0x2242541c8350ff6 0x1a62179c05305e6) (w 0x18944a68ab389ee 0xfbc14a82a9128a 0x10a41798b8f07ea 0x20d43fd88fb1296)) (q (w 0xbce26d89431506 0xc345c78cbf19c1 0x14c4488367126e 0x20d417984370ff6) (w 0x6460c881b485e7 0x136c4a1883705e5 0xa8c02988910302 0x32520c0c0531122))))))) (q (q (q (q (q (q (w 0x154428b42a38da6 0x45c29542f38a9e 0x153e1b3870c89b7 0x18944dd45518de2) (w 0x26a43b987fb935a 0x33c68989bf0ae2 0x206c5438da30a32 0x110c22386d70a26)) (q (w 0xdbc4ab83731312 0x26b241ac36712e2 0x16ec60948378c4a 0x2a1c470882b03ce) (w 0x15c44d2851519be 0x1dcc4e189a916a2 0x111436b88350ed2 0x2a8241ac443088e))) (q (q (w 0xd4c4e18655079a 0x26c412e8cb70c22 0x1ac44078a590c3a 0x86c45f4a838d6a) (w 0x368c2b8857f1352 0x60441a8c4d1506 0x242c36b851306ea 0x3132541c30d136a)) (q (w 0x26a445f87730436 0x26d448585710afe 0x20740918812967f 0x26d448583331742) (w 0x1545f54123861a 0x48c13f8357019e 0x26c40ec870904ba 0x2a0c30e82fb189a)))) (q (q (q (w 0x1c341ba8181106a 0x2cfc28a88170f5e 0x26d448586d7061a 0x26b44df8443088e) (w 0x20d61b7870c8247 0x48c4ab4a838dae 0x343c61041239506 0x60417d8241086e)) (q (w 0xeec68c870d06ea 0x242c36b81230ede 0x48e5418957136a 0x10fc21c83851569) (w 0x48c2a789709507 0x2bf2091c6d71376 0xc446964b3f8de6 0x5425a2c32f0666))) (q (q (w 0x7fc0a84b5581ae 0x2d142904bc186c2 0x111c22284da979f 0x16d46dd4beb8dfe) (w 0x3086333875a9837 0x2d42618c6f30e19 0xd7c5404c5f9472 0x331e663832e995f)) (q (w 0x3ac687c0f90881 0x1ce439e876f198e 0x124457489570776 0x157e4df85570abe) (w 0x1b9c663cabb12ad 0x1bcc4df855f0da2 0x35f61af83fa8abf 0x150c4d24d938de6))))) (q (q (q (q (w 0x36a66c9855e9b43 0x91414a817f0881 0x2cbc1408b1f04b2 0xbec30e89b10102) (w 0x26ec1fd836500a6 0x26d448589ad106e 0x36a44ab855f0de6 0x16dc0f08dcc82ff)) (q (w 0x25c26d4c11f0abf 0x1bcc510417f82fe 0x26826dcc3671b6f 0x153a6dccdb90a8a) (w 0x370636c8dbf8de6 0x37264d8861d1359 0x25c26dccdb912e1 0x37060bf88991b82))) (q (q (w 0xd9c6e7c6f307f5 0x33ce6798bce9bbf 0x33cc6f0ca211341 0x377c4df83bb0dce) (w 0x155c2ae8dc112ae 0x22644b883670de6 0x1b544d6417f82fe 0x1bcc679c70d0abb)) (q (w 0xd8c6184dc186c6 0x379627e85f89bbf 0x379e4c48dc112e1 0x1b4c6ef417f82fe) (w 0x111c2228a5e9bdf 0x37c6235860e94bf 0x26b26f9c7010cd6 0x1d526fac93b0c4e)))) (q (q (q (w 0x20826fbc7010cbe 0xd8c3864d059a0a 0x37ee36b8dde9bf3 0x14ba693c7071a4d) (w 0x14be22384451a0a 0x2624682c3631629 0x19942e5875a9bfb 0x297c5328d0a9bff)) (q (w 0x238452fc6d70de6 0x342e070832094cb 0x38061c083b9030d 0x2694701c5b71521) (w 0x85410581829c0b 0x2b8617d8ae08307 0x25c2703c3c10e71 0x1ac45314e099862))) (q (q (w 0x3160628d0e9c17 0x5a2541ca83065d 0x38361058d0f8102 0xee470081850192) (w 0x15c452f41858702 0x82c4d289a911c2 0x2040b485430a96 0xcbc12284410192)) (q (w 0x3142a489a1030a 0xc441228440830b 0xeec700c333065e 0x3140c289bf0dce) (w 0xd94029835f12ae 0x379c0bf89711c12 0x3162a489a080a7 0x25c2029c0530dae)))))) (q (q (q (q (q (w 0x22640bfc55d1b7e 0x36fa029c053030b 0x9e26dfc8990aba 0x373c4df4de785f6) (w 0x176c3ad4e0f86ce 0x167c39e4e118cca 0x1b546184e138dca 0x378629c8de09863)) (q (w 0x14ba4d1c9a31041 0x2c42297c11f0b6e 0x242c21c843f057a 0x1bfc2954b11936a) (w 0x14ba70ac447088a 0xd741a1452f8dfe 0x179270bc3090222 0xe143ac4e1983da))) (q (q (w 0x1fac50d4387870e 0x2a9e3888aa69437 0x268270dc06904fd 0x15240678e1d94e6) (w 0x1114095820b02d2 0x1eec3ce4e1f8886 0x1aac04d86571032 0x6e42c0865b03d6)) (q (w 0x28fc678852f0e92 0x387c470811f07ce 0xd9c04f889900da 0x1bcc000848906ca) (w 0x20843da85b51312 0x11145a88b5d10c2 0x63798cf3088e 0x44e187690ff5)))) (q (q (q (w 0x14c6e0816b1312 0x2aa41a1400192e2 0x27e1f884348137 0x40c2cda10309) (w 0x9fc12f8dc88003 0xd9449d806905f6 0x331a0dcc6f30e1a 0x1bcc6fd89890776)) (q (w 0x317c40744898dae 0x255c5358c191386 0x111c222870d06be 0x37f437986d70886) (w 0x60c07244898912 0x1bcc38683631312 0xe040d0818681cb 0x28e45a889c301ca))) (q (q (w 0x297c6d188e1101e 0x111424485630aae 0x1b5c289800d088e 0x146c0fb88be81cb) (w 0x21d406780f509c2 0x2ff409581691376 0x255c470820b0372 0xd8c1af8a5f1312)) (q (w 0x3944df83fb0ae2 0x110c4da890b00d6 0x31436b89a50de6 0x44b880530a86) (w 0x14e36b85508003 0x64b880011b7d 0x26a44b885471b7d 0x29c45f540c58002))))) (q (q (q (q (w 0x396221844701b2 0x3940c1c54b1131 0x3144d088bf0dae 0x31600089a912e2) (w 0x10e2072cd0512e1 0xf0439d8b11070a 0x166407289890ee2 0x44d480c5042e)) (q (w 0x3142a389a0818b 0x25c46df80011352 0x22641b38de0818b 0x25c406289a50de6) (w 0x26942a080011352 0x31600089a9018a 0x39606780fb1c39 0x15420d0c3090641))) (q (q (w 0x383c44c42178da6 0x44d480c50a96 0x36e40c1400192e2 0xc4428880cc818b) (w 0x1a520c1c12901d6 0x1dc456d4381857a 0x146e37287a48913 0x14be26484cb0eb5)) (q (w 0x1546383846d0c2d 0x1e762da83d9149d 0x13d627a808d0175 0x1a5a3d2c0cf1a81) (w 0x1d846af47bb89ca 0x26b461889709033 0x29c612b827e90eb 0x1a414a8aa985c2)))) (q (q (q (w 0xcbc700830f0482 0x255c07d83bb0666 0xd8c1af893b1312 0x26d4485887506ca) (w 0x1b940bf889912e2 0x2fae286878c95b7 0x2b6c4df86d31c11 0x1a403a84409863)) (q (w 0x238408f89a498bf 0x26240b4820b0a7a 0xd7c4ab80fb06c6 0x41c0bf889912e2) (w 0x331c5f58c5e998f 0xd9449d8001020e 0x25c41af895701f6 0x17925f5c17f1132))) (q (q (w 0x20a40f08cc78b6e 0x49445f8a3911c2 0x26943c68a371c2a 0x25c40c1850d0622) (w 0x3ec06289a90002 0x1e36374817f1132 0x91440e8aa90881 0x26d448583350666)) (q (w 0x28de0bf889918be 0xb8421a83290501 0x51c14a8a310416 0x1abc38889c3163e) (w 0x242c2918e151036 0x1bcc2248447136a 0x1b4c0bf889912e2 0x26920a3c30f060e)))))))) (q (q (q (q (q (q (q (w 0x26fc51b81470a7a 0x317c37480fb15b6 0xd7c4ab8beb0f1a 0x24ec2b183631312) (w 0x22644b88c3106ca 0x3814470414782fe 0x5a40ec820b0a7a 0x2fac3c68c5f028e)) (q (w 0x24ec4c4895701f6 0x30c41b2836306be 0x3144d48447088a 0x5fc44c89710de6) (w 0x14bc34a41478ac6 0x26941058a648653 0x2c7c5188ce30872 0x12c42d280810aaa))) (q (q (w 0x26d448587651a1a 0xd9449d817f1132 0xd8c4c483bb0dce 0x158c386835f12ae) (w 0x3140a389a10dae 0x3682224c9710de6 0x203c51c844516a2 0x110c22385630a2a)) (q (w 0x26a40a389a10dae 0x270c0bf8899018a 0x20dc2c044498892 0x6e43fd45818e46) (w 0x3ac3fdc4410f1b 0x5fc44c8333197e 0xd8c4c483bb0dce 0x1b5c386835f12ae)))) (q (q (q (w 0x25c437981471342 0x1cdc10a8b10946f 0x28dc363830f0892 0x226437383bb0b02) (w 0x255c1b1898902fe 0x268436b870d06be 0x11264b886f3028e 0xfc42c0c0ad1085)) (q (w 0x2cbc21a84fb04b2 0xbfc03d89b10372 0x25430e89bb092e 0xa9c4d688370b46) (w 0x3d40d3832f0966 0x169c10a83b9144a 0x24ec4c489570892 0x1c341b2836306be))) (q (q (w 0x242c0a389a10dae 0x1bcc0628001136a 0x51e0bf889912e2 0x6e610a80f50351) (w 0x11264d08a5f1349 0xfc42a4854311c2 0x18944dd82fb086a 0x242c1978241135a)) (q (w 0x5fc44c8971136a 0x268612f827c9087 0x25c407580f90ff5 0x5fc44c89bf0da6) (w 0x60c37484488ff7 0xbec54784411c02 0x187447089bb1362 0x9144d6820b0c4a))))) (q (q (q (q (w 0x15e43fd832f1086 0x44b881b9117e 0x26fc0a380c51352 0x2cba000c17f1132) (w 0x26ec4d8808104b2 0x20744d686250c3a 0x22644da890b0002 0xd8c1fd400182fe)) (q (w 0x25c437980011312 0x255a000cdf5137e 0x26fc4b880011b26 0x110c22280e48003) (w 0x270c2da817f1132 0x41b1898914d6 0x51c4b8835f12ae 0x3802062c0c51352))) (q (q (w 0x1b9c062855d0f1a 0x24ec4c489570776 0x21d41b2836306be 0x40bf889912e2) (w 0xc541ab4001830a 0x3963788afc818b 0xd6a0a3c25d04f9 0x49c220417f8e16)) (q (w 0x255c1ab8245025e 0x262414a8afd0626 0x2cbc13e82f105ca 0x24ec12e808104fe) (w 0x242c4d887090c4e 0x1bc44dd8001136a 0x60e4d688370c3a 0x1b640c2c6f10e19)))) (q (q (q (w 0x11261fc83508883 0xd5a0c1c1831b41 0x1ba419a455d84ba 0x3ec689478d81f6) (w 0x6fe0df8aa28ff7 0x1c3241bc5cb1a79 0x102c1ad484386e6 0x5dc1c448758e0a)) (q (w 0x23861b78a80917f 0x9f24abc3750e19 0x29441a2497180f2 0x2c00a880a9313) (w 0x33524d2c9cf0022 0x3e440549a9880a 0xdf41a949bf81d6 0xec440e83cb0d62))) (q (q (w 0xc341978335053e 0x19c616086709387 0x9fa51bc2e11571 0xd4a52fc25905ca) (w 0x147c2304a658e12 0x7845b6451f8062 0x183a554c57316d2 0x1c245ac4ab98e02)) (q (w 0x197c380861695b7 0xf841f28ac69623 0x15c43888a4487c3 0x1c446cb43e58dba) (w 0x7b44344b598ae2 0x7fc59b4b6d8402 0x1a8434d8342966f 0x213e2b8884e97d7)))))) (q (q (q (q (q (w 0x2c00880151095 0xe140c34c319152 0x33565818dc498bf 0x45c37f8a510685) (w 0xa52671ca391476 0x1ce439a82ad06fa 0x28340058d4299e7 0x2d560ed8b549a7b)) (q (w 0x1b5c6a0c6f11085 0x357e03e81689a87 0x1ad436183c10e6d 0xb3426a866e9b43) (w 0x30463638c109b47 0x1dac21c8bf5187e 0x116261fc70507f2 0x16d45924db98976))) (q (q (w 0x1a7462e4dbf87b2 0x1bb45ae88610e1a 0x14a434f870c9b83 0x1bb41b98dc11b8b) (w 0x187448d4dc18b82 0x33c2b18bec9b93 0x15e41d08b729bc3 0x37f614f82769beb)) (q (w 0x2f72700c3f51b4d 0x2b2a5eec6e90206 0x96c3ff4acb827e 0x96c09783569c0b) (w 0x383e07c8c869c13 0x385609781270ffd 0x1c246e4cdc9123d 0x387e30e891e9c3b)))) (q (q (q (w 0x38541228075028e 0x97470f4e159236 0x246c1868e1506ae 0x1adc0664e159c3a) (w 0x3ac07c87fe9c43 0xe846d6841c9c47 0x15fc36b837303e2 0x389612e8dc89b5b)) (q (w 0x9f2713c30d06ae 0x24c2714c245004a 0x211c58189051b82 0x2354196832b0482) (w 0x4ec489827d04fe 0x38a43ff813f0086 0x2234491822b069a 0xcb606181071c2a))) (q (q (w 0x24a2423c6ef1085 0x211c48282fb0c42 0x9448782810dae 0x1ffc48f8bdd048a) (w 0xcb41a9804d04ba 0x22341868e270186 0x3702012ce1d1c2a 0x2b6448d432d8226)) (q (w 0x223437883731b83 0x3240a04e159c2a 0x91413c4e1d84b6 0xd4c09c82bd0ffe) (w 0x1c2c565825518c6 0x270c13c4e27861a 0x4e43ff8245190e 0x94491822b06ae))))) (q (q (q (q (w 0x389c186870b1596 0x270e70a89131c4a 0x288c1a980c91c09 0x90414a83ef0712) (w 0xcbc35886b3048a 0x248c115881d0666 0x270c4828025061a 0x9545328dc8804b)) (q (w 0x270c482802507ea 0x13dc3494025861a 0x23e4313891a9387 0x1fcc41c4025804a) (w 0x13f410f80b89073 0x2a6654c8528843f 0x1cda02fc05f02ad 0x246a702c5950ca2))) (q (q (w 0x38964948e158c4a 0x3702713c20b0871 0x38ae01289010de6 0x38b632f8701176d) (w 0x388c14a830f0665 0x2045478a5f163e 0x388e17d89230456 0x241444688f90776)) (q (w 0x38ac1b1836706ca 0x372401289010dce 0x90413c4e2f9c4a 0x1c442da87449c63) (w 0x2dc62b88b709c67 0x38d67178dcf1259 0x38de012890106c6 0x358271cc7010eb1)))) (q (q (q (w 0xd9c71a4d6184b2 0x944808543111a 0x388c52f881c9c6b 0x2414491822b0102) (w 0x197c4094e239c6e 0x82c04f4e3b8ed2 0x24c451488d5013f 0x1ba440e890f1c76)) (q (w 0x8ac71182fb14be 0x244c717892d1246 0x22340408b1f1c6a 0x23e471b890506ce) (w 0x944808e2b06ca 0x300a012cdc91c4a 0x2c5c62b881d1462 0x243e2a4890e962f))) (q (q (w 0x20d2590c3f91641 0x223401288fd0dbe 0x79c663490f921e 0x372641a888c9807) (w 0x18523ddc6650f75 0xa02711c25f08e2 0xa5403a8e258486 0x96c12a8a370ffe)) (q (w 0x2b8c1a883150626 0x2b8e1fc89230456 0x9447e86df0e19 0x24c45f088d49c57) (w 0x38be1e683f907ee 0x35f60128d7d11f9 0x28da71ac31306a5 0x1dac21e87590e42))))))) (q (q (q (q (q (q (w 0x23542d585b7122e 0x2b8c083812d1456 0x243c491822b1036 0xfe4382836d11f2) (w 0x23f4715836b120a 0x2b8e6be8901004a 0xc7439785ff1235 0x245c2b885170a2a)) (q (w 0x290464288b3187e 0x248c1158ae3150e 0x241448784ff0dbe 0x240401288fd06d6) (w 0x24a2571ce2b1afa 0x2fd4310843505f6 0x8ac12e8255123e 0x170446a4c3f9246))) (q (q (w 0xd44083812d1456 0x38bc64288b3187e 0x20fc40d885d101e 0x2b8c49887110d5e) (w 0x13fc36f82330462 0x23e41b58905121e 0x240401288fd06da 0x375a118ce2b1afa)) (q (w 0x245c46a88b30b6e 0x764110820b042a 0x38ac1b589050462 0x3724487802511fa) (w 0x8c601288fd0dbe 0x1482119c5b71751 0x199c64146af8d8a 0x23560bd80cc9167)))) (q (q (q (w 0x1072487c2e317bd 0x1aa45a8491787be 0x1ffa571c4bf0976 0x386c03a815b018a) (w 0xbec384825d04fe 0x24a46e3891b1c3e 0x2404482888d1c2a 0xd7c1b5836f11f2)) (q (w 0x8c44968dc106da 0x9447e89230456 0x15c43c8415b8de2 0x8c62b1873a8457) (w 0x1a4434c84cb0ce5 0x9447088fc8997 0x24a469b88f88fff 0x56c48986250c4e))) (q (q (w 0x2416325873a91f3 0x248e32484f10d31 0x2bca3ffc6ed0ffd 0x23e448d49298782) (w 0x23e63778901123e 0x3252480c6ed15f9 0x23e4498491b8db2 0x22343ff8ae90e1a)) (q (w 0x1b640ad89130a86 0x22323ffc02511fa 0x23f43ff836f0a86 0x960ad8913004a) (w 0x147a0adc1831131 0x1d8471641838956 0x1ffe07d89be8a3f 0x32da446c76f1251))))) (q (q (q (q (w 0x1c2460e48998e02 0x1226373848891f3 0x6e247ec70b1595 0x1be467841b98772) (w 0x247e37f893c9227 0x136a494c7191371 0x48c0ad44db8dfe 0x24b63b28aea8247)) (q (w 0x332a498c005136d 0x1c146a5493d8d62 0x26e63808d52936f 0x34ba4dfc6e91b35) (w 0x1bc46d84acb8d62 0x2f7e4958d8895d7 0x2c5a60ec6e71999 0x1da469f4b178ed2))) (q (q (w 0x2f3e3748bce987f 0x358a3d0c7090f41 0x1b6c6d54cb78dce 0xea638283a88db7) (w 0x2a624c4c6ff1311 0x1c043bd4a998dee 0x332e0f98d6c8ef7 0x36fa173c76905cd)) (q (w 0x1af430b4ccd8df2 0xdc40c046138c26 0x1af637b8e328c2f 0x26e2498c06d1261) (w 0x10243d044938926 0x26e636f8dd28f43 0xb9a40cc7031031 0x189c4fa42e78dce)))) (q (q (q (w 0x12bc0d54cf18c46 0x90468c41ab8956 0xf1c60b8aec8957 0x34be372859f0202) (w 0x1d52087c10f12dd 0x1acc358866b0b96 0xd2c0538a2a9a7f 0x37aa053c6c7020e)) (q (w 0x1d8c59e434b804a 0x354e3b38de49a97 0x358e32582f70d31 0x35b638d858d15d9) (w 0x26226bec5fb0d9d 0x17e24c4ca3b1472 0x66c5154d8989ee 0x2e145c9419b82a2))) (q (q (w 0x1b7435586ad0e52 0xd9c08b8152970b 0x25ec3fd88a29b37 0x38e26d5c36506ea) (w 0x34c26d8c7190eca 0x1c143674d3193f2 0x1cea6e0c7191b7f 0x9f26e4c64b078a)) (q (w 0x25426e9c06904b6 0x40c6c54dd78c4e 0x362c23c85209b17 0x1c0c28785369b17) (w 0x122c2b585149bcb 0xd2e012878b0696 0x2a1c2bd84a50a29 0x189450644a59482)))))) (q (q (q (q (q (w 0x28dc17d857b93f2 0x27926f5c43d146f 0x23da70ac5bb0b6e 0x385670a88e70b6a) (w 0x387e37686f3130d 0x38ae37886f312ed 0x2c92716c66d0ebd 0x38be08f85c107ce)) (q (w 0x9fa719c12510a1 0x7dc4584e378102 0x7ac4334e3990d2 0x2f9271cce3903c2) (w 0x29b45154be58c6e 0x17e2536c5710bc2 0xd4271ec4f10b2e 0x1a940b34e3f87ee))) (q (q (w 0x97461441678d52 0x36960fd8da49c83 0x16f638b85bd0e89 0x116238bc20f03a1) (w 0x13a400548019002 0x1b242904e4389e6 0x127c2f24e458d6a 0x945de449f8bd2)) (q (w 0x1e060128780977b 0x1e0a3c5c0250f15 0x943c44783804a 0x1f1e01287c68f13) (w 0x1f0a3e4c0250f91 0x943c347c3804a 0x1e7e012879e8f0f 0x2b1a281c0250a05)))) (q (q (q (w 0x940694ac7804a 0xe012800281a7 0xf82142c0250509 0x15542ee4025804a) (w 0x2046353881087c3 0x391e034825b04fd 0x39264bd861d12f9 0xb6e27182db158d)) (q (w 0x2192725ca4906ad 0x15946c84e4d80fe 0x45c0cd45658b5a 0x394606c8e4f8dfe) (w 0x54005801110a1 0x13b43474e5393da 0x1e2c2454e558c92 0x35d60fc8d749caf))) (q (q (w 0xcc461583111095 0x396e30e88a49cb3 0x223c4548c3f0a3e 0x86421d4e5d9146) (w 0x397431288aa9cbf 0x7844454e5d9146 0x1cec38d85a49cc3 0x22cc6ec45a58e6e)) (q (w 0x398e03c884a9167 0x9e2732ca8f04fe 0x602733c27f004e 0x1bbc5044c8b9916) (w 0x35c4614e698dda 0x8dc5c84e6b81ba 0xd52736c6131723 0x39be36686bf0266))))) (q (q (q (q (w 0x1852738c1130335 0x39ce383825f08ea 0x39d62d985ad1009 0xd444de825516c1) (w 0x1b8c1cc8d0a96c3 0x1576384855c9a17 0x148270cc5711c31 0xd0a73bc6e90206)) (q (w 0xc2437f835d022e 0x283417d894a8687 0x39e64fc86250c4e 0x116265ac7091969) (w 0x32fa3f9c8050fe6 0xd5a402c6b10d82 0x4bc3f44e7b8266 0x1ebc0a94e7d824e))) (q (q (w 0x3a063218ac69cff 0x1fd61a987f506a9 0x1d5a741c7ad16a9 0x45c2934e858e02) (w 0x20063c588009d0f 0x2ebe1ad8463175d 0x3a261a286ad09b5 0x14a2745c0f302d1)) (q (w 0x1c046ec4e8d8236 0x3ac07c87e89bb3 0x3a4661681809d1f 0x27e2749c20b11e1) (w 0x284c3768e9595b2 0x3a5e73c89990c2e 0x1bc43b083fb141d 0x349c27d89df0d1e)))) (q (q (q (w 0x18e431a86371d2e 0xa3418083030c2e 0xc0673c89990522 0x3a5e2da879d0a4d) (w 0x1fac34e8a591659 0x3a66376841f0e1a 0x2b6274dc5b51425 0x37e44c04e9d86c6)) (q (w 0x3a866ef89809d3f 0x32d631c86371969 0x3a52674cce909b5 0x39e44cc83630de6) (w 0x39e465a89809cf3 0x4b41a843018602 0x3a8e18683529cf3 0x3a96501861d13f1))) (q (q (w 0x91413e43018602 0x1ae41a94ea780ea 0xe7e1cf8ac69d53 0x1fa2755c1ff083d) (w 0x1b041984ead81d2 0x15c41b44eaf8d62 0x3ac6388872686d3 0x1e7452889a70e95)) (q (w 0x3ace2da811707b2 0x1f6275ac23d04f1 0x1e7474b8a510c16 0xf641b08eb30b6a) (w 0x16d42f04e97822e 0x269e52889a69d6f 0xf6408b8aa7149e 0x1da43484aa78dee)))))))))) (q (q (w 0x3ae618086350c6e 0x18d450686370d21 0x16d47434ebb8602 0x3af6376854e9d0f) (w 0x3afe3698eb91426 0x1bb465a89571295 0x3afc4c08ea50da6 0x1dbc5078eb91426)) (w 0x22a475d8a0d1332 0x1d73 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,207993875794555023565875363844),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,7674638256168252850309),(18,2576128490155799620174094440783916),(41,47834460512281),(44,6678158251129471049753),(47,84626873593025476285333521),(56,792726454156796037),(77,11437512784544570728470),(79,579414275993122874328551252121),(80,38884340957047103400135936313234882695),(83,56829689748087464120031080548154400853),(96,129660319644891343849947155),(98,1107986124788383891),(99,959370086871089300),(105,168797668150216573936684183442075429158916),(109,12544240884268098854917),(113,9076870067982758764710),(114,5839003701),(115,9408947495606859612326),(123,689132662241525788),(132,9076883578784056795311),(133,93696104730989123407650835),(135,7932964725840985636894),(140,314466089898014508338383159316),(142,14093884498192559169598),(145,869259606785433667),(161,963870386419859607),(162,633896030576466281221019943071),(163,1040432130579267720),(172,7859128219301800099880),(173,548888),(179,14093884491595489370191),(191,7932955736241568268438),(192,11274756136),(193,14832672917),(194,7785340984),(200,5801001907481576369783034735730710),(205,2393557092255555536847344857432084),(208,93091568025198314727579668),(213,7564052382712339865754),(220,8117436686676624883865),(223,633902378470266619079974944941),(267,68725315657753),(271,72846082459332233862955144),(275,314471832295657678928018063380),(277,37782510914146418796437524),(278,10773348923201055662084),(279,10847144907794660253702),(280,1153060608666992733),(281,106389051186297566000308253),(287,11363577188362450542617),(292,94569275629700),(293,98967322140804),(294,98967590576260),(297,1459221259950268420),(307,819750800968704134),(308,1035923583082487942),(309,1035927981531652230),(322,311992928795602618697247981598),(329,1098981675722252456),(337,8523849784),(365,152464114477142015958780054190553332850734),(371,631425893670518145924963147938),(373,72845455265533977341075596),(377,12544308439912179998740),(384,1925297),(397,314474552673922235021151223861),(399,11363464596172608667668),(403,1153060608666992819),(404,633902378027517763353822347440),(406,572004985794191385),(407,103366241058964),(412,77380587377131808972079252),(415,11437260579666835849238),(417,11437373172956055117849),(419,6715317457704702353462),(421,31058303747765227726485680817637741508883378126852),(424,104465886920854),(428,2892057),(436,4612122914324849532953),(448,77380144857966262831538351),(449,1130537659439423656),(451,9445881518899099820187),(455,96718677547955176494858271),(457,53199193175658590463164552),(463,20771337592410081520240230993746149422),(468,633902377769191259588846256290),(472,8633927506343123763357),(474,9335106447525364908189),(488,7859128208855432986724),(496,8265145769249180598430),(498,38388006945224996063715360),(502,9445602263833278414911),(504,8633945526239057166495),(509,8389574712),(519,5192928284428498061084938158391454),(520,42207978943119045691707177698162032788),(524,38388006895679902000398401),(529,314473646569853338256736239648),(544,5838929973),(548,1148524020133838998),(549,887298196832829572),(550,896305396087570564),(551,950348591616016516),(552,124804368744580),(556,1468229558850871302),(560,116561924366468),(563,13503521126143398363182),(567,70730204196258027511496836),(571,1035945575865442438),(580,9335178524913699397813),(581,15053020595190753755202),(583,923326993851793540),(585,9408924972109419520162),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(590,626470506292979725095851516049),(591,1585320401457225760),(592,15053047628335000698926),(594,126035128930346450769559629),(597,9334921796642577686697),(607,945892580172179116144766607392),(611,77380144857956366622785709),(613,77380624486822979638263982),(615,1144046262788087982),(621,12617964804669589348377),(625,277330608654923736974124138512),(634,72845344589573134576918664),(641,56494542842846765292210624021519187972),(653,1148557007496159389),(655,1148557009375518910),(659,1540282755446259734),(662,1103494072113733764),(663,1153061706366836926),(679,64878971117593),(680,130857387614374),(681,126035018123768025208995866),(686,1040432131183288470),(687,292183169117068167445876023318),(690,287231408923033159851550441492),(701,1966315),(704,40047212624302040913125438072646934662),(722,5192923329947888899567644306800796),(723,1135030266232471708),(724,11275132968),(728,12986944727088862855199),(734,14093884494345342246999),(745,1139531116677685405),(755,106389051217826614903808017),(765,1884387),(774,131404995559591),(777,130857387475110),(779,11274821689),(797,1148555905367113890),(803,328071751031862601962987486166338889810072),(808,131957301805228),(809,138554371571884),(814,1387138925356941332),(823,1080995317645164718),(824,1144046262788145329),(825,1144045712428351662),(855,9261364524271848161428),(862,14093884498193632993367),(877,13023964321523876667448),(907,68010268423848631332905102),(918,103065538357668497993728060),(925,1153060608667254972),(927,12618009843414641926169),(933,1720444884026638398),(934,1589840494832894014),(935,115461233888886349520945203),(941,1153061708313116862),(942,8486322015906839584791),(957,631425591586592153365460287678),(958,628931877380093160382171701288),(959,102762974748764479068282900),(960,1769950938648330244),(961,1787965337157812228),(962,11400650838089163833364),(963,1751958533056086060),(964,1823994134176776196),(965,1842008532686258180),(966,959366238378950809),(967,1878051627853185044),(968,37782326446705681700921364),(969,9408947493956987871391),(970,3547445),(971,124825944559043676800860182),(973,3350793),(974,849265253923603832262216835094),(975,1769972931565568044),(976,9445881510650816422063),(977,12987079838376621506589),(978,1098981675318534165),(981,3449113),(982,3514649),(983,3547417),(984,3350811),(985,3547421),(986,3547423),(989,1153061708514320560),(991,1098981675453816980),(992,1148557009375109293),(993,1783483730447679532),(994,14942340130748496445506),(995,1819512527466643500),(996,1842030525603495980),(998,2531609),(999,1153027620096827559),(1001,7121298999746523037841),(1002,62870636653085369849487502),(1004,314473645684251975838515740710),(1006,3547447),(1008,3252537),(1009,118208775061544),(1011,14362001449),(1012,129202415255684),(1016,3547457),(1017,262474119257666047147430658054),(1018,74357424264358147099312296),(1019,262473514794756239832709087236),(1020,3318085),(1021,9335011874132817518745),(1022,3318087),(1023,815235655193903188),(1024,30830486412040401280090116),(1025,80273342496875),(1026,135802303979653),(1027,756685010740740136),(1028,80273342496868),(1029,954843394345042004),(1030,9408979023553701462238),(1032,1720444882952634419),(1033,77380550699847784580120748),(1034,67102393593621030745907350),(1036,5172640919437469068450878805262495),(1038,8633945525140149616802),(1039,623995531359238162279860240532),(1041,864771401797632064),(1042,77380587498728999045275796),(1043,1134987379439861884),(1046,99517413433477),(1047,3514721),(1048,1143994578694602878),(1050,64878971101209),(1051,77380661434359820882550991),(1052,3006791),(1053,1080944183911415920),(1055,124826092412252981700476978),(1056,963850593599782998),(1057,64878971199513),(1058,819735405523927094),(1059,63778587156505),(1060,1035908187637710950),(1061,684627416702812184),(1063,126035128903314407644758076),(1064,1008886589873487968),(1068,38386973832971928157290518),(1069,4612068855185597153309),(1077,657604719426961424),(1082,9408663734191356371094),(1083,1153060604975915181),(1094,1139543210634780829),(1100,9408924972110828724393),(1101,810728206269186100),(1113,5172640920948884651417298712109218),(1119,75564874335441879278264467),(1120,8634116662475879710870),(1130,63475505413779753958277267),(1136,7919280153),(1137,711649014467035166),(1148,1040432131183337631),(1150,968374537145360519),(1152,8523358261),(1154,9445872508950931800237),(1156,7084373967159050666048),(1158,94569275629705),(1159,62870599741582824055120008),(1161,14093884489946423025695),(1163,96718751334932021088878623),(1165,8523284533),(1167,93694961046367352297766943),(1169,9445872508951267483824),(1171,9002826357370625622153),(1172,9408969986663605567636),(1174,631425893227580086235621040293),(1176,127005673988231),(1182,9445872512250808860853),(1195,64878971002905),(1196,14020097521898996146236),(1208,92919873962117),(1209,1040455772025577638),(1220,124825059254940277282226198),(1221,1040455772025577641),(1232,1040424433662099591),(1233,103669742742809814099181590),(1234,981901280825409620),(1235,7769009664852241030844502493290518),(1236,77078245219249011094184093),(1237,9408893443614701092999),(1239,77380587633871627382128813),(1241,77380587633871627583455436),(1243,631425893486019173392735183010),(1244,314474553264218049226603929629),(1246,77077654900915705845399702),(1247,70730019575680607756501149),(1248,1736821),(1249,1085498367919530160),(1250,100067638255673),(1293,124521757767283154895495197),(1294,1035925232349929606),(1295,131956831862838),(1296,7919542328),(1297,1107989974220185750),(1298,846776247090651269),(1299,14093884498194169839678),(1300,4686035992510107934751),(1301,12618104422856248696854),(1302,6383316631413488566420),(1303,77077913330981370322133154),(1304,9408893426020367302818),(1305,1720444882952806462),(1306,869295344739147911),(1307,869296994543542434),(1308,3383639),(1309,3383607),(1310,153521491862174761383691993096),(1311,14093884498192760234015),(1312,3416445),(1313,309520072655047512638869700640),(1314,309521886338974382107604516896),(1315,1108016365720461478),(1316,130857387319462),(1317,84628017358724685541613588),(1318,106692389477358200485765142),(1319,103670074928321627548999702),(1320,1540282755446104086),(1321,93696104730989123407880214),(1322,93694961032856003525468185),(1323,9445881522748330311893),(1324,3383679),(1325,3137917),(1326,314474553190408551085338230815),(1327,1085494515534733448),(1328,98966314844212),(1329,9408979022452780179644),(1330,1040435979809603750),(1331,869283249036984350),(1332,9408979020803512697013),(1333,1148557007965921461),(1334,309520676712115436784521445398),(1335,3137889),(1336,792729753027149959),(1337,3468379745758919294996),(1338,123155570753620),(1339,10268442708),(1340,309521885637763895933809172505),(1341,118207701221400),(1342,10268442710),(1343,2548021),(1344,7919304757),(1345,633896029395852145253445492884),(1346,1148518522240098454),(1347,3416405),(1348,2892117),(1349,105563384610880),(1350,2287643992259098345492),(1351,127005405552775),(1352,292183169190877664491053039648),(1353,968378385771675798),(1354,14093884498194169970782),(1355,3449173),(1356,115465033918161135642271766),(1357,12655038458795557503070),(1358,3514709),(1359,86871687036958),(1360,14093884498194169970750),(1361,9445881522748867313852),(1362,100065826471990),(1363,314474552378729281748950507545),(1364,29319919496391666742583325),(1365,3137857),(1366,9408979022453115945148),(1367,15033229408),(1368,7121168378863580069916),(1369,1153054011597529264),(1370,1053947328648847525),(1371,1112523260997050516),(1372,1148548762367180998),(1373,64878971117621),(1374,9445818439364976648352),(1375,11806776430440827191328),(1376,77380587633858429953278036),(1377,139104663273524),(1378,8855126288044705611828),(1379,262470492037476332793191841836),(1380,77078356138432821710004386),(1381,9445872512247319142568),(1382,1098981675319402643),(1383,1098995419684708499),(1384,9445818439365111021737),(1385,968383332164452484),(1386,846776247359185044),(1387,9445872513898734330044),(1388,7919673400),(1389,75566866777478066511241399),(1390,9445872513898734166197),(1391,1531274456545656852),(1392,77380661380287483463590041),(1393,63477777053699592938987387461638414368),(1394,855784545856962695),(1395,9371635123209427206198),(1396,450613),(1397,3468402264857574031380),(1398,9445872513898734067869),(1399,5192923329947815094563755007525026),(1400,3416373),(1401,9445872508949925167261),(1402,10201473048),(1403,16107372568),(1404,69822808711137822655037572),(1405,64878971199541),(1406,7919378485),(1407,1139511323186667668),(1408,855784546259771542),(1409,9408893424920318804130),(1410,314474552120375780576875249695),(1411,9297843613625530097688),(1412,6641553030194527731764),(1413,7895931627206777421888),(1414,1085473624411111560),(1415,11342733448),(1416,1148550411634393254),(1417,63777589254200074196631684),(1418,5839167544),(1419,77077913385024565716205728),(1420,1148518522240155798),(1421,11363577185613537116185),(1422,1085462629294833800),(1423,869294245496037512),(1424,77380661380287484403196064),(1425,9445872508950126370985),(1426,945889557857612051978509598742),(1427,968374537145335958),(1428,118208439959606),(1429,9445818464102981640328),(1430,1720444884831944766),(1431,1085473624411127944),(1432,9445872482559699689625),(1433,869298093920936096),(1434,93091568128783305247465492),(1435,711652310518341665),(1436,3449175),(1437,3137879),(1438,9445881522749001547998),(1439,4362526773),(1440,981902380337037398),(1441,9335106447525834768546),(1442,9002898420463094104198),(1443,14130768977492932526140),(1444,13023964333070359429180),(1445,309521886338924839761984585760),(1446,1148518522441425049),(1447,84626873593025476285349905),(1448,12618144956902162448454),(1449,7932901679850289528979),(1450,84626873647068122326442006),(1451,77077654900917355112841366),(1452,314474553264276597673174933536),(1453,38388006895682650443800607),(1454,3514711),(1455,14093884498192089227295),(1456,631420149206578397316054794390),(1457,1139511323186667653),(1458,14020097521899197530204),(1459,76473634987712128990462130),(1460,12544222866021097578525),(1461,633898146528692003996467200157),(1462,711647912471830561),(1463,12617996332616766767159),(1464,102763306875732796166021140),(1465,309521886338924840862301519904),(1466,1153054011731607725),(1467,38386973855493775927328800),(1468,2352987320683521464206593913700372),(1469,103669742715787666243502102),(1470,8117414155484147056661),(1471,77379886400854259230040221),(1472,12987016787982039646225),(1473,810733700538114069),(1474,37782326446705681365180436),(1475,940937193163764738970586939412),(1476,9445881522749001416894),(1477,12581242475301330190396),(1478,9445881516151260635312),(1479,1098981675453816996),(1480,8634116660276118233255),(1481,12544348966810663755796),(1482,1153054011731583152),(1483,309521886338902317915691253780),(1484,37783433354950489835978772),(1485,4612222006162847604756),(1486,113260906135695),(1487,75566055071195379098968221),(1488,1098977826827509908),(1489,93090424309049696622772249),(1490,2793753),(1491,215427259092119380839597547540),(1492,12986944728738130296861),(1493,12986944728738600034329),(1494,215426352397754669868924583958),(1495,6937193211099269804917620864696407),(1496,2352987320683521356116354364768264),(1497,7121298999746992791697),(1498,9224227824150620070042),(1499,9445881522749001547966),(1500,12618144956902162473030),(1501,6715326459403781218327),(1502,519972560624373217060128007931352217821228),(1503,29319919505397767626555414),(1504,84628386334138555909193748),(1505,75566940623001156706558099),(1506,63475173286816934754680979),(1507,64383048328718116948459667),(1508,963859941059395735),(1509,8523260544995784310824),(1510,38386973832974677473402909),(1511,66498779337639292866560134),(1512,633896029395861152452834492561),(1513,2535603292888472296343974051045405),(1514,4686035998005518393373),(1515,114852565098911132782731356),(1516,6715317451105014849557),(1517,7822122132367738052740),(1518,959366238378991749),(1519,77380107761785892322017296),(1520,14093884498192089202719),(1521,1144019871287582878),(1522,9408915964908889538722),(1523,633897844481704544924962390160),(1524,5172593872878760172897590335242388),(1525,11437508280944943357974),(1526,292188911588520833979833827348),(1527,869298644079460476),(1528,1098981675319574549),(1529,7822131103828367581207),(1530,8633945525139679756445),(1531,77380661420849020926410911),(1532,38388006841633956014825492),(1533,38388006850642804537008153),(1534,77379886400857008009109649),(1535,1107994922022486151),(1536,995397782700515474),(1537,12986944727638752878617),(1538,633896029395829624506663829661),(1539,633898146528692006745246269599),(1540,609136019573621941037767655577),(1541,115457101777677043888537651),(1542,9002835366219214913669),(1543,9076838540034976899143),(1544,77380513828852892863684768),(1545,12987070831177568526368),(1546,64878971199529),(1547,1130537659506532500),(1548,6896653167013176940455133813817412),(1549,106390158035979087915786269),(1550,9445872497403912167592),(1551,126454038077464),(1552,9445881516150320775343),(1553,75564874335441879278280861),(1554,1108012517093875847),(1555,10200883224),(1556,1148524020133937318),(1557,103366240837765),(1558,15099961385),(1559,16913170549),(1560,981897982155882520),(1561,138554573111420),(1562,1035945576267300947),(1563,5213094309532466471032427897823368),(1564,309521886338974379358221385796),(1565,77380661366797577248817318),(1566,77380661420849018577494191),(1567,631425893486019157450353451170),(1568,1153054011731746992),(1569,1067447680156934276),(1570,314474553190408551085203972127),(1571,1148548762367180966),(1572,9371963921168879042662),(1573,12214255657),(1574,633898146528692003997742284960),(1575,12214280233),(1576,16107044905),(1577,1966121),(1578,1040432131183132807),(1579,9445818439364506919072),(1580,8855256897381701705751),(1581,7674638256169192398983),(1582,14093884496542821785631),(1583,981889732597473426),(1584,633902378470221580884208165026),(1585,1107986125795221654),(1586,626473528607483721824894992534),(1587,1040435979809603759),(1588,12885426217),(1589,1040435979809628310),(1590,105565330546729),(1591,8191178623676855869590),(1592,1148524020133961878),(1593,14130737436900431904790),(1594,38388006850641155605127190),(1595,77077913385045457242562722),(1596,532369531816794499237045960839),(1597,954848893111279751),(1598,12544348967910376710164),(1599,1335337),(1600,12080021545),(1601,9335106449725394895010),(1602,12544348966810663952413),(1603,9334876759545986842757),(1604,9445881518900173586611),(1605,98967322034233),(1606,9297978754048064987190),(1607,633902378211998707192077582498),(1608,9297978755151536250903),(1609,5192928282312435154891671529078943),(1610,8523776056),(1611,11275640973),(1612,16107601972),(1613,17047617662),(1614,131953609973814),(1615,16107618358),(1616,16913399932),(1617,1540282755446382614),(1618,16107864148),(1619,16108011621),(1620,2064501),(1621,1474677),(1622,77077913385045456571408520),(1623,7919296565),(1624,2576158201926000370838845119717398),(1625,6752319063033396625460),(1626,129208119910569),(1627,5192923331761462141452026243301538),(1628,9445881489758954578080),(1629,633896029395852146353091379345),(1630,9445602261084499468448),(1631,1098981675319574661),(1632,633901773306150846784882360480),(1633,66497856811271777246486676),(1634,66497856869820221669744788),(1635,12986944727638752886815),(1636,131957301944485),(1637,314471832406347149468475039769),(1638,945889557857517472536567668758),(1639,8633945523490613641361),(1640,64079746868077093224218708),(1641,84626873552491430371459077),(1642,633902378470239620021729198242),(1643,14228045880),(1644,968373436358566035),(1645,314474553264218049228617269280),(1646,93696104730989123407626259),(1647,968380035039142047),(1648,97318054699140),(1649,124825059254943575884357657),(1650,869299739899117598),(1651,2576153251072795879983591515750420),(1652,56830784658962431575218962821877538838),(1653,9445872510600199241915),(1654,1148557007630377119),(1655,887303695062114436),(1656,1884201),(1657,5192923331761572821935160869372066),(1658,77380587633871627382005948),(1659,981897982156210240),(1660,1144034165945630846),(1661,7674638256169058181253),(1662,9408979023552426025150),(1663,435807185773826451725500874887),(1664,7121289989798958989471),(1665,76774722469722402436710526),(1666,47834460594231),(1667,12987070831176964505632),(1668,117268165960611931365933084),(1669,93090424349583742737989661),(1670,9408979022453853921468),(1671,761196308224721044),(1672,869298644079050780),(1673,1139516820879220884),(1674,9445881516150924902576),(1675,9445881522748330090677),(1676,1139516820879220900),(1677,9445881489759759950000),(1678,9482446177196128600118),(1679,1720444884563615838),(1680,1157565308946219072),(1681,1157494381789184064),(1682,134702322122836),(1683,130857387704535),(1684,1148550411634622679),(1685,1085476375001964680),(1686,108312969494662),(1687,1153060607123431581),(1688,119860593524836),(1689,968378385771700374),(1690,76170185763930494244798588),(1691,9408924972110090526889),(1692,9371815281487770419216),(1693,767558489734897463723427094553),(1694,1080983771162443888),(1695,9445881518349948297423),(1696,63777513414681),(1697,47834460594201),(1698,9445602263833748308127),(1699,9408924972110560551080),(1700,61964717119179488180207756),(1701,9408979023553500029150),(1702,631423777865834847792350462114),(1703,959372835784401053),(1704,15237582629114894598206),(1705,77077913344508114605703313),(1706,633901773896676373714697683121),(1707,1153027620096835647),(1708,114852565098911131977351237),(1709,1032479776197398133500996657234),(1710,1585320401323024416),(1711,720660063086346385),(1712,9076883578782177681577),(1713,9445872508950126370961),(1714,314474553190431072933779046432),(1715,314474553190431071832119705631),(1716,1130538762374013094),(1717,5192928282312693409309253218615455),(1718,1153060607526084765),(1719,1148536114761867423),(1720,12986944727638081798161),(1721,12986944723789791100945),(1722,12987070831177568362525),(1723,8892384591956164354210),(1724,134153036538019),(1725,66800973678358627643179140),(1726,9224480056518964297906),(1727,9445602263833278390417),(1728,74357461301979076122427542),(1729,9297978721614351212598),(1730,959366236432547868),(1731,77379074744117759553290256),(1732,9445818456959444811936),(1733,604181237950603219490953248902),(1734,74357461319984127709347974),(1735,13023923784178958221332),(1736,287231409033736142291944603668),(1737,8389058613),(1738,5192923331759285186911614091829302),(1739,314473646569911886701293961248),(1740,9445881522748665798861),(1741,10330568524683177787400),(1742,7895918079571503816727),(1743,1144046262788169902),(1744,9445872506202622533789),(1745,131957436235919),(1746,96716463916146683206115345),(1747,9076653868811560542377),(1748,292183169117068167447486652445),(1749,76472417272894936165326889),(1750,37782658488101757654376473),(1751,7785472056),(1752,9408979015306088816830),(1753,981886983952621719),(1754,15436415016),(1755,5704712247),(1756,1468229559052197894),(1757,12986944728738130567197),(1758,9002857884217955819673),(1759,77078245471472032650027186),(1760,77078356151936474907336882),(1761,16107503656),(1762,12618104422856248459286),(1763,76473450475217251263070368),(1764,9445872508950931742893),(1765,12618126954048994861078),(1766,292183169190877664491052728342),(1767,8389066807),(1768,855784546259615879),(1769,824251651548455047),(1770,309520072249205632218578780192),(1771,139649252048997),(1772,9408979019154983493822),(1773,2576153251072795848445747727147028),(1774,1022576860345925811727336153143),(1775,7785160759),(1776,547214534204872797077285543958),(1777,12617996332616766644255),(1778,9408839397120100843670),(1779,1085473624411127972),(1780,20771581045703950444968154482511970326),(1781,77378373754334914192621728),(1782,959375034069352613),(1783,8389140535),(1784,1108016365720846543),(1785,140203236540623),(1786,309521886338924840860489351197),(1787,9445881521099398504670),(1788,64878971199543),(1789,5704785975),(1790,6973648475517619568776),(1791,9445881516150522241214),(1792,9076667379610442653865),(1793,292183169117068167448493293599),(1794,5192923331761572848959509426045100),(1795,77380587633871626241056925),(1796,9076622340864785719431),(1797,9408979024102047621308),(1798,7121204408210355830932),(1799,9334876759545986883717),(1800,9445881516149314142367),(1801,9335178530960543547549),(1802,1144031963700273247),(1803,93696104730988573517668377),(1804,106390084249006641368277023),(1805,792726454291079303),(1806,529893651406141811864989008023),(1807,17047142519),(1808,9039706321523815121043),(1809,1108012517094137991),(1810,792728653515522181),(1811,9445602264933595340953),(1812,815244452427899013),(1813,14362787959),(1814,77078245480481981489201327),(1815,115465033918165533218758687),(1816,815248301188522150),(1817,67705712652168438530211936),(1818,1107989974488637606),(1819,96768366002329),(1820,711654512695975969),(1821,631425591254564274683914879148),(1822,77380144799411770892746909),(1823,869295344537821334),(1824,9408879915220948369577),(1825,8634089656273022886021),(1826,1022438075987951764),(1827,824255500174696583),(1828,15436529718),(1829,9076870067982288863382),(1830,761191909103435792),(1831,232759024658426834214059188244),(1832,232759024658426834214059221017),(1833,1008926177124515936),(1834,1153060609002946765),(1835,262470492037476332790507159556),(1836,604171565363247490315808981016),(1837,126454038568984),(1838,9408978994412616089624),(1839,77378373754336014173970577),(1840,5829855727764107403288),(1841,6235684124330732601368),(1842,69821960097858387293913112),(1843,96768366002309),(1844,17047535735),(1845,954848886466486293),(1846,71939720383737310022566057),(1847,968389931113570457),(1848,2393557092255555536847345260109844),(1849,1040455773166313607),(1850,119687567288493311217205314),(1851,8117526774614708363397),(1852,855784545655709849),(1853,9076766458802244731033),(1854,1058446528014901380),(1855,15975132583156976353288),(1856,20771479616327491572077834781940203566),(1857,129659360427713059084247062),(1858,9445881521099197178046),(1859,103367843486942513972305945),(1860,56830784658962431575191940673216651286),(1861,5903665252851260653701),(1862,103367511432038389123571731),(1863,1058445428503257222),(1864,15100870713),(1865,1058452026109927454),(1866,15771549752),(1867,2576168112700459921436118094372889),(1868,38386863053418398090657824),(1869,1144043504478707799),(1870,64877964566583),(1871,1058445975909990465),(1872,129204831027265),(1873,1107989974220185766),(1874,1925350),(1875,815244452427931781),(1876,1108020211259728038),(1877,96717644530288698027540505),(1878,8670676863907626270852),(1879,135802303979684),(1880,14020097521899197530172),(1881,2576158206762072593187684531757081),(1882,96768366002213),(1883,12987079838376689066064),(1884,129202817728576),(1886,69826773442585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277a75dc6d3108d 0x280c6948ebf830a 0x18e42ef87771d76 0x1b4c3918373082a) (w 0x4d45e34ebb941a 0x27b25e3c50d062a 0x18d431b8ebb1386 0x3ae44548a0d0602)) (q (w 0xc0431a86370d22 0xdcc74a4ebb941a 0x3ae43b08a130dda 0x22a45068ebb141e) (w 0xc0431a86370d22 0x59c29248a9941a 0x4543c541678976 0x18944fc4e95821a))) (q (q (w 0x349c50148a99152 0x2eae2bc8baa9d73 0x45c01d80391d11 0x3a2627c85f88073) (w 0x1ee20b7c37b02dd 0x10f21bdc22f0f3e 0x13fc25247b987ee 0x18d431b89c2894b)) (q (w 0x15ee2bd89ed0602 0x3a2a4e1c0f51a1d 0x1f405c49ed80ea 0x47c528891e9d17) (w 0x15d46b8491f8b6e 0x3aee09087829ae3 0x3ab645480f31d59 0x9ea5e2c3151789)))) (q (q (q (w 0x349c75f427b849a 0x252c30b86231406 0x3afe36b86390c6e 0x3afc752ccb51d49) (w 0xd2a750c6d71d42 0x2fc00f803f098a 0x145428b8b510d7a 0x2a1c2528a3914b2)) (q (w 0x1784536882b1052 0x284c38885710b6a 0x135c3b78769141e 0x189c50686930d22) (w 0x18d431586370c52 0x15ec36b8301136a 0x22a21a5c4ff0de2 0x2ba44c044a59386))) (q (q (w 0x22a41808ead1c8e 0x85425289671a1e 0x22a44ef834b1296 0x3a4a252cea11332) (w 0x283c5098d0f1452 0x1dbc3b489811d1e 0x280c3488cb5151e 0x27e4312861d141a)) (q (w 0x252c18086350c6e 0x266445489df0696 0xbc126462b9d42 0x204140428d851a) (w 0x252c180828d136b 0x23c2146c8a90696 0x5a40ec820b0466 0x2da4543882b1152))))) (q (q (q (q (w 0x15ec27f88cd12ce 0x277c252862b051a 0x252c0408ea11332 0x266445489df0696) (w 0x188c75c42339d42 0x22a2146c6390c6e 0x2662119c2330a86 0xd2e4a58ebf0696)) (q (w 0xa041228e7d1d3d 0x8cc36b88a90602 0x259c040834b0de2 0x12961a588a901ca) (w 0x1dbc2db8a6d141d 0x1a4c34888f109ae 0x18943f48a0d024a 0x18d431b89f9048a))) (q (q (w 0xa0437881070af6 0x12944cc827f009a 0x8cc180834b1152 0x2ae474d8528894b) (w 0x2eb43ed846316ba 0x9ac1af8309068a 0x12944b38ea51302 0x18dc13f824f009a)) (q (w 0x15ec18086390522 0x13fc3788233020e 0x22a41a580810696 0x399c693826a8697) (w 0x4c4094894b0fd2 0xd2c4ef828d0266 0x18e414886370466 0x22a2094c8a90602)))) (q (q (q (w 0x4a609489cf0a92 0x75c02582c504d1 0x12e10488750816 0x4c63b685991049) (w 0x2a52025c5cf0095 0x8ce2df8525098a 0xa3624284f70a99 0x1d6a148c5cf1aa5)) (q (w 0x147a162c40b0ece 0x31c445e43018816 0x4121a5c8d31176 0x12966898d19005e) (w 0x15ee1dd87711839 0x7bc0f1816f0181 0x1e2c030810b0616 0xe424587b10f36))) (q (q (w 0x366c17984a308ae 0x1b5c28b85191496 0x28ac27f84db0986 0x36c201cc6f1022e) (w 0x1c3c3a240c187fe 0x25ec68989fc8217 0x130c00e87f682df 0x28ac179852b02a6)) (q (w 0x13fc28b85190946 0x1c243828a08803b 0x2d34474415386ae 0x54c11b8b5685e7) (w 0x3312251c129061a 0xee466244c38786 0x170c61844db81ea 0x18d607a8afe8c57)))))) (q (q (q (q (q (w 0x10fa179c2f312f1 0x22ba31bc3bb0ee2 0x18e644988ad1cba 0xd5226dc21509b5) (w 0x4a4632478b87f2 0x1ec613286148f37 0xfbc1fa82370529 0x1fa6094835506ae)) (q (w 0x20fa3fbc30d1631 0x18da318c6330c62 0x1c143c546338442 0x2096382835a8f17) (w 0x2edc66a83f9120d 0x2c0a454c1290e0a 0x233609483f9120e 0x16644644825904a))) (q (q (w 0x13543af48f193ce 0x1dbc4c8494b83ae 0xfe467e49678eda 0x8dc1a949818e0a) (w 0xfe43ac49998472 0x4bc42849c38e0a 0x94c3fc87b6939f 0x1ede097882684a7)) (q (w 0x20fa179c2f31141 0x19b46a547438e86 0x46c66e47f98e02 0x2002185c30b0e86) (w 0x2fa421c4743803e 0x28c241fc1290442 0x4a414a49df8252 0x28609480a0852b)))) (q (q (q (w 0x24b21f8c12907e1 0x4a4460492d8252 0x27e60948b7e9183 0xed2409c1291025) (w 0x4a41d843b58252 0x2076094881c8763 0x3012501c12917e9 0x4a46034a0d8252)) (q (w 0x284e0948c4c941f 0x2c0a518c1291569 0x4a40a24a6d8252 0x2ad60948c82828b) (w 0x324a581c1291685 0x4a42084b438252 0x2dfe0948c608823 0x2f425abc12916ad))) (q (q (w 0x4a44de4bad8252 0x2f460948cac937b 0x3302005c1290015 0x4a465d4be98252) (w 0x2bbe0948aee97eb 0x42602c129199d 0x4a400a40118252 0x26ae09489aa802b)) (q (w 0x26da24ec1290939 0x4a440c49b78252 0x301e0948cb69033 0x26fa626c1291a99) (w 0x4a417349bf8252 0x2ff60948bfc85cf 0x2c5a630c1291aed 0x4a461f4b178252))))) (q (q (q (q (w 0x31960948c76987f 0x2daa63bc1291b8d 0x4a42374b6b8252 0xea609483a888df) (w 0x33ca541c1291505 0x4a466a4c838252 0x32b60948e429927 0x38ea04fc129013d)) (q (w 0x4a47364cb58252 0x2e460948b90996f 0x2d82459c1291165 0x3044b141298252) (w 0x30646d895512da 0x273a5b0c1f70bd5 0x49441349cf824e 0x2284108888a9977))) (q (q (w 0x1dcc5094a6794ce 0x257c17989f29983 0x333e005889a85e7 0x1f1a66ac13b06a1) (w 0x197c55c4cdd87aa 0x1e1e3c38d0899e7 0x33f636b857f0e5d 0x1b9c684cd7917d1)) (q (w 0x544224d4b8776 0x544134d4d8016 0x5400888489aa7 0xc347204d778016) (w 0x371e333881c9b63 0x27ba71dc2fb0f71 0x1a5a720c76b0ed2 0x2af2721c4f70caa)))) (q (q (q (w 0x25a272ec3b90436 0x512570c8db15c2 0x315e3b982fb18ae 0x277a6e3cdc7086d) (w 0x39b621e843f076e 0xbb440e89df0871 0x333a736ce6d05c2 0x277a667c0150022)) (q (w 0x39f621c843f05da 0x3a3e1f88a370869 0x234c120830f040e 0x33c06c832f0666) (w 0xc3c51b4e939266 0x35e41978333125a 0x28da496c6e70776 0x30fc5684e9b875e))) (q (q (w 0x2c00a88069d3f 0x3a964ef8dea9d43 0x1d9473e83bf075e 0x35e43b28e9e9d5b) (w 0x194274fc6e70776 0x12c40b08e9f163e 0x24b46bc8d0d1cfa 0x1d9437383bb14d6)) (q (w 0x3afe1108eac9d73 0x3812558c20b1561 0x21dc51b8aef0e3a 0xeec31b8abd05c2) (w 0xfbc51b46378dce 0x32f2702c43f0872 0x38141d78ab5146e 0x3b062068c20997b))))))) (q (q (q (q (q (q (w 0x2dfc3df4ec39606 0xc3c2074b7f8dce 0x1ac455b4ec58d82 0xd4c0dd8e1c956f) (w 0x4a414a83130712 0x446a94e1d8e0a 0x4d44044d538016 0x7ec4334ec78276)) (q (w 0x8e411a83349d93 0x22ac06e89689d97 0x222407088929d9b 0x3744514ecf9706) (w 0x38b2769c9611da3 0x2252716c701081a 0x29a276ac37306c6 0x39b2761c7611d86))) (q (q (w 0x9fa76bc76b0436 0x1dac7364ed985fa 0x369e5368da69db7 0x3b7611b8bc906ad) (w 0x102453683b115a9 0x3b8612d8b189dbf 0x39f41d683bd1d49 0x4bc57243ad8ed6)) (q (w 0xb94178829495cb 0xe408b801c9d4b 0x2d5201cc6f10dae 0x80c46f4ee38226) (w 0x5cc14a4ee59562 0xed40d781a90116 0x1c144cc83ac9dcf 0x84446e4ee987f2)))) (q (q (q (w 0x24dc4c089389dd7 0x100414a4eed929e 0xf047024eef880e 0x3a6c3dc4ef18436) (w 0x18e631c88969d37 0x10dc17082ed1c39 0x134c2ee4e1d87f2 0x4a2779cb89176e)) (q (w 0x163467b412994da 0x1a641608b029deb 0x19242768e550e6e 0x176c67b4ef78dce) (w 0x199c34a4ef98baa 0x129c1d98b031d4a 0x1c6432487350e6e 0x13844384efb8dce))) (q (q (w 0x54008801690e3 0x2f6444a4efd8016 0x8dc58c890297b3 0x3f44254b198472) (w 0x154a77fc88901da 0xc3477045538e26 0x2afe1688abe9dc3 0x15723dbc7b71309)) (q (w 0xbc43484f01862a 0x447504f038cbe 0x35360088d4c9d43 0x31f2782c3ef0529) (w 0x28c0594c7d81b2 0x3c26186855c9e0f 0x3c2e2ae86cb1315 0x2992786c98b1091))))) (q (q (q (q (w 0x5cc7474f0f84ba 0xe61b380389d1f 0x9744c586cb06a5 0x6a2788c3f70e12) (w 0x10d41768f139d1e 0x12cc17c80949e2b 0xfc478981a7086a 0x3bac4bc4e8f9d1e)) (q (w 0x18de3b886369dd7 0x3c4e11a8d19125d 0x381266ac25b19a9 0x305c56e4e9b9d36) (w 0x53a60bc6e70776 0x3bc278bc05503b2 0x84474d4ef18ee2 0x1dcc72e4e9b8ee2))) (q (q (w 0x1a409581689cbb 0x3c6e17683f09e33 0x512713ce27087e 0x5161df83af146e) (w 0x3c1278ec25b165d 0x35e431b4f0587ea 0x1c246314f1f8dce 0x4d409d88509e43)) (q (w 0x3c362288f0c9e47 0x3c964fe8aff1191 0x9da73cceef1cf1 0x17e2793cb03057a) (w 0x2daa273c76d09ce 0x205414a4f298ee6 0x97472d48159dde 0x399c12682789e57)))) (q (q (q (w 0x2be657c8f0a9e5b 0x135c2f44f2f9cce 0x3cce630843a9e63 0x381450682e11405) (w 0x1cb279bc2151e6b 0x1cb6642857f074a 0x29b279cce1513e5 0x1c141a98277053e)) (q (w 0x231c06c88a09e77 0xd4416584ce9e7b 0x974785855d1492 0x22c406c888a899f) (w 0x3d060f08d669e7f 0xc345d087e90821 0x1e1e14d87869e87 0x363a7a2ce011039))) (q (q (w 0x363e27f8c1b0ae6 0x37f61208dfd1d5d 0x412793c32b1e4d 0x3d1e0618005025e) (w 0x12127a2c30d1e89 0x1fc76c4f4988ee 0x289456a8e8e9e97 0x198c3084ad58772)) (q (w 0xa5431d89a89d1f 0x38b43368d689353 0x292a6b4c2590e02 0x3d3627f8519174a) (w 0x3d3e2db81ed1b99 0x3b40b88e210665 0xb945384e218622 0x3d4608f8f4e94e3)))))) (q (q (q (q (q (w 0x1da417d8dc70eb5 0x139e2e684e69b8f 0x2de27a9c2730661 0x2d7400e4f55819e) (w 0x1f5c3ed8a870f5a 0x3d5e07a8ad48faf 0x18da67fc06519fd 0x86421a4f598442)) (q (w 0x3d6e09288448433 0x3d7603a8069104d 0x3d7e07a83b1065d 0x20826d4c6ff1b51) (w 0x1b44d04e7f9cfe 0x3d8623084849343 0xb043388d9f091a 0x97c54784710c26))) (q (q (w 0x11fc6b0467180da 0x90414a4d9f94be 0x3d8e199832f061e 0x1a1c3094f658762) (w 0x3d9e12f8a8f08e2 0x373267fc2ef19fd 0x19047404f6983ce 0x211407688ba8c83)) (q (w 0x161c2cb80149d03 0x3da62db8f689ed7 0x107a19fc041067d 0x35ac5a14f6d85ae) (w 0x3cd610d8f349ad7 0x1ce408280c30f35 0x3bc418687bf197e 0x241a7b7c3bb0956)))) (q (q (q (w 0x26472b4f139e26 0x6dc02d805702da 0x1ebc3da814f036a 0x89c410856d0afa) (w 0x1bfc1f385c11456 0x15e08b833b0002 0x16e33382e51881 0x333a04cc1ef16f1)) (q (w 0x32ea0b6c5850b2a 0x1954309456d8256 0x1eb454e801c8afb 0x763e587d11472) (w 0x3d6a65dc117047e 0x4944184e578256 0x2ffc2264f5b8256 0x3dce10189ec9ee3))) (q (q (w 0x3dd609a813b104d 0x3dde12e8a4914c9 0x71e78a81c70351 0x2e6278ac2b50509) (w 0x13fc38886bd0cf2 0x296441585e10ae2 0x13fc28b880f150e 0x38d233cc5b50ae2)) (q (w 0xd6a5ccca370856 0x82c3dc4f79880e 0x145c54485e08f73 0x3df627686989ef7) (w 0x205c0d987dd14a9 0x13fc28b8bed16f2 0x6ce08980dd0dc6 0x32ea52ac11716f1))))) (q (q (q (q (w 0xeb265dc0dd0dc6 0x280c73e43ad8436 0x854501843e9cfb 0x39f610a8e7c9eff) (w 0x39f41fe82e10879 0x8d411b82789cfb 0x39f610a8e7c9f03 0xd1415a82990509)) (q (w 0xa66231857c850b 0xad6572842b1c8d 0x29941898be51491 0xc8c1cb822c8afb) (w 0x268c515422d8642 0xe5e5cc827e8647 0x2eda1e7c3cf19b9 0x268e380866d081a))) (q (q (w 0xebc5ccc3f11bd5 0x2f961058e27077e 0xa520c8c1950321 0xd6c36583131d1e) (w 0x10da0cac7091dde 0x337617d864b1e0a 0x37ae65e87191c39 0x3e0e2b981f316f1)) (q (w 0x35327c2c7a702a1 0x3bd27c3c5d50bb6 0x31cc48945a18b42 0x244e2da86ff023e) (w 0x10f434b82cb1569 0x17840ec84d7087e 0x3c6c21c4c739b22 0x385410389f91deb)))) (q (q (q (w 0x3bd421f4f1b9266 0x51610881451deb 0x14a277ac2111de9 0x134c5c44b7b96f6) (w 0x2d3a5c4c7190eae 0x42c39c4b4f83fa 0x89c5ae856310c2 0x17a085c6f71456)) (q (w 0x39fc515405f83fa 0x10f41d78c0483fb 0x89e1fb820d17ea 0x44c2e081db0335) (w 0xf9c1914e7f8dee 0x39fc46c4f898b82 0x3e367c188d29f17 0x277a7c7c6610c25))) (q (q (w 0x1c6c39c4f918c96 0xa522d0c5a119ee 0xa9c05b4f939846 0x3e5e30185189f2b) (w 0x206c3ca8a871636 0x13fc08b8a2b1042 0x243a7ccc0dd0dc6 0x192c536490f80fe)) (q (w 0xefc1264f9b8a3e 0x93c21b82791cce 0x13fc1918b7b079a 0x10dc32583f09f3b) (w 0x7645d34f9f8e6e 0xe2c1e686090872 0x741908343068a 0x45c184835d0fae)))))))) (q (q (q (q (q (q (q (w 0x2a8a7d0c0dd0dc6 0x1a5a7d1c51f1f22 0x47c7c44fa58cc2 0x85407a83389f13) (w 0x3e261848f888673 0x1fca035c06b02d1 0x13740b3867b0b7a 0x28e452c882b0bc2)) (q (w 0x2fb44078a87007e 0x13fc0708b69179a 0x59e2da86f70dc6 0xe5e384825d072d) (w 0x1a420b3c57302cd 0x319432f851f1f22 0x2f360408b1e8b7b 0x222a7d3cc271121))) (q (q (w 0x22541f8835f1f12 0x10fc63b843d077e 0x2c527d4c88f0de2 0x135c5914fab86be) (w 0x41c1e68f0510b2 0x399418a855d06a6 0x3eac44a870904ba 0xbec7d481d9111e)) (q (w 0x3e261af8f8890b3 0x198c55a8cdd112a 0x22845338ab31882 0x1bc417d8fa910b2) (w 0x1bc47c44859911e 0x3e9c42c8af69f13 0x16f457b4859914a 0x223c4528859115e)))) (q (q (q (w 0x22dc2cc894290b3 0x2aca478c8f10c4e 0x23ac4f383f10c96 0x3eb631389e69f53) (w 0xdb40c04faf9286 0x10fc1108fae9f63 0x31fe63f88fa9f67 0x370a7dacfb11629)) (q (w 0x3e244bc4dc398a6 0x18a44674fb794ce 0x2aa446e4fb9916e 0x97471b4fbb9176) (w 0x2c541af8fba9f7b 0x3ef47db84ff0b6a 0x2f94598843f0442 0x3cb27dbc2fb1f02))) (q (q (w 0x3edc1df83af1722 0x327a7dbc31905f6 0xc4c5324fbf9c0a 0x9fc51b84291f83) (w 0x3efc10a8fbb04ba 0x16d427f8b0f17ca 0x3eee58a835f0102 0x23cc7dfc62511d5)) (q (w 0x3f0e0408b0f17ca 0x38147e18f89193d 0x279a7e1c081161e 0x8847e2c9ef0c4a) (w 0x3ed47db8fbb1f86 0x28dc13f4fb790b2 0x3f0e0408fbb961e 0xefc1d78fc79722))))) (q (q (q (q (w 0x3ed642c8fb51f6e 0x27a27dbcfb11441 0x3cdc11088cb1552 0x17047c4897d197a) (w 0x24847db8be511da 0x216437884ff1f6a 0x375e6eb89fe9f6b 0x370c63f8fb78b7a)) (q (w 0x3f2e31389fe9f93 0x3e726ecc66d1bb1 0x47c2db835f0612 0x3ef447b89f3130e) (w 0x10fc2de8be50442 0xc6437882fb1f02 0x14942318f0a9f3b 0x2bac51c810718b2))) (q (q (w 0x15cc5b485b7101e 0x13fc46788f301c2 0x16dc5544fcd8de2 0x189447588c91f9f) (w 0x8847e284ff1f9a 0x2f9464d8e7d1d5a 0xc2408f83229f9b 0x3afc4f74fd186be)) (q (w 0x3e747e64ebf942e 0x2c3e0408b0e9f3b 0x38da7e6c66d0c21 0xefc1d78a371722) (w 0x3f245878f9d1c6f 0x23b47e789e89f3b 0x3ab45f288cb0442 0x248467889471cfa)))) (q (q (q (w 0x21647da8f9d1412 0x189c49a485989fe 0x1d0a7dac9611f3b 0x29643a58c19098a) (w 0x20a401f80bf150e 0x17945bb8d911056 0x1bc427f85b51b9a 0xf347d980bf8dae)) (q (w 0x7646308563086e 0x1b9c6848293183a 0x56c7d38c7f1f6a 0x18a4455474390b2) (w 0x33c6894c199122 0x3ece0c0870c9a13 0x3ed23a1c7431b85 0x1d0e42c87430776))) (q (q (w 0x3ef42b98da912a5 0x10fc46d88b91612 0x13fc4498be51662 0x3bfc60b4b0985f6) (w 0x56c05f85630ae6 0x1c742c28adc9f9f 0x198433182951862 0x13dc4918c411646)) (q (w 0x7645478fcf1142 0xbec21b83cd157a 0x158c0b18c169247 0xcca0b1c1d9017e) (w 0x914187885101d6 0x2a3c52f82810826 0x2f947de81630102 0x10dc1e689230c66)))))) (q (q (q (q (q (w 0x56c58486e7157a 0x1d0c17d874110b2 0x58e3a182fb1f02 0x36a46c88d091305) (w 0x23cc467857303c2 0x33c0b7492389fe 0x7846d48d911613 0x189447588c90ae6)) (q (w 0x1c8c27f85b51246 0xce47e289238dae 0x326457b8f5917ca 0x3f3e587888e9a13) (w 0x3f3c42c81631a11 0x3f0c44941638e86 0xefc1d783bb1722 0x58e42c874302c6))) (q (q (w 0x78417d8d57017d 0x27a447689230ae6 0x33c44a38f5917ca 0x258c19c83bb1196) (w 0x56c0b188a51242 0x33c44a3416390b2 0x2fc23a1cfc90673 0x47c14a8aeb061e)) (q (w 0x2c7c52f85b70ae6 0x20437389f3130e 0x234c47b82211f7a 0x16f4598843f12da) (w 0x326a491cbe505f6 0x248e4918c991d72 0x3a7c5f8cca713e9 0x248a684ca0912c6)))) (q (q (q (w 0x1d0c7e78d091c6e 0x1c8c42c81630c72 0x21667d8870c82c7 0x248e36b86f11f65) (w 0x34264a386291409 0x38de0b1876f1b85 0x3ae60b1876f15ed 0x2047d58397193d)) (q (w 0x41c26743978ede 0x1dbc1cb8c989eb3 0x3ef63128808872f 0x19c40758fc39076) (w 0x3eea338ccbf0666 0x2c7c338830f1722 0x3ae41cb86e70102 0x58c3b2876f0a26))) (q (q (w 0x224a1cbce371f9e 0x22bc450888902ce 0x9fc040815b1156 0xebc1e083bb1722) (w 0x2fc41cb83bf0862 0x1d943b8876f1c6e 0x189c4fb416382c6 0x25fc48989ea82cf)) (q (w 0x10fc12e8a110442 0x18bc17d8b2f0b7a 0x24945f288ef0102 0x282c31289f6872f) (w 0x59c4a483970ce3 0x58c50088a709fe 0xe5c3b78670872f 0x59c4a4439782c6))))) (q (q (q (q (w 0xefc1d78fc702cf 0x58c50088a7072e 0x3644584896082c7 0x279c2b98aa91b52) (w 0x88447585c11192 0xbec598843f03b2 0x2f9436b872309fe 0x8f4546439793f6)) (q (w 0x3eec14080e1049e 0xfcc040896112f6 0x27fc4648c3f07f2 0xbec5988437079a) (w 0x25147e7839713f6 0x1dbc4fd43979146 0x188c310861d072e 0xf04464439782c6))) (q (q (w 0x2da45448c7287e7 0x1b5c27f85b50ae6 0x31044f3467181c2 0x244e0408fbb058e) (w 0x19c66308671128a 0x23cc12a8f89143d 0x25340408be51f76 0x19c61d78ab50ce2)) (q (w 0x19c44f5cb0f11f5 0xe5c30288a307e6 0x58c30e86210c46 0x8f432e897a8ce3) (w 0x2047dd828104aa 0x13fc5b488170f2a 0x251448980e10c3a 0x197630e862318c2)))) (q (q (q (w 0x9542db8c5915d5 0x3afc7dd88f30ae6 0x19744a6808117ca 0x188431183af156a) (w 0x228c1f989eb01c2 0x187431183970ce2 0xe5c1dd896102c6 0x34721f9c1630c3a)) (q (w 0x28847dd835f04aa 0x24ac4b48081156a 0xfcc3b7894d1156 0xebc1dd86230c42) (w 0x58c37d8723072e 0x12ac7828a6482c7 0x37621cbc30d04ba 0xfce55a83bf13be))) (q (q (w 0x1c241ad82631f25 0x19c62558f048cbb 0x110e222844314e5 0x23c2489c3751629) (w 0x3cca04cc5630132 0x33741184a1f87e2 0x52c0a689531b9a 0x3b3449a870d06ce)) (q (w 0x1bc40a484ff01ba 0x1bc441a414d8dae 0x8c46c848358dae 0x10fc4a981d919ba) (w 0x25a417d8b1506ce 0x13fc0a68835126a 0x156c1c4414d8dae 0xc1c6308ea10e3a))))))) (q (q (q (q (q (q (w 0x12145d1843b08d6 0x192422986031e0a 0x1cec6c485190c96 0x76402a8795150e) (w 0x7f4410881b0ac6 0x13fc6518aeb0336 0x13dc06e836f0dae 0x3e6449b861d128e)) (q (w 0x200429241fd8de2 0x3a8440784b91472 0x13fc2b185950a2e 0xc1e3248ea08463) (w 0x64118873b09ce 0x5f40ca8265100e 0x1c74189838902f6 0xfdc21d8c6105ea))) (q (q (w 0x43408988d90422 0x24dc0fe8107022a 0x250c30e8f99128e 0x244c36b86f1128a) (w 0x310200cc0dd0886 0x180c4bc8ba30e9e 0x10ec28c8cdd079a 0x1e5454388610e76)) (q (w 0x206c5ae856303b2 0x328c575819b1042 0x3741b786d709fe 0x4363788f9905f6) (w 0x10ec27b8b2307e1 0x3bac4bc88dd022b 0xfdc474417d85f6 0x5f466e84371566)))) (q (q (q (w 0xbec0868113032b 0x10ea086c6f11f32 0x3e247278fa903b2 0xdbc5598cdd12f6) (w 0x4344f382fb01ba 0x39fc47940198032 0x4367788e9b119e 0x260c0fecf9913f5)) (q (w 0x644a689ef021a 0x244c378836f01ba 0x10ec1c281a88033 0x4360678b830436) (w 0x10ec1e68c0b0645 0x21840868e4f03b2 0x328c14a816d16ba 0xd9c08b86630cc2))) (q (q (w 0x195430e895312c6 0x31044b08b2319ba 0x257c17d84f71566 0x53400c893512d2) (w 0x3eca00cc9130de2 0x158c05f410d8dae 0x328a05fc3cd182e 0x1f3c59c8e8f0eba)) (q (w 0xfc43a4841310be 0x1aec361870f0e3a 0x36442b18add1b92 0x1bc427f80bf019e) (w 0x2af40ec87410dae 0xbec21b8671079a 0xd9c08b8cb0817f 0x19c405f861d12f6))))) (q (q (q (q (w 0x248c17d8437079a 0x27ea05fc6f10246 0x14c4c18397194e 0x4c205fc0bf129a) (w 0x22dc478821b1986 0x48e4a180cf01b2 0x1cec235871b060d 0x158c229828d15ba)) (q (w 0x366c575851900aa 0x208440d87af150e 0x148c28981171946 0x4c636b814909fe) (w 0x15ec1088f8b11e1 0x48c09889371426 0x25144a1861d128e 0x244c00c80bf0302))) (q (q (w 0x3a3c62089e88263 0xc3c14a87cf0596 0xcbc19982410d96 0x10dc37380cf156e) (w 0x44c775414d85f6 0x390c0854231822e 0x5340cd836712f2 0x1b9c36b86f10c3a)) (q (w 0x10dc338823103b2 0x2322085cabd05f6 0x25ec72e83671ca2 0x764338810b13ce) (w 0x4c417d8abd086e 0x42e4898019017e 0x15c2b18f6f1305 0x233c08980d915d6)))) (q (q (q (w 0x86c0ec88f31106 0x27bc31b8ef50446 0x2fc0858a0b129a 0x52428980190dce) (w 0x3e0200cc9130dae 0x23ec495805785f6 0x3b4a00cc9130032 0x20d44a940bf8292)) (q (w 0xdbc26789628217 0x42a098c107162a 0xdbc64c410b80a6 0x76409886f10336) (w 0x248c05f810b197a 0x189431086750e82 0x327c1cb89f4817f 0x188433a80bf128a))) (q (q (w 0x189448e80530c4a 0xce200cc9130032 0x23ec4a28fb70c3a 0x258c2de896c817f) (w 0x261c2de897c8217 0x7647388ce48263 0x3e640988cbd086e 0x1874085836f01ba)) (q (w 0xfb20cdc2fb0de2 0xc24727832303b2 0x25847698367022e 0x66c4ff8deb12f6) (w 0xbec37881490a46 0x393c3d283228337 0x19c44c38367022e 0x3a7c21b81d9079a)))))) (q (q (q (q (q (w 0x1bc40cd86e7157a 0x2fc17d8f8105f6 0x7f637881fc8337 0x25a45358de11259) (w 0x37ac4c1811703fa 0x66c4a6892b142e 0x1b5c37881490a46 0x327c6f58c9a8337)) (q (w 0x148c029894503fb 0x66c31286750292 0x640cd8625123a 0x84450740199226) (w 0x5b20cdc94311b2 0x8446208d890cc2 0x2ba44b188db12be 0x1704489819b05f6))) (q (q (w 0x187400c85ab0b6a 0x248c17d819482db 0x16d42e0891302da 0x84408a416d8032) (w 0x25144f388eb05f6 0x17e404c886c822b 0x48c27b849d0422 0x26636b894311b2)) (q (w 0x28ec185833f1001 0xf343d385fd08ae 0x10dc5258f4d174e 0xbec0a68abd03b2) (w 0xd9c08b80010132 0x1b5c37884ff0676 0x16fc2da85c10b56 0x19c421b40998c3a)))) (q (q (q (w 0x26449182fb02fa 0x1704489811502da 0x23ca04cc0190b6a 0x2644a689ef1dea) (w 0x642da85c11226 0x279c74d88ea8133 0x18940298945193e 0x170448980990cea)) (q (w 0x266204cc0190b6a 0x20d447f411587ee 0x48c3738d788247 0x18747d040998132) (w 0x25443a189351dda 0x1bc439189491276 0x26400c85ab1226 0x14c0b1416d82c6))) (q (q (w 0x285c6f58c9e82fb 0xfdc5598f38832b 0x4c45688deb19ba 0x18940be819505f6) (w 0x640a485230c3a 0x66e0b681630132 0x32ec58d82850685 0x1b5c378801d0fae)) (q (w 0xcec000811706ce 0x382c3ac401d8612 0xd0c0d983cd0ac6 0x763eb801d0e32) (w 0x27fa0d9cad103f9 0x5f40fec97b1bd6 0x2640a485230336 0x24aa0b6c16d02c6))))) (q (q (q (q (w 0x187431289211bee 0x3744818117003a 0x23fc38c898106de 0x5b448589251266) (w 0x642d586d70de2 0x370a00ec1630132 0x3a4c7c640bf817e 0x13fc2918e151e36)) (q (w 0xa5438e8adc82db 0x2de459186630ac6 0x27cc0a684f71882 0x3a7c0ec8a0902da) (w 0x1b9c27f82fb157a 0x158c0ec8f54829b 0x285c5358ead125a 0x13fc1b38117029a))) (q (q (w 0x19c4098414d8dae 0x2fc0a681950366 0x524291861d0c4a 0x53674f89fe817f) (w 0x764067836714a9 0x3ab44968c9f0ac6 0x53464d8deb14d6 0x13fc29180bf128a)) (q (w 0x1b9c6bc86d70292 0x244c00c8099003a 0x198c620401982c6 0x2664b1895f003b) (w 0x2fe4bc801d12f9 0x9743318f0501c5 0xdbc4b189530e12 0x53612a8f2c81c7)))) (q (q (q (w 0x187402980e31629 0x25a47cc8c9e81c7 0x53431286f101c6 0x2fc574809881c7) (w 0x327a04cc5b50c3a 0x2644b480bf95d2 0x43451b814d01c6 0x25ea04cc6f10c4a)) (q (w 0x5b602980e3829a 0x5b20bece9b11b5 0x2ad404c8923146e 0x48c1dd83af077e) (w 0x326204cc3bb1226 0xe2085c61d0216 0x28e431887ad153a 0x8fc3e587d11476))) (q (q (w 0x1b5c37884ff0612 0xe40988c9e8073 0x28dc0a680010216 0x25a2085c61d0e86) (w 0x258c4af862100b6 0x25b445c83f31f06 0x45c0008039126a 0x1b5c27f833b06ce)) (q (w 0xeec1e08b83156a 0x199c4a6405b8716 0x1d0c49b86211152 0x28dc071412392a2) (w 0x2ad4085805b0246 0xebc1df838b1226 0x2641dd83c11706 0x240a02dc1630032))))))))) (q (q (q (q (q (q (q (q (w 0x24cc47f80391852 0x16c11c82371216 0xf041dd8b830132 0x58c48980190716) (w 0x58c41a8c988033 0x347201cc0190ede 0x370c495839700a6 0x58c3918625194e)) (q (w 0x16e01c80190ede 0x2664fd862113e9 0x25146bc8c9f072e 0x1b9c489805b00a6) (w 0x643b781630072 0x255200cc0390776 0x6b201cc0191f56 0x7ac45e8dcd0ac6))) (q (q (w 0x41c1c289911552 0x1574532854b0b82 0xc4c015802f11be 0x3a94439824d1cf2) (w 0x51c13f8ed905e2 0x13fc30e899504ba 0x2044aa86f1120e 0x24e44c9805b9336)) (q (w 0x31a401c896f112e 0x18944c9410b8032 0x42e00c810b0247 0x2552098c46b1f1d) (w 0x42e0858019106a 0x3a941bf837d14c9 0xe44b78bcb04fe 0x24e448388970102)))) (q (q (q (w 0x18944cd810b18d2 0x20d400c861d132a 0x9fa01cc01912aa 0xe44c9410b84aa) (w 0x1bc47e840398032 0x58c5e8896e82c7 0x39541e68ef911be 0x37dc32f851f0b56)) (q (w 0xe44cf871912aa 0x31a449c88970102 0xd7c0d041638032 0x65630e899282db) (w 0x640b1819b932a 0x6863258f0282c7 0x16ac7cc896f1152 0x18744ca8df70cbe))) (q (q (w 0x31a449c89550de2 0x6401c899f0e32 0xe600c899302c6 0x1c0414a8b911f99) (w 0x6ce091899a82c7 0x121201cc0190072 0x184c3448aef0306 0x208c238825f151e)) (q (w 0x297c7b180f901d6 0x1b9c48388970102 0x13947d241839272 0x13b432486988447) (w 0x1c74752822319ee 0x126211fc9070e36 0x33dc2d080c31e8e 0x1c240988357197e))))) (q (q (q (q (w 0x25bc5e5830d0f7e 0x1b9c289818300a6 0x18744ca823f1dee 0xe448386271272) (w 0x11f452f41838032 0xb9465b8697047f 0x2c0c1d983c50cc6 0x24e401c89070306)) (q (w 0x6430e89950c4e 0x640d980191326 0x2ba402d896e8073 0x24e43128955112e) (w 0x2aa446f405b8c4e 0xed415288bd1cf2 0x25bc5e58a5f028e 0x225c574805b0102))) (q (q (w 0x26544b385b5106a 0x187449c899b1a46 0x1c8c27f86270c4a 0x644aa8039120e) (w 0x1c3202dc0191326 0x64634418386ca 0x3ac7b38822850b 0x20452f8f6301f2)) (q (w 0xa3649c8907112e 0x144c14681490a99 0x264c30e89950a46 0x32dc11f8692851b) (w 0x1cc41e2866305ca 0x26541468b030766 0x1b9c48389930c3a 0x1db4142893900b6)))) (q (q (q (w 0x640d980190072 0x197c3308cf88033 0x16e777865c8073 0x392a11fc64b0529) (w 0x5e42b042858e12 0x37c20bcc6b70d66 0x199c649428d8cc2 0xc2e1da83c9060f)) (q (w 0xa62191c1f1118d 0x16645564299849e 0x1c7408482948673 0x19bc5db433f8d86) (w 0x2cc15f830286ff 0x12a44d942bf8176 0xdfe5c4837e8793 0x3de21e4c3c90e69))) (q (q (w 0x6221f6c70904c6 0xb467744138ab6 0x110e2e88de48877 0x3b9222bc30d17b9) (w 0x4b472b446b8316 0x15ee3b18836899f 0x2d922cac6ed1529 0x83c14845a18da6)) (q (w 0x16fe10d8ee88523 0x4220b6c6d902d9 0x176440c41098e12 0x180e3838d808bfb) (w 0x128a318c4451001 0x1b545eb44a38e82 0x197611c8edc8c6f 0x3ca2330c3b11351)))))) (q (q (q (q (q (w 0x1da4590466f8436 0x1c3e3b08efa8d13 0x16f2398cecb1ec9 0x35e47b147438ed2) (w 0xc2e3b0830a8e9f 0x362a3aec6dd109d 0x15fc5c247958dd2 0x1eb637b8e2e8f4b)) (q (w 0x20fa3e7c4450fe5 0xc3476247d78ed6 0x1cb636f872c8fe7 0x1902400c20b1c4d) (w 0x1dbc66e46418c5a 0x104676584109033 0x3aca2b2c5050ac9 0xd84553483586c2))) (q (q (w 0x1bf637e8e96906f 0x37aa41fc6ff16f5 0x1bfc7a8484f8eca 0x38e14380e29153) (w 0x29a281c6e10a05 0x81c0e340a78d82 0x23c668f8bbc838f 0x2b32485ce1d1c09)) (q (w 0x1942489c6e7078e 0xa54256848314e2 0xaa41248d79061e 0x1b342908bcf000a) (w 0x167c19986c70e7a 0xf1c080832f0dce 0x24ee37883fa9247 0x33fa4d4c3bb1e3d)))) (q (q (q (w 0x84462b4a0f840a 0x29561038ad49497 0x512539c2151ead 0x1be441a41458ee2) (w 0x2a260898f68906b 0x2222071c2e101c5 0x2a362b1857315da 0x363a553c405180d)) (q (w 0x27a44fa88cb0dc2 0x2b3610188e2955b 0x8fa56acb030e79 0x8fe39c873b0e3a) (w 0x2bae27286690d2d 0x195e32c86570c61 0x36e4577c83908cd 0x268c553851e9613))) (q (q (w 0x2a8a4d1c7610e32 0x1e5c3d34b1b99ea 0x7e40ff88888f2f 0x224406c88b69643) (w 0x2dee10485f896cb 0x1faa5c1c0e11175 0x2e467558b8599c6 0x232a487c4fb121d)) (q (w 0x42a5d3c8a501b2 0x1efc1d98b031d4a 0x2c0c3a7410b8dce 0x236431388ea8f7f) (w 0x2f3e6788db4977b 0x2f464a1862313d1 0x2c525ebcc1f1121 0x25325f8c0190c2e))))) (q (q (q (q (w 0x27ba605c6210c46 0x282260fc9430c52 0x24da62bc9510c46 0x6845364c4b9896) (w 0x58a0d0c7610a3e 0x25b2639cea5098e 0x27141b588ff0342 0x68411d88989963)) (q (w 0x646588b148343 0x18745044cb197e2 0x18744b14cbb93fe 0x33760728cc392c2) (w 0x27a2658c0191962 0xf343a54ce5955e 0x184c365865506b6 0x14a423181070c2a))) (q (q (w 0x1c2451c8a5916a2 0x3dcc57c4cef8b6a 0x22e41b98893025a 0x33bc4148c1b0e1a) (w 0x1bc427f88ff12be 0x1bc457e825d0dae 0x1bc44e2870c99eb 0xe145324cf98dae)) (q (w 0xed475281ad0626 0xa74126802f0056 0x158c0a38a5f04fe 0x2ea42f280811172) (w 0xcb40f688291126 0x257c46d85b519de 0x97437884ff11fe 0x2fc46588cf919ea)))) (q (q (q (w 0x643788afd0032 0xe160728018805f 0xe142a58d431125 0x330a017c02f0032) (w 0x64378802f15fa 0xe161b98892805f 0x149258ec0811639 0x4ec4184cb18c0e)) (q (w 0x33e61b98ad899eb 0x2b9e19d8e0f15cd 0x27fc5738cf9115d 0x35da573cf090342) (w 0x1c3c64984d30ab2 0x1f043b08921136e 0x134c2ac8d3099ff 0x24744db870f1926))) (q (q (w 0x1d843e08cff0c3a 0x2b9c2fd8cbb1b82 0x1cc2269c6e7061a 0x261a2acca5f01ea) (w 0x1c3e37889ff1d3a 0x23746ca81ed1b21 0x1b5c386836312f2 0x6437884ff1346)) (q (w 0x1c643b08df70b56 0x8ec30849b7805e 0x1c044db8ae7846e 0xbc269870f0cbe) (w 0x26de378801917e2 0x2fc401784d30e1d 0x2a22387c6f10032 0x14c4bc88dd1b2a))))))) (q (q (q (q (q (q (w 0x33fe01786f109fe 0x2a3444a88a91115 0x6427f8cff1142 0x1b9c3df48a9805e) (w 0x1efc0408a5e8f7f 0x2fc44d188a9151b 0x1c643b080cf005e 0x1c3c32f870115ce)) (q (w 0x2fc401784d3136e 0x228a387c6f10032 0x377c72448a99cb6 0x1bc4269870f1347) (w 0xbc5f880190dae 0x222477f8afe89a7 0x383c093844c8e1f 0x184c11d8bff0e1e))) (q (q (w 0xdcc3a586550c22 0x14a45ae870d10c2 0x1bc427f85b51b1e 0x3c2408380190dae) (w 0x1c2412e8353079a 0x273a4dbcbf1061a 0x279c67c88a11c1e 0x6426986f1136e)) (q (w 0x26de0178bf11e12 0xdcc7a785730e1d 0x49c58a8f3d1e7e 0x4246b0804708a2) (w 0x2e843df810b1dde 0x33c6438aff1d96 0x9740838353136e 0x13fc1868f090e12)))) (q (q (q (w 0xbc3738bf10de2 0x3b540c240478032 0x2042ac470f8dae 0x1c3c58a83631176) (w 0x25e22acc6d71b1e 0x1b5c37885591bf2 0x134c01786e717e2 0x2a322acc0470032)) (q (w 0x1b9c5f8870f1d96 0x15640678019005e 0x18744644047808e 0x22a431a8aad0ab3) (w 0x6436b8d8f1a86 0x187479249b799ca 0x33c4548ba701b2 0x2bfc765810b0102))) (q (q (w 0x2fc439189b7019e 0x11c269802f0dce 0x6436b80471346 0x16146cf8c82808f) (w 0x2c8c19f8ef71862 0x1b9c44784f70262 0xc3453287090eda 0xbc0238d4304ba)) (q (w 0xa52017c01917e2 0x134e3738b0319d6 0x268e48e861d1241 0x1bc401788431151) (w 0x11c2a580190dae 0x24cc32f8c46805f 0x624dbc2370476 0x11c2a5802f0e1e))))) (q (q (q (q (w 0x11e6538098805f 0x640178d4315ed 0x1b0c35a87388133 0x640728c988e1f) (w 0x113478649cf805e 0x3c247078127025e 0x18145f88b0f139e 0x26604c802f008e)) (q (w 0x273e4648625119d 0x6404c8d05193d 0xc4c0b14019805e 0x9745368a650d96) (w 0x266312891c805f 0xdac1c24aad9256 0x25a43108962870b 0x2e9e04088aa95cf))) (q (q (w 0x2fc62c4859b1d41 0x3025ffc3f91711 0x3062d585b50b6e 0x22221acc35902a1) (w 0x10e443283c103ee 0x76444783f7044e 0x21941e08bf4844f 0x222c0f081eb1112)) (q (w 0x89e44781d9044e 0x1a5a5fac3f314c5 0x26bc52b4c478cc6 0x1c324d7c6e50e32) (w 0x321e3788a579956 0x1e9c675ca391b89 0x1bc42db811302a2 0x8e411b835699ff)))) (q (q (q (w 0x16242cd8c309a0b 0x32b40594d1f97fe 0x75a0e2c175038a 0x321a0ebc5cd014a) (w 0xaa41264d239916 0xa526c0c2791cce 0x195454c4d89857a 0x20a43098a3914b2)) (q (w 0x16d45df85e908c6 0xbec40c8698977f 0x16242cd8efc9b17 0x365647089549b1f) (w 0x1bc457e8cf912c1 0x366c3788d949b37 0x1bc41c28a569b2b 0x184c5248bae9b37))) (q (q (w 0x28cc3a283cd0caa 0x1c242da8cef0d52 0x230a354ca591472 0x262a2ccc5910b32) (w 0x51a5d7c451089a 0x4d45d78eef0486 0x8240e24cef8276 0xe743e341c5810e)) (q (w 0x45432e438d871a 0x1e9c2e08cea822b 0x44c5fa815112da 0x256c56188db0b22) (w 0x51437880191502 0x5163b88cbd03b2 0xdbc32ec54512b5 0x213a0a2c019028a)))))) (q (q (q (q (q (w 0x36d6384811507e6 0x326463b8f17165d 0xbec0838f2e9b73 0x97464c8db91b8b) (w 0x257c4b686a90f4e 0x5146da8c8706de 0x1c2412e8d95022a 0x4563788d230a46)) (q (w 0x1bc408a88e112a5 0x225c1c28184822b 0x51608a88930db2 0xf3430c86cb14c9) (w 0x2a6451984630caa 0x28e452c85290a4e 0x2c8c7824d958e12 0x2efc18a84d706a6))) (q (q (w 0x1dbc17d82271cca 0x223c2a288a115ee 0x9743848019113a 0x89e2918db5115e) (w 0xfbc18a8a371cc9 0x89c083835106ae 0x974384888f028a 0x4566918115112a)) (q (w 0x1bfc04dca3b0135 0x295a0a2c367022e 0x454591c3670dfe 0x262414c8a989a47) (w 0xd9c52b42999d0e 0x13a627489a49b6b 0x45c51c8a590531 0x218c3a442998b6a)))) (q (q (q (w 0x2ba408a4db98fba 0x149a08acd231126 0x1bfc09083450082 0x11e623c8e449a47) (w 0xdbc6ecc6f71501 0x1bdc12e86a89bc3 0x37ae09a8bae9bcb 0x202a0e3c1c71c7d)) (q (w 0x6a40d7808702e2 0xe1437b8a568353 0x25826f8cde112aa 0x14142714df995b2) (w 0x2d3c2948a99098a 0x14162da86f70a4e 0x3042e0817d12bd 0x1972060c41511fe))) (q (q (w 0x1bdc6fc417d8032 0xbe403f827e8cbb 0x15144af8b8110de 0x19740a58d951052) (w 0x97400c895b0dee 0x257a0a5c6050182 0x5f60a581f302fa 0x5f432ecc8b14ad)) (q (w 0x37c44a986f7022a 0x236a0becde112d2 0x52c0e3895f03ce 0x23fc067825d1de2) (w 0x644ad859f0782 0x25a40be88b90cba 0x37844a986f7022a 0x20a4798414b9be2))))) (q (q (q (q (w 0x257c6c08de50d32 0x30465e854503b2 0x256c302825d05f6 0x19743b7801911fe) (w 0x37844a98df10296 0x142c5cf40c18dee 0x3020a5c59f0e36 0x2c92060c6f71b6a)) (q (w 0x1e9c0aa417d8dee 0x19761b78440838f 0xb3a437c30b15e5 0x96417180a3081a) (w 0x295e1028ee70cda 0x2eea592c6cb1be5 0x12442ee4b4f822e 0xc0464c4b81891a))) (q (q (w 0xc0632e80c112da 0x254a5cfcd9b12a9 0xc0632e83011646 0x256c2c88bf5173d) (w 0x25b400c8ac311fe 0x3262591c65d0182 0x2e1420e4b9f8cba 0x324c1c5838512a6)) (q (w 0x2fd44d7873912aa 0x6456188ff12b6 0x257c2db81e70e32 0x1d8418088db1646) (w 0x2e7c28f83cd0cbe 0x26be060865d12da 0x6dc39f803d0c61 0x35425c87b51472)))) (q (q (q (w 0x177441988290a0e 0x16246018a891172 0xf344d785630b3e 0x2e7c3b0851f1bee) (w 0x2c8c4af81e70b6e 0x1bc418088db0226 0x256c08a86050a46 0x19744b687190032)) (q (w 0xa405940c18182 0x3764449402d805a 0x1bdc57e41158182 0x2aec44a43019126) (w 0x30418088ae8c63 0x322c7ac82268603 0x225c44988af1bb2 0x3a32180c0c10602))) (q (q (w 0xc0431849af8a0e 0x224c45786d90dee 0x81477343018182 0x225c6e282269577) (w 0x454645838504ba 0xc0431880c1111e 0x224c36c88af0dee 0x2bf444b41158182)) (q (w 0xc062cf8a56844f 0x223c3b28d1f17e9 0x224c11387010dca 0x1bc408a8019113a) (w 0x1bc436c86310182 0x149208ac0c11126 0x49c7804227981e 0x28cc113874a8c63)))))))) (q (q (q (q (q (q (q (w 0x295e04e80b2844f 0x287a250c7c90941 0x1ce439d871d0c96 0x1a643258f048e3b) (w 0x1c145ff47c9886e 0x2c8e1248336943f 0x2e0477985891365 0x1b94382898107f2)) (q (w 0x70c58049b38e32 0x1c1465e898106fe 0x1e5c0a8437f87fe 0x94608b830904a2) (w 0xc8469d838b03f9 0x28e439f8a510c12 0x302c6538af11476 0x16dc77187a90f4e))) (q (q (w 0x1b6437885230226 0x22ac06b836f1256 0xe8c78a4797940a 0x28ec0b68343068a) (w 0x5443d487a715e2 0xdbc37881170612 0xdfc6054b8581ae 0x1e5c4798b851306)) (q (w 0x24ac5058741140a 0x266c28d88cf03e6 0xfcc7d1437f9156 0x182439f88ea87e7) (w 0x187451d8a39068a 0x35c0f981510f4e 0x2d3c1af83090de2 0x1f340b647978676)))) (q (q (q (w 0x15623e6c35f02a2 0xdea5cfc51b0f2e 0xe8c1c88d2307c6 0x28ec51c8ce31312) (w 0x3b8c06b87a70f9a 0x23b446585b703c2 0x2d3c1af83091402 0x33c428d8b9f0676)) (q (w 0x262430485268613 0xdee1af87cb1472 0x28041c8c61d13ed 0x10da1d1c1f3170a) (w 0x23aa1f1cd0d1f22 0x2b243ad46098c3a 0x3a845f885d514c6 0xffc7088d990dca))) (q (q (w 0x298c2c48d308f97 0x2ad2564cd990dca 0x1d0430e81fd01c6 0x2092071c3190a46) (w 0x8e411b89031792 0x188c2d441fd8512 0x148c0fe80e30513 0x1ccc19485dc81c7)) (q (w 0x3e1a0fec75b0b12 0x2ad44598ec10e0a 0x204597432987fe 0x294434f83208b53) (w 0x1e9c5788a390a52 0x1c722eec1510f52 0x1c76372859f040e 0xdbc08980d70bb9))))) (q (q (q (q (w 0x1afc36683528bbb 0xd7474187da8e67 0x9421a1c11f0686 0xdea128c0d703e6) (w 0x5b4452888b023e 0x38c4be435d8612 0x120429080cf06ba 0x324c34b86bf0b56)) (q (w 0x199c459875b03fa 0x1b942918ab513be 0xefc1c584150bbe 0x16dc0f085dc83fb) (w 0xbec0fe88d7111e 0xe2c378841506fe 0x1e5c071435d8a92 0xbec3dd8d771862))) (q (q (w 0x166c2c4841506fe 0x1524372835d14c6 0x222418480e286bb 0x152428d88cb082a) (w 0x31840fe40e386ba 0xbfc11241fd875e 0x192c4ef83e30872 0x146c37281fd1a1a)) (q (w 0x10541bf8c7f0bbe 0xfca071c54901c6 0x22aa0fec741136e 0xf344c183430a92) (w 0x2fd42c48ef31366 0x7f4467892b11e6 0x1b9429180e30e02 0x30c2071c51b0bbe)))) (q (q (q (w 0x17546bb8efd04a2 0x384455a83291d82 0x188c6bb425187fe 0x15241288a630b12) (w 0x1bc428d86e50f96 0x3ec41ff8e111b32 0xe8c618425198fe 0x3b042ea8efd0613)) (q (w 0x1d0420a8ab50652 0xca61ff8e110362 0x16246c783091a99 0x2f941948a631216) (w 0x1d0420a86e50a46 0x36640d8851b0e32 0xbec7c083ff1c22 0x3d2c112425184a2))) (q (q (w 0xca624086968613 0x1b940fe83bb1985 0x192c74f8b2286bb 0x8e400488ff1a1a) (w 0x1b940fe8cc286f7 0xdfc74f8aca86ff 0x298c2c489df1de6 0x177c1ae8d0d0c96)) (q (w 0x5621bfc6e50a46 0x24741bd8e9f0c4e 0x1b941bf800f11fe 0x2a2c31c415986ba) (w 0x20431c435d82a2 0x63c1ae836714be 0x1ed441481b50bc6 0x149c4108a390f5e)))))) (q (q (q (q (q (w 0x32dc34b846309ae 0xaf44c986271272 0x6544ca851f079a 0x1c8c1d98b030cce) (w 0x266c3e089070032 0x34bc45e81e10b6e 0x63e46f811f12aa 0x184c34b86cb1ea5)) (q (w 0x132431389391572 0x6544ca8df7099a 0x16244c98cf70cca 0x1c64372818f14d2) (w 0x63e4aa899b1b32 0x333c14a85d51d81 0xeec1df83af11fe 0x1f2a0dac3ff1c22))) (q (q (w 0x333c24d8e9f0c4e 0x6d45318ac90b12 0xffc3728d991c22 0x2e241dd893c836b) (w 0x29ac2c4859b1a7a 0x6d61ff81b512d2 0x1b1c1aec2410661 0xbec5688f9f07e2)) (q (w 0x82c5f4437b8776 0xe8e43b824886ff 0x301c67b84051c21 0x28ec51c891e8767) (w 0xca6194852087c7 0xe8a050c0650141 0x34641868d45197e 0x22ca1d1c3bb06f6)))) (q (q (q (w 0x1b3a1f9c3bf13be 0x8e411d849b0a16 0x25bc1cc88ba880b 0xd0e1f383428733) (w 0x1206372859f1c0d 0x177224dc9891f09 0x37da0edc5c103b6 0x176c76044cd8b86)) (q (w 0x101418384d28a37 0x372437287050af6 0xc1e6cc87190b22 0x29da202c1fd19c9) (w 0x2ad411f457b8032 0xfcc35f8328847f 0x8fc17d8a630cce 0x117413d45dd8dca))) (q (q (w 0x14841948483058e 0x1bc40ed427b850e 0xb3c12c8ce483b7 0x76c47483f10152) (w 0xe2c3248e530cd2 0x120439c8735118e 0x27cc13d86c50a16 0x8fc14382fb0bba)) (q (w 0x22844af86e51232 0x243c43e40a98af6 0x76e3e681d903de 0x192438d8aeb1ca5) (w 0x76c1c5873b0e72 0xbec08b834311d2 0x25e20edc919047e 0xa1c17d81db029a))))) (q (q (q (q (w 0x10144f98919047e 0x3a3c67241db92be 0x1c3c35d885104ae 0xf0424080ff01de) (w 0x2a406781db118e 0x246411f857b1142 0x28442840a98dca 0x3c40818e5309d6)) (q (w 0x305c38d82250c92 0xdec56e8abd0e76 0x2a469783bb0a92 0x2464372823f050e) (w 0x88c67240a185f6 0xbec27287c88153 0x16242cd8e5283b7 0x35e06b816c84f7))) (q (q (w 0x5b614382fb0299 0x8d411c83bb0661 0xdbc1b989548653 0x28e42318ce88687) (w 0x93c3d386131476 0x45c37f8a3d02aa 0x11766e484d2880b 0x34c20acc1b502b1)) (q (w 0x1bc456c41b58baa 0x1102269c6170903 0xf0438e44eb9f62 0x15ee36c88588a17) (w 0x189c378818115b1 0x15de2bb85ea8bbb 0x3a52169c2d3083d 0x94407140d581aa)))) (q (q (q (w 0x63c77c8ec281c7 0xc6433a8a6b120e 0x19d40ac42519b32 0x3be476083b282b3) (w 0x19d4128818f0b12 0x5644838d990e32 0x35402f418f8632 0x5642de80e281ab)) (q (w 0x264c48e867513fe 0x293c4d3817c84a3 0x71a1d9c3e7023e 0x2f3c41f829904e2) (w 0x45c38686a10d3e 0xecc475837f1146 0x16d44a2891d0de2 0x23ac67f88a2838f))) (q (q (w 0x5bc1d187fb019e 0x1b9439181c712f6 0x7646a5416f923a 0x71c6d5816e838f) (w 0x264c12884eb12c2 0x5be7d785dd128a 0x1c64708851b154d 0x9460f68cc6838f)) (q (w 0xadc2628aef08b1 0x20441a08b510c16 0xf640908a330e96 0x4862da86f1199a) (w 0x138c563839d1b49 0xade3788ae284e3 0x2a021a0c4d302dd 0xdfe378816f0c2e))))))) (q (q (q (q (w 0x7fc1d1c5491145 0x71c0da8ec2883f 0xf8c50d41b5923a 0x324c4bd81b511d6) (w 0x29a422e838b0cce 0x9420dac7c1123a 0x25ec1f1c3e31052 0x19940e38c9311d6)) (q (w 0x6d42b185891a62 0x258469787c11192 0x247430b8d9906fe 0x11021bfc16f0682) (w 0x296409044d38c2e 0x1f62090ca3b1472 0x614350869d04de 0x9be2da83d91d32))) (q (q (w 0x1b2409d87950c25 0x4241f6866304c6 0x228c19688eb179e 0xc3448e845d0a92) (w 0x251420f826f12f6 0x134e26989610c2e 0x119c01f883908b1 0x2cb45bb8dcd0572)) (q (w 0x1a7434f86231b2e 0x20a425c8a59030a 0x16242cd85e51a62 0x27fc2da84d30ac6) (w 0xd044a2841f06fe 0x5bc30b86750de2 0xb4e1ee82d28683 0x185c1a08ad913cd)))) (q (q (q (w 0x38a0b7c6f102de 0x7dc43240e38cea 0x5bc6e143419112 0x1114223852482df) (w 0x111605281d486ff 0x260a223c29f0605 0x12e64b488ab0ff6 0x23fa269c26514c9)) (q (w 0xb741e744eb9af2 0x15da16ec421083a 0x2b644a243cf89ba 0x35427144dd8de2) (w 0x17a415b848b0a0a 0x16d40f987a3093e 0x1dbc56c899281ab 0xade2ef816f0de2))) (q (w 0x370a031c06302d1 0x17466942b7856e 0x4041e38cc480bb 0x1eac06a448b8b3e) (w 0x1fac3f78a3914b2 0x3a641e983dd04e2 0x1e8c2f484e305be 0x6ac1ff0b6a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,16979255381),(14,9445818460258180661423),(17,7674638256168252850309),(18,2576128490155799620174094440783916),(22,7674732831760427630725),(23,9408879909722651959458),(28,8892407130847169839230),(35,1966310),(37,5172583969358076896419974768468118),(41,47834460512281),(43,132504104542371),(44,6678158251129471049753),(45,41543060570417834259477853543242899606),(46,84626873593025476553809925),(47,84628386293598462681448465),(49,5903647236803349586055),(53,720660063086346375),(56,792726454156796037),(76,1335409),(77,15237542063728738361366),(79,58337607564905675761115289),(80,42540427911501838704517561585754701911),(83,6937217986824758714681650221604949),(84,9445818456408682004576),(95,16107618357),(96,9335092931777203462169),(98,1107986124788383891),(99,959370086871089300),(105,168797668150216573936684183442075429158916),(106,263409273004556988532197722543568579173325969507459097),(107,11363464595622852796441),(109,12544240884268098854917),(113,42540468506036745254375779721187876917),(114,5839003701),(115,9408947495606859612326),(123,689132662241525788),(132,1085494518957400239),(133,626470504411357775936588251272),(134,92366896275496),(135,7932964725840985636894),(138,1139537711398584407),(140,314466089898014508338383159316),(142,14093884498192559169598),(144,1022576859977004441050886373431),(145,12885827648),(148,9408663730893022838934),(152,132506654990502),(161,963870386419859607),(162,1860034479021023257),(163,1040432130579267720),(165,9335052420825128099997),(166,6752319075679391285417),(169,6752310062980900307046),(172,5192928284428313553112348198887476),(173,548888),(177,77077544414110445611589794),(179,1376363),(182,8892199938873481355433),(183,9445872499604613038167),(188,9039904516195933970589),(190,115465033918152339079282710),(191,7932955736241568268438),(192,11274756136),(193,64878971117609),(194,7785340984),(199,348491518001453011984730760751904650166327),(200,708130115659372115451963482134),(202,12885745728),(205,15436611648),(208,9408979020804250853545),(212,36558070220434978329843901458767986772),(213,7564052382712339865754),(217,16107700288),(218,23386869886713062125707495790125672583490473230365),(220,8117436686676624883865),(223,633902378470266619079974944941),(226,557121078272726585324201902213),(227,633902378470253115977070035103),(235,68009715161141307633746065),(237,5192923329040124484075613274316962),(254,77380661434358721370972353),(267,68725315657753),(268,7121298999746992775313),(271,72846082459332233862955144),(273,1153054011261837488),(275,520008286142058536432497507166646136660030),(277,37782510914146418796437524),(278,419276395221449458094800193338749927718916),(279,10847144907794660253702),(280,58337386136381010359820311),(281,945889557857643590370040889423),(287,633901773675301922483341738146),(292,94569275629700),(293,98967322140804),(294,98967590576260),(296,12986944727638753157151),(297,1319609671501783044),(307,819750800968704134),(308,1035923583082487942),(309,1035927981531652230),(311,314466089639638478173122142240),(317,9335061429123894853728),(322,1071983717189468310),(324,1376359),(326,1108018014988288207),(328,9408924968811890991249),(329,1098981675722252456),(330,102266259734690),(332,1022608292601716743620111294489),(337,8523849784),(346,9482495749231448629383),(347,76472417160258765120340024),(351,4868293345967529398097962876371080),(354,77077913403056559163367583),(361,96718751334929821461717024),(365,152464114477142015958780054190553332850734),(366,8194885795656482901274490455908384),(371,77078356160951919358419106),(373,72845455265533977341075596),(377,67704494910301063121977368),(384,42374274387266597006895442183134019729),(387,633902378470253125874822340789),(388,596754805017198894708423884952),(389,77078356138405333248000157),(397,314474552673922235021151223861),(399,11363464596172608667668),(401,8264843959344669401113),(403,1153060608666992819),(404,1139544859096817827),(406,572004985794191385),(407,103366241058964),(412,9408979022453115682973),(415,626473529050466815860840693922),(416,5756068777312087449624),(417,105565196328985),(419,6715317457704702353462),(421,54709649397322185169092636),(424,104465886920854),(428,13023653535211940134932),(430,9002857884217955950761),(436,4612122914324849532953),(445,5192923329948073227379748174577823),(447,1540295950055694403),(448,77380144857966262831538351),(449,1130537659439423656),(450,98966247579705),(451,9445881518899099820187),(454,14905446628856040898589),(455,96718677547955176494858271),(456,876647),(457,53199193175658590463164552),(459,76473081355682694657548450),(460,7084369465202650300469),(463,20771337592410081520240230993746149422),(465,14295007256),(468,77380661294713593589498018),(470,9408852893622244491421),(472,851279847053607069),(473,38387748627752069238284319),(474,1139514621251829917),(484,77380587633871627583455441),(487,12987016787980898795549),(488,7859128208855432986724),(496,8265145769249180598430),(497,29319845718413225511804959),(498,38388006945224996063715360),(502,8523220018653901873302),(504,869299742987010207),(505,77078356160951919358484642),(509,8389574712),(514,4827785440263671631701591585923080),(519,5192928284428498061084938158391454),(520,628947897897755379059177734292),(521,1004404982089474194),(524,38388006895679902000398401),(527,959321702721396769),(529,314473646569853338256736239648),(541,108313439338637),(544,5838929973),(545,1148538315932745878),(546,67103020796430335752749201),(547,8855301950424768430248),(548,1148524020133838998),(549,887298196832829572),(550,896305396087570564),(551,950348591616016516),(552,124804368744580),(555,959367338091946117),(556,1468229558850871302),(558,77380587593326032837787810),(560,116561924366468),(563,13503521126143398363182),(565,725165861937610782),(567,8043748802220791185540),(571,1035945575865442438),(572,1022438075987976340),(576,6778708024),(580,9335178524913699397813),(581,9335011867534740947101),(583,923326993851793540),(585,9408924972109419520162),(586,932334193106534532),(588,986377388634980484),(589,1906761921237083463626170269089812),(590,76473450290566916352499857),(591,1585320401457225760),(592,277332120402588641210264829996),(593,9408663735841026392166),(594,626461740068109465145184551058),(597,9334921796642577686697),(604,626470203286761528554066182168),(607,945892580172179116144766607392),(609,66497598579374392717058196),(611,77380144857956366622785709),(613,77380624486822979638263982),(614,77380661420846272550281435),(615,716156463525953590),(617,1040435979809603719),(621,8117436686677363105945),(622,92364815663144),(625,277330608654923736974124138512),(627,76473450434699699634307231),(628,68010121088617062100770900),(629,134153036390452),(634,72845344589573134576918664),(641,6896281739058667973788143892611076),(645,633901773564495342406030581917),(655,1148557009375518910),(659,1540282755446259734),(662,1103494072113733764),(663,1153061706366836926),(679,64878971117593),(680,130857387614374),(681,126035128804232467466305562),(684,10469826588),(686,1040432131183288470),(687,292183169117068167445876023318),(690,35062427847049946270531604),(694,9297875169613139968124),(699,12986944721041012031517),(701,11275255861),(702,77077544251979209758785698),(704,40047212624302040913125438072646934662),(714,1720444885033402462),(716,1139534415614607388),(720,1711437685778645084),(722,5192923329947888899567644306800796),(723,1135030266232471708),(724,1085473624411127961),(728,12986944727088862855199),(735,9408852893623184072861),(745,1139531116677685405),(755,106389051217826614903808017),(765,1884387),(766,77078356138419626764943519),(769,8523395679381877997718),(772,10604044318),(774,131404995559591),(777,130857387475110),(779,11274821689),(789,77077323039681759478480920),(792,1040432130579177619),(793,9335065917328211706009),(794,1139511323186667673),(795,14020088513050473963612),(796,5608377720134768689176),(797,1148555905367113890),(800,309519165997544756919495245870),(803,328071751031862601962987486166338889810072),(808,131957301805228),(809,138554371571884),(811,38387564236863727164506116),(814,5838905369),(816,77075699505508196780597405),(823,8892344059559316570269),(824,76471679394125893476884642),(825,1144045712428351662),(828,314474553190503132176749076500),(836,9408924951217222000800),(852,1022608294668062850244263288919),(855,9261364524271848161428),(862,14093884498193632993367),(877,13023964321523876667448),(894,314473646016451012195346997273),(903,1153060608063275196),(907,68010268423848631332905102),(918,37783433354946641343717405),(920,9002826355171669549204),(921,116011228913830),(925,1153060608667254972),(927,12618009843414641926169),(929,9408979020804250935458),(934,1589840494832894014),(935,9002857884217687482516),(942,15385147560759206117436),(957,631425591586592153365460287678),(958,628931877380093160382171701288),(959,102762974748764479068282900),(960,1769950938648330244),(961,1787965337157812228),(962,11400650838089163833364),(963,269902967459890680502558244892),(964,1823994134176776196),(965,1148524020133937302),(966,959366238378950809),(967,1878051627853185044),(968,37782326446705681700921364),(969,9408947493956987871391),(973,76473819180408546650243222),(974,849265253923603832262216835094),(975,1769972931565568044),(976,9445881510650816422063),(978,4612068857384486019092),(982,14094852773211485429791),(983,3547417),(984,9076838540037124972679),(985,3547421),(986,3547423),(987,76167972019532010070442038),(988,9445602261084499337369),(989,1153061708514320560),(991,9334867748498441519252),(993,1783483730447679532),(994,14942340130748496445506),(995,1819512527466643500),(999,32040297760945562395926534),(1001,7121298999746523037841),(1002,62870636653085369849487502),(1003,631417429234187251788138356884),(1006,3547447),(1008,3252537),(1009,118208775061544),(1011,14362001449),(1012,9076667379610442629270),(1016,3547457),(1017,633902378470167539337812926622),(1018,74357424264358147099312296),(1019,1148518522441482390),(1020,9408979015306290380975),(1021,9335011874132817518745),(1022,3318087),(1023,815235655193903188),(1024,77378373745318368619258009),(1025,80273342496875),(1026,135802303979653),(1027,756685010740740136),(1028,80273342496868),(1029,954843394345042004),(1030,9408979023553701462238),(1032,1720444882952634419),(1033,9445868005352512290988),(1034,4503148070659668846165739286274198),(1036,626470506403660189539518193826),(1038,869298644079460514),(1039,623995531359238162279860240532),(1041,864771401797632064),(1043,1134987379439861884),(1046,99517413433477),(1047,3514721),(1048,1143994578694602878),(1050,38387453493357689371549721),(1051,38388006882169101775986713),(1053,1080944183911415920),(1056,963850593599782998),(1057,64878971199513),(1058,819735405523927094),(1059,63778587156505),(1060,1035908187637710950),(1061,684627416702812184),(1063,5172640911275706999898107370815640),(1064,1008886589873487968),(1069,4612068855185597153309),(1077,657604719426961424),(1079,633902378470253114877692625053),(1080,6715263423305535332406),(1082,9408663734191356371094),(1083,1153060604975915181),(1094,1139543210634780829),(1100,9408924972110828724393),(1101,810728206269186100),(1108,15436283928),(1119,75564874335441879278264467),(1120,1040435979809554582),(1126,1148522920622260288),(1130,63475505413779753958277267),(1136,7919280153),(1137,711649014467035166),(1144,63473212966842433723142138420552802348),(1148,1040432131183337631),(1150,968374537145360519),(1152,8523358261),(1154,9445872508950931800237),(1156,7084373967159050666048),(1158,94569275629705),(1159,8892118866382264983697),(1161,139100368904339),(1163,96718751334932021088878623),(1165,8523284533),(1169,139102516584605),(1171,9002826357370625622153),(1172,9408969986663605567636),(1174,9408978994412616229012),(1176,127005673988231),(1181,8389320760),(1182,9445872512250808860853),(1189,5172633493307947841262007134445718),(1195,64878971002905),(1196,14020097521898996146236),(1203,1157564208629153856),(1208,92919873962117),(1209,1040455772025577638),(1216,1148557008100139191),(1221,1040455772025577641),(1228,135252682399907),(1232,127004935749767),(1233,1884323),(1234,981901280825409620),(1236,9335065917328211648672),(1237,1148541615004549255),(1239,12618104422856248451091),(1242,96768365985945),(1243,132506654630014),(1244,314474553264218049226603929629),(1246,9408663734191759048854),(1247,7859128224801036189853),(1248,1736821),(1249,9445881521098123124919),(1250,100067638255673),(1255,16107405340),(1263,1148524020670759074),(1269,10939998248),(1270,6235720159176139391109),(1276,9445602257235269116061),(1281,869298643609600157),(1286,77378373722804218773110941),(1287,6383334645262242160775),(1289,77380144655275140729553056),(1294,1035925232349929606),(1295,9445881522746383933623),(1296,7919542328),(1297,1107989974220185750),(1298,846776247090651269),(1299,14093884498194169839678),(1300,4686035992510107934751),(1301,12618104422856248696854),(1302,6383316631413488566420),(1303,77077913330981370322133154),(1304,105015844151461),(1306,869295344739147911),(1307,869296994543542434),(1308,3383639),(1309,3383607),(1311,14093884498192760234015),(1312,3416445),(1313,309520072655047512638869700640),(1314,309521886338974382107604516896),(1315,1108016365720461478),(1316,130857387319462),(1317,72846082535908822301819039),(1318,106692389477358200485765142),(1319,103670074928321627548999702),(1320,1540282755446104086),(1321,93696104730989123407880214),(1322,58337349278957948676317332),(1323,62870046294216368882516103),(1324,3383679),(1325,3137917),(1326,314474553190408551085338230815),(1327,1085494515534733448),(1328,98966314844212),(1330,1040435979809603750),(1331,869283245211238424),(1333,1148557007965921461),(1334,1148522920622260386),(1335,3137889),(1336,1085463728806232199),(1337,58337349278957948676317337),(1338,123155570753620),(1339,10268442708),(1340,309521885637763895933809172505),(1341,118207701221400),(1342,10268442710),(1343,2548021),(1344,7919304757),(1345,77378373745324965554774164),(1346,1148518522240098454),(1347,3416405),(1348,35666890761360860283920409),(1349,105563384610880),(1350,626470506182245207012705247380),(1351,127005405552775),(1352,292183169190877664491053039648),(1353,968378385771675798),(1354,14093884498194169970782),(1355,3449173),(1356,115465033918161135642271766),(1357,12655038458795557503070),(1358,3514709),(1359,86871687036958),(1360,14093884498194169970750),(1361,9445881522748867313852),(1362,100065826471990),(1364,29319919496391666742583325),(1365,3137857),(1366,1966243),(1367,15033229408),(1368,869283249036443676),(1369,1153054011597529264),(1370,1139516821281816738),(1371,135802303979668),(1372,1148548762367180998),(1373,626464157218677831915835392145),(1374,9445818439364976648352),(1375,11806776492014082392096),(1376,77380587633858429953278036),(1377,139104663273524),(1378,8855126288044705611828),(1382,48665057206258985411313694),(1383,1098995419684708499),(1384,9445818439365111021737),(1385,968383332164452484),(1386,626473226745202411863123804322),(1387,9445872513898734330044),(1388,7919673400),(1389,75566866777478066511241399),(1391,1531274456545656852),(1392,5192928266292175557935545182486558),(1394,855784545856987271),(1395,131956831846452),(1396,450613),(1398,9445872513898734067869),(1400,3416373),(1401,9445872508949925167261),(1402,10201473048),(1403,16107372568),(1404,8523220013705227059332),(1405,64878971199541),(1406,7919378485),(1407,1139511323186667668),(1408,855784546259771542),(1409,1139514621721690274),(1410,314474552120375780576875249695),(1411,9297843613625530097688),(1412,277332120254920113029286051846),(1413,7895931627206777421888),(1414,1085473624411111560),(1415,11342733465),(1416,1148550411634393254),(1417,63777589254200074196631684),(1418,5839167544),(1419,9408924951217087725728),(1420,140198672515126),(1421,77380661434362020106969276),(1422,1085462629294833817),(1423,869294245496037512),(1424,702645111263600673),(1426,140203236384947),(1427,968374537145335958),(1428,118208439959606),(1429,9445818464102981640328),(1431,1085473624411127944),(1432,9445872482559699689625),(1433,869298093920936096),(1434,93091568128783305247465492),(1435,711652310518341665),(1436,3449175),(1437,3137879),(1438,9445881522749001547998),(1439,4362526773),(1440,981902380337037398),(1441,633902378211913112409670434975),(1442,9002898420463094104198),(1443,14130768977492932526140),(1444,13023964333070359429180),(1445,309521886338924839761984585760),(1446,1148518522441425049),(1447,819741999438700567),(1448,12618144956902162448454),(1449,7932901679850289528979),(1450,84626873647068122326442006),(1451,9408663735841026490518),(1452,314474553264276597673174933536),(1453,38388006895682650443800607),(1454,3514711),(1455,14093884498192089227295),(1456,12986944727638283100177),(1457,1139511323186667653),(1458,6198808653876867432469),(1459,76473634987712128990462130),(1460,12544222866021097578525),(1461,77380144655275139454468253),(1462,711647912471830561),(1463,12617996332616766767159),(1464,102763306875732796166021140),(1465,309521886338924840862301519904),(1466,1153054011731607725),(1467,38386973855493775927328800),(1468,2352987320683521464206593913700372),(1469,77379554490089513994674333),(1470,8117414155484147056661),(1471,77380661434325182239228052),(1472,1008928926440464542),(1473,6715317451105015078933),(1475,940937193163764738970586939412),(1477,12581242475301330190396),(1478,9445881516151260635312),(1479,1098981675453816996),(1480,1967626490578132615216298115596313),(1481,12544348966810663755796),(1482,1153054011731583152),(1483,309521886338902317915691253780),(1484,633883637647874614081497596063),(1485,4612222006162847604756),(1486,113260906135695),(1488,1098977826827509908),(1489,93090424309049696622772249),(1490,2793753),(1491,1080956828496298008),(1492,12986944728738130296861),(1493,12987070831177568067609),(1494,77378373754332164943773841),(1495,69822218352273219801628804),(1496,2352987320683521356116354364768264),(1497,7121298999746992791697),(1498,9224227824150620070042),(1499,9445881522749001547966),(1500,12618144956902162473030),(1502,11275583518),(1503,571978473257269585834351525910),(1504,84628386334138555909193748),(1505,75566940623001156706558099),(1506,63475357754257671850197139),(1507,959367336615452819),(1508,963859941059395735),(1509,8523260544995784310824),(1510,869294245496037529),(1511,1884328),(1512,126458870956128),(1513,2535603292888472296343974051045405),(1514,4686035998005518393373),(1515,126455112728600),(1516,6715317487940734992405),(1517,7822122132367738052740),(1518,959366238378991749),(1519,77380107761785892322017296),(1520,14093884498192089202719),(1521,1144019871287582878),(1522,77380587377125211902304409),(1523,633897844481704544924962390160),(1525,11437508280944943357974),(1526,292188911588520833979833827348),(1527,869298644079460476),(1528,9335047913926496157736),(1529,7822131103828367581207),(1531,77380661420849020926410911),(1532,38388006841633956014825492),(1533,38388006850642804537008153),(1534,9445602259984048185489),(1536,995397782700515474),(1538,869296994543485073),(1540,609136019573621941037767655577),(1541,16107503719),(1542,9002835366219214913669),(1544,77380513828852892863684768),(1545,12987070831177568526368),(1546,64878971199529),(1548,131952670867480),(1549,106390158035979087915786269),(1550,9445872497403912167592),(1551,131956429095008),(1552,9445881516150320775343),(1553,75564874335441879278280861),(1554,1108012517093875847),(1555,10200883224),(1556,1148524020133937318),(1557,103366240837765),(1558,15099961385),(1559,16913170549),(1560,981897982155882520),(1561,138554573111420),(1562,1035945576267300947),(1563,5213094309532466471032427897823368),(1564,309521886338974379358221385796),(1565,77380661366797577248817318),(1566,77380661420849018577494191),(1567,77078356138407532808282274),(1568,1153054011731746992),(1569,1067447680156934276),(1570,314474553190408551085203972127),(1571,9445818460257039810735),(1572,9371963921168879042662),(1573,12215189558),(1574,77078097884006443927306402),(1575,12214280233),(1576,16107044905),(1577,1966121),(1578,1040432131183132807),(1579,139653413142654),(1580,8855256897381701705751),(1581,7674638256169192398983),(1582,14093884496542821785631),(1583,981889732597473426),(1584,1085473625552068770),(1585,1107986125795221654),(1586,9408924972108614082722),(1587,1040435979809603759),(1588,12885426217),(1589,1040435979809628310),(1590,105565330546729),(1591,8191178623676855869590),(1592,1148524020133961878),(1593,348491517758056674542501813002600841552034),(1594,38388006850641155605127190),(1595,9335137974922383736992),(1596,532369531816794499237045960839),(1597,954848893111279751),(1598,12544348967910376710169),(1599,1376419),(1600,12080021545),(1601,633901773896676362166604251298),(1602,12544348966810663952413),(1603,12080308280),(1604,9445881518900173586611),(1605,98967322034233),(1606,9297978754048064987190),(1607,633902378211998707192077582498),(1608,9297978755151536250903),(1610,8523776056),(1611,11275640973),(1612,16107601972),(1613,17047617662),(1614,131953609973814),(1615,16107618358),(1616,16913399932),(1617,1540282755446382614),(1618,16107864148),(1620,2064501),(1621,1474677),(1622,1013429776952729733),(1623,7919296565),(1624,103367511508608379687460946),(1625,6752319063033396625460),(1626,77078319244940276244283564),(1627,8781690619463803961513),(1628,9445881489758954578080),(1629,17047535742),(1630,77380587377132908953485472),(1631,1098981675319574661),(1632,72846082535909922618753184),(1633,15436513332),(1634,66497856869820221669744788),(1636,131957301944485),(1637,314471832406347149468475039769),(1639,981897982156111924),(1640,64079746868077093224218708),(1642,855784545857036423),(1643,14228045880),(1644,968373436358566035),(1645,314474553264218049228617269280),(1646,126455917502529),(1647,968380035039142047),(1648,97318054699140),(1649,124825059254943575884357657),(1650,15436873824),(1651,2576153251072795879983591515750420),(1653,15237542081323004788758),(1654,1148557007630377119),(1655,571986031110001813932322513032),(1656,1884201),(1657,1148550411634622662),(1658,76773541770015293968515198),(1659,981897982156210240),(1660,64877964566553),(1661,7674638256169058181253),(1662,14020088505352013185053),(1664,7121289989798958989471),(1665,76774722469722402436710526),(1666,135252212474006),(1667,12987070831176964505632),(1668,131956831748198),(1669,93090424349583742737989661),(1670,9408979022453853921468),(1671,761196308224721044),(1672,869298644079050780),(1673,1139516820879220884),(1674,9445881516150924902576),(1675,9445881522748330090677),(1676,1139516820879220900),(1677,9445881489759759950000),(1678,9482446177196128600118),(1680,1157565308946219072),(1682,134702322122836),(1683,130857387704535),(1684,1148550411634622679),(1685,1085476375001964680),(1686,108312969494662),(1687,1153060607123431581),(1688,119860593524836),(1689,968378385771700374),(1690,76170185763930494244798588),(1691,9408924972110090526889),(1692,9371815281487770419216),(1695,9445881518349948297423),(1696,63777513414681),(1697,47834460594201),(1698,9445602263833748308127),(1699,9408924972110560551080),(1700,61964717119179488180207756),(1703,959372835784401053),(1704,15237582629114894598206),(1705,1135026966690889852),(1706,633901773896676373714697683121),(1707,1153027620096835647),(1708,114852565098911131977351237),(1709,1032479776197398133500996657234),(1710,1585320401323024416),(1711,720660063086346385),(1712,9076883578782177681577),(1713,9445872508950126370961),(1714,314474553190431072933779046432),(1715,314474553190431071832119705631),(1716,9408879931163330027679),(1717,633902378211998707190869541023),(1718,1153060607526084765),(1719,1148536114761867423),(1720,12987070831176427241489),(1721,12986944723789791100945),(1722,12987070831177568362525),(1725,66800973678358627643179140),(1726,9224480056518964297906),(1727,9445602263833278390417),(1728,1067452079545852070),(1729,9297978721614351212598),(1730,959366236432547868),(1731,77379074744117759553290256),(1732,860289795288826018),(1733,5192923329040161377563760693420194),(1734,74357461319984127709347974),(1736,287231409033736142291944603668),(1737,8389058613),(1738,8377207149920770869201004661497878),(1739,314473646569911886701293961248),(1740,9445881522748665798861),(1742,7895918079571503816727),(1743,1108018014987870377),(1744,9445872506202622533789),(1745,131957436235919),(1747,631423775725760307822977163426),(1748,29319845718422571293335581),(1750,37782658488101757654376473),(1751,7785472056),(1752,9408879915220948394153),(1753,981886983952621719),(1755,5704712247),(1756,11474446838078146068542),(1757,12986944728738130567197),(1758,9002857884217955819673),(1759,77078245471472032650027186),(1760,77078356151936474907336882),(1761,1966248),(1763,631422266007399389527205552290),(1765,12618126954048994861078),(1766,292183169190877664491052728342),(1767,8389066807),(1768,855784546259615879),(1769,824251651548455047),(1770,309520072249205632218578780192),(1771,17047027838),(1773,2576153251072795848445747727147028),(1774,1022576860345925811727336153143),(1775,7785160759),(1777,12617996332616766644255),(1778,124830114095224165166227543),(1779,1085473624411127972),(1780,20771581045703950444968154482511970326),(1781,571983612741822223762909610116),(1782,959375034069352613),(1783,8389140535),(1786,309521886338924840860489351197),(1787,9445881521099398504670),(1789,5704785975),(1790,9113506819064171118728),(1791,9445881516150522241214),(1792,9076667379610442653865),(1793,292183169117068167448493293599),(1796,9076622340864785719431),(1798,7121204408210355830932),(1801,9335178530960543547549),(1802,1144031963700273247),(1803,93696104730988573517668377),(1804,106390084249006641368277023),(1805,792726454291079303),(1807,17047142519),(1808,6936791010669057196179),(1809,1108012517094137991),(1810,792728653515522181),(1812,815244452427899013),(1813,14362787959),(1814,9408965504507206557855),(1816,815248301188522150),(1817,67705712652168438530211936),(1818,1107989974488637606),(1820,711654512695975969),(1821,77380144655275139924230303),(1822,77380144799411770892746909),(1824,1157565304919687264),(1826,1022438075987951764),(1827,824255500174696583),(1828,15436529718),(1830,761191909103435792),(1833,1008926177124515936),(1834,1153060609002946765),(1836,604171565363247490315808981016),(1838,8892344059559182409885),(1839,77378373754336014173970577),(1840,5829855727764107403288),(1841,6235684124330732601368),(1842,69821960097858387293913112),(1843,96768366002309),(1844,17047535735),(1845,954848886466486293),(1846,77380661164108104280064160),(1847,968389931113570457),(1849,1040455773166313607),(1850,119687567288493311217205314),(1851,8117526774614708363397),(1853,9076766458802244731033),(1854,77380661164101506740494489),(1856,55012803184930330922893340),(1858,9445881521099197178046),(1860,9445746397716004733073),(1861,7674638256168789745806),(1863,9076883578784056729766),(1864,15100870713),(1866,15089828501747556081668),(1868,38386863053418398090657824),(1870,64877964566583),(1871,9408979020801700700329),(1872,981897982156013608),(1873,1107989974220185766),(1874,1085469776657326242),(1875,815244452427931781),(1876,1108020211259728038),(1877,96717644530288698027540505),(1879,135802303979684),(1880,14020097521899197530172),(1882,96768366002213),(1883,12987079838376689066064),(1885,119989097627488584571437060),(1886,69826773442585),(1891,824246153117728868),(1892,5756032705080064180249),(1893,134152566628500),(1895,810733705034899477),(1896,684602124646391829),(1898,100065759207481),(1899,77077322904560024413290653),(1901,77077322904560024413290656),(1903,631407152995754114171500994708),(1904,9408663735840825065607),(1911,860288145685758111),(1918,981897982155915292),(1919,6678405983748827086872),(1922,869299743725289634),(1923,62870599701049876713406600),(1924,1040432131384615062),(1925,1040440377856041110),(1927,1040435979809603753),(1928,8523287580895186591903),(1929,824258248550875200),(1932,6235720160275651002503),(1934,8892199938872742838407),(1936,1040432131384664214),(1937,8264965591174996852832),(1939,5131922579947303091869184766943368),(1941,6752269531134143799320),(1946,77379554359464781218594973),(1947,77378373722800370482389145),(1949,5172482445580949881309593787973768),(1952,314474553190431071832119697437),(1953,628947897897714845561744703636),(1954,74356059200793093166407842),(1956,69521130771166710578872454),(1957,132502493905041),(1959,292183169117068167448157741078),(1965,9371662145907978174590),(1966,9297920205609078169724),(1967,6678505071188846551193),(1968,7822356348138817650820),(1973,1013431426018943123),(1974,96718234826099056733184032),(1976,74356280534697629862477956),(1978,9297983259302731743356),(1979,1071983717659369641),(1981,287231409033736142291944996884),(1982,1153054011597365424),(1983,77378373691277921869865113),(1994,62870636653088118829883534),(1995,102762974766778877577830420),(1997,77078356138431724748464290),(1998,98967321616436),(2003,11275534360),(2006,15033172009),(2007,15033761888),(2008,11274756149),(2010,12080971828),(2012,131952670900252),(2013,869296994006646920),(2014,80273342496881),(2015,10604126238),(2016,1040435980078080166),(2017,131951194325124),(2018,16107962464),(2019,8523265059048020844697),(2021,17046683689),(2023,11342733336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a42338e951079 0x61434e869f0e8a 0x28e452c82d300ba 0x20cc41487f10f5e) (w 0x7fc2da86f101aa 0x2ce45a8405d8c46 0x17a425f84bb10be 0x1d1206ac5b50de2)) (q (w 0x28e452c8525098a 0x1a7434f80d51052 0x1742da86f1030a 0x91c404405d83fe) (w 0xd6c1f6829504ca 0x6f40dd817302e2 0x1c241868c97035a 0xf1c245897b065e))) (q (q (w 0x2f3c08a826f0202 0x23ac02e88c90b3e 0x152445181ff065a 0x24744fb82b709ba) (w 0x1d844ff8675135a 0x17624085df02de 0x23c41ce82d90841 0x29640c286230d3a)) (q (w 0x127c41988290fe2 0x121c2da86f103f2 0xc3419f805a81ab 0x23ac14b81070e12) (w 0x3174478852912f6 0x1a7434f83c704de 0x6144b08bcf0c46 0x20a451c8a591502)))) (q (q (q (w 0x354464841f093e 0x27fc2da805d090e 0x5bc37886750ec2 0x247415b84dd0bbe) (w 0x179202dcdc30902 0x31a202ec5ad0ad2 0x185c2ef816f0ede 0x266a06ac05b0302)) (q (w 0xd9406a86290972 0x3ec430b818106ea 0x198c11f405b80b6 0x179426b85630d2e) (w 0x38a06ac76f0bd2 0x5be65d80e38ede 0x5ce46981e111ed 0x42a0d6c0191515))) (q (q (w 0xf547b641bd81f6 0x9be3e282dd071a 0x6b208dc11b1d75 0x1c643b08df702de) (w 0x9be1e7826e835b 0x149c25d856901a5 0x34e2f485e5093e 0x34c73a84df0aed)) (q (w 0x1e0c3c0879900c2 0x9ba030c01b01a2 0x17619d800100ba 0x1272068c76f06f5) (w 0x142c1a0890f156a 0x34e44781d90ede 0x8bc22c87fd0f79 0xf146d38b02845f))))) (q (q (q (q (w 0x20ea138c705061a 0xa14bc06d00f2 0x6c01d80610a0e 0x5540a885290a4e) (w 0x3a7c4c1400386fe 0x1dbc568401b92de 0x33d201dc3bb0ce2 0x38c0ac4061826a)) (q (w 0x1814690804701c7 0x5bc50b41598c42 0x5be310860512da 0x1bc41d9835f1985) (w 0x181472442b78c0a 0xb4c15b88ea85a7 0x1dbc30e805b17ca 0x16c7e786051152))) (q (q (w 0x260a15bc15902de 0xb4e3108969195e 0x1bc416982b71325 0x5640b742b78c3a) (w 0x266c0d6899e82b3 0x16d40ac889712aa 0x56631082b70b56 0x1d9437281fd01c5)) (q (w 0x152408a88a481c7 0x1974661415982b2 0x5640a480c102df 0x6b64e28c8682b3) (w 0x484724415982b2 0x48631086051976 0x1d0400d8761031d 0xe8a00dc67500b6)))) (q (q (q (w 0xecc475418f8c3a 0x24744ff80d10b6a 0x1bc437283671326 0x6c72481fd80b6) (w 0xade0c7861d0c0a 0xb442db83d71721 0x34c40e387bb11d6 0x247446481b50b12)) (q (w 0x1d846cc8d2f06e6 0xadc0c7861d12f6 0x16d43ce8002836b 0x4844ff87a71052) (w 0xdcc30e86f113ee 0x9b400c8723022e 0x63c15b831900b6 0x18147248159036a))) (q (q (w 0x63e2a488a48243 0x6d607d8b0f1519 0x28e452c87ad1129 0x16d444580d51052) (w 0x225c31c80d105f6 0x1c8c0c781b5111e 0x56418c805b0dca 0xecc47641c78242)) (q (w 0x248450480d10b6a 0x2b640fe42d3932a 0x5f20fec3670de2 0xf344148a3914b2) (w 0x2b442da8b4f01aa 0x25f41dd80d105f6 0x240c4b78d1d130e 0x1c8c00d81c703fa)))))) (q (q (q (q (q (w 0x19d40ac805b0dca 0x2b644fa40d58242 0x71e1b1817d8de2 0x2b641c585631581) (w 0x1fac414841d0bca 0x228a0fec6f10032 0x16c37881b515b2 0x5641b1817d06c6)) (q (w 0x25f20bec0d50242 0x16c0be8895036a 0x7f20bec12102b2 0x37dc1e685ab19c6) (w 0xdcc38c87610a3e 0x1e9c317800283fb 0xa6441a8a4d149e 0xe08b85b507b2))) (q (q (w 0x27fc16cc6f119f1 0x1c8c0e381fd0006 0x16c13686f10032 0x25ea0e3c3730632) (w 0x3540be81c705b2 0x2bda06ac1590242 0x1b458f41218a92 0x3c42cd86511012)) (q (w 0x24b45358aa30206 0x2b644c983bb0eca 0x19ec54d417d8dca 0x1a7434f89fb0a52) (w 0x20a42f4870d15b2 0x5f464d85b50532 0x45c1b380470de2 0x56464f805b0242)))) (q (q (q (w 0xb644fd412181aa 0xd8c3788cea82fb 0xc0447541c7822e 0x21fc02e83d71192) (w 0x19fc27084d91722 0x20a45e085e9019e 0x16c0e387eb0f4e 0x18944fb811706c6)) (q (w 0xf54020822e80bb 0x1a7c5f583450a56 0x61451c8a3b0d42 0xd8c02d826d0de2) (w 0x2c946984041822e 0x384c120864f066e 0x2324067814b0cc2 0x1e9c414826f1782))) (q (q (w 0x35a458180410fd6 0x16cc2d685b711d6 0x18944fb805d0b56 0xc64d871902fa) (w 0x18142a48af7022e 0x643918047155a 0x16c13686f10dca 0x22aa001c3630632)) (q (w 0x327a020c8a50c42 0x56406a81210006 0x32bc66140038002 0xd9c0c7405d8de2) (w 0x17400d82b705a6 0x392402d86f10dca 0x1762a481148037 0x398444440d58036))))) (q (q (q (q (w 0x248c0da889701a6 0x6c02d800301aa 0x264c48e80d081a7 0xd9c56c40d591d6) (w 0x23720a5c6f10243 0x52c481896f01a2 0x52406081e701aa 0x16c372801b01a6)) (q (w 0x1524454401b8006 0x346001801b03fe 0x3a72069c1ad0035 0x6d445188950de2) (w 0x6c0ff80d101a6 0x11c00dc00300b6 0x52c49188c881a3 0x152408a8af703e6))) (q (q (w 0x34400d8003193e 0x76c33986908007 0x38c12a8ab51032 0x20459782fb0ede) (w 0xc02d89a30336 0x22a401d816e8037 0xc02d89a30336 0xb94623401b8036)) (q (w 0x120c72240d188ba 0x9fc0a080f11786 0x3c2412e8709151e 0xb943458ad481a7) (w 0x1b945f1833f01a6 0xc341a9803b0342 0x37aa069c70904ba 0x158c06880d30276)))) (q (q (q (w 0x2efc41484d70bca 0x41c0f985b51bca 0x3c2445e8897133e 0x115c4918f130076) (w 0x148c3918549022a 0xc00d81a104ba 0x34666e801b80b6 0xc02d8081037a)) (q (w 0x147439c40d39346 0x1d841388dc116fe 0x35618686e50e32 0x1efc58081c918dd) (w 0xc340788135019a 0x1b46fe8eee819b 0x8a4066880919aa 0x1afc49184571e96))) (q (q (w 0x96c1e887be819b 0xd5a071c45704aa 0x23ac07180cd1d8e 0xcb416c830d08ae) (w 0x22a406880d51976 0x177c2fd89a301a6 0x6c20a800300b6 0x2eba02ec05d019b)) (q (w 0x3463188b0f025e 0x3c9c19f86871aa9 0x2f8c309827f0216 0x2ebc09d804f0086) (w 0x299478481a10e12 0x1efa069c25d061a 0x1b9406980f11b3e 0x223a069c4570e12))))))) (q (q (q (q (q (q (w 0x344069891d05b2 0x105402e84571e12 0x16c00180cd0036 0x266c31089948037) (w 0x33600d804680bb 0x3467dd83ef1f81 0x97457b81b30102 0x3041cb81b281ab)) (q (w 0xc02d80d50292 0x30600d8aad019a 0x2e3c13c82bd1605 0x3a6433f88f281ab) (w 0x326c70a8bbf065a 0x354120802f1dde 0x7fc5328107079a 0x2bdc1868f0906e6))) (q (q (w 0x2ab40608549022a 0x97400d86e50a46 0xe02d8003019a 0x1e2200dc13b06b5) (w 0x339202dc7c708ca 0x212a060c5450006 0x13b400540cd8206 0xfbc5da40d589ca)) (q (w 0x42e17c8bb281c7 0xbec05080a904f5 0x3f147d7899112ce 0xf640a240a18006) (w 0x34c76a84808153 0x29dc08a80a1082a 0x24644f38faf1f8a 0xe06080030032)))) (q (q (q (w 0x3a8a00dc2650035 0xa050c25d0e12 0xdb454040038a8a 0x34e03488508183) (w 0x45c37e879d1b95 0x219a0a2c5b50df6 0x9da0a5c1f90402 0x9147af82e30726)) (q (w 0x1ec1098009010e 0x282c69b89dc82b3 0x25244bf8a111402 0x183c263829482df) (w 0x1b0c38f87210212 0x1da432f8c651d0a 0x3cec197417d87f2 0x63e186825d048a))) (q (q (w 0x68630187530c25 0x27dc312862702dd 0x1b44386416f8722 0x6d603c8e24835b) (w 0x27da0dec6d71b5d 0x1bbc47041c78daa 0x76e3778afc8393 0x2eba0fece910545)) (q (w 0x3ec47398a371cce 0x259457e8a81132e 0x1b2c18683150626 0x84e385892506ae) (w 0x2804109825d02cd 0x25fc37681330722 0x4e4733880282cf 0x280417d855d04ba))))) (q (q (q (q (w 0x27dc312861d1416 0xdcc4a4899711fa 0x1c344ee830d06ea 0x71e45386ed038e) (w 0x229c109c6ed11c1 0x27740b381c712ca 0x145a0b3c97f02de 0x3740a8416f966a)) (q (w 0x8a63b98e3a838f 0x1844307805104cd 0x13dc0d683c880a3 0xc44e898d06e6) (w 0x161438d86f10032 0x8be31289e0835b 0x18a44a0426593b2 0xdbc1af889484cf))) (q (q (w 0x224c1b3895284df 0xc4c7427184de 0x18744e5427b931a 0xade29f89c68533) (w 0x2bb414c89cd022a 0xaf62a2871b0b0a 0x21e2169c545138d 0x22740ec81ef1d12)) (q (w 0x2274470895a83df 0xb6616986f10006 0xd4c0dd86bf0ac1 0xc3477782551602) (w 0x107405487ea85bb 0x2732054c37307b2 0x275471682df8532 0x272a054c0030152)))) (q (q (q (w 0xc0649f82e38c4e 0xe2c054897505ba 0xc4888b03078a 0x16143918d250e72) (w 0x1fe416f40a98e36 0xb76001832d13aa 0x239405481ad0bf1 0x230c58181ef05ba)) (q (w 0xaf40018911113a 0x349439c848904f6 0x1c6c2c2872305b2 0x6b636a8c948153) (w 0x152c29f80a905a5 0xdcc1b3896e8153 0x7ec0f2886883df 0x256c00c895c857b))) (q (q (w 0xb661b7889e85a7 0x276a16ec6b11d51 0xdee4ec83458c3a 0xdfe4a0862313b5) (w 0x202a1c6c5c31385 0x3c48a80030032 0x25021c8c0130012 0x12044e543978fce)) (q (w 0x1dc465e8e910006 0xe8e0018910873b 0x1dc401d816d047d 0x1fa20b6c6e50b22) (w 0xeec01d84ab127a 0x189c49f423f861a 0x344c25280c3047e 0xe8c1ce821b0ee2)))))) (q (q (q (q (q (w 0x27321cec0031396 0x272c1ce81150c3a 0x14e41cb439d8006 0x8ba1d1c39d0602) (w 0x27641d1891502da 0xe7415b8539073a 0x10945808ab482db 0x1294061823e845f)) (q (w 0xb64540423f9a26 0x257442789e50dda 0x144c48a8f35047e 0x14fc0b680190ee2) (w 0x2bc475a831e856f 0x41c1b781510f52 0x10bc55a822f04aa 0x8fc4ae82b70716))) (q (q (w 0x32f446281d901b2 0x14fc48a889f1e6a 0x5b400c85130ee2 0x5b60b68019072e) (w 0x5b2117c6ed13c9 0x26920b6c54b0a7e 0x256a11fcb410032 0x2fb215bc6d70db2)) (q (w 0x1a74397431f8afe 0x11cc55c439d8e56 0xe9406b43a38cd6 0x55c01b850281af) (w 0x2a4a01bc0db02a2 0x18f41ce40db87ee 0xb5416b84e282af 0x25dc00c897485ab)))) (q (q (q (w 0x2a62e280a885af 0x1faa1d9c12d18d5 0x1c4c32043c99aa2 0x30c0a043cf8e2a) (w 0x8a6108822887a3 0x9f46e98075175d 0x34a1e9c63104ba 0xc4e440d380ea)) (q (w 0x20743a743d58032 0x8dc11d861487af 0xf7648a870708da 0x107e2eb85d1199d) (w 0xb4e4ae800305a5 0x4c404862713d5 0x223c217c00f0012 0x117636b877e88b3))) (q (q (w 0x23fc1dd86e709d5 0x8e46c2833488cb 0x294a233c235001e 0x2e6c386447386be) (w 0x8e43c644818da6 0x4f443a4239846a 0xc343738dc0890f 0x122e36b8c948913)) (q (w 0x10fa02cc37500b1 0x69a24ec4391462 0x1974425449f8116 0x42e1ff810a894b) (w 0x158c2bc8d850a41 0xc346df44ab8dd2 0x1ae43588e088973 0x12fe0f48b048977))))) (q (q (q (q (w 0x1c7c3908c731571 0x1d9c6fb865f0d86 0xa1c1fe83ca898f 0x96c13b44d986fa) (w 0x1324278862a89bb 0x31c40268c288993 0x1d40c744df861a 0x18c4097884101f2)) (q (w 0x27944ed818f9e12 0x138e48a86ed0dde 0x27620c7c915031d 0x63c1bd44eb8c3a) (w 0xd8c4bb836b12ba 0x63e30b8373113e 0x36f40678ddb1189 0x3a9472345038666))) (q (q (w 0x239c0f6850306fa 0xf346fe8eef1c2a 0x96c0348ae506ae 0xc3448a812f0976) (w 0x12ee4f289c713ae 0x91442086310689 0x140e4ec830d066a 0x278c5138a6f1c31)) (q (w 0x239c1ef85030dce 0xdac4ae84e31c2a 0xdcc44f836312ee 0x1d044e389d70c2e) (w 0x141678483448a07 0x185c4ec8503025a 0xd8c4bb8373113e 0x2102281c36b12ba)))) (q (q (q (w 0x227c28180eb01f2 0x140e1b5895d06e6 0x3c244f0862113b5 0x1d04281812f0976) (w 0xd8c4bb836b12ba 0x1b5c30b8373113e 0x4bc77044bb938e 0x12ec0c789e48a07)) (q (w 0x49c0978840831f 0x115c4ec85050977 0x25dc1b5895d031e 0x185c1b9889f06c6) (w 0x31e07d80c6831f 0xdcc282c54b113d 0x19c52b418f831e 0x1aac3568b9680cf))) (q (q (w 0xc9636e8785064a 0x141e00c85711431 0x142e3f483130529 0x275228dc1391a05) (w 0x1dcc568451d8a76 0x3c140508cba8a4b 0xdbc4a8896d0482 0x28622b4c93306ea)) (q (w 0x15a44f280031276 0x30c06481a68ad3 0x16162ab81888aef 0x15a628e856913a9) (w 0xd9c0018dcf1431 0x261c28e89e513aa 0x210c4cf45698ad2 0x286436986f10ad2)))))))) (q (q (q (q (q (q (q (w 0x275428e89e50006 0x10ee153843a8ad3 0x27542b48549115d 0x22bc2a489d48ad3) (w 0x16461b6893a8b13 0x3df22d6c7671a29 0x16d46b245bd8c9a 0x11bc234800a8bbb)) (q (w 0x11be16680ac88d3 0xa522f1cbe70ead 0x188c49a460b8596 0xab4305462b92c6) (w 0x13dc1be86990d2e 0x23fc17d843d087e 0x642305cae70c56 0x1c9c392838b1aae))) (q (q (w 0x218c42e87b51482 0x310431e86550b2a 0x44c57382fb1566 0x224c45c88db0b82) (w 0x182c110821b0422 0x25ac36987110c56 0x2b9a0c8c52305a6 0x19ca0c8c1910ee6)) (q (w 0x1c2305c68f05d2 0x13fc6c8407185f2 0x1782315c5710dba 0x18e636e85711692) (w 0x193e10a8cb91efd 0x204a305c60b0d31 0x373c4b546518cc6 0x4f438585368cd3)))) (q (q (q (w 0x11be26a846e8cd7 0x2582338c54305a5 0x150c4ae467f8bfe 0x1a862898a608d1f) (w 0x37da355c7051899 0x13842f346ad8ed2 0x395420f8df68bcf 0x326438c87610cbe)) (q (w 0x1a0439c441f85a6 0xadc38646818e7a 0x25b437682d30a76 0xc2215bccc3083e) (w 0x262c12e8f111b42 0x10fc4a9853f1032 0xd9c3b782fb156a 0xadc33888930686))) (q (q (w 0x330c383846d1ac2 0xb4c64c88ff1f6a 0xc26381880c856f 0xc2220fc2ff1cbd) (w 0x254a184c6650bae 0x19541e683671eee 0x29642ca8a270546 0x256a332c6ed1052)) (q (w 0x1c0c62646718a76 0xc5409c83568d8b 0x13fc54446cf8e16 0xbfc05d46d18ae2) (w 0x5ec5a946fd843a 0x1c763698eb08e27 0x3aac21083db073d 0x2cf21cfc1ff071e))))) (q (q (q (q (w 0x1c643ac8c830596 0xb2616480ac87b7 0x42e400810b0ee9 0x108629885350ebd) (w 0x202a298caab0839 0x362229ac12f024e 0x39a1bec37d053e 0x19a073c6b50d62)) (q (w 0x1bc411744ef89de 0x1c960fc8df4845f 0x1c9e38484750f61 0x1c5a287c50f16cd) (w 0x222238bc1750b8a 0x1c2400d472b8742 0x1cbe30b88968037 0x315239cc1e51161))) (q (q (w 0x4fc62a473d825e 0x2e844de84108e8b 0x3f47e14411861a 0x6444f474b81da) (w 0x644a0474f913a 0x7a44744753927e 0x3843d2475b90fa 0x31f445c40e190b6)) (q (w 0x1dfe4b5895b1126 0x1406280856b0aa5 0xd4413f83131461 0x154e1e980810aba) (w 0x2322066c0f10199 0x9742a9456b8c4e 0x1e061bc87868aa7 0x1c86361872102c5)))) (q (q (q (w 0x24aa031c12b00c5 0x268c04cc099136e 0x277c3c2c7410f07 0x1e261a1870c8f0f) (w 0x1e5608e82b91529 0xca23cbcc0b1a11 0x1d9450f43298dce 0x15e02b8aac8f33)) (q (w 0x12ea233c6e908cd 0x1ba456744bb8266 0x1c4e18b87128f47 0x3323d2c3f51601) (w 0xedc1ae40cd81f6 0x75e10781d686bb 0x26ba3d5c20b1e31 0xca401d47ad8dfe))) (q (q (w 0xca638f838c8077 0xe0a06dc13d01b5 0x1d8418343838d66 0x5161b08144860f) (w 0x38aa0bec70502f9 0xe94070438d89c6 0x138e316878081c3 0x3d0a250c62f0941)) (q (w 0x1aec19f462d9d96 0x536143814c867f 0x362a143cecb0821 0x8140d444118ede) (w 0x126e08b849a8353 0xb5218fc6dd063d 0x1bdc35442838506 0x1aa637b8d9485ab)))))) (q (q (q (q (q (w 0x22a2141c28305b5 0x13fc63a81071e12 0xba16dc019115a 0x2bdc45485ad05e2) (w 0x3a442f782db115e 0x3b541c2837308b2 0x73405045ef8a96 0x17bc44588a91e12)) (q (w 0x3b541c283731d22 0x182447641cd8a96 0x281c30e89fc8bdf 0x4ec7318cee8c13) (w 0x22bc16d888b026a 0x22a42638f090142 0x152c1c28ed515ee 0x3a441b98459039a))) (q (q (w 0x168452d8594839b 0x2acc620863d0caa 0x2224445857f0b82 0x39743b982fb1496) (w 0x64456888f15ee 0xb6e0e68e91112e 0x3d1430e87091195 0xe161dc88bb1192)) (q (w 0x261430487091e89 0x641c5838517f6 0x3c141208de6870b 0x3284304852504ba) (w 0x28dc7184595930a 0x97405083ef1e0a 0x170418f478180ae 0x22ec5ec88dd169e)))) (q (q (q (w 0x1bc464f8e5d1496 0x2f8459d8ca2863f 0xf342e081130f63 0x11c52585250bde) (w 0xe142ca831f0f02 0xd9c748801900ae 0x17043d8431f85b6 0x33bc03c8bae870b)) (q (w 0xe1446f81350276 0x3c240508107079a 0x241c4ce81ef0336 0x3a4400c82db063e) (w 0x2840cd42db839a 0x165617881b2863f 0x9e43d8cbcb0335 0xc7c53682410b2a))) (q (q (w 0x241c0f7899f06ce 0xc7e7488c2d112e 0x16563c083f91975 0x1ef64c38367115d) (w 0x2ec44c2857f0695 0x1b5c00c83670462 0x16b2118c1d909fe 0x2bdc1a5c4c70992)) (q (w 0x114067826b0462 0x50c197827900aa 0x10942148241163e 0x3b6c4ef83ff07fa) (w 0x177c2ca87bd1dae 0x73416d831f00ae 0xd2a0a1ce910a46 0x15c4548af718ca))))) (q (q (q (q (w 0xb6c18f87bd1d22 0x13dc2d64231839a 0xd9c64f8e4905f6 0xb6c18f87bd0462) (w 0x3d12118ce91039a 0x11c65d85250e0a 0x15c0a182310f02 0x73474882db063e)) (q (w 0xe7430088a28287 0xe9454e832510aa 0x3b3c4448b930afe 0x22b44578893075a) (w 0x15c0a184ff0032 0x29c22442319d22 0x330c1fc825d1e1e 0x1dac3bf880f1472))) (q (q (w 0xdbc4a9896d0b7e 0x144c378823106ce 0x29e0a18e910032 0x2224559863d0e59) (w 0x1c443b982fb0cde 0x6441b788ad0082 0x15c0a184ff0032 0x2e2a0c8c0a71d22)) (q (w 0x1c44642857f074a 0x8c61b788ad1112 0x1a6216dc3151e1d 0x13dc3b982fb1b02) (w 0x2bda18fce911932 0xc7c1b782310cde 0x15c053819104ba 0x3a4427f86d70032)))) (q (q (q (w 0x225a053c14304e2 0x7340a180a70686 0x25aa053cb150a96 0x3c1478741438546) (w 0x184415d80508323 0x1c7c26640518d26 0x17145bd41cd8ece 0x32c454a42318b0e)) (q (w 0xeb65368c8e8697 0xeb2214ca6d1c69 0x1e1453643ad8e0a 0x27f4313894e898f) (w 0x133663285ac8993 0x262c6b086b50e61 0xaec30845258e12 0x180638086c30c76))) (q (q (w 0x2972337c00b1f85 0x1404320472d8af2 0x20ac2718379031a 0x196432d84230bba) (w 0x2d642b8862b1826 0x63638886f707ca 0x2764280c0191395 0x12de32684b68c83)) (q (w 0x263a32ccf0506a5 0x18da32dc98d014e 0x3e419746378e22 0x13be04684ee8eff) (w 0x1e1600c80031399 0x15e45e947bd93b6 0x31c465838b0f83 0x12823e2c30d1a9e))))))) (q (q (q (q (q (q (w 0xae4262829b06f2 0x2d645228d670846 0x1c442da86f7031a 0x3d46af418d8ae2) (w 0x7840f588cb1102 0x2a423e3c9e903b2 0x15c43e3818d186a 0x1c4436987c5139a)) (q (w 0x26c42918785140e 0x16d437b84150632 0x6364f48c711412 0x1e164a78003127d) (w 0x15860ba85870ac1 0x25ac3e2c7810c11 0xdd41b781810f8f 0x26146a18b15133a))) (q (q (w 0x3dc429247c980a6 0x25ac75380f5061a 0x20a460d80e511a2 0x24bc6f2825d0c62) (w 0x29c4f887c9115a 0x185c64a47cb8e12 0x182450c86d70f96 0x1f2c6ef89848f97)) (q (w 0x15cc2af47cb8dae 0x200446888f51922 0x20452f8bef1efe 0xd944b5894f05f6) (w 0x2614304848b06be 0x22b437884ff125e 0x1f3605389f10f92 0x23d23e3caa90f8d)))) (q (q (q (w 0x3cdc46887c70f72 0x1f34264892f05f6 0x13fc65087cb133a 0x28642da87c9115a) (w 0x32423dcc0a713e2 0x16d427f88f50f8e 0x1ee43bb89f11432 0x12123e3c4c9014e)) (q (w 0x135c37e82810876 0x20ac4428eb700f6 0x11746c88a8703ee 0x41c3e38e0d019e) (w 0x13fc5dc8a2b08c6 0x28642da86f10dae 0x1ddc264877505f6 0x15cc3e488ad0f72))) (q (q (w 0x10ee05389f111a2 0x22142b6824500e1 0x7840fb8d0f11ea 0x2ea44b580cf03b2) (w 0x2a1c4148b6908ba 0x234421d881b1472 0x27c450c85b509fe 0x29c3dc87770992)) (q (w 0x25aa21dc7c9115a 0x4b452a898506be 0x974304445d925e 0xad409388271cce) (w 0xd2412785a8856b 0xad44c283e71022 0x343c083845d11ea 0x13243ba82fb0b6a))))) (q (q (q (q (w 0x1ee43bb843b042a 0x20843ee87c9115a 0x1b5c3868b5d10c2 0x29c4f88a190de2) (w 0x96c1af8984856b 0x3d74413896b04fe 0xad407980e901ea 0xbec37886d70e1a)) (q (w 0x1ee43bb84c90eea 0x10ec3e488ad014e 0x9fc12f860881e7 0x343c0748f5d104e) (w 0x3cc515810713da 0x132417d843b042a 0x16d43dc87770eea 0x1bc405389f11432))) (q (q (w 0x4a2079c7c9115a 0x1edc6e98e47053a 0xad619d892f104e 0x30ca21dcdfb1339) (w 0xf4e49783d3163a 0x90c15a86310c11 0xbc30442b587a6 0x24bc21d8985056a)) (q (w 0xad607987c9115a 0x197c0408b2b1969 0x182465082fb0ed2 0xad407987c9115a) (w 0xad630b870c81e7 0xc12079c0f30991 0x10e414f85e31822 0x1d62182c3f9087a)))) (q (q (q (w 0x69a1e9c71f0baa 0x1da468a417782ee 0x3cc2a189e28877 0x2ea222ec54913a6) (w 0xc34593456d83c2 0x1a6c2da85288bc7 0xefc0df46178d3e 0x34612e80d0837f)) (q (w 0x24ea1dfc60d0841 0x12d4329442186e2 0x16d43ca44b5855e 0x8ce37b82328c1b) (w 0x108a318c5b5106d 0x1a6e1ef81ed0b76 0x125e24684970b45 0x16d420c860716b1))) (q (q (w 0x90c4b844198df6 0x1d663698d408df7 0x335406880791135 0x4544b5893b1916) (w 0x22e446d8bc70f6f 0x25ac2b8895b0af2 0x30940a047b9822a 0x344365831506a2)) (q (w 0x24ec6458f0f04ba 0x1c241e687b90362 0x25ac3ac89550a46 0x1f3a3e3c149022a) (w 0x6dc39f84c1007a 0xfdc3dc403d8226 0x20bc2f4803d11b6 0x217c43087b51672)))))) (q (q (q (q (q (w 0x15d43e3874910c6 0x1c4437686050ace 0x25ac3ac89550b6a 0xf64b28149022a) (w 0x17943328c8b1275 0x52408a896b007a 0xb6c645403d8b6a 0x4544b5893b0f6e)) (q (w 0xf40f388db07ee 0x4544b5875912aa 0xd0a01ec96d0292 0x25ac12e82a3063e) (w 0x25ac0fe8149022a 0xf44af8149022a 0x11d4785403d92da 0x1b3c733889b027e))) (q (q (w 0x6b2089c25d05f6 0x32644b081130686 0xf64b6803d12ba 0x52464582b70285) (w 0x325201ec03d12da 0xe14530411386e2 0x25ac068895507be 0x2574169807511b6)) (q (w 0x41c0998cb3025a 0x24d401e889312da 0x320449a85531902 0xf647f803d1126) (w 0x4a412e86fb15f1 0x1e220a1c03d11fe 0xc544ae8c290de2 0x32cc44d88930272)))) (q (q (q (w 0x32ac498802f0df6 0x97401e88ff0286 0xf623681a0805f 0x2b6a017c02f1f39) (w 0x25820a1c2950c76 0xefa017ccc3005e 0x1e2c22485370d8e 0xfe438581331cde)) (q (w 0xbfc27d8c5a8343 0xb6e15b8668836f 0x1f7459c8a510691 0x325218fc86310be) (w 0x25ac36986a104e2 0x14521a1c02f056e 0x213440785a10cfe 0x256c27f85710da6))) (q (q (w 0x257c15b896b0686 0xd246ee8c948693 0xbc4a984ff0b6a 0xd0c4ad87110da6) (w 0xd0e15b896b12be 0x2574017854304e1 0x25ac3698c950686 0x9c46e742b7856e)) (q (w 0xb4c4b5802f12a6 0x1da473e43438a46 0xd0c2b88a608693 0x148c169896b12be) (w 0xbc6ef8952877f 0x148c169896b0da6 0x25543b48ae085a7 0xadc4b68fb505a6))))) (q (q (q (q (w 0x2982169c6750686 0xd2445c855f09fe 0x25b47da86f311fe 0x47c1df8343056e) (w 0x257c169802f12a6 0x25544e283e2856f 0xbc4a982d3056e 0xade64c83bf12be)) (q (w 0x36dc4a942d38d1e 0xb4c1388671005e 0x9c615b895d005e 0x10ea157c2af1885) (w 0x29c4ae42b785f6 0x9c42a3854112b6 0x254c1b382da84e3 0x9c4449402f805e))) (q (q (w 0x38542b6402f805e 0x3ac420427191ce 0x72c04e80891abe 0x10ac1f880b90176) (w 0x2072044c91517fa 0xbfc13242d3986e 0x135c03e82d3086a 0x224473891517fa)) (q (w 0x227c43d88e700fa 0x7cc0fb81e109ae 0x17942f0898f03b2 0x23142b9882f1b76) (w 0xa4c630408993ae 0xeec31989a905a7 0xb4a16dc2210dce 0xb4e17d83bb0dce)))) (q (q (q (w 0x20459782c307ad 0x15cc3708ce7019e 0xe5c2a489c713b2 0x76410589e51c2a) (w 0x10fc46283cd187e 0xb4c4eb8b31086e 0x1b9c1dd876f05b6 0x385466d42c3922a)) (q (w 0x58414042db93ca 0xb6c4ef8241065e 0xf3417d8915071a 0x1054585857903b2) (w 0x85446282c308ba 0x24545688abd1002 0x1a4442a815682c3 0x371c33385ab0112))) (q (q (w 0x15e44e38d6713ca 0x2c2c21288e70a92 0x10540ec820b0442 0xee4462838b05f6) (w 0x58448a881d0da6 0x204a044c2c308ba 0x10f416583b705f6 0x24540b0881d0112)) (q (w 0xd12044c2fb0586 0xdda0abc3ab1f8e 0xae41f3879f0fbe 0x2dcc211829b072a) (w 0x7841f28b590db6 0x1b4c11789dd04e2 0x239c2b889e50e22 0x160443d41619c2a))))))))) (q (q (q (q (q (q (q (q (w 0x2d6c0f5828d09ae 0x1cc44bb82db0d6a 0x276c1a6804d079a 0x2adc68784351666) (w 0x231407a82150c3a 0x55c04f88e702c2 0x24540408b2f163e 0x9b40a484150632)) (q (w 0x1da411789e505f6 0x11742a489c70ae2 0x2243b989d70586 0x2c5c017408993b2) (w 0x58640e802e82af 0x276430e801d13b5 0x24541d78c61156a 0x9c627b84cc803b))) (q (q (w 0x2d02161c3bb005d 0x34d2165c5c30b96 0x1ba440e83d70f46 0x11fc30942db925e) (w 0xb6c52f82590cc6 0x182465082fb151e 0x15c468842db8006 0x15cc4e943439186)) (q (w 0xd0e1a18579068b 0xa1a162c65f0589 0x14021a4c6b70d7e 0x26c3d3438d8006) (w 0x24a4017409b8de6 0xefe186878c875f 0x274a1f1c1251f85 0x10fa212c9e301e6)))) (q (q (q (w 0x138a23ac3bb05a6 0x15c428b44c18c1a 0x8ae06e822a899b 0x3732280c5b50c55) (w 0xee41a185dd0d3e 0x16d429184250716 0x154e2e285608687 0x1586001801913a1)) (q (w 0x2784053854513a1 0xd9c15145678a7e 0x15d62db8de28adb 0x27842b0893b1429) (w 0x38343d583e28b03 0x1e1c3e9888287c7 0x373450b81d903d6 0x23cc62c85b71452))) (q (q (w 0x28542b886f30676 0xf8a2e1c4ff0ac2 0x14aa1f1c32f048a 0x20c73a87cf0236) (w 0x28e441581971ae2 0x2a1c2d980350f66 0x15947e18817101e 0x33c07c8b711b22)) (q (w 0xe240b5817b07c6 0x1dd4441872103ee 0x20041f8810b119e 0xeac18785c314e6) (w 0x27ec0238fc70c3a 0xd944a68ba7163e 0x282c55681490b02 0x2ba401786f31376))))) (q (q (q (q (w 0x159c4f785710da6 0x278427f8561142a 0x20e10b88aa806b 0x27842b08a15006a) (w 0x15840418a14806b 0xd9449d408393c2 0x27442a480828217 0x28844e84035806a)) (q (w 0xde6ae80368107 0x22ac1b3853b0105 0xd601a86f30a86 0x2d1429684af1a91) (w 0x2faa019c32f0066 0xf9c2dd869d1b72 0x4441b386f31d7a 0x29ac664832e8107))) (q (q (w 0x892088c3bb1a1a 0x1c61228a2500e2 0xbc0b5c781008d 0x5ee6e180351306) (w 0x65e55486a51501 0x12be04080d1008d 0x4e457c81c91409 0x2812295caad000e)) (q (w 0xa5c47086ef01a2 0x370c25788ab0a56 0x160401a898302f6 0x370c25788ab06de) (w 0xd601a898302f6 0xbc0b5c16b1b85 0x29c2a489d082f7 0x12be0da8652852f)))) (q (q (q (w 0x2fca295c2f50b79 0x1bbc4ed452d814e 0x8bc38645618de2 0xe5c05383008acb) (w 0x1e40688f488acf 0x159c22d848d000a 0x227a22dc53f09ee 0x116a2b3c89d014e)) (q (w 0x37fc005445b8a8a 0x16063b983f90652 0x27522e1c6d30ac9 0x2aca2e2c9e5014e) (w 0x1dcc0b682fb095e 0x151421285c503fa 0x5b429f845b0b02 0xa8c2e241fd806a))) (q (q (w 0x245222dc16d084a 0x230a257c911014e 0x26922c0c8c5014e 0x37fc2e5cb41014e) (w 0x1dcc22d83f90652 0x1836509802e8653 0x18ae022804306a1 0x228a194c5450651)) (q (w 0xca401a46338c3a 0x1ba41ae86528653 0xbec559816d061a 0x3cac451463b8ee6) (w 0x18ec017836f1b02 0x3a4417d8ab30a96 0x15fc4e3463b8ee6 0x29040a785a10a5a)))))) (q (q (q (q (q (w 0x1d1c431885d0f5e 0x33c2e283cd0e22 0xcbc68d8ad100aa 0xbec15482ad163e) (w 0x5b4212863d0452 0x7643b98f350b02 0x1e042b080571982 0x159c1b7802f0ca6)) (q (w 0x310455986550c76 0xca474882fb0a96 0x14fc01a877302da 0x276c05389cc8453) (w 0x14b6748845a8653 0xca4138852b0322 0x6463b983150a8a 0x151474885c30849))) (q (q (w 0x170e0b6827101a2 0x10c2e185450651 0x182a0c8c191091e 0x1234256852b075a) (w 0x13dc3b985f1090a 0xbc1b78dae895b 0x159c256c4ad1426 0x1dcc097804f0086)) (q (w 0x18140b684250da6 0xdbc344845a8b87 0x116e3b98a13005e 0x109436987730959) (w 0x1814246847702da 0x1b4c7488dae88ef 0xa62256c16d084a 0x215c3d7814f01b2)))) (q (q (q (w 0x1aac1c585c50e3a 0x18f478285f1086e 0x2acc295858103b2 0x12b417d8f3508b6) (w 0x49c2b3847700aa 0x1dcc0c885c3091e 0x5b42a28425020e 0x19ca0a7c545095e)) (q (w 0x1e94620852b0252 0x12343b982fb15f2 0x1b4c6d783288253 0x4a4748816d084a) (w 0x14b4249814f095e 0x15140a784af0252 0xd40fe82290a7e 0x53e27f855e8253))) (q (q (w 0xba0c8c5791e81 0xeec60e41fd8076 0x29e2114c76f0076 0xdbc47086a70d46) (w 0x6c417d864688b7 0x1f941ba83eb0302 0xf3415c879f0546 0xe2c1d383950c7a)) (q (w 0x291421186550c5e 0x1bb420a8d9716e6 0x62c38886d30292 0x16d41bd439583e6) (w 0x238c038843488ef 0x23f466f8d330272 0x337c2f74071861a 0x11de2dd878108ee))))) (q (q (q (q (w 0x11dc246c9570ef9 0x4a419d8035072a 0x1b4c3768741005e 0x1bb43a0848c872b) (w 0xee446244778da6 0x14da246ccdf1a02 0x144409c8b1f08fe 0x289403888e31e0a)) (q (w 0x22c438588fd0772 0x1c62d5830d1c2a 0x337c24682071189 0x11dc17d805700e2) (w 0x4a401a85bb0b6a 0x3402038c1490e82 0x232a23bc3b9040e 0xae4271448d8ab2))) (q (q (w 0x359c6cb8a450846 0x17ba256c71103ce 0xbec3c0848d08ee 0x1bb436984ad005e) (w 0xe0c611448d882a 0xfdc186847718c2 0x12be2b588b68707 0x23e44cc881d0706)) (q (w 0x2ef41fb8bcf0e12 0xe5403884ad091a 0xbc1868035082a 0x12ba038c6d30dda) (w 0xe0a1cac0710af2 0xe546a783b91222 0x1c42b8802f006a 0xf5c09a87a48707)))) (q (q (q (w 0x1ba45ee8d85002e 0x15c51a84771186 0x15e41c1830d05f6 0xd401780710ae2) (w 0x24fc3c082de8707 0xe566a789cb0c4e 0x1afc28681410c59 0x95459744778dd2)) (q (w 0x11dc25584831bda 0x2e841998335103a 0x14ec374830d1b0a 0x1b478e44778af2) (w 0x11dc1fd8375116e 0xe0c1ca88b51186 0xd403885710af2 0x5243768741005e))) (q (q (w 0x109416d84c880e3 0x1f1426442db93c6 0x22b2038c02f00e2 0x1e04454438388ba) (w 0x1dfa1cac02f1f4e 0x188c0c64477848e 0x1f941bb83eb0fce 0x1f0c3cf82a30fc2)) (q (w 0x18bc15c829b18d6 0x29145b983cd06f2 0xcec20a84231b2e 0x1c4436986ed005e) (w 0xee46878cc4831b 0x15e407b88c3042a 0xdde01785630ae2 0x7ac43f862710d9))))))) (q (q (q (q (q (q (w 0x7646878d5f177a 0x189c0f088c887d7 0x31543394483977a 0x1a4c166846f09aa) (w 0x13ec37e80b9055e 0x3d40b28e3905fe 0x6340ec83eb01f2 0xc3470a854906ee)) (q (w 0xbc1ca85430e82 0x20743d28bce82cb 0xbc1fb8351046e 0xbd417d8248831b) (w 0x63421a8eaf100a 0xd401783f71446 0x5941fb820b0766 0x4a40178035072a))) (q (q (w 0x20740ae843482cb 0x2c3c2d48255069a 0x15c40a7418d85f6 0x12ec29a88e3002e) (w 0x49c097812d020e 0x373427f8300829f 0x15c42bc88c2855f 0xb341578396859b)) (q (w 0x3854376830d018e 0x15241a142af8e82 0xabc1cb83018dda 0x41c2a181d9042a) (w 0x1f044624343825a 0xdde1dc838b11ce 0xc041fd84830301 0x1b4c37683b906ee)))) (q (q (q (w 0x4b470a81070e22 0xbfc71c43018e82 0x91c78282af086a 0x1bb40a780090efe) (w 0xc34063812d020e 0x1ca42608a26829f 0x2d7452088610b42 0x1b4c37685271036)) (q (w 0x121423183970e22 0x168c12484ed00ee 0x69c2c285570516 0xcc1978563192e) (w 0x53c0c580f509b6 0x6341a18301018e 0x4b409781271c2a 0xe542a18165020e))) (q (q (w 0xd420a80710706 0x1d04017830d0252 0x3ebc3c08ce48067 0x1de1ba83fa80e3) (w 0x1c20a7c70919c9 0xce01781290066 0x10dc5688c651439 0x3d143d08bd080e3)) (q (w 0x137c6148071103a 0x27cc38283f91c82 0x1a5a0b2c30d1232 0x70c0ae822509f6) (w 0x1da458b8a2f18e2 0xb1c1d58c610772 0x95462b8237103a 0x8dc40e8f0518ce))))) (q (q (q (q (w 0x379a0c6c3b7061a 0x30a40308c57048a 0x7846ea4061861a 0x18470a88f70abe) (w 0x1bac385810713ca 0x1b4c2bc8c6706a2 0x234c40e8f050cb2 0x63461489331432)) (q (w 0xc341c583b9076e 0x16546eb406182ca 0x32ec0508dd682cb 0x2664038416582ca) (w 0xfe43b484df1852 0xcc03081650e0a 0xbc1868129006a 0x89427d8d628067))) (q (q (w 0x192c2de85a50ff6 0x32fc6a281a30492 0x344c23a82d30452 0x1b9c01d83bb1a32) (w 0xc3401984650ede 0xce0948035005e 0x13ec5a0853d0449 0xfdc63b869909ca)) (q (w 0x1c6c1f78c610b7a 0x1cec2cf80030e6e 0xee3b78f050c96 0xac412580d50d31) (w 0xec2d28c77034a 0x31842de87370e36 0x3c14325873b07de 0x15ec019403b8ede)))) (q (q (q (w 0xe42aa853680c3 0x3124693846d069a 0x1bb43778e69045e 0x1ac435a86b700c2) (w 0xcc18c81290076 0x1cec1f78c610b7a 0xd43b78f050c96 0x25cc6d082248077)) (q (w 0x34412e808108fa 0x32f420884cb09f6 0x3c14630864b0076 0xfbc01a876f0252) (w 0x31fa01dc3f507ee 0x2ad401d406180ae 0x2f3a01dc3f500c2 0xd43b7803b15a2))) (q (q (w 0x3561ea89d680e3 0x10dc17a815d1181 0x183a0b2c76f18ee 0x11b439d870f0d0a) (w 0x6ec1128141033a 0xc4c07180c909a6 0xbfc17a8c611182 0x1c243b78c77086e)) (q (w 0x189c69840e382ca 0xcfc146852b1d42 0x1c2407186c30e36 0xec568812900e2) (w 0x2aa038c0350ede 0xd6c0e0804909f6 0x88c36582cf0d2e 0x1c24084866304c6)))))) (q (q (q (q (q (w 0x2f3c174876f18ee 0xe344ec4049956a 0x1c401d80488157 0x2ad4174814d006a) (w 0xd4019831900e2 0xda444a403b80c2 0x18600c89d68093 0x38e14f82a504f1)) (q (w 0x42646180191189 0x6fa0a6c40918cd 0xfc32b416587f2 0x1bdc5dc86bd1456) (w 0x81c444418d8b6a 0x17ac2db85791116 0x19e20cec1d90bd2 0x16140d341a38dba))) (q (q (w 0x165c2c3800a834b 0x6fe1d881ae8377 0x33420e0c7251175 0x2dc20e1c8c301fa) (w 0x92600c80f30dba 0x632125c2ad0ca5 0x2a5c3d68515003e 0x21344298a3914b2)) (q (w 0x68c27f85710dba 0x1844e4418d8b6a 0x6400188e480c3 0x15c40c686368347) (w 0x28c20681d484c7 0x19841d8849e83ab 0x5d638f81751c5a 0x7540d3808b0cc1)))) (q (q (q (w 0xab608b8d9c851b 0x2e405982a1012d 0x2ce008866e812f 0x2e62cb8f6b0b0e) (w 0x263a059c0150165 0x1792150c98d0032 0xda44e342af8e9a 0xb3e1ac8d068563)) (q (w 0x3b22169c2f91afd 0x29641a5430183e2 0x145219fc6f51472 0x6ba1a1c4ff0ae2) (w 0x28c05284470172 0xc4014802d0176 0x2b5a014c087040a 0xee4017402d97e2))) (q (q (w 0x2962e88ea08063 0x1e1205cc6f30219 0x60429d89411276 0x1d4a05cc0b9127e) (w 0x43667689410006 0xb432480a50ea5 0x1d9447d83f30e76 0x1e644c08dc30e32)) (q (w 0x24ea016c5630e0a 0x24dc016894f0302 0x81629d8940814b 0x253c2b8893f014a) (w 0x370a016c937005a 0x1c34377894702fa 0x29636988fb0302 0xbc019867502d5))))) (q (q (q (q (w 0x296052893682d7 0x370a1a5c53b127d 0xf042e88ea115e6 0x253c3b287991302) (w 0xba052c937014a 0x12c449f8d17032e 0x23643b281810b36 0x65c1a54359821a)) (q (w 0x3a841ac8a6b005e 0x4342d585d111b2 0x4360c087991302 0x116c01785331a65) (w 0x65e1fc853d1122 0x24fc5d486db1289 0x253c0c085ab032e 0x19f41674197821a))) (q (q (w 0x22440c08b650902 0x142422f8e76859f 0x201c4a682cf127e 0x137c51781070272) (w 0x224422d802f1a66 0xfe447d81970342 0x65e45b810d129e 0x236444885d90341)) (q (w 0x169a1a5c1e103e6 0x4342ef81970a76 0xca0cbc8b70696 0x41c29d893f059e) (w 0x52422d802f1a66 0xd2c086894f07f2 0x175c750410d916e 0x43444881a10ba2)))) (q (q (q (w 0xb449b80a5032e 0x24ec36b8784805b 0x29637881810e1a 0x252a086ccbf005d) (w 0x2944a041978bb6 0x254405c802d0343 0x2e633a8dc2805b 0x2f3a167c6b30d5d)) (q (w 0x2e44a688fb04e2 0xb6016894312a2 0x25040538545127d 0x122c016434b8a7e) (w 0x122c49f43598302 0x68401681810a76 0x385c53f80d6805b 0x686080802e81af))) (q (q (w 0xdde33383810ead 0xba1c0c5d91ad5 0xe6c3c840f581ea 0xc46188802e872b) (w 0x1efa080c101037d 0xbc3ff85a904b2 0xd9c1af8a8f113a 0x244414c8cd70f7a)) (q (w 0x148c00c82fb0dfe 0xece3788cd6837f 0x272a1dcc9c11d79 0x38f44d243bb8c4a) (w 0x23417583b48783 0x139c11889a515e6 0x83c48884fd0eda 0x1d2a046c18b0b32)))))))) (q (q (q (q (q (q (q (w 0x2bf44c642eb80ce 0x1d8c4ea86ed0ee2 0x2aec04582ea87d7 0xee44ba84071dde) (w 0x244429f854b0ace 0xbae0c58599041e 0x6a2206c4f309d1 0x1c5c05941a98e96)) (q (w 0xee44ba813b03ae 0x152c277889d05d6 0x27540d4809d09f2 0xbc56183c70672) (w 0x2340c58599041e 0x17dc054840c811b 0x83c1f585f88153 0x2a4046818b0b32))) (q (q (w 0x29dc470889c8153 0x17244ea89c70dee 0x177c04680a90b9e 0x354c1d08cf6811b) (w 0x215c5c340a99dfa 0x662059c6dd102e 0x2ce2bf80b30f66 0xba0ccc3c3005d)) (q (w 0x90401741a9848e 0x906198802e841f 0xba123c335005d 0x288c01742eb905a) (w 0xcce199802e8663 0xba19ac3ab005d 0x3ec0174339876e 0xcde19b802e81f7)))) (q (q (q (w 0xba197c32f005d 0x3f401743ab944a 0x3b6076802e81fb 0xba075c0eb005d) (w 0x3e401740f181e2 0x40e081802e81f3 0xba1dbc6e7005d 0x91401743b98dd2)) (q (w 0xc36186802e848b 0x932187c30f005d 0xcac017424d8632 0xf0e1e2802e8657) (w 0xba1e2caff005d 0x2e3c01743c7963e 0x10465b1802e87d7 0xba1d8c3b1005d))) (q (q (w 0x30ac017444798e2 0x11be5a6802e88bf 0xba23ac877005d 0x207c017447d9742) (w 0x1236581802e8907 0xba24fcb57005d 0x2eb401744ab98c6 0x12c666c802e895b)) (q (w 0xba149c293005d 0x349401744c1924e 0x132e689802e8993 0xba269c5fd005d) (w 0x26fc01744d599be 0x139e6c2802e89b7 0xba274cd87005d 0x2ff401742e785ce))))) (q (q (q (q (w 0x14265ef802e89df 0xba28accc5005d 0x2a0c017452d9ade 0x14f63ff802e8a67) (w 0xba2aace29005d 0x35b401741b98372 0x115e22b802e8ab3 0xba2afce59005d)) (q (w 0x1e6c01745679d5e 0x15ee31a802e8ad7 0xba251c4a3005d 0x1fdc01745958fae) (w 0x166e316802e8b33 0xba2cfcc6b005d 0x3d1401745a18fe6 0x169e6d8802e8b4b))) (q (q (w 0xba2e1c3191d9d 0x3c2401745db9dfe 0x17c6790802e8bd3 0xba2fbc661005d) (w 0x39b401745f99c42 0x182e4d4802e8bfb 0xba316ccc1005d 0x3b7c01744c38986)) (q (w 0x18d655b802e8c5f 0xba31bce9f005d 0x3d7c017463b9d96 0x195e740802e8c8f) (w 0xba330c923005d 0xc1c01746659226 0x31e063802e860f 0x36021aec35d005d)))) (q (q (q (w 0x28401746698632 0x5660ac802e8143 0xba1ebc3d7005d 0x119c01742398472) (w 0x45618c811488cf 0xba18cc4b9005d 0x16401744b98a06 0x140e3d1802e80b3)) (q (w 0xba26fc4df005d 0x149401744898912 0xa1e143802e8a4b 0xba337c781005d) (w 0x1d2c01740cd819a 0x178e2f1802e8ce3 0xba339cc0d005d 0xf8c01743bf877e))) (q (q (w 0x226044802e87c7 0xba16dc2db005d 0x11dc01743498692 0x70e0e1802e88ef) (w 0xba114c229005d 0x4440174679979a 0x5d60ba802e8223 0xba146c28d005d)) (q (w 0x38ac386402f8202 0x72e0e582c88203 0x182a164c3670201 0x271a305ce9106be) (w 0x182c386467d9442 0x38ac16b89c70dae 0xb243a7460b82da 0x5b416b860b0442)))))) (q (q (q (q (q (w 0x111a0b6c9c70dae 0x1a941178b79020e 0x1b5c07081010cfa 0x88444f80d903b2) (w 0x109410d85810afe 0x8ba06cc9c702da 0x276a223c5610b4e 0x25dc4ec861d0cde)) (q (w 0x364748836705b2 0x5ea06cc221113e 0x88606c89150c5a 0xb622d3c6250251) (w 0x1412110c2210a96 0x886110897706ce 0x8844e386d70201 0xfe4256830485b3))) (q (q (w 0x16fc2b243058e0a 0x3842c082d90dae 0x5b42128221138e 0x4d4420416d84ce) (w 0x1dac18242678276 0x5b4386822f088e 0x271c36b89150cea 0x4a416c822101b2)) (q (w 0xb1c1eb40d985b2 0x33c1dc8c41165e 0x5540a88b5500aa 0x55617d8773122a) (w 0x373c56882c313c5 0x55404d83cd11c2 0x84446288e7055a 0x1dcc06c81d90436)))) (q (q (q (w 0x25dc1b38e2b13c2 0x373c4f1409b8252 0xd9c04d843f003a 0xbec09489770ee6) (w 0x32bc044401d93c2 0x4a44bb8e2b13c2 0x26c00e889e8137 0x18bc050401d9282)) (q (w 0xa340ea83b08137 0x5b633a804682ab 0x2024108c61d1091 0x8861b3897a8437) (w 0x38f2146c0351335 0x38c22f42098412 0x4ec7778cef175e 0x9742f480a1026a))) (q (q (w 0xedc161833281c7 0xb1e07c832e855b 0x1d9c11885cf0781 0x25d40df8ca48463) (w 0x150c4e38ca503fa 0x189c1b38181113a 0x6fe37989cb19ae 0x1c0c38f85d10ea9)) (q (w 0x3ce00c80f283fb 0xb6635886c1048d 0x6ba044c08913c1 0xa2c1de81a5834a) (w 0x5963b28164860b 0x1b8c5788a8702dd 0xbec3b48d1a82df 0xf060158094877b))))) (q (q (q (q (w 0xba63b482e9086d 0x1a421ebc23d0649 0xcca21fcbb706fa 0xaa44da44478622) (w 0x2e345ca87430ca6 0xbec3b489150cbe 0x27844c7839706f6 0xd761dc835c8a0b)) (q (w 0x278c36982c912ed 0x2a0444f89e10c6e 0x25dc1b38e2b131e 0xb261cb8505113e) (w 0x280c4f1845b1189 0xdfa2dfc915156a 0x263c4f0891502fa 0x3224700437f8592))) (q (q (w 0xef42d285bf0cce 0xfe438289d706fe 0x1da448a82c90252 0x141444f89e1131e) (w 0x2ee25a80ba8593 0xdfe45d83a51309 0x23821d2c3750301 0x1e1c56843bd8ac2)) (q (w 0xa8c4f945058ed2 0x16fe16d899c8b4b 0x1d5a305c3a50e5d 0x16d454c462d94da) (w 0x37fa31bca591472 0x29410246538ece 0x2d7c1ef8530840b 0xf7c1e489168a63)))) (q (q (q (w 0xd661ac89388793 0xed2141c283073d 0x13b43248af306ee 0x2f3a1dacea1073f) (w 0x1c641da44ed9a8e 0x1c0c47d83090ec2 0x304c2d584ec876b 0x7fc4a285710db6)) (q (w 0xb449c848b12a2 0xb60c08205127e 0x253c1da85d109d9 0x6042458951005a) (w 0x150c4488205127e 0x2502016cdc30fc6 0x24fc0c0802d162a 0x150c5b2402d840a))) (q (q (w 0x60438686a50a2e 0x2944a089450dc2 0x24fc01688b70ae6 0xed61a58943040a) (w 0x16ac5e78d4712a1 0x6044158dbb192a 0xb445b89450dc2 0x81449f80a51282)) (q (w 0xb454383b4805b 0x24fc1ac834b1286 0x1d3a016cdc3040a 0x170c44e40a58006) (w 0x91419741819cd6 0xd2e10e8e8a840b 0xebc28685fb0631 0xd4c12d80cd1096))))))) (q (q (w 0xee4382830d0142 0x10c1ab431988ae 0x83c178825b09ba 0xc642418a6d019a) (w 0x1c14186888f0772 0xc342ae88a88633 0x225c76a860b06d6 0x1cb42a288a086b3)) (q (w 0xc6444588af07be 0x684456813b1112 0x182c76a8003019a 0x1b541ac889706d6) (w 0x633 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,16980287575),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,16979255381),(13,8523251546600273862791),(14,8301998709599944491048),(17,7674638256168252850309),(18,2576128490155799620174094440783916),(20,39881403930750900836600231248417398917),(22,1376296),(23,544757999005658408721193205812),(24,106115556941876),(25,106115153920052),(26,16107708528),(27,3925393985485532187203847015506620954735484948),(28,8892407130847169839230),(29,1144053406526529648),(30,9408879927316113047702),(32,131956831617048),(35,1966310),(36,450656118093146690296769593397),(37,5172583969358076896419974768468118),(40,4990069521537040648312524694274216),(41,47834460512281),(43,12953395363),(44,436896446344929305),(45,17614360247762339142214889415664353284),(46,131956831944768),(47,84628386293598462681448465),(48,1139533865390080096),(49,5903674260050381250695),(51,7674566198024459092103),(53,720660063086346375),(56,76776124467328344084725872),(59,68727395917849),(65,572010482681241625),(68,64684652553787569915740212),(70,76472860080309007312625748),(75,515044717463179285298995593348),(76,15503483006),(77,631419242253896213419093295156),(79,58337607564905675761115289),(80,1040435979809529908),(82,1139528363670167576),(83,15100207189),(84,76170370343991461681528893),(85,16980295780),(89,37782068079683264107937804),(92,1376369),(93,76171071329258066588868744),(95,16107618357),(96,7919280169),(98,1107986124788383891),(99,959370086669557812),(102,959348643239198744),(104,1040437629076971656),(105,8264902537481343279200),(106,139103255052384),(107,309520675420667692544063414297),(108,1013427578131193942),(109,968380035039117471),(112,562996686424023069),(113,8523220013705227132980),(114,5839003701),(115,1148552611329007782),(117,84122639949876),(118,86321663205428),(120,117107988783156),(121,8322211925),(122,86321931657268),(123,689132662241525788),(124,84122639835188),(125,117108257234996),(126,86321663090740),(128,117659958935608),(129,117107988668468),(132,1139528367697264668),(133,68725315657769),(134,1098981675117879348),(135,7932964725840985636894),(136,77078356151944170347593780),(137,69826773524521),(138,1139537709519003701),(140,314466089898014508338383159316),(141,14647106643980540108804),(142,14093884498192559169598),(144,64877964484633),(145,12885827648),(148,123708011634800),(152,132506654990502),(161,5172618633494152180603390147264674),(162,38387195238940657437827097),(163,1040432130579267720),(165,702640713217089569),(166,1148544910854865071),(167,135804719915104),(169,6752310062980900307046),(170,42373645461717139747662525823989194804),(171,9408924951215812640820),(172,6235706646177697013812),(173,548888),(176,869298643609600052),(177,77077544414110445611589794),(178,9408979022450968158381),(179,7181353014),(181,12953509940),(182,1884273),(183,126033911278573611454472212),(185,9371657643955940237345),(186,347126400220972720893749396340695752646708),(187,56826413324833400558870668),(188,9039904516195933970589),(189,131954348843060),(190,9408924972108614131874),(191,7932955736241568268438),(192,954848893110493205),(193,64878971117609),(194,7785340984),(198,943348697942427512466863464503),(199,117653516066873),(200,38388006981253790800535581),(202,12885745728),(203,631424986976000288374280937622),(204,103915459944500),(205,15436611648),(206,7139886074005424758706061074628632),(208,117108525670452),(209,139098824826910),(210,465521675725584822268471689356),(212,95118829854772),(213,7564052382712339865754),(214,8523653176),(217,16107700288),(218,96768634462341),(219,8892199926227688104071),(220,8117436673482284015668),(221,1013431426018943109),(222,6912909368),(223,9335007370526545338420),(224,3691784822940294446786204498665526),(225,7822090597270244720668),(226,557121078272726585324201902213),(227,84627943571747291191779350),(228,6912647193),(229,927846536733384838),(230,1148550411634614491),(234,77077212143019243320066193),(235,8301967182756440096913),(237,6912745525),(247,105565330546713),(254,1153061708313092311),(258,846769648611401780),(260,77380144799411770892738717),(263,95119098552372),(264,1035908187637710949),(265,8523259929),(267,68725315657753),(268,7121298999746992775313),(269,126453636186244),(271,72846082459332233862955144),(272,100062269480985),(273,1153054011261837488),(275,520008286142058536432497507166646136660030),(276,9335137989766461972532),(277,37782510914146418796437529),(278,419276395221449458094800193338749927718916),(279,17047404663),(280,42374030983495771923015084542874853460),(281,115465033918169381509677135),(284,117108928356404),(287,9335034403677772824780),(288,1098981675118133300),(290,92919806599220),(291,1098976176620339252),(292,1531277205459083284),(293,138554371571901),(294,94569074032693),(296,12986944727638753157151),(297,1319609671501783044),(305,314474553079768624538963320887),(306,16107880534),(307,7896030709700805820502),(308,1035923583082487942),(309,1035927981531652230),(311,100065759141941),(312,9408924972110761697442),(317,1139528366354497600),(321,1961687838644820449341805604379008460526850393944298348569),(322,1071983717189468310),(323,74357940782199408342237236),(324,1376359),(326,16107044928),(328,9408924968811890991249),(329,1098981675722145844),(330,102266259734690),(331,1080987615895617623),(332,14227923028),(336,1139528367697559616),(337,8523849784),(342,1139516820543406132),(343,38387453493361539474243616),(344,529902414494705247877689942041),(346,92366896529473),(347,9408924972109620846761),(350,711647910324084761),(351,4868293345967529398097962876371080),(353,139101174472756),(354,77077913371531361771774111),(355,846766900167876660),(356,1148535560240545856),(357,9408852910117939150934),(358,954848891298914397),(359,1130524467044843668),(361,9445602263832808628369),(362,124830114095222515898785879),(363,1139528367697477686),(364,135800693096500),(365,1135024766794563636),(366,134702926586022),(367,15436775508),(369,14227767337),(371,77078356160951919358263348),(372,9408924951217691918511),(373,95118292983860),(377,67704494910301063121977368),(384,702640711069343769),(386,477897147109524877472645136524),(387,77078356138425126470737972),(388,1148557009375387855),(389,77078356138405333248000157),(390,12282388532),(391,12550823988),(392,12013690932),(396,40047314001681088241343515285965447192),(397,314474552673922235021151223861),(399,948297736872659655246911684630),(401,8264843959344669401113),(402,37782326446705681499455508),(403,1153060608666992819),(404,1035951623716372582),(405,103914923008052),(406,572004985794191385),(407,103365100077108),(408,1107989974219931700),(409,1098981675118002228),(410,106115557187636),(411,9002857882567748780084),(412,106115557072948),(415,124826276911211769093611602),(416,5756068777312087449624),(417,102763306875732796166021188),(418,9298113844446847803421),(419,6715317457704702353462),(420,7785390790849267400756),(421,7674714826158548066446),(424,104465886920854),(428,864774701405642776),(430,7859182267996497584180),(436,4612122914324849532953),(443,633902378359595188228338614447),(445,15436791894),(446,105016045478050),(447,9297978754047796494389),(448,633902378211998703342578843807),(449,16912449560),(450,38388006850642804671242262),(451,9445881518899099820187),(454,16979361879),(455,96718677547955176494858271),(456,16980295843),(457,53199193175658590463164552),(458,37782326446708430479990804),(459,14362673238),(460,7084369465202650300469),(462,1711436585126035516),(463,5192928284428645743150858201481373),(465,1148544913740849359),(466,11274756121),(468,77380661294713593589498018),(469,846769649215381556),(470,77380661380303427321823394),(471,9408969986661927780404),(472,851275997957562420),(473,14227791928),(475,16980549684),(476,16443416628),(477,14228004948),(478,126458198925337),(479,959367336950964276),(480,918828893057712269),(481,139100905906228),(482,1139511321575981108),(483,869289847180820532),(484,2576168112700127735912759235444767),(487,37783470270965980770877486),(488,7895918115861831000198),(489,9445881518898898518175),(490,139103254085719),(491,49872802159499779833765908),(493,633902378470275654318923940002),(494,15503482966),(496,8265145769249180598430),(497,594269556464515905282519498804),(498,38388006945224996063715360),(501,1098981675453677620),(502,8523220018653901873302),(504,869299742987010207),(505,77078356160951919358484642),(509,8389574712),(514,4827785440263671631701591585923080),(518,8302016734450324480084),(519,5192928284428498061084938158391454),(520,1139511321575858228),(521,1004404982089474194),(524,314474552710815723168570286112),(527,77380144655278989489971345),(528,68725315739689),(529,314473646569853338256736239648),(530,138552828133500),(532,77078097640790622163222690),(535,1335449),(541,9408924972109620846768),(543,5192928284428498146678623201370274),(544,5838929973),(545,1148538315932745878),(546,67103020796430335752749201),(547,1098981673104728116),(548,1148524020133838998),(549,887298196832829572),(550,896305396087570564),(551,950348591616016516),(552,124804368744580),(555,959367337286344756),(556,1335320),(557,563003283292266521),(558,16912687228),(559,103363288014900),(560,116561924366468),(562,139101174259764),(563,117108927528988),(564,981902929958592674),(565,725165861937610782),(567,1148518520964980788),(569,11437512784544503603222),(570,1153060604707446836),(571,846771847970201652),(572,1022438075987976340),(574,1098976177224319028),(576,4612172457770383507476),(577,623995531359238160629116338228),(579,9408807852129016660127),(580,9408979012556504358964),(581,8523522104),(582,1139514621251829812),(583,923326993851793540),(585,9408924972109419520162),(586,932334193106534532),(587,1135030266232471759),(588,986377388634980484),(589,232759023588511164993428987924),(590,9445602263833949544608),(591,9408663730892552978484),(592,33854018585804027250196524),(593,9408663730891747278900),(594,5608467797629437927477),(597,1107986125392363572),(598,77378373754321719448969268),(599,11275567132),(600,968361341596360756),(602,16913375373),(603,72845898136035275568423052),(604,9408663729242681434164),(605,824242854582845526),(607,314474552120375780576875241489),(608,9002812841072843104308),(609,66497303408946816979468340),(611,140200551833772),(612,134698496589876),(613,1139516820878950452),(614,102763306875732796031778836),(615,716156463525953590),(617,77078356138419625489850420),(618,968380035038961716),(620,9408974489714014150812),(621,7859114711802325475380),(622,6752301057431852613767),(623,1148524020133584948),(625,32945590051500394952376348),(627,959348643239198748),(628,77379074744064431091859472),(629,14362140758),(631,9445602249538486280244),(634,72845344589573134576918664),(640,38388006895679902000087060),(641,117110606028852),(642,9408924951217557569705),(643,9371513496330056687701),(644,77380107761773794539503632),(645,74356059173766546995822742),(647,76473634987712128990503090),(650,66497856811269028266016820),(653,9371914363979785339006),(654,139652406165588),(655,1148557009375518910),(658,596756921707370942176278249524),(659,1540282755446259734),(661,1153054009516892333),(662,1148536114761687092),(663,1153061706366836926),(664,314474552120375782776435376159),(665,77378373745313420347080756),(666,7822243730107432730708),(670,689132665597231156),(679,64878971117593),(680,130857387614374),(681,9224385467181551575197),(682,761199606491029556),(684,1153060607525888052),(687,604171564736004140367616573464),(688,15436791927),(690,139652338974776),(691,135802303840308),(692,139649050722388),(693,76473819180403598176731188),(694,69827377422361),(698,12618009843415648755743),(699,6936696433976968110220),(701,1139511321576022068),(702,77077544251979209758785698),(704,1013427578130890780),(706,995397782834733202),(708,139646433132568),(712,68725315641385),(714,631417429234187241342173872180),(716,1148518521434718260),(717,76775866442592142153121844),(719,1040435979809374260),(720,633902378470167539337678536756),(722,1144037459043811384),(723,123708011634789),(724,1085473624411127961),(726,9408924972110761820336),(728,12986944727088862855199),(734,1153054009516753069),(735,1135024762163560500),(738,1144038014773264510),(741,8302016735550037934284),(745,1139531116677685405),(749,5608481308422950846488),(750,314474553190431071833931874336),(753,968374536339898420),(755,106389641527148872808505361),(756,1040432130579152948),(759,15436333086),(760,1040432130981806132),(763,77075441242078467832651828),(764,6936691930377273630772),(765,1884387),(766,77380661164101506740518964),(768,77078282337941328869294242),(769,8523395679381877997718),(772,16913318012),(773,105564391800889),(774,77380144655275139454468148),(777,130857387475110),(779,12618144967897949855766),(789,104465886683271),(790,633902378359595186575514108066),(791,631407152995700067127346233396),(792,38388006895679900658098201),(793,10201391128),(794,135802303709236),(795,15237582622516415488022),(796,37783433305411993446514748),(797,134151358545972),(800,139102583947364),(803,6420205617060791918644),(807,77380661164105355031191705),(808,77380550699843932397101228),(809,1148550411231813822),(811,55011622525754514354896924),(812,74356059173768746019111074),(813,1013427578131185728),(814,5838905369),(816,139102516387892),(818,139098758209588),(820,1067449880052809781),(821,8191322758108935544991),(824,1080950232232017972),(825,9002835359620735737908),(828,869289847180959796),(832,76473782561672966346342588),(845,38387896309796549945729055),(852,1022608294668062850242652594198),(854,9408965510005369061569),(862,14093884498193632993367),(866,77077913330993465621053602),(871,118209782268051),(872,37783285731455555479003161),(877,13023964321523876667448),(905,968376734893375635),(912,9408970008103478436002),(914,37783433390982036237852701),(915,1040455773166428295),(917,5756068766864579731480),(921,116011228913830),(924,5829873724570430832665),(926,1040432131183157383),(929,9408979020804250935458),(930,1040449723704950919),(941,8264852992934283845665),(942,15385147560759206117436),(957,631425591586592153365460287678),(961,1335422),(963,140200686117036),(967,1878051627853185044),(969,9408947493956987871391),(970,115457101809206639326847023),(971,16108011688),(974,849265253923603832262216835094),(976,9445881510650816422063),(981,7121204408210355814535),(984,864782941971464232),(989,1153061708514320560),(990,139103657705574),(993,1783483730447679532),(1002,62870636653085369849487502),(1011,14362001449),(1012,9076667379610442629270),(1018,74357424264358147099312296),(1028,80273342496868),(1029,954843394345042004),(1033,9445868005352512290988),(1034,4503148070659668846165739286274198),(1041,864771401797632064),(1043,1134987379439861884),(1047,3514721),(1048,1143994578694602878),(1056,963850593599782998),(1058,819735405523927094),(1059,63778587156505),(1060,1035908187637710950),(1061,684627416702812184),(1064,1008886589873487968),(1077,657604719426961424),(1079,633902378470253114877692625053),(1080,6715263423305535332406),(1082,9408663734191356371094),(1094,1139543210634780829),(1100,9408924972110828724393),(1108,15436283928),(1119,75564874335441879278264467),(1126,1148522920622260288),(1130,63475505413779753958277267),(1136,7919280153),(1137,711649014467035166),(1148,1040432131183337631),(1150,968374537145360519),(1152,8523358261),(1154,9445872508950931800237),(1156,7084373967159050666048),(1158,94569275629705),(1165,8523284533),(1181,8389320760),(1196,14020097521898996146236),(1208,92919873962117),(1228,135252682399907),(1232,127004935749767),(1233,1884323),(1237,1148541615004549255),(1244,314474553264218049226603929629),(1246,9408663734191759048854),(1248,1736821),(1255,16107405340),(1263,1148524020670759074),(1276,9445602257235269116061),(1281,869298643609600157),(1286,77378373722804218773110941),(1287,6383334645262242160775),(1296,7919542328),(1299,14093884498194169839678),(1300,4686035992510107934751),(1301,12618104422856248696854),(1302,6383316631413488566420),(1304,105015844151461),(1307,869296994543542434),(1308,3383639),(1311,14093884498192760234015),(1312,3416445),(1313,309520072655047512638869700640),(1314,309521886338974382107604516896),(1315,1108016365720461478),(1316,130857387319462),(1323,62870046294216368882516103),(1324,3383679),(1325,3137917),(1330,1040435979809603750),(1331,869283245211238424),(1334,1148522920622260386),(1336,1085463728806232199),(1338,123155570753620),(1339,10268442708),(1341,118207701221400),(1342,10268442710),(1344,7919304757),(1346,1148518522240098454),(1347,3416405),(1349,105563384610880),(1351,127005405552775),(1352,292183169190877664491053039648),(1358,3514709),(1359,86871687036958),(1360,14093884498194169970750),(1361,9445881522748867313852),(1362,100065826471990),(1366,1966243),(1367,15033229408),(1368,869283249036443676),(1369,1153054011597529264),(1370,1139516821281816738),(1372,1148548762367180998),(1375,11806776492014082392096),(1378,8855126288044705611828),(1382,48665057206258985411313694),(1385,968383332164452484),(1388,7919673400),(1391,1531274456545656852),(1396,450613),(1400,3416373),(1402,10201473048),(1403,16107372568),(1404,8523220013705227059332),(1405,64878971199541),(1406,7919378485),(1408,855784546259771542),(1411,9297843613625530097688),(1412,277332120254920113029286051846),(1414,1085473624411111560),(1416,1148550411634393254),(1417,63777589254200074196631684),(1418,5839167544),(1420,140198672515126),(1421,77380661434362020106969276),(1424,702645111263600673),(1428,118208439959606),(1431,1085473624411127944),(1435,711652310518341665),(1436,3449175),(1439,4362526773),(1441,633902378211913112409670434975),(1443,14130768977492932526140),(1445,309521886338924839761984585760),(1452,314474553264276597673174933536),(1453,38388006895682650443800607),(1454,3514711),(1455,14093884498192089227295),(1456,12986944727638283100177),(1460,12544222866021097578525),(1461,77380144655275139454468253),(1462,711647912471830561),(1463,12617996332616766767159),(1465,309521886338924840862301519904),(1466,1153054011731607725),(1467,38386973855493775927328800),(1470,8117414155484147056661),(1472,1008928926440464542),(1473,6715317451105015078933),(1478,9445881516151260635312),(1481,12544348966810663755796),(1482,1153054011731583152),(1484,633883637647874614081497596063),(1486,113260906135695),(1489,93090424309049696622772249),(1490,2793753),(1493,12987070831177568067609),(1502,11275583518),(1505,75566940623001156706558099),(1506,63475357754257671850197139),(1507,959367336615452819),(1508,963859941059395735),(1509,8523260544995784310824),(1511,1884328),(1512,126458870956128),(1514,4686035998005518393373),(1515,126455112728600),(1516,6715317487940734992405),(1517,7822122132367738052740),(1521,1144019871287582878),(1531,77380661420849020926410911),(1532,38388006841633956014825492),(1536,995397782700515474),(1538,869296994543485073),(1540,609136019573621941037767655577),(1545,12987070831177568526368),(1546,64878971199529),(1548,131952670867480),(1551,131956429095008),(1552,9445881516150320775343),(1555,10200883224),(1556,1148524020133937318),(1558,15099961385),(1559,16913170549),(1560,981897982155882520),(1562,1035945576267300947),(1564,309521886338974379358221385796),(1565,77380661366797577248817318),(1566,77380661420849018577494191),(1568,1153054011731746992),(1570,314474553190408551085203972127),(1573,12215189558),(1575,12214280233),(1576,16107044905),(1577,1966121),(1578,1040432131183132807),(1583,981889732597473426),(1584,1085473625552068770),(1586,9408924972108614082722),(1588,12885426217),(1590,105565330546729),(1596,532369531816794499237045960839),(1597,954848893111279751),(1604,9445881518900173586611),(1606,9297978754048064987190),(1610,8523776056),(1611,11275640973),(1613,17047617662),(1614,131953609973814),(1615,16107618358),(1616,16913399932),(1617,1540282755446382614),(1618,16107864148),(1620,2064501),(1622,1013429776952729733),(1627,8781690619463803961513),(1629,17047535742),(1637,314471832406347149468475039769),(1642,855784545857036423),(1643,14228045880),(1645,314474553264218049228617269280),(1648,97318054699140),(1650,15436873824),(1656,1884201),(1657,1148550411634622662),(1660,64877964566553),(1661,7674638256169058181253),(1662,14020088505352013185053),(1664,7121289989798958989471),(1666,135252212474006),(1667,12987070831176964505632),(1669,93090424349583742737989661),(1671,761196308224721044),(1683,130857387704535),(1684,1148550411634622679),(1685,1085476375001964680),(1686,108312969494662),(1692,9371815281487770419216),(1695,9445881518349948297423),(1705,1135026966690889852),(1708,114852565098911131977351237),(1709,1032479776197398133500996657234),(1711,720660063086346385),(1715,314474553190431071832119705631),(1721,12986944723789791100945),(1722,12987070831177568362525),(1725,66800973678358627643179140),(1726,9224480056518964297906),(1729,9297978721614351212598),(1734,74357461319984127709347974),(1736,287231409033736142291944603668),(1737,8389058613),(1739,314473646569911886701293961248),(1745,131957436235919),(1748,29319845718422571293335581),(1750,37782658488101757654376473),(1751,7785472056),(1753,981886983952621719),(1755,5704712247),(1761,1966248),(1766,292183169190877664491052728342),(1767,8389066807),(1768,855784546259615879),(1775,7785160759),(1779,1085473624411127972),(1780,20771581045703950444968154482511970326),(1783,8389140535),(1787,9445881521099398504670),(1789,5704785975),(1793,292183169117068167448493293599),(1798,7121204408210355830932),(1802,1144031963700273247),(1804,106390084249006641368277023),(1805,792726454291079303),(1807,17047142519),(1809,1108012517094137991),(1813,14362787959),(1814,9408965504507206557855),(1817,67705712652168438530211936),(1820,711654512695975969),(1828,15436529718),(1830,761191909103435792),(1833,1008926177124515936),(1842,69821960097858387293913112),(1844,17047535735),(1853,9076766458802244731033),(1863,9076883578784056729766),(1864,15100870713),(1870,64877964566583),(1883,12987079838376689066064),(1896,684602124646391829),(1898,100065759207481),(1911,860288145685758111),(1918,981897982155915292),(1922,869299743725289634),(1923,62870599701049876713406600),(1937,8264965591174996852832),(1949,5172482445580949881309593787973768),(1957,132502493905041),(1959,292183169117068167448157741078),(1965,9371662145907978174590),(1968,7822356348138817650820),(1973,1013431426018943123),(1976,74356280534697629862477956),(1978,9297983259302731743356),(1981,287231409033736142291944996884),(1994,62870636653088118829883534),(1995,102762974766778877577830420),(1997,77078356138431724748464290),(2003,11275534360),(2006,15033172009),(2007,15033761888),(2012,131952670900252),(2014,80273342496881),(2015,10604126238),(2017,131951194325124),(2018,16107962464),(2019,8523265059048020844697),(2021,17046683689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c40718f4f1115 0x29c27f88a11152 0xed6378888f01e6 0xdac0d0872b0631) (w 0xc6600188ad112e 0xed444e83b90666 0x228c1ac8107061a 0x225c1b5860b1daa)) (q (w 0x117c0a388a887bf 0x23f409c884b048a 0xc3430583df031e 0xd6444b8ed506d6) (w 0x22a412e8970828f 0x23f409c884b048a 0xc3430583b5031e 0x41c44b8ed506d6))) (q (q (w 0x23f442543df86b2 0xc12a818f0d9e 0x115c186888f091a 0x212a276ced506d6) (w 0xd4a286c8fd0272 0x157618687050c5e 0x149c23185251151 0x2d7c2e0885f1672)) (q (w 0x1496447855d115e 0x170e24180a11151 0x227c18c814709da 0xc341dc88a30a1a) (w 0xdac1ef889d08ae 0xd6444b8ed50c16 0x136c12a85248cdf 0x212c09a888b0cde)))) (q (q (q (w 0x13b44568107111e 0x143444f8319028e 0xdac186835908ae 0x227444b8ed50c16) (w 0x136a292c8a307be 0x170c186888f14e2 0x227c18c85250086 0xee422b84ed0a1a)) (q (w 0x182c45183df113a 0x225c76a836b061a 0x2d7a0a3c14706b2 0x2bda18cc95914b6) (w 0x140c7324359828e 0x12fc29882d10716 0xed4432889d03d2 0x38c083888b1e96))) (q (q (w 0x223c7d385e904ba 0x22a4455889706b2 0x2944578af5115a 0x115c28640a58a46) (w 0xc344548fa70bd2 0x984203817e81c7 0x38c44f417f827e 0x19d403840e3814a)) (q (w 0xfe455a888f15ee 0xd72038c88f07ea 0x169c4514261861a 0x974334869885a3) (w 0x67457b88a909ae 0x28345138861105e 0x223c37689b91112 0x9743678e64833b))))) (q (q (q (q (w 0x9840ce889f1152 0x223c78283ef146e 0x222c16888a10b76 0x1c445683cd07ee) (w 0x6767d383f9115e 0x39946f382a70aed 0x6d412e888915f2 0xcc7d388a91372)) (q (w 0x223c2ef86250eea 0x228c45786f7115a 0x22843b98af6836b 0x6d645785c1036a) (w 0x6d4130c53b113d 0x674213842b085a 0xfe44478f05079a 0x67603883f71116))) (q (q (w 0x22a40f58e4d01a1 0x15c437684231f4e 0x227416888a10b76 0x1c44568711033a) (w 0xfe41fb88af1116 0x14fc44f4071879a 0x122a0cec0a701a3 0x38a0dac07106b2)) (q (w 0x225c0da889d15fa 0x38e376874100e2 0x2c442368185113d 0x22a43698fa704ba) (w 0x38c457807106b2 0x1202071caf51156 0xc5c45f41b58ae2 0x58e3c381630e42)))) (q (q (q (w 0x2342168cd8312e9 0x25d218bc2cd068a 0x644f24345868e 0x13845b0434793aa) (w 0x1a8c3528c3886bb 0x29c4bb43b58dae 0x19021efc97912ea 0x5bc3f643ef8c4e)) (q (w 0x1894044839682df 0xa04016408993b2 0x60e3798182872f 0x20221facc610879) (w 0x10ae01684278c4e 0xcca216c031065d 0x222240c6b50d96 0x28fc43440898a86))) (q (q (w 0xce423b44bf910e 0xcd47e3804688ef 0x3ac22344ed8672 0xe261878388888f) (w 0x28aa286c34301e5 0x16c2504525820e 0xa6c1bc84c50572 0x365c54885dd0c7e)) (q (w 0x1b742b883e50846 0x16e2da871109fe 0x1aa298c6dd0bb9 0xb4213806b8256) (w 0xbec04f412b8416 0xcbc11a820f07c6 0x2f3a095c12b07c7 0x338423f8d011b1a)))))) (q (q (q (q (q (w 0x4ac006812502d2 0x120431a832f0416 0x1445e7412b87c6 0x1dd434686870d16) (w 0x1461058439076e 0x31843ba80191949 0x2242a480510526 0x5a4096820b0872)) (q (w 0x11dc22f83f1013e 0x120431a820b0256 0x146197823507c6 0xcca02dc0df00b5) (w 0xa3206fc6b30d8e 0x327c18b8da91f7e 0x13fc0bd8fc5139e 0x2022095c415194a))) (q (q (w 0x83c10281631c46 0x58e11a80471b86 0x55c0b186250069 0x8d42408635042a) (w 0x83c2824163865e 0x189c146802d0527 0xcc4bd4477882a 0x55c10588eb1b52)) (q (w 0x272c4fd88c909fe 0x8d4044831708ee 0x27bc1498fae88ef 0xf8c6e1429388ee) (w 0xa4c33a812b07c7 0x8d42ca808902c6 0x31e15680c7065e 0x277c14a8c3d086d)))) (q (q (q (w 0x189c085897a82c7 0x58c1078477805a 0x117406f830f0ed2 0x31c186863505ce) (w 0x11fe044832f046a 0x4aa282c20f1b85 0x169e391812b8a92 0x8d4044859508fe)) (q (w 0x30141e045c1865e 0x104c21a81a7145a 0x127411a87511702 0x1e1c15383048783) (w 0x148c10a83c10ebe 0x165406f86350112 0xc44187832f046a 0x14143c34305818e))) (q (q (w 0x117418285c08783 0x31c35c847f0222 0xc1623f83e28223 0x8542e041118222) (w 0xb043b2843508ba 0x37c31a829502c6 0x31c187832f046a 0xcbc28283050222)) (q (w 0xcbc23f83c108fe 0x2240018ca4818f 0x169c044845d01e6 0xb4c04a41118112) (w 0x69c0158c970966 0x1274299828b0372 0x1dd20b1c215065e 0x58e0888163018e))))) (q (q (q (q (w 0x58c00c86611949 0x4462a580890222 0x444063854b00a1 0x385418b84228223) (w 0x28a453a41638e22 0x2244f988e912f2 0xf9c08f831e8373 0x8d64728975147e)) (q (w 0x76459c85251a1d 0x1c443a48cdb10be 0x16c55842c18ae2 0x17bc54788e3017a) (w 0x5240ad88ef11d6 0x16e04481d90a02 0xde426286070941 0x2ddc02d83e90536))) (q (q (w 0x7641f28b590a62 0x15c416083cd086a 0x1524127823509fe 0x19d410285a905f6) (w 0x2242918e150de2 0x31c08880510372 0x72a02dc08908ee 0x12141a5804f09a2)) (q (w 0x135c6af807d086a 0x178425f8d3908a6 0x21840ec81eb0686 0x2d746e68a871052) (w 0x15d427f881b1472 0x23dc28386d3023e 0x385402d89870ad2 0x19d419785230372)))) (q (q (q (w 0x44402880890de2 0x44433a8033018e 0x15240df82d680a3 0x14422e80f30996) (w 0x1462a580890a46 0x105414684ed0171 0x584333881280b7 0x116463083390586)) (q (w 0x14419a814900b6 0x2f611c891080b7 0x23a446381dd10f9 0x1b4c39440c79c72) (w 0x16d42f3882b1482 0x275443c82cd0e22 0xd9415141119186 0x2242a481108397))) (q (q (w 0xb0c22e80310716 0x28dc05c411194ea 0x23a453383f1087a 0x25e4463857f188a) (w 0xe2c044814913e6 0x2ab419a83390062 0x16c08886dd0cea 0x144161845d0a96)) (q (w 0x18e40c6887083bb 0x1b7438885b50e52 0x46c6e6418d8ae2 0x92400f87c30b66) (w 0x1c541e786ff0c86 0x2d2c5218a870eba 0xd7427081f71056 0x28444c388d3110e))))))) (q (q (q (q (q (q (w 0x1b740ee8571031a 0x5240ad811109fe 0x1174018838b0112 0xacc02d854b0586) (w 0x14433a8aad02c2 0x234c6d488f6803f 0x2d1c08e4111930e 0x15c470a81110e22)) (q (w 0x44636e84ff0a46 0x231c474857f1889 0x1b7408889f312f2 0x78437f81628223) (w 0x230c4ba89d509d2 0x44453a85490237 0x87427784ad079a 0x19d4556801f015e))) (q (q (w 0xc41c580890a46 0x152c02882c308ba 0x148c08d401f80b6 0x12b453a83cd0a92) (w 0xc404480bd09de 0x152c02882c308ba 0x2f610e80af00b6 0xbfc21e83cd0221)) (q (w 0x1174018838b006a 0x16c2a580510586 0x22405e821d003e 0x8dc2d4842a817b) (w 0x18c28480130012 0x2bc10e80bd09de 0xfc41fa4063803e 0x1054313891d051a)))) (q (q (q (w 0xb402b8b98815f 0x14419a8339015e 0xb3200fc20b003e 0xc41c585dd0a92) (w 0x224161845d0da6 0x15e408f8de8815f 0x2bc4c388d311ee 0xe2c04485231c2a)) (q (w 0xb0c22e86d30062 0x16c161845d0372 0x152c031801f018e 0x148c71580510062) (w 0x1d040dc401f8112 0x152c02882c308ba 0x27cc3b4812a80b7 0xb0c018808900b6))) (q (q (w 0x16e00f854b00a2 0xb0c018812b0111 0x14400f87690a96 0x22ec0c888dc80c7) (w 0x261a057c6d30396 0x2be05780bd8216 0x213411a8a391945 0x1c442d48729049e)) (q (w 0xb340838de902e6 0x2bc01685491a1e 0x385437886d30eea 0x224291805b00c6) (w 0xb0c22e80310716 0x14400f84330a96 0x181c65b89cc80b7 0x328c293865508c6))))) (q (q (q (q (w 0x1ca44268a390c6e 0x152470682cd020e 0xcd419c80310716 0x1b4c2da871100b6) (w 0x22402882c308ba 0xb462782a280c7 0x144161845d00c6 0x2be122828080c7)) (q (w 0x10c4092815f1f86 0x38343d58051003e 0x1d4057410b80b6 0x383408587691eb6) (w 0x16c028801f0862 0x18a43b480348217 0x7c031810b005a 0xb0c22e8089017a))) (q (q (w 0x18c085802d00a2 0x3ebc06980ae80c7 0x3832003c431000e 0x1692057c7ab1c66) (w 0xb460f83650ed2 0x18c4bc8007015e 0x11742a5801f00b6 0x1e0b580510586)) (q (w 0x22405385df14ed 0x1460fb8500803f 0x16e00380fb0531 0x39242f78a291975) (w 0x16c07980190526 0xbec586832b013e 0x105414680330cf2 0x1c07d80f50112)))) (q (q (q (w 0xa24040801f0c0a 0x7e310814908b2 0x2a1c43f882b06b9 0x386c2b98b9305f2) (w 0x33c12f88c913ce 0x29c27f800701ea 0x224314802d01e6 0x3f0c01a862513ea)) (q (w 0x7c00380eb01f2 0x22040288a0880b7 0x23b410581b702ae 0x232c4be82cd1b52) (w 0x3ec07a80cf13d2 0x13fc079801f000e 0x22405386750066 0x97c2d44051801e))) (q (q (w 0x1c341b28c4a80c7 0xb437880f30dba 0x22433a803300c6 0xb2028c05b00a2) (w 0xcac04f406980d2 0xbec33c80810502 0x1c341b2802d00ae 0x21141668da911c6)) (q (w 0xcc0288851002e 0x29c378805b0cea 0x3ac07d80f501f2 0x3cc36e84ff000e) (w 0xc3439e40518112 0x3ec02883ba80b7 0x373c22e4089800e 0x18c0168365037e)))))) (q (q (q (q (q (w 0x16c4ba8089158a 0x3ec028853d139a 0xb2003c01f000e 0x2cbc016401f84fa) (w 0xe8c36186ac80a3 0x12a472980638bae 0x24646328b8d056e 0x3ebc32f876903fa)) (q (w 0x7641b384048113 0xf1c2fe88a100aa 0x1e1c1e68919000e 0x231a02ac3f912f2) (w 0x35c0f1849b16fa 0x3544f889d70de2 0x204586409f86be 0x2c44127809f1142))) (q (q (w 0x1f6c5ae852708c6 0x189c016805508e6 0x23a408f83cd0de2 0x12d41fc897913ae) (w 0x1a4415480d50496 0x13ec43e87870cbe 0xffc1f085ab0876 0x1c7c356855b0112)) (q (w 0x31943b482231ca6 0x1564f389190926 0x2e5421d852f1ca5 0x1d5c38f891918ca) (w 0x1da432f870100aa 0x1d5c55f8b9480ab 0x2be099849e813f 0x1c6438185d90ea9)))) (q (q (q (w 0xd4c12a83b0817b 0x23b2069c30d1332 0x17ba06bc8a508de 0x42e0f688a908de) (w 0x29c44e8457179d 0x4ec09a889f1096 0xcc408588a1027a 0x692088c7050816)) (q (w 0xa2c0cc808b0aee 0x212c06483888237 0x46c1d580df052a 0x157419880d304aa) (w 0x222438285db0c5e 0xbbc10784dc8193 0x96c032835314da 0x7a44328bd70192))) (q (q (w 0xc34088888b03be 0x19622c870503b2 0x1ec177820f0501 0x11bc0ef8a9e8193) (w 0x238a088c0650216 0x231a08ec8b102b2 0x87a08fc1590b02 0x214424a82fd173a)) (q (w 0x47a095c07b1f86 0x444095811f88ae 0x2bc24f8353024e 0x1c1418680c914da) (w 0x12e4237810b08b2 0x160406340af80ca 0x3cec099834d01a6 0x115c03a82c702d2))))) (q (q (q (q (w 0x76418680f9048a 0x238a063c46f0e0a 0x343a064c86b03d2 0x31c064812701d6) (w 0x31e25c846f03b2 0x31c0fa81df10d1 0x1942378459015e 0x35c30f88ea815f)) (q (w 0xca2063c02d08de 0xb409985470c46 0x1fd2064c065015e 0x29b460483530726) (w 0x3d4043811b00de 0x324463887d10a2 0x1c14186812f024e 0x31c0f4846f08b2))) (q (q (w 0x42c03280af0222 0x15042c040c783b2 0x5a407a80fb118e 0x12ac2cc8269008a) (w 0x1940578111018e 0x19638281d90216 0x22c4057c40b0661 0x1940f881e50e0a)) (q (w 0x32614488ec818f 0x794063830d0096 0x3b4471404b80ca 0x127c317825b05d6) (w 0xcc45428d0506ae 0x1c1418680c70096 0x23a2025c06503ca 0x7fc382804b015e)))) (q (q (q (w 0xeaa025c06503ca 0x3c8c2058bd101a6 0x2be38288c711d2 0x83c5fb86b307d5) (w 0x9547e185f70ece 0x34c4cc83530756 0x31e2058705061a 0x13f42c980a70461)) (q (w 0x3f0c42086530522 0x2a06bc40b10d6 0x1d9c329820907a6 0x35c06387970b9e) (w 0x1c1409e813b026a 0x7940f8804b015e 0x76403281fb03fe 0x9542ae40c78816))) (q (q (w 0x29c47281a109b6 0x235c18688e70192 0x12c05780c70a7e 0x1940ff81e503e2) (w 0x8c22b8302818f 0x1d9c2fa8da30b02 0x1c1414a8b430f26 0x1112011c5cf116a)) (q (w 0x163c2c18efd030e 0x752064c28b0b02 0x8a06bc28f1802 0x102c2e780d70192) (w 0x115c05c4023802e 0x8c14888cf0b02 0x4f409d8135002e 0x2bc06383011162)))))))) (q (q (q (q (q (q (q (w 0x7fc0f281f10096 0x8e0ec841500ca 0x173c16281f11f71 0x3064011840b0142) (w 0x102c05085cf058a 0x28405c404b8046 0xb3c71640658816 0xa44e88593005e)) (q (w 0x29c0ba8087195a 0x19455685cf1106 0x284186801b0ce2 0x10542e782c50816) (w 0x55403981c48053 0x30640fd802910f6 0x2ab47e1804b0ce2 0x4f409a82c50142))) (q (q (w 0x4b42e7840b0036 0xa601181d9061a 0x68c017cca90309 0x3a4401481e511ce) (w 0x17cc1c340659832 0x14540d382950bda 0x191c1d882eb0056 0x1cf407a814d1f86)) (q (w 0x7641868aad00ca 0x18b2015c0230e0a 0x69c06f8db30516 0x53432383b1192e) (w 0x1c14186842f01ea 0x24c27884b680cb 0x36cc4d581ab0b2e 0x29b420187550332)))) (q (q (q (w 0x13c30c8c3b0d86 0x1945e48141009a 0xac32f81cd0ece 0xa4011870503b2) (w 0x3dc42aa86728057 0x226458886b50476 0x13e12e8705061a 0x29b4338820f1341)) (q (w 0x2840278aad0c5e 0xcba015c0230056 0x5341d88577192e 0x4c061809b061a) (w 0xae01181d90056 0x13e0f881df1115 0x19602787391111 0x1940ef85470b01))) (q (q (w 0x2392039c0290056 0x19447380a70a8e 0xa401580730127 0x117c2fa82be8057) (w 0xea41d887670a2a 0x21c04d830d029a 0x176c43280738236 0x7940f484591096)) (q (w 0x171c01181d9082a 0x194027813f0272 0x13e014802b0266 0x238c15e80fd00e5) (w 0x194027888b11ae 0x4cc2e38139027e 0x76420a80290056 0x79445040298046))))) (q (q (q (q (w 0x4f4015cb3711d2 0x7fc7d7404f8266 0xac20580a100e7 0x2847d380230052) (w 0xa4011802b0816 0x1dec20185848143 0x125c64b83e1034e 0x136c32380df0a2a)) (q (w 0x3d40a6809b0762 0x11bc21781270af6 0x76420a830d0142 0x13e014804f0046) (w 0x26e42881f9002d 0x2860fc81ed1161 0x28417981df118d 0xcec0a4846f015f))) (q (q (w 0x2e602780290e82 0x30e59083231141 0xa6014804f0172 0x12e032804b0185) (w 0xcdc0dd86b3032d 0x3f0c04881a9035e 0x20541d8867102e2 0x173c11b82c503a6)) (q (w 0x102c00d83ed10ea 0x2ef200dc705061a 0x764014801b0bd2 0x227200dc02303ca) (w 0x12c00d8545033a 0x6c0398fa68037 0x6e01180290bd2 0x2db443e81e905e5)))) (q (q (q (w 0x2e742d184a70faa 0x28c451684970aae 0x3d426d86470986 0xc3419d80af0af6) (w 0x5242f4874103b2 0x166421785f108de 0x6c251828b0b3e 0x12e01186050052)) (q (w 0x17cc0c48d3f1ed5 0x130c1438a2d0b0e 0x17a438280f50c8e 0xa2c21785f108de) (w 0x24a027c6050946 0xee42a0858103be 0x13c2378705050e 0x8c014801b0096))) (q (q (w 0x238a039c41503b2 0x3e4075801703be 0x1cf4025804f00e6 0x8c014801b08de) (w 0x6e0ec8415061a 0x8e43d80a710f1 0xa627f83a117f1 0x11f2025c6d30569)) (q (w 0x11477783570d62 0x2432027c30d0c56 0xd5c3238be304ea 0x116418684ab0662) (w 0x7b447140738292 0x2db43ad409190a2 0x7b408f8fae8127 0x244049813303be)))))) (q (q (q (q (q (w 0x152c096812f024e 0x7e408e8bbc8123 0x49c049809111d2 0x2462a5812d025e) (w 0x52c43e81f5118d 0x9c16c84ab0c8e 0x76407c816900de 0x2442a5814908b2)) (q (w 0x13c5e2885080df 0x116407a81690692 0x357c43e40af8292 0x1bc05788c703ea) (w 0x152c20a81d90122 0x275c014845c8173 0x31e2014c9c900c2 0x148c53e4061854e))) (q (q (w 0x2e406780fb0052 0x23a44f980af118e 0x152c20a801b03b2 0x182014c06f0122) (w 0x3bbc20083eb1462 0x1c2c0bf8331091a 0x18618683b70212 0x16d4124833f101d)) (q (w 0x33c2a188c509fe 0xc3462a88cb01ee 0x26c030845d01ea 0x3ac050814b11a6) (w 0x6c0ec80f501f6 0x2442a5814908b2 0x52a030c1f900de 0x1840ec816900fa)))) (q (q (q (w 0x21aa03ec0910052 0x357c049804f178a 0x1840b4834900fa 0x11640ec80290402) (w 0x2442a584150292 0x1bac025402980de 0x11740b4807300f6 0x24c463857b01ea)) (q (w 0xa40d881df03da 0x76420a854b0122 0x29406840298036 0xac20a801b0097) (w 0x13e0f280290362 0x23d4330848b11c9 0xdcc245406186e6 0x1ce1b982a280df))) (q (q (w 0x23dc014888b00c2 0x3742027c04f0036 0xb642038d2d0276 0x119c26d8bc70a42) (w 0x62c18685930342 0x3c1a030c6bf0d62 0x21e42068087004e 0x29405381fb1016)) (q (w 0xa400d81d9082a 0xa2203dc1350276 0x63c151407d9602 0xec4777807d00f6) (w 0xb6423e863b084a 0x1ac418683c50c6a 0xca435f86bb0aa6 0x13c03085c50e12))))) (q (q (q (q (w 0x70a03dc70b0036 0x1f609d8267014e 0x2460e180a71081 0x295a04dc0a5113d) (w 0x73c008819f09e6 0x154c1a7804503ae 0x28604e86bf0d76 0x3bbc04584f900cd)) (q (w 0x7ec01180a106a2 0x1f4048809b001e 0x18403d80fd01da 0x6c0ec84150e16) (w 0x186027818b0052 0x122c04682a30849 0x7ec02785c50046 0x6c014809b06e6))) (q (q (w 0x34c5e74023882a 0x136c19988f9080e 0x8c1dc81a108ce 0x184027818b061a) (w 0x1d147348c148047 0x19ac589844f005a 0x3bbc1758f711382 0x14e42588d050662)) (q (w 0x184011813d0b92 0x8e00d830d009e 0x13e43281ff10f9 0x1860fd82011141) (w 0xe0c17b877908e9 0xc3442580e318f2 0x27cc24589c880cf 0x22c03381ff06e6)))) (q (q (q (w 0x12ac77784db05d6 0x4f42588d050662 0x76420a830d0e16 0x184027802b0036) (w 0x2f42033c0290046 0x17e44288a0f18aa 0x12ac77783b105d6 0x1ee48c830d0662)) (q (w 0x28c15d84c10161 0x27241dc84db08ae 0x21c7778353162a 0x1ec79180fd05d6) (w 0x275c0a78919061a 0x19c04d81ff06e6 0x8c0158061009e 0xa400d81d9082a))) (q (q (w 0x2dc51883ea8047 0x3bf42c0808f0772 0x317c0e885cd0b92 0x3c777813b001a) (w 0x3e52027c09d0802 0x1141ab8567053a 0xc340278491012e 0x3c777813b000a)) (q (w 0xaac05b4045813a 0x27427c8045053e 0x30c0ec81f10602 0x8c032800f1dde) (w 0xedc23e40458052 0x38c29c838318f6 0x105418680450136 0x3c77780c30036))))))) (q (q (q (q (q (q (w 0x116014802300ca 0x26c0f886231195 0xcc466a870b005a 0xc3409d8c55008a) (w 0x8c032801b082a 0x115c00b40458052 0x13e09e81350b02 0x18d400b88d50795)) (q (w 0x1604273845708fa 0xcc435886bf0e16 0x1c8c257830d009e 0xa40618065082a) (w 0x5e01181f1008a 0x13e46280030b01 0x13c385813d0661 0x30c032801711a2))) (q (q (w 0x5e0f880290046 0xdcc29c848b1185 0xee4273848280c3 0x5c0308581009e) (w 0x105418681f111a6 0xa401180c30036 0x6c20a804b008a 0x5e01480230186)) (q (w 0xb5a00dc7191635 0x5da011c9770006 0xf744d1402981d2 0x208a025c523008b) (w 0x13e1d2837300ae 0x112a02bc0450895 0x13c386406188b2 0x1843c186f70daa)))) (q (q (q (w 0x13e225880900ae 0x12e413804b0721 0x210202bc003104d 0x8fa02bc0570a76) (w 0x123c24c80570a86 0x196413804b092a 0x11444048d290421 0x126402b823f1f86)) (q (w 0x209c0258495091e 0x20c4109884a80cf 0x12a033c06500ce 0x171c165404b8026) (w 0x1f651480f280f7 0x3ca043c3fd05d1 0x1194173408b8636 0x23e60980f2811b))) (q (q (w 0x3ca048c6f70f29 0xc3432c40978da2 0x27636e84cc8137 0x3ca050cd050a15) (w 0x1c0c1c040a384c6 0x2be382862c814b 0x10fa058c38501e5 0x2c644de40b78ec2)) (q (w 0xb205cc30d0676 0xbc401640c385da 0x326121802c818f 0xb2068c20f0059) (w 0xbe401640d385c2 0x37e17d802c81af 0xb2074c2fd0059 0xb9401640ed84e6))))) (q (q (q (q (w 0x1fe03f802c81ef 0xb2040c0810059 0x1b4016407580ea 0x3f6122802c80db) (w 0xb2084c2550059 0x964016410b84ae 0x46e12f802c8223 0xb208ec25d0059)) (q (w 0x96c016407980f2 0x4ae13c802c823f 0xb209ac2770059 0x9b4134402d84fe) (w 0xd9c02b8cd68283 0x52e37980651096 0x194425806f1015 0x2114244883100ae))) (q (q (w 0x12c22784510296 0x8a2037c82700ce 0x1dbc265860d1af6 0x52c422806f1046) (w 0x15c4138fc300ca 0x1852025c04b00ce 0x1b6c6834057823a 0xcc42240658ae2)) (q (w 0xdcc1b783671046 0xa8c01c40679f7a 0x187442487070c1e 0x123c2268fc308a2) (w 0x19c02588090932 0x34aa01cc5431096 0x133c0b4406f80fe 0x53638285688297)))) (q (q (q (w 0x11442268cf30435 0x32241a9414f9f86 0x1a6c56641558e0a 0x20c411781af0e22) (w 0xe4037814f012a 0x2a407a832f01a2 0x208c0278fc30716 0x123c2d18495089a)) (q (w 0x52400384590932 0x1524428804b0e46 0x210410085dc812b 0x53c01c886b1062) (w 0x1b4c0278fc300de 0x116422688230096 0x1c42880950292 0x2a601c85ca812b))) (q (q (w 0x12642478549012a 0x2560a48459092a 0x15c4054c0a910a1 0x12c2a4880b012a) (w 0x116424a8499091e 0x25640486270292 0x18e47bd831d0db5 0x135c38885b51d6e)) (q (w 0x2040a784851062 0x15c422686d3009e 0xe442084ff0096 0x202c04a8427085e) (w 0x1c2402b404f8a92 0x2a4027880880af 0x10bc2478499092a 0x11401c404f8a92)))))) (q (q (q (q (q (w 0x113430740398a46 0x11447e1865f0132 0x4741a840459062 0x2660848a02812b) (w 0xfdc5948351086a 0x3252054c33b027a 0x12920a7c36f0dbe 0x56601c8841009e)) (q (w 0x11641887010089 0x13c42580671275 0x12e01c88410096 0x16fa027c56d13a5) (w 0xe5a033c36f06e6 0xcb44f1415b81be 0x267409d813f11ea 0xb462a88ad01be))) (q (q (w 0x1b2c50c811d0e7a 0x11c430a8b1100da 0x18243138709023a 0xe209dcca113fa) (w 0x57e01380398d9e 0x131c47a832d1431 0x26741ab8a651eea 0x93418a83830066)) (q (w 0x26720b1c7090096 0x9c07e805101ca 0x278c0338440804f 0x278c033818482d7) (w 0x5ce040802c82e3 0x58c0638171115a 0x32a43048ca1004e 0x278c4fe86250c4e)))) (q (q (q (w 0x58e040801e804f 0x9c0b181711159 0x14ec4fe86271952 0x26741b98cd6804f) (w 0x197c50c86ed00a2 0x10942a188ad0aa2 0x5c403c803882e3 0x18243138027084a)) (q (w 0x7a013c9fd1942 0xe603c84c70192 0x7c53280c91e09 0x5d63858e7a82e3) (w 0x9e08e813b004d 0x4ee06380f70529 0x30a20bbc76110dd 0x684216417f823a))) (q (q (w 0x22b4001889c830f 0xf3436582268313 0x1aa4083835106ae 0x296451c8709023a) (w 0x3fc077804a831b 0x326064813481df 0x3fe09781270095 0x184a092c1250095)) (q (w 0xefa0c8c4710236 0x47c224419781fa 0x4740284199825e 0x279c3138fc519ca) (w 0xa541898170833b 0x7c06180d3049a 0x24a0b8c11d005a 0x3f4197409381d2))))) (q (q (q (q (w 0xee42cd419f81f2 0x6961ea89f08347 0xc4c1a881090529 0xe5a0d3c9bd14da) (w 0x31c09541a9818e 0xd7c00389908357 0x6c638681af86c6 0x3544f886d30de2)) (q (w 0x24ec4f841b78a46 0x27220dcc52301aa 0x214447480b1032e 0x41c093812d079a) (w 0xc3402d835706a6 0x2abc4f4811d0e12 0x6ee061802c8163 0x2c457e819d1321))) (q (q (w 0x49c06240b18de2 0x31603480750096 0x27a4384811d0162 0x25e2058cfad155e) (w 0x1b4c37880b10362 0x2c629180d513e2 0x6e20cec11d0059 0x3220d8c00706da)) (q (w 0x50c02580c300ea 0x1ae436586cd062a 0x3260bf8199023a 0x291a0cccae9000d) (w 0x3240bf811d0cda 0x25e40d880c98e02 0x2c44f989190332 0x474672419999ca)))) (q (q (q (w 0x6c4062802c8363 0x31605889f30e0a 0x6be4bc81af1b9d 0x148c06a89f1018a) (w 0x6dc0d88978818b 0x6de38284288363 0x27c405889f3035e 0x4ec0d8852301aa)) (q (w 0x305406280c71232 0x6644c886d30de2 0x3f1429180d513e2 0x2c41b988a08163) (w 0xd4c1be812a818b 0x264404489e881ab 0x502044c9ef13e6 0xbd40db80a1009a))) (q (q (w 0x10dc04380df18c2 0x42404d404d87f2 0xdda04dc33902c2 0x6c39a848d094e) (w 0x6e1db87190c92 0x174c207817907b5 0x28638185d10b1a 0x3d820a0c0d10f0d)) (q (w 0x2b4c00884430086 0x16341800d000a 0x36036811f00a1 0x354a0bcc65f0321) (w 0x197c0fe8b950f76 0x4aa0c8c42501be 0x4240aa419981a2 0x50419741558cce))))))))) (q (q (q (q (q (q (q (q (w 0x5740d341af886e 0x198c088855082bb 0x6de0888e8e8363 0x208a0dcc9050759) (w 0x18020dfc19f088e 0x70e32f85ad16ea 0x54008800b0095 0x13c432686948017)) (q (w 0x2400781588023 0x9ac09540158026 0x1b1429582a9000a 0x2acc00a82710b8e) (w 0x37c34b86670f76 0x1d40ac400589ee 0x3441f5406980d2 0x49c075828682b3))) (q (q (w 0x72e1b78358838b 0x4fe08f813f0bc5 0x5661db83c302b1 0xd620e7c0b113ad) (w 0x34432341d186e6 0x2a0eac5f703a7 0x1d8418480a1073e 0xdac6d740a18e32)) (q (w 0x75e36c896f12fa 0x8b2050c7030141 0x14642b7802104a6 0x76c45240218a2e) (w 0x17442c681b883bb 0xc240bb830b0016 0x5de50388cb0ec2 0x2bf435386ef1a16)))) (q (q (q (w 0x2da40bb41b9802a 0x2a7447086a50dde 0xda40dc80150fa2 0x75c0e5804703ba) (w 0x5dc6d7899482ef 0x26420bbc1cb0db2 0x150c0bb89e903b6 0x5de16f853f15d2)) (q (w 0x5de0bb856115f9 0x6e619480a709d5 0x66a0ebc31d0491 0x1684287417782ee) (w 0x6c2fd800b0ba2 0x134c1db83090ec2 0x3440d441db8e06 0x323467e88ba8353))) (q (q (w 0x1062a1804083bb 0x150c0a38daf1149 0x2812020c0410dae 0x17636b805d108e) (w 0xdcc36b8daf140d 0x1b5c6d7897c83bf 0xdcc0ef8dcf06e6 0x6f61b981bc83bf)) (q (w 0xed20f1c6d71ab5 0xe3c14184550c8a 0x1a8c35281e30fda 0x16c470c84bd0e1a) (w 0x26c44fa86db00ca 0x33943048571037a 0x14b400b81670bde 0x1b5c0ed81df0676))))) (q (q (q (q (w 0x5dc0b6805d0a46 0x12a020c04106e6 0x260098009001e 0x7bc6e7400f8082) (w 0x3c0cd401392de 0x13ac3de400f8a7e 0x37bc72440198032 0x1760e8870c8083)) (q (w 0x1c1425581d30171 0x191c07b839680cb 0x4bc093804b01fa 0x174004808100ca) (w 0x5dc00c84250082 0x11c00785610dae 0x106020842480cb 0x1c340c784ff1e9d))) (q (q (w 0x17bc0d481a7020e 0x2436b808108de 0x339418b805d0ac2 0x11c03280190082) (w 0x3c2b086d702ee 0xb7c00781b90336 0xd341be8134801f 0x106617870c8033)) (q (w 0x862032cae912f9 0x26401640b981ae 0x26606b807f0172 0x392205cc0a701b1) (w 0xdfc1eb40d795d2 0x20432783971706 0x5444a897905a2 0x4ac036826a81b3)))) (q (q (q (w 0x21e06f8087072e 0x2941e985bd0015 0x1c0c3b487bb07fe 0xe5c152815c814b) (w 0x1da41fc843d0102 0x1c1402688a901be 0x35c0238769002a 0x12d434c412f801e)) (q (w 0x89427d807f016a 0x37c3dd80a5015a 0x4bc0a483bd0ed2 0x55421e83f31406) (w 0x1c141fc800d009a 0x11c3b480df01ae 0x12006c015001e 0x19d400680b90252))) (q (q (w 0xb7c00780470ed2 0x10dc0a08086800b 0x19d4019876901be 0x13ec2ea8224801b) (w 0x2e5434b8c410016 0x58426c86671842 0x1c3b487bb02ae 0x3400ac0310586)) (q (w 0x3c023800501be 0x73c45040058012 0x1c0401e835a801b 0x2e8c7cb8020801f) (w 0x1a9c3528af1150e 0x5443868fc50f52 0x2bdc06e800f020e 0x15c36584870056)))))) (q (q (q (q (q (w 0x1b5c1b580bf023a 0x25ba007c54308da 0x3c0d9402195d2 0x38ac57e400f800a) (w 0x15f201ec00f0057 0x58c016829d098e 0x227a023c11d0102 0xf4023800f01ca)) (q (w 0x99201ec009000a 0xf47e2836901e6 0x11c010403d801e 0x263c37888e1112e) (w 0x14004800f007a 0x29c29f8264801f 0x27a007c00f0043 0x2f40058b950126))) (q (q (w 0x1c64184876103fa 0x3e6c05b8aa2807b 0x13632f87010ec2 0x5ba043cae91795) (w 0xf41cc8b83068a 0x244c289790142 0x154408e870115d2 0xdac002800f0cbe)) (q (w 0x36dc0248978807b 0x154408e836b007a 0x1400785430cbe 0x3c32f8551010e) (w 0x4ec0ce403d800a 0x2994093840300d2 0x197c08e8a49050a 0x474073804c8093)))) (q (q (q (w 0x1400484250056 0x11c49d889e80d3 0xae1b583690056 0xac4eb865d0019) (w 0x3c002800900d2 0x72c66b402b807a 0x1bc4004896f008e 0x1401e802b131e)) (q (w 0x13c4005402b95d2 0x37dc36181c30746 0xf60e687670b8e 0x2bc03d80c70021) (w 0x47430886c30eaa 0x463b3865f0e02 0x4471586d715f5 0x3c015803d014e))) (q (q (w 0xf432d8009000a 0x14004800f0056 0x5fc3658056801f 0x3c2368c9f0057) (w 0x50a034cae9000a 0xb7439986cb02ca 0xfe408e817f0f42 0x32464f407b8eca)) (q (w 0x21e00780050012 0x24e71588e11129 0x1140a180790375 0xc5452484710cda) (w 0xac16e87330d96 0x24c1fc811d02fe 0x3c00280090e82 0xae5748069010e))))) (q (q (q (q (w 0x1da40fe80630015 0x3740da40638cbe 0x5f406c406986de 0x2e54031842500d2) (w 0x1a4431e80090e86 0x15406f865f0ed2 0x2ba400780050056 0x1a629f80b88057)) (q (w 0x112007c00f0056 0x1b3c09f8a650072 0x1d0464f830d023a 0x2a015c00f000a) (w 0xc243b0801b03fa 0x9e01389848037 0x1ad407e80d507d5 0x1b3c09f8611008a))) (q (q (w 0x195a01cc30d023a 0x22ec1d88333021a 0x16ac3bd83cd1b5a 0x1b2c4bd86db1826) (w 0x34a408886c30d6a 0x7fc16881790aa2 0x25bc4bc889503a2 0x6c01385430072)) (q (w 0x243a0802b0cbe 0x9e00780050e02 0xae03680790089 0x150c44b81ef0e19) (w 0xcec37986d71bf6 0xec42404027804e 0x197c5888ab90222 0x3dc088802c810f)))) (q (q (q (w 0x5642638a64805b 0x63c080830d023a 0x140798425131e 0x24e013800f0dae) (w 0x7c197806d07a1 0x29b420580d101aa 0x474023835714ca 0x335a023c701061a)) (q (w 0x38ac64f81b306c6 0x3c0028009008e 0x7440c2409f804e 0x2864c881cf13ae) (w 0x106c2318e0311b9 0x7741ce808703aa 0x143412485ff019e 0x15c43918a871482))) (q (q (w 0x35d445d408789fe 0x23743c981d50b56 0x1b6a052c57104a2 0xa54052882b010e) (w 0x1c0404081a9005a 0x25ec2b8865f0dae 0x11c715897700ba 0x3c36b80050012)) (q (w 0x37bc049809f004e 0x1e4c46f405d8126 0x1a4a043c5ab0b6e 0x22f423d8029096a) (w 0x118c54881d90326 0x1140738cf301da 0x67c0df832f0902 0x17fc067839d0716))))))) (q (q (q (q (q (q (w 0x2a1c520850d0492 0x13fc2b887230e82 0x197c043899302f2 0x3ac03040298e02) (w 0x135c0b4848501f2 0x1784231810703b2 0x20ac5b78529011e 0xa5404380291036)) (q (w 0x52404081a9005a 0x13fc2b8865f0e02 0x4c44b402982f2 0x1bc4023896f0052) (w 0x24049805d131e 0x9c00786d7000a 0x1b5c01380a1013e 0x9e186817e8027))) (q (q (w 0x1bcc312854f1145 0x1c36b8035193e 0x140078013004e 0x197c5ca8062804f) (w 0x9c014c0df0ed2 0x922022c0050026 0xe2c54381af019e 0x15c42f58a431056)) (q (w 0x7640c884d70c7a 0x234164843b0d22 0x1da432f805502ae 0x114013867501be) (w 0x1c040048013082a 0x3e00786d7000a 0x63c66b40138042 0x4401e8e2b0cb6)))) (q (q (q (w 0x29c00280090026 0x3e0078069001e 0x2ba44ba4011994a 0x197c08e85508027) (w 0x3c00980050022 0x1240e581848043 0x4436c800902fa 0x3c01089c7000a)) (q (w 0x102009c00f0026 0xa44c683630036 0x197c01c89750de6 0x1438080130022) (w 0x6e00787410012 0x100c536813b0331 0x86186811d14ca 0xd8c00d83b3138d))) (q (q (w 0x4c008802112ea 0x9e0078009000a 0x1d0c44e8c2f0a9d 0x1bc4013898d000e) (w 0x844ba801b138e 0x2400280130022 0x46629800f801e 0x44678851f13f9)) (q (w 0x2762009c00f0c4e 0x150c451401b830a 0x1da410a8b6a804f 0xa64ca88a51196) (w 0x225201cc17d1325 0x1166368041800e 0x3a020c04112dd 0x150c768404799e2))))) (q (q (q (q (w 0x15c41b88627072a 0x34a435a804c8093 0x189c008800913fa 0x1640134055801e) (w 0x11c4f380550092 0x3c313852312f6 0x189c36b83710036 0x2e9404e401b801e)) (q (w 0x1c3444086a500be 0x374115838b083e 0xdb407088cb0052 0x1da41fc80330026) (w 0x2244bd8039132a 0x4433a80090e82 0x3c31386230dae 0x265406080328027))) (q (q (w 0x1bc4007862312fa 0x4433a80130592 0x4c01c897a8027 0x189c00880090036) (w 0x1c4514013801e 0x1b5c0c180128037 0xf44ec4013801e 0x189c00980a7008e)) (q (w 0x46008800f0012 0x1092009c01b1325 0xb8c007401b87de 0xd7c4b7400f8022) (w 0x14ec007401186d6 0xa60f78358804f 0x3bbc14a831306a9 0x15c44ce40398012)))) (q (q (q (w 0x11e4c6803d9322 0x12650a857113a1 0x15650385711399 0x2a202ecb071139) (w 0x4dc29b405f840e 0x34c01c40618a22 0x1c2c02f813d0186 0x16742c5800a8073)) (q (w 0x18e004829480bf 0x27e2034c00907e1 0x240b040878012 0x2360048a028113) (w 0x136a049c0090919 0x24234409d8012 0x286004856a813f 0x191a052c0091ddd))) (q (q (w 0x2404c40a98012 0x136004804c8133 0x6200ac0090029 0x240b840198012) (w 0x1ee004807a815b 0x35204dc0090135 0x2401040af8012 0x30c03484388013)) (q (w 0x2b2010c087040e 0x5fc18a802b8056 0x11e430840b58e82 0x1c1432f811d1622) (w 0x84069808c816f 0x1b40254021810e 0xac44eb407980f2 0x2363de8a06810f)))))) (q (q (q (q (q (w 0x279205cc10906a5 0x9c4c340bd8592 0x1b2c3a240bf92ee 0x144095815f0e4e) (w 0x276a060c11d01be 0x278a061ca09004e 0xb52063ca19004e 0xcec4ca89911796)) (q (w 0x267c013898e8193 0x27740138a1081a7 0x8e011898481ab 0x1fa206bc27b1339) (w 0x3663858139062a 0x2794015c6cf0055 0x276203dc07b023a 0x2fa070c9ff004e))) (q (q (w 0x31c4cf8ae900f6 0x1ee10980c3004e 0x1a9c3528f971745 0x1ea45788a870e1a) (w 0x39606e836f0db2 0x39e1c585630d01 0x1a9c35283211b22 0x7fc1b788e10db2)) (q (w 0x39c20e40eb81ba 0x2a7441787ed006e 0xf3407587d115e2 0x41c301835b0b56) (w 0x275406e80e5038e 0x1b0c35a86cb0a76 0x15c3098c9b01c2 0x7fc57480bf023a)))) (q (q (q (w 0x31c06a836f00f6 0x30c013846d0e0e 0x14fc4f940378426 0x9c109803700af) (w 0x1ee31280e0806f 0x1b9402680c793c2 0x2fa026c9e5001e 0x278c109804d15d2)) (q (w 0xde01b804d93b6 0x5e402f80ef016d 0xda02fc11d0262 0x189c07040378cba) (w 0xdc1098523016f 0x23408a804c806f 0x72401b816b006e 0x1360078346806f))) (q (q (w 0xda02bc02700ad 0x9c46240d5829e 0xdbc6e740dd91a6 0x47401540e5806e) (w 0xac05a89e48057 0x30c06980e5017e 0x17c063402b81aa 0x147202fc08713ca)) (q (w 0x2cfc05f805f004e 0x30c06e802b06d2 0x35401b845b0bbe 0x17e00789d48057) (w 0xdc1b7893b0055 0x15144eb402b8392 0x279201bc05700be 0x144c00789f30a7e))))) (q (q (q (q (w 0xae01580d5006e 0x764eb801d131d 0xde312853f13b1 0x1f9a015c65d0055) (w 0x2dc01540578a7e 0x1b641b7818501aa 0x9c48088ae8057 0xc5403c40878056)) (q (w 0x9bc11e80db072e 0x22740c083fb064a 0x1bb444485790a76 0x37c0158027115e) (w 0xe46c98894816b 0x14fc45088ab016a 0xe60158087112e 0x219205ac0c11151))) (q (q (w 0x7ac44480e30132 0x122c5b98bd504de 0x16ec29d889d00ba 0x21c44b80391116) (w 0x22bc38887230db2 0xac29f88a1004e 0x26601582608073 0x227424580b504dd)) (q (w 0xe41cd88970132 0x22ac44f8027115e 0x21c44f40398056 0x246c45740878056) (w 0x21c44b803b04de 0x227c0138039115a 0xac57a40398056 0x24ec45640398072)))) (q (q (q (w 0x21e0158039022a 0x21c452802b0c65 0x3cc0c440878056 0x1e406583528133) (w 0x2b404a8709023a 0x9bc07181cb1152 0xac01c8099010e 0x1524015c02b184e)) (q (w 0x21e53e802a8073 0x256015854313b1 0x29da05ac54b039d 0x21c01580b1014e) (w 0x2c633a8c9e810f 0xaa05bcad901c1 0x2bf44cf40c18a86 0x263a061c00f045e))) (q (q (w 0x2bf415040c795fa 0x30e01c80c28197 0x203c069c1d70e51 0x2634023818d109a) (w 0x16d449d8afd0022 0x177c007822f0db2 0xe42128711010e 0x3c11780c70186)) (q (w 0x3c11780cb0072 0x20405640118072 0xe40078987015b 0x30e015801115d2) (w 0x1b645438a4101a5 0x2b401540c78ae2 0xfc33d8b08815b 0x3adc35e80910466)))))))) (q (q (q (q (q (q (w 0x206c415885d1946 0xb4401fca81018e 0x3c11784250e22 0x25d404584ff0b6a) (w 0x181404380ad05ae 0x30c0088ae90072 0x24405689768123 0xac2a18ae90022)) (q (w 0x1457489868023 0x192048c0110072 0xc7449d40658022 0x213440787290492) (w 0x30e27f80ad867e 0x194574897505a2 0x1c8c01c86d90b6a 0x19604380910e22))) (q (q (w 0x1960328ae90045 0x4401c80051975 0x31e57e89948123 0x1b644c6803d0185) (w 0x16d42ef87110e46 0x442b080c715fa 0xac05a80910072 0x23430e838c807b)) (q (w 0xe4008803d084a 0x22c2da803e807b 0x21c4e68c3500aa 0x1c8c01c80110ac2) (w 0xa6201fc0910e22 0x2b2043c03f0072 0x16d404384ff0ae2 0xfc04887110db2)))) (q (q (q (w 0x1943108128810f 0x21c0e7803f007a 0x188401d402b8056 0xf40158425011a) (w 0x4401c800500ca 0x16060801106f6 0x1431380c10155 0x1431380948023)) (q (w 0x442c889fc8057 0x1601580050c4e 0x377a008c1330345 0xae08b879d0c2e) (w 0x91a01ccdef112d 0x61a01dc31101e2 0x1401d403d800a 0x1c2c07d80108077))) (q (q (w 0x16ec1e44011800a 0x227c003898e807f 0x1c440e04065800a 0x274a043c5b51bde) (w 0x12a045c3671b9e 0x1412040918e26 0x2b60028246812b 0xcca05ac00505d5)) (q (w 0x1419740c1800a 0x31e00281a08187 0x40a065c00501e1 0x141db40d3800a) (w 0x36e00283b881ab 0xc3a06ec0050619 0x1416140e5800a 0x3ae00283ea81cf))))) (q (q (q (q (w 0x222076c0050821 0x1422f4089800a 0x3c6002847c81df 0x24a07cc0050905) (w 0x142584093800a 0x40e00283ae8203 0x132a083c0050991 0x1404e4111800a)) (q (w 0x436002810c813b 0x157a08ac0050ab1 0x140504117800a 0x49e00285988143) (w 0x1992054c0050151 0x14183412b800a 0x1660028058825f 0x137a098c0050a05))) (q (q (w 0x141434133800a 0x4ee00284e2826b 0x178a066c0050199 0x141df4141800a) (w 0x53e00282da8287 0xca0a8c00502f5 0x1429e4033800a 0x55e00284d482ab)) (q (w 0x3ea07ac00501e9 0x1401840fb800a 0x57600286708063 0xab2003c005000d) (w 0x14240415f800a 0x16e002805a82c3 0x5a07ec00501f9 0x140684017800a)))) (q (q (q (w 0x596002819e81a3 0x71200ac0050029 0x140ac4167800a 0x5ae00281a882b3) (w 0x26a09fc005027d 0x140cb409b800a 0x4e002801282db 0x112020c0050081)) (q (w 0x140044045800a 0x261b3848a800b 0x3020b7c1ef0915 0x39403140c18062) (w 0x5de026842482e3 0x5e64c680071139 0x23aa0bdc5431139 0xd8456c417d95b2))) (q (q (w 0x5ee29d817a82ff 0x5ec44f8549138d 0x606654870c82f7 0x1bb429d81ef19ad) (w 0x5fc4ec418382f6 0x5ec376818312ee 0x264c090896e82ff 0x5ee376817b02fe)) (q (w 0x1d0400881ad1145 0x4c4086804a82ff 0x1a7401f418381b6 0xe2c0be86ed192a) (w 0x5fc02c813f0306 0x744376801701ba 0x325201fc7410022 0x27042a1817d83a2)))))) (q (q (q (q (w 0x33409a403f807e 0x189c06d870b027e 0x1d04008813d1146 0x32c069804a82ff) (w 0x16409f8135030f 0x4f438580db02fe 0x150c0e88cd682ff 0xfe376803f02fe)) (q (w 0x36c06980fd0159 0xfe01f817a82ff 0x2764117818f15b1 0x4d201fc741007e) (w 0x5fc02580cb0272 0x1c2c06d80dd027e 0x1bb40e88ad88197 0x279c4e489d70022))) (q (q (w 0xfe0bd8741007e 0x440658059112d 0xfc4c68991131e 0x122c008c74102f6) (w 0xfc2a18ed4807f 0x2c61b180b0807f 0xfc0bdc543112d 0x122a01fc01102de)) (q (w 0x2920b7c54303a2 0x4041aa804b016a 0x4fc38580dd027a 0x4f60b78010816b) (w 0x3b609580ed0095 0xf9466d82b90275 0x79c2dd8d6716b2 0x3b446f8047133a)))) (q (q (q (w 0x2644289818b016a 0x4741a940b5827e 0x37466583cd0336 0x1ec40a0416f8dae) (w 0x22f40b785bb021e 0x26440bd8059016a 0x4437686d7027a 0xfe01f870b0676)) (q (w 0x263c117818f1441 0x463a08011007e 0xc410380690869 0x37c3b78436807f) (w 0x3f406140b581ce 0x33409ec04b021f 0x42c02841418262 0x26c0c1410b80da))) (w 0x5be06e870b027e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,16980287575),(2,1148550411634270248),(3,1581209),(4,69824693067801),(5,14631420108),(6,123159664394264),(7,2089172),(8,123158188253270),(9,6711410712),(10,1148550409084182704),(11,12281454625),(12,57733181580107307199561768),(13,117661972267049),(14,7895710919488283607080),(15,91270472073256),(16,1153027618150522920),(17,117659959001142),(18,2576128490155799620174094440783916),(19,2089175),(20,105565331324985),(21,38386973832963681417617433),(22,1085494515534463016),(23,16912146488),(24,12953559197),(25,12953510000),(26,16107708528),(27,15100420182),(28,864774699727904792),(29,134154714120339),(30,117110941712541),(31,869291496649777309),(32,100059853537304),(34,819686471887036440),(35,9298167936027263213632),(36,9298239993615932465245),(37,9798992004),(38,139102583947390),(39,9298113846095242518553),(40,1085473624209555496),(41,47834460512281),(42,9298194957618987671645),(43,15100198953),(44,53332085645337),(45,127005875183751),(46,9298113859840010592280),(47,14228111444),(48,9076798001593164488851),(49,12483674284),(50,117653516058648),(51,1135024762163503129),(52,106115691282591),(53,720663361822556295),(54,9195020328),(55,1085476375001964584),(56,869299743725125656),(57,69827377504281),(58,84121834528808),(59,68727395917849),(60,9799016488),(61,8456642646),(62,572004987136565279),(63,9731907624),(64,10268778536),(65,572010482681241625),(67,450657327092879399054926864449),(68,12953559214),(69,1135023659967504409),(70,126458199507046),(71,12986944728738264948768),(72,7932942212246533095556),(73,16980091054),(74,134153036513444),(75,4353868498393769435161),(76,83571205922840),(77,1107991623890296872),(78,117109935161501),(79,119861197504711),(80,1139548706716352662),(81,38387564191842029173121079),(82,105015642783903),(83,15100207189),(84,95668518756505),(85,16980295780),(86,134152365310100),(87,74355911599816155940028456),(88,100063141961785),(89,37782068079683264107937804),(90,1139543209829449768),(91,69277152100408),(92,9076653868811560542248),(93,76171071329258066588868744),(94,963839597006733376),(95,100064014549046),(96,1098984423897145492),(97,12617810068),(98,1008859098928128057),(99,14295474325),(100,8377189821480931157299781278629928),(101,968391030759415848),(102,117107988676632),(104,11611185192),(105,14295408773),(106,2072821),(107,963875881695739968),(108,968380035039068307),(109,2007253),(110,1499315),(111,132504104607784),(112,8456536150),(113,860288144343277592),(114,1532083),(115,16980123837),(116,132503030603816),(117,134153036554404),(118,139100503122054),(119,12617588869),(120,134152365383828),(121,8322211925),(122,10537345173),(123,132503030849576),(124,76171329511625752029921428),(125,14295441557),(126,11074052136),(127,100615582834820),(128,118208171581587),(129,1148555906574942356),(131,16442687572),(132,100617059360808),(133,1085473624813527080),(134,134153036513413),(135,103364026212392),(136,139101174423700),(137,69826773524521),(138,140754468692125),(139,73751411710938005415968792),(140,314466089898014508338383159316),(141,127004801294376),(142,127005875298344),(143,100616522227752),(144,64877964484633),(145,12885827648),(146,716156463525970052),(147,140200014823574),(148,123708011634800),(149,16979828883),(151,9408979020803848446135),(152,14295728275),(153,140200686051463),(154,9076897068139576213652),(157,4021678473083544256540),(158,846758103605100584),(159,118209782013992),(160,959370083715842072),(161,117110270623897),(162,38387195238940657437827097),(163,1085473073513570328),(165,48362899538332722601689142),(166,1112489724348448852),(167,138552827977852),(168,16107708599),(169,6752310062980900307046),(170,84122639843412),(171,118210453495967),(172,139100503253032),(173,1085473624075337768),(174,131951932645510),(175,139101174382740),(176,15235252372),(177,91270472212520),(178,103364361756712),(179,9076897068139576238227),(181,132502762094632),(182,959367336212602920),(183,968391030826524712),(184,12013912236),(185,96768164569128),(186,968374537145335961),(187,117661972283516),(188,116553870213144),(190,864774699862622273),(191,117109934825512),(192,16912400440),(194,7785340984),(195,14295408774),(198,1022608294667887204909382819880),(199,117653516066873),(202,12885745728),(205,15436611648),(210,123153624596567),(213,1085462629093507112),(216,1085494518219137064),(219,9076883578784056729640),(232,105563317346361),(267,68725315657753),(272,100062269480985),(273,1153054011261837488),(317,1139528366354497600),(326,16107044928),(331,1080987615895617623),(332,14227923028),(336,1139528367697559616),(337,8523849784),(343,38387453493361539474243616),(360,9298113876332685008950),(395,1135023664799686749),(396,314474553079768619039928582175),(403,1153060608666992819),(404,1035951623716372582),(406,572004985794191385),(416,5756068777312087449624),(418,7822239228153448603702),(428,105563317280792),(449,16912449560),(454,16979361879),(459,96768030212136),(495,963886880704430134),(498,38388006945224996063715360),(509,8389574712),(524,314474552710815723168570286112),(528,68725315739689),(529,314473646569853338256736239648),(560,116561924366468),(565,725165861937610782),(605,824242854582845526),(611,140200551833772),(634,72845344589573134576918664),(653,9371914363979785339006),(666,7822243730107432730708),(690,139652338974776),(692,139649050722388),(694,69827377422361),(708,139646433132568),(750,314474553190431071833931874336),(765,1884387),(792,38388006895679900658098201),(808,77380550699843932397101228),(813,1013427578131185728),(845,38387896309796549945729055),(871,118209782268051),(877,13023964321523876667448),(914,37783433390982036237852701),(963,140200686117036),(967,1878051627853185044),(1011,14362001449),(1012,9076667379610442629270),(1094,1139543210634780829),(1108,15436283928),(1126,1148522920622260288),(1148,1040432131183337631),(1156,7084373967159050666048),(1181,8389320760),(1296,7919542328),(1312,3416445),(1314,309521886338974382107604516896),(1330,1040435979809603750),(1341,118207701221400),(1347,3416405),(1349,105563384610880),(1360,14093884498194169970750),(1362,100065826471990),(1388,7919673400),(1391,1531274456545656852),(1403,16107372568),(1452,314474553264276597673174933536),(1453,38388006895682650443800607),(1493,12987070831177568067609),(1505,75566940623001156706558099),(1516,6715317487940734992405),(1517,7822122132367738052740),(1558,15099961385),(1560,981897982155882520),(1576,16107044905),(1588,12885426217),(1590,105565330546729),(1613,17047617662),(1614,131953609973814),(1615,16107618358),(1620,2064501),(1629,17047535742),(1643,14228045880),(1645,314474553264218049228617269280),(1660,64877964566553),(1661,7674638256169058181253),(1683,130857387704535),(1708,114852565098911131977351237),(1715,314474553190431071832119705631),(1721,12986944723789791100945),(1726,9224480056518964297906),(1766,292183169190877664491052728342),(1767,8389066807),(1775,7785160759),(1783,8389140535),(1807,17047142519),(1813,14362787959),(1828,15436529718),(1870,64877964566583),(1968,7822356348138817650820),(2006,15033172009),(2021,17046683689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x43a0bdc00714f5 0x2f6a069c04b01a6 0x56408687e901da 0x374385813f0222) (w 0x335a076c0e7000e 0x3b44ba810f86ce 0x1bb4083853b13a6 0x4f2083c01102f6)) (q (w 0x36402541118262 0x36609f80d101fa 0x25d409ec6250065 0x25d2041c9cb0106) (w 0x20c47281570116 0x5ec08387230a76 0x31c06040838022 0x4c4069408b81b6))) (q (q (w 0x5bc09089788183 0x20c4f389c91142 0x20e3768011000e 0x164069c6270025) (w 0x20c0088107882a 0x30c2041c0831f5a 0x1dbc4468223022a 0x222457b88a901be)) (q (w 0x13d42304131800e 0x219467d807f00de 0x7ac26b80df08da 0x2d6c57b88a903b2) (w 0x4c41c1805d19b6 0x144c37680071112 0x349a037c3e70b76 0xe0c32a815f0d96)))) (q (q (q (w 0x336c15788a9019e 0x1bc2b981e10232 0xf9c2dd86ed000e 0x37c0b5803e80df) (w 0x40401080790eea 0x1b408d80508043 0x6dc0488062807f 0x30c0b080d101fa)) (q (w 0x17fc3c740518e0e 0x2462f28a451056 0x2a1c5208d5915bd 0x14dc09b81048203) (w 0x1ad436586c9021a 0xe9c04280b2820b 0x8344328d73004a 0xcec00083cd086a))) (q (q (w 0x19545508007114e 0x16bc2dc81051a4e 0x144c37680910b56 0x22a423687071112) (w 0x40442e882b000e 0x10540098711019e 0x5ac03440018dae 0x7641a0843500fe)) (q (w 0x6c404480510002 0x2bdc45480df007e 0x1d041c1805d0042 0x5aa000c513000e) (w 0xfc03480d1022e 0x39c06a8007016a 0x222c0008af71152 0x44003808300de))))) (q (q (q (q (w 0x192c19380948003 0x1dbc05a806901a2 0x2012c0e701aa 0x20c28986ed021e) (w 0xd4c08e88a88003 0x10406e870b00e2 0x4ea028c007082a 0x108c6b38a4507d2)) (q (w 0x237438881e70b76 0x176376898505a2 0xcc061867502b9 0xc402e813f01b2) (w 0x24202ec4150316 0x237438881e70b76 0xcc4bd8bd9130a 0x144c18b86d7000e))) (q (q (w 0x18940a8897a80d3 0x174034867500df 0x17602886d70a26 0x2c07e84e51ec1) (w 0x223408a8397013e 0x4ac03c80df0ede 0x354076897b193a 0xf3405a8c9e8017)) (q (w 0x2c1a28bd90232 0x3b446e81e70b76 0x144c003805d01aa 0x3f41cb400b80a2) (w 0x16ac03080790096 0x244383846d007e 0x1c4436b80df1c92 0x1440f9815712f6)))) (q (q (q (w 0x845ec88bb193a 0x1c3a0898505a2 0x860ab897b0a26 0x25ec01080251939) (w 0x20c000800b02ae 0x2404140018022 0x4400380011142 0x2409e89788013)) (q (w 0x6008800113ce 0x4400081071f59 0x276437681208003 0x4420a800100ca) (w 0x25dc09e89d88013 0x600080110012 0x344072810b00c5 0xf4018808b0222))) (q (q (w 0x15c466d4009818e 0x272c4fe81ff07b2 0xe0a005c6f91326 0x464c9838d1bde) (w 0x1bdc2918e9d0541 0x441c180030002 0x37bc0ca40218002 0x5140ca40258042)) (q (w 0x272012c001004a 0x204016816b02e2 0x5a407e81248063 0x3d423580a900d6) (w 0xcf46e6403d8102 0x16d437b8dcf19b6 0x13ec05d869880a3 0x7640fb887301d2)))))) (q (q (q (q (q (w 0x237c01e88bd00a2 0x20427f807d005a 0x37bc4ca898d008e 0x1ddc2a487230002) (w 0x266a01ec7410e46 0x8401c803d1bde 0xac06b4021804a 0x373c079852306ce)) (q (w 0x86000802106ce 0x9600180f30531 0xd5c05680fd0a69 0x16c08e870902aa) (w 0xc06e8025011a 0x3cc29180990046 0x84000838301aa 0x42407b81728047))) (q (q (w 0x25ec012c0dd013a 0x5c20c88a31396 0x18744fd897b1192 0x1c4436985b50e4a) (w 0x5b40b3804a8057 0x25ec01cc05b0e12 0x25f201ec0db13ea 0x2992012c0250062)) (q (w 0x232c06e811d01f2 0xe44c140319176 0x3ec0188025140a 0x16d4392872301b6) (w 0x23a012c7110da6 0x272c0c680171052 0x16d437b89f512f6 0x80c07e814a8063)))) (q (q (q (w 0x1a6c01688dd0152 0x1bdc4be82d10102 0xe607a87110e46 0x336c2ee84170db5) (w 0x1bdc4e68055011e 0x11e36987230b6a 0x14d4028c0fd02c5 0x1c244148357011e)) (q (w 0x5c023818d023a 0xc42da86f701ba 0xc401c80868063 0x20a42f240318da6) (w 0x260c024818d002e 0x1bdc0128031140a 0xd4a012c7230b6a 0x47438480dd01c6))) (q (q (w 0xac01288a5112a 0xd5c0288908804b 0x6544ca811d0e12 0x9444b896f01ba) (w 0x8601080010046 0x8e4fe806715b1 0x8c1c68cf904f5 0x9607986f70a46)) (q (w 0x42408f80930181 0x401280208057 0x52401482a2804b 0x3c407b86508063) (w 0x2eac45e80c7013a 0x6544ca80c91052 0x1c8c00085b501b6 0x3440d5403981ba))))) (q (q (q (q (w 0x237c08e8a65014a 0xe44c680970336 0xc406e80731336 0x1ddc00080210dee) (w 0x863a080250e46 0x9600080030705 0xc37b85230045 0xc6001899c8047)) (q (w 0x6c00080230049 0x6e00080210a46 0x8463486d30225 0x8c04c401b8036) (w 0x400d8021800e 0xb403f83408047 0x5041c580890bba 0x22242bc88a9007e))) (q (q (w 0x22ac36980070012 0x8c0008217000e 0xcc02040258036 0xfc060402d882a) (w 0x15e42ee8e490716 0x1b4c01988bb03e6 0x9401680350012 0x2601180010036)) (q (w 0x2400d841501a5 0x960118001042e 0xb400486f700ed 0x400d8023004a) (w 0x1c00085230a9a 0x2ac4fe40098036 0x429186250037 0x189400840238012)))) (q (q (q (w 0x943188122804b 0x9601180090002 0x189445186210079 0x27d2016c0250012) (w 0x23ac464809d11f2 0xcb439280dd0c42 0x16d44c9897b0da6 0x9401686250e22)) (q (w 0x18a401180090002 0x37bc4c640258012 0x28c0058010805b 0x2e39185b5005a) (w 0x5c5ac867707c9 0x1bdc4c989cb12f6 0x94312800b0b6a 0x2e00480010046))) (q (q (w 0x4a008c0010042 0x15b400bc4150c4a 0x1bc00580090022 0x4600580090cea) (w 0x13a010c0531395 0x19d403780210146 0x4401180170e46 0x2600080090016)) (q (w 0x2e00481a50001 0x244c880c50546 0x15b400640118002 0x2400580010a46) (w 0x401989788003 0x279c31280110012 0x2629f80018012 0x148c00d400b93b2))))))) (q (q (q (q (q (q (w 0x1504451400b8016 0x2a006c00113b2 0x2a008c00d0ada 0x264a006c00d00e6) (w 0x444bd800d0252 0x151c000400d8002 0x272c2a388a28023 0x360068001014e)) (q (w 0x25ea005c2a30015 0xdcc1b389930252 0x2e000800d0016 0x2a006c54b0001) (w 0x35f200bc6ed15b2 0x4e436780a1023a 0x564086804b0a22 0x35406e870b027e))) (q (q (w 0x8e08480928043 0x177c004818f0039 0x260008017185a 0x51a00ec5450001) (w 0xdcc00b8415001a 0x740bc400d802e 0xf7a012c001014e 0x177c012801d06ce)) (q (w 0x400b80090a46 0x4a40004017801a 0x148c00b801d0cb6 0x3600680010012) (w 0x3400482970001 0x2c36a841502fa 0xdc004c00d051a 0x1894004400b8002)))) (q (q (q (w 0x5e0588008801b 0x6200ec61b0011 0x884009402581fa 0x6a016c6250027) (w 0x360058523001a 0x5e00b80358546 0x2c05385471395 0xd420a81d10002)) (q (w 0x105400881d0806f 0xe2c18c4011806a 0x4b429a88e502ca 0xca4384811d06ae) (w 0x37401b801d0022 0x2420a81d1002e 0x3400580a70a46 0x60008035185a))) (q (q (w 0x24000802d0069 0x19d40a889928017 0x189400580010012 0x26c06040018012) (w 0xe346548dde8013 0x2e4bd800101c2 0x3644f8027115d 0x32005c61d0015)) (q (w 0x12ec093400d8002 0x32c015817f13ca 0x5d2008c00101ba 0x440bb80210046) (w 0x41c180dd001a 0x148c001804c8023 0x4600083830022 0x5e02581031785))))) (q (q (q (q (w 0x42408f809d019a 0x38c457870506a6 0x406e817f01b6 0x3fc0a68134803b) (w 0x5fc00e80fb0286 0x406e851301b6 0x740078cba803b 0x18142fd84150022)) (q (w 0x6a010c0010016 0x2c20a80cb0c3a 0x37420480b88017 0x61c00b401b8e0a) (w 0x8e1b983fa802f 0x5e38280db002d 0x8437780230015 0x1bbc010837319ae))) (q (q (w 0x34400c80ea8017 0xd5c1a98043098e 0x5fc04e8017023e 0x6c38280dd01b6) (w 0xd8c70f870c802f 0x44ff86d5130e 0x8600085888037 0x3c011c549113d)) (q (w 0x602015c01b004e 0xb6007800306c6 0x144c0168aa51129 0x3c01580271c56) (w 0x405b402b8036 0x9c01583731c56 0xc0c0402d8036 0xac1b9802d006b)))) (q (q (q (w 0x6c00780271c56 0x282400e800e8037 0x59200ec0010bf6 0x38c07f8075004a) (w 0x7408e815314ca 0x4600080dd0022 0x17ec5048017001d 0x2bc077401d8002)) (q (w 0x1c2406e80fd003e 0x146c2b2401f823a 0x144ff86d5003e 0x54c64d800106e6) (w 0x4400e80dd023a 0x400d84150016 0x640218186800b 0x36c0688095015a))) (q (q (w 0x2994002800f098e 0x105400e811d02a6 0x400d80dd0016 0x12c0218018800b) (w 0x37406d803b012a 0x267c03c815a8017 0xec64d8001000a 0x402f856901b6)) (q (w 0x261c70f83671442 0x144cf8007115e 0x18944ff40118002 0x144cf80330002) (w 0x2a2a008c0010022 0xa449d4019800a 0x17c00280310032 0x5ac3c340198002)))))) (q (q (q (q (w 0x54060843700da 0x2f400c80df0ed2 0xa3402f8011004e 0x48a00ac001000a) (w 0x5200cc015000a 0x24ea00dc00100f6 0x53c31280050026 0x9c00c801b0006)) (q (w 0x400a805f0022 0x2334068800a8027 0x1408e8a6506ae 0x1606e817f0e0a) (w 0x17ec00b81330011 0x17c0098705000a 0x3a002c0010022 0x1600880050a26))) (q (q (w 0xe0c01380030045 0x402f40098042 0x449d80e08017 0x4431380048023) (w 0x14005800918da 0xd9449d800c8023 0x2c0048011000e 0x11449d4011800a)) (q (w 0x2c0048011017e 0x32004c001000a 0x1084002400d8a92 0x3400183831516) (w 0x24ea003c00b000e 0x1c04c803306b2 0x1e004800b001a 0x2600280011f95)))) (q (q (w 0xdd402c8003005d 0x147d68005000e 0x1e02b80048007 0x14fc7158c2d0069) (w 0x1e0018005000e 0x32a40c287e70009 0x1c097853f185a 0x314400280090006)) (q (w 0x18a4000805f000a 0x22000c513000a 0x1001e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h60 h64 h92 h100 h108 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z797,Z4148,Z797,Z797⟩,Z1591,(R u52 Z2554 52)⟩,⟨⟨(R u100 Z187 100),Z3911,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1041 u92 92) u116 116),(R u108 (R u100 Z1855 100) 108),Z2887⟩,⟨⟨Z504,Z3985,Z504,Z504⟩,Z1229,(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨⟨(R Z665 u69 69),Z4060,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1481 85),Z2354,Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,Z822,(R Z1632 u64 64),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z333,Z3931,Z333,Z333⟩,(R u85 Z1105 85),(R u37 Z1908 37),(R u57 Z2918 57)⟩,⟨⟨Z532,Z4004,Z532,Z532⟩,Z1311,Z2168,(R u121 Z3144 121)⟩,⟨⟨Z707,Z4081,Z707,Z707⟩,Z1516,Z2375,Z3412⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,Z920,Z1659,Z2767⟩,⟨⟨Z429,Z3948,Z429,Z429⟩,(R u85 Z1159 85),(R u37 Z1962 37),(R u121 Z2938 121)⟩,⟨⟨Z560,Z4024,Z560,Z560⟩,Z1363,(R u108 Z2256 108),Z3211⟩,⟨⟨Z755,Z4100,Z755,Z755⟩,Z1542,Z2401,Z3519⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3885,(R Z164 u36 36),(R Z164 u36 36)⟩,Z979,(R Z1763 u114 114),Z2838⟩,⟨⟨Z478,Z3967,Z478,Z478⟩,Z1213,Z2031,(R u57 Z2954 57)⟩,⟨⟨Z602,(R Z4042 u114 114),Z602,Z602⟩,Z1400,Z2325,Z3292⟩,⟨⟨Z781,Z4129,Z781,Z781⟩,Z1566,(R (R Z2456 u44 44) u64 64),Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z807,Z4153,Z807,Z807⟩,Z1597,(R u52 Z2604 52)⟩,⟨⟨Z285,Z3918,Z285,Z285⟩,(R u85 Z1061 85),(R u37 Z1878 37),Z2895⟩,⟨⟨Z513,Z3990,Z513,Z513⟩,(R u57 Z1239 57),(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨⟨(R Z670 u69 69),Z4065,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1496,Z2361,Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,Z829,Z1640,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z346,Z3935,Z346,Z346⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z542,Z4009,Z542,Z542⟩,Z1319,(R Z2193 u44 44),(R Z3181 u64 64)⟩,⟨⟨Z720,Z4085,Z720,Z720⟩,Z1521,Z2381,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z932 u114 114),(R u37 (R u1 Z1678 1) 37),Z2793⟩,⟨⟨(R u65 Z443 65),(R Z3953 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,Z1367,(R u108 (R u100 Z2264 100) 108),(R Z3234 u64 64)⟩,⟨⟨Z766,Z4115,Z766,Z766⟩,Z1546,Z2415,Z3525⟩⟩,⟨⟨⟨Z175,Z3897,Z175,Z175⟩,Z985,(R u100 Z1796 100),Z2842⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1217,Z2046,(R u121 Z2982 121)⟩,⟨⟨(R Z612 u92 92),Z4046,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1406,Z2333,Z3299⟩,⟨⟨Z785,Z4134,Z785,Z785⟩,Z1573,(R (R Z2460 u44 44) u64 64),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z813,Z4160,Z813,Z813⟩,Z1603,(R Z2642 u116 116)⟩,⟨⟨Z290,Z3922,Z290,Z290⟩,(R u85 Z1068 85),(R u101 Z1891 101),(R Z2907 u116 116)⟩,⟨⟨Z518,Z3996,Z518,Z518⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨Z681,Z4070,Z681,Z681⟩,Z1506,Z2367,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z847 1) 21),Z1647,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z400,Z3940,Z400,Z400⟩,Z1128,(R u101 Z1939 101),(R u121 Z2930 121)⟩,⟨⟨Z547,Z4015,Z547,Z547⟩,(R Z1336 u92 92),(R u108 Z2201 108),Z3199⟩,⟨⟨Z724,Z4089,Z724,Z724⟩,Z1532,Z2386,Z3449⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,Z945,(R u101 (R u65 Z1704 65) 101),(R Z2802 u114 114)⟩,⟨⟨Z460,Z3959,Z460,Z460⟩,Z1182,(R u101 Z1997 101),Z2946⟩,⟨⟨(R Z588 u44 44),Z4033,(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1388 u92 92),(R u37 Z2287 37),Z3247⟩,⟨⟨Z772,Z4120,Z772,Z772⟩,Z1556,Z2420,Z3569⟩⟩,⟨⟨⟨Z179,Z3902,Z179,Z179⟩,(R u52 Z999 52),(R u100 Z1801 100),Z2856⟩,⟨⟨Z495,Z3976,Z495,Z495⟩,Z1221,Z2051,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z645,Z4051,Z645,Z645⟩,(R u60 Z1412 60),Z2341,Z3306⟩,⟨⟨Z789,Z4139,Z789,Z789⟩,Z1582,(R u108 Z2468 108),Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z817,Z4167,Z817,Z817⟩,Z1609,Z2646⟩,⟨⟨Z309,Z3926,Z309,Z309⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R Z2911 u116 116)⟩,⟨⟨Z525,Z4000,Z525,Z525⟩,Z1288,(R Z2141 u44 44),(R u121 Z3132 121)⟩,⟨⟨Z697,Z4074,Z697,Z697⟩,Z1512,Z2371,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R u65 Z873 65) 85),(R Z1655 u92 92),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,(R u21 Z1144 21),Z1958,(R u121 Z2934 121)⟩,⟨⟨Z554,Z4019,Z554,Z554⟩,(R Z1340 u92 92),(R u108 Z2250 108),Z3207⟩,⟨⟨Z750,Z4094,Z750,Z750⟩,Z1538,Z2390,Z3500⟩⟩,⟨⟨⟨Z149,Z3880,Z149,Z149⟩,Z969,(R Z1735 u36 36),Z2814⟩,⟨⟨Z472,Z3963,Z472,Z472⟩,Z1193,Z2019,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u108 Z595 108),Z4037,(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z1392 u92 92),(R u101 Z2313 101),Z3260⟩,⟨⟨Z777,(R Z4125 u114 114),Z777,Z777⟩,Z1560,Z2427,Z3575⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3907,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1037 u92 92) u116 116),(R u108 (R u100 Z1846 100) 108),Z2862⟩,⟨⟨Z499,Z3981,Z499,Z499⟩,Z1225,(R u100 Z2055 100),(R u57 Z3012 57)⟩,⟨⟨Z654,Z4056,Z654,Z654⟩,(R u21 Z1449 21),Z2345,(R Z3315 u124 124)⟩,⟨⟨Z793,(R Z4143 u114 114),Z793,Z793⟩,Z1586,Z2485,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z804,Z4149,Z804,Z804⟩,Z1592,(R u52 Z2557 52)⟩,⟨⟨Z258,Z3914,Z258,Z258⟩,(R u21 Z1052 21),(R u108 (R u100 Z1859 100) 108),Z2888⟩,⟨⟨Z505,Z3986,Z505,Z505⟩,Z1230,(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨⟨(R Z666 u69 69),Z4061,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1482 85),Z2356,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,Z1634,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z334,(R Z3932 u114 114),Z334,Z334⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R u57 Z2919 57)⟩,⟨⟨Z533,Z4006,Z533,Z533⟩,Z1312,Z2170,Z3158⟩,⟨⟨Z710,Z4082,Z710,Z710⟩,Z1517,Z2376,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3840,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,(R u37 (R u1 Z1666 1) 37),Z2768⟩,⟨⟨(R u65 Z434 65),Z3950,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z561,Z4025,Z561,Z561⟩,Z1364,(R u108 (R u100 Z2258 100) 108),Z3227⟩,⟨⟨Z757,Z4101,Z757,Z757⟩,Z1543,Z2411,Z3521⟩⟩,⟨⟨⟨Z172,Z3886,Z172,Z172⟩,Z980,Z1765,Z2839⟩,⟨⟨Z479,Z3968,Z479,Z479⟩,Z1214,(R Z2034 u36 36),(R u57 Z2956 57)⟩,⟨⟨(R u108 Z604 108),Z4043,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u60 Z1401 60),Z2329,Z3293⟩,⟨⟨Z782,Z4131,Z782,Z782⟩,Z1570,(R Z2457 u44 44),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4154,Z809,Z809⟩,Z1598,Z2613⟩,⟨⟨Z287,Z3919,Z287,Z287⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),Z2900⟩,⟨⟨Z515,Z3991,Z515,Z515⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨⟨Z671,Z4066,Z671,Z671⟩,Z1500,Z2362,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,Z830,Z1641,Z2700⟩,⟨⟨(R Z348 u69 69),Z3936,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨Z543,Z4010,Z543,Z543⟩,Z1331,(R Z2194 u44 44),(R Z3182 u64 64)⟩,⟨⟨Z721,Z4086,Z721,Z721⟩,Z1527,Z2382,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z933 u114 114),(R u101 (R u65 Z1692 65) 101),Z2794⟩,⟨⟨(R u65 Z446 65),Z3954,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z568,Z4029,Z568,Z568⟩,Z1379,(R u108 (R u100 Z2267 100) 108),(R Z3235 u64 64)⟩,⟨⟨Z767,(R Z4116 u114 114),Z767,Z767⟩,Z1550,Z2416,Z3563⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3899,(R u100 Z176 100),(R u100 Z176 100)⟩,Z988,(R u100 Z1797 100),Z2849⟩,⟨⟨Z488,(R Z3973 u114 114),Z488,Z488⟩,Z1218,Z2047,Z2999⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R u60 Z1407 60),Z2335,Z3300⟩,⟨⟨Z786,Z4135,Z786,Z786⟩,Z1574,(R (R Z2461 u44 44) u64 64),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z814,Z4161,Z814,Z814⟩,Z1605,(R Z2643 u116 116)⟩,⟨⟨Z293,Z3923,Z293,Z293⟩,(R u85 Z1069 85),(R u101 Z1892 101),(R Z2908 u116 116)⟩,⟨⟨Z519,Z3997,Z519,Z519⟩,(R u121 Z1274 121),Z2117,(R u57 Z3111 57)⟩,⟨⟨Z683,(R Z4071 u114 114),Z683,Z683⟩,Z1507,Z2368,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z849 1) 21),Z1648,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z401,Z3941,Z401,Z401⟩,Z1129,(R u101 Z1940 101),(R u121 Z2931 121)⟩,⟨⟨Z548,Z4016,Z548,Z548⟩,(R Z1337 u92 92),(R u108 Z2203 108),Z3204⟩,⟨⟨Z734,Z4090,Z734,Z734⟩,Z1533,Z2387,Z3458⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,Z959,Z1712,(R Z2804 u114 114)⟩,⟨⟨Z463,Z3960,Z463,Z463⟩,Z1187,(R u101 Z1998 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z589 u44 44),Z4034,(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1389 u92 92),Z2299,Z3257⟩,⟨⟨Z773,Z4122,Z773,Z773⟩,Z1557,Z2421,Z3570⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3903,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1016,Z1808,Z2858⟩,⟨⟨Z496,Z3977,Z496,Z496⟩,Z1222,Z2052,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z647,Z4052,Z647,Z647⟩,(R u60 Z1413 60),Z2342,Z3310⟩,⟨⟨Z790,Z4140,Z790,Z790⟩,Z1583,(R u108 Z2473 108),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,Z819,Z1618,(R u52 Z2648 52)⟩,⟨⟨(R Z323 u5 5),Z3927,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57)⟩,⟨⟨Z528,(R Z4001 u114 114),Z528,Z528⟩,Z1294,(R Z2143 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z698,Z4075,Z698,Z698⟩,Z1513,Z2372,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R u65 Z875 65) 85),Z1656,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z405,Z3945,Z405,Z405⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z555,Z4020,Z555,Z555⟩,Z1341,(R u108 (R u100 Z2251 100) 108),Z3208⟩,⟨⟨Z751,Z4095,Z751,Z751⟩,Z1539,Z2392,Z3501⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,Z970,(R u100 Z1751 100),Z2815⟩,⟨⟨Z474,Z3964,Z474,Z474⟩,Z1196,Z2020,(R u57 Z2951 57)⟩,⟨⟨Z596,Z4039,Z596,Z596⟩,Z1393,(R u101 Z2317 101),Z3261⟩,⟨⟨Z778,Z4126,Z778,Z778⟩,Z1561,Z2428,Z3578⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,(R Z1038 u116 116),(R u108 (R u100 Z1849 100) 108),(R u52 Z2865 52)⟩,⟨⟨Z501,Z3982,Z501,Z501⟩,Z1226,(R u100 Z2056 100),(R u57 Z3013 57)⟩,⟨⟨Z656,(R Z4057 u114 114),Z656,Z656⟩,(R u21 Z1461 21),Z2346,(R Z3316 u124 124)⟩,⟨⟨Z794,(R Z4144 u114 114),Z794,Z794⟩,Z1587,(R Z2537 u114 114),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z4150,Z805,Z805⟩,Z1595,Z2594⟩,⟨⟨Z261,Z3916,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1867 100) u116 116),Z2889⟩,⟨⟨Z507,Z3987,Z507,Z507⟩,Z1231,(R u57 Z2076 57),(R u121 Z3038 121)⟩,⟨⟨(R Z668 u69 69),Z4063,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1487 85),Z2358,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,Z1635,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z335,Z3933,Z335,Z335⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨⟨Z539,Z4007,Z539,Z539⟩,Z1313,(R Z2191 u44 44),(R Z3179 u64 64)⟩,⟨⟨Z712,Z4083,Z712,Z712⟩,Z1519,Z2377,Z3424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,Z923,(R u37 (R u1 Z1672 1) 37),Z2770⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z563,(R Z4026 u114 114),Z563,Z563⟩,Z1365,(R u108 (R u100 Z2260 100) 108),(R Z3232 u64 64)⟩,⟨⟨Z761,Z4102,Z761,Z761⟩,Z1544,Z2412,Z3522⟩⟩,⟨⟨⟨Z173,Z3895,Z173,Z173⟩,Z982,Z1785,Z2840⟩,⟨⟨Z480,Z3970,Z480,Z480⟩,Z1215,(R u100 Z2043 100),(R u121 Z2978 121)⟩,⟨⟨(R u108 Z606 108),Z4044,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u60 Z1403 60),Z2330,Z3294⟩,⟨⟨Z783,Z4132,Z783,Z783⟩,Z1571,(R (R Z2458 u44 44) u64 64),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4155,Z811,Z811⟩,Z1599,Z2639⟩,⟨⟨Z288,Z3920,Z288,Z288⟩,(R u85 Z1064 85),(R u101 Z1889 101),Z2905⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R (R (R u60 (R Z3075 u44 44) 60) u64 64) u188 188)⟩,⟨⟨Z677,Z4068,Z677,Z677⟩,Z1503,Z2365,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z836 1) 21),Z1642,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3938,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z544,Z4013,Z544,Z544⟩,Z1334,(R Z2195 u44 44),Z3183⟩,⟨⟨Z722,(R Z4087 u114 114),Z722,Z722⟩,Z1529,Z2383,Z3437⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z934 u114 114),(R u101 (R u65 Z1698 65) 101),Z2795⟩,⟨⟨Z455,Z3956,Z455,Z455⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z577,Z4030,Z577,Z577⟩,Z1384,(R (R u108 Z2272 108) u124 124),(R Z3236 u64 64)⟩,⟨⟨Z769,Z4117,Z769,Z769⟩,Z1553,Z2417,Z3564⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3900,(R u100 Z177 100),(R u100 Z177 100)⟩,Z989,(R u100 Z1799 100),Z2850⟩,⟨⟨Z491,Z3974,Z491,Z491⟩,Z1219,(R u100 Z2049 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,(R u60 Z1409 60),Z2336,Z3304⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,Z1577,(R u108 Z2462 108),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z815,Z4163,Z815,Z815⟩,Z1606,(R Z2644 u116 116)⟩,⟨⟨(R Z296 u69 69),Z3924,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2909⟩,⟨⟨Z521,Z3998,Z521,Z521⟩,(R u121 Z1277 121),(R Z2138 u44 44),(R u57 Z3112 57)⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,Z1510,Z2369,Z3339⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z402,Z3942,Z402,Z402⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R u121 Z2932 121)⟩,⟨⟨Z550,Z4017,Z550,Z550⟩,(R Z1338 u92 92),(R u108 Z2204 108),Z3205⟩,⟨⟨Z747,Z4092,Z747,Z747⟩,Z1536,Z2388,Z3467⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,Z967,Z1729,Z2806⟩,⟨⟨Z470,Z3961,Z470,Z470⟩,Z1190,(R u101 Z2000 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R Z590 u44 44),Z4035,(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1390 u92 92),(R u101 Z2304 101),Z3258⟩,⟨⟨Z774,Z4123,Z774,Z774⟩,Z1558,Z2424,Z3572⟩⟩,⟨⟨⟨Z181,Z3904,Z181,Z181⟩,Z1018,Z1811,Z2859⟩,⟨⟨Z497,Z3979,Z497,Z497⟩,Z1223,Z2053,(R u57 Z3010 57)⟩,⟨⟨Z648,Z4054,Z648,Z648⟩,(R u60 Z1414 60),Z2343,(R Z3311 u124 124)⟩,⟨⟨Z791,(R Z4141 u114 114),Z791,Z791⟩,Z1584,Z2475,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,Z820,(R Z1629 u64 64),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z331,Z3929,Z331,Z331⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u57 Z2915 57)⟩,⟨⟨Z530,(R Z4002 u114 114),Z530,Z530⟩,Z1300,Z2150,(R u121 Z3138 121)⟩,⟨⟨Z701,Z4077,Z701,Z701⟩,Z1514,Z2373,Z3385⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,Z883,(R Z1657 u92 92),Z2753⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,Z1347,(R u108 Z2253 108),Z3209⟩,⟨⟨Z753,Z4096,Z753,Z753⟩,Z1540,Z2394,Z3505⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,Z971,(R u100 Z1753 100),Z2829⟩,⟨⟨Z475,Z3965,Z475,Z475⟩,Z1197,Z2025,(R u57 Z2952 57)⟩,⟨⟨(R u108 Z598 108),Z4040,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1397,(R u101 Z2320 101),Z3262⟩,⟨⟨Z779,Z4127,Z779,Z779⟩,Z1562,Z2430,Z3579⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3909,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R Z1039 u92 92) u116 116),(R u100 Z1851 100),(R u52 Z2871 52)⟩,⟨⟨Z502,Z3983,Z502,Z502⟩,Z1227,Z2057,(R u57 Z3014 57)⟩,⟨⟨Z660,Z4058,Z660,Z660⟩,(R u85 Z1475 85),Z2347,Z3317⟩,⟨⟨Z795,(R Z4146 u114 114),Z795,Z795⟩,Z1588,(R u52 Z2544 52),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,Z4152,Z806,Z806⟩,Z1596,(R u52 Z2600 52)⟩,⟨⟨Z284,Z3917,Z284,Z284⟩,(R u85 Z1060 85),(R u37 Z1873 37),Z2894⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,Z1235,(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨⟨(R Z669 u69 69),Z4064,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),Z2359,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,Z827,Z1636,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z343,Z3934,Z343,Z343⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R u57 Z2922 57)⟩,⟨⟨Z541,Z4008,Z541,Z541⟩,Z1314,(R Z2192 u44 44),(R Z3180 u64 64)⟩,⟨⟨Z718,Z4084,Z718,Z718⟩,Z1520,Z2378,Z3432⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,(R u37 (R u1 Z1677 1) 37),Z2776⟩,⟨⟨(R u65 Z440 65),Z3952,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z564,Z4027,Z564,Z564⟩,Z1366,(R u108 Z2262 108),(R Z3233 u64 64)⟩,⟨⟨Z762,Z4114,Z762,Z762⟩,Z1545,Z2414,Z3524⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3896,(R u100 Z174 100),(R u100 Z174 100)⟩,Z983,(R Z1788 u36 36),Z2841⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,Z1216,Z2045,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z609 108),Z4045,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u60 Z1404 60),Z2332,Z3298⟩,⟨⟨Z784,(R Z4133 u114 114),Z784,Z784⟩,Z1572,(R Z2459 u64 64),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,Z4159,Z812,Z812⟩,Z1600,(R Z2641 u116 116)⟩,⟨⟨Z289,Z3921,Z289,Z289⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R Z2906 u116 116)⟩,⟨⟨Z517,Z3995,Z517,Z517⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z3105⟩,⟨⟨Z678,Z4069,Z678,Z678⟩,Z1504,Z2366,Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z842 1) 21),Z1646,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z353,Z3939,Z353,Z353⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R u57 Z2929 57)⟩,⟨⟨Z546,Z4014,Z546,Z546⟩,(R Z1335 u92 92),Z2196,(R Z3184 u64 64)⟩,⟨⟨Z723,(R Z4088 u114 114),Z723,Z723⟩,Z1530,Z2385,Z3439⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R u101 (R u65 Z1703 65) 101),Z2799⟩,⟨⟨Z459,Z3957,Z459,Z459⟩,Z1180,(R u101 Z1996 101),(R u121 Z2945 121)⟩,⟨⟨(R Z587 u44 44),Z4032,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1385,(R u37 Z2278 37),Z3237⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,Z1554,Z2418,Z3566⟩⟩,⟨⟨⟨Z178,Z3901,Z178,Z178⟩,(R u52 Z996 52),(R u100 Z1800 100),Z2855⟩,⟨⟨Z492,Z3975,Z492,Z492⟩,Z1220,(R u100 Z2050 100),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z642 u5 5),Z4050,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u60 Z1410 60),Z2340,Z3305⟩,⟨⟨Z788,Z4137,Z788,Z788⟩,Z1580,(R u108 Z2466 108),Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z816,Z4164,Z816,Z816⟩,Z1607,(R Z2645 u116 116)⟩,⟨⟨(R Z298 u69 69),Z3925,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,(R u101 Z1895 101),(R Z2910 u116 116)⟩,⟨⟨Z522,Z3999,Z522,Z522⟩,(R u121 Z1280 121),(R Z2140 u44 44),(R u57 Z3117 57)⟩,⟨⟨Z693,Z4073,Z693,Z693⟩,Z1511,Z2370,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1654 u92 92),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z403,Z3943,Z403,Z403⟩,(R u21 Z1142 21),Z1957,(R u121 Z2933 121)⟩,⟨⟨Z551,Z4018,Z551,Z551⟩,Z1339,Z2222,Z3206⟩,⟨⟨Z749,Z4093,Z749,Z749⟩,Z1537,Z2389,Z3495⟩⟩,⟨⟨⟨Z146,Z3879,Z146,Z146⟩,Z968,Z1732,Z2811⟩,⟨⟨Z471,Z3962,Z471,Z471⟩,Z1191,Z2011,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z591 u44 44),Z4036,(R Z591 u44 44),(R Z591 u44 44)⟩,(R Z1391 u92 92),(R u101 Z2311 101),Z3259⟩,⟨⟨Z775,Z4124,Z775,Z775⟩,Z1559,Z2425,Z3574⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3905,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1036 u92 92),Z1817,(R u52 Z2860 52)⟩,⟨⟨Z498,Z3980,Z498,Z498⟩,Z1224,(R u100 Z2054 100),(R u57 Z3011 57)⟩,⟨⟨Z650,Z4055,Z650,Z650⟩,Z1415,Z2344,(R Z3313 u124 124)⟩,⟨⟨Z792,(R Z4142 u114 114),Z792,Z792⟩,Z1585,(R u108 Z2478 108),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,(R Z1631 u64 64),(R u52 Z2651 52)⟩,⟨⟨Z332,Z3930,Z332,Z332⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u57 Z2917 57)⟩,⟨⟨Z531,Z4003,Z531,Z531⟩,Z1309,Z2161,(R u121 Z3143 121)⟩,⟨⟨Z702,Z4078,Z702,Z702⟩,Z1515,Z2374,Z3408⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,Z906,(R Z1658 u92 92),Z2764⟩,⟨⟨(R u1 Z408 1),Z3947,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨Z558,Z4023,Z558,Z558⟩,Z1362,(R u108 (R u100 Z2254 100) 108),Z3210⟩,⟨⟨Z754,Z4099,Z754,Z754⟩,Z1541,Z2399,Z3517⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,Z972,Z1756,Z2837⟩,⟨⟨Z477,Z3966,Z477,Z477⟩,Z1199,Z2026,(R u57 Z2953 57)⟩,⟨⟨(R u108 Z600 108),Z4041,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u60 Z1398 60),(R u101 Z2322 101),Z3263⟩,⟨⟨Z780,Z4128,Z780,Z780⟩,Z1563,Z2435,Z3582⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3910 u114 114),(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1040 u92 92) u116 116),(R u108 (R u100 Z1853 100) 108),(R u52 Z2878 52)⟩,⟨⟨Z503,Z3984,Z503,Z503⟩,Z1228,(R u57 Z2067 57),(R u57 Z3015 57)⟩,⟨⟨Z663,Z4059,Z663,Z663⟩,(R u85 Z1478 85),Z2348,Z3318⟩,⟨⟨Z796,(R Z4147 u114 114),Z796,Z796⟩,Z1589,(R u52 Z2553 52),Z3649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
