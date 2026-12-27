import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2722622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 139650862661696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 869299194305052832) (lf 1080992019110461608)) (node (node (lf 918828892453707908) (lf 3539313) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243495) (lf 16644923512) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 141303419347121)) (node (node (lf 47830836371463) (lf 138548666662936) (lf 47830836371463) (lf 47830836371463)) (lf 99517749035156) (lf 8120967255) (lf 16712122600)) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 53332690051153) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3490127) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 16644595832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715013) (lf 68726792429645)) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 14966972615) (lf 1007667)) (node (node (lf 100615985488007) (lf 10469859356) (lf 100615985488007) (lf 100615985488007)) (lf 1107989974220062870) (lf 14832853147) (lf 14020088513050675347516)) (node (node (lf 35736342749213) (lf 15436415078) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211743) (lf 125909316706469) (lf 3277079))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 1044931881915941000) (lf 125358687682646) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1035941177349128326) (lf 69826572574823)) (node (node (lf 15944596496403) (lf 11275468816) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607913) (lf 62128917192721) (lf 8121131061)) (node (node (lf 720660063086346376) (lf 10603986974) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819341499) (lf 14832853149) (lf 14093884496544902529118)) (node (node (lf 106113677910173) (lf 12080472116) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117047) (lf 128108608413863) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3539303) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315267629) (lf 126459138850916) (lf 7315267629) (lf 7315267629)) (lf 1794243) (lf 131407143362735)) (node (node (lf 99516071190661) (lf 10939990040) (lf 99516071190661) (lf 99516071190661)) (lf 6863008549520194945170) (lf 14765555860) (lf 16712130791)) (node (node (lf 981886983818403986) (lf 1597475) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 69825364451415) (lf 9408965512754617893054)) (node (node (lf 1859747) (lf 131953610063926) (lf 1859747) (lf 1859747)) (lf 35738356260913) (lf 62129454227529) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 14362894422) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1153027620096835744) (lf 876643)) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600047) (lf 17047576702) (lf 7449600047) (lf 7449600047)) (lf 14832738445) (lf 9445818464107209818288)) (node (node (lf 87421443301523) (lf 10940022812) (lf 87421443301523) (lf 87421443301523)) (lf 93694038668630720082395158) (lf 8120885273) (lf 8389615707)) (node (node (lf 88521357615255) (lf 16912769148) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472861) (lf 12986944728738600452128) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3211609) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 17047249022) (lf 128104447402149) (lf 128104447402149)) (lf 15369543813) (lf 139104396091621)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 14966972559) (lf 2023651)) (node (node (lf 6715326495144419672198) (lf 138548935098396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136309) (lf 16846119067) (lf 139105067180253)) (node (node (lf 53328528793617) (lf 16644374648) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956063) (lf 1062977070778040516) (lf 3162395))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 1433773) (lf 131955757547606) (lf 1433773) (lf 1433773)) (lf 4899528713) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 13087408144) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320592) (lf 1728595) (lf 2023543)) (node (node (lf 87971199090824) (lf 131951999451166) (lf 87971199090824) (lf 87971199090824)) (lf 12819325083) (lf 139103053652125) (lf 14093884494345342271550)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866551) (lf 8781695141208057757862) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 3195245) (lf 92918464454789) (lf 92918464454789)) (node (lf 90673421238059478307602444) (lf 136354743648356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5436448837) (lf 9372026984762365821102)) (node (node (lf 10537312389) (lf 105563317338136) (lf 10537312389) (lf 10537312389)) (lf 31339638464533) (lf 6376054807) (lf 17114783959)) (node (node (lf 51129237069845) (lf 1335368) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311901) (lf 69825364353055) (lf 141304358969585)) (node (node (lf 10773348923200854310916) (lf 12885450816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 11806208975238779568160) (lf 13282196226605860028488) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 15302418532) (lf 127005338443943) (lf 127005338443943)) (lf 680003) (lf 1925347)) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 1007733)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730989123407757334) (lf 8120770585) (lf 17114833147)) (node (node (lf 105014032031895) (lf 12215189558) (lf 105014032031895) (lf 105014032031895)) (lf 7084401006900703232156) (lf 8634112179769926238370) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3342681) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 15435874376) (lf 97318121808009) (lf 97318121808009)) (lf 56630687899719) (lf 139104396091565)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 62128917192783) (lf 2056403)) (node (node (lf 1677910037) (lf 11275583518) (lf 1677910037) (lf 1677910037)) (lf 66524816023605) (lf 68725718605853) (lf 1153060609606910172)) (node (node (lf 35736342732817) (lf 105565196386356) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672815) (lf 1062977070777794724) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3457381) (lf 13355835527) (lf 13355835527)) (node (lf 1433763) (lf 15301640288) (lf 1433763) (lf 1433763)) (lf 12175328519692063703106) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 15771762704) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 1728659) (lf 8121147447)) (node (node (lf 50029859676187) (lf 1376291) (lf 50029859676187) (lf 50029859676187)) (lf 9224227824150620029082) (lf 69825498701915) (lf 140204578824383)) (node (node (lf 1335331) (lf 13087719478) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 1908841) (lf 3326251))) (node (node (node (lf 42333143965709) (lf 3244399) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992677) (lf 15772467302) (lf 12684992677) (lf 12684992677)) (lf 7315497029) (lf 62129856946225)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 93091568007182266614972436) (lf 135804653068487) (lf 16577650871)) (node (node (lf 85837127663781805736230924) (lf 1335392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 95509714830349899919622172) (lf 122610245099679) (lf 141304224751809)) (node (node (lf 99517145063557) (lf 12885688384) (lf 99517145063557) (lf 99517145063557)) (lf 106115691421873) (lf 136905372803303) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 1925315) (lf 127005875364007) (lf 127005875364007)) (lf 1728707) (lf 62129722662989)) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11745419407) (lf 100949364644900102929432590) (lf 974931)) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 8255135771) (lf 17114816699)) (node (node (lf 8191210140627843072142) (lf 1376328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356244535) (lf 107598678076773038304280644) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 792726454291169416) (lf 16643981384) (lf 792726454291169416) (lf 792726454291169416)) (lf 127008023109831) (lf 139104127393965)) (node (node (lf 12013756563) (lf 83572547584016) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 53331750395921) (lf 1728691)) (node (node (lf 84122774184073) (lf 10603749406) (lf 84122774184073) (lf 84122774184073)) (lf 4228358203) (lf 68725718491165) (lf 1153060608667254972)) (node (node (lf 53330676293657) (lf 117659824472116) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3408231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1925307) (lf 16107044960) (lf 1925307) (lf 1925307)) (lf 1925325) (lf 140203907735727)) (node (node (lf 12147925139) (lf 139647641436176) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 14765670596) (lf 7986798679)) (node (node (lf 87421711769747) (lf 12214255651) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311931) (lf 53332690001951) (lf 9445881521099734106302)) (node (node (lf 811043) (lf 125356540198966) (lf 811043) (lf 811043)) (lf 9371810785588751483038) (lf 66528037642343) (lf 3244337))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 100344827939109294114897932) (lf 13577312605488510992432)) (node (node (lf 47832447000599) (lf 10201423896) (lf 47832447000599) (lf 47832447000599)) (lf 99517816152213) (lf 1108003719927611542) (lf 141303956300009)) (node (node (lf 103914654638221) (lf 15436374118) (lf 103914654638221) (lf 103914654638221)) (lf 139101174472891) (lf 140202699514015) (lf 1157564759124410560)) (node (node (lf 125906229502117) (lf 15772155968) (lf 125906229502117) (lf 125906229502117)) (lf 106115557105825) (lf 132506789388457) (lf 3408193))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 589891) (lf 1368103) (lf 1368103)) (lf 1153027620231151792) (lf 1925227)) (node (node (lf 17043571204103) (lf 3359091) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154436111) (lf 16912449643) (lf 3154436111) (lf 3154436111)) (lf 15906480325) (lf 141303419314385)) (node (node (lf 47832447049751) (lf 139648178307096) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 6510272537) (lf 17181909224)) (node (node (lf 86441664369572614550798358) (lf 16643981347) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472885) (lf 6510338081) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11953832472922519257092) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 16040714439) (lf 811059)) (node (node (lf 118208171532423) (lf 15771861020) (lf 118208171532423) (lf 118208171532423)) (lf 9076653868811560468630) (lf 16846151899) (lf 14020088513050675216444)) (node (node (lf 53328528793629) (lf 1376363) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956087) (lf 130307766132933) (lf 3375385))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 385069) (lf 126458199326806) (lf 385069) (lf 385069)) (lf 44535120453701) (lf 62129856897103)) (node (node (lf 29138736029715) (lf 98965710602256) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 132505178595473) (lf 8389566565)) (node (node (lf 87971199107220) (lf 125354929586206) (lf 87971199107220) (lf 87971199107220)) (lf 12685107379) (lf 16980353229) (lf 14093884496544902529086)) (node (node (lf 88521357598865) (lf 15772057652) (lf 88521357598865) (lf 88521357598865)) (lf 106115691307167) (lf 131407143297191) (lf 3227943))) (node (node (node (lf 92918464454791) (lf 3178857) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094009381) (lf 15301697636) (lf 4094009381) (lf 4094009381)) (lf 1925339) (lf 140203773255855)) (node (node (lf 10268876933) (lf 11275534360) (lf 10268876933) (lf 10268876933)) (lf 1482805) (lf 1761367) (lf 16712130775)) (node (node (lf 981886983952621714) (lf 1335363) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 69825364451359) (lf 141304359002361)) (node (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (lf 35738356228145) (lf 66527500738633) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 786499) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1597507) (lf 1007723)) (node (node (lf 96216999387271) (lf 3375481) (lf 96216999387271) (lf 96216999387271)) (node (lf 7449468943) (lf 136355548954736) (lf 7449468943) (lf 7449468943)) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 100615582834835) (lf 11275567132) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407855654) (lf 8120967241) (lf 8389615675)) (node (node (lf 105014166282391) (lf 17046683683) (lf 105014166282391) (lf 105014166282391)) (lf 103915996946589) (lf 6913040483) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3227993) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 14362001480) (lf 97318121824393) (lf 97318121824393)) (lf 1026932878448541828) (lf 132507057823949)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 16040714383) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 139648446742556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558553) (lf 1810525) (lf 141304224653533)) (node (node (lf 53330676293663) (lf 16912810108) (lf 53330676293663) (lf 53330676293663)) (lf 34638576148511) (lf 1062977070778040484) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (node (lf 1417379) (lf 136353804124246) (lf 1417379) (lf 1417379)) (lf 5436416069) (lf 69826438291535)) (node (node (lf 29139004465157) (lf 9664266256) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 6107619411) (lf 8523817079)) (node (node (lf 1269787) (lf 136350046027806) (lf 1269787) (lf 1269787)) (lf 16845889723) (lf 1135028616763637916) (lf 141304358985951)) (node (node (lf 106113677861009) (lf 139650057355316) (lf 106113677861009) (lf 106113677861009)) (lf 140200551866527) (lf 9076843046387410583718) (lf 3244331))) (node (node (node (lf 92919001325701) (lf 3342701) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 6241787981) (lf 1974385)) (node (node (lf 12147990677) (lf 10201096216) (lf 12147990677) (lf 12147990677)) (lf 93089501971846011145191444) (lf 5839052823) (lf 17114783927)) (node (node (lf 51129505521685) (lf 14362001443) (lf 51129505521685) (lf 51129505521685)) (lf 68723570810925) (lf 105784551419033653416149022) (lf 141304358969537)) (node (node (lf 99517413531813) (lf 13087801408) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 132506789404901) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3490121) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 15435874371) (lf 100616656707719) (lf 100616656707719)) (lf 811075) (lf 2056427)) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 11879702671) (lf 139654620758136) (lf 11879702671) (lf 11879702671)) (lf 5302181903) (lf 958515)) (node (node (lf 118208171548823) (lf 10469531676) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730988573316399126) (lf 1549304248285069336) (lf 16980599003)) (node (node (lf 7010483411371519295630) (lf 12886278208) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9298023808194401632412) (lf 1876069) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 876616) (lf 128104984289445) (lf 128104984289445)) (lf 56629748359175) (lf 139104127590605)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 53331750395977) (lf 2056371)) (node (node (lf 2214797335) (lf 98966650126366) (lf 2214797335) (lf 2214797335)) (lf 66524279119897) (lf 68725987057741) (lf 1153060609606910140)) (node (node (lf 53328528777233) (lf 12080144436) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672799) (lf 1892455) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3506533) (lf 11208417415) (lf 11208417415)) (node (lf 1532079) (lf 15435874400) (lf 1532079) (lf 1532079)) (lf 1695949) (lf 132507192058063)) (node (node (lf 10268876947) (lf 131951059927056) (lf 10268876947) (lf 10268876947)) (lf 3959873587) (lf 14698602707) (lf 8523800679)) (node (node (lf 32437673615379) (lf 1376419) (lf 32437673615379) (lf 32437673615379)) (lf 1548349) (lf 53332690034719) (lf 140204578693311)) (node (node (lf 303139) (lf 12214403126) (lf 303139) (lf 303139)) (lf 140200551768223) (lf 62129454243941) (lf 3391789))) (node (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 7315628109) (lf 62129856913457)) (node (node (lf 30238247673875) (lf 10201333784) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025196665124454420) (lf 1108007568553951430) (lf 2039929)) (node (node (lf 121506840682651) (lf 15301640227) (lf 121506840682651) (lf 121506840682651)) (lf 95509714816837451367415836) (lf 140202699579599) (lf 141304224686273)) (node (node (lf 125906229469349) (lf 125357211287616) (lf 125906229469349) (lf 125906229469349)) (lf 106115691323553) (lf 132506789404841) (lf 3391803)))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 127005875298439) (lf 16107044931) (lf 127005875298439) (lf 127005875298439)) (lf 1859779) (lf 62129722662957)) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452263) (lf 14027448519) (lf 974899)) (node (node (lf 100615985488019) (lf 10469769244) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161190) (lf 104576584825608357357961242) (lf 9372081034554964132026)) (node (node (lf 8191210140077751713934) (lf 14362673238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356244511) (lf 107598678076773038304280612) (lf 3244303))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 1044931881915957412) (lf 16912449608) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 118211393151111) (lf 8855504637150434525356)) (node (node (lf 14161240211) (lf 85771570872336) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 62128917192777) (lf 1126035161941164210)) (node (node (lf 88520954929289) (lf 13087522846) (lf 88520954929289) (lf 88520954929289)) (lf 4094124083) (lf 12839366271999406604316) (lf 2089087)) (node (node (lf 53330676293649) (lf 12080382004) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117051) (lf 108202919607636519910162470) (lf 3522847))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430754) (lf 16643981408) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1695939) (lf 132507191861423)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 14765670548) (lf 7986798647)) (node (node (lf 102815008792731) (lf 12215148598) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 69825498701903) (lf 9445881521099733975230)) (node (node (lf 1351843) (lf 126456051843126) (lf 1351843) (lf 1351843)) (lf 9371810785588483047582) (lf 62129454243913) (lf 3375413))) (node (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 16107044971) (lf 4228259887) (lf 4228259887)) (lf 14027432133) (lf 13577312605488242360368)) (node (node (lf 30238650327059) (lf 15771828248) (lf 30238650327059) (lf 30238650327059)) (lf 103915996881045) (lf 1108007568553853078) (lf 140754200477928)) (node (node (lf 121508719763613) (lf 1925155) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 1004422578034032798) (lf 1157564759124345024)) (node (node (lf 125906229436549) (lf 131954281152576) (lf 125906229436549) (lf 125906229436549)) (lf 141300197728433) (lf 136904835899561) (lf 3440961))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 1597512) (lf 56628540203047) (lf 56628540203047)) (lf 1153027620231151776) (lf 893035)) (node (node (lf 25840603766799) (lf 3391859) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468967) (lf 16913358972) (lf 7449468967) (lf 7449468967)) (lf 13758931085) (lf 141303419314353)) (node (node (lf 47832446984199) (lf 86871887822876) (lf 47832446984199) (lf 47832446984199)) (lf 103366241058964) (lf 8120885321) (lf 2056315)) (node (node (lf 86441664369572614550798350) (lf 16644333688) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115557073053) (lf 6510321697) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 16913031292) (lf 97318121824421) (lf 97318121824421)) (lf 15369609413) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 13893165199) (lf 111830139851395718072385586)) (node (node (lf 118209782210711) (lf 131951865233436) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 14967070875) (lf 14020088513050138345532)) (node (node (lf 35736342749209) (lf 1925288) (lf 35736342749209) (lf 35736342749209)) (lf 35738356146207) (lf 128108474179749) (lf 3408153))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 483373) (lf 14362173526) (lf 483373) (lf 483373)) (lf 4899528773) (lf 62129856897071)) (node (node (lf 29139004465171) (lf 100065222246416) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320616) (lf 132505178579089) (lf 8389566517)) (node (node (lf 84122707067016) (lf 126454441230366) (lf 84122707067016) (lf 84122707067016)) (lf 12685107355) (lf 14832738461) (lf 14093884496544902398014)) (node (node (lf 106113677910169) (lf 131953475846196) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 9076870068535266394310) (lf 3309863))) (node (node (node (lf 92919001325703) (lf 3260777) (lf 92919001325703) (lf 92919001325703)) (node (lf 3020201997) (lf 15772450916) (lf 3020201997) (lf 3020201997)) (lf 1053962173398220994) (lf 9372026984762366017742)) (node (node (lf 12147957909) (lf 98966247473176) (lf 12147957909) (lf 12147957909)) (lf 31339638579237) (lf 6376054867) (lf 16712130743)) (node (node (lf 1286173) (lf 1597603) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 69825364418639) (lf 141304359002353)) (node (node (lf 55528894341157) (lf 138550679928886) (lf 55528894341157) (lf 55528894341157)) (lf 35738222010417) (lf 66528037642313) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 1597536) (lf 100617059377319) (lf 100617059377319)) (lf 565315) (lf 1941739)) (node (node (lf 113809185431687) (lf 3408249) (lf 113809185431687) (lf 113809185431687)) (node (lf 91277957943850287122137102) (lf 138554572243056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407855638) (lf 6510157849) (lf 8523833435)) (node (node (lf 122606352326807) (lf 17046986878) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 786504) (lf 128104984289447) (lf 128104984289447)) (lf 1630279) (lf 132507057823917)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795126800) (lf 1712209) (lf 2023603)) (node (node (lf 7896026205551422750854) (lf 10603487262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023607) (lf 68725987057755) (lf 141304224522429)) (node (node (lf 35736342732825) (lf 17047027838) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705591) (lf 1044961022799544484) (lf 3277083))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (node (lf 1532077) (lf 138552827412566) (lf 1532077) (lf 1532077)) (lf 7047094345) (lf 69826438291503)) (node (node (lf 10182728842672787832836) (lf 117657408552976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691421747) (lf 1761491) (lf 8121147495)) (node (node (lf 17044376608787) (lf 138549069316126) (lf 17044376608787) (lf 17044376608787)) (lf 12550824091) (lf 1826911) (lf 141304358756543)) (node (node (lf 864779649745649816) (lf 105565330604086) (lf 864779649745649816) (lf 864779649745649816)) (lf 105015642808479) (lf 9076870068535266164902) (lf 3260715))) (node (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 7315529805) (lf 62129856946281)) (node (node (lf 12147925125) (lf 13087473688) (lf 12147925125) (lf 12147925125)) (lf 93091568025198314593337380) (lf 103367511432038389123694614) (lf 16577781975)) (node (node (lf 51129237020685) (lf 14362632278) (lf 51129237020685) (lf 51129237020685)) (lf 68723570810909) (lf 105785658228184424664121374) (lf 141304358904001)) (node (node (lf 95119098552453) (lf 12885491776) (lf 95119098552453) (lf 95119098552453)) (lf 11806208975238511067168) (lf 136904835916005) (lf 3473719)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 15436636262) (lf 127005875314855) (lf 127005875314855)) (lf 1614019) (lf 1941613)) (node (node (lf 26939175854089) (lf 3506553) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 7449862223) (lf 1007735)) (node (node (lf 100615582834823) (lf 13087506460) (lf 100615582834823) (lf 100615582834823)) (lf 105015642841255) (lf 1794139) (lf 16980598971)) (node (node (lf 8191075032088930599054) (lf 1376323) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9298010295745849426076) (lf 59930430971941) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 1925192) (lf 128104447385737) (lf 128104447385737)) (lf 56630687948871) (lf 139104127590573)) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 62127843418185) (lf 1859795)) (node (node (lf 84626873552489231146975240) (lf 100066161770526) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023577) (lf 53332555702301) (lf 1153060609606779068)) (node (node (lf 53330676293661) (lf 13087703092) (lf 53330676293661) (lf 53330676293661)) (lf 69823216607263) (lf 61029942616103) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3539301) (lf 13355901063) (lf 13355901063)) (node (lf 1925295) (lf 876640) (lf 1925295) (lf 1925295)) (lf 1679555) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 136349106503696) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 14430134419) (lf 8523800663)) (node (node (lf 10404369013426366930962) (lf 12080021539) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738222026805) (lf 53332690001999) (lf 140203773386943)) (node (node (lf 319523) (lf 117659958689846) (lf 319523) (lf 319523)) (lf 7084410014100092207262) (lf 66527500755045) (lf 3457327))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906349229) (lf 136354877866086) (lf 15906349229) (lf 15906349229)) (lf 6241755149) (lf 62129856716849)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (lf 93091568025198314593222676) (lf 999917328870719638) (lf 8121147497)) (node (node (lf 121508719730843) (lf 15302156388) (lf 121508719730843) (lf 121508719730843)) (lf 106115557187765) (lf 122609976598687) (lf 141303956250817)) (node (node (lf 125905424130181) (lf 126456722931776) (lf 125905424130181) (lf 125905424130181)) (lf 141300197744817) (lf 136904835915945) (lf 3277117)))) (node (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 16107724912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 3375485) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 14966989007) (lf 1007715)) (node (node (lf 118208171532435) (lf 125354795368476) (lf 118208171532435) (lf 118208171532435)) (lf 1107989974220161174) (lf 14967087323) (lf 2072701)) (node (node (lf 1318945) (lf 1376352) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 107598678058756990325784612) (lf 3457297))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 17046683720) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 127008023044231) (lf 9298240007368015970476)) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 53331750363153) (lf 8389599349)) (node (node (lf 88520954912905) (lf 10603790366) (lf 88520954912905) (lf 88520954912905)) (lf 8254873627) (lf 12839492372788972978204) (lf 69827243663455)) (node (node (lf 88521357631641) (lf 125356405981236) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 108203214755541699262988326) (lf 3178789))) (node (node (node (lf 40133852209159) (lf 3457383) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288703013) (lf 16912449632) (lf 3288703013) (lf 3288703013)) (lf 1794255) (lf 140203773452495)) (node (node (lf 99516339658901) (lf 86871619387416) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 14094467220) (lf 7986667575)) (node (node (lf 981871590655615122) (lf 12885426211) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 53332689936415) (lf 9445881521099197104318)) (node (node (lf 1368227) (lf 12214689846) (lf 1368227) (lf 1368227)) (lf 9371806279240076607646) (lf 66527500755017) (lf 3391797))) (node (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719375) (lf 16108052592) (lf 3288719375) (lf 3288719375)) (lf 14832771277) (lf 13577312604388730732592)) (node (node (lf 47832446984211) (lf 131951596797976) (lf 47832446984211) (lf 47832446984211)) (lf 103366241173668) (lf 9076798001593970114710) (lf 140754200477928)) (node (node (lf 6936696433977169445004) (lf 1925283) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 1144036915530023070) (lf 1157564758855909568)) (node (node (lf 6641602578041397330052) (lf 136352327729216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728417) (lf 136905372803241) (lf 3473729))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 56628540137479) (lf 14362001475) (lf 56628540137479) (lf 56628540137479)) (lf 1153027620231053472) (lf 909419)) (node (node (lf 9961593105863934074886) (lf 3473779) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4228243471) (lf 17046683755) (lf 4228243471) (lf 4228243471)) (lf 15906611405) (lf 9445818464107210014896)) (node (node (lf 84023517438318590189256710) (lf 10469269532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 5839069209) (lf 8523849851)) (node (node (lf 86441664369572614550765582) (lf 16912449571) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472877) (lf 6510223393) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 17046683715) (lf 92919941079177) (lf 92919941079177)) (lf 13758931077) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 16040845519) (lf 2056439)) (node (node (lf 118209782145159) (lf 136349911810076) (lf 118209782145159) (lf 118209782145159)) (lf 31339772813337) (lf 14698569883) (lf 14020088509751603462204)) (node (node (lf 35736342749201) (lf 16107503728) (lf 35736342749201) (lf 35736342749201)) (lf 69823350956079) (lf 130307497435301) (lf 3424537))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318609442) (lf 15772336214) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 5436416071) (lf 69826572574799)) (node (node (lf 15944596496389) (lf 105562780467216) (lf 15944596496389) (lf 15944596496389)) (lf 8855234388183685070992) (lf 131955422773452) (lf 7852564533)) (node (node (lf 87971199107208) (lf 15771877406) (lf 87971199107208) (lf 87971199107208)) (lf 16845873339) (lf 16980353181) (lf 14093884496544365527102)) (node (node (lf 88521223381137) (lf 136351522422836) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309471) (lf 9076870068535266394278) (lf 3162411))) (node (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234853) (lf 131956697071716) (lf 7315234853) (lf 7315234853)) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 99516339626117) (lf 100065759117336) (lf 99516339626117) (lf 99516339626117)) (lf 33538930286629) (lf 6376054855) (lf 17114783975)) (node (node (lf 15944730714125) (lf 589859) (lf 15944730714125) (lf 15944730714125)) (lf 68723839311917) (lf 69825364418591) (lf 141304359002305)) (node (node (lf 55528894275589) (lf 139650191573046) (lf 55528894275589) (lf 55528894275589)) (lf 11806208975238779568176) (lf 13282196226605860044872) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 15301640259) (lf 96218610196615) (lf 96218610196615)) (lf 581699) (lf 1958123)) (node (node (lf 96217938927759) (lf 3424633) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 7449747535) (lf 974965)) (node (node (lf 87421443301511) (lf 100066027552796) (lf 87421443301511) (lf 87421443301511)) (lf 93696104703966975552176150) (lf 8120967193) (lf 8523833403)) (node (node (lf 122608365609119) (lf 12080971828) (lf 122608365609119) (lf 122608365609119)) (lf 139100905971869) (lf 15504023779) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3293529) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 15301640264) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 139104396091597)) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 62127843434569) (lf 2056419)) (node (node (lf 1253401) (lf 10940039198) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 53332555816989) (lf 139104127525053)) (node (node (lf 53328528777241) (lf 100067638165556) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705567) (lf 1062975421309026468) (lf 3293467))) (node (node (node (lf 11208351879) (lf 3424613) (lf 11208351879) (lf 11208351879)) (node (lf 1925293) (lf 139652339056726) (lf 1925293) (lf 1925293)) (lf 99135754491495030974873608) (lf 110620845065368920025317422)) (node (node (lf 86321931657363) (lf 9664462864) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 1794259) (lf 8121147479)) (node (node (lf 32437673631771) (lf 139648580960286) (lf 32437673631771) (lf 32437673631771)) (lf 16845856923) (lf 53332690034775) (lf 140204578824415)) (node (node (lf 864779649745649808) (lf 12214362166) (lf 864779649745649808) (lf 864779649745649808)) (lf 140200551833775) (lf 9076870067985174806694) (lf 3309867))) (node (node (node (lf 24740957921293) (lf 3211631) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906250925) (lf 15435915366) (lf 15906250925) (lf 15906250925)) (lf 6241755205) (lf 62129856946257)) (node (node (lf 6641530511650192507012) (lf 10201137176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93091568025198314593337364) (lf 118211661586583) (lf 16577781943)) (node (node (lf 85837127663781805736280084) (lf 786467) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 140202699612375) (lf 141304224751857)) (node (node (lf 125905692598437) (lf 117660629778496) (lf 125905692598437) (lf 125905692598437)) (lf 11806208974138999439392) (lf 128108608659625) (lf 3506487)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 1925187) (lf 100617059360903) (lf 100617059360903)) (lf 1630403) (lf 68727060930661)) (node (node (lf 26939175837705) (lf 3539321) (lf 26939175837705) (lf 26939175837705)) (lf 12819226791) (lf 7449731087) (lf 974947)) (node (node (lf 118207768879239) (lf 10469572636) (lf 118207768879239) (lf 118207768879239)) (lf 105015642742935) (lf 6376104027) (lf 17114816731)) (node (node (lf 8191210140627843104910) (lf 1597608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1564735) (lf 59930162274341) (lf 3383707))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 16107044936) (lf 128104984289417) (lf 128104984289417)) (lf 98530627489893313900199942) (lf 130307497500845)) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 62128917192781) (lf 1859763)) (node (node (lf 88520954929301) (lf 105563719991326) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 35736342700049) (lf 12080185396) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 108203214782563847118798918) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3359079) (lf 13356032135) (lf 13356032135)) (node (lf 1532067) (lf 1925216) (lf 1532067) (lf 1532067)) (lf 1794253) (lf 140203907735759)) (node (node (lf 10537312403) (lf 138548129792016) (lf 10537312403) (lf 10537312403)) (lf 12282405043) (lf 14161584277) (lf 8523800631)) (node (node (lf 10404369013426501148690) (lf 12080930868) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738222026781) (lf 69825498701911) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 12214599734) (lf 417827) (lf 417827)) (lf 9371810785588751548574) (lf 57731273498697) (lf 3211569))) (node (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 7315496973) (lf 13577312605488510992464)) (node (node (lf 30238247673863) (lf 126454038577176) (lf 30238247673863) (lf 30238247673863)) (lf 103915996995749) (lf 1108007568553951382) (lf 13872496543863466164280)) (node (node (lf 88521223348365) (lf 15435874339) (lf 88521223348365) (lf 88521223348365)) (lf 106115557187741) (lf 140202699579551) (lf 1157564759124410608)) (node (node (lf 99517413499013) (lf 12885778496) (lf 99517413499013) (lf 99517413499013)) (lf 141300197744801) (lf 136905372803301) (lf 3375425)))) (node (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 16643981379) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 55530505183301) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 16040730831) (lf 1007699)) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (lf 1107986125593821334) (lf 16846135515) (lf 14020088513050675347548)) (node (node (lf 18144022470673) (lf 15302197348) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211759) (lf 107598678076771388835266596) (lf 3178773))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (node (lf 1044931881915957384) (lf 14362083414) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 963883583311200390) (lf 1957999)) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 62127843385361) (lf 8121131109)) (node (node (lf 720660063086346376) (lf 117658348077086) (lf 720660063086346376) (lf 720660063086346376)) (lf 94905178124558541550665754) (lf 16980353243) (lf 69826975227999)) (node (node (lf 88521357631633) (lf 126455917625396) (lf 88521357631633) (lf 88521357631633)) (lf 106115691372703) (lf 108203214782563847118569510) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3506535) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094042157) (lf 17046683744) (lf 4094042157) (lf 4094042157)) (lf 1925327) (lf 140203773452463)) (node (node (lf 10537345173) (lf 10200834072) (lf 10537345173) (lf 10537345173)) (lf 12282388627) (lf 120960373522580) (lf 17114800375)) (node (node (lf 981886983952629915) (lf 12886237248) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 69825498701855) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 15772074038) (lf 1466531) (lf 1466531)) (lf 1581121) (lf 66528037642341) (lf 3424565))) (node (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485359) (lf 16643981419) (lf 7449485359) (lf 7449485359)) (lf 15906513101) (lf 132507192074449)) (node (node (lf 30238650327047) (lf 136349643374616) (lf 30238650327047) (lf 30238650327047)) (lf 103366241173652) (lf 6510272585) (lf 17181909238)) (node (node (lf 8117414157133615890572) (lf 16107044899) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138605) (lf 6510338141) (lf 1157563659344281792)) (node (node (lf 8412490009117514285188) (lf 138551351017536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197630113) (lf 1117024664621465828) (lf 3506497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5e0d083a107d1 0x27c254cc32d1321 0xc8254dc9ef0a02 0xc1218cc3190d5a) (w 0xc8607381f70716 0xc1254ec2d70639 0x1d1254fc0e703e2 0x1b5c1d98aa18e0e)) (q (w 0xeec1e2825a9547 0x1a6434f87448777 0x1a7e450884c8d33 0x121403f484d90f2) (w 0x2a961c082fe80ff 0x2a9e374857309e5 0xc3a411c8ad1045 0x1f9a554c5bd0d46))) (q (q (w 0x157c5514aab915a 0x2abe450889e955b 0x1ef40f44ab1907a 0x2ace00287810f06) (w 0x171a55ac22b0801 0x1d0a55bc6ad0d6e 0x2340504ab98c82 0x1d5a046c4650102)) (q (w 0x10aa55dc6ab0d62 0x136426d86290062 0x2af626787130e62 0x1d1455fc6a10619) (w 0x1cc435884da9583 0x2b16166830c9587 0x1c443984ac78206 0x2b2e37484f69593)))) (q (q (q (w 0x22b44554acd8226 0x62568c89d159f 0x13ea569c109021e 0x21e227ac4f50d56) (w 0x19dc38f84fb955e 0xb7c16e816095ab 0x2b663b38ac895af 0x96a56dc7631591)) (q (w 0x51a1dcc3b90786 0x162c2db43c3838a 0x22ac456888a95bb 0x1c443b3873495bf) (w 0x2b8e07284da95c3 0x1ec63ef88910f61 0x27fa572c8a10ff1 0x2802573c76b0ec6))) (q (q (w 0x2b9e5738a950ee2 0x2502574c89b102d 0x2bb60a38aeb838a 0x20ea577c7110e69) (w 0x1a92578c8ab115a 0x1c0a441c7971106 0x22443ef4af38ec6 0x13342bb8aca8fbf)) (q (w 0x2bd64dc89331396 0x27c257bc5d90cf5 0x1d9c4fe4aed95da 0x2be65738a911526) (w 0xc7257dc3d10631 0x27ca57ec6eb07a2 0x2bfe4c989fd0bf6 0xbc2580c6290b51))))) (q (q (q (q (w 0x1fe41f542f18652 0x1e5c3ed4b038f22 0x210e42288428f2f 0x1622582cae50fb9) (w 0x2c2645a8b079086 0x55e28c833d02ad 0x1f7219ec7070e81 0x20f228cc2f31606)) (q (w 0x1c1c3a14b039142 0x2c3638887329617 0x7ac0f98a6504b5 0xe8c3a24b0f83b6) (w 0x2c4e45687f69623 0x1fda58ac1c91209 0x3944864b179556 0x2c6e35682fe9633))) (q (q (w 0xc2a58ec2b704b5 0xbc2141c2870506 0x185439b4287859a 0xb3419282ea85e3) (w 0xbd434982ea963f 0x1b7c3718a4e85d7 0x2c86072898e85eb 0x215c591c8ad10ed)) (q (w 0x2c9e3728700964b 0x272a3c9c7930f65 0x20e440d47b381ca 0x2ca612384510f9e) (w 0xc7a595c6e30dfd 0x1b9437f4b2d8426 0x2cc616d82fe965f 0xb042014b3381b2)))) (q (q (q (w 0x2cde0f58304966b 0x1f46123878f0fa1 0x2ce63ee88a11119 0xc7259dc4cd09b5) (w 0x1b545494b3d8dd6 0x2d0638a825a967f 0x2a8a566c5771599 0x5025a1c58915e2)) (q (w 0x37c58c4b45837a 0x2d1e2a384da9633 0x1f725a4c26b04b5 0x288400c4b4b9142) (w 0x18bc39c4a21930a 0xf2412d4b4d8a92 0x2c4e58988aa969f 0x27c25a8cb0507dd))) (q (q (w 0x6f44a04b538392 0x76c0ee823c96ab 0x2d66448888e96af 0x2d7637b8b5b8ff6) (w 0x22b442b4b5f87da 0x2d86386874490af 0x2d8e35586b9063d 0x91a5b2c6eb063d)) (q (w 0x1b7c37f47cf8f9e 0x2c8e59188aa96cf 0x7ac1204b698e86 0xabc11f4b6b856e) (w 0xb64096825b00a6 0x2dae5b58b57016a 0x2db60e480dd0291 0x24ee497893b0031)))))) (q (q (q (q (q (w 0x2dbe0898117021a 0x25b45048ad3127d 0x1bc418f4ad396de 0x7740ef895b16e3) (w 0x7241c4840896e7 0x2dde21c8a2a96eb 0x228a5bccb1707d1 0x1c8c1778b7b8fbe)) (q (w 0x1b14064853706da 0x2dfe44888a296fb 0x1c8a5c0cb7b0e45 0x1dc44f74b838a6e) (w 0x2e161b68361149a 0xbba5c3c6e10e01 0x6cc2c44b89960a 0x2e3643c867c9717))) (q (q (w 0x13725c7c52b0e45 0x2b443904b918852 0xfa42c287229727 0x1f9c45687f7113a) (w 0x1c1c1d186d70616 0x2e561d1830a8fcf 0x1b5c1d18b790615 0x2b96572889e96f3)) (q (w 0x2fc0a24b9787d2 0x36c0a44b9981e2 0x2e76241863c9737 0x1f9e1b186c50fcd) (w 0xbb25c4cb8907dd 0x1b141b685371702 0x2e7e2e08b869703 0x21ba5d0c1ab11b9)))) (q (q (q (w 0x2e8e327845115d2 0x2e960d583a907d9 0x1faa5d3c7110ead 0xc2c3f5c8b11122) (w 0x22243c24ba98e8a 0x18f25d5c0050f96 0x2eb62d485ad04e6 0x137a5d7c38d04b5)) (q (w 0xc0418286b90e5a 0x2ebe1be8bae9763 0x2ece3c8889f0e45 0xbb25d6c4291759) (w 0x227c3904bb5859a 0x2ee634e859a976f 0xc2a5ddc2d70601 0x2efe1928bbd859a))) (q (q (w 0x1e3c3c64bc18dae 0x1e3e16d80bc8f1b 0x16b413786811739 0x2e760f985ab0482) (w 0xbfc1e3827104b5 0x2f0e16b8a9d0602 0x2cc25e2c2dd0d75 0xb7412d4b3181aa)) (q (w 0x2f26383871e978f 0x1c8a5e0c3a31781 0x2c0c3ee4bcb8e0e 0x185c4f04b0385de) (w 0x2e5c3914bcd93b2 0x2f4658283e8979f 0x1b745634bd385de 0x2f5638c825a958f))))) (q (q (q (q (w 0xfbc5ebcae50e41 0x1c825ecc3630d8a 0x1e445db4bdb8c3e 0x204e4228812976f) (w 0xee25eec6710e41 0x7042048407070a 0xee41bb840497bf 0x7045ef82b704b6)) (q (w 0x1e1c3c2800497c3 0xa5c14784028f0b 0x28bc30b8a368f0f 0x8645e3831c97c7) (w 0xb5c17e4bc783ba 0x2f9e25e88c297cb 0x1f923f8c7950fe1 0x2eac12347e58f2a))) (q (q (w 0x2fa60fc8be49757 0xc2a3e5c7cb048d 0x1a742cc46a38d46 0x206640c845097d7) (w 0x96a5f6c37504b5 0x1c9a1bdc38b06f6 0x21fc43e4ae595ca 0x2a325f7c84110fb)) (q (w 0x2a3a5f8c7630ed2 0x2fc65f88a950ede 0x200433e87951101 0x2fce01782fe8f2b) (w 0x26ba5fac27105fd 0xb825fbc32f0656 0x130446540b98172 0x1a843a24bf98976)))) (q (q (q (w 0x1e0c3c0800497f7 0x1e0e3098bd48f03 0x1d623d3c8910f4d 0x1a6c1844bd58e22) (w 0x14ac26d43098622 0x11925fec0bf0623 0x137426d84810a7e 0x2ffe20b843f099a)) (q (w 0x1d82600c4290b59 0x153427b4c0387a2 0x1a843914c0581e2 0x227c604c2ef180f) (w 0x2f4a3c8c7910fba 0x1ea23eec2cb072e 0x185c4cf47a99132 0x302e21484e0913f))) (q (q (w 0x30364cd85571359 0x303e26882df0d75 0x1d82608c1590179 0x1f8c6044c138796) (w 0x27a604c6c5114e 0x71c4664c1580ce 0x30660de8142982f 0xbb25dfc3a1177d)) (q (w 0x185c38f4bd197a2 0x307626684f69837 0x307e1a7834d0d75 0x308630f836b0e41) (w 0x2ba62288ae9106d 0x3052611c2990139 0x1c646094c1580e6 0x309615583ea9827))))))) (q (q (q (q (q (q (w 0x2fb2613c36d1221 0x9c41c94bed86fe 0x166420e84e09853 0x1372615c69d0a56) (w 0x1a5c2cc4c2d899a 0x30be088831c8d2f 0x30c6345847f0d0d 0x19e2619c2990121)) (q (w 0x9ac17e4b6996d2 0x30d613787330d66 0x2ca261bc6410e81 0x19ea61cc14f02a2) (w 0x30f63a08c3b9646 0xf6261fc8911161 0x4aa620c249049a 0x213a095c009000e))) (q (q (w 0x2fcc5f24c4396fe 0x135427c4bf385ae 0x311e378811f188b 0x2fb2624c11f1441) (w 0x96a625c383150a 0xc7a1bbc377070a 0x19a21c2c05500ae 0x19345944c4d8946)) (q (w 0x163c2e34c4f8c96 0x19e4448887a98a3 0xa5c1104c5390b6 0x1ae45b1831d18ab) (w 0x314e62985b898af 0x315262cc04b028d 0x13e418f831d070a 0x185c6294c558232)))) (q (q (q (w 0xc02629c58b0c82 0x316e0708149004e 0x16da62ec84d0cf1 0x22444274c5f8d3a) (w 0x31860a8816e909f 0x216a3cbc7971155 0x1c1c61e48ab987e 0x102415e83b8987b)) (q (w 0x21fc42e4c3f880a 0x318e08c8b7290bb 0x4541104c5598aa 0xc6c18e81dd051e) (w 0x20c0428baa98cb 0x60c0c3814f029a 0x185c3904083833e 0x13e42e0831e810b))) (q (q (w 0x21420a7c119029b 0x940a1485190fe 0x14ac2704c67828e 0x1b842f6870098d3) (w 0x31b62f8870298d7 0xc0417f83411851 0x31be10c831a9853 0xd42447cb7f111d)) (q (w 0x9c182415b82b6 0x18a43994b7f804a 0x2d261488b4898e3 0x19f2639c0e509b9) (w 0x100263ac71f09f6 0x1adc1804c7787ba 0x31ee2668c7298f3 0x30e23c6c78d0009))))) (q (q (q (q (w 0x67c0b7817100de 0x31d63838c7480df 0x31f61a983970809 0xf6263fc21b063d) (w 0xf3c5a74c818682 0x320e1298392969f 0x1d62642c1fb0601 0xa6c18d4c878c7e)) (q (w 0x2a7414b831e9913 0x2c4c3a44c8b85ae 0x16e2646c64107d6 0x1bbc6374c8f8b16) (w 0x32463778a9c98df 0x320654e8c8b1901 0x4b25facbf50601 0xc62649c009000e))) (q (q (w 0x325e1018c95872e 0x19f2400c8031001 0x2d3c54e4c99897e 0x10c42c585bc9937) (w 0x327e13582c4993b 0xbfc6458bc31901 0x1bac64d4bc385ae 0x327636c8c9c9937)) (q (w 0x272650c7830eb1 0x1aea651c04b009e 0x141c51c4ca58162 0x32a6029831a994f) (w 0x19042df88ab0e91 0x216a655c6d50862 0xc1c631485b9122 0xe1c1bc825a9123)))) (q (q (q (w 0x32be20e8034995b 0xe5612482530729 0x1372658c58f0b89 0x200c3dd4cb38052) (w 0x2e4e5c98aa08f77 0x243a59fc6cf167d 0x1e0a65ac9e506d2 0x32de3af875b0cb2)) (q (w 0x32e651d8369122d 0x32ee16b811115f9 0x1e0c12d83cb0eb5 0x1d74353875e997b) (w 0xb5c16d812c8ebb 0x1fe016807e8ebf 0x87a619c04f1865 0x77c170421f83ba))) (q (q (w 0x1c6e309871a85c3 0x199a332c60f0cc9 0x105c22046678c1e 0x164620d85908883) (w 0x10aa21fc417087d 0x77410e442b882a 0x88e0ee8222843b 0x19a2110c1dd0441)) (q (w 0x183431d46698c1e 0x18f6306863c8c77 0x7f20ffc1db03fd 0x76c10041fd83b6) (w 0x32fe3728a9c8403 0x2e2660c6e30df5 0x1b8c38040b9869a 0x2d260ed8b489987)))))) (q (q (q (q (q (w 0x2a92626c60f1899 0x18143134aa581ba 0x189630286248c4f 0x82a104c1d50411) (w 0x103c21b420b83aa 0x108e2068422886f 0x1632327c6070c9d 0x74c0f4458d8c12)) (q (w 0xa1e360828683d3 0x3052617c6e5185d 0x175c64e4c15838e 0x33163698ab8993b) (w 0x2c42663c6cb0e89 0x1b5c5ca4b118dae 0x30d61c68c34972b 0x314a5e3c6ef178d))) (q (q (w 0x1aac62b4c538ba6 0x2af62308abc98af 0x53a5d4c6d71751 0x1b4c646414f8dda) (w 0x32ae2ed8caa991b 0x3152627c607189d 0x4c0464c55860e 0x2ace0e98ab2811b)) (q (w 0x123c5c78b0009 0x1f1c12340058f12 0x1f1e3e482468f13 0x9a2123c7cd048d) (w 0x1f5414642698fa6 0xcfe3f9833e851b 0x11423e4c81508a1 0x206c22847cd902e)))) (q (q (q (w 0x114640e84508fa7 0x126223cc81f08f1 0x20cc28d44999042 0x1636424858c8a37) (w 0x1a923eac8850d49 0x22b43db46a5910e 0x146e456851a8f6f 0xcfa134c8a104d1)) (q (w 0x22843ea433f9142 0x1e7643f879c8fab 0x1ee2146c87f0519 0x211423c47b9908a) (w 0x1266422849888f3 0x21b23dac8030f69 0x22643c447f39132 0x1f2644c87c88f13))) (q (q (w 0x21a23dfc89b0f7d 0x226c3e348039136 0x1f3644d87cc8f8f 0x20323e1c8890f85) (w 0x2224415480d9112 0x205e4398864902b 0x91a002c8730009 0x20e43d7424790e6)) (q (w 0x201e41c88068f5f 0x20ba407c839101d 0x20e43c5481b9072 0x1f4e41c87d28f17) (w 0x6240eca190031 0x106400c445b88b6 0x105620a80188833 0x6240fc9610031))))) (q (q (q (q (w 0x105c00c440b8816 0x106e20d8018882f 0x6222ac4550031 0x265c00c446188c2) (w 0x20ae50880189043 0x62417ca050031 0x289400c483393d6 0x211651480189073)) (q (w 0x62424ca1d0031 0x274400c48659412 0x21b650a801890d3 0x62439c8ed0031) (w 0x26d400c487f941a 0x221e4648018910b 0x119200cc9150031 0x25942324017802e))) (q (q (w 0x3600684649113 0x2222009c01308c9 0x25f440e446592fa 0x16460f08590903b) (w 0x207a05cc1df0171 0x258c205481f83a2 0x106e0f0841a8817 0x20822c6c1d90b19)) (q (w 0x25d4415482192a6 0x20be4b4882e9057 0x20e2419c95f1065 0x263442248399312) (w 0x21264c08848908b 0x21a2432c96d10c9 0x25e4436486992b6 0x21ce470887290db)))) (q (q (q (w 0x221243fc97110fd 0x22fc443488592ae 0x664848018910f 0x314a444cbc70631) (w 0x115c55e48998da6 0x22862fd8b9c9137 0x232456c6f118a9 0xb5c5b5408d800e)) (q (w 0xd841b18928917f 0xb441678baa9193 0x2fd401381fe85a3 0x5c51048ed8602) (w 0x2426540800d0026 0x245608a810b0829 0x256e08a810b1441 0x257e1d081030619))) (q (q (w 0x172a042c6c30109 0x259610a89618dde 0x265e31d82750e69 0x1c645fa839305fd) (w 0x2ce417749b58d66 0x274619482cd0dee 0x27ae0f982db0601 0xfa2502cb4f1679)) (q (w 0xea4504c6f716b6 0x34c0718820941b 0xaac30b8c989423 0x9842388b28942b) (w 0x28662cd859d0c0a 0x28762f986510d0d 0x2e9c3ad829d07a9 0x19044df4a258e22)))))))) (q (q (q (q (q (q (q (w 0xe844f34a29938a 0xaac5af4abd8752 0xcb45ae8a969673 0x2d6e0f88300967b) (w 0x17945174b5d85ae 0xda44864b5f8bbe 0x84c20c4b6b86c6 0x265c3984b9d96c6)) (q (w 0x1af435f8a6a932f 0x2f1e26884149757 0x314e49e83a113a5 0x315626c8483132d) (w 0x2abc3938c2b0109 0x285430b88790d3e 0x42c4104c2b8d86 0xaac4654c99822a))) (q (q (w 0xf142034cc9946e 0x33365a882ec9997 0xbf2667c52b0b11 0x20142114cd1805e) (w 0x166c34e871e99a7 0x3356361869f155e 0x2d0266bc2730c75 0x9be39c873504de)) (q (w 0x1e125a0c7110eb5 0x15445b040f381e6 0x12c425b845099b3 0x337630c867699b7) (w 0x56a66fc6b109f1 0x15bc484415b85b2 0xdcc12387f499c3 0x9ae13581fe86e7)))) (q (q (q (w 0x13ca671c0330855 0x157c3a44ce58aee 0x3b42054ce78766 0x3c45604ce981b2) (w 0x1b5c27984f90a9a 0x33b607584da99d7 0x121c39a4cef8a8e 0x33ce07684da99e3)) (q (w 0x33d62ba85711211 0x20ca060c0c10f15 0x33de0068013002e 0x16da67cc6a10615) (w 0x27267dc58b0c82 0x1d1267ec08900ea 0x166c4b94cff875e 0x3ca680c1d303b2))) (q (q (w 0x1eec0c140f381ee 0x1fc45678ac081ef 0x1662560c8471076 0x283c5118d038c2e) (w 0x2a0a682c40d0826 0x341e302860b0e42 0x13d2684c7070109 0x1c2c3914d0b8aea)) (q (w 0x1d821aec35d1a1b 0x48c5104d0f8dd2 0x49c6244d11823a 0x9ec13f87429893) (w 0x345609284f89a27 0x18143e488670c49 0x9e467c8d1290cf 0x1e344044cf984f6))))) (q (q (q (q (w 0x345e20680210846 0x2e9a68cc2d705fd 0x18242cd4d1b8eca 0x188c12f87269a3b) (w 0x34861ac8d0c9a3f 0x323a021c0430b79 0x224a691c27f04f2 0x1040214d2590a2)) (q (w 0x349e2bb894c8087 0x2a52694c4690845 0x19443454d279a4e 0x34b62c585989a57) (w 0x1d02697c1550309 0x137a698c60b0c0e 0x181468e4d33899a 0x34d65f587209a3b))) (q (q (w 0xfa269bc0330829 0x34ba1cdc3590736 0x4c415427d84fa 0x1dfa697c00d002e) (w 0x34e63ad87610ca2 0x312e1c189891895 0x34ee26680eb09bd 0x34da69ec3970e89)) (q (w 0x3c427a4d3783b6 0x350609283229a7f 0x33da6a1c54d09e9 0x10b46a14cf793f2) (w 0x351638287609a87 0x152a6a3c70f0e85 0x235a6a4c4dd0902 0x171a6a5c8bb0a8e)))) (q (q (q (w 0x21926a6c6550432 0x291c00b800d0026 0x354635787609a9f 0x354e3788c4909ed) (w 0x1d1e3a486950e8d 0x1d1a3a4c3ed1626 0x1a845884d559156 0x355e5558acf061a)) (q (w 0x32de3b683bb196d 0xaf415a83bb1941 0x10e42e74ca18eda 0x356e56787449ab3) (w 0x13d26aecc430b31 0x12042154d5f885a 0x358e26d84dd1ac3 0x2f2a6b2c00901b2))) (q (q (w 0x359e1d18b97972e 0x35a64a6855f1529 0x35ae5f28bf303fd 0x1bfa3a9c7530d75) (w 0x31046b54d6d8ed2 0x10aa640ccbf1902 0x13742408d6b801a 0x1fc44304d6f89b6)) (q (w 0x2f3a6b9c30b1ae3 0xfa25e7c53706d2 0x154440c4bd797ae 0x1b5c3a145518ab6) (w 0x28f42bb893c9aeb 0x35e65678aa09aef 0x1372586c7631619 0x185c33e4d7b9a6e)))))) (q (q (q (q (q (w 0x35fe24d84c69afb 0xaf615e82b504b5 0x36060ef81db05f9 0x13e26c1c6b30601) (w 0x1a7c2cc4d85887a 0x3626555830c9b0f 0x1b5c6ab4d8b8fee 0x363606c84169aaf)) (q (w 0x2fbe33e8bef0b11 0x363e1d0855f1aad 0x1c7a560c6d71581 0x2b941f74d918e12) (w 0x355a572c3670c3e 0x18442c84d578746 0x106c3a586ba9b27 0x315a6cacc4709e6))) (q (q (w 0x13be18384ef16e6 0x2c3262bccd105fd 0x135420c4cd199e2 0x18bc2a18ac899e3) (w 0x3ac1bd82fe9b2f 0x366e3bd86fe9b33 0x36762af83a90e91 0x1b7c6cfc7690df5)) (q (w 0x107c31085989b43 0x143451c46218d86 0xc326d2c50f1b47 0x10aa6d3c0f50742) (w 0x11421b4da98906 0x1fdc3508d889b57 0x3d41d08a97179e 0x3d41d081869b13)))) (q (q (q (w 0xe7c102830a9b5b 0x81c1874daf8db6 0x1f2c3c580f31b63 0x80c11f40f38f9e) (w 0x36d6106831a9b67 0x3ca6dbc56f09e5 0x2e7c2e340f38db6 0xd8c3904b9f8b8a)) (q (w 0x36ee25184409b73 0xbfa6dec8431129 0x1dd43814dbf81ca 0x370e07181489b83) (w 0x3716320870715a9 0xf5e1eb825307b5 0xf721edc0d30285 0x1c1c5b44dc796ce))) (q (q (w 0x15346634b698c2e 0x372e282899a9b93 0x1cc26e6c04b1041 0x1345084dcf8c52) (w 0x13340a1814709f2 0x265a6e8c6f10232 0x21f433b4dd38b46 0x321464c8a9c9bab)) (q (w 0x267a6ebc2d71852 0xcc0ff4dd998d6 0x31fe3778c7e9bb7 0x50a6eec6b918e5) (w 0x19446504ddf8232 0xd4c5c74ca18dce 0x378e02684409bc3 0x6526e6c2df1b99))))) (q (q (q (q (w 0x5bc2c4814b0a9a 0x266446081b3097a 0x43c0a3804700c2 0x2b3c4218aad1262) (w 0x22a444e88a70f6a 0x65629b87070e46 0x6526f2c76b16cd 0x23020cac6c506da)) (q (w 0x13fc4cc4de7897a 0x2cac6f5c99b1bd3 0x6544d587711bdb 0x264c4d48de5135a) (w 0x2fc4ce83250652 0x65606f890b1422 0x26446e8cdd11bd5 0x266a0cac99d032a))) (q (q (w 0x13fc4cd4def8a02 0x266426e84cd1be3 0x37aa6f9c1490052 0x1246f98821021a) (w 0x26740ca81490286 0x37ce5848746832b 0x16226facde91339 0x13043918df79562)) (q (w 0x269c362870706da 0x26b448588c11356 0x7240e587710eea 0x5126fcc19d1bca) (w 0x32646fdc31f0096 0x5146e68afa9bfb 0xc944c88c9915fa 0x30344988de51326)))) (q (q (q (w 0x3736271899d0ab2 0x105c250851d002d 0x51427c84f7009a 0x264c19289911932) (w 0x14ac26e8df90902 0x2cac59d84cd0dc6 0x254c4d28df51336 0x208264cc99d032a)) (q (w 0x1b8c27b8117021a 0x15346e6899b099a 0x37944c94c999932 0x26442af8325135a) (w 0x13dc08981191262 0x15344ce84cd0dc6 0x51435c8cb29b9b 0xc944c8811115fa))) (q (q (w 0x15646f289311326 0x26746e6899b181a 0x35743934dff9932 0x357636383630c2e) (w 0x2642700c4ff1339 0x264c0a283250232 0x14ac26e8df90052 0x266c5958b3b099a)) (q (w 0x267464c8dff1bea 0x1a0c6bf4c99832a 0x115c04082910142 0x15f462081cf07b2) (w 0xb7418c874d031e 0xe1421d805700a2 0x37ac040c4f909ee 0xc944c886e50e02))))))) (q (q (q (q (q (q (w 0x4f44ce8df91326 0x28440718195026e 0x26726facc9901be 0x13346f54ded9bda) (w 0x37b64ce8ded1bea 0x66c333845d02c1 0x13c10b821b0ec2 0xf4457d86b305ba)) (q (w 0x1da4192899115fa 0x379449886ff1326 0x266c60685590dbe 0x4dc4ce854d1b9a) (w 0x37c0698a11032a 0x1334040404f9932 0x1bfc3b88deb0103 0x85e4ce86e50e02))) (q (q (w 0x303626c85a31b51 0x1c0c35386ab0e62 0xc944c987710dfe 0x14dc4d582171322) (w 0x4f44ce8ded0a56 0x28440718195026e 0x13c64c80df1216 0x4f62858998809f)) (q (w 0x37ba0cac11909ed 0x2ecc45742178232 0xdb45508bb38e0e 0x4f44d44c998a6e) (w 0x13e4ce804f027b 0x5226e6c76717a9 0x1dc437f4ded80ce 0x37d63b786fe9bdf)))) (q (q (q (w 0x37e608c8b6309f1 0x2a926ffc4c10cf9 0x1245bf882105b6 0x7245b683810286) (w 0x12842204b7f81ba 0x13e4702c4f71c07 0x382637184d51c0f 0x1840e1810f028d)) (q (w 0x190c21785b69c17 0x383e32087469c1b 0x512708c3a90abe 0x37544204e1381e2) (w 0x26642ee89a09083 0x385628589a89bab 0x7fc4cc85a50e06 0x2fd43968e178066))) (q (q (w 0x31cc57182ff0602 0x3944ce86ab0d5a 0x322a70cc04f131e 0x2ebc4c98a99042e) (w 0x26744a989a50706 0x263c70c86ff1352 0x169c6ed4e1b809e 0x1ae43998c7304e6)) (q (w 0x386c17f83050d66 0x376e027898f01ca 0x16944cc87011c29 0x31cc571854319c6) (w 0x267417f83050d72 0x3864027898f01ca 0x2a6438089a89c37 0x34dc0ff8dfd0b4a))))) (q (q (q (q (w 0x1ae426883010066 0xe344c98ae309c2 0x376c70d83830e5a 0x13c4c780e51c32) (w 0xcc2d281fe9bb7 0x38666f5899c9bfb 0x1340a24e1b899a 0x266c70ec11709f2)) (q (w 0xc0416d88211c02 0x39421485a51332 0x13c4c78c730e02 0x28434184c69c3f) (w 0x924136845d0122 0xb640e783930a96 0x524180811302f6 0xa4019802d028a))) (q (q (w 0x3886240842b000e 0x3882711c1170289 0x38865718c7301ca 0x37aa712cc430e4d) (w 0x267470d8e1f1c42 0x1c046ed804f131e 0x386e4c98a991352 0x2b8c70f80331ac1)) (q (w 0xbfc18286b918e6 0x39454c89a91c36 0x2a664c9804f131e 0x88405085f1193d) (w 0xc6c00381cf1866 0x94c47681ff185e 0x30a4229847d0912 0x5ec2a583931bae)))) (q (q (q (w 0x37f463984e1099e 0xbfc4ce87011ba2 0x39416b8bf50602 0x1de410b8c9a8913) (w 0xb5c5fa84891352 0x26744a989a51532 0x376c027898f01ca 0x5240248820842f)) (q (w 0xbfc1fe814318b6 0x122607286b909a2 0x2fd435d85a103fd 0x45c6e545a18602) (w 0x13dc700899a8ef3 0x5223bcc9990ef2 0x208254cc1430092 0x3942d082db0ef2))) (q (q (w 0x12042a5851f0a3a 0x2b8c6ed8b7f18e6 0x13c4c782170912 0x5241fe83048b43) (w 0x10aa3bcc0290066 0x1de42d089a91c3e 0x12246398ae30902 0x13c4c780e5042e)) (q (w 0x26643718df0842f 0x267410b89991c2a 0xc045fa8e16842f 0x267435586ad18e6) (w 0x85c027898f01ca 0x13c37f8e14809f 0x13e4cc899d042e 0x7fa10bcc790b59)))))) (q (q (q (q (q (w 0x7e42d541ff97ea 0xf3461744898c5a 0x1da42fb86fc8b43 0x23c147809c8ef3) (w 0x30ce36a8aa096ff 0x238c62dc50d1331 0x3222027c04f193f 0x140c4cd4c89853a)) (q (w 0x372e26684f89ac3 0x374607680d91041 0xb5c3728ca9197d 0x375e3b586fe9953) (w 0x163c5cf4ddb8dd2 0x2684700c6e10bda 0x1bf270bc6411c2b 0x2caa70dc6e10bda))) (q (q (w 0x1b4c61b4e1f8ee2 0x385e31f8e16986f 0x340e2c586c31a05 0x30dc710cb230ced) (w 0x133426c4e278c82 0x38ae5fa8dfc9c53 0x2642716c8ab0e85 0xe2c5f44e2f965e)) (q (w 0x38c60738c8497d3 0x2672719c1271b95 0x174c2cd404f809e 0x13346bd4e358b16) (w 0x75c1854d7b823e 0xc426d4e3783aa 0xecc0c14e3989b2 0x2ab42af88b70f76)))) (q (q (q (w 0x38f60358b9a9c77 0x34da71fc5f50881 0x390618282ff05b6 0x136c721c0ad0815) (w 0x149e29085271c72 0x391650d85fd1329 0x1d0a723c4ff1405 0x22bc44e83e717ba)) (q (w 0xd8c3ea88830ff2 0x104c20882cd064a 0x390a5eec3a30e0e 0x142c5014e4381c6) (w 0x1bdc69285989c93 0x392e7248a0a9a4b 0x1d5a726c1f30609 0x2092727c6e70ca2))) (q (q (w 0x133456640f781ee 0x103c07b84ec904b 0x3420540f78822 0xda45e54e51802e) (w 0xd141c081609ca7 0x395e0e281429cab 0x1bda72cc6ed09f1 0x9cc0fe4e5b911a)) (q (w 0x195c2bc875c83fb 0x39762a3873684e7 0x18d438883870e65 0x2b4074840a8c6b) (w 0x39863f282ee9cbf 0x32f466885790019 0x5741268253068a 0x1b7c50b896302c2))))) (q (q (q (q (w 0x280a65ec7110ec6 0x156407b4cd18a1a 0x6f449c83a10206 0xa436e8149033a) (w 0x151c59d84e1140e 0x384c18640f781c6 0x24e61f487f71556 0x26cc166832506c2)) (q (w 0x38c0148d370606 0x6240a44e138816 0x391c5034189828a 0x1374732c4cd1cc7) (w 0x289c36b83a31c26 0x58465e81b5068a 0x23ac07180f71226 0x102c0a58a0b19a2))) (q (q (w 0x392c50f8527139e 0x2a7c4ca40f793d2 0x2e41a68161071e 0x2e6205852701ee) (w 0xa440b18be11329 0x5cc20484050692 0xe243b88a1712c6 0x1014148826e81ef)) (q (w 0x1c540b181c117be 0x285c4b180f70e6a 0x2e429383890ee2 0x18ea07bce4b143e) (w 0x100c38182c10bf6 0x9be3f288548383 0x1ccc24381c11329 0xd3c1a487710e6a)))) (q (q (q (w 0x3dc0b0824d068a 0x392c50f85270172 0x3de2818a068173 0x70627b84a109f1) (w 0x13da1a6ccd111d5 0x70400b434f8dc6 0x1b8c05980bb142e 0x150c0568b3a8713)) (q (w 0x1ec40b740ad8712 0x391c505438985de 0x2b60568a070f63 0x2f7e27c84a10af9) (w 0xc325f0c5431675 0xb3407a8cbd864e 0x70c036813e9c27 0x149c05680b89ccf))) (q (q (w 0xe22056ce4b143e 0xb34362836d0192 0xe2624084dc8173 0x39a62668d491675) (w 0x136a1c4c38909b5 0x39a407b4d499a92 0x2e407bc9b319d2 0x244c5058537035e)) (q (w 0x3da05cc14b1446 0x2e650580b9064e 0x5744ca806b0311 0x390c6a480bb0832) (w 0x2e64b180b911d6 0x13740b980290291 0x102c72f8e6509b6 0x149c05680b9069a))))))))) (q (q (q (q (q (q (q (q (w 0x2a9a07bca0b139e 0x15cc1a741898872 0x33440a188ea835f 0x2ec26d81730166) (w 0x273c05c8e5f01ee 0x2b650580ad0a4e 0x16da05ccd8b07d1 0x1c1c58840bb8c7e)) (q (w 0x5ce2fa899481ef 0xd3650786c31a09 0x1bea293c3b31c25 0x17ec4ca4cd18dbe) (w 0x390e5958a0699d3 0x397e279805509ed 0x307c292857702c5 0x1b8c00784cd1cbe))) (q (q (w 0x212c42b8cfb144e 0x164450d86c31a0a 0x17d42fe8a0f1426 0x285c20789950bf6) (w 0x341651185d1015a 0x5842128591183d 0x2f842a180df09b2 0x13e421e843b0026)) (q (w 0x397c292800f022e 0x282a292c6e3099a 0x14944758a030a1a 0x2b650b80ad1a0a) (w 0x48c292c43b09e9 0xe840d583ec8b23 0x1b8c2668e5e9a0b 0xe8c6aa85b69ccb)))) (q (q (q (w 0x286c4f48a270c82 0x103c3b787710ec6 0x2b46614a1b8826 0x39a631485aa815b) (w 0x330a735c05309f1 0x1b6c0b9ca1302e6 0x19da056c9cf015a 0x39b62cc884d909a)) (q (w 0x398a5eec6c517b9 0x3da056ca0b015a 0xc941774e638aae 0x8fa737c2cd0d8a) (w 0x1cb417f4e7180ca 0x39ce63984e10d72 0x2d1a73ac36105dd 0x39e62668e7781be))) (q (q (w 0x2b60568e49143d 0x397a73dc2c11ce1 0x1bda73ec6a70d62 0xcb41d18cc50d22) (w 0xb341774e7f8da2 0x2b60568a0a9d03 0x1a32741c1a507d1 0x13345714e858582)) (q (w 0xb6c26a80bc9d0f 0x136a744c10d01a2 0x4c7284e8b89a2 0x222c37b4e51942e) (w 0x149608b85249d1b 0x1cc2747c3a307cd 0x11ec23f84d90d62 0x2f7636b8bdc9d23))))) (q (q (q (q (w 0x2cea5edc36717b5 0xc32749c0bf0a56 0x12fc33d4e958746 0x9d431e4e978556) (w 0x3a6e2698e5e9d33 0x1c0a74ec0d30815 0x17d43804e9f8bfa 0xd361a68a229d43)) (q (w 0x280c50584ff1c85 0x3a8e27f8a069c87 0x2ffc74ec0e31d39 0x2b3c6758439087a) (w 0x6d41f487f71556 0x23ac73c891306c2 0x282c50b8a030a1a 0x1ec450384cd0dc6))) (q (q (w 0x1d8c51383a3064a 0x273c721877113d2 0xd3c078830c9227 0x286c430854d0fe2) (w 0x133420785d319f6 0x1d8c51383a30dae 0x1c021a7c77113d2 0xd3c5078a1b8bf6)) (q (w 0xc944898a13132a 0x1b8c721877113d2 0x1ec450389cf059a 0x1b8c6748700869f) (w 0x3982489c7b1140e 0x16646ae88551d26 0x244c50786170ba6 0x104c206832506c6)))) (q (q (q (w 0x273c16687b1140e 0x244e1a78a230d8a 0x16dc509c5d10e01 0x1c1c32086a510ba) (w 0x244c4f4876b144e 0x104c208840f0db6 0x1ec450386e31c86 0x288c36289cf059a)) (q (w 0x1ec45038173069e 0x185c3618e2482e7 0xd4c3968a23069a 0x120421580071c82) (w 0x2b8c63980e50a56 0x14342f088eb099a 0x390c5058a0f1406 0x5cc4d987b1140e))) (q (q (w 0x10a470e840a869b 0x133463980e51d12 0x282c056850d11d6 0x26cc3d88a070dc6) (w 0x3914501834d02e6 0x5ce06f8b3a815b 0x282c75180ad1985 0x127c34340ad9406)) (q (w 0x6d41f4434d8d1a 0x2b47258a1e869f 0x102e0718b90815b 0x1474207c44109e5) (w 0x1a961c4854b08ba 0x5123d8c4d309ed 0xb7c18f491381c6 0x27a610a823c939f)))))) (q (q (q (q (q (w 0x202507c1151bf5 0x15c0a3831907ee 0x1b947198a23809a 0x1bc41914a27822a) (w 0x2ffe10185bc9723 0x1bf2674c7630dfd 0xf0418c4ceb8ede 0x13d40c781469bf7)) (q (w 0x1da41c2804b1902 0x1bc430082210eea 0x88614b83150232 0x38c06f8a271d39) (w 0x2cac38084cd09ba 0x392450f80ad0de2 0x289e5058e47140e 0x512640c0e50601))) (q (q (w 0x37e2018c0290062 0x3876378804b009a 0x288a721c4570af9 0x1c045958e9d01be) (w 0x133427c8a270062 0x392c50f86e50232 0x280c27f8a07015a 0x14747284a239416)) (q (w 0x12845118b3b0712 0x46426684f709f2 0x282c50184ff140e 0x2b47258a1f0dca) (w 0x289e2fe87009447 0x2040a34e458dca 0x17c467540819c3a 0x7cc06883009c8f)))) (q (q (q (w 0x300e3758c029c93 0xfa2725c1f31775 0xf2c0ad4e5186c6 0x13dc21e8cf082b7) (w 0x19a2678c6ed09ea 0xabc58e4e61852a 0x2c76377831a855f 0x10fa744c6e70b89)) (q (w 0x3a4e2e385c90dda 0x3a76239851708a1 0x2ca25e2c6ef1789 0x822751c3ad0762) (w 0x3a962db85bd050a 0xc024b2c58f12c9 0x3832753c2d701d6 0x6ac45e4e0d8bb6))) (q (q (w 0xc944734ea98376 0x6e45d04eab865e 0x1a4c347830c9743 0x4c00b88729d5b) (w 0x1e3a757c8fb001a 0x29ca3c7c4d101b2 0x96a758c5dd0bca 0x1cd439882750682)) (q (w 0x7c3c68e9c9d67 0xbb439182ef0e42 0xbc01282389d3b 0xb4616882ee9d6b) (w 0x36de37484d31b6d 0x2e0e383836d1705 0x259275bc0e117e9 0x99c39349658bde))))) (q (q (q (q (w 0xa7c25586669d73 0xdac75c82ec853f 0x3072255caaf1696 0x13fc4b34eb98dc6) (w 0x254275ec96b1d77 0x3aec4b74ebf8bf6 0x193a760c96b1d77 0x2ac40f4ec390de)) (q (w 0x8345d78bf305fe 0x74465f8ca90636 0x3b1637282d712f6 0x259a75aceb516b9) (w 0x237c763c96b0a0e 0x3b2e08a81271d93 0x207c08f810b1d91 0x321275aceb51d96))) (q (q (w 0x3ad44a84ec981c2 0x1b9464582970522 0x2ac765881e852f 0x2ebc5f982d705fe) (w 0x3ad60e8897b052e 0x207c6c9834b1949 0x7ac109821504b6 0x1b9416b897b03a2)) (q (w 0x3ad418f8951194b 0xbf417f8bf30dca 0x7444bd8297175e 0x7cc4a84eb585ae) (w 0xa5c5d782fd1d6a 0xa5e16b897b03a2 0xa5e14b8ec512a1 0x3b2c75ac0ed103d)))) (q (q (q (w 0x49c6bd4ec58156 0x35ee7628bbb1d8e 0x30a26dac3bd1b69 0x2fb465f837b01b2) (w 0xa5c0e88c8b12f6 0x3ad437282d71af6 0xdec614831f0426 0x32fc14b8bed05ae)) (q (w 0x1b946bd8c8b03a2 0x3292614c95112f6 0x5dc0504ca583e6 0x32944a840a38146) (w 0x30a45f982ff05fa 0x35ec65f8c8b063e 0x16f20bbc6e505ae 0x7640ea86d90862))) (q (q (w 0xe145ce84ee97e7 0x13d427b8cf101a2 0x326c3a68bf51d6e 0x25ec0e88119197e) (w 0x5dc46f86e505ae 0x13be4b78ebd165e 0x157c4968397185d 0x21744598c370e86)) (q (w 0x7640ea86410b72 0x10746394c298da6 0x1a7c3ea859d0992 0x1f560ec81d303ae) (w 0x4646fc8221197d 0x16f44b5842d1656 0x1b0c3ea885917e6 0x17f42fb897312ce))))))) (q (q (q (q (q (q (w 0x7542e88c2912fe 0x237c37282d703b2 0xa5c4c3870702ee 0x262c4bb86d312de) (w 0x886372870109de 0x229448385370e3d 0x34043bd8851154a 0x25cc36186170dfe)) (q (w 0x17442f885ed12fe 0x1c1c4b78221164e 0x5dc46f84ef1316 0xb5c3728297130e) (w 0x3404621871e82ef 0x13e2110c9730c2e 0x53c45642978232 0xc7c64084cd0452))) (q (q (w 0x53e37882d70232 0x25ac277c50512cd 0x53e0bb8983029e 0x2d6a3eac6410b71) (w 0x49c59648ad81da 0x237c2888966954b 0x53e0bb8983029e 0x259a5adc50911bd)) (q (w 0x42c40f4bf38a16 0x13bc4c14c29822a 0x13be378896b02ee 0x30a616b88ad1851) (w 0x2f0a621c2d71901 0x7ac64d825b076e 0x322c4bd81d11886 0x32962778c29153a)))) (q (q (q (w 0x329406880e1103d 0x13bc614831f0426 0x22b440f44ef85ae 0xc7c10980d91853) (w 0x9411e4ca585ae 0x14244b54d7b83e2 0x35ec40f81271d6b 0x53c0bb8983062e)) (q (w 0x35ee05584ef11be 0x35ec18d80531851 0x329616b8ca50156 0x260c65286f11d69) (w 0x329627788df02ee 0x5dc4c184ef16b5 0x207c0f8823a82ef 0x322c18d811f0522))) (q (q (w 0x1bc4552814f041a 0x47c614414f85ae 0x25ac16b86f1154a 0xb5c45644ef82ee) (w 0xd245fa825a96b7 0x2d6c40f84d5017a 0x2a940a784ef153a 0x7440bb896b0de2)) (q (w 0x53e65282d712f6 0x31420bbc1a107d1 0x53c4a841d18432 0x13be70e8146829f) (w 0xc0240fcaab1d19 0x14344b7497b8d72 0x31465958ec09853 0x2f52652c1c50809))))) (q (q (q (q (w 0x25ba6bdc6510dce 0x3ade4c18eb597e6 0x2fcc4c14c5198a2 0x35566aa85b897e7) (w 0x120472080070855 0x3a1c07285fb0e5a 0x13fc4b58c7b1986 0x260c4b7895112ce)) (q (w 0x259a4c1cc511d6a 0x25bc4c188df0a1a 0x25dc3648ea09307 0x25440a789590db6) (w 0x3ad62958e8698a3 0x213275ec7eb0e85 0x185c4b3859b0976 0x7640e989730d86))) (q (q (w 0x1b8c50d8983130e 0x367e2fe8d9e909b 0x1b8c4a8884d12fe 0x284e3718a12909b) (w 0x15dc6a2484d909a 0xe841f0892d0e42 0x229471b867d072e 0x1a7c42887f110f2)) (q (w 0x1b0c30b859b10aa 0x17ec4b389730976 0x53c4ac81d903a6 0x1b8c6288983130e) (w 0x330c426863f1426 0x17f44a8484d92a2 0x25fc3b486fd125b 0x21364b786e3109a)))) (q (q (q (w 0x1bfc380892d0ef5 0x21341ef89830dc6 0xf9475a8726909b 0x22944b784bb0cfa) (w 0x166c34f885110f2 0x25fc4b986c30c2e 0x1c042e885fd0bf6 0xcac46f895112ce)) (q (w 0x25640ec81d3109a 0x1b8c4c18987029e 0x53c6f2895c829f 0x25cc3618220909b) (w 0x2cec0758906925b 0x260c4c3852b0a6e 0x256475f892c92b3 0x261c426898b0e0e))) (q (q (w 0x25fc38085d11306 0x257437186ff0eea 0x32020a7c96f029e 0x1d02426c7010d5a) (w 0x3b02496c7070aae 0x34020a7ceb7029e 0x241a4acc9730c2e 0x2fc06f82f306da)) (q (w 0x255436281d303ae 0x128c21f4983829e 0x185c4bf4a138b8e 0x17ec2fe89731a02) (w 0x53c4aa86c50ba2 0x2554362895898a3 0x1b7c3804959829e 0x314662889509a03)))))) (q (q (q (q (q (w 0x351637085f10e01 0x32b271bc2dd0635 0xea41f446598cb2 0x74637781d09d6b) (w 0x330a75bc53f09b1 0x25ac4a88ec18bfa 0x1dd474f4ec59d76 0x107405f84dc9d8f)) (q (w 0x259e61489669d97 0x1a7c1798ecb0b39 0x16e443088590fca 0x1b1c32086d306c2) (w 0x25cc4bb898b12ba 0x17ec2fa87630ee2 0x74c0eb81d51656 0x25fc0a7895503b2))) (q (q (w 0x39dc48385d11d8a 0x237c75d896b099a 0x25ca0e9c95112ce 0x17ec20e852b1aba) (w 0x260c4a884dd09b6 0x13340a7895503b2 0x259c46f8ebb12d6 0x261c762897f0ba2)) (q (w 0x214462841d783a6 0x74c4c381d70fc2 0x25dc36987d483af 0x215c42889590bda) (w 0x7640ea87db0fc2 0x7562e88ec512fe 0x136c2958ebf0441 0x262c38381d51306)))) (q (q (q (w 0x1b140eb895d1bca 0x25542e881d3130e 0x1334762897f029e 0x259c46f8ebb12d6) (w 0x3aec4b586e30e02 0x74e0898c18829f 0x2cea0eac06b0291 0x53c5f941d78a8e)) (q (w 0x1bc408c8c1c829f 0x8860718d4883b3 0x30da0a7c14f12dd 0xfdc18c47d59156) (w 0x288c47548df828e 0x1636209858c91d7 0x35ea31ac7670c69 0x1b7c67449078eca))) (q (q (w 0x25563708b9e92a3 0x3a420d7c4cd035d 0x1bc4719495988fa 0x259e3788aa492bb) (w 0x339a44dc53f1135 0x174c67d496b8dae 0x257e36e895e92df 0x26d24b9c5e11429)) (q (w 0x1b0c68f49778e22 0x260e3788df892ff 0x36b24c3c32b1b4d 0x3c704498b834a) (w 0x28563628b82936b 0x2f3a4e8c6d113a1 0x1b5c67c4a23836a 0x2e0e0d58d9c954b))))) (q (q (q (q (w 0x28325e7c5d91cfd 0x1b4459e4a0d8d96 0x536377814c967b 0x2b925f9c6c31a69) (w 0x1b9c69c4ae58552 0x31463758d949853 0x17262e486a90b99 0x39222e6c6df0ef1)) (q (w 0x1b4c4b7477985b6 0x339e2688d6492df 0x2742496c6d51259 0x1b1464c49d18d82) (w 0x31160558c449933 0x1bc427c8b731739 0x1b4c6aa4b73988e 0x53c06380c099d3))) (q (q (w 0x31e37286fc8183 0x1ab46398e2b1901 0x33e607286ff0d56 0x16e267dc5fd018d) (w 0x9fc13d86a38d46 0xcc2d2842a9a3f 0x39463983891a6b 0x23b403284189a73)) (q (w 0x35560ed86b9004e 0x162c6b2c4310b6d 0x34be5328d2e9af7 0x8f26cac6eb0d75) (w 0x21126cec0650426 0x15b26d3c117021a 0x36322b6c7cd106e 0x6f40b0483781da)))) (q (q (q (w 0xc3a0b0c1990336 0x37b20cdc0fd05aa 0x3440a142d581c2 0x7fc6404d8d821a) (w 0x84435241ff81ca 0x118c649823917da 0x5146a481c507f2 0x1c00581491c72)) (q (w 0xe0c16b86ad00d6 0x3940f883050702 0x137a352c8ad0d72 0x115423084150a96) (w 0x157c2ac8a4e9b5b 0x24fc2ab894e9bdb 0x178c51b4ded9bda 0x36b25afcb5f14ce))) (q (q (w 0x35560ed80e51aaa 0x1b3e36786d113a9 0x292a6fcc65f0ec1 0x1b3e36789e30dba) (w 0x212704c20f0471 0x1de46734bb99772 0x39454c887f1c57 0x1ae469c88be9c67)) (q (w 0x141451648bf860a 0x45c73fca3f1c93 0x21fc0728065028a 0x34e2748c6a51c56) (w 0x8fc11c86ff0d56 0xbfa75dc3f907fa 0x3a4452d8ebb117e 0x1940a2811700a6)))))))) (q (q (q (q (q (q (q (w 0x38cc0e28e2b10fe 0x22fe35280e514ae 0xbfc715c6b91ac5 0x3a460728e4d1c67) (w 0x292a712ce251c69 0x34e451c84cd09fe 0x8a411a81491d76 0x1a9445f8e9101ca)) (q (w 0x8fc7388d549a73 0x7cc1c083830d4a 0xfe411881489aab 0x7cc6738d549d77) (w 0x28826aac0e51d76 0xff4029870319ce 0x35541138149028a 0x3a4407281f31a72))) (q (q (w 0x382412d4d398d4a 0x36b42318065055e 0x77c35c82db1a92 0xe0469c83011c13) (w 0x3a441bf838306ea 0x382269cc6a501ca 0xdfc1c183750702 0x1a9407283050602)) (q (w 0x339c20c8dac86ff 0x76c35283831b5b 0x5140298b6d03e6 0x2db6072837f044e) (w 0xbfc7208c7b0ebd 0x5140e2805316da 0xdfc07282270292 0x1d7e1d98df2844f)))) (q (q (q (w 0x7cc35280e51c65 0x142c5154b6d86fe 0x22fc08b8df38a02 0x355411a81451a72) (w 0x3941bf822716da 0x2db41c183811b5a 0x1a941bf81db03e6 0x6cc482422781ca)) (q (w 0x6a445d41b3917a 0x28da0d9c1b30346 0x1f9a1bfc4c1097a 0x5c44346a5859a) (w 0x1f9e4688013001a 0x1c8a45fc763174d 0x362c1f34b6d86ce 0x34e61d186d7059a))) (q (q (w 0xc341858041020d 0x3644f58ce6820f 0x14c02b84f48617 0x12402684f493d7) (w 0x2b7e56f86f69aab 0x36b636583291546 0x2ca261dcc3b0e8d 0x16742cd84710c36)) (q (w 0x15843a04471829e 0x1b8c67545618e1a 0x20e0a7808299d7 0x1ba61cc14f1871) (w 0x53c627406f829e 0x28660a78a18989f 0x123c0c14f0f01 0x53c3c64005829e))))) (q (q (q (q (w 0x1e160a787848f1b 0x1f3a3c5c14f0f15 0x53c3e847cf829e 0x1f2e0a787ca8fa3) (w 0x1f1a3c4c14f0f11 0x53c12347c7829e 0x2ca60a78b28848f 0x345a1b9c14f06e5)) (q (w 0x53c0794d17829e 0x38260a78ea281e7 0x3a72168c14f05a1 0xea4741414f829e) (w 0x3a0e06b88209c67 0x2c9a5fdc69b17f5 0x2a2c5338e918bf6 0x1b8c6fa4e9d93c2))) (q (q (w 0x194109823e9d47 0x10ac51085f91d77 0x136c26c8e3901a6 0x12842be84570a7e) (w 0x46437884f909ee 0x28e427f8a4b099a 0x17bc4cb4ebf9516 0x8542958467047e)) (q (w 0x29d42c48b2900da 0x19d4323877d11aa 0x19ac15482ab1c22 0x23fc54889e31d7e) (w 0x6ac0c0873b07be 0x1c1466c8aa10c0e 0xa8c47587450e1e 0x157c1d4874704fe)))) (q (q (q (w 0x17d42fd8a60932f 0x1c0437089da9d8b 0x3b367628ecb964e 0x1624594846f0b32) (w 0x384433a86470ce2 0x181c0d582a90ce6 0x1c3c34e869119b2 0xea43a3827f0e8a)) (q (w 0x31041004ecf8abe 0x27943b789e09da3 0x1622769c703164e 0x12cc4928ed58a6a) (w 0x29246278ed79cf2 0x192c50c84ff04ba 0x2a345398a67146e 0x17f42fa85fb11fa))) (q (q (w 0x265c7678ed30ba2 0x210c3fc83eb04fe 0x1f843f18b4b10a2 0x336455087470356) (w 0x1d14387869d0d22 0x286647583a90abe 0x292429a8e791249 0xdfc62784ff0b12)) (q (w 0xab447e8a73146e 0x181c3e387d711d6 0x39e448f4ed984fe 0x13fc29a8a431db7) (w 0x23dc51885891652 0x3b6470886750c8e 0x1c3c66c86070356 0x1d1c13f88eb0e8a)))))) (q (q (q (q (q (w 0x29da76cc55f0752 0x166276eca8d1c22 0x3b145188b29083e 0x181c70886470ce2) (w 0x1c3c34e869119b2 0xea43a3827f0e8a 0x3b7e2fa85d10abe 0x11cc23b81711249)) (q (w 0x107c52485991cf2 0x299c51b8c4f09fe 0x1a7c76f88fd14e6 0x3b64423883d0f6a) (w 0x17f42fa85fb1dba 0x2a843a381ab0ba2 0x1c3c34e869119b2 0x23ac1d4855f0e8a))) (q (q (w 0x3b2c3208ed29dc3 0x157c55087471dc2 0x192c5394ee18752 0x9747704ee38c8e) (w 0xcbc0278a1905e6 0x6ac5e98331064a 0x157c3a2869117f6 0x3b5c5944ee18752)) (q (w 0x193427f81e51492 0x23f451b8a7314ce 0x1ffc42188eb0c0e 0x186433e4ed79dc6) (w 0x28c40f284bb1652 0x3b5c64686491d8a 0x17d42fd8edd1dc6 0x1d1c30385d10bfa)))) (q (q (q (w 0x23ac3878cd91542 0xcbc0278a1905e6 0x2fec5e98331064a 0x21f42af87450d22) (w 0xea477083eb0ffa 0x32347654ed78356 0x33ee3b78cfa9dc7 0x2a8476b8ee31da5)) (q (w 0x1d143488bd3064a 0xea40d5855f17f6 0x11cc5944ed79dc2 0x12ec0f285890cfa) (w 0x29d42f78a3914d2 0x181c64686490c8e 0x210c3fe887d0ba2 0x1622770c3eb0ffe))) (q (q (w 0x107c259859908e6 0x192c32681e51652 0x17e453a8a3914d2 0x210c7708a8b0be6) (w 0xfac3fc87ff0d3e 0x249a770c5d10c0e 0x11dc52581711cf2 0x1a7c2cc84ff08e6)) (q (w 0x265c423883d0f6a 0x28e45348c4f083e 0x2a2c2f985f914ea 0x1a743488cd90356) (w 0x2a8454888ff11d6 0x1d1438787470ba2 0x8e223bc3a90abe 0x235453a806d042a))))) (q (q (q (q (w 0x97423b82ab1c22 0x33643a38ee10546 0x78c475870f0d3a 0x23fc0278a1905e6) (w 0xcc476b89e3065e 0x1d143488bd3064a 0xea40d5855f17f6 0x2f47028c4488ef)) (q (w 0x135418e83d90692 0xb7c27f8a4b0de2 0x8544ad8a211472 0x90411d806b041a) (w 0x60439d83df0546 0xd264f188ff1b3a 0x26c23a82651651 0x16c51c84bd0b12))) (q (q (w 0x51c73c81ce80b7 0x60427f8a4b0232 0x16c049ca390126 0x181c2af864b0c9a) (w 0xc7a02dc8ff11d6 0x27a455b806b12b6 0x902132c6ef042a 0x2a2c46a806d0586)) (q (w 0x99453a864100b6 0x1ff43ff879d1086 0x278c23b834907d6 0x78c76b88ff1522) (w 0xcbc0278a1905e6 0xf7c5e98331064a 0x1d1c31f8bfb0356 0x1c3c3488cd91542)))) (q (q (q (w 0x16e1d4855f0e8a 0x2a2c161809311a9 0x9941208a750c82 0x3b82049c8ff0c7e) (w 0xf7c1838093132e 0x1a743488cd90e8e 0x210c0f187450e1e 0x16c17483e90ffe)) (q (w 0x2a8454888eb0356 0x3b82049c3a90abe 0x80c11e82390546 0x1d1c04989e31782) (w 0x1c3c34e869119b2 0x2aac0f1855f0e8a 0x16c17483e90fee 0x24e47581ab0752))) (q (q (w 0x13fc2958b3b1495 0x235451c84bd0b12 0x23fc049826580da 0x1ffc42180bf0abe) (w 0xea402d82e907d2 0x1f1410540938356 0xa142da83498f16 0x355c5e080a701fe)) (q (w 0x73a23acaab0abe 0x4640a2814300da 0x142c4e98df31cf2 0x11d451d850b11de) (w 0x23ac04986f70a16 0x2a843a3818107be 0x2fc2af87450d22 0x1fec5ac87f7003e))))))) (q (q (q (q (q (q (w 0xea402d82e907d2 0x133452540938356 0x2a444938503168e 0x24c23bc0c90a1e) (w 0x2fc1d4855f1542 0x2c14176409380b6 0x1e324adc32f1c66 0x3140c181850076)) (q (w 0x6124f4c0cb02d2 0x28e250cc1830076 0x4645258b0589fe 0x1ffc4218265028a) (w 0x17bc11f4265817e 0x29d4534806d042a 0x3844323847111aa 0x336430382ab0ce6))) (q (q (w 0x1d14387869d0d22 0xea43a3827f0546 0xfac1518ebf0abe 0x23fc54889e304ca) (w 0x213c1768331064a 0x6ac0c0873b0fbe 0x256c475805b1542 0x2fec3a286910126)) (q (w 0x265a132c3a90abe 0xfac1f48331064a 0x256c13287fb107e 0x1a445fd81ab0126) (w 0x24e1d4855f0e8a 0x1284132c51d0af9 0x307426d84f90fbf 0x264408c86f1099a)))) (q (q (q (w 0x1bdc28084751336 0x60439d89a911c6 0x11d6475804f017e 0x133427b87df09b5) (w 0x11d43a347df8de2 0xea42af87450d22 0x7c3fd8b590fee 0x1fe45a582ed08ee)) (q (w 0x6ac049804f07d2 0x1d143488aa117f6 0x16c05f83a90abe 0x11d659d8a2a8127) (w 0x11de4878e911239 0x28ec23b854708e9 0x1eb412381e518b6 0x60c0c381550516))) (q (q (w 0x140c28681311c26 0x157c1d480c30192 0x11d605f86070356 0x27944af8cc31499) (w 0x380476e85f7164e 0xea43a3863f17f6 0x1e2c3e744778abe 0x29c07f82850f5b)) (q (w 0x181c2af8d571782 0x39146cd483f9556 0x26ac41f89e50dca 0xf7c23b8a6b03ca) (w 0x157c1d487470e76 0x11de555801f05d2 0x82241fc5fb14cd 0x10c4cbc78b0f8a))))) (q (q (q (q (w 0xf44cb4c45814e 0x31140c181870152 0x12f476a49978b6a 0x20c404381550a26) (w 0x1e343cd87ab1032 0x205c41648318f0a 0x2f1a622c5130bd2 0x136c4b68a410852)) (q (w 0x16242958b3b09c2 0xfc2de8c45089a 0x61c0548831006e 0xde37980bf0306) (w 0x266c4ea8e451491 0x3ae429f8bde978f 0x2f1c3718b3b099a 0x19344cb803701e2))) (q (q (w 0x60439d86410c96 0xde05f86070abe 0x13343718bdf1d71 0x206c259851297bf) (w 0x193c43788750f9a 0x2f7c07881870516 0x14ac29f8589091e 0x181c0c08bc71676)) (q (w 0x205440c481b8de6 0x21d625d84b70a26 0x266c4ea8ec5164d 0x21d42c4852b1676) (w 0x1cec01b881b0c8e 0x1bcc05f86070abe 0x3b3470b899e806f 0x157c1d487471c22)))) (q (q (q (w 0x3b3470a899e9037 0x36763b78e9e978f 0x13fc40d89991d3a 0x33643a381ab006e) (w 0x157c3a2870f0d3a 0x60a01bc6f30752 0x1e7a054c0a70152 0x206e06681550f52)) (q (w 0x181c3c481e5006d 0xa2c00f87450e1e 0xea43a381ab030e 0x7945e340378abe) (w 0x111c01e8c390b7a 0x144c418844d0966 0xa2c37986070c7e 0x12e4043403d892e))) (q (q (w 0xfc3c2879b1032 0xdc413803d09da 0x125c40d81690b12 0x363c0c181870516) (w 0xba434e86070d32 0x2a442b8823003e 0x2aac23a84770356 0x1c3c3a38cd90f6e)) (q (w 0xea42af8aa10e8a 0x7942f48ea4806f 0x21c430387cb0c9e 0xfe3de81e8807b) (w 0xfc043c5e70b31 0x11b401e82430c9a 0x123c6948cdb1032 0xf643188050c0e)))))) (q (q (q (q (q (w 0x206401fc4970309 0xf42c4853502d2 0x1e143c5878d0f8a 0x257c27f84eb0202) (w 0x33643a3860717f6 0x1d14387869d0d22 0x2a43cf80cd05d2 0x7c1d4855f0356)) (q (w 0x27a401f8450807b 0x11de303853502d2 0x90c4338599178d 0x21bc07f80430c9e) (w 0x112c40c87cd0f0a 0x123c43a844d0966 0xf428984770b12 0x18fc3cf8827019a))) (q (q (w 0x1bcc34e86910c0e 0x1d143878475003e 0x2a43a38aa119b2 0xf61d4855f0356) (w 0x90c326808703d1 0x7946228042810f 0x205c04387cb0c9e 0x20a441688150f7e)) (q (w 0x11b425984690a26 0x162424788750f92 0xec0c2881b02d2 0xf43f987810202) (w 0x1a743488607006e 0x2a442b801f0de6 0x1edc55584750356 0x1d14387874719b2)))) (q (q (q (w 0x23ac1d4855f1542 0x2aac34f884308ea 0x1fdc3fc87ff0f6e 0x1d1c0d582e907d2) (w 0x1d143878cd91542 0x24c02d83a90abe 0x167c2fe883e806f 0x12dc23684691da6)) (q (w 0x17ec2ce8a668077 0xf676985d10bfa 0x19d433782690f9d 0x34a2043c6070c92) (w 0x2014043803d0896 0x123c01d87c90fa6 0x206c23b81670b12 0x23ac30380011432))) (q (q (w 0x210c3fc855f0152 0xec40c40018ffe 0x11dc3c28589091e 0x40605486070196) (w 0x7401080870079 0xec22887d30f1a 0xfa00ec607091e 0x20d43d487c902aa)) (q (w 0x3b3201dc6070a7a 0x11cc01e859f1c22 0x742c4803b08de 0x157c0d580a90e8e) (w 0x210c00081010752 0x2a843a387f90ffe 0x24c387869d19b2 0x13c192895b11d6))))) (q (q (q (q (w 0x1d14348803717a2 0x157c0d5805b17f6 0x166c53340018752 0x3b4c2e885fd0bf6) (w 0x3b2a00ec2610552 0x16f201dce111dbe 0x28dc3c58433132e 0x17f42fa802114e6)) (q (w 0xec769803d0ba2 0xfac13f801d0f9e 0x2a843a386070002 0x23ac049870f0d3a) (w 0x2f44027832512b6 0x2fec3a28691006e 0x16c3db80a910ae 0x61d4855f0356))) (q (q (w 0x2cec08c853f17bd 0x2a3451b84ff1492 0x3b4c2fe89e111fa 0x17d476c8edc803b) (w 0x19ac70882a91d96 0x741d4855f1542 0x214c400884307d6 0x6ac0c0873b10aa)) (q (w 0xee1d4855f1542 0x20ec1f58ecf0039 0x13c01d80010fee 0x256c4758bd1064a) (w 0x6ac0c0873b006e 0x1d143488aa117f6 0x16c05f83a90abe 0x17d459340018126)))) (w 0xb7c0718416803b 0x260c18f87df087a 0x23fc10a81191122 0xde5258a7513c6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,945824577762671780796691816479),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(14,136904701305001),(24,108312164221061),(27,42208019512870366852958441743587917848),(33,108203214755541699262603271),(39,1376313),(55,3166850113202627131669033295454382120826470417),(63,108313439240333),(64,349851151681928936506364363283720173576324),(65,389300641935207681905832873525591345864708),(66,14020088513050473963580),(70,38884340957047103400135936313234882695),(81,62870636581021727692275848),(86,1491011),(92,2393485284176568275008928950255638),(93,108207678930658481849253958),(96,14942159953224739758086),(99,140754200363191),(121,28317776302989068642133190450579977017154502541316),(123,14093884498192558989367),(131,421996328048354498179238603032272612556818),(149,963857191877664901),(158,16644374625),(166,70428452356703584127434902),(167,2329623706497693643784698395311419545327031819479585800198),(171,1270082716897075218),(173,77078245219249011094184093),(176,4503234731298638596562915014361230),(185,120960708747417),(187,96716463925156082222358557),(196,1148544913002610895),(202,9076798001593969991833),(205,93696104843579114092019731),(215,1148554808607236246),(217,711654512695975969),(224,1108003719927685270),(232,8781695141208258961583),(233,968361341596410004),(234,761196308224704645),(235,139102650605716),(236,122060220588185),(254,1067452079008948356),(255,8412530547011920011396),(256,1026919682631049348),(260,1324087980348203014),(261,1324114368627269638),(267,8560320682280187363476),(270,819750800968704134),(271,1035927981531660455),(272,9298140913327571935365),(273,1035927981531652230),(275,106115020169369),(291,1806001728584532012),(306,1144036915731349662),(309,1026918033095172228),(311,2924853),(313,9445881516149314142367),(318,3189390417520020448685580660267959151621275666),(321,93696104703966975552249871),(323,11363739315200122454036),(326,128452426897000134244352014),(331,9076766473646994022553),(335,131957436235919),(343,8633945523490613698722),(350,8892384591956164354210),(360,3434472669205577010997255577311419462680887300),(362,815239503753126021),(368,837769598330101906),(373,11363464596172608667668),(376,1139548159443697773),(378,136905774579798),(388,11437260579666835849238),(389,12148088979),(392,14094073949),(396,104465886920854),(400,99517413433477),(414,14093884498194169970782),(415,126035017979635242799349786),(420,30830043577577798159613956),(422,9445818463007429746864),(423,96717644530288698296041501),(430,14020088509750529450013),(441,307041168527758110209454997532),(443,8633945525139679756445),(445,8633927506343123763357),(447,131947905556497),(450,1107994922022486151),(452,14094540948),(458,1135011022027219100),(461,96718677547955176494858271),(476,8633945526239057166495),(477,9408893426020367302818),(481,869282149525799048),(491,1144019871287656606),(493,87971199107219),(517,125908175495301),(519,74357424408490929508958342),(522,887298196832829572),(523,896305396087570564),(524,950348591616016516),(525,124804368744580),(529,1459208065542299652),(533,125358017388676),(539,12027664488512367419398),(543,117661570228358),(544,126457663250566),(552,15053020595190753755202),(554,923326993851793540),(557,932334193106534532),(560,986377388634980484),(562,119860593524899),(568,32519705027659348935003224510071125509804759826468),(572,129661279064764051601522700),(580,8892375604550803300525),(588,129661352860747545828704270),(597,1032479775975929093483795988525),(631,7932924198398115102855),(634,122060220711062),(637,3121521),(652,19275124449028218229944210655786827796),(653,124826092304153396034289690),(658,999917328669024391),(659,93696437024583479422345241),(680,119688342092277903713206338),(688,14093884494345342246999),(694,2555846082366163931527589801771038),(710,222108194734179),(712,999917328669073543),(720,9187302805307445731481),(740,1071984270166769830),(742,140204444623077),(784,107599010100150317097787465),(786,13429788193594314162220),(787,13429788191944442740780),(794,1148557008569901229),(797,1080994217999302828),(798,1135039063399170220),(807,13503521126143398363182),(812,631425893486041697988612956322),(818,1144046262788341966),(819,1080995317645164718),(820,1144046262788145326),(843,107598788793268476805161028),(847,3416421),(849,59489240650539215899052608955766726694),(850,314474552489310662051536216102),(871,136353804632183),(909,1144052860663316666),(931,1720444884026638398),(932,314470018906806646048475709472),(937,77078097816453000413569202),(942,1153061708313116862),(943,2576138395792324455417543477428255),(956,1031423831812808851),(960,1751936540138848260),(961,1148555905367113890),(962,1787965337157812228),(963,1153027620096827559),(965,1823994134176776196),(967,99516138307731),(968,1032479775975929095683020595220),(969,3514653),(970,11843318661460032880688),(971,3137845),(974,3481873),(979,3449113),(982,262463237744553761983627837444),(983,3318043),(984,1108007568822427798),(985,1143998427991883828),(986,3547421),(988,3514655),(989,3547423),(993,3252519),(995,1769972931565568044),(996,14352044320389790793794),(997,1783483730447679532),(998,14499618272979467206722),(999,1819512527466643500),(1000,1842030525603495980),(1001,14942340130748496445506),(1002,13245334269153927553118),(1006,3874383451892780332912934715129876),(1010,3547445),(1011,981897982155816976),(1013,3137847),(1016,3547447),(1024,3547457),(1025,3219821),(1027,3318085),(1030,3252551),(1031,3318087),(1033,3514697),(1036,14610298737421724516418),(1038,129202415255684),(1039,11474419814281224454200),(1040,92368775725188),(1042,140202162249881),(1045,1026900988382969956),(1047,80273342496840),(1049,864771401797632064),(1051,896315842521899142),(1052,1134987379439861884),(1056,13023910283277224443984),(1057,3514721),(1058,1143994578694602878),(1060,1080944183911415920),(1062,1121523862712123545),(1063,3449189),(1064,3481957),(1067,3383655),(1069,3449191),(1070,3481959),(1074,963850593599782998),(1076,819735405523927094),(1078,1035908187637710950),(1081,684627416702812184),(1086,3481969),(1087,80273342496864),(1089,124826092412252981700476978),(1090,810728206269186100),(1091,657604719426961424),(1092,8634116662475879710870),(1095,3121529),(1096,118209782243481),(1100,38388006967746293204910118),(1101,140754468872411),(1103,1026913082406740077),(1104,5213203265182545509298726564601992),(1109,3137895),(1110,99517749076101),(1119,9408979025203304448222),(1124,1134992872366907445),(1135,77680605177702377904586888),(1141,548888),(1142,8412530547011919970441),(1155,1148557009375518910),(1156,1117012568181407864),(1161,84122706968709),(1162,7268841412844082880644),(1174,14093884498193632993367),(1180,208277402032236240176464742830191432581152),(1181,711649014467035166),(1192,17114833145),(1194,1121527164670107874),(1196,140754468610253),(1198,118210789040263),(1200,8560329705973257527462),(1202,1040457421293019305),(1203,968374537145360519),(1205,14093884489946423025695),(1207,13208440776058035019846),(1209,111225787599526599590420497),(1211,9408969986663605567636),(1213,116010624778388),(1215,14020088501504192159789),(1217,968382783818088601),(1219,93696104744499372198453273),(1221,86441664383096057816621070),(1227,17979372633354427521694260734182520180593847942764146372812804),(1242,1121522765482082451),(1255,1107986124788383891),(1256,4464580473187998277652),(1269,122060220457095),(1282,77077654900915705845399702),(1284,2454463750953809455402135918673952),(1286,2576165636215955190226369040875551),(1287,9076622340863711936647),(1288,92369245610118),(1289,609136625549358436973200851078),(1290,14020097521897922011165),(1293,136905708314793),(1294,77380661380311127124476073),(1296,1116972980930379896),(1297,309521886338924824917369618461),(1298,5192928284428498061084938158391454),(1299,136905708413097),(1300,8855473082259450224692),(1355,96716463916146683877253149),(1356,87971199090823),(1357,117660630065216),(1358,1107989974220185750),(1359,846776247090651269),(1360,14093884498194169839678),(1361,14093884498192558907423),(1362,115463853326510728799461423),(1363,1148536116574019782),(1364,59489240650537402473281076778280206358),(1365,3383607),(1366,14093884498192760234015),(1367,3416445),(1368,3121505),(1369,30225580658762184805892100),(1370,58337681405923517195878537),(1371,1071984270166614182),(1372,115457101795695841719935038),(1373,1153061708313116883),(1374,1144014365272825887),(1375,93696289450634738238152726),(1376,106692389477358200485765142),(1377,1153060608667254932),(1378,93696104730989123407880214),(1379,93694961032856553415680031),(1380,1153061709319864540),(1381,1148539965200285846),(1382,1148536116573626521),(1383,3383679),(1384,3137917),(1385,689133764974657566),(1386,2535603292889062664220725840937040),(1387,981885336094474395),(1388,1148557009039884481),(1389,1148557009912430812),(1390,108203214782563847118823494),(1391,14130750960895399886904),(1392,1148557007965921468),(1393,120960373399705),(1394,309520072839492420532810653728),(1395,1157562001888608320),(1396,12950091770787864870978),(1397,869283249036984350),(1398,5645379301272462032926),(1399,1153061709319733436),(1400,3137889),(1401,140204713124072),(1402,6641503475754548494366),(1403,111225640025578959729721392),(1404,1157494381789249600),(1405,1148518521434792086),(1406,1148518522240098454),(1407,1049444274347475008),(1408,9335137996365948010692),(1409,106691983495862892808781844),(1410,136347495702615),(1411,15827743316089871400992),(1412,14130642861308592652320),(1413,14093884498194169970750),(1414,1148557009912430780),(1415,6863004042621361627236),(1416,14093884496543291547703),(1417,3137857),(1418,7121168378863580069916),(1419,2629943),(1420,84122639171612),(1421,135802303979668),(1422,1040435979809603750),(1423,93089686457302246463143956),(1424,92369245610036),(1425,3137905),(1426,3023207),(1427,16712007863),(1428,262470492037476332793191841836),(1429,17181909207),(1430,9076622340864785694855),(1431,17181909175),(1432,103366241001619),(1433,12617949331),(1434,9445818439365111021737),(1435,846776247359185044),(1436,20106967047816328580607980009158869009),(1437,14765711508),(1438,299616552193046385068060434461),(1439,139654620700759),(1440,9445881522749001416894),(1441,2576175533993503016825790451154975),(1442,5866771764703841648776),(1443,139102315061396),(1444,1053947328648847525),(1445,3416373),(1446,9445872508949925167261),(1447,9408893424920318804130),(1448,11400380604517389303840),(1449,725165861937872960),(1450,725165861937872926),(1451,127554691555464),(1452,3449209),(1453,100617462030469),(1454,824258248953725061),(1455,131956697145449),(1456,14093884494344268505150),(1457,116010759012502),(1458,1148518522240155798),(1459,17181958393),(1460,2576175540341064627155385100779568),(1461,810733703222796349),(1462,114852565098911131373150253),(1463,968358042658701342),(1464,968374537145335958),(1465,64987068539191157731655734),(1466,9445872482559699689625),(1467,1040445326731427912),(1468,314456417236916848212670988320),(1469,3121461),(1470,309521885637763895933809172505),(1471,52896666541324006669254792),(1472,309521885637763895933809229853),(1473,38387453493345594139607071),(1474,77682671352606235182931997),(1475,16712007911),(1476,2352920464364654436887582388518932),(1477,106389051217826614903808017),(1478,15348200035464847687728),(1479,14020520860264573075516),(1480,7932955736241568268438),(1481,2576175541550174941234547688718396),(1482,93696436785893249061896230),(1483,2576175539735826751411898984890400),(1484,84121766518805),(1485,720662262310830213),(1486,63777589254200074196631684),(1487,9187586565073144701154),(1488,711652310518341665),(1489,2271904730338006202848682145497134),(1490,96718751479049957943935007),(1491,9445881522749001547998),(1492,314473645684251975838515740710),(1493,138553766912117),(1494,623994323983129723818510745733),(1495,9335106447525834768546),(1496,9482765972356721836180),(1497,14130777986341454708796),(1498,93091568025198314727579684),(1499,15385147574505182167100),(1500,63145550647122476797166260155119534116),(1501,100617461989524),(1502,93696104730989123407880230),(1503,93696104744499372399837215),(1504,11437553318590417379366),(1505,5152341176556097516216211867877524),(1506,9224412492627606724791),(1508,14020097521899197530204),(1509,14020097521899197399100),(1510,8855464076159572877366),(1511,945899833727092297571810943031),(1512,2352920464969264934159934936088608),(1513,2352920464969264934159934936055828),(1514,9445881522749001547966),(1515,2535603292888877994092713793224736),(1516,309521886043632799601534566432),(1517,114852565098911132782436397),(1518,38388006967726499579748405),(1519,9372067505612864602262),(1520,139102650998932),(1521,1080989263283986504),(1522,103366375415972),(1523,6641476438213530296372),(1524,1031424932129906845),(1525,107598936367221066481573956),(1526,8633945525140149616802),(1527,2292179711696774801765023678332960),(1528,1157562001888608368),(1529,940942028867007175288410374204),(1530,99517749108884),(1531,819754092590473241),(1532,79172421296209),(1533,1720444882952634419),(1534,14093623317),(1535,108205022599511867673821254),(1536,1044961022799282309),(1537,9408965508355497320607),(1538,1108003719926767639),(1539,14020088509750529458227),(1540,129359674799147903906914324),(1541,125908846542981),(1542,1067481219557113988),(1543,1126035161940942995),(1544,63475173286816934754680979),(1545,9408947493956987871391),(1546,7674552683927042113669),(1547,7895931629409625882640),(1548,716158662683574420),(1549,114852565098911132782731356),(1550,135254830145686),(1551,1108009767241474203),(1552,114852565098911132782338093),(1553,53199193175658590463164552),(1554,96718234826099057001496593),(1555,7084252354570109820981),(1556,631425591586668718407416283326),(1557,3002106140506260349597222644973585),(1558,14430011540),(1559,9187334333253817720985),(1560,9445818464106941358256),(1561,14093884498192559169598),(1562,1153060604975915181),(1563,14093884496544566927454),(1564,2150128559605231334346751075393563),(1565,314470926191642825358326612016),(1566,2576175540341064627155384631164976),(1567,633898146528692006745246269599),(1568,1144019871287582878),(1569,100617461989529),(1571,118210789040275),(1572,9150553435095270719608),(1573,869298644079460476),(1574,1144046262788087982),(1575,314470321470415540720478142508),(1576,5213210682546026171505261765771396),(1577,819741998432395327),(1578,633901773896658357116427010258),(1579,103366241173637),(1580,752189108969980039),(1581,11275083801),(1582,13171484235866900856880),(1583,108203399286036679835312198),(1584,703177750965524787600768081940),(1585,968374536138596406),(1586,609136019573621941037767655577),(1587,87971199107205),(1588,13154549853),(1589,16711999717),(1590,140754200436967),(1591,1040435979809603759),(1592,9445872513900143747260),(1593,115461875736729),(1594,2576175539736601708340870654853168),(1595,5152209941009064974903604935917726),(1596,124806717800596),(1597,118210654806169),(1598,1153027618216861757),(1599,1040432131183132807),(1600,99517749035161),(1601,9298023808193663434908),(1602,1031423832416747653),(1603,9445881521099733713007),(1604,1108016912255041711),(1605,1107986125795221654),(1606,2576145825245948775514051426254880),(1607,108203214782563847118823462),(1608,1040435979809628310),(1609,963870386419851397),(1610,100616455241791),(1611,100615380787239),(1612,314474553264218049226603929629),(1613,77077654900917355112841366),(1614,13208332683068834390054),(1615,11275534433),(1616,77077913385045457242562722),(1617,6494006103054195196039),(1618,9445602264933595340953),(1619,136347495620633),(1620,1121500773102297223),(1621,314470925933343368481358725158),(1622,9335106449725394895010),(1623,6051198665896525602885),(1624,9076870068535266418886),(1625,115458654150789),(1626,9297978754048064987190),(1627,631423777865834847792350462114),(1628,1134992872836702269),(1629,1148518522441425049),(1630,767558489956258394258014412822),(1631,1121500773102297238),(1632,140754200363223),(1633,16712007895),(1634,14093884496544566927422),(1635,14093884496545103724606),(1636,1080943080238489649),(1637,9445881489758954578080),(1638,2352920464364654436887582388551712),(1639,12987503176741796053024),(1640,140754603155688),(1641,1747438441694011396),(1642,126035128867289459990429732),(1643,1080994217999302821),(1644,14093884494344469831742),(1645,123314603042287727034376258),(1646,111225344864159682825683021),(1647,1130538760830238870),(1648,77078171589914098054824056),(1649,125358017388709),(1650,9408947481311798935711),(1651,15302303891),(1652,314470019275912684102266372134),(1653,1139547611097530583),(1654,120960373399709),(1655,139102315258013),(1656,8523395679379461947524),(1657,120960373399685),(1658,9150589481488032718968),(1659,981897982156210240),(1660,9445854490151758397593),(1661,1139547611097129129),(1662,435807185773826451725500874887),(1663,115457101795695840444506143),(1664,17114800360),(1665,107599010140684363347304516),(1666,96717644530285399425548319),(1667,1711506404651393084),(1668,14020097521898996146236),(1669,968387732626989206),(1670,14020088509750529458235),(1671,9408965508355497582782),(1672,9150553421901131186296),(1673,14093884496544902029359),(1674,9076766473646994022559),(1675,2804229396311583113222),(1676,103366375415956),(1677,9408979023553701462238),(1678,13134604256868827963428),(1679,59489240650537402473218025833338626086),(1680,14020088509750529499195),(1681,108203214755541699464142895),(1682,2454463750953957205016554089513016),(1683,9298163434072474353694),(1684,1459210814321369092),(1685,77380661380308928101482672),(1686,107598678076773038438522948),(1687,1026940575633997924),(1688,1720444884563615838),(1689,120960709066900),(1690,128106796458149),(1691,108312969494662),(1692,314456417236916848212872396822),(1693,990910128676315293),(1694,14094172729670101811294),(1695,122060220710935),(1696,74356870862035935812698271),(1697,118207567093831),(1698,16712081639),(1699,14093884494345342009403),(1700,1135026966958932116),(1701,995374690807808016),(1702,74357830281905344559374511),(1703,981902380337037398),(1704,9408947493957323702462),(1705,74961592138865116760277112),(1706,122060220211335),(1707,124826276771579287373799446),(1708,74357719596934553157623974),(1709,15237582629114894598206),(1710,2535581006341135292622127065735221),(1711,122060220317767),(1712,117659019255833),(1713,125358419640452),(1714,886400735498763035597200875593),(1715,2576175539735826751410799204818976),(1716,9372080983420290474079),(1717,8634103167071704154309),(1718,140204444664049),(1719,8634103167071972606100),(1720,2941239),(1721,108505446021268330798006310),(1722,14093884496544365264951),(1723,1004420922859913246),(1724,15237582630764162039870),(1725,886400735498763035597402202185),(1726,111225787599528250737033264),(1727,131955422757063),(1728,12617949347),(1729,138000857333908),(1730,9076838533990616055943),(1731,126034796825896133218549828),(1732,1393957207461124122863912534668262649907879961),(1733,97020650734929353638297622),(1734,968373436425642131),(1736,14020088509751603462235),(1737,15436906723),(1738,9408965501757622247602),(1739,1153061709319905485),(1740,8633891475896837357725),(1741,9372081033456257990848),(1742,139104932995241),(1743,1148554810687889577),(1744,140204444623080),(1745,136347495702553),(1746,16643792921),(1747,9371914347487110922366),(1748,130307430326404),(1749,12027664488512367419431),(1750,2576175541247869645303700829675551),(1751,93695551342177711003418671),(1752,767558491468895913001336619015),(1753,1044931881915711527),(1754,9076667379610442653865),(1755,140202431144134),(1756,114852565098911132446892085),(1757,131407076188294),(1758,3088737),(1759,103366241173657),(1760,136905372795073),(1761,87971198992517),(1762,2576175539736601708340871393149008),(1763,77380439794174770162286750),(1764,14094316844858177691710),(1765,135254360244374),(1766,9408979023553499766974),(1767,9445872513900143747292),(1768,99517077823622),(1769,5192923331761425261500518847054021),(1770,126455112474729),(1771,140204444664001),(1772,136904701182052),(1773,140204444410049),(1774,107764287692953),(1775,968374535937269908),(1776,14020520895449146540148),(1777,126457663250569),(1778,17114800321),(1779,756683908745666633),(1780,11275083863),(1781,14362673249),(1782,1144031963700273247),(1783,139104933036225),(1784,117659019255881),(1785,14362288225),(1786,139104933036273),(1787,14056855885013754445856),(1788,77078245480481981489201327),(1789,1148524020133838998),(1790,1049447026616762533),(1791,111225344855152483302244369),(1792,136905171460325),(1793,126458804101254),(1795,9076834030390988685446),(1796,2576128490155799620174094440783916),(1797,87421443252359),(1798,108203214796074095909396553),(1799,14093884491596093440062),(1800,115457101755155197662339103),(1804,1753256),(1805,140754200355045),(1806,968374535467376775),(1807,139104932782273),(1808,14130714927699797540944),(1809,968358042457407623),(1810,2535588436701712375976671587041316),(1811,314473646385435442613838397520),(1812,14765711556),(1813,125356339265668),(1814,13245334269154263154750),(1815,140754199838774),(1816,1031423832416821381),(1817,96718751334932021088870425),(1818,107598678099293235598630948),(1819,1107989974488637606),(1820,14765670533),(1821,314474552489265612859512143894),(1822,761196308493181061),(1823,9187528000683587739782),(1824,887312492832915590),(1825,1144036914724708510),(1826,136905372393641),(1827,1139547611433148647),(1828,8120959063),(1829,1031424932129874068),(1830,1031427680908943508),(1831,9445881521099398504670),(1832,96718677547956825762471968),(1833,114852638899398225093468189),(1834,8043649714781443809426),(1835,869282149525799060),(1836,1040449725517054102),(1837,15348236069760230293560),(1838,1139548160517439645),(1839,1108007568553951367),(1840,1144046262788145329),(1841,115457101809195093984813111),(1842,136904097587335),(1843,6235715653377287422097),(1844,9335137996365948010660),(1845,9076766473646993891463),(1846,2353039321721917269672125079879748),(1847,93091900089111838659616788),(1848,8560081976655523029127),(1849,9482765972356721746068),(1850,762606125446892033885715275796),(1851,139102315061401),(1852,139102650605721),(1853,72846340790319256964374663),(1854,138003609215111),(1855,14362288224),(1856,93091568025198314727579668),(1857,756691059061342340),(1858,77380144848956864553558185),(1859,120960708944025),(1860,9408911461862038323398),(1861,14765162643),(1862,15200662117170553880632),(1863,96718751334932021089067056),(1864,136904567087273),(1865,71939646596776409689276550),(1866,767561212105432901075004178454),(1867,111225344864159680946511889),(1868,1135039063399170237),(1869,1108007568822427783),(1871,140754200436905),(1872,136905708331177),(1873,139104932995287),(1875,100617461989533),(1876,711647912471830561),(1877,819738699427684405),(1878,11437508280944943357974),(1879,981897982155882520),(1880,1080990362527146057),(1881,633901773896631326170330546338),(1882,96718751334932021088878623),(1883,139102919475396),(1884,136904097587350),(1885,8560113505701406646407),(1886,11474446838078146199614),(1888,136905372655785),(1889,14462751817976295047214),(1891,136905372475561),(1892,1031423832416788613),(1893,136904767750198),(1896,628942455813101224312129699972),(1901,9335088447419096809500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722622,get4 s2722622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fc71f8e390101 0x2f7c27c803b8942 0x39e408c84cd1d72 0x1dec4ed88f71486) (w 0x1bfc38085fd0bea 0xfe55b831e807b 0x16e4d4812f006d 0x16c043cda511fd)) (q (w 0x24e2fa8eca80b7 0xf4054c50d1461 0x1b5c02d83df0126 0x1b2436a86d30d96) (w 0x24e39d81810002 0x10ac64f81190061 0x380426684dd0712 0x2fc4d0899b1322))) (q (q (w 0x16c049804f17a6 0x1b5436986cb0dae 0x18fc00086c90d1e 0x60439d874717f6) (w 0x60d5855f0752 0x8e202dc6e11d41 0x406101809380da 0x19041558c8f118a)) (q (w 0x17f42fd89e113b2 0x13fc4ea8cc30ba2 0x274c02d89db0da6 0x330c4ea41558546) (w 0x16720b3c9d309fe 0x1b1c2c5896f088a 0x276c4ec89d302d3 0x17f42fa85fb13c2)))) (q (q (q (w 0x5540f181670ba2 0x216c457869f1d56 0x13c19283eb1162 0x445b880107d2) (w 0x5a20aac1ab0752 0x22c442d88af0d3e 0x34c0408d3682cf 0x46471c84d901be)) (q (w 0x29042668b2b1676 0x59c2c4852b0dca 0x174445a88430976 0x3ada0b3c1e309fe) (w 0x16743bd8bdf083a 0x162c2668b2b0232 0x59c5338a490d8e 0x22bc34f873b03c6))) (q (q (w 0xea0b3c4ff0ba2 0x3ae45ef84f91cf2 0x133459581190ef6 0xee2fe86e51492) (w 0x2f7c4da808108c1 0x133408c8e791c72 0x5a637286ff1122 0x323a0c2c2030471)) (q (w 0x40652088cd0202 0x1b9437f81690ef5 0x19042c4852b0202 0x59c01d84bb0556) (w 0xf7c27f803d0da6 0x210c458885b0e76 0x174437282a3116a 0x6042fd85f50bfa))))) (q (q (q (q (w 0xcbc19283eb0abe 0x20041f4804f02aa 0x6ac1d48001116e 0xbcc0a98d168077) (w 0x186438782cf067e 0x1f042cd859d0f8e 0x11411c820903c6 0x19040368c8f0406)) (q (w 0x162c4b782a50552 0x28dc66486d30d8e 0xec5198a31145e 0x216c457869f0fca) (w 0xc941f582a31162 0x17ec2fa85fd0ba2 0x22dc40083e9009e 0xee0d583a90002))) (q (q (w 0x311c4ae8e3910e5 0x1624478852b099a 0x25bc25d842d0862 0x23dc47a88ef11fa) (w 0x17f42fa85fb0076 0x210c458885b0abe 0xfa4027832f116a 0xea400088b71002)) (q (w 0xbca01dc1550356 0xec593403d859e 0x12f446b403b82aa 0x16cc70140459476) (w 0x133401b84f909ee 0x13fc52586f10232 0xde47f89e31472 0x278c47f8ebb0e76)))) (q (q (q (w 0x110c2de41018546 0x1b1c2eb858b0b3a 0x22c442d88af0d3e 0xfac0c0810082ab) (w 0xcc401d8325009e 0x22dc40083e9065e 0x4060d583a90002 0x17e451c84bb1515)) (q (w 0x265c01e87c682cf 0x110c15685b70fae 0x166c2ce82610842 0x1b4c2c581551a46) (w 0x12f454585f314ea 0x1f943dd855f0976 0x216c457869f116e 0x1b1c2e88a7f1162))) (q (q (w 0xf651c816714d2 0x18943858153067d 0x1e142cc88030f8e 0x10cc22187d70fb2) (w 0x80c69185bd055a 0x29d411c86d30b16 0x2a2c46a85f300da 0x28e425d84bd0966)) (q (w 0x78c172825d03ce 0x59c53486c7007a 0x22c442d88af0d3e 0xf62e88a7f0546) (w 0x310426c85a50401 0x84c5ce83190472 0x440038065022a 0x23fc4f18037001e)))))) (q (q (q (q (q (w 0x40401e85890a56 0x13c475803b11fe 0xa8c1988325065e 0x200442183eb07d2) (w 0xf7c00088b7116a 0xea40c0873b05c6 0x33a2000c1ab0abe 0xde2c586410ba6)) (q (w 0x1e143e787ab04f9 0x1f0c104403b8f16 0x1b7c45f403d8f96 0x54e25d8c3a8203) (w 0x1d1a0aac4bb0cf5 0x4c43f41678aae 0x5a652b8017001a 0x1354378811f09ed))) (q (q (w 0x82632c8dcc83d3 0x90e36586cd14f1 0x1ae435581190639 0x33c422084f484d3) (w 0xbbc00f8ab284fb 0x123433b42e585da 0x222c56786470e82 0xe4219fc89310fa)) (q (w 0x1d82129c24904a6 0x2c5c54b4421969e 0x137a226c3a1061a 0x17d44d2446981da) (w 0xc9c07c830c88db 0x1c0a193c2cd0dba 0x2692237c3f508da 0x2a2223aca7d0582)))) (q (q (q (w 0x28d223bc9df0782 0x1444757448d8a16 0x1234540448f946a 0x117c0b4846f0967) (w 0x1cca237c46308b2 0x248a276c60d0c26 0x17ac2e3451386da 0xbfc7208ddc8a7b)) (q (w 0x17122cfc0e51532 0x28d22f3c5c700ae 0x7c44d245e98a22 0xc7a312c0e1060a) (w 0x2d440e46598232 0x39454c814305fe 0x18961f983f10c4a 0xca4166881f0619))) (q (q (w 0x1764078811513be 0xb040328a7d028e 0x1b341f98397134a 0x270c360846f14e2) (w 0x144c177466f8c4a 0x3c40a180bf019e 0x225c3f887e5061a 0xb342768a850dee)) (q (w 0x176436086cd0652 0x42c1ed451394e2 0xb0453e851313be 0xfc41fa83f3072e) (w 0x207431289c308de 0x2ac0a443db8cde 0xf6c4d24513828e 0x189611b89a487b7))))) (q (q (q (q (w 0x144c40e810f1b8d 0x9541838625028e 0x2a0438183f304b2 0x2072312c3f507b6) (w 0x277a337c10b022a 0xf6c5408625165e 0x1ac6e143db87ea 0xfcc1ed89a50c4b)) (q (w 0x19d62ec847487b7 0x2da234cc7071571 0xf6c24747898c82 0x123e22c845f08c6) (w 0xa8c3c48b671511 0x11bc53883f5072e 0x11da3c6c48f1502 0x11d223bc6db0da6))) (q (q (w 0x11bc53884770f1a 0xfd41f884ed150a 0x1e342e984748f1b 0xc9a23ac46f14e2) (w 0x291c38386411d7a 0x1b7c37189c31512 0x16ac37e89df161e 0xb042fd80c714fa)) (q (w 0x1844306825904aa 0x118c1ed8eaf072e 0x29c423b845908be 0xfc42768a8508de) (w 0x2a0423a8a6507ea 0x1cca063c9a5091e 0x1b0454289c30706 0xc9e30686130d7a)))) (q (q (q (w 0xe0e287859f11f5 0x144c0a381171039 0x270c1c1816887b7 0x116436686f70d82) (w 0x103a1f8c46308be 0x103e3718e65099a 0x2ca2237cd5f0b7d 0x1b7c3ac44758c3e)) (q (w 0x38c1ed44778ed6 0x10b44b743db8292 0x13b62828a34891f 0x11dc25946fd948e) (w 0x117c0b486130c1e 0x11de063845908c6 0x51a312c6250cdd 0x277c31283190456))) (q (q (w 0x295a115c6f70652 0x224c43e8af70982 0xfe462589c30456 0x184c15183270e66) (w 0x1f9c063860d04aa 0x1164231845f057e 0x19d454286410da6 0x2a244d282c114fa)) (q (w 0xc9e2f488fb08ee 0x189418c8ab5028d 0xca41c189c287f3 0x2d641f883f913be) (w 0x5a42608af710f6 0x23ec19383fb07fe 0x31c15186750bd2 0x118c22f82bf0fce))))))) (q (q (q (q (q (q (w 0x11dc544864108b2 0xc9e4d282c114fa 0x5a41c1c4ff1469 0xfc6231845f08b2) (w 0x189659583f9948e 0xc9c540866f8ee2 0xce43e84327950a 0x214706845104c6)) (q (w 0x215c28b86210b36 0x3714140869f155e 0x1e2430b887910ee 0x19ec2c586c31132) (w 0x17ec25f8d2f187a 0x11643818a350ba2 0x285c301846308be 0x19d638386410da6))) (q (q (w 0x28d43c6c50b14ad 0x19d43d4ca810f37 0x117c15f87e70546 0x29f4193845908c6) (w 0x11dc54489a50582 0x2d6411589c28ceb 0x12fc57b887b0b3e 0x28d432086d30546)) (q (w 0x117c15f87e7018e 0xb0453e845908c6 0xfec23b8a89134a 0x330a115c67507fe) (w 0x185c532859f8bf6 0x155c2bf8d4f1b8a 0x2a040b484c1187a 0xafc3f382a30456)))) (q (q (q (w 0x1b4c22c846308be 0x29f423b8a890c82 0x8ae19389a50582 0x270a23bc5db1469) (w 0x8aa2bfc6c5044e 0x15fc1608a7d08ee 0x28d2115c9a5064e 0x3abc0b483278a1a)) (q (w 0x117c22c822b08ef 0x3974491422b88c6 0x78c2d5457f950a 0x117c22c84768ceb) (w 0x1b9c6e6447788c6 0x1ede08481428f57 0x2a023dec45f087d 0xfec3c6c6ff0f1a))) (q (q (w 0x29c43de8a350dda 0x1a1474947bf8456 0x19c08c821d058e 0x5240a1840500d6) (w 0x117c12a860f049e 0x29c423b80c70c22 0xffc3c640c78456 0x31c0868416858f)) (q (w 0x11dc4be87bf0286 0x1ef43768a35058e 0x105a063c22b14e2 0x31c1ed802501a6) (w 0x1bb423b897d058e 0x8ac53887bd146a 0x31c21e83f8818f 0x872063c22b14e2))))) (q (q (q (q (w 0x13e4116811900a6 0x1bb426685cf0b8a 0x95430783f1148e 0x8ac53884770c22) (w 0x14c62c40c7818e 0x434069814480a7 0x8ae5ac86f6843b 0x184430785f5173d)) (q (w 0x2552163c7a90dc2 0x1ea416382c50be2 0x184412a860f049e 0x4640a342c7818e) (w 0x299458785aa87e3 0x1844306825904aa 0x11de5b184f687f3 0x15fa2f8c1110631))) (q (q (w 0x184c1a9836106c6 0x15dc3b0457f8c1a 0xcb4747478d9512 0xe8c3c689468f53) (w 0x183c30983970742 0x3a3c3748a888f1b 0x31c4fc82a30f1a 0x1ac2158c7a8f1b)) (q (w 0x11662768a4708b2 0x1164276c5e911f5 0x394711881c88b3 0x7c437e87bd843a) (w 0x11642f488fb047a 0xc621fcc3f90b26 0x1e344ef84598232 0x27e415183e7072e)))) (q (q (q (w 0x177451a45e9818e 0x20042f484ec8f1b 0x15fc3c686f7112e 0x1b041638a710d9a) (w 0x27e41fc89c30662 0x2a021fcc6fd018e 0xc62276c3f91a02 0xd7c3e845e9824a)) (q (w 0x174c3c446fd86aa 0x1cb40bd83928f13 0x2b8c118814905fe 0x964127884d01ca) (w 0x1ab43558703018e 0x15940a742318e02 0x180c38386c501ee 0x53e1668325142e))) (q (q (w 0x29f452b864102cd 0x2abc0a78a850ede 0x3f40828acf1696 0xf9c69c87f70ff2) (w 0x8c44e183250afe 0x2c9c52389df0746 0x29c44fc82a31986 0x3f638180c7058e)) (q (w 0xbf418080dd0725 0x13b407e8a88820b 0x295a07ec3f91502 0x291c07e88fb0a06) (w 0xfe454087010dc6 0x3e42bf8d3881fb 0x31c4fc83250546 0x53e59389de81f3)))))) (q (q (q (q (q (w 0x117c08881190af5 0x3f44d2416788c6 0x8c630b8a8481fb 0xfe62468b671501) (w 0x17ec3b1823114c9 0xfac1b489228463 0x22041ed8801038e 0x143433e8a4711f6)) (q (w 0x28d454284bb09fe 0x27e415187630462 0x8dc1648a7d0ba2 0x31c1278685058a) (w 0x1afc37b43db84aa 0xfe41ed84b2891b 0x38f440e43db81fa 0x248c276c5131c16))) (q (q (w 0x6ac0da88fb128e 0x15ee4fc819d0372 0x71c162823709d9 0x3f41fc86850592) (w 0x13b61278255018e 0x1bac18c81670ec1 0x13b44a383a113be 0xe5c4fc860f0c26)) (q (w 0xb1411b857b07b6 0x1a1412782550592 0x59e06380fd07f2 0x59e0b3832711f5) (w 0x2a142a6853717dd 0x1be43b182310ec2 0x184c51a84bb0966 0x29f42e882a30c1e)))) (q (q (q (w 0x8dc2bd83db072e 0x93c12a82c9058a 0x31c07e83f90d0a 0x16ba0b3c1671246) (w 0x59c52b42378852 0x20042c183ec82cf 0x295c0aa81531102 0x27e451a85d10546)) (q (w 0x17f453e8641018e 0x59c54480fd134a 0x277a127c2c714e2 0xea41d189470bd2) (w 0x27e412783db872e 0x93e0b38a89018e 0x215c43b815514ad 0x1b4c2e882a31aca))) (q (q (w 0x17ec532858b146a 0x26942fe8a7d0c82 0x29c40b38a8901fa 0x2d8c27e43f9858e) (w 0x44c27a44ed824a 0x13b44ef832b11f6 0x215c4a3896f085a 0x54c43b854d0abe)) (q (w 0x93c1ed8a5702aa 0x19041fc8a470dc6 0x17f45328a3514fa 0x27e415189a50bf6) (w 0x2a2407e85d1018e 0x12cc1638a7102ce 0x1ab417e40fd94ae 0x13e46f1814082cf))))) (q (q (q (q (w 0xfe602b8e6a849f 0x2ca2276c0570881 0x213447d457f8c8a 0x1c043718a470a06) (w 0x8b43cd8a8114ae 0x2a22112c0fd044a 0xd8c1d18a85161a 0x18341f783ed06a6)) (q (w 0xc943cd8a810546 0x2a222f4c0c713f2 0x1fdc5558b951a02 0x8b43cd8a810406) (w 0x31c4fc832501fa 0x31e11289c3059a 0x31c2f4819d00a5 0xb1c12a83070446))) (q (q (w 0x53c11289c301fa 0x1e6c54080fd045a 0x2a2407c8a46818f 0x2c9c36f86e313be) (w 0x8b43cd8a810e02 0x23ec11289c301fa 0x1c82063c9a5018e 0xe0c52340f98e0e)) (q (w 0xb9207eca571986 0xb34177830d014e 0x2f6c0428207064a 0x1c1c36283631782) (w 0x2abc45b87e50fe2 0x53e1d18699115e 0x3f2112c52d189d 0x17ec4d2422d88da)))) (q (q (q (w 0x10ac26c425594ca 0x29f42fe89a4858f 0x12ec51a446d81fa 0x153420745e99c4e) (w 0x117c51a84bb1c4e 0x1c1c53880fd0ba2 0x5cc491460d8c2e 0x18363068a468c1f)) (q (w 0x3f42e885570bd1 0x1dd453e86170e0e 0x29f4306876b1512 0x1bfc3b587751512) (w 0x19bc542822d14e2 0x12bc704422d94ae 0x19e434c856104ba 0x22cc3108e350cee))) (q (q (w 0x215c42e869f10ee 0x190451a8d7b10b2 0x291c2c5846d0c2e 0x1b8c5448a7113be) (w 0x1b2436f86e10dca 0x285c30186c3045a 0x19bc54280fd0ba2 0x3312116c0fd04aa)) (q (w 0x22cc042867907c2 0x215c42e8aaf10ee 0x1c1c320861710b2 0x2344036857a84ab) (w 0x152a1f0c9f90376 0x11b626c84dd01be 0x8e4222869517fd 0x1b42cc871f03c6)))))))) (q (q (q (q (q (q (q (w 0x1a7c5578cd510ae 0xaac41e883b11a2 0x162c0638bef0b12 0x183a063c6c30976) (w 0x1534063852b0a6e 0xc9c47d83e1081e 0x295c5428383148e 0x174422f89510462)) (q (w 0x17d4538822d13f2 0x29f451a85fb14ca 0x3f44d286250bfa 0x2043de82e0818f) (w 0x26d471f804d000e 0x1aec2be811309f2 0x23ec266840f1cf2 0x295c27f8a470a1a))) (q (q (w 0x118c22f82590c26 0x28d42fa822d0c22 0x3f44d286250df2 0x110c33b4081818e) (w 0x22cc34f887d0b32 0x80c1ed8699115e 0x25bc6bd8c8f148e 0x2a14361861704aa)) (q (w 0x2a2436986410102 0x28d453e858b018e 0x17ec2fe8a7114ca 0x3f42e889a50bea) (w 0x50a040c22d13f2 0x186459440c781be 0x1840a340fd8c36 0x8c620e8c68845b)))) (q (q (q (w 0x11020a7c6d3029d 0x30c079425980a2 0x156c32587408187 0xc9e1ce8d4681e7) (w 0xe0e38485170e3d 0xf6e385835b0e41 0x30da1f0c25f1651 0x2b7c55044438e0e)) (q (w 0x394222fc6bd0d96 0x1f1c3e044638372 0x1c7c23586768af7 0x21f44468aaf0c3a) (w 0x15ec105446b9126 0xe9c1ce87ce8af7 0x166662f8cc4874f 0x6c41f445e98c82))) (q (q (w 0x18363768c1c8c07 0x30dc307c69d0b71 0xa242dc46118c82 0x20425942898502) (w 0x143d0408194ae 0x7240634005820e 0x12ce16f8c10820f 0x29ea309c6230e41)) (q (w 0xaac33e46218cee 0x192e0fd88208c4b 0xc7c37786eb14f1 0xdc412387f48cdf) (w 0xd7c0f282ea848f 0xd9e1b3861286e3 0x184e4eb8cbb1281 0x96a342c21b0b95))))) (q (q (q (q (w 0xc7c1db83bd03ba 0x33fa3c6c081063a 0x1634441479b8e1e 0x189e23986268b1b) (w 0x2660b6816b0131 0xc6a3d0c77313e1 0x27c23dec1df03ba 0xb3c44147bf8ece)) (q (w 0x163c328853c8f87 0x19042c6453d8dce 0x184c479458d8e7a 0x1cf635785a88c27) (w 0x1f162c785eb0b51 0x96a1ddc0810775 0x204046425b8102 0xee604083b8811b))) (q (q (w 0x22223ecc0811759 0x20445047df8102 0xdee040837a8fcf 0xdda3f9c08117d9) (w 0x20461f43778102 0x200e0408b488feb 0x32b2402c081169d 0x2045d748158102)) (q (w 0x206e0408bc2902f 0x281240ec0811935 0x204006481f8102 0x4e0408012801b) (w 0x35ba00bc081002d 0x20465b48238102 0x20a60408d6a904f 0xaf2416c0811b31)))) (q (q (q (w 0x20465042bd8102 0x20fe0408eb29063 0x1082157c081055d 0x20410444218102) (w 0x1c2c16988828103 0x218e57588f28413 0x297a433c1c91235 0x2212309c9bb0c26)) (q (w 0x48418c4871801a 0x241465d892a90eb 0xe7c3e7487b921e 0x2ca41d5856c9113) (w 0x4c43643ab9c12 0x85a2b6c00d002e 0x21c210bc1f30bf2 0x16aa438c0170026))) (q (q (w 0x22662fc81ef0c5a 0x228600680171041 0x2c5245fc2af080d 0xf4c12d48d1838a) (w 0x1ab416c8a2491af 0x248e1b1872691f7 0xf9a4a3c6a105d9 0x255617682e504ba)) (q (w 0x256e1aa835f0f9d 0x1c8a4afc3691215 0x76c1804947928e 0x162c2ce497d83be) (w 0x1b9c1e98df88b3b 0x26965aa891a932f 0x270e0de81c31175 0x270c48281c71179)))))) (q (q (q (q (q (w 0x20141bd8b369387 0x84c5b249df879e 0x33c06d887e93d3 0x199c22e816093f3) (w 0xf1c12d4161853e 0x4c00c429f879a 0x21ca1e6c00d002e 0x281646d80d501ce)) (q (w 0x22824f4c2d713d1 0xedc12d48a18026 0x82e140820a876f 0xee243ac21310e9) (w 0x285e6528409056e 0x8e21dbc3bd076d 0xabc50cc20f00ca 0x8fc2fc8200944b))) (q (q (w 0x48443f4a358472 0x1a746624a478236 0x99e13382ec94af 0x1cf2532c6490cf1) (w 0x1cf66e785f90c52 0x80c10a85b914dd 0x172a538c6090c0e 0x31342e34a139426)) (q (w 0x2a061e7883e94fb 0xb5c5fa878d1035 0xb5c6da87f28f1b 0x1ee03d817c8fe7) (w 0x212542c76315dd 0x19542e344fb89f6 0x96c3c1815a8cab 0x2a2632d868882b7)))) (q (q (q (w 0x317a559c06319f9 0x2fac60d4ab58c82 0x2bae03288449573 0x2bbe03580651071) (w 0x2bde06e837b0609 0x3a5a586c8011101 0x1dbc3814b0f90ee 0xb640f5825a962b)) (q (w 0x2aca59bc2ff060a 0x8142dc4ab38572 0x187423a4b498c8a 0x2d3e58683ec88eb) (w 0x1d0a238c69d08e1 0x198c3b04b55850a 0x2d9664980308cc7 0x29925b3c6df1b3d))) (q (q (w 0x1f944aa4a65854a 0x1aa42d649559002 0x43c084884496d3 0x2e767168c8e972b) (w 0x88a5cfc385082d 0x90411e8bad851e 0x2f0e3c18c86975f 0x2f1e5e58ad11cc5)) (q (w 0x276a5edc10b063d 0x30ba5efc6d90dba 0x17d45394beb87a2 0xddc2044bed8bfa) (w 0x17ec38143778392 0x30464558e0e97ff 0xfb260ec4c10cf5 0xf9a617c1bb0556))))) (q (q (q (q (w 0x6ec1f747958f2a 0xb341928e94987f 0x312e1558dfe988b 0x22fa444c3991111) (w 0x285c1c383790772 0xea470748bf838a 0x31661558c8c942f 0xeea634c8770ced)) (q (w 0x321e3ad86358c6a 0x1c443ac84a71681 0x2d0614d83188eb3 0x11c2646c6d91ac9) (w 0x1d1c3a286490c8e 0x178454544718f36 0xabc11f479b94d2 0x197c3d542af96ae))) (q (q (w 0x29642ef8a508f57 0x215c567861096af 0x5c4038806e9937 0x1c614a81d080df) (w 0x1eaa0b8ca7d0b95 0xa5640a83870776 0x5c0068013105d 0x29f61948e808f57)) (q (w 0xfa318c63104b5 0x2c4c5fd403f8dde 0xe8c5bc83e917f7 0x32960d6891a9943) (w 0x235a656cacf1a79 0x2b3c58843cb8796 0x2f563338bd491af 0x51a62ecc5d1c69)))) (q (q (q (w 0x15243984cb78222 0x1f4c1d345498c66 0x2f563ac8bd4874f 0x256a1c8c3410721) (w 0x197c0e8495b854a 0x15fe321857e9993 0x2f4a66ac02f0b59 0xb5c7644bfb97f6)) (q (w 0x158636a856099fb 0x2f220cdc6dd0335 0x1b5c6224bc98d7a 0x29f63608a7c988b) (w 0x35ea67fc6ef1a99 0xc943524d178db2 0x1e2636987888d4b 0x1a6212ac5d304a9))) (q (q (w 0x1bac21046998da6 0x11de37884768843 0x3ca610c6c51841 0xdec0ad40f38da6) (w 0x348e3628db882b7 0x306a491c6c51245 0x1b6c5a44c1b8d86 0x2cde6c08b369693)) (q (w 0x2dca255c6c50955 0xcbc2314b73860e 0x23ee16b88fa88c7 0x3f223ac60508e9) (w 0x1b4c64d40fd8c0a 0x15fe303857e9937 0x36b240dc97d1035 0x81468f4d398d82))))))) (q (q (q (q (q (q (w 0x184636986109a3f 0x163262ec5d318b9 0x1ae426d458d8e7e 0xe3c075854705fe) (w 0x345e2eb8d168e7f 0x347a0dfc1bf1565 0x1b847234ab38db6 0x34f65928c8e9a3f)) (q (w 0x1cd439c87150c61 0x1c562b38a168c63 0x16f2563cac70fd6 0x1fa442c830909d6) (w 0xc9456343098db2 0x1acc1914ac78746 0x2fec1f44d4d8d4e 0x616151818497f7))) (q (q (w 0x357e0da81b911b5 0x15e62bc83d30cc5 0x512331c0670281 0xa943e84d6591da) (w 0x205c59b4d6b8552 0x1aa435b831c966f 0x35ee1d189909adf 0x28c26c0c1211089)) (q (w 0x29826c7c5e30baa 0x363e6c78a2f0bba 0x916122835505c9 0x28c26ccc0f11889) (w 0xb426cfca370bb2 0x1b1c1b882eb03ce 0x14fc2a188a085a3 0x35c2688b4686e3)))) (q (q (q (w 0xa5614a8ae09b5b 0xc7a6dac02f09c1 0x96a6dcc1df03ba 0x256c1f64dc38432) (w 0x2b5c0c9495b87d2 0x14fc2a1890895af 0xa46148825a9b8f 0x1f3a6e6c48309b1)) (q (w 0x11e26eec35706ca 0x11e630c841f096a 0x2fea25ac50511dd 0xb3c1774df98752) (w 0x329e2848ca69bff 0x380628385031459 0x23ba702c5071459 0x3804709c8f309fe))) (q (q (w 0x4c00b84149c2b 0x10a4212846588ca 0x261e16689869c2f 0x23ac3c0879f0199) (w 0x269c15588c0819b 0x34c071887e8f3f 0x641b08a7c9c47 0x22404f4e4790d2)) (q (w 0x39461b0844c8113 0x1c0a3efc3b70fbd 0x133c26c4cf999f2 0x1ae418d4e6b8a7e) (w 0x9341ee4e8f8d56 0xeec0404e958492 0x9341ea4081870e 0x9bc71a4e9d8492))))) (q (q (q (q (w 0x1cf43898e1684df 0xaf4544473d9b9e 0x18c2544c379102a 0x150c0b44631902a) (w 0x142425a4ea18a7e 0x3a962828a3c896b 0x367a755ce2309b5 0x2ac0774d9f9d62)) (q (w 0x26642ed89a09d63 0x176c4fa4eb3934e 0x8fa75bc9fb13da 0xad440a4ebb8586) (w 0x39262808e489d7b 0xb1219bc3371651 0x10d456e42c584da 0x34c454344358c86))) (q (q (w 0x3afe033882e9a63 0x3b1649581a3129d 0x245627089150289 0x221a742c7731d09) (w 0x440ed81dd0126 0x1882049c0150016 0x1f1a310c6050c0e 0x1abc2e74ec98732)) (q (w 0x360608d8d809d97 0x3b3623f847b0b51 0x27b2767c5e31239 0x16a2769c9f50bba) (w 0x385c00680130836 0x226c4ac849f002e 0xb043b98e850d0e 0x177451e49598c52)))) (q (q (q (w 0x17744774ed594f2 0x37c26d4ed791ee 0x3060608ddc9db3 0x5da6eec7b31205) (w 0x139c707417786c2 0x3b44394edd92de 0x2bae0698aea9dbf 0x3b7642b8acf1db9)) (q (w 0x215c5678a571919 0xb3c1224a578c82 0x29442f18a2c848b 0x1cdc66b8302991b) (w 0x3b8605380cc99af 0x27f211bc1fb046d 0x296a771c76f0ee6 0x6d45e84b05960a))) (q (q (w 0x1cb426d4ee586c2 0x39438086ab1636 0x6d40dd88ba9637 0x3b9e28188ee9177) (w 0x2d842384ee989fe 0x31cc1c48ce288e3 0x39418282ff0d72 0x1ae46fe8c8096c3)) (q (w 0xe343968ae309c2 0x26b2571c0e516c2 0x120c66b4ce39af6 0x138435886b91cba) (w 0x151c075838f19de 0x2b8e5718b1a871f 0x52454c8029105d 0x1c3c1d6874499af)))))) (q (q (q (q (q (w 0x170c2518666875b 0x1ac46a684fd0536 0x33be375875b0eba 0x2bdc1588c230471) (w 0x71c005807303e2 0x12ec3104c2380da 0x142c52a462194f6 0x744d14d4d9466)) (q (w 0x1434519401d94de 0x29fa6feca551af7 0x764ee8d4d003a 0x13e472ec4ed0631) (w 0x133437f81af0e9a 0x4642d986f103b2 0x29fc2858a329dd7 0x29146bd88f91dd6))) (q (q (w 0x7600e8a8713ba 0x2952447c88f0ded 0x1334279401d803a 0x14dc0b989209af7) (w 0x188451949218a56 0x29c464a46218ba2 0x17d453786d3198a 0x1d1a538c5d10c16)) (q (w 0xc6423b83970a9a 0x2b3c53889a288ef 0x29ec310887710ae 0x4647518a55164e) (w 0x128471f89a28c43 0x2c9c27b84f907f2 0x464378831d0d72 0x29bc266814c94e3)))) (q (q (q (w 0x181c30485d119d2 0xe5c10181191986 0x16ea0a6ca71062a 0x170453786d31c5a) (w 0x13d42168b270ba2 0x181c305814d0a9a 0xe5c10181190c12 0x248452a414d94e2)) (q (w 0x11dc4578aaf0e3e 0xc7c16b89c10d8a 0x18143108a83029a 0x46437886070c16) (w 0x5346a68a7e829b 0x194c658414d93ba 0x5346fe88f8862b 0xaf200eca45003a))) (q (q (w 0x1c020a6c40306a2 0x15742c442bd8d52 0x206429880cc8abb 0x11022ddc8eb0f0a) (w 0x182627b84f90aea 0x1b5c1d882051739 0x149e36b85268c43 0x1aea3c2c3611419)) (q (w 0x28aa40cc1df03c2 0x1a7c69649218a22 0x28363658a4e93bb 0x163c2e781dd1b85) (w 0x29c6378829694df 0x337a53dc6b50b9d 0x1c0944a838d4e 0x1c943488726973b))))) (q (q (q (q (w 0x197421c8e888e4b 0x187c30b82e4992b 0xfa458b8eac9963 0x19a266fc3a3172e) (w 0x1c443be4d4d8eaa 0x3afa39cc7390e6e 0x2a6449e88cb0212 0xee26e1c1490286)) (q (w 0x372427b43b9870e 0x372635386b10e0a 0x30026fec6b90711 0xe4a716c1fb18f2) (w 0x13ca0bac175068a 0x13ca71fc6ad0d72 0x62744c4170832 0x34ee29585371a76))) (q (q (w 0x2d6442786970ded 0x1a5472d46978d7e 0x1afc5f987210d3e 0x337234bc6971146) (w 0x2c6417f4b59896e 0x3376171835306d2 0x26adcd5b0fed 0x14dc63a4e5b86c2)) (q (w 0x3afe1b180009d5b 0x21c25c6c2a31719 0x16a2775c5730ade 0x7f62fb85ad03fa) (w 0x76c0ef824b0209 0x1b4164410584ae 0x44125823b175e 0x92e12881dd03b6)))) (q (q (q (w 0x22044b88801187d 0xd8c19282ab1d2e 0x2b4c0a342518bc2 0xf9c1f783a1033a) (w 0xa8c33c88811002 0x944443809300da 0xc9427185e10c2e 0x44005889110d2)) (q (w 0x25d2128c363002a 0x208437182511436 0x262400a80110016 0x2d9c410425192a2) (w 0x2c12888490593 0xb22128c0150022 0xb26008800b002a 0x1e541d08825125d))) (q (q (w 0xd8c19289710976 0x24a3cac6170bb6 0x25d2049c2a30556 0x16cc3ca824b0bf6) (w 0xb244c089530126 0x221444888691312 0x20cc4178951020a 0x92e008800b002a)) (q (w 0x92c4bc85f50b8d 0x2214128863f12a6 0x7840ee8951020a 0x2c41786e31066) (w 0x21a2125c0150022 0x44005801518c6 0x21242fe882084a3 0x440058015029e))))))))) (q (q (q (q (q (q (q (q (w 0x17d441042c992c6 0x5416485f592f2 0x255a164c0110016 0x1c7466182c9020a) (w 0x4400580151066 0x416128824b131a 0x76e0ed81df1901 0x540efc5fb1041)) (q (w 0x123a164c0110016 0x2b4c43b84f510ae 0x54c5c181550a9a 0x16cc32086010126) (w 0x17444c0882f09c6 0x4400580151056 0x1c044b882c90bea 0x26341d186e31bea))) (q (q (w 0x440ed8885064a 0x262412880150016 0x54419824b020a 0x25c2049c0110016) (w 0x24c4b6896909fe 0x25c2049c8e1130a 0x44005882f0a16 0x2b7c3a14105802a)) (q (w 0x54e35e87070d96 0x7840ee80111425 0x776574856a83b7 0x786270852b0e49) (w 0x4640ec8e0309f1 0x782125c4cd0de2 0x10aa0f0c41d0b2e 0x41404942518712)))) (q (q (q (w 0x81c21985be8127 0x148c20742c98db6 0x20646f7871b08ba 0x13fc43284cd0dc6) (w 0x95c008800b002a 0x24c2d9897112d2 0x24c08289851bca 0x165e2858a208ad7)) (q (w 0x25e22facb4f02a9 0xb1a3cac56b18d6 0x379438d84570a3e 0xca456242c79032) (w 0x1e546f782c69033 0x261443286e3099a 0x143428584ff0126 0x95c008800b002a))) (q (q (w 0x36ac2db425792d2 0x14b46c842c78b72 0x1c1c27d86788b73 0x13ee30b85d30c82) (w 0x20ba12bc25712e1 0x5400587958a22 0x1fa005c0930022 0x1bb4436407f80da)) (q (w 0x17643208152910f 0x1af42ec822a91c3 0x288443688b1065a 0x1b8c3768aa110d2) (w 0x13e2115c6c90de2 0x258e12b8419082e 0x19040a98e791071 0x21b4422832d0bb2))))) (q (q (q (q (w 0x1bb437488691442 0x2b4c4b186f10dc6 0x6ac0da8eaf079a 0x116c23081690372) (w 0xf36271825708aa 0x1ba443483a31089 0x345449d49698de2 0x21141d183a910d2)) (q (w 0x25a412b8419082e 0x15dc27e4975879a 0x6ac757893b15a6 0x25d40b484e30372) (w 0x105c23083cd12d2 0x95c20c845508b6 0x13e45978128879b 0x641b0888492eb))) (q (q (w 0x25d24c0ce7918f6 0x1e54484876319ca 0x105c20a898110e6 0xf341f486e90832) (w 0x95c230845508b6 0x26163b18cc092eb 0x37c08c8e471109 0x137475780bf01ca)) (q (w 0x106420a89630a1e 0x115422d81690dd2 0x2caa4c6c25708c2 0x26344848a138ec6) (w 0x11844ba87f91696 0x25d612b845508b6 0xcc47578c7b1109 0x25d44a88a21066a)))) (q (q (q (w 0x115422d841508c2 0x4645b9497584ae 0xcb44c6ceaf10d2 0x116c20b8335009e) (w 0x2b1612b846108aa 0x95c20c8417052d 0xa5c2878872852f 0x115422d81690dd2)) (q (w 0x2e214bc25708c2 0x2214574c2cd06c6 0x13e475780f118f6 0xa5c43486d10a1e) (w 0x106420b8415158a 0x116c0b486e9079a 0x20e412b846108aa 0x14ac603429792ea))) (q (q (w 0x137405f84d917a6 0xd8c1f487f9155e 0xb5c6284ac58d8a 0x31ec0944b4f965e) (w 0x15dc5628885169e 0x105c20a84f309f2 0x20e437483cd0832 0x116c14b890912ea)) (q (w 0x25d612b845508c2 0xcbc192898d009d 0x221420c8b4e931b 0x242420b8975131a) (w 0x1154230845b052e 0x31ec757429784ae 0xa5c434832b158b 0x10544ba898d110a)))))) (q (q (q (q (q (w 0x118422a845b082e 0x15dc744429784ae 0x26361d0893b12eb 0x464439850d0f55) (w 0x1ba420c841709f2 0x118422a845b02d2 0x26344344b4f84ae 0xa5c12b86e9169e)) (q (w 0x26362be8e88852f 0x5a25a7c54d1d11 0x11845b9c7ab0a1a 0x2e0e12b845508b6) (w 0x105c27c81130af9 0x2e0c75782970832 0x95c230845b08aa 0x20044c083e8980f))) (q (q (w 0xcb47078981916e 0x21a4510886d1072 0x1bc437186ed0456 0xf3420a854d180e) (w 0x2e0c7578297108a 0x95c230845b08aa 0x301e69f830c8457 0x331444b86a10fe2)) (q (w 0x54c41c8981179e 0x105c20a85d90c82 0x11545c18eaf079a 0x8ac12b846108b6) (w 0xcb414b88450d96 0xf343718908879b 0x1bc4376886910da 0x116c22a822b1d12)))) (q (q (q (w 0x13e2115c25708c2 0x8ac4b483a915a6 0xa5c4228b831d5e 0x115422d841708c2) (w 0x8ae27182570832 0x21a214bce0d1651 0x138c08c8ad30766 0x5a428587aa879b)) (q (w 0x13e43718a2112d3 0x118422d8419082e 0xf361e6825708aa 0x172c2e2829b0cd1) (w 0x26062878a208537 0x21ca5e7c80d058d 0x118422d83cd16e6 0x26321e6c25708aa))) (q (q (w 0x95c22d8461024a 0x105c27c86e30e76 0x263612b86e30832 0x2dce5508def1071) (w 0x34ba61fc2cd1979 0x34ec3808c1b03be 0x20e43838c3f110a 0x22bc3f88aaf1bde)) (q (w 0x2b4c4398b73116e 0x105c20a84f901e2 0x8ac67b84e30832 0x21a436b86e3079a) (w 0x115422d8169131a 0x15f40c0825708c2 0x95c230845b0e76 0x2d3c12b86e31d12))))) (q (q (q (q (w 0x2b120efc2570dc6 0x28844c6c1690a1e 0x105422d845503be 0x21b2562c25708c2) (w 0x19ac2e885d90536 0x95c22d84170836 0x288439d85d9110e 0x2634442429b83be)) (q (w 0x301a443c6f70d82 0x383c3a1854d0d42 0x225c44587f1159e 0x21a44368641110e) (w 0x105c20a86f10dda 0x95c22a846108b6 0x77c51086cb079a 0x4944b1498d8536))) (q (q (w 0x173c1018bbd10d2 0x1d1c442886d0c7e 0x1fc45678ac51c1e 0x221c44b888b0afa) (w 0x105c20a841b0a9a 0x1cec22a846108b6 0x288414d898d0d96 0x13cc12b83cd03be)) (q (w 0x95c20c8417131a 0xf3653888688537 0x221419983291d5e 0x77c510829b158a) (w 0x115422d841708c2 0x33da0efc2570832 0x118422d822b1bae 0x2114374825708aa)))) (q (q (q (w 0x116c4b441df83be 0x8ae12b846108aa 0x77e0ef829b9442 0x5a2436c2d71b29) (w 0x116c0ef8d4f09fe 0x20bc12b846108aa 0x1aec2948016910f 0x32124b1c58f0872)) (q (w 0x134460f496985ae 0x84c11c498d8f1e 0x11d41b7872094e3 0x102c20d4ac58fa2) (w 0x1aa427b8e5f021a 0x384432440b8d6a 0x4544f44b4f81a2 0x42c08a886493d3))) (q (q (w 0x339c032886496e7 0x7c40f982fb028a 0x13c0f88b731b7e 0x26e416b833511e2) (w 0x320419689d50662 0x26e416b833511e2 0xcd619689d50662 0x301e033806110c9)) (q (w 0x307e032806b10c9 0x30fe1c48d3509b9 0x2abc4a34c51860a 0x374c37d49479696) (w 0x2b0c35586b10906 0x28f237dc4db09c2 0x318e52f8ac389fe 0x32163968e87149e))))))) (q (q (q (q (q (q (w 0x1aac2a1842b18e5 0x2d8464286ff0df6 0x1bee6ce81f303e2 0x2c6c73985a515c5) (w 0x31ca37dc6fb19f2 0x1c04355825184a2 0x1bfc1fe877a95c7 0x2d840a482510d56)) (q (w 0x7c457185fd046a 0x1ecc37d89ad03e6 0x13fc52746fb9396 0x28f42868a5e8f67) (w 0x1bec58dc90315c7 0x360418f46fb9526 0xc5621c831496c3 0x16a2642c0331b69))) (q (q (w 0x15c43d84cbd8c56 0x1b141b18bd099cb 0x51c575814299ef 0x2b0c17a4aeb972a) (w 0x1dec68ac6ff1587 0x34be52f871d07be 0x2af4166832519ed 0x6ac6978e4513ce)) (q (w 0x24aa697ca5f129e 0xbd473b81031ca2 0x34d619282cd0d56 0x3b944958e790f65) (w 0x28f42fd8a6d0d8e 0x1b6c1928d350e02 0x29e44f38abd059a 0x1eca69ac94f00b6)))) (q (q (q (w 0x38c7684d3b8232 0x8a469d81450632 0x34d45938a3d0bf6 0x78c1ef8d2f152a) (w 0x237a697ca5f05c6 0x2c9c51e82291a76 0xdb44954d35965e 0x34ee05f80df05e6)) (q (w 0x1ece61f84cd0f65 0x9c463b4d3f947a 0x4dc1008249049a 0x17ec1198d3f01c6) (w 0x318c17a41379a6a 0x4de52f81370e02 0x34ec29b8b070fc5 0x330c57c8ded0d8a))) (q (q (w 0x9ba631ca930e06 0x100c57c8d3b0c2e 0x924126827107ba 0x8cc53682010d8e) (w 0x23642608c630bf6 0x24ac0ce81cb01c6 0x4dc0838147028a 0x78c69a89e7059a)) (q (w 0x297c02d8a7905c6 0x2a4c4d68d2f1402 0x34bc5008ec7151e 0x1c0209bc9ad1526) (w 0x9be11a82339586 0x2a4c4d68a5f026e 0x13740198b94826f 0x55c0b743dd828a))))) (q (q (q (q (w 0x2fc43d785371702 0xb3415582a71112 0xfa41f787e30f26 0xc941758b4b0ff2) (w 0x36cc0cd415786c2 0x22ec1f781570546 0x2aac3fc8e0b11b2 0xd8417587db1696)) (q (w 0x24ac1e18a01064a 0x38c42280df172a 0xbd41ee80bf01a6 0x2c9c38089e70d56) (w 0x9bc0c081e3150e 0xe5c28c415794be 0x66e5b085f10596 0x279c1928b51163d))) (q (q (w 0x280415583610336 0x382c1e1819d11b2 0x21145ca8aeb1256 0x2fc06980e301be) (w 0x28f453686c70f66 0x17ec11486f9151e 0x9bc0f181570bfa 0x297c09b8d1514be)) (q (w 0x28f209bc9ad1526 0x66e48181578a1a 0x21209bc1371635 0x229417680858d42) (w 0x38d442a88510fca 0x1bea114c6c50c2e 0xbc26e4137826e 0x297a137c4cd0066)))) (q (q (q (w 0x361412142a789fe 0x17e44ac43dd8d92 0x17c62858a3c8a33 0x385a09bca5f026e) (w 0x33c427c851d0942 0x13ca37dc6ed099a 0x1e4e37685c5094e 0x1ebe2a285410019)) (q (w 0x5f23d9c5f114bd 0x58a3f1c0ab0166 0x187c39241638a42 0xbc0ea436f86de) (w 0xda40d883ee805f 0x229404282f29113 0x38d442a88510fca 0x8ca042c6170d8a))) (q (q (w 0x2a4a119c9ad0bfa 0x136a119c2330be2 0x39dc54a49598a82 0x2a1e1b183611256) (w 0xc940d680c917a5 0x12543a14ac3859a 0x10456785bb01ee 0x14e43fb801f018a)) (q (w 0xfa467b8bd30172 0xb341928b791ace 0xe8c56186d70e0e 0x29722ddc3690d8a) (w 0x16c4d54ac392a2 0x18ac2fc868c95d7 0x2d4608684f89637 0x2d86229845d0a95)))))) (q (q (q (q (q (w 0x21c25c0c5031371 0x2e5628e849d08fa 0x14ac29b8b1909b5 0x13ec63e878897e3) (w 0x1c8456886988f13 0x10242038353072e 0x1b0c30b87890546 0x2ecc07b44098e0e)) (q (w 0x176c4db478996d6 0x318e02d898e9767 0x306a5cbc3a9172d 0x2a8e3838aa315a2) (w 0x26e463bc6e31af5 0x45c086888498fb 0x95612a896e9a2b 0x2b5443c869d1b0d))) (q (q (w 0x34be30b86c30cee 0x60a560cac10b11 0x13fc4db41839872 0xde1d180369a6b) (w 0x2e269dc9511391 0x44c4994d3f8596 0x15443868c369a9f 0x1546405880d0f9a)) (q (w 0x33aa3e5cbcf0f95 0x14344db480d8bfa 0x157c6a78eb8979f 0x38e468a4ceb8a9a) (w 0x1624216852b09f2 0x22d442d884312de 0x6d46758e0f1162 0x39e42fd890d137a)))) (q (q (q (w 0x13345e788e50e02 0x271425d8d3b1396 0x37bc4d889b7101a 0x272469a89b90dc6) (w 0x49443a8608901b 0xe8c1d489af1266 0x37bc4d8880d072e 0x34ec4e589c9099a)) (q (w 0x16cc69a89b90dc6 0x48c08e8e88901b 0x16c4df487599e2 0x1c077480d901a) (w 0x1fc442d86a281df 0x26ec406898e8d47 0x272615b8200901b 0x2572675c6171c4d))) (q (q (w 0x174c6964d3b887a 0x36066f289c69a9f 0xdde0e48ccb06ed 0x1d0c45b86a31161) (w 0x1dd463646a38dae 0x31ac5d989be98db 0x17844db4bb3938e 0xb1a5d9cbb3137a)) (q (w 0x215c56785518aa2 0x361669a89b89997 0x24cc71c811d08b5 0x133473284f7081e) (w 0x15342af852b0dc6 0x13fc7138ad51372 0x26fc51489b70976 0x26f4361861700b6))))) (q (q (q (q (w 0x36044e5870712ae 0x19ac4c789c7101a 0x1b8c6c249579766 0x271c4ab85fb0e02) (w 0x3b1c4e24957931e 0x26ec4e3898f12ae 0x26ec28589b692af 0x13dc29186ba9453)) (q (w 0x1aea057c0ab015e 0x137428f86fb016a 0x1bb426680af09b6 0x1bb418a40af8b1e) (w 0x385c31587c4816b 0x2be00480ae862b 0x110237dceeb1595 0x26ea3e2cdb71d36))) (q (q (w 0x1bc40ca4bb38a16 0x36063768d7a832b 0x5226c2c76d1c9d 0x157c5a14d878396) (w 0x2aee55d8aa69687 0x1b7c3ab867f098d 0x271c22e851f19a2 0x19fe5ca847d1452)) (q (w 0x3b0a668c3a31ae9 0x1c7c5b687c708ea 0x1b4c24b828b1a42 0x61c55087470d1e) (w 0x20ec3dd8aaf159e 0xea42c48847107a 0x2daa0c3c7070abe 0x26bc5fb8cdf0a82)))) (q (q (q (w 0x3c40c38933024a 0x27044d986e30f62 0x14545ca852b095a 0x271c406867f1396) (w 0x255c4d889bb0372 0xa2e4dd8b811452 0x20347318b2f135d 0x24ca24bc83b159e)) (q (w 0x1ec40788113030e 0x20344e089b30dc6 0x125c2c441878a2a 0x23940c389b90aae) (w 0x1b8c08987b0830f 0x6d42a0890c892f 0x19fc4e5828b030e 0x26ec5ca852b095a))) (q (q (w 0x28a44ab89b1138e 0xa2e69a89ba830f 0x28a44e38b9518fa 0x11f40c388710936) (w 0x11f46bf8c76830f 0x19fe24d8c768a2b 0x61c28a86831985 0x271c5ca828b1372)) (q (w 0x2b3c2cc41879452 0x16da28ac64110ae 0x13045c545998afe 0x1a3e0218db08d07) (w 0x18d637486350eb1 0x321a3acc1130785 0x18d2438c7670dd2 0x10b42db46358ece)))))))) (q (q (q (q (q (q (q (w 0x270655f8cd09367 0x346a55fc4531c85 0x195c2b98b6b8dd2 0x2d62f580b496db) (w 0x272611f89c90479 0xc7a5c0c43d1cb1 0x2e2e37882df023e 0x263a5cac0e31965)) (q (w 0x11925fbcd1500d6 0x2cec61683890a3a 0x704026888501a6 0x1b8c75c8b9509f2) (w 0x2fdc2668a29138e 0x185c4ee887888cb 0x221636185d712e6 0x27144eec7691655))) (q (q (w 0x12f45a189cb110a 0x2d842528c151186 0x4644d781170882 0x318c4df841d0e3a) (w 0x133471c81870a56 0x255c4d881ab101a 0x26f408989331376 0x271c61689b70852)) (q (w 0x2f9a461cd1501c6 0x272c2548b43182a 0x1474775857d0a96 0x6ac4db88c309e6) (w 0xe244dd852b030e 0x1b8c71c89b10e3a 0x13344e38957101a 0x44c4998d1501c6)))) (q (q (q (w 0x61e5d98119135e 0x26da461cb250ced 0x2c645a24187830e 0x27744e5490d921a) (w 0x263a499ca29138e 0x1c9430b89bd1436 0x12ec2c4883d155e 0xda44db8933138a)) (q (w 0x1bec0d583891632 0x1b8c27189cb15ea 0x2fc40c38eb90a9a 0x271c40689bb099a) (w 0x1bee51489571362 0x1c74499c77b1655 0x203437d873b12ae 0x136a4c7ca29138e))) (q (q (w 0x2c6448689b784ca 0x22746568318921b 0x1b0c3c48bcb135e 0x26fc27689bd0da6) (w 0x1c1c3808d450bee 0x24340b28369101a 0x2fc437d873b131e 0x13e40e0854d1376)) (q (w 0x20343718eb91362 0x61c51489c712ae 0x26ea0c3c4cd08ca 0x61e0c388e5179e) (w 0x399475c80ab082d 0x2afc215446598ee 0x1e2614287ce8df7 0x1842007c00f01dd))))) (q (q (q (q (w 0x3e2077ce0f192e 0x10a469940f98d7a 0x20363a683188c23 0x2e9a472c7651b2d) (w 0x1c443ad883f053a 0x38e42328b3a921b 0x1d944864957899a 0x1a7c5578bf2931f)) (q (w 0x19a614e8668935f 0x25ba2f0c5e11d2d 0xfa24d8ca171156 0x1a3c65849bb9626) (w 0x215c39187270d3a 0x3143f887e5155e 0x274444b888d1116 0x1b4435e85d90dee))) (q (q (w 0x1a3e1b68329059a 0xa461a0826d0521 0x1c9e0e08de309f1 0x3aea4decb3f1419) (w 0x1b0c2dc49bf80da 0x271614e83228b73 0x746377821903a2 0x32421a0c3411a31)) (q (w 0x2c60588341016e 0xd2c68c80ab1921 0x1bbc05886bb068e 0x2f92058c2d70b1e) (w 0x96c0fc85ab04ea 0x2c400a858f0432 0xb5c055831e816f 0xc0a1a0c6ef016e)))) (q (q (q (w 0xd1e0fc85ab04ea 0xd041a38c8904b5 0x5405880b70b8e 0x5616b858f0dde) (w 0x133c70b8cbd0025 0x154191834b0d76 0x96c16b85c3087e 0x76c2c78cff0912)) (q (w 0x1052058c6530dde 0x208205bc5ad1802 0x86c05b81fb12ca 0x163c00a80b10b96) (w 0x2da058c6ef03b6 0x171410d841703f6 0x76c00a858f0b8e 0x221c42443418dde))) (q (q (w 0x170e05b81fb087f 0x7e41a384d70b59 0x31343a888050d76 0x258402a81d10646) (w 0xb5c2c785c30436 0xd0437781db002a 0x192a058c3410162 0x163c00a80b703e6)) (q (w 0x10f4342401584ae 0x2c400a80b78dde 0x201438d40158b1e 0x115c1a586370c66) (w 0x33f45ed8b9e8163 0x46c20b41d185ae 0x7e414f832300aa 0x26a20edc2d703f6)))))) (q (q (q (q (q (w 0x7442f785ed096a 0x5412b85c10dde 0x74600a85ef1336 0x8dc28f84870019) (w 0x76c0af41f98c22 0x2c426f85af0a8a 0x2e444b18529084a 0x105c08f878f131a)) (q (w 0x133441b86bb03f2 0x17040e8843d0872 0x95c16b858f0dde 0x74662380b1802a) (w 0x3a620edc1df1091 0x8dc1818729090e 0x19a20efc61103f6 0x173c5c884a70e9e))) (q (q (w 0x1bbc093821b09fa 0x77e07681de83f3 0x7e40ef81d103b5 0x163c37784cd0d76) (w 0x2c400a85eb05ae 0x29bc10c89c483a3 0x95c16b86ef04b6 0x12d449040b18162)) (q (w 0x77e4d488e303b7 0xb5c4c68bf50161 0x2c62c786ef01b2 0x76e65381db1495) (w 0x744058810b03bd 0x2c600a85ed0bde 0x77a0fcc5430e6d 0x74400a85ef0bda)))) (q (q (q (w 0x77e5828a4a83a3 0xb5c0e8811518fd 0x10fc076896883a3 0x2c400a85eb03a2) (w 0x2fd440f881a802b 0x69c4a040b185ae 0x385c2d441d1919e 0x86605081ce83f7)) (q (w 0x1f1c20884130f85 0x984327886f0f9a 0x145c13f867308e6 0x2f2c6918d07092a) (w 0x331c3a183e70dee 0x2b3c3fc888d1152 0x1b2c3ed8b4b0fca 0xcc438386bd0e3a))) (q (q (w 0x145c5d1426186c6 0x1d0c13f8671092a 0x200436583e7198e 0x341c4458acf112e) (w 0x1c1c69184730e3a 0x2abc35e83631796 0x38c22d427f911a 0xd8c34b432381a6)) (q (w 0xd1e16e88028683 0xeea1a5c0d91dbd 0x82c1874105820a 0x110427c420b861a) (w 0x1a7405d87608777 0xecc5d440bb8e0a 0x1bcc4de4411859a 0x12567248b048827))))) (q (q (q (q (w 0x2dca26bc29d1a99 0x15c424b45178232 0x76e09781da892f 0x38b21a5c0e50695) (w 0x1b141ed451f81da 0xeb636b83ac87b7 0x3502294c4d516a1 0x17f44df45c38de2)) (q (w 0x53e5ee814e8b97 0x10d22f6c7730c61 0x10e43c944358db2 0x18c637688748c23) (w 0x104a277c11509dd 0x15cc55d43dd87ba 0x192e24e867e8c6f 0x2a22327c97d0f19))) (q (q (w 0x176c52b46718ee6 0x94607282508ce7 0x145233fc6c5128d 0x25f405845158da6) (w 0x9fe198827e8163 0x1ba127c1c1049d 0x1b14658406f833e 0x11c668e8470833f)) (q (w 0x29404f82930121 0x28ec2ee8a76813f 0x274c2ee89da814b 0x41400588048527) (w 0x15b42ee87aa8017 0x245c2ee891e8adb 0x1a5e006843e8d0b 0x11d4562853b1791)))) (q (q (q (w 0x20d422887070d7a 0x924641453b8f92 0x105c20c83cc8ddf 0x105e3838c1a879b) (w 0x1c6e086811710fd 0xcee19d83390619 0x3342394c0e10609 0x1d3e0d683a31376)) (q (w 0x2e423a8c0d71d15 0x14fc2b6478d824e 0x1a1c24f873d0a86 0x17443148e850ee6) (w 0x367c6ea82c11b1e 0x1cf674e83928adb 0x27021ebc18b07ad 0x218442e87f11166))) (q (q (w 0x14543fb478f8746 0xb341928bd28f27 0x1f366aa827c8f87 0x2aa240dc4291859) (w 0x225c44587f110ae 0x20de1858aee906b 0x28ea424c50b1475 0x21d652e886f89fe)) (q (w 0x20e2490c76d1a55 0x7fa4a3c117021a 0x7fe63582510d72 0x5224b0c8751499) (w 0x20de4d580e5106e 0x3941858aef0289 0x35146bf49639356 0x9b42078e3f0142))))))) (q (q (q (q (q (w 0x35241c980910a3a 0xb640e786ef16c2 0xb4720830102f6 0x45c4a384810066) (w 0x3947438c7b099a 0x4ee41b89630276 0x2582136c84914b9 0x89c1368a910276)) (q (w 0x44c4b0413b9356 0xc43e6426d8276 0x31ec1368989028a 0x13346a4851d16c2) (w 0x20dc09d81bd01ca 0x4ee43a8a4d1d0e 0x3492136c2d716e1 0x175635f85d50b16))) (q (q (w 0xc041a981e31c49 0x290a3e6c61705fe 0xaac4444015802a 0x1f263e48cd2906f) (w 0x1f3e3e788071a51 0xb4e1ac82d30171 0x26e21acc42709c1 0x2f120c3c1870516)) (q (w 0x198a145c25b0f06 0x17cc490442781b6 0x12c11146638582 0xe840d38b388f07) (w 0x129412c48078da2 0x1b3c366801484b3 0x19c439940159496 0x1b3e1b68a7c8ce3)))) (q (q (q (w 0x1222248c4910b6d 0x2c2244c58f0bd6 0x3fc06645b78d56 0x2e42f5c01f01f6) (w 0xb3467b8bd31113 0x6740a149218742 0x258e2b98ce092c3 0x30da4b2cb81087d)) (q (w 0x45c5c04969956a 0x25de4bb818692fb 0x26624c4c50b13e1 0x26363ba87030bfa) (w 0x42421f49b9946e 0x10de40784369377 0x35e07480d7087d 0x2742407c7071725))) (q (q (w 0x2acc14649bd86da 0xec4141864d040a 0x814552828c937f 0xa0e1d882830c9a) (w 0x1ec2146cecb0ec1 0x30b23d8c6e90ade 0x1ec46a449c19c82 0x49c08f843e938b)) (q (w 0x223e44780f8938f 0x272e02580490631 0x5124eec55f1541 0xf6c5944a0d972a) (w 0x295e28788ee9453 0x100a537c13b1201 0x14cc11242b5856a 0x2a2628689d2844b))))) (q (q (q (w 0x28fa552c6a11a45 0x14344734aa99c2a 0x197421c86369567 0x358c06983cc8c6f) (w 0x38c6164ab5899a 0x31ac5c08ab50062 0x48c5c04ab5899a 0x2b1602d89909577)) (q (w 0xbba577c05b1325 0xf3c6374aa5954a 0x25964e3896495eb 0x2b1412b81191569) (w 0x2ad602d8c5b11c6 0x2594443821b16c5 0x259672d89168437 0x2a640858067110d))) (q (q (w 0x37c0e381430292 0x2c1630b8eac958b 0x2ad602d8ab51bd5 0x1b0c34f8aaf1771) (w 0x58c0be4b258c2e 0x16c55a899c82c7 0x28e05188ce82fb 0x38e255ac1a51bf1)) (q (w 0x10e42e44b398f5e 0x18420c45c98ca6 0x26b2030c141084e 0x2abc55c442780b6) (w 0x2ae630b86c30d3e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4685909879624235917343),(2,28317910084321058956377862563986749229162681122820),(5,1148522920622260345),(6,119860593524869),(7,810733705035423879),(9,119860593524871),(10,9150616502534497296470),(11,119860593524883),(12,702641815212294172),(14,7181353014),(23,761199057473577093),(24,108312164221061),(27,314470925933374897526504087590),(29,1753254225954763819422961832527388271059811970501207703556),(30,32038674285319895036256262),(31,8781695141205171814550),(33,108203214755541699262603271),(34,1134986279256858705),(39,1376313),(41,91819959591047),(45,16711999657),(48,4279989567306056674019465418129553),(55,386578382959305066761281567924922548912145),(56,8560329707621518287023),(61,56825896815999337094086789),(63,7268791877096472420489),(64,77078356160951919358484642),(65,389300641935207681905832873525591345864708),(66,309519165776233357734404456468),(67,136349643374689),(68,62870046294216368882516103),(70,4422080338314117699579800034803847),(73,12886237208),(76,673467491848248150193405566990),(79,515045321926098099812703469702),(81,515036254871729991605453324304),(82,1135033558257049705),(84,126450683093017),(86,1491011),(87,8523427206779433664659),(88,9076662876011016405140),(90,1085494519158989007),(91,8560329705974398378119),(92,2393485284176568275008928950255638),(93,59488125434957518210115935308151054406),(96,2150098845719558013830939430526982),(97,231979223474086450316355096172058013672210891461009412),(99,87971467567254),(102,1033125766064871882756),(107,131951932645510),(119,7748766888976957276835357435682910),(121,14093884496543895789647),(123,14093884498192558989367),(124,14020097521899533074492),(126,279807395833728110513388732462),(128,1148557009912447198),(130,1148524020670759033),(131,106113409425558),(149,963857191877664901),(155,17047003262),(157,138550613057660),(158,16644374625),(166,5192915901399372249449100794413210),(167,38388006967746290789048373),(169,38388007003778938716012600),(170,111225344864159682557190192),(171,139646433239065),(173,77075699505508196780597405),(176,326710787595978910934708934924408722735250),(177,4482878044082744748514611005898892),(179,135802303979684),(180,119860593524832),(184,628947897750361596845895303334),(185,120960708747417),(186,9298154414233064145051),(187,96716463925153882997776413),(190,16711999542),(193,26125523834744543262775689672621798926481331822614),(194,761198506106298407),(195,1474612),(196,1148544913002610895),(202,999917328870596761),(205,139648178307169),(207,419248647526212502388084494308168796618758),(215,1148554808607236246),(217,711654512695975969),(223,6383334645262242160775),(224,1108003719927685270),(232,711647912404721697),(233,968361341596410004),(234,761196308224704645),(235,139102650605716),(236,122060220588185),(237,16644751385),(238,2150173131189928875084353894891550),(239,16644751480),(240,114853413662641073013882917),(244,122060220588179),(252,1139548160517578940),(253,8707908163813708087502),(254,616566985794377865346520776836),(255,9187518979738357145732),(256,1026919682631049348),(260,1022576255735541137062188507191),(261,6288274921542192701679705044205574),(267,8892362075606959333524),(268,4219216619733309660496520255996040),(269,594281042255989469686505963633),(270,118207768846472),(271,1035927981531660455),(272,9298140913327571935365),(273,1035927981531652230),(274,2576175538225075449395465035399212),(275,106115020169369),(276,309519165776233357734605922340),(277,80273342496889),(278,720660063086321799),(280,9932873797),(281,139654150996065),(283,1062975421308903557),(289,139653412757623),(290,51177630844841242232007918813289005062),(291,307041168638452088749129302044),(293,1035946124077375622),(295,609136020496080732015968829588),(296,1026936175909347460),(297,864795044384989340),(298,38388006967746293205090369),(299,163),(300,15436669071),(301,102266259734690),(304,765085332285368784425711026229),(306,1144036915731349662),(307,762606127070223528420134240301),(308,968389931113570457),(309,1026918033095172228),(310,968374537346662550),(311,14429757573),(313,9445881516149314142367),(318,67103316016394208050987140),(319,7646782895130054670844387771531317),(321,70622985924103462791720735788228821039),(323,11363739315200122454036),(324,108203214755541699262930991),(325,631419243840500862888850063522),(326,631423777755140872551546732710),(328,105016045478050),(329,1035927977974374454),(330,9408979015305954599074),(331,32702415033070910310111986987623380248706257633324),(333,136349240836228),(335,860288145685758111),(339,139646433157193),(343,8560158547195238596744),(346,9445818439365111021743),(350,16712007907),(354,8855301950424768430248),(355,59489565169092874325779411905010057288),(356,108202919607636518232317959),(360,419245490366227134823456305071734728589318),(361,2535593373953062383484314709131286),(362,815239503753126021),(368,837769598330101906),(370,419247151880939454853340902423288399151110),(373,11363464596172608667668),(376,1139548159443697773),(378,136905774579798),(388,8437739917780722064221640073863206),(389,12148088979),(392,14094073949),(394,8892371100950639263949),(396,104465886920854),(400,99517413433477),(401,932334193576419462),(403,14093884494345342033979),(410,963836846482661433),(411,463021614547717266309927780396),(413,93696104726487173115076630),(414,14093884498194169970782),(415,933445177517486532621052477519),(416,2535600814590800372283201424916533),(419,860288146155643045),(420,30830043577577798159613956),(421,99515802632216),(422,9445818463007429746864),(423,96717644530288698296041501),(428,120960037585029),(430,14020088509750529450013),(435,114852565098911131977130029),(439,14020088508101261893661),(440,139103053660328),(441,307041168527758110209454997532),(443,77380661164105355031191705),(445,851279847053607069),(447,131947905556497),(449,14020088509751603486811),(450,1107994922022486151),(452,14094540948),(455,1139542662422372509),(456,7084410015749225414812),(458,1135011022027219100),(461,96718677547955176494858271),(467,2576128490155799620174094575067180),(469,144295676237479092629783422816950273032236),(470,1720444882952609847),(475,869299743725289634),(476,9334921801041160978591),(477,74357424376962983069401222),(481,869282149525799048),(485,1148522919883980959),(486,64985740238497216365363254),(491,9371810785588482941079),(493,1711436585125765173),(494,9371891827838632796279),(496,2150158270771006118243477641109550),(504,968374535937269896),(508,1108003719927357575),(516,633883636688441236072824627301),(517,1031449124137525401),(519,1121522765952377038),(520,314473645684224953690861387807),(521,139652339015799),(522,887298196832829572),(523,14020097521898996146268),(524,950348591616016516),(525,124804368744580),(528,77078245444448234050519202),(529,1459208065542299652),(531,139654688727166),(533,125358017388676),(538,108203030288100962368938063),(539,14942250052158476574726),(543,131951194325124),(544,126457663250566),(545,14093884498193834369118),(550,2393485283571957786742675004956694),(552,15053020595190753755202),(554,923326993851793540),(556,968378385771577497),(557,932334193106534532),(559,38388007003775639510040632),(560,986377388634980484),(561,96718677692073663508422681),(562,9187478466033005797508),(564,990907379897245829),(565,933444573054567718107344601165),(566,9298140913330793513113),(567,7261652348470038079608838326902822),(568,34897321296803696484846055595743661010020081106975),(570,309519165997544756919495245870),(571,115460348697398782632910958),(572,129661463572743782413180940),(580,1085494519158710445),(582,13872496543862660833336),(583,13208765042928458195045),(584,886400735498763035597200941135),(586,2031703),(587,1121516718168203417),(588,129661352860747545828704270),(597,126035128795205474451865645),(601,63475357754257671850197139),(602,10201538647),(619,1080995317175402687),(630,126457663250599),(631,968374535937269895),(634,122060220711062),(637,38388006967746293205008432),(649,87971199082632),(650,124826276857169123924820030),(651,824242854582845526),(652,1139543212245393577),(653,124826092304153396034289690),(655,127558718234757),(658,999917328669024391),(659,11437553313092724842521),(660,1108003719121936531),(669,34712080154090341327987238397894703216697601900590),(670,1148550411634647206),(676,9445872513899338244253),(680,19185017531999678667649133965369652763422021286116640177061954),(686,106389051208812818512216095),(688,1720444884026613847),(693,10939588632),(694,1139537162514931817),(700,9408965512752537133215),(701,32040297616812779986280454),(703,279808000370424893023302664236),(710,68629589690347990210229843445890564146),(712,999917328669073543),(715,9150242659781671919689),(716,3991994022591623291395634858234270115495886892),(718,107598678058758090038738980),(719,136904567349417),(720,9187302805307445731481),(731,7785390790851347792020),(732,14020088505353087230043),(733,314474552821352054828417941533),(737,7932955736241568268447),(740,8892375605649576943782),(741,9187564009137426866321),(742,140204444623077),(746,36574359961389319372439608),(752,111225344864158031679070225),(755,9076870068535266394247),(756,7748766872050815147554488925601854),(757,16624095218389588881104917),(758,9335137989766461898914),(760,139646433435745),(762,18777576763039185704515063686598361120),(769,96716463925156082222342161),(772,74357424376962979915284614),(774,127008492937366),(775,108203399286036679835312166),(776,8560329705974398599375),(777,4649011881829338431512),(784,314473646274736963223181254703),(786,111225344855152482161532945),(787,13429788191944442880044),(792,8523395679379462021252),(794,77078356084376432981581986),(795,1153061707843297487),(797,1080994217999302828),(798,1135039063399170220),(805,136903627776207),(807,9372053975570247237780),(810,74357830281905344559308966),(812,9076766458802244731033),(817,9408924972109620846761),(818,1144046262788341966),(819,1080995317645164718),(820,1144046262788145343),(823,6752310062980900307046),(824,5192923331761462150471321870934178),(825,124826276857168573095288894),(826,1062977070778040357),(831,126035128795207673676472356),(833,106389641527148872808505361),(834,1035913684323213340),(839,2535600816101920712779843645120541),(843,8855419053362740609158),(844,14093884498193834369086),(847,3416421),(849,2576168110282645202702860428959782),(850,38388006895667805359087654),(871,93091900341310668878880788),(887,1135012671898640540),(893,9371972932768260931716),(894,15089914069593136472110),(906,115457101755155196991250463),(909,968358042658701408),(914,1711436585126035516),(915,9076834030390988685449),(916,846776246755074181),(924,76473708756679522944286908),(926,623979815286680679502962737308),(927,16980025501),(931,1720444884026638398),(932,314470018906806646048475709472),(935,2576168110281206163007028504797209),(936,14765236371),(937,77078097816453000413569202),(940,968380033428299912),(942,1153061708313116862),(943,2576138395792324455417543477428255),(956,1031423831812808851),(960,1751936540138848260),(961,1035927981531652233),(962,21103948891881104918316399135075590173),(963,1153027620096827559),(964,14905469169393964777511),(965,1823994134176776196),(966,7932955736241568268423),(967,888879335955602834946219499542),(968,1032479775975929095683020595220),(969,97020983006032652906577982),(970,657599221734514713),(971,3137845),(973,9150666049822886010953),(974,3481873),(975,1080956279209861169),(976,1157564208629153856),(979,3449113),(980,96718751587136349269319728),(981,119860593524808),(982,262463237744553761983627837444),(983,121509860581509),(984,140202431144086),(985,17046683769),(986,3547421),(987,720663361822556307),(988,3514655),(989,3547423),(990,135252682399907),(991,1157565308946088000),(993,287221736446443472858439221268),(994,77078097834466849771413710),(995,1769972931565568044),(996,262470492037476336092465086468),(997,32702415028987521927355516848328005818250493804588),(998,3671556889649805476351709518012508),(999,262467771732989741396790706180),(1000,1842030525603495980),(1001,14942340130748496445506),(1002,13245334269153927553118),(1004,76171182117838041390874757),(1006,3874383451892780332912934715129876),(1007,8523265057398753345686),(1009,6936696433976968110220),(1010,3547445),(1011,636377351706831180215142916232),(1013,3137847),(1016,3547447),(1017,74356059200793093166407842),(1018,77380144655277888233537695),(1024,3547457),(1025,105015844151461),(1026,1148522920622260386),(1027,2454458798286957949166765570514961),(1030,9482774994399517786262),(1031,314474553264303625318252920892),(1033,3514697),(1034,1139516821281816738),(1035,1139514621721690274),(1036,93696215663658443332821014),(1037,125908510998661),(1038,9408663735841026490518),(1039,9408663734191759048854),(1040,92368775725188),(1041,1026940575902449812),(1042,140202162249881),(1043,77078097884006443927306402),(1044,1026940575633998021),(1045,1026900988382969956),(1046,815249400767201437),(1047,80273342496840),(1048,9408924972108614082722),(1049,864771401797632064),(1050,7646760605861822754115296570949654),(1051,96718677764131257143500817),(1052,1134987379439861884),(1055,77380587633858430155210914),(1056,13023910283277224443984),(1057,3514721),(1058,1143994578694602878),(1060,138546787590241),(1062,1121523862712123545),(1063,3449189),(1064,3481957),(1067,3383655),(1069,3449191),(1070,3481959),(1073,869283245211238424),(1074,963850593599782998),(1075,869283249036984348),(1076,819735405523927094),(1078,9408965501757622247605),(1079,138546787393623),(1080,631425893818038048723517841570),(1081,684627416702812184),(1082,16912449623),(1085,54709649410832983379918876),(1086,3481969),(1087,80273342496864),(1089,124826092412252981700476978),(1090,309519165776233364882236907537),(1091,80273342496881),(1092,10779299433934358609316527681843013485578617552917),(1095,2576175541247943486330891066114104),(1096,118209782243481),(1100,1085493419445690537),(1101,140754468872411),(1103,1026913082406740077),(1104,119860593524904),(1109,3137895),(1110,99517749076101),(1117,702640713217089569),(1119,77380587377125211902304409),(1121,13245271212161739063376),(1124,1134992872366907445),(1128,869283249036443676),(1131,15237582629113283747895),(1135,77680605177702377904586888),(1136,38388007003780587916345400),(1138,140204713058509),(1141,548888),(1142,8412530547011919970441),(1149,633902378470167539337812926622),(1155,1148557009375518910),(1156,1117012568181407864),(1158,77380661434359819607441570),(1161,84122706968709),(1162,66497672316802844511502468),(1168,1393957207460475073375986325638783613026926616),(1169,14020088505352482988085),(1174,14093884498193632993367),(1177,9372081033455855132864),(1180,208277402032236240176464742830191432581152),(1181,711649014467035166),(1187,9298127371192272715900),(1192,17114833145),(1194,4828269243116819972885765104556769432370823174),(1195,1121518367771648162),(1196,120410617389204),(1197,8194885795656482901275589967519776),(1198,118210789040263),(1199,756690507694350397),(1200,84122707066913),(1201,9408956492909435781240),(1202,47152792874854010675699743),(1203,968374537145360519),(1204,7748766872050815147554488925798470),(1205,14093884489946423025695),(1207,13208440776058035019846),(1209,111225787599526599590420497),(1210,631423776906279862148512399492),(1211,9408969986661927780404),(1213,116010624778388),(1214,1040449725516685447),(1215,14020088501504192159789),(1216,9150242659781671919641),(1217,968382783818088601),(1218,1148557009912398039),(1219,93696104744499372399779865),(1220,105561237037120),(1221,86441664383096057816621070),(1222,136905372475464),(1223,77078356160951921304895650),(1227,9408965504507206557855),(1234,725163659088871452),(1239,126035128867289459990233148),(1240,314470925933374897526839713823),(1241,108206203191135883687157858),(1242,1121522765482082451),(1243,9371950407623902478484),(1244,136902150586440),(1245,8855153311844110745732),(1246,37783396443427600794361876),(1247,578539513006268212442194661313869657817135),(1248,968377286125584518),(1249,725163654659670032),(1250,77078319127835138577318036),(1251,1080982120351064196),(1252,574473094121388434720839237764),(1253,104465886683271),(1255,1107986124788383891),(1256,4464580473187998277652),(1262,115457101809206639527968799),(1263,631407152995754114171500994708),(1268,9408663735840825090183),(1269,122060220457095),(1276,707149264137011296),(1282,6678405983748827086872),(1284,2454463750953809455402135918673952),(1286,945840044454871173),(1287,9076622340863711936647),(1288,92369245610118),(1289,140204713124055),(1290,14020097521897922011165),(1291,115457101755155197461012511),(1292,6494042136800291659911),(1293,136905708314793),(1294,77380661380311127124476073),(1296,1116972980930379896),(1297,309521886338924824917369618461),(1298,477901076671890490673880834183),(1299,136905708413097),(1300,517249969098023311461261407400700556984364),(1306,596741507091464576815783280772),(1315,824246153117728864),(1323,83571004678216),(1330,111225861386506744799698991),(1335,138550612819992),(1336,6752301057431852613767),(1341,9076870067984168173734),(1342,11363739317949035880468),(1344,633902378470293655521213210786),(1345,138003139313814),(1346,1148557009912299708),(1347,76774537867159927188332597),(1348,100062068129817),(1355,96716463916146683877253149),(1356,87971199090823),(1357,117660630065216),(1358,1107989974220185750),(1359,846776247090651269),(1360,14093884498194169839678),(1361,314474553079768622890031177759),(1362,63144577091461501332324790973709590548),(1363,1148536116574019782),(1364,14362542176),(1365,3383607),(1366,14093884498192760234015),(1367,3416445),(1368,3121505),(1369,819738701575299126),(1370,21103847425351937720198863931641634836),(1371,1071984270166614182),(1372,126035128889807458127282244),(1373,1040449725516734599),(1374,1144014365272825887),(1375,139652943683742),(1376,21103462059577629325639993877820866582),(1377,140204443664480),(1378,824245053740425329),(1379,314470925933311831188131192863),(1380,1153061709319864540),(1381,1148539965200285846),(1382,1148536116573626521),(1383,3383679),(1384,3137917),(1385,689133764974657566),(1386,2535603292889062664220725840937040),(1387,4422035766125953499335997233741966),(1388,1148557009039884481),(1389,1148557009912430812),(1390,108203214782563847118823494),(1391,14130750960895399886904),(1392,1148557007965921468),(1393,17046683673),(1394,309520072839492420532810653728),(1395,1157562001888608320),(1396,2535593373953062369972965936988182),(1397,138555177099388),(1398,5645379301272462032926),(1399,136904701378624),(1400,3137889),(1401,140204713124072),(1402,1148544910854865071),(1403,6678505071188846551193),(1404,1157494381789249600),(1405,1148518521434792086),(1406,1148518522240098454),(1407,1049444274347475008),(1408,9335137996365948010692),(1409,106691983495862892808781844),(1410,21104030021522241047140951764777697309),(1411,15827743316089871400992),(1412,14130642861308592652320),(1413,14093884498194169970750),(1414,3023169),(1415,124523528879920601868279825),(1416,14093884496543291547703),(1417,3137857),(1418,139104932995304),(1419,2629943),(1420,84122639171612),(1421,77380144817418472820965545),(1422,1040435979809603750),(1423,93089686457302246463143956),(1424,92369245610036),(1425,3137905),(1426,126035128889807458127020068),(1427,16712007863),(1428,262470492037476332793191841836),(1429,17181909207),(1430,9076622340864785694855),(1431,17181909175),(1432,103366241001619),(1433,12617949331),(1434,9445818439365111021737),(1435,9334867748498441519252),(1436,115462546628741),(1437,14765711508),(1438,299616552193046385068060434461),(1440,1076464776828543126),(1441,314474552489432272435614580767),(1443,139102315061396),(1444,108203030288100962167349295),(1445,3416373),(1446,9445872508949925167261),(1447,7896021699202881994838),(1449,725165861937872960),(1450,115457101795695838296924199),(1451,1080989263015518304),(1452,111225344864159682825822285),(1453,100617462030469),(1454,824258248953725061),(1455,131956697145449),(1456,138553297854620),(1457,116010759012502),(1458,7896093772740442660997),(1459,140204444623017),(1460,1112516666678870180),(1461,9408979020804720935127),(1462,1148557009375387855),(1463,968358042658701342),(1466,9445872482559699689625),(1467,1040445326731427912),(1468,314456417236916848212670988320),(1469,3121461),(1470,309521885637763895933809172505),(1471,52896666541324006669254792),(1473,80273342496793),(1474,77682671352606235182931997),(1475,16712007911),(1476,2352920464364654436887582388518932),(1477,118209782268051),(1478,15348488268590047101008),(1479,14020520860264573075516),(1480,7932955736241568268438),(1482,115458989695109),(1483,2576175539735826751410799204630559),(1484,84121766518805),(1485,720662262310830213),(1486,6715326495144419672197),(1487,74356280534697629862477956),(1488,711652310518341665),(1490,96718751479049957943935007),(1491,9445881522749001547998),(1493,138553766912117),(1494,1035927981732978822),(1495,70126183859670450447646854),(1496,9482765972356721836180),(1498,93091568025198314727579684),(1499,15385147574505182167100),(1501,100617461989524),(1502,93696104730989123407880230),(1503,93696104744499372399837215),(1504,11437553318590417379366),(1505,633902378211768997221594579055),(1507,2576175539736011340463570250334263),(1509,14020097521899197399100),(1510,8855464076159572877366),(1512,2352920464969264934159934936088608),(1513,2352920464969264934159934936055828),(1514,633902378470275652120437309614),(1515,2535603292888877994092713793224736),(1516,309521886043632799601534566432),(1519,126456051982423),(1520,139102650998932),(1521,1080989263283986504),(1522,103366375415972),(1524,1031424932129906845),(1525,9408960974516347199641),(1526,1121524411662205030),(1527,2292179711696774801765023678332960),(1528,7748321630426986422324),(1530,99517749108884),(1532,79172421296209),(1533,21103847425351937794003856275733217300),(1534,14093623317),(1535,140754200338601),(1536,1044961022799282309),(1537,9408965508355497320607),(1538,1108003719926767639),(1539,7895895594564756512854),(1540,129359674799147903906914324),(1541,125908846542981),(1542,1067481219557113988),(1543,1126035161940942995),(1544,13245334264205454065726),(1545,9408947493956987871391),(1546,7674552683927042113669),(1547,7895931629409625882640),(1548,716158662683574420),(1549,14020088513050473963612),(1550,111225344864159682556985361),(1551,7895967656007152246870),(1552,14020088513050473570349),(1553,6678482549341814923397),(1554,96718234826099057001496593),(1555,7084252354570109820981),(1556,631425591586668718407416283326),(1557,3002106140506260349597222644973585),(1558,14430011540),(1559,96718234970215894479208465),(1560,9445818464106941358256),(1561,14093884498192559169598),(1562,1153060604975915181),(1563,14093884496544566927454),(1564,2150128559605231334346751075393563),(1565,314470926191642825358326612016),(1566,2576175540341064627155384631164976),(1567,128107198849172),(1568,1144019871287582878),(1569,100617461989529),(1570,11437553318590417379350),(1571,118210789040275),(1572,9150553435095270719608),(1573,111225344855152483302383633),(1575,314470321470415540720478142508),(1576,1049454174516191380),(1577,819741998432395327),(1578,633901773896658357116427010258),(1579,103366241173637),(1580,2576145825245948775514051426123793),(1581,11275083801),(1582,287236245327382478658266857508),(1583,108203399286036679835312198),(1584,703177750965524787600768081940),(1586,609136019573621941037767655577),(1587,87971199107205),(1588,15200626083974951534672),(1589,16711999717),(1590,136905372786881),(1592,9445872513900143747260),(1593,115461875736729),(1594,2576175539736601708340870654853168),(1595,136904097587398),(1596,124806717800596),(1597,118210654806169),(1600,99517749035161),(1602,14765301893),(1605,1107986125795221654),(1606,125352446599264),(1607,108203214782563847118823462),(1609,963870386419851397),(1610,9408884439714182652111),(1612,314474553264218049226603929629),(1613,124826276857169123925016614),(1614,13208332683068834390054),(1615,11275534433),(1616,314465182133594509959883964448),(1617,6494006103054195196039),(1618,702614322790277145),(1619,16643711001),(1620,1121500773102297223),(1621,314470925933343368481358725158),(1623,6051198665896525602885),(1626,9297978754048064987190),(1627,824246703410585736),(1628,1134992872836702269),(1629,1148518522441425049),(1631,1121500773102297238),(1632,140754200363223),(1633,16712007895),(1634,14093884496544566927422),(1636,9408884439714383716527),(1637,2531777676972748915800324392997263833619170441431098130498),(1638,2352920464364654436887582388551712),(1639,12987503176741796053024),(1640,14093884496544365289527),(1642,8560320698773868290181),(1643,7268737825104515448904),(1644,14093884494344469831742),(1645,123314603042287727034376258),(1646,6678523079537558298685),(1647,2576175532481275687022846613389334),(1649,1144014372185055295),(1650,1108005919286091926),(1651,15302303891),(1652,314470019275912684102266372134),(1653,2576175541549990419747866755711056),(1654,120960373399709),(1655,633902377990552206066352316566),(1656,8523395679379461947524),(1657,120960373399685),(1658,9150589481488032718968),(1659,309504657153562302308401053728),(1660,1153058405952585881),(1661,1139547611097129129),(1664,17114800360),(1665,107599010140684363347304516),(1666,96717644530285399425548319),(1668,14020097521898996146236),(1669,968387732626989206),(1670,14020088509750529458235),(1671,9408965508355497582782),(1672,9150553421901131186296),(1673,14093884496544902029359),(1675,13208364209366677250121),(1679,139104932995303),(1683,9298163434072474353694),(1686,107598678076773038438522948),(1687,309519166034501308107826266180),(1688,1720514703551979614),(1689,120960709066900),(1691,108312969494662),(1692,314474553374930038865783070751),(1693,127008022913159),(1694,111527760786504077349265446),(1695,3630843492550252590881065905946646),(1697,118207567093831),(1698,16712081639),(1699,14093884494345342009403),(1700,1135026966958932116),(1701,995374690807808016),(1703,107598678099293235598630980),(1704,9408947493957323702462),(1705,74961592138865116760277112),(1707,124826276771579287373799446),(1708,74357719596934553157623974),(1709,11843381719552337100862),(1710,2535581006341135292622127065735221),(1711,702645111263600673),(1712,117659019255833),(1713,125358419640452),(1714,68915450241121648733503636),(1715,2576175539735826751410799204818976),(1716,9372080983420290474079),(1717,15089945617330784911409),(1718,140204444664049),(1719,124807321936022),(1720,2941239),(1721,108505446021268330798006310),(1723,1004420922859913246),(1724,15237582630764162039870),(1725,135254830145734),(1726,111225787599528250737033264),(1728,127008492937414),(1729,138000857333908),(1730,9408965510005369061569),(1731,869278850655330440),(1732,1393957207461124122863912534668262649907879961),(1733,97020650734929353638297622),(1734,968373436425642131),(1735,126459139006569),(1737,15436906723),(1740,11437661439067005837365),(1741,9372081033456257990848),(1742,139104932995241),(1743,131956831363177),(1744,140204444623080),(1745,136347495702553),(1746,16643792921),(1747,9371914347487110922366),(1748,130307430326404),(1750,16979828883),(1751,93695551342177711003418671),(1756,135252212474006),(1757,131407076188294),(1758,3088737),(1759,103366241173657),(1760,136905372795073),(1761,5903647235698736742416),(1762,2576175539736601708340871393149008),(1763,1139547059999326328),(1764,115461677007078480159907902),(1765,135254360244374),(1766,130306893562061),(1767,9445872513900143747292),(1768,99517077823622),(1770,126455112474729),(1772,136904701182052),(1773,140204444410049),(1774,1143996227424518168),(1775,968374535937269908),(1776,14020520895449146540148),(1778,17114800321),(1779,756683908745666633),(1780,11275083863),(1781,14362673249),(1782,1144031963700273247),(1783,139104933036225),(1784,117659019255881),(1785,14362288225),(1786,139104933036273),(1787,14056855885013754445856),(1789,1148524020133838998),(1790,13758783636),(1791,93091568025199964062130196),(1792,712729),(1794,6443163673),(1795,9076834030390988685446),(1796,2576128490155799620174094440783916),(1797,87421443252359),(1798,108203214796074095909396553),(1799,14093884491596093440062),(1800,115457101755155197662339103),(1801,10201260056),(1803,125908712800453),(1804,1753256),(1805,140754200355045),(1806,968374535467376775),(1807,139104932782273),(1808,14130714927699797540944),(1809,84122639843424),(1811,314473646385435442613838397520),(1812,14765711556),(1813,125356339265668),(1815,140754199838774),(1816,1031423832416821381),(1817,96718751334932021088870425),(1818,107598678099293235598630948),(1819,1107989974488637606),(1820,14765670533),(1821,314474552489265612859512143894),(1822,761196308493181061),(1824,887312492832915590),(1826,136905372393641),(1828,991319),(1829,1031424932129874068),(1830,1031427680908943508),(1833,114852638899398225093468189),(1834,8043649714781443809426),(1835,869282149525799060),(1837,4685909879623765975069),(1838,8486430124843791212694),(1839,1108007568553951367),(1840,1144046262788145329),(1842,136904097587335),(1843,6235715653377287422097),(1844,9335137996365948010660),(1845,16980336836),(1846,2353039321721917269672125079879748),(1847,93091900089111838659616788),(1848,8560081976655523029127),(1850,762606125446892033885715275796),(1851,139102315061401),(1852,139102650605721),(1853,72846340790319256964374663),(1854,138003609215111),(1855,14362288224),(1856,93091568025198314727579668),(1857,756691059061342340),(1859,120960708944025),(1862,15200662117170553880632),(1863,116011228913830),(1864,136904567087273),(1865,71939646596776409689276550),(1866,1144019320927789214),(1867,111225344864159680946511889),(1868,1135039063399170237),(1869,1108007568822427783),(1871,140754200436905),(1872,139103053660256),(1873,139104932995287),(1874,139646433435735),(1875,100617461989533),(1876,711647912471830561),(1877,990907377011179616),(1879,981897982155882520),(1880,6641530511650326749316),(1881,131956831748201),(1882,96718751334932021088878623),(1883,1080990367291875392),(1884,136904097587350),(1886,9335137974922786513058),(1887,4686035998006323879967),(1888,136905372655785),(1890,9371657643955940237345),(1891,136905372475561),(1892,118780872779649556926545964),(1894,1044961022799651021),(1895,8412417925680925843484),(1897,1035933475532513344),(1898,1144040757646008425),(1899,1035911485299957784),(1900,120960373203097),(1901,9335088447419096809500),(1902,124826276857168574034927678),(1904,1033125767164584837124),(1905,1157564208629350464),(1906,2352999694038547350184795199275037),(1907,83569393983560),(1908,10201342039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722622 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x358a59fc23314bd 0x1ebc1ac4b399672 0xe641694359801a 0x1ebe558872485a7) (w 0x221a4ddc9bb0285 0x2ac60eb8dad01d2 0x2d162a686911621 0x2fc5578b8f1675)) (q (w 0xfa45e986950ff2 0x1b1416681ab1242 0x15dc318492186c6 0x28a66108a2896a3) (w 0x31125b8caaf1245 0x153407887470fd6 0x2dce1d184f309f2 0x1a7443b8acf19a1))) (q (q (w 0x10fa5c0ce6d0cee 0x16c4ce4b8f822e 0x2e8e02d88e29727 0x20de41b8b0d12e5) (w 0x25044d281c3119e 0x33c40708d649753 0x2e3c6784bb38d72 0x34c4be8414971f)) (q (w 0x133459d8e291c72 0x27064e081869773 0x24426382190291 0x1bbc1628007005a) (w 0x12040c48b39172a 0x39462881ff104a 0x24c02d8bb9099a 0x33c2048ccc318d6)))) (q (q (q (w 0x64a0ffcb8f021a 0x363472a843f008e 0x7140898c670eb2 0x64e2958bb8808f) (w 0x1f9445482198e46 0x11c0c382cd05de 0x10040a18353017e 0x24c40e284970226)) (q (w 0x31b412b805b02fa 0x242a023c6c30e0e 0xb1636b8c99020e 0x10f455d804b14f5) (w 0xb140c38d8d087e 0x1d6463381ff0a9a 0xb1612b81c50226 0x1b841cb86691262))) (q (q (w 0x5f439d8c6d00b6 0x64c63a44019726 0x252449e86170976 0x28a224bc6c304ae) (w 0x191c2968533155e 0x31d458c88790c0e 0x1c1c582867d187a 0x221a334c6170d86)) (q (w 0x19a45fc8e0b01a6 0x7140a18c670546 0xec40ff854d134e 0x71408982c518ce) (w 0x11c1518e61092e 0xc1c05686e10802 0x1cec636825700b6 0x17445c9817d0dae))))) (q (q (q (q (w 0x44c6854047970e 0x11c21c8931058b 0x95c0c9404780b6 0x64c55189a68327) (w 0x31b402d80470abe 0x16c4cf8b9302fa 0x11e02d804f18d6 0x11e0238ddb084d)) (q (w 0x37c0a48b95128d 0x64e26681c9020e 0x16c70f80471355 0x100602d89a6808f) (w 0x2e4a24bc05b1331 0x16c4cd849709fe 0x11e5778047092f 0x1bea334c0f10381))) (q (q (w 0x1bee71489571c72 0x11e02d804711c5 0x2c924acc4cf12b1 0x2abc30b89af03c2) (w 0x26be02d8dd883c3 0x1c9253dc2ff030d 0x3afc4984abb9152 0x382c16a89ba95df)) (q (w 0x37c48542d58386 0x2c1627f8a369377 0x1dea58cc05b1261 0x44c5958c6716a2) (w 0x11c1ef80931746 0x2c640ce84970e3a 0x2b342bb8bb2964b 0x16c5958c6b0ef6)))) (q (q (q (w 0x1c7402383df0126 0x125a5a8c4970226 0x227c5eb4b87904a 0x1dec1d187071c36) (w 0xd8c3628b87084e 0xf7c5a881870802 0x1c740be805b009e 0x24463d4401808e)) (q (w 0x2c942008b188123 0x248a200c05b11c6 0xb3418380ad033e 0xfa43fc8aaf1696) (w 0x14dc066419f86c6 0x7c05380ff033e 0xd8c1d08bd319ee 0x3360d586c5059a))) (q (q (w 0x33457486950431 0xfa43fc8aaf1746 0x24c0c383630d8a 0x125c02d804f07be) (w 0x10040d5817d0742 0x1dea066cb93008e 0xf7c24b8b2b0122 0x238c066871d008e)) (q (w 0x351402d89a700b6 0x1d8c486409195d6 0x2e940da8904819b 0x2843cf419f87da) (w 0x355c3fb819f0546 0x153424e84a90746 0x70463b842701e2 0xa421c8189058a)))))) (q (q (q (q (q (w 0x358c016853f1052 0x30b45dc8be11cee 0x24c5c986e1099a 0x16c023804f07be) (w 0x347c4d7859302fa 0x25f421f402d8122 0xb426680e301a6 0x16c70c80911a3e)) (q (w 0x65a016c05b11c6 0x26aa023c08f07a6 0x316c4ce409192be 0xb602d802d02fb) (w 0x33cc0768c8512f5 0x246048899280b7 0x1e8a0cbc0130d2d 0x153463b419f9aae))) (q (q (w 0xb1627f89ec8433 0x33420cbc017032d 0xdfc46943d38fd6 0x1b0c1d18a2286ff) (w 0x293448c89ef0e0e 0x191c23a43ed9482 0x9e414285f48803 0x109e1aa857a850b)) (q (w 0x65a24bc50d1455 0x26e234bc53f0a86 0x1a5c14a46e18a1a 0x14344f642958c6e) (w 0x22dc3f885268c6f 0x15ec13b81708f3f 0x256213bc5b30406 0xf4c62247a3817e)))) (q (q (q (w 0x185433a43d38e0e 0xd8c3628bd719ee 0xdac13387208ceb 0xc9457442678d8a) (w 0x1fae5688d0886d7 0xcac3a748298886 0x2f2c0b582ee8e9f 0x1b1416683250b76)) (q (w 0x79c3e7416b86d2 0x18847138d4f07b6 0x1a7c32086171c6a 0x2abc3838c210d8a) (w 0x18862e98443115e 0x1f3e2c585d31ab9 0xea47198b130d31 0x24361d18ae8913f))) (q (q (w 0x257e16683a317a5 0x332a4d7c1a90b11 0x306c56a889d096e 0x1b4c32086170ba6) (w 0x154256ac7070b16 0x2b5429985811186 0x162c369844301e6 0x190430b87070ba6)) (q (w 0x186c0f28c5c81e7 0x38417f45518552 0xc341a981870596 0x20043f883e9188a) (w 0x20844b581ab116e 0x4344c88ce31262 0x5f447181190226 0x269c4ce86d30c82))))) (q (q (q (q (w 0x1d8c3b78993135a 0x26844d5804f0ee2 0x2cac02a80f1005a 0x1b4c2f442ff8e3a) (w 0x61a2c0c8b710c2 0x15bc45043818702 0x1dbe28688e28bd3 0x2082430c7750dfd)) (q (w 0x2cac6f848c39c72 0x26364ce898d0eea 0x340a56ace1709b1 0x2b4420b4ae98ba6) (w 0x2082079c6c301e6 0x52454c810d172a 0x13340e480df020e 0x2d8428e840e882f))) (q (q (w 0x2c847438d4915a3 0x2bae266802d030e 0x157c75c81131261 0x227456787410a9a) (w 0x105c4858aeb142a 0x1b4c32087071bd6 0xb44d08de5135a 0x26344d3899d0e3a)) (q (w 0x26aa20bc17d11c6 0x25aa20bc4171c3e 0x385c714479f8f3e 0x3862575c697131b) (w 0x128c5d34417882e 0x2c4e3748573154e 0x352209ec4170279 0x44c72b4b198e2e)))) (q (q (q (w 0x2d4662b8186964b 0x26725c3c6b109b9 0x3af4202413d827a 0x129c26b4405880e) (w 0x129e0748e82880f 0x2db44c788e50bd1 0x267226bc6e912a6 0x238a2f4c9990a16)) (q (w 0x3ac0c349bb9376 0x1c74048836301d7 0x1b1474040919326 0x1fe45908b4b171f) (w 0x2440be83e911c6 0x264c1d0899d0356 0x4f602780bf027a 0x5f63d881c11141))) (q (q (w 0x15dc498813d1c5d 0x1da4266840f0712 0x267a5c9c453005a 0x8947148367084a) (w 0x22dc5e587410a56 0x268436989951152 0x2fec1ce8707005a 0x26440928eb90a9a)) (q (w 0xd8c75f893112be 0xe2405f86c5009e 0x89620b8993099a 0xbbc16584ed1721) (w 0x2fec1cb82250fca 0x4946e58eb90a9a 0xb4027895f1322 0x1b141b186e308a6))))))) (q (q (q (q (q (q (w 0x2e4c4d68ebf1262 0x2fc20b89931356 0x26ea112c4cd0712 0xe2411281b50372) (w 0x89620b8993099a 0x114c26680e51045 0x327c66185f708ae 0x61a112c225030e)) (q (w 0x12ec58343678f9a 0x14dc0da89991812 0x37c732890b0a9a 0x264c0278b211422) (w 0x24405f8225134e 0x26ac20b84cd0712 0xe763628790844b 0x8966f58225193d))) (q (q (w 0x26b206ec0dd030d 0x22842b7857115de 0x284472f81170382 0x266c3718b21099a) (w 0x105c4c982251bd2 0x35e43fb45f79356 0x24c471983a90e83 0x7042a688a10ae2)) (q (w 0x105c4c9804f1d72 0x268436984cd0dc6 0x157c3a04791805a 0x61a3a0ce330752) (w 0x4946e88991121a 0x3c43a089310246 0x268402786d30f22 0x2444c981b9005a)))) (q (q (q (w 0x216405d4741882e 0xe745be83970ba2 0x1b6c16680b91986 0x3a44c881871216) (w 0x4942958dd1085a 0x399463b846501e2 0x13c2bb8eb912ae 0x2fc01689a112a6)) (q (w 0x1b8c4c988e30372 0x103a048c4170122 0x38e42a58b610ade 0x2ac093882101d2) (w 0x4f44c884cd005a 0x1d044d680911262 0x26ac2fb822511c6 0x13343a089ad02fa))) (q (q (w 0x238c11289ab0dc6 0x32fc0c340918bee 0x238c0488d608157 0x18412740918bee) (w 0x23044718113136a 0x6ec0dc89311216 0x254c0ce81ab036a 0x1b8c20b8993005a)) (q (w 0x11742b787c480c3 0x20840868c9e827b 0x61c3b48cf882fb 0xe844428921134e) (w 0x305449889911182 0x316c47181130232 0x12940be8429133e 0x2a9c325816500aa))))) (q (q (q (q (w 0x4f44508d49035e 0x26844d5804f1332 0x89420b8993005a 0x30b420e84cd0dc6) (w 0x3144380417d8122 0x243466f818706a6 0x3ae40ca80f11322 0x1b8c20b8993009e)) (q (w 0x1b4c59d852b099a 0x2d0a127c02d1342 0x20844c88c151bce 0x43408b81191262) (w 0x70432585750952 0x93c28e88a11a92 0x89403086e31356 0x24459d852b099a))) (q (q (w 0x1864cc817d135a 0x1dba048c5751141 0x61a030c99900c2 0x1da4139417d85b6) (w 0x93e1c58186844b 0x61a0fbc1f7030d 0xb8c17041eb83d6 0xb6e17e818684e7)) (q (w 0x61a170c301030d 0x2a740c342fd8642 0xc861ba81868603 0x61a072c0e5030d) (w 0xc140c343038606 0xdd654f8186860b 0x61a073c0e7030d 0x3440c340d581aa)))) (q (q (q (w 0x36606c818681a3 0x61a070c0e1030d 0x7c40c340ed81da 0xb5e16b818683e3) (w 0x61a17bc2f7030d 0xb640c342f985f2 0xdf61be818685b3 0x8020f9c1f3030d)) (q (w 0xbec0c3420185c6 0xe2e1c6818685f7 0x61a1c6cbe5030d 0x1f9c0c345f79762) (w 0xdee1bd81868c97 0x61a3a0cbbb030d 0x31cc0c347919976 0x1f3663d81868f8b))) (q (q (w 0x61a3f3cc35030d 0x205c0c3482197ea 0x207640e8186902f 0x61a450cc8b030d) (w 0xb8c1ca490d98f2 0x23b64768186872b 0x61a490cce7030d 0x20b40c349539ba2)) (q (w 0x26466548186905b 0x61a4cacbe9030d 0x39040c349ab9c9a 0x284671881869377) (w 0x61a456c8ad030d 0x392c0c34a9d9902 0x2bbe7438186953f 0x61a3bcc779030d)))))) (q (q (q (q (q (w 0x21340c34b219d4e 0x89e1138186909b 0x61a185c30b030d 0x11a40c34b5b96b6) (w 0x59e0b3818688d3 0x61a129c2e304a5 0x23ec0c3464f8c9e 0x1fce3f9818691f7)) (q (w 0x61a502ca05030d 0xb8c51a4217842e 0x56e0ad8186946b 0x61a598cb31030d) (w 0x21ec0c349df93be 0x2bde57b818690f7 0x61a39fc73f030d 0xb8c1c84b7d9b7e))) (q (q (w 0x2cde59b81868723 0x61a11bc237030d 0x33740c34b919846 0x147e28f81869727) (w 0x3ac20fec2e303f9 0xe3c0c34ba385c6 0x9461288186871f 0x61a436c86d030d)) (q (w 0x27a40c34ba598a2 0x2cce599818693d3 0x2722058c0b1030d 0xd2c0c349c985c6) (w 0x3e171800e8697 0x61a136c26d030d 0x360c0c3413b8276 0x25ee4bd818685c7)))) (q (q (q (w 0x61a394c729030d 0x310c0c34b5d96ba 0x5600a81869763 0x61a537ca6f030d) (w 0x16dc0c34b4f969e 0x122624481868b6f 0x61a16ac2d5030d 0x33b40c3405b80b6)) (q (w 0x50c0698c1e830f 0x15042a281969767 0xaac25f8c3a8a83 0xce468983e09773) (w 0x223c19f86790706 0x224c43e888d155e 0x222c567833d02a6 0x1af436586f708d6))) (q (q (w 0xed429d43398e0e 0x158c2b481dd075e 0xcfe360878483bb 0x1aea1c1c6b914f5) (w 0x57a1f0c71905b2 0x121c2d7415f8a42 0x109435c82f709be 0x121e34a860e85ef)) (q (w 0x242226fc5571935 0x285229dc51d08fa 0x302a2d7c5371bee 0x2abc552460f81c6) (w 0x33da3c2c6c51696 0xb341928bd70b2a 0xd8c38386c30746 0x2eee1b68904954b))))) (q (q (q (q (w 0x22325e2cd3913a2 0x383a5e4c6f7073a 0xfdc3b04adf95be 0xd4c18243f78eae) (w 0x1bdc33f888c979f 0x1c5c2b787568cff 0xca418747178dd2 0x1ab41704bdb859a)) (q (w 0x51c0678c0697bb 0x58c0bf4be18286 0x5fe192895e82c7 0x257e06d80cf08a9) (w 0x9144aa835f0af5 0xcec1b942458fca 0x20043f883e9188a 0x2e219dc3a30dae))) (q (q (w 0x1d3a1b9c2cd06c2 0xe8c36b80b90d42 0x1db415a457b8656 0x27bc113899a856b) (w 0x10141dc87f48e9f 0x2f7437f43b98ee6 0x1fd661588cc880b 0x121a3f5c7eb0d31)) (q (w 0x19043f686a310ba 0x2efa4aac3a31782 0x192a58bca97162e 0x2332325c779183e) (w 0x19d410181bb0b96 0x28fc19282cd0d4a 0x292c2fe87070746 0xaf438e8a4b0c96)))) (q (q (q (w 0x292a15eca4b0bfa 0x70c0a445cb944e 0x1aac45682508c97 0x1dec15e85cb0d5a) (w 0x289e4f7871d0e76 0x2f9606f8e3d1ac5 0x3afc1f6893f037a 0x172c3558a27064a)) (q (w 0x27bc51f877b057a 0x292215ec73b0e3a 0xb4521814f1d3e 0x1aac61f43ed9496) (w 0x39437f8703080a 0x292c15e83ed0b97 0x221446642bd93de 0x1f14649841d05aa))) (q (q (w 0x29240168a4304a2 0xfb652080e51456 0x1fe448c8c25182d 0x2b4c0f085370742) (w 0x1ae44568b9306ce 0x514361819d07da 0x17ec60f8a410292 0x176c07287010616)) (q (w 0x290c5b38a491456 0x28fc1838a4b005a 0xfbc0c2830e87db 0x1fe43f4819d01e2) (w 0x6160f08149028a 0x24643f285371575 0x1b1405f80df05de 0x22b62688d62861f)))))))) (q (q (q (q (q (q (q (w 0xc3c0c2806b183e 0x290430b822903c6 0x2d9c2e885fb1492 0xb452186db0e02) (w 0xb341928a3f1496 0x292c17a83ed06c6 0x6164f782bd149e 0x144c0a480e310c9)) (q (w 0xaf603681c31c16 0xc3e15581bb0be9 0xcec0e380f117c1 0x396c45b835f1232) (w 0x24fc0d58e110002 0x81418788cd057a 0x28fc522832512aa 0x254452786410746))) (q (q (w 0x29346ce8a490bb6 0xc3e525802d1486 0x127c26784530119 0x7cc1508d630cca) (w 0x324c50c820f0116 0x92415e82b1025a 0x3941858c1f028a 0x16c39687288117)) (q (w 0x73c0c08ad303e2 0x5240a283d70116 0x172c1858b37183e 0x25b4187873f01ca) (w 0x367418389ef005a 0x292c0c28a4d12a2 0x3914525408b9456 0x15fa046c08b13aa)))) (q (q (q (w 0x5bc2a982e90736 0x24fc0da8c390b12 0x190c56282bd1232 0x19dc0f288cd0c8a) (w 0x21f4421859b12e6 0x229c40087b5109e 0x107c45488a3114a 0x281c5228d5d0e4a)) (q (w 0xd8c36385d70b16 0x23452484bb0c2e 0x27547488a4113de 0x290c51f8a2b0116) (w 0x1fd2096ca4b005a 0x14dc48c8ac501be 0xd8c0468a49025a 0x29042eb89ef147e))) (q (q (w 0x28ac04589d51d22 0x236525802d1486 0xfac73b8b851231 0xf4088828916c6) (w 0xc9c2198203127e 0x2b3c4b78c8f1c22 0x220443b880110ae 0x291415581bb1d2e)) (q (w 0x28ac2eb858b147e 0x19042a886d3165e 0x29240168a43149e 0x25447488a410d8e) (w 0x292c0468a4d19f6 0xf64f7808b13aa 0xaf448c8e5b127d 0x28fc01e88cd158a))))) (q (q (q (q (w 0x275467d8a4913de 0x29344a88a4f0116 0x2cb201eca4b011a 0xb5c0708b4f0a2e) (w 0x2d7428b80b0811b 0x2754372803d011a 0x371201eca4b0116 0x28ac48c84bb0a6e)) (q (w 0x1dac5278a3f01be 0x290c2e986170d86 0xf43ba8a49005a 0x286c52086ff1496) (w 0x286c525408b9496 0x4b637f8a4a811b 0x12ec6e282311cd9 0x1dac52786411456))) (q (q (w 0x292430b85d3025a 0x29042c586c31d8e 0xb4521808b011a 0x22e01e8a4b147e) (w 0x292c0458def1499 0x333c398408b807a 0x19dc48c86150346 0xa8c43e884316ea)) (q (w 0x383c61d88b3116a 0x290c2ed86410976 0x37b451586a7005a 0x24fc1d98a3f0dbe) (w 0x25b401e8771117e 0x22c17a86e513aa 0x3674524408d9496 0x4b6525808d811a)))) (q (q (q (w 0x6165258ec70079 0xf42048bff1481 0x614524812d149a 0x22c17a802d1486) (w 0x2ecc1e142319496 0xbc5d742a1807a 0x424569810f183e 0x1b9401681810542)) (q (w 0x22c52582310df2 0xa866498c66805f 0x2d3c0678c991231 0x51c0a18065183e) (w 0x6a41888b42857b 0x1b409c88cd17f2 0xaf40c28a490d56 0x1b944ea893f0766))) (q (q (w 0x293436f802f1bda 0x22c36482f5025a 0x38ea09cca3f1496 0xd44466814b0352) (w 0xabc1fa83fb057e 0x144c4328053047e 0xa8415e80f10272 0xbc49f8ded0766)) (q (w 0x4b452682310df2 0x1ab4353803d147e 0x275436f82f50d92 0xbe525808b0dca) (w 0x14e1d98c99044d 0x37b4029808d1499 0x7240e28919127e 0xbd436f89d5005e)))))) (q (q (q (q (q (w 0xf404586c90dca 0xbe4cd8a3f1496 0x52201ecdf3147d 0x266c0728779183e) (w 0x9d4397863c80a7 0x10a411b8469042e 0x243417082f712f6 0x2b4c0a2408b83e6)) (q (w 0x26ac3bc8c1f0116 0x24e2045c0e51336 0xd4c60f83a10596 0x26ac3bc89d505c2) (w 0x1bcc00a8a9f03e6 0xbc3a7833501ca 0x266c0458053033a 0x14e0be8a7a802b))) (q (q (w 0x152a045c36314b9 0x14dc1ce408d88fa 0x142451f412d86da 0x52e1b48d668273) (w 0x2a020c2c6a91aa1 0xc0a10bc7110e9a 0x2420fbc24f03ee 0x2db41b840918ae2)) (q (w 0x1b0473a423189ae 0x4741b888c2846f 0x31dc27c85750246 0x17a44d486e3099a) (w 0x230415180a084eb 0x215c43b8e9702aa 0x105c4c9864112de 0xa8601689a10bae)))) (q (q (q (w 0x267c1508ea3134d 0x1342428e1708f6 0x26b41b8844109b2 0x15c42ba8091133a) (w 0x10b44cc84cd0aee 0x26a4016827504b2 0xbfc27b40918bd2 0x1b8c26682750122)) (q (w 0x26a2048c5e91352 0x242a13ac5e91d46 0x264c25389531cb6 0xa862f489a9082e) (w 0x12ec157cb09142d 0x2cec13a852b134e 0x26840d5855f0542 0x26a420b8993005a))) (q (q (w 0x266404889310bd2 0x18045898aea84eb 0x8c43b1813d130a 0xb44ce8275135a) (w 0x17a44d486e3099a 0x21ac37e80e484eb 0x14ac31388e31676 0xaa42c486770a1a)) (q (w 0x17d425d83e9054a 0x1c7402789a30356 0x190475983a91332 0x22cc43e88b71002) (w 0x269c50b88b51086 0x397c2a6802d1342 0x264c26686e304ea 0x24c42f489a9082e))))) (q (q (q (q (w 0xa862c9899d0122 0x267427c81170edd 0xa844cf89b1085a 0x264c01689a1134e) (w 0x15340488931082e 0x26a437182751cbe 0x3a8c4cc84cd0bd2 0x1802048c5e91352)) (q (w 0x4f44c2857315d6 0x397c04889ad0462 0x1b8c266802d04ea 0x2672048c5e91352) (w 0x17a44d4809100c2 0xe84081837280c3 0x26740308dea8123 0x33636f80cc80c3))) (q (q (w 0x40e1d48d5b1d69 0x19da118c25d1769 0x202c163425d895e 0x351c3a187c70d3a) (w 0x34dc2d542758da6 0xa2414b42a18b52 0x2ef402088188513 0xaf61d1834e852f)) (q (w 0x2e7215fce950805 0x1c1dd80098012 0xbde0f88304858f 0x3b2217fc633032d) (w 0x82c40c87c1073e 0x1b441668003014e 0x12d447840038652 0x82e2b389b0814f)))) (q (q (q (w 0x242185c6411771 0x24619286dd0342 0xc3e3fb869111ad 0x2e41f4817f09d2) (w 0xc9416683a30dba 0x2f5412987348623 0x1f544b742538e22 0x130442086828677)) (q (w 0x2b3c5aa8bbc869f 0xdc61d886d71556 0x2fb44fa8dc114e5 0x277c18d439d805a) (w 0x23ba1d8c2d70dd6 0x121c66243bb8bc6 0xf5e3208857159e 0x23fc1f6c50b11dd))) (q (q (w 0x10260f7806087eb 0x23ca20bc0251859 0xeec47a43ed87da 0x10ce28088fe8777) (w 0x182234c50b11e5 0x271a23dc58f1132 0x17e4030447d9c72 0x127e5fe8722890b)) (q (w 0xf5210ac21500c1 0x1b403043d58cbe 0x12be6ce8060894f 0xbc4788497147d) (w 0x38843a144b58de6 0x125e24b88f0899f 0x142637984d7805e 0x18922a9c5fb0b55))))))) (q (q (q (q (q (q (w 0x17cc03044bf897e 0x17a61b08bfa8aff 0x117a113c22700c1 0x7c403045f58766) (w 0x906120806083e3 0x18217bc2f700c1 0x194030460183d6 0x189e2fd80608c4b)) (q (w 0x25e20f9c1f300c1 0x5f4170456b8ad6 0x2fe41bf463381a2 0x18f6767891686ff) (w 0x197e6338065087d 0x2ab2029c0d100a5 0x35c41894665915e 0x43408b8a208d93))) (q (q (w 0x1be6556893c8dbb 0x1d821a8c2d906a1 0x8e403046fd9b76 0x84610880608e53) (w 0xbda116c1cb0459 0xe0c27c42f781c2 0xe0e08b8145009a 0x2eda39ac96316d5)) (q (w 0x2e43fc86930d42 0x1acc53d469387d2 0x1dbe5b380608e9f 0x2df23bcca1b00c1) (w 0x9c21f47c185ae 0x2a723eaca990292 0x1fcc03047f58596 0x202e76380608fe7)))) (q (q (q (w 0x182420c55f0b5d 0x1dac52f486b8b3e 0x1d644da865e8ed7 0x197e01681c50226) (w 0x2206016810d1369 0x197e2cf865f1285 0xb408987270eb1 0x251c39348998dc6)) (q (w 0x237a460c4cd172a 0x133408c824b07f2 0x162429586fa9187 0x22d403088430b3e) (w 0x12ec46189e512d6 0x1904097856b1476 0x2a545958775151a 0x68c6ed8d6914ee))) (q (q (w 0x24a42668899129a 0x387c4608a5d0326 0xba0c9c02d0dc6 0x1bee379819310ea) (w 0x10aa43acc550e61 0xadc15f48c196ca 0x289215fc72f0c76 0xe1c1bc88150402)) (q (w 0x38c19182bf0e66 0x1a5c2a188c109ba 0x367445f8bff10ea 0x4bc016856b044e) (w 0x1a9c3b88b2f0326 0x1bec6f786df0d56 0x1ebc2c4419380c2 0x232c1bf89ae8403))))) (q (q (q (q (w 0x424295806d127a 0x37c66b84db0292 0x16a448b81c9020e 0x210c35486ab142a) (w 0x22d450d85fb155e 0x155c4968a2f115e 0x1904335822709fe 0xafe0c986170c2a)) (q (w 0x285448e81c917c9 0x157c22188af155e 0xbc2cf865f099a 0x19ac3798227057e) (w 0x294215fc1930c2e 0x185c52843798b3e 0x15941d543878326 0x1a642218561040a))) (q (q (w 0x1b4c42b8acf0b7e 0x2ff417943ab8c82 0x1f8a179c6c50e46 0x37c3ea814900fe) (w 0xdb4433891b020e 0x22743ed82f306a6 0xb340f181ef0756 0x154c2d485db0862)) (q (w 0x1aa43558a2d13ae 0xe1c7488a1b0bf6 0x187c15f8379005e 0x181430a86170c3a) (w 0x1bcc113812f11d6 0x1fe0c9866b0e0e 0x28bc33b84bb14a1 0x2ba43808a1b0ba2)))) (q (q (q (w 0x138426d841d0d56 0x12ec48d42bf8326 0x37c48b85db0cee 0x1c7c1b6852b057e) (w 0x227442588770e42 0xafe11381930d8a 0x24b4576810f1281 0x119421f802f00ca)) (q (w 0x1bcc1ef80d301c6 0x64c097802d0ad6 0x10fc084894080cb 0x218c0ea8a990286) (w 0x123c27941d5825e 0xbc371865f099a 0x1bcc03281d50aae 0x110c2a688570cd6))) (q (q (w 0x190403f82bf159e 0x275a032c1930e0e 0x159c1d9802f03b2 0x110c2a680650abe) (w 0x1fc15f8acf0d32 0x19040c987070de6 0x46439388c280cb 0x2abc24f8b8e80ff)) (q (w 0x1fa0eac6c51696 0x133459586e3005a 0x196032806080ff 0x1fc15fc4ff005d) (w 0xb45188a530de6 0x764017407f80ca 0x2262179c54d0aae 0x25140178379899a)))))) (q (q (q (q (q (w 0x22745678aad09fe 0x64c3798227142a 0xb4518807f13b6 0x44c15f438780ca) (w 0x247c0838a310de6 0xeae0168065070e 0x10fc27f810d005d 0x1fc4186804f1c7a)) (q (w 0x25141d98aad116e 0x37c0788a990756 0xe1c48f81c9020e 0xb3433581930de6) (w 0x1fc4ed86d7044e 0x294c032802d1462 0x182032c02d00ca 0x1fe03283df073a))) (q (q (w 0x72c492837f0b5d 0xe1e113819d0392 0x278401784ef0495 0x89c64c83b309fe) (w 0x1fc36986f3005a 0x202c4a4855f070e 0xe760c980651372 0x2d0a1d5c119057d)) (q (w 0xdfc3a881a90a56 0x38f4036843f11a6 0x22dc3f8830d009e 0x278416683b3155a) (w 0x3c40a48a990756 0xe74492810701be 0x202c4a4855f070e 0x1944dc86f3044e)))) (q (q (q (w 0x1b60c9807f0da6 0x1bcc0368379057d 0x2962036c0651372 0x196032806d1016) (w 0x1c92036cde5054e 0x28f203fc36d0a6e 0x1b66f2806500da 0x13343938b951b4d)) (q (w 0x20f4027812c8353 0xdfc29b85890472 0x3b142a683ff017e 0x8b40a283f91256) (w 0x21140838eb9028e 0x4dc0c982271b4e 0x1dac3ba8379099a 0xbd40d4821d1656))) (q (q (w 0xbc0168de500ca 0x152a027c6f300da 0x5241c481c915a2 0x64c38e80e31c72) (w 0xbc17a81a9099a 0x379403286f300da 0x2a4a027c04f005a 0x1b602780658f66)) (q (w 0x275c096c50b13a5 0x37ec0d4c9e30327 0x45c02786e907f2 0xa9e097856b079a) (w 0x326417ac50b122d 0x7bc11c43799092 0xfcc41f8379133a 0xc641cb83b7077a))))) (q (q (q (q (w 0x89c1ee819311be 0x51c083812f0ad6 0xef441f8a9083df 0x12f446f83190b5e) (w 0x28e44f188d514b6 0x136421581ef124e 0x2afc2be82650a46 0x397c1fc81c10a9a)) (q (w 0xa9c036804f044e 0x51c0ce8107045a 0x4bc2b583cd022e 0x6a2036c759043a) (w 0x1b6027806d0de2 0x6a643488910799 0x8740d4897d00d9 0x7be5e285f080db))) (q (q (w 0xdb417a42a79092 0xbd6113884913a2 0xde652e89bd10cd 0x9c413987531669) (w 0xb0451a8239049a 0x1844e485ff0eda 0x13c18382271b26 0x1db41608b1a870f)) (q (w 0x54434e8598873b 0x5bc1b7835d0e46 0x20ec3da8aaf10ae 0x1a0c2ed8847107a) (w 0xe7403041518a6e 0x136429d81511516 0x258c23383871c2e 0xdb42d78a930f62)))) (q (q (q (w 0x89c09788eb0d8a 0x51405f819d043a 0x1d644a58107124e 0x1b44be8a750db6) (w 0x51c52d8a39097a 0x45c116804f11aa 0x13c4250842d0a9a 0x3b8c44d415180ae)) (q (w 0x8e42d28e7086bb 0x176c0308c3b0546 0xecc1ae8a8b0c82 0x115c2b7842b1526) (w 0x12f43ac894b07be 0x13c46a8a5b1472 0x8e62a68117045a 0x4c3b384831591))) (q (q (w 0x371c26c82390afa 0x128402b81511522 0x25f453a806d0eb2 0x8e47354057809e) (w 0x1d6402c84a90afa 0x1ba454985af1522 0x12f408389271b96 0x8b446a8a5b1472)) (q (w 0x51c0ce82270a9a 0xbc20a8c04f022e 0x21dc1078677102a 0x19042ed8c9b00c2) (w 0x15f4132835d1516 0x153451c801107be 0x8e6101804f1526 0xbc639883fd0e6d))))))))) (q (q (q (q (q (q (q (q (w 0x19042ed8c9b18d1 0xbc430a86291516 0x2a4c51c84d90856 0x19042ed834e86bb) (w 0x166a1a7ca931516 0x1a7c5de806f05ce 0x20f432687f10f6a 0x1b6c2c48ce9108e)) (q (w 0x175c2c586c70766 0x87c1a7851914d2 0x1854395872f0f0e 0x29fc183812f11d6) (w 0x16bc548894b14ea 0x89c51c84bd1526 0x1be2958203009e 0x87e1ef8ee30ce1))) (q (q (w 0x2a2c7078af10d05 0xd74295806f043e 0x80c11c848b093a 0xecc2d78a9102a2) (w 0x2a0c3748abf1526 0x89c2a680571b96 0x2fc0ce801100da 0x29d40838927028a)) (q (w 0x12f43ac894b12fa 0x23540a38a5b1472 0x15e08b822d009e 0x169c037c23d00c1) (w 0x5461788da90b46 0x32645488dc709b2 0x149454983b30abe 0x15c5658e7d13d6)))) (q (q (q (w 0x29d44a58a5b0db6 0x1d640278227124e 0x51c083897d00da 0x39ec6cf4057822e) (w 0xa9a10fc5d11baa 0x87c11380bf02a2 0xdb42af88d08473 0x5446b489d10be2)) (q (w 0x87c11380bf0472 0x8f64de8a5c8473 0x2fc11c886702a2 0x39f44f5821f044e) (w 0x41c4be87591596 0x15c08b8147028a 0x28c20a8c4d900da 0xdfc2c442398a16))) (q (q (w 0x313c03085350a32 0x23ac1d9896b19b2 0x24f2178c3ad025e 0xbc4123434f8a16) (w 0xb341ef89bf075a 0x98c1a785f1044e 0x2b3c42182871a62 0x224c3f887e510ae)) (q (w 0x1bdc44b888b112a 0xca436086d113a2 0x7bc2158239044e 0x89c4be8abf054e) (w 0x2b6417a41ef8a9a 0x1ec42b980130906 0x1b43ac821f03de 0x674116810712fa))))) (q (q (q (q (w 0x45c0a280bf028e 0x8e60a884d900ae 0x1a1450a8b7b0d9d 0x7bc2b680a51daa) (w 0x89c11c83f90dd2 0x41c4be806d0eb2 0x2fc0a3819d045a 0x136402b8117028a)) (q (w 0x2fc11e41ef82a2 0x17744338227028a 0x45c0a38a53145a 0x3734564423992fa) (w 0x15cc3df81691d42 0x111469642478f62 0x162c34f885d0b7a 0x2ef452887e90fda))) (q (q (w 0x19c410186150c52 0x12a424e86a700b2 0x226c2be81c10876 0xecc56f8a590ee6) (w 0x177411c824714be 0xf7c5298a2d10c6 0x25f40088759025e 0x1b043688117028e)) (q (w 0x8e62a682270652 0x142c445848d145d 0x5341cb8bbd1556 0x1dcc33886290e5e) (w 0x16220a6c3290da2 0x98e1bf86f71b7a 0x1ab402c8203029a 0x12a424e856d0d4e)))) (q (q (q (w 0x9942a581c10876 0x8b44be8011157e 0x1b043688147033a 0x8e42a682270652) (w 0x1d6428e815d0a56 0x4610e8117020e 0x142c022836d122d 0x1bdc44a88430b12)) (q (w 0xca436086d113a2 0xfe4009821f0a86 0x147400886e90ae6 0x153411c81ef0a56) (w 0x674116810712fa 0x45c0a280bf028e 0x46113806d00ae 0x17c44e8855f1775))) (q (q (w 0x4a022c2a71ad2 0xde20a6c5430a7e 0x54410f814d008a 0x4456589eb0a4a) (w 0x1b43ac822700ae 0x2fc0a3810712fa 0x3612008c117028a 0x1162b98c950d5e)) (q (w 0x198c2f9847f02d2 0x1c5c4b88831143a 0x15e03086510eda 0x28fc016850514b5) (w 0xe3202bca2d00ae 0x15c40b4415183d6 0xc941f4415d8aea 0xa2434c41ef86c6)))))) (q (q (q (q (q (w 0x215c56783db1842 0x14b443c8877155e 0x162c6e286770a66 0x12ec38386c50c2e) (w 0x87e2ed86410da6 0x29d2116c01f1dc1 0xdea11cc5db0bca 0xb5c3de831b041a)) (q (w 0x1cc033809c8513 0x45408582991276 0x20141448c650636 0x29ec41080b106f6) (w 0x1e4443d88bd01ba 0x1bac39d82d7060e 0x23b404e42998126 0x56c047820d051e))) (q (q (w 0x21cc17e8a1100e6 0xc6c090811b140a 0xf4437582d715fa 0xa645d088b91abe) (w 0x6740da81ab0376 0x182047c3df0126 0x484439809d96b6 0x1bac1e883010236)) (q (w 0x1d43f18162851f 0xd420b1c24d049e 0x1d3c12d88730166 0xa24106816306ea) (w 0x28144ef83b10602 0x29c2059c8db0dd6 0xc6c40282b903d6 0x184059821300c6)))) (q (q (q (w 0x23740d081a71172 0x1bac0ce82d7051e 0x2a72059c3df0126 0x24ea0b1c2d703d6) (w 0x21fa0d3c9051722 0x58c40e810b16b6 0x27a404783df0126 0xc02047c0610166)) (q (w 0x694375890507a2 0x24ea059c08f035a 0x277c10982fd01aa 0x2bf46dc831f103a) (w 0xb5c05980610602 0x2ce04781a50dd6 0xc6c106815102b5 0x1bac16b82890f7a))) (q (q (w 0xec20a8c06107a2 0x184075882d041a 0x6940a8892f05ae 0x27400c4151811e) (w 0x54448281210236 0x23c0d281ad0166 0x25040d288f2811f 0x464092809d9742)) (q (w 0x95c57a882c8167 0x62047c08f05ae 0x24120a8c87f036a 0x246a0b1c1b50356) (w 0x1e440b186130342 0x23c39d8307025e 0x357c65288f2834b 0x23e04781a503d7))))) (q (q (q (q (w 0xa7a0d2ce6700c1 0x93616b89cb1042 0xa2643f81ab1275 0x26720e8cea903a1) (w 0x42c14481ab16b6 0x24c2144c111022a 0xa244a081b5034e 0x44408a810b03a2)) (q (w 0x233c0d8891a834f 0x2f744508af71176 0x38409f8067004e 0xf7c0978093033a) (w 0x12cc43f4067834e 0x37409f85b7049a 0x193a126c12f0126 0x69446742898dca))) (q (q (w 0x19c126891b0362 0x6961ef819d034e 0x542147c96700c1 0x69406881519c16) (w 0x93448d81b1119e 0x69c1ef819d1282 0x54445d41a580ce 0x19c06e80d102c6)) (q (w 0x19e0d381a512c2 0x246c06e84a7027d 0x6040d081ab03a2 0x19e0ce81a700ce) (w 0x233a068c2d7051d 0x23ca09fc8b90372 0x20b20a8c1b70376 0x1bc40928db91142)))) (q (q (q (w 0x696033809d05ae 0x69405381b90271 0x200c65140a780ce 0xdec03a887f071a) (w 0xa7c1e380e701aa 0x2ac144831f1142 0xb5c4b88a5b0dca 0x328c135838c81ab)) (q (w 0xdec4ca8075037e 0x228414f80e7140a 0x1b940558289063e 0x3540dc809311fe) (w 0x23c0ce83df05ae 0x4fc04e80a702ca 0xc6a03ac06702a2 0xa7c1bd802716fe))) (q (q (w 0x208453d82e100e6 0x281443986e5004f 0x59416b809311fe 0x1b94073802680e7) (w 0x6e44b88a5b148e 0x1d4090811b00e6 0xb5c04e8151027e 0x29c033819d07be)) (q (w 0x1ce5ae8060804f 0x22203ac21300c1 0x18041c6407780ee 0x19c01381ea8113) (w 0x29b45748a78804f 0x65a033ca95151e 0x2c02047c56f0ae6 0x3b0421f40938bf2))))))) (q (q (q (q (q (q (w 0x17f403040a780c2 0x35612b84148157 0x21fa08dc50b105d 0x1b8448441218a06) (w 0x115422d84610f2a 0x4e643f888704ae 0x4e4757804f0535 0x95c22a846108b6)) (q (w 0x7f42cb882e8273 0x35420d843f0126 0x8cc412893a8127 0x2d2c3fc82bd152e) (w 0x24c41586c705de 0xb3419280bf06c2 0x21fc1e68c2d0032 0x95c06a843f1cf2))) (q (q (w 0x6609c88331072 0x219472484af1211 0x118422d843f0032 0x1f1441c825708aa) (w 0x6612b841901aa 0x35426c85031d41 0x20e400c88730832 0x2602049c25708b6)) (q (w 0x10fc00c88731d46 0x24c432883910fe 0x24e37489748033 0x14ea09cc5750b21) (w 0x54409f4197893a 0x54601689b4827f 0x10d20d2c02d081d 0x1b4440c41a78ba6)))) (q (q (q (w 0x6de07483588363 0x4f20ddc4530629 0x1b445ed413d8dd2 0x7f61e282b4837f) (w 0x1752109c71110e1 0x95c0ff424d8d9a 0x9ae3728a0e83ff 0xa5a11bc331046d)) (q (w 0xb461442898da2 0xa5e1b18b92851f 0x20d214cc6d70f1d 0x10343e4429b8db6) (w 0xad61968806854f 0x1542178c6cb111d 0x68419f42f58d8e 0xc5619289548603))) (q (q (w 0x1e1219fc6490801 0x1a5405d434f86c6 0x86e4e3821a8177 0x25a21a8c7730ce1) (w 0xa0414243598da6 0xa1619283728503 0x2b7a1aec325162d 0xcbc55a436f8d96)) (q (w 0xa0e36d828286e7 0x1821b3c6c306cd 0xae403042b7856e 0xaee15d80608573) (w 0x1820f6c1ed00c1 0x17bc03042c18582 0xb0e161806086eb 0x182159c2b300c1))))) (q (q (q (q (w 0x1ac03042b18562 0x1a6034806080d7 0x182031c06300c1 0x834030422f845e) (w 0x83e1078060841b 0x1820fac1f500c1 0x8ec0304235846a 0x18611f80608477)) (q (w 0x11b211fc3b30361 0x1c7406a841908aa 0x4bc016856b08c2 0x6600c822b1442) (w 0x35600c8b8310e5 0xc62115c0ab1985 0x4844394379842a 0x29c43241218032))) (q (q (w 0x352090ca210242 0x19621bdc06b1716 0x1d406a43878de2 0x1b946b78319181e) (w 0x1acc07381f6873b 0x644127807a83ef 0x1ee073818b0796 0xbf4171857902b5)) (q (w 0x13c4fa40e781ce 0x96a0c8c02d11ee 0xd62127c2bb0566 0xd62159c8b510be) (w 0x55443b8857159e 0x204c24c844f012a 0x190c21784bd0566 0x556258855c812b)))) (q (q (q (w 0x352171c3631cdd 0x1ac312822f139e 0x1740218134845f 0x1e9442c827b05a2) (w 0x162c1a78bd717b2 0xd8c17786a10d36 0x1b5c18640438d8e 0x10942d8405d8746)) (q (w 0x190c12e427b8c56 0x163c1ba85aa84bb 0x51c08a80d485fb 0x6c1a4434f8a26) (w 0xa2447780fb03fe 0x1fc429381b1177a 0x54c2a688970c92 0x1b2c36085f50dee))) (q (q (w 0x23845188a030cd6 0x3520a9c3290766 0x119c3d587d9015e 0x1fa42b18aaf1452) (w 0x80c21c8bbd0822 0x19b42e385e70b8a 0x95c31f86490c8e 0x1c1c5198a030cd6)) (q (w 0x174437683b31476 0xd6c17243498b1e 0xa2413380fb04ee 0x1f9455781b1177a) (w 0x2c2c45b88af0fe2 0x2d7c2ef858f0692 0x28c437681530ba2 0xb3419483b311c2)))))) (q (q (q (q (q (w 0x19ac365873b0d82 0x28ec3838a331406 0xc64747847c82a7 0x1c1c36087230a56) (w 0x1ddc20142678cd6 0x28ec1a9836313da 0x3540fa823a84ef 0x2b3c19e854d03d2)) (q (w 0x18fc13b8267113a 0x171c05b829d00e2 0x2d7c10a858f02e2 0x1b2c39d86f30ba2) (w 0x274c3788a3b0cd6 0x143c516407182a6 0xb7c150417191de 0x13e44be831d0b82))) (q (q (w 0x1bc41cb826908b2 0x1632133c1190b1e 0xcfc3e984c9059e 0x191c2a6856309ee) (w 0x4641338b0b08be 0x28bc30a861d02e2 0x28cc5018d0905e2 0x2b3c4468aaf0de2)) (q (w 0x1b2c36086f71116 0x13bc06780d484cf 0x4640e48ddf18ce 0x27b448b8171019f) (w 0x1c4133836306da 0x1c60a989d31476 0x110c2b1856908e9 0xce41da83af159e)))) (q (q (q (w 0x1bdc32088e11116 0x1b040388d9f1462 0x28cc501866b0d96 0xfe470340719476) (w 0x464378831904d2 0x2abc50a8a2c82e3 0x5c41cb8b0b115e 0x33c48b8a310c82)) (q (w 0x7b439440cf93a6 0xadc21e80d506f6 0x8543ef89831716 0x27b44778119019e) (w 0x274c03883310666 0x1b2c5158a3b02a6 0x1ac489407184ae 0x23cc0a9c119019f))) (q (q (w 0x19ac10a8b8b0436 0x142c288832913ae 0x6c460285f48437 0x13344eb8a5d0766) (w 0x225c3f8850b0dda 0x1c42f2821b0dee 0x99e36586c11c92 0x2832134c51108d1)) (q (w 0xc7416f81a901c6 0x4642668307072e 0x6a45508a5c8353 0x34ec13481d90a9a) (w 0x222c56786ed0a16 0x1b042f2821b0dee 0x392403882670d96 0xecc00e81dc8353))))) (q (q (q (q (w 0x1904470844308d6 0x222c567888d155e 0x294c38386cb0dee 0x179428888eb0a16) (w 0x26cc27a41dd8d82 0x1d0c078854d0d3a 0x1fc41d981b106de 0x222c5678857112e)) (q (w 0x190436586c10dee 0x153421683588437 0x1bc408c81d91b96 0x240453b821b13ca) (w 0x222c42b8acf03ba 0x179436586c10dee 0x420eec0710a22 0x9a60a982678c4a))) (q (q (w 0xc6213bc4cd0496 0x397214ec075024e 0x1bc42668dcb0382 0x275c13b88f28543) (w 0x77419889890652 0x1c428585110352 0x1c42858a3f1c92 0x392401e40719c92)) (q (w 0x6a64c489ec807b 0xc040eece791235 0x28b215bc1a90662 0x1c401e82b70bca) (w 0x387471142b791e6 0x3a8471c84db00da 0x275c37881190382 0x3c40d842cf899a)))) (q (q (q (w 0x136c75081c10766 0x1bb44be87f11c46 0x86c37b8a53112e 0x1b0426682cf0652) (w 0x23cc51685e50d96 0xade01e8071056e 0x136c167c0d301a9 0x704172c6971c72)) (q (w 0x25f43f881b101e2 0x1bdc51888970dda 0x1b0419483b30436 0xbc6266866b0d96) (w 0x1b40698e1d0235 0x70434b8e3909b6 0x142c4e986f10232 0x1844172411b899a))) (q (q (w 0x15b45af897d0b1e 0x27b408d82f10ba2 0x133473c89171cb6 0x19ac15b850b11de) (w 0x28b2038c03d00e2 0xade287811b8a22 0x8fc4eb407180e2 0x3a3211fc0f10232)) (q (w 0x8fc4eb8aab0652 0xb9636086cb0232 0x352178cb530291 0x35218ec1150216) (w 0x2562199c10f0212 0xa6c37b433981be 0x1b342ee82f1065a 0x1c6c52989d700d6)))))))) (q (q (q (q (q (q (w 0x6240ca842d01e2 0x5a42b98aa70382 0x133451682030672 0x297435e80df0dd2) (w 0x93c394429b9cf2 0x2e1c38c8b950066 0xce626689711a1e 0xdac50481f1179d)) (q (w 0x1ac178832d03a2 0x177419c83970d7a 0x294c4eb8c150d9a 0x126c25280f10e36) (w 0x70432b8189032a 0x13345168573154e 0x297406f88250dd2 0xce64798a3f1cf2))) (q (q (w 0xa6c19c895902d1 0xe244798a3f01be 0x23cc51f80df099a 0x37c26683888537) (w 0xcf67248a3f0673 0x13340c4854109b5 0x392451f829b01be 0xbc219fc11b11e6)) (q (w 0x305403588cf056a 0x126c252871b13ae 0x15cc55381c1032a 0x133419f813d02d2) (w 0x1af4412894101be 0x29642f28e7914ba 0x1ba4516829b067a 0x46c4798e49147e)))) (q (q (q (w 0x5e465788848537 0x189c0a4830514a2 0xdac661806b03e2 0xe8446781d114ba) (w 0x27e460a81010db6 0x128c078871b13ae 0x65472f849b094a 0x1b7c2b98aa70382)) (q (w 0x13c4f8802d14a6 0x22120bccacd1282 0x189c01a8a51083a 0xdac4678cc303e2) (w 0xe840a4819d038e 0x257c03e806b0db6 0x46408b871b13ae 0xb4529897101e2))) (q (q (w 0x1f0a01ac04f13e2 0x1d3437f407d8742 0x1f44eb829d056b 0x3740ce86c506c6) (w 0x18940a28147017e 0xd456584f90882 0x27c436f895114ba 0x5a45668941009e)) (q (w 0xb409e8a2d02f2 0x13b415a8318806b 0xb408c819509f2 0x1dbc52c41798dbe) (w 0x296c2668035056b 0xe841b540358536 0x274197804285e3 0x27c2021c6170bae))))) (q (q (q (q (w 0x1f94021833d9bb6 0x2ac52c8ae910aa 0x1b7c52a8a0b0e02 0x10e479802d14a6) (w 0x120c5288adb14ba 0x3ac26c841d1c2e 0x5a41c48545017e 0x28b475c81af0aee)) (q (w 0xcfe266802d027a 0x107470b804314a1 0xe242a280bf09b2 0x13342bb857302d2) (w 0xd2607484648087 0x27c46ae8d6d14b1 0x1b7c2eb858b1bca 0xd66516802d14a6))) (q (q (w 0x1b6c19e809d05e1 0x173421489c713ae 0x294c4a0835914a2 0x255c295802d01e2) (w 0xbc6616841d12e2 0x376c4f88d5d0569 0x10a452885d70b16 0x1074178811d0126)) (q (w 0x255c2958349185a 0x1b7c4b880431cbe 0xb409e8a2d14a6 0x11a021c33f099a) (w 0x56c0ba88cf02f6 0x1acc0fb88850606 0x9bc1128d0f14b2 0x164c6b1800900f6)))) (q (q (q (w 0xcfc5168a5312e2 0x3ac616841d0e3a 0x5a455384a30ae6 0x133402181870a8a) (w 0x11e1ef802d027a 0xc1c023886b14a1 0x34dc590404794b6 0x11c19e407b823e)) (q (w 0x2a9c21d807b13ae 0x3ac2a28c2d02d2 0xb409e8043030e 0x10e52d833f099a) (w 0x151c56d80e91819 0x10c52e8af3168e 0xa6c52d8035099a 0x10e70288f2806b))) (q (q (w 0x522023c0351551 0x221446781c7094e 0x13c4f8876f14b2 0x294c5618a5101be) (w 0x296c0238a2d005a 0x1f54394407b8536 0x233c15181c7094e 0x32744b9867d0406)) (q (w 0x78430b885910f2 0x294c055829714b2 0x37c02789f1005a 0x137435c84d10ba2) (w 0x294403d841d0896 0xd451f8ac301be 0xa6c52d8047145a 0x1c0414d8a5b0c4e)))))) (q (q (q (q (w 0xd614d8a5b0dbe 0x1c6a023c6c11679 0x84c1238ea10c1e 0x27c426689710c6a) (w 0x24e24a8a3e80f7 0x3a820adc6df0dd2 0x27c43df8ae11626 0xd4c1b6836114ba)) (q (w 0x1b045e44175899a 0x25f47508eaa830f 0x4820fbc4cd0312 0x89635c84d104d6) (w 0x5be0d08c3902dd 0x512123c6271a01 0x2094049426b81ca 0x12fa15ac9410537))) (q (q (w 0xb540f088cf10f2 0xbc652c861701ca 0x25cc46784a70c95 0x2bea181c1e110f2) (w 0x2ea419289d700ea 0x388c312810f028e 0x29641b482f10606 0x2ac5618a51145a)) (q (w 0x246c15a8d010c4e 0x28b2087c941006a 0x174c52c42b58bba 0x296c1238da114a2) (w 0x43e08785d1056a 0x43c529802d0535 0xa8c394410f9282 0xbc60f88bb08537)))) (q (q (w 0xfe43a6831913ad 0x394232807d0e36 0x352405f80e31c46 0x6844b884cd027a) (w 0xda437f8951005a 0x2012181c91b1586 0x78c18c87290572 0x3940e7808500ea)) (w 0x5140a380bf1c46 0x42c971045e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4685909879624235917343),(1,51510039270701650262369069227596488723),(2,28317910084321058956377862563986749229162681122820),(4,819742003801809029),(5,1148522920622260345),(6,119860593524869),(7,702645114753835061),(8,64987511306076126002077828),(9,119860593524871),(10,1031441972680376372),(11,119860593524883),(12,84122438516868),(14,7181353014),(19,100609676443681),(22,2040039),(23,117658012811350),(24,108312164221061),(26,17114046560),(27,314470925933374897526504087590),(29,1753254225954763819422961832527388271059811970501207703556),(30,1753209),(31,8781695141205171814550),(33,10201333847),(34,77077913376038259464462529),(35,299612923976718982684141150237),(39,16711688345),(41,103364361871412),(43,1148550411634352224),(45,14765039668),(46,93696436785893249061896214),(48,127555161342088),(49,9731907719),(50,17047683198),(51,881490084058976288200092270660),(52,9731907717),(53,10268778629),(54,64987511306076126002053174),(55,127554490237064),(56,572023680713269279),(57,100615247142964),(58,12282290311),(59,515045019694647706352442474631),(61,77078356084376429356908608),(62,287221736372633977464543240212),(63,14020088505352818434077),(64,77078356160951919358484642),(65,389300641935207681905832873525591345864708),(66,1563329552022690451693148247846573958647457184883178995772),(67,136349643374689),(68,103366375350324),(69,1134959887018074165),(70,1135028616763678876),(71,1148549861341847756),(72,3210026233041367851037),(73,16644751456),(74,21103786602893413711411749101846954001),(76,673467491848248150193405566990),(78,86871619674145),(79,515045321926098099812703469702),(81,515036254871729991605453324304),(82,1135033558257049705),(83,1121514514514231428),(84,126450683093017),(85,16712081641),(86,1491011),(87,8523427206779433664659),(88,9076662876008936013876),(89,968374535332569121),(90,1085494519158989007),(91,8560329705974398378119),(92,2393485284176568275008928950255638),(93,7261734061884462672133291944763462),(96,2150098845719558013830939430526982),(97,231979223474086450316355096172058013672210891461009412),(99,87971467567254),(102,9408979025201693687970),(103,10268885125),(104,118209782014004),(106,9798992004),(107,131951932645510),(108,10000425012),(110,86321931657268),(112,84122639835188),(114,10268876852),(115,5172623577998466791985597316636724),(117,10537312308),(118,10000310324),(119,7748766888976957276835357435682910),(121,172884213875445638384442215364310881337410),(123,14093884498192558989367),(124,14020097521899533074492),(126,279807395833728110513388732462),(128,1148557009912447198),(129,2576168112700127735912759235444767),(130,1148524020670759033),(131,106113409425558),(135,1148502024061984798),(141,8120959001),(144,80273342496888),(149,963857191877664901),(150,100063679094838),(155,17047003262),(156,118211392823431),(157,138548733771828),(158,140203169374423),(159,83572547919905),(165,2576175539735826751408600114266141),(166,139103053660295),(167,38388006967746290789048373),(168,136903627292819),(169,118209782161541),(170,106389641527147772424486943),(171,139646433239065),(173,17114783840),(174,1004420928095117408),(175,995397782834741403),(176,326710787595978910934708934924408722735250),(177,711654509541597217),(179,135802303840308),(180,119860593524832),(181,7708078258839841491549495354630173),(183,25942836127355921462632722268036149248402267545620),(184,1035946124547383449),(185,120960708747417),(186,9408807804292408188957),(187,96716463925153882997776413),(188,77078208447370699675721881),(190,12013690932),(191,314471831225602389870454767636),(193,26125523834744543262775689672621798926481331822614),(194,1148548762098712766),(195,2535600817613114880782979064832020),(196,1148544913002610895),(200,136896043286552),(201,12214804534),(202,999917328870596761),(203,1117015317967151224),(205,139648178307169),(207,84931724724296524608495638),(210,136904097587406),(211,13208377720165559361615),(212,12885893184),(215,1148554808607236246),(216,11437526295343385714710),(217,711654512695975969),(219,119860593139845),(221,1085494519159013581),(223,11437526291494960676886),(224,1108003719927685270),(232,86871082803233),(233,968361341596410004),(234,1032505465981772407868576161845),(235,139102650605716),(236,122060220588185),(237,16644751385),(238,1139528913493164060),(239,16644751480),(240,126035977494082992298827836),(244,122060220588179),(245,85772108046369),(246,11611185285),(247,96718677547956825695363104),(248,11074052148),(249,15369281588),(250,15369281669),(251,9408979015305618727008),(252,1139548160517578940),(253,8707908163813708087502),(254,1148550409084174511),(255,8855477608954727702660),(256,309517654397566402960028041248),(260,1022576255735541137062188507191),(261,314470925933374893678549016607),(262,12282355879),(263,11745419399),(264,15503581351),(265,77078356084380281809150114),(266,15503646887),(267,77078356057357582922604706),(268,136903627685983),(269,35725578552354923345286464728943992863),(270,118207768846472),(271,21104030014092485154350856366438498357),(272,9298140913327571935365),(273,1035927981531652230),(274,75263417621252625937760376),(275,12953264180),(276,309519165776233357734605922340),(277,16712081623),(278,1365185175439756402694),(279,9076847523593859547273),(280,762606125262424594248332877869),(281,139654150996065),(282,15637717129),(283,93091752515155400356765716),(284,1117019159009239113),(285,127555161342116),(286,623958353643230144217634545684),(287,6288079337595894633935360311599135),(288,127555161325704),(289,139653412757623),(290,2654369087968549681109046117004307200334358409932783632390),(291,17114800357),(293,1035946124077375622),(294,4464598511229094887480),(295,132503634845858),(296,1026936174030127156),(297,348491518001465399547181101263222794846261),(298,38388006967746293205090369),(299,163),(300,15436669071),(301,102266259734690),(302,111225344855152483705151561),(304,765085332285368784425711026229),(305,326695000802488804364361491196500857258016),(306,1144036915731349662),(307,7933045813729995841668),(308,7933045813732009255047),(309,84122706968628),(310,968374536339898420),(311,14429757573),(313,837769598262722613),(314,34897343597547565584627032955580259486736526458924),(315,1035946124748710041),(317,1085495068914720932),(318,67103316016394208050987140),(319,7646782895130054670844387771531317),(320,2292169806059954760057502753415200),(321,8620969961438410917737639629439023),(322,292173496603562474858977927190),(323,11363739315200122454036),(324,93696215411453565665189895),(325,631419243840500862888850063522),(326,631423777755140872551546732710),(327,77078319285472674836906174),(328,105016045478050),(329,1035927977974374454),(330,633902378470248625573864153250),(331,801724854700613693),(332,108505778278839387553194006),(333,91270472073265),(334,118210252169351),(335,860288145685758111),(336,1035946124547383446),(339,32039854985043498058162180),(343,21103786600415720133422095515993243679),(344,11879702673),(345,129359748680723983330164806),(346,66527500755040),(347,991257),(348,11879686289),(349,16174686381),(350,792320012116377257676275900445),(351,963854440950669385),(352,16174817457),(353,16174686353),(354,105559626539072),(355,4990042279903893563856342966534277),(356,108202919607636518232317959),(359,84122639843460),(360,419245490366227134823456305071734728589318),(361,309520675531366173035708284950),(362,8855153311843909509172),(363,12282388532),(364,12550823988),(365,103366039732276),(368,97867541938228),(369,11363757335096324431892),(370,4361096920078766175952487689134111),(373,11363464596172608667668),(376,100615582687284),(377,6752197451547725799519),(378,34156213151735781605679149),(379,103364361756724),(380,98417364869172),(381,103914923008052),(382,129757876101284),(383,9335133495515099644110),(384,314473343821745464454160834589),(385,42374193294766987562029059999000961055),(386,103365100077108),(388,8437739917780722064221640073863206),(389,2576145825548512402421472335216657),(391,11843381716801947181111),(392,314463066513410183808938147860),(394,314470925970277376929588224038),(396,104465886920854),(398,100615582834820),(400,106115557187636),(401,932334193576419462),(403,14093884494345342033979),(409,87421443301508),(410,963836846482661433),(411,463021614547717266309927780396),(412,118211258589337),(413,38387896287281850947977286),(416,2535600814590800372283201424916533),(419,860288146155643045),(420,9187478466033005863061),(421,81922609283096),(422,9445818463007429746864),(423,824246703007793284),(424,626473226634521940825541714082),(430,292173496529775498564542390301),(435,440751388853116100960460701748),(437,309520675531379683284700364822),(440,124826276897675129070723119),(441,2576153250165031459983562138394644),(442,15638257893),(443,77380661164105355031191705),(444,127006345191574),(445,7932924201696649879686),(446,139100906020916),(447,131951059804241),(448,106115556941876),(449,74356870853012241870020660),(450,1107994922022486151),(451,968374537145335961),(452,14094540948),(453,139100905906228),(454,103366375276596),(455,1139542662422175796),(456,7084410015748688412725),(458,1135011021691519029),(461,96718677547955176494858271),(462,9224493537627877851268),(467,2576128490155799620174094575067180),(476,9335137974920974434463),(477,1026904286045216792),(481,869282149525799048),(489,38388006954214600514904086),(490,631421661876526472489854222494),(491,124826276857169123924754470),(496,9408947487359112798260),(502,10201538584),(504,968374535937269896),(506,136349643186200),(507,77078245480485829779923105),(508,1108003719927357575),(514,1153058404811571252),(515,131957436178623),(516,15369347237),(517,1031449124137525401),(521,139652339015799),(523,118210654445701),(528,77078245444448234050519202),(529,1459208065542299652),(531,2150187977402386592745276683116550),(533,125358017388676),(537,1116976276981866520),(539,14942250052158476574726),(543,131951194325124),(544,126457663250566),(545,14093884498193834369118),(550,2393485283571957786742675004956694),(552,15053020595190753755202),(557,932334193106534532),(561,96718677692073663508422681),(562,9187478466033005797508),(567,7261652348470038079608838326902822),(568,34897321296803696484846055595743661010020081106975),(570,309519165997544756919495245870),(571,115460348697398782632910958),(572,129661463572743782413180940),(573,132506655170733),(578,16175145189),(579,13208422760010325221414),(580,1085494519158644788),(582,13872496543862660833336),(584,886400735498763035597200941135),(586,2031703),(587,117657945514070),(595,10268844169),(597,126035128795205474451865645),(599,16980582641),(602,16711860310),(615,2576168112700828914875934930763838),(619,117655798030422),(623,1022576860013929463193937829926),(630,126457663250599),(631,968374535937269895),(634,122060220711062),(637,38388006967746293205008432),(644,136903559749718),(650,124826276857169123924820030),(651,824242854582845526),(653,124826092304153396034289690),(655,127558717841460),(660,1108003719121936531),(670,1148550411634647206),(672,131956228079773),(676,9445872513899338244253),(694,1139537162514931817),(701,2576138386119663353243921593606166),(703,16175145191),(704,130568674500338612504674366),(718,107598678058758090038738980),(720,9187302805307445731481),(727,314474552489441279634735104029),(732,14020088505353087230043),(733,314474552821352054828417941533),(737,7932955736241568268447),(740,8892375605649576943782),(741,140754199715892),(752,111225344864158031679070225),(756,21103847425351937793985840226546982932),(757,16624095218389588881104917),(758,9335137989766461898914),(763,9482765972355580854324),(768,11611185204),(769,96716463925156082222342161),(772,74357424376962979915284614),(774,127008492937366),(776,8560329705974398599375),(784,21104030014092485154350854717103857717),(786,10268778631),(787,16712016101),(792,8523395679379462021252),(793,90170222338100),(794,77078356084376432981581986),(795,105559626350617),(797,1080994217999302828),(798,1026906485068472348),(807,9372053975568166846516),(810,74357830281905344559308966),(818,15348263095205009743903),(819,1080995317645164718),(820,1108003719927685143),(823,6752310062980900307046),(825,124826276857168573095288894),(826,315820090238144329620608222284323846766624),(831,20771641897890264323698983542957973540),(834,1035913684323213340),(839,2535600816101920712779843645120541),(841,20771581025887237229109400102475399190),(843,139104328851662),(847,3416421),(849,2576168110282645202702860428959782),(850,38388006895667805359087654),(868,108505446021267780706549782),(878,9150553418602596302968),(887,1135012671898640540),(892,115458245516350257065689143),(894,631424986976103888760514003078),(906,115457101755155196991250463),(907,1153061708313092311),(909,968358042658701408),(914,1711436585126035516),(916,96768164659336),(922,631425893744305124420301193336),(924,76473708756679522944286908),(926,623979815286680679502962737308),(927,16979828788),(928,100616321007668),(931,1720444884026638398),(932,314470018906806646048475709472),(942,1153061708313116862),(943,2576138395792324455417543477428255),(951,17114800369),(956,16712122597),(960,1751936540138848260),(961,1035927981531652233),(964,14905469169393964777511),(965,1823994134176776196),(966,7932955736241568268423),(969,97020983006032652906577982),(971,3137845),(973,9150666049822886010953),(974,3481873),(975,38387453493340096380002329),(976,1157564208629153856),(977,14698127381),(979,3449113),(980,96718751587136349269319728),(982,262463237744553761983627837444),(984,140202431144086),(986,3547421),(987,720663361822556307),(988,3514655),(989,3547423),(991,1157565308946088000),(992,103366375186484),(995,1769972931565568044),(997,32702415028987521927355516848328005818250493804588),(998,118210654576692),(999,309519165776233375327597371445),(1000,1842030525603495980),(1006,3874383451892780332912934715129876),(1010,3547445),(1011,1153060604707446836),(1013,38388006967746293205024828),(1016,3547447),(1017,9076667382909312974900),(1018,90170221559859),(1024,3547457),(1026,1148522920622260386),(1029,16712081601),(1030,9482774994399517786262),(1031,314474553264303625318252920892),(1035,1139514621251829812),(1037,125908510998661),(1039,9408663734191759048854),(1040,97868145918004),(1041,1026940575902449812),(1042,140202162249881),(1043,77078097884006443927306402),(1044,38388006967746293205286972),(1046,801736402056486964),(1051,309519165702320283398980214801),(1056,314474552489378214395135647773),(1057,3514721),(1060,138546787590241),(1062,1121523861571182644),(1063,3449189),(1064,3481957),(1067,3383655),(1069,3449191),(1070,3481959),(1072,136905708413121),(1077,16711983319),(1078,9408965501757622247476),(1079,138546787393623),(1082,77380587633869427754893522),(1086,3481969),(1087,80273342496864),(1088,136903627317395),(1089,124826092412252981700476978),(1091,80273342496881),(1092,10779299433934358609316527681843013485578617552917),(1103,2576175538829538215069448933728281),(1104,1107986125392363572),(1109,3137895),(1110,125354258882692),(1124,1134992872366907445),(1138,140204713058509),(1141,548888),(1149,633902378470167539337678536756),(1155,1148557009375518910),(1156,1117012568181407864),(1158,124805576818740),(1162,66497672316802844511502468),(1168,15302025268),(1169,14020088505352482988085),(1177,9372081033455855132864),(1192,17114833145),(1195,1121518367771648162),(1196,14698127508),(1197,8194885795656482901275589967519776),(1198,118210789040263),(1201,9408956492909435781240),(1202,47152792874854010675699743),(1205,14093884489946423025695),(1207,13208440776058035019846),(1209,111225787599526599590420497),(1211,9408969986661927780404),(1213,116009483796532),(1214,1040449725516685447),(1215,14020088501504192159789),(1217,968382783818088601),(1219,93696104744499372399779865),(1221,86441664383096057816621070),(1222,1031445275578392782),(1223,77078356160951921304895650),(1224,1121500773101920308),(1227,9408965504507206557855),(1234,725163659088871452),(1240,314470925933374897526839713823),(1243,9371950407623902478484),(1244,136902150586440),(1245,887312490618208308),(1248,968377283910877236),(1249,725163654659670032),(1250,77078319127835138577318036),(1251,1080982120351064196),(1256,4464580473187998277652),(1262,115457101809206639527968799),(1276,707149264137011296),(1284,2454463750953809455402135918673952),(1289,140204713124055),(1290,14020097521897922011165),(1297,309521886338924824917369618461),(1323,83571004678216),(1330,111225861386506744799698991),(1335,138546787024920),(1341,103366039601204),(1342,11363739317949035880468),(1346,1148557009912299708),(1347,76774537867159927188332597),(1348,100062068129817),(1355,96716463916146683877253149),(1357,117660630065216),(1358,97867541979188),(1361,314474553079768622890031177759),(1362,314474552784620701765276704800),(1363,1148536116574019782),(1364,14362542176),(1365,3383607),(1366,14093884498192760234015),(1367,3416445),(1368,1139528913761910897),(1369,819738701575299126),(1371,1071984270166614182),(1372,126035128889807458127282244),(1374,1144014365272825887),(1375,139652943683742),(1376,21103462059577629325639993877820866582),(1377,140204443664480),(1378,824245053740425329),(1379,314470925933311831188131192863),(1380,1153061709319864540),(1381,1148539965200285846),(1383,3383679),(1386,1031445275578351822),(1387,4422035766125953499335997233741966),(1389,1148557009912430812),(1390,108203214782563847118823494),(1393,17046683673),(1394,309520072839492420532810653728),(1395,1157562001888608320),(1396,13134644792563942072388),(1397,9335133491116314910926),(1398,5645379301272462032926),(1399,120960708714548),(1404,1157494381789249600),(1405,1148518521434792086),(1406,1148518522240098454),(1407,1049444274347475008),(1409,106691983495862892808781844),(1410,131948912320599),(1411,15827743316089871400992),(1413,14093884498194169970750),(1414,3023169),(1415,124523528879920601868279825),(1416,14093884496543291547703),(1417,9445881522746920943823),(1418,139104932995304),(1420,9408974522700772114580),(1422,1040435979809603750),(1423,93089686457302246463143956),(1425,3137905),(1426,968380033428299924),(1427,16712007863),(1428,262470492037476332793191841836),(1429,17181909207),(1431,17181909175),(1432,103364630306868),(1433,12617670708),(1436,1026936177587101844),(1437,14765711508),(1438,299616552193046385068060434461),(1439,17047625854),(1440,1076464776828543126),(1442,14094316844857841688631),(1444,108203030288100962167349295),(1445,3416373),(1446,9445872508949925167261),(1448,103366039478324),(1451,1080989263015518304),(1452,111225344864159682825822285),(1455,131956697145449),(1456,138553297854620),(1457,116010759012502),(1460,1112516666678870180),(1462,1148557009375387855),(1463,968358042658701342),(1464,15385147566806989807669),(1465,4990005140191114650248081272397877),(1467,1040445326731427912),(1468,314456417236916848212670988320),(1470,103366039642164),(1472,172882718493960285385667454614096216334391),(1476,2352920464364654436887582388518932),(1477,118209782268051),(1478,15348488268590047101008),(1482,115458989695109),(1483,2576175539735826751410799204630559),(1484,84121766518805),(1485,720662262310830213),(1487,74356280534697629862477956),(1489,5756068781163868618805),(1490,1049454174515920948),(1491,9445881522749001547998),(1493,138553766912117),(1494,1035927981732978822),(1496,100616321048628),(1498,93091568025198314727579684),(1503,93696104744499372399837215),(1504,11437553318590417379366),(1505,633902378211768997221594579055),(1507,2576175539736011340463570250334263),(1509,14020097521899197399100),(1510,8855464076159572877366),(1512,2352920464969264934159934936088608),(1513,2352920464969264934159934936055828),(1518,135800693096500),(1519,126456051982423),(1521,1080989263283986504),(1525,9408960974516347199641),(1527,2292179711696774801765023678332960),(1528,7748321630426986422324),(1532,79172421296209),(1533,21103847425351937794003856275733217300),(1534,14093623317),(1536,1044961022799282309),(1537,9408965508355497320607),(1543,1126035161940942995),(1544,13245334264205454065726),(1545,9408947493956987871391),(1548,716158662683574420),(1550,111225344864159682556985361),(1554,96718234826099057001496593),(1555,7084252354570109820981),(1558,14430011540),(1559,96718234970215894479208465),(1560,9445818464106941358256),(1561,14093884498192559169598),(1563,14093884496544566927454),(1564,2150128559605231334346751075393563),(1567,128107198849172),(1568,1144019871287582878),(1570,11437553318590417379350),(1571,118210789040275),(1572,9150553435095270719608),(1573,111225344855152483302383633),(1575,314470321470415540720478142508),(1577,819741998432395327),(1580,2576145825245948775514051426123793),(1583,108203399286036679835312198),(1584,703177750965524787600768081940),(1592,9445872513900143747260),(1595,136904097587398),(1606,125352446599264),(1607,108203214782563847118823462),(1609,963870386419851397),(1612,314474553264218049226603929629),(1614,13208332683068834390054),(1616,314465182133594509959883964448),(1619,16643711001),(1621,314470925933343368481358725158),(1626,9297978754048064987190),(1627,824246703410585736),(1628,1134992872836702269),(1632,140754200363223),(1633,16712007895),(1636,9408884439714383716527),(1638,2352920464364654436887582388551712),(1640,14093884496544365289527),(1642,8560320698773868290181),(1643,7268737825104515448904),(1644,14093884494344469831742),(1645,123314603042287727034376258),(1650,1108005919286091926),(1653,2576175541549990419747866755711056),(1655,633902377990552206066352316566),(1656,8523395679379461947524),(1658,9150589481488032718968),(1659,309504657153562302308401053728),(1664,17114800360),(1666,96717644530285399425548319),(1668,14020097521898996146236),(1670,14020088509750529458235),(1672,9150553421901131186296),(1675,13208364209366677250121),(1683,9298163434072474353694),(1686,107598678076773038438522948),(1687,309519166034501308107826266180),(1689,120960709066900),(1691,108312969494662),(1693,127008022913159),(1694,111527760786504077349265446),(1695,3630843492550252590881065905946646),(1697,118207567093831),(1700,1135026966958932116),(1701,995374690807808016),(1705,74961592138865116760277112),(1708,74357719596934553157623974),(1709,11843381719552337100862),(1711,702645111263600673),(1713,125358419640452),(1717,15089945617330784911409),(1721,108505446021268330798006310),(1723,1004420922859913246),(1725,135254830145734),(1726,111225787599528250737033264),(1728,127008492937414),(1731,869278850655330440),(1732,1393957207461124122863912534668262649907879961),(1733,97020650734929353638297622),(1735,126459139006569),(1737,15436906723),(1740,11437661439067005837365),(1741,9372081033456257990848),(1743,131956831363177),(1745,136347495702553),(1746,16643792921),(1750,16979828883),(1751,93695551342177711003418671),(1757,131407076188294),(1761,5903647235698736742416),(1763,1139547059999326328),(1764,115461677007078480159907902),(1765,135254360244374),(1767,9445872513900143747292),(1773,140204444410049),(1774,1143996227424518168),(1776,14020520895449146540148),(1778,17114800321),(1783,139104933036225),(1785,14362288225),(1786,139104933036273),(1790,13758783636),(1791,93091568025199964062130196),(1792,712729),(1794,6443163673),(1795,9076834030390988685446),(1796,2576128490155799620174094440783916),(1797,87421443252359),(1798,108203214796074095909396553),(1799,14093884491596093440062),(1801,10201260056),(1803,125908712800453),(1807,139104932782273),(1809,84122639843424),(1812,14765711556),(1813,125356339265668),(1817,96718751334932021088870425),(1818,107598678099293235598630948),(1819,1107989974488637606),(1820,14765670533),(1828,991319),(1833,114852638899398225093468189),(1837,4685909879623765975069),(1839,1108007568553951367),(1842,136904097587335),(1844,9335137996365948010660),(1846,2353039321721917269672125079879748),(1851,139102315061401),(1852,139102650605721),(1854,138003609215111),(1855,14362288224),(1863,116011228913830),(1865,71939646596776409689276550),(1867,111225344864159680946511889),(1868,1135039063399170237),(1869,1108007568822427783),(1872,139103053660256),(1873,139104932995287),(1874,139646433435735),(1882,96718751334932021088878623),(1883,1080990367291875392),(1884,136904097587350),(1887,4686035998006323879967),(1894,1044961022799651021),(1897,1035933475532513344),(1898,1144040757646008425),(1899,1035911485299957784),(1900,120960373203097),(1901,9335088447419096809500),(1902,124826276857168574034927678),(1905,1157564208629350464),(1906,2352999694038547350184795199275037),(1907,83569393983560),(1908,10201342039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722622 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5140a184a7039d 0x275c04880e5067b 0x294c0c083df010a 0xda40558a59005a) (w 0x1b0c1818a3f1236 0x34043138a511586 0xaa419b408594b6 0x2d241c985310a72)) (q (w 0x20841b383eb034e 0x1ae43fc885914f6 0x324c072825103c2 0xf7c18383a10122) (w 0xda42c581a10302 0x7b44028e8e866f 0x38dc12d433f987e 0x1ca415c82b1100a))) (q (q (w 0x32740e78203067e 0x78403588590292 0x4540858e230242 0x28fc042833713ae) (w 0x29641b486c30606 0x17440558a511586 0x3404313895114a6 0x25c45058a5b005a)) (q (w 0x6041ef891b14aa 0x13140504085945a 0xcc40ba87dc8143 0x3945cf829d0d82) (w 0xcf405f80d31c46 0x25c408c8dcb019e 0x11a181c3df1236 0x25f40ba8a530bba)))) (q (q (q (w 0x11e2668e2301ca 0xd448d81a10509 0xb8219bc3a10da2 0x1b4419b81f11a7e) (w 0x1c6c07883a1065a 0xc0c4eb8047067a 0x60448d8a2d0342 0x2147248a3f07be)) (q (w 0xcde01a810f02b6 0xcdc1a983611381 0x11c1ef833d022e 0x6040d0830313ae) (w 0x56c0428e49147e 0xd448d810f145a 0x2161618240808f 0x123405f81e11119))) (q (q (w 0x24a087c32913a2 0x24e02389f1009e 0x2b720adc3f90445 0x167422282711786) (w 0x1f6c3f0885710a2 0x78c2428bb514a2 0xe540ad872900c2 0x1b044b884030102)) (q (w 0x1b34160876d0dd2 0x246c0ba8a530bba 0x9dc4eb8329099a 0x15c0498035145a) (w 0x27c40278a5b044e 0x4443f4081808e 0xf140ad872903da 0x1ba410e8081020a))))) (q (q (q (q (w 0x296c13b84cd0582 0x27c402b8093009e 0x1c6c7034011808e 0x1334008806b0c4a) (w 0x1ba402389f100ae 0xe240b440118126 0x1ec426a81c11c46 0x1ac312871b01aa)) (q (w 0x300202bc0930dd2 0x2061ba858f03ea 0x2045288b57021d 0x297408c89d70da2) (w 0x8740fb814510fe 0x25f452c81751c46 0x296c11380351236 0x24c02389f1009e))) (q (q (w 0x24c26680570022 0x1ec7508874820b 0x133438887bf1626 0x275c0a9806c80f7) (w 0x2742036c4cd13e2 0x2974036868f17fa 0x17640ba84cd00f6 0x296402b810514a6)) (q (w 0x13c52d80930022 0x282c02389f1044e 0x296a008c0351236 0x444798ddb0236) (w 0x2e8c1c4404793e2 0x2a9c2bb8169058e 0x13343748dcb18ee 0x110202bc02d027a)))) (q (q (q (w 0x1b62298389001e 0x128c4ab810116c1 0x25c403681690ae6 0x1ee016813d099a) (w 0xe8436d80f50d25 0x250443689d70656 0x119430b85770e96 0x3b452c8a511b26)) (q (w 0x35243b4862706d2 0x25445958cc31586 0x246c0d684cd12e2 0x233a049c02d14a6) (w 0x29440468837013e 0x189c0128e3914b2 0x2b0c43f802b0ed2 0xe244a88b2b1986))) (q (q (w 0x5a4093811f039a 0x31dc55380570aee 0x24c197807b1b96 0x144452d802d027a) (w 0x23cc01a891b145a 0xf7c26686e90022 0x381451f4025808e 0x4600888f3004a)) (q (w 0x9626d8de114f5 0x19da015c11d10fd 0x212c43b8ae90896 0x86201ac6170bae) (w 0x2b3c4b78443085a 0x2964320803510ae 0x387c5958a5d0eea 0x28fc0088a5f14a2)))))) (q (q (q (q (q (w 0x296c0168a530a0e 0x28fc4358a2d0a22 0x28b42888a5b0a0e 0x1c44a0403593e2) (w 0x296c113801114be 0x27c401a88f3009e 0x13bc11e89d6808f 0x37c71185431236)) (q (w 0x385c1c484d9017e 0x89c2b8857502ba 0x714266804f14b6 0x15e01a88f313e2) (w 0x215c5678c5f0e85 0x19040cc888b072e 0xca452982590dee 0x13dc21689d70dda))) (q (q (w 0x89c36084f503b2 0x17940088a5f0d96 0x13c52d8a2d099a 0x11c08989f1038a) (w 0x2bb203dc03511e6 0x13344118e230c4a 0x15d42b881130302 0x1794023807b00ae)) (q (w 0x23cc0278a5b145a 0x11e52c89f1006a 0x11dc2a6820308dd 0x190442b8acf01de) (w 0x1ee266826880af 0x1ec7118b25136d 0x46426681d90382 0xd447980110de2)))) (q (q (q (w 0x26dc13e407b93e2 0x133400889710e36 0x23cc035808d9c46 0x1ac4794093806a) (w 0xd140af409f806a 0x358c05e87a118e2 0x1a9c35684db1a92 0x1c6c43f81070382)) (q (w 0x11c049845d013e 0x23cc7118b25099a 0x1232023c9f1006a 0x1b2c2148a510bc6) (w 0x13c52d82270652 0x275c26e821d01aa 0x2aac44584cd00f6 0x25041138145047e))) (q (q (w 0x13c52d8e23164a 0x297c4f8803511e6 0x11e51680470022 0x1ee00384cd04cd) (w 0x27c401a88f3008e 0x24e7118148808f 0x27e03a8e230289 0x13c52d80471cfd)) (q (w 0xd64f8803511e6 0xe1c03082dd049d 0x246c1658236808f 0x33c05f80df173e) (w 0x1f946e58145043a 0x46464686f7112e 0xcc47248a3f0de2 0x297c01a86cb12e2))))) (q (q (q (q (w 0x3be52886bf0022 0x42c08a82f101a9 0x3bc07ac0e5028a 0x15342f4891a81df) (w 0x4452f81d901be 0x1b040ce80bf006a 0x3d40a281470662 0x297c01a89410752)) (q (w 0xc466a41018022 0x7a427a8b9f0d6a 0x17442a682cb032a 0x1b2c5048bfb17a6) (w 0x2fc36083310de2 0xe5c14e8e22820b 0x6744d28361020a 0x25c407a8145028e))) (q (q (w 0x3bc01a801114be 0x39fc08c81010302 0x2d44be808c81df 0x13342ee8a530102) (w 0x2f2a046ca2d1cfe 0x136c52e852b0116 0x223406f8e77155e 0x23418086f71236)) (q (w 0x1b2c360807114b2 0x13340088a5f006a 0x9ac038c9411cfe 0xd407789d7065a) (w 0x26941b08a088117 0x246a046c6c1033a 0x2fc06f80f5846e 0x225c3f2808d0282)))) (q (q (q (w 0x9ac36082cd0dee 0x275c1d1832d0d96 0xd40088a5f01de 0x572080c08b0302) (w 0x2043188ce50376 0x177452c8a530dda 0x28b404581010bca 0x1452045ce7f12e2)) (q (w 0x4065678e0f1a86 0xb94082c4290f99 0x250438d801114be 0x294a08ace7f0226) (w 0x45451685dd0102 0x22e73f808b0e36 0x7c43fa4115991a 0x33c0788c4500ba))) (q (q (w 0x45424688970fe2 0x1b2c07789d7065a 0x297c01a808b14a2 0x27e407a411d8022) (w 0x134c26c40f5817e 0x10ac254816904ca 0x80c27a8059157e 0x123444b87f11782)) (q (w 0x22c52886cb065a 0x275c08e871b022a 0x4452f803501de 0x133406f8b3880b3) (w 0xc0448d80590876 0x275c19681151282 0x297c01a808b01de 0x77452e40598022))))))) (q (q (q (q (q (q (w 0x2fc171823702a7 0x1640c0808d0282 0x123444b87e50746 0x2944365832d022a) (w 0x4452f80350116 0x275c166811d0e36 0xc040a9405981de 0x5040ce808d03de)) (q (w 0xe8c166805901ea 0x123444b87e51002 0x3bc4eb832d022a 0xd40458a510d96) (w 0x47438d801114be 0x39fc08e871b04d6 0x294c2eb8a2c80b3 0x22e02c8a5b005a))) (q (q (w 0x4452f831101c9 0x2360ce80bf006a 0xd8c1b480dd1235 0x51c3718a3f011a) (w 0x275c01a8701028a 0x16452d85d1164e 0x31140ea87e8811b 0x297c383803506c6)) (q (w 0x7cc17040dd8022 0x37407286ad01df 0x23407887010d56 0x22c5288b2713ae) (w 0x22e02c8a5b0ba2 0x294c2ed8b1514b1 0x297451685d1005a 0x22e02c8a5b0116)))) (q (q (q (w 0x275c046c627164d 0x19cc68b83a314a2 0x4452f8641006a 0x37642b802d14a6) (w 0x40435080f100b9 0x260c4eb83a319a2 0x2b74647842d0406 0x37451f886b14a2)) (q (w 0xd45558857159e 0x4452f86410da6 0x30fa07ac02d14a6 0x167436380e5099a) (w 0x19ec151872903c6 0x323c22284470406 0x297c32086d315ba 0x294437187010022))) (q (q (w 0x296c0168a5310d6 0x153475c411580b2 0xe8c14c80f10e8e 0x294c320885d1166) (w 0x297c02c8a5b005a 0x38208ec0350022 0x246c09083a902ee 0x70c0e380751282)) (q (w 0x4640a2814708ee 0x2174459811d13ae 0x212c3fb8881022a 0x3d443b8e97119e) (w 0x294c0088a5f0c82 0xd402c8a5b005a 0x70c049411d8116 0x2b1c4eb40939c16))))) (q (q (q (q (w 0x189c0378b2703e6 0x26c46558a510406 0x24c4a085670752 0x233c08e8a3f0862) (w 0x190407a88771d2e 0x294c01a801114be 0x16452d808b005a 0x29742578a59145a)) (q (w 0x39b207ac05914b6 0x95430b8445088e 0x28b4528858b0d86 0x19043bd87030c4e) (w 0x1c740168a530cd6 0xd41ef801114be 0x50625084ec823b 0x2abc0ea80e50049))) (q (q (w 0x80c1518060804b 0x943fc830907ce 0x1b8c1d18a3f052e 0x1c044eb86ab0d5a) (w 0x297c3838035164e 0x47452c80ab0022 0xb4529858b0116 0x3d4361805914b6)) (q (w 0x54e0f9884c804b 0x22bc02e84e91865 0x54c0ea82cd0fd2 0x1aac35683a3052e) (w 0x2c9c3808a3f13ae 0xd40128a5110d6 0x2ac0088a5f0e0e 0x22c07a811d14b2)))) (q (q (q (w 0x2502012c05914b6 0x2ac593405d8126 0x29443f5808b94b2 0x294c0088a5f011a) (w 0xc944eb8363005a 0x16452d8035004a 0xf8c27d808a8127 0x4452f83630126)) (q (w 0x234528802d14a6 0x9401a832513ae 0x1782045c05914b6 0xc6446782031a7a) (w 0x25040888cb70386 0x294436983970752 0x296432085d1011a 0x294c0088a5f095e))) (q (q (w 0x29745938a2d005a 0xd419289d70116 0x24e02c8a5b004a 0x233c6128b0d0bc1) (w 0x294465b81c3033a 0x12bc52c8641011a 0xb4529801114be 0x275c0458a5d145a)) (q (w 0x296c0128035064a 0x28fa07ac09300b2 0x37421682031306 0x4452f851507ae) (w 0x28b42e8802d14a6 0x22ac23b415b964e 0x19042e88119022a 0xb4529801114be)))))) (q (q (q (q (q (w 0x21dc4258b27145a 0x12bc52c809302b6 0xc944eb808b14ba 0x16452d8025006a) (w 0x5a6218820a822b 0x28fc08c809f0229 0x294407a894102d2 0x294c0088a5f011a)) (q (w 0x12bc52c8a2d005a 0xc944eb808b14ba 0x16452d8025006a 0x1674225867a813f) (w 0x21dc04f82e707ca 0x28b4049815b1096 0x2c9c52c85d10c82 0x22c3638a5d095e))) (q (q (w 0xc944eb808d14a2 0x294c01a801114be 0x9402c8a5b005a 0x4640b48a3e804b) (w 0x297c2d088a11282 0xb452980350022 0x1f02045c2d70dca 0x2cbc3bd808b102e)) (q (w 0xd41ef801112e2 0x94135408b8cd6 0x25040b48a3f0e36 0x14c17b81211c16) (w 0x190474b88cf004a 0x176c01a801114be 0x16452d802d14a6 0x80c3648c8e80a7)))) (q (q (q (w 0x7c417087290596 0x24e078871b01c2 0xbec090820f0e51 0x2204049814501c2) (w 0x24e52d802d14a6 0x24c51f816900b9 0x233c02988170562 0x190436989711d2e)) (q (w 0x29740088a5f0746 0x9404589d7023a 0xb452985db006a 0x2e02029c05914b6) (w 0x111c348870d01fa 0x38346688327088a 0x215c56785151692 0x275c1d1805310ee))) (q (q (w 0x1b4c505858b0116 0x297c3208035004a 0xb452985db0022 0x54a029c05914b6) (w 0x89461f405d8c4e 0x22e59380e51762 0x94029805d14a1 0x14e516805914b6)) (q (w 0x54c42681f104a1 0x296c05587010d56 0x14c52c802500b2 0x2e7c4ae8120804b) (w 0x3b4137874080a7 0x141c1158a3e80b3 0x23cc516851114b6 0xd4c0768ba48127))))) (q (q (q (q (w 0x3c4091857b0242 0x25ba04fccc3099a 0x3ae4216854d1822 0x4d2070c6e31b96) (w 0x304224854d033e 0xb244b78b491cca 0x27c2bd82990252 0x7ac2c580e101e2)) (q (w 0x1cfc52889211236 0x2cac661877b0c4e 0x282c183832b0746 0x141c51f83df14aa) (w 0x4452f8641006a 0x294c0498a590bb6 0x28b42888a5b005a 0x544029409f91e6))) (q (q (w 0x275c16b8059138e 0x28fc3718093013e 0x28b4288850714b6 0x94029c8f312e2) (w 0x3ae45a28bd280b3 0x1fdc0788131159e 0x23cc19783e90172 0x297c1d186d7004a)) (q (w 0x16416680350022 0x27e1b989408127 0x3112060c1251281 0x75404987e90266) (w 0x3a8c52e870706c6 0x164197801114be 0x141c51f84cd006a 0x23cc516851114b6)))) (q (q (q (w 0x131403b40f5804a 0x2cc3048eb902ba 0x67404e813f03d6 0x296c371802d006a) (w 0x141c51f84cd0a22 0x275c01288f3145a 0x14ac5cb407781ea 0x49471c80b39282)) (q (w 0x297c6238dcb0242 0x1334371832f0022 0x144452d8507147e 0x275c01288f3145a) (w 0xd41b1807701ea 0x2ca07ec0590d8a 0x12840e08957024a 0x297c4b880fd0882))) (q (q (w 0x1b8c016832f0022 0x28fc266851114b6 0x944798a2d0a0e 0xd8c03b80f513ae) (w 0x2ce02c86c5006a 0x1b4064815d013d 0xd40088a5f1236 0x28fc266802d00b2)) (q (w 0x28b42888a5b0a0e 0x1b62a6802511e6 0x25042be87a306e5 0x16401a801114be) (w 0x27e2a6802511e6 0x2fec07ec3970541 0x27c0ae8389017e 0x25740e0854d00da)))))))) (q (q (q (q (q (q (q (w 0x1b1405981271cca 0xcbc0088a5f06c6 0x1334371803500b2 0x296c0168507147e) (w 0x944798a2d0a22 0x1de03b80f513ae 0x75c6d680e90241 0x1dc7518a5c8167)) (q (w 0x144452d8507147e 0x1de01288f3145a 0x4d207ac4cd1c0d 0x1fec28a87a70892) (w 0x25041d48e330fee 0xd8404989d7024a 0x297c48d81eb0192 0x141c51f8059065e))) (q (q (w 0x29642ed80350022 0x296c0168a5300ee 0x944798a2d0a22 0x3044eb409381e2) (w 0x29741b1814f113e 0x297c07a80930166 0xd402c832f0022 0x294c2838a3f0dc6)) (q (w 0x28b42888a5b005a 0x1dc52c802511e6 0x1545b989d68127 0x13343718059024e) (w 0x190401a8507147e 0x4452f807714b2 0x144452d802d14a6 0x24c01288f3145a)))) (q (q (q (w 0x261c672894080ab 0x297452887f115d6 0xe8c0a780e10b02 0x4452f86d300b2) (w 0x1dc52c85db006a 0x13340e0802d14a6 0x1b8c02a8dcb085a 0x141c51f851114b6)) (q (w 0x30601288f3145a 0x131c18582a30145 0x27455f83a90e92 0x176c01a832f1282) (w 0x297c03b8a590c82 0x39942a68a530022 0x372c12c84cd0382 0x141c51f86e300aa))) (q (q (w 0x28b42888a5b005a 0x164049800f11e6 0x1c141ce40a3804a 0x2944070833b072e) (w 0x2cec0518ce515d6 0xb45298a5f0d2e 0x1c008807714b2 0x7040498e650a9a)) (q (w 0x1546e5842d099a 0x28fc2888a5b0dc6 0x944798a2d0a0e 0x2632051c0c113ae) (w 0x27c528854119ca 0xd8c362882900da 0x372c0e080a314ba 0x24c732854d00aa))))) (q (q (q (q (w 0x1334529807714b2 0x296c51f802d0dc6 0x16451685110a0e 0x4452f802511e6) (w 0x1346e54025806a 0xb42668609009b 0x48c01540558dc6 0xa420b402b80aa)) (q (w 0x136024804c80ab 0xae01280550055 0xdac48d80b314b9 0x294c36986f3050a) (w 0x297c4a083a9005a 0xd438d809d01e2 0xac0a8811f13ae 0x1b8c026887f0022))) (q (q (w 0x1c6c029802500aa 0x154026887f02a2 0xdea015c0250dc6 0x941258053842a) (w 0x166516851111e6 0x1b6490817d01dd 0x246c40083610c05 0x2f437b8159112e)) (q (w 0x13dc52986ad0bba 0x358c038815d19e2 0x1b2c26689710712 0x1644eb83a3065a) (w 0x1c6c01a801114be 0x1b436084a7119e 0x388c012806b10fe 0x296c516851111e6)))) (q (q (q (w 0x189401240598056 0x46c479405980b2 0xae0158a5b00b2 0x28fc01284a70085) (w 0xac55440438056 0x21fc71188ac80b3 0x1c6012862500d6 0x74203bc59300b2)) (q (w 0xb3433a819d0f6e 0x388c0a986a9064a 0x21fc24a86270e02 0x294402c862500d6) (w 0x28fc012870700ee 0x297c1d180430056 0x2c3a012c0350022 0x28b42ed864101ba))) (q (q (w 0x4452f84af14b2 0x294c02188cf006a 0x28fc7248a5b005a 0x960128a5d0056) (w 0x164038808d0929 0xac51f802513ae 0x9045d6806e804b 0xc7c1a380608087)) (q (w 0x83412d40598632 0x207c40282dd0632 0xb7c03a812080e3 0x18203bcafd15f6) (w 0xa1a049c2150afe 0x37fa010c0230042 0x18cc06a402386b6 0x27e312806b046a)))))) (q (q (q (q (q (w 0x21202cc05900dd 0x7942cd406980d2 0x294a042c6c50c46 0x180412040a3856a) (w 0x12e107804b04b6 0x7a2060c39503f9 0xdec06a8c470282 0x1952064c62500d6)) (q (w 0x2b2206ec57f0422 0x84c34b856f05fe 0x5c06a40ef8c6a 0x1a22006c00d0026) (w 0x12c11d4013849e 0x189403580d4802f 0x45611781468097 0x18e03a80630e51))) (q (q (w 0x33ba044c38b0111 0x46e2bb83d1024a 0x13ca08ecd6b08a1 0x1d743588e7d1b76) (w 0x32094c6e90eb6 0x7245cd41318c5e 0x4d61558c1c8267 0x1ca209fc10d0031)) (q (w 0x276a0a0c3170522 0x109a0a7c6cd0da2 0x9e41f4828904be 0x2efc0d583a11a0a) (w 0x12c127809282a3 0xfc58e810b0792 0x19442bf8215156e 0x24e0d5807c807f)))) (q (q (q (w 0x4260a481090095 0x1db438b80450019 0xb6416d40458ca2 0x37435789968217) (w 0x30c402241538dce 0xb043b686510afe 0xf3c5a08420808b 0xf8412d41598492)) (q (w 0xa3c1ea875682b7 0x288a0aec6b305b2 0x1b340c341698d2a 0x61e11388f482eb) (w 0x27ca0cac35b1a19 0xe0c4e04187830e 0x66657780e50e5a 0x67e19883291399))) (q (q (w 0x1ba46bd8e5f0df9 0xd8459e41a1899a 0x6b63608949124a 0x120c53e835303f1) (w 0x150c1c484d9017e 0x3c41cb81b0839b 0x23c27b81a103a3 0x1c4426686e9039a)) (q (w 0x4a40e884f68343 0x32094c4cd0dd2 0x2db44c781d18a7e 0x5220eec6e911ca) (w 0x270406a817b00aa 0x397c03684810a96 0x1f3457780e5027a 0x271a02ac4cd0dd2))))) (q (q (q (q (w 0x4cc6a4407380e6 0xc8c086804b087e 0x1334374807b09ee 0x6843bf825708ba) (w 0x225c3f887e50252 0x1b344e983290dee 0x142c4778a310496 0x11046cf86f30a1e)) (q (w 0x13343748e5f09e6 0x2e9a0d0c0110d82 0x142c47780550332 0x1104251802b0a1e) (w 0x1ba426684f31cbe 0x38e20d0c1a100ab 0x13340ff81890d2e 0x7b62858a5683d3))) (q (q (w 0x7de0d081e90056 0x7fc0878081145d 0x274c47783630da2 0x142c2878a371476) (w 0x6840fb802b0352 0x142c0ff8a56821f 0x7de5af80810056 0xa52087c1a1021e)) (q (w 0xa320fcc2570ece 0x6c40df83970406 0x197421c84fd01e2 0x245a0d8c4cd0dd2) (w 0x2f8c0998aaf00fe 0x1bdc040806b111a 0x23bc368832903fe 0x142c2878a3b13a6)))) (q (q (q (w 0x43c0fc86c10056 0x143c015410f8342 0x6840fb810e8057 0x43c0ec83ec821f) (w 0x7c454e410f8056 0x1ba441281ff02ba 0x1bcc1f681e90efe 0xfb20aec10f0342)) (q (w 0xac087815d044e 0x354076807282bb 0x8540688b8b04da 0x1ce0d0810f02ba) (w 0x43e07881ab06d5 0x27b449e8c531476 0x1ba428584f713a6 0x53c03981dd099a))) (q (q (w 0x20940f6415d84ae 0x576008815d0343 0x1bdc44b87f10251 0x53c360812d0652) (w 0x57401280730eda 0x80c0c28e928253 0x3c418681bf072e 0x1334374897d09ee)) (q (w 0x6c419482cd0da2 0x1bdc44b87f103da 0x1b0409686d10652 0x44039857f0ca2) (w 0x57602a81298252 0x1ac03481cf0291 0x3400c8d3712b2 0x3940c4838900da))))))) (q (q (q (q (q (q (w 0x15fc266897d0f9a 0x5740f68069808a 0x68400880730252 0x314c08741298022) (w 0x142c27b810f927a 0x133437482931da6 0x1cc0ee80a5029e 0x57612b81290146)) (q (w 0x16ac205850f1dad 0x17446c7862d0812 0x1cc37488270146 0x154094815d04ae) (w 0x4a40f680a280ab 0x212202ac055104a 0x28e12b807303ba 0x1bd427b810f13a5))) (q (q (w 0x28c26686e90a16 0x142c4f640a38252 0x1cc02280a3021f 0x684051c01100aa) (w 0x304c12d847b191a 0x4a437480a302a6 0x95c02a80730ca2 0x1224108815a8147)) (q (w 0x54e12b853d0b1e 0x1a40adc02b0775 0x1a637484cd02a6 0x54c034882502b5) (w 0x1ba409480550146 0x7b202ac073099a 0x156008805503b2 0x1bda034c0ef10e9)))) (q (q (q (w 0x1364446842516be 0x23940e685431696 0x1ce36886c10e22 0x23942a1876700d1) (w 0x1a612b84cd0e22 0x52400cc0e30031 0xde40b840a3843a 0x385c69940ef8232)) (q (w 0x54e28580108253 0x4fe08381b7027d 0x6740d984a70145 0x16b4204828a8147) (w 0x2d7c664858f1c2e 0x92a0adc2570ba2 0x7ea0aec257007e 0x3405b8d8f0c56))) (q (q (w 0x174402a85730ade 0xf241278c30816f 0x1adc3c687550e9a 0x15bc00685d1016e) (w 0x95c03a80550ae6 0x13340728388816f 0x27fc73c8910830b 0x27b20d0c1ab0346)) (q (w 0x28ea0d8c1530662 0x85c07741b39cf2 0x28ec2a1807313a6 0x15cc2b7800d099a) (w 0x23bc12b815300aa 0x6de0d8807382a6 0x28bc5f1841d0681 0x37c09484e113da))))) (q (q (q (q (w 0x15bc006854502a6 0x54c47780550ae6 0x28c429b81748253 0x38c06a897d122e) (w 0x54c26680bf01a6 0x15bc1c4800c82eb 0x5d426680550ae6 0x54c4f681b106c6)) (q (w 0x54c0db812911de 0x2fc03e41298362 0x56c1b181930712 0x1b0400689ed1b3e) (w 0x15bc266812900e6 0x6c40a980550ae6 0x54c02a873b1aee 0xe5c0b88c5280e7))) (q (q (w 0x15dc51886cd1412 0x32094c15300aa 0x56e2b9856f0672 0x64c62986d11411) (w 0x27b41b18129007e 0x1b040a980550aee 0x64a094c2570362 0x34c03e80d5016e)) (q (w 0x9ec1c481f5017e 0x27b41b186c1099a 0x3409485d102a6 0x2de02a85730ade) (w 0x33dc3fc859516e1 0x18f416681ef0a6e 0xfc0ad819318a6 0x6c42bb8d8f145e)))) (q (q (q (w 0x154094815313da 0x2dc6bb403f84ae 0x54c02a873b007e 0x1cc4728a3b11de) (w 0x1542b9856f001a 0x1a451d403f82a6 0x1542b9856f001a 0xf04077406982a6)) (q (w 0x5d42538d8680e7 0xdb4360854d04c6 0x1ec09f89170a6e 0x1b4402a85730ade) (w 0x54c03989d30652 0x2041678388816f 0x1a3c51880b716be 0x245c29b807313a6))) (q (q (w 0x54c51b800d099a 0x15cc2b7807b027e 0x3184153407380aa 0x54c03988ee816f) (w 0x1ce01f806911d6 0x1ca42e881e30cfd 0x434194804b00c2 0x274c0a7836d0a6e)) (q (w 0x57448b80f50446 0x1ba403d83770182 0x1db438e86c102a6 0x23bc12b80450582) (w 0x54c01f806900e6 0x1861b18c26807f 0x58c48881a3126d 0x35dc0d589ec80d3)))))) (q (q (q (q (q (w 0x1ec09f80a280e7 0x1cec01f807311de 0x1542b9856f0aee 0x614477403f82a6) (w 0x15cc2b7800d007e 0x44015815300aa 0xae1df829c8023 0x8540238b8b0095)) (q (w 0x7141dc403f8afe 0x334400e404784ae 0x237202ac60b0c0e 0x25444f34073824a) (w 0x46403940c193c6 0x30bc586813480e7 0xfe12b803e8253 0x3209fc6b30e6d))) (q (q (w 0x1a1c357865b1d9a 0x23944b1414f8d1a 0x54e12b86e9131e 0x3a8c0adce79010d) (w 0x58e2868a3682bb 0x66a0bace7911fa 0x66a0d1c48315b6 0x255c71481a3011e)) (q (w 0xc64473419b84ae 0x48c07083970746 0xfe42128abf11ea 0x23dc39d84cd0dc6) (w 0x21ac21541a3805a 0x274a0d1c1a30363 0xe5c1d18705073a 0x28c451780e10676)))) (q (q (q (w 0x48c27c842d0a1a 0x1b8c0168425157e 0x6c439d854d099a 0x5d40cd8e790346) (w 0x255c7148e390166 0x56c0ae84cd1cf2 0x28f20adc2570a56 0x23ba0aeca790bb6)) (q (w 0xfc20bac8f70bb6 0x5fc4f180ef031e 0x33d42128a690d8e 0x12140f18e6881df) (w 0x1b1c5a58a69163e 0xc9415e817f0ff2 0x397c6a986a913c6 0x34c025812101de))) (q (q (w 0x252c26681b506c2 0x21c0cdc0bf1cb6 0x133471c84db09b2 0x6c649381531526) (w 0x1aec1a1817104e5 0x21d46c987390e9a 0x242470b897d0906 0x1ec427b81c10242)) (q (w 0x1c4437486dd01a6 0x133426c84db1c72 0xf7c5498087036f 0xe8c3c941bf8362) (w 0x278c2168325057a 0x3bc1b081d909ea 0x12c090897d14ea 0x13340da836101a6))))) (q (q (q (q (w 0x2fc72d894b1a22 0x38e426d84d9010e 0x249c0d88a8b037e 0x8e451c40ef899a) (w 0x34c4be8120837f 0x6fc04381c5899a 0x6c45458e3909b6 0x56c29584cd01de)) (q (w 0x3342b7813081df 0x4c612b8b6d15b6 0x23c12986390721 0x2b6c0668a850ec6) (w 0x4c412b86e3005a 0xe8c0b8890e8263 0x29c08b80e1072e 0x247c43580d3123a))) (q (q (w 0x3c07a41b1805a 0x6c4492400f9746 0xc945c441b19256 0x30436382ab059a) (w 0x3065478a6d11b2 0x299c4f086c702fd 0xaf4187817e837f 0xe9a0e6c361064a)) (q (w 0x1904070809505ea 0x276c4e989d9118a 0x3040df81cd003a 0x5c40d8852f06c2) (w 0x51c705819d031e 0x10ac08b8467157e 0x23ac2e8804b014e 0x4bc435870101a6)))) (q (q (q (w 0x2fc0988ea3001e 0x2cec71c854d083a 0x1b8c26689571c52 0x138c0ad80ef005a) (w 0x7612b83df0a56 0xe8436d888919ed 0xd8c166832500fa 0xe144ae40ef8d8a)) (q (w 0x29d407789e30496 0x3b6447f415b91fe 0x369426689270363 0x7454885370a56) (w 0x6c626681b0837f 0x7764e3880d1655 0x133471c81571512 0x239a0abc25712ae))) (q (q (w 0x255c0ab890303ba 0x35c1fc80df1c72 0x95c26686e31676 0x2374286893c82af) (w 0x1b141b1807d03d3 0x3afc0f4409d813a 0x37c05f809d02ae 0x15dc499409d9676)) (q (w 0x95c4ab83df013a 0x77403a80f4813b 0x1f4495890f138e 0xf7c03489050002) (w 0x24720abc6e3005a 0x15c44958e171052 0x24940ab85770aea 0x38a4016809d123e))))))))) (q (q (q (q (q (q (q (q (w 0x255c2a684cd1c72 0x1b141b18b3b017e 0x276295853704ae 0x6d4693807d13c9) (w 0x232439d81710d8e 0x1dec3a68a6b1252 0x2404595886b01be 0x2fc04e8a3b0a1a)) (q (w 0xb429589571676 0x30a04ec25707be 0xb8c1cc82a9003e 0x118c1f78daf176a) (w 0xd8c40087f10fca 0x7e19782cd0d8a 0x8ac00e809d037d 0x6ec484401d837e))) (q (q (w 0x37c47b409d816a 0x6ac07740c3923e 0x55e43c8c4a81df 0x3343b18549011d) (w 0x1d8c43a82570e22 0x3a047c4cd0e22 0xb42668b3b1c72 0x3664080400f8dc6)) (q (w 0xfa2066c3a31556 0x7401241019ab6 0x6ee6208390803b 0x53e6e78629029d) (w 0x23a44f6850d13e1 0x6fe371801d1bde 0x7763698641099d 0x22bc34f8ae915fd)))) (q (q (q (w 0x33042a6841d186e 0x1dec38389571c52 0x14ac4ff89fb13ea 0x95c39d802d003a) (w 0x274c3108a2e83d3 0x2a42868a3b1466 0x23d2054c02d02c6 0x23f44778163843e)) (q (w 0x2a447b88f91202 0xcea054c0ad005a 0x297452c8a510e0e 0x372c21680a914a6) (w 0x10ac55f802b0246 0x3c2a680d70ef2 0x255c7148b3b1c72 0x1b8c016852b099a))) (q (q (w 0x8ac0df81e90e76 0x23c098402b84ae 0x14ac6f78ea31402 0x2e32047c01d0dc6) (w 0x1ca430b869f0976 0x19c51e804d07f2 0x57409b8a9514da 0x202c3bc80d7151e)) (q (w 0x2cec0078ddb083a 0x1b8c01684cd1c52 0x2a6295863700cf 0x23c054806711d1) (w 0xd4015801d0a56 0x369452d402b803a 0x1214389814e806b 0x3b8c2f682c11b9e))))) (q (q (q (q (w 0x21c52d406784ae 0xb3a015c02b011f 0x133426d8e3900f6 0x27f4015852b0153) (w 0x38244e64131803a 0x186c0c7809502e2 0x39b40a380e1118e 0x12ec32081131c16)) (q (w 0x27ec55f804b014e 0x34c4f68eb715f2 0x12bc2a6841d0856 0x2cec71c8b2b12a2) (w 0x27fc26689571c52 0x14ac29a852f0a6e 0x27c44fb802d11d6 0x21ac4f9858b0d8e))) (q (q (w 0x4bc0988191009e 0x25612b801d0056 0x14ac04a81731221 0xac098804f003a) (w 0x1b6c5a487ca803b 0x18a41a68dc68057 0x3b8c1608067090a 0x371c0a9406787be)) (q (w 0x95c12d409596da 0x4c612b8804814f 0x116a0a7c257102d 0x95c416415384ae) (w 0x5ce12b829e82bb 0x24520dfc2570bd9 0x95c05741e984ae 0x7d612b8464815f)))) (q (q (q (w 0xa420fbc2570645 0x95c4ab41f984ae 0x7fe12b863483fb 0xd22105c25706a1) (w 0x95c0a0421384ae 0x5e12b80168283 0x39a009c2570025 0x95c3f940e784ae)) (q (w 0x1c612b8070842f 0x25aa0acc25702b1 0x29d44f18acf0c82 0x162437686f11076) (w 0x2a4c36e855f0382 0x133454581ff1036 0x20c0f2847083ff 0x20ec3dd869f159e))) (q (q (w 0xecc2c48847107a 0x866363855f0dae 0x8645498af91625 0x5244f181cb11aa) (w 0x33c03580f10232 0x29a43cd8d630036 0x2c944a580a303fe 0x133403d869703ee)) (q (w 0x287c53f801d0152 0x28e425d89fd124e 0x296c047871d1516 0x339434b8ad483ff) (w 0x48210cc4cd0382 0x38e40e240af815e 0x339434b81219046 0x44c26686ed0382)))))) (q (q (q (q (q (w 0x87e069804a843b 0x88e08983c3164a 0x3d409e82210db9 0x2712110c6e9099a) (w 0x88404086dd038a 0x2c641fb4081899a 0x1b7402580e30292 0x18fc2a68acb021a)) (q (w 0x21f442186770b12 0x185c03f88a5114e 0x1ba40408a690f36 0x252c05188411526) (w 0x74266807b0446 0x28e425d8927011e 0x27f45458a5b1522 0x2fc6a441c583fe))) (q (q (w 0x896071881a83ff 0xc9406687f70579 0xbcc2c4422f86c2 0x8bc4f180571076) (w 0x396c369894b0226 0x12ec0da808f003a 0x113211ac23914ea 0x6dc4a586970cd2)) (q (w 0xf7c04784cd104a 0xc9416686e906c2 0x7040a6423d8db6 0x1ba4266824b036e) (w 0x8f44f1808f0232 0x29d411a8a9307be 0x8f65458a5b1472 0x3ec065870b0f59)))) (q (q (q (w 0x1f451182070502 0x6d41d0835d089a 0xc9416686c506c2 0x20944a5423f8db6) (w 0x741928ae5047e 0x6d40478a1f14fe 0x1b1411c8a75124e 0x102403142399522)) (q (w 0x1640e785ff0572 0x33c3128075069e 0x1c408d81190496 0x1dfc11c89e30232) (w 0x8d454986e9047a 0x71449383df011e 0x46e52d8a8b1472 0x2a4408982190439))) (q (q (w 0x29fc72d85bb1296 0x87637681b5011e 0x13340db81890d2d 0x2fc0f041b7811e) (w 0x1f4534879b0ff2 0x252c3628081152e 0x13344128a9112fa 0xc9410e8a93036e)) (q (w 0xd840da83df011e 0x2a2c51c81c5124e 0x352040c11b14b6 0x173a0dbc43d019e) (w 0x1adc0db84fd080e 0x2e2c18c831f16c6 0x2044f18119042a 0x20608d86ed011e))))) (q (q (q (q (w 0x190402b88770269 0x79404140578da6 0x1fbc34f87b90b3a 0x80c46a83130fd2) (w 0x52407887290396 0x2e54067841d0066 0x175c6b18c2d0036 0x157c1d981f70d8e)) (q (w 0x19c4a58dc714d2 0xb0403d80470152 0x2044938a1f14fe 0x1b6c16689fd1472) (w 0x278c52d808f099a 0x88c4a5401b94ea 0x285444e8acf155a 0x23c00d80479522))) (q (q (w 0x278c52d89fd124e 0x27f403d82208037 0x2a4c0478081012a 0x65c6c0401b8036) (w 0x371c32984390d16 0x3b8c2bf82c10152 0x11c4fe8081011e 0x249c04780451526)) (q (w 0x11652d89fd0102 0x11e2668dc70241 0x25f404e8225015d 0x11400d4067899a) (w 0x9dc047401b93c6 0x204047801b007e 0x102c734401b93fa 0x734175854d03c6)))) (q (q (q (w 0xaf43fc8b4b036a 0x12022c32506c2 0x1616680c50196 0xb4453484850089) (w 0x8145558b4b000a 0x2de43fb87f9040e 0x2a4c72d83a3057a 0x287c53f84e3012a)) (q (w 0xd84040808f025e 0x6d436d8325059a 0x12ac3d64045924e 0x8143fc80cb0e16) (w 0x1f451180ff01f6 0xe84226835d152e 0x16ec54988251296 0x287c53f801d0d8a))) (q (q (w 0xc941668361011e 0x2a42041c1b50db6 0x6c4938083008a 0x1362022ca7514b6) (w 0x53454984db0336 0x249c00d8081012a 0x20e003808f099a 0x23542e181c315ad)) (q (w 0x326425e8ce5072e 0x396c36985af1296 0x6c49381b51472 0x15346e5805107f2) (w 0x13340e080831522 0x92c0ec86f10232 0x29d402289e3011e 0xaec03c80a08107))))))) (q (q (q (q (q (q (w 0x4641f88071039e 0x20c549882512c6 0x7646e5804d00a2 0x6c1ef80810496) (w 0x1144f181190de2 0x11a022ca5b011e 0x44c03385c919ca 0x45bc894b0406)) (q (w 0xb34376808f1526 0xd840408095064a 0x249c52d81b5008a 0x3c44e240018036) (w 0x288c05f86950172 0x13344a583a100fa 0xb341b0808f104a 0x16ec54986c5064a))) (q (q (w 0x296c0da8a7f1522 0x600d8001124e 0x15fc000803f13c5 0x60228081011e) (w 0x6e0d5855f055d 0x43436e804b0265 0x44fe81c9018e 0x20940474045811e)) (q (w 0x37f44b181d8808f 0x2a44077815b13c6 0x23c0978e7901be 0x1ba453a800102ca) (w 0x74c4a540518356 0x39e406f8a911d7e 0x1145498001011e 0x11c028894a80cf)))) (q (q (q (w 0x14652d804500ce 0x296a038c54d160d 0x15040d8407980ce 0x23c09784cd0312) (w 0x1e603c80510002 0x30c2040c55f1581 0x1d9439a8b4d03f2 0xdaa041c651120e)) (q (w 0x2abc39186950bd6 0x2f4c1f48bd10ff2 0xd8c36281ab0742 0x20c0238a911296) (w 0x594097801d00ce 0xc94166857f0002 0xfc4f18a5b008a 0x6028808f00f2))) (q (q (w 0x23f448181631201 0x143447588f911ee 0x1b8c0168def0ef2 0x48c10c403f8002) (w 0x1362022c6e30166 0x151c10980e90346 0x447e81d70166 0x1cc0e04047899a)) (q (w 0x3c117869711ce 0x1b8c266804711b6 0xb447e817511ee 0xfc474801b0002) (w 0x23dc47e89030976 0x74000802d0a1a 0x4371803f1b36 0x3c5098000801f))))) (q (q (q (q (w 0x11e4358000807f 0x35c039816f11b5 0x22e4473806301ea 0xb8c0f182a3054a) (w 0x38d46be897304ba 0x213c43e80bf010a 0x229426e87e50f6a 0x107420f88a91146)) (q (w 0x23a41b187cf1246 0x162c30b84cd1bb6 0x2404362804711ea 0x23f42ed84bb007e) (w 0x143447588f911ee 0x1b8c016801d001e 0x48c070400f8002 0x245c02380b3145e))) (q (q (w 0x1e7c1d1822f127a 0x28dc0168a310c82 0xfe0008e1f13da 0x11e01680fd01c1) (w 0x2ac4028c9651279 0x28bc0238127024a 0xb451886e30ef2 0x245a023ce1f13da)) (q (w 0x86402280f1050a 0xfc49e85d3145e 0x11c4e9879f0746 0x1b8c70f89ed0372) (w 0xb451886d30c82 0x3c4778001146e 0x3cc3bc8a2e807f 0x138c51e803f1476)))) (q (q (q (w 0x28cc50186e3003a 0x28dc000802d1462 0x119c2a5403f801e 0xa7440480d70846) (w 0x274c1cb82a50fa2 0x2fc23183ef0046 0x137440087e5003e 0x10740f388a91c52)) (q (w 0x2f8c3e782290e4a 0xd8c572886b145e 0x376c4f6832f0372 0x28cc50188ef099a) (w 0x28dc016813d1462 0xfc5098a3b0d8a 0x3e0078001003a 0x10b4078829912dd))) (q (q (w 0x1b8c1d18b7301c2 0x276a00fc641099a 0x3c012402382fe 0x2fc0b88022801f) (w 0x51c0a28eb9031e 0x396c1b089450226 0x298448f86c7036a 0x4bc016819114f2)) (q (w 0x8e440804b10d6 0xaca01fc3b30101 0x51c216819d160e 0x22cc4b540459b96) (w 0x44c4b7893710ba 0x1b8c6bd8eb9085a 0x1d7a023c641009e 0x114089893700d2)))))) (q (q (q (q (q (w 0x27cc4e680470a9a 0x11e320804f0dc6 0xc94117801f1239 0x3ae42a68044803f) (w 0x7c49a40458dc6 0x44c08c80470036 0x11344a7401f808a 0x253a022c0f10226)) (q (w 0x2fc03e80c11c16 0x1b6c022814501ea 0xb44f382cd064a 0x24ac440804b0dc6) (w 0x13c5008a871cee 0x21ac53686c7099a 0x4fa022c001001e 0x310455f81bb0c76))) (q (q (w 0x7040c783850d2e 0x92c0ec83f11b96 0x133473b811902e2 0x24ac0da8044808f) (w 0x133473b80231402 0x116000800f009e 0x2e200fc4bb003d 0x6d41b08bd31732)) (q (w 0xb3419283a30d8e 0x27844fd8a67124a 0x11c02286d3003e 0x742668e770046) (w 0x2204025886b005a 0x3c38085d1009e 0x241200fc0010dc6 0x51c0898b6f01b6)))) (q (q (q (w 0x8bc09489c30292 0x8e32083250746 0x3c027801f1265 0x80200fc0250002) (w 0x67406f854d00c2 0x13c0a381451d72 0x25c23c8b28808b 0x35f40ca85b912fe)) (q (w 0x204443c88a5089e 0x10b442988510c8a 0x2ba46978ab9118e 0x10740e3848b154e) (w 0x13746a481491672 0x11408b888701c6 0x27dc4ff86c70c2e 0x23ac02789f313ea))) (q (q (w 0x2204025886b025e 0x13344a8802d027a 0x12ec37187010ba2 0x276c1d081ee808f) (w 0x11445481191002 0xd8c30b81ab0e4a 0xb453b8a61128a 0x3bc572823e80c3)) (q (w 0x298c4a186c50356 0x19e19288eb14d6 0x15344648b030b11 0x3ae40ce80bf01be) (w 0x3412039c147028a 0x253415583a11b16 0x5940e387cf1a96 0x13746a48149083a))))) (q (q (q (q (w 0x45c4438e3901c6 0x19c363807301e2 0x4bc16683250db6 0x1b8c38085d1099a) (w 0x21ac02584bb00c2 0x1374071888680cf 0x1f3c022841d022e 0x21ac4f289d9179a)) (q (w 0x5e2022c4cd0096 0x1ce2668119035e 0x11c03080670089 0x2204025886b0976) (w 0x20944a8802d027a 0x5940ff404580e6 0xd8c0d580ef00fa 0x27ec4a489e10d8a))) (q (q (w 0x1cc0228a73151a 0x4f409784cd104a 0x944a8804f005a 0x3c000801d003e) (w 0x26c42588436803f 0x157c00d81ab12b6 0xc5401187f7040e 0x138c19283a3019a)) (q (w 0x71c02840238ba6 0xfc402b88cb0386 0x28b401189d30232 0x28cc440804b147a) (w 0x28bc2e9804f13da 0xb45188a3710d6 0x274c05f80928047 0x20940398c2d127a)))) (q (q (q (w 0x1074516804f13da 0x254451d83630f9e 0x27b451786c70046 0x21ac00f8a31146e) (w 0x4027802d003a 0x45c0e0400f801e 0xd8415e401d82a6 0x27b428688e8803f)) (q (w 0x8ec3c182408047 0x208c00481ae808b 0xb409e84cd1ac6 0x3c11580008013) (w 0x23fc6538a4a8003 0x11e00081de801f 0x2b3c3c587890e8d 0x79406280410e1e))) (q (q (w 0xa1408087f703ce 0x7c77281cd1942 0xc9416681b506c2 0x402028c6c70746) (w 0xd8c3838bc70b0a 0x34c00c40578d8a 0x1e043cc805e8033 0x2640b6809b0072)) (q (w 0x210c1778589018a 0x1ffc0f38b4b0f3a 0xfbc66687f90ffa 0xc9416682ab0982) (w 0x52201cc3610d8e 0x146a02fce0b0032 0x336c61c87090996 0x16241d287d1096e)))))))) (w 0x210c0bb839b02aa 0x22a444e88a71002 0x18629b807f15ca 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,51510039270701650262369069227596488723),(2,28317910084321058956377862564097429696354120278022),(4,631424684080498622462281580692),(5,1148522920622260345),(6,14631420108),(7,136353804386424),(8,17114521721),(9,9445818464107209818298),(10,1031441972680376372),(11,8560127016499953066036),(12,10268876934),(13,314470925933356882029489692703),(14,74356870952121120821756036),(15,792320012116377255477185519645),(16,11363739322896838205445),(17,105563317608512),(18,96),(19,100609676443681),(21,32702359277124525600797663009032324197346728927276),(22,2040039),(23,117658012811350),(24,108312164221061),(26,16643981337),(27,314470925933374897526504087590),(28,10322981633327205911053687465307374999755735367697),(29,1753254225954763819422961832527388271059811970501207703556),(30,1753209),(31,2576106207839629090034713740173334),(33,8560325178182092259462),(34,8560325178182897877156),(35,16643981365),(37,10268852361),(38,135254359744647),(39,16711688345),(40,172883050658960078143451754297343754018845),(41,8523364136589280223366),(42,1720444883825246273),(43,172884213976835400761393683540436679319605),(44,9076843019995104592008),(45,14765039668),(46,136904566841396),(47,720663361822531720),(48,766334582261248484351356350976631210332765636310392365085),(49,824255499839086727),(50,17047683198),(52,864778000343506977),(53,10268778629),(54,9933316148),(55,127554490237064),(56,15828310771292187525152),(58,12282290311),(59,9408663723744921944184),(61,118210453250183),(63,14020088505352818434077),(67,136349643374689),(68,139100503253044),(69,9187302791560664383540),(70,16711983287),(72,3210026233041367851037),(79,128103373414452),(81,64985592678059273861472289),(82,1135033558257049705),(83,12483674284),(85,16712081641),(86,1491011),(88,9076662876008936013876),(90,1085494519158989007),(91,25942836127355921462647578757433330368788488683524),(93,7261734061884462672133291944763462),(97,1035909834756816920),(99,87971467567254),(100,1035946124077375625),(103,10268885125),(104,118209782014004),(106,9798992004),(107,131951932645510),(108,10000425012),(110,1108018014988288175),(112,616559124861518904612765868094),(114,10268876852),(115,631423776611140964169152503860),(117,10537312308),(118,10000310324),(119,2535556245423401041441494002794520),(121,172884213875445638384442215364310881337410),(122,1108011966599970950),(123,14093884498192558989367),(124,14020097521899533074492),(129,2576168112700127735912759235444767),(130,1031442522436575284),(131,106113409425558),(132,720663361822580884),(133,103366643712052),(135,105561237233728),(138,9076847523594329333910),(142,2292174755704676234238833057022001),(149,963857191877664901),(150,100063679094838),(152,140200551833772),(153,869281050014056581),(154,111225344864159682557124625),(155,17047003262),(156,118211392823431),(157,138548733771828),(158,140203169374423),(160,7047507517102942773384),(165,2576175539735826751408600114266141),(167,139100905914420),(168,3568541202006848689394612498778967183949471775),(171,125732454690528033398857745),(172,9408965499556786987158),(174,97868213100596),(175,995397782834741403),(176,326710787595978910934708934924408722735250),(179,135802303840308),(180,309520979644560113945488588829),(181,7708078258839841491549495354630173),(184,1035946124547383449),(185,105015642783903),(190,12013690932),(191,314471831225602389870454767636),(193,26125523834744543262775689672621798926481331822614),(194,118211258556468),(195,1026875694917255192),(196,1148544913002610895),(200,136896043286552),(201,12214804534),(204,9482765999846794141748),(207,864791192133902389),(208,64986847043129541826715679),(210,136904097587406),(211,13208377720165559361615),(212,12885893184),(214,4868169541081386663410921189597237),(217,968360241816109128),(223,1139543211641413806),(224,1108003719927685270),(230,2576106208443538593015117901963284),(232,139103053660364),(234,1032505465981772407868576161845),(236,122060220588185),(237,16644751385),(238,314473646385435442613838282814),(240,126035977494082992298827836),(244,8117391635286584262788),(245,85772108046369),(246,10201538657),(248,11074052148),(249,15369281588),(250,1121518367435563140),(253,8707908163813708087502),(254,136904097628375),(260,1022576255735541137062188507191),(261,76473782548159416604680385),(262,12282355879),(263,11745419399),(264,15503581351),(266,15503646887),(267,1107991623890296884),(269,35725578552354923345286464728943992863),(271,10268876937),(273,118210453299353),(275,12953264180),(277,16712081623),(278,1365185175439756402694),(280,762606125262424594248332877869),(281,139654150996065),(283,93091752515155400356765716),(288,127555161325704),(289,139653412757623),(290,2654369087968549681109046117004307200334358409932783632390),(291,17114800357),(293,1035946124077375622),(294,4464598511229094887480),(296,1026936174030127156),(304,765085332285368784425711026229),(306,1144036915731349662),(314,34897343597547565584627032955580259486736526458924),(315,1035946124748710041),(319,7646782895130054670844387771531317),(321,8620969961438410917737639629439023),(322,292173496603562474858977927190),(324,93696215411453565665189895),(327,77078319285472674836906174),(329,1035927977974374454),(332,108505778278839387553194006),(333,91270472073265),(344,11879702673),(347,991257),(351,963854440950669385),(352,16174817457),(354,105559626539072),(361,309520675531366173035708284950),(362,8855153311843909509172),(363,12282388532),(364,12550823988),(365,103366039732276),(368,97867541938228),(369,11363757335096324431892),(376,100615582687284),(379,103364361756724),(380,98417364869172),(382,129757876101284),(384,314473343821745464454160834589),(386,103365100077108),(396,104465886920854),(398,100615582834820),(400,106115557187636),(409,87421443301508),(410,963836846482661433),(413,38387896287281850947977286),(414,7084261378817768210580),(421,81922609283096),(435,440751388853116100960460701748),(437,309520675531379683284700364822),(440,124826276897675129070723119),(442,15638257893),(446,139100906020916),(447,131951059804241),(448,106115556941876),(450,1107994922022486151),(454,103366375276596),(455,1139542662422175796),(489,38388006954214600514904086),(502,10201538584),(506,136349643186200),(508,1108003719927357575),(514,1153058404811571252),(521,139652339015799),(533,125358017388676),(537,1116976276981866520),(550,2393485283571957786742675004956694),(570,309519165997544756919495245870),(579,13208422760010325221414),(582,13872496543862660833336),(584,886400735498763035597200941135),(586,2031703),(587,117657945514070),(595,10268844169),(599,16980582641),(602,16711860310),(619,117655798030422),(623,1022576860013929463193937829926),(644,136903559749718),(651,824242854582845526),(655,127558717841460),(660,1108003719121936531),(694,1139537162514931817),(701,2576138386119663353243921593606166),(703,16175145191),(741,140754199715892),(763,9482765972355580854324),(768,11611185204),(774,127008492937366),(776,8560329705974398599375),(786,10268778631),(787,16712016101),(793,90170222338100),(807,9372053975568166846516),(818,15348263095205009743903),(819,1080995317645164718),(823,6752310062980900307046),(834,1035913684323213340),(843,139104328851662),(849,2576168110282645202702860428959782),(850,38388006895667805359087654),(887,1135012671898640540),(892,115458245516350257065689143),(906,115457101755155196991250463),(914,1711436585126035516),(926,623979815286680679502962737308),(927,16979828788),(928,100616321007668),(931,1720444884026638398),(951,17114800369),(956,16712122597),(971,3137845),(980,96718751587136349269319728),(986,3547421),(989,3547423),(992,103366375186484),(995,1769972931565568044),(998,118210654576692),(999,309519165776233375327597371445),(1010,3547445),(1011,1153060604707446836),(1016,3547447),(1024,3547457),(1031,314474553264303625318252920892),(1041,1026940575902449812),(1057,3514721),(1063,3449189),(1067,3383655),(1069,3449191),(1072,136905708413121),(1077,16711983319),(1079,138546787393623),(1086,3481969),(1089,124826092412252981700476978),(1110,125354258882692),(1124,1134992872366907445),(1141,548888),(1149,633902378470167539337678536756),(1158,124805576818740),(1192,17114833145),(1201,9408956492909435781240),(1205,14093884489946423025695),(1207,13208440776058035019846),(1211,9408969986661927780404),(1213,116009483796532),(1214,1040449725516685447),(1221,86441664383096057816621070),(1224,1121500773101920308),(1244,136902150586440),(1245,887312490618208308),(1256,4464580473187998277652),(1262,115457101809206639527968799),(1290,14020097521897922011165),(1330,111225861386506744799698991),(1335,138546787024920),(1357,117660630065216),(1358,97867541979188),(1361,314474553079768622890031177759),(1362,314474552784620701765276704800),(1365,3383607),(1367,3416445),(1369,819738701575299126),(1374,1144014365272825887),(1375,139652943683742),(1377,140204443664480),(1378,824245053740425329),(1383,3383679),(1393,17046683673),(1395,1157562001888608320),(1399,120960708714548),(1410,131948912320599),(1413,14093884498194169970750),(1416,14093884496543291547703),(1422,1040435979809603750),(1425,3137905),(1427,16712007863),(1429,17181909207),(1431,17181909175),(1432,103364630306868),(1433,12617670708),(1437,14765711508),(1439,17047625854),(1448,103366039478324),(1452,111225344864159682825822285),(1456,138553297854620),(1460,1112516666678870180),(1467,1040445326731427912),(1468,314456417236916848212670988320),(1470,103366039642164),(1493,138553766912117),(1498,93091568025198314727579684),(1504,11437553318590417379366),(1509,14020097521899197399100),(1518,135800693096500),(1519,126456051982423),(1521,1080989263283986504),(1525,9408960974516347199641),(1527,2292179711696774801765023678332960),(1528,7748321630426986422324),(1532,79172421296209),(1537,9408965508355497320607),(1543,1126035161940942995),(1548,716158662683574420),(1558,14430011540),(1567,128107198849172),(1570,11437553318590417379350),(1572,9150553435095270719608),(1575,314470321470415540720478142508),(1577,819741998432395327),(1580,2576145825245948775514051426123793),(1592,9445872513900143747260),(1609,963870386419851397),(1619,16643711001),(1626,9297978754048064987190),(1628,1134992872836702269),(1633,16712007895),(1640,14093884496544365289527),(1643,7268737825104515448904),(1644,14093884494344469831742),(1653,2576175541549990419747866755711056),(1666,96717644530285399425548319),(1668,14020097521898996146236),(1686,107598678076773038438522948),(1691,108312969494662),(1693,127008022913159),(1700,1135026966958932116),(1708,74357719596934553157623974),(1711,702645111263600673),(1713,125358419640452),(1721,108505446021268330798006310),(1723,1004420922859913246),(1732,1393957207461124122863912534668262649907879961),(1737,15436906723),(1745,136347495702553),(1746,16643792921),(1750,16979828883),(1761,5903647235698736742416),(1763,1139547059999326328),(1764,115461677007078480159907902),(1765,135254360244374),(1774,1143996227424518168),(1778,17114800321),(1783,139104933036225),(1785,14362288225),(1786,139104933036273),(1792,712729),(1799,14093884491596093440062),(1801,10201260056),(1803,125908712800453),(1812,14765711556),(1813,125356339265668),(1818,107598678099293235598630948),(1820,14765670533),(1828,991319),(1833,114852638899398225093468189),(1837,4685909879623765975069),(1851,139102315061401),(1852,139102650605721),(1868,1135039063399170237),(1869,1108007568822427783),(1873,139104932995287),(1874,139646433435735),(1882,96718751334932021088878623),(1887,4686035998006323879967),(1897,1035933475532513344),(1898,1144040757646008425),(1901,9335088447419096809500),(1902,124826276857168574034927678),(1907,83569393983560),(1908,10201342039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722622 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x232a033c4ff122d 0x1ce46688cf09fe 0x403ccee9092d 0x21da040c02500fb) (w 0xc6409a820309be 0x274c59381110ba2 0x1cc62c83970746 0x396c2ab893d0386)) (q (w 0x27b451e864106c2 0x67427f8a31146e 0xbc0128067009e 0x11c01680010102) (w 0x2c9c08881148107 0x23e00082be810b 0xe8c05f8c591b85 0x155c0da8361039a))) (q (q (w 0x24e72d8001005e 0x24c4e986e50109 0x28dc51e8e5b127a 0x13c162808f1462) (w 0xb4000802f00ce 0x20c0408025008e 0x206023895100cf 0x17a041c00109ad)) (q (w 0x13fc041405f894e 0x44406780768107 0x5640b08c0280ef 0x44435982dd05be) (w 0x220a042cbeb07a2 0x215c2e8858b0176 0x91c44e8701145e 0xe5c1cf847500fe)))) (q (q (q (w 0x153c2aa836b05a6 0x153427284e709d2 0x28c436c8a030dbe 0x6d416686c5005a) (w 0x13c4f68325122e 0x232c0e1805e811f 0x280c1238a2f0072 0x13c4f681b5025e)) (q (w 0x27b4048893d011e 0x11c0338079009e 0x28ec48b80011456 0xe60418a370102) (w 0x15342ac80851279 0x12dc05b405f805a 0x38d42c482e903ce 0x215c4278843034e))) (q (q (w 0x227445188a70f6a 0x1f3c03f80611152 0x91c49e8a2f17c6 0x28c45198a0300ee) (w 0x14dc1b686c5005a 0x13c4f681b5146e 0x11c0008a2b00be 0x245c01c89d300fa)) (q (w 0x20403380831476 0x13c4814039804a 0xbc478405f9402 0x28f41238a2e80c3) (w 0x12d427f802480cf 0x1dc7738a2c80ef 0x27c203bc04f096a 0x12d403b807d858a))))) (q (q (q (q (w 0x28c203bc001008e 0xb4529807f89fe 0x428184b48103 0x1c52041c025008e) (w 0x24f403981351646 0x6f40e386410ba2 0x1aac0a48a3d0e02 0x37c73b804b12a2)) (q (w 0x12d404088ef1b5a 0x20c01280470072 0x12d427f80770002 0x1ce0008025008e) (w 0x2060de8109018d 0x12d4012807310dd 0x2962039c001008e 0x11c25a8073160a))) (q (q (w 0x37c04040738002 0x27b2040c8ef127a 0x232a042c8ef009e 0x185c56281e102ae) (w 0xd8c03389d30ba6 0x2044f68ebf01de 0x13fc02780df1462 0x594023802d1dd2)) (q (w 0x9403980610072 0x18458280010106 0xe60008083004a 0x28ea027c8ad01a9) (w 0x11c01284ff095e 0x404180610072 0x1dc19283a300ae 0x18436a80250aae)))) (q (q (q (w 0x274a02bc0010106 0x8cc02b8067964e 0x11c055802509fe 0x404180610072) (w 0x602380390ede 0x401cc50b0049 0x15e106831a808f 0x1ce51f801114bd)) (q (w 0x3740fd853f037d 0x15fc05a858f0c52 0x8c43d440778dda 0xd7c00083310d82) (w 0x2ed4144822c8103 0xe8c622816b05c6 0xd8c00083310d82 0x23e2a181d08107))) (q (q (w 0x1242048c50f0001 0x334413a87470d3a 0x28f2049c3a300aa 0x9204aca2b0022) (w 0x11e02388ef0122 0x2f0414480030489 0x20043f883710102 0x185407c88a9113a)) (q (w 0xbb417781e305fa 0x1b041d1836304c2 0x11c09788eb0002 0xe38382cd0b26) (w 0x45c025813301a9 0x8da025c0c7021a 0x4bc4758301000a 0xa2416687e5008e)))))) (q (q (q (q (q (w 0x1bdc44b87f10746 0x24600086c10662 0x2742025c04b008d 0x405f80df1192) (w 0x87c0a34097808e 0x204cc0470286 0x14c0a2409b9be6 0x640c980538232)) (q (w 0x11c04d84cd12fa 0x64029409b8002 0x26c012409d9a76 0x28672480008137) (w 0x1b4419881510049 0x142c04a40a98002 0x94057c0a1012b 0x8b417740b38002))) (q (q (w 0x4bc00086c105da 0x3c430640b5808e 0x6d402882850a9a 0x28bc5198e79122e) (w 0x23ac2858df31476 0x1b440128047025e 0x26c05983a30002 0x16542c1880e80a3)) (q (w 0x1bdc2858a2f154a 0xd8c13f826105da 0x4bc47586c100a2 0xcc42d98025008e) (w 0xe8c00086d1059a 0x136a028c09b0166 0x184451d8019011e 0x28cc266800312fa)))) (q (q (q (w 0x163c1ba850b1be6 0x16cc012804700a2 0x2cc04d80010662 0x10455580048007) (w 0xa145bc817f0fee 0x6d41b08e5b003e 0x11c09788eb0d82 0x436882cd0662)) (q (w 0xc0d440058746 0x724025401f8002 0x42858df3122e 0x7c0128041808e) (w 0x2b3c11186f88097 0x285444e850b1be6 0x2cc00080250096 0x2028c047003e))) (q (q (w 0xcc120409b807a 0x1dc616804f0052 0x1ec00c850b1476 0x42bf82c10136) (w 0x11c00f8051004a 0xfc0e58bf88053 0x70429480f119ae 0x136c295808f16ee)) (q (w 0x28ec49e8a3709ba 0x88c00c80a30a16 0x26c266807b0dda 0x28405980250052) (w 0x7c02880010652 0x7e0258165008e 0xa64f7809d1399 0x1ec00c80530259))))) (q (q (q (q (w 0xa401280010136 0x11c00180a1003e 0x253460c89288007 0x138c0488047012e) (w 0x225c3f88c4501e2 0x90c0cf86c10dee 0x4001809b0022 0x43c000401f8166)) (q (w 0x4bc04189d28053 0x2abc44b87e50fe2 0x1542858047111a 0x1bdc4458acf0052) (w 0x44121819f0d82 0x26c27180b30006 0x39e448b40338002 0x244019850b003e))) (q (q (w 0x90c059802909c6 0x11c00080030022 0x18a448e401f8136 0x28ec73c8737035a) (w 0x16242958473049a 0x843eb82ad0972 0xa0c01d8c4f0f8e 0x34142af896b01f6)) (q (w 0x6040d080a90436 0x37241a98355003e 0xa2466c80f1016a 0xe8c0488081188a) (w 0x224c09788eb059a 0x1f943dd87f11002 0x11c44a8843112e 0x2b3c01480550a16)))) (q (q (q (w 0x67c36086f71116 0x2cc00180110486 0xcc000809b09c6 0x94000850b13a6) (w 0x40d98684803f 0x177404d8003008e 0x3b6c53b40218002 0x138c00280208053)) (q (w 0x11c00280290136 0x7c04d84e30006 0xa4c00f4021804a 0x8601080030002) (w 0x8400080031da5 0x1e5c05a4021803e 0x81c2da83d31616 0xa61d182cd06c6))) (q (q (w 0x44c0de8143008d 0xa44a2891f0186 0x4bc3528ebf000a 0x4412184e3008e) (w 0x40cf80030136 0xa4c0128021003e 0x3b4c00f80010006 0x3b5400f80030002)) (q (w 0x26c0088003003e 0x1cac10540058002 0x385c256837f18e2 0x14842c483451a92) (w 0x30b405e852b02be 0x67435684db1ac6 0x41c07a80d5094e 0x1c1406781450132))))))) (q (q (q (q (q (q (w 0x157c186874501e2 0xc00882430766 0x88c26682cd0652 0x404d807b0032) (w 0xe449e4019808e 0x2b3c42182230032 0x225c44588950fe2 0x4412186c10dee)) (q (w 0x11c00280030136 0x29200cc0010652 0xc00080190ada 0x7543324019800a) (w 0x1334111836d127a 0x64383850b0082 0xca402380050136 0x2bc00040058002))) (q (q (w 0x40c98025000a 0xac42d28062800b 0x37c1ec842b039e 0x16416e8abf09b2) (w 0xe140c7826503d2 0x33c0e080c900ea 0x92c0b881d91b96 0x4400184cd0132)) (q (w 0x1408c86f10002 0x11a000c09b008e 0x1404d800304ee 0x2f7400e40018002) (w 0x133407281f300da 0x23c001c001020a 0x16000813b15de 0x66200cc1190c9d)))) (q (q (q (w 0x760008b2b0dc6 0x40028e490029 0x863bc8a38803f 0x296a014c00100b9) (w 0x2f74010802909fe 0xbc00080e503e6 0xfb4002c005003e 0x21ac47f401f856e)) (q (w 0x28da010c01f000a 0x82014ca391d46 0x21ac52d886b1b4a 0x140074021803e) (w 0x384a007c021003e 0x3c01084b5000a 0x3c01084b51c02 0x35428e8e9a800b))) (q (q (w 0x4145ee8633001a 0x3940018aef001b 0x2bbc0c2800c801f 0x7cc1fa80e50006) (w 0x5447840038002 0x7cc007400d8002 0x3e00081850002 0x34007800311e5)) (q (w 0x3641704003892a 0xadc001400d82fa 0x3c01a8002801f 0x36000800c8007) (w 0x437880e50031 0x562af8102801f 0x1bbc74c86810089 0x2da42d580eb084a))))) (q (q (q (q (w 0x59c38186a917ba 0x1c740f986270ef2 0x4001802d000a 0xfec1908016800b) (w 0x4380870302ce 0x7cc00680d5000a 0x400186270a3e 0x140468002800b)) (q (w 0x35403580428007 0x53c08580a6800b 0x90403787e7041e 0x53a00bc0010c4a) (w 0x1ac17b806f0422 0x18cc00b80d5000a 0x416d40058002 0x6600082e0802f))) (q (q (w 0x3aa00fc0010609 0x406c40218002 0xce00080ec805f 0xbe201ac00105ad) (w 0x416c403b8002 0x106000837c807f 0x17da021c0010719 0x43a040458002)) (q (w 0x12e00087cc808f 0x2432027c001029d 0x44bb40518002 0x156000815c80a7) (w 0x2d4202cc0011321 0x44dd405d8002 0x1b60008a9c80c7 0x193a037c00115dd)))) (q (q (q (w 0x447d40778002 0x2060008b3080f7 0xe3a041c0011bb9 0x45be408d8002) (w 0x25e00082508123 0x2cca04cc00117e1 0x4058409b8002 0x286000834a813b)) (q (w 0x25ea051c00106cd 0x453740a58002 0x2a6000873e814f 0xb52057c00101c9) (w 0x402d40b18002 0x2ce000838080b7 0x2f7205ac0010809 0x411340b78002))) (q (q (w 0x2ee00081f08173 0x1802013c001004d 0x404540bd8002 0x2fe00085ca8117) (w 0x1f0204fc001013d 0x417b40c18002 0x22600080888187 0x342062c00101cd)) (q (w 0x410b40c78002 0x32e00082f08193 0x662066c001030d 0x40c240cf8002) (w 0x1a846b984868003 0x296a068c6d70d46 0x130c00940d380e6 0x1cb439781cf0cb6)))))) (q (q (q (q (q (w 0x30c0a4804f0082 0x2bc2668d6300d6 0x4e001806f011e 0x10636586d713c5) (w 0xda465c850b124d 0x52200ac707002a 0x358c03580c302f6 0xc03780af099a)) (q (w 0x241435f814a81b3 0x544a189351296 0xc037852b0082 0x2eac65a8bca802b) (w 0x394a06dc003065a 0x29a449380dd8d86 0x277206dc00301b6 0x252a06fc73b157a))) (q (q (w 0x2b3c06f8935065a 0x1a400a80db113a 0x56037852b0082 0x5406dc1a913f9) (w 0x4a00ac0a701b2 0xfd426680151cee 0x2a2c01c8a368027 0x37cc03040138026)) (q (w 0x36940128013002b 0xc46b14013804a 0x1334057804b0226 0xe60f680318006) (w 0xe406fc03111fd 0x940098da5002a 0x1cec00781ec8027 0x26c02e80d4801f)))) (q (q (q (w 0xbc01980d4802b 0xcc05d80188073 0x354017809c80bb 0x3c063805d1892) (w 0x3e00980350de2 0x83403a804f0029 0xd404481730632 0x38e6f98a4a8113)) (q (w 0x47c04e400f801e 0x31c02e80d5005e 0x28fc017c6f1006a 0x245a007c013001e) (w 0xb2c4e9893d089a 0x18c69b835300da 0xcf40788117021a 0x4e018804b015e))) (q (q (w 0x364009832d13a5 0x4e02081ed0a16 0x17fc10886611ab1 0x2dc028804f0d2e) (w 0x34dc03180a7000a 0x157c08b810d1546 0x364018894b067a 0x278c39d866b0efa)) (q (w 0x14ac02580af14d2 0x368c00188ff00de 0x94071800f0026 0x4e017800581b6) (w 0x29c49f85170111 0xd4c6848eb50196 0x200401388f10182 0x12344468aaf112e))))) (q (q (q (q (w 0x177c39d8413066a 0x292c15b80031482 0x3c002801313de 0x3e05c81ec800b) (w 0x354009c0bb003d 0x31c0648014804f 0x4a00ac0350de2 0x9a009c0d50066)) (q (w 0x3c002402781ae 0x4e04d8012801f 0x21a007c00f0049 0x3c52d80050172) (w 0x12007c22b000b 0xe2007c00f0a12 0x1422020c31f00ea 0x1cec007877b1656))) (q (q (w 0x28ba007c025000a 0x12e00188f50a1a 0x124c3dd898b1279 0xac45b81230ab6) (w 0xd5c4b780930026 0x15ec14c835306ca 0x162c06880f1040a 0xe8c195864101c2)) (q (w 0xa451889170dae 0xb447789d31466 0x357c66185d10de6 0x12d4054801d0096) (w 0x10ac0918abe8053 0x38e471481fd0142 0xae00184cd1676 0x6c009813911b9)))) (q (q (q (w 0xac295872d011e 0x23dc47e80e10976 0x2cac6fa802d0e76 0xe8c28686e3003a) (w 0x12d400e80291566 0x740258023000a 0x1400784b5005e 0x2d840d2400f804a)) (q (w 0x143452c401383fa 0x218405c89b911fa 0x846b1401b8dc6 0x1c00184cd003b) (w 0x21840598081004e 0x1e002800f0dc6 0x28c448b853701e5 0xc5178a331476))) (q (q (w 0x29c3838cea8047 0x15342868003019a 0x642013c4bb0026 0x174401180270a1a) (w 0xb400a8cc3015a 0x14007801b07be 0x1b8c6f78025000e 0x1425a800f000a)) (q (w 0x28da003c495000b 0x1c05384ff095e 0x3e0028503000a 0x56001805d0039) (w 0x6e29b809911b5 0xc47a80dd11b5 0x3dc4578aaf012e 0x6c02e80050aae)))))))) (q (q (q (q (q (q (w 0x1c0435586ad002a 0x13fc04280030156 0x1dec05f4015800a 0x1c39d801511fa) (w 0x14700800f0e3a 0x2ac27f8066802b 0x1dec597401b800a 0x1c39d801b13c2)) (q (w 0x3e00a800f0e3a 0x1470080b90865 0x13fc4dc4015801e 0x3e0078015000a) (w 0x2d200ac003145d 0x34b40f1841d008a 0x2bc76e884b1c6a 0x138c03c802d1462))) (q (q (w 0x60c49e401b89fe 0x2fe448b801d8162 0x13ac2c382a91466 0x7740d3867916b2) (w 0x19ac2ab86410676 0x2bc5188a6509fe 0x19ac04684ff005a 0x216c43e80790006)) (q (w 0x22dc45888b30f76 0x138c00d86911622 0xe8c18380ad0aae 0x13ac00e88ca8037) (w 0x1eec42d81a712de 0x21dc45b88b1026a 0xdc76e8e0f040a 0x2b433585570c82)))) (q (q (q (w 0x6d41d184ff060e 0xb405789171462 0xc335808d09fe 0x181430c861b00f2) (w 0x28c200dc4e30036 0x6c03e401d805a 0x13fc00a801d0ba6 0x29c002800f000e)) (q (w 0x22a00ac0051c02 0x1bcc47789d30196 0x1c00a8e0109fe 0x16401c4015800a) (w 0x13fc05f88ee8037 0x1dec00380050a06 0x3c33580150e3a 0x3ba400240078e76))) (q (q (w 0x1da002c0070172 0x92003c0350082 0x2e447f4005800a 0x2e4477400f93fa) (w 0x23c40088902802b 0x1cc0028094803b 0x33c03d4023800a 0x1ba438889630d76)) (q (w 0x2a4c47f84cd0002 0x364c1ef802300c2 0x125400180050b66 0x1400e4027814e) (w 0x74018803c803b 0xa406f80608053 0x2440618e2a8053 0x1254014402b8006))))) (q (q (q (q (w 0x36940694027804e 0x329c00280270053 0x4f42a54027804e 0xde00080d900de) (w 0x2a4c013871d0b66 0x140118a4b11fe 0xda40dc8d88804f 0x34c6d28026807b)) (q (w 0x303a013c495000a 0x15a020c0d500a6 0x1163758035079e 0x10637580390081) (w 0x4c405e81410085 0x1d418f831b0092 0xd402e80550082 0x3a92020c0450dd6))) (q (q (w 0x8a021c023000a 0x1cf2011c0250a02 0x1746e3828f007e 0x358c0c4896300a6) (w 0x403780af0056 0x2a4c01880d9099a 0x1400188ff1496 0x8c0138a7507be)) (q (w 0xf2000c0050052 0x2011c3a102d2 0x10453c4001892a 0xa600180051b26) (w 0x640a080490071 0x10c00580bd002e 0xa410a866f163a 0x401a802707be)))) (q (q (q (w 0x504061400b800a 0x50200cc31d00d6 0x3400b80d50092 0xbc095800d806a) (w 0x4c41e880bd0032 0x29d410a866f163a 0x401a800b1526 0x600283df004e)) (q (w 0x1dea005c005167d 0x1bfc04b8e390e5a 0x20c05280b7003e 0x240c00083df026e) (w 0x2e00580050006 0x18200bc0af0289 0x2544379802d006e 0x1d845b086668033))) (q (q (w 0x7e02986ef00b6 0x9e00184ff145d 0xfac0d382090239 0x2164299852d1096) (w 0x784051859b0ff2 0x28cc51b8be318a6 0x1b0c2c580ad13a6 0x2940f184ff0006)) (q (w 0x324c04b86b90992 0xb45ef84e3015e 0x63400f40298006 0x2bc0de83330316) (w 0x17440148026803f 0x940ce83530e02 0xb436f8951003e 0x64012807f07be)))))) (q (q (q (q (q (w 0xac4a88149014e 0x2c3b7802d015e 0x1c0200bc0170002 0x2c36f8017013e) (w 0x254400040178002 0x352406288228033 0x260048c3f1ac6 0x1842668cc3027a)) (q (w 0xc36f86f3005a 0x23bc479801909fe 0x7e000800b002e 0x1e4453807103e9) (w 0x7ac29b83690e4a 0x7c010803311b6 0x185c47788f30976 0x1dbc47e8019014e))) (q (q (w 0x5c47a80010016 0x14571800b8006 0x66286800a802f 0x400b89511475) (w 0x133436f8008803f 0xc016813d1986 0x2b0c00c801e8013 0x35da00fc001002e)) (q (w 0xcc0fa89170046 0x1c7409780090042 0x274c1958a2f0d86 0x4bc03c8003000a) (w 0x7c00080170016 0x2e0128019145a 0x174023800d0035 0x1b9401a8137000e)))) (q (q (q (w 0x10400280010016 0x40168d9307be 0x192000c0030016 0x454d4007800a) (w 0x72005c0070022 0x140400580b90a1e 0x1434007400d9472 0x3600680010a16)) (q (w 0x52007c00113d9 0x1c008800f03b6 0x2e4288801c800f 0x296c003800b0a0a) (w 0x2b9c37f4007801a 0x40038a010dbe 0x364004400b800a 0x27ba004c021000e))) (q (q (w 0x27b4004800d89fe 0x28044f8800b0e3a 0xa6a004c0050002 0x2fbc01d804d07f2) (w 0x352403486bb0072 0x4f42a685770e96 0x364c2668b2b0026 0xb44fa85d30dbe)) (q (w 0x27ec4f684bb13e6 0x27c40038a010ede 0x3400180050002 0x185c00489110a6e) (w 0x27b44f9800b0e3a 0x1c500876f13f6 0xc002800113e2 0x28040168d930082))))) (q (w 0xc0028001000e 0x4286805e8007 0x28f452f8005000e 0xc0038de5000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h44 h64 h92 h100 h106 h112 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z4078,Z934,Z934⟩,(R Z1653 u92 92),(R Z2696 u100 100)⟩,⟨⟨(R Z298 u69 69),Z3832,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1140 21),Z4157,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1936 101),Z2900⟩,⟨⟨Z530,Z3938,Z530,Z530⟩,(R (R Z1338 u92 92) u122 122),(R u44 Z2229 44),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z724,Z4010,Z724,Z724⟩,Z1538,Z2437,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z4098,Z985,Z985⟩,Z1728,Z2770⟩,⟨⟨Z402,Z3875,Z402,Z402⟩,Z1180,(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨Z555,Z3955,Z555,Z555⟩,(R Z1392 u92 92),(R u101 Z2311 101),(R Z3180 u64 64)⟩,⟨⟨Z780,(R Z4027 u20 20),Z780,Z780⟩,Z1559,Z2577,Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u92 92),Z4125,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R Z1814 u100 100),Z2811⟩,⟨⟨Z460,(R Z3900 u20 20),Z460,Z460⟩,Z1226,Z2031,(R u57 Z2950 57)⟩,⟨⟨(R Z613 u108 108),(R Z3972 u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u85 Z1475 85),(R u106 Z2362 106),(R Z3232 u64 64)⟩,⟨⟨Z806,Z4044,Z806,Z806⟩,Z1586,Z2630,Z3500⟩⟩,⟨⟨⟨Z172,Z3792,Z172,Z172⟩,⟨(R u21 Z1080 21),Z4141,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1898 101),Z2851⟩,⟨⟨Z499,Z3921,Z499,Z499⟩,Z1282,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3027 121)⟩,⟨⟨(R Z669 u69 69),Z3990,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,Z2394,Z3263⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4061,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1608,Z2659,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z957 u20 20),Z4084,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1658 u92 92),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z331,Z3854,Z331,Z331⟩,⟨(R u21 Z1144 21),Z4161,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1940 101),Z2909⟩,⟨⟨Z539,Z3942,Z539,Z539⟩,Z1362,(R u44 Z2233 44),(R u57 Z3111 57)⟩,⟨⟨Z751,Z4014,Z751,Z751⟩,Z1542,(R Z2459 u64 64),Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z4102,Z1019,Z1019⟩,(R u106 Z1758 106),Z2790⟩,⟨⟨(R u1 Z411 1),Z3879,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨⟨Z559,Z3959,Z559,Z559⟩,Z1398,(R u101 Z2322 101),Z3192⟩,⟨⟨Z786,(R Z4031 u20 20),Z786,Z786⟩,Z1563,(R Z2588 u122 122),Z3441⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1060 85),Z4129,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u44 Z1827 44),Z2815⟩,⟨⟨Z471,Z3905,Z471,Z471⟩,Z1232,Z2064,Z2999⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3977,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u85 Z1487 85),Z2375,(R Z3236 u64 64)⟩,⟨⟨Z815,Z4048,Z815,Z815⟩,Z1592,Z2643,Z3519⟩⟩,⟨⟨⟨Z179,Z3811,Z179,Z179⟩,⟨Z1102,Z4145,Z1102,Z1102⟩,(R u37 Z1906 37),Z2856⟩,⟨⟨(R u106 Z503 106),Z3925,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1302,(R u44 Z2177 44),(R u121 Z3037 121)⟩,⟨⟨Z678,(R Z3994 u100 100),Z678,Z678⟩,Z1516,Z2402,Z3295⟩,⟨⟨(R Z906 u20 20),Z4065,(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1629 u64 64),(R Z2673 u20 20),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z4088,Z969,Z969⟩,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1157 85),Z4165,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 Z1969 37),(R u57 Z2915 57)⟩,⟨⟨Z544,Z3946,Z544,Z544⟩,Z1366,(R u44 Z2243 44),(R u121 Z3132 121)⟩,⟨⟨Z762,(R Z4018 u20 20),Z762,Z762⟩,Z1547,Z2537,Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R Z4107 u100 100),Z1027,Z1027⟩,Z1773,Z2794⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,Z2019,(R u121 Z2940 121)⟩,⟨⟨(R u44 Z569 44),(R Z3963 u20 20),(R u44 Z569 44),(R u44 Z569 44)⟩,Z1407,Z2339,(R Z3205 u122 122)⟩,⟨⟨Z791,Z4035,Z791,Z791⟩,Z1571,(R Z2593 u122 122),Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3780,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1065 85),(R Z4133 u112 112),(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2837⟩,⟨⟨Z488,Z3913,Z488,Z488⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),(R u57 Z3003 57)⟩,⟨⟨Z622,(R Z3981 u20 20),Z622,Z622⟩,Z1496,Z2385,Z3252⟩,⟨⟨Z830,Z4052,Z830,Z830⟩,Z1598,Z2647,Z3525⟩⟩,⟨⟨⟨Z262,Z3821,Z262,Z262⟩,⟨(R u85 Z1107 85),Z4149,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1911 37),Z2863⟩,⟨⟨Z512,Z3930,Z512,Z512⟩,Z1312,Z2213,(R u121 Z3041 121)⟩,⟨⟨Z697,(R Z4000 u112 112),Z697,Z697⟩,Z1524,Z2421,Z3303⟩,⟨⟨Z923,(R Z4070 u112 112),Z923,Z923⟩,Z1634,Z2678,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z980,Z4094,Z980,Z980⟩,(R u101 (R u65 Z1703 65) 101),Z2765⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,(R u85 Z1167 85),Z1983,(R u57 Z2921 57)⟩,⟨⟨Z548,Z3951,Z548,Z548⟩,(R Z1388 u92 92),(R u37 Z2296 37),(R u121 Z3144 121)⟩,⟨⟨Z775,(R (R Z4022 u20 20) u100 100),Z775,Z775⟩,Z1554,Z2562,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1036 u92 92),(R Z4111 u100 100),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1808,Z2799⟩,⟨⟨(R u65 Z449 65),Z3895,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,Z2026,(R u121 Z2944 121)⟩,⟨⟨Z593,Z3967,Z593,Z593⟩,(R u21 Z1449 21),Z2349,(R Z3210 u122 122)⟩,⟨⟨Z796,Z4040,Z796,Z796⟩,Z1582,Z2616,Z3465⟩⟩,⟨⟨⟨Z139,Z3786,Z139,Z139⟩,⟨(R u85 Z1073 85),(R Z4137 u112 112),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1892 101),Z2841⟩,⟨⟨(R u106 Z495 106),Z3917,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1268 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3013 57)⟩,⟨⟨Z645,Z3985,Z645,Z645⟩,Z1504,Z2389,Z3259⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4057,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1603,Z2652,Z3547⟩⟩,⟨⟨⟨Z289,Z3827,Z289,Z289⟩,⟨(R u21 Z1130 21),Z4153,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1931,(R Z2881 u64 64)⟩,⟨⟨Z522,Z3934,Z522,Z522⟩,Z1322,(R Z2220 u108 108),Z3083⟩,⟨⟨Z711,Z4004,Z711,Z711⟩,Z1530,Z2428,(R Z3313 u112 112)⟩,⟨⟨Z927,Z4074,Z927,Z927⟩,Z1646,Z2686,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R Z4079 u100 100),Z936,Z936⟩,(R Z1654 u92 92),Z2700⟩,⟨⟨Z305,Z3833,Z305,Z305⟩,⟨(R u21 Z1141 21),Z4158,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u101 Z1937 101),Z2902⟩,⟨⟨Z531,Z3939,Z531,Z531⟩,(R Z1339 u122 122),(R u44 Z2230 44),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z747,Z4011,Z747,Z747⟩,Z1539,(R u44 Z2442 44),Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z4099,Z988,Z988⟩,(R Z1734 u42 42),Z2771⟩,⟨⟨Z404,Z3876,Z404,Z404⟩,Z1182,(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨Z556,Z3956,Z556,Z556⟩,Z1393,(R u101 Z2316 101),(R Z3181 u64 64)⟩,⟨⟨Z781,(R Z4028 u20 20),Z781,Z781⟩,Z1560,Z2579,Z3432⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1044 21),Z4126,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1819,Z2812⟩,⟨⟨Z462,Z3901,Z462,Z462⟩,Z1227,Z2047,(R u57 Z2951 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3973,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u85 Z1478 85),(R u106 Z2372 106),(R Z3233 u64 64)⟩,⟨⟨Z808,Z4045,Z808,Z808⟩,Z1587,Z2639,Z3501⟩⟩,⟨⟨⟨Z173,Z3793,Z173,Z173⟩,⟨(R u21 Z1081 21),Z4142,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1901 101),Z2852⟩,⟨⟨(R u106 Z500 106),(R Z3922 u20 20),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1288,Z2170,(R u121 Z3028 121)⟩,⟨⟨(R Z670 u69 69),Z3991,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,Z2398,Z3291⟩,⟨⟨Z883,Z4062,Z883,Z883⟩,Z1611,Z2661,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R Z4085 u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1659,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z332,Z3858,Z332,Z332⟩,⟨(R u21 Z1145 21),Z4162,(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z1958,Z2910⟩,⟨⟨Z541,(R Z3943 u20 20),Z541,Z541⟩,Z1363,(R u44 Z2240 44),(R u57 Z3112 57)⟩,⟨⟨Z756,Z4015,Z756,Z756⟩,Z1543,(R u57 Z2490 57),Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3727,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1021,(R Z4104 u100 100),Z1021,Z1021⟩,(R Z1761 u100 100),Z2791⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨⟨Z560,Z3960,Z560,Z560⟩,Z1400,Z2329,Z3198⟩,⟨⟨Z787,(R Z4032 u20 20),Z787,Z787⟩,Z1565,(R Z2589 u122 122),Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1061 85),Z4130,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u44 Z1829 44),Z2823⟩,⟨⟨Z476,(R Z3906 u100 100),Z476,Z476⟩,Z1235,(R u57 Z2076 57),(R u57 Z3000 57)⟩,⟨⟨Z618,Z3978,Z618,Z618⟩,(R u85 Z1488 85),(R Z2379 u112 112),Z3240⟩,⟨⟨Z820,Z4049,Z820,Z820⟩,Z1595,Z2644,Z3521⟩⟩,⟨⟨⟨Z181,Z3817,Z181,Z181⟩,⟨(R u85 Z1103 85),Z4146,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1907 37),Z2859⟩,⟨⟨(R u106 Z504 106),Z3926,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1309,(R u44 Z2179 44),(R u121 Z3038 121)⟩,⟨⟨Z684,Z3997,Z684,Z684⟩,Z1518,Z2404,Z3297⟩,⟨⟨Z920,Z4066,Z920,Z920⟩,(R Z1630 u64 64),Z2674,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3658,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z4089,Z970,Z970⟩,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,⟨(R u85 Z1158 85),Z4166,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u37 Z1971 37),(R u57 Z2918 57)⟩,⟨⟨Z545,Z3947,Z545,Z545⟩,Z1367,(R u44 (R Z2247 u42 42) 44),(R u121 Z3137 121)⟩,⟨⟨Z771,(R Z4019 u20 20),Z771,Z771⟩,Z1550,Z2541,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,(R Z4108 u100 100),Z1028,Z1028⟩,Z1775,Z2796⟩,⟨⟨(R u65 Z443 65),Z3884,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,Z2022,(R u121 Z2941 121)⟩,⟨⟨(R u44 Z572 44),Z3964,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1410,Z2343,(R Z3206 u122 122)⟩,⟨⟨Z792,Z4036,Z792,Z792⟩,Z1572,Z2594,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3782,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1066 85),(R Z4134 u112 112),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1889 101),Z2838⟩,⟨⟨(R u106 Z489 106),Z3914,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 Z1248 57),(R u121 Z2102 121),(R u57 Z3010 57)⟩,⟨⟨Z630,(R Z3982 u20 20),Z630,Z630⟩,Z1500,Z2386,Z3253⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4053 u100 100),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1599,Z2648,Z3528⟩⟩,⟨⟨⟨Z284,Z3823,Z284,Z284⟩,⟨(R u85 Z1109 85),Z4150,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1913 37),Z2866⟩,⟨⟨Z515,(R Z3931 u112 112),Z515,Z515⟩,Z1313,(R Z2217 u108 108),Z3052⟩,⟨⟨Z701,Z4001,Z701,Z701⟩,Z1525,Z2425,Z3305⟩,⟨⟨Z924,Z4071,Z924,Z924⟩,Z1640,Z2680,Z3591⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨Z982,Z4095,Z982,Z982⟩,(R u101 (R u65 Z1704 65) 101),Z2766⟩,⟨⟨Z379,Z3868,Z379,Z379⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u57 Z2922 57)⟩,⟨⟨Z550,(R Z3952 u112 112),Z550,Z550⟩,(R Z1389 u92 92),Z2299,Z3155⟩,⟨⟨Z776,(R Z4024 u20 20),Z776,Z776⟩,Z1556,Z2563,Z3385⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u92 92),(R Z4112 u100 100),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1809,Z2802⟩,⟨⟨(R u65 Z450 65),Z3896,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,Z2028,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,(R u21 Z1452 21),(R Z2351 u42 42),Z3211⟩,⟨⟨Z797,(R Z4041 u112 112),Z797,Z797⟩,Z1583,Z2617,Z3467⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4138 u112 112),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1894 101),Z2842⟩,⟨⟨Z496,Z3918,Z496,Z496⟩,(R u121 Z1271 121),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3014 57)⟩,⟨⟨Z647,Z3986,Z647,Z647⟩,Z1507,Z2390,Z3260⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4058,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1604,Z2653,Z3563⟩⟩,⟨⟨⟨Z290,Z3828,Z290,Z290⟩,⟨(R u21 Z1131 21),Z4154,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1932 101),(R Z2884 u64 64)⟩,⟨⟨Z524,Z3935,Z524,Z524⟩,Z1331,(R Z2221 u108 108),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z713,Z4006,Z713,Z713⟩,Z1532,(R Z2430 u112 112),(R Z3314 u112 112)⟩,⟨⟨Z929,Z4075,Z929,Z929⟩,Z1647,Z2688,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,(R Z4080 u100 100),Z954,Z954⟩,(R Z1655 u92 92),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z308,Z3835,Z308,Z308⟩,⟨(R u21 Z1142 21),Z4159,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1938 101),Z2903⟩,⟨⟨Z532,Z3940,Z532,Z532⟩,(R (R Z1340 u92 92) u122 122),(R u44 Z2231 44),Z3105⟩,⟨⟨Z748,Z4012,Z748,Z748⟩,Z1540,(R u44 Z2448 44),Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,Z4100,Z1016,Z1016⟩,(R u106 Z1755 106),Z2777⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,Z1191,(R u101 Z1997 101),(R u57 Z2929 57)⟩,⟨⟨Z557,Z3957,Z557,Z557⟩,Z1395,(R u101 Z2317 101),(R Z3182 u64 64)⟩,⟨⟨Z783,(R Z4029 u20 20),Z783,Z783⟩,Z1561,Z2583,Z3433⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1046 21),Z4127,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u44 Z1820 44),Z2813⟩,⟨⟨Z465,Z3902,Z465,Z465⟩,Z1230,Z2053,(R u57 Z2953 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3974,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u85 Z1481 85),(R u106 Z2373 106),(R Z3234 u64 64)⟩,⟨⟨Z809,Z4046,Z809,Z809⟩,Z1588,Z2641,Z3505⟩⟩,⟨⟨⟨Z175,Z3797,Z175,Z175⟩,⟨(R u21 Z1082 21),Z4143,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2853⟩,⟨⟨(R u106 Z501 106),Z3923,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1290,(R u44 Z2171 44),(R u121 Z3029 121)⟩,⟨⟨Z671,Z3992,Z671,Z671⟩,Z1514,Z2399,Z3292⟩,⟨⟨Z901,Z4063,Z901,Z901⟩,Z1617,Z2664,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R Z4086 u112 112),Z967,Z967⟩,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z333,Z3859,Z333,Z333⟩,⟨Z1154,Z4163,Z1154,Z1154⟩,(R u37 Z1960 37),Z2911⟩,⟨⟨Z542,Z3944,Z542,Z542⟩,Z1364,(R u44 Z2241 44),(R u57 Z3117 57)⟩,⟨⟨Z757,Z4016,Z757,Z757⟩,Z1544,Z2511,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R (R Z4105 u100 100) u112 112),Z1022,Z1022⟩,Z1765,Z2792⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1205 u20 20),Z2011,(R u121 Z2938 121)⟩,⟨⟨Z564,Z3961,Z564,Z564⟩,Z1401,Z2332,Z3200⟩,⟨⟨Z789,(R Z4033 u20 20),Z789,Z789⟩,Z1566,(R Z2591 u122 122),Z3446⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1062 85),Z4131,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u44 Z1835 44),Z2824⟩,⟨⟨(R Z481 u42 42),Z3908,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),(R u57 Z3001 57)⟩,⟨⟨Z619,Z3979,Z619,Z619⟩,(R u85 Z1490 85),Z2382,Z3247⟩,⟨⟨(R Z826 u112 112),Z4050,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1596,Z2645,Z3522⟩⟩,⟨⟨⟨Z184,Z3818,Z184,Z184⟩,⟨(R u85 Z1104 85),Z4147,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1908 37),Z2860⟩,⟨⟨(R u106 Z505 106),Z3927,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1310,Z2196,(R u121 Z3039 121)⟩,⟨⟨Z689,Z3998,Z689,Z689⟩,Z1519,Z2406,Z3299⟩,⟨⟨Z921,(R Z4067 u100 100),Z921,Z921⟩,(R Z1631 u64 64),Z2675,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4090,Z971,Z971⟩,(R u101 (R u65 Z1692 65) 101),Z2753⟩,⟨⟨Z359,Z3863,Z359,Z359⟩,⟨(R u85 Z1159 85),Z4167,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u37 Z1972 37),(R u57 Z2919 57)⟩,⟨⟨Z546,Z3948,Z546,Z546⟩,Z1378,Z2276,(R u121 Z3138 121)⟩,⟨⟨Z772,(R Z4020 u20 20),Z772,Z772⟩,Z1551,Z2554,Z3339⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,⟨Z1031,(R Z4109 u100 100),Z1031,Z1031⟩,Z1782,Z2797⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2023,(R u121 Z2942 121)⟩,⟨⟨Z586,Z3965,Z586,Z586⟩,Z1413,Z2344,(R Z3207 u122 122)⟩,⟨⟨Z793,Z4037,Z793,Z793⟩,Z1573,Z2601,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3783,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1068 85),(R Z4135 u112 112),(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1890 101),Z2839⟩,⟨⟨Z491,Z3915,Z491,Z491⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R u57 Z3011 57)⟩,⟨⟨(R Z643 u5 5),Z3983,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1501,Z2387,Z3257⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4055,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1600,Z2649,Z3540⟩⟩,⟨⟨⟨Z287,Z3824,Z287,Z287⟩,⟨(R u85 Z1111 85),Z4151,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1914 37),Z2869⟩,⟨⟨Z518,Z3932,Z518,Z518⟩,Z1314,(R Z2218 u108 108),(R u44 Z3060 44)⟩,⟨⟨Z707,Z4002,Z707,Z707⟩,Z1527,Z2426,Z3308⟩,⟨⟨Z925,Z4072,Z925,Z925⟩,Z1641,Z2682,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,Z4096,Z983,Z983⟩,Z1712,Z2767⟩,⟨⟨Z400,Z3873,Z400,Z400⟩,(R u85 Z1170 85),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z551,Z3953,Z551,Z551⟩,(R Z1390 u92 92),(R u101 Z2304 101),Z3158⟩,⟨⟨Z777,(R (R Z4025 u20 20) u112 112),Z777,Z777⟩,Z1557,Z2565,Z3395⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),(R Z4113 u100 100),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1811,Z2803⟩,⟨⟨Z455,Z3897,Z455,Z455⟩,Z1223,Z2029,(R u57 Z2947 57)⟩,⟨⟨Z602,(R Z3969 u100 100),Z602,Z602⟩,(R u21 Z1467 21),(R Z2354 u42 42),Z3225⟩,⟨⟨Z804,Z4042,Z804,Z804⟩,Z1584,Z2618,Z3488⟩⟩,⟨⟨⟨Z150,Z3789,Z150,Z150⟩,⟨(R u21 Z1077 21),(R Z4139 u112 112),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1895 101),Z2849⟩,⟨⟨Z497,Z3919,Z497,Z497⟩,(R u121 Z1274 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R Z666 u69 69),Z3987,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1510,Z2391,Z3261⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4059,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1605,Z2655,Z3564⟩⟩,⟨⟨⟨Z291,Z3829,Z291,Z291⟩,⟨(R u21 Z1132 21),Z4155,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u101 Z1933 101),(R Z2885 u64 64)⟩,⟨⟨Z528,Z3936,Z528,Z528⟩,(R (R Z1336 u92 92) u122 122),Z2222,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z718,Z4008,Z718,Z718⟩,Z1533,(R Z2432 u112 112),(R Z3315 u112 112)⟩,⟨⟨Z930,Z4076,Z930,Z930⟩,Z1648,Z2691,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z956,Z4083,Z956,Z956⟩,(R Z1657 u92 92),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3839,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1143 21),Z4160,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u101 Z1939 101),Z2907⟩,⟨⟨Z534,Z3941,Z534,Z534⟩,Z1341,(R u44 Z2232 44),(R u57 Z3106 57)⟩,⟨⟨Z749,Z4013,Z749,Z749⟩,Z1541,(R u44 Z2453 44),Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z4101,Z1018,Z1018⟩,(R u106 Z1756 106),Z2778⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1196,(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨⟨Z558,Z3958,Z558,Z558⟩,Z1397,(R u101 Z2320 101),(R Z3184 u64 64)⟩,⟨⟨Z785,(R Z4030 u20 20),Z785,Z785⟩,Z1562,Z2586,Z3434⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4128,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u44 Z1823 44),Z2814⟩,⟨⟨Z470,Z3903,Z470,Z470⟩,Z1231,(R (R Z2058 u100 100) u112 112),(R u57 Z2955 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3976,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u85 Z1482 85),(R u106 Z2374 106),(R Z3235 u64 64)⟩,⟨⟨Z814,Z4047,Z814,Z814⟩,Z1591,Z2642,Z3517⟩⟩,⟨⟨⟨Z178,Z3810,Z178,Z178⟩,⟨(R u21 Z1083 21),Z4144,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1905,Z2855⟩,⟨⟨Z502,Z3924,Z502,Z502⟩,Z1299,(R u44 Z2175 44),(R u121 Z3036 121)⟩,⟨⟨Z676,(R Z3993 u100 100),Z676,Z676⟩,Z1515,Z2401,Z3294⟩,⟨⟨Z903,Z4064,Z903,Z903⟩,(R Z1628 u64 64),(R Z2672 u20 20),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z4087,Z968,Z968⟩,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u85 Z1156 85),Z4164,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1961 37),(R u57 Z2914 57)⟩,⟨⟨Z543,Z3945,Z543,Z543⟩,Z1365,(R u44 Z2242 44),(R u57 Z3118 57)⟩,⟨⟨Z760,(R Z4017 u20 20),Z760,Z760⟩,Z1545,(R u121 Z2516 121),Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3730,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z4106 u100 100),Z1025,Z1025⟩,Z1771,Z2793⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,Z2017,(R u121 Z2939 121)⟩,⟨⟨Z565,Z3962,Z565,Z565⟩,Z1406,Z2333,Z3204⟩,⟨⟨Z790,Z4034,Z790,Z790⟩,Z1569,(R Z2592 u122 122),Z3447⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3778,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1064 85),Z4132,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1841,Z2829⟩,⟨⟨Z486,(R Z3909 u112 112),Z486,Z486⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),(R u57 Z3002 57)⟩,⟨⟨Z621,Z3980,Z621,Z621⟩,(R u85 Z1493 85),Z2383,Z3251⟩,⟨⟨(R Z827 u112 112),Z4051,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1597,Z2646,Z3524⟩⟩,⟨⟨⟨Z261,Z3820,Z261,Z261⟩,⟨(R u85 Z1106 85),Z4148,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1910 37),Z2862⟩,⟨⟨Z506,(R Z3928 u100 100),Z506,Z506⟩,Z1311,Z2211,(R u121 Z3040 121)⟩,⟨⟨Z694,(R Z3999 u112 112),Z694,Z694⟩,Z1520,Z2420,Z3301⟩,⟨⟨Z922,Z4069,Z922,Z922⟩,(R Z1632 u64 64),Z2677,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4092,Z979,Z979⟩,(R u101 (R u65 Z1698 65) 101),Z2764⟩,⟨⟨Z365,Z3864,Z365,Z365⟩,(R u85 Z1166 85),(R u37 Z1974 37),(R u57 Z2920 57)⟩,⟨⟨Z547,(R Z3949 u100 100),Z547,Z547⟩,Z1384,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨Z774,(R Z4021 u20 20),Z774,Z774⟩,Z1553,Z2560,Z3341⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨Z1034,(R Z4110 u100 100),Z1034,Z1034⟩,Z1787,Z2798⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1219,Z2025,(R u121 Z2943 121)⟩,⟨⟨Z592,Z3966,Z592,Z592⟩,Z1447,Z2345,(R Z3209 u122 122)⟩,⟨⟨Z794,(R Z4038 u100 100),Z794,Z794⟩,Z1580,Z2615,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1069 85),(R Z4136 u112 112),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1891 101),Z2840⟩,⟨⟨(R u106 Z492 106),Z3916,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1265 121),(R u106 Z2152 106),(R u57 Z3012 57)⟩,⟨⟨(R Z644 u5 5),Z3984,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1503,Z2388,Z3258⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4056 u112 112),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1602,Z2650,Z3546⟩⟩,⟨⟨⟨Z288,Z3826,Z288,Z288⟩,⟨Z1129,Z4152,Z1129,Z1129⟩,(R u37 Z1915 37),(R Z2880 u64 64)⟩,⟨⟨Z520,Z3933,Z520,Z520⟩,Z1319,(R Z2219 u108 108),(R Z3074 u64 64)⟩,⟨⟨Z708,Z4003,Z708,Z708⟩,Z1529,Z2427,(R Z3311 u112 112)⟩,⟨⟨Z926,Z4073,Z926,Z926⟩,Z1642,Z2684,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,Z4097,Z984,Z984⟩,Z1724,Z2768⟩,⟨⟨Z401,Z3874,Z401,Z401⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z554,Z3954,Z554,Z554⟩,(R Z1391 u92 92),(R u101 Z2310 101),(R Z3179 u64 64)⟩,⟨⟨Z779,(R Z4026 u20 20),Z779,Z779⟩,Z1558,Z2566,Z3412⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u92 92),(R Z4124 u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R Z1813 u100 100),Z2806⟩,⟨⟨Z459,Z3899,Z459,Z459⟩,Z1225,Z2030,(R u57 Z2948 57)⟩,⟨⟨(R Z612 u92 92),Z3971,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1470,(R u106 Z2361 106),Z3228⟩,⟨⟨Z805,Z4043,Z805,Z805⟩,Z1585,Z2619,Z3489⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3791,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u21 Z1078 21),(R Z4140 u112 112),(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1896 101),Z2850⟩,⟨⟨(R u106 Z498 106),Z3920,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1277 121),(R (R u106 Z2168 106) u122 122),(R u121 Z3026 121)⟩,⟨⟨(R Z668 u69 69),Z3988,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1511,Z2392,Z3262⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4060,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1606,Z2658,Z3566⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u21 Z1133 21),Z4156,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1934 101),Z2891⟩,⟨⟨Z529,Z3937,Z529,Z529⟩,(R (R Z1337 u92 92) u122 122),(R u44 Z2228 44),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z723,Z4009,Z723,Z723⟩,Z1537,(R u44 Z2436 44),(R Z3316 u112 112)⟩,⟨⟨Z932,Z4077,Z932,Z932⟩,Z1652,(R Z2694 u100 100),Z3618⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
