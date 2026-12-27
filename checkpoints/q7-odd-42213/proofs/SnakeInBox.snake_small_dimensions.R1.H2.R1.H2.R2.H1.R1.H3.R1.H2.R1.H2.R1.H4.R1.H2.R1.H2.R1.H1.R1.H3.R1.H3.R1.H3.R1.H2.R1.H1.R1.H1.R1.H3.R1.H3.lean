import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2635148 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12819226791) (lf 136903762043033) (lf 3244381)) (node (lf 84672462880915) (lf 68723570860085) (lf 131407143297191) (lf 1474612)) (node (lf 88520954929301) (lf 46734412161093) (lf 2040021) (lf 88520954929301)) (node (lf 106113677893777) (lf 15906513101) (lf 3244301) (lf 106113677893777))) (node (node (lf 1105927) (lf 1581233) (lf 68725718605909) (lf 3457383)) (node (lf 86321931657363) (lf 139101174472885) (lf 136904835915977) (lf 1638472)) (node (lf 10404369013426501148690) (lf 56630151028807) (lf 7986798647) (lf 10404369013426501148690)) (node (lf 56628540137479) (lf 14966972559) (lf 3244331) (lf 56628540137479))) (node (node (lf 40133852209159) (lf 1499191) (lf 69825364418591) (lf 3187075)) (node (lf 30238650343447) (lf 69823216672799) (lf 15906676909) (lf 30238650343447)) (node (lf 85837127663780156267462668) (lf 40136939708425) (lf 68726792364093) (lf 85837127663780156267462668)) (node (lf 127555161342088) (lf 12544182333624451366932) (lf 3277117) (lf 127555161342088))) (node (node (lf 9887797121270329483268) (lf 35737953558581) (lf 13134568226422340206660) (lf 105563317338136)) (node (lf 118207768879239) (lf 140200551833759) (lf 130857723298000) (lf 118207768879239)) (node (lf 8191210140627843072142) (lf 8560262142083443753096) (lf 8389599297) (lf 8191210140627843072142)) (node (lf 15906349229) (lf 122060220711062) (lf 3260747) (lf 15906349229)))) (node (node (node (lf 9798992004) (lf 16040452239) (lf 136903761928345) (lf 3318163)) (node (lf 29139004465171) (lf 33538661785629) (lf 127558852591782) (lf 139650057355316)) (node (lf 119307817394325) (lf 55531042086981) (lf 2072757) (lf 119307817394325)) (node (lf 1351717) (lf 14832738445) (lf 3408153) (lf 1351717))) (node (node (lf 4764917767) (lf 3959857203) (lf 68725718556701) (lf 3244397)) (node (lf 86321931657349) (lf 103915996946589) (lf 1908965) (lf 1736788)) (node (lf 102814874558611) (lf 12027736546106405347334) (lf 8121032761) (lf 102814874558611)) (node (lf 11745419399) (lf 14027448521) (lf 3375413) (lf 11745419399))) (node (node (lf 9731907719) (lf 34638307581975) (lf 140202699612319) (lf 3416479)) (node (lf 47832447000599) (lf 140200686117051) (lf 1135037413527748780) (lf 47832447000599)) (node (lf 8117414157133615890572) (lf 114912455614661) (lf 8523833439) (lf 8117414157133615890572)) (node (lf 1433773) (lf 52232641372183) (lf 3178821) (lf 1433773))) (node (node (lf 87420906365063) (lf 66524279136281) (lf 15906676933) (lf 98966515908636)) (node (lf 100615985488007) (lf 4362592289) (lf 130857454665904) (lf 100615985488007)) (node (lf 35736342749213) (lf 181425459019852) (lf 3195139) (lf 35736342749213)) (node (lf 3288719399) (lf 48934106603545) (lf 3342675) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 106114751783057) (lf 6376104027) (lf 3309923)) (node (lf 46731190542357) (lf 95509714830349899919622172) (lf 66527500755045) (lf 125356540198966)) (node (lf 972865490711134356) (lf 117111747322053) (lf 8523817079) (lf 972865490711134356)) (node (lf 11611185285) (lf 6375989319) (lf 3326235) (lf 11611185285))) (node (node (lf 13355786375) (lf 1482805) (lf 121510330736797) (lf 3391859)) (node (lf 117108257235077) (lf 1564735) (lf 1908937) (lf 2031736)) (node (lf 981871590655615122) (lf 127008023109831) (lf 8389615707) (lf 981871590655615122)) (node (lf 15503515783) (lf 5839167571) (lf 3506485) (lf 15503515783))) (node (node (lf 110511187370117) (lf 93696104703966975552176150) (lf 1004422578034032798) (lf 3539327)) (node (lf 47830836371463) (lf 106115691307167) (lf 16040911055) (lf 47830836371463)) (node (lf 52231030448159) (lf 119311039013061) (lf 17114710238) (lf 52231030448159)) (node (lf 4094009381) (lf 103367511405016791359471638) (lf 3227975) (lf 4094009381))) (node (node (lf 927837191354310790) (lf 66524816023577) (lf 57731273482279) (lf 125354795368476)) (node (lf 1253401) (lf 106115691323553) (lf 1007715) (lf 1253401)) (node (lf 18143888220177) (lf 14631420108) (lf 3326211) (lf 18143888220177)) (node (lf 3154436111) (lf 48933972287513) (lf 3490133) (lf 3154436111)))) (node (node (node (lf 10000343173) (lf 106114751766673) (lf 14967087323) (lf 3506533)) (node (lf 29139004465157) (lf 103916399665309) (lf 15638257893) (lf 116561118134336)) (node (lf 17044376608787) (lf 1026932878649892996) (lf 8523800679) (lf 17044376608787)) (node (lf 15369281669) (lf 14966972615) (lf 3211559) (lf 15369281669))) (node (node (lf 13355901063) (lf 11363464594523139899412) (lf 69825364451415) (lf 3449251)) (node (lf 1237015) (lf 69823350956087) (lf 68726792429613) (lf 139653278580836)) (node (lf 33537051025429) (lf 1035941177416278150) (lf 8389615725) (lf 33537051025429)) (node (lf 96768164659336) (lf 1744981) (lf 3506487) (lf 96768164659336))) (node (node (lf 13490135177) (lf 12752183462) (lf 1876069) (lf 85772107743256)) (node (lf 118207768879251) (lf 140200551866551) (lf 140203773452495) (lf 118207768879251)) (node (lf 88521357615255) (lf 8560262142083443769540) (lf 140203706269886) (lf 88521357615255)) (node (lf 12685025453) (lf 119311441649815) (lf 3490121) (lf 12685025453))) (node (node (lf 7674638256168252833928) (lf 12819341499) (lf 108202919607636519910162470) (lf 1294366)) (node (lf 84628054252200188107210772) (lf 869299194305052832) (lf 679987) (lf 84628054252200188107210772)) (node (lf 106113677910173) (lf 7315628109) (lf 3547567) (lf 106113677910173)) (node (lf 91277957943850287122137102) (lf 136903762043093) (lf 3473751) (lf 91277957943850287122137102))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 136903762026697) (lf 3277149)) (node (lf 1220629) (lf 35738221977645) (lf 130857454854342) (lf 125356405981236)) (node (lf 88520954929289) (lf 55531042054213) (lf 2039989) (lf 88520954929289)) (node (lf 106113677861009) (lf 15906480325) (lf 3490067) (lf 106113677861009))) (node (node (lf 2617319431) (lf 1450129) (lf 51133398294557) (lf 3506535)) (node (lf 99516071190675) (lf 106115557073053) (lf 16712016103) (lf 125357748158536)) (node (lf 87421711769747) (lf 56630687899719) (lf 7986667575) (lf 87421711769747)) (node (lf 1324087980348203014) (lf 16040714383) (lf 3260715) (lf 1324087980348203014))) (node (node (lf 40133852209157) (lf 31339772698647) (lf 12913288357382577569822) (lf 3219847)) (node (lf 47830836387863) (lf 69823216607263) (lf 16980484301) (lf 47830836387863)) (node (lf 85837127663781805736230924) (lf 99135754527527676485877828) (lf 14020088513050138345532) (lf 85837127663781805736230924)) (node (lf 127555161325704) (lf 12544200349672429617172) (lf 3350935) (lf 127555161325704))) (node (node (lf 95118293082253) (lf 31339772813337) (lf 13134568226422340206628) (lf 1245208)) (node (lf 118209782161559) (lf 140200551768223) (lf 130857723297968) (lf 118209782161559)) (node (lf 1318945) (lf 647245) (lf 211114689265728) (lf 1318945)) (node (lf 15906218125) (lf 1777753) (lf 3293515) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 1117012018962530504) (lf 3342687)) (node (lf 46731190509587) (lf 68723570810925) (lf 1071984270166769830) (lf 105565330604086)) (node (lf 119307817394313) (lf 46734412128261) (lf 1876181) (lf 119307817394313)) (node (lf 55528894341157) (lf 15906480269) (lf 3490073) (lf 55528894341157))) (node (node (lf 4765048839) (lf 3557187603) (lf 12839492372788972978204) (lf 3285391)) (node (lf 99516339658901) (lf 139100905906333) (lf 16712016101) (lf 1753174)) (node (lf 120407060603027) (lf 118211393167559) (lf 13872496543862660726840) (lf 120407060603027)) (node (lf 15503581351) (lf 14027432137) (lf 3391797) (lf 15503581351))) (node (node (lf 10268778631) (lf 93694038668630720082395158) (lf 140202699579599) (lf 3441021)) (node (lf 30238650327059) (lf 106115691372719) (lf 1957999) (lf 30238650327059)) (node (lf 1302559) (lf 110514274869385) (lf 8523735135) (lf 1302559)) (node (lf 1532077) (lf 103367511432038939215151174) (lf 3227973) (lf 1532077))) (node (node (lf 96217938911367) (lf 35737953542169) (lf 130307497435301) (lf 100066027552796)) (node (lf 118209782210711) (lf 96716463925156082222497824) (lf 129757943038128) (lf 118209782210711)) (node (lf 18144022437905) (lf 1695949) (lf 3227907) (lf 18144022437905)) (node (lf 4228259887) (lf 66526426882121) (lf 3375445) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 12953460911) (lf 8255152219) (lf 3375461)) (node (lf 29138736029701) (lf 106115557187765) (lf 57731273498697) (lf 126456051843126)) (node (lf 972861642219094152) (lf 112713432342661) (lf 8121147495) (lf 972861642219094152)) (node (lf 15369347237) (lf 7449862223) (lf 3490077) (lf 15369347237))) (node (node (lf 11208351879) (lf 11363464596172608782372) (lf 139103053652125) (lf 3252619)) (node (lf 117110136316053) (lf 35738356244535) (lf 16712016073) (lf 2064508)) (node (lf 981886983952629915) (lf 127007486173319) (lf 8523833403) (lf 981886983952629915)) (node (lf 1035927981531652230) (lf 6107603027) (lf 3522869) (lf 1035927981531652230))) (node (node (lf 13490004101) (lf 93696104730989123407757334) (lf 1144036915530023070) (lf 3211649)) (node (lf 47832447049751) (lf 140200686117039) (lf 16040911023) (lf 47832447049751)) (node (lf 86441664369572614550798358) (lf 114912455598217) (lf 17114710206) (lf 86441664369572614550798358)) (node (lf 7315365933) (lf 103367511432038939215052822) (lf 3342663) (lf 7315365933))) (node (node (lf 6493974569610265067656) (lf 8254890043) (lf 61029808365607) (lf 98966650126366)) (node (lf 18143619768329) (lf 106115557105825) (lf 1007699) (lf 18143619768329)) (node (lf 35736342700049) (lf 1679437) (lf 3350935) (lf 35736342700049)) (node (lf 7449468967) (lf 66526426865689) (lf 3539285) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 12953460909) (lf 14967070875) (lf 3539301)) (node (lf 46731190509573) (lf 139100906021021) (lf 16712016103) (lf 1572928)) (node (lf 32437673631771) (lf 1026937276964839556) (lf 8523800663) (lf 32437673631771)) (node (lf 1026919682631049348) (lf 16040714439) (lf 3227943) (lf 1026919682631049348))) (node (node (lf 13356032135) (lf 11363464596172608667668) (lf 52232909938719) (lf 3473785)) (node (lf 17044108140563) (lf 34638576148511) (lf 1639378441399271468) (lf 139653412798566)) (node (lf 51131384569883) (lf 1035945575865442438) (lf 68727731888189) (lf 51131384569883)) (node (lf 127555161342116) (lf 51132995510293) (lf 3522871) (lf 127555161342116))) (node (node (lf 7379382255801213173892) (lf 12752183446) (lf 57731139264549) (lf 86871619387416)) (node (lf 100615985504407) (lf 140200551866527) (lf 1144045712428351662) (lf 100615985504407)) (node (lf 122606352326807) (lf 8560226109437932765320) (lf 8523849849) (lf 122606352326807)) (node (lf 12684992677) (lf 122060287959238) (lf 3162443) (lf 12684992677))) (node (node (lf 82814444134824463330082835) (lf 104466222637210) (lf 108203214755541699262988326) (lf 125354929586206)) (node (lf 84628054252196339615170568) (lf 106115624206496) (lf 13651140118577370775602) (lf 84628054252196339615170568)) (node (lf 106113677910169) (lf 7315496973) (lf 3383707) (lf 106113677910169)) (node (lf 11879702695) (lf 119311441764505) (lf 3490135) (lf 11879702695))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 119311307448473) (lf 3342685)) (node (lf 29138736029715) (lf 35738221977629) (lf 130857454854310) (lf 126455917625396)) (node (lf 119307817394327) (lf 46734143692805) (lf 2072805) (lf 119307817394327)) (node (lf 725166411895472272) (lf 13758931085) (lf 3522835) (lf 725166411895472272))) (node (node (lf 4764803079) (lf 12953460881) (lf 68725718556749) (lf 3539303)) (node (lf 117108257235091) (lf 139101174472877) (lf 15638257865) (lf 126457259802696)) (node (lf 102815008792731) (lf 56630687948871) (lf 2039929) (lf 102815008792731)) (node (lf 1324114368627269638) (lf 1712209) (lf 3309867) (lf 1324114368627269638))) (node (node (lf 40133852274697) (lf 34638307680295) (lf 140202699612375) (lf 3342715)) (node (lf 30238247673863) (lf 106115691405495) (lf 16980484269) (lf 30238247673863)) (node (lf 8117414157133615939732) (lf 99135754527523827993837576) (lf 139104060407996) (lf 8117414157133615939732)) (node (lf 483375) (lf 990910679573102740) (lf 3522881) (lf 483375))) (node (node (lf 17043571204103) (lf 66524279136309) (lf 13134550210374361710628) (lf 138548666662936)) (node (lf 100615985488019) (lf 7084410014100092207262) (lf 1071986469257216176) (lf 100615985488019)) (node (lf 18144022470681) (lf 745549) (lf 3162371) (lf 18144022470681)) (node (lf 8707709976289488437388) (lf 48934106603593) (lf 3342667) (lf 8707709976289488437388)))) (node (node (node (lf 1409359877) (lf 12953460911) (lf 977398781112287384) (lf 3514795)) (node (lf 46732801122323) (lf 68723570810909) (lf 130857387475110) (lf 109963377180726)) (node (lf 720660063086346376) (lf 55531042021381) (lf 1876149) (lf 720660063086346376)) (node (lf 55528894275589) (lf 5436465223) (lf 3522841) (lf 55528894275589))) (node (node (lf 9597689991) (lf 3959873587) (lf 121510733455517) (lf 3482023)) (node (lf 117108525703317) (lf 9298023808194401632412) (lf 16712016073) (lf 1867876)) (node (lf 120409073885339) (lf 127008023060679) (lf 16712007896) (lf 120409073885339)) (node (lf 12282290311) (lf 114912724066449) (lf 3424565) (lf 12282290311))) (node (node (lf 13490004103) (lf 93696104730989123407855654) (lf 140202699579551) (lf 3383707)) (node (lf 47830836371475) (lf 106115691372703) (lf 69826438291503) (lf 47830836371475)) (node (lf 18144022454295) (lf 114912455614601) (lf 8523604031) (lf 18144022454295)) (node (lf 1532079) (lf 103366625961301253300994070) (lf 3260741) (lf 1532079))) (node (node (lf 927837190414786694) (lf 66524816023605) (lf 1062977070777794724) (lf 105563585773596)) (node (lf 118209782145159) (lf 106115691421873) (lf 974931) (lf 118209782145159)) (node (lf 35736342749209) (lf 1794253) (lf 3252619) (lf 35736342749209)) (node (lf 7449485359) (lf 66526426882073) (lf 3391829) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 12953460909) (lf 6376087635) (lf 3391845)) (node (lf 46730922074117) (lf 106115557187741) (lf 66527500755017) (lf 138550679928886)) (node (lf 972865490711134344) (lf 117111478853765) (lf 8121147479) (lf 972865490711134344)) (node (lf 12148056197) (lf 14027448519) (lf 3522845) (lf 12148056197))) (node (node (lf 13355835527) (lf 11363464596172608782356) (lf 995415378645057692) (lf 3375481)) (node (lf 99516339626117) (lf 35738356211759) (lf 1941613) (lf 2080894)) (node (lf 981886983952621714) (lf 127008023044231) (lf 13946306041455445753914) (lf 981886983952621714)) (node (lf 11208532105) (lf 5704933395) (lf 3359031) (lf 11208532105))) (node (node (lf 10268844169) (lf 93696104730988573316399126) (lf 6913040483) (lf 3309953)) (node (lf 47832446984199) (lf 140200686117023) (lf 17114718415) (lf 47832446984199)) (node (lf 86441664369572614550798350) (lf 119310502109321) (lf 17114579134) (lf 86441664369572614550798350)) (node (lf 7315234829) (lf 122610110881991) (lf 3375433) (lf 7315234829))) (node (node (lf 7674638247921714299016) (lf 4228341787) (lf 108203214782563847118798918) (lf 100066161770526)) (node (lf 84626873552489231146975240) (lf 106115624304816) (lf 811091) (lf 84626873552489231146975240)) (node (lf 88521357631641) (lf 6241787981) (lf 3416479) (lf 88521357631641)) (node (lf 4228243471) (lf 66526426767385) (lf 3359063) (lf 4228243471)))) (node (node (node (lf 13221568645) (lf 11879686289) (lf 122060556427418) (lf 3359079)) (node (lf 46732801187861) (lf 106115557138605) (lf 15638257865) (lf 138551351017536)) (node (lf 50029859676187) (lf 1630279) (lf 8523800631) (lf 50029859676187)) (node (lf 1368103) (lf 13893165199) (lf 3309863) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 103915996881045) (lf 69825364418639) (lf 3506553)) (node (lf 30238247673875) (lf 34638307647519) (lf 16980484325) (lf 30238247673875)) (node (lf 51131384602653) (lf 1646665) (lf 8389501021) (lf 51131384602653)) (node (lf 1044931881714614408) (lf 12544200349672429731908) (lf 3391803) (lf 1044931881714614408))) (node (node (lf 24740957921293) (lf 12282282134) (lf 55531981545509) (lf 98966247473176)) (node (lf 118208171548823) (lf 105015642808479) (lf 16040960209) (lf 118208171548823)) (node (lf 7010483411371519295630) (lf 8560262138234951729288) (lf 8523849793) (lf 7010483411371519295630)) (node (lf 11611185293) (lf 122060287959190) (lf 3195211) (lf 11611185293))) (node (node (lf 10134659219) (lf 1548349) (lf 108203214782563847118569510) (lf 100067638165556)) (node (lf 84628054252200188107210760) (lf 106115489988768) (lf 2072825) (lf 84628054252200188107210760)) (node (lf 106113677910161) (lf 14027432133) (lf 3227913) (lf 106113677910161)) (node (lf 12819243183) (lf 136903762043081) (lf 3539287) (lf 12819243183))))) (node (node (node (node (lf 1204359) (lf 16040583343) (lf 136903762026649) (lf 3211615)) (node (lf 46730922074131) (lf 68723839311925) (lf 1071984270166769830) (lf 138550545711156)) (node (lf 119307280507017) (lf 55530236715013) (lf 2072789) (lf 119307280507017)) (node (lf 864779649745649808) (lf 15906611405) (lf 3375385) (lf 864779649745649808))) (node (node (lf 2617434119) (lf 3691421747) (lf 51132995575837) (lf 3178861)) (node (lf 117108525670547) (lf 139101174472861) (lf 15638241481) (lf 136352864600136)) (node (lf 120407194837147) (lf 56630687883271) (lf 8121147497) (lf 120407194837147)) (node (lf 12282355879) (lf 1513254010252525584) (lf 3457327) (lf 12282355879))) (node (node (lf 9740205138888510980100) (lf 30239992635415) (lf 122610245099679) (lf 3391869)) (node (lf 47830433718279) (lf 106115691405471) (lf 15906480301) (lf 47830433718279)) (node (lf 8117414155484147122316) (lf 99135754527527676485861384) (lf 2089087) (lf 8117414155484147122316)) (node (lf 163831125229612) (lf 1761367) (lf 3547567) (lf 163831125229612))) (node (node (lf 43432789811215) (lf 66524816023607) (lf 13134568226422339960868) (lf 139648178307096)) (node (lf 118209782145171) (lf 1581121) (lf 130857723101360) (lf 118209782145171)) (node (lf 18144022470673) (lf 745551) (lf 3187075) (lf 18144022470673)) (node (lf 1433647) (lf 66526426882133) (lf 3178833) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 1450159) (lf 1117012018962530456) (lf 3162467)) (node (lf 29139004497941) (lf 95507501207548606221221916) (lf 1908841) (lf 1490998)) (node (lf 7969714099905612644488) (lf 11953940561512800755716) (lf 1745077) (lf 7969714099905612644488)) (node (lf 12148121765) (lf 7449747535) (lf 3244315) (lf 12148121765))) (node (node (lf 11208302727) (lf 3691405331) (lf 139103053766813) (lf 3359091)) (node (lf 99516071190661) (lf 9298010295745849426076) (lf 2040041) (lf 1884262)) (node (lf 102815008776339) (lf 118210990497927) (lf 8523849851) (lf 102815008776339)) (node (lf 15503646887) (lf 14027399313) (lf 3473717) (lf 15503646887))) (node (node (lf 10268778629) (lf 93696104730989123407855638) (lf 140202699514015) (lf 3506559)) (node (lf 47832446984211) (lf 140200686117047) (lf 17114718439) (lf 47832446984211)) (node (lf 34636831121435) (lf 119310502125705) (lf 115457101795695841518534718) (lf 34636831121435)) (node (lf 12483674284) (lf 103367511432038939215151126) (lf 3211591) (lf 12483674284))) (node (node (lf 927837191354318991) (lf 66524279119897) (lf 1892455) (lf 1277980)) (node (lf 7895918115861830975622) (lf 106115691421857) (lf 974899) (lf 7895918115861830975622)) (node (lf 35736342749201) (lf 1794255) (lf 3293443) (lf 35736342749201)) (node (lf 4228243495) (lf 66526426865737) (lf 3473749) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 1450157) (lf 8255168603) (lf 3457381)) (node (lf 46732801155093) (lf 139101174472891) (lf 66527500738633) (lf 139650191573046)) (node (lf 972865490711117960) (lf 117111747289221) (lf 8121147447) (lf 972865490711117960)) (node (lf 15369412773) (lf 16040730831) (lf 3522847) (lf 15369412773))) (node (node (lf 11208417415) (lf 11363446580124630417428) (lf 1826911) (lf 3408249)) (node (lf 117108525670533) (lf 35738356211743) (lf 68726792429645) (lf 126459138850916)) (node (lf 1286173) (lf 963883583378350214) (lf 2072701) (lf 1286173)) (node (lf 15637733541) (lf 12470404365078758055954) (lf 3408183) (lf 15637733541))) (node (node (lf 13490069641) (lf 104465886920854) (lf 194620404039779) (lf 1179664)) (node (lf 100615582834835) (lf 105015911309471) (lf 17114718383) (lf 100615582834835)) (node (lf 86441664369572614550765582) (lf 119311039013001) (lf 140203706269886) (lf 86441664369572614550765582)) (node (lf 11879686309) (lf 122610110881943) (lf 3408201) (lf 11879686309))) (node (node (lf 7674638256168252850316) (lf 94905178124558541550665754) (lf 108203214782563847118798886) (lf 105563719991326)) (node (lf 84628054144109948558278664) (lf 106115624304800) (lf 811059) (lf 84628054144109948558278664)) (node (lf 88521357631633) (lf 6241755205) (lf 3514795) (lf 88521357631633)) (node (lf 7449600047) (lf 119311441764553) (lf 3408215) (lf 7449600047)))) (node (node (node (lf 13221798021) (lf 12953460881) (lf 1810525) (lf 3408231)) (node (lf 46732801122309) (lf 106115557138589) (lf 1908967) (lf 139650862661696)) (node (lf 10404369013426501156891) (lf 47834058006599) (lf 7986798679) (lf 10404369013426501156891)) (node (lf 56628540203047) (lf 16040845519) (lf 3195179) (lf 56628540203047))) (node (node (lf 1122313) (lf 103366241058964) (lf 52232641437727) (lf 3539321)) (node (lf 47830433718291) (lf 69823216672815) (lf 15906676941) (lf 47830433718291)) (node (lf 85837127663781805736280084) (lf 48933166964805) (lf 8389369917) (lf 85837127663781805736280084)) (node (lf 127554490237064) (lf 12544200349672429731860) (lf 3178813) (lf 127554490237064))) (node (node (lf 42333143965709) (lf 104465886920854) (lf 57731139018789) (lf 100065759117336)) (node (lf 100615582834823) (lf 140200551833775) (lf 16040730801) (lf 100615582834823)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 8523817025) (lf 8191210140627843104918)) (node (lf 15906218149) (lf 118761685827734) (lf 3244363) (lf 15906218149))) (node (node (lf 10403111059) (lf 33539064504349) (lf 128108608413863) (lf 105565196386356)) (node (lf 84628054252200188107194376) (lf 1613893) (lf 2040037) (lf 84628054252200188107194376)) (node (lf 106113677893785) (lf 14832771277) (lf 3326217) (lf 106113677893785)) (node (lf 16040468655) (lf 119311441666201) (lf 3178845) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af635483e70d55 0x2d605a8195047d 0x73a35fc3b1079d 0x1852164c2c905a6) (w 0x13b41e646c18c92 0x25c11a43cd87a6 0x112c1ed43d3844e 0x1b1632685f48d87)) (q (w 0x161c2dac64d0b69 0x89c07c824f0d8f 0x191a365c0970d93 0x81412f46478c92) (w 0xaac0e782df0aa6 0x3e212fc5450536 0x161a366c0c907d2 0x13e41e746cf8d8a))) (q (q (w 0x89c12746d189de 0xefa36ac0d30da7 0xf7236bc3b107ca 0x23c11a46d981ba) (w 0xb1c16881ce8db7 0x1b7622a847485a3 0x1ac436fc4090d41 0x19342f546e18cc6)) (q (w 0x5ec33c45f58bea 0xf02372c1150dc7 0xec41f383cb0bea 0x15ec31784fa8dcf) (w 0x12ce259852c8af7 0x18be35084050d51 0x1aaa2d6c6390b59 0x1a6a31cc6a107fe)))) (q (q (q (w 0x12cc35846e58dca 0xb542aa46e98d42 0x188431685f88dd7 0x1bbe2da85a88ddb) (w 0x133c2a946f1849a 0x1bd617082568de7 0x96a37bc4f508c9 0x19242f646f985c2)) (q (w 0x1bf613282368df7 0x1a2e34f86f90d15 0x1b9a34fc32d07bd 0x124435646e78a2a) (w 0x5760ba815c8dff 0x932380c215039d 0xf120fac1f503e2 0x88417e47038622))) (q (q (w 0x1bf611386fc8e0b 0x164a383c4bd0a89 0x18242f145778aee 0x164e0e383690b4a) (w 0x22384c22105e9 0x63c11f470b865e 0x5ec16a82fa8e1b 0x99437886fc8e1f)) (q (w 0x16ac32486368de3 0x89c28b86f08e23 0x1c4e0d682568de3 0xd7a36cc44d0db1) (w 0x16aa38ac35d06fa 0x130c2a247178c92 0x18342d844338866 0xf0411b87198be2))))) (q (q (q (q (w 0x185c31685ee8e37 0x95a38ec4650782 0xb640e7471f834e 0x17c630685f085b3) (w 0x1a6a390c2210385 0x5d433c472382fe 0x1c9637d863682eb 0x184c393c64d0c39)) (q (w 0x1cae27c83c08e53 0x10722d2c5a5038d 0x63c0e1412b8256 0x88417d472d842a) (w 0x131410b84ea8e5f 0x93c2ba85b68e63 0x1bf413282270b56 0x77c27147338a2e))) (q (q (w 0x70239ac4b10386 0x1ce625887378442 0x1cee0bf82a705f9 0x1c0a2d6c5ad0c95) (w 0x13e411a464b8862 0x1cfe319856a8e7b 0x177a3a0c0010b42 0x1cfe1b480010e7e)) (q (w 0x177a3a1c2270465 0x19242eb47458c66 0x10bc20e47478bda 0x89c1264127824e) (w 0x73a3a5c2610e93 0x15c214dc29b0556 0x13d423045718ae6 0x15d42f68615077a)))) (q (q (q (w 0x15d630685fa8ae7 0xb1417b45ed8b72 0xec429183ca8bf7 0x14b41ea85508c2b) (w 0x1b5629186d487ab 0xf343a6c5ed04a1 0x17623a7c0c9044e 0x20c0a345d98c1a)) (q (w 0x16362bc858c8ea3 0xbf417d82a305a1 0xc0c1de475382f2 0x19a604886688eab) (w 0x15ae2b6856b0001 0x138c27483810991 0x16ee2bc85ba8adb 0x8da3abc1ab039d))) (q (q (w 0x1d6604b8263044e 0x1a8a2bcc5790b65 0x71a2d9c30d060a 0x16840e347418e82) (w 0x1d6e27b824c8b43 0xda23aec16301fd 0xa4c0e745df8bbe 0xaa414c81ce8ebf)) (q (w 0x16223b0c66d0533 0x8da2d5c5ab0c92 0xb043654763812e 0x19a23b2c51d0182) (w 0x1bec2c44669812e 0x159c2b280008ecf 0x159e36285a88acb 0x154a3b4c74d07a1)))))) (q (q (q (q (q (w 0x1d9c07c476b859e 0x13bc125476d877e 0x30c33a424b84a6 0x13be291874e84a7) (w 0x1da33ac09301fd 0x19342ea407780c6 0x193629187688bab 0xf423a7c4010a59)) (q (w 0x95629182550bda 0x8d22f6c29d0ebd 0x1b1c07c475f8dde 0x1a3c13184ee8ed3) (w 0x1b843558681035e 0x10dc1cc8337067a 0xf5428183e30aa2 0xc74292819d0a5a))) (q (q (w 0x1ad4240847f0076 0x11fe06d825a87ab 0x95616080d304a9 0x1206274838109c5) (w 0x153a038c20300e1 0x11d2101c47509e2 0x19aa277c3d109ea 0x10a436b44f18122)) (q (w 0x1dbe36780f68dc3 0x164a3b8c429077d 0xd1a3b9c11b023a 0x1bdc1e043478e8e) (w 0x17d41df47478606 0xa8c0e747758d7e 0x1a2c33b4295852a 0x11f437683d08cef)))) (q (q (q (w 0x2e406186768d17 0xe401d825c8cef 0x1b5c2fa83d08ddb 0xec428f832307ca) (w 0xbf416582948daf 0xa542fd477785f6 0x1ddc10d8213039e 0x1de610d82d08bf7)) (q (w 0x18b4310477b85fa 0x185e31686168c43 0x96a3bec49b0a59 0xb2c380477f8172) (w 0x1c0617b82fd058a 0x73a3c0c6c50c69 0xb3c12c4783858a 0x1c9639283be8f0b))) (q (q (w 0x154a3c3c083047d 0xb2417d878983fe 0x15c62b880008f17 0x4fc0a1805d0ee5) (w 0xb7c16c405d82ce 0x1dce265855285b3 0x11da3c6c20504b1 0x171c2e2478f88aa)) (q (w 0x1e4616c825a8b8b 0xc8c3c9c45508f5 0xb3c12d47958a3e 0x18742ea83448f2f) (w 0x1afa2eac7950606 0xa5c0e7461d87ca 0x2743b84799854a 0x7240e682ae8f37))))) (q (q (q (q (w 0x1e263c48798855f 0xf2a3bac3b10ee9 0x171c2cb479d8646 0xda43a285ca8b2f) (w 0x86c17e45cb861e 0xb6c2aa4745853a 0xcc038479f839e 0x1c613183d28067)) (q (w 0x1cd21e9c4930f29 0x98c3b24735842e 0x19de06486768ecb 0x1a2a365c2630d95) (w 0x1464101468b8a3e 0x15be2b780008407 0x1ea000c5690001 0x161403d45698b06))) (q (q (w 0x160e2cf81c680f7 0x7e20e3c5a3038d 0x16f413b41f98b4e 0x16162ed836884ef) (w 0xda22cfc5dd06d1 0x178c1b445a38bc2 0xda62f283688b4f 0x115a1dbc5e9076d)) (q (w 0x183c22b45bd8c22 0x13ee31884fa88af 0x9da29ac6450a69 0x192427d42778c92) (w 0x7e631681f889f7 0x15a22c5c60d0b15 0x171c2ca45698c1a 0x1ee2e3807a8b2b)))) (q (q (q (w 0x115a2c2c6410b09 0x190c00044578c82 0x160e32185828003 0x15f22cfc6430b3d) (w 0x18cc2cd457d8c66 0x171e31985d08b37 0x71a2e6c62b0b99 0x18ac2d141c78c56)) (q (w 0x15be304856e8b47 0x16422d3c6090b4d 0x170c2bf45918b86 0xbb617687888aff) (w 0x170e06f80d70011 0x174615b80d3049d 0x93a2edc1af0911 0x75c0cd45dd8b76))) (q (q (w 0x99436a45e1837e 0x1c4411a45e38582 0x99c136867c8bcb 0x127c26784e28bd3) (w 0x155410382e48c13 0xf9c35f460d8aa2 0x1134375460f8a2a 0x18ae16982fa8c23)) (q (w 0x1e0a176c79905da 0xbf417b82110432 0x18b616582fa8433 0x1cfa318c2ed05ed) (w 0xf0a319c3b50766 0x8d2320c0ff0ece 0x190e38b86fb0e56 0x1d02322c0bd0ad5))))))) (q (q (q (q (q (q (w 0x111c0934649845a 0x1bae117824e824f 0x11342aa4767817a 0x21c05d80f88f13) (w 0x1e5627c824e8177 0x19123d0c32b0d85 0x189c25d4645818a 0x16142f346278b0a)) (q (w 0x1e8e19683da8bcf 0x15423d2c2e10aa9 0xb3c2aa47a7899e 0x1eae27b847a8f53) (w 0x12de25b83090ae5 0x1e3a2b9c02908f5 0x15ca0f4c1ed03d2 0x163431f4573804e))) (q (q (w 0x1ebe29580fd0f5b 0x13a23d8c2e10f11 0x115423047b3899e 0x1ede16782f48f6b) (w 0x11823dcc4c505a1 0xcb4241437986f2 0x15ca3dec49d0f77 0xd6a3dfc51308aa)) (q (w 0x144c3c947c1875e 0x1f0e00f80088f27 0x122a3e2c5130f1d 0x1ee4275448b899e) (w 0xb2c17a47b985f2 0xcbc07683de8f8f 0x1f261d983bc81db 0x154a3e5c2c90aa9)))) (q (q (q (w 0x1ee23e6c21b0592 0x5f611283af02fa 0x1f3424e84cf0901 0x16ec3124481899e) (w 0x1f3e17185548f73 0x1b1e07e86c70495 0x73a3e8c29f05e9 0xbf23e9c21b0426)) (q (w 0xc741f047d58302 0xcd41ef47d78172 0x1f6e36084608fb3 0xd72195c32b06e1) (w 0xd623eec7150636 0xd623efc35f003a 0x135c2a947e18636 0x135c17185528fc7))) (q (q (w 0x1a603480728fcb 0x9423f3c3830631 0x15bc32281a18342 0x11d23f4c5a50b42) (w 0x9623f5c38f071a 0x11141ed47ed834e 0xc3404a83c28fdf 0x1fa629087e88fe3)) (q (w 0x151c24183d50909 0x1fce102855287ab 0x45a3fac3990675 0x18c23fbc051015e) (w 0x1f4c3164631859e 0x18b638082970f32 0xce23fcc4cf0f99 0x12fc27547fb8062))))) (q (q (q (q (w 0x1ff607183dc897f 0xce23ffc0e307bd 0x200e1ee88018732 0x20163a282c905ed) (w 0x201e2b285c9061d 0x1872404c4370aa9 0x81c3c6461d81a6 0x202e28f86be8f1b)) (q (w 0xb3c2aa83d704b5 0x14b4280840c901b 0x204628d8774901f 0xbdc2ab81ff0529) (w 0x7fe3a9817905aa 0x115424983030e39 0x1b1439384ee9027 0x205618183c289df))) (q (q (w 0x93c3b3819f0c91 0x10541df46498496 0x3241e844158822 0x20662da8634902f) (w 0x8d240dc08f01f1 0x135c2ab481d8e32 0x2dc18a83c4903f 0x208e0cb823e9043)) (q (w 0x8d2412c3fb0db1 0x10dc1ee4827813a 0x5fc0bd81309053 0x1cee110873a8263) (w 0x442415c2210e1d 0x113c2ab482d82f6 0x1f7c3f0482f89aa 0x17762ee85fc8fc3)))) (q (q (q (w 0xf7a418c5790c35 0x93a1ccc3dd0732 0x89c060883384c6 0x20de19886c2906b) (w 0x20d241cc3ab06c1 0xe41ee483b8582 0xa1c038403987b6 0xde01b83de907b)) (q (w 0x8d21eac4cf07a9 0x13ea41fc22704c2 0x89c11a4841844e 0x211614f88229087) (w 0x211e06c80a30101 0x70c0df820f0365 0x139e0fe84e69093 0x15ea425c3e70a55))) (q (q (w 0x12bc296484d8a5e 0x21461fe84b2909f 0x1f8a429c3a909d1 0x1024259485585a6) (w 0x2166167825690af 0x1ffa42dc1af04b9 0xdb422947ff8062 0x217e250852c90bb)) (q (w 0x942097c12f04f5 0xc419d48618da2 0x218e1ac83610736 0x68a432c03f01ed) (w 0x7ce23a847b03e6 0x219e046809f0ae1 0x14aa434c2d90aa5 0x1b44127486b84de)))))) (q (q (q (q (q (w 0x5960b2881a90db 0xf4224cc4990bb5 0x16ec36282510056 0x206e06a863f0c6a) (w 0x21be07c87ad0a55 0x1192438c2cb0fd9 0x1eb407f48738606 0x6b403f80ee8f5b)) (q (w 0x21d60bd82f681df 0x21de26584370aad 0x3fa43cc4cf0ad9 0x1e2c2f6487b82e2) (w 0x1cba3a2c8050e8a 0xe6c19b478b859e 0x1354429439b890a 0x214e132852a900b))) (q (q (w 0x15e4119487d87ce 0x164205487f8c7e 0x1e62088c111021a 0x126c1ea488189ae) (w 0x220e06c869e87ab 0x13ac1cbc39709b5 0x13142a2488589c6 0x1d7601f875c910f)) (q (w 0x220a34fc3ff0d3d 0x12443c9488387fe 0x1f1624887c48f27 0x212a3dfc4910f7d) (w 0x148c2e8484b8a2a 0x205e29188168ba3 0x13ba3bac5150ee9 0x148c40d44ef8a3e)))) (q (q (q (w 0x218629188609037 0x1dd225bc425096d 0x1f41ef477587ce 0x9bc32186369113) (w 0x9bc2f2488b90d6 0x63411b45e590d6 0xc0c1a383bc911b 0x21821a3c3b107ca)) (q (w 0x1192430c5b50d8a 0x1afa447c2371062 0x11da367c0f90d9e 0x7ae0f681eb0eb6) (w 0x7b622a832308e9 0x1d6e13480c901f5 0x181e2cf86070885 0x224628f832307a1))) (q (q (w 0x224e067822f04a1 0x183c3c0c7811095 0x225e2ad86b4912b 0xca244cc55b0d65) (w 0x9404a85710ba6 0x226e05d80fd01f2 0x404a830b0781 0xac19485cf0b3e)) (q (w 0x226c0a8824b0ece 0x163437d86c5102e 0x18dc31a843b0b76 0xec442588950c7e) (w 0x3f2185c2690186 0x11422cfc0c302da 0x16740d245cf8832 0x1064229489b8ade))))) (q (q (q (q (w 0x16842cd81a288a7 0x130c1d584e08347 0x22760c082f88b37 0x214a073c0e707b9) (w 0x22042a948538a2e 0x70400d81ba9103 0x227e1f486be8037 0x22860b680c30d9d)) (q (w 0x209a2acc2d90ab1 0xc0439f48a3850a 0x98c064824e8603 0xca239fc2270a46) (w 0x3ea452c5df0b8e 0x13e440b48a7812e 0x29408944f984a2 0x1e5440b48a981b2))) (q (q (w 0x18fc2dd80c90f2b 0x118a455c6350d8a 0x95a0e9c1d103a6 0x1fec08748ad81c6) (w 0xec01b47fb87be 0x16762b7859c806f 0x1dfa457c0350671 0x2f407c477f859e)) (q (w 0x25c18186429163 0xc0c21087c89167 0xe9e2f383a68f93 0x15c22f3c0971115) (w 0x13e205fc0bf018e 0x31e06480250046 0x166208fc275023d 0xf1227cc1a50b06)))) (q (q (q (w 0x102c08a401d803a 0x7bc0fb84768817 0x160e18186f688ef 0x21ba37bc09f0ad5) (w 0x222e28a816d0186 0x2fc2b8832707a1 0xc241bc83bc916b 0x168c301842a86f3)) (q (w 0x1054302842a8b47 0x1b141e883cb017e 0xefc1e083770c6a 0x22de31b86fb0762) (w 0x10aa45cc40f06b9 0x1f24194436786ce 0x174e2b885d306d2 0x22dc2ff83910b09))) (q (q (w 0xf041bb84150856 0x18dc37d83b1077e 0x5ac08f8568916f 0x11c3b3822f02e2) (w 0xda42c8857f0ae2 0xddc181830d018e 0xf04366875b082a 0xec440b8391077e)) (q (w 0x1454064889f07ce 0x1d6e0bc8678845f 0x172a34ac5090d29 0x3ec1c880110682) (w 0xddc44f841507a2 0xd061d883bf0782 0x71e14881c70b81 0x8ea09ec13d0475)))))))) (q (q (q (q (q (q (q (w 0x22da148c2830316 0x5c41158455109a 0x9402385710652 0x171c1e880fb10de) (w 0xda42ef857f017e 0x18fc2c68515087a 0xefc1bb86350d8a 0xf04181830d082a)) (q (w 0x18dc37d83b1012e 0x1a72194c3e71096 0x7dc3c7457f8a12 0x1974284866483ef) (w 0xb1416581ce8b83 0x122a332c25b0b8f 0x15fc33f448b893a 0x173418f830e8d3b))) (q (q (w 0x10ac2ff86030b0a 0x169c2de442b86ee 0x115a18fc31f0646 0xc3c2e585c9064a) (w 0x10ac29d857b063e 0x10842ef430f86ee 0xd8c1b3431f884a 0x7bc0f8815486cf)) (q (w 0xf041bb880682ab 0x9cc29a41f1877e 0x142435942738826 0x19e2215c6810827) (w 0x1ab222bc68f0f4a 0x115c35a45358a0a 0x15a6067856888af 0x161634787a90d35)))) (q (q (q (w 0x10dc21e843f08ad 0x16f606786ea8b4f 0x198a2e4c5ed047d 0x1ea434745cb8dc6) (w 0x17fe0bf866e8b9b 0x1ad215ac2b50b49 0xa3a301c69b0b9a 0x1e342ac428f83a6)) (q (w 0x2ac11f82a90532 0x1a0435a868f0cde 0x133c34245598cc6 0xc2445a83688dd7) (w 0x1fc41df83bd010e 0x1d9e1f385150762 0x180a3c6c4d70bd9 0xa4c3e9484d886e))) (q (q (w 0xb5444fc2fb05ee 0x1984333865b0b96 0x169412281f68cb7 0xa3c2a184b90c92) (w 0x15942b7822d0b7e 0x32422a832709f6 0x227a0fbc6470d82 0x3f412581630562)) (q (w 0x7dc2e980c70056 0x32411885150d66 0x1c9c31f858d0b76 0x18d436288170fe2) (w 0xc241df80870122 0x212c31b86fb077a 0x1a6c1f383b104d2 0xc241c88607082e))))) (q (q (q (q (w 0x1bec36283bd102e 0x9a442586370c6a 0xf9c1d8884d0cb6 0x46608c807a845b) (w 0x1b143aa87670615 0x212c31b86350df6 0xf9c28a83b104d2 0x10dc3318603048b)) (q (w 0x8b6116843b087e 0x19ca147c7a90cbd 0x25c0ffc66903fe 0x18dc43586808617) (w 0xa3c18583bf0df6 0xc2e1f385150762 0x105c2ab81f70dd5 0x1a1c339860705aa))) (q (q (w 0x24404383090722 0xefc1de8817012e 0x1bec36287270fe2 0x18fc31b86350b76) (w 0xc2c33182691096 0x10dc1f385150762 0x1c9443541f7845a 0x19fc3308309812e)) (q (w 0x1a2418486668617 0x12e604b8680864f 0x21ac2b2c7a90cf9 0x12e41df86fb0c6e) (w 0x10fc21d8663048a 0x8b4185832703ee 0x10dc1f385150762 0x3c42e5874483ef)))) (q (q (q (w 0x89c132881a845b 0x88438786788617 0x174e34d81f70b7f 0x1ad2323c30b10cd) (w 0x135c0d945d38ba6 0x1cb439c856d10f2 0x15c402c84b10042 0x12dc3aa83690d42)) (q (w 0x12de11084590df6 0xb242b6878d05e9 0x88402c84b10e5a 0x199e3d386ae8c93) (w 0x19ce32486a11122 0x1ea406984b70bee 0x17fc301809b0116 0x1d141f384590762))) (q (q (w 0x34c33944b78d66 0xefc2f586c50c06 0x116425b83b107ce 0x18dc43e8584896f) (w 0x1a042ff879b0df6 0x10dc1f385150762 0xbf415182c88ce7 0x19bc33fc22105f6)) (q (w 0xbea375c09d0d0f 0x21f4110868f059e 0x1bac1df86fb0c6e 0xf9c28a83b10d02) (w 0x17d62fa88908dd7 0x12dc35986730dd5 0x174c21f843b086e 0x7de34d86b503ee)))))) (q (q (q (q (q (w 0x19ba25bc75b0cdd 0x198c04886ad108a 0x180a2e9c1f70106 0x17b2339c66304d2) (w 0x19cc42546eb834e 0x174c1df86fb0c6e 0x174e21b83e70762 0xb22339c4c10591)) (q (w 0x1c9617b82fd042a 0x174c3b3c4b90cc5 0x197443e828e8f1b 0x9a42b2428f8a2a) (w 0x18dc425828f10d6 0xc9c3c683bf0df6 0xf9c28a83b10ba6 0x1434356428f886e))) (q (q (w 0x174e04e85fe8acb 0x12c0d9478d8d02 0x70c0dd86090fe3 0xb240c984c11037) (w 0xb3c11086830952 0x12a440d468385a6 0xb2433881930982 0xb4c1678221052a)) (q (w 0xbf417d8683013a 0xa3c2b282210f1a 0x1304236428f83ee 0x18fc2dd86d48ce3) (w 0xa3e14786b48d07 0x16122b2c5650d01 0x18dc2b2887d086e 0xec41f383bf0df6)))) (q (q (q (w 0x7dc14786b50a2a 0xd9422141f78d36 0x21f432f428f86c6 0x7fa1b2c86b06c7) (w 0x10ec12241ff8a12 0x17042e681ff087e 0x198a0ffc537086e 0x7fe0ff8245812e)) (q (w 0x14dc2e082690d1d 0x1bec31b884b0f52 0xd941d883e7077e 0x7fc1df86fb0c6e) (w 0xf9c28a83b10f52 0xc9a0ffc1f7086e 0xec40ff83278a12 0x7fe0fb83e70a2a))) (q (q (w 0x12e415088230d59 0x17021b2c0830cc6 0x1a421b1c51506c6 0x212c1b182690a0a) (w 0xd941df86fb0c6e 0x10dc1f383b10f52 0xc9c0ff81f70a6e 0x7dc1f385150762)) (q (w 0xbb6176872483ff 0x1a3a193c5090f1a 0x18dc284868110fa 0x1ea419383bf0df6) (w 0x10dc1f385150762 0x7de35a81ff03ee 0x1a6a0ffc7e50f3d 0x56407741f783ee))))) (q (q (q (q (w 0x1e440e7827b04b2 0xf9c1d8864681df 0x7ce2b981f282b3 0x167c2b8802507a1) (w 0xec413880870186 0x1aca193c3e70a2a 0x73a1b1c1f70ac2 0xd8a16dc2e305b6)) (q (w 0x115423242e38a12 0x196404e865c86cb 0x1b74333443b8cd2 0x119621b83910726) (w 0x13ec2b2c4550ccd 0x10dc2328607082e 0x18d439385150ba2 0xefc0ac860b051e))) (q (q (w 0xec41f386370df6 0x16ec34782270ba2 0xb8c2f4884b0c7e 0xb8c34086ad03ee) (w 0x105e2658556851f 0xa3a0bac1750cdd 0xa3e35a83630a0a 0x10cc2a2842f06e1)) (q (w 0xb6426a829b098a 0x274232c2df0cde 0x212c31b86fb077e 0x15442aa868104da) (w 0xb8c14783e70762 0x1ad421b81f706c6 0x205c134878083ef 0x1a3c147c3e70762)))) (q (q (q (w 0x181c1c885610cb6 0xb8e0fb84250822 0x2ec04a80c70ae1 0xf9c28a86cd01fa) (w 0xd02063c26901a6 0xac2b58095045e 0x31c0a885bd0496 0x16ec2c686fb0d8a)) (q (w 0x18fc31b86350c7a 0x145414782691096 0x198c063c0d307ce 0x10fc1b485df0d1e) (w 0xb8c0fb8411084a 0x104a0a8c5090d66 0x1584209424b8852 0x7021b1c72305c7))) (q (q (w 0x1a6a2c2c2230962 0x1acc343859f8ac2 0xd8e33783630a12 0x7dc1b184290855) (w 0x1a2c357415182a2 0x96405c819d035e 0xb8437c83910726 0x180a1b1c6790c0e)) (q (w 0x1b1419345c18482 0x25431f86350b1a 0x1704138888b1096 0x10941b1843f06d2) (w 0x104421b83e70762 0x10ac331815103ee 0x6542e18790864f 0x92c2ac4363831e))))))) (q (q (q (q (q (q (w 0x10dc19380f106c6 0x5460a8824103ee 0x1d84125c2d90fd9 0x6b400442a98552) (w 0x1e4416c807f04b2 0x5240a2823f03ba 0xa64386407f816a 0x1fa05ac2df05b2)) (q (w 0x31c303407f8552 0x1044212831f06d2 0x31e147839103ee 0x167a0a2c1510d01) (w 0x58c43780c3096e 0x11a0a4c51504de 0x5ac181830d004a 0x3e41a083d101f6))) (q (q (w 0xc7c303857d0186 0xec41e084250822 0x11d40d786ae808f 0xa1c11a84f70dea) (w 0x19e405c867f0d36 0xe441c9843f07a2 0x1b143938149008e 0x1a3c2c685790df6)) (q (w 0x9bc31f86370c6a 0x198c3b3886b018e 0x8c41f385150762 0x7dc214866f028a) (w 0x31e2b08722808f 0x220a4c0df0e25 0x19fa050c0a10152 0x10a43378047018e)))) (q (q (q (w 0x15a2023c59f03ee 0x542b585bd023e 0x89c0ac82370782 0x14541d882650616) (w 0x15e42dd863d07ce 0x164431b86fb0c7e 0x8bc06483408153 0x168a08fc3e70a2a)) (q (w 0xf041bb84110b4e 0x18d4362811f0762 0x16ec2c686370df6 0x1454435863d0c7e) (w 0x115a0a8c26f07ce 0x30c0b24159886e 0x1b1408f815102b2 0x18f42dd858d0df6))) (q (q (w 0x9bc31f86370c6a 0x1454331876710d6 0x51411881f707ce 0x1c8c3184151808e) (w 0x15941bc41598d36 0x18dc36086fb0a6a 0x168c0ac826d1096 0x10441f383b10cde)) (q (w 0x10fc347814503ee 0x54402386b308ae 0x7a42c94159886e 0xa4435782eb0452) (w 0x1ab426782b11146 0x15542e285790e4e 0x18fc31a85050aa2 0x9b414281691096))))) (q (q (q (q (w 0x27421387a90d36 0x1a3c22b843f02b2 0x7dc20884370a2a 0x56602386b3028a) (w 0xddc30588670781 0x77620886070886 0xd9c30280a90c01 0xf9c185841103ba)) (q (w 0x2a631b86fb0762 0x174434d872305d9 0x994359866f0152 0x2a631f85bb044e) (w 0x1b8c2b5843f0bbd 0x5409d82ed0ad2 0x1bf411a83c10d36 0x2a404e84271146))) (q (q (w 0x18dc31e85790df6 0x99418582270c7e 0x544359815910a6 0x10441f383b1008e) (w 0x73a023c14503ee 0x1ad2054c2dd05ae 0x1e5c33b4047808e 0x854077413b8172)) (q (w 0x3be16782f5041a 0x51606482691129 0x15542a9839f08a1 0x566262825e82a3) (w 0x15ea0eec4b106b9 0x7de2b8845d04e6 0x8be224844f06e1 0x8dc11a888d03ed)))) (q (q (q (w 0x76c2a241f78782 0x12c410b84c50386 0x9ce278865e84bf 0x88417a86eb0f09) (w 0xa66336828f859e 0x1a6c05a82210fa1 0x2d6041868f0d02 0xa64048828f0cc1)) (q (w 0x1dd405a843b04e6 0x4ec33140b5808e 0x1c0205ac0b50d1e 0xf1c34d829f01de) (w 0x1a5209dc6810d1e 0x9ce335867d0852 0x69c3a285ed01dd 0x10a42bf40ef8f0a))) (q (q (w 0x9cc34080ef0cda 0x2d605a83c70276 0x11c05a81450cc5 0x69c1b185c8816b) (w 0x20c34d80ef8f0a 0x1a6a09dc68f0eea 0x4ec05c82738f2e 0x4043a2413b8d1e)) (q (w 0x1fa077c79701de 0x1fe09b87230156 0x1fc33684290d39 0x4ec20f868f01de) (w 0xc0c350407f8d02 0x142428686490d5a 0x17dc37d83bd0d36 0xf9c28a83b10d7e)))))) (q (q (q (q (q (w 0x34c116869a8157 0x10a42ff40ab8156 0x1a6c28486b30e8a 0x11c05a807f0156) (w 0x1be433c407f8d02 0xb8c03f40ab8186 0x16412f407f8d02 0x3be00a81f0816b)) (q (w 0x40635784990d59 0x4ee35083230606 0x225434780b90155 0x11c331826f028a) (w 0x17fc34340ab80fe 0x462116c79b03e3 0x1bcc19d41198456 0xc0c29a41dd83ba))) (q (q (w 0xbfc0ee86a104bf 0x1e34082836f0782 0x8b4359863102a2 0x52406b8009009e) (w 0x1a3c37d80db059e 0x225435f82650bee 0x14541d883c70172 0x36e34d823107ce)) (q (w 0x854359879905e9 0xb3c3c8822d0392 0x9942fb868f0df6 0x14541d888950d7e) (w 0x41606d869b07ce 0xc3a0a4c0db04e5 0x14ec210857b08ba 0xefc1e083cb002a)))) (q (q (q (w 0x20c37e82350f36 0x15e437d86c50d66 0x18dc31a82ed0222 0x34c42986e30c7e) (w 0x5243478265044e 0xee434d80db020a 0x145429283b1078e 0x12c440240db87ce)) (q (w 0x10bc3aa83710d42 0x85c21986ad083e 0x19bc155850502b2 0x1bec1f383b1013a) (w 0x1e44136884b0c6e 0x3ba082c68f0172 0xf041df823703ee 0x2e405a879081df))) (q (q (w 0x4141df841f0d1e 0x158435986370df6 0x225442583b107ce 0x1fc05580db04da) (w 0x4141e0813b008e 0xc7431b86fb0d1e 0x1b141e585610d66 0x14541f3884b0c6a)) (q (w 0x36c13688950762 0x2d603f80ab008e 0x3bc025833d0815 0xee408880830142) (w 0x145429283b1078e 0x62c11940ef87ce 0x5d407741058506 0x34c06788a30cde))))) (q (q (q (q (w 0xa42b080b5044e 0x15e437d86c50796 0x18fc31b86350172 0x36c136884b112a) (w 0xf9c28a83b10156 0x138a014c07f008e 0x11e24f84cf042e 0x1fe17a87c70f05)) (q (w 0x692014c0290d69 0x9a408f40ab83de 0x33e2ad8028816b 0x21d206dc6810826) (w 0x12c0dc40ef8ef6 0x341a2411f8352 0xc02006c3050782 0x3a4004413b860a))) (q (q (w 0x2542b8414981ca 0x1bec0064151810e 0x3631e85d90c6e 0x8e20acc6e30c59) (w 0x119c27b86270512 0x185c2f985790e3a 0x1aca0d4c3c10bde 0x157c2ad869b02b2)) (q (w 0x198a0acc0290882 0x1bec31b81dd90d6 0xec40fbc2450782 0x8b606d83e70a2a) (w 0x8b40acc1590d1d 0x2740ba810c845b 0x8843a9410d8106 0x5409e867484e7)))) (q (q (q (w 0xca41a080bf0022 0x36c1f3851504de 0x10e41bb83690776 0x15e42c68029087a) (w 0x1b1431b86fb0c7e 0xf9c28a886b0c6a 0xddc2d1866301b6 0x8b4014843d0872)) (q (w 0x198a05fc0cf02b2 0xf9c06d80bf0612 0x2fe0ac83b10a2a 0x1e640d487070d59) (w 0x1ce40e181a70312 0xc9435080590962 0x2e442d86af0646 0x108c2f586c50c1e))) (q (q (w 0x17fc1e086e7084e 0x1acc31682210f1a 0xf9c1d8855f0d36 0x2fc06d82310052) (w 0x7dc347841f019e 0x36c1f385150762 0x6c0cd81ba827b 0xb140ef81ce82b3)) (q (w 0x69c3cc82f50a8a 0x16425887390386 0x141435683030d42 0x157c359869b0442) (w 0x4f420f80cf0052 0xc7419181008353 0xf9c28a83b10796 0x1d7431641018606))))))))) (q (q (q (q (q (q (q (q (w 0x1a84258826f1172 0x157c33186b30d36 0x1b141e5831d0202 0x77431f86350b1a) (w 0xec41e383b90352 0xa41f385150a4a 0xbfc06780bf01b6 0x406347813d0776)) (q (w 0x1cd409ec3a909b5 0xbd416281cf0e62 0x12c40e081a70f32 0x1abc19186a100b2) (w 0x2e436283cb10b6 0x1e341df87750bd6 0x1a6c35982210c5a 0xf9c28a83b10abe))) (q (q (w 0x36c11880290a8e 0x198c08080cf017e 0xf9c06d81010612 0x2fe34783b10a2a) (w 0xee433181750221 0xdd41b440cf8106 0x4ec00683430ae2 0x201a006c63d0bb2)) (q (w 0x8dc1bb801508ba 0x27406740158782 0xf1c0068015019f 0x1bec2bc830b0a4a) (w 0x13ec21e84390bc6 0x16f431b83b10a92 0x93c1e480b90e7e 0x89c13280290a9a)))) (q (q (q (w 0x214c31f85bb0a2a 0x3606d83e7017e 0x2e400680cf077d 0xf1c2a6824f0e7e) (w 0x89c13285150a4a 0x178c31b86fb0762 0xf9c429863f0b76 0x3601480bf01b6)) (q (w 0x9f434d85cb0e09 0x89c1e380cf046a 0x16ec2f185790a4a 0x514014855f0c7e) (w 0x225405c83e710a6 0x2fc06d8265001a 0x128c1cd8488801b 0xa643885ec802b))) (q (q (w 0x1d5205fc0570b09 0x22067c3b10bea 0x70206dc04f0096 0x8c44d41018bc2) (w 0x3428186b08223 0x6a600686b0828b 0x1e9a0fbc53d0fb5 0x106421a422d886e)) (q (w 0xa3e2ae86b28507 0x15b20fbc1f70bed 0xa54151829989ae 0x5160a28680853f) (w 0x115406781f71121 0xd841ca833a819f 0x17c41a041f786ba 0x16a42d886c50b16))))) (q (q (q (q (w 0x1ad2154c0c900e2 0x1bb400442d78aba 0xb7e38c88a285bb 0x1e6a171c45d0781) (w 0xb7e113826105be 0x22d2176c3ab09d5 0xda411a830d0456 0x10fc38b86430d8a)) (q (w 0x16242c384250842 0x147c29186928603 0xaa604b82a8860b 0xc260b682b70d95) (w 0xc2e19e84af101d 0x22843b6830101f1 0xc3e1ea82d68603 0x19ba192c4ff0d59))) (q (q (w 0x1c92193c5ff0bf6 0xa5417e4329852a 0x5fc194434182fe 0xb4c10682fa8653) (w 0x66a194c32906c7 0xd3c0e043678036 0xca21a7c1af0bb6 0x177435f432982fe)) (q (w 0xace15982b486ef 0x1fa15ac1d1038d 0x70a03fc221098a 0x161c07c437980ae) (w 0x1d4c3bc82f68727 0x1d341e7417982f2 0x110416083768737 0xeee2bc823a873f)))) (q (q (q (w 0xf021e4c4c50591 0x15e437d875908be 0x32435f85fd0bee 0x13a21e5c0970762) (w 0x1ac0e7440b89a2 0x89c069839e80d7 0x6a627e81a8873f 0x138a208c4fd0d61)) (q (w 0x1fe426786f30792 0x1454132839e8793 0x216a1cfc5cb0d1e 0xe7c0d781c10206) (w 0x66a081c22105fa 0x6ec00d84e3097a 0xa5c3cc875709a6 0x8c41108103054a))) (q (q (w 0xe7e3e981c08207 0x10440d4848f0205 0x1ad2081c6af0cc6 0x104e357848f0792) (w 0x1a02081c1a90206 0x40e08181a98a12 0x14d2211c4970a69 0x40c208800d0922)) (q (w 0x50c02f805c8207 0x17e24a800c80bb 0x1a3a0a1c49d0791 0x1dd420f854500fe) (w 0x145400683cb012e 0xbd41668678884f 0x109c06184398d1e 0x145400683cb0442)))))) (q (q (q (q (q (w 0x1a3a213c6810a6a 0x1424213443b8192 0x1a141e48688884f 0x1a340a186928793) (w 0x116c27d41438d2e 0x152439f87330b6e 0x89c06485150a9a 0x10f6340800d0762)) (q (w 0x10e221fc4270972 0x109c220843f0442 0x40c20985350a12 0x14d4208800d0922) (w 0x14541e586808827 0x69c0ac43cb801a 0x5641e5868e82b3 0xf2e006848f08b2))) (q (q (w 0x5641e5843d0d1d 0x3424784590fa6 0x1c434043cb8cd2 0x32430785fd0af2) (w 0x10e60ac8690884f 0x2e401f876f0c1d 0x18b438f81c102c6 0x138c10382050d1e)) (q (w 0x123c2138439097a 0xaa2213c669001a 0xaa634082690a2a 0x1c7c00d81490cf1) (w 0xaa434785c7034e 0x3424784270882 0x9f43cc83cb0fa6 0xa841538297054a)))) (q (q (q (w 0x124424783c88293 0x162c2f880b48553 0x16a42d885b50d8a 0xaa40a180b580e2) (w 0x116424887d302b2 0x1a020a1c00d091e 0xa841538669016a 0x135c35a40b584fa)) (q (w 0x1f4c21c84bd09c6 0x123c3cc8143016a 0xa5c152827d001a 0x52415082a70cd2) (w 0x2d608184110826 0x2d420884230019 0x99442140b58d36 0x11e26280468207))) (q (q (w 0x10720a1c3a90815 0x7ec271412d825a 0xa6c155824a8293 0x526102814883f7) (w 0x1e72125c22f0f49 0x89c45142a98a3e 0xf26054847e8557 0x1ff209ac41b0269)) (q (w 0x148c44943cb87f6 0x104e1fd88a88817 0x4620f6c51f03d9 0xfcc2f341198112) (w 0x108e29188aa883b 0x3ba213c3f11165 0x12941a740ef82f6 0xc260608308869f))))) (q (q (q (q (w 0x7aa21cc3e90d9d 0x148c1cd41eb833e 0xdde29183768737 0x7aa0f6c49303d9) (w 0x14440ee41eb8a42 0xa7e153829e83bb 0x3fa1e0c3030781 0x12ca21ec173008a)) (q (w 0x9841bb443f87c6 0xdde11382b701a6 0x1a82221c3e90cc5 0x11c16c444f87ca) (w 0x8bc33c40478de6 0x10dc347859b06ee 0x133c3d380470d42 0x1a0435686b5092e))) (q (q (w 0xf9c05a800d091e 0x124435d40478822 0x1bfc35742d98d72 0x11c208800d06ef) (w 0x10441f380b50abe 0x1a92023c5090a0a 0x1ada05ac4970922 0x2d605a86a3092a)) (q (w 0x6ec00d81df0335 0x7f60fe81ce87cf 0x1fe110807f09d5 0x1692208c1db039d) (w 0xc62144c27f0512 0x7ec219437d86fa 0x94e064825283f7 0xccc24683a30079)))) (q (q (q (w 0x29405880088667 0x22404c856e814b 0x26444640898512 0xe8e02c87388133) (w 0x1c5c36286d10469 0x114607c85890b0e 0x115e132868310a5 0x18d42dd86c510d9)) (q (w 0x117628a852b0c7e 0x2202172c20105c9 0xe4a22fc2a50592 0x100c259439390c2) (w 0x11d61f586a088cf 0x105a23fc08f0205 0x18d421184ef0562 0x1d7c39f44178192))) (q (q (w 0x1b1418e87948847 0x6742c384870b6a 0x32429186c701fa 0x1b1421b83cc890f) (w 0x105e0648635082e 0x11c24cc5070d51 0x50e24e8142894b 0x96225cc31106e1)) (q (w 0x21ba12cc39f058a 0x44a278c26f011e 0x16740f944fb8b86 0xea41d583708a13) (w 0x13bc124847c8a6b 0xdcc2ef42498e4e 0xa5417a447d8ad6 0x14ee3d6852a89df))))))) (q (q (q (q (q (q (w 0x13ba2a4c73d077d 0x1f4a277c1a70442 0x9da13dc2f504f6 0xdec030411b8236) (w 0xf64376833680c3 0x1214244825d09a2 0xe84016806c84ef 0xb6083815f02ba)) (q (w 0x10a411a85ad0a85 0x20ea036c28d013a 0x110430e41078a3a 0x20743cd415d8a3a) (w 0x3044374337813a 0xe601c833886f7 0x221a1d0c7190781 0x1c7c3cc42a5854a))) (q (q (w 0xc0c3da43d985de 0x150e40c874889a3 0x120a29dc3f30a75 0x11fa198c4d90662) (w 0x87403c447f851a 0xa5c0974079875e 0x8c012847a825f 0x213a10ec7bf01fa)) (q (w 0x108a206c33d081a 0xec43b64423844e 0x110e07884430852 0x6e223dc4af0e41) (w 0x20041ef454d8442 0x15661fd80e30796 0x15963f583210685 0xefa2b4c08d0ded)))) (q (q (q (w 0xe5419c457d876a 0x15fe13286d2872b 0x15ba2b3c567102d 0x20ca043c087012a) (w 0xb4c1564095844e 0x1caa2c2c2790392 0x1bec38b88a3013a 0x164604280008b0f)) (q (w 0x115423b81e905d5 0x18d4393863f0b8a 0xec42b3807088ef 0xa3419b456787d2) (w 0x1b042c183bc866f 0x77c44245838df6 0xa520ebc1c903ae 0x111c1ee42118422))) (q (q (w 0x164e0eb819a888f 0x1676218842d06e1 0x6ea1c8c3911149 0x131c17645a38442) (w 0x131e06c83de85db 0x13a40f08207039d 0x21ca103c27909d6 0xd022d2c6170312)) (q (w 0x15b21a0c17f0c56 0x15b614a82a309a6 0x8463bb82110431 0x1fba10cc3ab097d) (w 0x1042b540398072 0x142c18c44bf8086 0x169e1ff87fc8633 0x68a0d0c5730341))))) (q (q (q (q (w 0xdac42e41a38056 0x896112889c8ae7 0x13542d6c44b0aa1 0x76058801c8b7b) (w 0x1d021a2c7d70689 0x144c22a81e9043a 0x876049859083d3 0x76613c81d903f9)) (q (w 0x54001804b0201 0x128c20484010a06 0x40627a888e802b 0x5be32b816f0cf1) (w 0x21ea0fec3111071 0x2ac1284311811e 0x9bc45340ab849e 0x164623a86b08813))) (q (q (w 0x4ba030c1d500c1 0x129c10c412f858e 0x81e0ec820683ab 0x56210cc3f30811) (w 0x98c21141598392 0x10261818582858f 0x9221c9c0c90725 0x14840d042498a42)) (q (w 0x108e1cc87fa8343 0x172221c0910885 0x12440f4405d82ce 0x7a6053870282cf) (w 0x3fc07e80c502a1 0x15c40a888b081fb 0x10607e80430082 0x10e11382630469)))) (q (q (q (w 0x4ea07ec3ef0d41 0xef408e806700ca 0x165c37d815302ae 0x22c2fe85f70d42) (w 0x34c40883cf10ae 0x60c32b81630582 0x11c35984290762 0x110428d817f0cde)) (q (w 0x1b6a032c0f10b96 0x3840044067851a 0xe441e740d981b2 0x4ee0648523102e) (w 0xf020a8c21f06f1 0x1b043a34153812e 0xd3c13b41578df6 0x6c2c9417f835e))) (q (q (w 0x9de11087850b46 0x88430486730de5 0xe46224855486f3 0xef604b80c30871) (w 0x9943a180890df9 0x108421283a68113 0x9660d78258874f 0x78e0f1838b0991)) (q (w 0x1eca18bc3170789 0x6ca1c5c221093e 0x5ac3d7402f805e 0xe7445743c1808a) (w 0xf3e3a28680873b 0x27421cc28d0205 0x12462f686808893 0x1a02253c54310a5)))))) (q (q (q (q (q (w 0xfb43d742a18542 0x150e07087d88a37 0x1a022c1c6df109d 0x80420845938a06) (w 0x81c1ab873908f6 0x12cc17d82fd04f2 0xc42208c4ad0442 0x1a82188c0670b56)) (q (w 0x8040d944118822 0x1aa413184428403 0x58c34786ab0876 0x58c3b284b68877) (w 0x10ee21d868f0d52 0x75c2c6886508f5 0x13bc40585c70bfa 0x12dc33780c30882))) (q (q (w 0x151c0b180970d5e 0x1aa427f823104ee 0x12b425983e308ce 0x138a13bc8510d56) (w 0x132209ec4eb027a 0xeac1ab84dd0e6a 0x54416681848887 0x13240f081d705ea)) (q (w 0x110c27484db06d6 0x12cc13b8137027a 0x8840ac85370a8e 0xd3c25684ff0462) (w 0x214423382210876 0x11ea09bc4b307c6 0x546001804d0336 0x4dc0acc4fd0d65)))) (q (q (q (w 0x4de35084110b06 0xa5412d815b0309 0x6cc3db82cf0f52 0xd6a0adc057009a) (w 0x13240a887f50706 0x56c23d81df0f96 0x110c1f384e9040a 0x12cc42884ad0442)) (q (w 0x6120a8c3d509fe 0xbd429a82950722 0x1a3a0adc3af0592 0x94c18282b10d96) (w 0xbd416a86ab0d52 0x11ec0ad81db0f6e 0x13ac271835709ae 0x13f435a83d502a2))) (q (q (w 0x214425983e3026e 0x1a84256822108ce 0x8c420881630b06 0x4de2c985830cc6) (w 0x13340cf81eb03f1 0x1c2a0a8c2bf03ea 0xf72095c4450256 0xcb43ef415b888a)) (q (w 0x86c176419f893a 0x7d6167870883d7 0x9640d7834d0911 0x1314258807f027a) (w 0xb1435085c70fa6 0x1c2416587990596 0x4f625286aa80ff 0x614072c0e50011))))) (q (q (q (q (w 0xe8c05f801b009a 0x18b41ec81a7073e 0x1e6414b82130962 0x6e350807f054e) (w 0x1aca03fc0470d55 0x5fa05fc4fd061e 0x2fc34d877d0442 0x132205fc68f0936)) (q (w 0x8340dd417f83c2 0x9409d41e18356 0xdc42ce8316804b 0x4460f781108277) (w 0xacc06a80130add 0x102c1198235020a 0x16ec2bc874b04a2 0x4e2918261044e))) (q (q (w 0x8e206ac5010d51 0x15e42bd834708b6 0x70c2f985eb007e 0x76c214809d0f36) (w 0x15b41d281cf0cde 0x6ac103827904fa 0x1cbc17e86ad044e 0x88427f8681002a)) (q (w 0x13f403285030efa 0x2fc28e83b10946 0x35409b83e50a5e 0x13f435986b50cc6) (w 0x1a6a00ac3d50d56 0x5600a8065861e 0x35400a807f0d65 0x543a78662802b)))) (q (q (q (w 0x143c34040158946 0x7e60c4874280ff 0x1c6a102c4d90b59 0x1b22080c18d0202) (w 0x8c27c421384c6 0x163404a80fb03de 0xa2c14085fd0b76 0xfa42b383d10c9a)) (q (w 0x148c06480970762 0x98c11386ab0d52 0xf4418e8488846b 0x67442f83e30942) (w 0x2fc00a80c90a46 0x62c14084f884a7 0x166410e82370086 0x15e439f80ab03de))) (q (q (w 0x11bc12985fd0b76 0x13f43598263044e 0x5406485230b26 0x11bc11a40ab817e) (w 0x1acc1fe8403002a 0x2fc2c984fd10be 0x8d401580aa846b 0x217c1fe86aa8057)) (q (w 0x3ec21280248157 0x98c04b83bf082a 0x15d435486fb0192 0xe6c2db85b90b16) (w 0x32411a802b04a2 0x89c23780ab0a46 0x5405f859304c6 0x217c359840307c6)))))))) (q (q (q (q (q (q (q (w 0x1aa2012c33d09fa 0x100c01280ab0762 0x1d22012c32510be 0x4840e28275034a) (w 0x163c2cc80610282 0x16cc32280010b02 0x13cc1d9806d09fe 0x10a419b83c309da)) (q (w 0x30405e80c50d52 0x94237831101f6 0x16a42da828d011e 0x16c42f885770b16) (w 0x89c27e86b300ce 0x5405f859304c6 0x9d444d87488057 0x4fc2c78121038a))) (q (q (w 0x30406280f30c8a 0x16a42da828d011e 0x89c03385b10aee 0x44404a406184c6) (w 0xed4008806104a2 0xcdc1e184ed0766 0x16d4047846f0852 0x19c2d885f10b52)) (q (w 0x2fc2c98263044e 0x1acc01586a9002a 0xfc4350401189fa 0x4400a80250d52) (w 0xd9c0f040118a02 0xae0e481ab041a 0x1f52012c0250d41 0x14fc2134061843e)))) (q (q (q (w 0x5ac07d86410b12 0x3040308657008a 0xa5418181790cf2 0x128c015866f0d5a) (w 0x1acc05f82630462 0x25c01283f109fa 0x35427f80150b26 0x13f403286b2802b)) (q (w 0x10a008c011002a 0x5613180f90b56 0x9602386e10d65 0x223a015c31503ed) (w 0x20b2030c30d031a 0xfdc0f4406581ba 0x145c1bd406d8862 0x2f63c386808157))) (q (q (w 0x2fe41a86ef08fd 0x13dc27a82e30ec5 0x18dc37d863f0af2 0xc41ca40c5812e) (w 0xe74031807700e6 0x135c273855280e7 0x3ce22681fe80ef 0xe61b784450071)) (q (w 0x1a02088c2e10721 0xa4c3404121831e 0x5e614e86808283 0x1a02059c0b30d01) (w 0x28c340418d847e 0x2be05786808147 0x1a020c7c50d0d01 0x65c3404195832a))))) (q (q (q (q (w 0x66e118819a832f 0x1a020d2c23d0d01 0x8c415741c58e5a 0x7a63fb868083c3) (w 0x1a020fbc8470d01 0x1cac44640298052 0x89c41341ff861a 0x1614179820a843f)) (q (w 0x1e820e6c1cd055a 0x11142a8420b87ee 0x89c13282508463 0x1a3c075825a846b) (w 0x1aca11ec6ab0cf2 0x8f611e823f894a 0x8f2023c0470d65 0x8f615882c3057e))) (q (q (w 0x94e38b86fb0a91 0x5360a6814f049d 0x53e0e187f10375 0x7662a981d909c5) (w 0x1a6a0a9c63302a5 0x225c359425985ae 0x9de164870884eb 0x158440287cd0d35)) (q (w 0x25c21e427989aa 0xa4e2ae80468503 0xa5e3a480270afd 0xf0a0ffc09f03fd) (w 0x1c4437e429d8a82 0x31423042ad90a6 0x6540c642af8606 0xafe3cc85448567)))) (q (q (q (w 0x10d2161c49309a1 0x1ac2162c36b06de 0x1acc166c5930ab6 0x654057818d0542) (w 0x124417787e285c7 0xb8c35a8195031a 0x1406d80af022e 0x8343f981b881b7)) (q (w 0x12441648195009e 0x83605782b302f2 0x9d405782a10565 0x36c20086b1041a) (w 0xf3c35a40db8d56 0x6a4106c6b30ab6 0x106c3e582748567 0x4ce0bc81410266))) (q (q (w 0x9da0a0c1a91131 0x50435a82778242 0x1c8c0bd8133031a 0x6a40fb82e70566) (w 0x36c35580090146 0x36c2c986b081b7 0x4ce166842a81b7 0x7320a0c0e107bd)) (q (w 0xa840bc849109ae 0x6e20e6c2e70e46 0x9ec16482f10242 0xc401d8035039a) (w 0x1ad40ad81310282 0x36c07080070266 0x6a413a40078d56 0xbbc0c681210592)))))) (q (q (q (q (q (w 0x1c08485930d62 0x26c045847c8063 0x17c402e83710f92 0x1594222844b0b2a) (w 0x187c40f861b0c32 0x115420483650bae 0x65c0c486ad0606 0x10a42ad86b5023e)) (q (w 0x124417986b303ce 0x1254384827d0542 0x17fc37180210d5e 0x1a3c28b81830cae) (w 0x164c35880e104b6 0x1234104806e806b 0x5ec0d8803d0666 0xc401a83350306))) (q (q (w 0x1c1f186390216 0x36c03f86a901c2 0xa8410640078d56 0xc62c986b105ee) (w 0x225a01ac0070e09 0xa840bc86b30592 0x1ac40038031006a 0x16942f740078b26)) (q (w 0xd607187968063 0x5e416487e30921 0x225c13b818c8077 0x164c003823f0d62) (w 0x1aa202ec03b007b 0xa8413a406f8a16 0x164c358803d00ba 0x340c78376807b)))) (q (q (q (w 0xcf42c186b080bb 0xf405986a88117 0x9dc2ad82d88137 0x26c023808b028a) (w 0x1c2588721034a 0x63c02c846f007a 0x12c0cb87208167 0x24006848f016a)) (q (w 0x28c05780070d4e 0x26c059846f007a 0x17c35840b38b26 0x1c04d85930166) (w 0x65c0d886b680bf 0x17c11087210382 0x2bc24b80090096 0x2ce247803d0146))) (q (q (w 0xe8a02fc05f0d5d 0x2cc350805f0362 0xf405180af0012 0x26c00381450d62) (w 0x4435740078b26 0x1b1440482a8807b 0xec404e87710bd6 0x1c2c183e5007a)) (q (w 0x13fc1e9867a80bf 0x87c02f824305aa 0x10dc3d4868f01a6 0x15e436287270552) (w 0x1dc436b85f30bd6 0x1c146809d0852 0x160c1f2803d0762 0xc9c347405f83e2))))) (q (q (q (q (w 0x152c0f683248137 0x1abc1f283b10552 0x17ac36287270d6a 0x17c0088583004a) (w 0x26e04d8007013a 0x1ad2051c189029d 0x11c4101405f80be 0x2104310864f08e6)) (q (w 0x9542fb85f90aea 0xec40ae84410582 0x2be1918523044e 0x88411c81e10145) (w 0x17cc2bc80ef095e 0x19bc146809d004a 0x1abc057867904e6 0x89c12085370022))) (q (q (w 0x17c29780070136 0x12cc22740258b06 0x213a012c02507c6 0x26e355805f8802) (w 0x11c04d4025804a 0x213a012c6a9004a 0x1a3a012c025080e 0x2407083df05ba)) (q (w 0x4741db409b8826 0x32c09f857b0ae2 0x1ccc183853d0a72 0x624158836508c6) (w 0x88426581b90aa6 0x1c9c30b85770dba 0x1ad42d485af0b62 0x156c21c828d08aa)))) (q (q (q (w 0x1a842e585ff0d5a 0x145c05a86b30d5e 0x58c003822701e2 0xf7c18e870b0d62) (w 0x94283850b006e 0x26c20983c70772 0x20c08a85430042 0x24010c0e10226)) (q (w 0x28e1ff84130137 0x3c42e582c10d69 0xe041988370815f 0x1fe4304838b093e) (w 0x612059c4cf0462 0x2d617d825b01c6 0x198c134822d08b9 0xfac24b8457000e))) (q (q (w 0x34c15880110d62 0x2cc35582d50cf2 0x121a06dc2cf0d1e 0x198c01f816304d2) (w 0xac400381c5079e 0x1a3c00886b10592 0x1d4433740ef859e 0x145405f816b0726)) (q (w 0x99409e86b30d56 0x198c02c87208213 0x122c0ce8109023b 0x16e42ba83cd063a) (w 0xac428a80ef0afe 0x1a3c355867901a6 0x4f40bf81e3059e 0x133c27181df08b2))))))) (q (q (q (q (q (q (w 0x195c00886b10592 0x10dc24e87b3075e 0x106c05982d50b9e 0x1fe40a183710f4e) (w 0x3be06d86a10902 0x77c07783ed0239 0x36c350849d09c6 0x1ac416487f9099e)) (q (w 0x36e05986ab0022 0x154c06d83790d59 0x14141bb40db899e 0x8dc27b81d281df) (w 0x4ea084c2b5038e 0x47611885570896 0x198a08fc21b03c9 0x198a098c67902da))) (q (q (w 0x157c35a413382e6 0x4ce0998656827f 0x15fa0a0c5d3000d 0x2dc09d41438a2e) (w 0x4ee13082aa816f 0x8420a2c5170469 0x145c14b414f8302 0x5b628b84a682bb)) (q (w 0x18205fc517017d 0xfc41404061813e 0xb6085802c82e7 0x146a020c3f10081) (w 0x9a4055410b8a2a 0x54628c81508157 0x33a0bdc3f50781 0x11c24983b107ca)))) (q (q (q (w 0x64c33840cf8606 0xffc02c835c82ff 0x12c402b87c08303 0xf4c3948872831b) (w 0x132c43441a588aa 0x71616081428363 0xc0c161829d084d 0x71e36086fb012e)) (q (w 0x8da0e6c4b10385 0x3e04980fb001e 0x8e3df80230431 0x24604881710a75) (w 0x21e043857d0add 0x73a049c2170385 0x20fa0e9c217041e 0x101401541e3850e))) (q (q (w 0x12c41af402b8006 0x29c00441e580b2 0x44c05886a8814f 0x82058c0e3009e) (w 0x156405881e78096 0x38c0e2868e8163 0x132c24141c58172 0x127419685110a9e)) (q (w 0x134c26e82be83db 0x7c62af869b0f7a 0x19440f6852f0d66 0x16ec21b84530582) (w 0x38c0e283db0d1e 0x151c0cf83a907be 0x67e19683ff0296 0x67e0cf80d90d3d))))) (q (q (q (q (w 0x7b606c83ff07bd 0x151c0fbc50504e9 0x82628382748407 0xfdc07680a70789) (w 0x3b601f81c2814f 0x2420c807d0789 0xea4026805306e2 0x8361ac835d0756)) (q (w 0x8462b0878b0d35 0xeac1b08057030a 0x1acc0ad844d0656 0xfb435583e30a0e) (w 0x1a841f986a901e2 0x222413a868f07ea 0x24053807d01ce 0x1aac1f18507078a))) (q (q (w 0x1a841f986a907da 0x208203ec68f07ea 0x12c438a40a78b3a 0x1c2c02687ef06e2) (w 0x1aac10580a70012 0x1aa41fa86a107da 0x1aac03683e307e6 0x1aa41fa86a107da)) (q (w 0x10b4095406d87e6 0x29e10580a70fde 0x82c053806d06e1 0xfd435486ab0d42) (w 0x1b61f183f307da 0x29e053820b06e1 0x39e2b080db0d35 0x45e2b08723022d)))) (q (q (q (w 0x4f435980ad00b2 0x29e056864b014e 0x4ae036866307c6 0x13aa040c1290101) (w 0x364004808103a6 0xd8405083130706 0x16438a83ab065e 0xcac26340a18962)) (q (w 0x4a606c800902b6 0x616195853503c9 0x8c210cc01f037d 0x8641b081c109be) (w 0x12c402c8129030a 0x198c09586bd0142 0xdc2094c3e300da 0xcbc0ad81e50752))) (q (q (w 0x28409480e181c2 0x1af4036866307c6 0x80440f41298256 0xdc19680e30366) (w 0x6143f7815b088a 0x4ac35e81290142 0x286036866307c6 0x38c2aa812d05c9)) (q (w 0x10b40ad844501b6 0x472094c8250072 0x20dc3fe80d90402 0xdc4225839909aa) (w 0x47605680370252 0xe6406c804f022d 0x1aac28386b3015a 0x121208bc6a90cc6)))))) (q (q (q (q (w 0xdc401c84cf093e 0x198c355811d022e 0x74c27240398d52 0x150c004849f0102) (w 0x31c2114081899e 0x3643f3837d0102 0x10c405b850b078a 0x2b401c836b06da)) (q (w 0x198c35585070d66 0xf8c35083ef0d52 0xe603680a108ea 0xf8c01c884f0d61) (w 0xcac36183708073 0x1404358406d82b6 0x28628386b28103 0xa3405040ad8ac2))) (q (q (w 0x31e1bf8544816f 0x14b435886d90d79 0x1ac208bc3b907c6 0x45c25784b101fa) (w 0x1acc2b0808081fb 0x1aa441286ab094a 0x1aca07ec67901fa 0x20208bc13d01ce)) (q (w 0x148401e40ad815a 0x16d40a1824f0d62 0xadc13082270b52 0x2e4071868f0276) (w 0x4761f1884e807b 0xd84019838500e9 0xdac25882230382 0x1b408a8187075a)))) (q (q (q (w 0xfbc350803380b2 0xb9c1f1811d0d62 0x3f4354803d0296 0xf605680390cde) (w 0x6540c382230385 0x12c401980d903d2 0x1ac41f786a100b2 0xb9c01c83e30b26)) (q (w 0x2b435480fd0296 0x22c2274033807a 0x1aa401986ab0d7a 0x6b442c4033815a) (w 0x1ee43a4403d81be 0x132c347878f04ca 0xbd427182b1059e 0x66c0ce81db03be))) (q (q (w 0xddc01581c10386 0x36c11084b10d5e 0x145428580590d5a 0x1c35586bd0b22) (w 0xcc34d80250d62 0x6cc0f580e080eb 0x36c16782c905a6 0x1c5419781b28117)) (q (w 0x1f2c2228371016a 0x117c0ed818303c2 0x70c04582f505f6 0x16425888050382) (w 0x88438780db000e 0x117 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(3,12953264180),(6,66527433515093),(7,6247675430945148609106063938207749),(8,2040039),(9,1072086602608110823239584227366),(10,217895582830901704302031716372),(13,1144053406526529608),(14,8117540287059971874949),(16,534855084593270819324681052292),(17,59488632185676630853706312402073755655),(18,16711688345),(20,106115557154868),(21,574473699359210129510244614277),(22,4401753353801480851502638094745737),(23,1035927981531652233),(24,103067014016121354456834121),(25,140198000926785),(26,1148536115432972441),(27,118761685573767),(28,17114046553),(29,140200686100532),(30,1148524020133732487),(32,1012719580079089375003151695897),(33,11363464595622852763668),(35,8322211925),(46,1035894440587862068),(47,16711868569),(48,257522057164249041770960535557),(50,7969961819875954598036),(51,93091900048575593386844185),(52,53198639737299335484866695),(53,837764099362381959),(54,9408812373322575192214),(55,1876052),(56,11363577188362450542617),(57,569512871704852527901645709457),(58,140202095091801),(59,140203571937455),(60,7416370328337436999816),(61,130869245464505973024653331),(62,4706063780906782588746978872967193),(63,1744948),(64,1745016),(67,1002834193910422539208828698628),(68,762607636235218156049880293382),(69,77076990962256886170353817),(72,2454463747326330979732906494271496),(73,127554959999112),(74,93696104730988573517619222),(76,93091014604860055328366597),(77,534855084593270819325352149124),(80,1745020),(81,64987622022591356651765892),(82,117108257235078),(83,77076990953249684499669113),(84,105015642783903),(85,299612924825246679430783508500),(87,9371815272693488934967),(88,4665489063924477499874383255248980),(89,140203236450497),(91,117102082433053),(93,693273021504043187489376247827),(94,103365099290645),(95,309521582115032403515944443929),(98,933437318650973686755303530521),(99,1139540462124245180),(103,3800484190580992712726),(106,2039892),(108,118207768879236),(109,17114652865),(114,824246153117745284),(115,140203235713145),(118,127555161325577),(119,139103656943721),(121,140202162356383),(128,17282012686477014263365474452278247429),(129,11363739317949035880468),(130,93091014645394101443641389),(131,11437553313092724842521),(132,32521845914170499651408310544838904973181065592852),(133,299612924788357694882589097992),(134,46246947236017960921579541),(136,140202430881951),(139,140203236442233),(140,130869245478019521155612691),(141,1032478867289171909012273487901),(142,2039897),(143,8707732500884695056524),(144,11611185204),(147,1139531116677685405),(150,999920078253678749),(151,1139516821147476115),(152,86871619674145),(153,83572547919905),(154,1004404982089474194),(155,16711688264),(157,11363577191111229612061),(158,2072790),(159,17046642753),(160,869283249036894229),(161,11437526295343385714710),(162,11437526291494960676886),(164,129757942767783),(166,767558489734897463723091550235),(167,106115154288785),(168,70622499146272974635121726990330511407),(169,462800802300985613377968105001816063787012),(170,86441664302022468498087962),(171,1032473428561955796015093415956),(172,2039932),(174,93696215411453565665189895),(178,693273020434118519865450110998),(179,267912981744193769725693748739649782122868941732855812),(182,299612924825278217823925477414),(183,86871082803233),(185,693272114366997164340728242193),(186,88520953937948),(188,106115557072948),(189,2454463747325888257876236976701457),(190,76473118285205137123434641),(191,127558718357677),(192,8560257634635324358809),(198,110514207752337),(199,1876020),(202,11074052148),(203,15369281588),(205,1026915284114505781),(207,571993285328930211522872254495),(208,7261870192367526728186649626689543),(209,2619698896935045136423),(210,257522661737848336671320621092),(212,2072628),(216,140200014872687),(226,767587809765123856681562185759),(227,69288544836535373050657345516545155097),(230,110512731095176),(234,125907840344240),(235,1144041864137384101),(236,1148548762702774461),(238,113644635425997230235648053),(240,1135011021691519029),(241,11363757335096324431892),(243,65289927318514504312086660),(246,968384434092056708),(248,626467483462020945198338531449),(249,7261830582517546880698291272990743),(250,140200686092471),(251,17047527545),(252,11363937476332707307573),(253,1148557006959206557),(254,8560262144832491298952),(255,841892317728807579767397588997),(257,15368970361),(258,140203236450511),(259,127557309030589),(260,17047396473),(261,1148536116775346377),(262,574471583812812780207047475351),(264,1148518521031860345),(265,2393542229418190921537392270819348),(270,1769943792292634630),(271,93090424327065744735379485),(274,869299194304897169),(279,140202699489439),(280,140203706245335),(286,69827310379055),(290,83568588398613),(292,8376907544552654404374835960995895),(293,140201424248991),(297,1032469801304868081667202785300),(300,17047224445),(303,139093925765189),(313,12953313437),(314,17047715961),(316,9408884426518364659833),(321,1004424227167240348),(324,1819487788119474205),(327,16912474177),(328,93091014645394101443600404),(329,69824827531329),(330,106115557081245),(332,77078319204406229189648556),(333,139100905914525),(335,77077581316609641717039261),(338,139102986444973),(342,36573843362456871457030164),(343,513204962153345390910288847377234896789529),(353,13134568225872584286281),(354,121510263644316),(355,26296424243129542303227924),(356,140200686117036),(360,106115691282591),(363,17046675521),(365,140200551743647),(367,309511609325692414004512071709),(374,1044947826982125741),(384,51427943631789641892628916681210626261794422421866070116806082580),(388,292180448775620523464566497305),(389,136903560200265),(396,959378884239335556),(399,1783494178157273166),(402,2039908),(404,140200685838489),(416,1148524019664003225),(418,6653180060358790731307307306770440),(433,140200685985952),(434,13134550211474074664996),(436,224306412503116),(443,126459139006569),(459,1144045712428376238),(460,118761685901462),(464,93393246203896495031787540),(467,4612104899927413997584),(477,15975150614599996571668),(478,2393557092255555536858890199359513),(484,100616857968793),(485,999917329071923353),(486,12617996333166656798742),(487,140200685862964),(489,13208332683068834390054),(518,1121513969187749961),(521,968391028141875336),(523,62645041573335752944782996772183531545),(526,299617156656046268773577433113),(537,139101979771037),(542,693273021061361875310730182673),(543,16711753817),(547,986407080079646870),(548,93091900341327161687711773),(552,15620214017937585642841472216059789332),(553,1144036915731349662),(559,140204712665277),(562,9408979019702054871068),(571,62642262883220053145451177225845334048),(575,93091900341310668878880793),(584,106115557081140),(588,2072660),(594,2072663),(603,106113676853276),(604,981901830581199045),(607,1787969185918369801),(632,2454463747326441646688199405412374),(637,7969817682696907849860),(644,487303957653347351237809649359334154485764),(666,14631444681),(669,2454463747326330979734555761737736),(678,106114013495432),(684,69521167687169556727668870),(690,59489605733910268203474826212166672452),(692,1787975784867209222),(693,218254266122244),(695,222652312633348),(697,139652943683742),(698,3514711),(700,3547445),(701,15237560108916392214578),(707,1032468592268291444150884540445),(709,3514649),(710,3547417),(713,2039860),(715,3547423),(717,1139541563179376841),(719,12885926009),(720,217707194990636),(723,999917328266616985),(733,3547447),(734,17114521807),(735,140200685805598),(737,100615582834820),(738,3547457),(739,106115691372716),(741,106113676853272),(746,17282053283483569983597810652654387208),(748,3514697),(751,217709342736460),(754,2454463747326441678224943078383636),(760,3514709),(765,106115154313373),(771,4649007398022665568286),(774,9408839382274747580574),(776,140202162528415),(778,103366625961301253502320695),(779,3481957),(790,139101174423712),(791,119307279958088),(793,3136320334185749331972),(802,1787959290313760772),(818,106115154411670),(864,3416421),(866,3383639),(869,2393542236369772647757286555721750),(872,12617996333166656643094),(878,108203214782563847118823494),(882,7969682573058013397022),(884,14496497736),(888,36572293687334791633207316),(892,140200014766230),(893,3416405),(899,139103590645948),(900,12953567420),(909,1785062519713513823478733091405844),(912,127556302176392),(913,88521223381056),(915,3383655),(923,127556302192776),(925,139101174210713),(929,11363464596172743024676),(938,102762421323925919114084425),(940,11363577185613537116185),(941,106113677893662),(948,93997229354213564211183636),(949,140203706032311),(953,17114316911),(959,140200686051351),(962,140200686051494),(964,140202162503839),(967,108203214782563847118823462),(968,140200014872726),(969,13208413748962578186278),(971,140200686051478),(972,139101174472878),(973,102763306749625409194074141),(977,1040453574210543817),(979,17114652894),(980,140202632290487),(981,108203214755541697383784486),(983,2454463747326441660198998019063816),(984,140202162446495),(988,2941239),(989,1071984270166909129),(993,108312969494662),(994,13208413752811003355174),(997,140202632290476),(999,140202632143007),(1006,574473094970082794893887996036),(1007,8560262142083443769477),(1008,574473094970082798742581878982),(1012,421967249968927848407219898209318868238340),(1015,1148538315999994054),(1023,7969961814377993674887),(1025,69521204589664904475230342),(1028,17114316895),(1030,1148537216421077175),(1031,1121523864927010968),(1033,255046176716743414041964478484),(1034,102762421323925919114010644),(1044,118761685434463),(1045,140200685854873),(1047,140201625632927),(1048,2924853),(1054,93091900179186579986096153),(1060,8560325178182092259462),(1063,2040024),(1064,16711868617),(1065,13872496536165005320245),(1066,17114341551),(1067,16711753881),(1073,591805464962424588981524570308),(1077,113643491687322916674248729),(1079,2454463747326441660198998019063828),(1081,107598235323386772274618404),(1083,140200484135007),(1087,13909115278344526905380),(1089,1040449724912705683),(1090,9372008966515296960686),(1099,17046675577),(1100,16912474233),(1105,93090424349583742737989661),(1110,968378385771577497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2635148,get4 s2635148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2635148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1b7201bc0370365 0x185c1b2833f0ee6 0x1ab42d485af0e4e 0x7040c484a90e86) (w 0x117c0f080370372 0x1254289822105ea 0x99433780b70d5e 0xfbc35480b10d1e)) (q (w 0x1d401c808b0d42 0x1ac400380db07c6 0x2b6019869b004a 0xdc0dc81910135) (w 0x104c05682c905a6 0xfbc35480b10442 0x1ac401c808b0d42 0x36c1f18075004a))) (q (q (w 0xf7a01bc0330d36 0x12c06c809b9006 0x36c0458037009e 0xcc34d803907c6) (w 0x2fc33c403380ea 0x1acc34782b105aa 0x111428387a90aaa 0x1fc25881fd06e2)) (q (w 0x140435886630cde 0xde350820b0d36 0x2e403e838700d9 0x16342bc80f50086) (w 0x13a426586dd0c4a 0xc741a5834d09d6 0x5c40268053007e 0x1ab425880570cae)))) (q (q (q (w 0x144c1fa86a10a16 0xe433780b7011e 0xcc331826f07c6 0xf6c25c820c8087) (w 0x12c410587ef07be 0x1d4021807e80eb 0x88428586af06ee 0xfd435083e301b6)) (q (w 0xcc33185010d62 0x140435883f5006e 0xcc331803907c6 0xfd404040378d36) (w 0x158401b40398d42 0xde05085010d62 0xdc35583ed0101 0x1ba201bc0330cc6))) (q (q (w 0xdc35483f307e2 0xce1f180330cc6 0x1ac41f8843f0d41 0x6c13a403787e6) (w 0x1d601982088087 0x1ac203ec033112d 0x1a6c19e813700ea 0x1aa401c80370d52)) (q (w 0x1643724037806e 0x10a01cc67901ba 0xcc01286b1067a 0x10e01b86630d36) (w 0x8600187ff0041 0x114c1e2801d0631 0x29408980650ae6 0x1aa41e583990042))))) (q (q (q (q (w 0x38c02186a107de 0x94358803307c6 0x7634d80370cc6 0x1a841f780750d51) (w 0x198c34d80250d62 0xc0f34021806e 0xcbc00181ec8087 0x19601b86630042)) (q (w 0x1f7c06e84470a69 0xcb424e86790012 0x1ad41f1819f1106 0x9435880070066) (w 0x8434d80370cc6 0x1f0c390407580ca 0xf8c002805106ba 0x8434d80370cc6))) (q (q (w 0x28c3ee405180ca 0xcc35a820300b2 0x8434d80250d62 0xf8c01b866300a2) (w 0x196258802080a3 0x67412687b90f25 0x89c13282210382 0x504087407f800e)) (q (w 0x66437880d90106 0x7040e1819d0312 0x9435880070442 0xf8c03f86ad00de) (w 0x1a3c01986b50a22 0x198c01286b1003a 0x1d4357869b006e 0x1640328051063a)))) (q (q (q (w 0x14601080370cc6 0x8402882c10071 0x1ad41f1801d0d1e 0x7601b86630066) (w 0x7409e807d0d65 0x198c34d80250d62 0x8540cd401d806e 0x1c01581c1037e)) (q (w 0xcc09f40218a16 0x4743584033803a 0x175435440338066 0x35c12e8501033a) (w 0xfc025804f0012 0x1abc24983230066 0x33c19240378022 0x4435780b90073))) (q (q (w 0x213c20386a90d42 0x1a84069803880a3 0x101c35480110d5e 0x16640f94039909e) (w 0x27c393850880cb 0x48443988130c26 0x1be24984550312 0x1bc03ac4af0125)) (q (w 0xdc06780d1019a 0x1ad43c884ff0d5a 0x19e401c868f0aba 0x147c012869b0066) (w 0x4435786a10646 0x101c35483b1008e 0x1d201bc051109e 0x72400881b30096)))))) (q (q (q (q (q (w 0x12bc10b81ba80df 0xdc02886f900de 0x1aa4023802504b2 0x1892037c84f080e) (w 0x164c1e982870026 0x4435784ff0d5a 0x1a6c0ce83c90d1e 0x1aa402386a1004a)) (q (w 0x1bc01b884f080e 0x78c1d086ac8027 0xcc0df810d0956 0x1ad203ec0250d36) (w 0x83c2ae802d05b6 0x2409184af0376 0x19bc03e804b00aa 0x9434d803305be))) (q (q (w 0x1aa41d880470d42 0x52c028884f080e 0x164c009806f006e 0x1a3c0548256805b) (w 0x1440378013005a 0x9743474013806e 0x124c4188872805b 0x89c356823308aa)) (q (w 0x4840c9828704c2 0x1ac00440558312 0x57c0b08123024a 0xb6c14986b480d7) (w 0x1b1430a843700d6 0x8cc33781750b52 0xa1c130822705be 0xc8c012869b0066)))) (q (q (q (w 0x11c1d880110d5e 0xdd4303406b8296 0x14c41a185650eaa 0x17642f886150a5e) (w 0x91c36287270af6 0x21cc0d286130c32 0x115424980cf0606 0x15403581970d5a)) (q (w 0x147c012869b0066 0x4435786a10646 0x101c35480470762 0xdc0a58051109e) (w 0x1ab2035c0130312 0x4840c9810d1026 0x1a3c01681b50792 0x52c009818900d6))) (q (q (w 0x443578033006e 0x101c35483b10d42 0x192009c051109e 0x9c00080390e4e) (w 0x694046810d0c26 0x124c067881310e6 0x6540cc86ad08aa 0xc8c28f80330312)) (q (w 0xec400886af0d42 0x14442784070d52 0x2e009804f0016 0x157435a80750f21) (w 0x1aa4012869b008e 0x13c028884f080e 0x2122012c00b0026 0x13c0058025095e))))) (q (q (q (q (w 0x215c00880130006 0x994003869a8017 0x4f444c401384ce 0x9600586b1078e) (w 0x9435a83c7022d 0xf32013c00b0d62 0xb63cb80b91012 0xac27d40378646)) (q (w 0xdc350862f00b2 0x214c347803d014a 0x1c9c35485750c6a 0xddc3e2800d0c46) (w 0x1ac41e380330d5a 0x1c01286b50016 0xeea01bc50b0d5e 0x170a01cc5f30a52))) (q (q (w 0x101408984b10056 0xae01e80a500b2 0xf601287850d69 0x8602c84b10041) (w 0xac412488770799 0x9435a8515049e 0x18fc2dd82270026 0x1ac442986350d8a)) (q (w 0xc8c00380330016 0x16fa028c0270d5e 0x84350805101a6 0x34354803d0d1e) (w 0x1ad400586b1078e 0x860ce8027004a 0x125435080590e6d 0x1ac40ce8021091e)))) (q (q (q (w 0x8601386af0016 0x1e6c146809d0071 0x70c1d8866f0312 0x142c11086a90682) (w 0x1acc019848f06ee 0xf1c00586b1027a 0x9c00380250d6a 0x62443f403980b2)) (q (w 0x4c1138853051a 0x12c4347866f0386 0x18bc01580a70442 0x16401c800d0d52) (w 0x4f435980330d42 0x1ad400586b1078e 0xae0138007004a 0x15e439387ab0465))) (q (q (w 0xe6295863f0c6a 0x1c2401b81db0361 0xe4132868f059e 0x145401981c30312) (w 0x3435483230042 0x9c357802b092a 0x1ad41a0866f051a 0x4f43598007004a)) (q (w 0xde1e3800b0d62 0x214c34782cf0059 0x188c39385750c6a 0xcc25486ad07a6) (w 0xac24a83230042 0x9435a80270d5e 0x8600586b1000e 0x142016c0d70f2d))))))) (q (q (q (q (q (q (w 0x24016868f01a6 0x8401b804b009e 0x9435a882b0cf2 0x9c357802b092a) (w 0x167c110800b0d62 0x2c358813d0d66 0x9ac2c9400b878e 0x2c33182710d62)) (q (w 0x9602480688043 0x1ad434d80b30d5d 0xae2858376804f 0x130c27081d9018d) (w 0x1e9c267844506e2 0x1acc09e802d840a 0xf6a01bc48f01ce 0x11b4275834906a2))) (q (q (w 0x11143e581930982 0x1a6c11081d506e2 0x1414359856104f2 0x12543508377091e) (w 0x1c6a01cc0370d5e 0x6240cb8227048a 0xcc17f83530386 0x1f2a01ec00b0762)) (q (w 0x1ea4347803d02fe 0x13043e5403d8442 0x1aac354803d09d6 0x11a41bb40498442) (w 0x1294359827501ce 0x12f401c82748097 0x1f841aa81c280a3 0xdc19682750a0e)))) (q (q (q (w 0x12c355805106ee 0x12e24784eb0706 0x1acc35a80390279 0x1322028c5610abe) (w 0x11ac0ef831b0a0e 0x13ac1c1804b003e 0x14434d8221091e 0x5ac36581a8803f)) (q (w 0x4bc33c82c10182 0x14c02686a90012 0xd6c331865707ee 0x73c0c0818d06b2) (w 0x1a3c1bb84d3065a 0x4f400d84bd098a 0x149c01986b504ea 0x13ac274801f067a))) (q (q (w 0x123c028869b0442 0x218c005840e8013 0xdc01c802b0d56 0x88400f84e90012) (w 0x14434d848f0a4a 0x5ac1de818e8013 0x10dc11786630cf2 0x1aac35480490016)) (q (w 0xdc01c83770056 0x1a6c2938529091e 0xebc32b83ab00a2 0x1da40a2401f8012) (w 0xf8433780b902e2 0x1aa41228419085e 0x1e6428381a90a8a 0x1eec0ce81ab09ba))))) (q (q (q (q (w 0xcb40c086630912 0x4f400d868f01de 0x123c019801f04ea 0xcf4028869b0a52) (w 0x195c1d483ab06e2 0x7c200fc009075e 0x4f435a87a30832 0x9d41d483ab06e2)) (q (w 0x7c1a8827501de 0x5ac1de401f8012 0x10dc117867900ba 0x1aa4005803d0cc6) (w 0xe41bb802b0d56 0xebc32b801f006e 0x14a424780090756 0x26028869b0a4e))) (q (q (w 0x1abc356803703ed 0x243508495092e 0x87408485e48013 0x5940d082bb057a) (w 0x11540608227012a 0x18fc2bc858d0b76 0x18d439386370d82 0x6a413485170a56)) (q (w 0x19e432985050d5a 0x151c30880270ac6 0x14dc17380090066 0x6740b6401f827a) (w 0xfc2d081bd047a 0x14ec13f84b10c8a 0x58c25b86a110de 0x88423082f90606)))) (q (q (q (w 0x1ab416880c503fe 0x14dc25a84bd098a 0x1b0437d82690a2e 0x16ec08386790c6e) (w 0x1c40e8827d012e 0x18fc2bc87590312 0x6a4078803303ba 0x19bc07680908057)) (q (w 0xeac1d48371085e 0x12c40be84eb0cae 0x1ab418182210d42 0x151420f83c30a0a) (w 0x1d6413e81890056 0x9a428b809700e2 0x19e431b86fb0af2 0x77431f85bb020e))) (q (q (w 0x12640d480f10066 0x7e004801f0d6a 0x25c019825f0785 0xaba015c6370df6) (w 0x1c1c2a286ad096a 0x18dc360802b083e 0xcc2a381dd0036 0x21a015c26f01e2)) (q (w 0x7fc3c78023083e 0x15e437d87270a8a 0x18dc31a84c30b1a 0x1ab443583710c7e) (w 0x144c32a84450996 0x16f43d4876b0a0a 0xac35a80270ac6 0x4f429b82e70066)))))) (q (q (q (q (q (w 0x141c354826f0d1e 0x1072011c009003e 0x1ad400d851104be 0x1aa4011827d08be) (w 0x7c34780090a0e 0x6dc0eb401f8352 0xbd42e3825d035e 0x8e09e80e30442)) (q (w 0xb14141833907c1 0x9740d681af0ab2 0xa94262811f0712 0x38c11082f50b8e) (w 0xcf417387230046 0x6e316813d0036 0x8e00f873b0cc5 0x1aa40aa83fb1051))) (q (q (w 0x1d0c044809d0272 0x15e42cb8013055a 0x214c31f85bb038a 0x14cc08d402b8066) (w 0x1abc0a882890b42 0x6240c581bb093e 0x32c2b5856f0056 0x5b40ae8143033a)) (q (w 0xbf40b185cb015e 0x8c33780990442 0x15e439385050d5a 0x18dc31a863b0b76) (w 0x4c11388530c7e 0xcc2a3801b0d1e 0x198c003813d0012 0x464337401b803e)))) (q (q (q (w 0x439d80cb076a 0x18d42dd87270342 0x89c42980610c7e 0x11540fa868f0026) (w 0x194c33c86ad0d52 0x158c30885050a0e 0xcc00d86b5004e 0x4f429b82e70012)) (q (w 0x600f8663000e 0x18fc2bc821f0931 0x1c019801310a6 0x6e153866f04fa) (w 0x1a3c16581a71159 0x409e87990036 0x6004801f0cc6 0x944027819d0a99))) (q (q (w 0x1c11380b901b2 0x22c021809a8037 0xfec42a8295003f 0xd8c14a402381b6) (w 0x1aa404e81410cde 0x8cc0c4801b0046 0x18fc2dd85790206 0xcc009822710a6)) (q (w 0x9f406d86af0a26 0xd43474013800e 0x215414a40138026 0x19e40b2801b8cde) (w 0x16343cb80b901d6 0xcc137886b0c7e 0x198c06d86af0a26 0x6a011c0290026))))) (q (q (q (q (w 0x18fc2bc803b08fe 0x8c34782690a56 0x1acc01980130cc6 0x4e06d86af0a26) (w 0x12c414581f90379 0x1a84042803f0fd2 0x5ec05587af0576 0xbe432b81630eb6)) (q (w 0x8840ce81ef044a 0x2540a2800f0562 0x19bc2c685bb0a26 0x214c31f857900ce) (w 0x3e11382650066 0x3c06086110cf1 0x198a00dc0db0d5e 0xfec00f40238652))) (q (q (w 0x8c33784490d52 0x18fc2bc80db0172 0x7e331803310a6 0x7c0a182b10e11) (w 0x214c31f85bb0036 0x2f4055401b8066 0xb240b186790242 0x88417a83cf05aa)) (q (w 0x1e00386630066 0x7d4347401b8036 0x4e35980130036 0x1a3c064800f000d) (w 0x198c06d86af03ea 0xa6424840078016 0xa7c337847f02f2 0x1a8428582210962)))) (q (q (q (w 0x18fc20b85790646 0x144c01982690a56 0x3435480db0d5e 0x1acc003800b0cc6) (w 0x6240e686a0801b 0xf3401f82330646 0x10dc05c810b0da2 0x9bc11087cb0f22)) (q (w 0x18d4362863f0af2 0x36c357851310d6 0x3e00586630066 0xa8c337877f09e1) (w 0x8440b18029001e 0x36c35785130066 0x1c13e800b0cc6 0x4c355800d0d1e))) (q (q (w 0x413a80090d66 0x1e24f802c8003 0x111411884650aa9 0x19bc2de81fb06e2) (w 0x49c096860c801b 0x1a82007c445085e 0x18a41d584bb0586 0xa6c08180770ad2)) (q (w 0x130c21986a904fa 0x3c1b883730a0e 0x1a3c11381a1020a 0x16ec2de866f001a) (w 0x18dc360863f0af2 0x144c29586350e4e 0x115434d826d0066 0x1acc09e80070d5e)))))))) (q (q (q (q (q (q (w 0x3e09d8498801b 0x1e240b784770345 0x81c11187c50dba 0x166c2a284eb0996) (w 0x1c9c28984c30756 0xbaa009c4b10c6a 0x5a4158866302ce 0x111433c85550b4e)) (q (w 0x107c00983710496 0x8a414882530d42 0x228c04e83030456 0x3c34781ff0b0e) (w 0x16f4356800d050a 0x16342e285070d52 0x18dc37d863f0af2 0x144c29586350e4e))) (q (q (w 0x1acc09e80070d5e 0x141434d826d0066 0x1acc35a81a90d66 0x434d85610abe) (w 0x2c35540018012 0xc3408040078cc6 0x12fc19085de8013 0x175c05d80ff0686)) (q (w 0x1484184400b8b12 0x3ec05c83e0801b 0x1cc02a81bd007e 0x4435780330d42) (w 0x16c42c5866304d6 0x1e2007c24503c6 0x940d9800f00ae 0x12bc008817700c6)))) (q (q (q (w 0x1b2007c68f042e 0x1a8405c83fd05da 0x195c0998173002a 0x78c2d8858b001e) (w 0x1f3c10b87b10d1e 0xcc143844d01e6 0x12bc331826b048a 0x9740ce8478801f)) (q (w 0xe9c1c680b9071e 0x187c00580f9087a 0x71c24983030b12 0x1ab41fe84550d42) (w 0x3434784ff0a5a 0x1ad400786790262 0x109421084af051e 0x4435780330d66))) (q (q (w 0x13f4331826b048a 0x562005c05f01aa 0x2c06a866f0852 0x4d40a3400b8d62) (w 0x16c00c8017000a 0xa8c0eb81ad0386 0x53c332825d0396 0x71c2db40058442)) (q (w 0x363478263020e 0x19bc1398679000a 0x1aa435986ad0852 0x12bc27f86630d5e) (w 0xf5c27e869b026e 0x213c1f183f907fa 0x151c008800b083e 0x3fc0e38588800b))))) (q (q (q (q (w 0x175c1a280f6801f 0x69c1cb40138b12 0x12d40dd84e309d6 0x1b040ab82c30312) (w 0x58c32b80450026 0x12bc11085fb029e 0xc0c00886af0926 0x3409b84ff0d5a)) (q (w 0x10a433782730cf2 0x1abc35986ad048a 0x4dc27f86a90cc6 0x213c1f184fd0d36) (w 0x4400580050a02 0xa7c0fa40058a8e 0x3627f84af0442 0x1042f9814d00f5))) (q (q (w 0x54c33c86450ad6 0x184418f83690c66 0x175c30f81a10aca 0x240e385b70b12) (w 0x1a3c11382630a42 0x11542498303001a 0x13fc42886ad0d42 0x10a421084250cde)) (q (w 0x1acc28086a9012e 0x198c35786b509fa 0x44002869b003a 0x1ac2002c6b10016) (w 0x2052002c00500be 0x2601986a9048a 0x12d40dd81491109 0x185c1b282c30312)))) (q (q (q (w 0x2424983030bde 0x140435686af0d52 0x12bc0088221026e 0x1ac400284ff0d36) (w 0x6ec01781c28017 0x2422a84930062 0x1abc3548855101a 0x213c09b84ff0d5a)) (q (w 0x12bc28080110442 0x1ac4002800b0d36 0x13f416b86b28017 0x3a006c00b0d62) (w 0x1ec40e18131007e 0x195c34781890446 0x15e40b9883d0476 0x94c00485890be6))) (q (q (w 0x1a843578033048a 0x1acc14386a90d5a 0x140413584af09fa 0x2c002801109fe) (w 0x214433186b1001a 0x16358805f0d62 0xae421b85550d69 0x32410984510562)) (q (w 0x44357851f0066 0x39437c40098042 0x1aaa005c6f901d2 0x103409b400d800a) (w 0x3c4002830a801f 0x140434c40138d62 0x4e3588013026e 0x1ac40788005001d)))))) (q (q (q (w 0x3e009869b0772 0xd6a009c0810d51 0x14c1b8833b0626 0x2c29a882f0006) (w 0x12bc008811105c2 0xb1c17480088007 0x11c14380970d1e 0x26358800d001e)) (q (w 0x4c00782930019 0x2600480128017 0x147c33c80c30601 0x1abc35686b50006) (w 0x3c40088005101e 0x25c1d8826b095e 0x4c023828707d2 0x2427f800f001a))) (q (w 0x4c2006c00b0d62 0x12bc40786b50006 0x14004800d0016 0x1c00786b101e2) (w 0xe2c98001000a 0x180010d61 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h20 h48 h64 h81 h92 h112 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u84 := (R (R (R Z4025 u20 20) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2635148 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1166 85),Z2259,Z3745⟩,⟨(R (R Z455 u89 89) u105 105),Z1507,Z2639,(R (R Z4041 u48 48) u112 112)⟩,⟨Z592,Z1723,(R u122 (R u121 Z2975 121) 122),Z592⟩,⟨Z817,(R u101 Z1934 101),Z3375,Z817⟩⟩,⟨⟨Z88,(R u120 (R u84 Z1226 84) 120),Z2335,Z3789⟩,⟨Z486,Z1539,Z2681,(R (R Z4105 u48 48) u112 112)⟩,⟨(R Z644 u5 5),Z1771,(R u57 Z3014 57),(R Z644 u5 5)⟩,⟨Z956,(R u101 Z1999 101),Z3521,Z956⟩⟩,⟨⟨Z150,Z1341,Z2401,Z3866⟩,⟨Z518,Z1572,(R u120 Z2792 120),Z518⟩,⟨Z696,Z1822,Z3178,Z696⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2141 u58 58),Z3602,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R Z270 u5 5),Z1395,(R Z2562 u58 58),Z3925⟩,⟨Z547,Z1598,(R (R u120 Z2906 120) u128 128),Z547⟩,⟨Z775,Z1870,(R u64 Z3277 64),Z775⟩,⟨(R u85 Z1111 85),(R (R Z2222 u105 105) u123 123),Z3666,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1171 85),Z2269,Z3756⟩,⟨Z465,Z1517,(R (R Z2644 u113 113) u123 123),Z4049⟩,⟨Z604,Z1729,(R u122 (R u121 Z2979 121) 122),Z604⟩,⟨Z883,(R u101 Z1940 101),Z3433,Z883⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2348,Z3813⟩,⟨Z496,Z1543,(R u120 (R u84 Z2686 84) 120),(R (R Z4115 u48 48) u112 112)⟩,⟨Z650,(R Z1788 u33 33),(R u64 Z3070 64),Z650⟩,⟨(R u84 Z968 84),(R u120 Z2043 120),Z3563,(R u84 Z968 84)⟩⟩,⟨⟨(R u84 Z173 84),Z1358,Z2424,Z3875⟩,⟨Z522,Z1583,(R Z2804 u117 117),Z522⟩,⟨Z723,Z1845,(R u64 Z3214 64),Z723⟩,⟨(R u85 Z1060 85),Z2188,Z3632,(R u85 Z1060 85)⟩⟩,⟨⟨Z331,Z1404,(R u122 Z2584 122),Z3944⟩,⟨Z555,(R u64 Z1616 64),(R (R u120 Z2910 120) u128 128),Z555⟩,⟨Z780,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3319,Z780⟩,⟨(R u21 Z1130 21),Z2227,Z3706,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1216,(R u37 Z2278 37),Z3773⟩,⟨Z472,Z1524,Z2649,Z4057⟩,⟨(R Z614 u92 92),Z1749,(R u57 Z3000 57),(R Z614 u92 92)⟩,⟨(R u84 Z921 84),(R u37 Z1969 37),Z3449,(R u84 Z921 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2373,Z3835⟩,⟨Z500,Z1553,(R u120 (R u84 Z2692 84) 120),(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z666 u69 69),Z1808,(R u57 Z3111 57),(R Z666 u69 69)⟩,⟨(R u84 Z972 84),(R u57 Z2067 57),Z3569,(R u84 Z972 84)⟩⟩,⟨⟨Z182,Z1365,(R Z2430 u112 112),Z3886⟩,⟨Z530,Z1587,(R u120 Z2838 120),Z530⟩,⟨Z734,Z1855,(R (R (R Z3258 u123 123) u125 125) u128 128),Z734⟩,⟨(R u21 Z1081 21),Z2194,Z3645,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1413,Z2598,Z3953⟩,⟨Z565,Z1640,(R u57 Z2923 57),Z565⟩,⟨Z788,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3327,Z788⟩,⟨(R u21 Z1141 21),Z2238,Z3713,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1222,(R u101 Z2304 101),Z3782⟩,⟨Z476,Z1532,(R u84 Z2677 84),Z4068⟩,⟨Z619,(R Z1761 u97 97),(R u57 Z3010 57),Z619⟩,⟨(R u84 Z925 84),(R u101 Z1995 101),Z3500,(R u84 Z925 84)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1313 u58 58),Z2394,Z3861⟩,⟨Z512,Z1560,Z2771,Z4147⟩,⟨Z677,(R Z1814 u97 97),(R u64 Z3160 64),Z677⟩,⟨(R (R u84 Z1036 84) u92 92),Z2117,Z3578,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2541,Z3918⟩,⟨Z542,Z1592,Z2849,Z542⟩,⟨Z751,Z1865,(R (R Z3263 u123 123) u125 125),Z751⟩,⟨(R u85 Z1104 85),Z2205,Z3658,(R u85 Z1104 85)⟩⟩,⟨⟨Z405,(R u85 Z1475 85),Z2617,(R (R Z3972 u48 48) u112 112)⟩,⟨Z588,(R Z1656 u128 128),(R u57 Z2928 57),Z588⟩,⟨Z806,(R u37 Z1913 37),Z3339,Z806⟩,⟨Z1154,Z2252,Z3721,Z1154⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),Z2263,Z3746⟩,⟨Z459,Z1511,(R (R Z2641 u113 113) u123 123),Z4042⟩,⟨Z596,Z1726,(R u122 (R u121 Z2976 121) 122),Z596⟩,⟨Z820,(R u101 Z1937 101),Z3408,Z820⟩⟩,⟨⟨(R u1 Z91 1),(R u120 (R u84 Z1227 84) 120),Z2336,Z3791⟩,⟨Z488,Z1540,(R u84 Z2682 84),Z4106⟩,⟨Z645,Z1773,(R u57 Z3015 57),Z645⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z2000 101),Z3522,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨Z156,Z1349,(R Z2406 u48 48),Z3868⟩,⟨Z519,Z1573,(R u120 Z2793 120),Z519⟩,⟨Z697,Z1839,(R Z3183 u58 58),Z697⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z2143 u58 58),Z3613,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z287,Z1397,(R Z2563 u58 58),(R (R Z3931 u48 48) u112 112)⟩,⟨Z548,Z1599,(R (R u120 Z2907 120) u128 128),Z548⟩,⟨Z777,(R u37 Z1873 37),(R u64 (R (R Z3288 u48 48) u56 56) 64),Z777⟩,⟨(R u85 Z1112 85),Z2223,Z3668,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1180,(R Z2270 u112 112),Z3757⟩,⟨Z466,Z1518,(R Z2645 u123 123),Z4050⟩,⟨Z609,Z1730,(R u122 (R u121 Z2980 121) 122),Z609⟩,⟨Z901,(R u101 Z1941 101),Z3437,Z901⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R Z2353 u48 48),Z3823⟩,⟨Z497,Z1546,(R u84 Z2688 84),(R (R Z4124 u48 48) u112 112)⟩,⟨Z651,Z1796,(R Z3076 u58 58),Z651⟩,⟨(R u84 Z969 84),(R u120 Z2049 120),Z3564,(R u84 Z969 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1362,Z2425,Z3876⟩,⟨Z524,Z1584,Z2806,Z524⟩,⟨Z724,Z1848,(R u64 Z3219 64),Z724⟩,⟨(R u85 Z1062 85),Z2191,Z3635,(R u85 Z1062 85)⟩⟩,⟨⟨Z343,Z1406,Z2586,Z3945⟩,⟨Z557,Z1627,(R (R u120 Z2911 120) u128 128),Z557⟩,⟨Z782,(R u101 Z1889 101),Z3321,Z782⟩,⟨(R u21 Z1131 21),Z2231,Z3707,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1217 120),(R u37 Z2284 37),Z3775⟩,⟨Z473,Z1527,Z2650,Z4058⟩,⟨(R Z615 u92 92),Z1751,(R u57 Z3001 57),(R Z615 u92 92)⟩,⟨(R u84 Z922 84),(R u37 Z1972 37),Z3456,(R u84 Z922 84)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1310 u58 58),Z2375,Z3854⟩,⟨Z501,Z1554,(R u84 Z2693 84),(R (R Z4139 u48 48) u112 112)⟩,⟨(R Z668 u69 69),Z1810,(R u57 Z3118 57),(R Z668 u69 69)⟩,⟨(R Z988 u81 81),(R u57 Z2070 57),Z3570,(R Z988 u81 81)⟩⟩,⟨⟨(R u84 Z183 84),Z1366,(R Z2432 u112 112),Z3888⟩,⟨Z531,Z1588,(R u120 Z2839 120),Z531⟩,⟨Z747,Z1857,(R (R (R Z3259 u123 123) u125 125) u128 128),Z747⟩,⟨(R u21 Z1085 21),Z2195,Z3651,(R u21 Z1085 21)⟩⟩,⟨⟨Z400,(R u21 Z1456 21),Z2607,Z3964⟩,⟨Z570,Z1646,(R u57 Z2924 57),Z570⟩,⟨Z794,Z1905,Z3328,Z794⟩,⟨(R u21 Z1142 21),Z2239,Z3715,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1223 120),(R u101 Z2317 101),Z3783⟩,⟨Z477,Z1536,(R u120 Z2678 120),(R (R Z4070 u48 48) u112 112)⟩,⟨Z621,(R Z1763 u97 97),(R u57 Z3011 57),Z621⟩,⟨(R Z934 u81 81),(R u101 Z1996 101),Z3501,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1314 u58 58),Z2395,Z3862⟩,⟨Z513,Z1565,(R (R Z2777 u53 53) u56 56),Z4153⟩,⟨Z681,(R Z1817 u97 97),Z3168,Z681⟩,⟨(R (R u84 Z1037 84) u92 92),Z2135,Z3579,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨Z189,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2545,Z3919⟩,⟨Z544,Z1595,(R Z2858 u117 117),Z544⟩,⟨Z757,Z1867,(R u64 Z3265 64),Z757⟩,⟨(R u85 Z1107 85),(R (R Z2217 u105 105) u123 123),Z3661,(R u85 Z1107 85)⟩⟩,⟨⟨Z429,(R (R Z1496 u89 89) u125 125),Z2618,Z3973⟩,⟨Z589,(R (R Z1657 u92 92) u128 128),(R (R u57 Z2929 57) u58 58),Z589⟩,⟨Z809,(R u37 Z1915 37),Z3341,Z809⟩,⟨(R u85 Z1156 85),Z2253,Z3722,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),Z2264,Z3749⟩,⟨Z462,Z1512,(R (R Z2642 u113 113) u123 123),Z4043⟩,⟨Z598,Z1727,(R u122 (R u121 Z2977 121) 122),Z598⟩,⟨(R Z825 u112 112),(R u101 Z1938 101),Z3410,(R Z825 u112 112)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1228 120),Z2346,Z3792⟩,⟨Z489,Z1541,(R u84 Z2683 84),Z4107⟩,⟨Z647,Z1782,Z3052,Z647⟩,⟨(R (R Z959 u17 17) u20 20),Z2011,Z3524,(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨Z159,Z1352,Z2420,Z3872⟩,⟨Z520,Z1580,(R u120 Z2794 120),Z520⟩,⟨Z720,Z1842,(R (R Z3208 u125 125) u128 128),Z720⟩,⟨(R u21 Z1050 21),(R Z2165 u105 105),Z3619,(R u21 Z1050 21)⟩⟩,⟨⟨Z305,Z1398,(R Z2565 u58 58),Z3938⟩,⟨Z550,Z1600,(R u120 Z2908 120),Z550⟩,⟨Z778,(R u37 Z1875 37),Z3317,Z778⟩,⟨Z1128,Z2225,Z3670,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z1213 84),(R Z2271 u112 112),Z3763⟩,⟨Z469,Z1519,(R (R Z2646 u113 113) u123 123),Z4053⟩,⟨(R Z612 u92 92),Z1732,(R u122 (R u121 Z2981 121) 122),(R Z612 u92 92)⟩,⟨Z903,(R u37 Z1959 37),Z3439,Z903⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1248 57),Z2362,Z3830⟩,⟨Z498,Z1550,(R u120 Z2690 120),(R (R Z4133 u48 48) u112 112)⟩,⟨Z654,Z1799,(R (R (R Z3103 u92 92) u123 123) u128 128),Z654⟩,⟨(R u84 Z970 84),Z2050,Z3566,(R u84 Z970 84)⟩⟩,⟨⟨(R u84 Z177 84),Z1363,Z2427,Z3881⟩,⟨Z525,Z1585,Z2824,Z525⟩,⟨Z725,Z1851,(R u64 Z3221 64),Z725⟩,⟨(R u85 Z1066 85),Z2192,Z3637,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1407,(R Z2590 u113 113),Z3946⟩,⟨Z558,Z1634,(R u57 Z2921 57),Z558⟩,⟨Z783,(R u101 Z1891 101),Z3322,Z783⟩,⟨(R u21 Z1133 21),Z2233,Z3708,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1219 84),(R u37 Z2287 37),Z3776⟩,⟨Z474,Z1529,Z2655,Z4063⟩,⟨(R Z616 u92 92),Z1753,(R u57 Z3002 57),(R Z616 u92 92)⟩,⟨(R u84 Z923 84),(R u101 Z1985 101),Z3458,(R u84 Z923 84)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1311 u58 58),(R Z2377 u112 112),Z3858⟩,⟨Z502,Z1558,Z2753,(R (R Z4140 u48 48) u112 112)⟩,⟨(R Z670 u69 69),Z1811,(R Z3129 u53 53),(R Z670 u69 69)⟩,⟨(R u84 Z1018 84),(R u57 Z2074 57),Z3572,(R u84 Z1018 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1367,(R u57 Z2490 57),Z3891⟩,⟨Z532,Z1589,(R u120 Z2840 120),Z532⟩,⟨Z748,Z1859,(R (R (R Z3260 u123 123) u125 125) u128 128),Z748⟩,⟨(R u21 Z1086 21),Z2201,Z3652,(R u21 Z1086 21)⟩⟩,⟨⟨Z402,(R u21 Z1461 21),Z2615,Z3965⟩,⟨Z586,(R (R Z1654 u92 92) u128 128),(R u57 Z2926 57),Z586⟩,⟨Z804,(R u37 Z1907 37),Z3331,Z804⟩,⟨(R u21 Z1143 21),Z2243,Z3716,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1224 120),(R (R Z2325 u105 105) u125 125),Z3784⟩,⟨Z478,Z1537,(R u120 Z2679 120),Z4077⟩,⟨Z622,Z1765,(R u57 Z3012 57),Z622⟩,⟨Z936,(R u101 Z1997 101),Z3505,Z936⟩⟩,⟨⟨Z139,Z1331,Z2399,Z3863⟩,⟨Z515,Z1570,(R u120 Z2790 120),Z515⟩,⟨Z687,Z1818,(R u64 Z3172 64),Z687⟩,⟨(R u84 Z1038 84),(R Z2138 u58 58),Z3591,(R u84 Z1038 84)⟩⟩,⟨⟨Z261,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2551,Z3923⟩,⟨Z545,Z1596,(R u120 Z2888 120),Z545⟩,⟨Z771,Z1868,(R u64 Z3268 64),Z771⟩,⟨(R u85 Z1108 85),(R (R Z2219 u105 105) u123 123),Z3663,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1500,Z2619,Z4034⟩,⟨Z590,(R (R Z1658 u92 92) u128 128),(R u122 (R u121 Z2973 121) 122),Z590⟩,⟨Z811,(R u101 Z1932 101),Z3353,Z811⟩,⟨(R u85 Z1157 85),Z2257,Z3724,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),Z2265,Z3752⟩,⟨Z463,Z1513,(R Z2643 u113 113),Z4048⟩,⟨Z600,Z1728,(R u122 (R u121 Z2978 121) 122),Z600⟩,⟨(R Z827 u112 112),(R u101 Z1939 101),Z3432,(R Z827 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),Z2347,Z3810⟩,⟨Z492,Z1542,(R u120 Z2685 120),Z4111⟩,⟨Z648,Z1785,(R u64 Z3057 64),Z648⟩,⟨(R u84 Z967 84),(R (R Z2035 u48 48) u56 56),Z3540,(R u84 Z967 84)⟩⟩,⟨⟨(R Z164 u20 20),Z1355,Z2421,Z3874⟩,⟨Z521,Z1582,(R u120 Z2795 120),Z521⟩,⟨Z722,Z1844,Z3211,Z722⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3620,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z309,Z1401,(R Z2567 u58 58),Z3939⟩,⟨Z554,Z1606,(R (R u120 Z2909 120) u128 128),Z554⟩,⟨Z779,(R u37 Z1879 37),Z3318,Z779⟩,⟨Z1129,Z2226,Z3689,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 (R u84 Z1215 84) 120),(R Z2272 u112 112),Z3765⟩,⟨Z471,Z1521,Z2647,(R (R Z4056 u48 48) u112 112)⟩,⟨Z613,(R Z1735 u33 33),(R u122 (R u121 Z2982 121) 122),Z613⟩,⟨(R u84 Z920 84),(R u37 Z1961 37),Z3445,(R u84 Z920 84)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),Z2365,Z3833⟩,⟨Z499,Z1551,(R u120 (R u84 Z2691 84) 120),(R (R Z4134 u48 48) u112 112)⟩,⟨Z656,Z1800,(R u57 Z3106 57),Z656⟩,⟨(R u84 Z971 84),(R u120 Z2056 120),Z3568,(R u84 Z971 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1364,Z2428,Z3885⟩,⟨Z528,Z1586,(R u120 Z2837 120),Z528⟩,⟨Z727,Z1853,Z3237,Z727⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2193,Z3644,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z350 u69 69),Z1410,Z2594,(R (R Z3952 u48 48) u112 112)⟩,⟨Z560,Z1635,(R u57 Z2922 57),Z560⟩,⟨Z785,(R u101 Z1895 101),Z3325,Z785⟩,⟨(R u21 Z1140 21),Z2237,Z3712,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 (R u84 Z1221 84) 120),(R u37 Z2290 37),Z3780⟩,⟨Z475,Z1530,Z2661,Z4064⟩,⟨(R Z617 u92 92),Z1756,(R u57 Z3003 57),(R Z617 u92 92)⟩,⟨(R u84 Z924 84),(R u101 Z1987 101),Z3467,(R u84 Z924 84)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1312 u58 58),Z2382,Z3859⟩,⟨Z503,Z1559,Z2770,Z4141⟩,⟨Z671,(R Z1813 u97 97),Z3158,Z671⟩,⟨(R u84 Z1019 84),(R Z2086 u33 33),Z3574,(R u84 Z1019 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1388 u89 89) u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3909 u48 48) u112 112)⟩,⟨Z541,Z1591,(R u120 Z2841 120),Z541⟩,⟨Z749,Z1862,(R (R Z3261 u125 125) u128 128),Z749⟩,⟨(R u85 Z1103 85),Z2203,Z3653,(R u85 Z1103 85)⟩⟩,⟨⟨Z403,Z1470,Z2616,Z3966⟩,⟨Z587,(R (R Z1655 u92 92) u128 128),(R u57 Z2927 57),Z587⟩,⟨Z805,(R u37 Z1910 37),Z3337,Z805⟩,⟨(R u21 Z1144 21),Z2251,Z3718,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u84 Z1225 84),Z2329,Z3786⟩,⟨Z479,Z1538,(R u120 (R u84 Z2680 84) 120),Z4078⟩,⟨(R Z642 u5 5),Z1770,(R u57 Z3013 57),(R Z642 u5 5)⟩,⟨Z954,(R u101 Z1998 101),Z3519,Z954⟩⟩,⟨⟨Z141,(R (R Z1335 u89 89) u92 92),Z2400,Z3864⟩,⟨Z516,Z1571,(R u120 Z2791 120),Z516⟩,⟨Z694,Z1820,(R u64 Z3174 64),Z694⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2140 u58 58),Z3598,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨Z262,(R (R Z1393 u89 89) u123 123),Z2557,Z3924⟩,⟨Z546,Z1597,(R u120 Z2895 120),Z546⟩,⟨Z773,Z1869,(R u64 Z3271 64),Z773⟩,⟨(R u85 Z1109 85),(R (R Z2220 u105 105) u123 123),Z3665,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1506,Z2630,Z4035⟩,⟨Z591,Z1712,(R u122 (R u121 Z2974 121) 122),Z591⟩,⟨Z815,(R u101 Z1933 101),Z3359,Z815⟩,⟨(R u85 Z1159 85),Z2258,Z3742,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
