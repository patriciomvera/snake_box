import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2289695 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11216124826914795126800) (lf 140202699514015) (lf 141838207991812)) (node (lf 82209907429036952849072140) (lf 69823350956087) (lf 141303419314353) (lf 82209907429036952849072140)) (node (lf 87971199107220) (lf 13356277897) (lf 3375385) (lf 87971199107220)) (node (lf 123708011454623) (lf 1810629) (lf 3457383) (lf 123708011454623))) (node (node (lf 1105927) (lf 417811) (lf 7315431461) (lf 1105927)) (node (lf 1677893637) (lf 140200686117047) (lf 8523800631) (lf 1677893637)) (node (lf 981886983818403986) (lf 1679437) (lf 3424565) (lf 981886983818403986)) (node (lf 303109) (lf 6241869907) (lf 3416479) (lf 303109))) (node (node (lf 1188959098322862084) (lf 12752183462) (lf 1908967) (lf 1188959098322862084)) (node (lf 30238650343447) (lf 11806208975238779568160) (lf 14093884496544902398014) (lf 30238650343447)) (node (lf 8191075032088930599054) (lf 7449747535) (lf 3547567) (lf 8191075032088930599054)) (node (lf 1044931881714614408) (lf 15101304989) (lf 1294366) (lf 1044931881714614408))) (node (node (lf 15944059559941) (lf 4362575917) (lf 69826572574767) (lf 15944059559941)) (node (lf 118208171548823) (lf 13758931077) (lf 3162371) (lf 118208171548823)) (node (lf 35736342732817) (lf 12396716465226540220432) (lf 3359067) (lf 35736342732817)) (node (lf 11611185293) (lf 69825364418591) (lf 11611185293) (lf 11611185293)))) (node (node (node (lf 9798992004) (lf 106114751783057) (lf 6510338141) (lf 9798992004)) (node (lf 7674638247921714299016) (lf 34638576148511) (lf 9445818464106941382832) (lf 7674638247921714299016)) (node (lf 1269787) (lf 114362498449544) (lf 3293467) (lf 1269787)) (node (lf 106113677893777) (lf 6376054867) (lf 3408241) (lf 106113677893777))) (node (node (lf 4765048839) (lf 3825623077) (lf 108203214782563847118798918) (lf 4765048839)) (node (lf 10268876947) (lf 105015911309471) (lf 1040507) (lf 10268876947)) (node (lf 85837127663781805736230924) (lf 6241755205) (lf 3359031) (lf 85837127663781805736230924)) (node (lf 56628540203047) (lf 122060556427418) (lf 3539325) (lf 56628540203047))) (node (node (lf 10268778631) (lf 4362543159) (lf 7584194637) (lf 10268778631)) (node (lf 47832447000599) (lf 141300197744817) (lf 140203773386943) (lf 47832447000599)) (node (lf 1318945) (lf 16040730831) (lf 3211591) (lf 1318945)) (node (lf 163831125229612) (lf 53332690034775) (lf 1753174) (lf 163831125229612))) (node (node (lf 112709673787525) (lf 4362575901) (lf 132507192058063) (lf 112709673787525)) (node (lf 100615985488019) (lf 56630687883271) (lf 3293443) (lf 100615985488019)) (node (lf 53328528744465) (lf 132506252353743) (lf 3408225) (lf 53328528744465)) (node (lf 3288719399) (lf 123710025162959) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 16174686381) (lf 12986944728738600452128) (lf 10000343173)) (node (lf 82814444134824463330082835) (lf 69823216672799) (lf 1007715) (lf 82814444134824463330082835)) (node (lf 10404224882845128286226) (lf 647245) (lf 3162411) (lf 10404224882845128286226)) (node (lf 123705863905425) (lf 122060220711062) (lf 3359091) (lf 123705863905425))) (node (node (lf 11208351879) (lf 1387139474911428628) (lf 130857454854310) (lf 11208351879)) (node (lf 10268876933) (lf 140200551833775) (lf 8523833403) (lf 10268876933)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3522871) (lf 8117414157133615939732)) (node (lf 12282290311) (lf 6510321741) (lf 3441023) (lf 12282290311))) (node (node (lf 9731907717) (lf 4228358203) (lf 132507057627309) (lf 9731907717)) (node (lf 30238650327047) (lf 1153027620231151776) (lf 1153061708313116862) (lf 30238650327047)) (node (lf 53328528793629) (lf 13893165199) (lf 3195211) (lf 53328528793629)) (node (lf 12483674284) (lf 69825498701911) (lf 2080894) (lf 12483674284))) (node (node (lf 918828892453707908) (lf 106115557073053) (lf 1144046262788145326) (lf 918828892453707908)) (node (lf 118209782210711) (lf 15503843527) (lf 3514795) (lf 118209782210711)) (node (lf 88521357631633) (lf 132506252353741) (lf 3539297) (lf 88521357631633)) (node (lf 7449468967) (lf 123710025097375) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 13221601413) (lf 16174817457) (lf 1153045214564941984) (lf 13221601413)) (node (lf 1220629) (lf 106115691405495) (lf 679987) (lf 1220629)) (node (lf 120407194837147) (lf 1695949) (lf 3326251) (lf 120407194837147)) (node (lf 8264866511433774596240) (lf 122060220711062) (lf 3187075) (lf 8264866511433774596240))) (node (node (lf 13356032135) (lf 93696104730989123407855654) (lf 1908841) (lf 13356032135)) (node (lf 17044108140563) (lf 9371806279240076607646) (lf 208914457788476) (lf 17044108140563)) (node (lf 52228882882575) (lf 15906480269) (lf 3408193) (lf 52228882882575)) (node (lf 127005875298439) (lf 15101305051) (lf 1245208) (lf 127005875298439))) (node (node (lf 10268844169) (lf 12819325083) (lf 69826572574823) (lf 10268844169)) (node (lf 100615582834835) (lf 178125984538628) (lf 141304358772929) (lf 100615582834835)) (node (lf 53330676293663) (lf 62128917192783) (lf 3178833) (lf 53330676293663)) (node (lf 7315234853) (lf 69825498701855) (lf 7315234853) (lf 7315234853))) (node (node (lf 113810124955783) (lf 35738356244511) (lf 13577312605488510992432) (lf 113810124955783)) (node (lf 7896026205551422750854) (lf 15503777927) (lf 3227913) (lf 7896026205551422750854)) (node (lf 106113677910169) (lf 16174948497) (lf 3539301) (lf 106113677910169)) (node (lf 1450033) (lf 140202699612319) (lf 1450033) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 12953460911) (lf 9371954918371161129118) (lf 1106053)) (node (lf 82209907429036952849072136) (lf 35738356146207) (lf 9445818464107210014928) (lf 82209907429036952849072136)) (node (lf 84122707067016) (lf 15638077637) (lf 3408153) (lf 84122707067016)) (node (lf 88521223381137) (lf 14832672917) (lf 3539303) (lf 88521223381137))) (node (node (lf 2617319431) (lf 3959873587) (lf 1603340847951921220) (lf 2617319431)) (node (lf 1946329093) (lf 106115691307167) (lf 7986798679) (lf 1946329093)) (node (lf 1286173) (lf 5436448837) (lf 3473717) (lf 1286173)) (node (lf 11611185285) (lf 104576584825608357357961242) (lf 3441021) (lf 11611185285))) (node (node (lf 9731907719) (lf 12752183446) (lf 1974505) (lf 9731907719)) (node (lf 47830836387863) (lf 11806208975238779502624) (lf 14093884496544365527102) (lf 47830836387863)) (node (lf 8191210140627843104918) (lf 7449862223) (lf 3178821) (lf 8191210140627843104918)) (node (lf 127554490237064) (lf 14832738461) (lf 1490998) (lf 127554490237064))) (node (node (lf 24740957921293) (lf 4362575901) (lf 69826438291535) (lf 24740957921293)) (node (lf 100615582834823) (lf 1630279) (lf 3187075) (lf 100615582834823)) (node (lf 53328528777233) (lf 15101206735) (lf 3178845) (lf 53328528777233)) (node (lf 15906218149) (lf 123710025195735) (lf 15906218149) (lf 15906218149)))) (node (node (node (lf 872488965) (lf 132504104607919) (lf 53332690051153) (lf 872488965)) (node (lf 7674638256168252850312) (lf 69823216705591) (lf 9445818463007429755056) (lf 7674638256168252850312)) (node (lf 17044376608787) (lf 127556637982856) (lf 3490077) (lf 17044376608787)) (node (lf 123705863938193) (lf 6376054807) (lf 3457393) (lf 123705863938193))) (node (node (lf 10134560903) (lf 4094058533) (lf 108203214782563847118798886) (lf 10134560903)) (node (lf 10537312403) (lf 140200551866551) (lf 1007707) (lf 10537312403)) (node (lf 121506572181645) (lf 5167947789) (lf 3408183) (lf 121506572181645)) (node (lf 56628540137479) (lf 1810525) (lf 3359103) (lf 56628540137479))) (node (node (lf 1122439) (lf 3825655833) (lf 7584194605) (lf 1122439)) (node (lf 30238650327059) (lf 141300197744801) (lf 140754603065566) (lf 30238650327059)) (node (lf 18144022470681) (lf 14027448463) (lf 3227975) (lf 18144022470681)) (node (lf 1433773) (lf 69825498701915) (lf 1835104) (lf 1433773))) (node (node (lf 112710479126669) (lf 499757) (lf 140203907735759) (lf 112710479126669)) (node (lf 118208171532435) (lf 1468220762757849094) (lf 3326211) (lf 118208171532435)) (node (lf 53330676293657) (lf 15101206733) (lf 3473761) (lf 53330676293657)) (node (lf 4228259887) (lf 140202833862871) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 106114751766673) (lf 141302345474209) (lf 11074084997)) (node (lf 10134659219) (lf 69823216607263) (lf 1007699) (lf 10134659219)) (node (lf 10404369013426501148690) (lf 745549) (lf 3244331) (lf 10404369013426501148690)) (node (lf 123708011454617) (lf 14899929238) (lf 3391859) (lf 123708011454617))) (node (node (lf 13355835527) (lf 1387141673934684180) (lf 1071984270166769830) (lf 13355835527)) (node (lf 10537312389) (lf 140200551833759) (lf 208915397443676) (lf 10537312389)) (node (lf 8117414157133615939724) (lf 14832738501) (lf 3277119) (lf 8117414157133615939724)) (node (lf 15503646887) (lf 6510321693) (lf 3473791) (lf 15503646887))) (node (node (lf 10268778629) (lf 4094124083) (lf 16108069036) (lf 10268778629)) (node (lf 47832447049751) (lf 1153027620231053472) (lf 140203706269886) (lf 47832447049751)) (node (lf 35736342749209) (lf 16040845519) (lf 3244363) (lf 35736342749209)) (node (lf 3288703013) (lf 53332690001951) (lf 3288703013) (lf 3288703013))) (node (node (lf 87420906365063) (lf 103916332482716) (lf 1144045712428351662) (lf 87420906365063)) (node (lf 118209782145159) (lf 13893165191) (lf 3547567) (lf 118209782145159)) (node (lf 106113677910173) (lf 132505178579089) (lf 3391845) (lf 106113677910173)) (node (lf 7449600047) (lf 140202833862815) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 11074183301) (lf 16174686353) (lf 1153045214564843680) (lf 11074183301)) (node (lf 1677893651) (lf 140200686117051) (lf 13651140118577370775602) (lf 1677893651)) (node (lf 120407060603027) (lf 1794253) (lf 3178801) (lf 120407060603027)) (node (lf 8265006124671624773776) (lf 6510272537) (lf 3219847) (lf 8265006124671624773776))) (node (node (lf 1122313) (lf 93696104730989123407855638) (lf 7584161895) (lf 1122313)) (node (lf 30238247673875) (lf 1581121) (lf 2089087) (lf 30238247673875)) (node (lf 88521357615255) (lf 8707854109071898083468) (lf 3473729) (lf 88521357615255)) (node (lf 1035927981531652230) (lf 123709890977949) (lf 1277980) (lf 1035927981531652230))) (node (node (lf 1187977) (lf 1548349) (lf 62129856897103) (lf 1187977)) (node (lf 118207768879251) (lf 1679557) (lf 141303419248833) (lf 118207768879251)) (node (lf 18143888220177) (lf 53331750412305) (lf 3359063) (lf 18143888220177)) (node (lf 11879686285) (lf 69825364451415) (lf 11879686285) (lf 11879686285))) (node (node (lf 927837191354310790) (lf 69823350956091) (lf 13577312605488510795824) (lf 927837191354310790)) (node (lf 1253401) (lf 127008023109831) (lf 3457297) (lf 1253401)) (node (lf 123705863954585) (lf 132506252353681) (lf 3359079) (lf 123705863954585)) (node (lf 35737416605713) (lf 140202699579599) (lf 35737416605713) (lf 35737416605713))))) (node (node (node (node (lf 1204357) (lf 11879702673) (lf 9371950412022486253726) (lf 1204357)) (node (lf 6493974569610265067656) (lf 69823350956079) (lf 9445818464107210014896) (lf 6493974569610265067656)) (node (lf 87971199107208) (lf 14027366537) (lf 3490073) (lf 87971199107208)) (node (lf 106113677893785) (lf 14765555860) (lf 3285391) (lf 106113677893785))) (node (node (lf 4764803079) (lf 3691405331) (lf 1603340847951921188) (lf 4764803079)) (node (lf 10182728842672787832836) (lf 140200686117039) (lf 7986798647) (lf 10182728842672787832836)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3506485) (lf 85837127663781805736280084)) (node (lf 11544076420) (lf 14967087323) (lf 3473789) (lf 11544076420))) (node (node (lf 9731907719) (lf 12282282134) (lf 1941613) (lf 9731907719)) (node (lf 30238247673863) (lf 11806208975238511067168) (lf 14093884494345342271550) (lf 30238247673863)) (node (lf 8191210140627843104910) (lf 14027448519) (lf 3293509) (lf 8191210140627843104910)) (node (lf 127555161342088) (lf 1008927827197264028) (lf 123158187999296) (lf 127555161342088))) (node (node (lf 42333143965709) (lf 532541) (lf 69826438291503) (lf 42333143965709)) (node (lf 118207768879239) (lf 56630687948871) (lf 3227907) (lf 118207768879239)) (node (lf 53330676293661) (lf 16174948559) (lf 3342685) (lf 53330676293661)) (node (lf 15906349229) (lf 140202833862875) (lf 15906349229) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 12953460909) (lf 6510321745) (lf 2483200005)) (node (lf 7674638256168252833928) (lf 34638307647519) (lf 1007735) (lf 7674638256168252833928)) (node (lf 32437673631771) (lf 127557309087880) (lf 3522845) (lf 32437673631771)) (node (lf 123708011454621) (lf 103367511432038389123694614) (lf 3482023) (lf 123708011454621))) (node (node (lf 13355786375) (lf 1387141674337452068) (lf 108203214755541699262988326) (lf 13355786375)) (node (lf 86321931657349) (lf 140200551866527) (lf 1007675) (lf 86321931657349)) (node (lf 6936696433977169445004) (lf 14027432133) (lf 3424567) (lf 6936696433977169445004)) (node (lf 1324087980348203014) (lf 6510321755) (lf 3383707) (lf 1324087980348203014))) (node (node (lf 84122371432581) (lf 35737953558553) (lf 893005) (lf 84122371432581)) (node (lf 47830836371475) (lf 869299194305052832) (lf 140754603065534) (lf 47830836371475)) (node (lf 18144022470673) (lf 14966972615) (lf 3293511) (lf 18144022470673)) (node (lf 1532077) (lf 53332690034719) (lf 1884262) (lf 1532077))) (node (node (lf 112711552868493) (lf 499741) (lf 140203773452495) (lf 112711552868493)) (node (lf 118209782145171) (lf 1468229558850871302) (lf 3350935) (lf 118209782145171)) (node (lf 53330676293649) (lf 16174948557) (lf 3490145) (lf 53330676293649)) (node (lf 7449485359) (lf 123710025162911) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 13221568645) (lf 132504104607917) (lf 1153045214564942032) (lf 13221568645)) (node (lf 10403111059) (lf 96111964126363120197550110) (lf 1007667) (lf 10403111059)) (node (lf 87421711769747) (lf 745551) (lf 3260715) (lf 87421711769747)) (node (lf 123708011454609) (lf 14430027926) (lf 3252619) (lf 123708011454609))) (node (node (lf 11208417415) (lf 1387141674337337364) (lf 127558852591782) (lf 11208417415)) (node (lf 702645114753925252) (lf 140200551768223) (lf 208915397443644) (lf 702645114753925252)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 3309887) (lf 8117414157133615890572)) (node (lf 15503515783) (lf 6241755165) (lf 3539327) (lf 15503515783))) (node (node (lf 1122437) (lf 4228341787) (lf 15906472108) (lf 1122437)) (node (lf 47832446984199) (lf 1153027620096835744) (lf 141304358904033) (lf 47832446984199)) (node (lf 53328528793625) (lf 16040714383) (lf 3293515) (lf 53328528793625)) (node (lf 4094042157) (lf 69825498701903) (lf 4094042157) (lf 4094042157))) (node (node (lf 96217938927759) (lf 1564735) (lf 1974385) (lf 96217938927759)) (node (lf 6715326495144419672198) (lf 15503909063) (lf 3383707) (lf 6715326495144419672198)) (node (lf 123705863954589) (lf 16175079633) (lf 3424613) (lf 123705863954589)) (node (lf 11745419407) (lf 140202699612375) (lf 11745419407) (lf 11745419407)))) (node (node (node (lf 13221666949) (lf 450611) (lf 1153045214430625952) (lf 13221666949)) (node (lf 1946329107) (lf 106115691372719) (lf 8523800679) (lf 1946329107)) (node (lf 120407194820755) (lf 1794255) (lf 3375413) (lf 120407194820755)) (node (lf 1351717) (lf 23086235672) (lf 3375485) (lf 1351717))) (node (node (lf 13745036271623) (lf 93696104703966975552176150) (lf 16175145191) (lf 13745036271623)) (node (lf 47830433718291) (lf 35738356260913) (lf 14093884496544902529118) (lf 47830433718291)) (node (lf 88521357582479) (lf 1695823) (lf 3506497) (lf 88521357582479)) (node (lf 96768164659336) (lf 14832853149) (lf 105563719991326) (lf 96768164659336))) (node (node (lf 1253513) (lf 4362575931) (lf 62129856897071) (lf 1253513)) (node (lf 87421443301511) (lf 13758931077) (lf 141304291786944) (lf 87421443301511)) (node (lf 35736342732825) (lf 62128917192781) (lf 3408215) (lf 35736342732825)) (node (lf 15906250925) (lf 69825364418639) (lf 15906250925) (lf 15906250925))) (node (node (lf 1187857) (lf 35738356211759) (lf 13577312604388730732592) (lf 1187857)) (node (lf 84626873552489231146975240) (lf 1035945575865442438) (lf 3490067) (lf 84626873552489231146975240)) (node (lf 106113677910161) (lf 6107619411) (lf 3408231) (lf 106113677910161)) (node (lf 62126769446957) (lf 122609976598687) (lf 62126769446957) (lf 62126769446957))))) (node (node (node (node (lf 1204359) (lf 16174686383) (lf 1843297) (lf 1204359)) (node (lf 7674566190327676371080) (lf 69823350956063) (lf 8892402629997261095088) (lf 7674566190327676371080)) (node (lf 87971199090824) (lf 127557309087940) (lf 3522841) (lf 87971199090824)) (node (lf 123705863938201) (lf 1761367) (lf 3375473) (lf 123705863938201))) (node (node (lf 2617434119) (lf 4094107699) (lf 1892455) (lf 2617434119)) (node (lf 86321931657363) (lf 140200686117023) (lf 7986667575) (lf 86321931657363)) (node (lf 85837127663781805736280076) (lf 5436448781) (lf 3522869) (lf 85837127663781805736280076)) (node (lf 1368103) (lf 14967070875) (lf 3506557) (lf 1368103))) (node (node (lf 10268778631) (lf 104465886920854) (lf 925805) (lf 10268778631)) (node (lf 47830433718279) (lf 11806208974138999439392) (lf 141304358887615) (lf 47830433718279)) (node (lf 8191210140627843072142) (lf 14966989007) (lf 3342661) (lf 8191210140627843072142)) (node (lf 127555161325704) (lf 1826911) (lf 1572928) (lf 127555161325704))) (node (node (lf 86321394720901) (lf 4362575917) (lf 140203907735783) (lf 86321394720901)) (node (lf 118209782161559) (lf 47834057990151) (lf 3252619) (lf 118209782161559)) (node (lf 35736342700049) (lf 14027448465) (lf 3318163) (lf 35736342700049)) (node (lf 15906218125) (lf 123710025195679) (lf 15906218125) (lf 15906218125)))) (node (node (node (lf 4630814725) (lf 11879686289) (lf 6510321697) (lf 4630814725)) (node (lf 1204243) (lf 69823216672815) (lf 974899) (lf 1204243)) (node (lf 50029859676187) (lf 127557309071496) (lf 3227943) (lf 50029859676187)) (node (lf 106113677861009) (lf 14899929286) (lf 3539313) (lf 106113677861009))) (node (node (lf 10134610055) (lf 1387141674337452052) (lf 130857454854342) (lf 10134610055)) (node (lf 10537345173) (lf 105015642808479) (lf 8523833435) (lf 10537345173)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3473719) (lf 8117288054694580748428)) (node (lf 12282355879) (lf 6241869853) (lf 3408255) (lf 12282355879))) (node (node (lf 9731907717) (lf 4362543129) (lf 892973) (lf 9731907717)) (node (lf 47832446984211) (lf 1153027620231151792) (lf 140754602934462) (lf 47832446984211)) (node (lf 35736342749213) (lf 16040714439) (lf 3162443) (lf 35736342749213)) (node (lf 1532079) (lf 53332690001999) (lf 1966192) (lf 1532079))) (node (node (lf 918828891648401540) (lf 106115557187741) (lf 1080995317645164718) (lf 918828891648401540)) (node (lf 118208171532423) (lf 14430101703) (lf 3416479) (lf 118208171532423)) (node (lf 88521357631641) (lf 14027432081) (lf 3514795) (lf 88521357631641)) (node (lf 4228243495) (lf 140202833862863) (lf 4228243495) (lf 4228243495)))) (node (node (node (lf 10000375941) (lf 12953460881) (lf 1013431976714698912) (lf 10000375941)) (node (lf 84672462880915) (lf 96114251522628260181950494) (lf 811059) (lf 84672462880915)) (node (lf 102815008792731) (lf 181425459019852) (lf 3309867) (lf 102815008792731)) (node (lf 7084274890716363292816) (lf 122060220711062) (lf 3449251) (lf 7084274890716363292816))) (node (node (lf 13355901063) (lf 1499191) (lf 1071984270166769830) (lf 13355901063)) (node (lf 1237015) (lf 9371810785588751483038) (lf 208915397312572) (lf 1237015)) (node (lf 1302559) (lf 14832738445) (lf 3375425) (lf 1302559)) (node (lf 127005875364007) (lf 12839366271999406604316) (lf 1179664) (lf 127005875364007))) (node (node (lf 10268844169) (lf 12819341499) (lf 1957999) (lf 10268844169)) (node (lf 87421443301523) (lf 1613893) (lf 141304358904001) (lf 87421443301523)) (node (lf 35736342749201) (lf 1712209) (lf 3342667) (lf 35736342749201)) (node (lf 3288702989) (lf 53332689936415) (lf 3288702989) (lf 3288702989))) (node (node (lf 113810124972175) (lf 35738356244535) (lf 13577312605488510992464) (lf 113810124972175)) (node (lf 7895918115861830975622) (lf 14430036103) (lf 3178761) (lf 7895918115861830975622)) (node (lf 88521357598865) (lf 15101206673) (lf 3457381) (lf 88521357598865)) (node (lf 16040452239) (lf 122610245099679) (lf 16040452239) (lf 16040452239)))) (node (node (node (lf 13221798021) (lf 483379) (lf 843875) (lf 13221798021)) (node (lf 1946361877) (lf 106115691372703) (lf 8523800663) (lf 1946361877)) (node (lf 837756402579759250) (lf 14631420108) (lf 3391797) (lf 837756402579759250)) (node (lf 368677) (lf 1794139) (lf 3391869) (lf 368677))) (node (node (lf 13745036271621) (lf 104465886920854) (lf 16175145191) (lf 13745036271621)) (node (lf 17044108140551) (lf 11806208975238779568176) (lf 14093884496544902529086) (lf 17044108140551)) (node (lf 122606218043535) (lf 5436465223) (lf 3522881) (lf 122606218043535)) (node (lf 127555161342116) (lf 15101305037) (lf 123155906297886) (lf 127555161342116))) (node (node (lf 1155085) (lf 499771) (lf 69826572574799) (lf 1155085)) (node (lf 100615985504407) (lf 1613957) (lf 141303352131776) (lf 100615985504407)) (node (lf 53328528777241) (lf 62128917192721) (lf 3293529) (lf 53328528777241)) (node (lf 12684992677) (lf 52232641437727) (lf 12684992677) (lf 12684992677))) (node (node (lf 26939175837705) (lf 35738356211743) (lf 141303419347177) (lf 26939175837705)) (node (lf 720660063086346376) (lf 14027382981) (lf 3178773) (lf 720660063086346376)) (node (lf 123705863954577) (lf 5839151123) (lf 3424615) (lf 123705863954577)) (node (lf 62126769446929) (lf 140202699579551) (lf 62126769446929) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174e0a7827f0581 0xa442eac4a90981 0x78409645d78942 0xa940e8412d83be) (w 0x16842b941e18536 0xe3a2b9c5890537 0x16b42ad45d987f6 0x14a62d685288bb7)) (q (w 0x167a2eec3d90bad 0x17862b485df8b42 0x8ea2f1c459097d 0xe4a2f2c0d3043a) (w 0x16b42d545e781c2 0x13042f5c59d0bd3 0x12a424f83e1096e 0x17be17783908bdb))) (q (q (w 0x12cc2f8c5df0b11 0x27c11745f388ee 0x126412782630beb 0x17e60bd81048bef) (w 0x10a22fdc1790209 0x6042e345fd883e 0x14e22ffc5cb0b82 0x5e42df46018b42)) (q (w 0x10522dfc1050326 0x164424d460386ea 0x136420c44f589ea 0x14862cb85208b23) (w 0x16f22dfc5bf0b89 0x4142df819302f6 0x16fe294851c8b7b 0x90a2e2c4670999)))) (q (q (q (w 0x15bc2b642b38566 0x1816300851e8adb 0x12f2303c2f50729 0x12a425f46098952) (w 0xe5e17b83968c17 0xa04260460d87fe 0x18462d685368c1f 0x14da309c5ad0b39)) (q (w 0x8340e846158a52 0x186616d83848c2f 0x161a30dc3750839 0x187e2bd861d8b5a) (w 0x1622278c4f10a15 0x159c2aa450b8b42 0x18860e483170a2e 0x1462311c2f70011))) (q (q (w 0x174228cc1c909da 0xffc2f34625893e 0xc2c196830c8bcf 0x18a62d0851e8c4f) (w 0xb6c1e180ab0709 0x18b615581d08c57 0x17ca317c6110b55 0x12a422384590876)) (q (w 0x18ce0c380fe8c63 0x72231ac5ad0af5 0xfcc20d45178a2e 0x18742d5463782f6) (w 0xe94199831e8b57 0xcce20d841d069a 0x4a230ec11b0751 0x185416046398766))))) (q (q (q (q (w 0x148629085a28c77 0xecc13684b7045e 0x165c2d1463d813e 0x190629084b68c7f) (w 0x1862321c3b3096d 0x16407f46458786 0x58e0b184108c8f 0x8e2324c0590209)) (q (w 0x192e25082810c76 0xb04300c6010b3d 0x193e05681068c9b 0x9b41d986410459) (w 0x16c42cb852c8ca3 0x144c2ca84e48a5b 0x167c25b46538002 0x874116465589de))) (q (q (w 0x196624884248caf 0x92432dc21d0471 0x13ae27684ea8cbb 0x12da276c4a9096d) (w 0x1814160465f8c9a 0x120a330c22f0c0b 0x1792331c48903ba 0x198c22a45e5894e)) (q (w 0x180425a44838906 0x199613282c70cc7 0x2283c4f30a0d 0x1152272c4e709ca) (w 0x139e24284890662 0x4ca298c4f30a61 0x13cc2934117822e 0x13ce32981c88267)))) (q (q (q (w 0x108a289c5130391 0x154c18b45278922 0x194e30084b88aa7 0xea22c5c58d0b15) (w 0x1302333c3f90232 0x13840004669892a 0x4540a144e189c6 0x156e308855a89c7)) (q (w 0x4c2308c63b0cb9 0x125425b466b822a 0x147c2cf866d845e 0x45404b44ef89de) (w 0x19b2337c0ab0a3f 0x21a336c5a70a4a 0x464098404d809a 0x19ce13f865c8ce3))) (q (q (w 0x12ca302c6050459 0x9ac25a4675888e 0x19c02646778896 0x19e602e8106809b) (w 0x105a2dfc5bf045d 0x574163467b87da 0xa1c260467d84d2 0x125c212467f87c2)) (q (w 0x122419884848d03 0x7d60fa807a8663 0x1882341c4590979 0x16c2086c10d021e) (w 0x73415b45b18b2e 0x18fc2ba42b78396 0x1a161f4838e8c7f 0xe52343c3e3071d)))))) (q (q (q (q (q (w 0x3b4004468981da 0xa841f584ce8d17 0x9bc13881d08d1b 0x1a3e1f984ce84df) (w 0x12d42bdc6130af5 0x184e20f84470856 0x1882238c34f08e1 0x184a232c46308ca)) (q (w 0x175a309c4a908b2 0xa74137469187c2 0x10a2349c2d305aa 0xdac20e44918922) (w 0x15d62cb85748d2b 0x16022bfc5b10afd 0xda420d45818b1a 0x16c6029864e8b2f))) (q (q (w 0x15da34bc4470969 0x4408045778b1a 0x6dc1204699820a 0x1a6e1508240836f) (w 0x2346c4d90d19 0x18c08644eb89d6 0x1a760a681250252 0x17020dcc1b90489)) (q (w 0xa1c2f6469f8bda 0xac6158862c8bdb 0xe4a316c41f0855 0x142c23c46a187d6) (w 0x150429f450b8b3e 0xdd421e830c8a7f 0x72c0e782728b3f 0x111c32982c28d47)))) (q (q (q (w 0x167e17c859e8587 0x133a33fc4a90cfd 0xab426746a584ea 0xc40fa42ad83a2) (w 0x7d6077860c8063 0x178a026c1830099 0x1284307460d893a 0x19fe24f867e8c1f)) (q (w 0x2309c43b0c25 0x13f4048400189d2 0x13a628881c88123 0xc5a0e4c5150391) (w 0x154418b44fd8a9e 0x14562aa83168a23 0xe8a18bc557062d 0x164c24d43a38ac2))) (q (q (w 0xe8e2d683a28937 0x13ea24dc5a10935 0x15bc28244fb8b1a 0x2462b780908a0b) (w 0x13a2286c5410a19 0x166427e44e98b32 0x14462cd851089fb 0x143a27cc59509f1)) (q (w 0x16542a5450f8b2a 0x7262c281c88a83 0x1512284c5670a11 0x159c2a645458ace) (w 0x15362b3855e8a97 0x1452000c5670001 0x127430945158ace 0x88410f84f28a9f))))) (q (q (q (q (w 0x38c06c80088aa3 0x155e0d984348aab 0x157e1f283ef063d 0xc322b0c2b10485) (w 0x15be1ba85678886 0x17922c2c0e30011 0xb4a2c6c21d0b7e 0x150c16c4593854a)) (q (w 0x84c10481d08b2b 0x2ee05d84e48427 0x16661ac835d062d 0x1c22cdc3f5063d) (w 0xbbc2ec4335866a 0xff41fb831e8b43 0x107c22c84288b5b 0x2ee06280ba8bb3))) (q (q (w 0x108a062c0ef072d 0x12a434b4397888e 0x1a9e1fe83908c27 0x22354c4ad096d) (w 0x1a2a077c0eb01de 0x7b425f468b81e6 0x13f42ac46ab83d6 0xbd41c7436186c2)) (q (w 0x1aa612e86a88ab3 0x1ab60f681e90c59 0x1222357c32305b1 0x107c21146b188ce) (w 0x149e29384b48d67 0xb0200fc01f0011 0x137a13cc25d04f2 0x1ad626784d308ce)))) (q (q (q (w 0x1ade17183c70721 0x10c235cc0c10479 0x22235dc43d08ce 0x14cc14b46bd80f6) (w 0x14ce3458392852f 0x1afe17b80f30729 0xc7c1b682db0611 0xe3c1ca83f50056)) (q (w 0x130a360c2f70b42 0xe42261c4c5091a 0x1332262c0ef0b5a 0x78626b821503c2) (w 0x108a266c5e90981 0xc8c259863f8c7e 0x4f40444323889a 0xdb418f413d811a))) (q (q (w 0x14b42ee46c386ca 0x193632684ec8bbb 0x14c42c146c58502 0xad615a84ce8b07) (w 0x197e1d982690cbd 0x154a331c6630581 0x17521e5c3d50796 0x141407e46c78bd2)) (q (w 0x1b2e177831e8d93 0x1b3629b85290475 0x12ca16ec2dd061d 0x194c16346cf8956) (w 0xe3a329c2670896 0xc321fec2ef07fa 0x5418346d1808a 0xac18446d3861a))))))) (q (q (q (q (q (q (w 0x1b5e23584828dab 0xb1236cc2e30619 0xa417546ad8d5a 0x9f40d482388053) (w 0x6ac11e4239894a 0x144c00080bb05d7 0xcfc21446db8a2e 0xfd41c7433f8682)) (q (w 0x119c21e842e8683 0x1b6e25286da8dbb 0x41a36fc2650969 0xd8c20d46e18162) (w 0x2a408046e387e2 0xcdc09580708dcb 0x21c04581db002e 0xcde1a682fc8257))) (q (q (w 0x4120f0c46703c1 0x178420846e78092 0x111c31f84b88bc3 0x39c1c9463f84ca) (w 0x12a432a85ae8dd3 0x19561d9826d0baa 0x130a375c0e70729 0x127c2ea46ed88b2)) (q (w 0x1a0e24e86828ddf 0x11da1cbc41f072d 0x16ae22c86830b56 0x12fa378c3750915) (w 0x10ec21246f38afe 0xb7c1c246f5883e 0xddc20b46f78166 0x10ba0c5c18b0df3)))) (q (q (q (w 0x134237dc46d05e2 0xbbc1ca46fd87de 0x191e0bb86468dff 0x13d627a851d045d) (w 0x304380c24b0475 0x1b341604703843a 0x183e254860e8d9b 0xe4a382c2910e05)) (q (w 0x11da01bc38f006e 0x183a211c4230ae6 0x924117457387a2 0x8741174707843a) (w 0x1c2e0a982c08e13 0xfc420b470d84fe 0x1c46314822e8e1f 0xd1e1a3834909a1))) (q (q (w 0x10de22082f5086d 0x1222389c2810475 0xbc4186471586ca 0x1c660b282c08e2f) (w 0x1c6e02980b10205 0x186238ec375061d 0x1c7e0588619877e 0x5600a801d0205)) (q (w 0x25a00ec31b0805 0x994160411b8236 0x14602883088807 0x135418c83690dad) (w 0x185e10186168daf 0xc3c1a7802d05f9 0xa3c3104721860e 0x96409047238516))))) (q (q (q (q (w 0xd8c1b5831e8243 0x6c00881bc84b3 0x15462a8822e8037 0x190a090c1210281) (w 0x12e20a0c4a904da 0xd5423741d983b2 0x76411641f783ee 0x7662ef862904d6)) (q (w 0x22a1aac14f0581 0xb4a321c37b0322 0x119c27347258326 0x11ac38a44e789ae) (w 0x6d417c843488d7 0x1c9e0d181c68e2b 0xe3a394c0db0c0d 0x15fc341472b87d6))) (q (q (w 0x176621d85d88aff 0x197a126c24d0e19 0xc94191465f82ca 0x194e0fe86528647) (w 0x16da2ecc49d0bb1 0x12c004470d80b6 0x1cbe04983948e5b 0x1732118c1a10461)) (q (w 0x8c0d647318946 0xf040c6841c8047 0x8f20d6c4db06ea 0x41a112c0cf044a) (w 0x129c2e447338326 0x196434b47358b86 0x1cde153868e8cb3 0x14239cc2f50d0d)))) (q (q (q (w 0xf6c25e405185be 0xf74310473b895e 0xa1c385473d87b6 0x19a624786688e17) (w 0x1cfe1ec82870ba9 0x223a0c4410b99 0x10da3a1c0a7015a 0x17242e685c30366)) (q (w 0x1cfc24f849d0942 0xf6414384c308ae 0x1cfe2aa8102886f 0x2bc1c2805d05be) (w 0x50427685bb0756 0x16bc2ef85b90b86 0x14fc160824f0492 0x56414384370b6a))) (q (q (w 0x10427084f6886f 0x1d16076839289ef 0x158e27e8563076d 0x174a158c2b109a5) (w 0x1d1e13f823b0c2a 0x1d2616f80b10709 0xb7c1c280110611 0x92c064823a8e97)) (q (w 0x9123a6c21d094e 0x364372474f81ce 0x41404981068dcb 0x178e25485e28ea3) (w 0x1cce02980b10e65 0x1d4e06d80a90205 0x17e23aac0e70209 0x3841c845f981be)))))) (q (q (q (q (q (w 0x1d6622e86208eaf 0x1a5a31dc63b0e99 0x16bc2ef84a904ca 0x18323adc2810bc6) (w 0x16cc34b8479057a 0x18d42c085df0b0e 0x12a422c84470afa 0x16060578100857b)) (q (w 0x1b6a2c3c49d0eb5 0x118c25e409b8136 0xf0433d43d587aa 0x3a6074866e88c7) (w 0x12f6256825f0969 0x100a2d9c4a90d05 0x9ec28b440382d6 0x1244306466f850a))) (q (q (w 0x183606a84e48923 0x7be0f781f30855 0x12d23adc17f0839 0x12b425a475d889e) (w 0x9840cf82348ebf 0x1d76133875c8ec3 0x90a3afc25d0ebd 0xa740e847638542)) (q (w 0x1d9e12187658532 0x1302261c4610985 0x133a3b4c4b104a2 0x334048476b8542) (w 0x9f428b40918216 0x1db602d8308819b 0x1dbe02e84430e39 0xb5416882990c2d)))) (q (q (q (w 0x1e409081468533 0x99425c407981ba 0xb4624a822c8243 0x2122b7c05d0add) (w 0xaa40e8407580ea 0xd3c26542a9855e 0x8b2157c2fd069a 0x50a1a6c261033e)) (q (w 0x1aac15f4617805e 0x1a4c101826e857f 0x5ec08042038532 0x11c4218429981be) (w 0x1a4e171855688e3 0x222f8c5f10d2d 0xc7a06bc0d701ba 0xfe418f46ab87e2))) (q (q (w 0xb0e0ff82c28ee3 0x6ea3b9c5db0719 0x14fc2c747758072 0x6e0dd801a8eef) (w 0x117622e81a90855 0xab20f8c1f1097d 0x63410142ad856a 0xad620087708407)) (q (w 0xbf215fc285057d 0xd16185830f068a 0xc22200c6f30c59 0x11ac17e462d86a2) (w 0x15bc199876e8de7 0xda418f433386ea 0x13b42f5857286d3 0x15ce1b8841c8adf))))) (q (q (q (q (w 0x4ba3b7c36d0915 0x9bc16a412f8232 0x7fc1624771830a 0x8140e842c582da) (w 0x9243894205841e 0x9dc0664713843a 0x11a62348488819b 0xc223bcc0490011)) (q (w 0x19434e434f869e 0x11c421a469d8252 0x11c601d8308886b 0x1de2234c36508d1) (w 0x18bc334477b80a6 0x1d6622d87588cd3 0xcd2334c6690cc1 0x127c39d43358032))) (q (q (w 0x89625382248e77 0x1be2231c17508c5 0x1284389477d8322 0xaf621d82bc8e27) (w 0xf522f1c49d0bc5 0xdfc04843d5893a 0xdfe252845c8123 0x1e2201c24f0805)) (q (w 0x136439b4079800e 0x18ee125863a88bb 0x1b8a03cc31d00f1 0xf9c35546e382f6) (w 0x55e0ab85b68e6f 0x11c2334c6690581 0x107c2e6447185c6 0x1c3e1b1870e8eff)))) (q (q (q (w 0x1542389c0b70e25 0x15463b082350342 0x4d23adc3770eb5 0xa5a09ac0670166) (w 0xe2c07e41c98392 0x1e061438668852f 0xc3a10fc21f045d 0x2ac335478386ee)) (q (w 0x1e1605580088cd7 0x98411a81d3058d 0x14c42da84c084c3 0x9fc0a9863a8f0f) (w 0x1e2612785c68c77 0x10c23c5c61d063d 0x292218c247098e 0x21a052c4e109fe))) (q (q (w 0xd2418f44c780e6 0x28c1184349865a 0x72c0e682b889c3 0x13fe1b184148573) (w 0x10523c6c0930169 0x16fc3a6478f86d6 0xce01981468b7f 0x4aa199c1930665)) (q (w 0x10f4234412b80ee 0x16602c830e88d3 0x17f622d82e50bf9 0x183239dc4590e75) (w 0xd9c38b460d819e 0x8ae11586f48e2f 0x1e46187802d060d 0xbaa1aac26306a9)))))))) (q (q (q (q (q (q (q (w 0x33428980010c1a 0xa2c26042eb84ee 0x99433144b18962 0x1e4e1f585588cc7) (w 0x198a3cac0f10725 0x1042331c153050e 0xebc05243d787ae 0x105a052c4e50aa6)) (q (w 0x10023cbc3e70772 0x1006250828f0352 0x11ea382c4a10e09 0xf943b5447b8eee) (w 0xfa4177838e8eef 0x199e1de86668f33 0x1e6e23682fb085d 0x90a354c6a90a25))) (q (q (w 0x3b404b479d853e 0x13362668536812f 0x10da3cfc263086d 0x1d6423b47a184ca) (w 0x3de04980f68eb3 0x12e22dfc21d0b7d 0xb5c21083850756 0x1a561df86948843)) (q (w 0x1e8e1df84db0c35 0xa621580290851 0x10a628c854705b1 0x8c2215c3ad0d9d) (w 0x684314829b0d02 0x151e1e083848463 0x116425485f108f1 0x10622f8c4470876)))) (q (q (q (w 0x9d412346818772 0x7fc0b382c68d9f 0x19ee1bb867a8f4b 0x1e9e10e82650d99) (w 0x1c023b6c3770ed9 0x67c1684701843a 0x1e2168c67704d6 0xda03cc3f102f6)) (q (w 0xf8c01b43e987d2 0x16460c9859087e3 0x130e33784c30a2d 0x1ab620f81ef0d59) (w 0x1882022c045098d 0xd2c04244c7876a 0xe4a042c189011a 0x994302434b87ee))) (q (q (w 0x1a5e24a86968c0b 0x15dc09985a5045a 0x1ea622386f50af2 0x1eae1e183bd063d) (w 0x15ca17dc2fb0d09 0x5841634573877e 0xf8c1c947ad84d2 0x169434b82328f5f)) (q (w 0x1bd42bc85770266 0x2bc2a34579888e 0x1a5e1e084168a8f 0x7560ea81d30469) (w 0x9240ae809f0cc1 0xd0c25f4235843a 0x9c2f480a50c1e 0xed429b800d013a))))) (q (q (q (q (w 0xb0430286610d9a 0x874124864b0d8a 0xa0411a84a10952 0x9242f2402784d2) (w 0x135435840a584fe 0x12fe228876e8687 0xf1618c831d0789 0x1932056c0ad01fd)) (q (w 0x18b40264287850e 0x1a0a026c05306ce 0x150428883cb095e 0xc05a43678a92) (w 0x12be21d86b2816b 0x14460c285930ee1 0x17a41b3c3670051 0x4640a245498c6a))) (q (q (w 0xc161828384828b 0x116431a85e90921 0x58e1af81628923 0xc2a2c9c0e10bf5) (w 0xc6400e401f803e 0x17960768244803b 0x18ca30fc61f08ed 0x99c14a462d815e)) (q (w 0x18240f987690c42 0x145429a84a90982 0x2d600380b484cf 0x45a097c3bd025d) (w 0x45e104821304de 0x82614d85df0a4d 0x84e16f868b0c0d 0x7e39482f5003d)))) (q (q (q (w 0xcea022c36f0089 0x1392034c2e100d2 0x6e205cc0b9017e 0x2c400440bf81e6) (w 0xdb418740f38152 0x7cc30441b985b6 0xefc18f41f38dde 0xfb43ca42958772)) (q (w 0xdbe1df878e85c3 0x1e72199c4db0665 0x128425844c181e2 0x149e0bf867a8963) (w 0x16fa29ac4a30bf9 0x127424845bf8496 0x45e0c481168923 0xbaa0a6c14d0d39))) (q (q (w 0x117c30441898946 0x7860f0834285d7 0x1c2a1a1c4d50c6d 0x8ba251c67f0c5e) (w 0xac22fec21d0496 0xac60e681cf08de 0x17d2317c4a90ce9 0x94411d45f584da)) (q (w 0x1ac022425184a6 0xde1f58036808b 0x1492035c3e70d01 0x92433042538d92) (w 0x14c0564633843a 0x18d61e086f6815b 0xeee08c83bb0751 0x62231bc0550e4d)))))) (q (q (q (q (q (w 0xfe426741898472 0x192e07286e687f3 0x1152326c0af020d 0x180a0f3c1e70672) (w 0x7fc3d6433989aa 0x19260c786488cf7 0x1b422cac4fd0b29 0x1514357468185f2)) (q (w 0x88c36645458a2e 0x15416e422384ba 0x136c0c0861a84bb 0x3c41ff83928c37) (w 0x1a760ba86968d07 0x16421f7c3ef0b2d 0x10f40f0459187ca 0xfa418f41e186ea))) (q (q (w 0x5bc2c043e987e2 0x9bc08b807487e3 0x45e1de867080eb 0x166a151c2a304dd) (w 0x84c185459787f6 0x2ce05987848427 0x1c121e5c0bb0795 0xa442df459b8bba)) (q (w 0xeee1f383ba8bbb 0x1eaa1f3c0eb0725 0xf9c00486f707fa 0x187431140c5818a) (w 0xf0420c43fd87ea 0x14b42eb461d831a 0xfd41c945d78e0a 0x12406e85fa8ce3)))) (q (q (q (w 0x37617983068093 0x1bc412e863708a9 0xdd426d82190886 0x85610a84be84bb) (w 0xe9620d83a50839 0x3b434487af0d95 0x854345876681db 0x188210ac4db0886)) (q (w 0x82c1674637897a 0x1abe1d586f68417 0x1c4223dc47b058d 0x19963328539092a) (w 0x133a358c4950dbd 0x148436f46c987ca 0x99424c8493045e 0x1266358822e8927))) (q (q (w 0x19620dbc29d036d 0xa76223829b0bbe 0x1e0232cc2650945 0x79422a46b182a6) (w 0x88e13b822283cb 0xc2c21983490619 0x35400680008693 0x8b4117834d019a)) (q (w 0x4cc32e823d044a 0x129c124821d0a62 0x8b633b8636844b 0x1a9a11ec46d0df9) (w 0x108414e443381c2 0x8262ef84470412 0xa7601580350691 0x22c04381db00e1))))) (q (q (q (q (w 0x22e131823480e3 0x17f20edc27f0f4d 0x145a11ac4b50a42 0x12f423b847d03da) (w 0x18a42ef858b05a2 0x7b6223852b0a5e 0xd2604f826d0469 0x1e9a210c2750b7d)) (q (w 0x17ac309446d8492 0x1512290c5b308fb 0x16ac25784bd0342 0x116422386f50802) (w 0x177c25486770536 0x100621d85b30b5e 0x11e42a581d30cdd 0x162c01485e30dea))) (q (q (w 0x169419f85e90aea 0x18bc2f9859d0b46 0x116415e841f093a 0xa6254843b088e) (w 0x19820e9c2810f4d 0x152215ec21d0502 0x19d42f9859d06ba 0x127422c84470876)) (q (w 0xd9a19fc4a9083e 0xcfc1d8840b0c3e 0x107c24e85b307aa 0x116422384a90876) (w 0xd9e16b84ae867f 0x16321a2c2df0689 0x160c35c440b84ea 0xdfe25281a906fe)))) (q (q (q (w 0x18ba1cbc43b072d 0xcfe19f84798bd6 0x138a25ec0af0c89 0x5cc15383ff01d6) (w 0xe4c37b868a89c7 0x10ce17784328a5f 0x99e2ea872304cd 0x45c097827100dd)) (q (w 0xab2037c31b02e6 0x1b1c29b411787fe 0x7f43af862084e3 0x15dc16386ad0b4a) (w 0x82435985390afa 0x1982156c43b088e 0x98c32f8165092a 0x57404f82608a8b))) (q (q (w 0x76e06981da84c3 0x18f22a4c3c3063d 0x110438b454b8952 0x4741d4458380b6) (w 0x27c094411d8772 0xc222c6c08700be 0x160c1a885cd06ce 0xd462dd85cf0b1a)) (q (w 0x16dc1b3c24f0cf5 0x14fc286857506a2 0xa5425c85a90b46 0x173c22384170756) (w 0x171c2dd815d04d2 0x82429c836686a3 0x16362e385bb04d2 0xbe4004811d063d))))))) (q (q (q (q (q (q (w 0xc342e682df05e2 0x163421c843b061e 0x18642af85b7032e 0x170c0d98430823b) (w 0x10541d4863b012a 0xb7c14a831f0012 0x10e418787170d02 0x1e4c2e486190abe)) (q (w 0x1e24367835485e3 0xea416f8009012a 0xc7c18786810366 0x160c22085c3052a) (w 0xbc41048539049a 0x171c13486190abe 0x67c0f784c685e3 0x18fc398853504f2))) (q (q (w 0x1e2404f857906aa 0xb5c16f85330b92 0xa5418f8385073e 0x15f420f815d0c32) (w 0x82429c824d0b86 0x171c13485cd0876 0x123412782ac83df 0x12e425a83b5075e)) (q (w 0x111c25785770b4a 0xaba126c15d04d2 0xc2420982f305de 0xcf412682d7070a) (w 0x170417885cd03de 0x16e41a8811d02fe 0x16ec30c855f0b9e 0x1f4386411d8b8e)))) (q (q (q (w 0x12543c485f480fb 0x14e431485df096a 0x111c03e85b706ce 0x1f62e385bb04d2) (w 0x10bc3c4845708f5 0xc0c17f843b0b9a 0x16dc1c281ff0b1a 0xd5c1b18377052a)) (q (w 0x9a40ae807d023a 0x173c22385b90b76 0x1c54004407d8b8e 0x10e42e686fb0f16) (w 0x14e414d8209095e 0x1bdc22387890f4a 0x16dc2e3838505ae 0x18642af83c10316))) (q (q (w 0x16e42e3807d04ca 0x27c205407d8b9e 0x172412584cf04da 0x1ddc17f872b0b86) (w 0xa5418f8385082a 0x18642af861d0b76 0x13c40a6411d89b2 0x16fc2fe828d0a4a)) (q (w 0x1dac2e1826d013e 0x18742dd87990b92 0x16dc27f83ab067a 0x4741b1841b032a) (w 0x157c26c845d0b82 0x1f62dc807d0c32 0x1e9208ec5390f59 0x9940b381ff0cca))))) (q (q (q (q (w 0x24049807c83df 0xfac35080370672 0x9ac0cf87a8806f 0x9a61cd85c8849b) (w 0xa361d985e10281 0x22a156c6f70f09 0x177c24c408b84fe 0x110434942af8c52)) (q (w 0xfac2e480c3071a 0xddc36c42d7878e 0x30c1c684410e1a 0x1722178c5b707be) (w 0x188416b82f10ab2 0x157424987a503fa 0x14e4160867d03d6 0x12340ae809f055e))) (q (q (w 0x17441da84ad0956 0x12e41d985cb0952 0x98c2fa81330b52 0x22c2e1824f092a) (w 0x173c26a85c48117 0x14e416082750116 0x172c0ae809f055e 0x4cc2d484b90766)) (q (w 0x98c12784950bea 0x11c2045c4a90ba2 0x30c07e838d05b6 0xfac2af85c906e2) (w 0x123426a84cf078e 0xcdc16d876c85af 0xbf2178c3eb0abe 0xcd400b8309006e)))) (q (q (q (w 0x7dc23780890396 0x1c3405a82f109a6 0x188419e807d06ee 0x173c3d281fd0b6e) (w 0x48c07d808b05ae 0x9d42ae85030926 0xb0433e81eb03f2 0x57404f82af0a72)) (q (w 0xed41d584ad0956 0xecc2e584a90ba2 0x17d409985a90972 0xde127849504c6) (w 0x16dc0bf86f90b95 0x1a3c26a85cf0f4a 0xabc29c82c104ea 0xfcc1d5815d013e))) (q (q (w 0x12a42e880370b82 0x16a425c83b30b96 0x93c24a85f50266 0xfac19c403784c6) (w 0x48e0e586bc8117 0x173429082150b9d 0x1d141e3800504da 0x174430c872f05ea)) (q (w 0x1631585bb0d1a 0x1afc00486350b75 0x85634685d083ef 0xb5e3a5868704b1) (w 0xb8c309857b0bb1 0x173a178c2f50b9a 0x9b410a82f104ba 0xb5c35f800903ee)))))) (q (q (q (q (q (w 0x3b20fbc6bf0012 0x1ac2002c1f7000a 0x17442e085b90f12 0x264054826503ef) (w 0xf1c1f586190b8e 0x14170874501da 0x814091845281db 0xac4008801700d2)) (q (w 0x1ba420b8009032e 0xfac3c9808b0a5e 0x143cc86bf05c2 0x1a630c836b01da) (w 0xcec3c484450cc5 0x12a43a480170b72 0x1a42e885c10012 0xdac16d86190b8e))) (q (q (w 0x3b400286bf05c2 0x120415884dc80d3 0x105c18781970112 0x137420c4123882a) (w 0xdd41bb82b1032e 0x47c0e7807b0246 0xf8c1d48011002e 0x1d2416f831f070a)) (q (w 0x1e6435f82e10c6a 0x2403480ed000a 0xc7a002c0ed0d7e 0x1e6403480050e72) (w 0x1a639c85cc800b 0xc7a076c2fb0b99 0x22034c0ed00d2 0xb5c04983090056)))) (q (q (q (w 0x18642e6860705ea 0xae034836b05b6 0x1a617b86d50729 0x114c0e581dd0035) (w 0x24c00480170676 0x18640158427000a 0x6e1b582db00d2 0x173c2e884010b85)) (q (w 0x6c3508393078e 0x2200dc02b000a 0x3b63a4802b8152 0x5c187847f0675) (w 0x171a008c78d0022 0x1c1430785c10c36 0x17d428e85290bd2 0xab42dd824b043a))) (q (q (w 0x142dc85d10b86 0x1a4076801b0116 0x22e30c836b05b6 0x24c07a84630021) (w 0x22c1e3836f0726 0x1864034801b01da 0x46002836b05b6 0xe4c09d83a9063d)) (q (w 0x174200dc0110f32 0x7bc17885c708ba 0x16dc223824b04da 0x16e42e185cf0b76) (w 0xe3c00d841706ea 0x1ebc36583948037 0x141f480f500d3 0x24c034408b8022))))) (q (q (q (q (w 0xfb400d40698022 0x14034808b0a4e 0xfa400440058132 0x2a43a480110037) (w 0x1bdc055801a80d3 0x160088069000a 0xfa41c282df0011 0xea2002c011000a)) (q (w 0xc7c1f18393012a 0x160088799000a 0xee418f86cb0d09 0x134a002c005077e) (w 0x132a008c4cb0596 0x92415e401b87ea 0x87413186cc80d3 0x24e26b820a8117))) (q (q (w 0x19ca076c47d0bc5 0x184207ac5d30c2a 0xecc277412384ca 0xd9406e413b84da) (w 0xdb43c840dd863e 0xe6c2dc40dd81ba 0x5fc20b41cf8b92 0x9fc069808a840b)) (q (w 0x82e140871881a7 0x924253814f01a5 0x53e2bf85d881a7 0x14a42f481f10cb5) (w 0x19fa0f8c28f0942 0xeda10ac6130bd6 0xc2212ec5190aca 0x39400442b18d86)))) (q (q (q (w 0x1cc00442bd81b6 0xb2e0c9867880e7 0x12e216bc3d90519 0xe52170c26d0766) (w 0x2407282f18c46 0x1d4c17840e58ea6 0xbce221830a85e3 0xbe613282490581)) (q (w 0xbee25087870e01 0x54e2e081530b71 0x5762dd815d0b71 0x64c2c8806b0571) (w 0x5c402242ff8772 0x5c61e0818a808b 0x24a0c5c3fb0ab1 0x127c0f94093854a))) (q (q (w 0x74e12481d283e7 0xafa152c265055d 0x5f403a42af8952 0x5f625381da80eb) (w 0x48a045c2490115 0x92407a41238492 0x76e12781ee81eb 0x7120f7c2bb03ed)) (q (w 0x17417941f78432 0xb340d7826e857f 0xb36078829f047e 0x22179c443061d) (w 0x70a009c0130bca 0x68c3b2430380ba 0x2219ac1c30482 0x81c0e843378362))))))))) (q (q (q (q (q (q (q (q (w 0xbdc37541d18422 0x17407381030e86 0xbde1ac83d6840f 0x71219dc2650e0d) (w 0x15e421c85cd0366 0x111c24b8229084a 0xcf602e80fe8453 0x159a1a2c0030689)) (q (w 0x9940f7435180ba 0xd660d9869a83df 0x4121b1c24b0b85 0x1de21b2c7510b0a) (w 0x1ccc0c983650dca 0x39602380e486cf 0xdae35f87850709 0x1bda169c2a105a5))) (q (q (w 0xef41fe43718f56 0xede2d083710682 0x1cb21dfc27f0c65 0x15c0cd43d780aa) (w 0x2221efc1030202 0xbd4109437386e6 0x11c2de42138882 0xe00180e4808f)) (q (w 0x70c10683350349 0x39622081b3038a 0x17a437686b70921 0xcd637083648387) (w 0xf8e0d9843f0389 0x1d8a10fc25f043d 0x6c412243e981b2 0x113c0cf842487d7)))) (q (q (q (w 0xa8410c82ce87db 0x110c0d881f687eb 0x6bc12043fd8096 0x24e35180928817) (w 0xb52212c4430dad 0x1b2418f42d58326 0xfbc18f423d847a 0x15cc12b827305fe)) (q (w 0x64c28882d50e4a 0x1ac35542ff8432 0x10641dc825887df 0x1a542af83b98836) (w 0xfbc1a98404885f 0x1e8c20d83a50906 0x7740f181c6874b 0x9140d1833683bb))) (q (q (w 0x6c402181bc8347 0x15840d181c68087 0xfd4205826e8347 0x61432741bd8542) (w 0x3843a1833c84df 0x19c418f433783ea 0xd921f7c43301c2 0xd960c3805d0b62)) (q (w 0x45c1fc84bf063d 0x45e26b846b054e 0x1741f480e70345 0x2240f3848a8347) (w 0x1ec0cc837900b6 0x110c10c846b022e 0xfb436d407b89ae 0x62c313831e8113))))) (q (q (q (q (w 0xbd4220805d0682 0x1dec0e883e28333 0x91412080d90556 0x1e6c18f40d98366) (w 0xcc423384d70036 0x86426b8467087e 0x7460b783368037 0x39c02e871b05e1)) (q (w 0x188c31586ca83cf 0xaae2d08371076e 0x90a169c4d705a5 0x1740dc42f18d16) (w 0xab43c643318886 0xa7402a832f060a 0xbd4303830b060e 0xc16220829d85b6))) (q (q (w 0xc7a183c43b0b99 0x16841db82ad0c8a 0xeac2e8830b8d82 0x100a197c3b30b76) (w 0x2841e5427184e2 0x128403481d304e2 0x2860b582650502 0x74e35f80e90011)) (q (w 0xfc42dc80a10b86 0x1e842e086f701de 0x16ec1d883ab065e 0xefc2e140a18766) (w 0xe54322868b0132 0x168415583b7063e 0x9c621b81590ba2 0x181c2e885210b99)))) (q (q (q (w 0x31407783c707fe 0x173c37b82710b82 0xecc13285bb0142 0x3404d40a18756) (w 0x195c19d827703fa 0x4cc20182c70472 0x874132853f0a62 0xaa4121409b849e)) (q (w 0x14a438981c2818b 0x133416041c38502 0x192c3a8800884e3 0x172a154c05d0b62) (w 0x142a050c0a1000a 0x756225867703aa 0x6cc07285e507ad 0x19ac1518142865f))) (q (q (w 0x3bc3034115822a 0x166c20085c10b9a 0x173418385aa8287 0x111c0a185c3065e) (w 0xeac20684090dee 0xecc2dd80a10b8e 0x4520a1c5cf0952 0x16e2075c17301d6)) (q (w 0xe4208ac5cb0286 0x3ae37b80eb0c46 0x16b4315872d0371 0x1bdc22180ef01d6) (w 0x19c027807481d7 0xb3203ac173026a 0xb40fb413582e6 0x46c18f402d8362)))))) (q (q (q (q (q (w 0x2415682db0dfe 0x170c35f836b0d16 0x1bdc07585c10b36 0x16ec05085c70756) (w 0x16e408a85cb0766 0xecc35785ba822b 0xcc1cc411b8b96 0x138c0b980ef0012)) (q (w 0xbc2019c3ff054e 0xa2438041438542 0x92c28a862103da 0x87c21441b98182) (w 0x163c2c481330462 0x6e422d84770846 0x107c252824d06fe 0x19142e683070132))) (q (q (w 0xedc18f8447060a 0x874125840d0b42 0xcc2e081430b86 0x2842e385cf0236) (w 0x16ec1d683b10b72 0x4542e885cb0766 0xecc18585ba8237 0x174408d83ab0b96)) (q (w 0xc7a08ac005022a 0x46e37f8393074e 0x41c08080db0ef5 0x2bc0c28143822a) (w 0x4542e583b30b76 0xaa0dcc0a10b8e 0x64c0a180030e66 0x2842e381150372)))) (q (q (q (w 0xbdc08784fc8057 0xb6434185430b82 0x4941cb85c30656 0x15d42b685fd0c72) (w 0x168c2d381330a1a 0x174417081a10b52 0x173419f84470af2 0x27c0af802b070e)) (q (w 0x111c17040a184da 0x27c2fe81330b52 0xcbc2e1411584da 0x16e42dd80a1022a) (w 0x2120a1c5cf0b96 0x51c0778067009e 0x13e10b817300ee 0x4d4078820d0189))) (q (q (w 0xac1c3833e80cf 0xa72042c5cd0b9e 0x156422085ad07ee 0x2142dc859b0b82) (w 0x13c3d540858b96 0xffc153803300ea 0x5540b485c10b6e 0x94421587588067)) (q (w 0x14c42ef84ef0b16 0x10442b885690ad6 0x264396830906ae 0xb6c31583c7016e) (w 0x111c12683210c8a 0xdc418f838f072a 0xcc1db85a10556 0x92c2e7802b060e))))) (q (q (q (q (w 0x172c0a185cd094a 0xce04285d10b72 0xedc0c58305063d 0x50c04285d10066) (w 0x165c155838e8067 0xcfc322804f8ba2 0xac1c386bf0166 0x170c19785cd0b9e)) (q (w 0xce2e581430066 0x1d636186d30989 0x2c36d806309ed 0x6ac144810b01fa) (w 0x49409480c10352 0x13c42e086b90e06 0x149408b85290a0a 0x152c2fa85d10a3a))) (q (q (w 0x92c252844304da 0x57c10c802b043a 0xd82031c5bb013e 0xf540878327029a) (w 0x17a414981250252 0x167414686550a1a 0x12a424e83d90b52 0x1ea042c26d0282)) (q (w 0x2142e882d30126 0x170c1fe84c10b82 0x11d401585cd00c6 0x172c0af80330432) (w 0x18e2dc85bb013e 0xf8c0df80bf0025 0x4cc2fe85c30366 0x174413681410b52)))) (q (q (q (w 0x27c031801b087e 0x8642e585b90b76 0x19042fe40138066 0xef436580748037) (w 0x18e22180eb0786 0x1d612f826b0a25 0x18e00980630065 0xc2c2d083b70a91)) (q (w 0x17042cd85d100f7 0xcc2e585b900c6 0x135c0de40638026 0x741b88532810b) (w 0xbbc158401d8632 0xdc402a82df063a 0x46c0558096817f 0x7405f868b0012))) (q (q (w 0x170c033808507fa 0x4e019801300c6 0xc7c04d83050b99 0x4842d083b70b52) (w 0x99436284470ba2 0x16e40b587890056 0x172c00985c70b9e 0x84c34483d6803b)) (q (w 0x45405085c305ea 0x13a019c5cf0b72 0x1c3410985cd0052 0x16a4322853f0f4a) (w 0x111c35f81210166 0x16ec00e85c304ca 0xac1c385cf0066 0x172c00987890b8e))))))) (q (q (q (q (q (q (w 0x9d4121401d8b72 0x17042e180f10a8a 0x1e242e8879f00d2 0x171c13185cb02d6) (w 0xa62dc809f0026 0x3f405d80b90391 0x146c100807f00c2 0x9540eb851309d2)) (q (w 0x19f4092812903d6 0x19b429c850309e2 0xa425d85450276 0x1e240158263013e) (w 0x172c00985c702d6 0xa600e84750b72 0xa1c2e181d30b81 0x1ec2e882650d8a))) (q (q (w 0x7401485bb017e 0x171c0b587890056 0x4e2dc85cb0026 0x27c12582530e11) (w 0xa6060801d84da 0x1dea009c0050025 0x54416b40338152 0x41c00b82bc809f)) (q (w 0x63c10b8649011a 0x1741ab835f0b6e 0x12434c8008802f 0x42024c0e102f2) (w 0x104423b83c708ae 0x82408385690b12 0x1d4c00480b1088e 0x5c02e8003060e)))) (q (q (q (w 0x17040a8804f0ba2 0xac02e80170b26 0x173c13680130b8e 0x13c2e040038b76) (w 0x66400b80490ba2 0x4c39485c70b9e 0xe2e585bb0006 0x9240e185370415)) (q (w 0x1804090401184c6 0x170422385d3002f 0xc1c00885d10bce 0x4c13185cf0056) (w 0x17ba008c2490b9a 0x79c2e1404987f6 0x16ec2e580030022 0x16b43ab40118026))) (q (q (w 0x189c2e8879f0b82 0x4c02e84410332 0x172c001801105ea 0x13ca001c0050b76) (w 0x14e405184ad03b2 0x197c06880cb0352 0x1d1c07a85d3077e 0x17442f385c104fe)) (q (w 0x98c009802b004e 0x5942528249043a 0x1b41b940118b76 0x1d542b0819b0422) (w 0xa4432a406181ce 0x173424e85bb0b86 0x164c2e085d107b2 0x4c0f3801300ba))))) (q (q (q (q (w 0x24c36081ba80c7 0x1740e280630346 0x4c00184430432 0x121a031c5cb0b8e) (w 0x31423984510422 0x384221874f035e 0xd2c361831f0866 0x38421980110b86)) (q (w 0xc2e884370b82 0x16ec13185cd0026 0xdb416e800880cf 0xffc0fa83ef07ce) (w 0xc7a036c05d0886 0x124338803100c2 0x442e180e70e9e 0x4c001805d00da))) (q (q (w 0x18c03382bb0b9a 0x6d400f40118b96 0x86402e81c7038a 0x384303401f887a) (w 0x4400f85c68063 0x17443cf80130006 0xc42e085cb0b76 0xbd436e80130022)) (q (w 0xe00280030022 0x36c15e877b04dd 0xc2e381850b02 0x135c28840058026) (w 0x81c2c385c28023 0x174400280030026 0x2c275401f8b9e 0xf340418081062e)))) (q (q (q (w 0x10440d580cb0272 0x15b4339823b05ee 0x14ec29e852909f6 0x7fc162835f0a6e) (w 0x5642528249043a 0x60c154400b84fe 0xc7c190800b0b6e 0x1401580490ce2)) (q (w 0x4c00182070b86 0x2c05b846c8017 0x7442e0815904fe 0x81c00285c3094a) (w 0x7c2e780130006 0x1312005c5cb0b9a 0x2b405386230c4e 0xc0b780e10202))) (q (q (w 0x32c272401f8026 0x1e842e0403181a2 0x177c0ec86a88093 0x340d485390062) (w 0x48c23682f90cc2 0x56413f82650c0a 0x924252801f0b82 0x17410385c3043a)) (q (w 0xc009802b0886 0x173400580050b96 0x2c0c382a88017 0x962001c0130006) (w 0x17043d085cb0e72 0x1418685d1003e 0x4c220805d0332 0x1e0a001c00305ea)))))) (q (q (q (q (q (w 0xc134400580b6 0x87c0ea86208017 0x3611685a90266 0x342a781e90be1) (w 0x12a42b1809f04da 0x3621d844708b2 0x4e19483250845 0x111c21d841f001a)) (q (w 0x53a006c5d108b2 0x7e25482e507ba 0x16bc14d822b0935 0xf6c1d0873b0a42) (w 0x111c20f801f001a 0x12a400185c90c4a 0x56c07e400d8ba2 0x91401d870d016e))) (q (q (w 0x16a40d9850701ca 0x9b41a486130b86 0xae22384a9013e 0x1a5c2e083bb04b1) (w 0x6342e883c707c2 0x51430b82ac8063 0xc7c0b8806f0232 0x170413a870f0e6e)) (q (w 0x172406485d705f6 0x18d40c684a90006 0xe14180855680b7 0x170c072804b055a) (w 0x158c190803100b6 0x17441d580030b92 0x1862dd84410b96 0x18e3a6852d0c15)))) (q (q (q (w 0x3dc04a812d037d 0x91414f87650592 0x154396804b0482 0xc0d9820301ca) (w 0x972025c18d0882 0xa2c09985df05a2 0xbec2da85af051e 0xc4422f83dd0c12)) (q (w 0x12c2e180c900c2 0x1724312802b0b76 0x172c2e884a90006 0x171c005800d0b9a) (w 0xab202ac5b90b9e 0x16c16d86190f22 0x9642dd804b0b86 0x1541cf83af07b6))) (q (q (w 0x172c00685cd0882 0x16e400185c90016 0x173c2e885c70756 0x69c13a8240801b) (w 0x158c136854f01da 0x7c2dc824b0b86 0x107c00980030b92 0xe6c22c84470876)) (q (w 0x174400185c90b72 0x16bc113849a8027 0xf6c1d0873b0a42 0x1724312841f0026) (w 0x4e2e884a90006 0x11040d981b70869 0x92c2e180130b9a 0x173c2e385b9001a))))) (q (q (q (q (w 0xe6c3ad85ca801b 0x16a429f87a50b6e 0x128c2e083ab0c26 0x172412785d104ca) (w 0x16e415d84dd0006 0x812006c5cf001a 0x118403140138e6e 0x97c1ee873d0e46)) (q (w 0x1cf402d401f84d6 0xa2c0cf86190782 0x1d3432b80990b96 0x172400d81f10736) (w 0x172a00dc4a90006 0x170c025c04b0016 0x16e401585bb0036 0x16a409985310b3a))) (q (q (w 0x6e2e884a90cea 0x90413a829f0d3d 0x6c12585c30366 0x17442dc80030b92) (w 0x7c17582668037 0x16e200fc26b0e0a 0x7c2e1804b8096 0x17a400d826d0b76)) (q (w 0x19d42d4859d0a62 0xc2e486250b72 0x173c00685d10952 0xc402d401f8b9a) (w 0x170c1cd85cb0782 0x172401585bb0096 0x173c2e885b90006 0x1940ad81288057)))) (q (q (q (w 0x3942dd870d013e 0xac12585c30096 0x16a428683210b72 0x12a42e784490966) (w 0xd8a018c00d0ba2 0x16ec2dc802b0096 0xc842e6803104da 0x171a00fc5c7003e)) (q (w 0x44200dc3130036 0xbb41c680c3017a 0x150428482ad0042 0xf0403a85170262) (w 0x172c0f98109031a 0x176c2f483a30736 0x171c25486750b3a 0x17241be83db062a))) (q (q (w 0x9ac12f825b0006 0x7c00d826d0b76 0x172431285b90b9a 0x173c2e8800d0006) (w 0xc8c00785948037 0x107c31883970dea 0x109c2548307088e 0x17a42ba85b307ba)) (q (w 0xc2e4859d0b46 0x1744006801b0c5e 0x11e439d400f8b9e 0xc2e4801b001e) (w 0x3e2e785d1001a 0x5fc34a87370771 0xc2e4839b0b96 0x170429f87a50b6e)))))))) (q (q (q (q (q (q (q (w 0x13b426e85ed0b52 0x3c15d824f04ca 0xc2e485d1001a 0x1082006c5cf0b72) (w 0x2642dd823d04da 0x16e403e861d06de 0x3426c80030b92 0x1104187400f8b8e)) (q (w 0x6342dd801d0076 0x32421782db0292 0x96426c80030b92 0x172c00783e50abe) (w 0x342dc85c30016 0x32005c5cd0b8e 0x2c2e685c706b2 0x3e00181ce8017))) (q (q (w 0x14a42bb80910111 0x147429185250512 0x742fa85bf007e 0xdfc2dd85b704da) (w 0x17fc0c681950132 0x1364217807d0292 0xc1c20f839b0b96 0x87421385c70b9e)) (q (w 0x172400580c90496 0x2e2dc800d0006 0x63405a80f70485 0x1364217807d0302) (w 0xa84001800f0b96 0x3400585c30b8e 0x16dc0b885ba8017 0x111c11a81db006e)))) (q (q (q (w 0x17041f9807d0132 0x17242e182650c76 0x2c00685cf0b72 0x6e00785cb0006) (w 0x5fc20b812b0529 0x3dc123401d87e6 0x7e22081b30d02 0x10b40d082e90081)) (q (w 0x1cc4183841f0f52 0x143c011801f0b9a 0xa0c0fe851309f2 0xb0416380fd04ea) (w 0x17040a980c304f2 0x140c2be8377003a 0xa942db870d0a72 0x1f404c844703b6))) (q (q (w 0x172400d823704ca 0x16e4127800d0b9e 0x3c2e580030016 0xdd421783a48017) (w 0xc005844309b6 0x171c00785cb0bfe 0x1dd4186400d826e 0x170c014803b0382)) (q (w 0xe04301401b8296 0xb3c150847306a6 0x7940e581e30036 0x170439082db08aa) (w 0x1bc40d685bb001a 0x136c1ba82190912 0x110c2e3800f0b96 0x6e2dc80030016))))) (q (q (q (q (w 0x17742e181b3037d 0x101418d845503c6 0x11a42e882950c06 0x864378801b03c2) (w 0x136c00685c10886 0x6b42dd826d013e 0x16e400185c90016 0x362e3800f0b96)) (q (w 0x13b41578261098d 0x177c13283db07ba 0x141429e85010bd2 0x17d4247809f043e) (w 0x6e12785030c52 0xed433684f10251 0x9941ed83dd0aa6 0x76272831700ca))) (q (q (w 0x4c03880770529 0x7200fc5b702fe 0x761ee83db09d6 0x2427a859f0efd) (w 0x93c005808f0442 0x16e404f800d04c6 0xf401f801c8043 0x93c04f801b052e)) (q (w 0xb6c16f8021003e 0x170424f83890e3a 0xec254837507c2 0xf442e5801b052e) (w 0x5742dd809f0016 0x17242dc800d049e 0x6e00584430006 0x135420a84250529)))) (q (q (q (w 0x17441cd85cb06ea 0x2c00185c90036 0x170200dc3c70b72 0xdd41e383e10d3a) (w 0x6c2e483d10b96 0xce200ec0030016 0x3c2e5801f8782 0xf1c00d801d0ba2)) (q (w 0xb9c1c6401b8016 0x11341d780c70c42 0x14f42fb82610aa2 0x18a415284ef0bb6) (w 0x93c28185010a0a 0x173200ec09f04c6 0x11142438465087a 0x115c0fc83b5075e))) (q (q (w 0x19f4276875d0dbe 0x17a429c85a90c12 0xdd428e86290266 0x1894005800f0b96) (w 0x9ec25480030b92 0x57412785d10cd2 0x16ec04f800d04c6 0x19f2010c01b0b72)) (q (w 0x94100838d0ab6 0x31c28d80fd007a 0x17dc3b0855109d2 0xa1413d801d0042) (w 0x11d42e886250cd2 0x98c0ae801b049e 0x17242dd809f001a 0x7600585b90006)))))) (q (q (q (q (q (w 0x72002c4430009 0x3c2e5800b084a 0x65c16d80048043 0xa5430183f30abe) (w 0x7426a842f0042 0xaec005800f0b96 0x110c06e4005801a 0x1e5c004873705b6)) (q (w 0x170c31a80e90d2e 0x2c1ba826500d2 0x6c0f781750ba2 0x3c2e58005001a) (w 0x1141568618803b 0x59c2db83c10026 0x342dc81ef003a 0x172c1ba80050036))) (q (q (w 0x1e42009c00b001e 0xb6c30c82ad0886 0x4c1e0801f0abe 0x2c00785cb06ea) (w 0x1cdc34b4013800a 0x19642e0401b82ea 0x172c1ba86190036 0xc2e485d1001e)) (q (w 0x14006824f0016 0x362dc80130132 0x172c30c855f003d 0x4c04c800d001e) (w 0x35a002c00b000a 0x5e42fd81070162 0xb841af85e08017 0x63c2dd85b70766)))) (q (q (q (w 0x360028149030a 0x17c1ab80870b6d 0x15b431c841102c6 0xb842d485a70a1a) (w 0x16ec01783b302a2 0x1d4404c80af01f2 0x340838335020a 0x2c2e0844707a6)) (q (w 0x17400185c9000a 0x3600285c70b9e 0x1cfa007c2190021 0x170c01682df01e6) (w 0xd5c1488351061e 0x1742dd804f0caa 0x17441e98443000a 0x4600185c90c4a))) (q (q (w 0x170400881850c99 0x46002805d0016 0x119c27381dd0909 0xea2009c4d70432) (w 0x47c08182bf0706 0x6ec00380350072 0x121416782a10992 0x6940e681dd03be)) (q (w 0xcc418f8013068a 0x1740e381c50006 0x135c221821908d6 0x44002800f0126) (w 0x14006805d0016 0x2c403940078b8e 0x191c0a3800b8152 0x61402e864c801b))))) (q (q (q (q (w 0x171c003826d0b76 0x103c1384007800a 0xa0413284a90ade 0xf4400386250492) (w 0x3e00185c90ba2 0x3fa008c1b30489 0x37c07480af0ef6 0x9d432a401382de)) (q (w 0x2a400481b1047e 0x189402e871b0206 0x37c00185c907a2 0x1744003879f0b82) (w 0x2600785c3000a 0x242dd80130091 0x142e8800f0b86 0x6243a04009800e))) (q (q (w 0x7e40ce809d0382 0x195c11784e1034e 0x4cc1128719058e 0xb842d4853f0a62) (w 0x98c1d984470ca6 0x92410e80030b92 0x1742e780070b86 0xd1c1a7400f800a)) (q (w 0x11b416f827509a2 0xad418f80b701ae 0x5bc333833d09be 0x3c2dd80af097a) (w 0x2415d840700ba 0xc39a85c3000e 0x5f42e0400f800a 0xc2e4800f0027)))) (q (q (q (w 0x3e00385c30492 0x188406684ad0cbd 0x274089401b8a2a 0x4cc286822f024e) (w 0x19428482e10b52 0x87400d80cd089a 0x9f41d982630492 0x7640fd811c8037)) (q (w 0x92410e801b003b 0x6406b401b8766 0xde4006813d00b2 0x362db81770436) (w 0x22c11182750036 0x17241e483cf0716 0x170c12480030e6a 0xad402e8137000e))) (q (q (w 0x3c22180050662 0x8e42e6401f8012 0x429486bb0a2e 0x69c0cf81a1095a) (w 0x197c06780d50a6e 0x22c38c81230c0a 0x87400187350b92 0x16ec13185c30492)) (q (w 0x6004800f000e 0x1674171860d0ee5 0x194425b83510342 0xe7c255837d0d86) (w 0x87400187350b92 0x98c00285c30492 0x622010c3b3000e 0x13bc2e684e1013a))))))) (q (q (q (q (q (w 0x15a435a85310266 0x6c1ad84110ae2 0xaec20385130042 0x87400185c90012) (w 0xecc00782630492 0x170c13b827d04ea 0x92410e801d000e 0x341d980070b86)) (q (w 0xad400f800104ea 0x2402e83310886 0x16ec09b800f000a 0x3607981068003) (w 0x35c02982df05e5 0x5bc333833d0d86 0x140048001015e 0xc2e48013001e))) (q (q (w 0x600385c30492 0xc7c06b82df0099 0x2bc25e8667067a 0x5642db85bb0b82) (w 0x40a4816d02ca 0x60048007000a 0x14007c0df0565 0xf4c2e080010012)) (q (w 0xe8a009c0030b92 0x166408684ab06fa 0x1044141851906ba 0x15b41aa827905ee) (w 0x16a42ce85a70a7e 0x6e1d982e10ca6 0x1d2416383ab002d 0x40c2db855503fe)))) (q (q (q (w 0x6c2dd80af0306 0x170400980030b92 0x17419a8149001e 0x24000844704ca) (w 0x5e2e78005000e 0x8a4119819d0085 0x158404c80f3041e 0x3c0cd826507be)) (q (w 0x16a4099805d066a 0x16ec17085a30aea 0xaec0048001088e 0x6e0028407000e) (w 0xf1402c844105f9 0x38c3a482df00a2 0x10441ab801b0aaa 0xecc17085a70ada))) (q (q (w 0x4c00185bb0336 0x17419a8149001e 0xaec0048001088e 0x173c0028407000e) (w 0x1784090400f802e 0x15541af87490756 0x2bc0c181030b6e 0xcd40a48447001e)) (q (w 0x173c000800700ba 0x3ca003c0050026 0x1554007c10307d6 0x17406c8443068a) (w 0x1c00480010006 0x3cc0804001800a 0x64c09b80d7008e 0x1e2e385cb0e66))))) (q (q (q (q (w 0x10ba004c47d0d21 0x170400485d109b2 0x170c00185c9000e 0x9b42e780050326) (w 0x16ec00085cb0b8e 0x171c05782ca8013 0x400480138b96 0x1c15c4009800a)) (q (w 0xb54392825704e6 0x1400484db0432 0xbfc2e380010b96 0x172c002800909b6) (w 0x1400985c70002 0x1a5418f40078002 0x13740bd806b0dc6 0x17242dd80d30b82))) (q (q (w 0x172c00280030576 0x262e180070002 0x19ec04c82a50a71 0x1df406b85b7067a) (w 0x17040bd82490e92 0xc2e485c301a6 0x1400085cb088e 0x1e400640138b9e)) (q (w 0x1741f98013052a 0x16ec06985c102f6 0xc00385c90b86 0x1400080090b96) (w 0x1074196855e8013 0x55c0be400d8832 0xc2e4855f02e2 0x172c00284bd0492)))) (q (q (w 0x153426140138002 0x17441f0839d0962 0x18a42da834d0026 0x1704052852b0a62) (w 0x172431a862d01ae 0x42e5800501f6 0xc2e78249043a 0x1c002800900ba)) (w 0x98b86 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,97),(1,215),(2,152),(3,1491008),(4,1966262),(5,716156463391842447),(6,9445881507354093592736),(7,100615582826632),(8,15503646870),(10,108312164221061),(19,571992890495205405),(25,10268876937),(53,1153045214363123871),(82,1396163717603188767),(105,391848905400377373),(107,87421443301508),(121,10268876934),(151,8080394567646874599564),(266,4685981949313237352479),(330,15101305038),(332,1013410532143866004),(347,1144019871287582878),(353,34155548897790901409284113),(385,127554490237081),(409,132506252222617),(410,100616052613256),(417,9408924968811085684889),(424,132505111412889),(434,123707340333209),(435,123708011634841),(436,1085491219885859020),(501,12282151047),(655,716158662482231443),(664,3547447),(675,123708212748441),(682,100615582834820),(687,140202833862860),(688,140200014872726),(697,1153054010859167904),(764,1013410532143865992),(790,1013396238090027144),(801,72846082459332233862955144),(831,1720444882482896927),(850,140754602934335),(889,5192928280801204129447879286063238),(910,1085495068646211720),(911,123708816695429),(923,123710025072799),(932,14765203589),(957,10268852361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2289695,get4 s2289695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2289695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x15c321800b0201 0xda2005c17b0436 0x13541a1857300d6 0xa5420b401382f6) (w 0x190c005813f00ee 0x16dc1bd821b00ae 0x4c2e8802702c2 0x2400385c302f6)) (q (w 0x2e00280010b96 0x172400580d30b81 0x2e2e180070006 0x1cdc0978369082d) (w 0xf040c3871f0032 0x1dea009c0af0a8e 0x4c06b862d0a3e 0x1405780010b96))) (q (q (w 0x174426a800c8027 0x29429885b50cfe 0xf042a380130b82 0x172400585bb030e) (w 0x42e580050006 0x1e00480070b86 0x5ec14c80330669 0x2e10a85c08013)) (q (w 0xb0a006c05d001d 0x157c1d584130d4a 0x342aa871f0e92 0x98c2db800b0ba2) (w 0xcd42e381490322 0xc2e483670012 0xd942dd805d0b9e 0x1400380010b96)))) (q (q (w 0x8fc15b81a48013 0x17e407981b10606 0x1c00a81030666 0x172c002805d0e3a) (w 0x2e00484430002 0x15841f582110de5 0xc008800b09aa 0xdd41a88443000e)) (q (w 0x42e580050012 0xc16f85548007 0x2402e84430e3a 0x42e58005000e) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  intro h20 h44 h60 h64 h92 h100 h106 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2289695 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1205 u20 20),Z2428,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z377,Z1560,Z2903,Z377⟩,⟨(R (R Z614 u92 92) u108 108),(R u100 Z1848 100),Z3432,(R (R Z614 u92 92) u108 108)⟩,⟨Z813,(R u122 (R u106 Z2160 106) 122),Z3789,Z813⟩⟩,⟨⟨Z88,(R u57 (R u26 Z1245 26) 57),(R u50 Z2560 50),Z88⟩,⟨(R u26 Z473 26),Z1586,(R u57 Z3012 57),(R u26 Z473 26)⟩,⟨(R Z669 u69 69),Z1905,Z3566,(R Z669 u69 69)⟩,⟨(R u50 (R u26 Z903 26) 50),(R u37 Z2281 37),Z3875,(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u100 (R u84 Z2683 84) 100),(R (R Z164 u20 20) u36 36)⟩,⟨Z518,(R Z1629 u64 64),(R Z3234 u64 64),Z518⟩,⟨Z772,(R u37 Z1961 37),Z3620,Z772⟩,⟨(R u84 Z1038 84),(R u106 Z2368 106),(R (R Z3978 u60 60) u124 124),(R u84 Z1038 84)⟩⟩,⟨⟨Z258,(R u26 Z1511 26),Z2815,Z258⟩,⟨Z545,(R u106 Z1756 106),Z3317,Z545⟩,⟨Z791,(R Z2034 u36 36),Z3733,Z791⟩,⟨(R u85 Z1108 85),Z2401,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1216,(R u44 Z2436 44),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z402,Z1565,Z2910,Z402⟩,⟨Z618,(R (R u100 Z1866 100) u108 108),Z3447,Z618⟩,⟨Z817,(R u44 Z2171 44),Z3827,Z817⟩⟩,⟨⟨(R u1 Z104 1),(R u26 Z1290 26),Z2615,(R u1 Z104 1)⟩,⟨(R u106 Z489 106),Z1591,(R u62 (R u57 Z3106 57) 62),(R u106 Z489 106)⟩,⟨Z697,(R u37 Z1910 37),Z3572,Z697⟩,⟨Z954,(R (R Z2325 u105 105) u125 125),Z3879,Z954⟩⟩,⟨⟨(R u100 Z176 100),(R u26 Z1395 26),(R u62 Z2767 62),(R u100 Z176 100)⟩,⟨Z522,Z1641,Z3257,Z522⟩,⟨Z777,(R u101 Z1987 101),Z3644,Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2383,(R (R Z4130 u60 60) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z286,(R u62 Z1516 62),Z2838,Z286⟩,⟨Z550,Z1785,Z3325,Z550⟩,⟨Z795,Z2045,Z3759,Z795⟩,⟨(R u21 Z1130 21),Z2413,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1221 84),(R Z2459 u64 64),(R u65 Z63 65)⟩,⟨Z429,Z1572,(R u57 Z2923 57),Z429⟩,⟨(R Z639 u5 5),(R u37 Z1873 37),Z3517,(R Z639 u5 5)⟩,⟨Z821,(R (R Z2218 u105 105) u108 108),Z3833,Z821⟩⟩,⟨⟨(R u65 Z126 65),(R (R u26 Z1312 26) u58 58),(R (R Z2642 u113 113) u123 123),(R u65 Z126 65)⟩,⟨(R u106 Z500 106),Z1597,(R u57 Z3118 57),(R u106 Z500 106)⟩,⟨Z720,(R u101 Z1934 101),Z3579,Z720⟩,⟨(R u84 Z970 84),(R u62 Z2343 62),Z3883,(R u84 Z970 84)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1449 21),Z2795,(R u100 Z180 100)⟩,⟨Z529,(R Z1655 u92 92),(R Z3261 u125 125),Z529⟩,⟨Z781,(R u101 Z1997 101),Z3663,Z781⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2388,(R (R Z4166 u60 60) u124 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z298 u69 69),Z1540,(R Z2856 u117 117),(R Z298 u69 69)⟩,⟨Z557,(R u100 Z1797 100),Z3337,Z557⟩,⟨Z805,Z2051,Z3764,Z805⟩,⟨(R u21 Z1142 21),Z2417,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u84 Z1226 84),(R Z2484 u108 108),(R u65 Z68 65)⟩,⟨Z459,Z1580,(R u57 Z2928 57),Z459⟩,⟨Z648,(R u101 Z1889 101),Z3525,Z648⟩,⟨Z825,(R (R Z2222 u105 105) u123 123),Z3866,Z825⟩⟩,⟨⟨(R u65 Z130 65),Z1363,Z2647,(R u65 Z130 65)⟩,⟨Z513,Z1605,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z513⟩,⟨Z742,(R u101 Z1941 101),Z3615,Z742⟩,⟨Z982,(R u106 Z2356 106),(R (R Z3937 u60 60) u124 124),Z982⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1487 85),Z2811,(R u100 Z185 100)⟩,⟨Z541,(R (R (R Z1734 u33 33) u36 36) u42 42),Z3300,Z541⟩,⟨Z787,Z2019,Z3689,Z787⟩,⟨(R u21 Z1083 21),Z2392,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨Z344,Z1556,(R Z2881 u64 64),Z344⟩,⟨Z564,(R u100 Z1801 100),Z3353,Z564⟩,⟨Z809,(R u100 Z2056 100),Z3783,Z809⟩,⟨Z1182,Z2424,Z1182,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1213 84),Z2432,(R u65 Z19 65)⟩,⟨Z378,Z1561,Z2906,Z378⟩,⟨(R (R Z615 u92 92) u108 108),(R u100 Z1856 100),Z3433,(R (R Z615 u92 92) u108 108)⟩,⟨Z814,(R u106 Z2161 106),Z3792,Z814⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1248 57),(R (R u50 Z2562 50) u58 58),(R u1 Z91 1)⟩,⟨(R u26 Z476 26),Z1587,(R u57 Z3013 57),(R u26 Z476 26)⟩,⟨Z671,(R u37 Z1906 37),Z3568,Z671⟩,⟨(R u84 Z921 84),Z2299,Z3876,(R u84 Z921 84)⟩⟩,⟨⟨(R u84 Z173 84),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u100 (R u84 Z2692 84) 100),(R u84 Z173 84)⟩,⟨Z519,(R Z1630 u64 64),(R Z3235 u64 64),Z519⟩,⟨Z773,(R u37 Z1972 37),Z3632,Z773⟩,⟨(R (R u84 Z1039 84) u92 92),(R u106 Z2373 106),(R (R Z4062 u60 60) u124 124),(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨Z261,(R u26 Z1512 26),Z2823,Z261⟩,⟨Z546,Z1765,Z3318,Z546⟩,⟨Z792,(R u100 Z2042 100),Z3742,Z792⟩,⟨(R u85 Z1109 85),Z2409,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1217,Z2437,(R u1 Z36 1)⟩,⟨Z404,Z1566,Z2911,Z404⟩,⟨Z619,(R (R u100 Z1868 100) u108 108),Z3456,Z619⟩,⟨Z818,(R u44 Z2177 44),Z3829,Z818⟩⟩,⟨⟨(R u65 Z116 65),(R u26 Z1293 26),Z2616,(R u65 Z116 65)⟩,⟨(R u106 Z492 106),Z1592,(R u62 (R u57 Z3111 57) 62),(R u106 Z492 106)⟩,⟨Z715,(R u37 Z1912 37),Z3574,Z715⟩,⟨Z956,Z2329,Z3880,Z956⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u26 Z1397 26),(R u62 Z2768 62),(R u100 (R u84 Z177 84) 100)⟩,⟨Z524,Z1642,(R (R Z3258 u123 123) u125 125),Z524⟩,⟨Z778,(R u101 Z1988 101),Z3645,Z778⟩,⟨(R u85 Z1060 85),Z2385,(R (R Z4138 u60 60) u124 124),(R u85 Z1060 85)⟩⟩,⟨⟨Z288,(R u62 (R u26 Z1518 26) 62),Z2840,Z288⟩,⟨Z551,(R (R Z1787 u33 33) u36 36),Z3327,Z551⟩,⟨Z796,(R u100 Z2048 100),Z3761,Z796⟩,⟨(R u21 Z1131 21),Z2414,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1222,Z2477,(R u65 Z64 65)⟩,⟨(R u65 Z434 65),Z1573,(R u57 Z2924 57),(R u65 Z434 65)⟩,⟨(R Z644 u5 5),(R u37 Z1875 37),Z3521,(R Z644 u5 5)⟩,⟨Z822,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3835,Z822⟩⟩,⟨⟨(R u65 Z127 65),(R (R u26 Z1313 26) u58 58),(R Z2643 u113 113),(R u65 Z127 65)⟩,⟨(R u106 Z503 106),Z1598,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u106 Z503 106)⟩,⟨Z721,(R u101 Z1936 101),Z3610,Z721⟩,⟨(R u84 Z971 84),(R u62 Z2345 62),Z3884,(R u84 Z971 84)⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1452 21),(R (R (R Z2801 u114 114) u117 117) u126 126),(R u100 Z182 100)⟩,⟨Z531,(R Z1657 u92 92),(R (R Z3263 u123 123) u125 125),Z531⟩,⟨Z783,(R u101 Z1998 101),Z3665,Z783⟩,⟨(R u21 Z1077 21),Z2389,(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨Z331,(R (R Z1551 u90 90) u126 126),(R Z2858 u117 117),Z331⟩,⟨Z558,(R u100 Z1798 100),Z3339,Z558⟩,⟨Z806,Z2053,Z3776,Z806⟩,⟨(R u21 Z1144 21),Z2418,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u84 Z1227 84),(R Z2486 u108 108),(R u65 Z69 65)⟩,⟨(R u26 Z462 26),Z1583,(R (R u57 Z2929 57) u58 58),(R u26 Z462 26)⟩,⟨Z651,(R u101 Z1891 101),Z3545,Z651⟩,⟨Z827,(R u44 Z2230 44),Z3868,Z827⟩⟩,⟨⟨Z141,Z1364,(R u50 Z2648 50),Z141⟩,⟨Z515,Z1606,Z3211,Z515⟩,⟨Z751,Z1957,Z3617,Z751⟩,⟨(R Z988 u81 81),Z2359,(R (R Z3958 u60 60) u124 124),(R Z988 u81 81)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1500,Z2812,(R u100 (R u84 Z186 84) 100)⟩,⟨Z542,(R u106 (R u100 Z1749 100) 106),Z3310,Z542⟩,⟨Z788,Z2020,Z3716,Z788⟩,⟨(R u85 Z1105 85),Z2394,(R u85 Z1105 85),(R u85 Z1105 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1557,(R Z2883 u64 64),(R Z352 u69 69)⟩,⟨Z565,Z1808,Z3395,Z565⟩,⟨Z810,Z2057,Z3784,Z810⟩,⟨Z1196,Z2425,Z1196,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1214 84),Z2434,(R u65 Z21 65)⟩,⟨Z400,Z1562,Z2907,Z400⟩,⟨(R (R Z616 u92 92) u108 108),(R u100 Z1857 100),Z3437,(R (R Z616 u92 92) u108 108)⟩,⟨Z815,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3823,Z815⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1251 57),(R (R u50 Z2563 50) u58 58),(R u1 Z92 1)⟩,⟨(R Z481 u42 42),Z1588,(R u57 Z3014 57),(R Z481 u42 42)⟩,⟨Z694,(R u37 Z1907 37),Z3569,Z694⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u101 Z2304 101),Z3877,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2753,(R u100 Z174 100)⟩,⟨Z520,(R Z1631 u64 64),(R Z3236 u64 64),Z520⟩,⟨Z774,(R u101 Z1985 101),Z3639,Z774⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2379 u126 126),Z4070,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨Z262,(R u62 (R u26 Z1513 26) 62),Z2824,Z262⟩,⟨Z547,Z1782,Z3321,Z547⟩,⟨Z793,(R u100 Z2043 100),Z3749,Z793⟩,⟨(R u85 Z1111 85),Z2411,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z1219 84),(R u44 Z2446 44),(R u1 Z43 1)⟩,⟨Z405,Z1570,(R u57 Z2919 57),Z405⟩,⟨Z621,(R (R u100 Z1869 100) u108 108),Z3458,Z621⟩,⟨Z819,Z2196,Z3830,Z819⟩⟩,⟨⟨(R u65 Z118 65),(R (R u26 Z1310 26) u58 58),Z2618,(R u65 Z118 65)⟩,⟨Z496,Z1595,(R u62 (R u57 Z3112 57) 62),Z496⟩,⟨Z718,(R u101 Z1932 101),Z3575,Z718⟩,⟨(R (R Z957 u17 17) u20 20),(R u62 Z2332 62),Z3881,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨Z178,Z1400,(R u62 (R u50 Z2770 50) 62),Z178⟩,⟨Z525,(R Z1653 u92 92),(R (R Z3259 u123 123) u125 125),Z525⟩,⟨Z779,(R u101 Z1995 101),Z3649,Z779⟩,⟨(R u85 Z1062 85),Z2386,(R (R Z4151 u60 60) u124 124),(R u85 Z1062 85)⟩⟩,⟨⟨Z289,(R u62 (R u26 Z1519 26) 62),Z2849,Z289⟩,⟨Z554,(R (R Z1788 u33 33) u36 36),Z3328,Z554⟩,⟨Z797,(R u100 Z2049 100),Z3762,Z797⟩,⟨(R u21 Z1133 21),Z2415,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1223,(R Z2482 u108 108),(R u65 Z65 65)⟩,⟨(R u65 Z443 65),Z1574,(R u57 Z2925 57),(R u65 Z443 65)⟩,⟨Z645,(R u37 Z1879 37),Z3522,Z645⟩,⟨Z823,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3854,Z823⟩⟩,⟨⟨(R u65 Z128 65),(R (R u26 Z1314 26) u58 58),(R (R Z2644 u113 113) u123 123),(R u65 Z128 65)⟩,⟨(R Z506 u90 90),Z1599,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z506 u90 90)⟩,⟨Z723,(R u101 Z1938 101),Z3611,Z723⟩,⟨(R u84 Z972 84),(R u62 Z2349 62),Z3886,(R u84 Z972 84)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u21 Z1461 21),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u100 (R u84 Z183 84) 100)⟩,⟨Z532,(R Z1658 u92 92),Z3298,Z532⟩,⟨Z784,(R u101 Z2000 101),Z3668,Z784⟩,⟨(R u21 Z1078 21),Z2390,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨Z334,Z1553,Z2859,Z334⟩,⟨Z559,(R u100 Z1799 100),Z3341,Z559⟩,⟨Z807,(R u100 Z2054 100),Z3778,Z807⟩,⟨(R u85 Z1167 85),Z2420,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 (R u26 Z1239 26) 57),(R Z2487 u108 108),(R u65 Z70 65)⟩,⟨(R u26 Z465 26),Z1584,(R u57 Z3010 57),(R u26 Z465 26)⟩,⟨Z657,(R u101 Z1895 101),Z3563,Z657⟩,⟨Z883,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u60 60),Z3873,Z883⟩⟩,⟨⟨Z146,Z1365,(R u100 Z2679 100),Z146⟩,⟨Z516,Z1608,(R Z3232 u64 64),Z516⟩,⟨Z755,Z1958,Z3618,Z755⟩,⟨(R (R u84 Z1036 84) u92 92),(R u106 Z2362 106),Z3966,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u62 Z1504 62),Z2813,(R u100 (R u84 Z187 84) 100)⟩,⟨Z543,(R u100 Z1751 100),(R (R Z3312 u124 124) u126 126),Z543⟩,⟨Z789,Z2025,Z3718,Z789⟩,⟨(R u85 Z1106 85),Z2399,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z353,Z1558,(R Z2885 u64 64),Z353⟩,⟨Z586,(R Z1817 u97 97),Z3408,Z586⟩,⟨Z811,(R u57 Z2076 57),Z3786,Z811⟩,⟨Z1197,Z2426,Z1197,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1215 84),Z2435,(R u65 Z25 65)⟩,⟨Z401,Z1563,Z2908,Z401⟩,⟨(R (R Z617 u92 92) u108 108),(R (R u100 Z1865 100) u108 108),Z3439,(R (R Z617 u92 92) u108 108)⟩,⟨Z816,Z2170,Z3826,Z816⟩⟩,⟨⟨(R u1 Z102 1),(R u26 Z1289 26),Z2594,(R u1 Z102 1)⟩,⟨Z486,Z1589,(R u57 Z3015 57),Z486⟩,⟨Z695,(R u37 Z1909 37),Z3570,Z695⟩,⟨Z936,(R u101 Z2317 101),Z3878,Z936⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1393 u89 89) u123 123),(R u62 (R u50 Z2764 50) 62),(R u84 Z175 84)⟩,⟨Z521,(R Z1632 u64 64),Z3246,Z521⟩,⟨Z775,(R u101 Z1986 101),Z3641,Z775⟩,⟨(R (R u84 Z1041 84) u92 92),Z2382,(R (R Z4076 u60 60) u124 124),(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z284,(R u62 Z1515 62),Z2837,Z284⟩,⟨Z548,Z1783,Z3322,Z548⟩,⟨Z794,(R u100 Z2044 100),Z3756,Z794⟩,⟨(R u85 Z1112 85),Z2412,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1220 84),(R u44 Z2448 44),(R u1 Z45 1)⟩,⟨Z406,Z1571,(R u57 Z2922 57),Z406⟩,⟨Z622,(R (R u100 Z1870 100) u108 108),Z3501,Z622⟩,⟨Z820,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3832,Z820⟩⟩,⟨⟨(R u65 Z125 65),(R (R u26 Z1311 26) u58 58),(R (R Z2641 u113 113) u123 123),(R u65 Z125 65)⟩,⟨(R u106 Z498 106),Z1596,(R u57 Z3117 57),(R u106 Z498 106)⟩,⟨Z719,(R u101 Z1933 101),Z3577,Z719⟩,⟨(R u84 Z967 84),(R u62 Z2339 62),Z3882,(R u84 Z967 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u26 Z1406 26),(R u62 (R u50 Z2771 50) 62),(R u84 Z179 84)⟩,⟨Z528,(R Z1654 u92 92),(R (R Z3260 u123 123) u125 125),Z528⟩,⟨Z780,(R u101 Z1996 101),Z3661,Z780⟩,⟨(R u85 Z1066 85),Z2387,(R (R Z4162 u60 60) u124 124),(R u85 Z1066 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1529,(R Z2855 u117 117),(R Z296 u69 69)⟩,⟨Z556,(R u100 Z1796 100),Z3331,Z556⟩,⟨Z804,(R u100 Z2050 100),Z3763,Z804⟩,⟨(R u21 Z1140 21),Z2416,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u84 Z1225 84),(R Z2483 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z455 u89 89) u105 105),Z1579,(R u57 Z2927 57),(R (R Z455 u89 89) u105 105)⟩,⟨Z647,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3524,Z647⟩,⟨Z824,(R (R Z2221 u108 108) u123 123),Z3861,Z824⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R Z2645 u123 123),(R u65 Z129 65)⟩,⟨Z512,Z1603,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z512⟩,⟨Z724,(R u101 Z1940 101),Z3614,Z724⟩,⟨Z980,(R Z2351 u42 42),(R (R Z3915 u60 60) u124 124),Z980⟩⟩,⟨⟨(R u84 Z184 84),(R u85 Z1475 85),Z2806,(R u84 Z184 84)⟩,⟨Z539,Z1712,Z3299,Z539⟩,⟨Z785,Z2011,Z3670,Z785⟩,⟨(R u21 Z1079 21),Z2391,(R u21 Z1079 21),(R u21 Z1079 21)⟩⟩,⟨⟨Z335,Z1554,(R Z2880 u64 64),Z335⟩,⟨Z560,(R u100 Z1800 100),Z3351,Z560⟩,⟨Z808,(R u100 Z2055 100),Z3780,Z808⟩,⟨(R u85 Z1171 85),Z2421,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 (R u26 Z1242 26) 57),(R u57 (R u50 Z2490 50) 57),(R u65 Z71 65)⟩,⟨(R u26 Z471 26),Z1585,(R u57 Z3011 57),(R u26 Z471 26)⟩,⟨(R Z665 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3564,(R Z665 u69 69)⟩,⟨(R u50 (R u26 Z901 26) 50),Z2276,Z3874,(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨Z152,(R (R Z1388 u89 89) u92 92),(R u84 Z2680 84),Z152⟩,⟨Z517,(R Z1628 u64 64),(R Z3233 u64 64),Z517⟩,⟨Z768,(R u37 Z1959 37),Z3619,Z768⟩,⟨(R (R u84 Z1037 84) u92 92),(R u106 Z2366 106),Z3972,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨Z247,(R u62 (R u26 Z1507 26) 62),Z2814,Z247⟩,⟨Z544,(R u106 (R u100 Z1753 100) 106),(R (R Z3316 u124 124) u126 126),Z544⟩,⟨Z790,Z2031,Z3730,Z790⟩,⟨(R u85 Z1107 85),Z2400,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z365,Z1559,Z2896,Z365⟩,⟨(R Z613 u108 108),(R u100 Z1845 100),Z3412,(R Z613 u108 108)⟩,⟨Z812,(R u57 Z2080 57),Z3787,Z812⟩,⟨Z1202,Z2427,Z1202,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
