import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2724843 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 139103322218715) (lf 86871082516496)) (node (lf 918828892453707908) (lf 8120606761) (lf 62129454243881) (lf 1335382)) (node (lf 87971199090824) (lf 1597507) (lf 8121131061) (lf 1597566)) (node (lf 8265006124671624773776) (lf 7449747535) (lf 3375425) (lf 8265006124671624773776))) (node (node (lf 13221568645) (lf 11745419407) (lf 53332690001951) (lf 13087473688)) (node (lf 7674566190327676371080) (lf 68723570810925) (lf 1941739) (lf 109962437656616)) (node (lf 103914654638235) (lf 8412634141899923931268) (lf 140754468831452) (lf 983126)) (node (lf 125905424130181) (lf 101553901283135817486237712) (lf 3178833) (lf 125905424130181))) (node (node (lf 13355835527) (lf 132504104607919) (lf 123710025212065) (lf 105563585773596)) (node (lf 10537312403) (lf 139100905971869) (lf 9298240007368015970476) (lf 131953475846196)) (node (lf 8191210140627843104918) (lf 128107132035209) (lf 141303352131776) (lf 983147)) (node (lf 26940786663461) (lf 6107619411) (lf 3359079) (lf 26940786663461))) (node (node (lf 92919001325701) (lf 33538661834773) (lf 129757943210180) (lf 10604036126)) (node (lf 10268893331) (lf 35738356260913) (lf 13577312604388730732592) (lf 12885934144)) (node (lf 88521357631641) (lf 6241787981) (lf 3227943) (lf 88521357631641)) (node (lf 10994736881380318609442) (lf 8120885273) (lf 3375485) (lf 10994736881380318609442)))) (node (node (node (lf 1597573) (lf 15906349229) (lf 15101305037) (lf 109960827043856)) (node (lf 87420906365063) (lf 8120705049) (lf 66528037642341) (lf 1335398)) (node (lf 50029859676187) (lf 1630403) (lf 8523849851) (lf 13422608456)) (node (lf 1351843) (lf 16040730831) (lf 3506497) (lf 1351843))) (node (node (lf 13221666949) (lf 1450033) (lf 69825364451359) (lf 125354526933016)) (node (lf 7674638256168252833928) (lf 106115557187741) (lf 62129722662989) (lf 11275272232)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 1153060608667254972) (lf 15033221216)) (node (lf 6641602578041397330052) (lf 132506252353743) (lf 3178845) (lf 6641602578041397330052))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 141302345375905) (lf 125354795368476)) (node (lf 10537345173) (lf 1564735) (lf 62129856897103) (lf 12885450816)) (node (lf 18144022470673) (lf 1044949476249747592) (lf 3350935) (lf 16912449656)) (node (lf 7046832169) (lf 1605780) (lf 3506535) (lf 7046832169))) (node (node (lf 110511187435657) (lf 12617949348) (lf 1062977070777794724) (lf 11274616867)) (node (lf 10671546515) (lf 106115691421873) (lf 8892402629997261095088) (lf 1597526)) (node (lf 123705863954577) (lf 7315628109) (lf 3195179) (lf 123705863954577)) (node (lf 1532079) (lf 1794139) (lf 3473789) (lf 1532079)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 123709890863261) (lf 85772107743256)) (node (lf 113810124955783) (lf 94905178124558541550665754) (lf 132506789388489) (lf 983075)) (node (lf 120407194837147) (lf 55530505150469) (lf 2072701) (lf 138551887888456)) (node (lf 55528894308389) (lf 16040845519) (lf 3211591) (lf 55528894308389))) (node (node (lf 2617434119) (lf 35737416572945) (lf 123710025195679) (lf 131951596797976)) (node (lf 10403094675) (lf 106115557138605) (lf 68726792429645) (lf 12080144436)) (node (lf 86441664369572614550798358) (lf 109964519030918) (lf 1720444884026638398) (lf 138553498501216)) (node (lf 56628003282983) (lf 132506252353741) (lf 3473761) (lf 56628003282983))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 1153045214430625952) (lf 98966650126366)) (node (lf 99516339626117) (lf 12953575611) (lf 132507191861423) (lf 123158187999296)) (node (lf 35736342749201) (lf 1679555) (lf 3408145) (lf 35736342749201)) (node (lf 128104447402149) (lf 6376054855) (lf 3441009) (lf 128104447402149))) (node (node (lf 7379382255801213173892) (lf 1564839) (lf 13208337187768711561254) (lf 12885426211)) (node (lf 204809) (lf 141300197744801) (lf 1007733) (lf 1597542)) (node (lf 106113677893777) (lf 15906513101) (lf 3211569) (lf 106113677893777)) (node (lf 1417261) (lf 14832853147) (lf 3383707) (lf 1417261)))) (node (node (node (lf 78582687194285503361908741) (lf 7449600047) (lf 9298167940976811278492) (lf 92369177608216)) (node (lf 82209907429036952849072136) (lf 68723570860061) (lf 131957033566376) (lf 98967321215016)) (node (lf 1286173) (lf 13490495621) (lf 14020088513050138345532) (lf 835670)) (node (lf 99517413531813) (lf 62128917192777) (lf 3195211) (lf 99517413531813))) (node (node (lf 10134560903) (lf 91882494582086001678942224) (lf 122610177917086) (lf 86871887822876)) (node (lf 86321931657363) (lf 139101174472877) (lf 132507057823917) (lf 123157382692916)) (node (lf 105014166282395) (lf 99135754491495030974873608) (lf 141304224555201) (lf 15301804132)) (node (lf 11342766215) (lf 132505178546321) (lf 3391845) (lf 11342766215))) (node (node (lf 110511187370119) (lf 3959857203) (lf 107598678076773038304280612) (lf 109961766567966)) (node (lf 6641530511650192507012) (lf 12819226783) (lf 62129722499121) (lf 15772155968)) (node (lf 53328528777233) (lf 1794243) (lf 3522845) (lf 53328528777233)) (node (lf 1044931881915957412) (lf 8120967255) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 42333143965709) (lf 4362510377) (lf 57731273498697) (lf 1597603)) (node (lf 720660063086346376) (lf 1153027620231151792) (lf 811059) (lf 1597560)) (node (lf 123705863905425) (lf 14832738445) (lf 3522869) (lf 123705863905425)) (node (lf 3020201997) (lf 68725987057693) (lf 3506559) (lf 3020201997))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 123709890977949) (lf 92368640737296)) (node (lf 17043571204103) (lf 8120606745) (lf 66527500755017) (lf 15033172003)) (node (lf 1269787) (lf 565315) (lf 8389566565) (lf 13422477384)) (node (lf 1335331) (lf 6375989319) (lf 3408193) (lf 1335331))) (node (node (lf 10000375941) (lf 16040452263) (lf 69825498701903) (lf 109961363914776)) (node (lf 7674638247921714299016) (lf 68723570810909) (lf 1958123) (lf 11274993704)) (node (lf 86322065875085) (lf 1630279) (lf 140754468831420) (lf 16912449622)) (node (lf 99517413499013) (lf 123709085573321) (lf 3359063) (lf 99517413499013))) (node (node (lf 11208417415) (lf 132503030849681) (lf 141302345490593) (lf 13087506460)) (node (lf 12147925139) (lf 7084401006900703232156) (lf 9298226494919463764140) (lf 12080578612)) (node (lf 8191210140627843072142) (lf 1044949476249747652) (lf 3227907) (lf 1925240)) (node (lf 2751782949) (lf 14832672917) (lf 3408231) (lf 2751782949))) (node (node (lf 110511187370117) (lf 4094074917) (lf 129757943210148) (lf 131951999451166)) (node (lf 87421443301511) (lf 4362592305) (lf 141303419347121) (lf 13422362691)) (node (lf 88521357631633) (lf 5436448781) (lf 3309863) (lf 88521357631633)) (node (lf 1433773) (lf 8120967241) (lf 3391869) (lf 1433773)))) (node (node (node (lf 1204359) (lf 15906218125) (lf 16980386013) (lf 9664380944)) (node (lf 96216999387271) (lf 8120508441) (lf 62129454227497) (lf 1925155)) (node (lf 32437673615379) (lf 1613893) (lf 8389615675) (lf 13422649416)) (node (lf 1368227) (lf 14027448463) (lf 3522881) (lf 1368227))) (node (node (lf 13221798021) (lf 35737416622097) (lf 69825364418639) (lf 10201382936)) (node (lf 1543675923) (lf 139101174472891) (lf 62129722662957) (lf 138549740404776)) (node (lf 1302559) (lf 56630687883271) (lf 1720444884832075870) (lf 15772418144)) (node (lf 8412490009117514285188) (lf 123709085573265) (lf 3318163) (lf 8412490009117514285188))) (node (node (lf 1122313) (lf 106114751766673) (lf 1153045214564942032) (lf 10469965852)) (node (lf 99516071190661) (lf 69823350956063) (lf 69826572574767) (lf 13087801408)) (node (lf 35736342749213) (lf 1044949476249731208) (lf 3375365) (lf 1032312)) (node (lf 89464347790445215167578120) (lf 14765555860) (lf 3195245) (lf 89464347790445215167578120))) (node (node (lf 110512261177481) (lf 12617949332) (lf 61029942616103) (lf 11275624488)) (node (lf 10671546503) (lf 106115691421857) (lf 9445818464107209818288) (lf 15033172035)) (node (lf 123708011454623) (lf 6241755149) (lf 3244331) (lf 123708011454623)) (node (lf 1532067) (lf 6241869907) (lf 3506557) (lf 1532067)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 16980353229) (lf 86871619387416)) (node (lf 927828394321764486) (lf 12819341499) (lf 132506789388457) (lf 1335416)) (node (lf 102815008776339) (lf 11953832472922519257092) (lf 14020088513050675347548) (lf 13422805064)) (node (lf 55528894341157) (lf 8781650092566125265038) (lf 3424585) (lf 55528894341157))) (node (node (lf 4764917767) (lf 62126769446953) (lf 123710025097375) (lf 10201530392)) (node (lf 10403111059) (lf 106115557138589) (lf 68726792429613) (lf 13087703092)) (node (lf 86441664369572614550798350) (lf 113263053914246) (lf 14093884496544365527102) (lf 15033417824)) (node (lf 10846892702916925472774) (lf 123709085556881) (lf 3490145) (lf 10846892702916925472774))) (node (node (lf 92918464454791) (lf 132504104607913) (lf 6913040483) (lf 105563719991326)) (node (lf 10537312389) (lf 12953575599) (lf 131957436268750) (lf 125357211287616)) (node (lf 53330676293663) (lf 1794253) (lf 3440913) (lf 53330676293663)) (node (lf 97318121808009) (lf 5839052823) (lf 3457393) (lf 97318121808009))) (node (node (lf 7379454313395251101828) (lf 1564823) (lf 1908841) (lf 12886237248)) (node (lf 88520954929301) (lf 106115557105825) (lf 1007715) (lf 1925315)) (node (lf 123705863938193) (lf 14832738501) (lf 3244337) (lf 123705863938193)) (node (lf 3288703013) (lf 122060556427418) (lf 3408255) (lf 3288703013)))) (node (node (node (lf 9463472261) (lf 11879702695) (lf 1826911) (lf 98966247473176)) (node (lf 82209907429036952849055752) (lf 35738221977629) (lf 893035) (lf 105564391079976)) (node (lf 85835946946058649289785356) (lf 125907571875973) (lf 14020088509751603462204) (lf 876630)) (node (lf 125905692598437) (lf 53331750363153) (lf 3244363) (lf 125905692598437))) (node (node (lf 11208302727) (lf 106114751783081) (lf 1843297) (lf 10940022812)) (node (lf 99516071190675) (lf 139101174472861) (lf 139104396091565) (lf 125356405981236)) (node (lf 122608365609119) (lf 128107132035271) (lf 141303419248833) (lf 138553766936676)) (node (lf 11745419399) (lf 132506252353681) (lf 3424613) (lf 11745419399))) (node (node (lf 110512261111943) (lf 1482805) (lf 107598678058756990325784612) (lf 10603905054)) (node (lf 1237015) (lf 864796144299262110) (lf 13577312605488510992464) (lf 131954281152576)) (node (lf 35736342700049) (lf 1925339) (lf 3440927) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 6510272537) (lf 3449251) (lf 1044928033423917192))) (node (node (lf 86321394720901) (lf 4362510361) (lf 57731273498665) (lf 13422362659)) (node (lf 87971199107220) (lf 1153027620231151776) (lf 13651140117477859147826) (lf 16912449603)) (node (lf 123708011454617) (lf 15906480269) (lf 3211577) (lf 123708011454617)) (node (lf 11879686309) (lf 68725718491165) (lf 3539327) (lf 11879686309))))) (node (node (node (node (lf 1204357) (lf 15906218149) (lf 16980353243) (lf 98965710602256)) (node (lf 25840603766799) (lf 4362412057) (lf 66527500754985) (lf 15033720928)) (node (lf 17044376608787) (lf 581699) (lf 8389566517) (lf 123158724870216)) (node (lf 303139) (lf 14027448519) (lf 3440961) (lf 303139))) (node (node (lf 13221601413) (lf 16040583343) (lf 69825498701855) (lf 10201251864)) (node (lf 7674638256168252850316) (lf 68723570745373) (lf 1941613) (lf 123156577386536)) (node (lf 121508719763613) (lf 56630687899719) (lf 140754468700348) (lf 1032278)) (node (lf 125906229502117) (lf 132505178595529) (lf 3424599) (lf 125906229502117))) (node (node (lf 13355901063) (lf 106114751766697) (lf 123709890896033) (lf 109961632350236)) (node (lf 86321931657349) (lf 9298023808194401632412) (lf 1957999) (lf 138550545711156)) (node (lf 1318945) (lf 936859236700815496) (lf 3252619) (lf 16107110512)) (node (lf 3288670247) (lf 1802436) (lf 3424615) (lf 3288670247))) (node (node (lf 110512261111941) (lf 93091568025196665124454420) (lf 127558718357668) (lf 10604183582)) (node (lf 10671562903) (lf 4362575921) (lf 9445818464107210014928) (lf 13423370312)) (node (lf 106113677910169) (lf 6241755205) (lf 3375401) (lf 106113677910169)) (node (lf 1417379) (lf 8120967193) (lf 3416479) (lf 1417379)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 15101304989) (lf 123154966773776)) (node (lf 96217938927759) (lf 1405158271601672216) (lf 66527500738633) (lf 1925283)) (node (lf 87421711769747) (lf 55530505183301) (lf 8523833435) (lf 131954818023496)) (node (lf 1351717) (lf 14966972615) (lf 3547567) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 35737416605713) (lf 69825364418591) (lf 10201423896)) (node (lf 1812111379) (lf 103916399665309) (lf 68727060930637) (lf 11275321384)) (node (lf 17044242358287) (lf 98530627489893313900199942) (lf 1720444884832075838) (lf 131956428636256)) (node (lf 8412526040113556504708) (lf 123709085556937) (lf 3375457) (lf 8412526040113556504708))) (node (node (lf 22541129293829) (lf 132504104607917) (lf 1153045214564941984) (lf 10940039198)) (node (lf 10268876933) (lf 69823216705567) (lf 69826438291535) (lf 109964048269376)) (node (lf 53328528793629) (lf 12175328519692063703106) (lf 3416479) (lf 53328528793629)) (node (lf 97318121824421) (lf 14765555860) (lf 3375473) (lf 97318121824421))) (node (node (lf 110512261243017) (lf 12148048020) (lf 13208364209916567371846) (lf 12080021539)) (node (lf 711652314142883974) (lf 141300197744829) (lf 9445818464106941382832) (lf 15033983072)) (node (lf 106113677893785) (lf 14027432133) (lf 3309867) (lf 106113677893785)) (node (lf 1925307) (lf 104576584825608357357961242) (lf 3539325) (lf 1925307)))) (node (node (node (lf 873787397950718084) (lf 3154436111) (lf 14832738461) (lf 10200834072)) (node (lf 1187857) (lf 12685107355) (lf 128108474212521) (lf 16912769148)) (node (lf 837756402579759250) (lf 13758963909) (lf 14020088513050675347516) (lf 15033172054)) (node (lf 55528894275589) (lf 1712209) (lf 3490121) (lf 55528894275589))) (node (node (lf 4765048839) (lf 62125695639569) (lf 123160269373598) (lf 138548666662936)) (node (lf 84672462880915) (lf 139101174472885) (lf 110016824881924623630434348) (lf 109963242962996)) (node (lf 86441664369572614550765582) (lf 1646665) (lf 141304224686305) (lf 15301656676)) (node (lf 11745435815) (lf 132506252353737) (lf 3514795) (lf 11745435815))) (node (node (lf 110510650499207) (lf 132503030800529) (lf 1876069) (lf 10603749406)) (node (lf 12147990677) (lf 12953575583) (lf 131407344681134) (lf 12885737536)) (node (lf 35736342732825) (lf 1695939) (lf 3457297) (lf 35736342732825)) (node (lf 128104447385737) (lf 12617996332616565440534) (lf 3482023) (lf 128104447385737))) (node (node (lf 15944059559941) (lf 1368215) (lf 62129454243941) (lf 1597475)) (node (lf 88520954929289) (lf 141300197728417) (lf 1007699) (lf 16107724912)) (node (lf 123708011454621) (lf 13758931085) (lf 3391797) (lf 123708011454621)) (node (lf 4094042157) (lf 1810525) (lf 3441023) (lf 4094042157)))) (node (node (node (lf 10000343173) (lf 12819243183) (lf 69825498701915) (lf 105563317338136)) (node (lf 114910844690577) (lf 68723839311925) (lf 909419) (lf 11274838056)) (node (lf 85837127663781805736280084) (lf 15369609413) (lf 141304224653533) (lf 1925206)) (node (lf 99517145063557) (lf 62127843385361) (lf 3293515) (lf 99517145063557))) (node (node (lf 13355786375) (lf 132503030849705) (lf 12986944728738600452128) (lf 92369446043676)) (node (lf 10268876947) (lf 103915996946589) (lf 139104127590573) (lf 12080431156)) (node (lf 7010483411371519295630) (lf 128106595147913) (lf 141304157569248) (lf 16107044966)) (node (lf 783718705347707014) (lf 8855378520966094717072) (lf 3457381) (lf 783718705347707014))) (node (node (lf 84122371432581) (lf 4094074931) (lf 130307766132901) (lf 123155906297886)) (node (lf 47830836387863) (lf 1581121) (lf 13577312605488510992432) (lf 12885884992)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 3522847) (lf 53330676293657)) (node (lf 1044931881915957384) (lf 8120885321) (lf 3187075) (lf 1044931881915957384))) (node (node (lf 95118293082253) (lf 8120705077) (lf 66528037642343) (lf 13423108168)) (node (lf 84122707067016) (lf 1153027620231053472) (lf 8389599349) (lf 16913031292)) (node (lf 123708011454609) (lf 1695823) (lf 3391803) (lf 123708011454609)) (node (lf 12685025453) (lf 12839366271999406604316) (lf 83572547584016) (lf 12685025453))))) (node (node (node (node (lf 1335429) (lf 12684992653) (lf 14832853149) (lf 105562780467216)) (node (lf 43432789811215) (lf 8120705065) (lf 57731273269289) (lf 15302156388)) (node (lf 32437673631771) (lf 1614019) (lf 7852564533) (lf 125357748158536)) (node (lf 319523) (lf 14966989007) (lf 3473729) (lf 319523))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 69825364451415) (lf 123155503644696)) (node (lf 7674638256168252850312) (lf 106115557187765) (lf 68727060930661) (lf 131952670539816)) (node (lf 121506572181645) (lf 56629748359175) (lf 139104060407996) (lf 125359358771296)) (node (lf 125906229436549) (lf 114912858284177) (lf 3490139) (lf 125906229436549))) (node (node (lf 13356032135) (lf 97318390276241) (lf 141302345474209) (lf 10469687324)) (node (lf 99516339658901) (lf 9298010295745849426076) (lf 69826572574823) (lf 12080627764)) (node (lf 18144022470681) (lf 1044945627757707400) (lf 3293443) (lf 138554572243056)) (node (lf 3288670245) (lf 1802388) (lf 3457383) (lf 3288670245))) (node (node (lf 92919001391241) (lf 103915996881045) (lf 129757741613220) (lf 10604232734)) (node (lf 10268893319) (lf 11806208975238779502624) (lf 9445818464107210014896) (lf 704579)) (node (lf 123705863954585) (lf 7315497029) (lf 3162411) (lf 123705863954585)) (node (lf 1532077) (lf 8120770585) (lf 3441021) (lf 1532077)))) (node (node (node (lf 1597575) (lf 4228259887) (lf 139103322218701) (lf 9664659472)) (node (lf 113810124972175) (lf 4228358203) (lf 66528037642313) (lf 16107462768)) (node (lf 102815008792731) (lf 55530236715013) (lf 8523833403) (lf 13422755912)) (node (lf 29139809902597) (lf 16040714439) (lf 3227973) (lf 29139809902597))) (node (node (lf 2617368583) (lf 62126769446957) (lf 69825364353055) (lf 15771828248)) (node (lf 10134659219) (lf 139100906021045) (lf 68727060930605) (lf 105565196386356)) (node (lf 34636696870927) (lf 113812943986823) (lf 1720444884831944766) (lf 15033368672)) (node (lf 1368103) (lf 132505178579145) (lf 3408225) (lf 1368103))) (node (node (lf 22541666230281) (lf 132503030833297) (lf 1153045214564843680) (lf 92369580261406)) (node (lf 12147957909) (lf 69823216607263) (lf 69826438291503) (lf 12885606464)) (node (lf 35736342749209) (lf 1695949) (lf 3547567) (lf 35736342749209)) (node (lf 92919941079177) (lf 5839151175) (lf 3408241) (lf 92919941079177))) (node (node (lf 6198790635083801870468) (lf 103366241058964) (lf 13208364209916567371814) (lf 12080930868)) (node (lf 1253401) (lf 106115691323553) (lf 9445818463007429755056) (lf 15302418532)) (node (lf 123705863938201) (lf 14832771277) (lf 3326251) (lf 123705863938201)) (node (lf 1053944579064430754) (lf 14967087323) (lf 3359103) (lf 1053944579064430754)))) (node (node (node (lf 4630814725) (lf 7449468967) (lf 16980353181) (lf 10939990040)) (node (lf 82208726765350394861289480) (lf 1548349) (lf 132506789159081) (lf 1335422)) (node (lf 981886983952629915) (lf 15369576645) (lf 14020088513050675216444) (lf 15301640278)) (node (lf 88253503491431971867082756) (lf 53331750395977) (lf 3162443) (lf 88253503491431971867082756))) (node (node (lf 9597689991) (lf 62126769446929) (lf 123160269275294) (lf 10201579544)) (node (lf 1220629) (lf 106115557073053) (lf 139104396091621) (lf 12080300084)) (node (lf 88521357615255) (lf 44535120453701) (lf 141304224686273) (lf 131956697071716)) (node (lf 96218610196615) (lf 123709085524113) (lf 3375461) (lf 96218610196615))) (node (node (lf 92919001325703) (lf 8855301943827497320592) (lf 107598678076773038304280644) (lf 13087522846)) (node (lf 12147925125) (lf 12819325087) (lf 1974385) (lf 12885778496)) (node (lf 35736342732817) (lf 1794255) (lf 3440925) (lf 35736342732817)) (node (lf 792726454291169416) (lf 6510272585) (lf 3391859) (lf 792726454291169416))) (node (node (lf 24740957921293) (lf 12752044182) (lf 66527500755045) (lf 1335363)) (node (lf 88520954912905) (lf 869299194305052832) (lf 1007667) (lf 983107)) (node (lf 106113677861009) (lf 15906611405) (lf 3506485) (lf 106113677861009)) (node (lf 7315267629) (lf 68725718605853) (lf 3473791) (lf 7315267629)))) (node (node (node (lf 11074084997) (lf 12819226791) (lf 69825498701911) (lf 10201096216)) (node (lf 6493974569610265067656) (lf 68723839311901) (lf 876643) (lf 13087604776)) (node (lf 85837127663781805736230924) (lf 15369543813) (lf 139104127525053) (lf 16107044950)) (node (lf 125906229469349) (lf 62128917192721) (lf 3342667) (lf 125906229469349))) (node (node (lf 10134610055) (lf 106114751783057) (lf 141302345490653) (lf 98966515908636)) (node (lf 99516339626131) (lf 139100905971885) (lf 8855504637150434525356) (lf 15772057652)) (node (lf 8191075032088930599054) (lf 128106595131529) (lf 141304157569216) (lf 983142)) (node (lf 1384489) (lf 8855446076609906966672) (lf 3539301) (lf 1384489))) (node (node (lf 110510650499205) (lf 3557187621) (lf 130307497435301) (lf 125354929586206)) (node (lf 87421443301523) (lf 4362592317) (lf 13577312605488242360368) (lf 138551351017536)) (node (lf 53330676293649) (lf 5436448837) (lf 3178789) (lf 53330676293649)) (node (lf 1044931881915941000) (lf 5839069209) (lf 3219847) (lf 1044931881915941000))) (node (node (lf 112710479126669) (lf 3557105689) (lf 62129454243913) (lf 704547)) (node (lf 87971199107208) (lf 1153027620096835744) (lf 8121131109) (lf 1032259)) (node (lf 7084274890716363292816) (lf 5436465223) (lf 3440955) (lf 7084274890716363292816)) (node (lf 11879686285) (lf 15101305051) (lf 85771570872336) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3636783d90da1 0x1d3e028805d0029 0x3440d182bd04dd 0x1d46284852e8347) (w 0x5227ac4f50a5d 0x16e23a9c05900c6 0x1d5e2e787558bca 0x178a2d1c5f10b45)) (q (w 0x1d6e2d787598bca 0xc823aec4c70a59 0xf141e384b70052 0x10c41ae475f8a42) (w 0x32c00a47618866 0x17c42f747638176 0x14bc3b3c5e10ecb 0x1da6284842d0a2e))) (q (q (w 0x35c3b5c3190791 0x1dbe3ac85ce8edb 0x3fa3b8c4db0a26 0x59407f477382ce) (w 0x1dde229846c8eeb 0x137a3bcc0cf078d 0x1254230477b88fa 0x16ce2da85b28efb)) (q (w 0x16023bfc3150789 0x17c42f047818be2 0x18fe067863e8f07 0xf32122c24503dd) (w 0x94c17f4785862a 0x1e261da84508f0f 0x1ad23c5c0cf0d31 0x17c42e6478d819e)))) (q (q (q (w 0x1e4606786c28f1f 0x13823c9c0cf0d8d 0x16ac2ce44e18eae 0x7841a6856d8ada) (w 0x1e56061826a8b3b 0xbe23cbc0c30029 0xad4292479984a6 0x7842a4856e8f37)) (q (w 0x15be02381da8a93 0x18fa3cec1b904ed 0x105c1e3463f8192 0xd1c1b683488f3f) (w 0x1e8e0fd81ee8f43 0x522bac5e50ae9 0x9aa3d2c6930df2 0x9da160c0d50582))) (q (q (w 0x1e042f747a7836a 0x1ae40bd86ae8f03 0x1c540bd86ce8f53 0x1eb61d1835c8f57) (w 0x76a221c4430a49 0x14a23d7c1890316 0xffc1ae47b1894a 0x17c42e047b38812)) (q (w 0x14ba3dbc5b70f6b 0x125c34747b98a1a 0x1e3c2f747bb8f5e 0x131c298877b0f1f) (w 0x1ef63c7852c8ef7 0xd723dfc38f09a9 0x11441c683ef06e6 0x94c17e43ef889e))))) (q (q (q (q (w 0x12ec12484ee8f83 0x5b406381008493 0x193432b8014818f 0x39c07080148caf) (w 0x125c12981dc8f87 0x1f1e38087c28f8b 0x1e5a3e4c5db0bcd 0xfe428b479781ae)) (q (w 0x1f360ac843c8f97 0xbda034c06901fd 0x4023e7c21f0436 0xc5c23247d1818a) (w 0x16962ed85a48fa7 0x1f5616682cf03c1 0x42b585d90a85 0x119410284c08faf))) (q (q (w 0x8140ef47d988c2 0x7ba3edc4c10402 0x145a3eec2af057e 0x11622a6c54d0bc6) (w 0x2fc13547df89e6 0x1f8e28485168fc3 0x13923f2c2d105f5 0x139426184ed0402)) (q (w 0x15142a1800089cb 0x87c10d82f88a87 0x13b41b884c28a8b 0x43c0a047e789ce) (w 0x5061b38512821f 0x7822a7c54f0af1 0x69413445798fae 0x15ae2b581e08faf)))) (q (q (q (w 0x7ba2cdc59b0699 0xab40f747e9854e 0x17542e942ad857a 0x9aa3f5c5b10ba7) (w 0x80c13547ed804e 0x1fc627b852e8fdf 0xf1a3f9c3f5078d 0x1f405247f58f2e)) (q (w 0x93e12780a48fef 0x3043fcc10d0169 0x1ff625385128ff7 0xb9a3ffc06d0201) (w 0xa8c3204801846e 0x1fa615887e89007 0x1372402c2030589 0x16da403c52b0f1e))) (q (q (w 0xb2c29748098be2 0x1ef426e480b885a 0x9b401583c88f7b 0x54407c797101b) (w 0x1fb63f682689023 0x204607480eb1021 0x1be434982d504ee 0x2056263852a9027)) (q (w 0x1d1429d83b509d5 0x167240bc4c5098e 0xd9c40cc1070212 0x116c22c81310362) (w 0x15942db855d0396 0x17bc2fd85f10b1a 0x1d2428485030a66 0xdf41c8844b0816)))))) (q (q (q (q (q (w 0x1bdc3a1874109aa 0x11ec229874b0d22 0x20242f741cb8e7e 0x1424281853308b6) (w 0xc2c1e185290e92 0x72c27584990686 0x11ec229874b037e 0x13720e5c73f0e72)) (q (w 0x17bc25385f10b9a 0x14ec29887490e8a 0x1e3c26f45658a72 0x14a43a487511013) (w 0xe541da84450e8a 0x205c2b282ff0396 0x11ec1ef80f10e1e 0x7ec0d2842d0e72))) (q (q (w 0x7bc3a581f1040a 0x1d0c16482d105a6 0x63406e873f0d26 0x354325814704d2) (w 0xa2c13f86c304d6 0xc5c24c834881e3 0x11241e283df0e1e 0xbe417b853b088e)) (q (w 0xffc3d641cb837e 0xc5c1e283450812 0x1eb61ef870e8893 0x72c0fd81ab0892) (w 0x3c413b80390397 0x9a4135879701ae 0x1be43498743037e 0x9fc36188130cca)))) (q (q (q (w 0x1e5c1e4481b8516 0x207622483170072 0xd141a383b50931 0x2086404852a903f) (w 0xe541da8745098e 0x15b43ea48238a12 0x15b603c8077069a 0x15b408d812f012d)) (q (w 0x17942ed85510aae 0x70c22d85b90b76 0x11b423785330652 0x114c21685c10bde) (w 0x17d4295409788f6 0x70c23785c50bb6 0x25c2f885b708b6 0x183c1ae804f07d2))) (q (q (w 0x13ac40b80a309a2 0xd2424c853b0482 0xc2c18a84c30102 0x35c01c803f103e) (w 0x1d040df80b70f2e 0x1bdc37c86930e86 0x51c13f86c30d22 0x140c22985090c96)) (q (w 0x10b439c847b1046 0x13e145873f0e92 0x9b41e483190355 0xf7c387881d009e) (w 0xac416982770e96 0xa5c15a82b30fd2 0x6fc40986651036 0x1b7437c86930e86))))) (q (q (q (q (w 0x1c84145827f0d86 0x176c2fa404f8516 0x78c0f382da812f 0x1400180ec8147) (w 0x46e3e485ba81db 0xa2c390412f8a2a 0xb540788664828f 0x9fc361821f0fd2)) (q (w 0x3c614587430316 0x203a0f3c43f078d 0xffc1e342db8df2 0x50a21fc1e9022e) (w 0x10fc0b582fd03ce 0xacc16d87a5016a 0x1e5c10d822104d6 0x1be40c581bf037a))) (q (q (w 0x1fa40e5826883cf 0x79c001803b0376 0x1be43a1818b037e 0x1b7436180f104ea) (w 0x51c027828b04fe 0xaa415b81ee809f 0x51e3c185c081e3 0x114c253846f0a2a)) (q (w 0xa2c3a541cb8a06 0xade3cb826a8553 0x9a405780270f49 0x133c2ce42db84d6) (w 0xc5c1e4443f899a 0x155e34987970aa3 0x176c28485f50a65 0x11b429185c50e92)))) (q (q (q (w 0x205c229847b0aca 0x69410281fb0e72 0x10b40f787e904d2 0x199416482d105a6) (w 0x1a4c3a1881304ee 0x1a4c18487968acb 0xf2401581aa8adb 0x155e13686930aae)) (q (w 0x11c0de81e30ada 0xc2419181bf0aca 0x1c843d6873f0d26 0x15b415885568acb) (w 0x159402282db0662 0xaa4184828b037e 0xa2c13f86c3009e 0x13742ed85d0809f))) (q (q (w 0x13c36e42a98b8a 0xaa4237404f8516 0x131c0e542a9894e 0x131c15442db8a12) (w 0x7c13642a988a6 0x3ea198c0cb0202 0x1d5c26e4557819e 0xb4c078456588b2)) (q (w 0x1f922b6c2fd05fe 0x93412081ef01e2 0x13cc23645c18ada 0x1e0e067826c8ba3) (w 0x1f2620783ad08a1 0x15922ddc5db0b75 0xaa428184a70386 0x17122b2c4c708a6))))))) (q (q (q (q (q (q (w 0x1f562998097812e 0x19423f2c5091041 0x1d8635986bf0ec2 0x13522e3c5d50b8d) (w 0x203e22784eb0722 0x20623e8c0630fa1 0x2142bc481b810a 0x4d408381050106)) (q (w 0x1452041c1490262 0x17542de4105894e 0x3fc00e80fa8af3 0x40401083c88b7b) (w 0xa4c4024821819a 0x9aa402c26d04d6 0xfd43bc4823819e 0x3ec05d874e904b))) (q (q (w 0xbf2413c17901fe 0x9340f748298436 0xbec17f82d105a6 0x10b440886129057) (w 0x116c0e1846e9023 0x17c42ed85b70b8a 0x131429585ef0bea 0x15943188241044e)) (q (w 0x188c18b862908a6 0xfc309842d07ba 0xf143cb830b01d6 0x186c3108617078e) (w 0x189428484fd0502 0xb4c13b862b090a 0x13ac24884c28387 0x18c429d824109da)))) (q (q (q (w 0x20b631784c5098e 0x17cc41688110a55 0x178c31185e50746 0xffc28b835d07ba) (w 0x185c0e183f50812 0xa0430d862f0c42 0x189431a850909fa 0x70e16982770c56)) (q (w 0x6ac1ee83170c45 0x9b42f1c3c90056 0x18940e181bb0f2e 0x186c3108617037e) (w 0x1fa415882970502 0x186c15a86170c5e 0x70e31b86330502 0x15143e784470fe9))) (q (q (w 0x186c31086170376 0x207431145458502 0x18bc310861707ba 0x204620585248feb) (w 0x1143fa482d8a72 0x189400a81ab105f 0x1fb413580af04d2 0x78c169854504ee)) (q (w 0x186c3108617037e 0xb440f745458502 0xb4441782769063 0x18bc30b81a503de) (w 0xf4c40c8130905f 0x1314237846d0362 0x11141ae84eb06fa 0xc2c1e2840907fe))))) (q (q (q (q (w 0x171422c845b0962 0x16342ed85b70aba 0x17bc2fd85f50be2 0xb24309842d0a5e) (w 0xbfc17c814502d6 0x7ec10286310a76 0x6ac229856503e2 0x354308882f0c52)) (q (w 0x20b431a84fd0a12 0x9a41358625031a 0x187c3108617037e 0x186c30a862f0c5a) (w 0x121400185450502 0x1d418880188363 0x2140418819009a 0x4c409a85fd010e))) (q (q (w 0x18b430f814502fa 0x6c431540198c2a 0x188430b82b6809b 0xa0430d8637009a) (w 0x1d6185845a809b 0x18cc0e182710099 0x6c629d82f8810b 0x6ac15481fb0c62)) (q (w 0x188a15bc6170c52 0xadc224831187ba 0x20b431b86250c6a 0xec023862b090a) (w 0x9a41358027037a 0x151402681af010a 0x18cc140861b0386 0x185c310862f0c3a)))) (q (q (q (w 0x1f0a026c04f037e 0x5ec07d404f8662 0x70e0678275010b 0x1dea15bc4b70a45) (w 0x8743d1437d873a 0x9cc0bd85568893 0x151606783c8890b 0x121413b87c3060e)) (q (w 0x3ea242c17b0662 0xdc4228477b8f22 0x12441da84ec8f47 0x47c03b8818905f) (w 0x151203bc149023a 0x9043f44833862e 0x70e0e18484906b 0x3843b1874f0201))) (q (q (w 0x1fa2242c82701ce 0x20de17f82fd05a6 0x1c8241cc08d0285 0x16042f885ef1016) (w 0x1b7428482cb05ce 0x5143a5883b8cca 0x5bc325829f02ce 0x1da241ec1c30dba)) (q (w 0x7a4162483f8596 0x210e0d3826c9083 0x96c3bd86f9009d 0x102c1e3404f907a) (w 0xe4a422c0f3107b 0x134400a803d006e 0x110408b835d016a 0x14842078401088a)))))) (q (q (q (q (q (w 0x1e042984037896e 0x6aa1c9c4c705ce 0x3f4136801f006e 0xde0f7816f02ce) (w 0x10b41c987450f22 0xb2c422873f0e42 0xa5c15f82af0e96 0x1be43a1825b037e)) (q (w 0x13c3a481c30dba 0x11160b38665028a 0x6aa268c4bb0a45 0xade13484d1056e) (w 0x10b426e878f0a61 0x1c842528481098e 0xadc3a285230e7e 0x199436e81bf0596))) (q (q (w 0x111413580cb0e96 0x13c3a481c302ce 0xcc43e1877a809f 0x13e37c825b009e) (w 0x8c430781790909 0x70c36e86f9009e 0xade229846e809f 0x39c3b1880d0f85)) (q (w 0x13c14381c30d96 0xd0c0f487be888b 0x13bc25b845f058a 0x80c1da882f0922) (w 0xa4c01b82c488bf 0x117c039803b04ee 0x9ac101801f0356 0x5bc41380fd04da)))) (q (q (q (w 0x1b6c36c86cb019e 0x181c0df8229046a 0xa1c3658445104e 0x1de2039c1c3009e) (w 0xabc05a81170802 0xabe135816f02ce 0xabc16282950169 0x9ac136820302de)) (q (w 0x10b41be86da855f 0xb1436a86cf006e 0x1b3413b82c90526 0xabc00a87530076) (w 0x9b41358203003e 0x181c36c81bf01fa 0x194c0b786cb104e 0xa1c22280cf02ce))) (q (q (w 0xde039804f0386 0x1b82039c7ef04d9 0x70c0278287006e 0xe4a01bc4450aae) (w 0xf1a027c42d0596 0x1d8c19882af888e 0x1b2c1bec0e70f86 0x6bc1648276888b)) (q (w 0x111415780fa88bf 0x111626384dc855f 0xdf2157c0cf055d 0x14d43a2437d8df2) (w 0xa5c41d804f0e92 0x19940a2826b0e7e 0x1e443a580fb02ce 0xdf4413860f0462))))) (q (q (q (q (w 0x1c8437c82af04b6 0xdc0e182af050e 0x70e2238100806f 0xb9c118c58d0b15) (w 0xb2c17342af8bf6 0x121610d827686fb 0x14a2268c51f09d5 0x7bc2058557840a)) (q (w 0xbe413482d105a6 0x18922c5c539056a 0x178e039826d0bc6 0x1fa40d84607837e) (w 0x131426382270c62 0x16e42f285c3056e 0x207c229830b08b6 0xf743fa86230c52))) (q (q (w 0x1e5c01f80450072 0x9d4139862b0c4a 0x162c31a84fd0c42 0x181c31b81bf0c5e) (w 0x8a42c541b18452 0x6ec3cb458b8c5e 0x1fa42dcc2d304ee 0x16e2303c62f0c42)) (q (w 0x8d431845b98c42 0xbe40be853b0bfa 0x20aa3b1c22905ee 0xf4c31880190a76) (w 0x11642388611094e 0x16dc2ae85c501aa 0x17c42c685db0a96 0x17bc2fd85f508a6)))) (q (q (q (w 0x7c40d287510c52 0xb4430981ef085a 0x16e43b182c905aa 0x18ac312860704d2) (w 0x18bc0df85e3016e 0x6c42c5863509fa 0x71c145861d0c6e 0xdc02681c50392)) (q (w 0x6aa0d8c6dd0033 0x152e13683c9062e 0x140c22987b708b5 0x131439c830b056e) (w 0xe4113881d103e 0x152c3cb803f008a 0x3b439f83df0e1e 0x1fa416982751026))) (q (q (w 0xad43a186f90e92 0x1c840df86330562 0x640d881c9038e 0xdc0268229038a) (w 0x205c3ea82b6807f 0x183c11a87448b17 0xbdc17c817d0a76 0xfc13982f78452)) (q (w 0x6c400c8037009a 0x9dc0dd81e6807f 0x79e3a187e905a6 0x1d24284858b0f59) (w 0x6942168739105a 0x9a439f8721040a 0xb44169866503de 0x79c17b82c905aa)))))))) (q (q (q (q (q (q (q (w 0x1d2c3a186330452 0x7140e4803f0362 0x6600c8037009a 0x18ca01fc5db0b89) (w 0x64143804d850a 0x6243c14019806e 0x1a4a0d8c019006f 0x640d886170516)) (q (w 0x6c61ee86b48033 0x1f0c06681010ea6 0x1e320e4c6b301c2 0x3fc05e875307ba) (w 0x72635981c901f6 0x7220f3c03b0029 0xa04143843b0f52 0xaac0f741c98032))) (q (q (w 0x72435b42738572 0x79a0e4c0190502 0xb1a0f3c0ff0b7a 0x7ba163c1e303d2) (w 0xbf427582d10412 0xb4c24282fc85ef 0x20c0c78264890b 0x176c2da855b0aee)) (q (w 0x1cfa041c5930b2a 0xe541858339064a 0x63e3878451078a 0xea4227839105ed) (w 0x4b4148843e85ef 0x71c04d809900f2 0x17d42bb853304ca 0x176c2da85530afe)))) (q (q (q (w 0x1cfc2c985950106 0xc842318473031e 0x10e41ca83b107d2 0x1ecc2268451078a) (w 0x1bdc37c874105ee 0x142428282970d22 0x52421682730e92 0x1d0c078864b0cca)) (q (w 0x6436182790dba 0x1be441087c28107 0x1b0c13c86dd02f6 0x1c3a04cc1c90032) (w 0xe742318467067e 0x1d242b287e50e72 0x92c100860f0a46 0x112424084c7085a))) (q (q (w 0xb443a2866503de 0xbec415822905aa 0x26a096c74305fe 0x11c421f81c500f2) (w 0x154c2fa85c90a66 0x164c2ca85db0b6a 0x13e412c818f07d2 0xe541d887b306ba)) (q (w 0x1d0440782f70106 0x142434886f70df2 0xc9424382730e92 0x1d2c216873f0e1e) (w 0x3c432586650292 0x1b0c13c86dd0e86 0xe743f240838032 0x1d14263818f846a))))) (q (q (q (q (w 0x7c410182090106 0x121c33281ef085a 0xb2416a82d105d2 0x1d4c13b860f0e1e) (w 0x1d2405e81e70e9e 0x1d0c242812d04e6 0x16f439f874b0df2 0x3fc02580fb016e)) (q (w 0x9e436e817b0132 0x20e0e480190d86 0xec05c82c70379 0x3ec176827703ce) (w 0xec0de412d81fe 0x63c38741c58f9e 0x2f43a787530c1e 0x9dc16a8665085a))) (q (q (w 0x1204263812d038a 0x14e429d87490e8a 0x26407d80ff0106 0x1b740bd86f9037e) (w 0x1d2c00c86c304f2 0x9da041c1c90e7e 0x20c390409985aa 0xabc40540838392)) (q (w 0x1572096c2cb0a12 0xa2c361418f8b1a 0x9fc31941c58c36 0x7160e281c78502) (w 0x1a4a041c0190106 0x64041866f0502 0x20e284880a8033 0x20aa0e4c40b0ef1)))) (q (q (q (w 0x9aa0f3c837106a 0x10b43a84201856a 0x9fe25184d48407 0xcca157c4a309a5) (w 0xc1c19042c78612 0x6f60c581bc85d3 0x1302176c4a1097d 0x128426142f78942)) (q (w 0x6ae0c481aa8643 0x6b20d4c1890351 0x128c3df41ad8312 0xce60c484488667) (w 0x6ca19fc49b0969 0xc141964187830e 0x6160c281968367 0x1f1a0cbc3030625))) (q (q (w 0xc1c1f743058d2e 0xcb625087da8627 0xb6a154c4750551 0xd643af42db88ea) (w 0xe7624e843e8723 0x20e5c4750395 0x159c0f040018a8e 0x7862b481e087d3)) (q (w 0xd32148c57d0521 0x16641a643ef8b2e 0xd362cf834c887f 0x13ea1f6c5a707d9) (w 0x179414844498bae 0x11262f284488523 0xfb2231c5d50aa9 0x16342ac43ed8b6a)))))) (q (q (q (q (q (w 0xfa62ee83e8890f 0x172a1f7c5dd07dd 0x177c0f044a18bbe 0x10fe2ef843e83c3) (w 0x163a251c5d90ac1 0x16ac00044b58bb2 0x12fe37980148003 0x521aac3550029)) (q (w 0x19d400a4307860e 0xc0618080148983 0x52184c3090029 0xd6400a435186a2) (w 0x130e34f801486b3 0x52269c6ef0029 0x1b2c00a44d58dca 0x13ee37e801489f3))) (q (q (w 0x52291c7010029 0x1ba400a45338dea 0x154e37880148a8f 0x522aac6210029) (w 0x1acc00a45598dda 0x5632180148ab7 0xd72009c01306b9 0x241ae455d8cf2)) (q (w 0x3e007835c8013 0x12fa1aec68d0ab9 0x60c26044bf8d1a 0xc0633b83008983) (w 0x134a261c66b0985 0x19f426a44d38d0e 0x13e633984f889ab 0x148a27dc69509f5)))) (q (q (q (w 0x1a3c29945238d2e 0x151e34085468a67 0x15522a9c6890aa5 0x1a142ac45558c2e) (w 0x156e337855a8ab3 0xe4200ac63b0029 0x38427c439186a6 0xc5c1a5455d81ce)) (q (w 0x6aa2b0c3b50922 0x15961368073003e 0x2400780130f49 0x38418345678e86) (w 0x3843d2456981ce 0x140c082457781ce 0xbb41048524820b 0x95e10e825685db))) (q (q (w 0x130a2bec19f04d9 0xd222bfc0bd019a 0x1af22c5c3b5092e 0x1af22c6c6b5064a) (w 0xd1a2c7c6c1098e 0x38407385690612 0x16560ce826c8b27 0x165e23b84890e79)) (q (w 0x1aea176c2ed0a41 0x4d22ccc6b5091a 0x4d404381311036 0x39c07084c28b3f) (w 0x39c070855a8b4f 0x8fc12588308b57 0xbf22dac2ff05f6 0x9cc11f85b785a6))))) (q (q (q (q (w 0x8fc0f745b58b6a 0x10743dc424b8496 0x16e61fa87b0883b 0x2022e2c1fb0355) (w 0x131c15b437586ea 0x175619783448b97 0x1dfa2ebc0d5078d 0x4c27c45d98826)) (q (w 0x136a2edc009001e 0x131c23645dd894a 0x1f404f45df88a6 0xb3429745e38112) (w 0x17be25384568bcb 0xbfa2f8c5090209 0x84429646078a7a 0xfbc2d0420f841e))) (q (q (w 0x127c22c43a18742 0xce0198470893f 0x846108820d056d 0x115a018c0310065) (w 0xad4134403388a6 0x127e24d849e8b43 0x18860c4802b060d 0x14b22edc6d90bb5)) (q (w 0xdcc20c463b8a1e 0x3c2a346438792 0x19d638e80130012 0x1db406180730a95) (w 0x1a3604b85308cf3 0x1a7e15980d504d5 0x115a359c4130acd 0x12c41af85130236)))) (q (q (q (w 0xebc2b3435f8a06 0xdcc17446cb874a 0x30c1b9c3c70792 0x3c3104005800a) (w 0x1ba631083c88dcb 0x936126824103dd 0x292376c17105fd 0x1fac21e46ef8486)) (q (w 0xd243d083be8de3 0x1bd606183c88de7 0xd141fa83950879 0x1bf6284852a8df3) (w 0x90e121808d0149 0x1c0606a82ad04d5 0x11b20d9c0350365 0x2921bfc38106fe))) (q (q (w 0x9aa00dc0a70036 0x1642bf40a58f16 0x4021c0c0fb01fe 0x1cf6031857f819a) (w 0x1d3e26385090ee1 0x1d4e2638509100d 0x129c08282e509b9 0x1d8e05e80fa8ebf)) (q (w 0x8c1bc81270101 0x8e05080a703fe 0xd12040c38d058d 0x14243de41278786) (w 0x1cf42d341ff894e 0x111c1e643798702 0xe06288832109d6 0x1aac29a84d10895))))))) (q (q (q (q (q (q (w 0xd3c1c6838f0702 0x1a9c1da8345058e 0x1ab21c0c229046e 0xe0442286ab025a) (w 0x210c351802b052e 0x3d4136807304d6 0x1a6c07985a701ce 0x193c0bc860302f6)) (q (w 0x20fa1c0c14502ce 0x1ab414f86a3104a 0x5ec34d86a909fa 0x59c327816f0c7a) (w 0x1104221438d8d32 0x29605286988883 0x1e2c07e80630a95 0xe0433580a5057e))) (q (q (w 0x9f41c686ab0d32 0xde40bd869b0d52 0xde625b8520814b 0xaac139824d0b6d) (w 0xf7435143819056 0x29605286a10d52 0x1a8a1c6c75b0879 0x6ec13b444387b2)) (q (w 0x14242a685f2888f 0x13461fc82a30ea2 0x29435284430d51 0xe0629b8380814b) (w 0x3fa221c05d0201 0x131c29844eb81c6 0x153616584250a97 0x40208dc11b0a35)))) (q (q (q (w 0x6aa2d3c0fb0072 0x18f6136860380e6 0x17be22985030bdd 0xf12327c30b0789) (w 0xf843514699862e 0x29635480a50c32 0x13ba30cc21b0379 0x5f42da469b876a)) (q (w 0xaf615e87d68b6b 0x1a86229847508b1 0x1a8e1e28029078d 0xf32352c3b50895) (w 0x1bea069c0d30632 0x3f2353c4fd0816 0xaec29246ab80da 0x190e32183c68d5b))) (q (q (w 0x1a72054c2550151 0x1d5c26d469d8032 0x15c0ee475788ae 0x1dc6064879e8eb7) (w 0xbf2294c7a30a51 0xbda3bdc1d9043e 0x14e43cd420b8416 0xdb61b683c48eff)) (q (w 0xc023c0c1670871 0xdbc1b6478b817a 0x1e2e066878a86db 0x139a3c7c06d0ac9) (w 0x3f23cbc4ef0712 0x1e8e031879f819a 0xd2a3d8c0bb0af9 0x39c18047b3876a))))) (q (q (q (q (w 0x40407f80bd019a 0x1b9c1ec86ea8603 0x1ee605e85508f6f 0x1ef6073805901fd) (w 0x210a3dfc5450d61 0xf6437b47c3819a 0x1b41a547c78dce 0x1bac036869c8f9f)) (q (w 0x9f4364469d8f8e 0x9f437b47d582f6 0x1b8c1ee86e68fb7 0x1b240bd83010d3a) (w 0x1bdc3e386eb0fb6 0x1a7620583c48603 0x1bea180c3010f7d 0x1b9c1fa86a70ed2))) (q (q (w 0x19541658779107a 0x5ec0b386ff0d92 0xac14b856901f6 0x19dc067878304d6) (w 0xa407e46558602 0x1f543de40218042 0x1e2c3ea80fa8053 0x1b8c18c85690052)) (q (w 0x195435886e707ba 0x1bdc3db83010cee 0xc0631f826a8053 0x3fa100c0cf0401) (w 0x1e3c07e465580da 0x1a9e02d81da8cef 0x9a202fc05f0689 0x8ec12246b1833e)))) (q (q (q (w 0xe3c01e82c6848b 0x1802364c3430696 0x15520afc15f02a6 0x18bc004800f0026) (w 0x1bee06180b48dd7 0x1bfe1d183ad001d 0x1e2e28482a30f95 0x1fb413580af0981)) (q (w 0x1ede06184c08f1f 0x19fa3dfc1fd03ad 0x35c2ca47c787c2 0x1f5614386708f97) (w 0x13023edc0cb0b29 0x19ea260c0e701c2 0x19fc34883dd0cee 0x1fae067857d0fcb))) (q (q (w 0x1f6e3f587db0981 0x1a443ed87c70c29 0x1f6e14586688f8f 0x185407380e10dd1) (w 0x1a4413687c70fb6 0x1f1c3ed47eb84ee 0xc5c33d47db8d22 0x19fc1ee87e50792)) (q (w 0x1f6c30a87e58d22 0xb4c3ea427584ea 0x19a434882750fd6 0x130413b42758f8e) (w 0x185433880cb05a6 0x19a4348828b050e 0x1eda3eac2750f8e 0x9d43ea81bb01ae)))))) (q (q (q (q (q (w 0x1854073878e8377 0xa1c33887e90516 0x1a2c3e386690d22 0x1f920c1c1830376) (w 0x60c1458615019e 0x60e34887c70cd2 0x1ffa0ddc68d08dd 0x1ac213ac17b019e)) (q (w 0x184080468b854e 0x3fc06684c08d1b 0x19ec0bd806d0ffe 0x18541ec83dd0d06) (w 0x9f414186690ce2 0x1a440c1866d0502 0x13060bb82fc8307 0xf121c3c38708a1))) (q (q (w 0xe2413f4615880a 0x14a21c4c4e709de 0x60c33f440f881e 0xbde1bb82f68307) (w 0x9da294c0971029 0x187a334c0ff05e2 0xdec10540298052 0xdee23b82b68417)) (q (w 0x177a1c8c4050721 0x4433c45df88ea 0x19b6282878a8c3f 0x1dea1afc36106bd) (w 0x14e42da46718476 0x10d41ab84368b6b 0x10de14380a4886b 0x1e92268c50509a1)))) (q (q (q (w 0x168233cc6a900b6 0x141c22d45a18332 0x1b920c8c4530322 0x12d40cb467b8026) (w 0xc9423641978b36 0x15c0dc81da864b 0x110e0658442896b 0x166e06786030f05)) (q (w 0xf2a301c17b0201 0xd441ac83070832 0x109421087248cff 0x196c20f86668d07) (w 0x33c33f46678d06 0x1f7c08246838312 0x15c07380fc8d23 0x46c35046e5819e))) (q (q (w 0x1f2c3ad86828237 0x402341c2b3056a 0x123adc2f303a6 0x67c0ee868300da) (w 0x1bca341c0cf0eb6 0x7bc11187e7058e 0x14321835b06ae 0xad415382f50cfe)) (q (w 0x6640cf81890f96 0x5dc06381d1039a 0x73c07e80430202 0x33c13580cf0f06) (w 0x31e253874e8087 0x3f437280e10cfd 0xad4159868303aa 0x1e0c0c480431046))))) (q (q (q (q (w 0x1c0a021c0cf0f96 0x11320e6c3d907c6 0x85c26f41d1870e 0x202429841d5841a) (w 0xd9c255859c842f 0x88e0c1845b08b2 0x14aa02fc31900bd 0x4fa153c50d084e)) (q (w 0x12f4290413f82d2 0x60c40c42b385da 0x1de0c1807686cf 0x150a1c3c1830739) (w 0x60c000439d8306 0x14360c1859e8003 0x15aa2a1c1830a91 0x60c1f445498306))) (q (q (w 0x7860c181e087d3 0x1c820c1c1830b39 0xac0d6456b87ae 0x77c1a584b70976) (w 0xc1a2cec49709d2 0xf1c1e286a3017a 0x77436581b9080a 0x1b43dd84970b3a)) (q (w 0x6e40ee459d8e8a 0x15ac387459f80ae 0x1cfa2cec59d0c87 0x1d242a6c59d0a9a) (w 0x8a43a884c50c66 0x167621282cb0a62 0x54c2ba858305ce 0xe4c39f45758596)))) (q (q (q (w 0x115c1b4843c8727 0x64c0c1830d072e 0x1c3c39c84cd099e 0x1d1424b84930e7e) (w 0x16243aa85b30726 0x11cc24e82e70b06 0x13cc20e85310b3a 0x15d413280290a1e)) (q (w 0x9ec12d8279014a 0x1fc429784f104fa 0xc361658153084a 0x26c1b581f90305) (w 0x1b4387839b087a 0x3143d2404b8096 0x3f407f81810172 0xc8c18c83468137))) (q (q (w 0x26c06d859307aa 0x15ac38787210876 0x1334267804b0f5e 0xa424e84250256) (w 0x2540c68633096a 0x19c12a81de8097 0x131c02587450c1e 0x168c23185b30e7e)) (q (w 0xb9c2c085870b12 0x634319830d0b3a 0x9e4052857504ca 0x96c16e827d04f6) (w 0x14c43f884f502a6 0x14bc28784f1083a 0x190a025c2cb084a 0x1be41e6409580da))))))))) (q (q (q (q (q (q (q (q (w 0xf5438783230632 0x36c2bb872107ae 0x16242d9809501fa 0x8a42a64095816e) (w 0x18cc3a4809505ce 0x54c12d85a504fa 0x1d4429884c509ea 0xb2c212827b0096)) (q (w 0xb9c13e859c8097 0x96c13d804b0b0a 0x292025c2cb02a6 0x12e025809584f2) (w 0x60008563030d 0x2018c0ab0062 0x4c409a80ad005e 0x992000c46b0062))) (q (q (w 0x15dc07e402f84b2 0x190c018c06d0632 0x192c1fa80c9079a 0x18cc282866d0fc6) (w 0x188405e80308157 0xc603683850696 0xe9c31080e10135 0x10ec0188349068e)) (q (w 0x2c41f9403180da 0x3841fa80fd086a 0xe54310867b087a 0x10ec1a483470f42) (w 0x1b40ef8031058e 0x167c3a182dd0c86 0x11c2018c2290c66 0x11e4229845b066e)))) (q (q (q (w 0xfc2f987550a0e 0x4ac018409b8bea 0xb9c2fc85b3084a 0x8c413d827d012a) (w 0x54c165804b0bf6 0x1c3c1cc87448063 0x782056c4950926 0x11b42b88001005e)) (q (w 0x7dc18783370472 0x26c108845908b6 0xe641cd873f08a6 0x17ec2a7818f084a) (w 0x17d401f85f30eaa 0x1ce428384730e82 0x13643504001815a 0x1c3c24b873f0e8a))) (q (q (w 0x141c2f987550002 0x172a000c0ad0e72 0x1cfc0eb8745035e 0xbe239806d092e) (w 0xcfc285810b0521 0xe7422b84a103c2 0xc9c19b85710ae6 0x6bc10884710472)) (q (w 0x19c39f81d708a6 0xe641cd83970c1e 0x7cc0ca802f0e1e 0x141c000818d04be) (w 0x17cc3aa80ad0e72 0x1d0411485f5007e 0x1294290400188e6 0xbc229818d08b2))))) (q (q (q (q (w 0x1ce439f85410a0e 0x1d243218495092e 0x421e80ab07ea 0xa4319803108e6) (w 0x9f413d8279012a 0xfc2d982e70452 0x17e411887550eb2 0x12c2fd85f30bea)) (q (w 0x109421d82cb05ba 0x7ec274400182a6 0x11d40dd402f840a 0x61a018c453098e) (w 0x1562025c5490946 0x1cac0098009001e 0x77400f81d88137 0x2b60e280a48157))) (q (q (w 0x2c61f785a907f9 0x31618c80cd0799 0x1d8a085c0d70795 0x2bc080418781c2) (w 0x39c25f419581fe 0x1842bf41bb81c2 0x7de284875c838b 0x60a0fcc4c703fd)) (q (w 0x1db42cd41ff895e 0x8c606686028423 0x7140dd423980c6 0x9d613a8042838b) (w 0x12fa173c5090a25 0x29205dc0bb0196 0x3943b940cb8032 0x9da187c06d061b)))) (q (q (q (w 0x11d40fc432381ca 0xc9e284851483f3 0x41426e82e10eb9 0x171c3ac85cd0bee) (w 0x131c25385c30f6a 0x32407d42e18a12 0x12ac2548182866f 0x108c266852a867f)) (q (w 0xe4e07487fa86d7 0x18ba1cbc5091029 0xe6638e874307c2 0xbf212cc2590521) (w 0x33c1cc429185aa 0xe760d681d68737 0x15c25f80bd0731 0xf2e07f85bd01f6))) (q (q (w 0x3ec07f80570175 0x2d425f40bb8732 0x5bc02b8061022e 0x7b405d80fd02ce) (w 0x6ea05dc39906b6 0x2ea0ddc3990f96 0x2ee06581bb0736 0x5ec06581c50795)) (q (w 0x2ec35f827d0db2 0x2ee39583990e86 0x131c40a84f308dd 0x2ec1ec87428377) (w 0x84c10c846e8177 0x7b60a280fa838b 0xcda05dc0bb0e39 0x70415b421982da)))))) (q (q (q (q (q (w 0xade02c84fa8383 0xcde0dd845f0a95 0x119a1adc50f0bc9 0x12442344399897a) (w 0x14dc368439b896e 0x39c27d43cb8a6a 0x2ec0f743d581c2 0xc4e05d831283df)) (q (w 0xab220ec0bb0fcd 0x2ec3ec42ad8176 0x10d605d87e88847 0x1392078c0bb01e1) (w 0x2ec2b644578176 0x79e05d81e688b7 0x20aa19cc0bb0671 0x2ec139445f8176))) (q (q (w 0x118e05d87dc84e7 0x92a004c0bb0011 0x2ec007424b8176 0x4e05d8012801f) (w 0x932235c0bb0e01 0x2ec1c0424d8176 0x11c605d85c08703 0x91223cc0bb0b69)) (q (w 0x2ec37f42458176 0x127629d81e68177 0x9da250c0090ab5 0x94c14844a381d6) (w 0x1b424b87b28953 0x4c00784a0895f 0x12f60c4826c8943 0x12fe0cf86710869)))) (q (q (q (w 0x912266c2ab0489 0xbee17f82fb05a2 0xaac13982450b6d 0x1b40eb42ab85f6) (w 0x133e036858a85ff 0x2a60bc83bb0151 0x1a6a26cc0670201 0x1c32b44e5892e)) (q (w 0x125c0ee44f58022 0x39c3ce425584aa 0xb6416b81ee8a0f 0xa4626682908a17) (w 0x184405f80d10aa9 0xed424b84ec899b 0x14ae16881ee8a1f 0x94c24b86c90a1d))) (q (q (w 0x14c60dc84a28a5f 0x14e40b5829105f5 0x125412281de8523 0x14aa122c19f0d16) (w 0x124c0d6452b85a6 0x15522a0c1d703ba 0x142c29887a701d2 0x1654135807308c6)) (q (w 0x152630986170c6a 0x1d72191c50b0645 0xb643d344f389e6 0x11c629d84708a9b) (w 0x43e285810f03dd 0x13d2265c4cb09b9 0x266006818b0132 0x13d60d7837b0c55))))) (q (q (q (q (w 0x158e05581ad03b1 0x9fa16bc2d70671 0x8ec0784339874a 0x3ea17dc2fb08b6) (w 0x1e9222dc0e502ce 0xb22b5c0eb01d2 0x1efc134402d8416 0x118c402420b8332)) (q (w 0x1dbc082456d84d6 0x1ae03582548ae3 0x95606f80e30f49 0x15ce1d583b30acd) (w 0x159a2bac3bb08a1 0x15c3d245838866 0x14e02985e28b0b 0x17422c3c53506f1))) (q (q (w 0x125c2b74589898e 0x10e22b7c06d099e 0x118c358459d86a6 0x168e0ed81df0436) (w 0x112a2d2c0570a45 0xd4c1b884510f02 0x16d61768521069e 0x168e0cf87af0b45)) (q (w 0x1372107c20f0995 0x91c02944cb83e6 0x7fe25681fe80a7 0x91e20184110025) (w 0xb1a17dc17505f5 0x12b61a3834b070a 0x12540d0831b08d1 0xb60d0831b005a)))) (q (q (q (w 0x12ba0d0c18d0d41 0x12be1da84cf0626 0x9fa2dbc3b108a1 0xb2c2a5427f8752) (w 0x170620f874a8a97 0x1e922e5c52b05f1 0x69c23245d180b2 0x8ec17c41a78636)) (q (w 0xc6e14080a48477 0x6ee3da87650375 0x12160b280e50909 0x1de08f807900ed) (w 0x1c203cc5a10a55 0x3c26a40718072 0x158a2d0c0130012 0x11f439a4563836a))) (q (q (w 0x18c2e845e38e6e 0xe8c219844a8ba3 0xdc61b882ec8bcb 0x1482161c2930585) (w 0x941ba437186e2 0x64623d8190804b 0x2a2173c4fd05cd 0x11f422240a980ce)) (q (w 0xb8623a82e086eb 0x1ff20bac17508e1 0x19401644458a06 0x7fe24d81fe805b) (w 0x15b219fc49b067d 0x5242864471897a 0x88e24f82228937 0x112a029c16300a5))))))) (q (q (q (q (q (q (w 0x152a24fc4310802 0x10c42c1450d885a 0x142c41c810e8adb 0x49e0938100821f) (w 0x18aa2c1c2890c35 0x1492317c62908ee 0x11dc344467188c6 0x11dc384467b8d0e)) (q (w 0x120c39a448d891a 0x178a246c48d0e0e 0x9f42c145978b2e 0x1b0423e86bc8b07) (w 0x10cc04781428bc7 0x2ac10281ac811f 0x1014359414383b2 0x87610e81ee8cff))) (q (q (w 0x1a62341c27b0db9 0xd3c2ce468b8816 0x1ace1f087ac8b3b 0xd740078013060d) (w 0x1a0a18fc31f063a 0x9f430e46838506 0x2f406685588d7f 0x1b9604480a08db3)) (q (w 0x27a2c2c0610b09 0xc1c34e408b8116 0x27e004801306ba 0x7441c883b1001e) (w 0x14d4205878908a2 0xba6174869c86bb 0x111e13982eb088d 0x1f12379c0bd0a65)))) (q (q (q (w 0x96c05646f980da 0x1bfe0b28380815b 0x9a2380c2830c39 0x105c35647098332) (w 0x1c760bd835c8d5b 0x1492395c3dd0e09 0xa0c313473584e6 0x1d0e13e86b88e6f)) (q (w 0x26e20284130135 0x125c07680710a81 0x14ac2b181b50f4e 0x78c129829108f2) (w 0xc422a0c7350523 0xec4225431187c2 0xa2435743b18872 0xec42ed47358506))) (q (q (w 0x102c1ae81670722 0xc221d8c6af0e02 0x6b41e380bd0ade 0x18722b7c4cf018a) (w 0x125c124856f0e6a 0x19cc20583b1076a 0x102c35182e88763 0xc1c1e242e9869e)) (q (w 0x16d620585b48bb7 0x742028c0510115 0x2bc06c408b82f6 0x112e1d6844a815f) (w 0x2f411f8051060d 0xf1c3518273004a 0x185429282b30d5a 0x11441b683bd0ace))))) (q (q (q (q (w 0x1a4c205817b0116 0x18ac38e86d4804b 0x6863aa81a080a3 0x12ba159c17b0701) (w 0xf6439544af82f6 0x189c10086b88e03 0x1cae1ec83e10636 0xf6439584370da1)) (q (w 0x14ac11f84c08e57 0x13241948776847f 0x166c015810a8983 0x1be433e410b8f06) (w 0x131c15344c98316 0x166e06686f2854f 0x13e2379c0e50ee9 0x1ffc3de8195019a))) (q (q (w 0x1b023adc6cd00da 0x15a407e475d8ef2 0x12541a5476d879a 0x168a3b7c31700da) (w 0x14dc3cc45a3892a 0x18c23b9c2b500f2 0x3a3bdc62b08fa 0xd1c1c282c70bb2)) (q (w 0xc5c036876f0c2a 0xc7e18f84608f03 0x142a3c5c0c3078d 0xc8c0c0420b8416) (w 0x127e24f86ea8647 0x11441b684790779 0x1a24205817b0116 0xdb6065872a8117)))) (q (q (q (w 0x1bae1a5803d0685 0x75a395c7930c6d 0xbbc17582f10aae 0x6e428387bd0a56) (w 0x1a14062876d0db2 0x155e03683d90da2 0x39c070876b0ab1 0xd123b5c06d01fa)) (q (w 0x6e419780490716 0x1dac1e186d901e6 0x26c03686850556 0xbc43de40f387b2) (w 0x3cc3b586d90a0e 0x1b4431387010aae 0xec2079c36d07b2 0x7241ec83cb05d2))) (q (q (w 0x9242b742e98e3a 0xba424b83b50392 0xf2c205871d0ce6 0x185c2a042e987b2) (w 0xf641e587730816 0xdb4174861d0c2e 0x14e42da42e981e6 0xbc41ee86cc85e3)) (q (w 0xe721c5c0f305d2 0x141c051825784ae 0x1db405e84f90372 0x96c3ad816702f2) (w 0x102c062806d066a 0x1db21cec2f10ce6 0xe7435783b1819e 0x1b406282f10ce6)))))) (q (q (q (q (q (w 0x3cc205836d0716 0x1764176438b85d2 0xc4429c840b05db 0x3cc174838b0c3a) (w 0xd5404d40f387c2 0x3f43b680e701c2 0x1d0c34280cf0f96 0xf64313870100da)) (q (w 0x127a04dc0f306da 0xba62ec83b50bca 0x133a1c5c0d70aa9 0x1ad21cec6a50102) (w 0x102c13e83cb8ef2 0x340e4856e893f 0x125c1da839d0492 0x127c0e4c5350816))) (q (q (w 0x926079836d07ba 0xba629a840b05d1 0x19c40bf81b500d5 0x1e2417485830582) (w 0x14d412486170622 0x102c07982dd06da 0x1de4363406b8136 0x2f42d2417f8816)) (q (w 0x5fa124c5bd01fe 0x18dc04d80f304fa 0x12c0f9837482ff 0x116a0f9c33f0446) (w 0x20f2111c6590f1a 0x3141878657017a 0xb2c13e85070446 0xba620583dd0592)))) (q (q (q (w 0x1954051817904ad 0x95e03685ab04ee 0x95c06784bd0ed9 0x6bc1e5806d018a) (w 0x10b413e875d0062 0xf7420582dd0256 0x19341d8865084af 0x88c03680c5061e)) (q (w 0xf74174825704fa 0x9f435d42238816 0x1b4062876d019e 0x88c1ee86870e0e) (w 0x41c0f942238816 0x4d409882150212 0xf4c16086110296 0x177c26085830656))) (q (q (w 0x63c3aa803f0ba6 0x17ec2f985f50bee 0xb2c216850d0062 0x18c43168029037e) (w 0x14c20f9c45309fe 0x155402d81b90416 0x160c3e585490186 0x185c18881f30c26)) (q (w 0x1ac0bf82230c52 0x26c079836d0a22 0x12340e4862e80d7 0xdb404d806b0b2e) (w 0xe941d7800880d7 0x3cc144806a8137 0x3ce24a878080d7 0x1c020bfc22f09b9))))) (q (q (q (q (w 0xdb41ec862701e6 0x5ec15541c980d6 0xf74366867d0a72 0x7ce1b6806b01e6) (w 0x7240f9868b0621 0xc920f9c27d00d6 0x131c3da876509e6 0x3cc1ee83ca8417)) (q (w 0x1ac0e4840b03e6 0x1a6418841f386da 0x1ac0e4840b03e6 0x3cc045406b87c2) (w 0x1b5402882f10a72 0x18ac1ec872906da 0x1af2028c27d00d6 0x18ac20580510ef2))) (q (q (w 0x14603583d90e52 0x102c141877f0d79 0x14403583d90e52 0x22c14486d48117) (w 0x1b32028c05100d6 0x14dc36e406b84fa 0x1cbc1eb870e8117 0x72614286dc81e7)) (q (w 0x12a20f9c0d71085 0x87c41442238a76 0xa540908114843f 0xef2059c1370166) (w 0x4861a983570722 0x4841da869906e1 0x7ac08a41218802 0x9cc05987a6822b)))) (q (q (q (w 0x4408a40b385d6 0x4540598524822b 0x32c0b584010a72 0x189414187208167) (w 0x100422083f2822b 0x11740d640b38166 0x1c409bc1dd03ae 0x6d43d380ed0a42)) (q (w 0xae417582f304e6 0x14e4200879b0166 0x32c0bd817d02d6 0x19bc141869280e3) (w 0x161c14840b38c2e 0x16c0498227055e 0x6d43d380ed026e 0xae417582f304e6))) (q (q (w 0x1e6c1ab85250a42 0x5f40b585390802 0x32c059807102f6 0x5ec29c84010f36) (w 0x24e028868080e3 0x1a0429c82ab0195 0x2b436140b380e2 0x100429c879b037e)) (q (w 0xaac35440ed81de 0x1c407685390d26 0x48411f827281db 0x1c422886930c66) (w 0x100429c85250572 0x1c74012407181da 0x1c2012c5390c66 0x14e435680b300a2)))))))) (q (q (q (q (q (q (q (w 0x2ce028869280e3 0x102c29c87730a81 0x18cc34586b281db 0x3b4176412180a2) (w 0x1acc20585390196 0x14405986330242 0x3b614186248167 0x2cc35b80b30229)) (q (w 0x1e411d86708243 0x14e43408121056a 0x1e620580cb0166 0x2ce17587a704e5) (w 0x1f2420581d1013d 0x5ec03885390f7a 0x121421c409f80f2 0x11441de840f04e6))) (q (q (w 0x1c429c844d03a2 0x11e4159809f02f6 0x3bc012809300f2 0x96205809f00f2) (w 0x1c628c84f10a35 0x1e618b849508d1 0x1d5401f81c108b1 0x131c3a985f30bea)) (q (w 0x129c2818453072e 0x27e08982c48127 0x96c14b829f0601 0x48614d80008227) (w 0x88a000c29d0001 0x324191413782d6 0x3f40cd82ef013a 0x141c25a859f0f7a)))) (q (q (q (w 0xd1c2568047008a 0x1b424a83170ede 0x74602886b68383 0x9f40f5c7830cdd) (w 0x3400384f90312 0x88e34986170022 0x11cc24187d30cf9 0xe0c0c142278312)) (q (w 0x89e113867a845f 0x8ee0c484910fa5 0xbfa11fc47b0125 0x24c3a9866b0452) (w 0x24e0c58189094e 0x10b432680e50131 0xc6c264868f0126 0x89c19a80510d2a))) (q (q (w 0x4400387a50d02 0x88c30b8697001a 0x1a6417b84668127 0x24c343823b062e) (w 0x1a04028818903ca 0x3400880070f4a 0x24c1ee84d48127 0x1c00886810f4a)) (q (w 0xdc3374093801a 0x62404981ea8133 0x6cc23640938c2e 0x24c344418988de) (w 0x62e20683cc8127 0x131c284857109b9 0x15520d9c4a708ea 0x1a0401b81e587c2))))) (q (q (q (q (w 0x3400880070f4a 0x156c1418092806f 0x4400387a5006e 0xa0c2aa4007801a) (w 0xde14187a48023 0x176a0f5c2810f49 0x3240084227800e 0x19d43d280510832)) (q (w 0x1c1a8835506b2 0x1d3c2914011844e 0x11cc24a84d3094e 0x1b41a28347072a) (w 0x103427d80d90a0a 0xc1c1e480110d3a 0x130c12d85a10612 0xd5411383f503d6))) (q (q (w 0x154c003835906a2 0x1e942a281e48023 0xd541ac8675060e 0x442ad800706a2) (w 0xde01b85548023 0x19d43d283dd0021 0x1c1ac835106aa 0x7fc15285148023)) (q (w 0x3341e441eb8a86 0x3840738546844f 0x1402b85468477 0x67c133867701fa) (w 0x67411d8823033a 0x1adc1448625086e 0xa24312878304fa 0x151a12bc27d0d6e)))) (q (q (q (w 0xe22148c05700c2 0xabe0f181fb040a 0xba159c4f70209 0x16da15cc1e30666) (w 0x92407d42c58812 0x1d2c1f087248493 0xc14355837285d3 0x1b1c395819f033a)) (q (w 0x18dc3a5843704fa 0xf6439942eb85d2 0xbbe013868c85db 0x5ec17783050491) (w 0x1b84392874b05da 0x926174863705d6 0x1ccc39283d90e95 0x992124c2490196))) (q (q (w 0x15e42a785e90566 0x129c28286a10b7e 0x89e18c822684cb 0x32a0c5c0c90315) (w 0x10341e342b380ae 0x16642c6877685d7 0x1af418e83150d76 0xd3c1ab841885db)) (q (w 0x40403080ca85df 0x102425042f1819a 0xbde0bc857485e7 0x186a06cc00301b1) (w 0x1dbc35d42ff87c2 0xc161ec86b88603 0x1ada187c1190c7d 0xf6435b431d860a)))))) (q (q (q (q (q (w 0x1ad41ee86b68647 0xdbc1ff84a10746 0xc9636183230d72 0x1382195c7350d85) (w 0x140c2538033046e 0x1a641db86bb0c0a 0xc943278325072a 0xe7c3e6433388fa)) (q (w 0xd6624b87ce86af 0xc9622783250899 0xc9a005c00b01b1 0xffc17940d989fa) (w 0x152c04b85de85e7 0xa4c0fe821c812f 0x46008853283fb 0x4fe0888431027d))) (q (q (w 0x1c0a10ec29f0c21 0x1acc390831107ce 0x14ac21a87d68527 0x18cc21b861c864f) (w 0x72614581c886db 0x2fe05f80d10021 0x1b720d2c1a50731 0x54432e4371812a)) (q (w 0x3341aa43758c1a 0x30c1c54383817a 0xc541d7834a8713 0x3ce38080f28717) (w 0xe22149c0ef0525 0xac43844389819e 0x23e0b4808e8723 0x12ba0b4c4090895)))) (q (q (q (w 0xb4c19343998a76 0x43e0b1810e864f 0x111a0b1c1e30ac5 0x11fc105400d801a) (w 0x1de0a480768417 0x4340a4c0090021 0xff4173410d8222 0x142427e81ff03d6)) (q (w 0x7ae1f785a9069a 0x21020ffc3f90ed1 0x142422241e383c6 0xd361dd86ee85cf) (w 0x1eca1cec17909b1 0x103406943138626 0x44420183f28763 0xf2e1ff86988223))) (q (q (w 0xf5215bc063056d 0x78c0f743cd8b2a 0x2d43ca8073052a 0x201428384fa83c7) (w 0xf3434a81e30b2a 0x78c042804283c7 0xffc3bc4085879a 0xbac04280ca83c7)) (q (w 0xada042c731019e 0x33c07e86ab0c3e 0xadc0e68748856f 0x1ba43c14085810a) (w 0x21406780e101ce 0xa5c0c6811a810b 0x46e253826b04da 0xc1215bc0c90201))))) (q (q (q (q (w 0x5dc03443058196 0xf361c7845680d3 0x5ae29d816b0f11 0x160a03ec07d049d) (w 0x93e361832502ce 0x17d401f82ed0789 0x10cc3b0881505e6 0x1adc35e824f0836)) (q (w 0x163c36086c50a12 0xb7436181d10a7e 0xc8c361403f8256 0x1d7c19983008257) (w 0x10dc3ac85d30d6a 0x186c2f985f707ba 0xfc32882890a1a 0x178c2c7812b0d72))) (q (q (w 0x142435b86bd0d82 0xfe36181d10d8a 0x156c25a82b90359 0x125c267876f017a) (w 0x1b0c21b86ab0f46 0xf7430d86b5076a 0x93e36186b707c2 0x6c635b81b10d85)) (q (w 0x1ae215cc2dd0655 0xfe01f812b049e 0xed418c83590609 0x1adc2d583dd0d6a) (w 0x1b0c2c1803f0d86 0x1d7c01686ba849f 0x10dc3ac85d30d6a 0x14342f985f707ba)))) (q (q (q (w 0x3942d58651019a 0x178c2c782b90c36 0x1adc35e824f0d82 0x1b0c0e886c50a12) (w 0x1b1c361831d007e 0x8e42d58654805b 0x1ae401686af0f52 0x1b0c17f81b10256)) (q (w 0x4ac35c80cb0d6e 0xfe0bd8042805b 0x12fc20e412b8f0e 0xa420d8c2b104a6) (w 0x33c0218603000a 0x89437c81b10926 0x10d401f82fd043e 0x94c10086810256))) (q (q (w 0x1429d8042800b 0x33c2a881cc800b 0x1f04065403f8e2a 0x6c621a802c8257) (w 0xb20e8c3b50a5d 0xd940a0421f856a 0xffc1d486748283 0x896162844d089e)) (q (w 0x14404283e10c69 0xad62c48814849f 0x13aa15cc0f50661 0xc2c0c842c580b2) (w 0x13bc13f84e68323 0x13bc19c84e684ff 0x446218811085db 0xbce06784090f09))))))) (q (q (q (q (q (q (w 0x1c7a17ec32f0685 0xb217fc74507b2 0xbfc39643018f96 0x1ef42cd80fa85ff) (w 0xc2e0288746860b 0xc1411c80e10021 0x18c211cc17b0f7a 0x1c7c11c874507c2)) (q (w 0x36211cc70d05fe 0xc8217fc6370eb2 0xe413b430586ee 0xc5c0e8431d8076) (w 0x139401283910642 0x1b22191c53b04a6 0xbfc2e14325862e 0xc940a1862909ea))) (q (q (w 0xa0c31a86110546 0xed40128323005a 0x125c00382fb0732 0x1394252850f098a) (w 0x8e429d80cb04a6 0x10240b584388287 0x50c1a7835302d2 0x188a0a1c2390a76)) (q (w 0x32a0b4c02d0506 0x5ec188416b826e 0x79c0b442fb8e06 0x19f411c853b05f6) (w 0xacc26a41698286 0x16f407f80fb017a 0xbdc304849b01b6 0x17ec1fa83fb031e)))) (q (q (q (w 0x1c4c21687510ed2 0x14ac16a81f10cb2 0x13f438586e30592 0x5d432280250e22) (w 0x14ec33e845f052e 0x1c0c17d81690256 0x4ae0a182390a76 0x50e09581cd0e09)) (q (w 0x1c8a0b4c69f0059 0x21431a41e7849e 0xace1ec8624849f 0x33c3d1803f0c79) (w 0xb415983d9000a 0x1609581430472 0x1b40ef819d0b25 0xfe1298497000e))) (q (q (w 0x151c17bc7c30421 0xfc07080e707b2 0x8e41f282b3000a 0x18f2002c02d0286) (w 0x9d441980cf0f46 0xfc17b855884eb 0xfe13a80e701c2 0x189c13ac3e10e29)) (q (w 0x4ac11c8005007e 0xc6c002c02d0286 0xfc24b82ec807f 0x50c295824d0976) (w 0xb4c16882390a6e 0x1e6401f42b3800e 0xace11c85370566 0x1c5a176c0510e29))))) (q (q (q (q (w 0x2bc2a842f780a2 0x6d40b186f90156 0xfc24b82ab0166 0xacc15d82730482) (w 0x14dc002825b0286 0x128a01fc0070472 0x1d6434840ab85aa 0x2ce25385030eaa)) (q (w 0xc820a1c3b50625 0x1bec01641638412 0x906135802c8413 0x522067c0cf0059) (w 0x91c2018149801e 0x4c0a442478822 0x4a403d83bc8293 0xb2086c003021a))) (q (q (w 0x35401641298582 0x1014209814881ab 0x9ce1d6814884d7 0x17c2128c2510dd9) (w 0xace1cb82ab8ece 0x12b215dc23706f9 0x105c06942c18632 0xbee23a85ee81a7)) (q (w 0x116217fc7ed0059 0xb2189c4ab0996 0x1d9c336411b8236 0x6640164323872e) (w 0x9a6134802c8333 0xb2136c26d0059 0xac401641a38346 0x9be137802c8563)))) (q (q (q (w 0xb2068c0d10059 0x35c01640c38186 0x6760ce802c81af 0x6a20cfc19f0059) (w 0x96c0d641a984b6 0x99e133802c835b 0xb215fc2bf0059 0xab401643258ef2)) (q (w 0xcae2a2802c855b 0xb2039c0730059 0x118c0164331900a 0xce6421802c8667) (w 0xb21a9c5950059 0x11ac01643598aca 0xaf615e802c86fb 0xb2100c2010059))) (q (q (w 0x19dc01643998f06 0xeb62be802c8753 0xb21dec7b10059 0x110c01640438086) (w 0x916122802c87a7 0xb21eac4cd0059 0x1f8401643ef88e2 0xffe358802c87fb)) (q (w 0xb2200c49d0059 0x19c401641a7834e 0xb0e12d82c28807 0xb21c8c3910059) (w 0x168c01642118422 0x44e089802c881b 0xb2057c25b015d 0x1bd4016440f8f16)))))) (q (q (q (q (q (w 0x10763ca802c8823 0xb2193c3270059 0x2fc01643898712 0x2e12d800a817f) (w 0xb20f9c1f30059 0x78c01641a5834a 0x216042802c83c7 0xb2127c24f0059)) (q (w 0xae401641e783ce 0xae6179802c84b7 0xb2179c5d70059 0x49c3c4402d8216) (w 0x42e0bd83b50a76 0x49e22984c70311 0x62607580e90a8d 0x3fc07d80bd0521))) (q (q (w 0x145c1b4849b01b6 0x63c3ac860b01b2 0x81c2fd85f30152 0xb24295875103e2) (w 0x1c6c09b87c10cb6 0x5d432384fd0dce 0x1a0422f82970836 0x14ec11287250a12)) (q (w 0x32c012872302f6 0x1c7c09583e70c4a 0xb743d582f08153 0xa4406541378e2a) (w 0x8ec07d80ff017a 0xb743d58715026e 0x131c1e88776826f 0x17c3d241758566)))) (q (q (q (w 0xe8c139405580aa 0x86c11080a680bf 0x45a053c2ad02e6 0x107c0dd411787e2) (w 0xfe41c6866c82e7 0x2be35180ae83e3 0x11a2103c2390db5 0x180a10dc495033e)) (q (w 0x33c1de80430522 0x89606782408443 0x1c840e680cb0e29 0x33c2a886cf0442) (w 0x124404d834a8443 0x8e615581f68137 0x131c1cf8235042d 0x95c11042178902))) (q (q (w 0x3242a842218e42 0x5ce0d7817284e7 0x131c20f86f109bd 0x183c3258159046a) (w 0x1aa439787450e7e 0x17540a442918e42 0xc5c1e584090176 0x1ee400880590d32)) (q (w 0x10401140bb844e 0x2740ee4023868a 0x11402383bf01fe 0x1dbc1a382ef06de) (w 0xc6c020c4950f02 0x4405d80590656 0x9cc34c82270f72 0x1640204047862e))))) (q (q (q (w 0x89c3dc80110176 0x10618b82730d32 0xcec1c2826b0845 0x27634c836f062e) (w 0x2542bb80690db9 0x1d2a034c36f077e 0x11cc03483a70522 0xcac1ca809d068e)) (q (w 0x2ec023805907ea 0x1a6411387b90022 0x1a6020831704e6 0x1d2a04ec0590de5) (w 0x5343a4814983e2 0x1cbc33284210c96 0x183c0bb80228523 0x1b7404e8291073e))) (q (w 0x1cbc3a2826b012a 0x1040348345065e 0x16405d80470e42 0xc5c19587b90022) (w 0x1a642a8822704e6 0x47 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4686035998006323879967),(2,869261256052768820),(3,163),(4,119860593524869),(5,702645114753835061),(6,9334921799939770204295),(7,119860593524871),(8,131951194325124),(9,119860593524883),(10,702641815212294172),(12,1843241),(13,7674638256168252850309),(16,108312164221061),(17,131956764909721),(18,16980385985),(20,548888),(22,1026941672595071028),(23,8892402627796626940069),(24,38387564200851427920691238),(25,107598678076773038438522948),(27,684627416702812213),(31,1139516816717905992),(33,1008912430745722932),(37,32038674249289998237229062),(38,83570937307177),(39,2576145825245690521095919175467039),(40,16979533911),(41,6383334645262242160775),(42,62871559102871348624564344),(47,1080987620258488521),(53,900825486711128117),(56,1711436585126035516),(57,11611045940),(58,107601666485341776270606372),(59,386578382959305066761281567924922548912145),(60,1062975419631083684),(62,72845455256526777952116878),(64,14966907014),(65,14093884498192089227295),(66,138548733771828),(69,1157564208629350464),(71,8301967182756440096913),(73,1335320),(75,314470925933374897526839713823),(76,10939998260),(77,72846230222462399590498437),(78,905329638645112967),(79,623979815212817127169307402387),(81,105565935476894),(82,1376296),(83,4564057201005875482563798098837556),(84,1013416027151532118),(85,106114013454471),(86,11275534389),(87,8117270037547090878517),(88,262472305979671133941301526556),(89,126035128889807458127020068),(95,1080950232232017972),(97,10000425012),(98,120959769190533),(99,2576175539736601690325922993635408),(101,1843368),(103,10268876852),(104,86321663090740),(105,139101711081605),(106,10537312308),(107,10000310324),(108,14020097521899533074492),(118,83571004588085),(120,869298643609600157),(121,15034024023),(130,14020088513050473963580),(133,72846082571946966780158088),(134,326707630253518710233325391745822972084357),(135,67101729398243836627697809),(136,123709756268701),(137,689119466826997812),(138,10201251893),(139,995397782834741403),(141,366468034840489107021986758708),(144,4685909879623765975069),(147,59489565191376701727280969474342764616),(148,16979828788),(149,1013416027151532104),(150,314474552120375782775898505247),(151,13171538285660035973180),(155,106113140523094),(159,68010157743385838343037070),(160,14020088513050675093573),(161,633898146455049152787792527496),(163,3121511),(164,309521281175025240248670224413),(175,711647912471830561),(177,1135037413527748797),(180,12953296948),(181,132506252222623),(185,1022588949788674976496357220439),(186,7261417112660377793911753280249916),(191,111225344864161882050142253),(193,262470492037476332793191841836),(194,10773132750418941878276),(195,10738671763),(196,87421308928086),(197,123708212748441),(199,3547423),(200,13134969046239419998249),(202,87971199082632),(203,262470492037476336092465086468),(204,95119098552372),(206,92919806599220),(207,125905424130100),(208,126036604642849102045700197),(209,95118292983860),(210,1139536612960870452),(211,1044961021121306676),(212,774711505958502453),(213,1026915284316102788),(214,1026915284114505781),(216,869298643609600052),(217,38388006967746293205008432),(221,124826276857169123925016614),(222,95668787273862),(224,8449617702587766947993),(225,9482639885309171630216),(226,13208337187768711503919),(227,10200981545),(228,12885237785),(229,309521886228302928163606331430),(230,13422764129),(232,77380144799400225416945833),(234,13577312602188096593959),(240,1769972931565568044),(241,123709756219444),(242,5608467797629438206039),(243,138546787590196),(245,34712080154090341327987238397894703216697601900590),(246,84122707066913),(247,102266259734690),(248,314474552489441279634735104029),(249,15369019444),(251,14093884498193834369086),(252,38388006967746293205024816),(254,105016045478050),(255,2576175539736011317931827882352669),(256,139101174177844),(257,14093884498192089202719),(259,131948912115776),(260,84672462872628),(261,124826276857168573095288894),(263,945897415875457571913424764975),(264,1026931227234607156),(267,314470925933356883127793164305),(268,106113409425558),(269,8707894637619649519668),(270,5756068766864579731480),(271,139101174472756),(272,125904349741108),(273,12886237208),(274,12617719860),(275,13490135173),(279,2150170653798176453410861072367660),(280,1013416029299212421),(284,38388006967746293205024828),(285,84122774044758),(287,38388006967746293205286953),(288,12617678900),(289,72845455265533977341075596),(290,69218419633342799179481140),(291,1080987620459790493),(292,1351806),(293,869296994543485073),(294,1085473625552068770),(295,138546787024920),(296,9445602263832808628369),(298,716156463525953656),(299,8120877121),(300,126035017979635242799374362),(301,689133765310586932),(306,309519165776233357734404456468),(307,103914923008052),(308,12617809972),(310,11007066164),(311,103365100077108),(313,125907571548313),(314,123153423269913),(319,77380144848956865694269614),(329,1638425),(339,14093884491596093415511),(340,38388006967746293204910118),(342,851275997957562420),(343,1153054011328667813),(344,106115557072948),(345,38388006967746293205286972),(346,945894393560867997995703713862),(347,87971467567240),(348,1013422629590343732),(349,792320012706673068033370742801),(350,125905692500020),(351,139100905906228),(352,1044945623596449925),(353,7084410015748688412725),(354,905311496703254663),(355,13826056326),(363,105015240073375),(365,38388006967746293205008422),(368,108505778346419773397311553),(371,14020097521898996146268),(372,1032217),(373,15100780692),(374,139103254290528),(375,1135030266232430748),(377,14765236276),(379,139103522725988),(381,13134644792563942072388),(382,8560226112736668975239),(383,12617556020),(384,11342487604),(386,1135037413527888044),(387,887298196832829572),(388,896305396087570564),(389,1080932088410931287),(390,123705729687688),(391,86321931657268),(392,109961364316247),(393,7464808182514804135206361469042733),(397,11275280437),(398,12751806599),(399,1062977070777974990),(400,1135037413527748780),(401,314474553079777631738687561757),(402,14765203508),(403,1031430430359044148),(405,13154590772),(406,76171182140357687318487176),(408,9298023809291899797556),(409,1139514621251829812),(411,945894394409481280728995782750),(412,125904014581812),(415,279807395833728110513388732462),(422,72846082454832482526281868),(424,923326993851793540),(425,92918665748532),(426,932334193106534532),(427,106389641527148872808505361),(428,1026913083950440500),(429,1720444882952609823),(430,139104395993248),(431,37783433336941040001228877),(435,2150128559605231334346751075393563),(437,14093884496543895789647),(438,105564391800856),(440,105564391538741),(441,125357748551812),(442,8264852992934283845665),(444,1153060609002873052),(445,13208413752811003355174),(446,95668384538676),(447,13208337187768711651407),(448,1139543209829220512),(449,932334193576419462),(451,314470321470415540720478142508),(452,81922609283096),(453,1085495067304075400),(454,14056855885013754445856),(456,106114483298356),(457,10671595667),(459,14093884498193834369118),(460,11007107124),(461,9335137994714801275044),(462,1013402835159777425),(464,2271892346101135253292025345753104),(468,8412620605259364073524),(470,125905423990836),(472,123708548292741),(485,125909182669001),(486,5192920853160968408155732638793927),(489,720660062750679092),(490,5608481308422950846488),(500,1751958533056086060),(502,129661795582611912733114394),(503,7084410007501277397044),(510,103364630306868),(511,125906699231284),(512,8892344059557907267636),(513,9445872497402972487732),(518,9335083936123962064948),(519,14765154356),(520,13154541620),(526,12617670708),(529,9298240004618901356740),(543,14499618272979467206722),(548,15385134060406556999730),(557,123705729687700),(579,3547421),(589,389300641935232441916208542080267184160785),(593,104464746012807),(598,1044945627622998150),(616,38388006895683748747452445),(618,900800198816596040),(636,864771401797632064),(643,104464947290247),(645,105014904504479),(646,115457101755155196991250463),(660,13245334269153927553118),(661,106115691282594),(664,104464947339399),(675,80273342496854),(678,96218610131094),(680,15369576596),(682,684627416702812184),(684,1008886589873487968),(686,864775251229179968),(688,1085493419378811016),(691,119860593524856),(692,887298197302730884),(693,87421308928120),(694,1013432525396369528),(697,1013429776952729720),(699,84122774044792),(703,87971198992517),(706,761192459464155256),(709,8892344063958369771656),(713,70125113858433385780805764),(718,14966956190),(723,87971199090823),(729,3514721),(732,1153060605445120093),(733,3449189),(736,65977208004695),(738,1026918033095172228),(739,3481959),(741,9445602263833278513314),(744,905307647540011128),(745,3481969),(746,7674777890300112208007),(748,16980222153),(750,13577871053491706593360),(751,13208440776058035019846),(760,14020097521898996146236),(769,1013416029299310728),(771,76171182081789450612244640),(778,16980336836),(780,97318054715526),(784,108312969494662),(791,1026904286045216792),(797,1720444884026376251),(801,13422755937),(811,711649014467035166),(819,10603995231),(820,9482495739884526026888),(822,14020097521897922011165),(828,7416248718502241697832),(831,139103053660280),(833,12885336089),(844,15369732297),(845,77380144848956865694474416),(848,107598678099293235598630948),(849,1802373),(850,9445818456959444811977),(851,8560194566646207381639),(857,13422485529),(863,864774699459452952),(868,1076487868250661060),(869,1085487370991116408),(876,1008890439170834528),(882,62870046294216368882516103),(885,1044949476249731207),(889,106113543643272),(894,1720444885033402462),(895,9335137974920974426265),(896,123158725075031),(910,1139543211976958105),(923,1008889887535661109),(926,110511657263237),(934,123158188204096),(936,1720444885033271358),(938,3416421),(939,2353039321721917269672125079879748),(940,3416445),(945,87971199107219),(946,3383679),(947,3137917),(950,8117297059694409482372),(952,16979828889),(954,869282149525799048),(955,13208364209916567396422),(957,1080947481573662744),(958,1062975419631304873),(968,84122639728692),(971,9445818463007429746864),(975,84122706968709),(978,80273342496888),(979,104465350074518),(985,8892375602350102446216),(986,3383655),(988,125907571515539),(1000,905311496569036933),(1001,127558718398628),(1017,1212509),(1019,62870636653085369849487502),(1020,716158662482231443),(1024,96718234826099057001496593),(1025,7084252354570109820981),(1032,140754468741308),(1034,14093884496544566927454),(1054,16980385940),(1055,314474553190408551085539557407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724843,get4 s2724843 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724843 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd2c1a180590611 0x89c3dc87a48083 0x19942108148808f 0x192c397860f02b2) (w 0x1a43ba837080d3 0x1140e087490e42 0x1640078347080a 0xe54139832b008e)) (q (w 0xee41da869906de 0x89c2488041074a 0x8c00383170f72 0x1041da81c0808f) (w 0x124400387b9044e 0x11c18d83170046 0xc7a011c3170656 0x3b2020c419096e))) (q (q (w 0x1c82023c73707b2 0x1a6319872f07b6 0xd0c1da8023008e 0xb1a023c491062e) (w 0x10ec023805105de 0x25401180ec812b 0x2540118736812b 0x2ee29d81d0812b)) (q (w 0x5f42a8801d00dd 0xc5c04080bb089e 0x14ec2b083b50046 0x2ee00e85508103) (w 0x25414180810d7d 0x6a204ac0470046 0x20434140ed83a6 0x11c040c2c705de)))) (q (q (q (w 0x52604a80230c66 0x12b401780ed09d1 0x19fc3658027071e 0x52430a8551096e) (w 0x2540238491062e 0x9c1cd8080804f 0x11c01183170c66 0x2c2a84027812a)) (q (w 0xc5c1e28023004e 0x3c1d282fc8017 0x15440608036804f 0x105420380270046) (w 0xc5c248800b0d32 0xbc05d809a805f 0xc5c0058699080e 0x2c06a85508017))) (q (q (w 0xf141da8040805f 0xc241a883550686 0x2c2088491000e 0x1baa017c02f062e) (w 0xc5c0178027075e 0x9e248800b034e 0x189a017c28b0149 0x106017862507b2)) (q (w 0x11e39083db0c65 0x1f4c0cf804100d1 0x8c00580270796 0xbc1b6400b8922) (w 0xbe27e8512804f 0x1ba020c32704ed 0x741938069863a 0x10441e486dd00aa))))) (q (q (q (q (w 0xcf435480ad050a 0x1c2118341092a 0x8c319800b062e 0x14ac0f98068803b) (w 0x10440d286dd00aa 0xcf435480ad050a 0xc5c0038341092a 0x1b7202ac0230c66)) (q (w 0x71c01c803b0082 0x1c33c87a5050a 0x172a020c0230c66 0x2b428f851d03a6) (w 0x10420883c50d06 0x1f4c230801f040a 0x18cc18b800700aa 0x1df200ec01d0046))) (q (q (w 0x10441e280ad06ee 0x10202ac023062e 0x7600e80550176 0x32c020c3db0e5d) (w 0x91401186330e42 0x13202ac01d000e 0x13602a86dd0046 0x86c20683770659)) (q (w 0x1a6402686a9092a 0x13600e800b062e 0x17c1a584950159 0x2c18b872f0796) (w 0x76026801d0046 0x7600e8023008d 0x12a02ac42506b5 0x2440244035806a)))) (q (q (q (w 0x12e05487208093 0x3ca034c16706b9 0x2042037c335107a 0x32c28380a30586) (w 0x1bc06680bd0f4a 0x14d41ae816f064a 0xf7c319871d00d2 0x1a619a80f30816)) (q (w 0x1d2c037c20b0e7d 0x5e430788010b02 0x161416480ff028a 0x15dc03487450a0e) (w 0xa6c06680bd0f4a 0xc9436e80c90c96 0xf7c319840b004a 0x3cc065833501e6))) (q (q (w 0xe743074069866a 0x2061198237014a 0xcd407980691079 0x24606783a880d3) (w 0x1e9204ac5290bbd 0x153415683fd05fe 0xd4a04dc5310d26 0x26e04d856b01a2)) (q (w 0x6e40ec81fd04ed 0xeb40cf84930712 0x2a613e861707fe 0x7f40ec84970621) (w 0xe2413381b904ee 0x189413e80270c2e 0xfd417940ad8c3a 0xcc42858613107e)))))) (q (q (q (q (q (w 0x1cc02886350c2e 0x82205dc61d04fa 0x6e40f78555052a 0x18dc05d82770f4e) (w 0x185c14b80ad00e6 0x2a431484ff0602 0x187413e8625004e 0x1d5403a83c4815b)) (q (w 0x20fc04183f50be6 0x9dc14f850b0c26 0x3540dc86110c6e 0x9040c681990712) (w 0x14431a80ad04d2 0x18a431784ff08a6 0x185c31586250152 0x1d630e827d004e))) (q (q (w 0x7fc313858b0621 0x184430986370596 0x18d407580450072 0x9c028838901aa) (w 0x13fc03a861d04fa 0x187413e80d5043a 0x904022c0510c6a 0x9f401383ff0c52)) (q (w 0x2a630e82570c3a 0x20fa056c05104ad 0xa5c05dc6370fe6 0x2a4056863509fe) (w 0x184c3148625008a 0x9f4180855501d2 0x30603a861d004e 0x30407580bb0c25)))) (q (q (q (w 0x2b431a8625008a 0x1d430e862909fe 0x76a022c0a9052e 0x124c1c481b90072) (w 0x1d402283ad033e 0xe630e827d004e 0x2cc2e181750c6d 0xeb4314826d031a)) (q (w 0x18943158241052e 0x1dec31880ad0c6a 0x9c30e827d0072 0x17c43b38082808b) (w 0xa7c170817480eb 0xc4424a86a68153 0x18dc0548629033e 0x189402886350c56))) (q (q (w 0xe2406a81b90c22 0xe4318877b008a 0x9e30e802704fa 0x11631980510c49) (w 0x18aa054c3d90c65 0x32c1c882630d42 0x189c09584a7020a 0x142431983dd0152)) (q (w 0x18dc31a86290a06 0x80c2f987550eb2 0xb2431286350c6e 0xb5430986170a56) (w 0x124c13f40ad808a 0x14ec12684b90196 0xc4431240b38c2e 0x12941fa802e8177))))) (q (q (q (q (w 0x66c05d80790d32 0x7dc2f987590196 0x142431980b30c62 0x11431a80ad0c56) (w 0xb4c16886170a56 0x1772017c6370592 0x188c2fe8079073e 0x1dec29e83e304a2)) (q (w 0x10943a885f70ba6 0x18c426386350c4e 0x66c319862b0c6e 0x92c0b8860680f3) (w 0x1e405282170bfa 0x134430886170c62 0x18ac31a8627084a 0xf8c31140798c6e))) (q (q (w 0x3c403c800b0c66 0x189c21284d10c22 0xb240568327005e 0x185c29582d105a6) (w 0x18d416a86130c6e 0xfd441f402f808a 0x10bc0438132808b 0xfd408d871880f3)) (q (w 0x13fc100802d0e46 0x33c39082210e2e 0x14367843b0086 0xb7439086cf07c6) (w 0x77c052402d826e 0x2b60cf80a4810f 0xb2059c01d0e71 0xfd408d40bb87b2)))) (q (q (q (w 0x3cc01183c70e4e 0xb405d87290e5a 0x89410f808509fa 0x135c1ee8004810b) (w 0x842002c02d010a 0x14021870f0046 0x14397802d07ae 0x4412d8602800b)) (q (w 0x26420080e101ce 0x5ec07d800502f6 0x15c0524005800a 0x160678004805b) (w 0x1c82021c42503e1 0x3241754057883e 0xa8c1fc8070810b 0x148417a852680e3))) (q (q (w 0x2ee0ed80a48133 0x3062098405001d 0x1492076c28f0c75 0x123c39f40f18cfe) (w 0x15a40c5410588fe 0x96c07080e7002a 0x55c02e86008237 0x17fa099c6390cae)) (q (w 0x52c0a8801500ba 0x169c08080e10266 0x56067814501f6 0x5600a80cf08b5) (w 0x46c00a830f03d9 0x46416e80ef0446 0xc3c0a28101002a 0x54c32b4015802a))))))) (q (q (q (q (q (q (w 0x57c1ba405d8ab2 0x39c070805d07a6 0x5600a814501ca 0x5600a80cf03d9) (w 0x3c09183b30dc9 0x9c401d808f027a 0x9a01dc0890222 0x5416e805d8512)) (q (w 0x1cbc0ae86328237 0x432091c0150236 0xeac1d983b7048e 0x34403d801b069a) (w 0xd64050401b811a 0x26c068833900f6 0x234088856b0ae6 0x1a4c1be407b85b2))) (q (q (w 0x53c319407b80f6 0x540a2807b0cca 0x32a03dc1230236 0x3a41ea855506a6) (w 0x17f40a8861301d6 0x1ec0918119002a 0x2860ad860e811b 0x1ee08d807b011a)) (q (w 0x54319811b0141 0x54319408d8236 0x1fc37240a18236 0x142c087831d0ada) (w 0xeec349808900fa 0x90c03f856680fb 0x23c04d81bd0222 0x1fe03e83bb04ee)))) (q (q (q (w 0xab40d183fd0f49 0x1fc047c2d90a16 0x23a03ec69300fa 0x6c3d2407f8d26) (w 0x26c0de86190ff2 0x1f405f807f04ee 0xec05382408037 0x9a201dc277063a)) (q (w 0xaf402987f70b8a 0xec16c850b055a 0xc044813f0ae6 0x53c33286930036) (w 0x48c03d808d0142 0x18ca00dc1450236 0x6c08d864b02aa 0x1c1834015802a))) (q (q (w 0xee24b80a48037 0x1a2029c3b500bd 0xa74089405f87ba 0x1ee181819680d3) (w 0x24203ec1510575 0x11d4093407f8046 0x2360cc80a48113 0x292047c2530149)) (q (w 0x125405240918926 0x28611e80a48137 0x292033c0670149 0x184052406d80da) (w 0x16e02d80a480c3 0x292053c19d0149 0x6dc05240bf836a 0x19603280a48197))))) (q (q (q (q (w 0x292068c1cf0149 0x76405240e98372 0x43e0eb80a4821b 0x6f2052c1dd0149) (w 0x6fc0d54111837e 0x46e0df84988227 0x1b32091c08f0149 0x13e2093c6d30046)) (q (w 0xec1a3413381d2 0x3bc049413d80da 0x13541ee85468127 0x440498309027a) (w 0x6c19582810036 0xde01b801b8f4a 0x151c3d2801b03c9 0x4f603981128127))) (q (q (w 0x29209fc27d0dbd 0x1b405d414980da 0x54e0748092829f 0x5562fc85c90569) (w 0xd22001c0030581 0x8c20abc06d0076 0x39c049415980c2 0x18d20adc19501fe)) (q (w 0xb4049415d80a2 0x5640bd815b030e 0x57e030879e82b3 0x37e07180df0125) (w 0x38e01187010e29 0xe620b8c0e90149 0x19c0c0417d814e 0xd20c0c0fd01f6)))) (q (q (q (w 0x11bc0fb820f059a 0x170c2e785f308da 0x9920c3c509098e 0x11220c5c25f04ba) (w 0xe5c04a85f3079e 0x65622985030a12 0x1b20cbc2750e5d 0x1c5438080050502)) (q (w 0x65c31386d10e5e 0xacc130818a8333 0x1b6407e418b832a 0xc091859301d2) (w 0x1ca40c5872d0076 0xbb439880050d0a 0x1bcc32e842d0e4e 0x1c0401181990e66))) (q (q (w 0x65c313872f0e2a 0x1439782810da2 0x62e36881970c4e 0x5f4049419584fa) (w 0x33c07e80e101ce 0x39e0c58195050e 0x1cba0cac57f02b5 0x65c31340e781ce)) (q (w 0x62a073c0e7032f 0x38c397418b850a 0x38e0c586270e4e 0x18c067813d0731) (w 0x39c39780f30502 0x11540c586270e2a 0x1b407940e381c6 0x39c38a80e3032e)))))) (q (q (q (q (q (w 0x39e056826c81c7 0x1ddc37e81c5045d 0x142422983870a5a 0x12cc0c98458827b) (w 0xa84259812f0a0a 0x3a4091412f8a0a 0x24a0c5c05b0076 0x26009800f0012)) (q (w 0x3e0168061006d 0x9a009c08d04d1 0xafc00940278506 0x1b43e8815a8027) (w 0x50c085402d82de 0xde01d806d02f6 0x23636980050c51 0xe2a00dc0cd0035))) (q (q (w 0x200a085c03b00da 0x2440d64143853a 0x5ee00386fe82b7 0x1c3a0c9c1d50069) (w 0x1cfc08284750166 0x170c2f98336820b 0x2be05783c6832f 0x64a0ccc08b06f1)) (q (w 0x6ec0aa80550626 0x1d9421284c708a6 0xf4091405588ea 0x7ec0d6403d81d2) (w 0x2bc13b4123814a 0x12dc3cb867e815f 0x22c04781990122 0x1dc1d0409185ba)))) (q (q (q (w 0x47c1b5810906c6 0x121c3b282cf023a 0x17b42f081f109a2 0xa8c3368509084a) (w 0x47600381ee80ef 0xcca08fc0070361 0x1c2c94155800e 0x666003837c8327)) (q (w 0x142a0cdc0070701 0x1c201419d800e 0x68e003876c833f 0x1eca003c0070705) (w 0x24c03280870c42 0x2f400741a58076 0x10e0a68042834f 0x3fc07d80b9001d))) (q (q (w 0x31e23a80c68173 0x1020a6c2930c65 0x18cc3908749004a 0xd843ab40418dba) (w 0x10ac04a41a986ca 0x2ba04ac5090652 0xb6c11c81af0592 0x1bdc05881190546)) (q (w 0x1c8404a83f50e82 0x129c23a84530352 0x18cc1ed8505098e 0x112204ac74b0e42) (w 0xa9c15985f304ba 0x114c04a842707d6 0x1414390801d0e72 0x10439f874b0a12))))) (q (q (q (q (w 0x18cc13d8745029a 0x18cc13d8040812b 0xd7c00b807a8083 0x114c06382fb0d42) (w 0x740828739094e 0x10ac19a85090e82 0x179c3b285bb072e 0x1ee28287210bc2)) (q (w 0x1ec057c2e70165 0x254020873f029a 0x2ba03dc7450e96 0x1ec15385f30eb2) (w 0x254390873f029a 0x1063a2874b0082 0x81417c82710219 0x1b2418a832102c6))) (q (q (w 0x13b434d800b004a 0x1cbc29d83b5011e 0x10401d86dd008e 0x71c31987210d66) (w 0x122020c63304f6 0x15c3a54047865e 0x40406682548093 0x15da02bc1650eea)) (q (w 0x1ed43b28337044e 0xfd4252809880f7 0x183c1cf835709b6 0x16b40b681770c96) (w 0x1704263807b0b9a 0x4143a5806d032a 0x1d1439086dd0e7e 0x1ee3a486430082)))) (q (q (q (w 0xb242e6817304ed 0xe7c11a821709be 0xc0bb85770c1e 0x1ce42458721032a) (w 0x1cfc2638049003a 0x1d540c883c8812b 0x15dc0088197017a 0x46c04a806300b2)) (q (w 0x7439c848b0e7e 0x1d2c02080490e8a 0x4636e864300f6 0x6b2024c43b01e5) (w 0xec0438003055e 0x22c390804900da 0x1b740488041011e 0xf0c1d285d48093))) (q (q (w 0x24c006852501e2 0x89c2bb80fd017a 0x9da03dc0410336 0x45c0f482d10222) (w 0x3d43d280b5078e 0x1ec031805901ee 0x1040cd816d02f6 0x4404580490c86)) (q (w 0xe32008c6dd0e92 0x183c1fc8071073e 0x5140b681770c96 0x129c21081950082) (w 0x7402b87390cca 0x190c03687210082 0x10400886dd0e8a 0xbbc00381a28093)))))))) (q (q (q (q (q (q (q (w 0xd2c01e82c70632 0x192c021839502ae 0x10403685110876 0xada003c74b0076) (w 0x1994003803d82da 0x104321806d00ae 0x1e00886dd0092 0x5b43e885770431)) (q (w 0x1d8c3d240498c96 0x15c04e806304aa 0xf041f6405782ca 0x1d941bf813d06ce) (w 0x17ac16782cd0f6a 0x19b4268835f0bc2 0x4bc21083f90086 0x11ec024850908a6))) (q (q (w 0x7439c87410dee 0x1d2c02080570cca 0x1c321873f0e42 0x6a003c6dd0022) (w 0x34c0d14011817a 0x3e200dc4170192 0x3941c980c90ba2 0xfcc2b3401d82c2)) (q (w 0x13443a480c10bb2 0x9dc164813b0272 0x2f43d280e9008e 0x1b40af80fd01fe) (w 0x3943908643083e 0x1d2c00381210cca 0x10e00382790082 0x199400087710e91)))) (q (q (q (w 0x190c021864b003a 0x600380410e96 0x59c22d81a70329 0x1d2c165806e800f) (w 0x1c3c3a285810e42 0x1c33281590dba 0x7602080010e5e 0x1d1400e807d0e95)) (q (w 0x1c332864b0536 0x1cbc02081590dba 0x4b43a5401d8002 0x7430740438e92) (w 0x1cbc020819502f2 0x20f4021401d8002 0x7400780bd0102 0x1c84325829b0296))) (q (q (w 0x19940ac86dd0e8a 0x104000872f000e 0x10e070800e803b 0x740b780b9032a) (w 0x7602080010e5e 0x514332804f0e7d 0x6540bc860f046e 0x1c36e829b0e96)) (q (w 0x1b43a2872102b2 0x1cbc00e802d0c96 0x10200ec0410002 0x11e000872f02b2) (w 0x126387805f0e41 0x8a4087815b0149 0x1c843a580a3025a 0x9dc33286dd003a))))) (q (q (q (q (w 0x57c07e801101d2 0x192c14d8145000e 0x4397819502de 0x13e02386dd0082) (w 0xfec116818f0935 0x10b441f812d0bf6 0x36c3a582cb0106 0x1243a48505009e)) (q (w 0x5bc307864b0536 0x1bdc0ca814502f2 0x11c36e87210e82 0x439780070cca) (w 0x9640c140498082 0x8ac116818f00f2 0x17ec2f983f707f6 0x20c41f8509025a))) (q (q (w 0xa7428281510596 0x40c0b7864b0e96 0x20f405a80fb0e92 0x19c05e80e10c1e) (w 0x1c3328049001e 0x1cbc39087410dee 0x11c36e80410002 0xde29d8036801f)) (q (w 0x53c13b80a30359 0xc34005801101d2 0x1ecc01080fd006e 0x4397804100da) (w 0x2e00e800f0076 0x1ecc00583190aed 0x74007806d0076 0x64000872f0082)))) (q (q (q (w 0x1b72000c0010e5e 0xcda005c749004a 0x2aa007c7b50eca 0x761c9809301d2) (w 0x86032805b0125 0x38a01bc0eb0125 0x1bac163404187b6 0xa0c00040478686)) (q (w 0x13e13e80008093 0x15e39180250d9d 0x16600083dd0229 0x1b3a02bc0570e29) (w 0x14402b403f807e 0x1c5402586ce80bf 0x18e09586cc8097 0xce0a084b10065))) (q (q (w 0x1dea032c3e501c5 0x9c02c812b09ae 0x5d2033c0010092 0x1be25380d9028e) (w 0x4ac31580670c6e 0x57401380590c4e 0x1c60008049022a 0x7431b81870c25)) (q (w 0x184422c83b10eaa 0x140415182630542 0x114c03386230c5a 0x16409584a70c56) (w 0x12408a815d004e 0x12431380710002 0x11c1a78422803b 0x26c18b83cb00a6)))))) (q (q (q (q (q (w 0x4ac26b801d0c52 0x144402c86230c4e 0x12408a815d004e 0x45400083d90002) (w 0x1b5200ec0010502 0x194a013c04f02b2 0x1e00e8159000e 0x7407d81a701fd)) (q (w 0x7401380e2808f 0x6540218046804f 0x13c3704043803a 0x1261ec80e2808f) (w 0x74023805382b2 0x1aa023c7250002 0x202cc00107ba 0x48c0a7406787b2))) (q (q (w 0x64c07e80bd0266 0xacc36d803b0006 0xcd40038127085a 0x50c013806d0046) (w 0x11c03380e3005a 0x413e801d00b2 0x4fc00e800100a6 0x74029800100a2)) (q (w 0x73400040078002 0x7402786cf026e 0x64c07e4027800e 0x1dc01d80b70006) (w 0x199c19183f90e3e 0x1bcc32381450cb6 0xcd4036803d0086 0x13c3678137004e)))) (q (q (q (w 0x11c00e80ef0052 0xa600387190e36 0xd5c26d86690b71 0x16b42e680e9001a) (w 0x10c07e800f0022 0x361cf84c7003a 0x16cc3aa85d300a9 0x10f42d785ad0b62)) (q (w 0x3411d80c507ea 0x196c333860b073e 0x15c01f86f302ee 0x51423b804f0d9e) (w 0x6c02187170c8e 0x9c19a802300da 0x1c6c38c80290e46 0x140400e8047000e))) (q (q (w 0xb5c05240078002 0x1a006c2770176 0x1192000c0010502 0x405683170136) (w 0x41108624800f 0xe640038622801f 0x3c1ee8001015a 0x3c00c80488023)) (q (w 0x1c149400f8022 0x3ca003c00f0516 0x33c07387210032 0x4003804d0c66) (w 0x4003804d0526 0x189400286ce800f 0x4134400f8002 0x6e000826c8023))))) (q (q (q (q (w 0xac200ec0010481 0x413740238002 0xa600080d4804f 0x35a016c0010185) (w 0x40c2403d8002 0x10e000828c807f 0x1e42023c0010649 0x408f40498002)) (q (w 0x13e000832a809b 0xcc2029c00100e5 0x40aa40558002 0x19e000819880b3) (w 0xe62035c00105fd 0x410440718002 0x1de00083ee80e7 0x4a203cc001033d))) (q (q (w 0x4207407b8002 0x206000841c80fb 0x79a041c001049d 0x412d40878002) (w 0x24600082b88117 0x78a04ac00102d1 0x406740998002 0x1600080048137)) (q (w 0x5204ec001014d 0x403f40158002 0x28e000822480ff 0x5f2009c0010025) (w 0x404640a78002 0x37c3b180928003 0x18ea046c2c50e7a 0x1ac04940ab859a)))) (q (q (q (w 0xf4049406b8102 0x27400d402d805a 0x164035401b807a 0x67413b80bf01d2) (w 0x95c39040138026 0x9a056c6cf00d7 0x204049803d013a 0xb74032800e804f)) (q (w 0x2201ec721015a 0x1b2c1a48009879a 0x1c01d806d0216 0x206028808280cb) (w 0x29c2bb80130301 0x20431980490ee2 0x52204ec03d0106 0x2fc05083730076))) (q (q (w 0x2b6003809b014e 0xa5413b807302a5 0x2b408e806700ee 0x29c05180530aee) (w 0xf643a286330136 0xb6413b4077807a 0x3a425140ad817e 0x16c27180a4815f)) (q (w 0x16403c80270a4e 0x1f401040598076 0xec02c80a1014a 0xf4020807680b3) (w 0x44c015804e80ef 0x18cc024807100a6 0xf403b808300a2 0x14436f402b800e))))))) (q (q (q (q (q (q (w 0xac142804f8dba 0x1a8a015c077007a 0x14c08987d1024a 0x1c02480a300e2) (w 0x1994072807e8093 0x192c1fc829f107e 0x1ce431985030092 0x1c01e80f307b2)) (q (w 0x1243a686dc8093 0x1dc0e4802b00ee 0x1260ae86328057 0x1d1203bc0870e91) (w 0x1405440878616 0xf401580a18082 0x1ce417b873a8057 0x10404e40a3800e))) (q (q (w 0xc387409d807a 0x1c26b83d70236 0x1440298113003e 0x124041809b00e2) (w 0x13c04e8285000e 0x1fa001c03d0056 0xf6431980a70aee 0xf4020803d01e6)) (q (w 0x1ce414386d2803f 0xf6439f4041800e 0x7c20f8041047e 0xe001802b007a) (w 0x38c00180a10079 0x7e00387168007 0x3ec080806101bd 0xfd441f865e8057)))) (q (q (q (w 0x11c22d829f007b 0x18a404d80850c92 0xc05184fd0002 0x2b2020c007003e) (w 0x6c0338393006e 0x1b4c1ee812a806f 0x7c00180410512 0x7e0038739000e)) (q (w 0xce23b84ff0065 0x20f2020c04d004d 0xe4319404d805a 0x1c8412b804a8073) (w 0xaa025c0030876 0x1da015c1670136 0x162028c43b00be 0x14d403c804d0196))) (q (q (w 0x4e2b58012809b 0xa7c00e80290c95 0x16c006401d852e 0x27c039400d81d2) (w 0x9c016809300a6 0x167435240298036 0xec27783050642 0xb60038003076a)) (q (w 0x62c0168023004d 0x23c001816b0a76 0x3ec04583728047 0x26c0b38101011a) (w 0x14329402d800e 0x1432040538c26 0x1436b40598c22 0x102c023405b8c5a))))) (q (q (q (q (w 0x19202fc0490106 0x55a030c6330132 0x26404880098012 0xed416e806100ba) (w 0x18600380190076 0x26c03681c3008d 0x1444030803900cb 0x17e16e801900be)) (q (w 0x17c01c809b06e5 0x1c00c801b05ba 0x136205804c8073 0xdc2b5800d0051) (w 0x840b8400d8036 0xfd4114807d034a 0x34332883f025a 0x1343a48503003a))) (q (q (w 0xb7400c801f0076 0x12c01c8289002a 0x12c01c86b30006 0x194004400d8006) (w 0xec1da80990122 0x143194009800e 0x943a440218dba 0x1872012c051009e)) (q (w 0x2600180230012 0x8400483dd00c5 0x3401285110032 0x12a004c0030096) (w 0xf84025402187ba 0x1b7401186b28073 0x9428880090072 0x3400180190096)))) (q (q (q (w 0x1a402286628013 0x13fc043802d008e 0x12c0018745003e 0x1d1416e805d0012) (w 0x84103400d8012 0x260048745001a 0x240fc82e50471 0x3417181b2801b)) (q (w 0x3600682df0012 0x7e1f4855f007d 0x8600484c706f5 0x83c0768017003d) (w 0x17342fb82fb0d42 0x1ed42e381f50eaa 0x72c01082a90b86 0x129c27e8509098e))) (q (q (w 0xcc0f540178012 0x142437387550eb2 0x10bc26380ab0426 0x9dc0c4865b0852) (w 0x5c0d781f70592 0x6c38b84890e36 0x10ec02b83970032 0x1c004806b0006)) (q (w 0x16441af843e803f 0x170c2e7808909b6 0x196c2178429003e 0xe5c16482770312) (w 0x6c28484a703ee 0x131c00786e707ce 0x1c6c00b81af08a6 0x15c38b80090912)))))) (q (q (q (q (w 0xc00c806b0876 0xa5c008400f800e 0x1d6435085f1031a 0x140c00785f30eaa) (w 0x15c0048717094e 0x1c03580030876 0x204007c7210e32 0x7e00180510512)) (q (w 0xac034803d008d 0x6400f84fd001e 0x1c16e805d0006 0x1a403a86608043) (w 0x6400780090056 0x3416e805d0006 0x2006c01f0042 0x1c006800f07c2))) (q (q (w 0x9dc06880fc8003 0x2142ae807100aa 0x8600d861d0136 0xb3c00b820d03f1) (w 0x78405780530c56 0xa5c14c82a5004e 0x16c00480010912 0x1401780430af6)) (q (w 0x64010809500b2 0x34001801f0a22 0x5c037862a802f 0x14440078021000a) (w 0x340018019003e 0xf8400480010912 0x5fc01a4001801e 0x4240838215067e)))) (q (q (q (w 0x63c2e98131026a 0xc42fd85f70652 0x414263850d012e 0x1bdc3a080090e7e) (w 0x1ec32580150e72 0x37400582cb085a 0x199420580470092 0xc3a4801b0026)) (q (w 0x64003800f0002 0xb2411c40058006 0x15ac014873f015e 0x7403a8665006e) (w 0x1ce4007800905ba 0x6c00285110002 0x684008400b800e 0xacc40a82970be6))) (q (q (w 0x1425385030a12 0x1c00087390012 0x2bc0568040800b 0x10b433282d50ad6) (w 0x2c36e873f000a 0x6400d8001001e 0xe31b80018006 0x4001824900e1)) (w 0x105d2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h64 h91 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724843 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1106 85),Z2358,Z3897⟩,⟨(R Z298 u69 69),(R u28 Z1409 28),Z2654,(R Z3998 u107 107)⟩,⟨(R (R Z617 u92 92) u108 108),Z1659,(R u57 Z2950 57),(R Z4102 u127 127)⟩,⟨Z827,(R u37 Z1961 37),Z3614,Z827⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),Z2389,Z3927⟩,⟨Z401,Z1518,(R u101 (R u85 Z2736 85) 101),Z4022⟩,⟨Z700,Z1761,(R (R Z3205 u122 122) u125 125),(R (R Z4130 u107 107) u124 124)⟩,⟨Z925,Z2034,Z3689,Z925⟩⟩,⟨⟨(R u65 Z127 65),Z1217,Z2465,Z3946⟩,⟨(R u106 Z492 106),Z1545,Z2803,Z4046⟩,⟨Z773,Z1863,(R (R Z3315 u124 124) u127 127),(R Z4156 u124 124)⟩,⟨Z990,(R u57 Z2076 57),Z3784,Z990⟩⟩,⟨⟨Z181,Z1294,(R (R Z2588 u113 113) u122 122),(R Z3974 u115 115)⟩,⟨(R u91 Z541 91),Z1608,(R Z2885 u64 64),(R Z4078 u127 127)⟩,⟨Z804,(R u37 Z1907 37),Z3501,Z804⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2233 44),Z3873,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1111 85),(R u106 Z2366 106),Z3906⟩,⟨Z331,(R u28 Z1413 28),Z2658,(R Z4004 u115 115)⟩,⟨Z622,(R u101 (R u65 Z1698 65) 101),(R u57 Z3106 57),(R Z4107 u115 115)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3618,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2398,Z3932⟩,⟨Z405,Z1529,Z2765,(R Z4031 u124 124)⟩,⟨Z719,Z1782,(R Z3210 u122 122),(R Z4134 u115 115)⟩,⟨Z930,Z2045,Z3742,Z930⟩⟩,⟨⟨Z139,Z1221,Z2481,Z3953⟩,⟨(R u106 Z498 106),Z1553,Z2812,Z4065⟩,⟨Z779,(R Z1869 u108 108),Z3328,(R Z4165 u124 124)⟩,⟨(R u28 Z1007 28),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3791,(R u28 Z1007 28)⟩⟩,⟨⟨Z185,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2593 u122 122),Z3981⟩,⟨(R u91 Z550 91),Z1634,Z2908,(R Z4084 u107 107)⟩,⟨Z812,(R u37 Z1913 37),Z3519,Z812⟩,⟨(R u85 Z1066 85),Z2276,Z3877,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1133 21),Z2370,Z3918⟩,⟨Z344,Z1470,Z2685,(R Z4011 u124 124)⟩,⟨Z648,Z1731,Z3158,Z4112⟩,⟨Z898,(R u101 Z1998 101),Z3644,Z898⟩⟩,⟨⟨(R u1 Z102 1),Z1199,Z2412,Z3936⟩,⟨(R u65 Z437 65),Z1537,Z2770,Z4036⟩,⟨Z747,(R (R Z1815 u107 107) u115 115),(R (R Z3236 u59 59) u64 64),Z4139⟩,⟨Z943,Z2051,Z3761,Z943⟩⟩,⟨⟨Z172,Z1225,(R Z2487 u108 108),Z3964⟩,⟨Z502,(R u91 Z1580 91),Z2842,Z4070⟩,⟨Z785,(R u101 Z1890 101),Z3393,Z785⟩,⟨Z1019,(R u44 Z2175 44),Z3828,Z1019⟩⟩,⟨⟨Z189,(R u123 (R u91 Z1385 91) 123),(R Z2618 u59 59),Z3987⟩,⟨(R u44 (R u28 Z585 28) 44),Z1642,(R u57 Z2915 57),(R Z4090 u115 115)⟩,⟨Z817,(R u101 Z1934 101),Z3546,Z817⟩,⟨Z1076,(R u101 Z2311 101),Z3881,Z1076⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1144 21),Z2379,Z3922⟩,⟨Z378,Z1510,(R (R Z2695 u115 115) u124 124),Z4017⟩,⟨Z671,(R u106 Z1753 106),(R Z3182 u64 64),(R (R Z4126 u107 107) u115 115)⟩,⟨Z920,Z2028,Z3663,Z920⟩⟩,⟨⟨(R u65 Z116 65),Z1205,(R (R Z2434 u107 107) u127 127),Z3940⟩,⟨Z486,Z1541,Z2792,Z4041⟩,⟨Z753,Z1841,Z3306,(R Z4145 u124 124)⟩,⟨(R u91 Z970 91),Z2056,Z3776,(R u91 Z970 91)⟩⟩,⟨⟨Z176,(R u57 Z1242 57),Z2563,Z3969⟩,⟨Z506,(R u91 Z1596 91),Z2875,Z4074⟩,⟨Z792,(R u101 Z1898 101),Z3458,Z792⟩,⟨(R Z1037 u92 92),(R u44 Z2229 44),Z3854,(R Z1037 u92 92)⟩⟩,⟨⟨Z262,(R u28 Z1405 28),Z2650,Z3992⟩,⟨(R Z613 u108 108),(R Z1654 u92 92),(R u57 Z2927 57),(R Z4098 u124 124)⟩,⟨Z821,(R u101 Z1940 101),Z3570,Z821⟩,⟨(R u21 Z1082 21),Z2345,Z3885,(R u21 Z1082 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),Z2359,Z3900⟩,⟨Z305,(R u28 Z1410 28),Z2655,Z3999⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u57 Z2951 57),(R Z4104 u107 107)⟩,⟨Z830,(R u37 Z1969 37),Z3615,Z830⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1168 85),Z2390,Z3928⟩,⟨Z402,Z1519,(R u101 (R u85 Z2742 85) 101),(R Z4024 u107 107)⟩,⟨Z702,Z1765,(R (R Z3206 u122 122) u125 125),(R Z4131 u107 107)⟩,⟨Z926,Z2042,Z3716,Z926⟩⟩,⟨⟨(R u65 Z128 65),Z1218,Z2471,Z3948⟩,⟨(R u106 Z495 106),Z1547,Z2804,(R Z4047 u124 124)⟩,⟨Z775,(R Z1865 u108 108),Z3321,(R Z4157 u124 124)⟩,⟨(R u28 Z991 28),(R u106 Z2161 106),Z3786,(R u28 Z991 28)⟩⟩,⟨⟨Z182,(R u28 Z1299 28),(R (R Z2589 u113 113) u122 122),Z3977⟩,⟨Z543,(R u28 Z1611 28),Z2900,Z4079⟩,⟨Z805,(R u37 Z1909 37),Z3505,Z805⟩,⟨(R u85 Z1060 85),(R u44 Z2240 44),Z3874,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1112 85),(R u106 Z2367 106),(R Z3908 u107 107)⟩,⟨Z332,(R u28 Z1414 28),Z2660,Z4006⟩,⟨Z630,Z1712,(R u57 Z3112 57),Z4108⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),Z3619,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1190,Z2399,(R Z3933 u115 115)⟩,⟨(R u1 Z408 1),Z1530,Z2766,Z4032⟩,⟨Z724,Z1785,(R (R Z3232 u59 59) u64 64),Z4136⟩,⟨Z932,Z2046,Z3756,Z932⟩⟩,⟨⟨Z141,Z1222,(R Z2482 u108 108),(R Z3958 u124 124)⟩,⟨Z499,Z1563,Z2815,Z4066⟩,⟨Z780,(R Z1870 u108 108),Z3329,(R (R Z4166 u124 124) u127 127)⟩,⟨Z1012,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3811,Z1012⟩⟩,⟨⟨Z186,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2601,Z3982⟩,⟨(R u91 Z555 91),Z1635,Z2909,Z4085⟩,⟨Z813,(R u37 Z1914 37),Z3521,Z813⟩,⟨(R u85 Z1069 85),(R u37 Z2281 37),Z3878,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1140 21),(R u106 Z2372 106),Z3919⟩,⟨(R Z348 u69 69),(R u85 Z1475 85),Z2686,(R Z4012 u124 124)⟩,⟨Z656,(R Z1734 u42 42),(R Z3179 u64 64),(R Z4113 u127 127)⟩,⟨Z901,Z2009,Z3654,Z901⟩⟩,⟨⟨(R u1 Z103 1),Z1200,Z2417,(R Z3937 u124 124)⟩,⟨(R u65 Z443 65),Z1538,Z2771,Z4037⟩,⟨Z748,(R (R Z1817 u107 107) u115 115),(R Z3237 u59 59),(R Z4140 u127 127)⟩,⟨(R Z957 u27 27),Z2052,Z3762,(R Z957 u27 27)⟩⟩,⟨⟨Z173,Z1226,(R u57 Z2490 57),Z3966⟩,⟨(R u106 Z503 106),(R u91 Z1584 91),(R (R Z2853 u115 115) u127 127),Z4071⟩,⟨Z787,(R u101 Z1891 101),Z3394,Z787⟩,⟨Z1027,(R u44 Z2179 44),Z3829,Z1027⟩⟩,⟨⟨Z190,(R u123 (R u91 Z1386 91) 123),Z2647,Z3988⟩,⟨Z592,Z1646,(R u57 Z2923 57),Z4094⟩,⟨Z818,(R u101 Z1936 101),Z3547,Z818⟩,⟨(R u21 Z1077 21),(R (R Z2325 u105 105) u125 125),Z3882,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1156 85),Z2382,Z3923⟩,⟨Z379,Z1512,(R u37 (R u21 Z2710 21) 37),Z4019⟩,⟨Z692,Z1754,(R Z3184 u64 64),(R Z4127 u107 107)⟩,⟨Z922,Z2029,Z3665,Z922⟩⟩,⟨⟨(R u65 Z117 65),Z1213,Z2435,Z3942⟩,⟨Z488,Z1542,Z2794,Z4042⟩,⟨Z760,Z1850,Z3310,Z4146⟩,⟨(R u91 Z979 91),Z2057,Z3778,(R u91 Z979 91)⟩⟩,⟨⟨Z177,Z1288,Z2565,(R Z3971 u107 107)⟩,⟨Z512,(R Z1603 u127 127),(R Z2880 u64 64),Z4075⟩,⟨Z794,(R u101 Z1901 101),Z3463,Z794⟩,⟨(R Z1039 u92 92),(R u44 Z2230 44),Z3861,(R Z1039 u92 92)⟩⟩,⟨⟨Z284,(R u28 Z1406 28),Z2651,Z3993⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1655 u92 92),(R (R u57 Z2929 57) u59 59),Z4099⟩,⟨Z822,(R u101 Z1941 101),Z3582,Z822⟩,⟨(R u85 Z1103 85),Z2349,Z3886,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),(R u106 Z2361 106),Z3901⟩,⟨Z308,(R u28 Z1411 28),Z2656,Z4000⟩,⟨Z619,(R u37 (R u1 Z1672 1) 37),(R u57 Z2953 57),Z4105⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3616,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),Z2392,(R Z3930 u107 107)⟩,⟨Z403,Z1520,Z2753,Z4025⟩,⟨Z713,Z1773,(R (R Z3207 u122 122) u125 125),(R (R Z4132 u107 107) u127 127)⟩,⟨Z927,Z2043,Z3719,Z927⟩⟩,⟨⟨(R u65 Z129 65),Z1219,Z2476,Z3949⟩,⟨Z496,Z1550,Z2806,Z4048⟩,⟨Z777,(R Z1866 u108 108),Z3322,(R Z4162 u124 124)⟩,⟨(R u28 Z994 28),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3787,(R u28 Z994 28)⟩⟩,⟨⟨Z183,Z1313,(R (R Z2591 u113 113) u122 122),(R Z3978 u124 124)⟩,⟨(R u91 Z544 91),(R u28 Z1617 28),Z2906,Z4080⟩,⟨Z809,(R u37 Z1910 37),Z3508,Z809⟩,⟨(R u85 Z1061 85),(R u44 Z2242 44),Z3875,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),(R u106 Z2368 106),Z3909⟩,⟨Z334,(R u28 (R Z1415 u27 27) 28),Z2661,Z4008⟩,⟨Z645,Z1724,(R u57 Z3117 57),Z4110⟩,⟨Z883,(R u101 Z1995 101),Z3620,Z883⟩⟩,⟨⟨Z87,Z1196,Z2401,Z3934⟩,⟨(R u1 Z411 1),Z1532,Z2767,(R Z4033 u127 127)⟩,⟨Z735,Z1787,(R (R Z3233 u59 59) u64 64),Z4137⟩,⟨Z934,Z2048,Z3758,Z934⟩⟩,⟨⟨Z153,Z1223,(R Z2484 u108 108),Z3962⟩,⟨(R u106 Z500 106),Z1569,Z2823,Z4067⟩,⟨Z781,(R u37 (R Z1888 u5 5) 37),Z3331,Z781⟩,⟨Z1016,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3826,Z1016⟩⟩,⟨⟨Z187,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2615 u59 59),Z3983⟩,⟨(R Z560 u107 107),Z1636,Z2910,Z4086⟩,⟨Z815,(R u101 Z1932 101),Z3524,Z815⟩,⟨(R u85 Z1073 85),Z2299,Z3879,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1141 21),(R u106 Z2373 106),Z3920⟩,⟨Z353,(R u85 Z1481 85),Z2689,Z4014⟩,⟨(R Z665 u69 69),(R u106 Z1749 106),(R Z3180 u64 64),(R Z4124 u107 107)⟩,⟨Z903,Z2011,Z3658,Z903⟩⟩,⟨⟨(R u1 Z104 1),Z1201,(R (R Z2431 u107 107) u127 127),Z3938⟩,⟨(R (R Z455 u89 89) u105 105),Z1539,Z2777,Z4038⟩,⟨Z749,Z1818,Z3304,(R Z4141 u115 115)⟩,⟨(R u91 Z967 91),Z2054,Z3763,(R u91 Z967 91)⟩⟩,⟨⟨Z174,Z1227,Z2541,Z3967⟩,⟨(R u106 Z504 106),(R u91 Z1585 91),(R (R Z2858 u115 115) u127 127),(R Z4072 u115 115)⟩,⟨Z789,(R u101 Z1894 101),Z3395,Z789⟩,⟨Z1031,(R Z2196 u59 59),Z3830,Z1031⟩⟩,⟨⟨Z258,(R u123 (R u91 Z1387 91) 123),Z2648,Z3990⟩,⟨Z596,Z1648,(R u57 Z2924 57),Z4096⟩,⟨Z819,(R u101 Z1938 101),Z3564,Z819⟩,⟨(R u21 Z1078 21),Z2329,Z3883,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1157 85),Z2385,Z3925⟩,⟨Z399,Z1513,(R u37 (R u21 Z2716 21) 37),Z4020⟩,⟨Z694,(R u106 Z1755 106),Z3198,(R Z4128 u107 107)⟩,⟨Z923,Z2030,Z3668,Z923⟩⟩,⟨⟨(R u65 Z118 65),Z1215,(R Z2459 u64 64),Z3943⟩,⟨(R u106 Z489 106),Z1543,Z2797,(R Z4043 u115 115)⟩,⟨Z771,Z1854,(R (R Z3311 u124 124) u127 127),(R Z4150 u115 115)⟩,⟨(R Z985 u115 115),Z2060,Z3780,(R Z985 u115 115)⟩⟩,⟨⟨Z178,(R u28 Z1289 28),Z2580,Z3972⟩,⟨Z519,Z1606,(R Z2881 u64 64),(R Z4076 u124 124)⟩,⟨Z796,(R u101 (R Z1904 u69 69) 101),Z3467,Z796⟩,⟨(R Z1040 u92 92),(R u44 Z2231 44),Z3866,(R Z1040 u92 92)⟩⟩,⟨⟨Z287,(R u28 Z1407 28),Z2652,Z3994⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1657 u92 92),(R u57 Z2947 57),Z4100⟩,⟨Z823,Z1958,Z3591,Z823⟩,⟨(R u85 Z1104 85),(R Z2351 u42 42),Z3895,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1110 85),(R u106 Z2362 106),Z3903⟩,⟨Z309,(R u28 Z1412 28),Z2657,Z4002⟩,⟨Z621,(R u101 (R u65 Z1692 65) 101),(R u57 Z2955 57),Z4106⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),Z3617,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1180,Z2394,Z3931⟩,⟨Z404,Z1527,Z2764,Z4030⟩,⟨Z715,Z1775,(R (R Z3209 u122 122) u125 125),Z4133⟩,⟨Z929,Z2044,Z3739,Z929⟩⟩,⟨⟨(R u65 Z130 65),Z1220,Z2477,(R Z3951 u107 107)⟩,⟨Z497,Z1551,Z2811,(R Z4049 u127 127)⟩,⟨Z778,(R Z1868 u108 108),Z3325,Z4163⟩,⟨(R u28 Z1000 28),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3789,(R u28 Z1000 28)⟩⟩,⟨⟨Z184,Z1331,(R (R Z2592 u113 113) u122 122),(R Z3980 u127 127)⟩,⟨(R u91 Z546 91),(R Z1630 u64 64),Z2907,(R Z4083 u107 107)⟩,⟨Z810,(R u37 Z1911 37),Z3517,Z810⟩,⟨(R u85 Z1062 85),(R u44 Z2243 44),Z3876,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1131 21),Z2369,(R Z3915 u124 124)⟩,⟨Z335,(R u21 Z1449 21),Z2664,Z4010⟩,⟨Z647,Z1728,(R u57 Z3118 57),(R Z4111 u124 124)⟩,⟨Z897,(R u101 Z1996 101),Z3635,Z897⟩⟩,⟨⟨(R u1 Z100 1),Z1197,Z2402,Z3935⟩,⟨(R u65 Z434 65),Z1533,Z2768,Z4035⟩,⟨Z738,Z1798,(R (R Z3234 u59 59) u64 64),(R Z4138 u124 124)⟩,⟨Z936,Z2049,Z3759,Z936⟩⟩,⟨⟨Z158,Z1224,(R Z2486 u108 108),Z3963⟩,⟨(R u106 Z501 106),Z1573,Z2824,(R Z4069 u107 107)⟩,⟨Z783,(R u101 Z1889 101),Z3339,Z783⟩,⟨Z1018,(R u44 Z2172 44),Z3827,Z1018⟩⟩,⟨⟨Z188,(R (R Z1340 u92 92) u122 122),(R Z2616 u59 59),Z3984⟩,⟨Z565,Z1640,Z2911,Z4088⟩,⟨Z816,(R u101 Z1933 101),Z3525,Z816⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2304 101),Z3880,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1142 21),(R u106 Z2374 106),Z3921⟩,⟨Z374,Z1500,Z2692,(R Z4016 u127 127)⟩,⟨(R Z668 u69 69),(R u106 Z1752 106),(R Z3181 u64 64),(R Z4125 u107 107)⟩,⟨Z904,Z2022,Z3661,Z904⟩⟩,⟨⟨(R u65 Z115 65),Z1202,(R (R Z2433 u107 107) u127 127),(R Z3939 u127 127)⟩,⟨Z459,Z1540,Z2790,(R Z4040 u107 107)⟩,⟨Z751,Z1819,Z3305,Z4144⟩,⟨Z968,Z2055,Z3775,Z968⟩⟩,⟨⟨Z175,Z1232,Z2562,Z3968⟩,⟨(R u106 Z505 106),(R u91 Z1591 91),Z2859,Z4073⟩,⟨Z791,(R u101 Z1895 101),Z3454,Z791⟩,⟨(R Z1036 u92 92),(R u44 Z2228 44),Z3835,(R Z1036 u92 92)⟩⟩,⟨⟨Z261,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2649,Z3991⟩,⟨Z602,(R Z1653 u92 92),(R u57 Z2925 57),(R Z4097 u124 124)⟩,⟨Z820,(R u101 Z1939 101),Z3569,Z820⟩,⟨(R u21 Z1080 21),Z2339,Z3884,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1166 85),Z2388,Z3926⟩,⟨Z400,Z1516,(R u37 (R u21 Z2719 21) 37),Z4021⟩,⟨Z697,(R u106 Z1758 106),Z3204,(R Z4129 u107 107)⟩,⟨Z924,Z2031,Z3670,Z924⟩⟩,⟨⟨(R u65 Z125 65),Z1216,Z2464,Z3944⟩,⟨Z491,Z1544,Z2802,Z4045⟩,⟨Z772,Z1860,(R (R Z3312 u124 124) u127 127),(R (R Z4151 u115 115) u124 124)⟩,⟨Z989,Z2061,Z3783,Z989⟩⟩,⟨⟨Z180,(R u28 Z1290 28),Z2586,Z3973⟩,⟨Z539,(R u28 Z1607 28),(R Z2884 u64 64),Z4077⟩,⟨Z797,(R u37 Z1906 37),Z3488,Z797⟩,⟨(R Z1041 u92 92),(R u44 Z2232 44),Z3868,(R Z1041 u92 92)⟩⟩,⟨⟨Z288,(R u28 Z1408 28),Z2653,(R Z3997 u107 107)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1658 u92 92),(R u57 Z2948 57),(R Z4101 u127 127)⟩,⟨Z824,(R u37 Z1959 37),Z3593,Z824⟩,⟨(R u85 Z1105 85),(R u106 Z2356 106),Z3896,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
