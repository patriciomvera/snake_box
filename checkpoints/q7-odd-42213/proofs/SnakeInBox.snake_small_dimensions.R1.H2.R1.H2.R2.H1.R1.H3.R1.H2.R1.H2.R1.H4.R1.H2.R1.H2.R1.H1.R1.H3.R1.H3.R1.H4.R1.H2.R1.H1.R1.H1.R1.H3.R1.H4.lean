import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1885780 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 99135754527527676485861384) (lf 3358983) (lf 141838207991812)) (node (lf 118209782210711) (lf 122060220809366) (lf 3162443) (lf 118209782210711)) (node (lf 89464347826474012186542088) (lf 15571132612) (lf 138548935098396) (lf 89464347826474012186542088)) (node (lf 66524279021593) (lf 132507192107217) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 22541666230281) (lf 15906513101) (lf 3473689) (lf 22541666230281)) (node (lf 32437673615379) (lf 16846135515) (lf 3318163) (lf 32437673615379)) (node (lf 3288719399) (lf 66528037642343) (lf 1884262) (lf 3288719399)) (node (lf 33539064504349) (lf 2056403) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 1543675923) (lf 16040845519) (lf 3260715) (lf 1543675923)) (node (lf 86441664369572614550765582) (lf 123710025195735) (lf 3309933) (lf 86441664369572614550765582)) (node (lf 3691405331) (lf 136905372803303) (lf 125357748158536) (lf 3691405331)) (node (lf 12819292319) (lf 2039992) (lf 12819292319) (lf 12819292319))) (node (node (lf 1237015) (lf 6107619411) (lf 3440955) (lf 1237015)) (node (lf 29140078370853) (lf 106389051217826615441096736) (lf 3506553) (lf 29140078370853)) (node (lf 93696104703966975552176150) (lf 13429788193594314162220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630279) (lf 8389599345) (lf 1630279) (lf 1630279)))) (node (node (node (lf 2483200005) (lf 745551) (lf 3162383) (lf 2483200005)) (node (lf 1253401) (lf 53332287348761) (lf 3178833) (lf 1253401)) (node (lf 127555161366664) (lf 108203214782563847118798886) (lf 109961766567966) (lf 127555161366664)) (node (lf 12416639129) (lf 974965) (lf 12416639129) (lf 12416639129))) (node (node (lf 110512261243017) (lf 5436465223) (lf 3522845) (lf 110512261243017)) (node (lf 33537050976269) (lf 16980353243) (lf 3514795) (lf 33537050976269)) (node (lf 4228243495) (lf 57731273269289) (lf 100066832859176) (lf 4228243495)) (node (lf 68723570810909) (lf 8121131061) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1220629) (lf 53331750395977) (lf 3244337) (lf 1220629)) (node (lf 18144022437905) (lf 123710025162911) (lf 3244399) (lf 18144022437905)) (node (lf 93091568025198314593337364) (lf 136905372803301) (lf 125359358771296) (lf 93091568025198314593337364)) (node (lf 104466222612656) (lf 2072827) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 17044108140551) (lf 1794259) (lf 3277119) (lf 17044108140551)) (node (lf 55528894275589) (lf 1013431976714698912) (lf 3416479) (lf 55528894275589)) (node (lf 12349530262) (lf 131957302001868) (lf 12349530262) (lf 12349530262)) (node (lf 12027664488512367419398) (lf 211114554949728) (lf 12027664488512367419398) (lf 12027664488512367419398)))) (node (node (node (lf 2617434119) (lf 1794255) (lf 3522833) (lf 2617434119)) (node (lf 84628054252196339615170568) (lf 66526963769417) (lf 3473751) (lf 84628054252196339615170568)) (node (lf 483375) (lf 130857454854342) (lf 138549069316126) (lf 483375)) (node (lf 16711622837) (lf 974947) (lf 16711622837) (lf 16711622837))) (node (node (lf 9887797121270329483268) (lf 7449731143) (lf 3211559) (lf 9887797121270329483268)) (node (lf 8117414157133615890572) (lf 16980353229) (lf 3457381) (lf 8117414157133615890572)) (node (lf 26941189333009) (lf 66527500738633) (lf 138549740404776) (lf 26941189333009)) (node (lf 16980091037) (lf 8121147495) (lf 16980091037) (lf 16980091037))) (node (node (lf 29139004497941) (lf 123709085573321) (lf 3473717) (lf 29139004497941)) (node (lf 10805829785) (lf 14967070879) (lf 3482023) (lf 10805829785)) (node (lf 103366442524820) (lf 136904835899561) (lf 138553901154406) (lf 103366442524820)) (node (lf 55530505183301) (lf 139105000063196) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 47830433718279) (lf 14094467220) (lf 3195205) (lf 47830433718279)) (node (lf 10846928735012546469894) (lf 1876069) (lf 86871082516496) (lf 10846928735012546469894)) (node (lf 31339772813337) (lf 16175194343) (lf 31339772813337) (lf 31339772813337)) (node (lf 127008023109831) (lf 3227907) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 22541666164743) (lf 5436448781) (lf 3227927) (lf 22541666164743)) (node (lf 828750302635278484) (lf 8255168603) (lf 3162463) (lf 828750302635278484)) (node (lf 3288702989) (lf 1908841) (lf 1638472) (lf 3288702989)) (node (lf 4228358203) (lf 811091) (lf 4228358203) (lf 4228358203))) (node (node (lf 44533509398543) (lf 14966989007) (lf 3457321) (lf 44533509398543)) (node (lf 86440483642843358226989070) (lf 53332690034719) (lf 3539303) (lf 86440483642843358226989070)) (node (lf 16174686377) (lf 66528037642281) (lf 126456051843126) (lf 16174686377)) (node (lf 1432179320012783646) (lf 7986798647) (lf 1432179320012783646) (lf 1432179320012783646))) (node (node (lf 10537345173) (lf 132505178579089) (lf 3408183) (lf 10537345173)) (node (lf 15100813469) (lf 8265145767599913156766) (lf 3408249) (lf 15100813469)) (node (lf 1499191) (lf 136904835670185) (lf 1499191) (lf 1499191)) (node (lf 13758963909) (lf 16779165918) (lf 13758963909) (lf 13758963909))) (node (node (lf 47832446984199) (lf 103367511432038939215151126) (lf 3162439) (lf 47832446984199)) (node (lf 22542605918217) (lf 107598678058756990325784612) (lf 131951596797976) (lf 22542605918217)) (node (lf 66524279136281) (lf 1974385) (lf 66524279136281) (lf 66524279136281)) (node (lf 1646665) (lf 3293443) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1409359877) (lf 1044949476249747652) (lf 3383707) (lf 1409359877)) (node (lf 100066162573463) (lf 118211594469526) (lf 3195211) (lf 100066162573463)) (node (lf 89464347826477860678582280) (lf 1892455) (lf 1294366) (lf 89464347826477860678582280)) (node (lf 12416639157) (lf 1085498367919390896) (lf 12416639157) (lf 12416639157))) (node (node (lf 40133852274697) (lf 14832738501) (lf 3490073) (lf 40133852274697)) (node (lf 50031738740763) (lf 1810525) (lf 3342687) (lf 50031738740763)) (node (lf 4228259887) (lf 62129454243913) (lf 1966192) (lf 4228259887)) (node (lf 68723570860085) (lf 2048210) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1812111379) (lf 1712209) (lf 3309867) (lf 1812111379)) (node (lf 105014166282391) (lf 15101321435) (lf 3342701) (lf 105014166282391)) (node (lf 1482805) (lf 132506789404873) (lf 126457259802696) (lf 1482805)) (node (lf 12819243169) (lf 16712007864) (lf 12819243169) (lf 12819243169))) (node (node (lf 17044108140563) (lf 5839151123) (lf 3244349) (lf 17044108140563)) (node (lf 55528357437477) (lf 123709958095056) (lf 3539321) (lf 55528357437477)) (node (lf 93696104730989123407757334) (lf 139104396091621) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 56630151028807) (lf 8389599329) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 4630683653) (lf 181425459019852) (lf 3244303) (lf 4630683653)) (node (lf 18143619768341) (lf 66526426882121) (lf 3211601) (lf 18143619768341)) (node (lf 127555698237576) (lf 108203214755541699262988326) (lf 125354929586206) (lf 127555698237576)) (node (lf 16711622839) (lf 958547) (lf 16711622839) (lf 16711622839))) (node (node (lf 109961364504713) (lf 7449747535) (lf 3359007) (lf 109961364504713)) (node (lf 85837127537679366701088780) (lf 15101305037) (lf 3539297) (lf 85837127537679366701088780)) (node (lf 7449468967) (lf 66528037642341) (lf 109962437656616) (lf 7449468967)) (node (lf 11658900734477227950124) (lf 8389566565) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 15944596496403) (lf 53331750363153) (lf 3260721) (lf 15944596496403)) (node (lf 53328528793625) (lf 15101321423) (lf 3260783) (lf 53328528793625)) (node (lf 93091568007182266614972436) (lf 132506789388489) (lf 131956697071716) (lf 93091568007182266614972436)) (node (lf 104466222547104) (lf 16980599003) (lf 104466222547104) (lf 104466222547104))) (node (node (lf 30238650343447) (lf 14698602707) (lf 3350935) (lf 30238650343447)) (node (lf 30239724216359) (lf 123709957996704) (lf 3383707) (lf 30239724216359)) (node (lf 12752183446) (lf 138554371768524) (lf 12752183446) (lf 12752183446)) (node (lf 12027736550504854511622) (lf 3162371) (lf 12027736550504854511622) (lf 12027736550504854511622)))) (node (node (node (lf 4764917767) (lf 14631420108) (lf 3391763) (lf 4764917767)) (node (lf 84628054252200188107210760) (lf 53332287234073) (lf 3490135) (lf 84628054252200188107210760)) (node (lf 163831125229612) (lf 15973810407) (lf 1376296) (lf 163831125229612)) (node (lf 12416524441) (lf 974931) (lf 12416524441) (lf 12416524441))) (node (node (lf 9961593105863934074886) (lf 7449862223) (lf 3309863) (lf 9961593105863934074886)) (node (lf 1302559) (lf 14832738461) (lf 3539301) (lf 1302559)) (node (lf 26941055115281) (lf 66527500738601) (lf 125356405981236) (lf 26941055115281)) (node (lf 138551150149788) (lf 8121147479) (lf 138551150149788) (lf 138551150149788))) (node (node (lf 29138736029701) (lf 132506252353743) (lf 3506485) (lf 29138736029701)) (node (lf 15100813471) (lf 14967038159) (lf 3539315) (lf 15100813471)) (node (lf 12349513876) (lf 136905372803273) (lf 138554572243056) (lf 12349513876)) (node (lf 55530236715013) (lf 139105000063164) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 47832447000599) (lf 14765555860) (lf 3227973) (lf 47832447000599)) (node (lf 10847144912193109417990) (lf 59930162274341) (lf 1179664) (lf 10847144912193109417990)) (node (lf 66524279136309) (lf 16175194319) (lf 66524279136309) (lf 66524279136309)) (node (lf 117661570236615) (lf 3252619) (lf 117661570236615) (lf 117661570236615)))) (node (node (node (lf 40133852209159) (lf 7315497029) (lf 3277079) (lf 40133852209159)) (node (lf 828746454143238280) (lf 6376087579) (lf 3211615) (lf 828746454143238280)) (node (lf 7315267629) (lf 66527500755045) (lf 1753174) (lf 7315267629)) (node (lf 4228341787) (lf 811059) (lf 4228341787) (lf 4228341787))) (node (node (lf 82209907356971112272592904) (lf 16040730831) (lf 3522857) (lf 82209907356971112272592904)) (node (lf 86441664234464075638292494) (lf 53332690001951) (lf 3178861) (lf 86441664234464075638292494)) (node (lf 16174686353) (lf 66527500509225) (lf 131953610063926) (lf 16174686353)) (node (lf 12819292319) (lf 7986667575) (lf 12819292319) (lf 12819292319))) (node (node (lf 12147957909) (lf 132506252353737) (lf 3473719) (lf 12147957909)) (node (lf 10805780625) (lf 1843297) (lf 3424633) (lf 10805780625)) (node (lf 93694038668630720082395158) (lf 1941613) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15369576645) (lf 16779165886) (lf 15369576645) (lf 15369576645))) (node (node (lf 84023517546408279781031942) (lf 103367511405016791359471638) (lf 3342663) (lf 84023517546408279781031942)) (node (lf 26940786663433) (lf 107598678076773038304034852) (lf 86871887822876) (lf 26940786663433)) (node (lf 31339638497305) (lf 7584211053) (lf 31339638497305) (lf 31339638497305)) (node (lf 40136939708425) (lf 3326211) (lf 40136939708425) (lf 40136939708425))))) (node (node (node (node (lf 4630585349) (lf 647245) (lf 3178765) (lf 4630585349)) (node (lf 117658348617879) (lf 122060220711062) (lf 3244363) (lf 117658348617879)) (node (lf 89464347826477860678565896) (lf 61029808136231) (lf 92369580261406) (lf 89464347826477860678565896)) (node (lf 136901614297269) (lf 1085498367650955440) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 40134926016521) (lf 15906480325) (lf 3522841) (lf 40134926016521)) (node (lf 10404369013426366930962) (lf 15101305051) (lf 3408225) (lf 10404369013426366930962)) (node (lf 3288719375) (lf 66527500755017) (lf 2031736) (lf 3288719375)) (node (lf 33538661785629) (lf 8389599349) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 5570207763) (lf 53331750412361) (lf 3178801) (lf 5570207763)) (node (lf 1318945) (lf 123710025162959) (lf 3162479) (lf 1318945)) (node (lf 93089501971846011145191444) (lf 132506789404841) (lf 131954818023496) (lf 93089501971846011145191444)) (node (lf 12685090993) (lf 16712007864) (lf 12685090993) (lf 12685090993))) (node (node (lf 30238247673875) (lf 6107586579) (lf 3162431) (lf 30238247673875)) (node (lf 55528894308389) (lf 1013431976714698912) (lf 3187075) (lf 55528894308389)) (node (lf 12752191671) (lf 139104396091597) (lf 12752191671) (lf 12752191671)) (node (lf 56630687899719) (lf 8389533793) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 4630814725) (lf 1695949) (lf 3260687) (lf 4630814725)) (node (lf 13745439023113) (lf 48934106505241) (lf 3244369) (lf 13745439023113)) (node (lf 385069) (lf 108203214782563847118569510) (lf 126454441230366) (lf 385069)) (node (lf 12416622761) (lf 958515) (lf 12416622761) (lf 12416622761))) (node (node (lf 109962438312073) (lf 5436465167) (lf 3522847) (lf 109962438312073)) (node (lf 85837127663781805736280076) (lf 16980386013) (lf 3375461) (lf 85837127663781805736280076)) (node (lf 7449600047) (lf 62129454227529) (lf 125355600674856) (lf 7449600047)) (node (lf 12685058205) (lf 8389566517) (lf 12685058205) (lf 12685058205))) (node (node (lf 29138736029715) (lf 62127843385361) (lf 3326257) (lf 29138736029715)) (node (lf 18143888220177) (lf 15101321375) (lf 3285391) (lf 18143888220177)) (node (lf 93091568025198314593222676) (lf 132506789388457) (lf 131956831289446) (lf 93091568025198314593222676)) (node (lf 104465954111648) (lf 2056411) (lf 104465954111648) (lf 104465954111648))) (node (node (lf 47830836387863) (lf 14765670596) (lf 3547567) (lf 47830836387863)) (node (lf 30239321546759) (lf 123709823778976) (lf 3211649) (lf 30239321546759)) (node (lf 1515577) (lf 1957999) (lf 1515577) (lf 1515577)) (node (lf 118211393167559) (lf 3187075) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 79187223900077411688054791) (lf 5436448837) (lf 3277077) (lf 79187223900077411688054791)) (node (lf 84628054252200188107194376) (lf 66526963769369) (lf 3359067) (lf 84628054252200188107194376)) (node (lf 3288703013) (lf 15571148998) (lf 1474612) (lf 3288703013)) (node (lf 16711622825) (lf 974899) (lf 16711622825) (lf 16711622825))) (node (node (lf 9961593105864873598982) (lf 6375989263) (lf 3375401) (lf 9961593105864873598982)) (node (lf 34636696870935) (lf 16980353181) (lf 3359079) (lf 34636696870935)) (node (lf 11216124826914795126800) (lf 57731139051561) (lf 109963377180726) (lf 11216124826914795126800)) (node (lf 1564735) (lf 8121147447) (lf 1564735) (lf 1564735))) (node (node (lf 29139004465157) (lf 123709085556937) (lf 3522869) (lf 29139004465157)) (node (lf 10805813401) (lf 14967038111) (lf 3252619) (lf 10805813401)) (node (lf 12617949332) (lf 136905372803241) (lf 12617949332) (lf 12617949332)) (node (lf 55530505150469) (lf 139104999932092) (lf 55530505150469) (lf 55530505150469))) (node (node (lf 47832446984211) (lf 1761367) (lf 3293509) (lf 47832446984211)) (node (lf 1384489) (lf 107598678076773038304280644) (lf 1245208) (lf 1384489)) (node (lf 31339772715033) (lf 16040911055) (lf 31339772715033) (lf 31339772715033)) (node (lf 126457663258823) (lf 3260675) (lf 126457663258823) (lf 126457663258823)))) (node (node (node (lf 22541666164741) (lf 14027432133) (lf 3375385) (lf 22541666164741)) (node (lf 828750302635262088) (lf 104576584825608357357961242) (lf 3244383) (lf 828750302635262088)) (node (lf 7315365933) (lf 57731273498697) (lf 1835104) (lf 7315365933)) (node (lf 94905178124558541550665754) (lf 679987) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 7674638256168252850312) (lf 14966972615) (lf 3162411) (lf 7674638256168252850312)) (node (lf 86441664369572614550798358) (lf 53332689936415) (lf 3195245) (lf 86441664369572614550798358)) (node (lf 3691421747) (lf 132506789404901) (lf 138550679928886) (lf 3691421747)) (node (lf 1564855) (lf 113643491687329514818043960) (lf 1564855) (lf 1564855))) (node (node (lf 12147990677) (lf 123709085524113) (lf 3506487) (lf 12147990677)) (node (lf 15100813465) (lf 6510338129) (lf 3449251) (lf 15100813465)) (node (lf 93696104730989123407855654) (lf 68727060930661) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15369609413) (lf 16779034814) (lf 15369609413) (lf 15369609413))) (node (node (lf 118208171548823) (lf 103367511432038939215052822) (lf 3408201) (lf 118208171548823)) (node (lf 26940786647049) (lf 130307766132933) (lf 1277980) (lf 26940786647049)) (node (lf 66524279119913) (lf 7584194609) (lf 66524279119913) (lf 66524279119913)) (node (lf 99135754527523827993837576) (lf 3350935) (lf 99135754527523827993837576) (lf 99135754527523827993837576))))) (node (node (node (node (lf 1409392645) (lf 745549) (lf 3244301) (lf 1409392645)) (node (lf 117659959279767) (lf 66526963769431) (lf 3342667) (lf 117659959279767)) (node (lf 127555698294953) (lf 108203214782563847118798918) (lf 100066161770526) (lf 127555698294953)) (node (lf 12416639145) (lf 1085497268139327664) (lf 12416639145) (lf 12416639145))) (node (node (lf 40134926082057) (lf 13758931085) (lf 3244315) (lf 40134926082057)) (node (lf 10404369013426501148690) (lf 123709890977949) (lf 3490145) (lf 10404369013426501148690)) (node (lf 7449485359) (lf 66527500754985) (lf 2064508) (lf 7449485359)) (node (lf 68723570810925) (lf 8121131109) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 82814444134824463330082835) (lf 53331750412305) (lf 3211569) (lf 82814444134824463330082835)) (node (lf 18144022470681) (lf 15101321431) (lf 3211631) (lf 18144022470681)) (node (lf 93091568025198314593337380) (lf 136904835915977) (lf 131955757547606) (lf 93091568025198314593337380)) (node (lf 12685090977) (lf 8255135803) (lf 12685090977) (lf 12685090977))) (node (node (lf 47830433718291) (lf 1761491) (lf 3244351) (lf 47830433718291)) (node (lf 55528088969221) (lf 123709958095008) (lf 3219847) (lf 55528088969221)) (node (lf 104465954168982) (lf 139104127590605) (lf 104465954168982) (lf 104465954168982)) (node (lf 56630687883271) (lf 8121098337) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 4764803079) (lf 1794253) (lf 3326223) (lf 4764803079)) (node (lf 84628054252200188107210772) (lf 66526426882073) (lf 3359063) (lf 84628054252200188107210772)) (node (lf 483373) (lf 131407277777095) (lf 131951999451166) (lf 483373)) (node (lf 12416622745) (lf 1007735) (lf 12416622745) (lf 12416622745))) (node (node (lf 42333143965709) (lf 6375989319) (lf 3162407) (lf 42333143965709)) (node (lf 85837127663781805736230924) (lf 15101304989) (lf 3391845) (lf 85837127663781805736230924)) (node (lf 1450033) (lf 62129454227497) (lf 131952670539816) (lf 1450033)) (node (lf 16980091061) (lf 7852564533) (lf 16980091061) (lf 16980091061))) (node (node (lf 29139004465171) (lf 101553901283135817486237712) (lf 3391797) (lf 29139004465171)) (node (lf 53328528777241) (lf 14967070935) (lf 3342703) (lf 53328528777241)) (node (lf 12617973941) (lf 136904835899593) (lf 136354877866086) (lf 12617973941)) (node (lf 1613893) (lf 2072701) (lf 1613893) (lf 1613893))) (node (node (lf 30238247673863) (lf 14765670548) (lf 3178821) (lf 30238247673863)) (node (lf 56628540153895) (lf 6913040483) (lf 3342721) (lf 56628540153895)) (node (lf 31339772813353) (lf 1648379043718479918) (lf 31339772813353) (lf 31339772813353)) (node (lf 127008023060679) (lf 3195139) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1122313) (lf 7315529805) (lf 3211543) (lf 1122313)) (node (lf 720660063086346376) (lf 66526426767385) (lf 3539291) (lf 720660063086346376)) (node (lf 4094042157) (lf 15973802182) (lf 1490998) (lf 4094042157)) (node (lf 16711622809) (lf 1007715) (lf 16711622809) (lf 16711622809))) (node (node (lf 13825720463) (lf 14027448519) (lf 3408169) (lf 13825720463)) (node (lf 52228882882575) (lf 1826911) (lf 3457383) (lf 52228882882575)) (node (lf 11879653521) (lf 66528037642313) (lf 125356540198966) (lf 11879653521)) (node (lf 1432179320012849198) (lf 7986798679) (lf 1432179320012849198) (lf 1432179320012849198))) (node (node (lf 10182836931262867980292) (lf 132506252353741) (lf 3359031) (lf 10182836931262867980292)) (node (lf 123705863938193) (lf 14966972575) (lf 3375481) (lf 123705863938193)) (node (lf 103366442524820) (lf 132506789159081) (lf 103366442524820) (lf 103366442524820)) (node (lf 1459208065542299652) (lf 139104060407996) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 47832447049751) (lf 103366625961301253300994070) (lf 3342661) (lf 47832447049751)) (node (lf 26940786663461) (lf 107598678076773038304280612) (lf 109961363914776) (lf 26940786663461)) (node (lf 66524279136297) (lf 131957436235982) (lf 66524279136297) (lf 66524279136297)) (node (lf 126458200129735) (lf 3285391) (lf 126458200129735) (lf 126458200129735)))) (node (node (node (lf 40133852209157) (lf 14832771277) (lf 3408153) (lf 40133852209157)) (node (lf 50029859676187) (lf 14967087323) (lf 3277151) (lf 50029859676187)) (node (lf 7315234829) (lf 57731273498665) (lf 1867876) (lf 7315234829)) (node (lf 1548349) (lf 111830139851395718072385586) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252833928) (lf 16040714439) (lf 3244331) (lf 7674638256168252833928)) (node (lf 86441664369572614550798350) (lf 12913148743045081579550) (lf 3244397) (lf 86441664369572614550798350)) (node (lf 3959873587) (lf 136904835916005) (lf 117661166649416) (lf 3959873587)) (node (lf 1564831) (lf 2040040) (lf 1564831) (lf 1564831))) (node (node (lf 98966516727957) (lf 132506252353681) (lf 3522871) (lf 98966516727957)) (node (lf 15100813457) (lf 6510338081) (lf 3473785) (lf 15100813457)) (node (lf 93696104730989123407855638) (lf 68726792429645) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 125358017413317) (lf 15973728446) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 118209782161559) (lf 122060220809414) (lf 3490121) (lf 118209782161559)) (node (lf 89464347826477860678582308) (lf 15839592677) (lf 92369446043676) (lf 89464347826477860678582308)) (node (lf 66524279119897) (lf 132507192107241) (lf 66524279119897) (lf 66524279119897)) (node (lf 99135754527527676485877768) (lf 3547567) (lf 99135754527527676485877768) (lf 99135754527527676485877768))))))
set_option maxRecDepth 65536 in
private def p1885780 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da257c4e9095d 0x123c13bc27d0726 0xa24049841d0806 0xb4c13f427d8576) (w 0x123e275848e8aab 0x77a2abc4eb08ad 0xf2c1e8826d06c6 0xe7413c455984d2)) (q (w 0x4f40af455b872a 0xf241e8455d80ee 0x1f603e82808abf 0xc1a2b0c0510291) (w 0xf241ea456385de 0x159e0cb83c48acb 0x120a2b4c3630abd 0x96c171456b89ce))) (q (q (w 0x15be0d785648adb 0xa022b8c347077d 0x12422b9c26705aa 0xf6a248c4b709a2) (w 0x143c1e481bd06e2 0x1436283850d0a22 0x59a1acc3590789 0x5cc0a545758382)) (q (w 0x129e25484a68aef 0xf4a2bcc1d904d9 0xfdc206457b8792 0x10360ec827287ef) (w 0xbb222bc45702b9 0x4f42bb457d84b6 0x5341c681448aef 0x113c27484d8828b)))) (q (q (q (w 0xe361cd82f8829b 0x106203ec2d500f9 0x13a4227441989aa 0x160625484528aff) (w 0x12d226dc4dd09b5 0x110c08944dd89d6 0x160e15685648887 0x8f414f82230425)) (q (w 0x145a14fc2eb05da 0xa1c13b458582d2 0x162613382808b0f 0xf622c5c1db0601) (w 0x13541f8458d8792 0x1646000843f0b1f 0x82c000858f0909 0x164e09e81468b1f))) (q (q (w 0xfea2cac13d02b9 0x12a424943fb87fa 0x39407f43fd88ba 0x15761dd855c8927) (w 0x9f21fec3fd02c1 0x12a423f427d80da 0x10961ff842488ff 0xfc61f983f10001)) (q (w 0x10ea1f9c40308ad 0xffc22f440387fe 0xffe1ff84548877 0x44a22ac5910225) (w 0x9c0fe443f887e 0x117e242820a88af 0x113e22784e9083d 0x2242c4af086d))))) (q (q (q (q (w 0x10e21f5c3ed07d6 0x10e621083ed89a2 0x9f21fec3fd04f5 0xf241ed427d8196) (w 0x58c1ca815a8b23 0x39419a810082b7 0x108c2c0814882c7 0x13ac21a43358712)) (q (w 0xff61dd83fc8713 0xafc105856b0935 0x1606014809c8ad7 0x9c22cbc40301fd) (w 0x10e404a459984ce 0x166e0b683c08873 0x167613d8399060d 0x592126c24d03fd))) (q (q (w 0xb0413f459f837a 0x139c23845a184d6 0x168e02d815288e3 0x12da2d2c25505d9) (w 0xb2417544b789a2 0x1fe03f85848b4f 0x16a612982c505d5 0x12c21c4c3890969)) (q (w 0xcfc1e144b189a2 0x12d602d81508787 0x134613b848f09ad 0xf4a2d5c2ad07ad) (w 0xfec00043d386c6 0x16b619e831487f7 0x152a012c0250401 0xc222d7c3390666)))) (q (q (q (w 0xb1c140430985de 0x16ce177830a8b63 0x59a2dac3b703ca 0x7940fe4167837a) (w 0x1fe0ac807e8b6f 0x14922dcc16d0b45 0x13d40c085bb8782 0x9ba0c0c16d0b72)) (q (w 0x11b421645b9855a 0x16f617e83d0885b 0x60428a817d0b75 0xce42a2418182da) (w 0x60c0b345bf8676 0x15de1d4857682cf 0x22dac31d0b69 0xfbc00043f987f2))) (q (q (w 0x61fa800087df 0x11a00ac4010029 0x10f408940478826 0x44e220811287eb) (w 0x82a0cec4610339 0x120c10544018902 0x82e243820a8827 0xa7221ec4950539)) (q (w 0x134c1cf429d892e 0x10ae275842a873f 0x10f200ac4eb0029 0x13a4023443d89d6) (w 0x108e2548422808f 0x1042214c46d0851 0x1394232441188da 0x102627284088883)))))) (q (q (q (q (q (w 0x11e2217c4e5085d 0x139424c446189ca 0x11b627284c488cb 0x10021fac4e507e9) (w 0x139c25e440189ca 0xfbe27383ee88f3 0x11ca209c4e70825 0x1334265447389aa)) (q (w 0x112e266844a8903 0x44a000c4cd0001 0x128423a4113899a 0xfe625083f888eb) (w 0x1132207c46b081d 0x83c2ac444d88d6 0x120e07282fa88d7 0x12bc072838d028d))) (q (q (w 0x5221c6c3af0afe 0xda41e8414d829a 0xe9c1d4853286d3 0x12561e483dc890f) (w 0x57a24bc0ef0611 0x15d224cc0650282 0x15ea250c1830102 0x6fc283435b86b6)) (q (w 0xe740af44a9837a 0x60008414897b 0xbd417b80e703ad 0x1741374415874e) (w 0x194025808e80bb 0x132e0f68554898b 0x582266c3e70a49 0x1a404944d381da)))) (q (q (q (w 0x44c23444d58032 0x3ca0dcc1990372 0x1a42c744e585de 0x24c008810089cf) (w 0x13a620184250032 0x111a0e0c1c10929 0x85c09a836108f2 0x12ec1b044eb8236)) (q (w 0x46c10b85078802 0x155600e81008a67 0x11d409a81d70242 0xd8426184c1089a) (w 0xbce08d82f30436 0x156609a83f50889 0x5722bac00b05f5 0xbd417d839b01ee))) (q (q (w 0x136425784e30876 0x163e08d83608af7 0x17060eb83fb08ed 0x60c0a845c38016) (w 0x14e41b8858c82a3 0x2042c445c58a76 0x24c07d81608103 0x2522e3c4250876)) (q (w 0x7417d85c98016 0x19403783ef01ce 0x139e273856a8b97 0x1736091812102b5) (w 0xfc22e7c12302b9 0x404031806901ce 0x122412780270126 0x15a244c40108be))))) (q (q (q (q (w 0x139417c40018002 0x171429e40578202 0x1436250850c89cb 0x1392009c0130615) (w 0x484184450d8a1a 0xdc42a84127824e 0x14f624a83df0aa6 0xef417b84b109bd)) (q (w 0x12c61d383b105de 0x12c226fc1830b09 0x81c184858f01ee 0x137409382bf06de) (w 0xec41d383bd09ae 0x171611983068b0b 0x11b42e8c585045e 0x111c222847908ca))) (q (q (w 0x135c26e8127026a 0xe9c1d882ef077a 0x39c0ea82f888cb 0xafc24e856b07e2) (w 0x174e2c7857a8ad7 0x574037839b0ad5 0x48c090849902b6 0xafc24f844b026a)) (q (w 0x136425784e30876 0x171c2c785ca8897 0x1564223813f08f2 0x15ae1038425026a) (w 0x7ac2c781ff0829 0xfec23b847b0986 0xbca0f5c0fd01ce 0xbdc17c8101004e)))) (q (q (q (w 0x1bc1cd81eb08f7 0x48424c815b02ba 0x138c201843b0246 0x138423f84d9095e) (w 0x15ac1d383b5077a 0x138c232844b040e 0xed41de84d9095e 0x7fc2e141eb874e)) (q (w 0x39c00e82fb012a 0x163c037806507de 0x111c09f84790b8e 0x112e21281350ab2) (w 0xfec2e184c30ba5 0x3f4073809503fe 0x1264270847f084a 0xe6c23d84e30876))) (q (q (w 0x4840ad815d00de 0x814117844b0246 0x100c257847f03d6 0x138c26c84e10876) (w 0x119428683b5077a 0x75a0f5c2b7074e 0x11dc04a844b804e 0x1722232c3fb0002)) (q (w 0x2b4232447b803a 0x15ae23d82070536 0xafc056820508c9 0x128c213856b014e) (w 0x19423d83fb07e2 0xbdc17d839b0b8e 0x109421484e9095e 0xed41de84e309b2))))))) (q (q (q (q (q (q (w 0x45408b84b10a1a 0x7ac087811b0232 0x46615b83a70286 0x254049804107f5) (w 0x112a0f5c0fd01ce 0x7ac17d810108f6 0x11cc22681350242 0x82e283845f0416)) (q (w 0x113609384df09c9 0x1841f88449026a 0x39c04a80930082 0x6b4280446581fa) (w 0x13940c181c9035e 0xdbc05c830d036a 0x10c025803303d2 0xfbc204846108da))) (q (q (w 0x4bc09a8447088a 0x149c0d781508097 0x3ec025812709ca 0x24c0248027003a) (w 0x15a025c4d5011e 0xfbc217801d03aa 0x113409a8447088a 0x1194025806100c6)) (q (w 0x12bc26e84d50416 0x135c2128403085a 0xe9c1de84e309b2 0x6bc0de81c88097) (w 0xec427281830a4e 0x2e60d7814e80af 0x13940a8c1830a4e 0x12c08d81150962)))) (q (q (q (w 0xbda025c12f00ae 0x9c07e82f905e6 0x171c25780930736 0x138c26c84250806) (w 0x12c1da806b077a 0xa5408c82b9057a 0xadc16e82df074e 0x4a025c4cd07c6)) (q (w 0x12742e840118022 0x106c20c84790902 0x104008807b082e 0x109426e8093012a) (w 0xbbc1de84e309ae 0xadc1d3850d0762 0x1c01a803a8027 0x126c24f83ef07ee))) (q (q (w 0x4660da853c80f7 0x4fc01d80a9033a 0x132421f80350b0a 0xfc4000840b097e) (w 0xa6c26d8133056e 0x104403d82bf0532 0xe9c1da83bd09c6 0x103c26140a98262)) (q (w 0xbec01d8361006a 0x2a4073800b000e 0x4cc03d82bf040e 0x12bc27184110262) (w 0xe9c1da83bd09b2 0x163c08c857a806b 0x170c00383f1097e 0x8d40ff84970076))))) (q (q (q (q (w 0xd4102822f0466 0x24c04a806f00ca 0x109420884dd08fe 0xef427184d709c2) (w 0xe9c0a18013076a 0x139a009c021056e 0xec0038001005e 0x24c04a80b700c6)) (q (w 0x138c212841109aa 0x4bc0a18057077a 0x4c01082b7074e 0xbe21284e2800f) (w 0x1ac01ac3bd0126 0xaf4003803b876a 0x12c01080130572 0xa5426682df05ba))) (q (q (w 0xbda003c3e3074e 0x173407e839b09d6 0x109421d80930b8e 0x12e16a85108027) (w 0x163a02bc21503ad 0x15c17d8065842e 0xfc41fd84bf08ee 0x9c00e80fd00df)) (q (w 0x2a60d7815480f7 0x140a05bc3e30a4d 0x2dc08cc495037e 0x67616a8502827f) (w 0xdc41c2413f827e 0x1ea0f4c34303ab 0x1354047809500c6 0x3cc013810080f7)))) (q (q (q (w 0x4d408a84b100de 0xfc41f784490862 0x15d2037c4eb074e 0x10f424440f381ce) (w 0xbdc17d8397042a 0x2ec07e80fb045a 0x11402180630126 0x1ec07984d500de)) (q (w 0x1552022c3a709d6 0x12ec26183eb03d6 0x14e40f4853480df 0x91422f40fb8a76) (w 0x27c26f80fb0492 0x1ec079800107e2 0x184031806f00ca 0x49409380c1017e))) (q (q (w 0x90c02281230242 0x137425384d505c2 0x1094201842d095e 0x138c26c84d709c2) (w 0x4bc14a8143077a 0xfba022c0cb074e 0x1ee049806f80c6 0x86c17c80fd01ce)) (q (w 0x4d422384790b1e 0x135425284af0236 0x111a04fc4ab084a 0x39c09a809300de) (w 0x27c17b811501fa 0x109426a84a5095e 0x18426f406f8956 0x48c09280c1013f)))))) (q (q (q (q (q (w 0x1be255842d00de 0x30203dc4d500f5 0x28412281b70066 0xca023c04700ae) (w 0x10c02b80bb048a 0x32c1f78063008e 0x28c14e404788e2 0x4d422285590802)) (q (w 0x8a411680148143 0x10ac02380690142 0x1ec20f841d084a 0x111c22284410812) (w 0x3dc0738215026a 0xbdc17a811501fa 0x7aa00ac0cb09d6 0x1a41f8404789aa))) (q (q (w 0x107421580c100c6 0x12fc26180e7008e 0x18c2258092808f 0x1ee26a847b07d6) (w 0x18c034801d07e1 0x10ac1f680c10202 0xbe403d841d0842 0x130425f8475008e)) (q (w 0x11e10b80650976 0x59a03dc09f0125 0x10ac060809f80c2 0xbdc07e807b083a) (w 0x48c0908125008e 0x32c03782e1002a 0x1ee07e807a802b 0x6dc060822d0065)))) (q (q (q (w 0x102c2248135021e 0x43c0db40a188ce 0xfdc2228469026a 0x2ec11680330812) (w 0x2841f88043017a 0x1354049808f003a 0x824103824e8067 0x145c04f80328087)) (q (w 0x2bc10c80308067 0x12340d58043014a 0xfc4203842708c6 0x9c00e808d00c6) (w 0x49408080c1017e 0x44408681230242 0x145c0a1807b0066 0x100c216842909aa))) (q (q (w 0xb8400a84b3084a 0xe4c28b80cb00de 0x1141ca838f0722 0x145a00ac3a7052a) (w 0xce049806102ce 0xa72022c4ab084a 0x11e2998047016a 0x66c0898469036d)) (q (w 0x15a037c0c10176 0x11c1f582f508de 0x39c037806300d2 0x28c1fa404781ee) (w 0x19429984bb053a 0xe441c9804705ee 0x10ac27083bd071e 0x10742118425095e))))) (q (q (q (q (w 0xe41238033083e 0xa5402282e10496 0x4cc01080cb074e 0x4a00ac0150262) (w 0x129c04982e10042 0x13642708425095e 0xed403583bd09c6 0x1c09f80cb002a)) (q (w 0xe9c14a84cd07c6 0x4e0c18164800f 0x1544025837107bd 0xdb424b40158aa6) (w 0x12c0df801507be 0x15bc29340338a22 0x1e00382a30073 0xdc41a181ef0621))) (q (q (w 0x11e1d885b2808b 0x1a02ec26700b9 0x24080400787c6 0x1e003851e8013) (w 0x18e28782d50101 0x149a032c1510a2d 0xf8c01c4069835e 0x167a037c2a30073)) (q (w 0x6fc00a407b8306 0x125400a40818a22 0x2860358160802b 0x52051c1190a4d) (w 0x10541cd815d036a 0xed407f80e306c2 0x2b200ac4bb08de 0x43c08e811f014e)))) (q (q (q (w 0x5407c82fb06c2 0xfac1f884bb084e 0x10ec00c801d098a 0x138c2148403084a) (w 0xed41de84d9095e 0xadc0514015874e 0x6bc09d81c8814b 0x1284293806309e2)) (q (w 0x18e28b84a90306 0x28c16a82b509f5 0x66c05340a38a4e 0x5840ae808d0156) (w 0xd8420a80a78736 0x7407f80e30062 0x82410283b50042 0x3e41ad82fa8063))) (q (q (w 0x5402581af0062 0x814104822b092e 0x136425784290876 0x12ec20284d709ba) (w 0x11bc02b83f1084e 0x6421284c507d6 0xed41de84e30806 0x29a00ac01d074e)) (q (w 0x86417d82f501f2 0x541278043042e 0x122c237842700ae 0x13141f783eb07e2) (w 0x12bc25382e10146 0x138421d84250852 0xed41de84e309b2 0x6401080a500c6)))))))) (q (q (q (q (q (q (q (w 0x561d38295003a 0x6628b84a10a05 0x1242c480a90095 0x1094049809500c2) (w 0x641da83bd09c6 0xf8c1d38295002a 0x1240548526802b 0xef42718425011e)) (q (w 0x5403283b500d6 0x561f183a7052a 0x4e28b84a90025 0x12407780a90101) (w 0x109420180950206 0x4c1da83bd09c6 0x6601383a7052a 0x6403d803b0a2d))) (q (q (w 0x13341f18015004e 0x1bc1d38007052a 0x67408c40078072 0xef426b84dd0066) (w 0x13341f18013076a 0x1c06583a7052a 0xccc28f40078a3e 0x125a003c51b000e)) (q (w 0x6fc1ef40138772 0x1e0038524802b 0x40200cc1d303f9 0xbbc07782f9090a) (w 0xc60778100803b 0xc7c24b82310615 0xce07783b905de 0x9bc138822303bd)))) (q (q (q (w 0xee21d84b88073 0x1422021c3f30869 0xd041df404b85aa 0x18e0c883c080af) (w 0x19627e81ad029d 0x157a003c063000d 0x1712037c3650562 0xd7c17a408183c6)) (q (w 0xc1a051c3ab03a2 0xdba052c22b0452 0x8fc0fa40a7898e 0x94417540a9861e) (w 0x14b4195852e8157 0x2be19b852e815b 0x2d60d882b50ac9 0x1c6033807107f5))) (q (q (w 0x9b205dc4910615 0x13742ce40bd83b6 0x96c1c340bf891e 0xb1412882e28183) (w 0x38e12d82ea8197 0x135a073c07304f5 0x37417340f38aae 0x3e6028808e81ef)) (q (w 0xba207dc4d70779 0xdc41ec40fd84be 0x1f6133807c821b 0x43e1b982cb07bd) (w 0x4460c980d10131 0x9c204dc0290135 0xd5c083411383b6 0xf7a08ac139031a))))) (q (q (q (q (w 0x12ca08cc37305ae 0xffc259411d8b2e 0xa0411e8282823f 0x4c61a983be824b) (w 0xf02099c17102bd 0x6541e04135832e 0x53e19f83be827f 0xbfa0a8c26704fd)) (q (w 0x364173415d86c6 0xd8c1b281de8307 0x67601180928337 0x5220d5c19506b1) (w 0x4f40a441b78352 0x74613385b08393 0x9ca0e9c2cd05d1 0x37417641db83b6))) (q (q (w 0x7a616382e283c7 0xed40bb83330779 0x8161d083d083d7 0x81e10e822104da) (w 0x82606c82af05d9 0x81a105c355077d 0x7d413f4207843e 0x85e13384ca842b)) (q (w 0xef210cc26b0501 0x4ac1b7422989b2 0x8b6156826c8457 0x8a2117c2ad0abd) (w 0x582114c17d095e 0x4ac07842318ab6 0xef2078c3070616 0x3e2119c17f0752)))) (q (q (q (w 0xaac2bc40f9818e 0x23c01783bc846b 0x9c0f2827c848b 0xbe0178094848f) (w 0x58204ac2b707bd 0xd441e2424981e6 0x44e1338112849f 0x252135c38b04f1)) (q (w 0x4bc0e5409586da 0x96c104412f836a 0x8260b983bc8397 0xbb213ec18b0781) (w 0x37407b82398472 0xa6612f82ea8507 0x7aa023c31b008d 0x99c09241eb874e))) (q (q (w 0xa6e154846a824b 0x39a14ec3af0905 0xedc05f40e78776 0x7618f801c817f) (w 0x4a118c3bb0461 0xebc17c4013863e 0x8a4151c2ef01ca 0x532114c3b10636)) (q (w 0x5361d4823302fe 0x664020801108a9 0x3fc0a581470246 0x100c1ff859502c2) (w 0x3bc1dc813d0876 0x3fc08b81468247 0x4f420183ff0246 0x10c07f411781de)))))) (q (q (q (q (q (w 0xee418f8127025a 0xfe2009c01301de 0x58400580110082 0x12bc2ab814b05f2) (w 0xebc21b84350afe 0x3941dc82ef027a 0x52a005c0ef063e 0x4f41ff81170006)) (q (w 0x7ec10d81d68023 0x12cc17c82f7000a 0x11d400581010022 0xc7c18583af0886) (w 0x4c17783b901de 0xe7a005c0e5027a 0x75a009c3c704ca 0x10610d845f08e6))) (q (q (w 0x2c02080130b81 0xbdc0fd821b0236 0xebc00884b305f2 0x40400780ff0066) (w 0xee4077831f0616 0x3a40a5400b85de 0x4e11283d6801f 0xce2ab848f0461)) (q (w 0xa34131806704f5 0xbe2020c3b703ca 0x10e1d7814b023e 0x19e1d983b70a9d) (w 0x3a617781e5060d 0x5e408bc0730121 0x47e1e483a28237 0x1d603a814102c1)))) (q (q (q (w 0x272091c03309ad 0x63c25a409d81ba 0x4b60c785a2824f 0x167a0a0c23905cd) (w 0x7bc2d04187830e 0x3ce07983bc8333 0x52a009c2230025 0xed4104414b81ca)) (q (w 0x1e0ba800683af 0xeec0b8807302bd 0xcf418941fb827a 0x86e07785948413) (w 0x8c6077806b02b5 0xbaa064c0c90125 0x85211cc0dd058e 0x3bc081421584ce))) (q (q (w 0x47417b410382ee 0x3e621180f8823b 0x144a131c0df05d9 0x12f407341818302) (w 0x123c271843b00e6 0x99c116426589ae 0x124c1c48308856b 0x3c41fc84328573)) (q (w 0x26602c809881e3 0xaf607283af028d 0xb9215fc2af04e5 0x9c10042d58592) (w 0x10fc07683f08403 0xb7612f838285af 0x39417780110201 0x26606a80988023))))) (q (q (q (q (w 0x9ea06ac2cd0381 0x1c603883fb03ce 0x220e0c25b0405 0x35428540038006) (w 0x5aa004c5370a92 0x1a40ab416b837a 0x6f424a4069831e 0x63e1b8820882af)) (q (w 0x167a0f3c1bd07b9 0x1408042038312 0x1603a83fb001a 0x147c291818f0a41) (w 0x4061018516801b 0x1572101c0df0531 0xbda104c4e30876 0xdb41ef427b85de))) (q (q (w 0x3061ab80c08533 0x9120b4c08502d1 0xecc0bf806d018e 0x14a406a850485bf) (w 0x90416c40d58a62 0x39a170c4950b22 0xd3417f40bb8176 0xdd42c642e586c6)) (q (w 0x4a609481b885d3 0x148a0dcc25705d9 0x137400542e585ca 0x96125802485e7) (w 0x12cc256840305e5 0x4f417780e505ee 0xbce0d884fc8497 0xf241ed82410929)))) (q (q (q (w 0xbde0bd851285eb 0x24217cc34f077d 0x57428f42fb889e 0x57618c85130666) (w 0x14aa056c5af0159 0xa408543078b7e 0xc2627a81930a32 0xce407a815d0a45)) (q (w 0x6ee0dd816482bb 0x7220c3c1870a2d 0xd941c341c982e6 0x9ee18f827a861b) (w 0xda217fc33d05fd 0x51a110c3d10442 0xc7c15140e181c2 0x1d61dd8074828f))) (q (q (w 0x2e20ebc3a903ad 0xea40e440b9831a 0x8a61d382288393 0x3a2007c3af001d) (w 0xa3c08d40e9876e 0x40e19381028237 0x86a118c1750461 0xeec132421b8772)) (q (w 0xa8e18f82b884cb 0x92a15cc05105bd 0x394005424b863e 0x1c61db80708017) (w 0x86a074c31d01d1 0xa3c15c421b82de 0x92e1d7824a8573 0x45a005c16f0015))))))) (q (q (q (q (q (q (w 0xec1854117804e 0x2ec1cd83fc8077 0xc1a05dc0730776 0x144a057c5bf015e) (w 0xc6c290415d82ba 0xdc418942df8a3e 0x148c195851e860f 0xc3e0de82f48617)) (q (w 0x6860d081a50885 0x5a2188c21d03bd 0xebc0a541698376 0x35e06b80fc8297) (w 0x207ec1dd0425 0x83c16c400181da 0x1e426941bb841a 0xa6c12b821280f3))) (q (q (w 0xb662be82ed0282 0x1541fc432b855a 0x77c116404f809e 0x13e02781a0866f) (w 0x47a0d0c2870a49 0x4d427a411f84d2 0xcfe09884f68673 0x68614483390341)) (q (w 0xa2629283e70a45 0xebc151837b0239 0x9b208ec2ef01ca 0xca151c2a904d2) (w 0x694094403381de 0x155c0e481fb02c2 0x23c20f841d0afe 0x5fc1d98073027a)))) (q (q (q (w 0x154005412980a2 0x15fc1f684b70296 0x5bc09e845908b6 0x11441f68004834b) (w 0xfbc02a800f0086 0xbbc0d2807900ea 0x3bc09e80e5063e 0x48c1de400582de)) (q (w 0xb9416f400f81de 0x140c27e82b902ba 0x2d41d4837909ea 0x1d6067812880ab) (w 0xc9c07782490465 0x13f2091c173027a 0x13d405980b500ea 0x123c2c3405580aa))) (q (q (w 0xef428c84d703ca 0xb9408382df06ae 0xecc1bc81930272 0x57400740758a42) (w 0xaec03b80750a26 0xea41d985210a06 0xc24289400f82e6 0x73c28f837f0452)) (q (w 0x15a42af83df03f2 0xaa4168829b0546 0x6fc08c82130a42 0x1bc02a8089001e) (w 0x145c042816a801f 0x3c080827500ab 0x1d608f8212801f 0x1bc00781bf0232))))) (q (q (q (q (w 0xd0c11e81f2801f 0xdc40868307062e 0xf24292800f023f 0x3e14481a104ea) (w 0x15fc247826b0291 0x144047841f083a 0x4f40398171019e 0x156c1c58148819f)) (q (w 0x10742bf848f04f2 0x75a094c08f083e 0xca0aec1730412 0x3e422e403380ee) (w 0x3e603b81fb02e2 0x75a08fc3c9023d 0x48a0d2c07709a2 0x55428a412380e6))) (q (q (w 0x6be0d7851482ab 0x5dc0f5803309ad 0x140c28f80b90a26 0xf240d783d30a2a) (w 0xce13a811f0a42 0xce01982bb0a05 0xcc17081bd0a2d 0x9d40d785650552)) (q (w 0x3c0d0852305b6 0xaa4109403387ce 0x1bc08c81af0aca 0xf9c0078523037e) (w 0xe8a007c5250066 0x1d2019c21304d2 0x654127406f80de 0xbd40dd803280eb)))) (q (q (q (w 0xf2416d8275092a 0x15407c84f482ef 0x15613a850309fa 0x15207cc16f0a25) (w 0x5dc05a8135036a 0xe5419a40558a2a 0x152094c129011e 0x33a02ac00f0342)) (q (w 0x145c17984f50776 0x4d413e8565033e 0x84a067c495056e 0x6fc067416f86ce) (w 0x33c1588212819f 0x6fc24a82d105ea 0x3c0d080550a2a 0xffc001814a80ab))) (q (q (w 0x92c13d84b30806 0x4f41d7831f01ca 0xd241df400381de 0xc1be811c819f) (w 0xe6401d400381de 0x14ea01dc3fd02c2 0xe7401d411d84fa 0x18c007403b8176)) (q (w 0xcac28e400f80aa 0x147202ac565038e 0x145a02ac055055a 0x167c27784ed000a) (w 0x13f4289851f0a42 0x47c05a80670a2a 0x1472002c05504ea 0xcaa02ac363045e)))))) (q (q (q (q (q (w 0x154002406781ba 0xde400783cf07d2 0xab40e382d8800b 0x2ee15c850280ab) (w 0x14720bbc2c30219 0xab42b741a1801e 0x462002c0050342 0x3340ce4119837e)) (q (w 0xa3c14584f6833b 0x13f416f80ba8377 0x9d405a811f0232 0x1454037851f074e) (w 0x19c00284f50172 0x1417285250342 0x4f40a6400586f2 0x16c034406f80a2))) (q (q (w 0xee039803a80b7 0x1a627f82b901a9 0x51403480e50011 0x13f415c80510392) (w 0x15940cf83cf09ea 0xef427183ff016a 0x121c1d98181015a 0x15bc28a82ad0ade)) (q (w 0xab41e4822103c6 0x2414784f48013 0xab41e4822103c6 0x260d08005001e) (w 0xab407b82c30425 0x13f2007c22f06ce 0x145c034c1c900a2 0xef427183ff09ea)))) (q (q (q (w 0x67c0c083b30752 0x55c05a82ad0aca 0x2f405782c30a2a 0x8bc007816f04d2) (w 0x2f40dd82ad0ade 0xab4007816f04d2 0x79401d40ad845e 0x2b4004403b81de)) (q (w 0x48a004c1a1000a 0x14542908517051e 0xa0c18784f50a26 0xba415683b30ade) (w 0x2600481a10596 0xab40f1800f0441 0x1a428a400f8792 0x5e41de84e307fe))) (q (q (w 0x15940cf80b50766 0xa3c156856f090e 0x1a618584f5030e 0x3c03483670065) (w 0x68400283c9045e 0xc84037400f8012 0x14540c384fd051e 0xba427a85210a46)) (q (w 0xb2c05a856f033e 0xab414183b30aca 0x240d08005001e 0x2fc0da8298800b) (w 0x2603984d704ca 0xb8a002c0050a49 0xe8419b400f84aa 0x1542d583d506ca))))) (q (q (q (q (w 0x71c1764055855a 0x1be1ea822100d3 0x9b410380690025 0x15403783a1066e) (w 0x6841e08055855a 0x16f41514069800a 0x81411640ad8796 0x2be15680fd02de)) (q (w 0xb2c171823b0b19 0xab41df80ad015e 0x1a600281a100d2 0xf0415683c900dd) (w 0x140d080690262 0x16002806905f2 0xee14683bb0075 0xadc13b40698652))) (q (q (w 0x1cc26b8009091e 0x100c07780108013 0xcbc07c80028023 0x104c09580a68007) (w 0x115a037c0e90b6a 0x7c00c40a783ca 0x79402080f08033 0xf7c15b81a4815f)) (q (w 0x146205ac36d060a 0xaf205cc51f0662 0x2ba027c14b009e 0x9fa057c48f09ba) (w 0xbc1de40bb858e 0x2f607582d6805f 0x79a06ac06b0489 0x7b413f40e98586)))) (q (q (q (w 0x99c02f85b881e3 0x4c0a0821281f3 0x3e415681b101b2 0x41207cc51b056a) (w 0x39401381630242 0x3c616280f0820b 0x322055c2c50155 0x8dc0fa40c98042)) (q (w 0xf606f803c8233 0xc52070c1a701c1 0x41a08fc51b03de 0x16c28a41218272) (w 0xe8a02dc3a50752 0x149c091c3c904ce 0x51600285268257 0x140abc1230a35))) (q (q (w 0xca0c3c52702df 0x162c28c4033879a 0x84a0d0c319064a 0xb7a0d2c2cf05a6) (w 0x162a0d0c3030342 0x1f427a41a78696 0x13f203ec5030a36 0x26402481b7836e)) (q (w 0x26627a81930222 0x144a0ddc3e30a39 0x149c09e80110132 0x137427183ff000a) (w 0xee40d083bd09ae 0x12402c81b68133 0x86c0978102836f 0x44404b8513002e))))))))) (q (q (q (q (q (q (q (q (w 0x10ec06881430366 0x138c1ff81b70806 0x149c1dc81a1077a 0x1462081c4f5027a) (w 0x76c00b81cf0b6e 0x6ec157809704e6 0x26428f81b70206 0x138c27083ff08fe)) (q (w 0x140d08527077a 0x140c068813d0772 0xce4292409789ea 0x4d42924097812e) (w 0x40e27a83a90133 0x4460b681730b75 0x9da04bc103012e 0x14640f280bf012a))) (q (q (w 0x6d407785130b02 0x123c0af8161036e 0x138c26b843b07fe 0x149400283bd0a4e) (w 0x40c09e83b90782 0x1f404b80610222 0xc6427a850301a2 0xef40778248812b)) (q (w 0x64c292851301a3 0xee418c8095032e 0x1840888103027a 0x25627a807d012e) (w 0x149428981a101a1 0xee427a81970326 0x148c12684f281a3 0x4840f28137002e)))) (q (q (q (w 0x144c18481070216 0x10ec23f816101de 0x6841de84e309c2 0x1492085c0d10772) (w 0x44404a810b0ace 0x4f4081809700c2 0x146203ec07d09ea 0x144c05f81e50136)) (q (w 0x149c07780b5036e 0x140688161036a 0x146c043807702ba 0x2cc09e815909ea) (w 0x138c1ff843b09ae 0xea40b981a1077a 0x2740dd40778772 0x4428981930052))) (q (q (w 0x13d428c81130a3e 0x460d081730752 0x48c014c3e10a4d 0xb1c2d48214810f) (w 0x21c29181bb01ba 0x48c29384f50606 0x48c293801103f2 0xef427184d709ba)) (q (w 0xee41d481730342 0x4f40918527036e 0x6841de84e307fe 0x1dc1dc83a902e6) (w 0xce4292807d09ea 0x7e408c81508023 0x84c15083d880ef 0x146407180ab06ee))))) (q (q (q (q (w 0xb9c175821f00ee 0x6ec27a80dd058e 0x1de0b785270606 0xa9415582510425) (w 0x169203ec2e705d6 0xb0c10980878556 0x37403ec07d0596 0xa2c28e8519012b)) (q (w 0x13d403b851b050e 0x40427a80990022 0x4b428a401189ea 0x4627a801100ef) (w 0x51203fc18900fd 0xf0c290409787ca 0x26e27a8011032e 0x25c28d83e50255))) (q (q (w 0x20c0548014812f 0x26c2c4808904fe 0x83c019401584ce 0xee400140338422) (w 0x145c1df83470a42 0x144c0c8818b0a2a 0x1152001c3c10356 0x3b40d18053009a)) (q (w 0x58c2c9814b01c2 0x39420183ff020a 0x26e09e8027075e 0x12404ec2bf09f9) (w 0x3942c9814b0352 0x272055c13d075e 0x146a04ec04900a2 0x24408b806103a2)))) (q (q (q (w 0x2ce01380970a3a 0x9b413882af00bd 0x2cc146851b04ce 0x2ac2298423013a) (w 0x26c259829d039e 0x147402a852706ba 0x62c28b832d012e 0x65c27a81950a26)) (q (w 0xf040b681910a2a 0xe28f80030a32 0xefc13e82c70029 0x144c0c0803b0a36) (w 0x145c191801100ea 0x14740a7827d0a42 0xc17c8519012e 0x5606985a68007))) (q (q (w 0xa0413f80830232 0xb0415282e68077 0x14940b7802880ab 0xabc02e40038006) (w 0xaac15282128053 0x8fc0de83de80bb 0xee16381f50076 0x9b203ac13d0265)) (q (w 0x6742794097855e 0x2ae12f8262813b 0x2ba059c0030a45 0x6e00f801b076e) (w 0xc200fc11905d5 0xa5c0174031804e 0xbbc02140af804e 0x2d615581b88087)))))) (q (q (q (q (q (w 0x13402981a30179 0x5842bb859301c2 0x5e41d2843b07fe 0x394021404d827a) (w 0x2f616082188087 0xafa068c18d0241 0xa34053405980b2 0x38612c830c814f)) (q (w 0x2ea071c2af0305 0x52054c3a10152 0x4ec16e40ed84be 0x56c24c80008207) (w 0x6fc0de80828003 0xbc4001800c820b 0xb1c02e80f68217 0x7c428c82910a3a))) (q (q (w 0x14841b88317008a 0xc29184f50022 0x4142d8851c8223 0x99c0888089052a) (w 0x145408a8512820b 0xc29180750462 0x148416f80f300d6 0x148c02281a701e7)) (q (w 0x149c1d283b50006 0x23a022c1790246 0x54c0328049018e 0x8c428a8513031a) (w 0x138c21d842500ea 0x5e41da8325077a 0x31c000406580d6 0x11fc04980910032)))) (q (q (q (w 0x26c013843b084a 0xef428984e309c2 0xc5c198834503c2 0x1484006830706e2) (w 0x149c28c83a500ca 0xc2918123008a 0x60358179076a 0xc5c1de81e104c9)) (q (w 0x148400683710662 0xed4001852300ca 0x1429383a502f2 0x148c1a18306808b) (w 0x69c07980658006 0x149c1d280450a32 0x5e4000851b000a 0x61da80030a46))) (q (q (w 0x13f40d282b304dd 0x12403081a90502 0x15dc0af85930a4e 0x10ec1ff82670246) (w 0x144c271851b01ca 0xc641a283bd02ba 0x1454183813d02e6 0x4b402d8521001a)) (q (w 0x6d400084f50022 0x6fc28180030a46 0x60de8517076a 0x146428e809509e9) (w 0x146c1458287051e 0x158a000c001020a 0x361d880470456 0x2ca022c3070165))))) (q (q (q (q (w 0x4840594047834e 0x3e155800e80b7 0x3a2034c17500d1 0xeec03c406b879a) (w 0x1e615480ac80eb 0x2a048c329014d 0x5d408b400b827a 0xc619480308127)) (q (w 0x26a021c31f0085 0x9c00d409582f6 0xee01d81f68037 0x52204dc3cd02ed) (w 0x29e09e8171075a 0x1582056c5cf01fd 0x1452074c3ad0352 0xb1c007406380c6))) (q (q (w 0x52c029800a801f 0x12dc1f684590afe 0x14e0b0800b88b6 0xdaa079c2690425) (w 0x3fe1c1838505fa 0x752082c0d30af9 0x742088c139068a 0x100c056411380c2)) (q (w 0x1532056c0eb0876 0x1842b940eb8ae2 0x2c05081610a1e 0x5c409e83b901de) (w 0x6ac075852f023a 0x152a08ac2f90a96 0x3bc0b0800b05f2 0xeec09e82f70a5e)))) (q (q (q (w 0x9f429d80eb00e6 0x6ac27c81150a8e 0x3ae03181350a8a 0x852029c0ef00a5) (w 0x5840258061024a 0xee4077800b0142 0x150c2958541027a 0xd541a4816d0a6a)) (q (w 0xefc1e0827d00ae 0x2e07580630a7e 0x14ac03983bb00a5 0x82c00585430a82) (w 0xcfc0b88057019e 0x4d403180eb027a 0x14d2005c0eb0262 0x3ac005813104fa))) (q (q (w 0x5c41dc80528017 0x394026404b827a 0xaac206404d876a 0x1ac087821280a7) (w 0x47a030c523037a 0x37404240638686 0x2861558087020a 0x17a01ec13b0079)) (q (w 0x21c02980dd02ce 0x18400780a10396 0x34c0e940538a46 0x14e029851880c3) (w 0x7a201dc03b02a1 0x1ec28a40878556 0x2b403a804e80f7 0x39409e843b07fe))))))) (q (q (q (q (q (q (w 0x52c0458160809f 0x10dc21a857f0aae 0x9c0b8813d02c6 0x15e02b80b280eb) (w 0x5c4047844f014d 0x14417d80e88117 0xf7405483de811f 0x6b428a40a1858e)) (q (w 0x15c00f8150814f 0x2a61d08270803f 0x1452056c3b501a9 0x49c28a40298052) (w 0x54c28a40d38352 0x3a60c2851481ab 0x145202fc14300bd 0x27c28a40eb831a))) (q (q (w 0x3e60a180f8813f 0x1452068c0d10a29 0xa9c06b4007800e 0xc02940d78586) (w 0x41613e852480a7 0x1482029c1f900a5 0x8d406582130332 0x15b405940cb84ce)) (q (w 0x20c05e8212822b 0x3c029826701e2 0x3c1648114801f 0x32c0448010801f) (w 0x4e4060400f801e 0xbac0e380d480a7 0x3c10b805c817b 0x16ac0cd82b4801f)))) (q (q (q (w 0x87c07b40c1801e 0x22a065c2c70472 0x67c069408b80e6 0x2b4013853481a7) (w 0x144a056c0c7005e 0x6c402f40f18326 0x19c13380c10b72 0x19e05980050a36)) (q (w 0x19e03381af0b05 0xc601384390061 0x1482060c20b0a25 0x19603280118022) (w 0x146203fc07f0a2d 0xb1410940f784ba 0x23400e41158582 0x39409e804b0086))) (q (q (w 0x7628f80070756 0x99c10681f50175 0x10e02b80cf03be 0xbc28180c505a9) (w 0xe427e8049015a 0x25413382ab0052 0x9c0ac851f03be 0x11fc100824309c6)) (q (w 0xed41d283bd09c2 0x149414b833b039e 0xbe28c80b30086 0x45414280150105) (w 0xbc044815903ba 0x8040fe824303c2 0xcec1de84e108fe 0x14941da83a5052e))))) (q (q (q (q (w 0x3c28c80270086 0x6040e785130166 0x13f401f809c802b 0x3540aa80a7038a) (w 0x147c0ef8095044e 0x80402482430216 0x314212847f0126 0xef401a84e309c2)) (q (w 0x15c29283a50676 0xa3403480270a42 0x73c2898519005a 0xeec03980890302) (w 0xe6120805c805f 0x71405e857d0706 0x31402480d502aa 0x1cc0c080350236))) (q (q (w 0xfe147825b0776 0x40c10180390155 0xfc01084f30073 0x7ac2718425009a) (w 0x76428f836b0666 0x2cc1d2828f008e 0xbc03983cf0a26 0x4c429240218a36)) (q (w 0x2cc28d802f0042 0xb1c133803a8043 0x63c044802f801e 0xe0417f403b8166) (w 0x3742d68313053e 0x2cc01d84f50022 0x145c028809e8077 0xe9400a80af006a)))) (q (q (q (w 0x144c01381810632 0x14640088297069a 0xcf429083b1001e 0x2cc06785250076) (w 0x1e407c81ae802b 0x33400a85270b56 0xe407184f309fa 0x4404482fd04ea)) (q (w 0x454059803b067a 0x21c0ef401583ba 0x5600780150622 0x149405f817901f5) (w 0xc740f2835506da 0x4e429083870706 0xa3401080730222 0x146c1dd80b30756))) (q (q (w 0x1840424039802a 0x13d401c851702d6 0x147c002852703c6 0x87411281dd0a32) (w 0x5428d822303b2 0x23c06b84fc8073 0xdcc00b802b01fa 0xe14084816d027a)) (q (w 0x77c1a6805b01a2 0x1b401c81f9051a 0x8409c851b0a06 0x184042816b0a2e) (w 0x13d40338527002a 0x14a00bc0b303c6 0x5c28c804706d6 0x13d40b585170042)))))) (q (q (q (q (q (w 0x2cc03081e3010a 0x19c2938039002a 0xbac0e180fe802f 0x174165810f06e6) (w 0x19c0598039002e 0x4e41a68108802f 0x145c04480210056 0x77c04d806b0022)) (q (w 0x94c12d825f0426 0x2cc01c8015002e 0x144a00ac0670a4e 0x67c0d78345071a) (w 0x73c09d801301c2 0x5e0ab85268027 0x5b40bc859f0a2d 0x14741f180168043))) (q (q (w 0x9f428b4017802a 0x73c09f8513003a 0x15c29080150a3a 0x146c09580170a4a) (w 0xae09f8512803b 0x5c292859b0039 0xd140c9805a802f 0x13f200ec01109ea)) (q (w 0x36c29380b101a6 0x67c02484f30026 0x144c15e814b004a 0x13841ff847f003a) (w 0x89c1de84e309b2 0x5cc1da82910446 0x149428c81df0172 0x4d403183af027a)))) (q (q (q (w 0x13d4008807700fe 0x73c059851b002e 0x4e28f80150a3a 0x149400bc005016d) (w 0x147427a8135003b 0x72012c013002a 0x5428e80030016 0x5a200ec1f90026)) (q (w 0x145c257814701d2 0x1484048806908fa 0x9d428f81cf00ae 0x9601280890026) (w 0x149c01283e30a49 0x147400e8519000a 0x1472002c013002a 0x4e0098015002e))) (q (q (w 0x4c29280050055 0x6ea002c0b3019e 0x61c0028525002a 0x4e1ab8512800b) (w 0x7a00ac25f0079 0xc6c0064017801e 0x760ba8030801b 0x144a00fc3bb009d)) (q (w 0x4e4289402586aa 0xe61a685128063 0x144a01dc3450a25 0x41c289403d81d6) (w 0xb607a802c807f 0x10e2cc809700bd 0x1462025c3e3030d 0xe4180404d808e))))) (q (q (q (q (w 0x3c401d803e8073 0x147201fc0890022 0xc401f404f8096 0x3740dd403f8166) (w 0x1541094053830e 0x2cc28d80cb0b52 0x14e02981870376 0xccc19d804d0a3d)) (q (w 0xc0419e8010809b 0x4604480050166 0xef4271801f0201 0x1340be83a50516) (w 0x147c02983b3007e 0x1402c84fd0022 0x19428c4011830e 0x61c0dd80890022))) (q (q (w 0x941e2401180ee 0x460088098803f 0x10a01fc3490601 0x10e1338011000a) (w 0xa4c29281310a31 0x2cc021851d052a 0x72021c01109ea 0x145c1dc80ef00ea)) (q (w 0xefc1a9851904fa 0xac01f851f01ca 0x15c2cc85210092 0x4427a80050166) (w 0xec022401d8086 0x12c292403b8166 0x17c054401d803a 0x14163810d01c6)))) (q (q (q (w 0x2cc00e851d0022 0x4400e851d005e 0x504079826c803b 0x1415780d9016a) (w 0x31c094402f8166 0xa3c166850300da 0x14415b801d0a36 0x61c0d4801109ea)) (q (w 0xefc03480248087 0x2c13e85210a2e 0x4427a800300ae 0x5fc02140258166) (w 0xbc27e80250a4a 0x7428d801109ea 0xbac07b84f2805f 0x53406280cd064a))) (q (q (w 0x148428b813d0116 0xecc147810d03ce 0x9402881a90a4a 0x38c02f84fd0152) (w 0x140598187005e 0x7428d801109ea 0x592021c04f005f 0x1a428b84a90316)) (q (w 0x2c29080c1048e 0xc021852500ae 0x146c00884f50166 0x2e017851d003a) (w 0x5fc0bd801f0a49 0x13d4059800b02da 0x94292400b8022 0x7e0158524803b)))))))) (q (q (q (q (q (w 0x1494002803f0165 0x5c0618082804b 0x99c16385b10142 0x147405983bf0262) (w 0x7c0828517000e 0x146c00884f5004a 0x1e0058525003a 0x13d419281130069)) (q (w 0xed40c383a50022 0x41ef4017800e 0xb1c00b852106e2 0x146200bc0070166) (w 0x5e00b800f801e 0x145c00ec00b00f5 0x73200bc017003f 0xc427980df0002))) (q (q (w 0x3c0138023007a 0x4427a80b3002e 0x3a00bc0070016 0x1c00884f5052e) (w 0x13d40108006801f 0x3e00780170022 0x33428180ed09e5 0x3c01484fd018e)) (q (w 0x2c00884f50166 0x1482007c007009e 0x1c026831b0076 0x984040806e802f) (w 0x123c03980e704ee 0x8617784dd03ca 0x341308071099d 0x79426e828f00de)))) (q (q (q (w 0x7fc052848f0082 0x28c00c80210036 0x1364257800303ca 0xbbc270847f09ba) (w 0xef426b803b0a42 0x4427a828f002e 0x146c1d98187074a 0x6ea001c007001e)) (q (w 0x4c00281e10382 0x61c00180b30a32 0xec2908009000e 0x13d41478017077a) (w 0xecc0c383a50022 0xe003800f0a36 0x2c001807b0a2d 0x5403e802c8007))) (q (q (w 0xdc06484f301be 0x84c12b80610a06 0xcc000810f00ba 0x3c28d828f0166) (w 0xf8c28e801109ea 0x138c2128007030e 0xe941478017077a 0x1cc28f80030766)) (q (w 0x13d4007851b003e 0x600381870022 0x5b40bc81690a2d 0x1c00884f50002) (w 0xcf41804001801e 0x7428b80690a42 0x402380390a32 0x4427a800f0a36))))) (w 0xb3000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885780 : (runProg 5 (evenMask 217) (s1885780,get4 s1885780 0) p1885780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h64 h81 h96 h106 h108 h122 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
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
  have good : Claims4 f s1885780 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1844,Z3340,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z557,(R (R Z2219 u108 108) u123 123),Z3661,Z557⟩,⟨Z1013,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3959,Z1013⟩,⟨Z1414,Z2888,Z1414,Z1414⟩⟩,⟨⟨Z158,(R u101 Z1934 101),Z3436,Z158⟩,⟨Z630,(R u101 Z2310 101),Z3756,Z630⟩,⟨(R u21 Z1130 21),Z2652,(R u81 Z4004 81),(R u21 Z1130 21)⟩,⟨Z1506,(R u121 Z2940 121),Z1506,Z1506⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1998 101),Z3522,(R u1 Z408 1)⟩,⟨Z749,Z2409,Z3816,Z749⟩,⟨(R u57 Z1251 57),Z2678,Z4106,(R u57 Z1251 57)⟩,⟨(R u127 Z1598 127),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨Z512,(R u57 Z2076 57),Z3593,Z512⟩,⟨Z894,Z2457,Z3863,Z894⟩,⟨Z1365,(R Z2777 u53 53),Z1365,Z1365⟩,⟨Z1765,(R u64 Z3275 64),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1879 37),Z3382,(R u1 Z43 1)⟩,⟨Z565,Z2230,Z3689,Z565⟩,⟨(R (R Z1038 u82 82) u83 83),Z2616,Z3969,(R (R Z1038 u82 82) u83 83)⟩,⟨(R u96 Z1426 96),(R u57 Z2914 57),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z187,(R u37 Z1959 37),Z3458,Z187⟩,⟨Z688,(R u106 Z2361 106),Z3763,Z688⟩,⟨(R u21 Z1140 21),Z2657,Z4018,(R u21 Z1140 21)⟩,⟨Z1519,(R u57 Z2950 57),Z1519,Z1519⟩⟩,⟨⟨Z459,Z2022,Z3547,Z459⟩,⟨Z782,Z2415,Z3821,Z782⟩,⟨Z1311,Z2684,Z4133,Z1311⟩,⟨(R (R u96 Z1654 96) u128 128),(R u127 (R u121 Z3132 121) 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩⟩,⟨⟨Z517,(R u121 (R u106 Z2096 106) 121),Z3610,Z517⟩,⟨Z903,(R Z2485 u128 128),Z3875,Z903⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R Z2802 u86 86) u117 117),(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨(R Z1787 u33 33),(R u64 (R (R Z3288 u32 32) u63 63) 64),(R Z1787 u33 33),(R Z1787 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1895 101),Z3399,(R u1 Z102 1)⟩,⟨Z589,Z2240,Z3721,Z589⟩,⟨(R u21 Z1050 21),(R (R Z2641 u113 113) u123 123),Z3979,(R u21 Z1050 21)⟩,⟨(R u96 Z1433 96),(R u57 Z2920 57),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1970 37),Z3500,(R Z270 u5 5)⟩,⟨Z723,(R u106 Z2372 106),Z3780,Z723⟩,⟨Z1188,Z2661,Z4032,Z1188⟩,⟨(R u96 Z1542 96),(R u57 Z3001 57),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z471,Z2042,Z3568,Z471⟩,⟨(R u96 Z809 96),(R u127 Z2424 127),Z3830,(R u96 Z809 96)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2688,Z4152,(R (R Z1337 u89 89) u122 122)⟩,⟨Z1724,(R (R Z3205 u122 122) u128 128),Z1724,Z1724⟩⟩,⟨⟨Z521,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3633,Z521⟩,⟨(R Z957 u17 17),Z2541,Z3897,(R Z957 u17 17)⟩,⟨Z1397,(R u127 Z2837 127),Z1397,Z1397⟩,⟨Z1808,Z3321,Z1808,Z1808⟩⟩⟩,⟨⟨⟨Z149,(R u37 Z1909 37),Z3425,Z149⟩,⟨(R Z614 u108 108),(R u37 Z2290 37),Z3750,(R Z614 u108 108)⟩,⟨(R u21 Z1079 21),Z2647,(R u81 Z3994 81),(R u21 Z1079 21)⟩,⟨(R u21 Z1449 21),(R u57 Z2926 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z363,(R u101 Z1986 101),Z3512,Z363⟩,⟨Z745,Z2386,Z3792,Z745⟩,⟨(R u96 Z1226 96),Z2665,Z4058,(R u96 Z1226 96)⟩,⟨(R (R Z1577 u32 32) u63 63),(R u57 Z3014 57),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩⟩,⟨⟨(R u106 Z498 106),Z2053,Z3574,(R u106 Z498 106)⟩,⟨(R u96 Z819 96),Z2430,Z3859,(R u96 Z819 96)⟩,⟨Z1341,Z2693,Z1341,Z1341⟩,⟨(R u106 Z1749 106),(R (R u127 (R Z3258 u123 123) 127) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨Z532,Z2193,Z3642,Z532⟩,⟨Z992,Z2565,Z3936,Z992⟩,⟨Z1404,Z2859,Z1404,Z1404⟩,⟨Z1818,Z3325,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z1865 u108 108),Z3341,(R u1 Z37 1)⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z2220 u108 108) u123 123),Z3663,(R (R Z559 u67 67) u73 73)⟩,⟨Z1014,Z2594,(R u81 Z3962 81),Z1014⟩,⟨(R u96 Z1421 96),(R Z2909 u128 128),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z159,(R u101 Z1936 101),Z3437,Z159⟩,⟨Z634,Z2329,Z3757,Z634⟩,⟨(R u21 Z1131 21),Z2653,(R u81 Z4010 81),(R u21 Z1131 21)⟩,⟨Z1507,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z1507,Z1507⟩⟩,⟨⟨(R u1 Z411 1),Z2011,Z3524,(R u1 Z411 1)⟩,⟨Z756,(R u127 Z2411 127),Z3817,Z756⟩,⟨Z1288,Z2679,Z4107,Z1288⟩,⟨(R u96 Z1640 96),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u96 Z1640 96),(R u96 Z1640 96)⟩⟩,⟨⟨Z513,(R u57 Z2080 57),Z3601,Z513⟩,⟨Z896,(R (R Z2482 u108 108) u128 128),Z3864,Z896⟩,⟨Z1366,Z2790,Z1366,Z1366⟩,⟨Z1771,(R u64 Z3276 64),Z1771,Z1771⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3385,(R u1 Z44 1)⟩,⟨Z566,Z2231,Z3690,Z566⟩,⟨(R (R Z1039 u82 82) u83 83),Z2618,Z3973,(R (R Z1039 u82 82) u83 83)⟩,⟨(R u96 Z1427 96),(R u57 Z2917 57),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u37 Z1961 37),Z3460,(R (R Z189 u66 66) u67 67)⟩,⟨Z693,(R u106 Z2366 106),Z3764,Z693⟩,⟨(R u21 Z1142 21),Z2658,Z4022,(R u21 Z1142 21)⟩,⟨(R Z1522 u32 32),(R u57 Z2951 57),(R Z1522 u32 32),(R Z1522 u32 32)⟩⟩,⟨⟨Z460,Z2029,Z3548,Z460⟩,⟨Z784,(R u127 Z2416 127),Z3822,Z784⟩,⟨Z1312,Z2685,Z4144,Z1312⟩,⟨(R (R u96 Z1656 96) u128 128),(R u121 Z3137 121),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩⟩,⟨⟨Z518,(R u121 Z2102 121),Z3613,Z518⟩,⟨Z941,(R (R Z2486 u108 108) u128 128),Z3881,Z941⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R Z2804 u86 86) u117 117),(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R Z1791 u33 33),Z3317,(R Z1791 u33 33),(R Z1791 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3403,(R u1 Z103 1)⟩,⟨Z590,Z2241,Z3722,Z590⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2642 u83 83) u113 113) u123 123),(R u81 Z3982 81),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1437 96),(R u57 Z2921 57),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1972 37),Z3505,(R Z323 u5 5)⟩,⟨Z724,(R u106 Z2373 106),Z3783,Z724⟩,⟨Z1194,Z2662,Z4042,Z1194⟩,⟨(R (R Z1551 u86 86) u93 93),(R u57 Z3002 57),(R (R Z1551 u86 86) u93 93),(R (R Z1551 u86 86) u93 93)⟩⟩,⟨⟨Z473,Z2045,Z3569,Z473⟩,⟨(R u96 Z813 96),(R u127 Z2425 127),Z3841,(R u96 Z813 96)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2690,Z4163,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨Z1728,(R (R Z3206 u122 122) u128 128),Z1728,Z1728⟩⟩,⟨⟨Z522,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3635,Z522⟩,⟨(R Z962 u17 17),Z2560,(R u81 Z3899 81),(R Z962 u17 17)⟩,⟨Z1398,(R u127 Z2840 127),Z1398,Z1398⟩,⟨(R (R Z1813 u67 67) u97 97),Z3322,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z150,(R u37 Z1911 37),Z3427,Z150⟩,⟨(R Z615 u108 108),(R u37 Z2291 37),Z3752,(R Z615 u108 108)⟩,⟨(R u21 Z1080 21),Z2649,(R u81 Z3998 81),(R u21 Z1080 21)⟩,⟨(R u21 Z1461 21),(R u57 Z2927 57),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z375,(R u101 Z1987 101),Z3515,Z375⟩,⟨Z746,Z2389,Z3810,Z746⟩,⟨(R u96 Z1228 96),Z2667,Z4061,(R u96 Z1228 96)⟩,⟨(R u96 Z1585 96),(R u57 Z3015 57),(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩,⟨⟨(R u106 Z501 106),Z2054,Z3577,(R u106 Z501 106)⟩,⟨(R u96 Z820 96),Z2435,Z3860,(R u96 Z820 96)⟩,⟨Z1362,Z2753,Z1362,Z1362⟩,⟨(R u106 Z1752 106),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨Z538,Z2194,Z3651,Z538⟩,⟨Z995,Z2567,Z3940,Z995⟩,⟨Z1408,(R u64 Z2861 64),Z1408,Z1408⟩,⟨Z1822,Z3327,Z1822,Z1822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u37 Z1873 37),Z3372,(R u1 Z39 1)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z2221 u108 108) u123 123),Z3665,(R (R Z560 u67 67) u73 73)⟩,⟨Z1015,Z2613,Z3963,Z1015⟩,⟨Z1424,(R Z2910 u128 128),Z1424,Z1424⟩⟩,⟨⟨Z160,(R u101 Z1937 101),Z3439,Z160⟩,⟨(R Z643 u5 5),(R u106 Z2356 106),Z3759,(R Z643 u5 5)⟩,⟨(R u21 Z1132 21),Z2655,(R u81 Z4012 81),(R u21 Z1132 21)⟩,⟨Z1517,(R u57 Z2947 57),Z1517,Z1517⟩⟩,⟨⟨(R u1 Z415 1),Z2016,Z3545,(R u1 Z415 1)⟩,⟨Z777,Z2413,Z3818,Z777⟩,⟨Z1309,Z2680,Z4110,Z1309⟩,⟨(R u96 Z1643 96),(R (R (R Z3104 u108 108) u122 122) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z515,(R u57 Z2083 57),Z3606,Z515⟩,⟨Z898,(R Z2483 u108 108),Z3866,Z898⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),Z2793,(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨Z1773,(R u64 Z3278 64),Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1889 101),Z3386,(R u1 Z45 1)⟩,⟨Z567,Z2232,Z3691,Z567⟩,⟨(R u21 Z1044 21),Z2619,Z3974,(R u21 Z1044 21)⟩,⟨(R u96 Z1431 96),(R u57 Z2918 57),(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u37 Z1962 37),Z3467,(R (R Z191 u66 66) u67 67)⟩,⟨Z695,(R u106 Z2367 106),Z3775,Z695⟩,⟨(R u21 Z1144 21),Z2659,Z4026,(R u21 Z1144 21)⟩,⟨(R u96 Z1538 96),(R u57 Z2953 57),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z462,Z2030,Z3551,Z462⟩,⟨Z788,(R u127 Z2418 127),Z3823,Z788⟩,⟨Z1314,Z2686,Z4150,Z1314⟩,⟨(R (R u96 Z1657 96) u128 128),(R u127 (R u121 Z3143 121) 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩⟩,⟨⟨Z519,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3620,Z519⟩,⟨Z944,(R (R Z2487 u108 108) u128 128),Z3888,Z944⟩,⟨Z1394,Z2806,Z1394,Z1394⟩,⟨Z1796,Z3318,Z1796,Z1796⟩⟩⟩,⟨⟨⟨Z113,(R u37 Z1906 37),Z3417,Z113⟩,⟨Z591,Z2242,Z3733,Z591⟩,⟨(R u21 Z1077 21),(R (R (R Z2644 u83 83) u113 113) u123 123),(R u81 Z3984 81),(R u21 Z1077 21)⟩,⟨(R u96 Z1438 96),(R u57 Z2922 57),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R Z326 u5 5),(R u37 Z1973 37),Z3508,(R Z326 u5 5)⟩,⟨Z736,(R u106 Z2374 106),Z3784,Z736⟩,⟨(R Z1206 u32 32),Z2663,Z4053,(R Z1206 u32 32)⟩,⟨Z1553,(R u57 Z3003 57),Z1553,Z1553⟩⟩,⟨⟨Z476,Z2048,Z3570,Z476⟩,⟨(R u96 Z815 96),(R u127 Z2427 127),Z3854,(R u96 Z815 96)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2691,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1731,(R (R Z3207 u122 122) u128 128),Z1731,Z1731⟩⟩,⟨⟨Z528,Z2170,Z3639,Z528⟩,⟨Z989,Z2562,(R u81 Z3921 81),Z989⟩,⟨Z1402,(R u127 Z2849 127),Z1402,Z1402⟩,⟨(R (R Z1814 u67 67) u97 97),Z3323,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z155,(R u101 Z1932 101),Z3432,Z155⟩,⟨(R Z617 u108 108),Z2299,Z3753,(R Z617 u108 108)⟩,⟨(R u21 Z1085 21),Z2650,(R u81 Z4000 81),(R u21 Z1085 21)⟩,⟨Z1470,(R u57 Z2928 57),Z1470,Z1470⟩⟩,⟨⟨Z404,(R u101 Z1995 101),Z3517,Z404⟩,⟨Z747,Z2391,Z3811,Z747⟩,⟨(R u57 Z1239 57),Z2674,Z4063,(R u57 Z1239 57)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z3076,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩⟩,⟨⟨(R u106 Z504 106),Z2055,Z3578,(R u106 Z504 106)⟩,⟨(R u96 Z822 96),(R u64 Z2443 64),Z3861,(R u96 Z822 96)⟩,⟨Z1363,Z2764,Z1363,Z1363⟩,⟨(R u106 Z1755 106),(R (R u127 (R Z3260 u123 123) 127) u128 128),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z545,Z2195,Z3653,Z545⟩,⟨Z1001,Z2579,(R u81 Z3942 81),Z1001⟩,⟨Z1409,(R u64 Z2874 64),Z1409,Z1409⟩,⟨Z1842,Z3328,Z1842,Z1842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u37 Z1875 37),Z3375,(R u1 Z40 1)⟩,⟨(R (R Z564 u67 67) u73 73),Z2229,Z3670,(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1037 u82 82) u83 83),Z2615,Z3965,(R (R Z1037 u82 82) u83 83)⟩,⟨(R u96 Z1425 96),(R Z2911 u128 128),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z161,(R u101 Z1938 101),Z3445,Z161⟩,⟨(R Z644 u5 5),Z2359,Z3762,(R Z644 u5 5)⟩,⟨(R u21 Z1133 21),Z2656,(R u81 Z4014 81),(R u21 Z1133 21)⟩,⟨Z1518,(R u57 Z2948 57),Z1518,Z1518⟩⟩,⟨⟨Z429,Z2020,Z3546,Z429⟩,⟨Z778,(R u127 Z2414 127),Z3820,Z778⟩,⟨Z1310,Z2681,Z4129,Z1310⟩,⟨(R u96 Z1644 96),(R u57 Z3124 57),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨Z516,(R u121 (R u106 Z2093 106) 121),Z3609,Z516⟩,⟨Z899,(R (R Z2484 u108 108) u128 128),Z3868,Z899⟩,⟨(R (R Z1390 u89 89) u123 123),Z2796,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1785,(R u64 Z3281 64),Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u101 Z1891 101),Z3390,(R u1 Z92 1)⟩,⟨Z588,Z2233,Z3716,Z588⟩,⟨(R u21 Z1046 21),Z2626,Z3977,(R u21 Z1046 21)⟩,⟨(R u96 Z1432 96),(R u57 Z2919 57),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z262,(R u37 Z1969 37),Z3498,Z262⟩,⟨Z697,(R u106 Z2368 106),Z3776,Z697⟩,⟨Z1182,Z2660,Z4030,Z1182⟩,⟨(R u96 Z1539 96),(R u57 Z2955 57),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z465,Z2034,Z3564,Z465⟩,⟨Z790,(R u127 Z2420 127),Z3825,Z790⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2687,Z4151,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨Z1712,Z3158,Z1712,Z1712⟩⟩,⟨⟨Z520,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3632,Z520⟩,⟨Z945,(R u57 Z2490 57),Z3892,Z945⟩,⟨Z1396,(R (R Z2830 u53 53) u63 63),Z1396,Z1396⟩,⟨Z1799,Z3319,Z1799,Z1799⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1908 37),Z3424,Z141⟩,⟨(R Z613 u108 108),Z2243,Z3741,(R Z613 u108 108)⟩,⟨(R u21 Z1078 21),(R (R (R Z2646 u83 83) u113 113) u123 123),(R u81 Z3986 81),(R u21 Z1078 21)⟩,⟨(R u96 Z1439 96),(R u57 Z2923 57),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R u101 Z1985 101),Z3509,(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨Z742,Z2382,Z3789,Z742⟩,⟨(R u96 Z1225 96),Z2664,Z4057,(R u96 Z1225 96)⟩,⟨(R (R Z1575 u32 32) u63 63),(R u57 Z3013 57),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩⟩,⟨⟨(R Z484 u42 42),Z2051,Z3572,(R Z484 u42 42)⟩,⟨Z818,(R u127 Z2428 127),Z3858,Z818⟩,⟨(R (R Z1340 u82 82) u122 122),Z2692,(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R Z3210 u122 122) u128 128),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩⟩,⟨⟨Z531,Z2192,Z3641,Z531⟩,⟨Z990,Z2563,Z3928,Z990⟩,⟨Z1403,(R (R Z2855 u87 87) u117 117),Z1403,Z1403⟩,⟨(R (R Z1815 u67 67) u97 97),Z3324,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z156,(R u101 Z1933 101),Z3433,Z156⟩,⟨Z622,(R u101 Z2304 101),Z3754,Z622⟩,⟨(R u21 Z1086 21),Z2651,(R u81 Z4002 81),(R u21 Z1086 21)⟩,⟨Z1500,(R u57 Z2929 57),Z1500,Z1500⟩⟩,⟨⟨Z405,(R u101 Z1996 101),Z3521,Z405⟩,⟨Z748,(R Z2408 u63 63),Z3813,Z748⟩,⟨(R u57 Z1248 57),Z2675,Z4104,(R u57 Z1248 57)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2057,Z3579,(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z823 96),(R u64 Z2445 64),Z3862,(R u96 Z823 96)⟩,⟨Z1364,Z2770,Z1364,Z1364⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R u127 (R Z3262 u123 123) 127) u128 128),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨Z548,(R (R Z2217 u108 108) u123 123),Z3658,Z548⟩,⟨Z1011,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3943,Z1011⟩,⟨Z1410,Z2886,Z1410,Z1410⟩,⟨Z1843,Z3339,Z1843,Z1843⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885780 ok1885780)
