import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2031736) (lf 57349) (lf 57349)) (lf 4228259887) (lf 136904298930391) (lf 14020088513050138345532)) (node (lf 918828892453732493) (lf 103916399665309) (lf 69825498701855) (lf 3195179)) (node (lf 87421443301511) (lf 99135754527523827993837576) (lf 1908841) (lf 3375461)) (node (lf 2214797329) (lf 132505178595473) (lf 132507192058031) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (lf 7583703085) (lf 6376104027) (lf 1720444884026638398)) (node (lf 1812111379) (lf 516157) (lf 140202699612319) (lf 3408193)) (node (lf 7969714099905612644488) (lf 14631420108) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 55528894341157) (lf 1744981) (lf 132507057660081) (lf 109961632350236))) (node (node (node (lf 13355786375) (lf 136354743648356) (lf 13355786375) (lf 13355786375)) (lf 93091568025196665124454420) (lf 53332555702301) (lf 3162371)) (node (lf 46731190509573) (lf 125907840344261) (lf 8302034753247350751392) (lf 3244363)) (node (lf 1286173) (lf 1695823) (lf 9150634525732254580904) (lf 3506553)) (node (lf 127005338443943) (lf 1761367) (lf 679987) (lf 125354929586206))) (node (node (lf 110511187370119) (lf 94905178124558541550665754) (lf 139103322218653) (lf 3227927)) (node (lf 99516339626117) (lf 12027736546106405347334) (lf 130307766132901) (lf 3473751)) (node (lf 105014166282395) (lf 8781650092566125265038) (lf 139104396091565) (lf 3506559)) (node (lf 1532079) (lf 66526963769431) (lf 2089175) (lf 109963242962996)))) (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 7449468943) (lf 123709622493385) (lf 139104127525053)) (node (lf 96217938927759) (lf 139100905971885) (lf 69825364418639) (lf 3326251)) (node (lf 118208171532423) (lf 128107132035271) (lf 66528037642343) (lf 3506533)) (node (lf 88521357631633) (lf 132505178579089) (lf 1080995317645164718) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494582086001678942224) (lf 122060556427418) (lf 141304359002353)) (node (lf 10403094675) (lf 516129) (lf 12986944728738600517664) (lf 3547567)) (node (lf 972865490711117960) (lf 6241755205) (lf 136904835915945) (lf 3441009)) (node (lf 125905692598437) (lf 102762974726248130400632852) (lf 9445818464107210014896) (lf 125354795368476))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 12148048020) (lf 68725718556701) (lf 3252619)) (node (lf 86321931657363) (lf 125908377247941) (lf 9445746396616225063072) (lf 3391821)) (node (lf 88521223397525) (lf 6375989319) (lf 62129722662957) (lf 3375485)) (node (lf 1384489) (lf 12617996333166656897046) (lf 8121131093) (lf 138549069316126))) (node (node (lf 110511187370117) (lf 4094124085) (lf 9298167940976811344028) (lf 3277083)) (node (lf 7822122132367603810436) (lf 127008023060679) (lf 127558718357668) (lf 3178845)) (node (lf 8191210140627843072142) (lf 62128917192783) (lf 1135039063399170220) (lf 86871082516496)) (node (lf 7315267629) (lf 53332287332425) (lf 17249018073) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 131954818023496) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 119311307448473) (lf 139104060407996)) (node (lf 6493974569610265067656) (lf 1135011022429847708) (lf 123710025195735) (lf 3375413)) (node (lf 18143619768341) (lf 8560226109437932765320) (lf 57731273269289) (lf 3457383)) (node (lf 123705863954577) (lf 132506252353681) (lf 62129856716849) (lf 131951596797976))) (node (node (node (lf 1543626759) (lf 125359358771296) (lf 1543626759) (lf 1543626759)) (lf 132503030833321) (lf 53332555816989) (lf 141304358904033)) (node (lf 46730922074131) (lf 46734412161093) (lf 123710025212065) (lf 3227975)) (node (lf 10404369013426366930962) (lf 100344827939109294114897932) (lf 132506789388457) (lf 3391859)) (node (lf 125906229436549) (lf 121510599237829) (lf 9445818463007429755056) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 434201) (lf 139103322218715) (lf 3416479)) (node (lf 117108525670547) (lf 1026937276964839556) (lf 59930162520133) (lf 3375445)) (node (lf 8117414157133615939732) (lf 14027448519) (lf 68726792429613) (lf 3473789)) (node (lf 1044931881915957412) (lf 14967038103) (lf 8389566517) (lf 109962437656616))) (node (node (lf 110512261177481) (lf 4094074925) (lf 53332690034775) (lf 3359007)) (node (lf 47830836387863) (lf 1035941177416278150) (lf 61029942616135) (lf 3375457)) (node (lf 2214846481) (lf 62128917192777) (lf 62129856897103) (lf 123154966773776)) (node (lf 11879686309) (lf 48933972287513) (lf 8389615675) (lf 138550545711156)))) (node (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 136904298930329) (lf 69827243663423)) (node (lf 7674638256168252850312) (lf 8523341855) (lf 123710025162911) (lf 3506485)) (node (lf 88520954912905) (lf 181425459019852) (lf 66527500738633) (lf 3309933)) (node (lf 123705863905425) (lf 6107603027) (lf 13577312604388730732592) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 1482805) (lf 53332555767885) (lf 141303956250849)) (node (lf 46731190542357) (lf 55531042086981) (lf 123709890896033) (lf 3457353)) (node (lf 120407194820755) (lf 14832738501) (lf 136905372803273) (lf 3408249)) (node (lf 1368103) (lf 120960776315028) (lf 1007715) (lf 109961766567966))) (node (node (lf 40134926016521) (lf 991273) (lf 123709890928845) (lf 3244303)) (node (lf 117108525703317) (lf 56630687899719) (lf 107598678058756990325784612) (lf 3490133)) (node (lf 86441664369572614550798350) (lf 16040714439) (lf 139104396091621) (lf 3383707)) (node (lf 483375) (lf 48934106603593) (lf 2089209) (lf 131952670539816))) (node (node (lf 86321394720901) (lf 8389107757) (lf 69825498701911) (lf 3211559)) (node (lf 10256524826167014998022) (lf 48933166964805) (lf 13208364209916567371814) (lf 3490145)) (node (lf 53328528777241) (lf 101553901283135817486237712) (lf 69826438291535) (lf 136349106503696)) (node (lf 15906218149) (lf 119311441764553) (lf 68727732019293) (lf 1835104))))) (node (node (node (node (node (lf 155653) (lf 2064508) (lf 155653) (lf 155653)) (lf 7449485359) (lf 123709622509721) (lf 114852565098911132447113276)) (node (lf 918828892453707908) (lf 139100906021045) (lf 69825364451415) (lf 3244331)) (node (lf 118208171548823) (lf 99135754527527676485877768) (lf 62129454243941) (lf 3391845)) (node (lf 6509830169) (lf 123709085556937) (lf 140203907735727) (lf 1245208))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 3288670225) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (lf 3422724115) (lf 4228358193) (lf 9371950412022486253726) (lf 3473729)) (node (lf 972865490711134356) (lf 5436448837) (lf 128108608659625) (lf 3342703)) (node (lf 55528357404677) (lf 51132995510293) (lf 141303419314353) (lf 116558702215196))) (node (node (node (lf 10134610055) (lf 138553766936676) (lf 10134610055) (lf 10134610055)) (lf 103915996881045) (lf 68725987057693) (lf 3187075)) (node (lf 46732801187861) (lf 125908377215173) (lf 9445746397716005191840) (lf 3260747)) (node (lf 51129237069845) (lf 5436465223) (lf 1941613) (lf 3539321)) (node (lf 127004935774343) (lf 52232775721031) (lf 13651140117477859147826) (lf 126454441230366))) (node (node (lf 110512261111943) (lf 12819341499) (lf 139103053717709) (lf 3326231)) (node (lf 117110136348821) (lf 118211393167559) (lf 128108474179749) (lf 3490135)) (node (lf 87421577519247) (lf 1712209) (lf 139104127590605) (lf 3539327)) (node (lf 12483674284) (lf 53332287348761) (lf 1892567) (lf 116560312827956)))) (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 136904298930389) (lf 140754468831452)) (node (lf 113810124972175) (lf 139100905971869) (lf 52232641437727) (lf 3211569)) (node (lf 711652314142883974) (lf 114912455614601) (lf 62129454243913) (lf 3359079)) (node (lf 123705863954589) (lf 132506252353737) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 1810525) (lf 141304359002337)) (node (lf 10403111059) (lf 499761) (lf 12986944728738600452128) (lf 3178821)) (node (lf 32437673631771) (lf 7315497029) (lf 128108608430249) (lf 3457393)) (node (lf 99517145063557) (lf 102762974708232082422267924) (lf 8892402629997261095088) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 103366241058964) (lf 105181121531399715726917660) (lf 3293443)) (node (lf 99516071190675) (lf 125908377182341) (lf 6913040483) (lf 3178833)) (node (lf 103914654638235) (lf 7449731143) (lf 68727060930637) (lf 3391869)) (node (lf 22542605918217) (lf 12617969311018801217558) (lf 8121131061) (lf 139648580960286))) (node (node (lf 110512261111941) (lf 4094124061) (lf 9298167940976811278492) (lf 3293467)) (node (lf 7822230220957683957892) (lf 118210990497927) (lf 129757741613220) (lf 3277149)) (node (lf 8191210140077751713934) (lf 53331750395977) (lf 1135037413527748780) (lf 98965710602256)) (node (lf 4094009381) (lf 66526963769429) (lf 140754200363224) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 136352864600136) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 136903762026649) (lf 1153060608667254972)) (node (lf 7674566190327676371080) (lf 1564735) (lf 140202833862875) (lf 3391797)) (node (lf 1677910037) (lf 8560262138234951729288) (lf 66528037642341) (lf 3506535)) (node (lf 88521223381137) (lf 8855378520966094717072) (lf 13577312605488510992464) (lf 136349643374616))) (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 68725718605909) (lf 141304224751857)) (node (lf 29139004465171) (lf 55530505183301) (lf 141302345490641) (lf 3375433)) (node (lf 87421711769747) (lf 14027432133) (lf 136904835899593) (lf 3506547)) (node (lf 810742502202318980) (lf 119311307415701) (lf 1007733) (lf 139648446742556))) (node (node (node (lf 40133852209159) (lf 139654083887216) (lf 40133852209159) (lf 40133852209159)) (lf 991285) (lf 123709890977949) (lf 3449251)) (node (lf 117110136283283) (lf 1630279) (lf 59930162274341) (lf 3391829)) (node (lf 8117414157133615890572) (lf 14966989007) (lf 13429734148748914294828) (lf 3506557)) (node (lf 1044928033423917192) (lf 999917878962077846) (lf 7852564565) (lf 117659019165736))) (node (node (lf 110512261243017) (lf 4094074909) (lf 69825498701915) (lf 3440927)) (node (lf 47830433718279) (lf 1035945575865442438) (lf 61029942616103) (lf 3408225)) (node (lf 53328528793617) (lf 53331750363153) (lf 62129856897071) (lf 125353990062096)) (node (lf 15906250925) (lf 66526963769417) (lf 8523833435) (lf 1638472)))) (node (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 136903761928345) (lf 1720444884832075870)) (node (lf 7674638256168252833928) (lf 69823216705567) (lf 140202833862863) (lf 3522875)) (node (lf 119307817394325) (lf 1695949) (lf 57731139051561) (lf 3211631)) (node (lf 725166411895472272) (lf 5704933395) (lf 132507192107217) (lf 92369446043676))) (node (node (node (lf 4765048839) (lf 139653010145376) (lf 4765048839) (lf 4765048839)) (lf 29140480991253) (lf 68725987057749) (lf 1157564759124410608)) (node (lf 46730922074117) (lf 55531042021381) (lf 141302345474209) (lf 3490121)) (node (lf 120409073901723) (lf 15906480325) (lf 136905372803241) (lf 3424633)) (node (lf 56628003282983) (lf 118761551593620) (lf 1007699) (lf 116558836432926))) (node (node (lf 84122371432583) (lf 991257) (lf 139103322218709) (lf 3178773)) (node (lf 99516071190661) (lf 47833655336967) (lf 107598678076771388835266596) (lf 3359063)) (node (lf 86441664369572614550765582) (lf 13893165199) (lf 132507057823949) (lf 3408255)) (node (lf 163831125229612) (lf 66526426882133) (lf 2040039) (lf 136350717116456))) (node (node (lf 95118293082253) (lf 8389107741) (lf 53332690001951) (lf 3227943)) (node (lf 10256777027746147745798) (lf 57729796874309) (lf 13208337187768711561254) (lf 3514795)) (node (lf 2214830097) (lf 123709085573321) (lf 69826438291503) (lf 139647641436176)) (node (lf 12684992653) (lf 136903762043093) (lf 14020088513050675347548) (lf 1867876))))) (node (node (node (node (node (lf 155655) (lf 2080894) (lf 155655) (lf 155655)) (lf 7449468967) (lf 119311441666201) (lf 14020088509751603462204)) (node (lf 9961593105863934074886) (lf 139100906021021) (lf 52232909938719) (lf 3260715)) (node (lf 118207768879239) (lf 99135754527527676485861384) (lf 66527500755045) (lf 3424613)) (node (lf 6509830161) (lf 132505178579145) (lf 132507191861423) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 139652204838996) (lf 13221666949) (lf 13221666949)) (lf 7583703081) (lf 14967087323) (lf 1153061708313116862)) (node (lf 3422740499) (lf 4228358177) (lf 1843297) (lf 3506497)) (node (lf 972861642219094152) (lf 6241787981) (lf 132506789404873) (lf 3375473)) (node (lf 10773348923201055662084) (lf 102762974726248130400632900) (lf 141303419117745) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 139653278580836) (lf 11208351879) (lf 11208351879)) (lf 12617949348) (lf 68725718556749) (lf 3195139)) (node (lf 46732801122309) (lf 117111478853765) (lf 9445746397716005126304) (lf 3293515)) (node (lf 51131384569877) (lf 6376005711) (lf 68727060930661) (lf 3187075)) (node (lf 126455515512999) (lf 52232641372183) (lf 8389599349) (lf 131951999451166))) (node (node (lf 84122371432581) (lf 12685107355) (lf 121510330736797) (lf 3162395)) (node (lf 117110136283269) (lf 127007486189767) (lf 129757943210180) (lf 3539287)) (node (lf 8191075032088930599054) (lf 53331750412361) (lf 139104127590573) (lf 83572547584016)) (node (lf 3288703013) (lf 66526426882121) (lf 2039929) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 123709622493337) (lf 140754468831420)) (node (lf 44533509398543) (lf 139100905906333) (lf 69825364418591) (lf 3227955)) (node (lf 963857191810515078) (lf 8560262142083443769540) (lf 62129454243881) (lf 3408231)) (node (lf 88521357598865) (lf 123709085524113) (lf 62129856946257) (lf 125354526933016))) (node (node (node (lf 1543577607) (lf 136353804124246) (lf 1543577607) (lf 1543577607)) (lf 132503030849705) (lf 53332555817045) (lf 141304358969585)) (node (lf 84672462880915) (lf 1441185969645944864) (lf 12986944728738332016672) (lf 3227973)) (node (lf 50029859676187) (lf 7315628109) (lf 136905372803301) (lf 3482023)) (node (lf 125906229469349) (lf 102762974726246480931749908) (lf 9445818464107209818288) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 139653412798566) (lf 13356032135) (lf 13356032135)) (lf 103366241058964) (lf 105181121517887267174711324) (lf 3326211)) (node (lf 117108257235091) (lf 954875284611965060) (lf 194620404039779) (lf 3211601)) (node (lf 121508719763613) (lf 7449862223) (lf 68727060930605) (lf 3416479)) (node (lf 128104447385737) (lf 12617996333166656798742) (lf 8389566565) (lf 98967321215016))) (node (node (lf 92919001391241) (lf 8389107771) (lf 9298167940976408625308) (lf 3326235)) (node (lf 1237015) (lf 118211393151111) (lf 1062977070777794724) (lf 3211615)) (node (lf 1318945) (lf 62127843418185) (lf 1957999) (lf 1179664)) (node (lf 7315234853) (lf 53332287332377) (lf 8523849851) (lf 131953475846196)))) (node (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (lf 12819226767) (lf 136904298930377) (lf 2089087)) (node (lf 7674638247921714299016) (lf 8523341883) (lf 123710025195679) (lf 3424565)) (node (lf 1677910025) (lf 8560262142083443769480) (lf 62129454227529) (lf 3260777)) (node (lf 123705863938201) (lf 8855446076609906966672) (lf 13577312605488510992432) (lf 138548666662936))) (node (node (node (lf 4764852231) (lf 131956428636256) (lf 4764852231) (lf 4764852231)) (lf 3959857203) (lf 51133398294557) (lf 141304224751841)) (node (lf 46731190509587) (lf 55531042054213) (lf 123710025113761) (lf 3408201)) (node (lf 102815008792731) (lf 14832771277) (lf 136904835899561) (lf 3252619)) (node (lf 1026915284316102788) (lf 121510330671253) (lf 958563) (lf 98966650126366))) (node (node (node (lf 40133852209157) (lf 139654620758136) (lf 40133852209157) (lf 40133852209157)) (lf 8120606745) (lf 139103053766869) (lf 3514795)) (node (lf 86321931657349) (lf 47834058006599) (lf 107598678076773038304280644) (lf 3424597)) (node (lf 1302559) (lf 16040730831) (lf 13429788193594314162220) (lf 3539325)) (node (lf 1044931881915957384) (lf 1777753) (lf 7852564533) (lf 123156577386536))) (node (node (lf 15944059559941) (lf 8389107765) (lf 53332690034719) (lf 3522847)) (node (lf 47830836371475) (lf 1646665) (lf 61029808365639) (lf 3440993)) (node (lf 6509830175) (lf 62127843385361) (lf 69826572574799) (lf 126453501706256)) (node (lf 12684992677) (lf 66526426767385) (lf 8523833403) (lf 1736788)))) (node (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 7583703087) (lf 9150593986187843240136) (lf 1720444884832075838)) (node (lf 1204243) (lf 140200551866527) (lf 140202833862815) (lf 3350935)) (node (lf 119307280490633) (lf 1794253) (lf 66528037642313) (lf 3244399)) (node (lf 1008894837821505680) (lf 6107619411) (lf 132507057856721) (lf 98966515908636))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 4094074901) (lf 53332555767837) (lf 1157564759124345056)) (node (lf 46732801155093) (lf 11953940561512800755716) (lf 141302345375905) (lf 3162443)) (node (lf 837756402579759250) (lf 13758931085) (lf 132506789159081) (lf 3449251)) (node (lf 1324083581899038726) (lf 120960574849172) (lf 1007667) (lf 117658348077086))) (node (node (lf 110510650499207) (lf 4228358203) (lf 123709890928797) (lf 3326229)) (node (lf 117108257235077) (lf 56630687948871) (lf 107598678076773038304034852) (lf 3408215)) (node (lf 88521357615255) (lf 14966972559) (lf 132507057823917) (lf 3441023)) (node (lf 1433773) (lf 48934106603545) (lf 2040023) (lf 139649252048936))) (node (node (lf 112710479126669) (lf 68723570810925) (lf 69825498701903) (lf 3309863)) (node (lf 87421443301523) (lf 99135754527527676485877828) (lf 13208364209916567142438) (lf 3539297)) (node (lf 53328528777233) (lf 132505178595529) (lf 13503521126143398363182) (lf 85772107743256)) (node (lf 15906349229) (lf 119311441764505) (lf 14020088513050675347516) (lf 1884262))))) (node (node (node (node (node (lf 141838207991812) (lf 116561655005256) (lf 141838207991812) (lf 141838207991812)) (lf 7449600047) (lf 136903762043033) (lf 141304224522429)) (node (lf 113809185431687) (lf 103915996946589) (lf 69825364451359) (lf 3309867)) (node (lf 118208171532435) (lf 114912455614661) (lf 57731273498697) (lf 3457381)) (node (lf 88521357631641) (lf 132506252353741) (lf 1144046262788341934) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 7583703057) (lf 14832853147) (lf 141304359002361)) (node (lf 10134659219) (lf 516145) (lf 12986944728738600517712) (lf 3522881)) (node (lf 972865490711134344) (lf 7315529805) (lf 132506789404841) (lf 3408241)) (node (lf 99517413531813) (lf 102762089264516544363790356) (lf 9445818464107210014928) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 12617949332) (lf 51132995575837) (lf 3227907)) (node (lf 83417800140907063963435012) (lf 125907571875973) (lf 9445746397715736690848) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 7449747535) (lf 62129722662989) (lf 3219847)) (node (lf 126455515504774) (lf 12617996333166656897094) (lf 8121131109) (lf 136350046027806))) (node (node (lf 92919001325701) (lf 1548349) (lf 139103053717661) (lf 3244315)) (node (lf 6641530511650192507012) (lf 113812943986823) (lf 129757943210148) (lf 3391835)) (node (lf 8191210140627843104918) (lf 62127843434569) (lf 1080994217999302828) (lf 85771570872336)) (node (lf 3288702989) (lf 48934106505241) (lf 1693419988130267224) (lf 123157382692916)))) (node (node (node (node (lf 9798992004) (lf 126457259802696) (lf 9798992004) (lf 9798992004)) (lf 11879702671) (lf 136903762026697) (lf 140754468700348)) (node (lf 114910844690577) (lf 851282596235411612) (lf 105785658228184424664121374) (lf 3309875)) (node (lf 1253401) (lf 7969930299079227113608) (lf 66527500755017) (lf 3424615)) (node (lf 123705863954585) (lf 132505178546321) (lf 62129856946225) (lf 126454038577176))) (node (node (node (lf 2617319431) (lf 139652339056726) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 68725987057755) (lf 141304358969569)) (node (lf 1220629) (lf 1613893) (lf 12986944727638820388896) (lf 3211591)) (node (lf 10404368998033204142098) (lf 7315496973) (lf 132506789388489) (lf 3359091)) (node (lf 125905424130181) (lf 102762974726248130400518164) (lf 9445818464106941382832) (lf 136349911810076))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434217) (lf 123709890978005) (lf 3350935)) (node (lf 99516339626131) (lf 1026932878649892996) (lf 1876069) (lf 3293521)) (node (lf 8117288054694580748428) (lf 7449731087) (lf 68726792429645) (lf 3441021)) (node (lf 792726454291169416) (lf 12617996332616565440534) (lf 8389566549) (lf 1376296))) (node (node (lf 110511187435657) (lf 68723570860085) (lf 1826911) (lf 3522845)) (node (lf 47830433718291) (lf 963883583378350214) (lf 1892455) (lf 3318163)) (node (lf 2214846493) (lf 62128917192781) (lf 69826572574823) (lf 109960827043856)) (node (lf 7315365933) (lf 66526426865737) (lf 8389615707) (lf 136351522422836)))) (node (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 123709622395033) (lf 69827243663455)) (node (lf 7674638256168252850316) (lf 8523341871) (lf 123710025162959) (lf 3473717)) (node (lf 18143619751945) (lf 8560262142083443753096) (lf 62129454227497) (lf 3178861)) (node (lf 123705863938193) (lf 5839167571) (lf 13577312605488242360368) (lf 139648178307096))) (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 1378133375302656018) (lf 68725718605853) (lf 141304224686305)) (node (lf 46732801122323) (lf 46734143692805) (lf 141302345490593) (lf 3424585)) (node (lf 120407194837147) (lf 15906513101) (lf 128108474212521) (lf 3375481)) (node (lf 1026919682631049348) (lf 120960776315076) (lf 958547) (lf 1294366))) (node (node (node (lf 40133852274697) (lf 139654889193596) (lf 40133852274697) (lf 40133852274697)) (lf 335897) (lf 121510733455517) (lf 3383707)) (node (lf 99516339658901) (lf 56630151028807) (lf 107598678076773038304280612) (lf 3473749)) (node (lf 86441664369572614550798358) (lf 14966972615) (lf 13429788191944442740780) (lf 3359103)) (node (lf 1044931881915941000) (lf 53332287348821) (lf 7852433461) (lf 126455112319016))) (node (node (lf 42333143965709) (lf 4094009373) (lf 53332690001999) (lf 3227941)) (node (lf 47830836371463) (lf 44535120453701) (lf 13208364209916567371846) (lf 3473761)) (node (lf 2214830105) (lf 62128917192721) (lf 69826572574767) (lf 131951059927056)) (node (lf 11611185293) (lf 123709622509781) (lf 2072701) (lf 1753174)))) (node (node (node (node (lf 13221568645) (lf 131955623329876) (lf 13221568645) (lf 13221568645)) (lf 3288702993) (lf 8265118743802991411352) (lf 1720444884831944766)) (node (lf 1543675923) (lf 140200551768223) (lf 122610245099679) (lf 3375425)) (node (lf 720660063086346376) (lf 1794255) (lf 108807751488355205487820840) (lf 3260783)) (node (lf 1351717) (lf 5839151123) (lf 141303419347121) (lf 1277980))) (node (node (node (lf 11208302727) (lf 131956697071716) (lf 11208302727) (lf 11208302727)) (lf 3557072917) (lf 68725987057741) (lf 1157564758855909600)) (node (lf 29139004465157) (lf 117111747322053) (lf 9445746397716005191888) (lf 3195211)) (node (lf 981886983952629915) (lf 15906611405) (lf 136904835670185) (lf 3473785)) (node (lf 96218610196615) (lf 990910679573102740) (lf 811091) (lf 123155906297886))) (node (node (lf 92919001325703) (lf 4228341811) (lf 139103322218701) (lf 3211543)) (node (lf 117110136316053) (lf 56630687883271) (lf 130307766132933) (lf 3424599)) (node (lf 88521357615247) (lf 16040714383) (lf 139104396091597) (lf 3473791)) (node (lf 1532077) (lf 53332287348809) (lf 2089191) (lf 1474612))) (node (node (lf 95118293049477) (lf 68723570810909) (lf 53332689936415) (lf 3326247)) (node (lf 118207768879251) (lf 99135164195684672269221896) (lf 1071984270166769830) (lf 3309923)) (node (lf 6509830173) (lf 132506252353743) (lf 13503584177088541343790) (lf 86871619387416)) (node (lf 1433647) (lf 123709622509769) (lf 14020088513050675216444) (lf 1966192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201a42cc2590f9d 0xf1a42dc3f307d6 0x1fe242ec2d907be 0xf1a42fc7f707c2) (w 0x1ffa430c2dd08ee 0x3a431c7fd0a12 0x219e02d886580ca 0x38607081ab0499)) (q (w 0xf22434c5ed0c3d 0x16ec30f486b872e 0x21be295831090db 0x21c60308069001d) (w 0x1c9c439c74d0e05 0x21de3ac86da90eb 0x1d343a548798d66 0x17ec43ec6f310f7))) (q (q (w 0x153c21f887f8952 0x220e2b7861c9103 0xc8404180870129 0x156401282ce810f) (w 0x221630583b70772 0x5260a480a90279 0x221e1cb83d90751 0x222606580db001d)) (q (w 0x1d24445c7590ead 0x17fc447c61f111b 0x3a448c5ed091a 0xf4a449c0fd0202) (w 0xeea44ac49705c6 0x22660728897858a 0x49a44dc87b0e4d 0x132c27b489d831e)))) (q (q (q (w 0x104c20d8806913f 0x204c20888209143 0x103c3c348a19142 0x228645087930f0a) (w 0x228e20d84191015 0x228c41b84171025 0x1e1420a878a906f 0x1cda451c8370f26)) (q (w 0xee2452c7570eb2 0x14fc2f548a781be 0x1f343f886351153 0x1fbe3f787e10fce) (w 0x1fc636d87590da1 0x1afa455c74d0d41 0x1d6437848ad8e8e 0x12b4458c757115f))) (q (q (w 0x22d63f883aa9167 0x1cbe32b872f0b85 0x183a45bc3e10959 0x13a45cc62b0512) (w 0x1cb437048bb85d6 0x22a43f948bd8e22 0x16fc26c48bf9002 0x22fe45f87ce9183)) (q (w 0x1bcc461c74d0da5 0x231e2ac84e4918b 0xf1c457c8af0db5 0x1be637d86f89193) (w 0x232e15684ad0d4a 0x186a466c73d0da9 0xafc1db48cf8b76 0x234e17583d291a3))))) (q (q (q (q (w 0x183a46ac7590d3d 0x1d643a448d78c56 0x236e32f80f891b3 0x1e8a46ec5390bd5) (w 0xefa3cec79d01be 0x61c0b248df857e 0x1e8420b87a682cb 0x10ac2a1861091c3)) (q (w 0x201c06f87e091c7 0x239e3ac872491cb 0x23a63ef80df0fe9 0x1b12475c5b909b1) (w 0x76c18c86870dde 0x204c2ee880891db 0x23c6175800e91df 0xe9e1d385b7075d))) (q (q (w 0xebe0ed864f0d11 0x183a344c04d03a5 0x1cd433048f38516 0x35c06c87e28cc3) (w 0x119c1dc479d8f3a 0xc4c19983148fc7 0x198e32786628667 0x184a349c74d0d25)) (q (w 0x1cb436b48f58abe 0x13641d588f78e0e 0x23ee46284ae91f3 0x38c47ec28b048d) (w 0x235646a875691ff 0x183a480c6fb0db1 0x61c3df4903896e 0x1cf439d47bf832a)))) (q (q (q (w 0x241e4618738920b 0x1c2a484c49111a5 0x17cc30f490b8eb2 0x243e22f84be921b) (w 0x1d5a343c68703b5 0x244630e88e791ce 0x244e29581c303a9 0xc8248ac46111e5)) (q (w 0xd5c21289178672 0x179a212c4c70992 0x3fc0074919920e 0x1cf43a7491b820a) (w 0x247e22185fe923b 0x4a2455c8ab0e95 0xcec2b4492181aa 0x249616184e89247))) (q (q (w 0x15f418c88ad0e35 0x249e39e86de915b 0x24ae1e389298eba 0x1bd4496c73d0d6d) (w 0x12b4498c303125f 0x24d639a86469267 0x15a249bc0070d06 0x24e627284e903f2)) (q (w 0x15a40f981f903ad 0xa0c14481e29277 0x1c49a86c0927b 0x150c2fe49358632) (w 0x19443a585fe927f 0x250e43e85fe9283 0x1cd43604945895e 0x25262dc84d6928f)))))) (q (q (q (q (q (w 0x1ad24a5c479078d 0x139a4a6c6d30e9a 0xa340f1494f8ac6 0x22c430f4285850a) (w 0xa6424084ad051b 0x1936327864c92a3 0x13a40f9859f1245 0x193e0d684e703ae)) (q (w 0x1c0c1d285bf09a9 0x129a381c6510da6 0x1392491c7610df2 0x21dc3a44953855e) (w 0x1b8e37d86e292ab 0x21a24abc0cf048d 0x1d7425485ff054a 0x195c32986f10e92))) (q (q (w 0xe5c1e386db0dbe 0xa9621d85cf0bda 0x12a232bc5ed0bf5 0x15143ff48c99192) (w 0xe5c1e349598ff6 0x250e4a184a892b7 0x7ce2d781f30b4d 0x15aa4aec8af0951)) (q (w 0x1aea0f9c5a703e6 0xddc25646bb8df6 0x257e12887de8df7 0x1d3a4b0c2b50749) (w 0x17ec1d38963919a 0x139c2748543055e 0x16ec1d449658b9e 0x19543a786d90bfe)))) (q (q (q (w 0x195634a86990ca6 0x191e3248647000d 0xea2324c5cf0ca9 0x252a329c6530daa) (w 0x19561cb83a90fe2 0x15aa34ac3630b4d 0x16a62d485af066e 0x1fa2152c4790549)) (q (w 0x1c8a36ac7e1056a 0xad43f946d9875e 0xcac2fd47238ff6 0x25a60e081e292cf) (w 0x76a49bc93703b5 0x258c1d446838d06 0x13524b6c5fb12d7 0x1b0418c496f8b72))) (q (q (w 0xa1c14081e28d83 0xe942dd85fe850f 0x194632886d30e96 0x1bdc395c72d0e55) (w 0x1d2e25785990def 0x9324b8c2570fa1 0x16fc26c8973833e 0x189c316885092eb)) (q (w 0x215c319885292ef 0x4dc214497792ee 0x21cc35a44a18942 0x25ee0fa824692f3) (w 0xeaa35cc72d0d71 0x95c3e7497d929a 0x26062de861e92ff 0x19063218641000d))))) (q (q (q (q (w 0x190e23c895d1295 0x1e7a4aec3971295 0xa5436c4983887a 0x186c30f82070afa) (w 0x26161b183168db3 0x19924c3c2cb09d1 0x22bc25646658e8a 0x11e43ee4989879a)) (q (w 0x10f432147d38fa6 0x263631985ae9317 0x48a4c7c41b0bd5 0xa6430f4991830e) (w 0x26562a285fa9327 0x47a4cbc8af094d 0xf1a4ccc0ed00a2 0x1cc094499b924e))) (q (q (w 0xf2a4cfc41b133b 0x89c15649a181da 0x26962dd83c69347 0x269e30d88e70b29) (w 0xe924d4c4190bd5 0x26ae15a860512c6 0x267a4d6c7590e01 0x12344c949af830e)) (q (w 0x221c4b185fe9327 0x174413f80c30892 0x24464888594910f 0x188e27b85b90c45) (w 0x26c61e585bf09ed 0x9124d9c0b90f3d 0x13862f5860d09c2 0x2624dac48d0f6d)))) (q (q (q (w 0x15bc30d49b78112 0x26ee22483a89373 0x4ae095812d11d9 0x239e30d88e70b2d) (w 0x1c124dec73d0eb9 0x13742fe89bf923a 0x21ac3f883a89383 0x271615784ea9387)) (q (w 0x1c2a4e3c5d30755 0x151427c85fd11b2 0x25ac2ff470b8996 0x17b44b5c44911b3) (w 0x173438549c98b9e 0x2e605c89c88e17 0x23b24e5c74d0e19 0xc024e6c5790af6))) (q (q (w 0x1cf4394487990f2 0x13dc2df83ce8e53 0xfc09349cf85b2 0x17b42b7870a93a3) (w 0x4a400e82488e17 0x63c44989d381b6 0x275e43a859493ab 0x180a4ecc5b909ed)) (q (w 0xae42a783ad12c6 0x1cf438246038b9a 0x23de47b84d48e0b 0x239a4dec9bd0e1d) (w 0x1cb438848e78bda 0x1b4e4e586d28e23 0x272e1bf8497098d 0x17f24edc0691241))))))) (q (q (q (q (q (q (w 0x15144e049dd8a8a 0x1cb438349c1856a 0x49c00d81228e0f 0x277e06b824c8e5b) (w 0x49c09180cb10cd 0x1ca435b48678332 0x17fc48e873a8d6f 0x1ca62e285ed0bce)) (q (w 0x179a39dc8770e6d 0x1cec1e448a5914a 0x24761ed83970bce 0xea24f0c8a510d1) (w 0x208a483c5e7120e 0x20724f1c5c50b92 0x20424f2c81f0ade 0x1b6a4f3c82b05b2))) (q (q (w 0xf2c26c89ad935a 0x27a626582d9056a 0xc124f5c0df0775 0x193400349ed86ea) (w 0x27be24883d28c9b 0x22424f8c08902d1 0x78414848918532 0x27ce0d882488523)) (q (w 0xeac1d2814302ad 0x1d6439e86d10ce6 0xad41e486db0dbe 0x19ce2e9839707b2) (w 0x188236dc45b0771 0x23562b782ad11aa 0x1ade2cb86b70605 0x13e24fac3750ade)))) (q (q (q (w 0x24644dd49f78996 0x27e62e4839707b6 0x20024bdc97b0491 0x2408649fb84b2) (w 0x1b8c1e7410d8016 0x1fd431083970ec2 0x1fcc4f5856f05b2 0x14b429984e30ffe)) (q (w 0x27f6124897b036a 0x1fca4ffc22511a9 0x14b429c87fb0ce6 0x7e422f85668ce7) (w 0x914306860f09c2 0x138413d880289c3 0x1ffc4ff84e184ce 0x23a43cf816f0ce6))) (q (q (w 0xa6408689fd01ae 0x1ff44ea87b7091a 0x72407687f7100a 0x17642ee85eb0472) (w 0x1ffa339c9fb0bb6 0x14b4246829911aa 0x7413381b50f6e 0x91c4bd816d031e)) (q (w 0x27f609181250492 0xf6402c897d0601 0x1fcc39185d305b2 0x140429685390ff6) (w 0xa6446a497d872e 0xdd435b49ff891a 0x21c43f982d907b2 0x27fc3db889d00a2))))) (q (q (q (q (w 0x25f43ff856f09c2 0x32c474879f02f6 0x88c4fe80af01ae 0x20143fe88670eda) (w 0x17642ed86730fee 0x27ec2f585dd0a02 0x1652111c2390392 0x99c4b944e18ade)) (q (w 0x11242e788908ce7 0x273c3f946b784f6 0x1db42b7850d00de 0x5b40b887fd0252) (w 0x91c13382ad0bb6 0x219e14c848d044a 0x23a44b9c6b70f3d 0x1b7c387886701ae))) (q (q (w 0x1d743ac873d0d3e 0x27543db89930eae 0x17b431c87ff0472 0x18bc40286351006) (w 0x1b7e076822313f6 0x17342fe88ab0559 0x1fec4ac816d04ce 0x1d5e4f989d3048e)) (q (w 0x1d5a433c4bb0251 0x246c44487b70532 0x1b7c3fb81050206 0x201431a88030bda) (w 0x18e43ff82250c5e 0x1a9a36fc22313f6 0x1d8c15686a78d52 0xa644c9827b0eaf)))) (q (q (q (w 0x63c0ca87b70f3e 0x2722444c5ed02da 0xe5c13d87f307b2 0x32c474879f10e2) (w 0x48c09380af01ae 0x1fda438c2391112 0x1b7c43888898bba 0x201440187ff044a)) (q (w 0x27ec31786350c72 0xdd42cc42238446 0xb6426584fa8dbf 0x264c49483c890e3) (w 0x17fa455c5ed091a 0x10644fd497d8bda 0xe5c05c42238446 0x27062e789c08173))) (q (q (w 0x13f44e4c9bd0c41 0x1c3a4e7c2d90ade 0x95c3c1470f8e7a 0x2472111c2230e7b) (w 0x17144f0491d8b92 0x175c06189ba93a7 0x270e1cb89c293ab 0x4a44f0c01f0775)) (q (w 0xb641e349fd81ba 0x1d74246899a9403 0x19d635486749337 0x88e12782230fbd) (w 0x264a501c41511b9 0x9ec3cf4a058bda 0x9ec3d54a079006 0x251c3564a099096)))))) (q (q (q (q (q (w 0x229a356c2bd0632 0x210a4a3c40d08b6 0x2252505c815056a 0xff44f5489587fe) (w 0x280e31c8a02941b 0x2572489c0631225 0x141c438495d87ae 0x26ee2e789ba90e3)) (q (w 0x19523f7c8370fdd 0xf7405c465587ae 0x1c2e281870a8173 0x2202301c4450c05) (w 0xf5c15248378b9a 0x22062e7896c854b 0x273a4b6c5151381 0x142c4fa49c18a16))) (q (q (w 0x192e3258006939f 0x76a003c645000d 0x1a140ed46458d02 0x1a06346823683b7) (w 0x98211bc68f046d 0x1af418c42618d36 0x1a3635f83188d0b 0xc62347c6c30631)) (q (w 0x1b1c18c469b8d8a 0xcc636483308633 0x1332211c6e70845 0x1cc42e144cd8dfe) (w 0x170e39985c28d7b 0xcc2338c7590ce1 0x1d3421143318e9a 0x1af63a686bc8847)))) (q (q (q (w 0x982337c6a90cdd 0x1d1434242618d52 0x1e3a380068d0b 0x1a32322c7470c89) (w 0x1cd433b468d8e8e 0x19ee39a867a8cef 0x1a02354c7350d61 0x1c8438f46818e6a)) (q (w 0x1afe39087148d63 0x1a3a0edc72103b5 0x1bbc335468f8e42 0x1b0e37786ce8cd7) (w 0x1a6a325c6ef0c95 0x1a74336469b8dde 0x19fe34e867e8cdb 0x221232ec69d0cb9))) (q (q (w 0x5d44a8469d863a 0x193e29a864e8d8b 0x27a2043c009010d 0x150c27546c78a0e) (w 0x740da44eb8c0a 0xc5a00ec24912f6 0x1b26297838b058e 0x922367c5cd13b9)) (q (w 0x7f430746e7835a 0x7c40db46ef8ace 0x70c295891303a6 0x89c2a286de8a57) (w 0xe2c29e83148dbf 0x17242e3881a8dff 0x7a419588ec8e2b 0x1f7a38fc4d709b2))))) (q (q (q (q (w 0xb6c323472184a6 0x1cc61e483cd073e 0x1cce42282b5102d 0x1ffa39ac2991009) (w 0x20323a2c7fb0a26 0x1fca3a3c5130a3a 0x182a3a6c7fb0a32 0x171c42146ef8dde)) (q (w 0xdfc25f47598b8a 0x171c2e587e8910b 0x135c2dc85fa8b97 0x1fa62e6887310f6) (w 0xe6e1cd83991269 0xe9c1d280af12e9 0x7e42b349138ba6 0x230c439891292a3))) (q (q (w 0x91419f89509227 0x24324a8c60d0c1e 0xdbc18c490d88e6 0x238c2cc497586d2) (w 0x11d425448e3895e 0x4cc08380ac88eb 0x1c642ab4107819e 0x22c425445578d36)) (q (w 0x27a621683a493bb 0x10b4239c4730951 0x283e216847493eb 0x230c445886d0751) (w 0x284625486f30de2 0x20a239c43108e5 0xb9c1874a13867a 0x285e07183b8942b)))) (q (q (q (w 0x186a50cc46311a1 0x15bc27b4a1b8ebe 0xdbc2574a1d8996 0xa6e14d861e943f) (w 0x1352084c10911a5 0x17b436748d38a8a 0x288e2f885fe9443 0x155634287170aa9)) (q (w 0x1a14365471783d2 0x1a0434146cb86f2 0x84c49e425f84be 0x289626586bc8d03) (w 0x17ea513c26d1445 0x28a62a7832312de 0x13da515c03909f5 0x28be1a48a2d869a))) (q (q (w 0x135201bc0371455 0xcb438b4a2b8996 0xa542fa861e8e2f 0x28ce19684d49463) (w 0xc4251ac4cb006d 0x25bc2fe4a37871e 0x28ee38e857c9473 0x183a51ec5f50c39)) (q (w 0xd8c18a4a3f8c52 0x290e13c89369483 0x24be256892f0609 0xe92498c931095d) (w 0x26fc26a4a458732 0x29261748314948f 0x292e1be83850641 0xee41dd8339059d)))))))) (q (q (q (q (q (q (q (w 0x2e00580d3149b 0x250a4eec9dd10d1 0x245c1dd4a4f8bda 0xe644f449178772) (w 0x29462a2859893d3 0x200a529c43b0951 0x99c3284a558876 0x15143814a579226)) (q (w 0xc8252cc5d30876 0x1bdc2554a5b85c6 0x297e2f785fa94bb 0xc4a4c2c2af1309) (w 0xc52530c33305a2 0xc3202ec05d071e 0xc32531c315003e 0x23141d44a6585a2))) (q (q (w 0x1e7a533c4a9118b 0x29a6215843d11e6 0x22c625488b10c35 0x25a535c5ed0c35) (w 0x91a04bc22f0112 0x29b6071822f850e 0x135216bc2d71459 0x29be2e682b30a9e)) (q (w 0x12b2538c33b059d 0x24041d24a2f945e 0xd0c27b4a738e12 0x15fa517ca2f068e) (w 0x173452b4a758e36 0x11fe23f84ac94af 0x179a53bc1b903a9 0x29e625486f5120a)))) (q (q (q (w 0x11a6236831d08d1 0x23f2236c6f90e81 0x10441dd4a7b81ae 0x103c46e4a7d8586) (w 0x29fe1b984ac91bb 0x269a540c0d7048d 0x24424d3c56f0bda 0x241a488c5450bda)) (q (w 0x4a2483c3db072e 0x240a541c06901b6 0x18dc30544b18962 0x116c1df49038ab2) (w 0x2a1e2ac860a950b 0x179a544c72b0b25 0xb644e74a8b87de 0x21f643e84aa939f))) (q (q (w 0x9d42a28a470c09 0x22bc1e44a478baa 0x1d6a546c4a9115f 0x9fc43485ed1282) (w 0x16ec4a149418886 0x1960328128951f 0x1d2e11383770e95 0x4a407e810110c9)) (q (w 0x49a432c18d0246 0x16c0c68a918202 0x2a562b786209527 0x6d254bc2990902) (w 0x4a254cc02709c6 0xaf254dc123007a 0x6d215ec6410d56 0x17d447646ab92f6))))) (q (q (q (q (w 0x188430f834b0aee 0x2a7643b888b078e 0x2a7e0ba847b0959 0x1fc44b0c5d312c1) (w 0x1cdc2f34aa190ba 0x2a9643b83c89547 0x2a92529c3ed14a5 0x12b436286f10b76)) (q (w 0xa3614684a88d8b 0x13da0f6c1ed0aa9 0x17344694aa5917a 0x25ec54c48d38996) (w 0x2a9e15a88f89533 0x2aa62e984cb0a0e 0x1024555c2c3076d 0xfde1fb83b8955b))) (q (q (w 0x26c643b890b1361 0xeaa557c3630b2d 0x4541e54ab191ee 0x1b5c43b86b90602) (w 0x4561cb83ab0da2 0x2ace265850309ad 0x2ad61db80250771 0x190a490c0671241)) (q (w 0x12a255bc43d02fe 0xf5c23c843d02fe 0x2aee2c186249573 0x2af6312821702d1) (w 0x93255fc40d114d 0xdec2604ac1835a 0x9ec4be4ac3892e 0x2b1e0398124958b)))) (q (q (q (w 0x2992564c2c30775 0x18d448a4a6394c6 0x634036811e94cb 0xee419c83ba9597) (w 0x2b3e0ba84a8959b 0xf4a568c33b0acd 0x156427342ed85da 0x253c16684e895a7)) (q (w 0x135443a859295ab 0x2b5e0c584c290eb 0x1f8a56cc52d0bd5 0x2b6e1fe87e381b2) (w 0x2b76168837d062d 0xc3a084c4990211 0x2b256fc3830582 0xc82056c0ff0196))) (q (q (w 0xbb2484c8951212 0x2b8624b82ed820a 0x2422364c0690d91 0x18408282eb15be) (w 0x2b7e24884289213 0x1892249c4930851 0x128a1aac35306aa 0x17b43974ae3831e)) (q (w 0x89c1ba859695cb 0x15a60fe856895cf 0x2ba631c853b0bd5 0x1d4c575c2750c09) (w 0x2bbe459862095db 0x217200ec0730039 0x1f404d4af188f2 0x7242a0409b8712)))))) (q (q (q (q (q (w 0x150648c83a48713 0x246606f83fd0771 0x1b9a579c5190bcd 0xe2c18b4af58196) (w 0x2be60668ac895ef 0x48a57dc061024d 0x17245454afd832a 0xf2c43b8aa29517)) (q (w 0x8ee11d86bc9547 0x49257fc0df0491 0x2bfa580c01f004a 0x1cc0934b03835a) (w 0x492583c417160b 0xecc274401d803a 0x2c260d682448767 0x752585c2dd12b9))) (q (q (w 0xc02586c1c1045a 0x2c3e43882d90396 0x13dc27d82050379 0x2c4e07182489623) (w 0x2c5621d85ed1161 0x193258bc2510f05 0x194258cc0b7018a 0x114456f46518876)) (q (w 0xdec1c1832095bf 0x143c28e88469637 0x2c7e13181e2963b 0x247a590c3e10951) (w 0x12b248fc5ed04fe 0x23420b9c37302e6 0xd7c2c448d188b2 0xe5c3634217842e)))) (q (q (q (w 0x110c13d894286bf 0x1b1e06d89f28b13 0x27aa498c3711261 0xfe444c49f38826) (w 0x233e46783c89647 0x13e2592c45b1231 0xcec16649c99392 0x2ca60578964964f)) (q (w 0x2cae2f684790c35 0x146452b87391515 0x10542f54b2d856a 0x267620b899c965f) (w 0x48c08f80730839 0x287e21c8a1e9663 0x11324dbc22b136d 0x9c1664b33864a))) (q (q (w 0x157c1c385b0966b 0x26f64de89b88b63 0x2aaa084c3ff0211 0x104457c43f987f2) (w 0x28d62828a349557 0x2a1a561c3ff1585 0x105c3644af98c66 0x2c362938b0c8d93)) (q (w 0x287234ec4550d39 0x145436f4a1d8a06 0x242620289088dbf 0xd7a48fc5d1123d) (w 0x24295435f87b2 0x1c0e2e987028a57 0x28a251cc5cd1471 0x171453c4a298b9a))))) (q (q (q (q (w 0x1b1623c86c494f3 0x452596c3ef1659 0x174c1af411587ce 0x14ae031852a86bf) (w 0x28a2483c5c9120d 0x17444a04a29864a 0xc4c0128a609283 0x10b421c8318966f)) (q (w 0x2cee36988709673 0x1ae43838b0f09b1 0x258436886d71216 0x174c26583d9072e) (w 0x27ac54c8afe967b 0x2cd254cc41301be 0x2be427284e70672 0xf2a59ac52d0ab2))) (q (q (w 0xb641f3839f01de 0x9c27182ce87cf 0x2cfe16c84f689c7 0xa243094b418996) (w 0x102425f45618ac2 0xbc0de46138716 0x179c23684ae805f 0x3bc16e893488db)) (q (w 0x123a5a1c86b078e 0xf2a247c68d0dda 0x151c26a46ed85b2 0x2d162df85b70566) (w 0xaf418c84330749 0x259c1d24b478c9a 0x259e43d88c3088a 0xe942ff80191485)))) (q (q (q (w 0x290e43d88c30752 0x1906320865b018d 0x48a032c0db00c9 0x2bfa5a4c0ff0196) (w 0x20ba355c0df0d56 0x1f2a417c48108f6 0x1ef641787bd08f2 0x1d1c41f85191021)) (q (w 0x20be4a486ce8e8f 0x20424a4c0fd001d 0x155a5a5c37706e6 0x2d362c9859703d2) (w 0x17fa459c8b31371 0x7ec58f4b4f84f2 0x5940a78151042a 0x1341e9416582ce))) (q (q (w 0x1041e941678092 0x12244764215807a 0x15943054b1f8906 0xc9425445658dde) (w 0x17744004b51895a 0x20b457c882696a7 0xabc26d87ff16a6 0x136e2dc85b3076e)) (q (w 0x20b2413c53b1319 0x1e225aac79307fa 0xfee5aa83fb0826 0x10ac1fd84db1005) (w 0x200c41387fe89b7 0x13ec2988a7696ab 0xad417b82fb1082 0x213c3bc83ab00da))))))) (q (q (q (q (q (q (w 0x136c5aa88210f26 0x7941bc857d10ba 0x23b4366871b043e 0x16441a3868d0e2e) (w 0x12a42568b5106c6 0x86c2dc85b30ada 0x2ce425542fb8406 0x8842c88575075e)) (q (w 0x14d441e44db8406 0x176c3fe47178a52 0x1ffa53bca970ef3 0x17ac4018b558c66) (w 0x12aa5acc3d516af 0x2b6c1b587ad0882 0x20ac40f89cd16b7 0x1c7c1ef83e903ca))) (q (q (w 0x211c41f88110af2 0x14d429f879110a2 0x2d64280853b0a52 0x80c17d880114ee) (w 0x240437c86a1055a 0x1a4c43b890b0e0e 0x5d434886970d32 0x2434434862110da)) (q (w 0x187c2fa85b90b66 0x1eb217dc2990902 0x20ac40f844115b6 0x27341ef83e90956) (w 0x1e4442388111696 0x80c322868b0452 0x20a456d87aa8453 0x12ac47683df0882)))) (q (q (q (w 0x136c40e878f101e 0x8a454b85910aea 0x187c2fa890d02ea 0x120414c86210406) (w 0x214454b884a8453 0x23b415984d48b23 0x15d42c78717101e 0x16e42d9890d152e)) (q (w 0x1884101861f0bea 0x14a428084810532 0x51c3d6458f8a7e 0x135456d832d065e) (w 0xfa4159882b103e 0x20fc40889cd07be 0x21cc2c78791108e 0x8a437e86f30cde))) (q (q (w 0x14a429a853f0b22 0x18840ba85010a76 0x16e42d9890d10d2 0xa64240861f0bea) (w 0x1de42b78b588453 0x120443486210452 0x1b43ba42298532 0x1b43b6432d8f1e)) (q (w 0x93c3e78227162e 0x20642038786865f 0x228442e88188c8b 0x1a4659c8a108d17) (w 0x1a2e20984070d15 0x1a4e4118633103d 0x1a2c42e83fb0f0d 0x21dc3488b571142))))) (q (q (q (q (w 0x15e44e68b510de2 0x5d40eb832f0ef2 0x16cc486886910da 0x93c3e7825104a6) (w 0x188410183af0436 0xa64240861f0bea 0x15d42bc8846865f 0x21cc2c787fe8d17)) (q (w 0x1a2c4768b510de6 0x8a4197853b0a52 0x2434310820303ca 0xbec120819f0bea) (w 0x94c128824f0f9e 0x187c2d9898102ea 0x23b2114c2990902 0x21740d0882b16b6))) (q (q (w 0x2044423883f0af6 0x1be434f88770f22 0x1662197c68b0d4a 0x6841b888ed0a8e) (w 0x23542bb8717101e 0x164434589e5065e 0x14ec29485350a7e 0x21a4310886d0a02)) (q (w 0xbec12085f5121a 0x94c128824f0f9e 0x120430f85b31302 0x8a415686a30e56) (w 0x1de2197c1750532 0x104c40f454791aa 0x104c3c1458f8f22 0x1a2e5ab87f50b23)))) (q (q (q (w 0x944434832f0a8e 0x8a414c81750902 0x2c5c20d8722865f 0xbdc4ae469195f2) (w 0x106c20388111056 0x10ac40186910f22 0xf5446584a90756 0x230c34f887704a2)) (q (w 0xab435286f90d42 0x16cc434886d16ae 0x203a203c5470c3e 0x27322a3c8d506e2) (w 0x151c423883f0342 0x1a9437c88cb16a2 0x23544074547855a 0x14fc2a383e91022))) (q (q (w 0x101c29d85290a6a 0x24343108229065e 0x1f3c17d82410bea 0x5d41298251049e) (w 0x120430f85b31302 0x8a612988010532 0xbee3fd85050ff9 0x55c0ac80310c99)) (q (w 0x2ce05f81430166 0xc60ab803102b1 0xcbe58c80bf8262 0x1ba40598b33016e) (w 0xd1c18c86850cda 0x19c425484ad16a2 0x101e35286f90d3e 0x1f3a2a3c2531001)))))) (q (q (q (q (q (w 0x19f40de4691849e 0x27c01b86978c96 0x28401986968d33 0x13cc34c815702b6) (w 0x27c05081568067 0x13ce1a781588143 0x11040a180b30632 0xc64336832e8167)) (q (w 0x1a1409884f28287 0xcbe22686e90cca 0x197c09880fb02ad 0x3ee32380070cce) (w 0xf7c226c5dd1055 0x2d5c29d853f1022 0x21a43488a7707aa 0x13ce2a382990902))) (q (q (w 0x12b45a883470285 0x1b9443b86750de2 0x1c720a1c0b70186 0xd2c16d857d0c8e) (w 0x2ce232fc85d1296 0x1bc425484ad068e 0x30c58c80fb0ce2 0x147a07dc0c5016e)) (q (w 0xc0c17f86bf056a 0x56c098802d0cd2 0x1bd433a892d0062 0xd1c2bc84ad0dfa) (w 0xd1e240834b069e 0xdac15883310de5 0x2ce40f481e716a2 0x19a433681db0d1e)))) (q (q (q (w 0xd8c413880283b7 0xc433886f1095a 0x3ec1a381db0262 0x17942b6886d0cbe) (w 0x2dc06182030436 0x12043108143018a 0x1b2c10f88ec83b7 0x56a0f3c4ad16a2)) (q (w 0x148401b84fb006a 0x15f41d280330572 0x1ac435f868f1672 0xc409886690cda) (w 0x1bc433a88c31216 0x5d40f386fd0de6 0x15e43bc40318406 0x16e42d980fb0062))) (q (q (w 0x31405b80c30bca 0x5d4486861f0bea 0xa64240886d0c42 0x87c04281588063) (w 0x199c34186750262 0x79c32386fd0cb2 0x252c1e4834b0072 0x21b43ff81db0062)) (q (w 0x2dc061820310d2 0x187c2fa8143018a 0x12040ba8621121a 0x2fc32540318532) (w 0x1bf434386750cd6 0x31401884db0442 0x24340ba80c3016e 0x1884101861f0bea))))) (q (q (q (q (w 0x1912018c4810532 0x211a019c5e507f6 0x14ec294853f13ce 0xd61e0894b0d16) (w 0x12a45a880b3065d 0x21dc33a86f10142 0x14ec22640858dca 0x21401a803316ae)) (q (w 0x101c156803114ee 0x5d4128824f0d22 0x2434434862110da 0xa64240861f0bea) (w 0xc627985470452 0xce29f807303ad 0xd63f983df1111 0x75a042c21b0066))) (q (q (w 0xdc403687ff0a76 0x2140b984ad0eda 0x5d424080330fe6 0x3643cf40858436) (w 0x104c5ab89410772 0x183a050c7ff0a76 0x26343198213050a 0x10ec21e88030f3e)) (q (w 0x14ec0ea80a10fea 0xdc43b687ff00da 0xd8c215848102e6 0x17744ae87f68167) (w 0x7740db82c30fea 0xb4c2ed804d038e 0xc5c18a81d5004e 0x1fcc20d853f00e6)))) (q (q (q (w 0x12a425683630166 0x1fda059c4810472 0x1fd405fc5dd07ae 0x71c0ee81b70586) (w 0xc5401385db009a 0x3ee03983d5062e 0xb0c3fd850313ed 0x2843bc856f076e)) (q (w 0x12ac21580bf0fea 0x7540dc80fb06c6 0xd41ea823900e6 0x287417c84d8806b) (w 0x1fec3f985d50996 0x14d429f87ff0ffa 0xd4280853b0a52 0x2c5c042819f0166))) (q (q (w 0x249c3ad88730902 0x1d8437c875d0e1e 0x1a9c34882ad0436 0x5d414c80310ec6) (w 0x16aa018c2531002 0x272201ac1f903e2 0x216265856f0a06 0x6f2050c5d91009)) (q (w 0x299a059c6830cf6 0x49a05fc471085a 0x132c55340fb80be 0x5ce2ed884c8287) (w 0xb5417e41db8bb2 0xdc435641e986ca 0x80e2a788ec83e3 0x2082109c3e5078d))))))))) (q (q (q (q (q (q (q (q (w 0x26aa114c3f507e2 0x25a427f42f98b9a 0x186c1a28592865f 0x1cac39b888b0aea) (w 0xb5410943318e7e 0x1c46d43478912 0xfc604f8640869f 0xfd623b84710d81)) (q (w 0xefa1fdc2b11269 0x101e16280dd0822 0x3c624680f10791 0xb82020c04105dd) (w 0x4a2177c6c10d52 0x11b2226c127014e 0x17b444144ab86ee 0x13ce2b7891089b7))) (q (q (w 0x2cba27fc54d11d9 0xb6417e451f8a66 0x14a611187ce8a43 0x3a2a3c04913a1) (w 0xbca054c0250152 0x7bc26b457d8096 0x140c27941eb83d6 0x135e037831483df)) (q (w 0x135a279c27911d9 0x10cc2fd44d7880a 0x13417846458bde 0x197e2b988ec8cb3) (w 0x17f2332c5111679 0x242c59f46678bda 0x12b445986f10b72 0x11e42b783710a16)))) (q (q (q (w 0x2c44325867c8cd7 0x1a0e21789cc8ce3 0x1c3c42e85bf167d 0x11e4595875d124e) (w 0xf7c23c84a68d17 0xa8c441469786e2 0x1c943af86cf0b2a 0x1c34485871110f6)) (q (w 0xa8e2f6856f0a8a 0x1a9626a897905f9 0x2582335c3df0cd5 0x1ac62fd86a992c6) (w 0x287235fc92b1371 0x1c3c59f46cb8546 0x26e435f875d0b7e 0xbc2374c2d90ade))) (q (q (w 0x10cc5224047808e 0x136238bc2b50e1f 0x28cc257471d802e 0x28f2159c36b0566) (w 0x15d42cb471f852a 0x3bc079864c8aeb 0x1dd62f689b88ebf 0x1a1e14b82950d0d)) (q (w 0x259a40cc9d91105 0x35c598481d872e 0x209e2dc84f89047 0xc3a415c56f1372) (w 0x129a465c2af06c6 0xad446048db86e2 0x243621a868c9183 0xe92488c03907e1))))) (q (q (q (q (w 0x28b215cc2b91466 0x191c3608b4305ba 0x24ae4858877072e 0x112e34786eb0895) (w 0x2c841a1842d0d81 0xe5c45b83c716a2 0x17c42fe46eb87b6 0x257632582369283)) (q (w 0x12242f6881d0631 0xe2c18649638906 0x25024b3c4170a4a 0xb5449a494184da) (w 0xc07c4969856e 0xca459c86ad0cc6 0x111c49a4003885a 0x245249ac0c1086a))) (q (q (w 0x24563fc879f0c56 0x164a4bcc29f13e1 0xc624c0c3430696 0x17d414d49ab8562) (w 0xd2c2f983188537 0x112a4e4c6210c3e 0x187c31085f30696 0x17d412e861e93a3)) (q (w 0xb6434d84cc84bb 0x10cc36049e585aa 0x11843d046c1888a 0x259c3f549f19016) (w 0xabc3f387ed0daa 0x1fae4d583a48dab 0xe941e380191221 0x1ce439b88c310ee)))) (q (q (q (w 0xe5c2e485e7123a 0xb6c4b447ed87b6 0x63c3cc49118562 0x24d605a893492cf) (w 0xc9619280130609 0x5fc18c8323095d 0xc8e00c86410c9a 0xd3a4d5c1c910b1)) (q (w 0x2b942474a2d813e 0x28c1a482ef13ca 0x21dc51686410796 0x1bb404f80c68c83) (w 0x6418c86ad0cba 0x28ce07686ec93cb 0xf6c5a7881d11d9 0x28f62e4887b144e))) (q (q (w 0x19ce3f486730c09 0xeaa3f4c0d70491 0xe0c2b34a45926a 0x22e425f860b0716) (w 0x29de20b88b98c56 0x257433e81d90379 0x227c27c82df0c96 0x132c485872f0996)) (q (w 0x1ce443d867283b3 0x1bb227cc5450bce 0x14f457b464b8fe2 0xb4c4d0467380e6) (w 0x105c03986ff024a 0x11b450f81f08fe3 0x17242f387410df2 0x6b429884e883e3)))))) (q (q (q (q (q (w 0x6a42ae84ec92bb 0x99c27541a98a62 0x2aea275c1ad049a 0x268649e855d853e) (w 0x177c3fe4a1f848e 0x1f7c05e8782954f 0x2b6e12d87829577 0xf2c5168a35154d)) (q (w 0x1cc29e831105a6 0xf6c1cb87fb0e46 0x25740878019055e 0x2c4251ac2af0f9e) (w 0x1e40144037806e 0x7c257bc1ab15cb 0xd8c51a87ff09f2 0x21dc05789ab08da))) (q (q (w 0xe9400c87371216 0xe5c2f387391186 0x200c48383db0b92 0x1b457b800e946b) (w 0x1e7c3b680fd0202 0x5b40bf81851662 0xf041d087b7146a 0x241c05784a50bca)) (q (w 0x1ce446183a5055e 0xf6c2e483970bce 0x2164238847708f6 0x13ac3fd4a3595b6) (w 0x28d439044eb9006 0x1fc43ff4a35900a 0x13ac26784f90e46 0x2bc4d587cf0ff2)))) (q (q (q (w 0x1cdc43b887b120e 0x1ce446183a5055e 0xf6c2e483970bce 0x2b6c4018a3509d7) (w 0x28d629184e88fe3 0x26723f8c7f10e41 0x2f43f34af7832a 0x94c3c04b2f8f16)) (q (w 0x2bc483478184b6 0x105c03986fe9667 0x2d2e59986e6967b 0x2d5e298855909d9) (w 0x1ff25acca7b0f3d 0x21be16982df10de 0xddc3ff8629143d 0xf2c0768acb0eda))) (q (q (w 0x11b4191836310de 0x1cc5ac817f016a 0x43c11c87b70fe6 0x1be439b8877015e) (w 0x241c1d282af0e82 0x1ce4461839712c2 0x20141ed85c90bce 0x2b6c3f8846f10b2)) (q (w 0xc8e238847708f6 0x1ffc3cf817f03e1 0x1fec560895d0516 0xa2c56041f1855e) (w 0x2162437c83f0f5a 0xe9400c832303e2 0x241c39c80af1186 0xe5c23b84710bce))))) (q (q (q (q (w 0x7c63f883db0b92 0x3b418782d31545 0x267445c81250972 0x2014391841700e6) (w 0xf6c2e483970ff2 0x63c4ce4323855e 0xc8a25cc7990f42 0x7c43f8846f015e)) (q (w 0x7c656d84cf10b2 0x241a339c4170ce5 0x132c26c41f183e2 0x177c0cf87fd0fe3) (w 0x7c42a048b98492 0x7c61ed85c9072e 0x26ac3e78b4b0ff5 0x189410b81688a83))) (q (q (w 0x85e0f185df053a 0x150214ec29f1579 0x1fc00741f183e2 0x54409a813303c6) (w 0xa7410b407f82a6 0x1efc4b387a6842f 0x7c60f88720853b 0xa7e0c3818d0ecd)) (q (w 0xa7c3cc81930ed1 0x2b6c5ac88028a83 0x1da60f8843d0876 0x1efe31489a1147d) (w 0xc0a4b3ca890e7d 0x21dc35d83cb1332 0xd241a287370e82 0x267424787f30bce)))) (q (q (q (w 0x1e7c40180d7088a 0xf6c2e48397122a 0x26ac3e781f10842 0x2b6c3fc87b7031e) (w 0x259c2f343498ed2 0xd3430587ff0a86 0x123c31587bf068a 0xd2422484471006)) (q (w 0xf6c2e487f90f6e 0x7c4210842b08de 0x1da43fc43458ed2 0x3b43768aa68693) (w 0x35c4ce87f3072e 0x1cdc43b89ab0f9e 0xf6c2e481950bce 0xd8c31884c4869b))) (q (q (w 0x1c8c36f83050ffe 0x1db40078af50ff6 0x144033806d00be 0x1aec395834d023e) (w 0x1fcc2f387410e7e 0x1e7c06b8195133a 0x26ac1ed85c90f9e 0xd360d68a34860b)) (q (w 0x11bc21584490609 0xc160f88adb0692 0x67c1af8a770fe5 0x108637382490ff6) (w 0x73c190820d06a9 0x83624981bf066e 0x90c0a4800f097e 0x32c06d81190236))))))) (q (q (q (q (q (q (w 0x132c49a88f88233 0x1fec191819f01ee 0xe5c37382490842 0x1f3c24583db0b92) (w 0x177c3fe89151356 0x46e23781f10856 0x4f4262805f0419 0x36c1218119001e)) (q (w 0xa0c49e811b0196 0x18ac46b81410c16 0x26ac3e78803122a 0x1da40f8842b08de) (w 0xd241a2815515b6 0x105c0924119860a 0x8ac048411b80e6 0x53c0a98163050a))) (q (q (w 0x4643ef407980f2 0x8c40f1409184a6 0xa1403f4119845a 0x1ec09a81e280ff) (w 0x1ee142815302a2 0x28b2048c0911009 0x5fc3f64135818a 0x17241cb83a91642)) (q (w 0x5b4598415187b6 0x2bc37c84a902a7 0xe842f389070e82 0xf6c2e485e50782) (w 0x55648e80ed094a 0x24f408c85830b59 0x182c30683350506 0x94c0a841638abe)))) (q (q (q (w 0x1d0437c87391186 0x5461ed85c90bce 0x7c63cd8a7b0f99 0x22dc106c3770ed9) (w 0x18a40b681930ffe 0x17941e088f31046 0x3b41d087df094a 0x26ac40181f10f3e)) (q (w 0x17242f387410df2 0x10ec215891d07b6 0x2b6c0878151087a 0x20c20f8c2530122) (w 0x1e0a115c7e70dce 0x4cc0b242859366 0xc1649e860e82cb 0x13aa191c5ef0845))) (q (q (w 0x151416e86d50bee 0x25a415e8319099e 0x18142ff832b0bde 0x1fb4060827b0c9a) (w 0x43c1d483a5013e 0xb4c39c887b1186 0x1cdc43b83c70072 0xe5c1ed85c90bce)) (q (w 0xb64553432b923a 0x1f3c08d83458fe6 0x35c3cf43499356 0xd2622480ed0692) (w 0x19c3b98af5001d 0x1fe21aac05f00da 0x1cdc43b83c70692 0xe5c1ed85c90bce))))) (q (q (q (q (w 0x2272195c32b123a 0xcac3ef4349882e 0x1ffc4ae87228657 0x28d43fe4421855e) (w 0x1fcc39182d9035a 0xe941e38447855e 0x1ce439b88c310ee 0xf6c2e483970bce)) (q (w 0xd12245c0ed0236 0xd1616987ff167a 0x247442c8b330915 0xb6451a884a8917) (w 0xabc5058815035a 0x91c1448216891f 0x85e315849d031e 0x7c456d848b0ff1))) (q (q (w 0x16ba144c7df0122 0x22e2245c38b0a7a 0x2a1c36e87fb10e6 0x10841a287ff0426) (w 0x21643f985c9072e 0x111c52242138c56 0x230c43b83c705aa 0x1edc39c873701ee)) (q (w 0x84c2c582170bce 0x46c40189150fe6 0x21641ed85c9072e 0x1fe448e80ed0856) (w 0x2440f8832b0512 0x1cec1e3421395b6 0x83c02782d30bce 0x3c02f81bf039e)))) (q (q (q (w 0x200c46b8243127a 0x3b410980cb01b6 0x17241cb8859123a 0xa243fc842b07b6) (w 0x2440f88adb0656 0xb544888a44809f 0x10d41ed85c9072e 0x94c02787de8123)) (q (w 0x7c65838814809f 0x20120aac43b02a9 0xd0c18c404f809e 0x12b44fa8b510ebe) (w 0x83e23c81110176 0x84e2738267127d 0x85e49a864d0fd5 0xa2602f8101023d))) (q (q (w 0x85a0b2c0fd02c9 0x73a10bc0c1016a 0x6da16ac1bf00be 0xcae0e781d50a62) (w 0x8da1a2c2b707f5 0x195c268872f0146 0x641d186ad144e 0x8de34d85ed0b92)) (q (w 0xfee42188fd0f51 0x1872109c2130499 0x1a1c2a984478aee 0x2d3c51e8657056a) (w 0x21ec1cb83a3046e 0x207434d87191116 0x8de2f685c907b6 0x124e3fc899d0fe5)))))) (q (q (q (q (q (w 0x1276115899d1019 0x140518a2505c1 0x5c3f882e0898b 0x127426280c70002) (w 0xb8608788730dce 0x133c2fe8b0d12b1 0x3843208267050e 0x594007801100ce)) (q (w 0x1edc3cf87fd0512 0xb6c14e810f08de 0x21ec1e582e10dda 0x1a3435785ed10ee) (w 0x123414e84830912 0x406342e188f2 0x1124170809f01f2 0xe5c11b83a50856))) (q (q (w 0x123442c88c30e6e 0x17b440e84890906 0x43c4b186630cba 0x13c2f3873915b6) (w 0x84a000c5c907b6 0x1c8c3fe81ad0a46 0x17241cb82f50dda 0x84e14e849307b6)) (q (w 0xc0c1aa83750841 0x3a11bc051056a 0x8dc25c87b902ca 0x46c08f806700be) (w 0x84c07683c51662 0xeac4fc842b053a 0xe842f68001120e 0x230c2f283970782)))) (q (q (q (w 0x1cdc43b873910f6 0x17242f387410d76 0x123423c846f07b6 0x656d8859009e) (w 0x84e3cf88fd1005 0xb6c1e5802d0601 0x1d0435d873710ee 0x1edc0c78492846f)) (q (w 0x24d411b82db8ff2 0x179c1cb83a30426 0x123423c83db0b92 0x2b6c42c804f0912) (w 0x25741fd42378002 0xbdc30b8b4d10de 0x28c1e5872f091e 0x133432d80c7013e))) (q (q (w 0xad434d868513ca 0x1cdc43b82f50562 0x1224241873f0e56 0x456d810f10b2) (w 0x8dc1d28019055e 0x13c2f387391186 0x124c1ed85c9072e 0x13c2468479053a)) (q (w 0x91a000c85915b6 0xdd43b640a3927a 0xc0c3db84211596 0x24441e580ed005a) (w 0x1cdc43b82f5042e 0x120c24687410d76 0xe9456d88590912 0x179c39c88c3046e))))) (q (q (q (q (w 0xf6c2e48397009e 0x11e416d8001016a 0x216456d804f091a 0x47c51987fc8003) (w 0x3c27480670a46 0x63c14481ad15ea 0xbd43fc87b70e46 0xeac16d82af072e)) (q (w 0x1ce446183970002 0x17242f3873710ee 0x13c246847907b6 0x1e7a000c85915b6) (w 0x24f458440b593f2 0x70c29181d2818f 0x220c14b81bc8387 0x2c442b785b909fa))) (q (q (w 0x1ffc0e187fd05b2 0x6b4015805f16ae 0xbd43918803001e 0x1cdc445890b1356) (w 0xeac15780db0196 0x1ce44618397015e 0x8de2e483db0bce 0x2a4216dc0730691)) (q (w 0x3c0c78073082e 0x8dc3fc87b70fe6 0xca434d867d016a 0x32c06d89070756) (w 0xe5c00080af01ae 0x17242f387391186 0x120c246847907b6 0x2b6c42c804f0912)))) (q (q (q (w 0x203408d88308003 0x1e844708b0485c3 0x1b045214301853a 0x274c07c82970cc2) (w 0x28c439c8a050bda 0xe5c1e380391116 0x17242f3873710ee 0xd26027891d07b6)) (q (w 0xe41a780c10425 0x247404f8349078e 0x1cdc43b8397068e 0x13c1ed85c90bce) (w 0x2742109c001021e 0x85c1d283f1064a 0x264c14c85f3068a 0x222c39c88c30426))) (q (q (w 0xf1c01c87410d76 0xd1c48e809f0692 0x179c39b8877072e 0x43c02783db0b92) (w 0x23ac1aa42138002 0x24bc07c83731326 0x4940b68013002e 0x2cc41f883a30cc6)) (q (w 0x2ae40a88b39083a 0xe8404f8213094a 0x1ce443985e50782 0x3b43a086f91116) (w 0x448e83c70072 0xd1c17a8859021e 0x179c39b8877072e 0x4e02783db0b92)))))))) (q (q (q (q (q (q (q (w 0x47c1448067001d 0x1b9c3e04213831e 0x3b41a7809d0426 0x2444e84213821e) (w 0x84c502829901ea 0x22da048c0390456 0xbdc04884a502a6 0xeac19482b7056a)) (q (w 0xf041d08013120e 0x222c39c88c30bca 0xe5c1e387410df2 0x17242f3873710ee) (w 0x448e80ed07b6 0x19e2009c859009e 0x2d411b879f121a 0x35c39b8877068e))) (q (q (w 0x2bc1d589070652 0x179c39c88c3072e 0x2462e483db009e 0x4a05acab90f3d) (w 0x124a009c8590122 0xd3c0608091853a 0x21dc1cb83c70072 0xf6c2e485e70e6e)) (q (w 0x54e48e809f021e 0x1c72109c6e705c1 0xae418c864d0032 0x17cc310834b0426) (w 0x54c4c982990b72 0x222c39c88731186 0xf1c01c80ed10b2 0x179c39b8877072e)))) (q (q (q (w 0x27c00983db0b92 0x660278001123a 0xab41338ac107f5 0x56426c808d02a7) (w 0xa6409883790b72 0x19b43668a971326 0x2ce434682ef01f2 0x22dc37583430cc2)) (q (w 0xfc41d1816d002e 0x55421c842d1662 0x642528ab902a2 0x17941e083a1013e) (w 0x21cc3a186750d4e 0x28c43a086f90e72 0xf1c01c80ed1116 0x179c39b8877072e))) (q (q (w 0x448e83db0b92 0x4c42c810f009e 0x1fe408d8722802f 0x660768213099e) (w 0x27340f381eb0559 0x23626586210af6 0xa5c30c81bd13ed 0x4c454a808c8263)) (q (w 0xc05284cb0d7a 0x10b4194887301f2 0x15ec0f381528007 0x2a5c14c8621011a) (w 0x198433d82ef0006 0x5b445b86eb0686 0x2ae40aa842d1662 0xeac1948019094a))))) (q (q (q (q (w 0xf041d08017120e 0x1d0c35389ab0bca 0x242c39c88731186 0x222c51887410df2) (w 0xe5c1e3803901da 0x17242f3873710ee 0x13c000891d07b6 0xe0098859021e)) (q (w 0x1edc0c78b070fe5 0x240c40640178ff2 0x49c20b81f113ce 0x1dbc59e87768033) (w 0xd5416980190332 0x9dc156821f0ff2 0xbbc15d8a95139a 0x27241a5816f0c9a))) (q (q (w 0x3d42f9862113a2 0x5c50289930532 0x28c43a186a70782 0xf1c01c80ed1116) (w 0x179c39b8877072e 0x13c48e83db0b92 0xeac05a83290856 0xc05780d7120e)) (q (w 0x1be439c88c30026 0xe5c00088590e82 0xf6c2e4804f0bce 0x23f4142400195b6) (w 0x94c00087de8007 0x30c14e811e8003 0x15dc2ca4013815e 0xb6443c83c6802f)))) (q (q (q (w 0x13e07d800e8033 0x22a2046c0d715ed 0x106409140a5882a 0x1bdc2cb40b5832a) (w 0x21ac10783c681f3 0x3ee1cb86e30df2 0xe5c55c843d1189 0x17b413d896a8263)) (q (w 0x54e31780a482a3 0x2c120aac99b1409 0x16e44b241598836 0x1b4c50e41bd89f6) (w 0x7c644d86ce83cf 0x9ec22486a912f9 0x84e11681d6841f 0x232a10bca831125))) (q (q (w 0x16142d6421f85a6 0x25841b888fa8457 0xe5c3258960846f 0xb860d687e88573) (w 0x139a17bc56f13b1 0x277a192c5590a62 0x440043298516 0x2cf429e86888687)) (q (w 0xc74251434580e6 0xe2c25f82d106ae 0xd1e31b8673167a 0x19cc1a3845f05a1) (w 0x19cc0b182d0868f 0x82c06341638c56 0x14dc063c1d303ae 0x17fa1a4c1ad00e6)))))) (q (q (q (q (q (w 0x83c3cf434f8d52 0x20141cb87e906af 0xd7c3bc43758bb2 0x67c06b80b501da) (w 0x200c3f9837506ae 0xd5e2ec8397100a 0xdd602f81011139 0xd0a1d1c6390bd5)) (q (w 0x1544101435786ae 0xbe40ff85ef0be2 0x9341338287069e 0xe5c107420381ae) (w 0x25644b78994841f 0x1b6217cc4cf0ffe 0x1ff42ef880508f2 0x13742dc84cb0aa2))) (q (q (w 0x1d6c101819f09b2 0x162c52b86b503d2 0x1c1c480875305f2 0x10ec1cb89610dae) (w 0x1e7c10780a083d3 0x1fcc39187f903d2 0xd5c26783431006 0x80e29d821283d3)) (q (w 0x83e033805f001d 0x8da109c5d910ad 0xb843fd423782fe 0xb640de42e183d2) (w 0x70c0e987fd0372 0x3c368805f1216 0x1b9c05780db1376 0x14d40d68af50892)))) (q (q (q (w 0xe5c3f987fb0f3e 0x1ea40a88844837b 0xd0c17081bc85f3 0xa1c12641bd83d2) (w 0x193c2f542e181ae 0x84a1a7c5350832 0xd3c41c843d0caa 0x3c0e1884b05b2)) (q (w 0x1ec437380af01b6 0x75c0e9820b05c2 0x14d40d68af5041e 0x7a40de88151086) (w 0x173c40141bd8686 0xb4418b41bd837a 0xbcc18d8adc8387 0x8b453081d5009a))) (q (q (w 0x92431e82870356 0x1cc04680d71502 0x2cdc02681c683d3 0xcc0e982490416) (w 0x176c20d80730a7e 0xc6c1a881c2841f 0x132c3fe41c394c2 0x12f418b82af11f2)) (q (w 0x173c2ed841b072e 0x76c21d86428427 0xabc47c84cb1066 0x84c31e85a5062e) (w 0x176c2ec841b072e 0x173c17c85cf02da 0xc5a109c5d9072e 0x20e447c84bd055e))))) (q (q (q (q (w 0x212c2e981310996 0x84c3d8884310ae 0x75400e8127015e 0x70c179804d0096) (w 0x67c0d58a6105a6 0x17ac32781e9041e 0x1cc20d85d90bb6 0xf041d081bd0a7e)) (q (w 0x19aa0dec343072e 0x1ff43fc87ff02fe 0x8da109c7f30f3e 0x8de42387ab087a) (w 0xb4621e85d90f65 0x11c42c6836b03d9 0x2d0417e84d909aa 0x1ae4383895b10c2))) (q (q (w 0x1b4436b88771216 0x132c16c82d112c2 0x17dc1cb82b5046e 0x79c1d542378ba6) (w 0x1ff439187ff05b2 0x79e2e983970fe6 0xcdc2648ae3097d 0x1bbc305831b063a)) (q (w 0x3c1ba87c285a3 0x13542c682fc85f3 0x1ccc26582d91682 0x79c0ed881710a6) (w 0x1b5c48586b90e0e 0xb4421583a90da2 0x10642ec8ae90bb6 0x174c1cb83c10c6a)))) (q (q (q (w 0x474101893c869f 0x84c29d86330bd6 0x47619485db048a 0x24f411b811905a9) (w 0x205c41d800f0506 0x4742ec85db048a 0x2bc06580db069e 0x4663fd83290492)) (q (w 0x4762e98a7309b1 0x1c04485869910e1 0x50c1af84d90182 0xe5c3fe879f0996) (w 0x67c0e482b50ba6 0x7fc14583430bb6 0x1fcc0de8247127a 0x3061a181bd0232))) (q (q (w 0x205c3d081311015 0x1eac09888328407 0x174c1cb814303b6 0xd3c2ec82030bb6) (w 0x174c06080af01ae 0xd0c0de8119033e 0x1dcc3928ae68183 0x4a407681991362)) (q (w 0x20fc0e6856f024a 0x18d420c8ae90bd6 0x2adc418420385b2 0xa2c3d482030427) (w 0x17644228397048e 0x80e2ed883d05b2 0x18d420c8ae912a1 0x35c12187a90426))))))) (q (q (q (q (q (w 0x211441e82d90406 0x30440685d90bb6 0x6f41a183970232 0x31e0d680c68183) (w 0x6b4063806715a9 0xd0c1d080c10a6a 0x2abc18b40c1837a 0x23e448582af0e4a)) (q (w 0x20d42658a1d0ade 0x4662e988331076 0x1c443d68a1d0f55 0x252c32186e1087a) (w 0xd8c4714203872e 0x230c18b872b0de6 0x23e41d482af0dae 0x25dc3d984cb087a))) (q (q (w 0x174c08c8203109a 0x18cc31a85f7072e 0x20c44c587a88233 0x90c0b68119108a) (w 0x49c10d80af01ae 0x13402581d5003a 0x29840e182d305e6 0x83c31a819f0356)) (q (w 0x176c2ec80c70bd6 0x30429f80730836 0xe5c1e083a1037a 0xf643f940c18686) (w 0x1ff436587fe8233 0x1adc17c41bd9006 0x1eb2101c84b0f56 0x28741d688510892)))) (q (q (q (w 0x1c04384890b1202 0xe5c10184cb09b2 0xc5c15788050ba6 0x22a429f8a03097a) (w 0x80e3fc8073024e 0x1ea416d86b70f81 0x80c42188451062 0x34025801d015e)) (q (w 0x29840e182d305e6 0x7a4107819f0356 0x22a42ec85db0c9e 0xe8408c853f00e6) (w 0x7a61eb83d50782 0x86c26c89850b2d 0x242c0ea88730e4a 0xbcc50e804d0e1a))) (q (q (w 0x15bc53081c305a6 0x67c0d585d30996 0x20c441d8833106a 0x31c31a8633041e) (w 0x14fc03985db1152 0xf640f485d90fe6 0xe8406083d507ae 0x2ac2060c3430782)) (q (w 0x22f45a041e98ba6 0xbf42b686948407 0x150c3fe82d91682 0xad413385db1472) (w 0x1ae438387531006 0x1b4436b89011216 0x174c1cb82b50756 0x91429d86390fe6))))) (q (q (q (q (w 0x28e2109c249015e 0x1d4c36b870712b2 0xe5c15a83ab1202 0x84c3f988030ba6) (w 0x924057824504ce 0x2bc43bc42138686 0x1b4443b88050ff2 0x17641cb82b50756)) (q (w 0x1fec10987f30ba6 0x84e1a18249015e 0x1c0422284331255 0x474079809f0176) (w 0x132c1af814309b2 0x174c1cb87830ffa 0x200c2ed819f056a 0xd0c10980c10fe6))) (q (q (w 0xa1408a409f8ff6 0x1e0c15a85d314ca 0x4762ed87fd05b2 0x17aa001c0af0005) (w 0x79a0a1c53b0c66 0x13bc3358019022e 0x11e40a187ff0ef2 0x107c3fc85d9100a)) (q (w 0xf041d08783023a 0x3041a182b5072e 0x27e3fd87f3013e 0x13a42738025164d) (w 0x6b408ec249022f 0x27c11bc5350427 0x2aca04fc3430742 0x9240ec819f0e02)))) (q (q (q (w 0xe5c05780b10176 0x1ac04e800e8177 0xaec189864700c6 0x22040f486c1055e) (w 0xb4c16f82dd0176 0x6f426585ed0ade 0x20143ff89590b9e 0x1ff40e488030ff6)) (q (w 0xe5c060853f0f06 0x280c20a80a50c6a 0xd0c04f81530bb6 0x54e2ec87968177) (w 0x21a20dec0c10f05 0x222c52181d9852e 0x1bc407980ef04da 0x294c54689430de6))) (w 0x10ec2e783970306 0x1fe4077c4790bda 0x2840de80bb1006 0x2d58686)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1139510221728292885),(3,216055242866692),(5,8412688192242479177875),(9,378854991757508693059210297365),(11,111225861386506744799559727),(12,2109625642840870292186154297491464),(14,68916741616796746657218708),(23,1324083581899038729),(24,572010483016966175),(25,9187383869000824160409),(26,8892402627796626940069),(27,886453928013460644046087454743),(32,963883583378350217),(35,1035941177416278159),(39,65288229979346952348909700),(46,72846340893919642727358599),(50,7969808679346279424133),(60,344402312521997222101737868195732145635461),(61,626464157218668824716580651153),(63,626464157218668824716580651142),(66,38387564200851427920691238),(67,4422080338314117699579800034803847),(70,8301940156211544694937),(72,51082761248990163995181084),(75,72845455265533977341075596),(77,72845344589573134576918664),(79,60452969463251659129544789),(80,2039934),(81,139100369043604),(82,1153058408905646249),(84,108312298430598),(86,968373436022988947),(89,2140029502325107515398),(90,9187491944945446731924),(92,38388006850642804537008153),(93,4624946517360388083265307480334388),(95,2352999701897524548000900513529876),(96,6678482547139502858325),(99,9335097462316812542088),(112,846776247090651269),(119,38388006895680451890552857),(120,103367843446410118131081241),(124,13023910283276955811888),(125,8701468186056464608368411730452501),(131,968373436358566035),(132,1013428127148531847),(134,117658348609669),(138,2353017031849037980187035609276436),(139,8560320691077555454101),(140,109957136179285),(141,8301940149613401129108),(142,8560320691077555593380),(149,23576857594774246954082331),(152,314471832406320128971765948436),(154,25691629156803867679301638),(161,1139547611097399465),(164,837758051981418645),(168,314474553190390535588659044372),(169,136899399237656),(170,38388006855147505152737311),(172,9187383865151929393302),(177,347130055983349213844989066188512675700868),(178,549711874266461908909560070291),(179,999917878961823879),(185,139654687866982),(212,1085493417432424617),(222,6678482520200327110680),(225,574473094970082798192624205956),(236,1720444885033271343),(237,16711139430),(243,39881505392317424962353763157883396116),(244,2190757759251544668354817846444052),(245,107598678058756990325727277),(246,37480832969667857997201445),(247,38388006967746293205024816),(248,13614260143428863828028),(249,633901471333153050184327495884),(257,103669447784081660706480201),(262,79172421296209),(263,616563056158162221057818525849),(265,8560320691077555593385),(266,999917878961578119),(267,65289410665547110829727895),(271,7969898738139854856261),(273,1843241),(276,1117009261793714201),(277,77380144848943670346776751),(279,99517480542356),(283,9187509989583680348329),(285,1032478869281591418403330236437),(302,1720444882952626235),(303,2324523968508660645906),(304,130870721258093759498174490),(322,85772108210197),(323,103915996954781),(324,6235720160275651002503),(326,314473645795076575262272897056),(328,1135011021691650204),(333,1720444882952609823),(334,725163659088871452),(335,725166961448943632),(337,108505778346419773464436837),(338,4686035998007800537158),(345,484620578880247944351011280773931703279648),(348,255046176864330880180107681814),(350,30225949719762040749342724),(360,42540448223626839297517533868727124121),(362,5111731775488263885721690905944116),(363,108202698242201286787850313),(365,8301940149613803806870),(368,815247201072816281),(374,8191327264457945718919),(375,30830929165428868883472390),(379,108203546882508916916019270),(381,126459139006569),(384,418470887030802782734336114716),(386,1153060607593193646),(396,224306412503116),(401,126035128804232467466305562),(402,1139543212245196964),(404,1139510222534189209),(405,596741507091464576815783280772),(406,8486263457566811160592),(407,71939646596761015184359593),(408,113945944521174806136946767),(409,8560262140434176327816),(417,136346421878869),(418,72846082571931021915398279),(419,23204159864965787224052465472754166873457077461124),(420,9335083936124767641753),(422,1040457421158785193),(426,6678482547141717557264),(452,9150634525732254580777),(461,3136320334185749331972),(465,1121528813937500376),(467,12544200349672429617172),(471,224854020571180),(473,8560320693827206938773),(499,12618036865012607426579),(506,1783478785128718412),(507,1013430876867567764),(508,1031445275377049801),(515,990909029500002437),(529,126035018123768025208995866),(530,77379554463061318557016224),(547,14093884496544566591535),(549,37480242601799905253621788),(550,972865490711109768),(564,1135030266232471708),(566,299616552193190517850537328672),(569,106390158035981287140098077),(570,106389051208818866430148639),(575,106389051190798420002734111),(581,77380144857960215047700649),(585,6235720156976780148808),(592,1148538865956675741),(597,2454458798286958093301747070271505),(600,1139534415749677217),(619,70125630574459423940616337),(621,14093884498193834369086),(624,111225861386506744800010288),(625,1049450876786745509),(633,37782252628212985899728942),(636,30076785510776646179213379229241278552),(639,309519165997544756920166334510),(655,1153058409174278345),(656,812120101642945084477869203524),(660,1843368),(661,8523422693281852891271),(672,725163654659670032),(675,972869339471618183),(682,37480832969667857997201452),(683,37480722248671019093557292),(686,9445881516150320652447),(688,9445872508950931742893),(690,9445872508401176117421),(692,1135039063399170237),(698,111225861386504544165945392),(702,1035945575865442455),(708,309521886338924840862032855069),(711,9187559531922454118424),(712,136903762026520),(724,633901471333153050184327233708),(728,77380587593332632860598448),(737,15790962430028167135282),(741,125356406153333),(769,309521885785468468857410125844),(777,77380144799411771899814089),(785,7748766872050519959116362566647870),(801,314466089824209518745889587232),(802,14020088509751603454037),(804,93394131665628081068408852),(806,224851335888900),(808,1032479775975951629076266516540),(809,127243722573444371188432916),(810,314471832406338143370275766292),(811,14020097521899197530204),(812,1035941177416278183),(815,279808000370424894123485380652),(818,255046176864326375480163336233),(819,14020097521899197530172),(823,3547421),(824,7261360160768925103059408655532036),(825,8892344063958235553945),(826,3547423),(827,3252517),(829,3252519),(831,3350823),(832,1139542110049312935),(833,2576175538225075449395465706487852),(835,222109872152620),(837,314474552969101674194794111049),(838,216060075294796),(839,220458121805900),(840,1376309),(841,9482747966750479745108),(843,106390158108042179981795401),(845,222657145061452),(846,77380587593325485431103688),(850,19275996696640531701773554442528407620),(851,3547457),(853,8412674663849263308932),(856,20771662175345689855908208085115224137),(859,4686035992510107738141),(860,3481929),(861,3514697),(863,2576168111189302633407583976308806),(865,3318097),(866,314466089676631058704939343894),(867,125906229338245),(868,8892362091551219982469),(871,14020088513050473963580),(877,1139534415280119956),(881,3514711),(883,125906229469332),(884,2576168111189339567431426643779657),(886,103366958002694580072947734),(887,9445872508401713119436),(891,3023201),(892,3514721),(893,106389641527148872540094481),(895,72846082639502610793832584),(897,1032474637598514425730978979908),(898,3449189),(901,38388006967746293205008422),(903,102763306875729497698246724),(904,3481959),(906,125358553636981),(907,841837009926021082789779775561),(911,210015244632123),(912,1474681),(913,125357748035653),(916,38388007003775639376035900),(917,3481969),(918,972865490711134341),(920,983027757818553239522601254916),(922,17046167583),(926,1245225),(930,131956697145449),(931,1080989268317249641),(933,279807093712985204193801535505),(934,125357748330601),(939,1724912746170286112),(940,138553766912117),(954,14093884498193834369118),(956,2039910),(960,12080840825),(974,689132662241525788),(990,1144031963700273247),(1001,9371909852130196578344),(1009,1139529467276009625),(1015,445704660130670173546260889640),(1016,107598678058758090038738980),(1036,7748766872050630666602952947974206),(1043,13208422760010325221414),(1045,945894393560867997995703713830),(1047,63145550647122476797166260155119534116),(1051,309521885785522518650746675232),(1068,1376377),(1069,954873080286290009),(1070,103366958043230825345597513),(1071,123159664599129),(1073,131956831363177),(1074,972864940955304081),(1075,77681785940487368946647176),(1076,1720444885033271358),(1077,12617996333166656921622),(1078,1720444882952806462),(1080,13208332683068834390054),(1081,3416421),(1082,2353039321721917269672125079879748),(1083,3383639),(1085,3416445),(1086,14056855885013754445856),(1087,2535603292888878138225496202870816),(1088,309521886043754414385807376404),(1089,14093884496544566927422),(1090,77380144799411771899838671),(1091,37783433260371048564957213),(1092,2039894),(1093,3383679),(1094,3137917),(1095,1715941285204574270),(1096,38388006981251043833643039),(1097,87421443301508),(1098,1013428127551529110),(1099,972894630990479493),(1100,972894630990749829),(1102,8302007698110253547656),(1103,13208364209916567396422),(1104,977347095474798616),(1105,977347096280104984),(1106,1724945185521860696),(1107,990910679572979865),(1108,1153058408301666473),(1109,38388006855147505152417814),(1110,33854018585810625662386222),(1111,13023824702788267032598),(1112,314473646274705433077383626784),(1113,2576168111189302646921681460396064),(1114,103669669072943054303297556),(1117,64987179143083960426365063),(1119,1153040259916300328),(1120,881448370657337257603008897060),(1121,3416405),(1123,1139543212447015108),(1124,240188780772721991280061104160),(1126,3449173),(1127,945889557857576023181557948438),(1128,1013428677710029001),(1129,107599010140684363347304516),(1130,314470925933343354736590848032),(1132,2535603292888287801877792377241620),(1133,106389641527148872808988745),(1134,1153058409979486409),(1135,8117540287063462060180),(1138,7379386762146062336052),(1139,314474553079809160784370073648),(1140,84122639433780),(1142,3320765255823988736044),(1143,109959216545864),(1144,968384434159108228),(1145,1153060607593193629),(1146,9445872508950931939516),(1147,103065206253218178899132484),(1148,19275915559573569796066474858350149652),(1151,139102516584605),(1152,3514709),(1153,1139543212245655772),(1154,3449209),(1156,8449622213886123122823),(1157,3383655),(1159,77380587521269540660576461),(1161,8458230324885248585012813404741700),(1163,981903480318443668),(1164,990910129817165977),(1165,118207768879236),(1167,14020097521897922011165),(1168,7969754636151019479173),(1169,14130642861308592717904),(1170,1044961021927170212),(1171,3449175),(1172,3137879),(1174,3449161),(1176,2292169806060655839924442538180616),(1177,2109610787560398836092710112460808),(1179,2140029502323630850052),(1180,9298240004618901356740),(1181,76171182140357687318487176),(1182,139100905971886),(1184,1711436585663037499),(1185,2535603292888472296343975930331168),(1186,2535603292888472287334577115463712),(1187,1139534415078531225),(1188,716156463525970052),(1189,103367843486943064869191750),(1190,2793801),(1191,1139538264443166884),(1193,129757943210053),(1194,3121495),(1195,103366241001619),(1196,131956697178221),(1199,1474585),(1206,309521886228262385869476298788),(1208,109962437656601),(1209,5755956176875372060703),(1210,1837530776884428881),(1212,77077212143019243320033425),(1213,12148121748),(1214,14020097521899197399100),(1215,1376281),(1216,13577312604388730724423),(1217,85768417288277),(1219,1044961021926867077),(1220,240188780625143531241661005846),(1222,76473745654672370307825840),(1223,1153058409375408281),(1224,7969709598505209872532),(1225,1720444884831887391),(1226,114852565098911132782731356),(1227,12654903335411828588624),(1231,9187383865151929393300),(1233,11806425148020893155345),(1234,12618126940854452674630),(1235,314474553079800153585719427120),(1236,1153058409375604889),(1238,2924887),(1239,75263048623324056102576276),(1240,1022571721747150195846537592854),(1242,86869942198359),(1243,62870599741582824055120008),(1244,14093884496544566927454),(1246,13245334269153927553118),(1247,3121509),(1248,314470925933343368481358725158),(1249,287230502265566441726428758036),(1250,129757741350981),(1251,102762421305909871135719444),(1253,77380144799408473029337248),(1254,38387490413869084560539692),(1255,2576145825245727513670405222178824),(1257,38388007003775639510253630),(1258,102763306749625409194074141),(1259,13171484235866900856880),(1261,7969898751339095335045),(1262,314474552489441286234153926688),(1264,972894627433619589),(1265,138552693170293),(1267,8855401035659521876039),(1268,102762974748767778006278212),(1269,972894630655205529),(1270,812122821762932697843544236040),(1271,8302021240249378193558),(1272,9335047906772287815708),(1273,1121513418358431897),(1277,2031657),(1278,972894628239057029),(1279,314470925933311828438882189343),(1280,103366958029716727928602697),(1281,136905372737737),(1282,1720444885033213983),(1283,16912711741),(1284,1135033560404377661),(1286,968391031027835033),(1287,106389051204313617334009887),(1288,21103847432788343848839105142306635796),(1289,887303695062114436),(1290,65289669037080275546341511),(1291,990910679572979869),(1292,1139529467276402889),(1293,1909596069181636702),(1294,13208440776058035019846),(1296,14020097521898996146236),(1297,14020088509750529458235),(1299,1711436585662906427),(1300,114861087508177387602452557),(1301,107598678076773038438522948),(1302,1106912743459423043588),(1303,7261974179330826700152283356323872),(1307,72846340826363998915141768),(1308,940942028867007175288410374204),(1309,14610325770565971460142),(1312,8560262138234951237713),(1315,309519165813126866775161995317),(1316,70126220906306276918108296),(1317,132505782591689),(1318,8412688192242478907524),(1319,2576175539736011349473519827648544),(1320,111225787599528250737033264),(1322,138544975421525),(1324,8458074323888559693652228924153924),(1325,981902929958609095),(1326,13614134027244725207072),(1327,14020088509751603462235),(1328,574473094970082794893887996036),(1329,574473094970082798742581878982),(1330,1139547610023370909),(1331,2352999702804366491168061698342932),(1332,9445872475957327798357),(1333,1720444885033402462),(1334,117110136488093),(1335,107599010100150317097787465),(1336,1067478469435760772),(1338,14462814868921438027822),(1340,309521583664748079435978833952),(1341,139100368904345),(1342,1031441426146336916),(1343,106389051217824415410814993),(1345,7969898762884168753285),(1346,9335065929974743072916),(1347,1153060609002873052),(1349,1693419987324805193),(1350,240188780772721991280060792854),(1351,2535588431865492539137347690135584),(1352,7969714103204348756103),(1353,972864940955279495),(1354,14093884491596093440062),(1355,14093884491596093464607),(1356,9187528004530670469273),(1357,972865490711117959),(1358,562167573939968472325079568956465437196332),(1359,12986944725439730024479),(1360,17115859209289541455071325853751853129),(1362,12654961887705280823366),(1363,2089062),(1364,255046176716743414041964478484),(1365,1031441426146336915),(1366,1031448024491663561),(1369,107598678099293235598630948),(1370,120960776315013),(1372,12987079838376353505309),(1373,98966247743509),(1375,1013430876733087897),(1377,8302025743298712903840),(1378,14020097521899197399069),(1379,7969898756286629200020),(1380,1031443076219478164),(1381,6235715653377287422097),(1382,118761551667348),(1383,12986944728738600517663),(1384,1080994217999245484),(1385,1139543212447015076),(1387,77379554490089514531545245),(1388,1153058409979617496),(1389,1245305),(1391,1139534415481462938),(1392,8302007728900203028615),(1394,59243416400319521383055493),(1396,1121528813467664553),(1397,14020088509751603462197),(1398,15790975940827720417333),(1399,314470019017617729175188652064),(1401,13872496542762947772489),(1404,1139547611097506012),(1405,7969898751338826875015),(1406,8302007697010741919892),(1407,117110136406169),(1408,972885831676248197),(1409,1031441424804290713),(1411,8301940149613870915734),(1413,103367843513969610435764303),(1414,1085494515534733448),(1415,487338849888236706186831970438570788069413),(1416,886453928013460644046087454726),(1417,117110136406173),(1418,314474552969070144048996196384),(1419,1245237),(1420,1842018980395655174),(1421,123709689569481),(1422,1080990362527146057),(1423,38386900045993434027507756),(1424,106389936675054052161806368),(1425,968391031363379333),(1426,9335065929424987136153),(1428,4706086054156636539472457511927893),(1429,14093884498193632993367),(1430,54708505568571483967103049),(1431,8264952076524132671509),(1434,9335174030110769184968),(1435,574473094970082794893888102536),(1436,1837521980522930254),(1437,12581143384562709635110),(1438,8892344063958369771673),(1439,108202919607636519910301769),(1440,108202919607636520111628361),(1441,3813567640904162569090389079038395966919065604),(1442,107598567378292547061915721),(1443,31058303747764230562099926886913018569519687319556),(1444,7969961813278951940243),(1446,61147003104704681136616215439278194764),(1448,12986944728738331992096),(1449,1761400),(1450,141304224751728),(1452,139100368871452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4433f82d31621 0x28bc15783631672 0x1c4437883ab095a 0x1b7437088771186) (w 0x15543438a9c85f3 0x23e40f486d10346 0x2d0c34d82bb0756 0x11e421c82f91616)) (q (w 0x60c1cb85d3017e 0x176c3fe8a670996 0x255c007802b00c6 0x4c43cf828b01c2) (w 0x7241cb87fb0ba6 0x60c23c85f70a7e 0x176440280030ff2 0x30405d81bd05aa))) (q (q (w 0x15a205dc343013e 0x68e27484e70582 0x6b429f8a03048a 0x7a62a584fe837b) (w 0x1fe440180ef0141 0x27c0608783037a 0x292077c0bb0686 0x33c3cf428b8c6a)) (q (w 0x1d415e42d5801e 0x230c0a383a700ee 0x1bf437980f30cde 0x1db423c8ab9151a) (w 0x10f40c18397100a 0x3a404e824504ce 0x2bc1d082d50282 0xa2c3c187f90dce)))) (q (q (q (w 0x1764031806b00e2 0x133c0d680ef018e 0x27c17a853f0176 0x1e0a03ac0c10686) (w 0x1d6060807507ba 0x1f7a03bc8f70749 0x118456b407580ea 0x27e20c8ae8813b)) (q (w 0x6b419240bb8ffe 0x3a60868b008183 0x3be2ad82c109d9 0x22a203bc2b500ed) (w 0x9443c940f38836 0x11244808aec821b 0x2420a3c5d713aa 0x264c4024091894a))) (q (q (w 0x2bc11f896d0122 0x222c1cb8545028e 0x24613a86cf0e92 0x8d41308005025d) (w 0xa9c2b78b1f05de 0x16642c98221043a 0x1a3c260866906c6 0xf2c435898108de)) (q (w 0x3240074005872e 0x1cb4091830100be 0xa7400280ed024e 0x51c13a84a5140a) (w 0xad4402839700ea 0x22041d5842b0866 0x10642eb80910c06 0x21dc3aa83970a8a))))) (q (q (q (q (w 0x1d3c46687491116 0x9d436787510e56 0x87400b400580ea 0x1600287fe802f) (w 0x1600285ed1009 0x1d431c862f162e 0xc5c1a882f28123 0x244401412f8626)) (q (w 0x26e2048c7fb0686 0x51e2b7889f0786 0xcc1b1821b0b31 0x3c0128023062e) (w 0x1cc0c7899f089a 0x1ff429587830a7e 0x1cac50281470f6e 0x1d243a8890b1116))) (q (q (w 0x1fcc3ff89590d9e 0xf741ea82390bda 0x18bc402827507b2 0x2443fd88030c72) (w 0x13b2012c0750686 0xce29b81af058e 0x40407e8921001d 0x2c5c048c18b0832)) (q (w 0x1fcc3db88870f3e 0x1d41cb85ed1156 0x1e7a0a3c80501da 0x2440a8c0af02a2) (w 0x2c5c252818f0926 0x175c1cb88ab0f6e 0xbd440280ed00ea 0x3540274091828e)))) (q (q (q (w 0x1e7c05a81950192 0x13e20c85ed110e 0x2c1c08d819502a1 0x175c1cb804f0fe6) (w 0x2c5c03a404f80ea 0x1d40278b16816b 0xd0c3178091100a 0xb1c274404f9006)) (q (w 0x86c4734091835e 0xc54024836303aa 0xf3c22682d3001e 0x1d743cf8927032a) (w 0x1edc2468a050d6e 0x1ffc3bc856f1126 0x1cc07683d5072e 0xf643f980911006))) (q (q (w 0x20141ee87830a6a 0x200c4b987b68237 0x1fcc16d8b07032a 0x20141ee878307b2) (w 0x200431786390236 0x960008025009e 0x21aa027c18506f1 0x10ec23c897d12aa)) (q (w 0x1fcc4d7879e8237 0x5462ec863c828f 0xe43a781350ca5 0xe5c152803112fa) (w 0x46c21d82750bae 0x46e13a85d7100a 0x943fc810f00ea 0x8d623d8ace835f)))))) (q (q (q (q (q (w 0x6ba11fc1850e95 0x6be05a83430bb2 0x2172104c20911d9 0x30c09842038406) (w 0xe5c55042618bae 0x6be0d78802857b 0xe5c15a88b510b9 0xbce10581c685df)) (q (w 0x6bc17cc3d70ff1 0x265c42e4025804a 0x163444041af86e2 0x10ec1cb85ed1656) (w 0x230c44586f3094e 0x10ec1cb83a90da2 0xc462dc8aa48603 0x11e437482d910ba))) (q (q (w 0x11e418043258ade 0x2cf421286728603 0xdfc020434f8716 0xd0c04f80b48083) (w 0xd5e2ec8342816b 0x17ac29a80050ff5 0x1e0c1a180250832 0x94440180b506ae)) (q (w 0x15bc5a0400580ea 0x1fe42ec811a816b 0x8e44af80750686 0x16401800500ea) (w 0x203208dc67b07e9 0x17aa1abc78d01e6 0xd5e45183570a6a 0xd7e3fc80a50fe5)))) (q (q (q (w 0xd0c01288a90231 0x165a002c00507aa 0x117c190402586ee 0x8f4018411988a2) (w 0xde611388d486eb 0x182a048c5370121 0x18d43fc43a78ac6 0xf0e1a18005075b)) (q (w 0xf0c23c86271009 0x1bea1e5c0050686 0x10ac03c43cf830a 0x2b2c0a388930d2e) (w 0x1e7c3db806d031a 0x1ffc1e7876d0f06 0xd0c319823d0062 0x30c05783c3000a))) (q (q (w 0x21ac43b86f100ea 0x2734311423d8796 0x283c14d8b5104e2 0xf6e0ba80310532) (w 0x2bc3db8acb0ed9 0x21dc37883cf01da 0xe5c09a8039078e 0x8e43ff83751576)) (q (w 0xf0c00283430c66 0x4d611e80750796 0x8f60028b550685 0x56c31083690411) (w 0xa64362829b04e2 0x1e20adc1750062 0x1e6036889301aa 0x5643f983250ef1))))) (q (q (q (q (w 0x1db414f80790413 0x56c3c1879f0f6e 0x141a1823d079e 0x10b421c843d0856) (w 0x1b9433a83c31386 0x1b8c3b088770de2 0x175c1cb83cb10d6 0x5a0adc13500ea)) (q (w 0x19341d782bb0aae 0xeac256897506d2 0x2a7436886f10e4a 0x284413882690872) (w 0xa6407b80f5017e 0x175c1cb81750062 0xf0c00285f700ea 0x3e41e740178796))) (q (q (w 0x82205fc377044e 0x1e0c3cf87b7030e 0xe5c13087ff002e 0x141a1863300ea) (w 0x56c07681350786 0xd0c0028627100a 0x1e0a00bc07504a2 0x2f407ac7f90176)) (q (w 0x3de1a1807508f2 0x2cbc3be809d0efd 0xe941b6844a813b 0x4d636886b305fa) (w 0xd8c3fc8419098d 0x2d409a82b1169a 0x26c437087250e22 0x17dc2eb83970dda)))) (q (q (q (w 0xa74241848908de 0x15bc03a80c3091a 0x176c3fe82d901ee 0x141a18479002e) (w 0x1dc411389ce816b 0x4c016841900da 0x2d40768a2d0246 0xd0c14e85db0ffa)) (q (w 0x31406180bd015e 0x3dc246847900ea 0x4e03a82391576 0xa7440589f10985) (w 0x4c451809d01e6 0x42378479091a 0x5c1a180050472 0x4e03a80c3017a))) (q (q (w 0x2f404ec0f50685 0xc441e340b580ea 0x3d62b782d90d7e 0x4c1a183970ef2) (w 0x133c16840f7816a 0x3cc1ab880b13e2 0xa2c3c241359146 0x162c07b8135165e)) (q (w 0x8e400083c1016a 0x185400b80050686 0x2d603a80bd0186 0xdcc03f89b70ed9) (w 0xbf4028842b06c6 0x230c16c8019074a 0x217437086b90dba 0x231c391407f872e))))))) (q (q (q (q (q (q (w 0x61c144807f055e 0x1ffc29d879f0f6e 0x1bc43b083db05ea 0x1b8443b86e30e22) (w 0xe5c3fe82d910ba 0x141a185db0bae 0x4c03a80c3015e 0x107c0a14013816a)) (q (w 0xe8417a80130f22 0x2f400283430782 0x4e05a84a500ea 0x5c1a180f30fe5) (w 0x1d405e87830026 0xc943bc83428027 0xe5c00980b500ff 0x5c1a180f30fe6))) (q (q (w 0x4e03a80bd0f06 0x27603a82510139 0x19543fd842b150d 0x176c3fe82d905de) (w 0x1d42eb87ff08f2 0x141a18013002e 0x3cc3c14005813a 0x2d6128809d8fe6)) (q (w 0x1d41a18017000a 0x14d40f387fa800b 0x162c3fc84190bd6 0x1de43c184ef05ea) (w 0x5c009800504a2 0x1403f80750686 0x8840594005872e 0x1d2009c295052e)))) (q (q (q (w 0x1400b8343016a 0x12b2002c3430142 0x1fca00bc5930dee 0x1fea03fc5eb0836) (w 0x17aa05ac7f30a66 0x1fca05ec41b0a66 0x13a207bc7f9082a 0x20aa0adc2c70362)) (q (w 0x1f7a0f3c90b1116 0x16142d34209849e 0x5de0bb87a6847b 0x2732104c2090f9d) (w 0x9a630f861b052a 0x22c2138c9d71565 0x1bba144ca670b66 0x197a14dc60b066e))) (q (q (w 0x84509429d8ae2 0x3be29780ee853f 0x16c215dc5151689 0x171432b42d18c6e) (w 0xbf628484e085df 0x1c5a151c5030545 0x174457543118ba6 0xcde2e68994864b)) (q (w 0x6f215cc3d90571 0x105c1a741bd8516 0xd3e2e786508687 0xaf2098c3d70261) (w 0x142c37442bd87ae 0x6be1ef81ae86af 0x9c207ac50b01e9 0x141c58742718a06))))) (q (q (q (q (w 0x1e60c4807886d3 0xd1a1b6c5c709f1 0xe6c5a34347882e 0x7f446e856686eb) (w 0x137c55a82cf0c1e 0x102c1db833b0bd6 0xe6e31a845b0c16 0x19921e1c5071681)) (q (w 0x3240b243cb856a 0xdb6289836c82cb 0x271a1bac5cf06e9 0xe5c53343cf856a) (w 0xfc639e87ce87b7 0xf3e1cb8b3b079d 0xfee2e9813116b1 0x15bc0bf843d0511))) (q (q (w 0x18cc53d87ff0f3e 0x1e0c1fd80b500fe 0x1ff41cb847904ae 0x88c3fc40b58bb6) (w 0x28410480b507f7 0x18cc29c898e816b 0x2d605a87ce883b 0xe5c55481cb079d)) (q (w 0x1ff423c851b0032 0x176c3fc87fb0e46 0xbd41cb83a1166a 0x11e407a87788033) (w 0x72e3ff83970ff2 0x2d43e785290032 0x140400240198142 0x129431a835e816b)))) (q (q (q (w 0x61c449812686bf 0x252c10f8a9e879f 0x230c49386f90756 0x2a5c3ad875d0ec2) (w 0x1fec04883cf0f6e 0x18cc3fe87ff0a06 0x142ed841b00e6 0x1fcc3c1809d0f3e)) (q (w 0x175c4af839704c2 0x641af87f90fbe 0x13c432140918142 0x1de403a8a690512) (w 0x11e411c83970c66 0xb54373421f8ffe 0x10f4063806300d6 0x15bc28182890ff6))) (q (q (w 0x87c2ed87fd00ea 0x60c23c8239072e 0xd7c05087f30ff2 0x140c03a421f816a) (w 0xd243bc87fb0ffe 0x1fcc11c8783083a 0x24600c8091043e 0x1210fc5031061)) (q (w 0x1de20b9c1730a0e 0x1ffa130c0050a0e 0x1ffa144c7790a16 0x1fec28582d5966a) (w 0xe8400282610ef2 0x6600c809105ea 0xbe2048c1731089 0x1e2a0b9c0190a52)))))) (q (q (q (q (q (w 0x62130c7850516 0x18d404e435f85f2 0x641ee83d906be 0x87c03a401982e6) (w 0x1cc4198835018e 0x1fcc11c828b0a7e 0x2762ed814304c2 0x1e4a00cc0191001)) (q (w 0x27ec3ed417384ae 0x58c0748672843f 0x19cc074834682c7 0x58e1a4816281d3) (w 0x9860bf81830ef9 0xf043de88af0959 0x260c546428b872e 0x4a4076816d0326))) (q (q (w 0x2fc3b6806f024a 0x1ff43ff850d0ade 0x201423c83970f9e 0x10742ed841b015e) (w 0xbe41f880190ff2 0xf5c1ec880a85f3 0xf2c53d8982868f 0x1f3c3f987fd0ff6)) (q (w 0xd7e1d085db166a 0xd7c1a381cb0fe5 0xbe410487f9100a 0x87c2ec821f07e2) (w 0xbe644981228397 0xd1e3ef80c30f3d 0x620e5c5290395 0x834145435f9576)))) (q (q (q (w 0xd1c0a387ff0326 0x189c17a80c30ff2 0x267c0b680f30c66 0x72c039812501da) (w 0xd7c20d8019015e 0x2d403f41478fbe 0x1ffc59a87fa80ff 0x11e400280f50a0e)) (q (w 0xe5c1d087790ff2 0xd7c0e5807f041b 0x1fca03fc0a1028e 0x18cc1444147828e) (w 0x72c002814700fe 0x18d405a89a8800b 0x160e5835f000a 0x1fbc06183ad0269))) (q (q (w 0xf5c1ec85d90286 0xd7c087800507aa 0x72400c85f70782 0xc00c40058396) (w 0x15f45304003800a 0x49410781ab0386 0x106c2ed80730692 0xe841e080b50fe6)) (q (w 0x1400c80af0396 0x83404840038006 0xc1d082f5046e 0xe0e580050bb2) (w 0x644d48a650509 0x2d400280030c6a 0xf6404e40038396 0xc1ea83dd07ae))))) (q (q (q (q (w 0xe40081cb000a 0x16110821d075d 0xa00cc16301d1 0x4ec214407f90b2) (w 0x2760c783428123 0x8ba05ac7210005 0x2012061cb0d01ae 0xc00082fb0bbe)) (q (w 0x1e7c03980c281d3 0x40988adb0e9a 0x2d403f87f90b92 0x1d32061c00301d2) (w 0x2b6c0518b0d00e6 0xc05a807f0002 0x2c3405140e9815e 0x3a4061413180e6))) (q (q (w 0x304001800105f6 0x203a061c0b500fe 0x20f2074c5190a0a 0x3a6074880d0a1e) (w 0x2cf209acadb0005 0x117c3a6832105ca 0x122c020414388a2 0x1604586832f0b5e)) (q (w 0x158418281e1045a 0x18dc28083c10286 0x1fc09a80b50186 0x62020c0030002) (w 0x6631b8417013a 0x4d400c804101d1 0xc00083a10782 0x30406180b500fe)))) (q (q (q (w 0x200cc07f016a 0x10600180190e8a 0x7c166807315b5 0xe841a6894f018e) (w 0x6b400180010a02 0x27603f8041016a 0x30e3c880731021 0x142440780730f1d)) (q (w 0x1404063825b0186 0x2c7405a804100fe 0x27400180190002 0x2044284880e8007) (w 0x10607c84ac8033 0x28ea03fc297088d 0xf3446787310696 0xf24103886c813b))) (q (q (w 0x21dc445809d119e 0x8400f8092813b 0x150c4e2401f859e 0x24e54c85ea8043) (w 0x1e7a05ac455076d 0xec427240c384e6 0x24a063c55915f2 0x104450c40938826)) (q (w 0x6658e801881d3 0x3e6204837b097d 0x12fa09ac0a701cd 0x17aa0a1c4090706) (w 0x110425741478826 0x10441dc416386d6 0x3d20e1c0d908ce 0xeda07ac3570b76)))))))) (q (q (q (q (q (q (q (w 0x47a0e5c2c30822 0xb7444f405b80b6 0x7c1de41e18ae2 0x1ec04b808900fa) (w 0x1f2c3bd846701b2 0xdc1e6401f8f66 0x1ff450082d90b7e 0x1db44748aca80fb)) (q (w 0x224c008809c8113 0x162c3db808901da 0x1e7c0e187f28023 0x25e03c8aca8113) (w 0xc5a04ec46701b2 0xb0c20880730a6e 0x19fc586807c8387 0x23a418c806d0146))) (q (q (w 0x724001876d0fbe 0x216403ec90b10ee 0xdcc1b28b5104a6 0x15fa106c3e1095a) (w 0x1c443b08b3f1326 0x20f442e86e10dc6 0x7fc3468b0d0e36 0x171c06f80a306aa)) (q (w 0x16cc2da85b70b96 0x216410687370bce 0xdcc1b2837116a2 0x1e7a106c3e1095a) (w 0x83421887df11fe 0x8361f084a904a6 0x47c00f85df0659 0x1e742a080ed0022)))) (q (q (q (w 0xe7421883c91402 0x43c001887700fa 0x171c3fd401185ea 0x1cdc03ec5e7003f) (w 0xdcc3ff820d0022 0x2d441b1837106ca 0x21641f084ad0952 0x241403e401184a6)) (q (w 0xf84008807d8dea 0x1ed404b876a8023 0x1e743cf846711fe 0x5d40bf818504a6) (w 0x4642c80030022 0x4442c8b030e41 0x25e07483208023 0x37c0768411158d))) (q (q (w 0x171c2e583c9101a 0x443f940e98b6e 0x10444538720841b 0x3a42f3420d841a) (w 0x1bc437a8877120a 0xf84106842b1642 0x1b9a074c01110b2 0x25a106c7e111ca)) (q (w 0x25e05a831306a2 0x1cc0e182c30a6e 0x94c074820d0822 0x2d600888590006) (w 0x4405a817f0111 0x1a341028a748023 0xba044c3c310e2 0x15cc18182b30236))))) (q (q (q (q (w 0xb641e188710996 0x36403d402f86e2 0x1ee3b6818d0f3e 0x15743ef88e90145) (w 0xba051c6290f6e 0x1d04439890b0d76 0x1ff42f387390e6e 0xf843fd85df0b8e)) (q (w 0xc05187ff0392 0x44237847b04a6 0x20141f0807d10b2 0x1b9a017c01108f2) (w 0xc12987df11d2 0x25e2017c02f10b2 0x1edc3b6807b00f2 0x5fc0c2879f08ce))) (q (q (w 0x4423d846f10b2 0x1dea03cc02f02da 0x5fc0c287b3013a 0x21641e080790f7a) (w 0xbe017801108f2 0xb1403cc9eb0fbd 0x1cc47481251126 0x94c3db87f30822)) (q (w 0x4423d88590006 0x179a008cadb005e 0x14743f9402f8b8e 0x3043fd407b8ffe) (w 0x1c84008850510b2 0x1d3406f813080fb 0x21643c187fd0182 0x96c03e87210022)))) (q (q (q (w 0x147416187f280fb 0x218c3ff8745069a 0x4442c872100fa 0x1cc04b81c28023) (w 0x1fe203ec2c30822 0x39400740118022 0x1e0c4a38720812f 0xf9c33840118022)) (q (w 0x96c008409d85b2 0x1f6407a87dc8023 0xf043ea87d70fa6 0x2d623c80f48147) (w 0x1bc443b890b0139 0x24cc256805300aa 0x1e42029c2d907be 0x18cc1ef8797016a))) (q (q (w 0x87a02ac7930c4e 0x24c3c1409d8022 0x3064bf8209013a 0x91c01386070779) (w 0x5cc06f86ab15fe 0x82431980278fb6 0x822074c0110182 0x9e00880c1004e)) (q (w 0x28e3ea83df0145 0x104c12386070771 0x1543c540f581be 0x189c05180f504ae) (w 0x4406080e9004e 0x95c3c740278412 0x44424809300ab 0x28e01382090fae)))))) (q (q (q (q (q (w 0x1f5c05180f500a9 0x82400880271092 0x24c4b88784804f 0x9c10480111026) (w 0x3d412b878480ab 0x9c40987d100aa 0x9e29482090022 0x9e01385db0139)) (q (w 0x1560bf81850ecd 0x24e1ef83e30f09 0x4f204ec1850959 0x57405582650296) (w 0x3a055c60f0147 0x424184829b02b6 0x1a741c940c18716 0xa6a074c31d063e))) (q (q (w 0x1144074838b155a 0x1594060828e81d3 0x4e409d83d30c1e 0x62c18e8adf0156) (w 0x114425f838b0986 0x3a607488208183 0x141c26585430d49 0x182c42485d3056a)) (q (w 0x240c2f182d31082 0x204c1c983d30452 0x20b456f80c102ba 0x1e4c07483a10006) (w 0x12fc1b1831d063e 0x11442618191031e 0xe4c2ce85ea8183 0x1144305831d063e)))) (q (q (q (w 0xe2c28f829a81d3 0x30422880e901eb 0x11442618191097e 0x4412d87868183) (w 0x96c3c440e98006 0x13a40d8800e8237 0x4241e983070612 0x3a41c5829b0236)) (q (w 0x4e425f818f0182 0x62c09d828f02ba 0x183c30581fd0986 0x8640f1413188a2) (w 0xc7c1e985e30cb2 0xe4c2d0859b0236 0x5740b0815f0262 0x3a418e831f0276))) (q (q (w 0x130c0c8818f0182 0x182c30781fd097e 0x2b7c08d413188a2 0x63c06080e90262) (w 0x1e02060c4510986 0x304261819b11e6 0x3a622884bf071a 0x183c13281490249)) (q (w 0x2b7c05583d30616 0x114426184bf0182 0xa0c12987e48157 0xd2429441318006) (w 0xa6c2b28131051e 0x3a40ca80ab0c1e 0x12fc1c584c3063a 0x9543c140e988a2))))) (q (q (q (q (w 0xe340cd84c28263 0x341784139897e 0x994051813d07a6 0x2b7c051c5e30c1e) (w 0x130c0ca80c10277 0x1fdc0748451063e 0x52c307415d8006 0x57e22884c315be)) (q (w 0x57c08dc0030235 0x57406084c30336 0x58622884bf0722 0xe4c0cb813b0235) (w 0xc7c074815d02c2 0x114426184bf063a 0xc7c05140e98182 0x2b7c06084510986))) (q (q (w 0x28e00187f702be 0x2b7c307814b0335 0x28c1c680f5105a 0x30422884bf0986) (w 0x20b2051c0e90006 0xc25f80f50156 0x2ae22880a301d2 0x20b404fc09f0a51)) (q (w 0x66405583930276 0xc07480a3032a 0x12fc261831d063e 0x522051c0c108a2) (w 0x114436d842904ca 0x1144261860f0fea 0x28aa051c0a30182 0x124405140ab856a)))) (q (q (q (w 0x18042d986048183 0x3d622b84a081d3 0x280208dc50b0a41 0xe5c1ec80ab135a) (w 0x5260d889868277 0xfda0a5c42f0631 0xc3fa415d81c6 0x1e74123415f8fee)) (q (w 0x58611c826704f6 0xc20b9c2730061 0xf7c05a403184ea 0xe742418a00816b) (w 0x65e2008ae88323 0xb641b883df1311 0xefc21580e88363 0xb3a0fec2af09a6))) (q (q (w 0x5f453f4205959a 0x8262178a5e82fb 0x15bc2f681f10b29 0x5720f8c5450a06) (w 0x14cc49c415d88ba 0x83e20783b6841b 0x2cfa10cc5cf0d61 0x11c4253421d8ade)) (q (w 0x253408d421f86e2 0x8a61cb83d9074a 0x16ec2dc85b300ed 0x8be06e83ba80ef) (w 0x2cb203bc0770bf5 0x138c1dd42378892 0x170446c4255959a 0x173c32482410b7a))))))) (q (q (q (q (q (q (w 0x8d61eb82348483 0xe92142c43b10ad 0x174c46188731182 0x104c10289f28513) (w 0xa2e23d81b0840b 0xa7a147c17f08d9 0x61c0b241f783ee 0xa6e31c8ad882cb)) (q (w 0x1eca117c2c5045d 0xe0c49d429f81b2 0xce1638033062e 0xee2159c0d30771) (w 0xe6c40142c788ba 0xc6c18f846a859b 0xb9623c8a4e859f 0xee2178c3530729))) (q (q (w 0xe8421584430f3a 0x2344161820c860b 0xc1e06a8120841b 0xc5a184c2a31439) (w 0x4ac0ab430b866a 0x55e31988dc8257 0x152417e81e51565 0x173c1ed41e58b8e)) (q (w 0x1d5c43442fd8876 0x242c44588188637 0x2a4214431d8ade 0x11f41b284a68153) (w 0x20e0fd8082863f 0x13ca0fdc0dd13c1 0x187c535820704ba 0x2a41db425d8bda)))) (q (q (q (w 0xcb62e286668153 0x28e2197c36508fd 0x16221a1c87310f6 0x1734104434782fe) (w 0xf1c2df80368413 0xd264858877079a 0xd2e3c380030f11 0xd3641080031059)) (q (w 0xc5a04bc0d3012d 0x16a15fc2bf070a 0x11640a1405b8202 0x50e20488d08203) (w 0x2aa1a8c5cf0c89 0x144c01740ab8ba6 0x876285821c805f 0x81209dc5d30275))) (q (q (w 0x103c106420581be 0xbf61eb82fc841b 0x3ea144c2b50511 0x1ac01940fb87ae) (w 0x1de2e980768067 0xd4e03984170629 0x14043ef82130e99 0x63c10b82da8427)) (q (w 0x84a10bc4170a52 0x218a109c2530742 0x82c2ef81c7068a 0x14040d681d303ae) (w 0xbea16dc52900e6 0x1adc40282db0bbe 0x23410b879f0f6e 0x84c12988030fbe))))) (q (q (q (q (w 0x2b6c00080030a52 0x1fcc28787fc811b 0x85e0ee82908427 0x1d7408889270791) (w 0x11e42b789b91162 0x17b419b411187c6 0x201418487fa8523 0x22d437642db9006)) (q (w 0x1a41834337872e 0xc3419c8a6280d3 0x4dc2298428860f 0xce62278aac826f) (w 0x2afa1a2c2e909ad 0x63402d4355889e 0x4142028afa80b7 0xd7e06c812886af))) (q (q (w 0x21cc2a881eb0659 0x11e40ec41eb90f6 0xa7614e8b3e83b3 0x276c226804b001d) (w 0x111410c432d824e 0xd640f942198a9e 0x65e0cb852883e7 0xa640ba84810519)) (q (w 0x1dc4df80aa86b3 0xd961b284ac80ef 0x10fc25383270bf5 0x4ce099814e864f) (w 0x11a0a7c03f038d 0xecc126404786b6 0x93631b890e838f 0x2a4217bc2f71371)))) (q (q (q (w 0x10ec1d4435b80c2 0xdee23c82fc86d7 0x9bc1038039126d 0x2dc062828d04fa) (w 0x17b41728b15151a 0x175c23c837b0c86 0x16a201cc43b072e 0x125409b42078ada)) (q (w 0x9f6030800e826f 0x237a034c0690242 0xa3620b80df08b2 0x2a0c5a48357001d) (w 0xcfe19f856a86af 0xd86171849706c1 0xe0e3d2808d0f45 0x1e8a1c2c48110d1))) (q (q (w 0x3a1c8c43b0886 0x10fc341401b8036 0xea623d87b68727 0xeb62f7847110fd) (w 0x20ba180c5cf0601 0x15142e6887310f6 0x173c2e6881a875f 0xece1a3879e8763)) (q (w 0x173c1cb83d706d5 0x92a1b5c0031006 0x26fc14843bd81a6 0x91e12387de877f) (w 0x15141a181fd075d 0x17b41ac41fd90f6 0x244c133834e8687 0x9ec05c434f8876)))))) (q (q (q (q (q (w 0xebe1d786f28173 0xf2622a84630641 0x10ac2248aad0fe9 0x26e43ad887b0bfe) (w 0x30c40285d10bda 0x1f7c3fe87ff0f3e 0x28821e5c5db037a 0xf3640287fb04f6)) (q (w 0x222c40287750ff9 0x1fcc1e583cd0e92 0x176c2ec846f1006 0x223451043cd8ffe) (w 0x1e7a1f3c77507b7 0xf9c3fd43cd879a 0x9443ef81bd0ef2 0x20143ff880308de))) (q (q (w 0xcb41a943f18bb2 0x12dc3c1832d80e6 0x10541f880a50966 0xfc61e687f30a7e) (w 0x12cc18a82d305b5 0x22a40de80630ef2 0x3c2ec87f30a7e 0xf3413380e112ae)) (q (w 0x200c1f882750fbe 0x38625280f70ffe 0x177440380031011 0x18d405280e10736) (w 0x2963f98a0301c2 0xc4c1b182af10e9 0x1e0c070c07306a6 0x1514281830905a6)))) (q (q (q (w 0x105429f84cb0b9a 0x176c3fe87fb0ade 0x1fcc2fb820d0fe6 0x3e4190420d8b16) (w 0x18d422d80a30202 0x1054052820d1006 0x17741a540a38fe6 0x382052c6351352)) (q (w 0x1514281830905a6 0xde2070c56f0996 0xa64246876d02e2 0x224c19687b7071a) (w 0x267c0ac844d01d6 0x3ae03984150a7e 0x6540c789b50795 0xcc2ee87f701d6))) (q (q (w 0x174413a80e10ff6 0x162c20a853f0472 0x3843fd40339006 0xcc3ef81bd0762) (w 0x176440184150a7e 0x2943c187790fe6 0xce3f9853f0146 0xcc05d8ae90f21)) (q (w 0x291a019c7f3082a 0x2012051c4cb0a06 0x4a019c5d90066 0x444180401385be) (w 0x17b421d83ed072e 0x15240d08270814b 0x10ec1d240bb8442 0x4ba070c39707ae))))) (q (q (q (q (w 0x127c04840eb858a 0x3e649187748123 0x1f7a080c50311a5 0x38c3ef411182ba) (w 0x5661c3824c81c7 0x1f7a0aec47706c9 0x2a3c46440d781ae 0x17bc21789428343)) (q (w 0x69e0d387de837b 0x1f7a106c2450fbd 0x37c3ef42458492 0x92612587de81bf) (w 0x1f7a073c23901cd 0x32c3ef40cf819e 0x34e06987de8197 0x1f7a06dc0db0fbd))) (q (q (w 0x6ac3ef40e581ca 0x92e14087de8357 0x1f7a126c2830fbd 0x8e40d941ad835a) (w 0x6de11c81b68367 0x1f7a121c2430fbd 0xa1c3ef4271914e 0xa0e50687de8503)) (q (w 0x1f7a143c97b0fbd 0x41c3ef432d927a 0x2e00587de820f 0x1f7a1a5c8990fbd) (w 0x29b43ef43538d02 0xe3654187de86cb 0x1f7a1e5cabf0fbd 0x2c943ef40ad815a)))) (q (q (q (w 0xfc657f87de879b 0x1f7a00ec01d0fbd 0x24643ef43f79646 0x105658987de8803) (w 0x1f7a20ecb490fbd 0x1b1c3ef406580ca 0x108653d87de883f 0xcaa1b6c36d0fbd)) (q (w 0xb843ef432b8472 0x47608e87de85c3 0x1f7a194c3290fbd 0x56c3ef442591fe) (w 0x5860b087de82b7 0x4d20a4c1490fbd 0x8143ef41358472 0x8e615987de840b))) (q (q (w 0x1f7a159c9f30fbd 0xd543ef4097812e 0x8de11b87de86ab 0x1f7a1abc3570fbd) (w 0xef43ef41c7838e 0xa3614687de877b 0x1f7a1a7c34f0fbd 0x1194190442d942e)) (q (w 0x2294535443188ae 0x10e61ff8a488867 0x4fa21ec24b0491 0x89c18d413f884e) (w 0x103416344278532 0x110623c81e6858f 0x1116221887d123d 0x111e2db85bb068d))))))))) (q (q (q (q (q (q (q (q (w 0xc82224c5e30ff9 0x2ad409a88950152 0x432054c14307fe 0x7dc106410d8262) (w 0x10c2d180950106 0xbac10a83d300ba 0xc82041c38b07fe 0xbac1ff889513de)) (q (w 0x1304041819a812b 0x2ad40a1838b0c26 0x4e2041c3ff076e 0x99456886110c76) (w 0x66a098c13d03be 0x161c0ee8211010e 0xc8458d8ac306c2 0x10c04181310852))) (q (q (w 0x3c04a83d1007a 0x178455a83b701ce 0x13bc1fc83ff0bba 0x2a2021c1430892) (w 0x29c44a83210922 0x50c1ff800d0472 0x20e0848096801b 0x10c0418ab501cd)) (q (w 0x252006c3ff001a 0x101c066800f020a 0x177408640438286 0xee4021800d0222) (w 0x2b6c5a9400d87fe 0x113c190889501fe 0x402021c00d08b2 0x1fec3ff8803077e)))) (q (q (q (w 0x85400d4083900a 0xb0c564801b861e 0x6e1da801a812b 0xabc04a85e10105) (w 0x178c00d87fd0776 0xc8458d8a5b092e 0x113c22d842b07fe 0x20e021800d08b2)) (q (w 0x42c01e86ff0a51 0xb8c44a80830086 0x225c007403d87fe 0x42400dc2e30036) (w 0x10c00683ff007a 0xf624b80830716 0x125c01e82ed0035 0xe2c021800d07fe))) (q (q (w 0x113c22c83210106 0x171c579400d801a 0xe00188028037 0x1eba01ec19900c9) (w 0x46426440438706 0x41409040839396 0x6ca04ac061080a 0x13941dd802303f2)) (q (w 0xf6c26d402389d2 0x51c12a8244812f 0x151403b40a781be 0x1de21d83e90a16) (w 0x29f2054c0d70251 0x29742cb40e781b2 0xc82080c56f08f2 0xce422c8b1b142a))))) (q (q (q (q (w 0x3c03081cb0586 0x426208822f1556 0xe54093808f03a9 0xb3c19a804b009a) (w 0x14dc03e81c30626 0x2aac007810900c2 0x39c0e58411045e 0x1a4403c404b8586)) (q (w 0x12e02582c30822 0x3a03ec27d062d 0x39e208822f1556 0x6a407985a50655) (w 0x8bc03e80790046 0x184189804d1556 0xb0c025852f0822 0x1e2011c0e71002))) (q (q (w 0x8c161841104a6 0x12e193825c8047 0x1e6303823d0659 0x2b2203ec5850b55) (w 0xdcc04e40d181a2 0xee01d80b2813b 0x23d2073c6b70005 0x124419040f388be)) (q (w 0x42e4de8a1c8213 0x9e036806f004d 0x2812037c42b0771 0x220a086ca21111a) (w 0x15bc485888b104e 0x6e1f2801a8223 0x1e4a055c5070155 0x29543fa412195b6)))) (q (q (q (w 0x4d64c187f48263 0x2363fa808d0fed 0x75c3e741398ff2 0x50e0d687ce827b) (w 0x91a0cdc0cb0489 0x41400741a98196 0x3860708002835b 0x1ff202fc05f0f9d)) (q (w 0x8c3f941b3816a 0xcc29441c38ff6 0x72e06c82c68067 0x1e620e9c1d30f9d) (w 0x1e2a0ebc17f02ea 0x1dc20bbc26102ee 0x1e2a0fbc7650306 0x3ca0c0c181030a))) (q (q (w 0x440af40f38c6e 0x43c56d41f98fee 0x84612d8800821f 0x7da10ac53d0f9d) (w 0xa9400141818302 0x78628181e083ef 0x8ba11cc37b0005 0x173c387422f8822)) (q (w 0x9564438002847b 0xa09dc5070275 0x10141ab425d85fa 0x5761ef815c84c3) (w 0x10ca05cc0b90005 0x141c101427d8b8a 0x58613a81608407 0x7aa152c3d9066d)))))) (q (q (q (q (q (w 0x175405d41eb8b8e 0x3ee23c80fa8177 0xeb201cc0390005 0x5c421342c7885e) (w 0x1e6304807882e3 0xae405585f90475 0xda43e780750996 0xa9437087110d72)) (q (w 0x1bb436e88730fe2 0x173c283839707b2 0x1f3a03ac2b50006 0x8c43e740ab8a76) (w 0x69e0d387ce8463 0x1f3a11dc5350f9d 0x14c43e742a58a7e 0xb3e29187ce8573))) (q (q (w 0x1f3a17ec5370f9d 0x8cc3e7430f8a4e 0x8b611687ce8467 0x1f3a036c06d0f9d) (w 0x1cc3e7407180e2 0x19e03387ce80e7 0x1f3a031c0630f9d 0x6fc3e741ab8356)) (q (w 0x7060e087ce837f 0x1f3a035c06b0f9d 0x7443e741cd839a 0x73e0e787ce83a3) (w 0x7120eac1d50f9d 0x7240da41c58392 0x7262178474836b 0xc5e10a8071146d)))) (q (q (q (w 0xe8a195c893023d 0x17aa19ac0ab0832 0xb641a443378156 0xd261c584388673) (w 0xd5e118822d03c5 0xbde3b0871305ed 0x3aa192c43b0649 0xc52004c0090822)) (q (w 0x422075c073042a 0x443c34109892e 0x17c00743618f2a 0x7e4502880286d3) (w 0xe0e036812686f7 0x494091806d0339 0xf4c0238168872b 0x5a63198336808f))) (q (q (w 0x6e60dc821b03a9 0x92210dc14307e1 0x4a21d6c0db0356 0xbcc0e943b580ce) (w 0x8c409e42f3827a 0x7340cd800e8463 0x4f20e6c05f00ce 0x6fc01f81e3034e)) (q (w 0x78e24b8884807f 0x169c2d6838906ad 0xae40a18ad2876f 0x1b24484800e8777) (w 0xfe01f81d0877f 0x17c1e8c067001d 0x1fd400087f687b7 0x16002831887f3))))) (q (q (q (q (w 0xffe00085e10fed 0xf4409e42138426 0xb8421e822d007e 0x50c0cd82b901ae) (w 0x84e10987f487a3 0x92045c08b0641 0x69c1184025844e 0x8c60c284aa834f)) (q (w 0x2a2203c54309cd 0x218c1ff40a9832a 0xbec1e88ada884f 0x10a621383ff04a6) (w 0x11bc23d816b0f6d 0x2bc131826504ba 0x12402a8245041a 0xbcc022823306ae))) (q (q (w 0x1fe43fb81d3027a 0x140456d814300e6 0x84c213842905f6 0x2342f083ff04a6) (w 0x2a2022c7f50bc2 0xbca024c41700e6 0xfe2026c1d3009a 0x3f41ed405580f6)) (q (w 0x177c022408d8252 0xcec2b48248808b 0x50c27384e9022e 0x7040ea40fd859e) (w 0xfe208bc30f045a 0x964022416b8e9a 0x8f40108350808b 0x288a010c87b1186)))) (q (q (q (w 0xe3c1a241d584de 0x37606e800e8427 0x8f61fe80df1599 0x97610a8073057d) (w 0x62404d808b0131 0x22c1c083208117 0x22e0c482330136 0x2663d580d90f1d)) (q (w 0x71204dc29f0f2d 0x2ac1d141898416 0x130c1c381088417 0xc82041c6370106) (w 0x18dc0ac80c103c6 0x78e0cc838282b3 0x79e0f3803b05ed 0x17aa131c2851049))) (q (q (w 0x8040f3426f854a 0x1bc437c85f50a92 0x22cc00b804115de 0x5e281856f095a) (w 0xe9a020c0671235 0x79e17e82c10616 0x49c09180c907b5 0xdf417180ea8193)) (q (w 0x100c5704201880a 0xa7e38f803a850b 0xafe28585151079 0x40c24c818f008d) (w 0x94417a8032808f 0x7440a7813c8583 0x1edc0188802829f 0xb7424486be83a3))))))) (q (q (q (q (q (q (w 0xb74244810a85c7 0x24a43ba42dd8bda 0xf741cb848d01e2 0x42c37189a481e3) (w 0x10441af410b85ee 0xb64288893285ef 0x33606680dc8617 0x61402c83730615)) (q (w 0x110c22388c880b3 0x1b404540dd82fe 0x2a4c06681288117 0x121409683228677) (w 0xd1622d834c8647 0x1eac3d980b50f41 0x110c498434d8f5a 0x1fe42ed81b286a3))) (q (q (w 0x1ffc4008b530fee 0x20021afc8050fe6 0xd7e1af83838bb2 0x63403684130675) (w 0xe1e5a987f68677 0x1dea1c7c4791009 0x20943cb87cb0676 0x1c9405984408677)) (q (w 0xde40128295052e 0x3340c6802b0eda 0x244498125024e 0x93c3db82a500e6) (w 0x30c28180bb02e6 0x1fd43c1856f0386 0x94445088050ffa 0xc17a85db16a6)))) (q (q (q (w 0x20041af8387071e 0x261c1817f0ffe 0x17441f182e51009 0x9ba012c44304fe) (w 0x1e0c127802b8836 0xe0c2fb80250c7a 0x20041c3800906be 0x263fc879f02fe)) (q (w 0x2004401839b02bd 0x17c066402596a6 0x27f4449889d0246 0x1b40dc40b3831e) (w 0x5bc3b689c10636 0x1edc24681710e6a 0xb6c3c1823b0166 0xb642fb82730c2a))) (q (q (w 0x2ce050840b0ef2 0x2842f682550fe9 0x200401282230166 0x2d4c12887f70012) (w 0x22012c7ff0fe6 0x1e7c01288010582 0x1e3c20987e28013 0x962ed884b04a2)) (q (w 0x4a2059c2c3041d 0x104c0b2818707b6 0x17643cb809b0f96 0x11bc05dc4670282) (w 0x30e05a828b0362 0x5d40c285d90675 0x30e05a80c3019b 0x2ee237847b0175))))) (q (q (q (q (w 0x46c1cf8015000d 0xce4496885d0cf2 0xb437886f510ee 0x142c16c8933095a) (w 0x334003c3df06e2 0x5605a80c30176 0x5445087e30f05 0x243fb80250006)) (q (w 0x2d4c12887f91002 0x61c04680c8802b 0xae0a8802a8177 0x1c14540c38f2a) (w 0x5d423d80c3102a 0x36420980bb0f92 0x9443fc80150f2a 0x20043fb8009004a))) (q (q (w 0x1fd200ac24f16a6 0x2d4c3fb80258006 0x163c3f14015802a 0x214440f82510f22) (w 0x1fdc0018009002a 0x1fd200acb531002 0xc00a80c3859a 0x564008b530fee)) (q (w 0x3a003c0070361 0x10c2031c06b00c6 0x2cc189812f05ce 0x176c16180d100c6) (w 0x2ea035c40f054a 0x1e3c04c87c30826 0x200204cc1410bb6 0x2ea059c2510b22)))) (q (q (q (w 0x2ec3e540cd81b2 0x17640a087970136 0x11e440080b30137 0x2d4c3fb87f908f6) (w 0x1a068c00904a2 0xc40ed411b82ea 0x2d404d40998132 0x20043f980990236)) (q (w 0x1fe400a87f70012 0x2cc0688b5304a2 0x11ec23c809a8133 0x9443fb840f0ff2) (w 0x20045a980090132 0x1fec1f380a08137 0x1ac04d82750ef2 0x5400488010132))) (q (q (w 0x1e0a035c24f16a6 0x1bc0d040998386 0x2ec3e2817508f6 0x9d41d0858f0ba2) (w 0x243c880d9002a 0x20042ed884713ce 0x1fdc035881107be 0x93c5a982510ff2)) (q (w 0x1bc127802a80df 0x2004128806b0f22 0x1e0a035c0150bee 0x1ac00482510396) (w 0x1be3bc880080d7 0x6943a9854d0649 0x9d41b582411202 0x16e414e409b8876)))))) (q (q (q (q (q (w 0xc942ff81d50a9a 0x1b74370887b0e22 0x8a4158850b04ea 0x6bc23885d106e2) (w 0xda059c43b072e 0x21ec48585ff0b72 0xb418186b50d66 0x26c58c80b30dda)) (q (w 0xfd418c86770cf6 0xac415b847108ee 0xe5c21d8229035e 0xb641b883df0fea) (w 0x1fcc13a85d10a16 0x1fdc3fc801500d6 0x1fd2016c06f16a6 0xde00a806b00ee))) (q (q (w 0x47c02d8ae51291 0x8d4057819f0f72 0x1b40c9836b1566 0x1dbc46687050df2) (w 0x8fc3a78753055e 0xf5c21d83250146 0x140c01b88070f0a 0x24037802d0a8a)) (q (w 0x1fe400a806b0ba2 0x93c5a982510fee 0x21ec1488374805b 0x1d6c1b782df1186) (w 0x2dc06280f90d7e 0xc0423c82e31656 0xf5c1cb85ed0ade 0x1ac3fa40378876)))) (q (q (q (w 0x93c2fb802a80b7 0x282015c5db0f1e 0x16c400802b006e 0x9445a987f90fee) (w 0x1ffc00a802d05ea 0x2ec06a88928057 0x1edc20c81950192 0xb641ec81550f06)) (q (w 0x16c3bc8033072e 0x54015838704a2 0x2002004c8010012 0xac11180090142) (w 0xbfc2ac89528013 0x1bd4283892d0ff6 0x15c1b9817d1266 0xf8c3fc401582f2))) (q (q (w 0xb600180c28057 0x17aa019c4710379 0x18cc4014037818e 0x1e0a02bc0091002) (w 0x3343cf405b828e 0x37458b841300d7 0x1fdc02b82d908f2 0x94400480ab00b6)) (q (w 0x20140378b531002 0x18cc40281d10fea 0x200405587f500b6 0x15e12782510012) (w 0x15c31680ab00b5 0x1fd4400800904a2 0x11c423b808880af 0x15e127805680ef))))) (q (q (q (q (w 0x26e5a9838f0fed 0x200400481691005 0x1edc1a3806a8147 0x20143c180310bda) (w 0x228404d80a30ba2 0x17643fa825100ae 0x2202bc24f1002 0x20043fc840b0416)) (q (w 0x1ae02b87f90446 0x2004128809f0f0d 0x15c3fc806b0012 0xb640fb880480af) (w 0x15c3fb806f00d7 0x1be40085d916a6 0x1bc3fc83350f05 0x88c004880104a2))) (q (q (w 0x382037c06f0ff2 0x1d3c18b88cd055e 0xe44be82d30302 0x175c3fc843b03ee) (w 0x2403782750f0a 0x9443fb80570006 0x1bc3c28a0316a6 0x54c12888010012)) (q (w 0x1be127880104a2 0x223a027c04f094d 0x11e401c897d0552 0x9d421d85d70bda) (w 0x2d4c3fb80570006 0x1fe440085d9100a 0x24400806f013e 0x15b401a81b68073)))) (q (q (q (w 0x222c0758b2b009a 0x247c222874906c6 0x1edc1e7879f02fe 0x133c0398031045e) (w 0x1fd404c87f31006 0xf7c1eb880508f2 0x2c5c19a87f902d2 0x2440085db0156)) (q (w 0xf545a982510fee 0x20042ec824f0072 0x10bc10f400984a6 0x1fdc2f088048063) (w 0x21342f08828806b 0x15e0fc88028073 0x1be40485e1102d 0x52a04dc0451049))) (q (q (w 0xc1b0409f887e 0xc3c03983488147 0x1b44f6876c815f 0x3d404540b380a2) (w 0xf0c0c889cc8117 0x2ee00483ba816f 0x27ec061c0090435 0x1fda063c5dd018b)) (q (w 0x32606388030022 0x243198413014d 0x8e0118801019b 0x176c0e181b30ffd) (w 0x8e2678023018a 0x1fdc01180a10189 0x31c06480c307f6 0x31656d80239006)))))))) (q (q (q (q (q (q (q (w 0xde11d8633006d 0x2411d81431249 0x3160628800818f 0x1a064c0230f05) (w 0x5dc3fe87ff08f2 0x2842ed87f30ff2 0x177401b80c70fee 0x200c1cd84250046)) (q (w 0x32412b8009018a 0xe7421b8322800f 0xde0ba828a8047 0x31600480d30489) (w 0x19fc456850f0671 0x5740ec809f085e 0x11e459583270952 0x1ce443d83e50b8a))) (q (q (w 0x1d0437c87371116 0x30c56d409f8bda 0x53a064c80104b2 0xb2410b85690b3e) (w 0x91427484e701c6 0x50c11d820d0bd6 0x3242ed80070bee 0x8b401f40d18012)) (q (w 0x1e7c00482810496 0x2d423c87ff01ba 0x1174216403f85b2 0x28406440d38012) (w 0x150417c87b681ab 0xc1402c80dd0686 0x5243fc847907be 0x1c29680d50536)))) (q (q (q (w 0x133c04c82d901be 0x1e0c20985db0ffa 0xc2a06ac0090192 0x1440b681870752) (w 0x3661ef81250246 0x28206ec8890191 0x3c3fe87f3007e 0x3140e381490126)) (q (w 0x30c11d80c701a2 0x176c06e80070286 0x1eda01fc0090192 0xde0768893006e) (w 0x1440b683510f3d 0xf7c092812301b2 0x1461b882d90a22 0x14401b82cb0565))) (q (q (w 0x1e0c3ff80df0826 0x95c04c87fd01aa 0x1c26780dd007e 0x1e00480c90bb6) (w 0x324068840b0ff1 0x1e00383fb000e 0x23ba01bc40705dd 0x67201fc00710b6)) (q (w 0x1741ab85470122 0x4f40e982f30642 0x178c03980ef009a 0xf4415c81430402) (w 0xfa441040518012 0xfe42d803f00bb 0xbca028c40500a1 0x472048c00f00ce))))) (q (q (q (q (w 0x1c1e8846900a2 0x2425282b90286 0x1463fb80bb0242 0xf4c047c08f05e1) (w 0x13409e8105062a 0x1cc13081e70122 0x50c0cd85e305fa 0x17440940938012)) (q (w 0x1c1ea809310b6 0x1014049405d894a 0x6fc196820c8127 0x30e004805f03a6) (w 0xeb40e981c10659 0x30c007809100ce 0x2d32061c0090336 0x5fc239816306e2))) (q (q (w 0x1fcc3ff831f0ade 0x1cac09a87fd0f3e 0x179c3a0873f0df2 0x1c26787f50b92) (w 0x14041678801006a 0xca402e80930186 0x18fc3fb81431006 0x17600484a500a2)) (q (w 0x59c18a8333011d 0x24409e81d3009a 0x178c17e807304c2 0x23e00481430336) (w 0x129400383d5007e 0x23e202808e807f 0x1ce443d80370069 0xe442e280190bce)))) (q (q (q (w 0x5fc4a24019800e 0x173c2f6837104f6 0x208442a884f0f5e 0xb841c887f30032) (w 0x24402f81d3037e 0x17dc07e81430336 0x1ca200cc009000e 0xb5a01bc5f70262)) (q (w 0x3a446d81e90b72 0x214c0108a270bfe 0x2094131806f0072 0x9240ff8267006e) (w 0x17dc00380d705c2 0x1cdc485873910f6 0x17142f387410df2 0x281c39440218012))) (q (q (w 0x841c880350bee 0x642808801000e 0x1742fb803f01fa 0x1440478143000e) (w 0x6600484a50fee 0x62010c2cf0185 0x6609087f70bc2 0x35c0c3810700d1)) (q (w 0xde0048103080a 0xeca00cc9fb0031 0xe61f084790bda 0x2ec40189e3100a) (w 0x64003804507a2 0x9201fc2590012 0x7040e94051800e 0xbf4039886305c2)))))) (q (q (q (q (q (w 0x171402a83f90072 0x50c1e0800700a2 0x1c02288050012 0x1e0c00c803f04b2) (w 0x92200cc10f1002 0x200201fc0091652 0x1a4c4c740198032 0xc44440518f0e)) (q (w 0xb54003853300a2 0x14600c80071006 0x264202ac0070fe9 0xd1c449879f01ae) (w 0xd0c2f684790f6e 0x1fdc1eb815b100a 0x14cc20d85dd0bb2 0x14402a843b0b9e))) (q (q (w 0x1463c180090032 0x1543fe806b0fe5 0x176c2ee87f70bb2 0x3a028c01900a2) (w 0x35c0c98a9b00ca 0x17740af40558012 0x17600c80071006 0x17b41728267007d)) (q (w 0x17642ee88050fee 0x4c400c852d0286 0x1c3fa85cf0bee 0x97c2e1403f8012) (w 0x3ec13c84f5052e 0x7dc4ee8b150162 0x17b423c823905ca 0xe5c0c185cf07da)))) (q (q (q (w 0x95c01f405f8012 0x1c3fa83ed0306 0xfe3ff805d00a2 0x62028c1510179) (w 0x57c028405d8bba 0x162c25280070bba 0x1463c18019007e 0x1743fb80b50141)) (q (w 0x176c3fe80510fe6 0x1fda028c03f0032 0x29405040038006 0xfc2ee87f70006) (w 0x1c3fa85db0ffa 0x83200cc01900a2 0x24122403f8012 0x176004824680a3))) (q (q (w 0x32a032c00901c5 0x2406d40698012 0x1be00480e480d7 0x90a047c0090499) (w 0x2413840938012 0x2c600488e88143 0xa1a05dc0090505 0x2419640bd8012)) (q (w 0x31600481068187 0xd2a005c0090015 0x241a940c78012 0x32e00483648193) (w 0x2b2068c0090719 0x241f840ad8012 0x76004801c81ab 0x100206cc00907ed))))) (q (q (q (q (w 0x2420a40db8012 0x386004841c81bb 0x1082071c009083d 0x241b640e58012) (w 0x3be00482e081d3 0xca207ac0090239 0x2421240f98012 0x41e004820481f7)) (q (w 0x8da087c0090609 0x24130411b8012 0x4be00483bc823b 0x10b209ec0090519) (w 0x241e641418012 0x5260048354828f 0xf2a067c009019d 0x241a7414b8012))) (q (q (w 0x35e00480d6829f 0xf206fc00901bd 0x2403c403d8012 0x50e004814280f3) (w 0x6aa0a8c0090351 0x2405341538012 0x556004819a814f 0xeb20adc0090399)) (q (w 0x24024415d8012 0x2a600480a88093 0x3f20b2c009034d 0x2411e40fd8012) (w 0xbf448480908013 0xfa048c14302aa 0xfe11d80f50346 0x224c00780690245)))) (q (q (q (w 0x82068c35b01a2 0x1c07e40218286 0x50c00380f481fb 0x3d20b3ca030572) (w 0x50c15c8155077e 0x643fc87ff000e 0x643fc82230f06 0x3d62ee880104b6)) (q (w 0x4e440083fb02cd 0x1fe43ff800701ea 0x38c00740f58032 0x13dc16983d3020a) (w 0x2a5430e846f0b72 0x38e485888b0ade 0x10d41cc812d0845 0x15d2096c5f3090e))) (q (q (w 0x26c410416786ce 0x2462f180908137 0x65405480410245 0x268a020c40301ae) (w 0x2443fc416982f6 0x8407e40918032 0x1eda010c0f50b16 0x38c1498735008e)) (q (w 0x179c39b80210ffa 0x2443f9807b07de 0x200402280350b92 0x162c0a185dd02aa) (w 0xf0400387f501ea 0x643fc87830806 0x8600c87f90446 0x84022c5dd0421))))))) (q (q (q (q (q (w 0xc7414f81108043 0xfa023c88b0ade 0x57c07a858b0286 0x1c01081391002) (w 0x643fc82230032 0x661f587f8800f 0x7140c481dd010d 0x25403088bb033a)) (q (w 0x9940da812e8043 0x36c056813f03be 0xd74010403f800e 0xfc007810505da) (w 0x2406f80d906fa 0x16141c083b68013 0x23c3038609033a 0x7ec0ae81290186))) (q (q (w 0xf2406f8201149a 0x672010c00701b6 0x7ec03c81290702 0x24526838900ba) (w 0x36c22a83c90042 0x4a2004c00701be 0x29340fd815d029a 0x10c41fe80df0402)) (q (w 0x25f2010c00701b6 0xfe0038759140e 0x21043d785cd1589 0xe1201fc007007e) (w 0x1edc030c6150e6a 0x10ac01f87491116 0x27ec010403f81b6 0x22010c803007e)))) (q (q (q (w 0xff401087e30bc6 0x1fe43fb87ff0242 0x8629282128013 0x2610880090fe9) (w 0x40c580801d1499 0x1c06f80bb07fa 0x47a01fc783003b 0x35c0c3815306d2)) (q (w 0x1e608180f9018a 0xa201fc03f0fe9 0x224c0408153058a 0x4940b28187031a) (w 0x1cc10a825d01a2 0x1fda014c0df0822 0x260048211007e 0xfe037815300a1))) (q (q (w 0x48c028c14d00b9 0x3c0a683b480df 0x1bc08280ff00ba 0x1be1fe80db01be) (w 0x3fc00780d90fe5 0x740378395020a 0x11b203dc0df07fa 0x1ec1f98371003e)) (q (w 0x3fc00780d90e8e 0x1bc0eb8395020a 0x36c1fe842b003a 0x27ec003858b01be) (w 0x1fd4400800915b6 0x4d2004c7f90fee 0x184254880301ca 0x1cdc44581750902))))) (w 0x762f387410df2 0x1a403588f1166d 0x101410a8073024a 0x1f800e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,14362312789),(2,4169369527510876241969),(3,229),(4,1117015861413724244),(5,1026939476592099475),(6,123709488275657),(8,139102516093015),(9,2576145825245690548119166274306087),(10,2821372338365536818223564115956128616642977809),(11,21103786600416929169931186185733210144),(12,123153423212629),(13,1693419987123494985),(14,4300249684014034863545988302962719),(15,72845713686606735073263656),(16,8892371093252916584593),(17,15385147557460805148701),(18,14228095063),(19,76472970765273749857050711),(20,8892290020760223948840),(21,123151275712537),(22,136904298168407),(23,1693419987928916056),(24,871547570758171730546591981641),(25,309520072249192119220941848608),(26,1032278),(27,968384431474843801),(28,47152793000981741699866711),(29,2619698892536864374823),(30,1013428673683005573),(31,14295277608),(32,1013428124195692584),(33,9150598488138068492316),(34,1761305),(35,8376949637234110162465494497853480),(36,1013420427614298152),(37,34897589212001704645227602151959151826859536793661),(38,8560325187527941095464),(39,479173402472374387412853216628885416378401),(40,121506840682644),(41,141574580437472461531079393268393857777689),(42,972863841443659921),(43,14362312825),(44,255044968012298241844965613585),(45,1153058409375506456),(46,1540244),(47,314474552710815725917483737113),(49,110510717607976),(50,14295474325),(51,84121834528808),(54,84122371432488),(56,110510650499112),(57,110511187370024),(58,3800484190580992712726),(59,59485508672314747789378245865685745737),(60,9335020862638629527592),(62,72846488539933675336630447),(63,1720444884832100399),(65,76473450434699700238737568),(66,38387564200851427920691238),(68,59485508672314747789346716269643661385),(69,631422265675204855669281923112),(70,65287897933450026016735272),(73,12684927125),(75,38388006967746293205024828),(76,117104699834392),(77,136353669955668),(78,12986944728738331959313),(79,62642445476905408232631729782390063136),(80,120960776315033),(81,684615321202122776),(82,314474553079777631738218061849),(83,9445854480808057307289),(84,1013428673951506568),(85,136905372803112),(87,72846304040971588737376296),(88,10268876884),(89,6653009201059647979803269803835432),(90,4685981958111478079561),(91,487341176503724750673597971853362661376044),(92,572004987136352281),(94,1417364),(95,34156213156237184156237841),(96,9445872500154771898583),(97,16980091054),(99,118761551634565),(100,139104261480615),(101,14295613597),(102,9335174030109695344793),(103,10537312403),(104,972888031169339545),(105,123709555384477),(106,14295531673),(107,10537345173),(110,14295531677),(111,14295441557),(112,972895727750684819),(115,572004987136368669),(116,44734867556757390949580888),(117,72845750562080487002808360),(119,95668518756505),(120,314474553079777626240525262873),(121,1139543211977056444),(123,136903761068104),(125,16980287645),(128,21103786602893413711402746301108322336),(131,9187505486533808562308),(132,123710025162956),(133,2576145825548512433958216142610502),(134,38388006967745192753856543),(135,7969952790684185141341),(138,2353017031849037980187035609276436),(139,1085494515534463016),(140,139103322218702),(141,4612231009513341788189),(142,118210990178457),(144,16644243480),(149,389298647768720209674456344162082752798742),(150,15385156564659925671965),(152,138552692973661),(153,66496823753066854013362316),(154,116558702321757),(155,123709756268701),(156,117661972242528),(157,32644797613789417134792777),(158,1013427027905683609),(160,120960776315037),(163,1139534415213011097),(164,123709756711065),(165,123709823819929),(167,1032479775533247790653750550596),(168,12617719955),(169,11074052136),(171,1139547611097374921),(172,76473450434700800018809047),(173,128103373414440),(174,103364361756712),(176,84121028821053),(177,106389051190796770332639261),(179,111225861386504544098787376),(180,11806425148020893130769),(181,1026938377013362809),(203,136905372737751),(214,968358042658816132),(217,8486074293187987038281),(218,1026915284114505769),(228,106390084249004992301891615),(229,123709353599129),(231,792724804889280552),(240,13208377720165559361615),(241,8302007694811517296680),(242,911231467998003576728762228781),(245,1032480380771010924905849700397),(246,37480832969667857997201445),(247,38388006967746293205024816),(248,38388006967746293205008432),(249,5192920853160968408155732638793927),(254,8458299659200478544801664596746300),(257,272377942209317940915126026313),(259,633901471333126026384050061423),(260,14020088505353087230043),(264,2031641),(266,132506789158952),(268,309521885785481981305895362633),(270,108203546837467422681391177),(273,1843241),(277,77380144848943670346776751),(278,132503030849576),(280,299616552525263439123748421649),(281,132503030603816),(302,72845750584600684364242984),(308,945824577910272770929064509484),(318,38388007003778938716274776),(322,1013428127551135879),(324,1032473428561973812063675949092),(327,299616552193190517850537328669),(337,13245334270803194994789),(338,136904835670056),(349,13134590742770001485897),(350,255046177048825345263880806473),(351,1035953266204942409),(355,309520072655047512089650978848),(360,9335137996365679403184),(366,38388006967746293205229647),(379,7859218286896838025352),(381,126459139006569),(387,574473095154568256077478568134),(388,4686036006804967432262),(392,102763306808175503287689289),(399,106390158035981836896297033),(403,7708187196958725059795520710180941),(405,5903674260050381176964),(407,106389051190797869844267039),(408,113945944521174806136946767),(410,1121528813467148328),(411,1153058409979510824),(415,1135037413527888044),(418,9335169517714511937656),(419,37783433390982036238041117),(422,628946083992553136999522557980),(428,4686022487209253994527),(436,689131016531509288),(445,14094276312461463969823),(457,314474553005990655443782287404),(461,139104932864213),(471,106692315775973391331721252),(472,125358553669749),(481,13208364209366677250121),(484,139103053717710),(499,38388006967746293205286972),(536,121510330744989),(548,1761382),(550,972865490711109768),(566,299616552193190517850537328672),(600,1139534415749677217),(826,3547423),(835,222109872152620),(837,314474552969101674194794111049),(851,3547457),(861,3514697),(865,3318097),(881,3514711),(892,3514721),(897,1032474637598514425730978979908),(901,38388006967746293205008422),(904,3481959),(906,125358553636981),(913,125357748035653),(917,3481969),(918,972865490711134341),(930,131956697145449),(934,125357748330601),(956,2039910),(1051,309521885785522518650746675232),(1071,123159664599129),(1074,972864940955304081),(1075,77681785940487368946647176),(1081,3416421),(1083,3383639),(1085,3416445),(1093,3383679),(1096,38388006981251043833643039),(1097,87421443301508),(1104,977347095474798616),(1105,977347096280104984),(1119,1153040259916300328),(1121,3416405),(1134,1153058409979486409),(1142,3320765255823988736044),(1144,968384434159108228),(1154,3449209),(1157,3383655),(1163,981903480318443668),(1165,118207768879236),(1184,1711436585663037499),(1196,131956697178221),(1222,76473745654672370307825840),(1223,1153058409375408281),(1233,11806425148020893155345),(1235,314474553079800153585719427120),(1257,38388007003775639510253630),(1268,102762974748767778006278212),(1277,2031657),(1279,314470925933311828438882189343),(1281,136905372737737),(1283,16912711741),(1284,1135033560404377661),(1293,1909596069181636702),(1296,14020097521898996146236),(1300,114861087508177387602452557),(1312,8560262138234951237713),(1317,132505782591689),(1318,8412688192242478907524),(1320,111225787599528250737033264),(1324,8458074323888559693652228924153924),(1328,574473094970082794893887996036),(1329,574473094970082798742581878982),(1335,107599010100150317097787465),(1336,1067478469435760772),(1340,309521583664748079435978833952),(1346,9335065929974743072916),(1349,1693419987324805193),(1355,14093884491596093464607),(1357,972865490711117959),(1359,12986944725439730024479),(1363,2089062),(1370,120960776315013),(1389,1245305),(1406,8302007697010741919892),(1421,123709689569481),(1424,106389936675054052161806368),(1435,574473094970082794893888102536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xc7c0bf816303d9 0x4d43cf87030512 0x27a40a7880300f2 0x40c00f87230fe6) (w 0x230c37c801d0f6e 0xe842f387390e82 0x1c3ff87fb0b92 0x54c077819c80c3)) (q (w 0x2cdc09481170206 0x1014039801f14c2 0xbec3a6802105d2 0x2b6c3ff80610a02) (w 0x2400c83a113f6 0x1db2010c7f9000e 0x47409a818d0462 0x1c2c58745006e))) (q (q (w 0x4d4147879e806f 0x29641b8880300f2 0x1edc01b87230fe6 0x1d14017801d0e72) (w 0x27ec56d87fb0ff2 0x641d080210b16 0x200400380090b92 0x54c00740098fee)) (q (w 0x1fdc2ee80088033 0x7620880a08013 0xc54010c1f30641 0x854039825d1496) (w 0x45c0654037800e 0x15e1e0805680c3 0x1ae00480699002 0x2dc361804f1641)))) (q (q (q (w 0x1be419386870726 0x21ec0f588771216 0x1cdc3a082950af2 0x179c4e9827d0e72) (w 0x17b423c85050996 0x1c3fd85c507c2 0x1be00387fa809f 0x1fcc0c2809f0bcd)) (q (w 0x1b4039876d0e9a 0x17141f087fd00c2 0xd1c3cf87ff000e 0x17b41f085c508f2) (w 0x61c0a9832a80c3 0xd6408b87b701de 0x5ac3fe813100e6 0xf842f685f70782))) (q (q (w 0x171401c800701ae 0x13c56d80610ffe 0xe6004806b1002 0x263c02e86070141) (w 0x18cc02d404f854a 0x1fd43ff88030156 0x1c442dd8a1a80b7 0x26342b683c30406)) (q (w 0x541b1876d0466 0x1fcc28382d900a6 0x23743fd879f0996 0x3ec31981830ef2) (w 0xac23c80ab1006 0x16c3ff80070012 0x2401c83c10006 0x241e080030fea))))) (q (q (q (q (w 0xcfc1be807c8007 0x2f4526822d0862 0xfc03280cb0282 0x2ac2078015800e) (w 0x58444887b680a7 0x1e0c2e68029021e 0xf541ef80990fe6 0x17341a3405b8742)) (q (w 0x14c04c80618f3e 0x41a036c5f705ea 0x1b400380d502a6 0x17b423c805b0f06) (w 0x18603087fa80b7 0x14e00385f700a6 0x8b428382070d15 0x2f43fd87f30bd2))) (q (q (w 0x17dc3bc80150196 0x14c00380650156 0x18200ac4790bda 0x11e400a8053800e) (w 0x2402d802b0bda 0x5600180390ffe 0x1edc20d818701a1 0xd1c1ac87830f3e)) (q (w 0xaf43f9405b8bda 0x16c00387fb0ffa 0x10ec1d885db08f2 0x16e00387f507ae) (w 0x1fd43fe813100bd 0x2402d85db0bee 0xe01c8003002a 0x55c3ff401593f6)))) (q (q (q (w 0x1e0c06687fe8073 0x95c00a88030072 0x31c0da40398006 0x103c06a805d03ea) (w 0xc3c1800701be 0xf7c3f9405f802a 0x15402c876c80c3 0x2c02987f30ffa)) (q (w 0x1e0c00385db0826 0x2423c805f00c2 0xe42f680150006 0x92005c00304ae) (w 0x2400a800b00b6 0x1e4a001c00304ae 0xf84400400b8146 0x2884104804a802b))) (q (q (w 0xcc443d888b0df2 0x144c39c87370e82 0x17342f68479005e 0x1bc00a88010a8a) (w 0x5603580030012 0x2902017c0df009d 0xbc3f9403980e2 0xe842f287831142)) (q (w 0x4aa017c5db0366 0x1d8c13b81bb0cea 0xa6454b89ff010a 0x219409287b701da) (w 0xdbc1bb876d004e 0x10ac1e481010682 0x1e7c112817f0772 0x176c23c80df0ffa)))))) (q (q (q (q (q (w 0x1e0c003851701f6 0x1e3a013c02f00de 0x9c20988a1016a 0xe842f285db1006) (w 0xbe281810a804f 0xa943b68039002d 0x140c05a80bf0fe6 0x1bc01782d30ade)) (q (w 0x103c3f9401788f2 0xac3bc80b5002e 0xc00a80270306 0x95c01340178012) (w 0x540018009002e 0xa940538784802f 0xe842f288a10bd6 0x1e3c20980a6804f))) (q (q (w 0xbe2ed82f5016a 0x1ff44ac8501134d 0x228401385eb044a 0x176c2c58479005e) (w 0x9e00383a10bca 0x176c3fe80b5117d 0x9b4002402f8bca 0xf9c28182dd134e)) (q (w 0xeba01cc54508f2 0x1740cf84ad04ce 0x203c06e8371057e 0xb1c1a680650072) (w 0x103c0c18347106e 0x1bc2e68545005e 0x176c2c584790c2a 0x95c00380270bda)))) (q (q (q (w 0x17dc31e80270056 0x5400b86150b16 0x2200bc0090006 0x1fd2013c017004a) (w 0x2402d8779014a 0xc0138017002a 0x3fc00c40038ff2 0x1cc00f82eb009a)) (q (w 0x341c580eb042a 0x23409140098806 0xc84142800e801b 0x304079815d02a2) (w 0xda200ac4030c6e 0x40c07081270e5a 0x2200bc403031e 0xdfc1154009815e))) (q (q (w 0x30c31b81190c12 0x24c48d81248033 0x56c06481cf02a6 0x12d42af82d10b5a) (w 0x6404181590212 0x5600a80c3045a 0x100c2ee884f0c6e 0x7e06b8afc8033)) (q (w 0x102013c0410f25 0x2b6c013402b8446 0x2002013c02b0446 0xae001802b15b6) (w 0x18dc56d84030029 0x1e4a00ac0030446 0xc11180150032 0x1fd401f8a4c802b))))) (q (q (q (q (w 0x1e7c3f9811b0162 0x88c56d84030012 0xc40080071006 0x84400a806f0056) (w 0x65c3fb40098fee 0x263ff80030012 0x561e0837b0f6d 0x63c20680df0019)) (q (w 0x2ad400e8a70801b 0x18dc1a28a850c16 0x6600380df081a 0x1e4c40988a301a1) (w 0x1fd403a87f28057 0x1d43e1402f8ef2 0xc4413440398f76 0x1b7437188c30ec2))) (q (q (w 0xe5c10c83c70aa2 0x1fd43f982d90276 0x17b4004806f0ef2 0x740088344807f) (w 0x2e1e0800b1006 0x10243c98149006d 0x4f401080ea806f 0xe2c01b8adb0292)) (q (w 0x1c2048223042a 0x1cc433801c8043 0x84090840901be 0x2e111800b0bee) (w 0x39c3e3818f0055 0x12402181391042 0xf0425282f50016 0x84409080030446)))) (q (q (q (w 0xf0400880188043 0x1d74482801a8023 0x2403780150fe6 0x2244215814a802b) (w 0x543d787c704f6 0x72c00888030b9a 0xc111806f001a 0x2401082110242)) (q (w 0x4409c88008023 0xc00483c1094a 0xf1428381148023 0x1fd43fe82b50226) (w 0x1e0c01f80f7005e 0xcdc2e683d50816 0x18e45018335005a 0x1bc25280110bb6))) (q (q (w 0x1ffc00182230012 0xe940a283aa8013 0x41425883d28023 0x5440ae800f11e2) (w 0x79200ac4030446 0x1a8c02388730e56 0xab40ff869f0d42 0x89c00a82670186)) (q (w 0x178c0cc87fd0eda 0x162c3a287fb023a 0x5c3db82990012 0x5600380030446) (w 0x16ec15d807f11d9 0x9dc135801102ce 0x21cc46183ef0556 0x1cac39b888b0e72))))))) (q (q (q (q (q (w 0x460048a8b0e7e 0x78c01e844d0359 0x444d1876d0332 0x1a9c09686bb0166) (w 0xfbc3a187390e82 0x543f987231516 0x1fd43a2829902de 0x1c543fd879f0f6e)) (q (w 0x5c20180090b16 0xc40181470446 0xc0138801000e 0xa6404b84488023) (w 0x243fd8a070f6e 0x1c2fb8003002e 0xc11180270022 0x25a008c7f70242))) (q (q (w 0x5600481ef0556 0x463fb85dd0021 0x4600880450fed 0x2400a82a703e1) (w 0x4200ac0150542 0x281c086401780ae 0x1fec00681cb0f6e 0xf0400484a50272)) (q (w 0x88c00b85f70022 0x5e0038adb0006 0x1e4a00cc2670219 0x116c00b839b0296) (w 0xe6c10840218006 0x1ba010c0030042 0x560108803002a 0x34504810d0f85)))) (q (q (q (w 0x242ed878f0396 0x9e00188030022 0x9a00bc0171001 0x840378017002a) (w 0x102c06940158422 0x4c04b40278006 0x1ff438581f10612 0x542ed8027140e)) (q (w 0x4400480211006 0x4e001822300de 0xe200ac0250021 0x3c44981510032) (w 0x2a6c3f9806701da 0x65402480a9003e 0x24001841901ae 0x1e0c2ed80150022))) (q (q (w 0x1c00b80130ff6 0xa54110803a801f 0x25c0f8870b052e 0x1bc3fe8a070612) (w 0x17dc00b85db001e 0x3e0098009002a 0x33c09940178422 0xc1c5318063067a)) (q (w 0x4dc58d830d062a 0x62c07b87f3054a 0xa8c3db821d05a6 0x1ff407884cb0612) (w 0xc25287f50ff6 0x176c00780110012 0x1c0098017002a 0x1fd405c879e8013))))) (q (q (q (q (w 0x4c008800f0012 0xbda001c0030446 0xc01a400980e6 0x72008c069001f) (w 0x26032800900a2 0x1dc045809d0ed9 0xc3db88050ffe 0x29444a080048027)) (q (w 0xdc42a281e10062 0xdc404440058026 0x2a7c0ba81c9065e 0x1fcc53780050006) (w 0x242c37c872b0012 0x1d0439f887310f6 0x217c2f387390e6e 0x173426581cb0ff2))) (q (q (w 0x404d83c10022 0x2b6c007806f0a0a 0x2243f940058006 0x242c3db8a290052) (w 0x11ec23b887310f6 0x29e439c87370ffe 0x179c019846d01d2 0x17341f0817f0886)) (q (w 0xc28280010162 0x189425d814a8013 0x5a42ca82930ada 0x1a84393876d044e) (w 0xc840fe81990936 0x4f43ff89590252 0x1034402800b00e6 0x1e00180070292)))) (q (q (w 0x29bc0448341122d 0x21cc0fe80231216 0x1fcc00d87390e6e 0x52400687b7000e) (w 0x281c00487f9081a 0x2b6c05880050f3e 0x26c00885f70996 0x3c03785050002)) (q (w 0x640082110006 0x2a9a001c0031009 0xa000c0030002 0x27ec00080038bb2) (w 0x6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h64 h91 h122 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4062 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),Z2255,(R Z3182 u64 64)⟩,⟨(R Z297 u69 69),Z1532,Z2392,Z3519⟩,⟨Z543,Z1842,Z2647,Z3775⟩,⟨(R u32 Z794 32),Z2047,Z2839,Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1197 32),(R u37 Z2278 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z411 1),(R u32 (R u28 Z1607 28) 32),Z2424,Z3615⟩,⟨Z613,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2673,Z3823⟩,⟨Z901,Z2117,Z2901,Z3949⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4145,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1313,Z2344,Z3317⟩,⟨Z477,Z1750,Z2483,Z3665⟩,⟨Z671,Z1958,Z2697,Z3863⟩,⟨Z969,Z2170,(R u57 Z2928 57),Z3973⟩⟩,⟨⟨Z176,Z1470,Z2371,Z3425⟩,⟨Z502,(R Z1788 u33 33),Z2580,Z3721⟩,⟨Z753,Z2009,Z2794,Z3885⟩,⟨(R u85 Z1066 85),Z2229,(R u123 (R u121 Z3037 121) 123),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1145 21),Z2260,Z3204⟩,⟨Z334,Z1544,Z2399,Z3525⟩,⟨Z556,Z1850,Z2652,Z3782⟩,⟨Z805,Z2053,(R Z2855 u117 117),Z3930⟩⟩,⟨⟨⟨Z87,Z4126,Z87,Z87⟩,Z1205,(R (R Z2325 u105 105) u125 125),Z3292⟩,⟨(R u65 Z437 65),(R u32 (R u28 Z1612 28) 32),(R Z2458 u64 64),Z3620⟩,⟨(R Z617 u92 92),(R u37 Z1910 37),Z2682,Z3828⟩,⟨Z922,Z2140,Z2907,Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4151,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2348,Z3322⟩,⟨Z486,Z1755,Z2487,Z3672⟩,⟨Z698,(R u37 Z1969 37),Z2766,Z3873⟩,⟨Z989,(R Z2193 u59 59),(R u57 Z2949 57),Z3979⟩⟩,⟨⟨Z182,(R u32 Z1501 32),Z2378,Z3446⟩,⟨Z507,Z1799,(R (R Z2591 u113 113) u122 122),Z3742⟩,⟨Z775,Z2019,(R Z2803 u117 117),Z3897⟩,⟨(R u21 Z1080 21),Z2234,(R u123 Z3084 123),Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4110,Z35,Z35⟩,(R u85 Z1159 85),Z2264,(R (R Z3209 u122 122) u125 125)⟩,⟨Z400,(R Z1550 u96 96),Z2409,Z3563⟩,⟨Z566,Z1867,Z2657,Z3789⟩,⟨Z812,Z2057,Z2869,Z3936⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4133,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1221,Z2333,Z3298⟩,⟨Z463,Z1723,Z2465,Z3645⟩,⟨(R Z643 u5 5),Z1931,Z2686,Z3835⟩,⟨Z929,Z2154,Z2911,Z3959⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R u32 (R u28 Z1406 28) 32),Z2358,Z3331⟩,⟨Z492,(R Z1763 u97 97),Z2547,Z3707⟩,⟨Z720,(R u101 Z1985 101),Z2771,Z3877⟩,⟨(R Z1037 u92 92),(R u123 Z2215 123),(R u57 Z2953 57),Z4022⟩⟩,⟨⟨Z186,(R u32 Z1511 32),Z2383,Z3460⟩,⟨Z519,(R Z1814 u97 97),Z2600,Z3758⟩,⟨(R u32 Z785 32),Z2028,Z2812,Z3909⟩,⟨(R u85 Z1103 85),Z2238,(R u57 Z3112 57),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,Z2268,Z3226⟩,⟨Z404,(R u32 Z1563 32),Z2415,Z3569⟩,⟨Z602,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2661,Z3816⟩,⟨Z821,(R u57 Z2070 57),(R Z2885 u64 64),Z3940⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1288,Z2340,Z3307⟩,⟨Z472,Z1729,Z2476,Z3656⟩,⟨Z657,(R u101 Z1936 101),Z2690,Z3859⟩,⟨Z936,(R (R Z2166 u105 105) u122 122),(R u57 Z2923 57),Z3969⟩⟩,⟨⟨Z160,(R u32 (R u28 Z1412 28) 32),Z2366,Z3385⟩,⟨Z498,Z1773,Z2565,Z3713⟩,⟨Z748,(R u101 Z1996 101),Z2790,Z3881⟩,⟨(R u21 Z1050 21),Z2225,(R u123 (R u121 Z3026 121) 123),Z4030⟩⟩,⟨⟨Z284,(R u32 Z1515 32),Z2388,Z3500⟩,⟨(R Z533 u27 27),Z1820,(R Z2616 u59 59),Z3762⟩,⟨Z790,Z2034,Z2823,Z3915⟩,⟨(R u85 Z1109 85),Z2251,Z3166,(R (R Z4056 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4063 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1133 21),Z2256,Z3183⟩,⟨(R Z298 u69 69),Z1533,Z2394,Z3521⟩,⟨Z545,Z1843,Z2648,Z3776⟩,⟨(R u32 Z796 32),Z2048,Z2841,(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1199 32),Z2299,(R Z3237 u59 59)⟩,⟨(R u1 Z414 1),(R u32 Z1608 32),Z2434,Z3617⟩,⟨(R Z614 u92 92),(R u37 Z1906 37),Z2677,Z3825⟩,⟨Z902,Z2135,Z2903,Z3950⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1331,Z2345,Z3318⟩,⟨Z478,Z1752,Z2484,Z3666⟩,⟨Z678,(R u37 Z1959 37),Z2753,Z3864⟩,⟨Z972,Z2175,(R (R u57 Z2929 57) u59 59),Z3974⟩⟩,⟨⟨Z177,(R u85 Z1475 85),Z2372,Z3430⟩,⟨Z504,Z1796,Z2583,Z3722⟩,⟨Z761,Z2011,Z2796,Z3886⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2230,(R u123 (R u121 Z3039 121) 123),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),Z2261,(R (R Z3205 u122 122) u125 125)⟩,⟨Z335,Z1545,Z2400,Z3546⟩,⟨(R Z559 u91 91),Z1851,Z2653,Z3784⟩,⟨Z807,Z2054,Z2859,Z3931⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,Z1214,Z2329,Z3293⟩,⟨(R u65 Z443 65),(R u32 (R u28 Z1617 28) 32),(R Z2459 u64 64),Z3632⟩,⟨Z621,(R u37 Z1911 37),Z2683,Z3829⟩,⟨Z923,Z2141,Z2908,Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1339 u89 89) u122 122),Z2353,Z3325⟩,⟨Z488,Z1758,(R u57 Z2490 57),Z3689⟩,⟨Z700,(R u37 Z1970 37),Z2767,Z3874⟩,⟨Z992,(R Z2194 u59 59),(R u57 Z2950 57),Z3980⟩⟩,⟨⟨Z183,(R u32 Z1503 32),Z2379,Z3447⟩,⟨Z510,Z1800,(R (R Z2592 u113 113) u122 122),Z3746⟩,⟨Z776,Z2022,(R Z2804 u117 117),Z3901⟩,⟨(R u21 Z1081 21),Z2235,(R (R Z3104 u92 92) u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4111,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),Z2265,(R Z3210 u122 122)⟩,⟨Z401,Z1553,Z2411,Z3564⟩,⟨(R u28 Z568 28),Z1868,Z2658,Z3791⟩,⟨Z814,Z2060,(R Z2880 u64 64),Z3937⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4134,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,Z2335,Z3301⟩,⟨Z465,Z1724,Z2469,Z3652⟩,⟨Z645,(R u101 Z1932 101),Z2687,Z3840⟩,⟨(R Z930 u81 81),Z2158,(R u57 Z2915 57),Z3960⟩⟩,⟨⟨⟨Z150,Z4164,Z150,Z150⟩,(R u32 (R u28 Z1407 28) 32),Z2359,Z3333⟩,⟨Z495,Z1765,Z2560,Z3708⟩,⟨Z723,(R u101 Z1986 101),(R Z2776 u53 53),Z3878⟩,⟨(R Z1039 u92 92),(R Z2218 u105 105),(R u57 Z2954 57),Z4024⟩⟩,⟨⟨Z187,(R u32 Z1512 32),Z2385,Z3463⟩,⟨Z521,(R Z1817 u97 97),Z2601,Z3759⟩,⟨Z786,Z2029,Z2813,Z3910⟩,⟨(R u85 Z1106 85),Z2240,(R u57 Z3117 57),(R (R Z4053 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,Z2269,(R (R Z3232 u59 59) u64 64)⟩,⟨Z405,Z1569,Z2416,Z3596⟩,⟨Z604,(R u101 Z1889 101),Z2663,Z3820⟩,⟨(R Z824 u96 96),(R u57 Z2074 57),Z2888,Z3943⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1296,Z2341,(R Z3312 u96 96)⟩,⟨Z474,Z1732,Z2477,Z3658⟩,⟨Z660,(R u101 Z1937 101),Z2691,Z3860⟩,⟨Z943,(R (R Z2167 u105 105) u122 122),(R u57 Z2924 57),Z3970⟩⟩,⟨⟨Z172,(R u32 (R u28 Z1413 28) 32),Z2367,Z3412⟩,⟨Z499,Z1774,Z2566,Z3716⟩,⟨Z749,(R u101 Z1997 101),Z2791,Z3882⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2226,(R u123 (R u121 Z3027 121) 123),Z4031⟩⟩,⟨⟨Z287,(R u32 Z1516 32),Z2389,Z3501⟩,⟨(R Z536 u27 27),Z1830,(R Z2618 u59 59),Z3763⟩,⟨(R u32 Z791 32),Z2042,Z2824,Z3917⟩,⟨(R u85 Z1110 85),Z2252,(R Z3179 u64 64),(R (R Z4057 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4064 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),Z2258,(R Z3184 u64 64)⟩,⟨(R Z323 u5 5),Z1536,Z2395,Z3522⟩,⟨Z547,Z1844,Z2649,Z3778⟩,⟨(R u32 Z797 32),Z2049,Z2842,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4123,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1200 32),(R u101 Z2304 101),(R Z3261 u125 125)⟩,⟨(R u1 Z420 1),(R u32 Z1609 32),Z2435,Z3618⟩,⟨(R Z615 u92 92),(R u37 Z1907 37),Z2679,Z3826⟩,⟨(R Z906 u17 17),Z2138,Z2905,Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2346,Z3319⟩,⟨Z479,Z1753,Z2485,Z3668⟩,⟨Z690,(R u37 Z1960 37),Z2764,Z3866⟩,⟨(R (R Z984 u81 81) u91 91),Z2188,(R u57 Z2947 57),Z3977⟩⟩,⟨⟨Z178,(R u85 Z1481 85),Z2373,Z3441⟩,⟨Z505,Z1797,(R (R Z2588 u113 113) u122 122),Z3724⟩,⟨Z772,Z2016,Z2797,Z3895⟩,⟨(R u21 Z1077 21),Z2231,Z3052,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),Z2262,(R (R Z3206 u122 122) u125 125)⟩,⟨Z363,Z1546,Z2401,Z3557⟩,⟨(R Z564 u91 91),Z1865,Z2654,Z3786⟩,⟨Z808,Z2055,Z2862,Z3932⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1215,Z2330,Z3295⟩,⟨(R (R Z455 u89 89) u105 105),(R (R u32 Z1630 32) u64 64),(R Z2460 u64 64),Z3635⟩,⟨Z622,(R u37 Z1913 37),Z2684,Z3830⟩,⟨Z924,Z2142,Z2909,Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1340 u92 92) u122 122),Z2354,Z3327⟩,⟨Z489,(R Z1760 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3690⟩,⟨Z713,(R u37 Z1972 37),Z2768,Z3875⟩,⟨Z1031,(R Z2195 u59 59),(R u57 Z2951 57),Z4017⟩⟩,⟨⟨Z184,(R u32 Z1504 32),Z2381,Z3449⟩,⟨Z512,Z1809,(R Z2593 u122 122),Z3752⟩,⟨Z777,Z2023,Z2806,(R (R Z3902 u27 27) u91 91)⟩,⟨(R u21 Z1083 21),Z2236,(R u57 Z3106 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1169 85),Z2266,Z3211⟩,⟨Z402,(R u32 Z1557 32),Z2412,Z3566⟩,⟨(R u28 Z573 28),Z1869,Z2659,Z3797⟩,⟨Z816,Z2061,(R Z2881 u64 64),Z3938⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4137,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1242 57),Z2336,Z3302⟩,⟨Z466,Z1726,Z2470,Z3653⟩,⟨Z647,(R u101 Z1933 101),Z2688,Z3854⟩,⟨(R Z932 u81 81),Z2161,(R u57 Z2916 57),Z3964⟩⟩,⟨⟨⟨Z156,Z4166,Z156,Z156⟩,(R u28 Z1410 28),Z2361,Z3337⟩,⟨Z496,Z1770,Z2562,Z3710⟩,⟨Z724,(R u101 Z1987 101),(R Z2777 u53 53),Z3879⟩,⟨(R Z1040 u92 92),Z2223,(R u57 Z2955 57),Z4025⟩⟩,⟨⟨Z258,(R u32 Z1513 32),Z2386,Z3467⟩,⟨Z525,Z1818,Z2606,Z3760⟩,⟨(R u32 Z787 32),Z2030,Z2814,Z3911⟩,⟨(R u85 Z1107 85),Z2243,(R u57 Z3118 57),(R (R Z4054 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1191 32),Z2270,(R (R Z3233 u59 59) u64 64)⟩,⟨Z406,Z1595,Z2418,Z3613⟩,⟨Z606,(R u101 Z1891 101),Z2664,Z3821⟩,⟨(R Z827 u96 96),(R u57 Z2076 57),Z2897,Z3944⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 Z1300 28),Z2342,(R Z3314 u96 96)⟩,⟨Z475,(R Z1735 u33 33),Z2481,Z3661⟩,⟨(R Z665 u69 69),(R u101 Z1938 101),Z2692,Z3861⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z2168 u105 105) u122 122),(R u57 Z2925 57),Z3971⟩⟩,⟨⟨Z174,(R u21 Z1449 21),Z2368,Z3420⟩,⟨Z500,Z1782,Z2567,Z3718⟩,⟨Z751,(R u101 Z1999 101),Z2792,Z3883⟩,⟨(R u85 Z1060 85),Z2227,(R u123 (R u121 Z3028 121) 123),Z4033⟩⟩,⟨⟨Z288,Z1518,Z2390,Z3505⟩,⟨Z539,Z1839,(R Z2619 u59 59),Z3764⟩,⟨Z792,Z2043,(R Z2829 u53 53),Z3918⟩,⟨(R u85 Z1111 85),Z2253,(R Z3180 u64 64),(R (R Z4058 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4103,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1144 21),Z2259,Z3200⟩,⟨Z333,Z1543,Z2398,Z3524⟩,⟨Z551,Z1845,Z2650,Z3780⟩,⟨Z804,Z2051,(R Z2854 u117 117),Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1202 32),(R u101 Z2311 101),Z3291⟩,⟨(R u65 Z434 65),(R u32 (R u28 Z1611 28) 32),(R Z2456 u64 64),Z3619⟩,⟨(R Z616 u92 92),(R u37 Z1908 37),Z2680,Z3827⟩,⟨Z920,Z2139,Z2906,Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2347,Z3321⟩,⟨Z480,Z1754,Z2486,Z3670⟩,⟨Z697,(R u37 Z1961 37),Z2765,Z3868⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2191 u59 59),(R u57 Z2948 57),Z3978⟩⟩,⟨⟨Z181,Z1500,Z2374,Z3445⟩,⟨Z506,Z1798,(R (R Z2589 u113 113) u122 122),Z3735⟩,⟨Z773,Z2017,(R Z2802 u117 117),Z3896⟩,⟨(R u21 Z1079 21),Z2232,(R (R Z3073 u59 59) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4107,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1158 85),Z2263,(R (R Z3207 u122 122) u125 125)⟩,⟨Z399,(R Z1547 u96 96),Z2406,Z3560⟩,⟨Z565,Z1866,Z2655,Z3787⟩,⟨Z810,Z2056,Z2863,Z3933⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4132,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,Z2332,Z3296⟩,⟨Z459,Z1712,(R Z2461 u64 64),Z3644⟩,⟨(R Z640 u5 5),(R u37 Z1915 37),Z2685,Z3833⟩,⟨Z925,Z2143,Z2910,Z3958⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,(R u32 (R u28 Z1405 28) 32),Z2356,Z3328⟩,⟨Z491,(R Z1761 u97 97),Z2541,Z3694⟩,⟨Z719,(R u37 Z1974 37),Z2770,Z3876⟩,⟨(R Z1036 u92 92),(R Z2196 u59 59),(R u57 Z2952 57),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨Z185,Z1507,Z2382,Z3458⟩,⟨Z516,(R Z1813 u97 97),Z2594,Z3756⟩,⟨(R u32 Z780 32),Z2025,Z2811,Z3906⟩,⟨(R u21 Z1085 21),Z2237,(R u57 Z3111 57),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),Z2267,Z3225⟩,⟨Z403,(R u32 Z1562 32),Z2413,Z3568⟩,⟨Z576,Z1870,Z2660,Z3810⟩,⟨Z818,(R u57 Z2067 57),(R Z2884 u64 64),Z3939⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1256 u17 17) u27 27),Z2339,Z3304⟩,⟨Z469,Z1727,Z2471,Z3654⟩,⟨Z648,(R u101 Z1934 101),Z2689,Z3858⟩,⟨(R Z934 u81 81),(R (R Z2164 u105 105) u122 122),(R u57 Z2917 57),(R (R Z3965 u27 27) u91 91)⟩⟩,⟨⟨⟨Z159,Z4167,Z159,Z159⟩,(R u32 (R u28 Z1411 28) 32),Z2362,Z3341⟩,⟨Z497,Z1771,Z2563,Z3712⟩,⟨Z747,(R u101 Z1995 101),(R Z2778 u53 53),Z3880⟩,⟨(R Z1041 u92 92),Z2224,(R u57 Z2956 57),Z4027⟩⟩,⟨⟨Z262,(R u32 Z1514 32),Z2387,Z3491⟩,⟨Z530,Z1819,(R Z2615 u59 59),Z3761⟩,⟨(R u32 Z789 32),Z2031,Z2815,Z3914⟩,⟨(R u85 Z1108 85),Z2250,Z3158,(R (R Z4055 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1196 32),Z2271,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u1 Z408 1),Z1599,Z2421,Z3614⟩,⟨(R Z612 u92 92),(R u101 Z1895 101),Z2669,Z3822⟩,⟨Z883,(R u57 Z2080 57),Z2900,(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1302 28),Z2343,(R Z3315 u96 96)⟩,⟨Z476,Z1749,Z2482,Z3663⟩,⟨(R Z668 u69 69),(R u101 Z1939 101),Z2693,Z3862⟩,⟨Z968,(R Z2169 u122 122),(R u57 Z2926 57),Z3972⟩⟩,⟨⟨Z175,(R u21 Z1458 21),Z2369,Z3424⟩,⟨Z501,Z1785,Z2579,Z3719⟩,⟨Z752,(R u101 Z2000 101),Z2793,Z3884⟩,⟨(R u85 Z1062 85),Z2228,(R u123 (R u121 Z3036 121) 123),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨Z290,Z1519,Z2391,Z3506⟩,⟨Z542,Z1840,(R Z2643 u113 113),Z3773⟩,⟨(R u32 Z793 32),Z2045,(R Z2830 u53 53),Z3919⟩,⟨Z1129,Z2254,(R Z3181 u64 64),(R (R Z4061 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
