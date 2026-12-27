import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 57349) (lf 57349)) (node (lf 8191210140627843104910) (lf 11274616867) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12819325107) (lf 14832738461)) (node (node (lf 79790579942186610048679940) (lf 3473717) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 125356540198966) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 66527500755045)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 11611185293) (lf 136354877866086) (lf 11611185293) (lf 11611185293)) (lf 1695949) (lf 110621361578709332567834702)) (node (node (lf 1261021641035644936) (lf 117657408552976) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11363716799950764785700) (lf 14430134419) (lf 8523800663))) (node (node (node (lf 1409359877) (lf 3522833) (lf 1409359877) (lf 1409359877)) (node (lf 10805829785) (lf 15302156388) (lf 10805829785) (lf 10805829785)) (lf 95509714816837451367415836) (lf 14967038159)) (node (node (lf 15944059559941) (lf 3547567) (lf 15944059559941) (lf 15944059559941)) (node (lf 10920940892388331929636) (lf 15435874371) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125907840311429) (lf 132506789404901)) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 16912466044) (lf 11879702695) (lf 11879702695)) (lf 7315496973) (lf 132507192107217)) (node (node (lf 102815008792731) (lf 13087473688) (lf 102815008792731) (lf 102815008792731)) (lf 34638307680279) (lf 1540295950055694358) (lf 2056315))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 11274838056) (lf 29140078370853) (lf 29140078370853)) (lf 8523341883) (lf 8634112179769926238370)) (node (node (lf 9961593105863934074886) (lf 3539273) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8560118005452542083208) (lf 13422649416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173319) (lf 132506789159081)) (node (node (lf 17044108140551) (lf 3375481) (lf 17044108140551) (lf 17044108140551)) (lf 26941055115281) (lf 16040730831) (lf 974947)) (node (node (lf 85837127663781805736280084) (lf 98966515908636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076653869361651925142) (lf 2040009) (lf 114852565098911132447113276))) (node (node (node (lf 11208417415) (lf 3408169) (lf 11208417415) (lf 11208417415)) (node (lf 125906229436549) (lf 109963242962996) (lf 125906229436549) (lf 125906229436549)) (lf 4228358177) (lf 1892455)) (node (node (lf 7674566190327676371080) (lf 3539285) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1925307) (lf 14362173526) (lf 1925307) (lf 1925307)) (lf 13490512069) (lf 110016824881924623630434348)) (node (node (lf 100615582834823) (lf 3383707) (lf 100615582834823) (lf 100615582834823)) (lf 3557187603) (lf 16174948559) (lf 1126035161941164210)) (node (node (lf 86441664369572614550798350) (lf 10940039198) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1116994424628740248) (lf 9224371956933029675162) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 12214255651) (lf 18144022470681) (lf 18144022470681)) (lf 16845856923) (lf 139103053652125)) (node (node (lf 110510650499207) (lf 3408183) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875364007) (lf 131953610063926) (lf 127005875364007) (lf 127005875364007)) (lf 46734143692805) (lf 66527500755017)) (node (node (lf 46731190509587) (lf 3309923) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218125) (lf 16108052592) (lf 15906218125) (lf 15906218125)) (lf 1794255) (lf 132507192058031)) (node (node (lf 10268893321) (lf 15771762704) (lf 10268893321) (lf 10268893321)) (lf 11363716799950764670996) (lf 51132995510293) (lf 7986667575))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 1335403) (lf 10805780625) (lf 10805780625)) (lf 103915996946589) (lf 1004422578034032798)) (node (node (lf 9887797121271134814221) (lf 3293509) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 97318121824421) (lf 16107044931) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 132506789404873)) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (lf 11745419407) (lf 15906480325) (lf 132507057856689)) (node (node (lf 120409073901723) (lf 125354526933016) (lf 120409073901723) (lf 120409073901723)) (lf 11437512784544503578662) (lf 122609976533143) (lf 8523833403))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 55528088969221) (lf 117659019165736) (lf 55528088969221) (lf 55528088969221)) (lf 4228243487) (lf 107598678076773038304280644)) (node (node (lf 113810124972175) (lf 3260747) (lf 113810124972175) (lf 113810124972175)) (node (lf 483373) (lf 138551887888456) (lf 483373) (lf 483373)) (lf 8486466154191170060422) (lf 9150634525732254580904)) (node (node (lf 47830433718279) (lf 3506553) (lf 47830433718279) (lf 47830433718279)) (lf 132503030849705) (lf 16040845519) (lf 811059)) (node (node (lf 103914386186381) (lf 109961632350236) (lf 103914386186381) (lf 103914386186381)) (lf 101717107974313) (lf 1794139) (lf 139104127525053))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 126455917625396) (lf 30239724216359) (lf 30239724216359)) (lf 516129) (lf 108203214755541699262988326)) (node (node (lf 7674638256168252833928) (lf 3473751) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094042157) (lf 138552827412566) (lf 4094042157) (lf 4094042157)) (lf 13490495625) (lf 132507057823917)) (node (node (lf 100615985488007) (lf 83572547584016) (lf 100615985488007) (lf 100615985488007)) (lf 92484965266054652776169490) (lf 132505178579145) (lf 8121131061)) (node (node (lf 122606352326811) (lf 13087522846) (lf 122606352326811) (lf 122606352326811)) (lf 4228358203) (lf 68725718556749) (lf 1040505)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 2214846481) (lf 1597603) (lf 2214846481) (lf 2214846481)) (lf 4094124061) (lf 52232909938719)) (node (node (lf 110512261111941) (lf 3244349) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486322024707362447522) (lf 13422362691) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 97926090784102505085681668) (lf 62129454227497)) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719375) (lf 16913358972) (lf 3288719375) (lf 3288719375)) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 1531287650685190164) (lf 16577781975))) (node (node (node (lf 9463472261) (lf 3490073) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 16643981347) (lf 319523) (lf 319523)) (lf 851282596235411612) (lf 1810641)) (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (node (lf 128105521160359) (lf 16912449603) (lf 128105521160359) (lf 128105521160359)) (lf 47833655336967) (lf 128108608430249)) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (lf 16040452239) (lf 1695823) (lf 1085498367919587504)) (node (node (lf 1286173) (lf 131951596797976) (lf 1286173) (lf 1286173)) (lf 93696104730988573316399126) (lf 1761481) (lf 16980598971))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 15771959336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705591) (lf 130307766132901)) (node (node (lf 927837190414786694) (lf 3211601) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 10994736881380318609442) (lf 126458065109076) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 57729259986953) (lf 1007723)) (node (node (lf 47830836371463) (lf 3244411) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833297) (lf 1712209) (lf 2023635)) (node (node (lf 8117414157133615939732) (lf 126454307012636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 8255168603) (lf 1139548160517701820))) (node (node (node (lf 13745036271621) (lf 3326251) (lf 13745036271621) (lf 13745036271621)) (node (lf 56627600613383) (lf 136351522422836) (lf 56627600613383) (lf 56627600613383)) (lf 1441185969645944864) (lf 131407143297191)) (node (node (lf 10109040946669330530323) (lf 3391835) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7315234853) (lf 15772450916) (lf 7315234853) (lf 7315234853)) (lf 745549) (lf 139104127590573)) (node (node (lf 7896026202252887867526) (lf 10939924496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550856883) (lf 16174948553) (lf 7852564565)) (node (node (lf 105014032031895) (lf 125354929586206) (lf 105014032031895) (lf 105014032031895)) (lf 4228341787) (lf 105181121517887267174711324) (lf 1024113)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 14228414548) (lf 2214797329) (lf 2214797329)) (lf 8389107765) (lf 69825364353055)) (node (node (lf 7379454317793297612932) (lf 3408193) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786663461) (lf 14362001475) (lf 26940786663461) (lf 26940786663461)) (lf 125908377215173) (lf 66528037642313)) (node (node (lf 46731190509573) (lf 3408231) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449468967) (lf 138554572243056) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 62129856946225)) (node (node (lf 10404369013426501156891) (lf 92369177608216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 828761849185206420) (lf 1761367) (lf 1693419988264583272))) (node (node (node (lf 11074117765) (lf 3326235) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 1032227) (lf 1368227) (lf 1368227)) (lf 1135011022027194524) (lf 1859683)) (node (node (lf 918828892453732493) (lf 3408201) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104447385737) (lf 116561655005256) (lf 128104447385737) (lf 128104447385737)) (lf 127007486189767) (lf 136904835899561)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 26941189333009) (lf 6375989319) (lf 1085497268139327664)) (node (node (lf 33537050976269) (lf 86871887822876) (lf 33537050976269) (lf 33537050976269)) (lf 105015642742935) (lf 1745097) (lf 68727732019293))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 125906229469349) (lf 11275321384) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 1062977070778040484)) (node (node (lf 82208726765350394861289480) (lf 3391829) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1433763) (lf 138552693194836) (lf 1433763) (lf 1433763)) (lf 12101532526851584983048) (lf 2056427)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026328720) (lf 12396716465226540220432) (lf 2056371)) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 14967070931) (lf 8523735135))) (node (node (node (lf 22541666230281) (lf 3309875) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 13087719478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1614019) (lf 9076843046387410583718)) (node (node (lf 14161207443) (lf 3342685) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 15301853284) (lf 11879686309) (lf 11879686309)) (lf 876623) (lf 69826572574823)) (node (node (lf 18143619768329) (lf 9664225296) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834773) (lf 14430150867) (lf 8121147495)) (node (node (lf 122608365592727) (lf 131951999451166) (lf 122608365592727) (lf 122608365592727)) (lf 12819341499) (lf 139103053766813) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 11275624488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12819325083) (lf 16980353181)) (node (node (lf 79791760533807327459983364) (lf 3506485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 126456051843126) (lf 100616656707719) (lf 100616656707719)) (lf 46734412161093) (lf 57731273498697)) (node (node (lf 15944596496403) (lf 3342687) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906218149) (lf 138553901154406) (lf 15906218149) (lf 15906218149)) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 1261025489527685128) (lf 125353990062096) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11363716799950764785684) (lf 14698569875) (lf 8523800631))) (node (node (node (lf 2483101701) (lf 3490067) (lf 2483101701) (lf 2483101701)) (node (lf 10805829777) (lf 15435874339) (lf 10805829777) (lf 10805829777)) (lf 103916399665309) (lf 14967038111)) (node (node (lf 24740957921293) (lf 3178821) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940888539839889416) (lf 15436636262) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125908377182341) (lf 136904835916005)) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 14027432133) (lf 132507192107185)) (node (node (lf 120407194837147) (lf 109961363914776) (lf 120407194837147) (lf 120407194837147)) (lf 30239992635415) (lf 1540295949585793046) (lf 8389615707))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357437477) (lf 13087604776) (lf 55528357437477) (lf 55528357437477)) (lf 4228309039) (lf 1876069)) (node (node (lf 87420906365063) (lf 3162443) (lf 87420906365063) (lf 87420906365063)) (node (lf 8560118009301034123400) (lf 15772221512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023044231) (lf 136904835670185)) (node (node (lf 30238650343447) (lf 3408249) (lf 30238650343447) (lf 30238650343447)) (lf 3288670225) (lf 14966972615) (lf 974899)) (node (node (lf 85837127663781805736280076) (lf 100066027552796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9076626847213796245654) (lf 1646745) (lf 139105067180253))) (node (node (node (lf 13355901063) (lf 3457321) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516157) (lf 61029808365607)) (node (node (lf 7674638247921714299016) (lf 3359063) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1053944579064430754) (lf 15772336214) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 15638012103) (lf 110016824868412175078228012)) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 14027448465) (lf 8389599349)) (node (node (lf 86441664369572614550765582) (lf 92369580261406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1116994424628641944) (lf 1810525) (lf 8523849849)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 2214846493) (lf 12215148598) (lf 2214846493) (lf 2214846493)) (lf 9224227824150620029082) (lf 9298154428528259072156)) (node (node (lf 92919001325703) (lf 3473719) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005338427527) (lf 136351656640566) (lf 127005338427527) (lf 127005338427527)) (lf 55530236715013) (lf 66527500754985)) (node (node (lf 46732801122323) (lf 3342691) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 16643981419) (lf 1433647) (lf 1433647)) (lf 1794243) (lf 132507191861423)) (node (node (lf 12416393367) (lf 136349106503696) (lf 12416393367) (lf 12416393367)) (lf 101716973740197) (lf 1531287651155091524) (lf 16712130791))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 725166411895472272) (lf 1925283) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971885) (lf 1827037)) (node (node (lf 9887797121271134789636) (lf 3342661) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101716168335525) (lf 16107724912) (lf 101716168335525) (lf 101716168335525)) (lf 47834058006599) (lf 132506789404841)) (node (node (lf 99516339658901) (lf 3244399) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 13758931085) (lf 132507057660081)) (node (node (lf 837756402579759250) (lf 126454038577176) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437512784544503578646) (lf 9076798001593970114710) (lf 8255135803))) (node (node (node (lf 4764803079) (lf 3195173) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 107598678076773038304280612)) (node (node (lf 113811198713999) (lf 3293515) (lf 113811198713999) (lf 113811198713999)) (node (lf 876589) (lf 13422805064) (lf 876589) (lf 876589)) (lf 1646665) (lf 893035)) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849681) (lf 14966972559) (lf 13651140118578578866226)) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (lf 101717107974297) (lf 6376104027) (lf 139105000063196))) (node (node (node (lf 22541666164743) (lf 3244331) (lf 22541666164743) (lf 22541666164743)) (node (lf 56628003282983) (lf 12080472116) (lf 56628003282983) (lf 56628003282983)) (lf 499761) (lf 108203214782563847118569510)) (node (node (lf 1543675923) (lf 3490135) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 14362329174) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 139104396091597)) (node (node (lf 118209782210711) (lf 85771570872336) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 16174948557) (lf 8389566565)) (node (node (lf 105014166282391) (lf 109961766567966) (lf 105014166282391) (lf 105014166282391)) (lf 4094124083) (lf 51132995575837) (lf 1040497)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 18143888220177) (lf 13422362659) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860061) (lf 69825364418639)) (node (node (lf 92919001391241) (lf 3211583) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 13423370312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 66527500738633)) (node (node (lf 29138736029701) (lf 3506533) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449485359) (lf 1032299) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 1974385)) (node (node (lf 17044376608787) (lf 86871619387416) (lf 17044376608787) (lf 17044376608787)) (lf 103915996881045) (lf 12544308438262509764628) (lf 16577781943))) (node (node (node (lf 10000343173) (lf 3522841) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 16644333688) (lf 417827) (lf 417827)) (lf 1135011022429913260) (lf 1810593)) (node (node (lf 112710479126669) (lf 3260743) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716705222821) (lf 16913031292) (lf 101716705222821) (lf 101716705222821)) (lf 56630687948871) (lf 136905372803301)) (node (node (lf 117110136348821) (lf 3441009) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715618958) (lf 5436465223) (lf 8892402629997261095088)) (node (node (lf 33537051025429) (lf 136349643374616) (lf 33537051025429) (lf 33537051025429)) (lf 101717107957927) (lf 2040023) (lf 16846119099))) (node (node (node (lf 4765048839) (lf 3326245) (lf 4765048839) (lf 4765048839)) (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 128108474179749)) (node (node (lf 1187857) (lf 3260753) (lf 1187857) (lf 1187857)) (node (lf 1433773) (lf 15772319828) (lf 1433773) (lf 1433773)) (lf 57729259970569) (lf 1941739)) (node (node (lf 47832447049751) (lf 3309947) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 44535388905489) (lf 2023603)) (node (node (lf 8117414157133615939724) (lf 10469859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297241) (lf 8255135771) (lf 139104060407996))) (node (node (node (lf 22541666164741) (lf 3391789) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540203047) (lf 138550545711156) (lf 56628540203047) (lf 56628540203047)) (lf 565315) (lf 9076870068535266394310)) (node (node (lf 10134659219) (lf 3178845) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 131956697071716) (lf 7315365933) (lf 7315365933)) (lf 876621) (lf 8855504637150434525356)) (node (node (lf 1253401) (lf 92368640737296) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 14027399313) (lf 7852564533)) (node (node (lf 122606218076311) (lf 126454441230366) (lf 122606218076311) (lf 122606218076311)) (lf 8254906427) (lf 16980353243) (lf 991345)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357631641) (lf 14362001443) (lf 88521357631641) (lf 88521357631641)) (lf 4094009373) (lf 12913288357382577569822)) (node (node (lf 7379454317793767399558) (lf 3440961) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 14362894422) (lf 22542605918217) (lf 22542605918217)) (lf 125907571875973) (lf 66528037642281)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243471) (lf 16107159664) (lf 4228243471) (lf 4228243471)) (lf 7315497029) (lf 7584194641)) (node (node (lf 10404369013426366930962) (lf 98966247473176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846776247694688404) (lf 52232641372183) (lf 16712130745))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 1335422) (lf 1466531) (lf 1466531)) (lf 1564735) (lf 6913040483)) (node (node (lf 918828892453707908) (lf 3424585) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 17044108140563) (lf 3391859) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688745) (lf 7449731143) (lf 974965)) (node (node (lf 51131384569877) (lf 10469269532) (lf 51131384569877) (lf 51131384569877)) (lf 135802505322663) (lf 2040021) (lf 8389501021))) (node (node (node (lf 10134610055) (lf 3309863) (lf 10134610055) (lf 10134610055)) (node (lf 125905424130181) (lf 100067638165556) (lf 125905424130181) (lf 125905424130181)) (lf 105015642808479) (lf 1044961022799544484)) (node (node (lf 82209907429036952849072140) (lf 3424597) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1532079) (lf 14228111444) (lf 1532079) (lf 1532079)) (lf 12101532530700077023240) (lf 1941613)) (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 14027448521) (lf 1859795)) (node (node (lf 34636696870935) (lf 138548935098396) (lf 34636696870935) (lf 34636696870935)) (lf 136901614182553) (lf 14967070875) (lf 8523735103))) (node (node (node (lf 40133852274697) (lf 3375413) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630403) (lf 9076870068535266164902)) (node (node (lf 12013756563) (lf 3162463) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 15435915366) (lf 12685025453) (lf 12685025453)) (lf 745539) (lf 62129856897071)) (node (node (lf 18143619751945) (lf 13087408144) (lf 18143619751945) (lf 18143619751945)) (lf 29140480991253) (lf 14698586323) (lf 8121147479)) (node (node (lf 7010483411371519295630) (lf 136350046027806) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12685107379) (lf 16980353237) (lf 3195139))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 12080021539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16845889723) (lf 139103053717709)) (node (node (lf 79791760605864921497911300) (lf 3522869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 12214689846) (lf 127005875314855) (lf 127005875314855)) (lf 55530505183301) (lf 57731273498665)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992653) (lf 15436071014) (lf 12684992653) (lf 12684992653)) (lf 1794253) (lf 110621361578709332567638062)) (node (node (lf 1261025489527668744) (lf 126453501706256) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11363716796102272647188) (lf 8043744303020015894674) (lf 7986798679))) (node (node (node (lf 4630585349) (lf 3178773) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 15436374118) (lf 10805813401) (lf 10805813401)) (lf 139100906021045) (lf 14966972575)) (node (node (lf 42333143965709) (lf 3227973) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920940892388331929608) (lf 1925187) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7822338331541218279556) (lf 128108608659625)) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 15906513101) (lf 132507192074417)) (node (node (lf 102815008776339) (lf 116558433779736) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 16577716439) (lf 8389615675))) (node (node (node (lf 1105927) (lf 3440927) (lf 1105927) (lf 1105927)) (node (lf 29139809902597) (lf 109962437656616) (lf 29139809902597) (lf 29139809902597)) (lf 4228309023) (lf 55531981545509)) (node (node (lf 113809185431687) (lf 3195211) (lf 113809185431687) (lf 113809185431687)) (node (lf 8560118009301034107016) (lf 131954818023496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7896134315035445444742) (lf 9150666052579048063144)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (lf 7583703081) (lf 16040714439) (lf 1007715)) (node (node (lf 85837127663781805736230924) (lf 10469531676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9076653869361651826838) (lf 2039961) (lf 139105067180221))) (node (node (node (lf 13356032135) (lf 3506473) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228259873) (lf 108203214782563847118798918)) (node (node (lf 7674638256168252850316) (lf 3408215) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (lf 14027399365) (lf 139104396091621)) (node (node (lf 118208171532435) (lf 3506559) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 132505178595473) (lf 8121131109)) (node (node (lf 88521357615247) (lf 98966650126366) (lf 88521357615247) (lf 88521357615247)) (lf 1116994424494424216) (lf 68725718605909) (lf 8523849841)))) (node (node (node (node (lf 1335429) (lf 3522821) (lf 1335429) (lf 1335429)) (node (lf 18144022437905) (lf 1597475) (lf 18144022437905) (lf 18144022437905)) (lf 1548349) (lf 1826911)) (node (node (lf 110512261111943) (lf 3506487) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005875298439) (lf 138550679928886) (lf 127005875298439) (lf 127005875298439)) (lf 55531042086981) (lf 57731273269289)) (node (node (lf 15944596496389) (lf 3375461) (lf 15944596496389) (lf 15944596496389)) (node (lf 3288719399) (lf 16644923512) (lf 3288719399) (lf 3288719399)) (lf 1925339) (lf 131407143362735)) (node (node (lf 12416393353) (lf 138548129792016) (lf 12416393353) (lf 12416393353)) (lf 103916265447589) (lf 1531274456545656852) (lf 16712130775))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 16107044899) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 1827025)) (node (node (lf 86321394720901) (lf 3162439) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716705222823) (lf 16643981379) (lf 101716705222823) (lf 101716705222823)) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 99516071190661) (lf 3285391) (lf 99516071190661) (lf 99516071190661)) (lf 12819226767) (lf 15906480269) (lf 132506789224625)) (node (node (lf 981886983818403986) (lf 10201423896) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437512780695877238806) (lf 1761493) (lf 114248139091603012690067514))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 55528894275589) (lf 126455112319016) (lf 55528894275589) (lf 55528894275589)) (lf 8523341855) (lf 107598678058756990325784612)) (node (node (lf 113810124955783) (lf 3342667) (lf 113810124955783) (lf 113810124955783)) (node (lf 483375) (lf 117661971955796) (lf 483375) (lf 483375)) (lf 44535120453701) (lf 909419)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 97318390276241) (lf 16040714383) (lf 2056439)) (node (node (lf 6936696433977169445004) (lf 117658213859356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614297269) (lf 8255152219) (lf 139105000063164))) (node (node (node (lf 40133852209159) (lf 3260715) (lf 40133852209159) (lf 40133852209159)) (node (lf 30239321546759) (lf 15772057652) (lf 30239321546759) (lf 30239321546759)) (lf 499745) (lf 128108608413863)) (node (node (lf 3422724115) (lf 3539287) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 126459138850916) (lf 4094009381) (lf 4094009381)) (lf 647245) (lf 139104396091565)) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (lf 12550840499) (lf 14027432081) (lf 8389566549)) (node (node (lf 122606352326807) (lf 116558836432926) (lf 122606352326807) (lf 122606352326807)) (lf 8254890043) (lf 68725718556701) (lf 8389599345)))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 2214830105) (lf 13423108168) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 52232641437727)) (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840344261) (lf 66527500738601)) (node (node (lf 46730922074117) (lf 3539301) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228243495) (lf 1925246) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 7584211053)) (node (node (lf 32437673631771) (lf 10200834072) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571364) (lf 14832804037) (lf 16577650871))) (node (node (node (lf 11074084997) (lf 3244315) (lf 11074084997) (lf 11074084997)) (node (lf 811043) (lf 16912449571) (lf 811043) (lf 811043)) (lf 1135011022429913244) (lf 1712289)) (node (node (lf 774704907479523460) (lf 3342663) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716168319113) (lf 1032259) (lf 101716168319113) (lf 101716168319113)) (lf 56630687883271) (lf 132506789388489)) (node (node (lf 117110136283269) (lf 3457393) (lf 117110136283269) (lf 117110136283269)) (lf 1450033) (lf 6376005711) (lf 1085498367919390896)) (node (node (lf 51129237069845) (lf 138548666662936) (lf 51129237069845) (lf 51129237069845)) (lf 105015777091751) (lf 1761433) (lf 1135045110511911098))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 130307497435301)) (node (node (lf 26939175854089) (lf 3342673) (lf 26939175854089) (lf 26939175854089)) (node (lf 1532077) (lf 131955623329876) (lf 1532077) (lf 1532077)) (lf 12101532530700077023300) (lf 1958123)) (node (node (lf 47832446984199) (lf 3342715) (lf 47832446984199) (lf 47832446984199)) (lf 797232803100295312) (lf 62127843385361) (lf 2056419)) (node (node (lf 8117414155484147122316) (lf 15771861020) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101716973658265) (lf 12765696389844770185242) (lf 8523833455))) (node (node (node (lf 40133852209157) (lf 3522863) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540137479) (lf 12080627764) (lf 56628540137479) (lf 56628540137479)) (lf 581699) (lf 9076870068535266394278)) (node (node (lf 10403094675) (lf 3244381) (lf 10403094675) (lf 10403094675)) (node (lf 7315234829) (lf 136354743648356) (lf 7315234829) (lf 7315234829)) (lf 647235) (lf 9298240007368015970476)) (node (node (lf 18143619768341) (lf 98965710602256) (lf 18143619768341) (lf 18143619768341)) (lf 6863008549520194945170) (lf 16174948497) (lf 7852433461)) (node (node (lf 105014032031887) (lf 10604077086) (lf 105014032031887) (lf 105014032031887)) (lf 3959840795) (lf 14832853149) (lf 1729451534465302640)))) (node (node (node (node (lf 1089541) (lf 3408145) (lf 1089541) (lf 1089541)) (node (lf 88521357631633) (lf 14362632278) (lf 88521357631633) (lf 88521357631633)) (lf 33538661785629) (lf 14967070935)) (node (node (lf 7379454317793767399556) (lf 3506497) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 15301640259) (lf 26940786647049) (lf 26940786647049)) (lf 125908377247941) (lf 62129453998121)) (node (node (lf 46732801122309) (lf 3506535) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 5167947789) (lf 111225344864161882050265136)) (node (node (lf 10404369013426501148690) (lf 100065759117336) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163456660) (lf 1540295950055694406) (lf 16712016057))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 1859747) (lf 98967321215016) (lf 1859747) (lf 1859747)) (lf 4228341815) (lf 106993846205060452603936802)) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 8560118009301034123428) (lf 125357748158536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520135) (lf 136905372803273)) (node (node (lf 30238247673875) (lf 3539315) (lf 30238247673875) (lf 30238247673875)) (lf 3288719377) (lf 7449862223) (lf 958563)) (node (node (lf 51131384569869) (lf 10940022812) (lf 51131384569869) (lf 51131384569869)) (lf 7010591510958326464662) (lf 1745049) (lf 8389369917))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (lf 105015844192430) (lf 1062975421309026468)) (node (node (lf 82209907429036952849055752) (lf 3473749) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1925295) (lf 125358687682646) (lf 1925295) (lf 1925295)) (lf 12101532530700077006856) (lf 62129722662957)) (node (node (lf 87421443301511) (lf 3506557) (lf 87421443301511) (lf 87421443301511)) (lf 3691421747) (lf 132505178595529) (lf 1859763)) (node (node (lf 34636696838159) (lf 10470015004) (lf 34636696838159) (lf 34636696838159)) (lf 833265998702641304) (lf 14698569883) (lf 8523604031))) (node (node (node (lf 40134926016521) (lf 3391797) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059377319) (lf 116560447045686) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 9076870067985174806694)) (node (node (lf 14161240211) (lf 3211615) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 15772467302) (lf 15906250925) (lf 15906250925)) (lf 876635) (lf 69826438291535)) (node (node (lf 10330320810210796666888) (lf 109960827043856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661720085) (lf 14295916691) (lf 8121147447)) (node (node (lf 8191075032088930599054) (lf 138549069316126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12685107355) (lf 14832803997) (lf 3227907))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1318945) (lf 12080930868) (lf 1318945) (lf 1318945)) (lf 12550824091) (lf 139103053717661)) (node (node (lf 92918464454791) (lf 3359031) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617059360903) (lf 15772074038) (lf 100617059360903) (lf 100617059360903)) (lf 55531042054213) (lf 62129454243913)) (node (node (lf 46730922074131) (lf 3162467) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 16107044971) (lf 15906349229) (lf 15906349229)) (lf 1695939) (lf 132507192058063)) (node (node (lf 10268893333) (lf 9664552976) (lf 10268893333) (lf 10268893333)) (lf 93091568025196665124454420) (lf 1744981) (lf 7986798647))) (node (node (node (lf 4630618117) (lf 3211543) (lf 4630618117) (lf 4630618117)) (node (lf 10805813393) (lf 1925155) (lf 10805813393) (lf 10805813393)) (lf 139100906021021) (lf 122610245099679)) (node (node (lf 9887797121270329483268) (lf 3260741) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10920940892388331913224) (lf 1925315) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8412634141899923931268) (lf 136905372803303)) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 14832738501) (lf 132507057856721)) (node (node (lf 120407194820755) (lf 117657945423896) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579116744491030) (lf 14967038103) (lf 8523833435))) (node (node (node (lf 1543577607) (lf 3522847) (lf 1543577607) (lf 1543577607)) (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 8523341879) (lf 57731139018789)) (node (node (lf 96217938927759) (lf 3244363) (lf 96217938927759) (lf 96217938927759)) (node (lf 385069) (lf 136352864600136) (lf 385069) (lf 385069)) (lf 8486430125394151096454) (lf 8855486620552901755048)) (node (node (lf 30238247673863) (lf 3473785) (lf 30238247673863) (lf 30238247673863)) (lf 97318524493969) (lf 13893165199) (lf 1007667)) (node (node (lf 86322065875085) (lf 13087506460) (lf 86322065875085) (lf 86322065875085)) (lf 9076653868811560468630) (lf 1117010369560772760) (lf 139105067049149))) (node (node (node (lf 7305658333200028598407) (lf 3522857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 516145) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252850312) (lf 3424599) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 15638012101) (lf 132507057823949)) (node (node (lf 118209782145171) (lf 3244417) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 14027432137) (lf 8121131093)) (node (node (lf 105014166282395) (lf 100066161770526) (lf 105014166282395) (lf 105014166282395)) (lf 1531963) (lf 51133398294557) (lf 1040509)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 2214846489) (lf 1335363) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 69825364451415)) (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 12214845494) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021381) (lf 62129454227529)) (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 16912449643) (lf 4228259887) (lf 4228259887)) (lf 1053962173398220994) (lf 1080995317913600174)) (node (node (lf 6789122479188201341064) (lf 9664708624) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 1531287651155091476) (lf 16712130743))) (node (node (node (lf 78582687194285503361908741) (lf 3473689) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (lf 139100905906333) (lf 1826977)) (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104984289447) (lf 16644595832) (lf 128104984289447) (lf 128104984289447)) (lf 56630687899719) (lf 136904835915945)) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 8707854109071898083468) (lf 1085498367919587536)) (node (node (lf 981886983952621714) (lf 15771828248) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503480342) (lf 16711868629) (lf 16980599003))) (node (node (node (lf 2617434119) (lf 3260709) (lf 2617434119) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 11275165736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 107598678076773038304034852)) (node (node (lf 113811198828687) (lf 3178833) (lf 113811198828687) (lf 113811198828687)) (node (lf 876603) (lf 125358553464916) (lf 876603) (lf 876603)) (lf 40136939708425) (lf 876643)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 8781650092566125265038) (lf 2023651)) (node (node (lf 8117288054694580748428) (lf 125354795368476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107875993) (lf 6241869851) (lf 139104999932092))) (node (node (node (lf 40134925950983) (lf 3309867) (lf 40134925950983) (lf 40134925950983)) (node (lf 56628540153895) (lf 131953475846196) (lf 56628540153895) (lf 56628540153895)) (lf 401441) (lf 127008828350631)) (node (node (lf 3422740499) (lf 3359067) (lf 3422740499) (lf 3422740499)) (node (lf 3020201997) (lf 15301697636) (lf 3020201997) (lf 3020201997)) (lf 630851) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 9663963152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170899) (lf 132505178579089) (lf 8389566517)) (node (node (lf 87421577519247) (lf 117658348077086) (lf 87421577519247) (lf 87421577519247)) (lf 4228341811) (lf 12839492372788972978204) (lf 1024121)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 2214830097) (lf 14227767331) (lf 2214830097) (lf 2214830097)) (lf 4094074909) (lf 69825364418591)) (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (lf 112713432342661) (lf 57731139051561)) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154436111) (lf 136355548954736) (lf 3154436111) (lf 3154436111)) (lf 7315529805) (lf 62129856946257)) (node (node (lf 50029859676187) (lf 10939990040) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163571348) (lf 990909030104334484) (lf 2039929))) (node (node (node (lf 13221568645) (lf 3277083) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 16912769148) (lf 1351843) (lf 1351843)) (lf 1135011022429847708) (lf 122060556337312)) (node (node (lf 918828891648401540) (lf 3375433) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128105521160357) (lf 1597566) (lf 128105521160357) (lf 128105521160357)) (lf 98531217785703672605851654) (lf 132506789388457)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719401) (lf 7449747535) (lf 1085498367650955440)) (node (node (lf 51129505521685) (lf 10201579544) (lf 51129505521685) (lf 51129505521685)) (lf 101717107859607) (lf 16711868569) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 138549740404776) (lf 99517145063557) (lf 99517145063557)) (lf 96114251522628260181950494) (lf 1062977070778040516)) (node (node (lf 26939175837705) (lf 3375445) (lf 26939175837705) (lf 26939175837705)) (node (lf 1925293) (lf 136353669906516) (lf 1925293) (lf 1925293)) (lf 12101424440460528091144) (lf 1925347)) (node (node (lf 84022336846697872777953286) (lf 3391869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1080961229026328744) (lf 12396716465226540220488) (lf 2056403)) (node (node (lf 8117414157133615890572) (lf 131951865233436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614280873) (lf 14832853203) (lf 8523833439))) (node (node (node (lf 40134925950981) (lf 3277107) (lf 40134925950981) (lf 40134925950981)) (node (lf 88858040197222780681601030) (lf 12214362166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 811075) (lf 8781695141208057757862)) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (node (lf 90673421238059478307602444) (lf 138553766936676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 745551) (lf 1957999)) (node (node (lf 13745439023113) (lf 100065222246416) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 8855378520966094717072) (lf 8523817079)) (node (node (lf 105014031999119) (lf 15771877406) (lf 105014031999119) (lf 105014031999119)) (lf 8254873627) (lf 121510733455517) (lf 3162371)))) (node (node (node (node (lf 872488965) (lf 3457297) (lf 872488965) (lf 872488965)) (node (lf 10805829789) (lf 15301640227) (lf 10805829789) (lf 10805829789)) (lf 68723570810909) (lf 14967070879)) (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 10920688686960707141640) (lf 15302418532) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747289221) (lf 66527500509225)) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122137102) (lf 16644030584) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7315628109) (lf 132507192107241)) (node (node (lf 87421711769747) (lf 10201096216) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 1540282755446259734) (lf 136905708339384))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 15504023779)) (node (node (lf 25840603766799) (lf 3490121) (lf 25840603766799) (lf 25840603766799)) (node (lf 8560081976655523119240) (lf 126457259802696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 136905372803241)) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (lf 3288703017) (lf 14027448519) (lf 958515)) (node (node (lf 85835946946058649289785356) (lf 92369446043676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9076653869361651925158) (lf 16711852185) (lf 68726792364093))) (node (node (node (lf 13355835527) (lf 3375401) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (lf 105015844126878) (lf 1062977070777794724)) (node (node (lf 6493974569610265067656) (lf 3490133) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1532067) (lf 126458199326806) (lf 1532067) (lf 1532067)) (lf 114912455614661) (lf 68726792429645)) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 114912858284177) (lf 1728691)) (node (node (lf 86441664369572614550798358) (lf 10603487262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116994424628740264) (lf 16846119067) (lf 69827243532351))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196615) (lf 117659958689846) (lf 96218610196615) (lf 96218610196615)) (lf 1859779) (lf 1908841)) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 131956831289446) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 1261025489527685140) (lf 116557896908816) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11363464594523139899412) (lf 14698602707) (lf 8523800679)) (node (node (lf 8191210140627843104918) (lf 10604232734) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16845873339) (lf 16980353229) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16723d6c6d10f59 0x181c4ec4b23895e 0xef43a983c4964b 0x974214839c877b) (w 0xdac1e0425d8262 0x243e4ac890e878b 0x20ac40888e30b3d 0xe0a594c183164f)) (q (w 0xd743ba8b2b822e 0x2cbe4b088e2965b 0x25844434b31916e 0xeac59ac82b1667) (w 0x2cde08b835d02fe 0x7524abc95912ad 0xea259cc52b0a4e 0x93c168845304d2))) (q (q (w 0x1fe43ff884910d6 0x1e0c00387f70ffa 0x1d4c3ae86749677 0x2cfe0a5817e967b) (w 0x143c05d80c501c5 0x75c1fe81ae818b 0x2cbc4154b41839e 0x60c5a2c5a11687)) (q (w 0x187c2874b4780f6 0x1d0c2d04b498c4a 0x54c1ae83aa9697 0x257e4b0895e969b) (w 0x2d3e1cd82b5072d 0x299a42cc92d10b1 0x2d465378a730dca 0x2b5456c86e5159d)))) (q (q (q (w 0x2d563a687ca96a7 0x2b1a5abc63b0cc9 0x2d6e2e28b598b86 0x26cc5aec5c11345) (w 0x256441d4b5f96b6 0x238c4b088d69077 0x2d8e2ce858d16c3 0x16425b2c9591131)) (q (w 0x24e43a54b6796c2 0xf6452a49399022 0x8844fd4b6987aa 0x21fe4a2887e96d7) (w 0x2db648d893711d1 0x23625b7cb3310f5 0x2d9443e4b7192b2 0x2dce1bf8b6588e2))) (q (q (w 0xfde2e983f70339 0x20f42e9c94511b5 0x2b2a41ec1c50b26 0xf6c53848db8b86) (w 0xb8a5bacb69147a 0x8dc129825915e2 0x209e413815696ef 0xe2244bcb33112d)) (q (w 0x11c439f889b10fe 0x1d4c1cb487f96e6 0xc6c18b83a89137 0x2dce10d81fc8637) (w 0xe125bcc8870751 0x1cfc1bf4b7b86ba 0x1b943e9437f8712 0x202e405883e8713))))) (q (q (q (q (w 0x13fc43789011195 0xdbc1cb483f85a2 0xb44403887096fb 0x2dfe14183bc90e3) (w 0x1f3a5c0c7490c99 0x1e0458f4b83885a 0x2e1e3d882e2970b 0x21f25c4c2f905c5)) (q (w 0x2abc00d4b8b92b2 0xf6c5454aaf9466 0x1bac3e94b8d879e 0x220a5c8c609171f) (w 0x2e5646f8b93920a 0x2e662c88b97870a 0x23725cdc77506ba 0x16445cec911126e))) (q (q (w 0x10b41cb4b9f8c9a 0x2e8e13e83bc9743 0x2e6246fc90511bd 0xf5c3cf4ba58eea) (w 0x8dc11c82c0974f 0x2eae36d87d29753 0x245a5d6cb711285 0x2ec64868baf92c2)) (q (w 0xf0a5d9c6e50e5d 0x17825dac7510ebe 0x202c0df4bb78f5e 0x1fac58b480b9106) (w 0xb425ddcb1f1773 0x180c5c1486f90de 0x2efe0d181fc977b 0x26425e0c7f31361)))) (q (q (q (w 0xd3c39c4bc38c06 0x27a400d4bc58dda 0x1e541e149e993c2 0x2e861b58ba0978f) (w 0x2a3c0b0815b0035 0xf645314bc9956e 0xf344ce4bcb934a 0xf6452d4bcd9336)) (q (w 0xea25e6cbcd07a6 0x25644304bcf888e 0x126432d4bd190fa 0x2f4e3d987608933) (w 0x1ff25eac07d12d1 0x1c4358bd7927e 0x196c18186f497b3 0x10ac1714bdb8cae))) (q (q (w 0x2f5c4634bdd884a 0x231a5ebc4ff000e 0xdac1cc4bdf927e 0x23644ac88b897c3) (w 0x17825f2c4d517c7 0x195a5f3c1a30bf2 0x1bbc32c4be98dde 0x2fb61ae83a897d7)) (q (w 0x10bc1714bef8f06 0x100c22e4bf1884e 0x201222ec20303fa 0xdbc07f4805900e) (w 0x202446c858a900f 0x116417f82e297e7 0xdac1e28399072e 0x2fde1b8876097eb)))))) (q (q (q (q (q (w 0x2fe62c584810cad 0x22345fdc90511d5 0x2df60918b7c97fb 0xa825ffc1231741) (w 0x300e3488c01848e 0x2e82602c37105c5 0x111c5f74c078262 0x30263d7876097df)) (q (w 0x302e12386970c99 0x303644184191659 0x1cba607c7890b39 0x167a608c73705fa) (w 0x1e245a64c1397fa 0xc84156828e969b 0x305e1a282a4982b 0x22fa60ccbfd0759))) (q (q (w 0x30764328c1b920a 0x614419c80f1065 0x308609c8182983f 0x2702611c4870b15) (w 0x174c4ad4c258222 0x1ffc3fe80068ba7 0x1ffe4088b788ffb 0x81c408c82d0309)) (q (w 0x23642c7495b9012 0x309e2a8872e96f3 0x7fa614c69709b1 0x15fc5e94c2b8342) (w 0x30a603f8c2897a7 0x30b6530848714cd 0x30be540848714f5 0x8e41448c050781)))) (q (q (q (w 0x30c61b58394980b 0x223a433c80f10cd 0xa04171488f901e 0x30d608b8b7a9867) (w 0xb42407c80f1109 0x97c618488597b2 0x30de1e68be097b3 0x196a5bcc11716f1)) (q (w 0x21ac1684c398902 0x30ee03f84d890d7 0x13fa61ec69715e5 0x108c17148c7918e) (w 0x24dc49a44238852 0x121c34784d4926b 0x2e0c3ac839a987f 0x68c2f04c41885a))) (q (q (w 0x311603481849887 0x21f643e89591059 0x300a623c90f1171 0x4444e44c03868a) (w 0x312e48788609893 0x262626c03d072d 0xbfc1cb4c4f806a 0x1dd408b838498a3)) (q (w 0x2f3e3c18bce98a7 0x1e0c0a18455166d 0x315e21689d698ab 0x20bc45ec9371179) (w 0x309608b8c2498b3 0x164207dc0fb06e9 0x23642c64c5b97c6 0xf3461848099012))))) (q (q (q (q (w 0x1fc03d897298bb 0x31861e683c498bf 0x1e7a631c6f10cb1 0x2dc44164c658f16) (w 0x1fe43fb800698cf 0x1fe61e6879e8fef 0x218a634cb2f10f5 0x31b64178c6b926e)) (q (w 0x2cfc637cb430b45 0x168a638c7890296 0x52c1ae8c739832 0x203c6294c758f12) (w 0x163c633817e98ef 0x8bc1198c5298f3 0x31f60a3818298f7 0xeba63fc1a30a1d))) (q (q (w 0x3052640c789088a 0x1d0c1d34c158472 0x21f41c243a7875e 0x320e03a8184875f) (w 0x168a642c4a30cb5 0x612643c78911c6 0x1a5c1514c898226 0x2c40724c8b848e)) (q (w 0x20c45c98382991b 0x31640c14b938e76 0x32461a880e4991f 0x322a649c1390405) (w 0x307603f8c29183a 0x49464ac19f01fd 0x325e4b0885e824b 0x24c0734887910e)))) (q (q (q (w 0x32660d181d08127 0x7f2639c78918e5 0x101c3b04c9b81ea 0x1a40c744098812) (w 0x10ce1fe8432993b 0x168a64fc32901a1 0x2ff42d14ca18272 0x10da1d8c7890762)) (q (w 0xd4c0494bfd85fe 0x328e07c85848127 0x10d621a82d50871 0x10e62f182070c6d) (w 0x2baa652cb6f0705 0x31d625485b318ea 0x217c1a2869d0549 0x321c39b89611636))) (q (q (w 0x2bac262814b0a7e 0x2964190807f0b66 0x31d453a8ba7051e 0x2b2c23d84a90472) (w 0x1944db8a8f0b82 0x19b433885c504ce 0x121c60e4c758f16 0x23644ad80e0983b)) (q (w 0x12942c880370076 0x2f4414f495b8902 0x256c32d823f06fe 0xd543728b210832) (w 0x1cdc608872f066a 0x1fc56d81170eea 0x6124adca591596 0x25644178b790872))))))) (q (q (q (q (q (q (w 0xa944318861126e 0x256c58d83450d3a 0x45c03f8c1d15f2 0x150c29f85470eea) (w 0x131456d8acb0a02 0x29d42d985bb0b82 0xa141448a590ff2 0x99c2e289b718ea)) (q (w 0x19423d84a90f16 0x10e6338866f0cda 0x80c0ff854718fd 0x1962336c47b1692) (w 0x218e32d866f8a52 0x256e088821518e1 0x24325a4c8670541 0x6941024b7992c2))) (q (q (w 0x192a0d2c45902c6 0x1cc25e8c3850e92 0x612292c7370a4a 0x1fc34e82a518da) (w 0x31d603f82a4983b 0x1d143f04c7f8d3a 0x328c3b04c878cca 0x1b6428686d7154e)) (q (w 0x12bc30b859e954f 0x329e08889c29947 0x18da654c0f3026d 0xbe41ca4cab8bc6) (w 0x32b617e87cd0eb2 0x163a657c0c701cd 0x65c41f4cb18bda 0x1a9c3cf4cb3832a)))) (q (q (q (w 0xb5422f4cb58f16 0x18fc33c4cb785a6 0x5ba65cc78b0d46 0x137265dc00b0012) (w 0x313462e4be397c6 0x121c2c84c4d86d6 0x59c5574cbd8ee2 0x16845b0858e997f)) (q (w 0x1fc03c897c9983 0x3316482891c9987 0x331e3358b6d0b45 0xe5245fccc5117d) (w 0x331616a836d04ca 0xf0a664c9591231 0x2aba665c06300ca 0xe5c61880f3007a))) (q (q (w 0x15143874ccd86d6 0x334662384d8999f 0x334e37e86ff107d 0x19d266acb3109b1) (w 0x17042644cd78c7e 0x24ca66cc47b0b66 0x2d842d14933928a 0x336e3c284af0b1e)) (q (w 0x1d24482891d0cd1 0x1e142d183b111d6 0x174e2e987c08763 0x1af458445938b26) (w 0x241448948eb9586 0x337e5ce864899bb 0x246a670c6db0f99 0x332446c491b926e))))) (q (q (q (q (w 0x132c616859091b3 0x245e64b89169993 0x325e13381390785 0x2ff2488c9371221) (w 0x2ff61cc839707f2 0xcca45dc9331175 0x1d641cb4933818e 0x178c08087cf19c7)) (q (w 0x193a672c58b0b22 0xe5c11f875919c2 0x12a433c4ce1873a 0xa241df4ce784ce) (w 0x33ae597894099d3 0xe72676c1a10815 0x742677c033006a 0x2eb42c74cf18342))) (q (q (w 0x1a7c3458abe975b 0x33d637287cc99e7 0x33de57284af1589 0x19345bccb7911c5) (w 0x18ec25784870b46 0x2e261918b8899f3 0xe5267dc0590cf1 0x1d741cc4cfd8eba)) (q (w 0x2016402800699ff 0xf0a680c07d09b9 0x12bc1d84d03851a 0x341e06382029a0b) (w 0x2c7a684c3f908bd 0xb6c21b4d0b8fce 0x34361308398886f 0x16442c581b503bd)))) (q (q (q (w 0x25844a288d7108a 0x121c2d088e311ce 0xcac1df41b58ee2 0xf1419383c2908b) (w 0x239e17188e386d6 0x136a4a2c74d0f62 0x18ec33348bb9176 0x34463c983c49a1f)) (q (w 0x34261e288e31a11 0x2a22628cc510731 0x316c26c4d138fd6 0x227e450889e9a2b) (w 0x116c1de83290405 0x346619083bc9a2f 0x12bc68dc63b0cd1 0x347e10581b49a3b))) (q (q (w 0x3422690c2f906ad 0xdac1cb88e317ea 0x34961a1898a9a47 0x153a68ec7851a39) (w 0x12bc6634d278192 0x20c2663c7810df2 0x17406f4cdd99ba 0x3dc3b04d2980ae)) (q (w 0x264468f89a89a57 0x4400481369a3f 0x34be03083be9a5b 0x26da698c7eb136d) (w 0x34c44d84d338fce 0x34d63b18cb09a63 0x34de37384950cad 0x32c63ba811b1961)))))) (q (q (q (q (q (w 0x211a69cc63f0ce5 0x1dec5c248479142 0x1fbc34f8ac8970b 0x2a8c2874d3b8f32) (w 0x13fc5ef88a49547 0x1fcc58d4bdf8926 0x2c6269fc7e91a7b 0x19726a0c7ef0fe6)) (q (w 0x35163e58d438eaa 0x351e564848715ed 0x352601c830104c9 0x352264fc05d193d) (w 0x8e41484d49846e 0xdd611d83748523 0x1c423dac6d90f69 0x11ec26347118daa))) (q (q (w 0x190623f8640898f 0x1612262c47b0989 0x11e4252458588fa 0x129e23c84a6894b) (w 0xa52147c239051d 0x8e414942958472 0x132623d84c88527 0x1bca387c6d50e1d)) (q (w 0x1b4c37a46f38da6 0x99611b82648deb 0x3182131c23704c5 0x101c07d4c618f1e) (w 0x101e3c787f881f7 0x333a3fcc2371711 0x1b2c3714b898daa 0x1b8636586e08dc7)))) (q (q (q (w 0x9ea13bc23104ed 0x8c413c427b8462 0xda6119836884f3 0x12da249c4730925) (w 0x1b3438244b788ea 0x124623984908e0b 0x1c0a380c6cd0e01 0x1b3c31e47038d9a)) (q (w 0x93e117824e8c7b 0x2dea128c22f04a1 0x28ec5e44b7b8ed2 0x30d63ba8c349793) (w 0x3472626c3cd1899 0x1e145914ccf8d06 0x302e3b98c0a9a3b 0x3202651c1451945))) (q (q (w 0x10ac6564c8182a6 0x30163c98c04995b 0x3312336c21f0cd9 0x1dfc6434cc585be) (w 0x331e3438cc6990f 0x2fd2669c6cd19a5 0x540624bf591c6 0x33e63c28cf8818b)) (q (w 0x1a59dc22f1675 0x1fec00348039006 0x1e40080068ff7 0x3c2017c80d005d) (w 0x21a416840f19046 0xb4643682d09003 0xc7a17bc87305ed 0x21dc1b4431f90ea))))) (q (q (q (q (w 0xda643c8368901b 0x13fa411c8c309fd 0x232427f4869918a 0x21ce46584fe90db) (w 0x175227fc8cd09fd 0x23c42ea487591de 0x21de485863c8bab 0x18f243cc9090c79)) (q (w 0x24ec3a5463d920e 0x1d2e49e874a9187 0x1eb2462c9550f59 0x25443d648c992a6) (w 0x21d64b088748f5b 0x175217bc95905ed 0x256446145d592b2 0x207e49b881e9187))) (q (q (w 0x3c2418c9051061 0x228442040f1920a 0x208645088209083 0xc7a017c8a1005d) (w 0x2534456431f9142 0x22b64a688fa9143 0x208a400c94d1001 0x253431e4823929a)) (q (w 0x205e4a788168c7b 0x248a425c94f1095 0x253c3fd48cb929e 0x21a64a788688ff7) (w 0x215a426c93f1099 0x24fc4524857927e 0x22c649f88b0914b 0x229a427c92d109d)))) (q (q (q (w 0x24b445948a7925a 0x233649688d29167 0xb42003c92d000d 0x24b443642d1925a) (w 0x206e480881a90db 0x200a454c9011151 0x240443948039202 0x214e44a885290e7)) (q (w 0x217241cc8951071 0x225440a485d912a 0x141e283801a902b 0x6a23ec47d0035) (w 0x283400d447988f2 0x11ee23d801a912b 0x6a23fc47f0035 0x142c00d45038a06))) (q (q (w 0x234e521801a8a17 0x6a477ca9f0035 0x2a5c00d48f19526 0x2406559801a91f7) (w 0x6a482cab70035 0x2a6c00d49079556 0x242e53c801a9213 0x6a491c9a10035)) (q (w 0x25ec00d492d94be 0x6e4e3801a926f 0x143a00cc0190a1d 0x3c287493b9422) (w 0x5600a850e801f 0x1902287ca2b1275 0x8ec07d4641847a 0x2256116889481f7)))))))) (q (q (q (q (q (q (q (w 0x21da23fc23d08fd 0x8d443c4877846a 0x18f611a863c90f3 0x23ba469ca0311a5) (w 0x285447848ef9442 0x23ee50c88fa91e3 0x2412480ca371201 0x28bc48349059476)) (q (w 0x242650e8908920f 0x248a485ca0b1215 0x281c4964923932e 0x24de4b88936925b) (w 0xef200dc9bd0035 0x24062493b980a 0x24f63418cf8818b 0x193a49fc24717a1))) (q (q (w 0x2e041c0494d848e 0x1a5455e494f848e 0xd7c44249518d3e 0xe0c122895386c2) (w 0xd4132495586fe 0x253a4acc39918a2 0x253e3b98b8b121e 0x3c00a8019155d)) (q (w 0x243c3254961961a 0x5840ad8aae92e3 0x11140a983aa82b7 0x26863c9867892f7) (w 0x223c1d549c7850a 0x1ec41a78430941b 0x1b943e987cb0e72 0xc1c3e74a118d6e)))) (q (q (q (w 0xdbc1cc4a2b8de6 0x1d945674a4384b2 0x146c41f4a5f8ece 0x192c32686cb05d6) (w 0x29842578a6894f3 0x185430888729527 0x2be42438aca952f 0x2a7e12b83989537)) (q (w 0x1a4c57c4aab86d6 0x1fa45904ab39596 0x16825c0c7ef156f 0xa0c23e4bd18ef6) (w 0x28ac3e54bb5976a 0x1d943b48a669457 0x123c050883c980b 0x32945a640a18ee2))) (q (q (w 0x192a67cc44506ba 0x165a6a5c8811222 0x34a41e14d4d8902 0xe52694c79502da) (w 0x33141b68d4f807a 0x3546088858c998b 0x6146a9cc670b19 0x355e5b885909aab)) (q (w 0x1f4c3e782fd170d 0x9ac138888485fb 0xf41818264970f 0x1f3c3ac8395072e) (w 0x33141cb4d598fa6 0x4f43fe4cc586da 0x35761378d0e9ab7 0x357e118822f0541))))) (q (q (q (q (w 0x1ebc313857f17cd 0x16040b280fe8c4f 0x3fe091819f06de 0x4f40b2c3650755) (w 0x3586635894697cf 0x5fa6b1c5e31755 0x1f3a6b2c1070276 0xbe41324d678f62)) (q (w 0x35ae29580ba9ad3 0x13726b6c1031005 0xeb26b7c07f090e 0x544824d7184da) (w 0x19926b9cb15001e 0x2c406f4d758df2 0x5040c14d778186 0x51c6ad4d7980d6))) (q (q (w 0x35ee0b689049ab7 0x32fa6bec03b094d 0x11cc2c54cbf82da 0xe6c1b583e29aff) (w 0x24843704d81873a 0x361636588231b07 0x208c4674d8785d6 0x362617586e0919f)) (q (w 0xac24888051155 0x116c499449188e6 0x362e1448bdc9267 0x2c126c6c6cf0c95) (w 0x362e11c8b151b16 0x8e436a832b17b9 0x36463a486689b1f 0x364e118822f0545)))) (q (q (q (w 0x19a26cac48d17e5 0xc346874d9780a2 0x4540c24d998626 0x24444a34d9b80e6) (w 0x1de431d87990c96 0x14f43324d9d8eca 0x365e0278d969b3f 0xeaa6d0c8331295)) (q (w 0x18ec3244da38e92 0x146428f864e9b4b 0x41c08185f09b4f 0x231c43687fd11ee) (w 0xe6c3ac87ce8be3 0x12462c484909b53 0x365a6d5c51f0c91 0x6fa6d6c7790c76))) (q (q (w 0x1de468d4daf8822 0x36c636d87ca9a37 0x36326d9c07f09b5 0x10423c4d8d8d96) (w 0x36de03f81849b6b 0x23ba63ec06b18f9 0x23be0078019002a 0x36e60c28c6d054d)) (q (w 0xf1a6dac2371b69 0x29c0e14dbb82d6 0x36fe11f864e9b7b 0x19226e0c51317e5) (w 0x3926e1c6cb0d9e 0x231a2b2c0c90aca 0xcfc4374dc59162 0xa2433a4dc7866e)))))) (q (q (q (q (q (w 0x544844dc98e12 0x372e5718019001e 0x1f426e6c2670545 0x20cc0c14dcf8f62) (w 0x374e3c38d5c9ba3 0x13726eac9170549 0x25826ebc82f117a 0x14ec3344dd98f5e)) (q (w 0x1e1c31d86851aba 0xcac1714d5d84de 0x1d543d886790ce6 0x376e3e987cf0dda) (w 0x25826eec70712c1 0x25826efc55d0ad2 0x1ec43e64de19722 0x10b41328c309bc7))) (q (q (w 0x31341324de5980e 0x19ea6f3c3cd1862 0x1bb43e64de98e12 0x1ff26f5c2e317ba) (w 0x35e66bc8d651b36 0x379a6f6cc670b15 0x34266308d09196e 0x247a6f7c0151b69)) (q (w 0x2cd41d34df1911e 0x1ffc42f4b358306 0x2c5400c8d728fff 0x37ce4878dc29ae7) (w 0x19a26fac42d1721 0x18ec3c3826f1baa 0x1a7461e4dd58d0a 0xe3e1c787ce987b)))) (q (q (q (w 0x7ae0fb81eb01c1 0xe526e6cdcd0785 0x6a6fbc23b046e 0x192200dc133026a) (w 0xd2c0724df9921e 0x6400a89069bf7 0x49c00d4dfd9612 0x8ec604850e8037)) (q (w 0xa3a6ffc47f08f6 0x380633c86730656 0xe5a320c6d70c81 0x31c0724d4f9a9e) (w 0x116c6744e038696 0x4cc211839699d3 0x30864198c209c0b 0x2582443c8870545))) (q (q (w 0x1b7c3244e078192 0xeaa3b5c76b090a 0x135a704c143088a 0x237c2c54e0b8952) (w 0x9cc1d44e0d9226 0xeb2139c7870886 0x21ac4018d5b04ea 0x14cc3324d5b90de)) (q (w 0x8fc1cc45378a6e 0x39c01880e49c1f 0x356e3c38d5a9c23 0x19cc21cc4390ce9) (w 0x150c2d484c49c27 0x10143da45a980c6 0x39c01880ba9c2b 0x4ac1cb403181ca))))) (q (q (q (q (w 0x7f419680d081cb 0x346284861f03fe 0x296270bc7eb14a5 0x294a70cca530fd6) (w 0x1fbc52b4e1b8fe2 0x387e3f48a589c3b 0x1f9c52c4e2194aa 0x185c3c081b49c47)) (q (w 0x389e2c287609c4b 0x1f2a714c60d0b39 0x388c52b4e2b8dca 0x340e3c98d029c5b) (w 0x13122c9c7450b25 0x121c26c4e2f8a7e 0x15c67d4e31895e 0x38ce00788d299f7))) (q (q (w 0x38ca71ac2870779 0x2932719c019002a 0x99271bca450d12 0x196a329c0410ca6) (w 0x228c2494e3999fe 0x31441324e3b8fee 0x97c32c4e3d8732 0x2cbc2d04e3f8dd2)) (q (w 0x390e3728a529c83 0x164426e81011939 0x308e3b88c22993b 0x1e7a722c63f0cb1) (w 0x18fc32b4e478d66 0xcbc4224e498d46 0x392e3c285a0908b 0x3182726c28d1971)))) (q (q (q (w 0x34be1b5878f1a5e 0x3542727cbaf199d 0x1841494d51890e 0x394e13383bc9ca3) (w 0x39563c586a30f3d 0x2012178c2f11b09 0x13fc2d0813f0292 0x167c5b686649caf)) (q (w 0x1b945aa8e469cb3 0x39765b686689cb7 0x71272fc7811981 0x121c5cf4e61881a) (w 0x1dc431d86831cc7 0x399e0c881c09ccb 0x239a734cb2f0b45 0x1f4c3a687b10606))) (q (q (w 0xa4a473cc310f9e 0x17ec3e94e6b8642 0x39be2b887389cdb 0x2f62738ccdf0b21) (w 0x7cc0e74bd98852 0x172c2c741ed83da 0x39ce0a585a283e7 0x15d426b807b12f1)) (q (w 0x25e623984750aa2 0x250273acb670b45 0x18fc3b04e779666 0x39ee6a9817e9cf3) (w 0xe741cb836f1b69 0x1fc5204e7d8b2e 0x18da73fc3d70306 0x11d47394e818aa2))))))) (q (q (q (q (q (q (w 0x2e541c14e838f12 0x3a1e3f48ab49d0b 0x2a42744c5750c6d 0x3a1c5564e8b8ae2) (w 0x3a3e25c86729d1b 0xe0a748c0cf0405 0xc0c1314e938236 0x3a5e32a85969d2b)) (q (w 0x3a2a748c6251d21 0x2834476497992f2 0x2d265a48914941b 0x31c2745c80f1229) (w 0x21ec1c14e998222 0x50c1d54e9b9272 0x1f9c5584e9d86ba 0x3a8645e84d89d3f))) (q (q (w 0x3a72751cc3b1481 0x45c5b34e9d88aa 0x16ec54c8a951d06 0x2ad2752c4730b66) (w 0x1b9432c4e9f9d3e 0x3aa6252865a9d4f 0x1fc26c8b311ce5 0xf64520899f0d3a)) (q (w 0x1e24239847507ae 0x8642ac84d69d57 0x339473f8eab02f6 0x271447b842d119a) (w 0x16442c581110bde 0x13d423a8ea514ba 0x2ac427d84ef08e6 0x2dc447688330296)))) (q (q (q (w 0x3a0c47488bd11ca 0xeaa0bdc5c5133e 0x45c2c844d7888e 0x1962277c4730eea) (w 0x1ec0c144f5871a 0xd743b7838289f7 0xe5c15b839a919b 0x3a962f187ca9cff)) (q (w 0x1e62756c3250e5d 0x1b946f14eaf8d2a 0x3abe3be8eae9bc7 0x196a758c7670f31) (w 0x8540bf4eb38c7e 0x2ede30e8bb69d6b 0x318a742ce850b21 0x1f34171875505f2))) (q (q (w 0x1ce41928bdd1bc6 0x25e437286b30e5e 0x35d24bccaa5141e 0x1e2c55a8aa10d0e) (w 0x3a8a507c47708ea 0x283c3cf867f0d72 0x2a744bc8aa91d56 0x3a7c3db817b0ee2)) (q (w 0x22f448d84ef14ba 0x39cc47288e916e2 0x2a544cf8a910f12 0x16ec2e285c11532) (w 0x11d47438aad0b66 0x7fa0bdca7708e6 0x2cc07449798876 0x319c0c04a0f8ade))))) (q (q (q (q (w 0x2a56216838894ef 0x1cc2550cdf911c9 0x1a043244aa58e16 0x195a6bac47708e6) (w 0xb0274ac65b1d2a 0x33ac2d14e9f850a 0x3a8e3bd84750f32 0xf1a740c60d1d01)) (q (w 0x178c6d84eab8f2a 0xdec4614eb78c92 0x3aee14283c29d73 0x3a3275ec6170b39) (w 0x4841cc4e8d8b8a 0xc041314ebf84b2 0x3b0e1e483969d83 0x3b161e4825917c1))) (q (q (w 0x2c72763c7f115b1 0x2cfa764cb170fe2 0x2d2c1d64ecb822e 0x3c00c88fa9d9b) (w 0x2212767cad3002a 0x9cc1d6843d01d6 0xc943874ed18752 0x9641b683949da7)) (q (w 0x1c241a487309dab 0xb0a76bc7d317e2 0xefa76cc2810692 0xa6c26c4edb8f26) (w 0x3b7e66784af1dbb 0x147e28f85cb09fd 0x20fa5fbc79317ed 0x98a770c45108a6)))) (q (q (q (w 0x195c17f8ee38082 0x1d54773c6591dcb 0x3ba637283890f96 0x1994334831904ed) (w 0x3bb631f89c69dd7 0xeaa2afc55f1a4d 0x373a39dc73f0e76 0x2012693c2e317e2)) (q (w 0x248a6e7c10b023a 0x26bc00780150032 0x326e0798c9a9ddf 0x2ede2f9857f176d) (w 0x1e62201c4030359 0x2d2c1d54ef18ed2 0x2cbc599814b0f12 0x3bce1fc82e29697))) (q (q (w 0x37f6584800f1bf9 0x3bd601e80330575 0x7f24a9c9530705 0x1a9477644038806) (w 0x5546b8824e9ddb 0x21bc4358803109a 0xeb402985a2909b 0x252c4a0888f165e)) (q (w 0x14cc25b4d7182aa 0x3be65e78a389def 0x357c77dc85f1666 0x19fc35e8a2d068a) (w 0x39ca77ec2330462 0x22344ca8eff97f6 0x288c5e784af0b8a 0x8cc118878b1472)))))) (q (q (q (q (q (w 0x2fec2d04f018f12 0x2d340a98f03911a 0x8b46914b4d8f12 0x1e62782c78f144e) (w 0x167a783c17f1b42 0x3c262578ccf16da 0x3c12785c3451abd 0x6140c181010272)) (q (w 0x3cc44a4f05879a 0x9f45ee8c4d072e 0x8b46308d2f077e 0xf343c7836b144e) (w 0x3bd677a8aaa9e1b 0x3c3e5098f091445 0x1b0c3578617143e 0x5b41618a1b0d72))) (q (q (w 0x3c4609c823100aa 0x8c436186af1e1d 0x185c1e6878f0f3e 0x290c50d8a1f1e1f) (w 0x3c4444a816701e6 0x290e09c83cd1dea 0x1e3c72387eb1459 0x38945094ef5879a)) (q (w 0x16cc2e08a171436 0x37944dd820b0b76 0x28e45218ef5143e 0xc9c191813913be) (w 0x1e3c16988e308b6 0x3312193c43b079a 0x4e450f845f1e1e 0x5b450d816913be)))) (q (q (q (w 0xdac1cb80f3112a 0xc9c5ee8c4d079a 0x34aa521c22d144e 0xb8c44a8641080a) (w 0x8b41298283050a 0x34ae3c7836b144e 0x284c51683451839 0x8c410a85c1196a)) (q (w 0x4844dd8995079a 0x40414988950246 0x290c1e18d2b1402 0x31341cb878f1472) (w 0x289c1938bdd072a 0x34ae1e6836b045a 0xe5c62685bb026d 0x442e283cd06d6))) (q (q (w 0x289c1938bdd1a56 0x180c4734d2b845a 0x2f7451c8a431a56 0xf341168a27064e) (w 0x28b43f58a38845b 0xf343c7822d1c8e 0x364c6368f04845b 0x8b47868a0100fe)) (q (w 0x170450984070cfe 0x17144ca8327842a 0x239e1e68ba11376 0x265460383271375) (w 0x239c0798187112a 0xf341168c611a5e 0xc9e17d82ba845b 0x239e51a87e71471))))) (q (q (q (q (w 0x12bc334422d845a 0x26ee11a82310f0a 0x3c1a513c135153d 0x121c3264a358416) (w 0x8d611a822f1487 0x2aaa54fc7e91471 0x28c2636c3c9025a 0x4b444a4d2b8fd2)) (q (w 0x36840c248958242 0x95c01982c09b43 0x335e1448cd69bcb 0x8b4712ca9f1461) (w 0x15d411480e6845b 0x3c1603c81849deb 0x3912785c69b1e15 0x288c12c8f0d8dca))) (q (q (w 0x19fc3498689143e 0x1e6473b83ac9e1f 0x3be273bc2330462 0x3c46758894b111e) (w 0x8c41ea8a010d3e 0x1df42e18a130466 0x16f450b822d1412 0x28b2789c5c51462)) (q (w 0x22540618f0b1dea 0x1f419a818f12de 0x8846c98d5f00d2 0x54c4a589df10ce) (w 0x1a7c73b8eb10272 0x1d9c1168a090efa 0x8cc1188f10912b 0x3c3c516496f8efa)))) (q (q (q (w 0x2254500896f0d32 0x1714518822d1412 0x16f450b85c31426 0x1a6678985b51436) (w 0x286c2e08f011425 0x129244ac5b30f3e 0x196432b85ff04c2 0x18fc1c486e50b76)) (q (w 0x1a5c5118a2d143e 0x2804509868d0d3a 0x282433f889507ae 0x170454f8a31045a) (w 0x28c24b7ca9f1462 0x287a4efca9f0b82 0x1a5c5118a2d1e1a 0x277c509868d0d3a))) (q (q (w 0xf5c500896f071a 0x8b4504867f112a 0xa8a4b7ca9f1462 0x8bc11982311df6) (w 0x22541eb8a0112de 0x2a7c518822d1412 0x1fc2e08a1293bf 0x22541eb8a0113be)) (q (w 0x1a644ca822d1412 0x28c244aca9f1462 0x282444a8a9f1dfa 0x8cc77c49df845a) (w 0x1fc151885f1666 0x8c44b789df1426 0x282434c8995045e 0x16ec50b496f845a))))))))) (q (q (q (q (q (q (q (q (w 0x12bc77f891c93bf 0x286c50bc787199e 0x16cc5098a1f1446 0x280436186b90d5e) (w 0x2a7c518889512de 0x28241188699132a 0x97c631422d845a 0x225614b83e28d33)) (q (w 0x1e7a4b7c0f50815 0x14a42524a2d8d7e 0x8b611688e69463 0x8cc118814b0759) (w 0x239e6b082a28467 0x131254fc2811bd1 0x358633a8d5f8a8a 0x364e0b0808b031d))) (q (q (w 0x8ca11acbb10469 0x28141178c3516de 0xf443cf4233845a 0x10345d54de98f1e) (w 0x3be65ce8c229cef 0x287c50982351375 0x1abc35c86c31446 0x8b450287750cfe)) (q (w 0x8d63c783d10f3e 0x38924ddc6030f9d 0x8ce11989950b8a 0x1fc0c2846f053d) (w 0x31ac41885c11426 0x45c63d88811106 0x8d450085c5132a 0x8c471282331412)))) (q (q (q (w 0x277c1168a05045e 0x8be3d388c2845b 0x335a116c22d1a55 0x8b451c42318f26) (w 0x8ce1b88cec845b 0x8b611687811471 0x286a11acb950b1d 0x358a116c22d0b66)) (q (w 0x1504388429f881a 0x12922a0c7310e72 0x8b469549958082 0x1bac2b58738845b) (w 0x8b61168a3893bf 0x21e24cfce8d133d 0x11dc43b487988ee 0x18f623b863c90ef))) (q (q (w 0x267a500c3cd1a5d 0x13bc4cf4a059d06 0x28261e48aaa89df 0x36b2509c6811a35) (w 0x1e4c6744a1b8d02 0x288e3bd8eb0943f 0x39e251cc7651d5d 0x1aac76c4aab8f16)) (q (w 0x335e3b28d7498f7 0x3afa28fc6cb0a3d 0x1aac54f4ce987aa 0x346e1e78d92953f) (w 0x25324bdc78912f5 0x1a046ce494d8ee6 0x34be3c48e729a57 0x35ba6bac7751aad))))) (q (q (q (q (w 0x1dc45f94d6f8d2e 0x364e3b68d9497e7 0x164a6cac7711b81 0x1e1473445938e7a) (w 0x35c63c48d709b3b 0x28249fc773127d 0x1e2476640a18232 0x34261e68d089b5b)) (q (w 0x2726e0c6ab1dad 0x19ea04dc09b0012 0x33a204ec6770e9e 0x1a146e9467786de) (w 0x24f63b8893c8cf7 0x3652674c5e91b25 0x1acc7744d938a2a 0x34263c78d089b2b))) (q (q (w 0x23652a808d155d 0x18ec12387730c99 0x8b40868d6c9ba7 0x2a563018a949adb) (w 0x1f4c6d487571d2d 0x4cc21686070f9e 0x37be00c8dee9c4b 0xacc27287370e16)) (q (w 0x99437984a7056e 0xe5c17180410a52 0x1ebc11b83030b2e 0x1b643ab87590f62) (w 0x10b45c18da90fa6 0x38da15bc6070266 0x2f544d14cf399e6 0x3ae42c84bd59986)))) (q (q (q (w 0x3ac6cb88849c6f 0xe141c0830f07d2 0x203c5f683ad0542 0x1e1c1ae888f10ce) (w 0xe02187c22d04de 0x203c18782a105d2 0xba6137835d10ce 0x366418e87ff0541)) (q (w 0x19ec13787870d0a 0x365c0758802861f 0xe1432683ad0056 0x217c5c5890f1666) (w 0x5ec1ae877310c2 0x91c3c3863b073e 0xc76116826f0d0a 0x203c17480210709))) (q (q (w 0xba61cf817b06ba 0x1c646c487a30e95 0x19343258a790a36 0xa8c15082e9122a) (w 0x21bc4008921063a 0x35741cf817b0ee6 0x18ec3c3826f0d0a 0x1b34123835d061e)) (q (w 0x1d2a187c22d0cf6 0x1e943a5431d8f56 0xc3c18e851b1b0a 0x1934325871905d6) (w 0x5ec3b982e9122a 0x19ec3668d5d073e 0x9bc34282a30542 0x1c12174c63b0f0e)))))) (q (q (q (q (q (w 0x24ac366886b0dba 0x21dc49c42eb845a 0xc761268384861f 0xfa62438be30b15) (w 0x1ce236ec22d1c75 0xdfa38cc6ed06a2 0x10342c787ff972a 0x20063e587cd0bc6)) (q (w 0x75c005821f035d 0x22166a4826503aa 0x24863d785f91705 0x333a495c6410ec1) (w 0x3b7c3264b8391b2 0x23745d788bd1222 0x1dc431d8c2311ae 0x357629487d297c7))) (q (q (w 0x36165998b2f1b59 0x19646d6c5271329 0x1b9472d86571c77 0x12bc09f85a29cd3) (w 0x1afc6f44e738f0a 0xe14745864c9cf3 0x15c42e34e838ee6 0x2d140bf4e8b8c6e)) (q (w 0x1dec3c28b009d1b 0x3abe25786649d2f 0x52c0c04eb98c76 0x23be57888ee9d7f) (w 0x3b36376842b0fa5 0x2962072c3d501c9 0x12cc5eb4ed78d2a 0x8b4725859d027e)))) (q (q (q (w 0x21a447e861a97af 0x3b7e55a8b131db3 0x3ba63c284af0b45 0x1e246678df10759) (w 0x53c1b283ac9df7 0x1fdc412811e9dfb 0xb9c128411f845a 0x28e46c2894085cf)) (q (w 0x33ac51148258296 0x165a5e8cbd119d7 0x1df45474d85894e 0x1df453f4eff8eee) (w 0x1e245734f018ef6 0xaea780cf011516 0x55408f4f0b84fe 0x1f42786c14b029e))) (q (q (w 0x180431b4f0f8c06 0x243c49f4f118ad6 0x3bc44a58943101e 0xdac7614f13822e) (w 0xcb41828ef29d87 0x7fc5b981cf03a2 0x11540a983a6860b 0x7f611181fc865b)) (q (w 0x2caa5b9c8b5096d 0x158c0074b2b86be 0x83c0c14ef38ada 0x8b46594f15828a) (w 0x334e1168cd29967 0x2e1a4aac22d12a9 0x8b453c4b87845a 0x1fde11687f694f3))))) (q (q (q (q (w 0x1fea003c22d000d 0x8b440247fb845a 0x1ff611687fc900b 0x21ba401c22d1005) (w 0x8b4438486f845a 0x21ae116886a90e3 0x20fa168c22d05a1 0x8b46e3483f845a)) (q (w 0x35e61168d789b8f 0x17c2248c22d0921 0x8b46ad45f1845a 0x395e1168e569ab7) (w 0x3b82768c22d1da1 0x8b44a94ee1845a 0x373e1168dce92a7 0xb0a116c22d1099))) (q (q (w 0x9e2426c08b0506 0x21ba78bc80310b6 0x216c13b4f199006 0x3ac6cb8f1b9006) (w 0x1b0c67b8afe9e3b 0x19d278fc6bf0d5e 0x3c8631f82850d4a 0x374c325851b0dc1)) (q (w 0x3c8e12387730c76 0x1d343ac827d0785 0xb8a693c7d11a4e 0x1d643d883c304fa) (w 0x6bc0ea4f258e9a 0x6be005803d0072 0x2142793c7f71025 0x2a3a794c24f1006)))) (q (q (q (w 0x18ec7314f2b9bd2 0x3cb63c58b049cc7 0x3cbe3c4814b1d19 0x15a43974f318222) (w 0x201427f45698dd6 0x18242fc8eee9e67 0x7540f481d69e6b 0x35762938d5c83d3)) (q (w 0xaf23bec77d0f31 0x1f2a79bc2c3006a 0x1de45824f398eb2 0xc1c0eb47778eee) (w 0x8e46194f3b8612 0x192279ec09d1867 0xf2c4714cd199a2 0x3f42ee81ac9e7f))) (q (q (w 0x12c46e788769e83 0x1fec4134f43895e 0x83c0a28e8c904f 0xb4c16d84309e8b) (w 0x3d261e48c309e8f 0x34327a5c0eb023d 0x2e27a6c12d0796 0x105c74940b98612)) (q (w 0x120c79943098eea 0x162c08c81091d27 0x12c425587631a6a 0x3aee3c98eba8ec7) (w 0x165a513c3c9144d 0x52c1d54f4f826a 0x1f327a8c35d0f12 0x19627a9c6d30db2))))))) (q (q (q (q (q (q (w 0x99c33a4f55932a 0x3c863c98f209eaf 0xa9a7acc0590989 0x1943394f5b848e) (w 0x22c425b4f5d8cea 0x3d4c58848b1918e 0x3d7e1378bec9ea7 0x6027b0c1170301)) (q (w 0x1d247574f639066 0x209613788249ecb 0xf027b3c26f0549 0x192a728c3bf1ca2) (w 0x12a404e4b499692 0x2dce4028b729ed3 0x195a7b5c03f0949 0x63a771c6591dc6))) (q (q (w 0x1fa458a4f6d8252 0x3dc62ba872e9edf 0x3dc27b9cf6f1619 0x11727bac6d30daa) (w 0xd5a7bbc06300be 0xb7416b83551eea 0x3dd43538f729eeb 0x3dce16e82d706ae)) (q (w 0x3d4e20684191ea5 0x47c2f385eb118d 0x2ddc32c411f8ffa 0x1b4c17082dd15e2) (w 0x170426242e18dae 0xab46324b778b66 0x2c343c586af0cea 0x3dcc36b86d51ede)))) (q (q (q (w 0x3de63f48b0c9ee7 0x3dee1e7815f0779 0x3df6509859b074d 0x1e3c1b58aa70785) (w 0x3dbc6f48b0c954f 0x2c2461384d49eff 0xb843f58683090e 0x223c45e8f5114da)) (q (w 0x111c69788ed11d2 0x2b0c2578f7f150e 0x170456989af15c6 0x1b542dd85c50b66) (w 0x2c547b78b0d0da6 0x2e1a7bfcf7315fa 0x3dd27c0c35f06c2 0x117c1e34f759efe))) (q (q (w 0x374e2438dd29eff 0xea2041cf270105 0x223c5d78d919b22 0x9bc7be88249e4f) (w 0x25045d7894b111e 0x30fc38b8eb8904b 0x16745bc8dd29efb 0x16ec5698aa714da)) (q (w 0x2de657184af0f0a 0x3e0e10781451651 0x2f8a7c2c79d1ee9 0x27dc24382231956) (w 0x16ec306861715a6 0x26ba4fbc59916f2 0x2a1c6ea807f0b8a 0x19fc19a8f8513ee))))) (q (q (q (q (w 0x1cb41aa8a51162a 0x23ac25786b315e2 0xb7416b83570e26 0x1cb67b98afd1eea) (w 0x1cb44fbc5b315c5 0x1afc3f58b088e5b 0x1cb658a8f750e5a 0xa9a5bcc7530729)) (q (w 0x2e1c1504cab80fe 0x2c543968f789eeb 0xabc15486588e5b 0x3e1639686d70da6) (w 0x3dcc16e84070529 0x1cb41578f6f161a 0x52c3418d04852b 0x17142e089af1586))) (q (q (w 0x3dcc57e85b315c6 0x2c5422382e104ce 0x2a1c1578f6f161a 0xa5639682950506) (w 0xb867b785c51619 0x52c77d85c11585 0x37a45788a8706ba 0x99c7b98afd1f0a)) (q (w 0xa5453682e1135e 0x1cb41578f6f161a 0x2b8c3c6879e852b 0xabc7b78b0d052a) (w 0x300214ac72d055a 0x23ac5788dd31896 0x2bf419a867f0d66 0x2c3439682671ee6)))) (q (q (q (w 0xd5c3898a511ede 0xabe14a82dd05ae 0x389a170c68d17c5 0xabc536836b0b6e) (w 0x143436c85bf15a6 0x1e3c14980110dae 0x1cb416e82950522 0xa467b78b0d1ee6)) (q (w 0x217c5d78ccf13ed 0x2bc414889af18ea 0xcd433f86b311d6 0x3dbc586826715fa) (w 0x1c4c7b9872d14a2 0xb7416b829506ae 0xa541aa83571ee2 0x1b4c16e86d505ae))) (q (q (w 0xa563f58b148523 0xa4439882af9612 0x2c5216bc6d30daa 0x12bc4ad42dd888e) (w 0x14365978ee886af 0x19222dbc23f06fd 0x1afc15745bf9222 0x45c6ba42af85ae)) (q (w 0x192462384d48daf 0xabe1578a508e5b 0x374c1338aa714d9 0x22e4433890f054a) (w 0x2b4c24384d51182 0xd0c6ea8a870b76 0x12bc2ba898900fa 0x23ac157867f15c6)))))) (q (q (q (q (q (w 0x1acc57886a715fa 0x1b5439a855105ae 0x16cc14886d31612 0x180c3e54291852a) (w 0xe02157c6d30db2 0x1dcc1c046d596de 0x17c263478d848e 0x91c3b986d4898f)) (q (w 0x4442438d548dab 0x178c2fd821515a6 0x2c4415787cb13aa 0x1b6403f8b150fce) (w 0x1afc52888eb0da6 0xb5c58486b315e2 0x3d4c1ae86d4855f 0x29b416e87871ebe))) (q (q (w 0x26bc1e983d9150e 0x294457e8af1055e 0x2c2435f86a70d66 0xa4614a82d70522) (w 0xb0a14ac03d04c5 0x121c6ba42af80d2 0x17942c542d7822e 0x2e1c33442dd890e)) (q (w 0x90c19f82a68da7 0x1b6646785588dab 0x286c2cd814b1dd5 0x4923bcc63b0ef2) (w 0x4962be837302c6 0x233e09f81070301 0x23ae124848f0c99 0x9c613884b51425)))) (q (q (q (w 0x1ff43078613118d 0xa461488f7892b7 0x1ff24c4c89f08e1 0x20124d7c86b04da) (w 0x13124eac13f0292 0x12c69749f780c6 0x18dc2b985c69437 0x29b6029880494a3)) (q (w 0x21ba0ccc3f10331 0x25521f8c44b0882 0x2c52220c37f0482 0x25640c742918522) (w 0x2a1e3a286668897 0x3db2553c07d09b5 0x8fc15d4ac3811e 0xdcc64a4ad384ce))) (q (q (w 0x2bc6121886e95c7 0x2bf603581490301 0x12c584c0530549 0x1447a54b0d896e) (w 0x2cbc3bd8bd10b3a 0x2c464cf8a231282 0x1dec10781451e0d 0x2dbe36e858a962b)) (q (w 0x275440284b50b45 0x124c2e5858a988f 0x21d2455c8ab09fe 0x192449c849107ea) (w 0x18ec5eb86e10f56 0x41c08a8c47124e 0x36ac2c54491965e 0x12445c34875891a))))) (q (q (q (q (w 0x392c0bb86d5054a 0x12460838115165e 0x18dc5c0860313b9 0xfbc1f58471040e) (w 0x312e3f4889f06d2 0x11c425981751b39 0x1eb41f983ed118e 0x15c462543f38ba2)) (q (w 0x124430683f31272 0x219c44f877b0996 0x18ec43a83771296 0x1d9c4a18b71121e) (w 0x9c408a87fd1006 0x2c145118941175e 0x41c08887ef0fd2 0xb3c406893887e7))) (q (q (w 0x1c1f987ad8da2 0x4541bb877b0ece 0x2ebc138863b020e 0x1fa45828a231282) (w 0x284c29d870487e7 0x362469582991a1e 0x14ee6cc89271262 0x178c36d842d0fa5)) (q (w 0x35fc66b89c51562 0x1fa429d480d8ece 0x2034509c77b188e 0x4444a08baf165e) (w 0x18ec43a8107022a 0x288c4a18b71121e 0x180c6204c4b8ece 0x27fc3128d729883)))) (q (q (q (w 0x18dc5c0842d1722 0x81c4ee87e90ae2 0xda41f783eb08e2 0x17bc2e485cd1272) (w 0x1dec623880311f2 0x18ec2f18377165e 0x22b447943ef8fd2 0x7cc29c85ef0c36)) (q (w 0xfbc09f85a10b46 0x252c44f877b0fd2 0x11cc58a8941165e 0x1644247858f0a32) (w 0x1d9c511894316e2 0x32562e6893887df 0x1b346c6829b1a1d 0x2ebc13883ee99af))) (q (q (w 0x367a1f7ca231282 0x13fc6cccbd70966 0xa841218cd29b3f 0x1eb46cf4dab9a1e) (w 0x3c1c09f89d5000e 0x1fbc1f782150bce 0x2cbc3bd863b04e2 0x11cc1bb8941175e)) (q (w 0x1644247858f0a32 0x1d9c511894316e2 0x2e443128aa287df 0x87c21689211d16) (w 0x1fbc5814aa38522 0x178c2c387971546 0x367e3f48b049547 0x18947194dd587de)))))))) (q (q (q (q (q (q (q (w 0x10b44908e8b1722 0x212713c291043e 0x375470f4e338432 0x14e46c38d2a9bab) (w 0x16842d1829d03e6 0x1dec509813f119e 0x2ebc597894b1066 0x163c28c84731282)) (q (w 0x250c5b88591091e 0x231a509c7671446 0x1c3fe87ad1b32 0x24e26c3cbaf165e) (w 0x34ac53c87b906ce 0x16842d1829d0a72 0x17946c3813f119e 0x1dec31d82711426))) (q (q (w 0x2cbc487894b1066 0x14642398941175e 0x2dc42c8848f0b1e 0xcdc3b38a231286) (w 0x21b447b85ee86cf 0xfbe1f78d3e8f73 0x190c3cb8dd50d89 0x88c7148e888d8b)) (q (w 0x1e427589850952 0x274410a818500d2 0x1dec2cc85711546 0x2cbc4a5883302e6) (w 0x164424085e31282 0x288c4a18b710b1e 0x284e3b38b1513e6 0x1b1450987f315fd)))) (q (q (q (w 0xd9c6cf43ef87de 0xfbe1bb83ef068a 0x27540f988f90bdd 0x250459785a30b3a) (w 0x163c2c8851908e6 0x13aa362c94316e2 0x88c4c74a138ae2 0x1e5c3f48e8b13fe)) (q (w 0x1e42cc85871547 0x1b143068215030a 0x1dec50984a90b3a 0x2cbc4a5883302e6) (w 0x163c2f18b151282 0x250c5b885910902 0x366635487671446 0x2c346cfc4f70bdd))) (q (q (w 0x22d447c86c51bab 0x6040c289d5042a 0x20cc3bd8d9900d2 0x1464239894b10ce) (w 0x2dc43b3858f0b22 0x1fbc3308a231286 0x2dc42c8848f090e 0x36663b38a231286)) (q (w 0x375645a88f91ba9 0x2a8a6cccd991a7d 0x12a42ce8aa38c1a 0x11bc0c280691426) (w 0x1aa40b9877b0b32 0x17bc27b84b69c53 0x275410a88b511f2 0x1a40c081850292))))) (q (q (q (q (w 0x38a277dc4a91426 0x2cbc4a588330b0e 0x12042f18b151282 0x250c5b885910b1e) (w 0x34fc1a187671446 0x171a1f7c3ef1b32 0x5cc3cb8d998b32 0x36aa1f7c3ef0b0e)) (q (w 0x186c1678d8d0536 0x22844568823096e 0x1fbc2f742cf8a72 0x1dec16788f3115b) (w 0x2ebc487894b10ce 0x14642398b151282 0x7cc2c884870b1e 0x1d9c511894316e2))) (q (q (w 0x36346e242cf80d6 0xb3c1b3829d096e 0x1464239890f0e26 0x7cc2c884870b1e) (w 0x1d9c511894316e2 0xa7669f806b0a72 0x3c1c09f81491b0d 0x25043bd82150bce)) (q (w 0x163c2c8851908e6 0x288c4a18b710ece 0x1e5c7138e1c859f 0x178c0b985990b0e) (w 0x26fc58a89e30b1e 0x1644247863b059e 0x1d9c511894316e2 0xd9e69f83ef06ee)))) (q (q (q (w 0x7cc27f861314b1 0x3bec2d1859d13aa 0x164428c84730902 0x29143548a4f0b1e) (w 0x20cc3bd87ef149a 0x2dc44a08b2f1296 0x34fc3b38a231286 0x1644247848706ce)) (q (w 0x1d9c511894316e2 0x31046a3436787de 0x40432183f313ba 0x1fbc38983670222) (w 0x31045c043ef8fd2 0x34ac11f83ee87e7 0x24e41b482c90dc2 0x12442e585d10b16))) (q (q (w 0x1c4c330894b10ce 0x13f462389271006 0x4443f7880d1b0e 0x4545d78271020e) (w 0x2dc4487887506ce 0x1d9c1bb863b1286 0x1dec5118941165e 0x124603f8e3087df)) (q (w 0x1c4c1f787ef1895 0x252460d849106ce 0x2c221f7cd3f1446 0x275440285a300d6) (w 0xc5421084708923 0x1b54152827b059a 0x12da166c17502ee 0x1684210c5a30a72)))))) (q (q (q (q (q (w 0x1fec4488855059a 0x124445a81110ffa 0x2c32406c115020e 0x2c262d085a30a72) (w 0x2c240a487ef1019 0x227c3bd8491116a 0x2504597894b10ce 0x203608381151446)) (q (w 0x2714326823f07e5 0x243c3b3847308ee 0x4440808a231286 0x172c16685a087e7) (w 0x13fc44888550bca 0x12c425587fd0ff6 0x308c6c98dc31852 0x12444068d6f090e))) (q (q (w 0xddc3bd876707e6 0x2dc44a58867113e 0x25045978943121e 0x44451189491836) (w 0x2772166c107022a 0x1fa41f9cb211882 0x2f440bb82a3047e 0x404511894b10ce)) (q (w 0x1b3c3d644778222 0xa8c11f83f28f5b 0x1fa4210810102ee 0x22d442a827b08ee) (w 0x219c3bd88050ff6 0x288c4a08b2f1296 0xcdc08381150222 0x1ac237818287e7)))) (q (q (q (w 0x252c41983f30292 0xfce3f782cd1446 0x12ac40288d50ab1 0x121c6c98c290962) (w 0x306c4a183f31ade 0x41c08a8a231292 0xfce16683430e26 0x16742f181451545)) (q (w 0xfcc23a8d7f1d46 0x1d9c2c382cd0686 0x2dc40b9877b0b32 0x288c4a08b2f1286) (w 0x370c2e585f0859b 0x121c61184b11b26 0x250c4878b711ade 0x14e408a89491836))) (q (q (w 0xfbc1668d3e87e7 0xb7425b42cd86ce 0xd9e40288b509fe 0x3cca166c2cd1c3d) (w 0x9bc33d8efd0d9a 0xa6c6c6886887df 0x2dcc25b8efd115e 0x121c2478a1b07de)) (q (w 0x164475f81f30a32 0x20cc44787670b1e 0x250c4878b711296 0x34bc29c8a05175e) (w 0x2504597814b0b42 0x34aa1f7c77b1446 0x1b34175886b0486 0x1ff421e8443088e))))) (q (q (q (q (w 0x2ebc13888250cf6 0x370c1b342719282 0x35bc24383f31b26 0x250c4878b7116e6) (w 0x45429c89491836 0x119415242eb820e 0x31f4136806b074e 0x454083827105d6)) (q (w 0x20cc447876707de 0x14e4502894b10ce 0x2cbc0a585a11a5e 0x387c3bd8a231282) (w 0xc3413d4271859a 0x208a166c2a3054e 0x17bc36288f30a72 0x163c2c8851903e6))) (q (q (w 0x602175c94316e2 0xd9e4ea880500d6 0x22bc2d18005096d 0x13fc43489d506ce) (w 0x108602982a287e7 0x11960a4806b0b46 0x84c106819901e1 0x20140428be706ca)) (q (w 0x286c27f8839102a 0x7cc28c8487091e 0x163c2c88b3f1d7e 0x168469785390ece) (w 0xda2042c77b0296 0x24e4106c2510592 0x215442885cd059a 0x21dc03f84ab1cae)))) (q (q (q (w 0x275436e87fb1006 0x11d40a4813f0296 0x11de28c8b2f0b3a 0x17c657c8a951635) (w 0x366c406c46f054d 0x1b74412c025005a 0x11da448c475095e 0x4fc0a580070f5a)) (q (w 0x2cbc2ce84750292 0x224628c889088ef 0x1644448882508ed 0x20cc1bb87670b1e) (w 0x250c5b8894b10ce 0x2504597877b0b3a 0x2f440a4813f1446 0xa94163827a9123))) (q (q (w 0x271616682e704a2 0xb1c176845708e1 0x115e17382510592 0x2c82502c5f113b9) (w 0x2c265028aa38fde 0x224408887f30fd2 0x12bc36e489184e2 0x11d40a4813f08ee)) (q (w 0x11de28c8b2f0b3a 0x1eb46d9853509fd 0x11cc4ea80070dba 0x312e2cd813f0296) (w 0x94433802d1019 0x2bf428c8c4b1b36 0x252460d859103e6 0x1dec1bb82711282))))))) (q (q (q (q (q (q (w 0x1d9c2c7894b1066 0x2244511894316e2 0x31f62378d9a901b 0x2b044c385730c6d) (w 0x1cc03c820717be 0x604783853900fe 0x11cc28c880d0b46 0x163c2c881f30bc6)) (q (w 0x20cc138877b0ece 0x2cbc4a18b711296 0x22443068a231282 0x23cc08888ac901b) (w 0x52408a81070fee 0x1fa430d48ad8b96 0x172c45684ed130f 0x1fec47e81451122))) (q (q (w 0x5244068115020e 0xd0c1a28558915b 0x183c6d98457054e 0x51462586dd09ee) (w 0x214446888930b36 0x52c0a487fb1006 0x5144c3445786ee 0x13c40a487fb11fa)) (q (w 0x22b42c5845709da 0x2504138877b0ece 0x2dc44a58867113e 0x288c4a48c1b1286) (w 0x5d408381151122 0x5d6743880d02ee 0x124440282e708c9 0x944232417790a6)))) (q (q (q (w 0xb2c3d6884f000e 0x10b44ee4457965e 0x21444e244658712 0x12463fd880310aa) (w 0x22ac03f84af0962 0x115c3f4861b09e2 0x168c29c894316e2 0x1d9c75181771206)) (q (w 0x25045978115020e 0x1dec511894b10ce 0x371c70782a688af 0x200c49c835b06c6) (w 0x1fc25784b110ee 0x13f427885d11156 0xe7c1f187e90c36 0x4040b9879708ae))) (q (q (w 0x240c44885a30a72 0x41c0ba8ea302ee 0x2504597880d022a 0xddc138894b10ce) (w 0x288c4a18b710ef6 0xb9c15141758ece 0x2dcc428826f1ece 0x281459041779006)) (q (w 0x1fcc0888b0888af 0x203413881750c2e 0xb9c15241759122 0x5d470f42718546) (w 0x9426786dc82eb 0x942678bde8ba3 0x20362d181810a72 0x164428c85a103e6))))) (q (q (q (q (w 0x1054791484f8b1e 0x300a448c24706fe 0xd7c4488415170e 0x1fa453a824706fe) (w 0x17345b9863b1272 0x1dec2f784f709fa 0x1efc1bf489188ea 0x22423dfcf13048e)) (q (w 0x203c43384870fde 0x164428c8149121e 0x250c5b887670b1e 0x11d41b3892711f2) (w 0x2504597877b0b3a 0x252c4198bd1027e 0x2c12449c1b11446 0x3512456c3c30f26))) (q (q (w 0x22b45408a8d0dca 0x31d413387e91a7e 0x24e41ad835f1b8e 0x4e42f784fd0b9a) (w 0xd9c47c84810bc6 0x200c43c88330362 0x1b7425782cd047e 0x4fc2e887fb10aa)) (q (w 0x2cbc2ce84750292 0x163c23b814b0a32 0x219c4a18b710b22 0x2f4451189411296) (w 0x224c3f787670ef6 0x2dcc66b84fe88ef 0x25045d78943121e 0x105c1bf489388ea)))) (q (q (q (w 0x22443f48a75048e 0x1464487880f10ce 0x249c47c81490b1e 0x1dec2ce847506ce) (w 0x2f4409f8941165e 0x1644243894b1066 0x1d9c511894316e2 0x34d43df89c086cf)) (q (w 0x252c407877b06ce 0x250c5b887670b1e 0x27721b3c4771446 0x614448c2150fd2) (w 0x20cc23b83670ba2 0x2f440a4813f1296 0x2cbc3bd859d08ea 0x163c2c885191282))) (q (q (w 0x288c4a18b710ece 0x20cc3b38591104a 0x250c5b8894b10ce 0x1fa453a43679446) (w 0xd9c412c11708ef 0x1e5c0b9817507ca 0x22b627e85ee86cf 0x184c1f9863b059d)) (q (w 0x1dec5358a7505d6 0x2504597894b1066 0x163c28c847303e6 0x250c5b88591090e) (w 0xb3e1f787671446 0xdfc365841705d5 0x203c3bd8f13048e 0x1d9c2c884731296)))))) (q (q (q (q (q (w 0xb3c511894316e2 0x29ac625880c859f 0xfce2398afd165e 0x1fc406c2150309) (w 0x4fc2cd86dd0d8a 0x11cc4a5883315fa 0x2dc42c785910a32 0xd8449c46c59286)) (q (w 0x213c2e886d10d9e 0x1b144c3c5a30302 0x2cbc3bd82cf07e6 0x2bf44a48c1b1282) (w 0x11cc0f9894b1066 0x1d9c2c785910a32 0xb3e511894316e2 0x275427f861314e9))) (q (q (w 0xa740c046c594d6 0x1efc1f786c50b46 0x252c40788330ef6 0x11cc0f98941165e) (w 0x1d9c2c785910a32 0x2dc41b382cf1a6a 0xa760ba8a231286 0x4fc36e84cb0b8d)) (q (w 0x11cc57e81730b32 0x2cbc2c383f3130e 0x146423981f315fa 0x1d9c14e858f0b22) (w 0x2dc44a588330ef6 0x252460d89411286 0xd9c3cb81751446 0xa740ba8824853b)))) (q (q (q (w 0xa9c4198c7c82eb 0x2dc408a8591005a 0x252c43387671286 0x5d60ba80731446) (w 0xdfa14ec4ab09fd 0x387a167c4150496 0x12c719436782ea 0x1fa41b389b687df)) (q (w 0x1b1624388da87e7 0x250c5b887bf8b22 0x3562412c7671446 0xf2c3c98f3f17ba) (w 0xa445478b051476 0x28162e18a9a930f 0x20963f4882507e5 0x231c42488571389))) (q (q (w 0x1ad439c48579046 0x1fa44db4b098dca 0x4ac1e58ba09807 0x24e41d182709897) (w 0x212442e89c498fb 0x215a31ec63d10ee 0x3bc31e89390b9a 0x173463e463d8922)) (q (w 0x200c27f887710a2 0x12bc31e814f100a 0x267c46d84ab099e 0x236a31ec0510a32) (w 0x2f443b3863d0912 0x2cbc2ce894b10ce 0x1fa43bd8a231282 0x12242558f328c7b))))) (q (q (q (q (w 0x163c31e859090af 0x288c3b3894316e2 0x18f61b388251806 0x18f4412c7e91625) (w 0x27746258a8e8c7b 0x2516148894490bb 0x36fa63ec28d0cf1 0x335e3e98da90db6)) (q (w 0x4642f385eb1e65 0x8401482a69a6b 0x12ac36c84dc9aff 0x17c42168cd69b27) (w 0x364c46d45f193ba 0x2c4c59085e90bca 0x1b4436789389b27 0x17c46c989b69b57))) (q (q (w 0x846bf8343068a 0x4044cf87671622 0x252c43385890bc6 0x252460d8943121e) (w 0x2504597877b0b3a 0x12ac46d4d7f9446 0x21da6c9cb131a6a 0x34d443582430966)) (q (w 0x23246d582a11272 0x10f422183a1074a 0x179c0dd81b708e2 0x200c3fe88050bda) (w 0x6de02880eb0232 0x1440758d93136d 0x288c4a08b2f0b3a 0x35fc3bd899f17a2)))) (q (q (q (w 0x6ee31e83670fd2 0x21aa1d0c48309fd 0x6b44bc43398672 0xd6c1b6836f0752) (w 0x6b6150823f0736 0xe96120841506fd 0x124601584870921 0xdfc179c2f30dc1)) (q (w 0x253a464c247127e 0xa7e2c5894d053e 0x25e626784af0599 0x2c6a033c0c300cd) (w 0x120457c8d450dca 0xa9418c871c9aff 0x35fc590433b8676 0x1b8c1af886f0676))) (q (q (w 0x21e42e685e51272 0x1b742578857099a 0x8fc12382410ba2 0x219c4a0877b0ece) (w 0x288c4a389351296 0x249c40185190bc6 0x1fcc464433b900a 0xdfc4bc87bd0dba)) (q (w 0x1fec49388550676 0x203c433899f100a 0x164428c890f1296 0x1d9c4a18b710b1e) (w 0x2504597859d00a2 0xcee5e8877b1446 0x2c8457c83891a7d 0xe0c123840d0f7a)))))))))) (q (w 0x13362f18361070a 0x941bf846b054d 0x1644266833b048a 0x203c4a18b710b1e) (w 0x1d9c511894b10ce 0x12ac249433b9626 0x23cc47b8823114e 0x266c5190bde)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,959366236432547868),(23,130868728892618215167950853),(24,515044718053547161499015979150),(51,59847953106111429574983815),(65,178283313818643190094904737796),(66,2630018293968935261291329570106953346507667367636290969620),(70,74960817064825511073480744),(73,72845455238512379174199438),(77,900812294652559497),(78,1071984270166769830),(80,250091696365714678103039680517),(92,1067465272343003277),(98,38884340957047103400135936313234882695),(104,66194592298161547586437254),(114,6936791021115223023769),(120,15827531609519291531283),(125,100067639189659),(127,968373436358566035),(143,144295177574126863061208438789530416365572),(146,959367336615452819),(173,9150409303414520447096),(178,11437512784544503349267),(186,50779349004302458756079641),(187,221502997016559089918075834167429225614762821153767428),(189,1491011),(204,10404369016175280226331),(210,8191196642473344655502),(214,127541468730322048357383180965591913017770878172395232154119118886),(215,544759510679549850211432243333),(218,160630060596891669320068071977207424327702),(219,1391938901921186851339993475769584556140780850237096497460344208416789),(221,30077191149060060151858633218390917161),(244,67405731857672160349945996),(245,62871189992352237745176712),(246,67405731727066671241920652),(249,12544308439912179998740),(254,8191070525740255682702),(262,8194816467083355486296141260275716),(278,231980319633811849511895247523618401842687926962634756),(279,126035202699308347970773042),(280,8781695141208258961583),(281,75564874335441879613825181),(282,1391676062706606100),(295,10773348923201055662084),(296,10773348927599370608644),(302,828761848849604741),(305,810742502202318980),(306,1026915284316102788),(312,6004316231099598000573751083728900),(313,1396172513025081391),(315,10846928735012546469894),(316,10847144907794660253702),(317,10847144912193109417990),(327,819750800968704134),(328,235),(329,1035923583082487942),(330,810742502202318997),(334,1010191111911895880212456988738),(335,567650145566583483777385557673410071797801),(343,8560118009301034123273),(347,1139536064345972893),(358,6004321182859828938078344638955526),(359,1387164214124453908),(360,1806001728584532012),(363,15385039467770274029593),(366,102763306875734995457712201),(368,255046176864326375480163336233),(371,10773348927599706152964),(372,7261835529744121302002566739337252),(373,34438015136444262051601588012094350313549832814596),(376,307042983687519092713074475045),(377,13429788193594314162237),(379,126034501461787381667758092),(382,76473192157747075364536482),(386,318541185977412686956187226029941211709588),(388,1387155418031472669),(391,1022661787384861841762177286194),(397,11437512780695877312527),(398,93091568209844249846513669),(399,130870278536229392593764366),(403,57128534157826009028919432),(406,11437553330685045162015),(412,119687567112827634096349201),(413,171522419611192590242550614143827949322260),(427,31133049971391630902796313),(435,6198651001501764984857),(436,14905230450026009223186),(442,837769598330101906),(447,1387141674136010772),(452,1139543212245614780),(455,9335178522162571419797),(464,1010191111911886874112713859138),(466,1387137825308483604),(467,1396149973036613654),(471,10367592616121956859924),(472,257522661221262928768196198422),(478,855785096552431766),(482,9076653869361651949718),(500,287233524912174884924800180232),(503,653654104027051669067353104388),(504,1819524075560099884),(505,6198790622437203173461),(507,1270082716897075218),(513,4503234731599910820776388678795406),(515,136904768413877),(516,1108009767241474203),(528,89464347894028006462652423),(529,8633927506343123763357),(537,1135011022027194523),(538,138551150149788),(539,1135011021691650204),(540,616568497283720817802066059390),(544,51177630859696522518938014278855327750),(549,4624845006277499011746055524106388),(555,6678288876413144301596),(558,67102098387169056237207694),(562,76473450452714096398680092),(571,12080586804),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(584,221502997038869363188993178239546867693645252847009798),(585,11953940561512800755716),(588,8560320698775009566884),(594,954875284611965060),(595,1026932878649892996),(603,12027736546106405347334),(610,963883583378350214),(611,1035941177416278159),(612,1035945575462789254),(614,168797668292200872429664898447055129903108),(619,11437553347727475490838),(631,186922681524277),(634,71335183677961894706487477),(637,10330505461644010897425),(639,15053020595190753755202),(641,923326993851793540),(643,932334193106534532),(645,986377388634980484),(646,1860043276791914518),(647,119860593524899),(655,15053034108739421585474),(658,1085498367650930864),(667,108203214755541699263078479),(669,37272283756851479812287699654290639158715508727849),(672,8892393620598848618670),(687,71939277553794800009076881),(690,72845418376549429549342860),(692,9335137999664684048585),(706,981902380739747986),(713,309517654471344368206515503124),(724,122608969900183),(731,1387199398966370324),(735,128452648465125391567962180),(745,103065538357668497993728060),(746,15385134048311526514714),(760,484604131793361361768819252536018742050844),(787,1139531116677685405),(798,3407744426338527382975780057587732),(800,15436906723),(809,1049447026616762533),(822,70729687615358670340333718),(823,8560320698774472663204),(827,1031423831812808851),(829,13208364209366676987945),(844,9335097462319832539309),(866,689120018998927429),(873,32702415023542671729326757736682564768141433520132),(874,10920940921525658525704),(875,1878047778421514265),(876,277330608654923736974124138512),(878,247610980104290664207699984388),(880,13429788193594314162220),(889,1080994217999302828),(890,1135039063399170220),(896,13503584177088541540430),(897,13503521126143398363182),(898,13503584177088541343790),(903,131957436039342),(904,131407076245678),(908,9335137996364538290321),(918,2353026940507877404997256078737476),(925,1396180210076278806),(933,15938536383718563266610),(945,3791296845040390002765814717956572204096831517),(949,107599010100150317097787465),(955,15436030071),(956,487333201014058060041471658415940423589911),(958,1693419988130267191),(966,11363649245956354228265),(982,1022659369385639647763872776210),(986,138555311210682),(988,307041169708493860410606764060),(991,102764339938447366474604564),(1019,1751936540138848260),(1020,1053947328648847525),(1021,1769950938648330244),(1022,1787965337157812228),(1023,1535760461839237140),(1024,626473226449514000502860578836),(1025,1823994134176776196),(1026,1842008532686258180),(1027,7748447747163028619411),(1028,1878051627853185044),(1029,93391733318650081631698956),(1030,1261023840260227080),(1031,3547445),(1032,1873515038850056200),(1034,3350793),(1035,3219725),(1037,3318031),(1039,3481873),(1040,3547409),(1041,14352044320389790793794),(1042,991339),(1043,163424406791147737239764647940),(1048,3514649),(1049,3547417),(1052,3350811),(1053,3416349),(1054,2352987320683004973386928824156172),(1055,262470492037476332793191841836),(1056,3547421),(1058,9076874545743393079471),(1059,3547423),(1061,3219749),(1062,70124486763723117422649479),(1063,31243389005767659499948718497799667717289587949588),(1065,3350821),(1067,144294679154210597108698960016868626284550),(1068,3285287),(1070,9334867736950682861596),(1073,1044961022799618212),(1075,3547433),(1076,14499618272979467206722),(1077,1783483730447679532),(1078,14794766178158820032578),(1079,1819512527466643500),(1080,1842030525603495980),(1081,14942340130748496445506),(1082,881516070945971054201803546701),(1083,224307217989731),(1084,222108194734179),(1086,2531609),(1087,18740564052032768300023828),(1090,37887460549781589250162963966414004372),(1091,11474343210751126437896),(1095,3547447),(1096,85770027409433),(1097,20490771155886431741189140172243196633965342929947791470936068),(1098,1116994424628510761),(1099,2629943),(1101,1112492474403037332),(1103,3547457),(1104,3187015),(1106,3252549),(1108,3318085),(1109,4549814823795215719099586932846231245245923332),(1110,12839492380485755699228),(1112,2150187984958800258232302042628102),(1113,3285319),(1117,13614165544744260255752),(1118,3481929),(1119,2941257),(1121,15385134061507276718130),(1122,15053110685878018850874),(1123,14610298737421724516418),(1124,495510283129988032467235239601061212004372),(1125,3219821),(1126,11363757332347545362452),(1127,10330568541175852195848),(1129,756685010740740136),(1132,2941269),(1133,10268688456),(1135,3514709),(1137,9076626847213997645974),(1139,13909313428480787251208),(1141,881448370657337264749968433157),(1143,1026940575633997924),(1144,900800198816596040),(1149,954843394345042004),(1152,1134987379439861884),(1154,80273342496894),(1155,1080944183911415920),(1156,963850593599782998),(1157,819735405523927094),(1159,3416421),(1160,3481957),(1163,2941225),(1165,3481959),(1168,139102919237789),(1169,684627416702812184),(1173,9224480048822248685746),(1174,810728206269186100),(1177,71937838568131166416920721),(1179,657604719426961424),(1180,15237560108917600305202),(1181,70730683699002957085638806),(1182,31133566489239492302766102),(1183,881506399244266231986032812052),(1186,626473526762809314453939830934),(1190,107598382910851808959569961),(1191,126034354072493372836585513),(1192,1026930674324283433),(1193,419247152002633912475140212974032112369668),(1194,419247152002633912475140212974033521770502),(1195,3416445),(1196,68915560935102388437680265),(1197,2576128491667288936085704660795396),(1199,3383679),(1200,1117012568181407864),(1207,75564874335441879278198931),(1208,126034796825896133218549796),(1212,402943173672822258811090086770538495377414),(1213,1396163716932059167),(1219,42041460300835924439139583161654886454),(1220,1950092727538810912),(1226,954875284611965093),(1231,548888),(1232,8560329705973257527462),(1239,17613609726801645310645872814238875652),(1245,139104999669917),(1250,3300910509964962717898521519793856967237222404),(1251,8560329705973257527465),(1258,15089828501747556081668),(1263,1139543212446818480),(1268,711649014467035166),(1275,963883583378350231),(1280,1121500773102297223),(1282,1026904836136411205),(1284,824258248953725061),(1286,12654997893409333985302),(1287,72845344589573134576918664),(1288,626470506108633892545019322524),(1289,8892375589155761586312),(1291,31133566489232894025056281),(1293,12617964789823162097671),(1295,8523224525002509770911),(1297,1693419987324821589),(1299,7859137233649826865285),(1301,9335178533160573698252),(1302,1121531563320213673),(1304,1067469673342738564),(1306,2454463750953809302261604297130004),(1308,1693419987123232809),(1313,881448370657337264749968695332),(1320,614085362986068507580593012881),(1327,125358553636981),(1334,15089756444154457636868),(1339,1535741218305245192),(1340,3969690553638714945877731433676775144420655140),(1347,108203399286036679835312166),(1353,8486403092793753395252),(1354,1139543212245295261),(1355,122407650373614628820762655),(1357,1026930674659663941),(1359,9076883578782177681577),(1360,103669669163025493486485572),(1361,16912466041),(1362,8892393620597305114799),(1363,99135754491495030974652433),(1365,9224493560170953719986),(1367,1116972980930379896),(1369,1026930674659958889),(1371,16912449657),(1377,55616823422432118175875205),(1385,6789194545577391874085),(1393,63475357754257671850197139),(1400,122105418945716624359235621),(1406,10330568516986596392967),(1412,9335137994715271078064),(1414,6612798422729536300421297610293289),(1416,20106683039604657009802977272479784964),(1418,36574286156389825233756180),(1425,12618104427804520800329),(1426,9335169515514951041052),(1427,1265563178176659478),(1428,28412966809682178847457288),(1429,93091568137790504703533081),(1430,11363577188362450542617),(1431,3383639),(1432,2810185),(1433,3383607),(1434,18740379517029239962648584),(1435,292179541232660548004851425302),(1436,7564052382712138514580),(1437,28318010464902690997973752619012672195767316824068),(1438,1071984270166614182),(1439,10330568524683647590420),(1440,544759509646406076895413289100),(1441,2810137),(1442,1265576372786094102),(1443,292182262238172937853922885649),(1444,2353026940507877404979661744947236),(1445,15237433991081979469849),(1446,3468379733113528819743),(1447,6936791021115222950025),(1448,8744567407048492089396),(1449,8744711522236567945300),(1450,139104798736604),(1451,108203214782563847118823494),(1452,136349710483528),(1453,10268639304),(1454,136899398795288),(1455,8053653528),(1456,2810197),(1457,292182262422703458125880000532),(1458,1391646373744869408),(1459,1544798449567301652),(1460,833265447134494760),(1461,1116981228542558238),(1462,2941271),(1463,462803294846883958615220019880417476788228),(1464,3416405),(1465,252563344724350999821138575364),(1466,833250051756556328),(1467,136903023714438),(1468,1112492474403037348),(1469,11363739315200122454036),(1470,846777897163399315),(1471,7010591510957722353799),(1472,2064505),(1473,12581143384562709635110),(1474,16643973207),(1475,2150190453584585897409895756611588),(1476,131957435981998),(1477,3416373),(1478,833258850064728118),(1479,1139543211641512124),(1480,1139543210634739869),(1481,10367606130769331109908),(1482,2793781),(1483,12581201904967103053844),(1484,35061985021590691765321748),(1485,3136252767545411797012),(1486,2924885),(1487,287233524912201906521758793748),(1488,9334881264245931221140),(1489,7010591510958125162646),(1490,3136252766445698842644),(1491,1121531562716209321),(1492,1044936279962443912),(1493,139102986403949),(1494,1697920837367799828),(1495,3383655),(1496,2941285),(1497,9335137999664684245200),(1498,522466313918402277334697787524),(1499,139102919516314),(1500,136355549012088),(1501,16644964472),(1502,139104999612573),(1503,67103463383179566070808718),(1504,131951596871704),(1505,1139532211960381464),(1506,9335137996364538290345),(1507,7932928714643804045462),(1508,689133764974985270),(1509,9187433413538822389784),(1510,1121498015665127448),(1511,1396185707164614694),(1512,4464580491881843695638),(1513,9076816018191838306482),(1514,900803498021822473),(1515,3813588059840283505256605402135287247885352964),(1516,8449437548707872874653),(1517,623994323983129723818510745796),(1518,9335106447525834768546),(1519,2150183033198643116711202311913476),(1520,828762948898160788),(1521,2109625644956638050465994297081897),(1522,12581147876616525365316),(1523,11437512784544503373843),(1524,9335097462319832735940),(1525,9335097462319832735908),(1526,11437512784544503603238),(1527,1396185707164639270),(1528,9335106447525364908189),(1529,1878056576125411396),(1530,4990052174054036508104200006320276),(1531,9224412492627606724791),(1532,841870561897736548821211250773),(1533,3514711),(1534,76169374120719644240347284),(1535,9334881264245931221139),(1536,89464348029142593159110694),(1537,10201538584),(1538,125356406153333),(1539,9334881264245931221125),(1540,9335160511064878760114),(1541,107598124629397786098835497),(1542,15790975923781733097497),(1543,1540282755446259767),(1544,1085498367650955437),(1545,1400671166997774358),(1546,833265998501306502),(1547,10920981455571303841800),(1548,12654997889560707645462),(1549,3514697),(1550,279796513545776008663348224020),(1551,1950076232515354632),(1552,1950141653927010312),(1553,1531279404817883209),(1554,810733700538114069),(1555,1085498367919587409),(1556,99135643779503741924089881),(1557,67102393593621030745907350),(1558,8412616116498780954676),(1559,8412616117598292582454),(1560,846777897297813668),(1561,8634116660276118233255),(1562,11363577185613537116185),(1563,1121496924677243028),(1564,1044961022799282245),(1565,99135754459968184181399577),(1566,1080989261941514281),(1567,99136086627470547662479430),(1568,1139510222534189204),(1569,75566055071195379098968221),(1570,1261083214357930004),(1571,8296352314547516503262654741233668),(1572,7379400237759766667285),(1573,1139511323186667673),(1574,1121499673590669445),(1575,7379454324941129851014),(1576,828761849185280148),(1577,11363577184513824161817),(1578,38386530966984125631946777),(1579,9335133469123598483484),(1580,2695449),(1581,1481748054784114708),(1582,1121499673590669476),(1583,756683907134595081),(1584,1121500773102297238),(1585,9335097462319832473764),(1586,136904768807096),(1587,2793753),(1588,2810165),(1589,3481897),(1590,824258248953766021),(1591,1265576372316192790),(1592,3210048751038095368212),(1593,3210048751039303434262),(1594,89464347903039054343880729),(1595,15975263202941212065817),(1596,35062243352557370814414868),(1597,8892371076208741654664),(1598,74357498236005667501957255),(1599,89464679944432381115809817),(1600,1396163716931960863),(1601,10330505461644010881029),(1602,8560320698775009263749),(1603,7748766872050519959116362566647870),(1604,10330415389651463372805),(1605,89464237222577360865640456),(1606,62870636653085369849487502),(1607,1481701871268839432),(1608,72845455256526777146785932),(1609,8191210140627843006487),(1610,124825944829283296829202482),(1611,9076626847213795205143),(1612,66499000599473590939918484),(1613,8191075032088595030158),(1614,3791573164791095672769776417565524792223277124),(1615,113260906021007),(1616,1540314093608165446),(1617,103367843513964111937658905),(1618,11474397264393022095380),(1619,6715317451105014849557),(1620,7822122132367738052740),(1621,89464347903039054343864345),(1622,1139511872942645421),(1623,62870636662092569238446216),(1624,1531292598487392285),(1625,2150128559605231334346751075393563),(1626,136905372786872),(1627,12819210398),(1628,1121523316177813670),(1629,963857191877664901),(1630,1531279404348022804),(1631,9150553435095270719608),(1632,292188911588520833979833827348),(1633,900799093062967305),(1634,8412562077158187901096),(1635,38387564200843729929814038),(1636,841868142127126951620719837204),(1637,9076694401758298259591),(1638,614075085788296581294037450872),(1639,13208332683068834390054),(1640,2353026940507877404993407586697224),(1641,314470321470415540720478142508),(1642,12654934849062871531528),(1643,59155777806808923694313832570239623236),(1644,136904634327174),(1645,287233222348656069942127542292),(1646,2924825),(1647,103065206253218178899132484),(1648,59155777727579552254229880347520966724),(1649,1130506872912519316),(1650,841875698208953745786519855172),(1651,9076843046387409543207),(1652,1878069770868924493),(1653,1544801199621595221),(1654,75564874335441879278280861),(1655,846777897163235461),(1656,66497856896837421320347796),(1657,1035937876733272169),(1658,1139548160853319868),(1659,8855401035659521876039),(1660,35062058772539289297477652),(1661,9076843046387410083975),(1662,1022420481855627428),(1663,1022418282630906004),(1664,99135754491495030840434705),(1665,8523224525002509566087),(1666,257522661221276439567078309910),(1667,67102393539577835217404049),(1668,75264044810566526567694486),(1669,16644022392),(1670,8449437547608159715461),(1671,108203214782563847118823462),(1672,8523251547150365401238),(1673,131953610186806),(1674,287233524321793497926031540232),(1675,67102172214685994126139542),(1676,7010591510958259429526),(1677,6752269527285920596103),(1678,1540287703718486089),(1679,2542497314087175180741930169622709811972079638),(1680,1080961229026295973),(1681,609137228278080628430688403604),(1682,1116971880478548009),(1683,2821365533052878665656442548337357565497417878),(1684,4361173682034490242070852326752391),(1685,544994935452770340),(1686,954848893111279751),(1687,1540278906014588953),(1688,16107372568),(1689,10201571352),(1690,2150165700526935801809428260470790),(1691,8892375604550803497161),(1692,9076870068535266418886),(1693,113648325103574745883770921),(1694,16107159673),(1695,1966201),(1696,16913399929),(1697,1130533264211607716),(1698,9335115476717939490980),(1699,9298185943824139460677),(1700,125355601207437),(1701,93393799696301145501483044),(1702,990909030103941189),(1703,846777897163571333),(1704,102762421323924269040902169),(1705,1265562078530797588),(1706,27808430103891370167140360),(1707,1878064821992718356),(1708,76472970796818191319736488),(1709,3456759802610970293228846808983953707041439748),(1710,139101979844796),(1711,1076477972109123718),(1712,4990047236500344315685013342699654),(1713,139100838273117),(1714,10330559504839942021139),(1715,139102986404027),(1716,1026918033095172228),(1717,887303695062114436),(1718,14942159953224739758086),(1719,99135643833552435346219033),(1720,1697904891965882375),(1721,119860593524862),(1722,1878047778421514260),(1723,435807185773826451725500874887),(1724,983009019136208714960300400665),(1725,7932924193449842868350),(1726,1026932878649893005),(1727,76472675396677343141199941),(1728,74960337607122626161082516),(1729,14315231909132372639788),(1730,564567156693471053444235296900),(1731,20740267558423888096876013748736328390258626642628511965167620),(1732,13429788193594314162225),(1733,76471531784143406330003558),(1734,13134604256868827963428),(1735,1139542110049312935),(1736,7261870196598804012851694345314342),(1738,76473745654667421699965096),(1739,108203214755541699262603271),(1740,1117009269243445335),(1741,10330559509787811454981),(1742,1860043276791889942),(1743,12839492372788234780700),(1744,1697874653382606856),(1745,11437512804885938495510),(1746,107598678076773038438522948),(1747,107598678058756989990314020),(1748,9335043396581295685780),(1749,1860051525075558450),(1750,995412079304810661),(1751,85835910052570501870682124),(1752,139104999932013),(1753,99135754491495030974652441),(1754,108312969494662),(1755,10330505466592283009044),(1756,257506036793989633953746812936),(1757,74356870862035935812698271),(1758,386605299826214757733571640212996665507844),(1760,5132046388158065644493244875423901),(1761,13134604256868827963460),(1763,1819512527466668073),(1764,74357830281905344559374511),(1765,981902380337037398),(1766,49186425772421634989348950063871983624),(1767,15089819494550180372486),(1768,1950076232515371016),(1769,881444743842984925567394422825),(1770,4549754935427825069846881310641578529901584412),(1771,10367538587771379154952),(1772,9335183041156771053688),(1773,42041825436218292447837640288003129506),(1774,74962293223237856001622136),(1775,9150670547930928717944),(1776,626472622171531067616874700920),(1777,1139543212245352635),(1778,70124486754712069675851909),(1779,75264044833085625088704680),(1780,136904768413865),(1781,626473226634512921529914081442),(1782,1265575273140232260),(1783,8634058124478226407589),(1784,2941239),(1785,15385107033861393260612),(1786,1139543210634682525),(1787,103366442524835),(1788,126034796825896133218549828),(1789,72845455265533976401526924),(1790,1080983771162443888),(1791,5132058759699407531524040141357188),(1792,609136625549358428175966994566),(1793,72845455265533977341075596),(1794,579420320474669516182225436829),(1795,74961444515344891086233720),(1796,11437512780695877181465),(1797,12101960372664677203976),(1798,1607848844820389956),(1799,828761849185075237),(1800,7674638256168252850309),(1801,75264709141079201391853694),(1802,138555311210687),(1803,131952670662696),(1804,16107503656),(1805,131952670646312),(1808,16644374568),(1809,11275313192),(1810,1139536614101786781),(1813,1139548160853319900),(1814,16912810024),(1815,963885232645791878),(1818,7010591510958125006983),(1819,69292905601647018620452528316496650277),(1820,70126147029240945290018964),(1821,584377824689863859029543551173),(1822,68915560935102388437680260),(1823,8892375604550803300525),(1824,1860051523598999574),(1825,9335119980314076512296),(1826,1062977070912282788),(1827,1121531563320582328),(1828,1121526065091354820),(1829,1540287703718486038),(1830,9187519006128649724039),(1831,15237474531176885067814),(1832,609136019573626447386241253544),(1833,855785096552300583),(1834,136904701681848),(1835,465525886210949823445525536671426419040260),(1836,2393596711475411674350242536931350),(1837,9335174030110769250488),(1838,103669742931986839857840166),(1839,314471832295657678928018063380),(1840,85840706476247293465100300),(1841,287233524986002393615814656020),(1842,3800484189480675475476),(1843,85839452097665674579779604),(1844,5132066196709777689115737057722552),(1845,1035925232349929606),(1846,139104060350652),(1847,1085497268139270320),(1848,287234733948715503540039614484),(1849,12618036865012607426579),(1850,292188911330234882403518824468),(1851,139102985756733),(1852,136905372393641),(1853,27808430103891370167156756),(1854,544758000333941088814342766726),(1855,8597029514596345782420),(1856,120957017251921),(1857,257522057164172478927826354196),(1858,35061985021594540257460244),(1860,1085489570752233617),(1861,614091105457525676064776650904),(1862,35666780058348179494715412),(1863,74357719601440902302261449),(1864,7637807826662960914582),(1865,17614096571487847391846150224063021060),(1866,70126147164355531113824388),(1867,136354877857879),(1868,26297272838392927807053849),(1869,302093037177397429489044439060),(1870,93696437024583479422345241),(1871,70126220762173494038659208),(1872,15680200877151237996552),(1874,139105000063069),(1875,9335137996365948010660),(1876,574473397570472581674774593668),(1877,7932955736241568268438),(1878,8892393620597372231855),(1879,886400735498763035597200875593),(1880,1693419988264484949),(1881,1044962122512498852),(1882,1261023840260243476),(1883,7221164292122016912313637610954820),(1884,886400735498763035597402202185),(1885,8523224525002509721750),(1886,12618144968447034441759),(1887,10330568524683177787400),(1888,810740302977540228),(1889,846777347407683732),(1890,1031424932129874068),(1891,138552693104724),(1892,138555110064248),(1893,84628017489329076144701465),(1894,1139543211641315501),(1895,981901280825409620),(1896,3456776136663793465656812243666798028146130948),(1897,131957436039345),(1898,8449455565305607004329),(1899,756674014751826021),(1900,311992929939422357805041467422),(1901,8523251547150365376678),(1902,812120100536059364814025449509),(1903,4649007398022665568286),(1904,2576128490155799620174094440783916),(1905,71335183677961894102401192),(1906,584377824689863841435209760933),(1907,71335183677961894706446504),(1908,1540287703248609302),(1909,59488916131983744046680402108340305926),(1910,1040457421293019305),(1911,981897982155882520),(1912,1693419988264484917),(1913,1053962173599064197),(1914,8892123361184792559752),(1915,12027736547755672788998),(1916,1607840598483181641),(1917,14062185386588932416526393917873057753938537449934898749145092),(1918,11437512798288398827539),(1919,12214804599),(1920,136353804632183),(1921,1400684361607208982),(1922,10330361346455935025169),(1923,299617157098853675141968347156),(1924,31133566520765789206003734),(1925,55617081744409742328004743),(1926,215421516141055859897210675204),(1927,1139548160517439645),(1928,1085489569745600669),(1930,1261055726500126728),(1931,252559716987521837668862312452),(1932,262463237744553761983627837444),(1933,163424407381515613988601249796),(1934,32702415020820246538968495897277609186466591842308),(1935,9187528005079620517959),(1936,1071983720276615337),(1937,60487094653075555714904357878188310569),(1938,5132071146352543551684886922543254),(1939,8783305932520772082984367411355686),(1940,247607956756593339174915981316),(1941,1121523861906505782),(1942,136905774579814),(1943,3468379729263694389268),(1944,28412966877248818111553561),(1945,262470492037476332790507159556),(1946,9335047910074916995096),(1947,8560118009301034123397),(1948,139104060407987),(1949,8744747577974843482260),(1950,589330189420618157237992784041),(1951,9076622342514455814294),(1952,116010960257179),(1953,2028486098790218399601680219283477),(1954,4353854987591263395860),(1955,103915929854108),(1956,846777347407683748),(1957,163423802254450953630540414980),(1958,8449433044008532385925),(1959,8117526774614708363397),(1960,11437373172956055117849),(1962,584377824689863854081204355269),(1963,9076870068535266394151),(1964,963883583378350217),(1965,89464348029142593159110664),(1966,9076870068535266394247),(1967,93696104915640006664953897),(1968,10330559516384411435016),(1969,1950072384023330824),(1970,886400735498763035596462563379),(1972,1071984270166507591),(1973,954875284611965077),(1976,1085498367919587473),(1978,3300654586388159899674493626128887334977028100),(1979,67102725612504056029503623),(1981,7010586999661312336025),(1982,3992279860610786933614043718385138235538481222),(1983,609122721131329242887013777558),(1984,2150190453584401461496005454520324),(1985,3468379737509964488712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa41b3833b0c79 0x20c10884708677 0x371c43582a50892 0x17464cf88030ffa) (w 0x2c8457c8e2b1a7d 0x3d0c49c87a10dc7 0x1ef63f7877b0ece 0x17464cf8b870ba1)) (q (w 0x229e4d485c31579 0x1ef449ac8db136d 0x288c4a0824706f6 0x2a3a3dec5e3133e) (w 0x38ac3a687b11efe 0xc2c5908af91a7e 0x371c150826704f6 0x251e3f7835b06be))) (q (q (w 0x24e420785cd1189 0x12bc7a189470702 0x219c4a0877b0ece 0x373c511894b101e) (w 0x4743fd88551006 0x251e3f785e30216 0x38ac3a683c7151d 0x10ec69f8b21114e)) (q (w 0x20c133821108e2 0xde46e382a70542 0x219c44f835b06be 0x229e3f7899f1006) (w 0x2e1c5b984ed1ba9 0x11ac20a840f0542 0x1d9c4a388a70702 0x219c085811d0236)))) (q (q (q (w 0x373c511894b101e 0x1fbc2f181d9133e 0x193c179894e914f 0x1d9c3de88a71b4e) (w 0x288c4a1890f0272 0x249c085811d104e 0x16244cf80511b9e 0x22b2179c7f30fde)) (q (w 0x46c3f782f309e6 0x267c0288dcf11f2 0x17a42f288c685e7 0xce61a083388f7b) (w 0x27421a0c603139d 0x197411e863f17e2 0x229e14886e519ea 0x28bc4eb8bf11375))) (q (q (w 0x12046bf8341114e 0xc2c59082910fe6 0x24e43d087ab10d6 0x12bc7a18483118e) (w 0x46c3bd87670956 0x8fc3f78a231282 0x2722453c37b0482 0x229c49a48ad8c06)) (q (w 0x14408e810b0ffa 0x2dc4179858b133e 0x229e3b38a231286 0xde46e382f70ba1) (w 0xbde4cf880306be 0x11ac20a840f1ee9 0x14745b982f70702 0x25e436e84ed0a36))))) (q (q (q (q (w 0x203c433889f114e 0x1fec42a88271296 0x267c085811d00a2 0x250c5b882f30b16) (w 0xbde58987671446 0x11c444981db0ba9 0x20c13d82110966 0x1b8415382a1058e)) (q (w 0xd7c1bc864b1b8e 0x219c44f87470e92 0x249c40188271296 0x267c02887fb10aa) (w 0x250c48782471b1a 0x3bdc18b80da86f3 0x3c8c055886b0106 0x105420782a70542))) (q (q (w 0xde41c0846b08da 0x91c243848d1b1a 0x46c3f787f305ee 0x252c410880f10ce) (w 0x373c49388b5121e 0x42c02887fd1032 0xbcc2c5899f023a 0x1dec4a08b2f0b3a)) (q (w 0x288c4a18b7117a2 0x180c4e140ab8ece 0xbde04182cc85e7 0xcec3f483670155) (w 0x1fa40dd8a748157 0x11c40ed81c28377 0xb9c20d82ef03b7 0x2e1a1bcc20b04a2)))) (q (q (q (w 0x774238841b0822 0xa9c150808301b6 0x70a06dc20b133e 0x36c2358dc7032a) (w 0x13b4289851d16e6 0x1eb41bc89790dba 0x1c105885510a2 0x3d2c41387fb1006)) (q (w 0x1d9c0dd858b0056 0x3ac0558367133e 0x2104433889f0676 0x250c5b8894b1042) (w 0x2504597859d00a2 0x36e5e8877b1446 0x77621f844910d5 0x2fc18b80830549))) (q (q (w 0x10440d9886b03c2 0x1ff40ee820b08e2 0x6546de40bf933e 0x2fc2358dc70686) (w 0x6ec2c58c23091a 0x1c10588190f5a 0x3d2c41387fd1006 0x267c3b380290486)) (q (w 0xcec07580ab06ce 0x21044238867113e 0x1444a18b711296 0x288c4a08b2f0b3a) (w 0x65606d8bd10ef6 0x76a0d9c0ab0375 0x2fc041841b0146 0x82c075899f054e)))))) (q (q (q (q (q (w 0xd0c29d82f6817f 0x20143fd8855017e 0xac2468f4b104e 0x36340d9858b1846) (w 0x167402880db032a 0x2dc44878b2f175e 0x227c43388471082 0x252c4a1894101d6)) (q (w 0x1fbc3f98a2317a2 0xd9c4cf877b0ece 0x2ae055833b0fd2 0x2fe25784cf0921) (w 0x36e3d284130f81 0x32520cac4ed1b3d 0x91c28c885710f2 0x36ac5bd858f0b22))) (q (q (w 0x12bc3b3877b06ba 0x2fb414d84dc8367 0x23142f7843d0a2a 0x91c7a189390b9a) (w 0x76e2c488f906ba 0x103c150826910d5 0xd741c0846b082a 0x9a418d831e85ef)) (q (w 0x1eac1168dc70886 0x162c49c848310ae 0x1c040d981db1e86 0x2dc444784ab095e) (w 0x36ac4a48c1b1286 0x200c3b3877b1282 0x203c18488051262 0x91c1ae8a231296)))) (q (q (q (w 0x146436e41b38482 0x3b420edc58f0b22 0x6545b7422d84de 0x76c1168b7309da) (w 0xbdc12382410366 0x223c3f787f30612 0x2dc44a5880f10ce 0x25041ae8dab1286)) (q (w 0x1ff43b3877b1446 0x23120d9c80511f2 0x197217bc5cd07da 0x267c0d943178f92) (w 0x6ce0aa814f06ce 0xc6e08e824516f5 0x6ca18fc3a10b15 0x288c4a5880f0636))) (q (q (w 0x33d431f83168367 0x2be45908d3f160a 0xe8c49c87a10dc6 0x162c24084cf054a) (w 0x94417382cb1a6a 0x25043bd8767047e 0x250c5b8894b10ce 0x21e425588511446)) (q (w 0x12bc0aa814f1006 0x162c6d58d348597 0xa9c15084cf0746 0x70c1fb8938862f) (w 0x120c15180a70746 0x11bc0dd858b099e 0x21040a9846b0686 0x21e43fe88351032))))) (q (q (q (q (w 0xb2c18b84af1006 0x6cc31e8b110956 0x2dc4597859d0fd2 0x5544a588671286) (w 0x2f445118941029e 0x1dec1b3899f0156 0xb2c18b833f0ece 0x2dc44a588670ece)) (q (w 0x6cc31e8b111286 0xd9c4cf81550fd2 0x16742558bd1029e 0x2ac5118941165e) (w 0x1e8c3b142cb8ef6 0x9c41d18dab1272 0xb2c2f6858b099e 0x252c433876710f2))) (q (q (w 0x18f4588894316e2 0x200c42887e90366 0x5541b3899f029e 0x2cbc2ce84af17a2) (w 0x1dec0558a231282 0x308c6e18d348597 0x1d9c25582cb090e 0x2dc40aa814f133e)) (q (w 0xd9c5888943121e 0x2cbc2ce81b30c7a 0x2f443bd8a231282 0x162a165c0ab0fd2) (w 0x2dcc27686dd036e 0x214412882a104de 0xc5e0aa814f1006 0x67404182170385)))) (q (q (q (w 0x1b7427684f102ee 0x1dec3b381b70b16 0x219c44f81531282 0x250c5b8894b1082) (w 0x53c3fe88351446 0xbb4177899f02aa 0x167458883170592 0x219c4a18b71165e)) (q (w 0x288c4a0894b113e 0x1d9c3bd899f17a2 0x13dc46289388387 0x9bc1d18b7310f2) (w 0xc5c16481c30542 0x252c433889f0ece 0x2cbc2ce894316e2 0x2c443bd8a231282))) (q (q (w 0x267c0a78803100a 0x6ea0e1cbd102aa 0x2504597859d0366 0x2ac5e8877b1446) (w 0x13b436e858b0fd2 0x70c1a1808302ee 0x2dc44a588670ece 0x16740d9863d1286)) (q (w 0x1dec5118941165e 0xd9c4cf814f0fd2 0xb2c0558bd102aa 0x1f043828a868387) (w 0xa8412882ed058e 0x36c13780830672 0x13cc28d8b7302ee 0x17b42c586dd09da))))))) (q (q (q (q (q (q (w 0x219c3b381c30fda 0x250c4ab8b711296 0x6cc31e8b11175e 0x288c4a08b2f0b3a) (w 0x24c43fe87e90ef6 0x53c4018851100a 0x2f440aa8367133e 0x26da041c2cb0156)) (q (w 0x162c04180db8d8a 0x252c44f8867036e 0x16740d9863d1622 0x1fa45e88941165e) (w 0x2dc43bd8367133e 0x1d9c0558a231286 0x2dcc382867a82ef 0x193a0dbc8051262))) (q (q (w 0xd8c1d4829901b6 0x13b427c8d891b8e 0x1fcc2338337036e 0x243c4a5888f0ece) (w 0x2cbc2ce8baf1286 0x200c3bd8a231282 0x5dc04182cb124e 0xd9c4cf8155100a)) (q (w 0x1fa40558bd1029e 0x6ec2c540838fde 0x6cc31e80830056 0x1dec4a08b2f0b3a) (w 0x250c5b887e917a2 0x20e3b380ab1446 0x2a9a055c009016d 0x18dc4c68ac90aa2)))) (q (q (q (w 0x351206dce890b86 0x1b941c4840d0b6e 0x2c8457c8b1b02ef 0x163c2c885e30902) (w 0x2dc44a5880f0ece 0x215a0d9ca231286 0x35ca0dbc4830962 0x18dc3e585610f5e)) (q (w 0x1b9430182251e22 0x2be458d89dd0377 0x6cc08d89b71642 0x6ce041860d06ce) (w 0x10820e1c2211371 0x2dc414f42518096 0x11c151429f921e 0x190c502829e858f))) (q (q (w 0x168c02782c6853f 0xa7c590425184a2 0xd9c3b381b3136e 0x3a2a0d9ca231286) (w 0x1fa40d9429f843e 0xb1e01c8ec08367 0xefa0d9c7f30365 0x136a164c23b0472)) (q (w 0x10741bf42cb80de 0xd8440243178482 0xce60a780f08637 0xeac13787df061d) (w 0x172c2f7430f875a 0x1fbc0d9433b9b4e 0x18540ab85a28367 0x1c27f88290a72))))) (q (q (q (q (w 0x42c08e899f1b9e 0x12c403784d886f3 0xe8e137866a8743 0x168c77484cf1389) (w 0xfb6249880501de 0x23dc2f7846f037d 0xfac4cf82a710da 0x94013836907ea)) (q (w 0x228c1f68003005a 0x208c27f885110b6 0x2cbc4cf877b10e6 0x7cc4a5884110ce) (w 0x2dc42c785910a32 0xe3b38a231286 0xb401288590599 0x3bc0ab88271052))) (q (q (w 0x14f430a85a30cca 0x267c3bd80030a72 0x219c5d78b2f0e92 0x250c5b885911296) (w 0x832001c7671446 0x14d416540ef90a2 0x22a443984930a72 0x14000825101de)) (q (w 0x16440f985190006 0x219c5b88c1b0b1e 0x288c4a589431292 0x2cbc4cf877b0ece) (w 0xe0d9808306ce 0x185c4a2815f13e9 0x1b94589842b0f96 0x3be1e58a290712)))) (q (q (q (w 0x178c07787f3160d 0x1d9c4a18b710b1e 0x288c4d68b0f150a 0x20c1b38a6b15de) (w 0x250451141578366 0x3c2001c1570006 0x36ba078c193029a 0x9ac19f8dc71966)) (q (w 0x9c16682a3054e 0x3c4402802d004a 0x216c47e861b0416 0x21cc43484ff0f72) (w 0xf2c4a240278a32 0x38ac4db8a3b151e 0x55e69f80f19d9a 0x2be2078c0f11635))) (q (q (w 0x29d4590813902ae 0x1dec01385390b46 0xd9c3f485e3133e 0x210443389490366) (w 0x25046d58b2f1296 0x20c0f9877b0006 0x250c5b8858f0b22 0x2142013c7671446)) (q (w 0x136c13884931152 0x14d42d18047009e 0x168a023c0010a72 0x12c40378271009e) (w 0x11c4398bdf10a2 0x146401380018002 0x306c2c7859103e6 0x219c5b88b2f1b56)))))) (q (q (q (q (q (w 0x252c4a189411292 0x267c3bd87671446 0xc0d9808306ce 0x168c25a8b0c8007) (w 0x9441d0815105ce 0x22bc08481191a6a 0x21cc43487b910a2 0x3bc58340278b12)) (q (w 0x9c4d68aef150a 0x178c4cf84570bd6 0x219c3f986150b96 0x252460d8941165e) (w 0x1dec511894b14ea 0x27fc0af80f0804f 0x1fcc57c89b7151e 0x9e2f18a75004e))) (q (q (w 0x184430a80011e65 0x424189348003 0xac4cf84570212 0x1dec53a87f31626) (w 0x2504597894b10ce 0x9c2c589491836 0x288c4a18b711642 0x2fc2d140018ece)) (q (w 0x944015899f104e 0x2f842e1823f1596 0x4044db8a8f0796 0x1fcc53a84570212) (w 0x1d9c013858b0002 0x2dc44a588670ef6 0x288c4a08b2f1286 0x1d5432b40019642)))) (q (q (q (w 0x11e0848d34804f 0x942000c7e90001 0xd9c000404f9c1e 0x600181b30106) (w 0x9bc1b288571161 0x1854640897b0b46 0x1f7c49c400382a6 0x9b45898002817f)) (q (w 0x252c447877b1902 0x14640f98941165e 0x2dc43b3858f0b22 0x3be30b8a231286) (w 0x1b94078c6a10cad 0x2be45828b1b0c7e 0x14f41d1820d8fe6 0xb9e76f82cb8a72))) (q (q (w 0xb9a0b2c14f02c9 0x25045d7877b0fd2 0x2fc0b242e78902 0x9415140bf86ca) (w 0xd9677e8805005a 0x164428c81f305cd 0x250c5b887670b1e 0xb9e4cf80ef1446)) (q (w 0x3b6429c80db1a81 0x2c3c4a48c1b0c1a 0x26d43f489fd0442 0x178c28c80ef05ce) (w 0x1d9c2c7859103e6 0x288c4a18b71133e 0xac0db8b7281b7 0x162c023845681df))))) (q (q (q (q (w 0x1fcc53a8b1301de 0x32040b2826d04de 0x223c4cf8767088a 0x168c4a18b711296) (w 0x288c4a08b2f02a6 0x185430b80db0ef6 0x12c13840ef8c22 0x168a1b4c26d05cf)) (q (w 0x1fec0aa826d05ce 0x1bc413142e79096 0xfae0d984768747 0xd94450826f096d) (w 0x124c42988a306d2 0xd9627884fd1156 0x166c1b28ee90419 0x223c4cf877b0ece))) (q (q (w 0x250c5b8894b10ce 0x12045118941165e 0x31c5ee43658056 0x10ec19f8203035a) (w 0x1f41d4822d131e 0x9bc33482710e92 0x8341488a3b0202 0x21244db89ff0442)) (q (w 0x3c343fb86dd0362 0x168c09c80eb02aa 0x13f427885c906ca 0x18341b3899f0ef6) (w 0x219c44781b30106 0x25045d78b2f1296 0x6b601584811446 0x9bc76c8483096d)))) (q (q (q (w 0x3b477e85a31b56 0xb9c4598005029e 0x6b430d88fd11fe 0xd9c4cf877b0ece) (w 0x219c44781b30106 0x288c4a08b2f1296 0x1dec24082cb0056 0x36c5118941175e)) (q (w 0x20c0d9800101de 0x115a002c3eb06ce 0x14e43f98edf0bd6 0x4642f840ed8b96) (w 0x186c3f988fd05ce 0x404487894b10ce 0x168c07585cb0bc6 0x250c5b8858b01da))) (q (q (w 0x2cbc4cf80ef0ece 0x36c3bd8a231282 0x14d426a893481b7 0x142c580ed01b6) (w 0x306c4a18b710ece 0x40778a231292 0xfac1b380830366 0x3c2000c7e91642)) (q (w 0x2d4453780058c7e 0xb8a06dca6714d2 0xa4406240ed8522 0x3be148893a818b) (w 0x2fc2078c29117e9 0xa4421141ad8522 0x8b61488bda841b 0x1fe2138c2910cd9)))))))) (q (q (q (q (q (q (q (w 0xa445ee42cb8522 0xb9e1488d2285c7 0xbf2007c291001d 0xa4400a42fd8522) (w 0x661488018802b 0x37aa1b2c2911bb5 0xa4470243678522 0xfae1488dc086d3)) (q (w 0xc121f6c2911de5 0xa446f743058522 0xfde1488d2687eb 0x30ca208c2911e79) (w 0xa4479244138522 0x267c07588268523 0x106e007892c81d7 0x220ec1690779))) (q (q (w 0x3b62000c2970fde 0x1086770883f089e 0x242a211c3451631 0x26da21fc00f0032) (w 0x5d449a44498b86 0x288c4a18b711846 0x1fa4227c001052e 0x2d5c09c898688af)) (q (w 0x1dec29c853d0b46 0x11a233c643052e 0x267c3bd8101009e 0x2cbc4a5886702ea) (w 0x1efc14b8a231282 0xdac1e5846710ba 0x43b38aa3151e 0x2ebc597894316e2)))) (q (q (q (w 0x178c4db8a231282 0xa5c0ba808308ae 0x13e14b81b314ea 0x115e4bb8e891511) (w 0x2402027c7e9009d 0xb4447f44678032 0xeac30d8443087a 0x16443a48f0d12f6)) (q (w 0x123443a82490486 0x1dec3b387b91b4e 0x40ba899f0366 0x2dc44a5888f0fde) (w 0x13c5118943121e 0xb4614b80830b96 0x35ca248c80315e1 0x236a25bc5670ab6))) (q (q (w 0x13ce5b884f19846 0x17ac69a80030b21 0x3204168816504da 0x1dec3b38615088a) (w 0x252c4478175133e 0x2504597894316e2 0x113c2e5804f1446 0x17c2001c2970106)) (q (w 0x277409587f3140a 0x26dc4a1890f0ece 0x113c2f181751446 0xa5c00086431546) (w 0x281426a88da809f 0x17ac76c85390a6a 0x252460d899f009e 0x172c0018643136e))))) (q (q (q (q (w 0x20c0008a23089e 0x6cc53a829702ea 0x1fa458987e9052e 0x45c5d68ef08003) (w 0x1d9c53a89b70007 0x20e1ae8d70809f 0x5d629c853509a9 0x3ba20d9c0831b9d)) (q (w 0x12a465042d196c2 0x96435b8e38889f 0x6400a841a89ef 0x3c00c88d28837) (w 0x13f631d864a89f3 0x57406684030405 0x296c08b899c819b 0x144e6cb8eea8807))) (q (q (w 0x201428dc04b0b45 0xf2c1e483f28a3b 0x51428e8f148a77 0x168a28ec77b020e) (w 0x54c640816514da 0x16de76c84ff088a 0x3aca2e6c09509d5 0x5423345d18d4a)) (q (w 0x10544374467801e 0xc2c17145d5881e 0x13ac3ac8b4e8c7b 0x15c42168bbd0952) (w 0x2b2c4ee8d2f0d82 0x4442408d3f151e 0x163c2c58c230202 0x250c4a08b71165e)))) (q (q (q (w 0x2e043b389b71446 0x1b9432f466d87e6 0x2f0436ec6b70cf7 0x250c5b8858b0902) (w 0x1d9c4d482591446 0x1b8e33683f31702 0x216c13c8ee91595 0x196c40184430d76)) (q (w 0x1d746b883ab075a 0x964216839b06b6 0x2a3c57c89dd0296 0x2cbc4a5888f02f6) (w 0x44408384811282 0x163c2c581010056 0x1b8c511894316e2 0x43bd87670cda))) (q (q (w 0x2772015c3f31702 0xfce08081111742 0x288c4a18b710b1e 0x1d9c015853b136e) (w 0x12c42d1402b9702 0x8ec11b83988887 0x3660dc80d88cdb 0x19320dcc6c50055)) (q (w 0x250c51146c58c76 0x1d9c0dc858b16e2 0x1b8e13f82c08373 0xf5457c84f71a7d) (w 0x162c080848114b2 0x288c4a18b710b1e 0xac00087670372 0x6e62788af88057)))))) (q (q (q (q (q (w 0x23744888a050c99 0x8fc57c863b0372 0x2c143b383991d8a 0x6e61b5853b1d76) (w 0x13c64d8811714dd 0x30944c8811b1335 0x299c08b89a889ef 0xac3bd804e8e03)) (q (w 0x1d8e0aa8442809f 0x2c6a0e1c2250385 0x13cc57c87f30376 0x13c53a811b13ba) (w 0x288c4a18b710b1e 0xac5c0860d0ece 0xd4c36082c28057 0x6ee12c85d0809f))) (q (q (w 0x7bc0d6834701bd 0xd1e05681cf03ae 0x16dc02384890b21 0x1dec3b185cb0ece) (w 0x45428e44f38bd6 0x1d9c27f8ed9162a 0x2dfa28ec02b0b96 0xd3c076416182c2)) (q (w 0x66419c47a38692 0x164401687fd02ca 0x20c1ae81b3070a 0x223c4a4877b0ece) (w 0x250c5b8894b101e 0x52c42741999072 0x2163bd8767010a 0xb40c2846d06fd)))) (q (q (q (w 0x3b20d9c2eb004a 0x75c0e880b10342 0x373c2c842eb835a 0x3b6430d85191206) (w 0x66447a43398b96 0x1d9c19c819511f2 0x250c5b880830b96 0x1dec0a28a348107)) (q (w 0x135402583388333 0x250c5b8817509ba 0x110a025c9491836 0x122418d433982a2) (w 0xce41bc85910706 0x185427f877b0ece 0x9647a4431b933e 0x116c22c80ec86f3))) (q (q (w 0x2be41de8bd90887 0x2c143358b5704ce 0x168c4ff81391d76 0x28ec29c853d0c2a) (w 0x3bb458247a586d6 0x168c77484a90f57 0x122454d87fd029a 0x1dec19c84cb156a)) (q (w 0x1ee428c85908f5b 0x6c45d087a50202 0xac2e5877b0ece 0x2c8455a800114b2) (w 0xde23d2c53b0fde 0x19ac57c82770c7a 0x1fec58288550ef2 0x52409f80251d76))))) (q (q (q (q (w 0x61429c853d0272 0x85428e85911e0e 0x1e944ee85eb0222 0x1dec3b3836b0a76) (w 0x2c8451d800114b2 0x252c4198a8f0fde 0x2ebc597894316e2 0x2ad44db8a231282)) (q (w 0x1dec0d9463d8056 0x252c40788330fde 0x2dc408b8591156a 0x6ce3b38a231286) (w 0x11c417780d7014d 0xf1c0ce843b037e 0x1e4c1428819106a 0x19940128b050ffa))) (q (q (w 0x1d241af818506fe 0xc2410a841706b6 0x4e40a4813f0366 0x147429c853d0b46) (w 0x45c58a85910a32 0x2cbc5d7863d14ea 0x20cc407884116e2 0x252c4a18941113e)) (q (w 0x1dec3b389b71446 0x452c802b0b96 0x2b2a0d9ca8f156a 0x1dec02385c30672) (w 0x23642c841bf956a 0x170c5658a9b1d5e 0x2be4185863b0e0a 0xa443e78e2b05c6)))) (q (q (q (w 0x6fc3f98d3f1d9a 0x28ec2f1877b0ece 0x31b45e48ebb160a 0x452c836b079e) (w 0x2a5c4978615151e 0x21742f5822113fe 0xac0d987ef1642 0x164228ecceb156a)) (q (w 0x12bc3d6855117ca 0x6fc2e18acb0c6e 0x18343b388c71db2 0x17ac55a85cb0bc6) (w 0x3aec582802b10ba 0x1fbc5908c6d1792 0x29641b581b3079e 0x6fe28e8a8f0002))) (q (q (w 0xde47bd845b05c5 0x2d5c3358af904ce 0x2a6c0ba463d9476 0x306c2e181571596) (w 0x18544ff863d123a 0x5cc3bd85390a7a 0x31b45e48ebb160a 0x452c836b079e)) (q (w 0x38ac54d4157951e 0x12bc2a8829109aa 0x34fc56586371d9a 0x6fc47488bd0b86) (w 0x3aec582851d02ae 0x18341b58c6d1792 0x2a3c1e78a3b0bc6 0x29643f78b210366))))))) (q (q (q (q (q (q (w 0x236a0abc02b0002 0x6fe2f584170636 0x88411289ff13ba 0x252c40781730b96) (w 0x2504597894316e2 0x6cc0ab8a751446 0xcd4238431b8056 0xdf40ee82110576)) (q (w 0x369c1258081047e 0x1ff43fb8af91026 0x2c1408582851dda 0x3ba419c859109ba) (w 0x1ee446d85150a32 0x5cc55a85cb0ece 0x2dc44a5889f079e 0x252460d8943121e))) (q (q (w 0x27fc5e4808f003a 0x168c2548a8f02be 0x288c4a08b2f0272 0x1fbc0d9815714ea) (w 0x1dec015800114b2 0x172c0af89ff037e 0x252c4078173151e 0x2504597894316e2)) (q (w 0x6cc0ab8a751446 0x12c46d401d8056 0x172c76f85150a32 0x146464e41dd956a) (w 0x2ad43dc88db0a2a 0x7740df8a8f079e 0x5cc2e58767003a 0x250c5b8894b101e)))) (q (q (q (w 0x252460d8941165e 0x6cc0ab8a751446 0xac0008a590fde 0x5dc69f401d8636) (w 0x12c54d84810b12 0x178c3b388db0996 0x14d44a5880f156a 0x29d4511801d0c2a)) (q (w 0x1fbc59081b302ae 0x1fcc2f8401d8056 0x1624088811714ea 0x243c59780850202) (w 0x2524447883316e2 0x288c4a589431282 0x178c0008767136e 0x1fbc5908ab50056))) (q (q (w 0x13cc46d404b803a 0x3943ac8bbc82af 0x2ad40ab40e5885a 0x223c01580e513ba) (w 0x2cbc4a18b711296 0x2c840258a231282 0x740008a590fde 0x96436e8d3c82af)) (q (w 0x132c0ba84811536 0x252460d815711b6 0x2c840008a591446 0x25ea025c04b0fde) (w 0xc24041415786ba 0x252c447880f02ae 0x12c53a877d06ba 0xac55a87ef003a))))) (q (q (q (q (w 0x1d9c001401d8ece 0xae0168bd68007 0x2f42025c11d01d5 0x6b40e840838296) (w 0x191417b893881d7 0xe141c1831d100a 0xbfc3e941578b22 0x6fe653899c8367)) (q (w 0x248a0eec19f0609 0xbde4c881230262 0xc6e2b886c10e6d 0xe140ab802d03b5) (w 0xe020abc5910b1e 0x3aea18ec4150496 0x10f45f6433986e6 0x13e21bec27910de))) (q (q (w 0x5421f443d802a 0x13e60128bd689e7 0x163c0c285190bce 0x87c4ee81110b22) (w 0x2ad43bd8767040e 0x34ac36d83f68a3b 0xe5457c823f04a6 0x2c1451d842d06f2)) (q (w 0x6121fbc36b1d76 0x277410a85e709f2 0x163c2f1851907ee 0x1fbc59083f30b22) (w 0x14ec1b58ebb160a 0x29643bd876714ea 0x20c5478ab50002 0x745e881490272)))) (q (q (q (w 0x250c5b8894b1066 0xfde5118941165e 0x86435d85cd131d 0x94247818515f2) (w 0x1eac54d40258902 0x13e625484cb095e 0x6b43128b911ae5 0x21bc69f830b0c6e)) (q (w 0x940ed8803059e 0x27743dc85c9096e 0x14642f184a91476 0x55c1af8acb1642) (w 0x20c547859109f2 0x4fc08b800114b2 0x14742ce84b30ece 0x1dec0018ab50fde))) (q (q (w 0x5144ff880f07ee 0x250c5b88941165e 0x524511894b1066 0x9600e89b717a2) (w 0x105c2f3802b06fd 0x2f440a48ab5004a 0x2cbc4a5880f003a 0x1dec00185191282)) (q (w 0x2dc41fb81170b22 0x1d9c4db8a231286 0x3bec298870e804b 0x27422d848f16e6) (w 0xa1435883c715f2 0x9458287931dda 0x13e4565815706b6 0x1fbc2c885190902)))))) (q (q (q (q (q (w 0x12a41fb81170006 0x2dc459789ff0b3a 0x52409f8833101e 0x250c4a08139028a) (w 0x2a3c5118bd11296 0x1dec3b389b70106 0x2ad40008a59003a 0x961b58eba8007)) (q (w 0x2812015c8db0005 0x1d9c2c584810376 0x12bc582894316e2 0x452c80030056) (w 0x288c4a08b2f0b3a 0x2772041c01d0ef6 0x12ac041804701ca 0x554597859d0056))) (q (q (w 0x1dec5118bd11282 0x29640018ab5003a 0x20e3f78b210002 0x31b45e481010371) (w 0xc0008a59151e 0x2c8c56541578106 0x193448685c3165e 0x2c1431d81570b12)) (q (w 0x2be45e4823f004a 0xdac7628c6d0732 0x1d9c0808083151e 0xc1ea801d0ef6) (w 0x2c12041c00114b2 0x132c2578a9b0376 0x16442ce84810056 0x250c4a08b71165e)))) (q (q (q (w 0x743bd87671446 0x20e041800114b2 0xa0abcc6d1791 0x33c407641b98b86) (w 0xdf418581bb835a 0x1bb43728af9063a 0xd7451d8a5907d6 0x2c8469f8603160a)) (q (w 0x6e456584af0fde 0x1d9c0a989ff0436 0x203c44780030002 0x46c4ee81011296) (w 0x4743fd88551006 0x2504597859d00a2 0x745e8877b1446 0x20c53a810b156a))) (q (q (w 0x2c1419c89048373 0x346c0c784af011e 0xf3c2e182251596 0x46c4ee81b9151e) (w 0xc0008a590202 0x2cbc2ce8bd10272 0x20c53a8a231282 0x271a001c01d0ef6)) (q (w 0x196a0dccebb0eba 0x1a9431f8b7b047e 0x13e454d8b05151e 0x120401584cb095e) (w 0x2cbc2ce80030b22 0x250c4a0880f16e2 0x20c53a8a231296 0x1dec3b3801d14b2))))) (q (q (q (q (w 0x1b6c32540018002 0x76141841c8007 0x10ac17184431745 0x9f41a482ae8057) (w 0x1a415d408382fa 0x11c402831e83b7 0x22c0ae818e8437 0x7760ac81dc855f)) (q (w 0x86e08c81090435 0xc763e687b101d9 0x299c5a886b70e61 0xc6413c431f94de) (w 0xdf63c98f3e8673 0x20121fbc4891d25 0x213a20ec107022a 0x3b0a25bc591090e))) (q (q (w 0x110c7bd44f985c6 0x14ee22d8ba28a3b 0x14f617183230575 0x243c5b8863b10e9) (w 0x46c0e1818e8b9b 0x158431b41c38202 0x110c61580ec8be3 0x12bc66a859c8c7b)) (q (w 0x6e635581b88c8b 0x38ac35b86e5004d 0x277c1928568804f 0x9c4d4466b835a) (w 0x93a358c9b51362 0x93e1c2838305da 0xbb65f683390fc1 0x641287e90001)))) (q (q (q (w 0x32c42f6841f0ba5 0x281c61b8a328673 0x58c557441f846e 0x2db466745d382d2) (w 0x358433c47799dd2 0x26ca3d5c6af0f4b 0x3ba23d6c9d90222 0x2a4c3c28b5716da)) (q (w 0x26da3dfc4cb14d2 0x264a3efc9dd0222 0x1ee23f6c9b90222 0xc9c5bc47ef8a32) (w 0xe4c29e432784a6 0x1234052883c8a7b 0x5a448240a58bd6 0x2b2c3618f2a8fe7))) (q (q (w 0x2c143578f2a8ff3 0xe5c1718bfc9043 0x20967ac82c29047 0x209e5338b831991) (w 0xc8c04680f30779 0x1aec6f282bd0582 0x9f412c8ec5052e 0x20e63578c649053)) (q (w 0x20fe57c86b9080d 0x2b1c1bc882905c5 0x20a65198b1d15ea 0x13a424c25518c5) (w 0x574557404f812a 0x4045cf409582b2 0x5661ca8397047e 0x25820aec7090ce9))))))))) (q (q (q (q (q (q (q (q (w 0x29dc2c8484b8bea 0x158c2b6896090a7 0x216603484d890af 0x319c59f485d917a) (w 0x3974697486d8b22 0xd2413f82c290eb 0x1ebc3128de084ff 0x25841718b8e90f3)) (q (w 0x24c312861f018e 0x24e5198e890aea 0x3a2a449c62512c1 0x2c742168bbd10f2) (w 0x12343dc4879843e 0x24f456987789143 0x228e1a48c7b1602 0x1c242088e2f0e6d))) (q (q (w 0x8fc15c893d1602 0x2abc1b781210732 0xd24451808f0116 0x28cc2cc82e3084a) (w 0x18942f848a7958e 0x1ebc37589611153 0x3b3445387cf0fa6 0x2aba455c2210b86)) (q (w 0x48409683931e16 0x69c06848af831e 0x258415c89de834f 0xdbc09081a70732) (w 0x22bc047808b155e 0x88451982e30692 0x1bac4b041a7963a 0x69c3e787d30f5e)))) (q (q (q (w 0x69e1108b1d1152 0x229c1b682a90729 0x2f142088737013a 0x12a458086ab0e0e) (w 0x235c59785a31dd2 0x15842e18ac71846 0x22ac2f985ff12c2 0x2c7404981a6915f)) (q (w 0x1c2c39a40938442 0x69e17187c90692 0x48409680cd155d 0x15840d38ce1019b) (w 0x17cc2ff89610c4a 0x8840728a330126 0x85463c40e5963a 0x4b64d989d90f5a))) (q (q (w 0x1b0418d8d8f0585 0xb8c4538349012e 0xb4461140979466 0x20c45fd884e85a3) (w 0x229e444888d16e2 0xabc0c7808f155d 0x21e0438d769167 0x22d637286b70cb1)) (q (w 0x80a462c6f101d9 0x318c07648d38646 0x149e29384a491b3 0x236247bc7eb163d) (w 0xc841718ed519fa 0x31c246cc2c1058a 0x23437148fd895e 0xdbc01f847901da))))) (q (q (q (q (w 0x33f41ca865b18c6 0x28cc14b8ed5073a 0x3c32046c6bb04b2 0x16443268ee90052) (w 0x22dc5b8890f165e 0x18ec25784d51172 0x33845ce8ce48053 0x8408f436f8ee2)) (q (w 0x303c26c8c2302ea 0x244c5978c1b11be 0x19340a78155121a 0x18ec2578e63127a) (w 0x1932010c4870ee2 0x236208fc7711c1a 0x2b120bac2591752 0x99c16046e38fd6))) (q (q (w 0x23fe3b88e7091b3 0x3ae426a86f7184d 0x22241d5490b895e 0x6041f78d2e925b) (w 0x52c4188bfb02fe 0x24be7b188ec87df 0x85416288331889 0x16443d1823f11c2)) (q (w 0x6fc4e184251cc6 0x1d343a98bbd02b2 0x121c3b886bf145a 0x2a0c31d899d1416) (w 0x10b41b749359072 0x3df249dc101037e 0x235c46e8baf117a 0x2a2449d88ff0b22)))) (q (q (q (w 0x1e1431d84af126a 0x121c3b888391506 0x44410a886c926b 0xdbc21689d09277) (w 0x338a4a3c1010222 0x27244abcbbd085a 0x24ea4bcc1010222 0x2fc40249878ee2)) (q (w 0x20ac25a84ff1666 0x31c463c85cb0c26 0x1e2410a8f2f167e 0x261c246848f0296) (w 0x1d345658bbd1392 0x2afc31d8771145a 0x273a05fc9791072 0x261e080811112ae))) (q (q (w 0xc1c2948a2d0de9 0xe7432d86590ea6 0x96435c8cff0732 0x196401f8a30938b) (w 0x1d4c1cc89c78cb6 0x9d41d84a058e9e 0x94c0764275896a 0x288e1cb839d06da)) (q (w 0x20141f7888d17cd 0x21e1a680869453 0x29a45498cd51dd1 0x8fc46c434d94c2) (w 0x6246cc93d0ef2 0x19ca518c5f50c02 0x1eac26282810e1e 0x337c2c54a358f16)))))) (q (q (q (q (q (w 0x195c12d852694db 0x396c723874f116a 0x190c3db8a6f16a2 0x3adc2c54a778d72) (w 0x1c2c18d4a878ee2 0x1bac3d180ed12c2 0x1f3c3e987b10f5e 0x1b042b88bc51466)) (q (w 0x2a8e3018878952f 0x28a4029888d074d 0x205410a8e9907de 0x123c2c484ff0f72) (w 0x2582029c14b091a 0x2d843b143ef8346 0x8645a345899846 0x1d8c2588cd4902b))) (q (q (w 0x33546974a298f12 0x1ebc00a8a34954f 0x15d42b18a2b0eaa 0x81c10c863712ea) (w 0x60a515c6af14e6 0x12941164a359bae 0x148c12d84a495a7 0x1f2c3aa86570cb2)) (q (w 0x180c4e04b0d8d72 0x32e45494b11842a 0xe9c69782670952 0x238446b888f165e) (w 0x25946434b158296 0x16744748bfb1236 0x2c8e25986130dfa 0x2b1c69a83f711fd)))) (q (q (q (w 0x25c2e1814d02a2 0x38ac36d8af50c76 0x27ec4a287cf0f96 0x2c8c58b80931d9a) (w 0x3a5c5808b1f0fd6 0x27640ad85e7004a 0x342c58e8c4b18da 0xf240008a330bc6)) (q (w 0x2d860008d0a969f 0x8fc31d8487023d 0xdac762839915ea 0x121c5b14b6d8792) (w 0x27ec1bc861715ea 0xf0c193851d0a7a 0x2abc0b082830116 0x12bc5b681010242))) (q (q (w 0x94580836b1466 0x41e48c6d02b6 0x2c745c28b1f16be 0x2a2c4d98b4f16c2) (w 0x2c6a193c99f0002 0x1f9c3f88a8f1cf2 0x2d3e3f589b08a7b 0x17144ce89b71cf2)) (q (w 0x4e447182e296c7 0x2e8c09084f896db 0x2c74636815b155e 0xf2421d816116c2) (w 0x2a2c51989b3064e 0x228a0b0c00116c6 0x2b1c076813900aa 0x2a5c3d8894515ea))))) (q (q (q (q (w 0x10b45de8a95155e 0xf245198c0717fe 0x143441543279d9a 0x1a4355817d1602) (w 0x57227cc2bb057a 0xae458086390f26 0x121c4518e63173e 0x13e411f825915ea)) (q (w 0x109417187a304fa 0xae61e480011466 0x1f3c09b80f31289 0xf241b58ec31a9e) (w 0x51401589fa8a1b 0x228e1e48a330272 0x13e43b8825915e9 0x10943d183c90572))) (q (q (w 0x228c51982e304fa 0x25c441642b98002 0x1b6c580817d0c76 0x39bc384823f00d2) (w 0x1b0418d82bd0586 0xae44148ac70ee2 0xb8c3d1827d1146 0x1eb410a850d084a)) (q (w 0x2c5c766832713b2 0x28cc0b985870fd6 0x2c7c0008b1d0792 0x18ec00142b98002) (w 0x237458087cd1222 0x3cc2c78025128a 0x8fc12981370ee2 0x3b0c7a48d4f15ea)))) (q (q (q (w 0xdac519858706f2 0x69a001c7ad0792 0x2c7c5dc81a78ac2 0x17cc2ff89610006) (w 0x2c7415c85e30c06 0x45458a3316c2 0xae629e800382e6 0x238c08881391ce9)) (q (w 0x56421682e313ae 0x2bcc3b8863b090e 0x28bc57f8f1f158a 0x16643c087eb1632) (w 0xdac73c83d71072 0x101c36186b90f1e 0x13e62168b20864f 0x18ec27c8a9b02b1))) (q (q (w 0xdac1eb8839160a 0x1dc420386c30d72 0x235c5d78b5682b3 0x44447f85910e2a) (w 0x276c25787850c76 0x1dc45648b031a8e 0x2ebc38a8eb889f3 0x1e1431d88d711fe)) (q (w 0x2c145658a9b0b22 0x56427c877107e6 0x20e435c8e791636 0xc9c41f84070d86) (w 0x28145d3415987ae 0x2a04193c6b904b2 0x2a342e08a7b126a 0xc1eb82b902b2))))))) (q (q (q (q (q (q (w 0xe2c3816102e6 0x29b20acc7bb1bf1 0x121c31d890b0db6 0x237445e88d7175e) (w 0x178c45741619846 0x10ac04b42b99156 0x16844728b7119ca 0x1dc415c89fb0c2e)) (q (w 0x3942f18ef8812f 0x4e40a989fb0126 0x1e243b88487012e 0x11fa072c001163a) (w 0x5d445a808f0116 0x22e12c86770d6e 0x22c57a80e5163d 0x2b1c2e38001163a))) (q (q (w 0x39600085990b0e 0x24ec2f3861300a5 0x21e44ec82151e62 0x1e242cc85870bc6) (w 0x1dc44d9839f02f6 0x2a8c0964175888e 0x2c742cc858702ea 0x5d63b889b30296)) (q (w 0x2c742168603152d 0x14c3ee85b68573 0x24ec2f385eb091e 0x5ec3c48771025a) (w 0x3a6429c814b073e 0x20ac5978b331e62 0x276410a87ad167e 0x1e8c73744f99366)))) (q (q (q (w 0x2bd404686e5084a 0x1b042e182b909f2 0x28cc14b80e50996 0x24ea046c001163a) (w 0x27643b884f9090e 0x2345dd40e59366 0x2360018b610002 0x366227cc6011095)) (q (w 0x1cec49d450d8b0e 0x96436e8b330902 0x85459f8af51056 0xae44ec87ad01ca) (w 0xa5c22387eb162e 0x143458e89b30296 0x2dd45b080e5963e 0x40018297011a))) (q (q (w 0x14361a48736811b 0x14f63b8848719c9 0x2bdc6a3885911b1 0x3ba447488bd095e) (w 0x271c4e245b79592 0x1d3c2db867784b2 0x1704516814b0d7e 0x1fac4da8b031632)) (q (w 0xf5c41c85870fce 0x1eec32445b78b8a 0x2be454d8c230c76 0x243c33b8acb0eda) (w 0x2b2c77488e516e2 0x26dc590814b0b82 0x161c5d3874f1e5a 0x564472467787ae))))) (q (q (q (q (w 0x121c168863b02b3 0x26c45798d2f0296 0x1fc457f8ac519ee 0x2a8236ec5990eda) (w 0x24ec0148ee90e36 0x2b240a587710c76 0x2c0c58c8af71a8e 0x1ae436186dd136a)) (q (w 0x17142db86770d7e 0xf5c41c839f02f6 0x19de2e2808c8b6f 0x9d447280471aad) (w 0x264459181611dd2 0xe7c0bd87891356 0x23a236ec4870ee2 0x12bc77488d910ba))) (q (q (w 0x111c36e893b13a2 0x23fa36ec4870ee2 0x58469a85e31b62 0x26ac4c88b230c76) (w 0x1b740a5814f02aa 0xe7c0bd8789090e 0x268a36ec771088e 0xe7c0bd86dd017e)) (q (w 0x1d345de86bf1072 0x273a05fc3d7145a 0x2af44d48aed06ae 0x1d3441c8bbd017e) (w 0x14a05fc3d7145a 0x170405f40538c1e 0x2fc12c88b4817f 0x2fe1eb8a2d0e9e)))) (q (q (q (w 0x121c29e893b18ad 0x14f41938af28a7b 0x23944478b710e76 0x52c5628ee911da) (w 0x2fc57f89b10b82 0x161c22387eb0cee 0x2342db83d71072 0x85447e40bf8006)) (q (w 0x27741ab8aca8dbb 0x3cb44db8bbd0b82 0xf5c51686770e9a 0x2fc001808d0b6e) (w 0x14f438d864886af 0xa44728b71121e 0x18ec4db893b1a5e 0x1dc42438b05095e))) (q (q (w 0xc9a29ec39f02f6 0x14f457c432787ae 0xc9c2db85c51072 0x2b2c2c383d70b82) (w 0x170400180bf06ae 0x1a446c4003811a 0x299c5308a69069a 0x564774408d985a)) (q (w 0x29d205fc63b05a2 0x5660018a730fce 0x266c53b814b0119 0x161c41c85c50b82) (w 0x39e452d86bf0e26 0x25d2046c00114e2 0x1ec2a8873706a6 0x1efc1a680290dee)))))) (q (q (q (q (q (w 0x29c435f8a5d14d2 0x29844cd814b0002 0x18e439640298ee2 0x1cdc0ae84a90aa2) (w 0x1e8c2098709153e 0x1e2c35f8427035a 0x3b4209815c85a3 0x26ec1abc7550f62)) (q (w 0xfac36d86ed05a2 0x270430180290f16 0x299c61687711276 0x39e452d86bf140e) (w 0x29844cd800114e2 0xd4c40a89748053 0x1c4c37b87d9063e 0x246c7b283aa863f))) (q (q (w 0x3ba447688e9111e 0x277c25244138f12 0x18fc45a82b304b6 0xc7c2098a6901b6) (w 0x1edc53080290c86 0x161c3c486bf0e26 0x2345ba899b0296 0x39e452d8447052e)) (q (w 0x29c42e0800114e2 0x29d400181590002 0x1fac53a40298006 0x17fc20d408d94de) (w 0xa404640db8be6 0x2dc471b40038006 0x1dd4774893d11ca 0x1932014c63b090e)))) (q (q (q (w 0x243c461859106f6 0x2aba046c77516e2 0xd3c1b9884d1e6e 0x28cc0af851d1d76) (w 0x1e8c4124159850a 0x6e41b88b3d0a8a 0x2e6a159c2851d76 0x12a42ce431f849a)) (q (w 0xddc2e2870086f7 0x28cc0ee88b28837 0x96c24d865e83bb 0x67c55744278d76) (w 0x14f630983f68a3b 0x2cbc41888df109d 0x6022dbc87b1106 0xb40118d75105a))) (q (q (w 0x1aee3a7865a8cef 0x99c1428ccf1601 0x1c6e665847a8e2b 0xe0a3ddcb950611) (w 0x161455547bf8b6e 0x20963528e9e902b 0x2aba414c88f1ea1 0x1f9c58e483f86e6)) (q (w 0x1292426c0011097 0x213458f484f8ad6 0x1dd4742484d8002 0x21762578ea090b3) (w 0x18dc0d1856112c1 0x8947888a33060a 0x21e622d83c6860b 0x2132455cd0b1639))))) (q (q (q (q (w 0x7cc76f48af9cf2 0x237c69785a10a72 0x220c2db848d165e 0x52c596885910f6) (w 0x45c20c878906ba 0x5ec3f389b7151e 0xc3ba81d9115e 0x33e2459c84d0b8a)) (q (w 0x2a3c4ff81170832 0x22cc45787e7136e 0x21342e280030eea 0x216424385b6915f) (w 0x1e2408b8775165a 0x5fa459c14b06ba 0x1f9c54748d9841e 0x242e3f389dc91fb))) (q (q (w 0x13aa49acc1f11c1 0x12046a380690952 0x16440c08d2f0aea 0x20c45fd8643131a) (w 0x2234453821916e2 0x111c7a88b371112 0x1e0473c8a8d0296 0x2ac435f87751642)) (q (w 0x21342e289b5022e 0x37a2275c8af0006 0x1fc458d484d8d72 0x1e2454148af8fce) (w 0x13ac45749718f0a 0x29de1e88838938b 0x21b447084611051 0x1dd424388b30b22)))) (q (q (q (w 0x111459b4829822e 0x1fac5904aa1841e 0x13ae27589c51632 0x2bfa4e2c6b90f3d) (w 0x1eaa59ec6bf0d5e 0x17144d447ab8f16 0x2d8e2e08abc96c3 0x3cca5b7c5c114f5)) (q (w 0x3aea25ac4b50966 0xd6241fcac3107e 0xb041628c630502 0x2c041a3863f0d4a) (w 0x2fec1848ee913b2 0x96c444888d1716 0x2540c381890756 0x2561ae8a330272))) (q (q (w 0x22f459d802309b1 0x237420a840f111e 0x2e6c2c8885911c2 0x136a0c3c35d0eea) (w 0x23a463988bd0092 0x163a024c7630962 0x2dc418485911142 0x1332162c7751716)) (q (w 0x16442c785a3005a 0x2dc45fd8309070a 0xeac444888d1716 0xc7a1a3c35d0eea) (w 0x28342d0431f891e 0x239428d818086b3 0x2c0220ac149105a 0x168c77484a91dda)))))))) (q (q (q (q (q (w 0x27ec0af81dc899b 0x18341e78b1f0c2e 0x2c7a0eec2250c06 0x185c58f451b8002) (w 0x2c04355815913f6 0x164446b8b2f1dd2 0x170c1e78ac7090e 0x2e7c3a483869143)) (q (w 0xb1449643878eea 0xd74309860f088e 0x31ec0d180ea925b 0x2c044b0818b0312) (w 0xa428885f1060a 0x1f5c27f89fb162e 0x184c30b860f0fd6 0xd740248dcf0a36))) (q (q (w 0x2a2c780855116be 0x180c11281dd0c6e 0x1664080811b13b2 0x28cc55684eb0006) (w 0x3ae000860d1366 0x6262f985ff12c1 0x2eea28dc00111ed 0x26cc00187751142)) (q (w 0x2c7a3ebc0eb0002 0x1f5c5458f01125a 0x1edc001859901d6 0x3ae0008aad09d6) (w 0x27ec3ebc3051775 0x180c0ee8a8b02a6 0x4080811b13b2 0xe1a450c1390c1a)))) (q (q (q (w 0x123c1268591172a 0x5440a684ff100a 0x105c05286110c2a 0x8844ec898b13f6) (w 0x1dd410382250452 0x1f320a6c001155a 0x1e8c394829107f2 0x8fc15d82c1069e)) (q (w 0x180c4ec8417070e 0x15440348b170c6e 0x135426c851b077a 0x203c5d788bd0e2a) (w 0x164447088d711ba 0xf3c2e18ac7090e 0x4e43068a330eea 0x44d988a10b36))) (q (q (w 0x2d7c2a884d482a3 0x22f44ec86030c6e 0x164442c88dd082e 0x121c5af42298eea) (w 0x2a2c1ae82290583 0x166c450814d02a2 0x26cc275800301d6 0x70a075c60d0002)) (q (w 0x5360ec83cf02be 0x11c20a8c35d09ad 0x3542e7819b081e 0x113410881e303be) (w 0x544545814d13f6 0x1c40988370102 0x137425880690fee 0x2dc445e8c2309aa))))) (q (w 0x23a444f888f108e 0x2c7c2d088ed11ca 0x3ac5568297170a 0x18dc2a8811d0216) (w 0x13ac3018b5f090e 0xc08d89d9044a 0x6ac0011366 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,6235476935654773530676),(2,1085497268072390852),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,959366236432547868),(14,7010591510957722427527),(16,1182081070102621321430213717481270628353081368),(18,8523224525002711048342),(19,9335137994716076343465),(20,2474746156628341630705933153116182),(21,5131917626676062516850938336239766),(23,130868728892618215167950853),(24,515044718053547161499015979150),(35,262471398990104467994314973190),(36,2393581851056156853585945471139847),(37,210466129132569437224426446854),(39,8892235968219517862033),(41,52250997303287018558087258205372696737683291414431302134763159577),(51,59847953106111429574983815),(65,381156298650798744966108714729210493714452),(66,321047155025504792638101754159215139189909801022988308),(67,52292277418492987725455495),(69,76473450452694305189732505),(70,8458066897759481255889415552139317),(73,337600155441529705794292404184910614462584),(74,6985403160040506661102975085676730912113701863129207735573741423347294261),(75,1551071085004101580635095741027002251555809566336368541718),(77,900812294652559497),(78,1071984270166769830),(80,250091696365714678103039680517),(82,2353009603604044151625203780321297),(85,918828891648401543),(92,1067465272343003277),(95,20771540451175995845739499869350428694),(98,4422080338314117699579800034803847),(102,337596998484531842653266002896216002830456),(104,66194592298161547586437254),(106,337596997490443684912399437626747234992149),(108,5516966455386337729319392757530632),(109,1139532215585505332),(114,41209739403940330047301662660924973111),(117,5030456037479264321142633945276440),(118,102266259734690),(119,8523251547150365327510),(120,609122116668432939773768941716),(125,100067639189659),(127,968373436358566035),(143,31435797993686594593783844),(146,959367336615452819),(150,614065413200864281028616429590),(168,11437553347727475515414),(171,55315034729916427400101942),(172,41210956504520872596315453320611438712),(173,9150409303414520447096),(174,74357830281905344559308966),(176,328070751717274008094890444392213382864969),(178,11437512798288868728851),(186,1520415930684005670726268784410521825160364840128027746344),(187,762647537650246963435265237012),(189,1491011),(195,95042366073926825979998525167760428114330278059720710),(196,1139547059999326328),(202,1567320846287626268),(204,299616552193145448315199102996),(210,8191196642473344655502),(211,626470505813427430125217325218),(214,1139514621251829917),(215,544759510679549850211432243333),(217,1139540462862180517),(218,160630060596891669320068071977207424327702),(219,2150158273491421285300415744196626),(220,72846303919357355160314006),(221,5131994375935777747448446611333268),(223,6715317487940734992405),(237,6789194545579406163977),(238,42041865857416807382142707155096821847),(244,67405731857672160349945996),(245,62871189992352237745176712),(246,67405731727066671241920652),(249,12544308439912179998740),(254,8191070525740255682702),(262,851279847053607069),(269,462803294968573464477046692382896591904774),(276,23112760234896849011221040377955088411705500434452),(278,76171182117838041390874820),(279,126035202699308347970773042),(280,8781695141208258961583),(281,75564874335441879613825181),(282,1391676062706606100),(295,6247705149970195509013553187291140),(296,846840451735751614178137505799),(302,828761848849604741),(305,810742502202318980),(306,1026915284316102788),(312,7527167902863620022422),(313,1396172513025081391),(314,31435871731106798842855431),(315,10846928735012546469894),(316,10847144907794660253702),(317,10847144912193109417990),(319,72846340749790159054110855),(327,819750800968704134),(328,626473526762809309505936179350),(329,1035923583082487942),(330,810742502202318997),(334,1010191111911895880212456988738),(335,5030634335908050338322650257137816),(343,55616823422433217687486599),(345,40047699464041620919487005549399392406),(347,1139536064345972893),(348,614091104682586759840805126264),(352,540487486326480920),(354,567611593208245532331918805098307411918868),(355,98967322140813),(356,1107989974287311011),(357,105015844151461),(358,6004321182859828938078344638955526),(359,1387164214124453908),(360,1551071833293463972459089857531133509619228628101710291012),(363,15385039467770274029593),(366,102763306875734995457712201),(368,255046176864326375480163336233),(369,1139514621721690274),(371,74355727132377067843403924),(372,7261835529744121302002566739337252),(373,5131994375935408803559223275454609),(374,34896808606974246886902788315696212645919408324614),(376,307042983687519092713074475045),(377,1139532213973860380),(379,6678405983748827086872),(382,9335043396581027332258),(386,41210956479758746342149601519912255608),(388,1387155418031472669),(391,4605659275829549645173563697722836252178587670),(395,11363433064927097757716),(397,1085498365570318505),(398,9335115454174863917218),(399,3726625139097782616069),(403,9187509989583680348329),(406,11437553330685045162015),(412,37783433390988082947727389),(413,59157704398015019554447763373967048732),(416,1139536064882180124),(419,11327953577577551672901419605406321400087266377748),(422,4665449439261097546894026360406024),(427,5132071149981424160061994871103650),(428,35666780058364674182627350),(434,5132058769069541985837987443212450),(435,76473782548131927001776290),(436,64382089111547529435299997),(439,5131915150795910010459567774408772),(442,837769598330101906),(444,1031427681043259561),(445,1540340481887289431),(446,8523220020303169265814),(447,1387141674136010772),(452,1139543212245614780),(455,9335178522162571419797),(464,99135754523020228232028167),(465,76473302878739515617616004),(466,1387137825308483604),(467,1396149973036613654),(471,10367592616121956859924),(472,257522661221262928768196198422),(478,855785096552431766),(482,9076653869361651949718),(500,287233524912174884924800180232),(501,626470506366937855769185632413),(502,119860794368133),(503,74961001793487122862399608),(504,1819524075560099884),(505,626453277218428243826180300821),(506,981897982156251301),(507,2150158272886700121074969509773318),(513,6715425574331791884309),(515,136904768413877),(516,1108009767241474203),(520,71939646596761015184359593),(521,272378244514514773324434169878),(522,15348222541912810356743),(525,9187505424403683254293),(526,15089819494548301324294),(527,824248351939559476),(528,17614197995915266153719024705901805612),(529,1135039055814598697),(531,1062975419631083653),(537,1135011022027194523),(538,138551150149788),(539,1135011021691650204),(540,616568497283720817802066059390),(542,981897982156013608),(543,8043708269823003770934),(544,51177630859696522518938014278855327750),(545,860288145685758111),(548,13489913880),(549,4624845006277499011746055524106388),(551,1540340484102078551),(555,67103500375747452027191312),(558,67102098387169056237207694),(562,76473450452714096398680092),(563,1135026966690889852),(571,12080586804),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(584,17614319630945720442027993338986151940),(585,11953940561512800755716),(588,8560320698775009566884),(594,954875284611965060),(595,1026932878649892996),(602,2150190460839210870385628521054212),(603,31243389005767659499948714568716912950254403502100),(610,963883583378350214),(611,1035941177416278159),(612,1035945575462789254),(614,56829527424418711765394419679983378454),(629,9297920179767735935061),(631,186922681524277),(632,8855247886883912065045),(633,981897982156128310),(634,71335183677961894706487477),(635,810733705034899477),(636,1117014217448464504),(637,10330505461644010897425),(638,107598678076773038438522916),(639,15053020595190753755202),(641,923326993851793540),(643,932334193106534532),(645,986377388634980484),(646,8892402627796626956457),(647,119860593524899),(649,59488916131983744046680402108340305943),(654,74959267587872811111186552),(655,15053034108739421585474),(658,1085498367650930864),(659,995412079304810628),(667,108203214755541699263078479),(669,6789226074075533926550),(670,172881056593832657425963186654783232688134),(672,8892393620598848618670),(687,71939277553794800009076881),(690,72845418376549429549342860),(692,9335137999664684048585),(706,981902380739747986),(708,292184378042887783727136956423),(713,309517654471344368206515503124),(724,122608969900183),(731,420608613980239755888134222412773125701652),(735,128452648465125391567962180),(742,126034796807881184953147469),(744,1040457421158686884),(745,9150409306713055330424),(746,1819512527668027438),(760,1085489570752618656),(787,1139531116677685405),(798,4503148070659668846165739286274198),(800,15436906723),(802,292185285143112390617531449352),(809,1049447026616762533),(821,626470506219246799145179299997),(822,101167217795220),(823,8560320698774472663204),(827,25691629188329614759591941),(829,9335137996365947764900),(844,9335097462319832539309),(856,544752860886412550019601956888),(861,1112516666678870180),(866,107598678058758090038738980),(873,32702415023542671729326757736682564768141433520132),(874,10920940921525658525704),(875,1878047778421514265),(876,277330608654923736974124138512),(878,31133049917338538024837140),(880,13429788193594314162220),(881,131954818146376),(889,1080994217999302828),(890,1135039063399170220),(896,8412526029114077519893),(897,13503521126143398363182),(898,13503584177088541343790),(903,131957436039342),(904,131407076245678),(906,7261716711681375559422779744510025),(908,9335137996364538290321),(909,609126650177158998776142250116),(918,2353026940507877404997256078737476),(925,1396180210076278806),(933,15938536383718563266610),(945,12618104419007018229767),(949,107599010100150317097787465),(955,15436030071),(956,3800484190580187119638),(958,1693419988130267191),(966,11363649245956354228265),(977,1085469776657326242),(978,609136625549358436973267959942),(981,616563963369094323334083297414),(982,9150287705672744869909),(986,138555311210682),(988,307041169708493860410606764060),(989,1535774205734699037),(990,119688268305299409180672066),(991,10779868162833264487099709943688245192893036412948),(1003,5030587293579843824550281980575864),(1007,702645113209921557),(1014,5829873772402676318229),(1015,307041169708493860410137002012),(1017,6752224486341374673022),(1019,1751936540138848260),(1020,1121489224404107318),(1021,1769950938648330244),(1022,1787965337157812228),(1023,1535760461839237140),(1024,626473226449514000502860578836),(1025,1823994134176776196),(1026,1842008532686258180),(1027,7748447747163028619411),(1028,1878051627853185044),(1029,93391733318650081631698956),(1030,1261023840260227080),(1031,3547445),(1032,1873515038850056200),(1034,5071218964876397398796687138766994),(1035,3219725),(1037,3318031),(1039,3481873),(1040,1121489224404353078),(1041,472948712273240629038416101524),(1042,69823915520293541906776200),(1043,37886649000831981842614427130519666708),(1044,2150185508172285563663713806229529),(1048,3514649),(1049,3547417),(1052,136904701313193),(1053,3416349),(1054,2352987320683004973386928824156172),(1055,337598493176365749410803059159020868780152),(1056,3547421),(1058,9076874545743393079471),(1059,3547423),(1060,9335097462319832473769),(1061,138555109138552),(1062,136904567087273),(1063,8892285521561394913412),(1065,35061985021575296723353608),(1067,1117012568382251128),(1068,3136252770294190981140),(1070,128452205720740276673740808),(1073,1044961022799618212),(1075,3547433),(1076,14499618272979467206722),(1077,1783483730447679532),(1078,287228386387037609505149100052),(1079,1819512527466643500),(1080,1842030525603495980),(1081,14942340130748496445506),(1082,2393581855892524277889757169893401),(1083,224307217989731),(1084,74355690216367624021074070),(1086,2531609),(1087,18740564052032768300023828),(1090,37887460549781589250162963966414004372),(1091,11474343210751126437896),(1095,3547447),(1096,85770027409433),(1097,9150589483137300160632),(1098,1116994424628510761),(1099,2629943),(1101,1112492474403037332),(1103,3547457),(1105,42041865872276319979451679392716234775),(1106,3252549),(1107,423330872915607263595841219272227271393300),(1108,1085488470368190623),(1109,16913465464),(1110,1139532215181967388),(1111,1966205),(1112,2150187984958800258232302042628102),(1113,2150150845246279909822437087682585),(1114,9335137994716478775460),(1117,13614165544744260255752),(1118,3481929),(1119,2941257),(1121,15385134061507276718130),(1122,9335119980315284979874),(1123,14610298737421724516418),(1124,495510283129988032467235239601061212004372),(1125,3219821),(1126,11363757332347545362452),(1127,10330568541175852195848),(1129,67101913924231918769062030),(1132,1261024939771871252),(1133,10268688456),(1135,3514709),(1137,9076626847213997645974),(1139,13909313428480787251208),(1141,881448370657337264749968433157),(1143,1026940575633997924),(1144,900800198816596040),(1149,954843394345042004),(1150,12214837302),(1151,32644834507279763442794516),(1152,1134987379439861884),(1154,80273342496894),(1155,1080944183911415920),(1156,963850593599782998),(1157,10470006812),(1159,3416421),(1160,3481957),(1163,2941225),(1165,3481959),(1168,139102919237789),(1169,684627416702812184),(1173,9224480048822248685746),(1174,11602052053147242318262233337802946267709566009364),(1175,1544748417559986184),(1177,71937838568131166416920721),(1178,1535745066797269000),(1179,657604719426961424),(1180,15237560108917600305202),(1181,35062058885136426941521945),(1182,31133566489239492302766102),(1183,881506399244266231986032812052),(1186,626473526762809314453939830934),(1187,344403974361280074158244653521431672594453),(1190,107598382910851808959569961),(1191,126034354072493372836585513),(1192,1026930674324283433),(1193,419247152002633912475140212974032112369668),(1194,419247152002633912475140212974033521770502),(1195,1139511872942481556),(1196,68915560935102388437680265),(1197,2576128491667288936085704660795396),(1199,3383679),(1200,1117012568181407864),(1207,75564874335441879278198931),(1208,126456051982423),(1212,626458112958600167949437444117),(1213,1396163716932059167),(1219,626466575439337478600870010901),(1220,1950092727538810912),(1226,954875284611965093),(1231,548888),(1232,8560329705973257527462),(1239,17613609726801645310645872814238875652),(1245,139104999669917),(1250,1121531562514907305),(1251,70126147164364328548991125),(1258,15089828501747556081668),(1263,1139543212446818480),(1268,711649014467035166),(1275,963883583378350231),(1280,1121500773102297223),(1282,611612505554079163135789801636),(1284,824258248953725061),(1287,72845344589573134576918664),(1288,626470506108633892545019322524),(1289,8892375589155761586312),(1291,31133566489232894025056281),(1293,12617964789823162097671),(1295,8523224525002509770911),(1297,56826302738953897734586516),(1299,7859137233649826865285),(1300,31435281372249343888785415),(1301,186345023712518276079260594024090114009649965156278297),(1302,1121531563320213673),(1304,121509860581523),(1306,257515709381282286892631638024),(1308,1693419987123232809),(1313,881448370657337264749968695332),(1320,614085362986068507580593012881),(1327,125358553636981),(1334,287234733948715503540509515844),(1339,136904701305001),(1340,3969690553638714945877731433676775144420655140),(1347,7221379694600490660604196099366980),(1353,8486403092793753395252),(1354,1139543212245295261),(1355,626472622171540072067350470776),(1357,1026930674659663941),(1359,9076883578782177681577),(1360,35666447872851209921699862),(1361,344406966280449674313608712757454239137912),(1362,8892393620597305114799),(1363,257517825001475639486164705288),(1365,9224493560170953719986),(1367,1116972980930379896),(1369,1026930674659958889),(1371,16912449657),(1385,5111761501465225093730987721425028),(1393,63475357754257671850197139),(1400,122105418945716624359235621),(1406,10330568516986596392967),(1412,9335137994715271078064),(1414,5132066195198509693592914902974633),(1416,9335047895774218428441),(1418,56663394207360339273364949964125798425),(1425,38387748672796863685582910),(1426,9335169515514951041052),(1427,1265563178176659478),(1428,28412966809682178847457288),(1429,93091568137790504703533081),(1430,11363577188362450542617),(1431,3383639),(1432,2810185),(1433,3383607),(1434,18740379517029239962648584),(1435,292179541232660548004851425302),(1436,7564052382712138514580),(1438,1121524411662205030),(1439,10330568524683647590420),(1440,544759509646406076895413289100),(1441,2810137),(1442,1265576372786094102),(1443,292182262238172937853922885649),(1444,2353026940507877404979661744947236),(1445,15237433991081979469849),(1446,3468379733113528819743),(1447,131951596920856),(1448,8744567407048492089396),(1449,8744711522236567945300),(1450,139104798736604),(1451,108203214782563847118823494),(1452,136349710483528),(1453,10268639304),(1454,136899398795288),(1455,8053653528),(1456,136904499298328),(1457,136904499298376),(1458,1391646373744869408),(1459,1544798449567301652),(1460,833265447134494760),(1461,1116981228542558238),(1462,626472015790006741604309942295),(1463,136901412061238),(1464,3416405),(1467,136903023714438),(1470,846777897163399315),(1472,2064505),(1473,12581143384562709635110),(1474,16643973207),(1475,2150190453584585897409895756611588),(1476,131957435981998),(1477,3416373),(1478,833258850064728118),(1479,1139543211641512124),(1480,1139543210634739869),(1481,10367606130769331109908),(1483,12581201904967103053844),(1484,35061985021590691765321748),(1485,3136252767545411797012),(1486,2924885),(1487,287233524912201906521758793748),(1488,9334881264245931221140),(1489,7010591510958125162646),(1490,3136252766445698842644),(1491,1121531562716209321),(1493,139102986403949),(1495,3383655),(1496,2941285),(1497,9335137999664684245200),(1498,522466313918402277334697787524),(1499,139102919516314),(1500,136355549012088),(1501,16644964472),(1502,139104999612573),(1503,67103463383179566070808718),(1505,1139532211960381464),(1506,9335137996364538290345),(1507,7932928714643804045462),(1509,9187433413538822389784),(1510,1121498015665127448),(1511,1396185707164614694),(1513,9076816018191838306482),(1514,900803498021822473),(1515,3813588059840283505256605402135287247885352964),(1516,8449437548707872874653),(1520,828762948898160788),(1521,2109625644956638050465994297081897),(1523,11437512784544503373843),(1524,9335097462319832735940),(1525,9335097462319832735908),(1526,11437512784544503603238),(1527,1396185707164639270),(1529,1878056576125411396),(1531,9224412492627606724791),(1532,841870561897736548821211250773),(1533,3514711),(1536,89464348029142593159110694),(1537,10201538584),(1538,125356406153333),(1539,9334881264245931221125),(1540,9335160511064878760114),(1541,107598124629397786098835497),(1542,15790975923781733097497),(1543,1540282755446259767),(1544,1085498367650955437),(1545,1400671166997774358),(1546,833265998501306502),(1547,10920981455571303841800),(1548,12654997889560707645462),(1549,3514697),(1550,279796513545776008663348224020),(1552,1950141653927010312),(1553,1531279404817883209),(1554,810733700538114069),(1556,99135643779503741924089881),(1558,8412616116498780954676),(1559,8412616117598292582454),(1560,846777897297813668),(1562,11363577185613537116185),(1563,1121496924677243028),(1564,1044961022799282245),(1565,99135754459968184181399577),(1566,1080989261941514281),(1567,99136086627470547662479430),(1568,1139510222534189204),(1569,75566055071195379098968221),(1570,1261083214357930004),(1571,8296352314547516503262654741233668),(1572,7379400237759766667285),(1574,1121499673590669445),(1575,7379454324941129851014),(1576,828761849185280148),(1577,11363577184513824161817),(1578,38386530966984125631946777),(1580,2695449),(1581,1481748054784114708),(1582,1121499673590669476),(1583,756683907134595081),(1584,1121500773102297238),(1585,9335097462319832473764),(1586,136904768807096),(1587,2793753),(1588,2810165),(1589,3481897),(1591,1265576372316192790),(1592,3210048751038095368212),(1593,3210048751039303434262),(1594,89464347903039054343880729),(1595,15975263202941212065817),(1596,35062243352557370814414868),(1597,8892371076208741654664),(1598,74357498236005667501957255),(1599,89464679944432381115809817),(1601,10330505461644010881029),(1602,8560320698775009263749),(1603,7748766872050519959116362566647870),(1604,10330415389651463372805),(1605,89464237222577360865640456),(1606,62870636653085369849487502),(1607,1481701871268839432),(1608,72845455256526777146785932),(1609,8191210140627843006487),(1611,9076626847213795205143),(1612,66499000599473590939918484),(1613,8191075032088595030158),(1615,113260906021007),(1617,103367843513964111937658905),(1618,11474397264393022095380),(1620,7822122132367738052740),(1621,89464347903039054343864345),(1622,1139511872942645421),(1623,62870636662092569238446216),(1625,2150128559605231334346751075393563),(1626,136905372786872),(1627,12819210398),(1628,1121523316177813670),(1629,963857191877664901),(1630,1531279404348022804),(1631,9150553435095270719608),(1632,292188911588520833979833827348),(1633,900799093062967305),(1634,8412562077158187901096),(1635,38387564200843729929814038),(1636,841868142127126951620719837204),(1637,9076694401758298259591),(1638,614075085788296581294037450872),(1639,13208332683068834390054),(1640,2353026940507877404993407586697224),(1641,314470321470415540720478142508),(1643,59155777806808923694313832570239623236),(1644,136904634327174),(1645,287233222348656069942127542292),(1646,2924825),(1651,9076843046387409543207),(1652,1878069770868924493),(1654,75564874335441879278280861),(1655,846777897163235461),(1657,1035937876733272169),(1658,1139548160853319868),(1661,9076843046387410083975),(1664,99135754491495030840434705),(1665,8523224525002509566087),(1666,257522661221276439567078309910),(1667,67102393539577835217404049),(1668,75264044810566526567694486),(1669,16644022392),(1670,8449437547608159715461),(1671,108203214782563847118823462),(1672,8523251547150365401238),(1673,131953610186806),(1674,287233524321793497926031540232),(1675,67102172214685994126139542),(1676,7010591510958259429526),(1677,6752269527285920596103),(1678,1540287703718486089),(1679,2542497314087175180741930169622709811972079638),(1680,1080961229026295973),(1682,1116971880478548009),(1684,4361173682034490242070852326752391),(1686,954848893111279751),(1687,1540278906014588953),(1688,16107372568),(1689,10201571352),(1691,8892375604550803497161),(1692,9076870068535266418886),(1693,113648325103574745883770921),(1695,1966201),(1696,16913399929),(1697,1130533264211607716),(1698,9335115476717939490980),(1699,9298185943824139460677),(1700,125355601207437),(1701,93393799696301145501483044),(1702,990909030103941189),(1703,846777897163571333),(1704,102762421323924269040902169),(1705,1265562078530797588),(1706,27808430103891370167140360),(1707,1878064821992718356),(1708,76472970796818191319736488),(1709,3456759802610970293228846808983953707041439748),(1710,139101979844796),(1711,1076477972109123718),(1713,139100838273117),(1714,10330559504839942021139),(1715,139102986404027),(1716,1026918033095172228),(1717,887303695062114436),(1718,14942159953224739758086),(1719,99135643833552435346219033),(1721,119860593524862),(1722,1878047778421514260),(1724,983009019136208714960300400665),(1725,7932924193449842868350),(1726,1026932878649893005),(1728,74960337607122626161082516),(1729,14315231909132372639788),(1730,564567156693471053444235296900),(1731,20740267558423888096876013748736328390258626642628511965167620),(1732,13429788193594314162225),(1733,76471531784143406330003558),(1734,13134604256868827963428),(1735,1139542110049312935),(1736,7261870196598804012851694345314342),(1738,76473745654667421699965096),(1741,10330559509787811454981),(1742,1860043276791889942),(1744,1697874653382606856),(1745,11437512804885938495510),(1746,107598678076773038438522948),(1748,9335043396581295685780),(1749,1860051525075558450),(1750,995412079304810661),(1752,139104999932013),(1753,99135754491495030974652441),(1754,108312969494662),(1755,10330505466592283009044),(1756,257506036793989633953746812936),(1757,74356870862035935812698271),(1761,13134604256868827963460),(1763,1819512527466668073),(1764,74357830281905344559374511),(1765,981902380337037398),(1766,49186425772421634989348950063871983624),(1767,15089819494550180372486),(1768,1950076232515371016),(1769,881444743842984925567394422825),(1772,9335183041156771053688),(1774,74962293223237856001622136),(1775,9150670547930928717944),(1777,1139543212245352635),(1779,75264044833085625088704680),(1780,136904768413865),(1782,1265575273140232260),(1784,2941239),(1785,15385107033861393260612),(1786,1139543210634682525),(1787,103366442524835),(1789,72845455265533976401526924),(1790,1080983771162443888),(1791,5132058759699407531524040141357188),(1792,609136625549358428175966994566),(1793,72845455265533977341075596),(1795,74961444515344891086233720),(1796,11437512780695877181465),(1797,12101960372664677203976),(1800,7674638256168252850309),(1801,75264709141079201391853694),(1802,138555311210687),(1803,131952670662696),(1804,16107503656),(1805,131952670646312),(1808,16644374568),(1809,11275313192),(1810,1139536614101786781),(1813,1139548160853319900),(1814,16912810024),(1818,7010591510958125006983),(1821,584377824689863859029543551173),(1822,68915560935102388437680260),(1823,8892375604550803300525),(1824,1860051523598999574),(1825,9335119980314076512296),(1826,1062977070912282788),(1827,1121531563320582328),(1828,1121526065091354820),(1829,1540287703718486038),(1830,9187519006128649724039),(1831,15237474531176885067814),(1832,609136019573626447386241253544),(1833,855785096552300583),(1834,136904701681848),(1835,465525886210949823445525536671426419040260),(1836,2393596711475411674350242536931350),(1837,9335174030110769250488),(1839,314471832295657678928018063380),(1840,85840706476247293465100300),(1841,287233524986002393615814656020),(1842,3800484189480675475476),(1843,85839452097665674579779604),(1844,5132066196709777689115737057722552),(1845,1035925232349929606),(1846,139104060350652),(1849,12618036865012607426579),(1851,139102985756733),(1852,136905372393641),(1853,27808430103891370167156756),(1854,544758000333941088814342766726),(1855,8597029514596345782420),(1856,120957017251921),(1857,257522057164172478927826354196),(1860,1085489570752233617),(1861,614091105457525676064776650904),(1862,35666780058348179494715412),(1863,74357719601440902302261449),(1864,7637807826662960914582),(1866,70126147164355531113824388),(1867,136354877857879),(1868,26297272838392927807053849),(1869,302093037177397429489044439060),(1870,93696437024583479422345241),(1874,139105000063069),(1875,9335137996365948010660),(1876,574473397570472581674774593668),(1877,7932955736241568268438),(1878,8892393620597372231855),(1879,886400735498763035597200875593),(1880,1693419988264484949),(1882,1261023840260243476),(1884,886400735498763035597402202185),(1886,12618144968447034441759),(1887,10330568524683177787400),(1889,846777347407683732),(1891,138552693104724),(1892,138555110064248),(1893,84628017489329076144701465),(1894,1139543211641315501),(1895,981901280825409620),(1897,131957436039345),(1899,756674014751826021),(1900,311992929939422357805041467422),(1901,8523251547150365376678),(1902,812120100536059364814025449509),(1903,4649007398022665568286),(1905,71335183677961894102401192),(1906,584377824689863841435209760933),(1907,71335183677961894706446504),(1908,1540287703248609302),(1909,59488916131983744046680402108340305926),(1910,1040457421293019305),(1911,981897982155882520),(1914,8892123361184792559752),(1917,14062185386588932416526393917873057753938537449934898749145092),(1919,12214804599),(1920,136353804632183),(1921,1400684361607208982),(1922,10330361346455935025169),(1923,299617157098853675141968347156),(1924,31133566520765789206003734),(1926,215421516141055859897210675204),(1927,1139548160517439645),(1928,1085489569745600669),(1930,1261055726500126728),(1931,252559716987521837668862312452),(1932,262463237744553761983627837444),(1933,163424407381515613988601249796),(1934,32702415020820246538968495897277609186466591842308),(1935,9187528005079620517959),(1936,1071983720276615337),(1937,60487094653075555714904357878188310569),(1939,8783305932520772082984367411355686),(1940,247607956756593339174915981316),(1941,1121523861906505782),(1942,136905774579814),(1943,3468379729263694389268),(1945,262470492037476332790507159556),(1946,9335047910074916995096),(1947,8560118009301034123397),(1948,139104060407987),(1949,8744747577974843482260),(1951,9076622342514455814294),(1952,116010960257179),(1954,4353854987591263395860),(1955,103915929854108),(1958,8449433044008532385925),(1959,8117526774614708363397),(1960,11437373172956055117849),(1962,584377824689863854081204355269),(1963,9076870068535266394151),(1964,963883583378350217),(1965,89464348029142593159110664),(1966,9076870068535266394247),(1967,93696104915640006664953897),(1968,10330559516384411435016),(1972,1071984270166507591),(1973,954875284611965077),(1976,1085498367919587473),(1979,67102725612504056029503623),(1984,2150190453584401461496005454520324),(1985,3468379737509964488712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a441f86451601 0x3cdc391809c829b 0x1aac1f5815b0b52 0xa20cdca33107e) (w 0x18ec2578e590faa 0x1fac58b819b1602 0x346c2e18ac70e2a 0x246c0a88a8b171a)) (q (w 0x168447688e9111e 0x180c0808b85163e 0x46c4ec822509d6 0x26cc06a80010006) (w 0x2d6206ac00101d6 0x2dc42c881c3890e 0x45c285a111ca 0x26cc06a80030eea))) (q (q (w 0x63a06ac00101d6 0x5361e78d1b029a 0x303c27f822f11c9 0x2c0431d84af1646) (w 0x258428886eb07d6 0x2c5c45483050c3e 0x5544fd8dcf0fd6 0x2a2c1ae8153088e)) (q (w 0x1dd45c28b1f029a 0x4040758a33155a 0x276411284eb0c06 0x170c56384870236) (w 0xc4d980d50272 0x6e45dc418f8002 0x167425484af1602 0x121c2c888d7165e)))) (q (q (q (w 0x2d640dccb1f170a 0x4e40018775079e 0x1d1417643878002 0x215436d827311fe) (w 0x1fec40187d310de 0x1034207888f12be 0x238446b824b049a 0x1dd42c88b9b10b2)) (q (w 0x180c160844706ba 0x70c42c42c1955a 0x53c16089d9082e 0xe1c545835d02aa) (w 0xc14b8b85163e 0x407589b309d6 0x38aa06ac18f01aa 0x25428888a91bb2))) (q (q (w 0x183c22389fb09fe 0x62c55686130c2e 0x180c2cc8f01163e 0x2560ee8a8b044a) (w 0x185c4fd83051771 0x3c040248dcf012a 0x180c31b85510b32 0x2a2c1ae860d044a)) (q (w 0x46c4ec8aad03ba 0x26cc06a8af50202 0x2c7c000800309d6 0xd1a024c00116be) (w 0x2563c4860f088e 0x9c5dc40eb963e 0x70e24085e3031f 0x23945b885910b1e))))) (q (q (q (q (w 0x45c28b1f099a 0x454585c3158e 0x2bd44d980030eea 0x3ac275800101aa) (w 0x2ab43db80030092 0x12600084eb01aa 0x22a4715856b1bb1 0x2bd431b8bb901d7)) (q (w 0x80a0eec001163e 0x2f1439784430a9a 0xb0635b86e50ac2 0x17cc2ff89611772) (w 0x2c7c30b89fb03ba 0x43068af51466 0x77430b8b6a83bb 0x4e40008a8b163e))) (q (q (w 0x276430187d683bb 0x4e430681010236 0x3540ee815313f6 0x12400184eb1366) (w 0x184c58f42ed8002 0x220c46f81f307ee 0x12244018851049e 0x884176822916be)) (q (w 0x54c0aa814f13f6 0x1242cd81dd06ba 0xc3ba82970c1a 0x13ac06a89b3155a) (w 0x1d5445a40498002 0x1be464341dd9c56 0x77458b8b1f089a 0x27645af8603095e)))) (q (q (q (w 0x2e344128b010236 0x8a60008a8b1366 0x33042f181dd1775 0x2fec48d89650452) (w 0x209474b85a111d2 0x56c4fd808f04b6 0x2e34545877502be 0x63a047c0011366)) (q (w 0x70c2c8418f8902 0x63c0a641c39982 0x27645638603044a 0x2a2c080811b0b86) (w 0x2dc40e187810002 0x1dd43c085a111ca 0x26cc0478b1f0002 0x954148408f8002))) (q (q (w 0x53637287cb03ba 0x2c042ce84af158d 0x235c3838b2f0b86 0x46c2b0858f0e5e) (w 0x17cc2ff89d912c2 0x1b940a685e30c06 0x1dd43c08bb90d6e 0x4e458f80011466)) (q (w 0x26cc5458b8d011e 0x111c58f408f8002 0x63e1ae878906b2 0x38ac39c87b10f45) (w 0x28cc35b86e501d6 0x8a620681d68387 0x2ee212ac48110b1 0x54c4fd82210386)))))) (q (q (q (q (q (w 0x12404789b3031e 0x13ac00180d515ea 0x8d4184418f8002 0x178c30189d90236) (w 0x63c58f42358eea 0x124047835d046a 0x13ac06a8af50006 0x19ac5c840498002)) (q (w 0x171c30f86c112c2 0x180c51988a91d16 0x2c7c5dc808f843e 0x5cc27585990b0e) (w 0x3d1206ac0010092 0x2c7c0c7c7810c2e 0x45c06a82ed93f6 0x35600080030092))) (q (q (w 0xfc4438833d08e1 0x2e2c44e82cf1656 0x45c3ba882d1062 0x275219ec215082e) (w 0xcf40bf818500e2 0x1dd405284ff10e6 0x184c10a8417022e 0x399c0fe43478c1e)) (q (w 0x4e447080c91082 0x17fc096858f12c2 0x88c52885e30be6 0x161c30683471316) (w 0x5cc55687750b32 0x276410a8417022e 0x1e4c14283c6868f 0x2f143888443070f)))) (q (q (q (w 0x171c7a386c10ad2 0x15ac37587d31e72 0x3a2c454861f12c2 0x2f1422144d79466) (w 0x171c0c886c103fe 0x18942b088410382 0x17fc2c7896111c2 0x161c26b85e30be6)) (q (w 0x135e4ec8a330b32 0x121c36b807b1021 0x322226ec215022e 0x21cc4ea833d00e2) (w 0x85420b80a509fe 0xf1a038c775022e 0x17841028751193e 0x1f3c218837107fa))) (q (q (w 0x1c42052c4430f5e 0x277c79c8349070e 0xcf636086eb0ad2 0xcf44b0861f0149) (w 0x15c43608bc50886 0xfc423840a59466 0xb3c0e280d7067b 0x20cc4078841030a)) (q (w 0x2844708803113e 0x105c08b87750b1e 0x14c403840a1842a 0x2842f185e7014a) (w 0x88c4c584dd158e 0x4fc0a48b1709ae 0xd1c74687eb0272 0x1dd41bb8b85163e))))) (q (q (q (q (w 0x45c0b98aad09d6 0x276410a8003082e 0xbb4024800101aa 0xc02481170002) (w 0xdc40ae80ec814b 0x1e4c22183c70eba 0x40528a8a81af 0x22942668492814b)) (q (w 0x231c6ba8b2f0cee 0x17ac416882b06fe 0x1dd4096817f0b6e 0x2bd408b8173155a) (w 0xe1e4ec8215082e 0x1ebc2b0856b07e9 0x38ac0ee8a11004e 0x2bd41bb8bb90927))) (q (q (w 0x35427584cd963e 0x146e0008003014a 0x7c0ce87fd1069 0x21040c281c50382) (w 0x163c1af88e11066 0x52428d85e3046a 0x184c3078387027e 0x29408b8aad0eea)) (q (w 0x276410a8003082e 0x2e140ec804901aa 0x454584eb163e 0x8c1778f28803f) (w 0x21040c2837f038a 0x163c4708833101e 0x4fc0a484cd0bc6 0xa5c5c2801f1d1a)))) (q (q (q (w 0x45c55684eb0eea 0x8540018417014a 0x12400080d513b2 0xc024811705da) (w 0x14e43f7401f8002 0x21b46388c790b92 0x159c2ad821912c2 0x294431b85c71316)) (q (w 0x1edc2cc85870c1a 0x6c40a58173155a 0x203c5964023843e 0x16841ac846111da) (w 0xd743c481171e5e 0x21f476540a58296 0x3561ae82150612 0x45c3ba82350045))) (q (q (w 0x1e2455089fb06ba 0x3544ec80a50296 0x4275801f0047 0x355a00fc0030092) (w 0x5fc63c882d0fde 0x25649680948093 0x223c0a842ef8296 0x17144ce438791da)) (q (w 0x146e2e289b0899b 0x6b41b2455b9cf2 0x26ac3c58a9f0acf 0x17144cb89b11322) (w 0x3ba42f184a91e3e 0x2dc45fd858b0b46 0x16640a88889111a 0x133408d87810eea))))))) (q (q (q (q (q (q (w 0x2aa2b4c1170ab6 0x1f3c06881cf085e 0x3a2477787af0346 0x264c301821f1152) (w 0x14442e289b11322 0x4e40aa8dcf09fe 0x267c08d81010ad2 0x183c30986170c1a)) (q (w 0x45c275855b099a 0xe1a055c01f0006 0x2ac1fb876302aa 0x184c4cf810b0f02) (w 0x45c2ad84cd0c1e 0x45af801f0006 0x2ae3f58003022e 0x3bbc16887af1375))) (q (q (w 0x3cec37286eb16c2 0x180c4cb83eb0db6 0x198c11787b881a3 0x162c26a8c870a2a) (w 0x22f448d896517de 0x23a45fd888f16e2 0x2c8c60788ed11ca 0x1dd406889ab095e)) (q (w 0x22a44cf81010f6e 0x264c10f89b10c06 0xd640a985c51322 0x1e041ae80ab088e) (w 0x13ac00f855b099a 0x2ae00181170236 0x2ac24084870d61 0x46c4c886030f6e)))) (q (q (q (w 0x13ac00f81170b8a 0x7c2e28b5d0006 0x1992055c003022e 0x29dc4d540d19236) (w 0x2ae3f580aa845f 0xb4659e8de91505 0x136426a85530101 0x201445c881309fe)) (q (w 0x61c18f82c50fee 0x2061ae899f07ee 0x2540aa814f0b36 0xc14b86130c1e) (w 0x2ac3c084eb0f6e 0x198c5f74187933e 0x223c4b288c30fc2 0x23b44728bfb0f4e))) (q (q (w 0x12bc5918c0f0102 0xe1e2e2801e858b 0x7c2ad81870999 0x8541798456830f) (w 0x6040bf807b040e 0x115e2f1817685e7 0x16442c78481185e 0x15a63ba8b8b16e2)) (q (w 0x17cc38380c3087d 0x3a2439b80e713be 0x1ec4bb822306a6 0x135426c855100d2) (w 0xbcc09f859b07ee 0x15a441688b9082a 0x37a40bd8a8913ce 0x13ac00f8b3d05a2))))) (q (q (q (q (w 0x185c30680ab0f02 0x61c265860f0c26 0x8543f742f38006 0x2dc40bf84ef0b22) (w 0x336c47688e51066 0x93a21fc7751dd2 0x216c77587490c76 0x136403a880310a2)) (q (w 0x23744078baf117a 0xfdc2c888e111ae 0x39e4554424f8eea 0x52412744ef82f6) (w 0xbcc257843f027e 0x1e043db8003052e 0x13ac00f84ef0156 0xbbc0c3860f0c26))) (q (q (w 0x1e043db8003030e 0x13ac00f84ef0156 0x105c5e18364830f 0xfdc2548859081a) (w 0xd744cb87b70102 0x121c40288768103 0x1dd442c8e9b0912 0x2e444548eee849f)) (q (w 0x105c4c88603043e 0x17243d3824f081a 0xb43fb88f285e7 0xe142c8858f0bde) (w 0x23944078b710612 0x13b42558c0f11da 0x26ac3c582f30102 0x13ac3db8775052e)))) (q (q (q (w 0x55400f86bf0156 0x1e041ae8359029e 0xc2238b4d1326 0xd640aa814f058a) (w 0x26c4266835d088e 0xc3ba82970ab6 0x13bc05587810f6e 0x61c1c384eb003e)) (q (w 0x2063018364805b 0x2164184840d1386 0x1644470880f1416 0x180c2b342c58eea) (w 0x17ac0ce81c085e7 0x2104162835f1cae 0x1dd40db859111c2 0x105c2ce84ab0952))) (q (q (w 0x61403a8007106e 0x4fc20a882d042a 0x2942b488e50b42 0x27c41e40078996) (w 0x3a400385e7099e 0x25dc11183530aea 0x8540c2806900f6 0x2a7c17989c3082e)) (q (w 0x20b4472859d0952 0x2a2450589e70ad2 0x2cf41688de90f16 0x29426584ef0eea) (w 0x39e44268af2800f 0x6742b48a88833b 0x23945b88591090e 0x63c00384af0b3a)))))) (q (q (q (q (q (w 0x132c0c3802d014a 0x7c27580030eea 0x2d7a016c0ab0f02 0x2dba0c3c02d0002) (w 0x170456242c59bd2 0x292168cb6f1cf2 0xb40c382d105de 0x2ac3c087b70006)) (q (w 0xb6275801f09de 0x2672055c3db1071 0x1f3a0c3c5c5045e 0xb6c13887af0862) (w 0x2e241978063002a 0x32e433a87ab0982 0x196c37886ef0556 0x163c24085e31c92))) (q (q (w 0x1abc3c585990b22 0xb2117c63f1072 0x156c266402d8fd6 0x2dc44878a8685a3) (w 0xa447287a105df 0x18ec24387851dd2 0x2343d08a868053 0x3c72046cb71121e)) (q (w 0x24646678b570df6 0x121c31d8029011a 0xbce08e84af0f0a 0xbcc547884d0835) (w 0xb440c3899f052e 0x30fc38b8b5685e7 0x23fc04688b91232 0x2be21c3c4870c76)))) (q (q (q (w 0xe1e1c38a8f109a 0x1e1425782d105e6 0x216c2894187830e 0x4fc0a488031232) (w 0x18ec014824d011a 0x45c3ba8e63090e 0x2a3a168c4af0f0a 0xa5c27782d1033a)) (q (w 0x185421f419d830e 0xbce08b81450c22 0x1e1425783870339 0xb40c381171042) (w 0x61e00184eb003e 0x1fe20cec14511b1 0x61e00f802d030e 0x27721c3c5c5136d))) (q (q (w 0x2ac582441b8236 0xb41c340ab936e 0x3c478443f803e 0x120443644cf8032) (w 0x8fc23087550cb6 0x1ae461a8f510f9e 0x2be42db88a7081a 0x170456588291166)) (q (w 0xe7c0bd87750c06 0x1e2406a89dd022e 0x61c21f84618296 0x7c2758003005a) (w 0x18ec243808c805b 0x8dc45a8a2e811b 0x1eac00484a4830f 0x8fc13385d117d6))))) (q (q (q (q (w 0x13ae60c85a0887f 0x1dd412384871731 0x274472a89ce89db 0x144e5cb858e89df) (w 0x156e2a1853f0c6d 0x1c342a4854d08b9 0x31943c78a828acf 0x1acc57645a98f3e)) (q (w 0x121c1b745cf8d4e 0x299c6168be286df 0x1dc441346638996 0x357c700466594ce) (w 0x13141958cb88cd7 0x3cc1e146778e1e 0x1d245cf46af8526 0x91c61a44ed89da))) (q (q (w 0x1ac644488a71716 0x45c3ba814b1ea2 0x20cc14d81808df7 0x16dc27588ed186a) (w 0x1dd40a5835d0b42 0x24bc2d044eb822e 0x12a41338cb88e2f 0x604187882a8f57)) (q (w 0x30d4120829b10e2 0x16dc2288453075a 0x52c1ae86fb114e 0xc3e08b87750f02) (w 0x1dd4123848709d9 0x1e0418784ea88a3 0x114e4978ee8861f 0x1e040a286170e2d)))) (q (q (q (w 0xfde23983f689d7 0x296c530826f142d 0x1fc22944ed94d2 0x185c22a83588b6f) (w 0x1f5618b895488ab 0x1dd41ae86b10759 0x1b6c49f46b18296 0x23943e9880f121e)) (q (w 0x397c2d085e311da 0xdfa3ebc7810eea 0x168420688ed101e 0x1f5e12387810fae) (w 0x1fbe1bf8e77127d 0x23fa358c1170d61 0x204e57787f9890e 0x272410c7851d5d))) (q (q (w 0x170453048258e0e 0x20d63838736904f 0x20de26c8b31181d 0xfba41ec7070e5d) (w 0x115241fc9fb1152 0xa34557445582a6 0x11561ae845490a3 0xe8e32b83a30cb5)) (q (w 0x21be24d82610cb5 0x2882030c0610cf1 0x8f450186951d4e 0x2be234ac67f046e) (w 0x1a6c58d48719dae 0x96c2e8487794b2 0x246c174449b8936 0xd74123888b18d6)))))))) (q (q (q (q (q (q (q (w 0x178c3aa8bf885d3 0x1746372838919ea 0x84e03c82131b71 0x243c2c78d63127d) (w 0x22863ba8b8b16e2 0x3a2a452c3250461 0x39a453c60d0bc6 0x15cc2f985ff1c0e)) (q (w 0x1a403c898b14a2 0x9bc35848b382e6 0x15c458446b18f0a 0xa5c34a8a2e9187) (w 0x54478469b8d36 0xc6a46cc019001e 0x21f41bf431b8e12 0x20c446f808491e3))) (q (q (w 0x220c5998b2f1b56 0x1dec1ae8b2d10f6 0x1a5c22840858ece 0x308c2f18cd691e7) (w 0x121c3b88b71121e 0xe7c0bd808491ef 0x12e44124085822e 0x191e323837e904b)) (q (w 0x23b4472880f1aea 0x24b61a9873891ff 0x2fa2497c1390409 0x157441a493f892a) (w 0x28363758738906b 0xa463aa88490521 0x1f0c4b084b906c9 0x28463a68a330f5e)))) (q (q (q (w 0x178c30181390259 0x284422187cf01de 0x285e51986ed0dd6 0x1cbc2ff85f31bb9) (w 0x15c45458a170fa6 0x45c0c789fb0046 0x17045858a7107ca 0x35ca50bc1730ee2)) (q (w 0x170458f4ac38e0e 0x285e5af8a171613 0x22b42c784170ffd 0x1bb407647ff8bc6) (w 0x1ec46e487d31657 0x2cee3e78b318eaa 0x5cc08b83dd0ffe 0x91c5af8a61142a))) (q (q (w 0x2b1c530878b18ca 0x2b1a50bc771142e 0x2bd259ec6a70d52 0x2cf450b8b4d8b82) (w 0x183414f834696d7 0x2c7c5c28efb0b3a 0x1204247848d0bc6 0x6742c8858f13f6)) (q (w 0x220c597883111be 0x5cc08b837f10f6 0x19843db85990b0e 0x2ab45858771167a) (w 0x170c4d9429f848e 0x2dd61a58cae96e7 0x1704538829f16e5 0xa7e5b58b4d081a))))) (q (q (q (q (w 0x7fc05d861f001d 0x330c09c822301d2 0x1bac391872100d2 0x8543e5818502fe) (w 0x3b44e487b107fa 0x28543848707035a 0x35c0b484c48177 0x87c14488a9013a)) (q (w 0xa342674723835a 0x3a2406b88a90c3e 0x330c09c86eb0446 0x1ec40c2817f0f96) (w 0x1c8c4e48431042a 0x2ee50a84430176 0x8542ba8bd50309 0x10bc17d89c90e72))) (q (q (w 0x27ac41880bb0dda 0x1ffc1bf818f1106 0x16641e989a3022e 0x1034530877518ca) (w 0x2ec5ad83dc8177 0x31941238a171596 0xa7c5638a61157a 0x1c1c74740bb967a)) (q (w 0x133e1908730853f 0x3b250bc70902ba 0x170456542338466 0x2d363758d72967b) (w 0x1cda5b5c5c507b9 0x110c1e3832b0642 0x249c4644b7981da 0xd844078911188e)))) (q (q (q (w 0x163c28988e111ba 0x18ec5cf848d091e 0x1a1408b8775048e 0xd841af8f188a27) (w 0xc2c4078939074a 0x192c0768915121a 0x1b6c37687a10f62 0x1f4c3e78415091e)) (q (w 0x18ec3ff88a1173e 0x2af455f82470d0a 0x17045608a151522 0x1dd43c08b5f022e) (w 0x3d7a3ffcb3d0176 0x26ac464c44705d2 0x232453d4939933a 0x1e7a464cabd157e))) (q (q (w 0x1ffc4134a7b96d6 0x13f634284fc8fff 0x13f25bdc5c1157d 0x200444086db1222) (w 0x2dfe3ba824706fe 0x133a5cac70b0e5d 0x10ec43f44cf8656 0x1f5c09c8179078e)) (q (w 0x99c21881b10676 0x3c8c15382a105ca 0x200c47c89271b8e 0xd7c2898c471b1a) (w 0x31ac488841506c2 0x11cc2478e9b165e 0x1ec443d88811716 0xdfc5cf87590f42)))))) (q (q (q (q (q (w 0x91c342863b16fe 0x1e043ba840d0f6e 0x2d7c5bd8b63022e 0x2ec3898b3d0f1e) (w 0x170c49c41798ffe 0x2a0c22386fb0faf 0x1bee4b8817b15f6 0x1bec5bf81170fad)) (q (w 0x170c4d446fb92e2 0x2bb45778a810d62 0x1af453d874d0df6 0x5ec4b88b3d1192) (w 0x1ffc20680bb02f2 0x1bee58f8179904e 0x200c5c38dc71691 0xe94629840f06c2))) (q (q (w 0x13f448a880f06fe 0x144c2f187d30db6 0x1dd45cf848f0f6e 0x91c47282510c76) (w 0x2dcc34288a110c2 0x2b1c5568b0b0e26 0x144e08b8b7284a3 0x394a128cac704a2)) (q (w 0x362417282a10886 0x4e44ea89271e46 0x3a2a3ebc685048e 0x392c0bf860d040e) (w 0x63c1f289fb0fae 0x1edc2cc858702e6 0x123c5198aad0e26 0x1a1431d8b9f091a)))) (q (q (q (w 0x29c43ba824709fa 0x237c2c785e316e6 0x2cbc63589111062 0xdfc43d88811106) (w 0x10341238775158e 0x2c0474b86fb04a2 0x5e45388af50176 0x5e45638a710a26)) (q (w 0x2a2c3588b5e84a3 0x2ab45388b0104a2 0x2ee05d81791616 0x13940bcc2f90e71) (w 0x3924128cee30cb2 0x392471d86b30c7e 0x33d2272c6b30c7e 0x1b943a6874f1dce))) (q (q (w 0x94432b45138d66 0x7f466142518d66 0xc2c388854d0272 0x1cbc0bf81850322) (w 0x105c10a81c10faa 0x22b44f586310c56 0x2bf42e08ac11522 0x203c4208b5f033a)) (q (w 0x178c2c788e11066 0x161c3728d9509ca 0x1bee05d87750d66 0x1cbc67a870b0359) (w 0x3cd4128855d0eaa 0x45c27b89a3132e 0x365437283d30df6 0x2ec35985131c8e))))) (q (q (q (q (w 0x2ec359851314f6 0x5e432c455d904e 0x1d546ef81799dc6 0x1b943e987cd0bf2) (w 0xbe432c46fb8d6a 0x2d6c1f247d79dc6 0xbec21883f91ca2 0x18fc7158cf50c06)) (q (w 0x1f5c3a787550eba 0x230c2b8872f064a 0x157456386b50dca 0x2e544b047ff8176) (w 0x38ac30485f91bbe 0x10bc0d68ee30eaa 0x1ad451986e50df6 0x276406a8b5e8bf3))) (q (q (w 0x2ec3ff8a8b0bf2 0x2ee2ae8a71158e 0x29542aec5c11489 0x23cc57c40bb8176) (w 0x1b6c254872c8bf3 0x45c1c346098aa2 0x13622fcc5f90df7 0x306c1a584af17aa)) (q (w 0x1c2c48987371356 0x3b432785611b92 0x1ec436d86ed1dde 0x2e443e987550f5e) (w 0x13dc4cb86031376 0x1a5c3c784cb0b8a 0x17144d5472d890e 0x167430b804a8fff)))) (q (q (q (w 0x23445c88e50742 0x1a9c3ff84af0052 0x91c24381170e5a 0xe7c3ba869708a2) (w 0x256c2ce40298f02 0x20cc5978415119e 0x1e0447088d716e2 0x1ec46e480ec8097)) (q (w 0x85449a408d8eaa 0x178c1a0858f0e5b 0x2de409c84528683 0x1d64510808d15da) (w 0xa1c66c487f8f62 0x21fc39483330d4e 0x189438580cf0a9e 0x23bc07684430ac2))) (q (q (w 0x1ebc3d886ed0dd6 0x27c41a087cf0fa6 0x26a4380818f00fe 0x17e40148a210b8a) (w 0x264a014c78f0eea 0x27439184a91d7a 0x1e042cc82890e12 0x10bc4cb81ad0c06)) (q (w 0x1f428a85588e53 0x21fe26c84d5032a 0x1ca43ff84af02c2 0x1c4c3db85c509ee) (w 0x1e0424386970996 0x21fc5f14161870e 0x58435387ff095e 0xe846e788d511f2))))))) (q (q (q (q (q (q (w 0x46c45c88e5133e 0x1144243894f022e 0x1dd438987b70d2e 0xc2c0d64161881a) (w 0xe9410a8955139e 0x20cc4078415030a 0x2bbc20688e116e2 0x1c8a394ca9d1442)) (q (w 0x1c8e0d6842f0e12 0x168c2ce81490a79 0xd8429ec1b70f02 0x20ac5c58b2f0706) (w 0x8542f38185105a 0x15ac756487f8eea 0x172447786eb13be 0x114c4ea88f90bde))) (q (q (w 0x1edc2cc872315da 0x28840d68a9d0996 0x22864e7821f1152 0x1bac79c879d0781) (w 0x23e42f785c911de 0x173c229813913aa 0x87c22d88a91142 0x122443f89cf035a)) (q (w 0x1ca42c785910a32 0x63c03f89f10682 0x2be44d487010f02 0x2bbc5108a9d0b8a) (w 0x1e3c014840d02c2 0x24e2014c7750f6e 0x1e042e283dd18ca 0x1a5c2288117070e)))) (q (q (q (w 0x1a9c2e2893882c3 0xa41c3878102c2 0x2ec34b8451022e 0x2be41878b6082c3) (w 0x5ec0b08aef1502 0x2702014c0bb0052 0x2c440c24161842a 0x2384254883306ca)) (q (w 0x30b45038cc91a2a 0x1a9c53387710996 0x180c59889ba8683 0x281c3538341184a) (w 0xd062e2899b0f1e 0x18ec2f18bab19a1 0xd045348a930cc6 0x1a5c3b884cb185a))) (q (q (w 0x17144cd807f14ce 0x18c441e80da8683 0x5840c243658f92 0x23844f288330e46) (w 0x132c2cc8cc909d6 0x5865338771140e 0x51410784a91651 0x1c244f2809d0c2e)) (q (w 0x30940d687230512 0x1664353836502c2 0x17144cd8a070996 0x184c20e851e82c3) (w 0x191468a8cd10292 0x2a4c1a686630c76 0x1e041a0816114d2 0x17144cd807f14ea))))) (q (q (q (q (w 0x1dc42658c2d14ba 0x32d20b0ca670d2e 0x360c324434196d6 0x53c2f5890f0fee) (w 0x1de4786891902aa 0x90c1248665199e 0x198c010863b04de 0x296c1a08a6909da)) (q (w 0x30b43b8869702c2 0xa45358a5d14ce 0x2ec26587130f6e 0x19646ae89948043) (w 0x1b9467a87550cae 0x153407040298d66 0x129401d8037001e 0xbec1aa823f0cbe))) (q (q (w 0x3d1c39787391002 0x180c318863309ee 0x1b941e985ff0be6 0x1f1c28986b30f3e) (w 0x1dd46ca85870052 0x144c359879f16d6 0x80a1a6c4cb02c3 0xbec09c89e50886)) (q (w 0x1ce422984eb0a9a 0x1fc53a84f70e5e 0x36c31886330c56 0xe7c1e98bcd0c06) (w 0x29a45b58a070f3e 0x1e7c2728029069a 0x1b943598d950a26 0x2ec26585870042)))) (q (q (q (w 0x110c0648c928043 0x854608897302fe 0x10f44df870709ba 0x180c31886330c56) (w 0x45c50185ff0be6 0x11c418987e081b7 0x88c74483f10c1a 0x9344b9880312a6)) (q (w 0x137410a874706c2 0x10344df885906fe 0x166406d8b3b0e46 0x29045018a4f0996) (w 0xb3c46b895f113e 0x1e0420a89e3101e 0x2384419819d14b2 0x1dd408b859116e2))) (q (q (w 0x1a0c16840db890e 0x293435380da85a3 0x1e3c2e2899905a2 0x266206dca41073e) (w 0x28fc41482d18b8a 0x29045278a3d01b6 0x36c0b08a4a81b7 0x2ec2658021147a)) (q (w 0x27430b837a8043 0x2c7c5c289fb11ca 0x1c8c4a782890e12 0x28cc2cc840d035a) (w 0x180c5198b3b0c06 0xa2433e40db8f26 0x18dc4b080ed0a86 0x1c7c3aa87af0f62)))))) (q (q (q (q (q (w 0x1f4c3e786ed0e4e 0x1e4c3018a331722 0x1674255870282c3 0xfc43d4860d0fc2) (w 0x262c19f8dc71d12 0xb3413d807d1802 0x373c401893110b6 0x22e447289630742)) (q (w 0xc2c58f8b8510c2 0x1c4c20681ad129e 0x1a5c5198aad1616 0x42c08e8487048e) (w 0x46c4ec82250c06 0xe7c47981171366 0x1a5c26580db02c2 0x46c4ec8225090e))) (q (q (w 0x198447981171366 0x1c0c22387e081b7 0x1d1458f833b032a 0x302c61188f91262) (w 0xe8448888df1b9e 0x22e44b188811106 0x6b44a783810616 0x28cc55687b7081a)) (q (w 0x121c12386970eea 0x1984479811b13b2 0x25ec41f410b86ba 0x1b6c4a68915111e) (w 0x42c5c887d303a2 0x36c5458f0106ba 0x121c34b87130b32 0x276411286030202)))) (q (q (q (w 0x23cc08b89b30236 0x167474084d481b7 0x24344898b2f1836 0x2c0474b84af1ba6) (w 0x2764301822501b6 0x23cc08b811b1366 0x3aba06dc697090e 0xe8458089550dfe)) (q (w 0x1964240867f0d42 0xc5c1bf823f0cba 0x23744078baf117a 0x105c2c788e111ae) (w 0x2e143a489d90236 0x178c11a8603163e 0x2c2c67a83890eaa 0x2bd43728775155a))) (q (q (w 0x184c3dc410b81b6 0x237c2ce858f03e6 0x5dc43d8883165e 0x1dd43db84810906) (w 0x1bc4078440823b 0x4742c88d1511c2 0x14bc4b0411d8eea 0xe45a080eb1152)) (q (w 0x1b946a282630016 0x3ae3018e2b0f5e 0x183430b830513f5 0x12bc774859d0272) (w 0x23e40ca855882c3 0x373c03e851511aa 0x162c1d084d909aa 0x23944748b71117a))))) (q (q (q (q (w 0x894075848102c2 0x47408081171366 0x19fc3508b01095e 0x2c7c5c287551dc6) (w 0x10bc0d68e2b0616 0x1c4c3db81b10c06 0x1dd45198aad1616 0x103406d8af50dca)) (q (w 0x845388a550216 0x1a8472240eb8176 0x1a3425786d2823b 0x9145d7811d1602) (w 0x200446b823f0482 0x163c3a4836106be 0x2c2c2f182350f8e 0x2bd43728775155a))) (q (q (w 0x2e1a0b0c10b01b6 0xd7c3348d1500ee 0x12bc48c874906c2 0x2c0433f8d7510b2) (w 0x351408e86590902 0x1ec421882e505fe 0x2c2c0b08e2b0eaa 0x2bd43728775155a)) (q (w 0x46c085840d01b6 0x3ac5c28a7113b2 0x8605d802114aa 0x103436d8d4b0701) (w 0x36e6d8864a8177 0x2cf4075c5c10dc5 0x1fac579410b8042 0x9ee22180ee82c3)))) (q (q (q (w 0xb3603c82191b71 0x8ca172c7b11189 0x8ce3e886f10886 0xc4e3e587551dc5) (w 0x1ae0a4806b0e2d 0x1dd41b0813f0f7d 0xcee004866a862f 0x35cc076870d0461)) (q (w 0x1ebc3d886ef0de2 0x6b451d87cf0fa6 0x1c721a6ca3b0c06 0x1bdc36d84a91176) (w 0xa241188ee31972 0xd7e31f86a305a6 0x20b411f8c390dad 0x1a7410a81851b72))) (q (q (w 0x39a1bdc07f068a 0x3d644c78381844e 0x1c3419885510aaa 0x8c4452835f1972) (w 0xdec4ee834d0512 0x31944db83dd00fe 0x2be4351863f0b8a 0x1a74265859911e6)) (q (w 0xcc658d86fb068a 0x6b43e782e50fa5 0x25542078b8685cb 0x1fc0358c7f119e) (w 0xe944338833068a 0x164424488ed101e 0x1e142ce88e516e2 0x2ad41c38775095e))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc189434d9626 0x31c067879d0aee 0x110c1018d170c6e 0x2a3c4ff8139043e) (w 0x1fc35882f308a6 0x2c4c55a84cb0f6e 0xc2c1a6860d05a6 0x28ec2fc860305ca)) (q (w 0xe1c58d8331160a 0x20b45c587d485e7 0x30740c2814904d6 0xd1403f821508a6) (w 0xbcc4ee8387082e 0x2c145898ab50eea 0x9ae37d8b1b0662 0x2962179c3f90861))) (q (q (w 0x18c138426b84d6 0x1bbc3868cb90cee 0xc4c22182310512 0xc3c16989f91512) (w 0x26c417286a3031e 0x28bc5838aa915e6 0x21e2138c6030b32 0x12941d1430f8512)) (q (w 0x1fac13843138012 0x1714479826b0996 0x35d443f858e84e3 0x8540c2882d16e2) (w 0x275c4d8841700fe 0x1fac3ba8b071552 0x6cc63143318b8a 0x9c419841b38de2)))) (q (q (q (w 0x23cc0b0427184d6 0x183c5978d1c82c3 0x163c22085ef10f6 0x1ff402585d511ea) (w 0x4fc24184891006 0xc2c2298d150292 0xb9434684af00fe 0x2c1c5548aff1362)) (q (w 0x5843ba87b7145e 0x171430187eb0362 0x5861ae83088097 0x9ac138804b0661) (w 0x9c63f584f08097 0x385c2e2804b04d6 0x1d24177404b84d6 0x121c2d0835911ca))) (q (q (w 0x12c53a426b8f12 0xb92177c10b0042 0x1fac17742e58c06 0x84085804b14de) (w 0x2c5c3f58b1f0097 0xc3a085c04b0042 0x17742c242ef8f26 0x2fdc20580fd81fa)) (q (w 0xec6b5430f86e2 0x2e629680b88663 0x3d321a6c36b144d 0xf24012435986d6) (w 0xd7e3548824804b 0x5921bdc7690ef9 0x1e0c0a841658f12 0x61e11e818682a3))))) (q (q (q (q (w 0xa7a1e9c7931b91 0x1e1475c429f8d52 0x10563c38f5e881f 0xb72220c77111d5) (w 0x1e243b142dd8ee2 0x22e1ea808a88a3 0x3c21eacdf71445 0x1dc41f440f18cda)) (q (w 0x137623a88b087d3 0xce20dbc475036d 0x1e242c443398ede 0x11d623a84b489cb) (w 0x9d225ac1431541 0x1dfc591427582aa 0x13b63598e6889d7 0xb9a22ac78108a9))) (q (q (w 0x1e1472c45138cda 0x14b63b88b9e8a3f 0x208a0ccc10f0331 0x1dc453645558cda) (w 0xace35582b28b13 0x3322eec785188d 0x1e145eb40cd8a12 0x17e62168b7c8bdf)) (q (w 0x13a4273827f0de5 0xdb40768529094e 0x2418182651bee 0x1d7c2cb86551cfa) (w 0x181c1cb87590fa2 0x9fe2168133073a 0x103a15bce25056d 0x874043436d8d06)))) (q (q (q (w 0xb8624382e0810f 0x8ca066c12b0199 0x5a422f412b835a 0xb4c1468a010786) (w 0x1e2c6628de7120a 0x10b42fc8c0706d6 0x332c7264233879a 0x301c2fc8233120a)) (q (w 0x8ce1b583cd0f16 0xe7610a807f1b71 0x2c6c4ee8345070e 0x30f41e68c31047e) (w 0x227c1058470881f 0x287c21d88e113fe 0x1dc417183bf0b22 0x28ec4ee8d8b1536))) (q (q (w 0x10341b5866115f2 0x1e2c2078b1b068a 0x132c11983cd196a 0x103e35184068467) (w 0x12c59e8a590466 0x13a603f8ebe8467 0x16444708833070e 0x132c57c8a9b0ee2)) (q (w 0x31fa2fcca8f167a 0x363c0148b1b068a 0x12a465c867304ce 0x20bc5978c6b1a5e) (w 0x132c3c584e91056 0x17e41c3863f0d46 0x296459e8587151e 0xf02119c04b0466)))))) (q (q (q (q (q (w 0x97c09b844301e6 0xf346188c4d072e 0x238a2fcc36b0f1e 0xa6c72746458272) (w 0x32f47328d1511ae 0x132c57c8a9b0ee2 0x17e2325c68d095e 0x238c4ff82e305ca)) (q (w 0x1fc2298139028a 0x1e3c1e68a3b136e 0x296459e864b0b8a 0x8cc0258587160a) (w 0x1fc0a584528c97 0x391c3a784ec8cab 0x2cf432a838689db 0x198e5828a59151e))) (q (q (w 0x198a332cb831979 0x326a119c2330c96 0x4dc46c897d0192 0x17fc45686330426) (w 0x8fc31586030be6 0x30c462683971ab2 0x27ac1a28a1f05c6 0x19fc3568a15158a)) (q (w 0xf3465a836b080e 0x161c0c7840f02e6 0x84e025823316be 0x103e21686031ab1) (w 0x4dc16980110d5d 0xf3462683971bce 0x343a325c36b0f1e 0x3a344158baf0fb2)))) (q (q (q (w 0xefc09c826702fe 0x10ac171844311c6 0x103c4e482150c96 0x285455e89eb0d0a) (w 0xdac3c085870b82 0x5cc1e6878f16f6 0x19443e94663831e 0x19b621686031862)) (q (w 0xf343318e4701d5 0x12c1098b5f0f1e 0x13d467a40eb8466 0x172c3dc42138dca) (w 0x19de3f58afe8cc7 0x24846fa88a911b1 0x272445686e3043e 0x1372356c18f13d6))) (q (q (w 0x31e4137826d0a32 0x2ccc39d83a71276 0x3cbc29c882b0c1e 0x1ab410a8e99167e) (w 0x111c0a585c11582 0x8cc0758b5f16de 0x214a075c55d0096 0x121c3b882e30c8a)) (q (w 0x101c3c785cf144a 0xb8a136c3cd196a 0x4e447183c30472 0x103c325826d08a6) (w 0x1e3c1b58cb509da 0x5cc2658587079a 0x270c216808084db 0x12a44198185042a))))) (q (q (q (q (w 0x1dc465e8d1511c2 0x132c5408c2f0d2e 0x472040ca0b00fe 0x13763728029071a) (w 0x1e2c65a86a70102 0x3452040c4cb0b0e 0x132c5408c2f0ee2 0x12047528d548a33)) (q (w 0x196432f82150eaa 0x1acc54a838d1386 0x146427686e50052 0x20454184af0d1a) (w 0x1fc265858704da 0x9b63968cbc8103 0x103c3f58af313ae 0x101c1e6807f0d46))) (q (q (w 0x2db42fc45198102 0x2bfc51789f908a6 0x1fac3c783cd02e6 0x101c28c86c70cda) (w 0x1fc2658587079a 0x2046898081031e 0x2bbc65c8afa8103 0x99c2c884a9036e)) (q (w 0xe9c0b2873b1a5e 0x2dc45998b2f197a 0x1c5c416882b0c1e 0x111c0a584e90caa) (w 0x2063c0807f0102 0x1466732829b0cc9 0x1dc428c84af1a29 0x32d44d487ff090e)))) (q (q (q (w 0x1466265858709da 0xefc09c8267198d 0x10ac171844311c6 0x19fc28c8b4e8abb) (w 0xddc5e685c5080e 0x133604084cd0102 0x110429682690921 0x1d1c3a287a9179e)) (q (w 0x1b6c7b88bd48923 0x18e413387f9054a 0x12a437b8673013a 0x132c3c08c0f0fc2) (w 0x2cbc47088670d2e 0x146665e88d712be 0x193c3a4829b179d 0x201427f85170ff2))) (q (q (w 0x121c68a84d500ee 0x238444787710d2e 0x32f446e8911117a 0x1b6c17187cc8b9f) (w 0x19e43fc87090eaa 0xeac1338749013a 0x173c254859b074e 0x1a5c3c0860f0c26)) (q (w 0x111c470888f02ca 0x32f446b8b2f08a2 0x1cdc2ba89688c8b 0x146437b83350686) (w 0x114424886450fc2 0x2cbc4af891102ca 0x238446b88dd111e 0x1e042438697197a))))))) (q (q (q (q (q (q (w 0x26b44cb8447133e 0x1466353878b0b8a 0x171428c84dd1351 0x14662658587196a) (w 0x26a4322c26f0cc9 0x133428c85c51356 0x202448c46558102 0x120471586690bc6)) (q (w 0x12bc34687550c72 0x26ac32c865f04de 0x1b9401483d9071a 0x146432a84ed0d66) (w 0x20426587810b0e 0x17145a744cd899a 0x2bfa040c4cd0102 0x385a266c69d0d1a))) (q (q (w 0x20451f83cd196a 0x10ac22183be8a33 0x103c332864b04ce 0xf3450185871496) (w 0x1714526836b0f1e 0x17e42ae8a528cab 0x278c32a84ed0cda 0x17143cf8999031e)) (q (w 0x1e3c1b58519149a 0x132c2c38a3f079a 0x10f228cc0811406 0x37d430189211152) (w 0x21b449d8207137e 0x292a21ec4870ee2 0x63c4f1843d09ba 0x161c65a83d91332)))) (q (q (q (w 0x385c28c80810996 0x1fac72143d98102 0x180c65e87d31496 0x23944df8b71085a) (w 0x14646388d2f042a 0x2041ec8a4d095e 0x8cc075808105a2 0x2b0401640818096)) (q (w 0x2c4c2308a7481d7 0x19fc36180ea8467 0x1f4c3d88b2a81d7 0x3b20d6c1ad0f9e) (w 0x4ac3aa87b11092 0x20407582c48257 0x1b44367874a858b 0x2947a88095111e))) (q (q (w 0x111c3c0835d0eea 0x2560a5839f02f6 0xb145af87b7104e 0x37a44ce40a5967a) (w 0x31e429c805285a3 0x85449d8e991e5e 0x1d343b88bbd1392 0x2b045d3832716c6)) (q (w 0x161c3db814b0b82 0x5ec3c480eb052e 0x2cf45af8447073e 0x14e04080a5058a) (w 0xb436586cf1025 0x3cac426867f014b 0x370c01640eb951e 0x244469784d1058b))))) (q (q (q (q (w 0x214c46b88dd165e 0x52c2438771197a 0x3ae11980ea87b3 0xb2119c68f0059) (w 0x3ac58980ab0d06 0x26da21ec08100a6 0x1a1c055446187b6 0x118457c84ed1636)) (q (w 0x3ac2658587005a 0x2c4c21e808100a6 0x86403d81848157 0x17cc38384f281d7) (w 0xd4c74489df0e6e 0x3ac4bb82230aea 0x2a244f380070c1a 0xf440c78a5b1506))) (q (q (w 0xb434786830f02 0x16a465e88e11066 0x1ce2003c02d0d06 0x24b221ecb0d0692) (w 0x3ac4bb84618aea 0x132c2b486e5105a 0xf4452d8a811a26 0x13b454444d1800e)) (q (w 0x37a42d48a810d0e 0x161c016800709a2 0x37a454240078996 0x1ae40524007800e) (w 0xfac24940a58cfe 0x16421b2ca0706ca 0x23b4269888f0e76 0x114e0a58ee908a6)))) (q (q (q (w 0x2d4453783650051 0x29a43f58a670f6e 0xc5338b1508a6 0x2541ec844714d6) (w 0x132c2c387b7000e 0x1a0c2d44007814a 0x17141684095814a 0x29ba168c007014a)) (q (w 0x26c21b2ca69196a 0x180c0d644538d0e 0xc2478b89910616 0x11441ae831f029e) (w 0x266c4cb815117de 0x26c4447880f165e 0x1a3c47088d70b8a 0x267c14b8cbd0d06))) (q (q (w 0x95218fc2d1000e 0x1b940148e49081a 0x10fc1c242558b0e 0x2384447880f17de) (w 0x18fc4c98255045e 0x26ac1ae877508aa 0x161c2e2899b1352 0x178c2c7422f8b32)) (q (w 0x220c24088df004e 0xa4206838310b2 0x26a44d8835d0eea 0x1a1c26585871336) (w 0x26b4016831f045e 0x2ac00382d10b8a 0x20402980a50996 0x1a0c1ec89aa800f)))))) (q (q (q (q (q (w 0x237448882c5012a 0x2562438771197a 0x26a457686dd139d 0x1d345de80951502) (w 0x2e9c20385c51072 0x29400383d7064e 0x161c04080530996 0x126c1a38af4800f)) (q (w 0x4e42e982151d1a 0x27ec04780d713b2 0x161c5c28b1f031e 0x15c45e28a330b32) (w 0x2a2c142801f0cfe 0x1c4d98b0b0046 0x2842f3807080a7 0x12cc26b82231316))) (q (q (w 0x167409c813f0292 0x2ab41a388ff1d1a 0x8c545801f0eea 0x85474b8b011616) (w 0x27ec04789d9082e 0x161c2cc810b031e 0x1c60038a711366 0x15246f183fd0409)) (q (w 0x1e8c4b085d30a9a 0x17cc2ff84270e5e 0x2bd424986e51186 0x27ec047844300e2) (w 0x28cc2cc8587031e 0x7c33f8571178a 0x42c58580231516 0x2c7c0038a711366)))) (q (q (q (w 0x1c538810b00a6 0x14e0038b1f1772 0x1c63a68759078d 0xfba040c61f1125) (w 0x20410181ff019e 0x116c0388f0f0dde 0x180c10f812b04fa 0x28cc206841713b2)) (q (w 0x3a3409c80d6812b 0xd1c2ba8719042a 0x3ac047898b13b2 0x2c0458b8833050a) (w 0x32f4341868f11c2 0x19fc51985990b0e 0x2e1458589b3003e 0x14f2050c007163e))) (q (q (w 0x21641c187a718d2 0xf1c18b835b049e 0x110c0228169012a 0x18fc2a28849098a) (w 0x1e4c1428eed1e42 0x28cc55685990cc2 0x2c2c00f867f0eea 0x2bd458f8b85158e)) (q (w 0x3ac4c54045800e 0x238416088330446 0x163c04089610272 0x178c2f985ff025a) (w 0x1a1c58b808f0926 0x28457a80451602 0x1dd451985990b0e 0x26cc085801f14e2))))) (q (q (q (q (w 0x1c0298ac71616 0x1c5858022808b 0x2a2c02282ec8047 0x1c53889b30046) (w 0x2c040ac8b168047 0xf3c33f86830d1e 0x18fc424827a808b 0x204160896080a7)) (q (w 0x2c5c71585f30bfe 0xa440298b010d0e 0x170c563804515ea 0x28cc1e7815f0442) (w 0x42c00f867f0046 0x8a022c0071616 0x2dc0e940538b86 0xc1474481a30252))) (q (q (w 0x4e404089610dda 0x27640a88b910fa6 0x103420b888f1152 0x1a3c42c88e1162e) (w 0x14c5638487197a 0x884585810b003e 0x2a2c1ae82350046 0x2c7c0038a71008a)) (q (w 0x70c5dd4053800e 0xd7411a805315ea 0x88453880451516 0x116003810b0046) (w 0x6e446b81391c81 0x2d64029cb85197a 0x29c43ba8a8b171a 0x2c7c30b810b0046)))) (q (q (q (w 0x23e003804513f6 0x3bb4159854513ed 0x120401340959e42 0x2dc42c785910bc6) (w 0x2545808d1d11ca 0x28cc2cc85c3158e 0x2e3454586170eea 0x23c57a810b0046)) (q (w 0x1144fd8b1f08aa 0x2c7c5dc800714e2 0xc3c0764023800e 0x1a64171808d0886) (w 0xdac31f879305de 0x23e58086a1008b 0x2a8a029c77100a5 0x157c1aa40958f6e))) (q (q (w 0x1c1c25c88351822 0x17fc2f9862b12c2 0x1e4c17782e31676 0x2862b8836b1466) (w 0x235c4198d9b1b0d 0x1c942af40a591c2 0x17cc31589611166 0x262c11184e30bfe)) (q (w 0xb8c18e40ab80f2 0xcc42c48e030db6 0x284c11187190902 0x1a403c84a91316) (w 0x20cc59781850b3a 0x28cc2c788e111ae 0x2544d987710ae2 0x16642c380070046)))))))) (q (q (q (w 0x23a437e80d0816f 0x20142f7847509fe 0x179c0528591091e 0x1a1405b80a58bd6) (w 0x2c2c0508b010c76 0x1dc45458377155a 0x4fc09c8a5500d6 0x2544ec8b851d1a)) (q (w 0x26cc58f818f13f6 0x1c2cc85870046 0x1f4c04f8e60816f 0x294404086eb0a5e) (w 0x1e4055898b0446 0x23844198841030a 0x26cc2b885870b1e 0x2c0431d80a509ce))) (q (w 0x2c2c05b867f0d52 0x1ac3b88377155a 0x2e14746813f14aa 0x63c4fd809513b2) (w 0x161c01189b3163e 0x35c0070b32 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,6235476935654773530676),(2,1085497268072390852),(3,9335173963580785205268),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,959366236432547868),(14,7010591510957722427527),(15,9150346227178059522133),(16,76473450232009123261243477),(17,9334863215206496641044),(18,1040432131384615062),(19,9335137994716076343465),(20,76473745654667421163258044),(21,5131917626676062516850938336239766),(22,761166618121920597),(23,130868728892618215167950853),(24,515044718053547161499015979150),(34,2821372338368133293505274250987212584219041942),(35,262471398990104467994314973190),(36,1382804110941246521710108672147125869486456852),(37,76473745379914302614069333),(39,8892235968219517862033),(41,337590683941573426293779798377927407116308),(48,74357498236005667501695111),(51,59847953106111429574983815),(53,23112682153706265209753725222589964420380925100052),(56,1130507972356915350),(64,1117015316825890936),(65,381156298650798744966108714729210493714452),(66,299607786779855383458530787353),(67,6383334645262242160775),(69,9335137994713458876569),(70,5132071149981424160061995609325730),(71,23112760260769775395489935915096197042258735726694),(73,337600155441529705794292404184910614462584),(74,42041866001031454383985438569025175672),(75,1551071085004101580635095741027002251555809566336368541718),(77,900812294652559497),(78,1071984270166769830),(80,2821381867769808862397715312471030497138622584),(85,23112760260770440151469656124201531871282455584777),(92,130302598054029),(93,4807399052462981910728430068318244),(95,20771540451175995845739499869350428694),(98,4422080338314117699579800034803847),(102,5030587289651646581056078001381496),(106,3210116305033915244569),(107,4888635188480499354405059534512278),(108,5516966455386337729319392757530632),(109,7221164292125853889125814194946084),(114,41209739403940330047301662660924973111),(117,1261048029516038161),(118,102266259734690),(119,8523251547150365327510),(120,74355727132377067642077332),(125,100067639189659),(126,117661972979867),(127,968373436358566035),(133,9334863241596990316629),(142,1085497268072390820),(143,31435797993686594593783844),(146,959367336615452819),(166,5132046386041928739644056500715670),(168,1396185707164639254),(171,55315034729916427400101942),(173,9150409303414520447096),(174,74357830281905344559308966),(176,1387155418165714973),(178,1396163717401862163),(186,1520415930684005670726268784410521825160364840128027746344),(187,762647537650246963435265237012),(188,596758434119231254397359390888),(189,1491011),(195,1139536611148849264),(196,1139547059999326328),(199,572004983512440852),(202,1567320846287626268),(204,299616552193145460409961259033),(205,12706374328357893778007438420181111767387959281894017637335160),(206,1261055726500126740),(210,8191196642473344655502),(211,626470505813427430125217325218),(214,9335137989765186732189),(215,544759510679549850211432243333),(217,9335097462319832858797),(218,160630060596891669320068071977207424327702),(219,262470492369558262365773406226),(221,5131994375935777747448446611333268),(223,6715317487940734992405),(225,5132063720829588397327008784441464),(237,6789194545579406163977),(238,9335137994716076122276),(244,67405731857672160349945996),(245,62871189992352237745176712),(246,67405731727066671241920652),(249,12544308439912179998740),(254,8191070525740255682702),(262,851279847053607069),(265,626473226634503937973179326645),(269,462803294968573464477046692382896591904774),(276,8117288054694178029629),(278,76171182117838041390874820),(280,8781695141208258961583),(281,51081285320315832667643977),(296,616566986052645809671420412072),(302,828761848849604741),(305,810742502202318980),(306,1026915284316102788),(309,344407295808478694726639594856342677282838),(310,30528513220540634679640072),(312,8855247886884918698005),(313,1396172513025081391),(314,3837386685926122905607),(315,10846928735012546469894),(316,10847144907794660253702),(319,1139527816062607517),(327,819750800968704134),(329,1035923583082487942),(330,810742502202318997),(334,1010191111911895880212456988738),(335,9076883578784056991945),(343,55616823422433217687486599),(345,4888632707463113293633383715586198),(347,139102516584605),(348,614091104682586759840805126264),(355,98967322140813),(356,1107989974287311011),(357,105015844151461),(358,31433842382078812268691473),(359,1387164214124453908),(363,15385039467770274029593),(366,12544348975607361216585),(368,31133566511758590756855849),(369,1139514621721690274),(370,1139536611484385437),(371,74355727132377067843403924),(372,11474338740137988890665),(373,5131994375935408803559223275454609),(375,8523220018653901873302),(376,307042983687519092713074475045),(377,860291444757594268),(379,6678405983748827086872),(382,9335043396581027332258),(386,41210956479758746342149601519912255608),(388,1387155418031472669),(391,5071174397523272421231499501068471),(393,42041541452770861791971978035911262343),(397,8892371085554657648809),(403,9187509989583680348329),(406,11437553330685045162015),(412,4612235516961259692061),(413,40878608940755437874414784485063458949),(414,1000352270494106841723766669344),(416,9187564043223361290408),(422,959367338091946117),(427,5132071149981424160061994871103650),(428,1031424932129742981),(431,1085494517682479270),(434,9187307310002356404276),(435,76473782548131927001776290),(436,64382089111547529435299997),(438,13208364209366677250121),(439,5131915150795910010459567774408777),(442,837769598330101906),(444,1031427681043259561),(445,1693419987324559413),(446,8523220020303169265814),(447,1387141674136010772),(448,7674638254518985408648),(451,16711139352),(452,1139543212245614780),(455,9335178522162571419797),(462,257513592838639162615451033620),(464,99135754523020228232028167),(465,626467786025566774630070681732),(466,1387137825308483604),(467,1396149973036613654),(471,10367592616121956859924),(472,257522661221262928768196198422),(478,855785096552431766),(482,9076653869361651949718),(489,8892375605650314944687),(490,6936804533563708219540),(500,31435797966661148203360264),(501,626470506366937855769185632413),(502,119860794368133),(504,1819524075560099884),(505,626453277218428243826180300821),(506,981897982156251301),(507,262470492295739760873408970758),(513,6715425574331791884309),(515,136904768413877),(516,1108009767241474203),(519,9335079423179291426973),(520,71939646596761015184359593),(521,272378244514514773324434169878),(522,11437445230550093045801),(525,702630816807034901),(526,15089819494548301324294),(527,824248351939559476),(528,17614197995915266153719024705901805612),(529,1135039055814598697),(531,1062975419631083653),(537,1135011022027194523),(538,138551150149788),(539,1135011021691650204),(540,616568497283720817802066059390),(542,344407132434003622836221642719471387140265),(544,107598235323386772274356229),(545,860288145685758111),(548,13489913880),(549,4624845006277499011746055524106388),(551,1540340484102078551),(552,1540278906215915527),(553,8855121760255218360344),(554,572004985123282975),(555,762647537650246950234213490708),(558,67102098387169056237207694),(560,1085497268139008145),(562,76473450452714096398680092),(563,1135026966690889852),(570,262474421489161483201370275844),(571,12080586804),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(584,2182505631334943781654220589240594556763190537559317037062),(585,76473450452714096331923612),(588,8560320698775009566884),(594,954875284611965060),(595,1026932878649892996),(602,4353814437603907461145),(603,31243389005767659499948714568716912950254403502100),(610,963883583378350214),(611,1035941177416278159),(612,1035945575462789254),(614,1080990361453142057),(615,1085497268139057319),(626,30528771538038850943639559),(628,84628017435285879810891796),(629,4685941425714160590910),(630,76473745654667421163258040),(631,9187307296807545765916),(632,8855247886883912065045),(634,71335183677961894706487477),(635,810733705034899477),(636,1117014217448464504),(637,10330505461644010897425),(638,107598678076772488547999780),(639,15053020595190753755202),(641,923326993851793540),(643,932334193106534532),(645,986377388634980484),(646,8892402627796626956457),(647,119860593524899),(649,9076626847213997441172),(653,136905304703000),(654,74959267587872811111186552),(655,272378244514564324466885181462),(658,1085498367650930864),(659,995412079304810628),(662,31435797993682745161973780),(667,108203214755541699263078479),(669,6789226074075533926550),(670,465527381592435177048800096203056894648338),(672,8892393620598848618670),(682,57732997103667068974366868),(685,120960172220576),(690,72845418376549429549342860),(691,72241841050081336164081814),(706,981902380739747986),(708,32644834507279763912695876),(713,309517654471344368206515503124),(731,31133049917330841174982676),(735,128452648465125391567962180),(742,126034796807881184953147469),(743,95042366040462096887627172393181272695262568241053702),(744,841875700164524816774957269077),(745,9150409306713055330424),(746,1819512527668027438),(750,1012738319093439244299231444996),(760,1085489570752618656),(772,4807448595150206818313201607319620),(787,1139531116677685405),(798,4503148070659668846165739286274198),(800,15436906723),(802,255046176679849920945535131668),(803,93091162381483425000759316),(805,41376886887579084347701513282959671448),(809,1049447026616762533),(817,307041169782294347504327082012),(821,40878608940755437874414784485063458950),(823,8560320698774472663204),(827,131956831412326),(829,9335137996365947764900),(842,9335137961177145876585),(844,9335097462319832539309),(845,1139500324043431977),(861,1112516666678870180),(866,107598678058758090038738980),(874,10920940921525658525704),(875,1878047778421514265),(876,277330608654923736974124138512),(880,13429788193594314162220),(881,131954818146376),(890,1135039063399170220),(896,8412526029114077519893),(897,13503521126143398363182),(898,13503584177088541343790),(903,131957436039342),(904,131407076245678),(906,7261716711681375559422779744510025),(909,609126650177158998776142250116),(913,2821372338368133271222353101155532564281417885),(925,1396180210076278806),(949,107599010100150317097787465),(955,15436030071),(956,3800484190580187119638),(966,11363649245956354228265),(977,1085469776657326242),(978,609136625549358436973267959942),(981,1121523316176773159),(982,9150287705672744869909),(986,138555311210682),(989,1535774205734699037),(990,119688268305299409180672066),(1003,71335183677961894102442152),(1007,702645113209921557),(1014,5829873772402676318229),(1015,59156893421050835694568873673198174228),(1017,6752224486341374673022),(1020,32644834507279763442835476),(1021,1769950938648330244),(1022,1787965337157812228),(1023,136904633532440),(1025,1823994134176776196),(1027,7748447747163028619411),(1029,93391733318650081631698956),(1030,1261023840260227080),(1031,3547445),(1032,1873515038850056200),(1034,5071218964876397398796687138766994),(1035,3219725),(1037,3318031),(1039,3481873),(1040,108202919607636519910301769),(1048,3514649),(1049,3547417),(1051,257519941138182311050354286600),(1052,136904701313193),(1053,3416349),(1054,8892393620598915989711),(1056,3547421),(1058,9076874545743393079471),(1059,3547423),(1060,9335097462319832473769),(1061,138555109138552),(1062,136904567087273),(1063,8892285521561394913412),(1064,74961924036119613473325176),(1067,1117012568382251128),(1070,128452205720740276673740808),(1073,1044961022799618212),(1075,3547433),(1076,14499618272979467206722),(1077,1783483730447679532),(1078,287228386387037609505149100052),(1079,8560320698774204096645),(1080,1026913082473914473),(1081,14942340130748496445506),(1082,2393581855892524277889757169893401),(1083,1080956278002360425),(1086,2531609),(1090,37887460549781589250162963966414004372),(1091,11474343210751126437896),(1095,3547447),(1096,85770027409433),(1098,1116994424628510761),(1099,2629943),(1101,1112492474403037332),(1103,3547457),(1105,42041865872276319979451679392716234775),(1107,614091105162341712397563846749),(1108,1085488470368190623),(1109,16913465464),(1111,1966205),(1114,9335137994716478775460),(1118,3481929),(1119,2941257),(1121,1139543212245459120),(1123,14610298737421724516418),(1125,3219821),(1126,11363757332347545362452),(1129,67101913924231918769062030),(1132,981897982156275784),(1133,10268688456),(1135,3514709),(1137,9076626847213997645974),(1139,13909313428480787251208),(1144,1265544484197007380),(1147,8458391259208816879037283046170697),(1149,954843394345042004),(1150,12214837302),(1151,103669263303120226372460564),(1152,1134987379439861884),(1154,80273342496894),(1155,1080944183911415920),(1156,963850593599782998),(1157,10470006812),(1159,3416421),(1160,3481957),(1163,2941225),(1165,3481959),(1168,139102919237789),(1169,684627416702812184),(1173,9224480048822248685746),(1175,8191210140077751648279),(1177,71937838568131166416920721),(1179,657604719426961424),(1181,35062058885136426941521945),(1182,31133566489239492302766102),(1183,9335097462319832735945),(1186,626473526762809314453939830934),(1187,344403974361280074158244653521431672594453),(1190,107598382910851808959569961),(1191,126034354072493372836585513),(1192,1026930674324283433),(1193,419247152002633912475140212974032112369668),(1195,1139511872942481556),(1196,68915560935102388437680265),(1199,3383679),(1200,1117012568181407864),(1207,75564874335441879278198931),(1212,626458112958600167949437444117),(1213,1396163716932059167),(1219,626466575439337478600870010901),(1220,1950092727538810912),(1226,954875284611965093),(1232,8560329705973257527462),(1239,17613609726801645310645872814238875652),(1245,139104999669917),(1250,1121531562514907305),(1251,70126147164364328548991125),(1258,15089828501747556081668),(1263,1139543212446818480),(1268,711649014467035166),(1280,1121500773102297223),(1282,611612505554079163135789801636),(1284,824258248953725061),(1286,9335137996364538552496),(1287,72845344589573134576918664),(1288,344407464882991817202412419959542854942840),(1289,8892375589155761586312),(1291,74357830299920293160566959),(1293,12617964789823162097671),(1295,8523224525002509770911),(1300,31435281372249343888785415),(1301,186345023712518276079260594024090114009649965156278297),(1302,1121531563320213673),(1304,121509860581523),(1306,257515709381282286892631638024),(1308,1693419987123232809),(1313,881448370657337264749968695332),(1327,125358553636981),(1339,136904701305001),(1340,3969690553638714945877731433676775144420655140),(1347,7221379694600490660604196099366980),(1354,1139543212245295261),(1355,626472622171540072067350470776),(1357,1026930674659663941),(1359,9076883578782177681577),(1362,8892393620597305114799),(1363,257517825001475639486164705288),(1365,9224493560170953719986),(1367,1116972980930379896),(1369,1026930674659958889),(1371,16912449657),(1377,8892407130847169839230),(1385,5111761501465225093730987721425028),(1393,63475357754257671850197139),(1400,122105418945716624359235621),(1412,13489913976),(1426,9335169515514951041052),(1427,1265563178176659478),(1428,28412966809682178847457288),(1430,11363577188362450542617),(1431,3383639),(1433,3383607),(1434,18740379517029239962648584),(1435,292179541232660548004851425302),(1436,7564052382712138514580),(1437,5132058769069541985837986772082850),(1438,16711139400),(1439,10330568524683647590420),(1441,2810137),(1442,1265576372786094102),(1443,292182262238172937853922885649),(1445,15237433991081979469849),(1446,9335137999113988718718),(1447,131951596920856),(1448,8744567407048492089396),(1449,8744711522236567945300),(1450,139104798736604),(1451,108203214782563847118823494),(1452,136349710483528),(1453,10268639304),(1454,136899398795288),(1455,8053653528),(1458,1391646373744869408),(1459,1544798449567301652),(1460,833265447134494760),(1463,136901412061238),(1464,3416405),(1466,72845455265533977341075592),(1467,136903023714438),(1468,334877896749610535963965019597208064090262),(1470,846777897163399315),(1472,2064505),(1474,16643973207),(1476,131957435981998),(1477,3416373),(1478,833258850064728118),(1479,1139543211641512124),(1480,1139543210634739869),(1481,10367606130769331109908),(1482,8892393620597372477615),(1486,2924885),(1488,9334881264245931221140),(1489,7010591510958125162646),(1490,3136252766445698842644),(1491,1121531562716209321),(1495,3383655),(1496,2941285),(1497,9335137999664684245200),(1498,522466313918402277334697787524),(1499,139102919516314),(1500,136355549012088),(1501,16644964472),(1502,139104999612573),(1503,67103463383179566070808718),(1506,9335137996364538290345),(1507,7932928714643804045462),(1509,9187433413538822389784),(1511,1396185707164614694),(1513,9076816018191838306482),(1514,900803498021822473),(1516,8449437548707872874653),(1520,828762948898160788),(1523,11437512784544503373843),(1525,9335097462319832735908),(1526,11437512784544503603238),(1529,1878056576125411396),(1531,9224412492627606724791),(1533,3514711),(1537,10201538584),(1538,125356406153333),(1540,9335160511064878760114),(1542,15790975923781733097497),(1543,1540282755446259767),(1544,1085498367650955437),(1545,1400671166997774358),(1546,833265998501306502),(1547,10920981455571303841800),(1549,3514697),(1552,1950141653927010312),(1553,1531279404817883209),(1556,99135643779503741924089881),(1560,846777897297813668),(1562,11363577185613537116185),(1563,1121496924677243028),(1565,99135754459968184181399577),(1566,1080989261941514281),(1568,1139510222534189204),(1569,75566055071195379098968221),(1570,1261083214357930004),(1572,7379400237759766667285),(1574,1121499673590669445),(1575,7379454324941129851014),(1576,828761849185280148),(1578,38386530966984125631946777),(1580,2695449),(1581,1481748054784114708),(1582,1121499673590669476),(1583,756683907134595081),(1584,1121500773102297238),(1587,2793753),(1589,3481897),(1591,1265576372316192790),(1593,3210048751039303434262),(1594,89464347903039054343880729),(1595,15975263202941212065817),(1596,35062243352557370814414868),(1597,8892371076208741654664),(1598,74357498236005667501957255),(1601,10330505461644010881029),(1602,8560320698775009263749),(1603,7748766872050519959116362566647870),(1605,89464237222577360865640456),(1606,62870636653085369849487502),(1607,1481701871268839432),(1608,72845455256526777146785932),(1611,9076626847213795205143),(1612,66499000599473590939918484),(1617,103367843513964111937658905),(1618,11474397264393022095380),(1620,7822122132367738052740),(1621,89464347903039054343864345),(1622,1139511872942645421),(1625,2150128559605231334346751075393563),(1626,136905372786872),(1627,12819210398),(1628,1121523316177813670),(1629,963857191877664901),(1630,1531279404348022804),(1631,9150553435095270719608),(1632,292188911588520833979833827348),(1634,8412562077158187901096),(1637,9076694401758298259591),(1638,614075085788296581294037450872),(1639,13208332683068834390054),(1641,314470321470415540720478142508),(1643,59155777806808923694313832570239623236),(1646,2924825),(1651,9076843046387409543207),(1652,1878069770868924493),(1654,75564874335441879278280861),(1655,846777897163235461),(1657,1035937876733272169),(1658,1139548160853319868),(1661,9076843046387410083975),(1664,99135754491495030840434705),(1665,8523224525002509566087),(1666,257522661221276439567078309910),(1667,67102393539577835217404049),(1668,75264044810566526567694486),(1669,16644022392),(1670,8449437547608159715461),(1672,8523251547150365401238),(1673,131953610186806),(1675,67102172214685994126139542),(1676,7010591510958259429526),(1677,6752269527285920596103),(1678,1540287703718486089),(1679,2542497314087175180741930169622709811972079638),(1680,1080961229026295973),(1682,1116971880478548009),(1684,4361173682034490242070852326752391),(1686,954848893111279751),(1687,1540278906014588953),(1688,16107372568),(1689,10201571352),(1691,8892375604550803497161),(1692,9076870068535266418886),(1693,113648325103574745883770921),(1695,1966201),(1696,16913399929),(1697,1130533264211607716),(1698,9335115476717939490980),(1699,9298185943824139460677),(1700,125355601207437),(1702,990909030103941189),(1703,846777897163571333),(1704,102762421323924269040902169),(1705,1265562078530797588),(1706,27808430103891370167140360),(1707,1878064821992718356),(1708,76472970796818191319736488),(1709,3456759802610970293228846808983953707041439748),(1710,139101979844796),(1714,10330559504839942021139),(1715,139102986404027),(1716,1026918033095172228),(1718,14942159953224739758086),(1719,99135643833552435346219033),(1721,119860593524862),(1722,1878047778421514260),(1724,983009019136208714960300400665),(1725,7932924193449842868350),(1726,1026932878649893005),(1728,74960337607122626161082516),(1730,564567156693471053444235296900),(1731,20740267558423888096876013748736328390258626642628511965167620),(1735,1139542110049312935),(1736,7261870196598804012851694345314342),(1738,76473745654667421699965096),(1741,10330559509787811454981),(1742,1860043276791889942),(1744,1697874653382606856),(1745,11437512804885938495510),(1746,107598678076773038438522948),(1748,9335043396581295685780),(1750,995412079304810661),(1753,99135754491495030974652441),(1754,108312969494662),(1755,10330505466592283009044),(1756,257506036793989633953746812936),(1757,74356870862035935812698271),(1765,981902380337037398),(1766,49186425772421634989348950063871983624),(1768,1950076232515371016),(1772,9335183041156771053688),(1774,74962293223237856001622136),(1777,1139543212245352635),(1779,75264044833085625088704680),(1780,136904768413865),(1782,1265575273140232260),(1784,2941239),(1785,15385107033861393260612),(1787,103366442524835),(1789,72845455265533976401526924),(1790,1080983771162443888),(1791,5132058759699407531524040141357188),(1792,609136625549358428175966994566),(1793,72845455265533977341075596),(1796,11437512780695877181465),(1797,12101960372664677203976),(1800,7674638256168252850309),(1801,75264709141079201391853694),(1802,138555311210687),(1804,16107503656),(1805,131952670646312),(1808,16644374568),(1809,11275313192),(1813,1139548160853319900),(1814,16912810024),(1818,7010591510958125006983),(1822,68915560935102388437680260),(1823,8892375604550803300525),(1827,1121531563320582328),(1828,1121526065091354820),(1832,609136019573626447386241253544),(1834,136904701681848),(1837,9335174030110769250488),(1842,3800484189480675475476),(1845,1035925232349929606),(1846,139104060350652),(1849,12618036865012607426579),(1852,136905372393641),(1853,27808430103891370167156756),(1855,8597029514596345782420),(1856,120957017251921),(1857,257522057164172478927826354196),(1860,1085489570752233617),(1861,614091105457525676064776650904),(1862,35666780058348179494715412),(1864,7637807826662960914582),(1866,70126147164355531113824388),(1867,136354877857879),(1870,93696437024583479422345241),(1875,9335137996365948010660),(1876,574473397570472581674774593668),(1877,7932955736241568268438),(1880,1693419988264484949),(1882,1261023840260243476),(1889,846777347407683732),(1891,138552693104724),(1892,138555110064248),(1894,1139543211641315501),(1895,981901280825409620),(1897,131957436039345),(1900,311992929939422357805041467422),(1901,8523251547150365376678),(1902,812120100536059364814025449509),(1903,4649007398022665568286),(1905,71335183677961894102401192),(1906,584377824689863841435209760933),(1908,1540287703248609302),(1909,59488916131983744046680402108340305926),(1911,981897982155882520),(1914,8892123361184792559752),(1919,12214804599),(1921,1400684361607208982),(1922,10330361346455935025169),(1923,299617157098853675141968347156),(1924,31133566520765789206003734),(1926,215421516141055859897210675204),(1927,1139548160517439645),(1928,1085489569745600669),(1930,1261055726500126728),(1931,252559716987521837668862312452),(1933,163424407381515613988601249796),(1939,8783305932520772082984367411355686),(1942,136905774579814),(1943,3468379729263694389268),(1945,262470492037476332790507159556),(1947,8560118009301034123397),(1948,139104060407987),(1951,9076622342514455814294),(1952,116010960257179),(1954,4353854987591263395860),(1955,103915929854108),(1959,8117526774614708363397),(1960,11437373172956055117849),(1962,584377824689863854081204355269),(1963,9076870068535266394151),(1964,963883583378350217),(1965,89464348029142593159110664),(1966,9076870068535266394247),(1968,10330559516384411435016),(1972,1071984270166507591),(1973,954875284611965077),(1979,67102725612504056029503623),(1984,2150190453584401461496005454520324),(1985,3468379737509964488712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x353c1b3896f026d 0x228c4a28ba31d86 0x26cc1b58a330272 0x20c17140a58792) (w 0x178c4768a971066 0x1c5198cc10b42 0x20e36080230792 0x514052844313f5)) (q (w 0x1b0415c8bc50106 0x28cc2c387b700d6 0x15c45458b850046 0x1ae00389b30ee2) (w 0x8544fd809513b1 0x47a041c9b3041e 0x361c334848d0536 0x366c0c2863b0d0a))) (q (q (w 0x2844198baf1602 0x5242cd88e111ae 0x31e42c78139027e 0x2a2c0118377155a) (w 0x2860038a550ee2 0x3740de80a30679 0x20bc418881f113a 0x155c03c8343030a)) (q (w 0x21cc11188d11316 0x178c2f5863710d2 0x2954051caad1616 0x3a2c05580a0814b) (w 0x61403c898b0446 0x2942c788e11066 0x132c3898b8514aa 0x18344d987710ae2)))) (q (q (q (w 0x2544ec860f0c26 0x20c035861713f6 0x16642c38023163e 0x3cdc2e94079800e) (w 0xb8c015827d0692 0xd9a015c3c91466 0x25145d180f50816 0x3b0c6a78ccd026e)) (q (w 0x2f14221801d0056 0x25403c83c90d82 0x20c035861713f6 0x2c7c51985870b32) (w 0x8c0038a8b06d6 0x1a62035c5c30ae2 0x378c67a80ed0eaa 0x1e6397832505c6))) (q (q (w 0x2bd446186e50d6a 0x1c519857100d6 0x36dc52a406b8046 0x174c0158d4e812b) (w 0x2c0430b802513f6 0xf2433f868300a6 0x1c58f8b0b003e 0x252029c02306d6)) (q (w 0x2142050c9b30106 0x144c1e18d4f0242 0x2c041be879305c6 0x28cc2d08d1d0272) (w 0x2961e5836b170a 0xdbc6ac80cd0311 0x57c1108d1705c6 0x294306861713f6))))) (q (q (q (q (w 0x295434b80a10796 0x235c4198b2f00a6 0x16643218cbd11c2 0x2c7c0118a330b0e) (w 0x1c0358ac71516 0x347409c808e80a7 0x28cc2c385990b42 0x39cc29e84d8811f)) (q (w 0x2ae03f84af0d1a 0x98435085d30089 0x183c0558b01023a 0x27ec59788bd011e) (w 0x2840c7882b105e 0x2c2c2c3859914aa 0x2c7c0118a33155a 0x1ac5638a8b170a))) (q (q (w 0x26cc0298af50dca 0x69c0c44045800e 0x28cc12c837903ba 0xe5412f8944811f) (w 0x3462050c36b19ea 0x158438587350596 0x17cc25289610cba 0x25143a78e2b0bfe)) (q (w 0xb8c212842b1e7e 0xf2c1ac815b0142 0x2bd4372808f008a 0x28cc2c3806b00a6) (w 0x2ee40038a8b0046 0x18f2022c007163e 0x2ee2029c4431a0e 0x161c2cc8f2f0106)))) (q (q (q (w 0x1144d98b1f0046 0x28c63c406b800e 0x15c404181750092 0x161c3db8599162e) (w 0x132c0118aad1616 0x26cc0a5818f13f6 0x183c309860d008a 0x1dc40038b1f00d6)) (q (w 0x23e0038b1f0fd6 0x2ccc171873b0ba1 0x20b4415832516e2 0x20c3728b3f0e5e) (w 0x16642b888c30d6a 0x111c0118a330b0e 0x1144d98b1f0296 0x2ee4003808f15ea))) (q (q (w 0x2d7a047c007163e 0x23e04781730996 0x1cec5f3853d10d9 0x2cfc4158b33165e) (w 0x1ac041814b0c1e 0x2c2c2c385991366 0x111c5c28023155a 0x23c5638b1f008a)) (q (w 0x1c24171406b800e 0x12942b58d5d0e5e 0x18fc08e865704c2 0x235a041c6e50d42) (w 0x262a050c8e11e4e 0x28e2a885751a02 0x17cc04080cd12c1 0xb8c17e85110736)))))) (q (q (q (q (q (w 0x1cd4492830b0dc2 0x1b6c40187fd10d6 0x1fe4220823f0486 0xd6c3a483630c9a) (w 0x28cc5568b0b0f6e 0x22f434b80a31222 0x2c5c2438cbd11ba 0x148437040ab8442)) (q (w 0x92401786d50c9e 0x219c46587fb00ee 0x2ac1d440778d2e 0x1bdc38189fb0632) (w 0x303c3f081530956 0x1ac5c280230b42 0x1a5c248895f162e 0x114403b89291616))) (q (q (w 0x223c0b288d7165e 0x24440228b1f088e 0x121c65e88e111ba 0x1c556808f158e) (w 0x377405540778f6e 0x18dc1d585ff0be6 0x27ec2e782210b36 0x183430b86130c1e)) (q (w 0x2ab45858b0100ee 0x5940358b850046 0x2c7c22388e1111e 0x11446b8b2f08a2) (w 0x237445e86970146 0x2b1c58b8487197a 0x1143228007011e 0x1de003808f158e)))) (q (q (q (w 0x1c1c066850d07a9 0x2044b08561034e 0x88404985ff0be6 0x4e40a98b0113f6) (w 0x25c33f86830127 0x1dc52a8b69003e 0x28cc58587b7090e 0x1145c28b1f0046)) (q (w 0x2c5c035808f158e 0x179c1fb4077800e 0x2840a785910b1e 0x9bc13a84eb0762) (w 0x276458084af0d1a 0x22c54a808314aa 0x2c2c2c3807715ea 0x111c5c280231466))) (q (q (w 0x23c5638b1f008a 0x1de0038b1700d6 0xea4055cdf10cd1 0x2c04257868d04de) (w 0x2bd4045808314aa 0x1dc39f873d0ee2 0x28cc2c38b1700d6 0x1142238b850046)) (q (w 0x1c0478ac7163e 0x1e0038b1f0fd6 0x121c3418093012d 0x28cc3db808b15ea) (w 0x8e585801f0cfe 0x230a022c6b51765 0x1c2c076406b80f2 0x11d430785a080ef))))) (q (q (q (q (w 0x222444685cd17f6 0x9bc34283b1074e 0x23e6898a8e80f3 0x1e2443a874918e5) (w 0x13ac02340938296 0x265c08889bc816f 0x3462128cc4819b 0x251a06ec4fd1601)) (q (w 0x2afc3ff8aed090e 0x17044bc89a281eb 0x261c4d44121879a 0x3d409087790253) (w 0x110c50f83bf04ce 0x19fc09c80ed1976 0xb9c0688c5104ca 0x30dc20f84070b82))) (q (q (w 0x16643c783cd06d6 0x12c1bb80070202 0x1ec4181888481a3 0x10b449087d31b52) (w 0x6fa07ac603177a 0x40402580f501a2 0x31244d140d1800e 0x22246d185888257)) (q (w 0x1f3447b85e30db6 0x25aa096c4870f9e 0x15442a987370696 0x864744896a829f) (w 0xfa451a85e3040e 0x4b41718709029e 0x1834309860f118e 0xe7c0bd878904d6)))) (q (q (q (w 0x274c0a586a7088e 0xd8c435414f890e 0xe9c1d586d504d2 0x285a0acc88910c2) (w 0x23dc17181658f8a 0x1ff40a7875502b2 0x273c34b84871452 0x41c0a5807f13a6)) (q (w 0x1e2408081150222 0x1e2c223839f02f6 0x3d5c1d4414f8d4e 0x159c2c487490c72) (w 0x17fc31986db1dde 0x1f3c3e685e30be6 0x3bba0acc78b073e 0x17fc31986750ace))) (q (q (w 0x24441d48cd704ce 0x308c08f88dd0e92 0x22242438771073e 0x3c132417591ee) (w 0x1f4c76685310dd6 0x8fc0ba85e3008e 0x1d543ac87af0736 0x5ec47b888902b2)) (q (w 0x26b4353878b073e 0x4ac4d484871322 0x56608080f50b82 0x1d241b18af1023d) (w 0x12a476e811e82eb 0x99c0ae809d0c72 0x223c45e81750752 0x1a5c61188e111ba))))))) (q (q (q (q (q (q (w 0x47e384830b090e 0x2f542ba822316e9 0x12ac309883700d2 0x564171811f008e) (w 0x1e2409c81551006 0x1e2c223839f02f6 0x121c34b89ad0d4e 0x264408481191352)) (q (w 0x3342e0812b029e 0x55608085c501ea 0x1d541d38ce70b45 0x23dc096888911ca) (w 0x200c08f412d8f12 0xe7c0bd878909ca 0x1be0378a28823f 0x184c135875502c9))) (q (q (w 0xb8c08f806f008e 0x4640848155025a 0x26a44c88697090e 0x334353814f135a) (w 0x1e2c223839f02f6 0x3d42e285c10256 0x1fac4eb411f8202 0x2d3c0aac111025b)) (q (w 0x40407a85c5023e 0x266408889be823f 0x347c0a7815482b3 0x47c3f6861702a6) (w 0x1e2406685c10256 0x3d42e28159088e 0x1dc403c411f8202 0x52c4e989cf13a2)))) (q (q (q (w 0x1e2408a8111020e 0x54c781832c80f3 0x2d7a0a7c7890c2e 0x9d4275804705c2) (w 0x26a44c889ab0d0a 0x56408f8079135a 0xe7c0bd87df088e 0x40407a85c501a2)) (q (w 0x23a03cc04b000e 0x10b43ac8397079a 0xa9a047cbbd152a 0x12bc1a28d9d10be) (w 0x44403f84ef13ae 0x8fc33f8139169e 0x101c09082e71c8e 0x6fc3c783cd186e))) (q (q (w 0x23c06687df02b2 0x384a047c6430202 0x18da068cd730e1a 0x81c59a411f843e) (w 0x150c29f82670c6e 0x48638686730cea 0x5400c8dff1c01 0x111c371807f0242)) (q (w 0x52c301839f01a2 0x9bc257809281a3 0x2cf458284cd0243 0x59644383a682ab) (w 0x13340b2826f0ced 0x55422386e300fe 0x1d54490814b01a2 0x38645de874d0eae))))) (q (q (q (q (w 0x1bbc32882e51a62 0x8dc11f82610b82 0x2a542168da90fa6 0x1a3468240d18c06) (w 0x20c096415584de 0x1704095815513a2 0x3342c381110296 0x2e54777412b888e)) (q (w 0x38ac2f985ff0c62 0xb8c1c686590eaa 0x1b9401486b309da 0x4ac5ae84cb169e) (w 0x34406687df02b2 0x1c0808587011e 0x12e2e280790096 0x2b2a03cc7eb1bf9))) (q (q (w 0x40407a408f8dc6 0x112a066c10b000e 0x3461e5836b02be 0x85c1a180d908e1) (w 0x2f4064898b00fa 0x62431587070a9e 0x308c46e891119ae 0x2c2c25484ab008e)) (q (w 0x111c4ec8771155a 0x344545806f163e 0x28c40e88990442 0x40408588f71172) (w 0x2bd42438a550d2e 0x1c06687ad16b6 0x234c22e40d98096 0x262c0c480c91dea)))) (q (q (q (w 0x1364306807d0c6e 0x62c05180d9181e 0xdbc45c88e5031a 0x121c52a869711ee) (w 0x3445458af516b6 0x42c06687ad0442 0x36602580070202 0x9ac39a813911a5)) (q (w 0x18ac31887c9019e 0x2d6c34b81890f8e 0x2a2c2238af514aa 0x3343d6822101a2) (w 0x1c2458f80070202 0x28cc08580d905c6 0x85c4c4412b8096 0x3a24051898b1182))) (q (q (w 0x1f441b40a38c6e 0xc8433e898b0952 0x1cd43a687550696 0x20431686eb0f96) (w 0x1f6384804b14aa 0x1f47448d250145 0x295434b89d90256 0x111c57a8b5b090e)) (q (w 0x1eb411080d11516 0x2c7c0038101019a 0x42c06c82e3081a 0x193a03ec04b1466) (w 0x136426a829b0a2e 0x24445e783ab0b36 0x238446e888f117a 0x11c10d88c702ea)))))) (q (q (q (q (q (w 0xc2c03e86130c1e 0x28cc58580d905c6 0x2c7c2238b850ee2 0x2a2c03788030ffa) (w 0x404085822101a2 0x1eb45ad8697090e 0x42408c8af514aa 0x2ab400380cd13b2)) (q (w 0x2dc17040478096 0x111c03780471602 0x40411080d11516 0x27640858aad1616) (w 0x121c52a8697163e 0x1c06687ad16b6 0x2c02023c04b15ea 0x2dc44878a870c76))) (q (q (w 0xb9c472874d0f26 0x54c54583cb014a 0x82c22681b50272 0x121c02389fb0c2e) (w 0x28cc0808b5b0d2e 0x27640858af514aa 0x2c7c00380cd0f5a 0x2c7c5dc804b170a)) (q (w 0x20431b40478096 0x2a545dd406f843e 0x26cc3d6811714e2 0x1f6023804b000e) (w 0xb8c715862b1a2d 0x56c6288397128a 0x28cc1e5836b06b2 0x246c6c840a38442)))) (q (q (q (w 0x29647688e9111e 0x1cfc39e80ab179d 0x29468e860f0436 0x9bc27582750142) (w 0x2c7c0518a8b088e 0x3a5c4ec868d095e 0x840418a951602 0x2c2c00381010b0e)) (q (w 0x11c52a8a33155a 0x5cc0258b5f0996 0x860258bbb00fa 0xcd40c485610e69) (w 0x10344a284711c56 0xd64628839702b6 0x1b9451983cb06d6 0x2a2c137814e8143))) (q (q (w 0x259464386f70142 0x23a45fd889f1236 0x1a342578d1d11da 0x2d6c26580831602) (w 0x82c58f8617089a 0x4042c38a9513b2 0x11c52a8a33000e 0x12c01089fb00fa)) (q (w 0x860258bbb0216 0x25d4023c83309f5 0x18b42ba88ed1456 0x1c2425487371a5e) (w 0x1bac1a4879b153e 0xd9453481ad07d6 0x1c04347868309e2 0x13dc30187b70b32))))) (q (q (q (q (w 0x37a4201814b140e 0x8453580030cfe 0x1c08b85c114c2 0x13c45a8843c8097) (w 0x190c30185870f6e 0x1fac27b8a0705ca 0x19fc2e0804b14ea 0x8408b8a6b0006)) (q (w 0x310c777404b800e 0x22a43aa875b0c5a 0x264c0ae8737043e 0xd243c582810e12) (w 0x11540d683eb0dd6 0x1a0c4db84f11356 0x265c27b86030d1e 0x100c2e089a31336))) (q (q (w 0x26b4016867f1bd2 0x1f602580070042 0x10f2050c04b136d 0xb9405082710dca) (w 0x19fc2e0807d1352 0x12c4cb89ad005a 0x13dc01085870c06 0x2a3a025c5c5000e)) (q (w 0x2d7203ec9b707e6 0x170400389790b8a 0x286010804b07ae 0x28e4d5811113a1) (w 0x24f4016814b1359 0x8fc05181290d06 0x1d4c5de8399037e 0x17145d38de90e9a)))) (q (q (q (w 0x161c19380070202 0x12c1eb88390b82 0x2462051c0a10042 0xdb43b884871be6) (w 0xb43668afb15de 0x20e405080a30cfe 0xf5c2c385c1064e 0x26ca025c0210096)) (q (w 0x12c003811716b2 0x2c0437583ea8143 0x2bd418286830102 0x89451981c30316) (w 0x11544fd8bb90c06 0x2764585801f0202 0x26cc0108b8d0236 0x2840258007022e))) (q (q (w 0x18da050c04b163e 0x56c0cd8f370e56 0x28cc1f582b3050a 0x56a051c603044a) (w 0x53401381dd0082 0x28c580868315ea 0x180c33f8a331a36 0x28e11285c3158e)) (q (w 0x6ec16d87090821 0x1a0c58083eb0dda 0x22a41578af5098a 0x180c33f8a330386) (w 0x29611285c3158e 0x2944fd8455163d 0x7c2cc80a31516 0x46c4ec80a11616)))))))) (q (q (q (q (q (q (q (w 0x45c4d981010042 0x29c45dc804b000e 0x2860258b1f0096 0x2da41e480e51515) (w 0x2c2c01082970f6e 0x255a051c0a10096 0x28c05080070202 0x2a2c09c8024814b)) (q (w 0x2c7c5c28023012e 0x2d7c3418b01090e 0x7c05189d90222 0x840458af51616) (w 0x28400380a50f5a 0x1e0258bbb0096 0x21da00fc9511489 0x1a4c52540218fd2))) (q (q (w 0x21c200fc951003e 0x8e00380010fd2 0x18fc34c808d0425 0x1a2c582404b8f26) (w 0x15c4035408b94b2 0x8c372804b19e6 0xf94000867f0d2a 0x12e003879707c6)) (q (w 0x82035c69b1405 0x8600380010096 0x296434f88c31595 0x1c000867f0fae) (w 0x1fa4025c6e50c7e 0x1c01180210796 0x1ebc14f8d728043 0x148c25240978e9a)))) (q (q (q (w 0x305439980a189be 0x1c240ae86730516 0x33d43a687b101da 0x841ef8699071a) (w 0x18fc08e86570082 0x1ac33f87970b0e 0x8c37280070002 0x843f4808a8043)) (q (w 0x1c69f80070002 0x12e02580228043 0x1cbc3e585f31585 0x20c24a8571012e) (w 0x22c31f804b0cae 0x4035867f0b0e 0x8e01186e5000e 0x12e31f8ee50239))) (q (q (w 0x34fc00387e90045 0x45c2244023800e 0x11b40bf406b94ea 0x20e47688ff1066) (w 0x35cc2f981a90bc1 0x284c076875b092e 0x18342548a9f0cf2 0x24404185a10b46)) (q (w 0x58c0b489b7120a 0x170c046835f0272 0x1dec3c9828501ae 0x8c2b88bc51476) (w 0x20e00380010cfe 0x214231846d166d 0x2a3c46d89b70296 0x8c14b877b0106))))) (q (q (q (q (w 0x20e00380010d26 0x2162e18f45136d 0x2dc420b86470b21 0x83c41680491716) (w 0x18442248145033a 0x20c4ff80850c2a 0x2ad45598a7500d6 0x1dec3db8af91626)) (q (w 0x12600387670002 0x20e57c86811609 0x1fa400380010092 0x180c1f54049800e) (w 0x21638981870dca 0x12941fa85711079 0x21424985f30bfe 0x18fc08e865704b6))) (q (q (w 0x1c000867f0b0e 0x21602486e50046 0x15240d287f30409 0x1c442a68de307fa) (w 0x1cbc1a487a30886 0x15c421388c3178a 0x1c4c0c386e51596 0x178c0a28c788123)) (q (w 0x170c1088493136e 0xd4c1a4898f05ca 0x1d9c4ff8acb1186 0x1a240488713030e) (w 0x8c0248085160a 0x24600380010cfe 0x1a24048806b1595 0x2140038001160a)))) (q (q (q (w 0x277406a89b680d7 0x230c1a482e50b86 0x1c4c0c38acb151e 0x2140358b050d12) (w 0x1c00080230092 0x1c23b80070fd2 0x1ae1cf81568093 0x2164c882f71741)) (q (w 0x3a3463c822b114d 0x2342218219177a 0x15c40278bc5131e 0x28ec55989b70272) (w 0x943c982851db6 0x1dec3cb85870b32 0x1c000867f0ece 0x1241b580230792))) (q (q (w 0xe7c04183c900fa 0x8c00380010092 0x4041802500d6 0x13e0248023000e) (w 0x1ae1718d6701d9 0x13e00387e9009d 0x180c63c821513b9 0xd2418d407d8bc6)) (q (w 0x52c5e2807d00d6 0x1d9c5598a8f0ae2 0x8c00380010cfe 0x28ec4db804f0092) (w 0x25a027c0070fd2 0x2ef421687551722 0x13c3f48ab30fbe 0x20c00380490002)))))) (q (q (q (q (q (w 0x1c3f480070002 0x42e18ab2809f 0x1042027c04f000e 0xb6c3848c7b1eb2) (w 0x1c3f4804e80fb 0x64007847e809f 0x1d5467a81a7002a 0x77445a85f30bfe)) (q (w 0x1240278259030e 0x1f3a011c0230e26 0x8c69f40498eaa 0x16ec55c4007800e) (w 0x1c8c59d4023958e 0x27b44e58603009f 0x13c4ec40918f26 0x2442dd85fb13f6))) (q (q (w 0x13e3c9820f042a 0x91c5c5890f0fdd 0x28e593817e812f 0xb3c1bf824d12a5) (w 0x170456b40a58ee6 0x218430180968157 0x1fc1ce82a71396 0x94205bc2471572)) (q (w 0xe22066c63f0dca 0x34635086e50096 0x1cda06ac81b10b5 0x8e41e140d98e12) (w 0x16e456540e58476 0x7bc1f680e08213 0x324101410b8346 0x17fc76741198c4a)))) (q (q (q (w 0x127432e41298be6 0xc8c076412b8dde 0x277c2b08dd8825b 0xc1c1a78bc50f96) (w 0xa143c98b3b01ae 0x3b3a06bca771466 0x2e443e788a90f5e 0x5364e58603043e)) (q (w 0x53e2fd86031395 0x6b41a9857501b1 0x2b410f810a81b3 0x2962ea80a48217) (w 0x13a40aac5b9158d 0x1c56b888d1062 0x54458f415794aa 0x2720abc14b02ae))) (q (q (w 0x1cac39082bf1eb2 0x56635586370be2 0x3a220adc2231d11 0x6423c415f844e) (w 0x128c24e850f002a 0x8e414481ac82cb 0x1b42588b2882eb 0x1ebc2bd8c428317)) (q (w 0x1a4455e418d8c0e 0x3da20c7cc3d158a 0x51430b8b290e12 0x24403f81ad02ea) (w 0x2ac0278023029e 0x1c4e58a190b32 0x13e10c84fa8047 0x364446897f1062))))) (q (q (q (q (w 0x28641cf83dd02a2 0x272c055814f1572 0x263c35580d88123 0x28ec03f807b14b2) (w 0xec01b80e081b3 0x5d610e82ea806f 0x35320cdc0c301c1 0x67604b894f0202)) (q (w 0x103420b8b250f9d 0x69e0878f44834b 0x12e37286a10095 0x6a63a8875f077d) (w 0xd740a98c1312f5 0x6d60808f0682a7 0x6e64c5807b158d 0x1cd202cc0590189))) (q (q (w 0x2e4a062c6ed05f6 0x6f6746817f0e86 0x1e320dfc75519e9 0x223c407841508c6) (w 0x2ec3e741c386ba 0xf1c038835b1e72 0x245c64540bb8ee6 0x23c40c241dd999e)) (q (w 0x84e20b810f03df 0x136a10dc5950cad 0x1ebc0b24221991e 0x3c6a013ce2b004e) (w 0x2ca40518075020a 0x12044a640a38316 0x4163ab86db0b2e 0x1e343ab874901b5)))) (q (q (q (w 0x91c48785fb033a 0x39b408287ce81b7 0x25c08080db081a 0x203c06dc90f0bf6) (w 0x4163cc894b1286 0x5de2cb810102ed 0x17c40c5c5490e69 0xa542cb42258ac2)) (q (w 0x16f41f2422f8cba 0x29640828af8846b 0x93e4388c050ef6 0x296457c88710209) (w 0x11dc3f4824e820b 0x63410989d8849f 0xa9c4fd846f0102 0x26cc563807f1e2a))) (q (q (w 0x16f42dc882d10c2 0x15ec12385fb033a 0x55634b8154833b 0x29c452a840d033a) (w 0x2e2c06d419d8dd6 0x4e40bf40db8ee6 0x2c040ab8a8b01de 0xdfc440891109fa)) (q (w 0xbcc4ec810f042a 0x29c41238773081a 0x1a478a40ef94aa 0x2f44c5822701ce) (w 0x11c40f183350686 0x185c226820f028a 0x26cc077806f13f6 0x20b442185bd07ca))))))) (q (q (q (q (q (q (w 0x10342fd80db1132 0x5542b08a7114aa 0x1bac376819d12c2 0x1b22077ca550db6) (w 0xcd439a87390e12 0x2954563807f054e 0x25842b581578b72 0x6762fd87cb0f5e)) (q (w 0x3b40ce856102ad 0x1f2c3d882471466 0x16f44d988610bf6 0x29545388af501b6) (w 0x25604a8ac682af 0x276408782150b72 0x16f44d98157085e 0x29c452a80db105a))) (q (q (w 0x2c7c077815515ea 0x3be1278a5515ea 0x1fa4602810514e9 0xa7c48880dc820b) (w 0x8541bf80951102 0x91c3b98417021e 0x1fc78a40dd94aa 0x16e40abcac702ab)) (q (w 0x3744ec806f13f6 0x17ec41685bd1366 0x2b1a06ec56114aa 0x19fc34b8b011422) (w 0x37448780db09fa 0x2bd44b08773048e 0x1ebc0828a5514e2 0x2e1436d86eb0e9a)))) (q (q (q (w 0x3bc73687cf0092 0x16f44db40db8bf6 0x120426c807f01bb 0x25244078c1b02ee) (w 0x1da425787991296 0x29d452c8b051596 0x1d5c2dc80d119e6 0x3be3f485fb1c56)) (q (w 0x2a2c23888970829 0x262c1df844d0422 0xc841a5832313f6 0x158439a806f066a) (w 0x3b40b2849d0e16 0x28cc2068431045e 0x252037ca7114aa 0x1fc08784d918b2))) (q (q (w 0x89410385bd1366 0x4ac6a289610902 0x10bc17f82fb13b2 0x2b1c34684af00de) (w 0x29545388b1f1602 0x1ebc2dc823501de 0x1d343aa87570f62 0xe240688f39170a)) (q (w 0x17ec06d86e51c56 0x3461378cce80df 0x36e30b82091d19 0x422077c7e901b9) (w 0x4260c1810580fe 0x85451c894b1066 0x52c52c8af913ba 0xbbc582412b856e))))) (q (q (q (q (w 0x60c25789ff0272 0x2b2c03f8c291e2a 0x17ec2cb85b90902 0x33c312820482ef) (w 0x27fc2218b4d033b 0x1f2c0848139028a 0x17ec3ab857b1e82 0x612084c2db1476)) (q (w 0x4240bb8101020a 0x252c4a488331836 0x854035879906d6 0x28ec43889dd151e) (w 0x4ac57c876514b2 0x1dec2fd8ecd056e 0x1c41c783bc820b 0x3bc3f481048213))) (q (q (w 0xa6453c40ef80de 0x183c238874906c6 0x22741d5873b0c26 0x20c44878b331696) (w 0x60c59a882d1056 0x16e4563869700fe 0x1034223814b155a 0x29541f18a8b1ab2)) (q (w 0x28cc035830b15ea 0x26cc10a85fb1d9a 0x2c7c5c282b713b2 0x2d140ab41058b7a) (w 0x1682095c617028a 0x262c1a184710fba 0x18dc597889d0446 0x60c2a8882b1062)))) (q (q (q (w 0x55e03f8697146a 0x2ebc1b687d91a39 0x12bc61488b7165e 0x55c09c82ef1602) (w 0x103409589fb0102 0x85425380411b02 0x2b1c57a848106d6 0x29520abc9b314aa)) (q (w 0x1b245bc41778256 0x5dc4fd85d305de 0x15ac24f87cb0e9a 0x165c2dc81570dd6) (w 0x1ac16d82b713b2 0x26cc2fd8ecd1466 0xdac2de8b1f170a 0x5de03780ef020a))) (q (q (w 0x26cc4fd85b90255 0x10c1c68a1e8257 0x5a405c809b0992 0x88c2a781570ba6) (w 0x22a406785b9033a 0x166409580810886 0x2c7c5c289d914aa 0x3d04082836b0b7a)) (q (w 0x15843e782db056e 0x1f2c37589610e16 0x1ac0bb857b0eae 0x17ec76680ef1466) (w 0x51406d404380de 0x110c2e981088137 0x26c4fd40b99466 0x4d455782870172)))))) (q (q (q (q (q (w 0x4140218101024e 0x16f44d98b85163e 0x3bc51989d900d6 0x1bc2fd8ecd056e) (w 0x1c461088c08087 0xe6425783e309b2 0x1a843298b050137 0x1cd439783210646)) (q (w 0x12040b285610e16 0x2b2c2de89b70b2e 0x217205cc7570b72 0x35144178b050902) (w 0x4041c98185023a 0x85434f807f0172 0x28ec4db8acb00d6 0x3ce4766846514b2))) (q (q (w 0x16f41c487af0dca 0x1fa42fd8e2b0b72 0x2c0205cc06f0086 0x19fc35086530136) (w 0x1cd439783210646 0x12040b285610e16 0x16e4563807f0b2e 0x1d5c2de89b314aa)) (q (w 0x120433f885c8137 0x351432c882f1602 0x4041c98095023a 0x1ac10a807f0136) (w 0x29544ec89b3158e 0x16f42dc80b91466 0xe2479c87550f5e 0x3b3402186e51c56)))) (q (q (q (w 0x10e03782b70bf6 0x21243d18aa501d9 0x1adc37287550f62 0x25603d8f1480df) (w 0x167c06c84af1609 0x51404dcf1513ba 0x183430f89ff0332 0x2504597894b1066)) (q (w 0x263a05cc77b0f32 0x68c0af89ff012a 0x2e42f083fd0862 0x15ec3e587cf0dda) (w 0x20cc53a85fb0f5e 0x2563bd87991296 0x1aac37b836d1609 0x1e8c05cc9df0e6a))) (q (q (w 0x1bac2b587cb0f62 0x25045d780951ae6 0x2be45658ab30f32 0x374602877b0bf6) (w 0x361204aca3b0b72 0x3660d5800b024e 0x1d2431d8f170759 0x286c2cb84810c92)) (q (w 0x60c080810d0206 0x20cc447814b1e0e 0x2cbc4a1890f1296 0x1d943bd87991282) (w 0xe4c0ed818481b7 0x9f425385970202 0x36c547834d0792 0x15ec3e587cf0db6))))) (q (q (q (q (w 0x17ec14b85050f5e 0x277455a83490616 0x1e644a58833056e 0x2be43b2877b1566) (w 0x1bac2b580b881b7 0x25045d780db1ae6 0x16f44db82150f32 0x2b2c55989dd0eca)) (q (w 0xd2415b877b15f2 0x16e42fd8ecd00d6 0x2a7a04ac0951476 0x1fa404a40b98f26) (w 0x5140d3809a812b 0x26e306862513fe 0x277403d815f131d 0x252c41981991e2a))) (q (q (w 0x3aa06dc77b0f32 0x88c4ee898f021e 0x17c406d89ff043e 0x25044198b2f0136) (w 0x2acc53a87991296 0x30143bd85fb1596 0x132204dc5bd136e 0x24c202cc54f00b2)) (q (w 0x2d5c24587050bba 0x2cbc5d786491ce6 0x1e644a18941121e 0x2c143b2863b095e) (w 0x2be455a8acb136e 0x1cdc36d867f0d56 0xc2c1a4870b0e6a 0x14c43bd871300d6)))) (q (q (q (w 0x16f451d8ecd0ac2 0x26e2dc85fb0136 0x1340cb81931e65 0x78c0ef848b090a) (w 0x211c48787db0c92 0x23b44728f090a3e 0x185c65181450412 0x26a06dc4af0c76)) (q (w 0x73a04ac0950fd2 0x6f408085971afa 0x176c4ec81a50c5e 0x69c28287af0af6) (w 0x27ec314820f028a 0x16f44d98b850bf6 0x2a2a04dc60d0b32 0x147c09c814b00e2))) (q (q (w 0x18ec257832f0656 0x19fc3558b010e22 0x1e8c39a87390dee 0x1bac2b587cb0f62) (w 0x17ec306809b0102 0x26cc5638af51466 0x2e4545409b8b7a 0x12a42578b4b1602)) (q (w 0x1ec78a8b291056 0x27640d6815f1316 0x185c2268145034e 0x10c205cca33041e) (w 0x1f2c3e783fd0dda 0x17ec3d7857b0bc2 0x314355871081bb 0x3d1c3d880ed178a))))))))) (q (q (q (q (q (q (q (q (w 0x1bac2b58e6d0f96 0x28cc2fd80dd12c2 0x87c7888960818b 0x2e44fd80c5031a) (w 0x2b1c2fd8a710136 0x16f44d98b1f170a 0x1ec6b6817c8137 0xc413b898b10b6)) (q (w 0x1cfc05e804d1c12 0x20cc42380db03c6 0x147c47686fd111e 0x18ec2578ca31e12) (w 0xa5c33f86ab1602 0x276410a8b0b155a 0x147a018c145089a 0x18ec34180c5895e))) (q (q (w 0x1cdc37b87091602 0x18bc31686db0062 0x51428287af0f96 0x2b1c57a89fb0c52) (w 0x16f44d98b1f170a 0xd2418582b70b32 0x26c7668a3300d6 0x183402185fb012a)) (q (w 0x52c4518a8a81bb 0x2c0431d84af0a3e 0x1cd433f86ab0dee 0x1bac2b589df1cda) (w 0x2bd430680dd0102 0xd242de89b3158e 0x26c7668a3300d6 0x37602185fb012a)))) (q (q (q (w 0x1ebc2bd80d90bc1 0x18ec06240d992c2 0x19fc35586f71602 0x1bac2b589df0e6a) (w 0x27ec30b814501b2 0xb6c15b8ac715ea 0x3b34519806b0692 0x52c11040c58bf6)) (q (w 0x262c015807b1516 0x3662a885750e4e 0x2a2c0a584471669 0xccc03d826704fa) (w 0x88c0f281e71316 0x12bc2088b0081df 0xe340ac41038952 0x1a0c1338b0100fa))) (q (q (w 0x52c22380d9166a 0xac03d8a8b0206 0x18dc74487271316 0xb6c563859901de) (w 0x3b34519806b0692 0x52c023891e80fb 0x18ec34188211316 0xac58082231516)) (q (w 0x1c8438f87090c6e 0x1f2c3e7807d0dee 0x2b1c3d7857b0bc2 0x17ec7668a3300d6) (w 0xae15b89d9042a 0x12042978f4f0169 0x1ec48e8c1b09b2 0x262c31d84af1042))))) (q (q (q (q (w 0x1d5c37b82231602 0x1cd431b867f0d56 0x1bac2b589df0f96 0x374062802b12c2) (w 0xadc766806b0692 0x2c7c2de89b30136 0x2bd451985fb158e 0xae2dc8043012a)) (q (w 0x12bc78481530145 0xd2439b86ab1602 0x69c4ec81ad0616 0x16f44d98145041e) (w 0x1834312854913f6 0x2bd455685fb052e 0x2e145388ac70ac2 0x1f645ab40479466))) (q (q (w 0x1f634184af1a3a 0x1c1c06b844f0139 0x1c5403e8b010d56 0x2ebc1c1835d1516) (w 0x20b44158b8b165e 0x262c20b810f01d6 0x27ec10f822313b2 0x17c42de89b30172)) (q (w 0x1dcc5c28b1f008e 0xac57a85fb14e2 0x11e0218095158e 0x13406080d51dd5) (w 0x246c0698e0903c6 0x23a4115888f108e 0xc4784873f11da 0x11340a280db1946)))) (q (q (q (w 0xa5c306862513f6 0x14c42808b0b155a 0x26cc4ec82150ac2 0x12bc31d8e970cfe) (w 0x162018c6ab1602 0x13628485010196 0x1660c18d9d1055 0x6742218a8b0296)) (q (w 0x3bc2a784c900c6 0x262c115807b019e 0x2c7c01885f1009a 0x1aac36d8b01095e) (w 0x1c2c10a87370e6a 0x27644d9830b0692 0xadc76685bd00d6 0x17ec2cc8ac7008e))) (q (q (w 0x10c04a8af51466 0xae2dc802b0ac2 0x9e715806f004d 0x10c2fd802b030e) (w 0xc669f802b8e26 0x2eea021cca51ea1 0x3c52015c02b0062 0x342018cb4b1056)) (q (w 0x167a023c1c3123e 0x246c257836d0fb2 0x1364468bfb1116 0x84a037c3af09d1) (w 0x13d203ec215048e 0x396c1c48d950eaa 0x25635986e51c56 0x35ca04dc7eb15f1)))))) (q (q (q (q (q (w 0x1fac4ff407980f2 0x16ec01540a393f2 0x2d63f48ada8057 0x1c01580b995ae) (w 0x1c01580b48183 0x11c1a08ad0816b 0x1c1cf8a4706ee 0x17144d240478056)) (q (w 0x291c34b8121018b 0x34e003802b159e 0x35622386170061 0x27459784a91a5d) (w 0x2cd40c182671056 0x10b40a640d78296 0x3b3403540d99396 0x1c1c384812901b7))) (q (q (w 0x3644f640dd9432 0x37406b80d5042a 0x32d43538bcb00fe 0x11c53180d315a2) (w 0x2b6c3f5844715aa 0x291c0608acf1572 0x3e0a023c02b000e 0x3a0411040d38c2e)) (q (w 0x2b40f640d79652 0x2dc4bf810102be 0x23ec06b846f0432 0x2ec09c816302d2) (w 0x34c4f68443043e 0x12bc31d81dd04ce 0x2b6c123878f0d2e 0x272c0a781ad05a6)))) (q (q (q (w 0x2694523807f00fa 0x2ae40238a7d0b8a 0x1c0158a19159e 0x1a9c01140b78182) (w 0x1e5c56d80b715a2 0x2694523807f00fa 0x3040238a7d0b8a 0x1c0158acf1572)) (q (w 0x1f63f58ada8047 0x1c01180b795aa 0x4e402c40238056 0x192c25782e311c6) (w 0x85456a8cb515a2 0x103c56d89cb0fd6 0x1fc0118a63079a 0x29f42e2878f134a))) (q (q (w 0x2ae450c8a47008e 0x8e06080070056 0x29f4567804d02a1 0x11e01580071cf2) (w 0x105c0878ca502a1 0x11c5688cb50122 0x26941ae814b15b6 0x1afc73c85c514fa)) (q (w 0x2b3c3b983770f2e 0xac05b80070056 0xd4c1614047800e 0x2ca45a3806912fe) (w 0x111c10a84130fb2 0x24c5de82671396 0x269456d874d0296 0x39e42e28a2d14fa))))) (q (q (q (q (w 0x12bc34187850d7e 0x1c1eb883915a2 0x11c53180b70056 0x8c003802b159e) (w 0x1c0158ab90182 0x11e34681208047 0x80403f80d313d9 0xff42e28633134a)) (q (w 0xb8c07684af05e6 0xc942a6854915a2 0x1ce439782fb0e0e 0x180c0948adb0ac2) (w 0x1b9435980950052 0x291c0118ab91432 0x2dc01580070182 0x32e2026c0070056))) (q (q (w 0x2b44254811d0556 0x13b45fd8ee90b46 0x54456a8b53111a 0x1e240a58adb0fd6) (w 0x298c2e28a7d134a 0x2d456b8327109a 0x2ae40118643009a 0x8e01580070f6e)) (q (w 0xac01180b50155 0xd2c0764023800e 0x1366fb8a068057 0x16658286891595) (w 0x3512048c4af1875 0x52c0a840938902 0x2d609a89228157 0x1c4c0c385fb004d)))) (q (q (q (w 0x1fec6b68c82804f 0xba05dc85510b6 0xb6c06d402f8492 0x121c29640c185be) (w 0x2c2a069c2470d2e 0x36843cc40d78fd2 0x35e2d980d681b3 0x2c4a06ec7071a71)) (q (w 0x26ba06bcae101ae 0x148405340ef84d2 0x19cc032828e814f 0x1d4c67641038cea) (w 0x1e0c74e41058e9a 0x237c5fd84b68213 0x1fac572410d9062 0x4a63f48aea8243))) (q (q (w 0x2b94095c7eb15d5 0x54e0118acc829b 0x55e10c820f12d9 0x566531800714c9) (w 0x16420bbc0231439 0x121c6d2417d9536 0x6362a28734830f 0x64e6e580071d9d)) (q (w 0x65e2b685ad1d9d 0x1e2c31f86a30ce5 0x67635583568333 0x29f20d2c7e91209) (w 0x196a0d3ca7f000e 0x1f9c56c41ab8d46 0x3c20decadb0046 0x60c0c281390202))))))) (q (q (q (q (q (q (w 0x10e1ae80428387 0x76e11c823d0cf1 0x28ba0eec6b31d29 0x28ca0efca3b0fd6) (w 0x4720f1c9970b8a 0x1fa451d41e58dca 0x8e400987a483cf 0x12b426a41ed847a)) (q (w 0x79c0f142098a6e 0x886377865c83c7 0x8f411b86b50931 0x8f411b8862844b) (w 0x8ec00d8398845f 0x32f200dc2370026 0x1fac51d4235822e 0x8ee10c8f048473))) (q (q (w 0x241211ec55b0989 0xcac387424f8fd6 0x3d82128c6790ce6 0x319c65e425580fe) (w 0x2c72134c4e904b7 0x46c2c8426b8046 0x3c127427196e2 0x2240cd42759bfa)) (q (w 0x27743ef8eb48113 0xc0c2a04277936e 0x2c7a13dc2d305f2 0x84a147cadb0b76) (w 0xd740374213842a 0xa46373865680df 0x16b456d42958d66 0xa6e0b38d7a8533)))) (q (q (q (w 0x362030c0611c01 0x8c5c040d980fe 0xa3e147829915d6 0xa660e7843303ad) (w 0x16442c7848108ad 0x18fc0d542af8eea 0x3cb421c81988357 0x16ec56d42b38c7e)) (q (w 0xb063f58b188573 0x2832162c5650e21 0x22fc61442cf8ade 0xb4631d868d0cd2) (w 0x29cc2c385b302b1 0x5642dd8a6282b3 0xb7e07e840882b3 0x66433a80650479))) (q (q (w 0x1e2c2e086a30c7e 0x13a4633858e80cb 0xb9637380048333 0xb9e0b587950b55) (w 0xbae03a806d0ff9 0x11dc53887e702b1 0x59c1e142ed94ea 0x1c3a177c79506e6)) (q (w 0x1a9442442fd865e 0x14ac25243058c7e 0xf6c4da403b8076 0xbec096430b94ae) (w 0xbee15d812d87f2 0x4ee09d81410ff9 0x5063c984bd18f9 0xe5c1da82fd0ce9))))) (q (q (q (q (w 0xc5e1b58793061e 0xdac1cb83b7100d 0x8c419783c68633 0xc5a18dc7930512) (w 0xfe400c84c51a6e 0x1e4c4d083c70a8a 0x1d5c008836b0c7e 0x3e407b85810afa)) (q (w 0xed41cb43178b06 0x6218ec36b07f2 0x129414fc6f5053e 0xe3432d86590a52) (w 0x1e4c1878d11084a 0x1d5c16a800b0c7e 0x160c07c85810afa 0xc7418b8674863f))) (q (q (w 0x18fc3c980f7063e 0x6469b84c4862f 0xf1c2a28b8902ce 0x1ecc00889a10cea) (w 0xdac18b8761080a 0xc7616d87930c7e 0x196c32c8529053d 0x3cc6888391138e)) (q (w 0x101418e8319024e 0x10243d883ff0f66 0x1e4c16a83170ec2 0x3b2214fc36b0c7e) (w 0x1ba462e83179a82 0x97c34c8659060e 0x5c31f828901da 0x1ba417e4319853e)))) (q (q (q (w 0xf0c07683910cb2 0xdac079831b078e 0x26842a2829f002e 0x1e4c31f83190cea) (w 0x1964183839a863b 0x1ebc00c430784be 0x1384116431f927e 0x1d8418f87b50a0a)) (q (w 0xc6c0b380f9098a 0xc7418380ed02ba 0xc644d086750a8a 0x1e4c0088017053e) (w 0x343207cc36b0c7e 0xa7e130886f138e 0x19e4128828d0a0d 0x18fc3c9829f0e36))) (q (q (w 0x2c7218cc0f906d6 0x149c32b431d956e 0xb8c372808d0f9e 0x18c260831b0e1e) (w 0x50414689a10cea 0x18fc34c836b0f26 0x23ec0108908863f 0x861e480f9063e)) (q (w 0x271c18d82e30735 0x84130886f1976 0xcae1e5836b0c7e 0x8dc11c81e5145d) (w 0x1b9423c8656865b 0xcac14f8319063e 0x3e41b5863f065a 0xcae3f38aca863f)))))) (q (q (q (q (q (w 0xc3a196c32d146d 0xc6417180ed011a 0x110c1b58793143e 0x268218cc63f0d32) (w 0xa24118870d098a 0x21bc4e3839b05c6 0xc64010800904c2 0x8618f836b0c7e)) (q (w 0xfc4e3814108f1 0x18fc12f83070cb6 0x171a118c0f906d6 0x268466583cd0796) (w 0x18fc3c98141051a 0x1f8c557414186d6 0xc664808407060f 0x8407c8141120a))) (q (q (w 0xa7c1e685c68043 0x18fc010835910de 0x1f8c519402186d6 0x50651d832d080e) (w 0x8940f640218042 0x52112c239145e 0x1d842bd81650522 0x131403183c7080a)) (q (w 0x38fc076836b0ce2 0x84112863f07a6 0x24020b2c7070f26 0xa34130828f060e) (w 0x196c64284788473 0x1b9420382388523 0x19e414682910b0e 0x89431f80f902ca)))) (q (q (q (w 0x36d432b87930042 0x59433c828d0522 0x8411280f90c7e 0x98414841658f26) (w 0x19d4339828d08f6 0x8411280f90c7e 0x93c48342398f26 0xc1e1488261053f)) (q (w 0x2684031831b1711 0xdac31f8307051a 0x1e4c010822501f2 0x16e40b242258472) (w 0x860108239044a 0x23433983191585 0x97c23d85030a16 0x3e4148830704c2))) (q (q (w 0xdac01085790ec2 0x5060a087930c7e 0x5963c984c318f9 0x3c21287070de9) (w 0x36d4250839b0cb2 0xfe31f8479007e 0x241c56186e50631 0x195c130824f0a06)) (q (w 0x3b45e9803f0cb6 0x19cc0ed82890462 0x3e41b587930cf2 0x18fc01081650282) (w 0x5743e286f4807f 0x15fc07687610512 0x12841cd800f17a6 0x98432d8659138e))))) (q (q (q (q (w 0xdac3c9823108f6 0x18fc0b2814101f2 0x8401f84bf0976 0x8dc1178ea881f3) (w 0xfc25d80f9001a 0x18fc01081650282 0xfe2bf8c088043 0x98400784a10441)) (q (w 0x5062b6838081f3 0x5960d1861f03f9 0x76e12f842b0735 0x7f63da85090e1d) (w 0x1f42110c32b1591 0x55456242258c0a 0x2b92117cae514a6 0x26e2118ca49182e))) (q (q (w 0x34fc5dd4239841e 0x8601086a10d46 0x3732127c16d1a05 0x97e1b5823f0722) (w 0xa460918131053d 0xc1e4d28007134d 0xc6652380071491 0xc6e56b800715cd)) (q (w 0xc7e5c482db0f69 0x79205ac1270169 0xcae37280051b5a 0x802159c6a30565) (w 0xbd405341a18342 0xace33082b2814f 0x46205ac12f0169 0x180c0af41198446)))) (q (q (q (w 0x37635080dc825f 0x61a0afc7951b75 0x158c0cb41878ee2 0xbd63b88a42832f) (w 0x2420cec74d0339 0x1d3404640918d1a 0x14e10e8052811b 0x29ca166c3430599)) (q (w 0x75a196c9b5022e 0xbfe163829905fe 0x40a198c0071701 0xcce39986750642) (w 0x47e2fa861f023d 0x2efa19ec5610a9d 0xd06262801500be 0xd1e0d1819f04e9))) (q (q (w 0x2b3a1a5c2d3086d 0x75a1a6cadd000e 0x23621aac603085a 0xcca1abc5630ada) (w 0x19cc13082590142 0x1408e863f0f22 0xc5421040a18d42 0x3d441d685a10a72)) (q (w 0xd745998b2f1a5e 0x35e208ec14b0f12 0xc5676c88c7041e 0xcce03981150301) (w 0x27f21acc5751bf5 0x2ac0848ae90c46 0x1e0c0a585a086bf 0xd7c4468bfb0c1a)))))))) (q (q (q (q (w 0x3ba21afc9b514e6 0x1a1c016436596ce 0x52c6f48a8c86db 0x2ba452b85c5136a) (w 0x295c587802c86df 0xdf62dd8ad886e7 0x2ba41b7867f06e6 0x2a3411f8c3486df)) (q (w 0x1ae442689c50d76 0x45c2c884811a8e 0xc4078b710eea 0x3ba434388ed11ca) (w 0x2c0a1b9cac9161e 0x26d452b83731072 0xdbc56c85c50b82 0x134c0c0437395d2))) (q (q (w 0x29cc196877506ca 0x26d43418af7064e 0x2b6477488ed1066 0x32d4581802d1592) (w 0x17142e083731632 0x2ba452b8b0f15b2 0xb62d985bb06de 0x43444680ab1641)) (q (w 0xcb43ba85c11592 0x2ba40a5878906fa 0xf445398a8d0b66 0xb418583db07ae) (w 0xb65588b0f14ae 0xc6222807f0061 0xb02055c6971eb5 0x18040f4820d1c06)))) (q (q (w 0x26344ed856d0166 0x81c10c821508ce 0x60c30f86250202 0xc441589fd09d2) (w 0xd7c0a5807f1696 0x2c8422385c5136a 0xc60168a370c1a 0x1dc4611893b0cc5)) (w 0x2ac45878af71a8e 0x1e98996 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,6235476935654773530676),(2,1085497268072390852),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,959367887847710748),(14,7010591510957722427527),(15,1026930677478531177),(16,127008962437301),(17,2072663),(18,1040432131384615062),(19,1139543212245557417),(20,76473745654667421163258044),(21,8892168410377017901201),(22,138555176222760),(23,1072086601907026440054445768709),(24,76171514118641237826805815),(27,7674732831760427630725),(29,116561655931021),(31,9335160511064878801074),(33,287228385538451353318900047892),(34,9335137999664482746569),(35,3800421132487614603289),(36,139103456428220),(37,76473450461726243993059496),(38,103366442377268),(39,1261048029516054545),(41,549700692145365843257385468049),(44,1035937873914699881),(48,609136625549358428175966994583),(50,75264413961647174641696928),(51,59847953106111429574983815),(53,9335043392732535292066),(55,2352974937655355013874126740987924),(56,1130507972356915350),(59,8892407117650882560162),(60,131956026753228),(62,14228004948),(64,1117015316825890936),(65,1035953267077488745),(66,626453277218428258123119820824),(67,6383334645262242160775),(68,62871558931741709610090631),(69,1035920281728655465),(70,626473528865958842727098843298),(71,16107765832),(72,99135717629532080812924953),(73,9335115476717939228741),(74,9335174030110769250472),(75,1032518465439133596883513319444),(77,15301746788),(78,1071984270166769830),(80,4888650045273899197649841059971253),(81,16107421726),(82,8194856082979735404881305390972934),(83,1207024624592855044),(85,89464237222577361335427080),(90,959366236432547864),(91,16107864148),(92,16644735060),(93,5984004101564573910334227410468870),(95,20771540451175995845739499869350428694),(96,1139543211641364661),(98,136903425425432),(102,626472924403044530714580517032),(104,108202661339699891323461673),(105,30528992889953937791459348),(106,4685864838128457687048),(107,876630),(108,2454463750953809491419386186244116),(109,9335137989765656592546),(110,9076883578784258318534),(114,1107986675685154966),(117,1261048029516038161),(118,102266259734690),(119,2150098843603716459575852614696964),(120,74355727132377067642077332),(122,9335079421529151479956),(124,76473007717344430653874309),(125,100067639189659),(126,117661972979867),(127,968373436358566035),(129,609138438975003871658447847592),(130,9113547359708362563741),(132,11437553313092724842521),(133,48060594305461619596001413),(134,583944150102290214421471279212986682753044),(140,932349587141869713),(142,68623545440669773027871412581386518553),(143,120410483187869),(144,131955757670486),(146,959367336615452819),(148,14362288214),(149,14362222678),(150,105016045478050),(151,1139543211775336593),(157,14647012049144898576388),(160,7563957790076728098952),(166,16107880534),(167,139103052660764),(168,1396185707164639254),(169,139102583947348),(170,10330568534579856269337),(171,86871082541081),(172,136901278269492),(173,1085489570752225425),(174,74357830281905344559308966),(175,7932955736241568268447),(176,1387155418165714973),(178,8080390062947265814670),(186,626464157218677831915835392145),(187,16980295843),(188,596758434119231254397359390888),(189,1491011),(190,102767107283330293897535508),(195,107598382910852910686052425),(196,1139547059999326328),(197,8892393615649570152624),(198,8892393607403165769904),(199,1080989268317118505),(201,9335034403677772824780),(202,1567320846287626268),(203,981902930293694548),(204,2352987321288095131052189881147412),(205,62870046294216368882516103),(206,76473819441644812828483746),(208,67102393593621030745907342),(210,80273342496889),(211,1139528367697477686),(212,950363987329343654),(213,1121523316177797284),(214,9335137989765186732189),(215,544759510679549850211432243333),(217,9335097462319832858797),(218,368942706067040740581455372310),(219,262470492369558262365773406226),(220,9150485859658302169097),(221,5131994375935777747448446611333268),(222,14227791956),(223,1139543212245672124),(225,5679683811139136151643346337734664),(237,9335083925129450070164),(238,616566985794377865346520776836),(239,1966243),(241,1335320),(242,1139543212379906212),(243,1335417),(244,3791469726261575373928103109942268858806493209),(245,62871189992352237745176712),(246,9076843046386605293731),(247,18135842811238431282331656),(249,12544308439912179998740),(254,9298289548613519884462),(260,7261914762440218286556985017573444),(262,851279847053607069),(265,238710573406298120),(269,8707908163813708112085),(272,16913072200),(274,9335178530960543686844),(276,8117288054694178029629),(278,76171182117838041390874820),(279,693318965445097107533647306777),(280,732933046702085125956226564104),(281,51081285320315832667643977),(282,12544240880419003080729),(284,711654505246326809),(285,1261030437329993745),(286,8117531272716978749574),(295,8523364137141049639047),(296,74357793388417197140459718),(298,84627943648308485461057558),(301,1265567026333163540),(302,828761848849604741),(303,49186425769945149968253061026277564424),(305,810742502202318980),(306,1026915284316102788),(308,250090185208498719256916205588),(309,136347764326487),(310,30528513220540634679640072),(312,15385107021764349042717),(313,1396172513025081391),(314,8855419053362740609158),(315,10330879326390558826518),(316,10847144907794660253702),(317,1085495068981567653),(319,1139527816062607517),(327,1032276),(328,1080963426908545158),(329,1035923583082487942),(330,9187564042126802657476),(332,623988277361513036796581281932),(333,968374535333118078),(334,1010191111911895880212456988738),(335,131951194325124),(343,841892323337306908084872323092),(345,1121527164602982526),(347,139102516584605),(348,16711139412),(354,4888652519338559649412119413268620),(355,98967322140813),(356,1107989974287311011),(357,105015844151461),(358,3837107434709196111889),(359,9335137996364336988305),(360,2393579379407060383555913190260761),(363,15385039467770274029593),(366,12544348975607361216585),(367,9076816015442857910427),(368,31133566511758590756855849),(369,1139514621721690274),(370,1085494519158907076),(371,8191322758108935544991),(372,11474338740137988890665),(373,14647043593583743614985),(374,1474612),(375,968375087236694163),(376,307042983687519092713074475045),(377,860291444757594268),(378,107598235323386772274618404),(379,6678405983748827086872),(381,472950223541155074972583215240),(382,131957436039359),(383,623988277361495025147052269716),(386,1139537714687090857),(387,1139528367697231896),(388,1387155418031472669),(391,5071174397523272421231499501068471),(393,42041541452770861791971978035911262343),(394,381137188442555345302486321619663143116825),(395,16913465584),(396,1139528367697362984),(397,1139547059529613432),(398,16913465468),(399,9298289548613520146631),(403,9187509989583680348329),(405,76473450461726246140805320),(408,8120885333),(409,10330559509787341668357),(412,4612235516961259692061),(413,40878608940755437874414784485063458949),(414,8892402622299001897102),(416,36890417828779555712522323762173157526),(419,72543150154257864512987270),(421,138551150108828),(422,1139536064413335652),(426,9334867740801054703756),(427,981899631154831432),(428,8892118861433455886476),(435,76473782548131927001776290),(436,64382089111547529435299997),(438,51081285320316932179271753),(442,837769598330101906),(444,1031427681043259561),(445,1693419987324559413),(447,1387141674136010772),(451,16711139352),(452,1139543212245614780),(464,99135754523020228232028167),(465,626467786025566774630070681732),(466,1387137825308483604),(467,1396149973036613654),(478,855785096552431766),(482,9076653869361651949718),(489,8892375605650314944687),(501,626470506366937855769185632413),(504,1819524075560099884),(507,262470492295739760873408970758),(515,136904768413877),(516,1108009767241474203),(519,9335079423179291426973),(522,11437445230550093045801),(525,702630816807034901),(526,15089819494548301324294),(527,824248351939559476),(529,1135039055814598697),(538,138551150149788),(545,860288145685758111),(553,8855121760255218360344),(558,67102098387169056237207694),(560,1085497268139008145),(563,1135026966690889852),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(594,954875284611965060),(602,4353814437603907461145),(610,963883583378350214),(611,1035941177416278159),(615,1085497268139057319),(628,84628017435285879810891796),(630,76473745654667421163258040),(636,1117014217448464504),(639,15053020595190753755202),(641,923326993851793540),(643,932334193106534532),(645,986377388634980484),(649,9076626847213997441172),(653,136905304703000),(654,74959267587872811111186552),(658,1085498367650930864),(669,6789226074075533926550),(682,57732997103667068974366868),(690,72845418376549429549342860),(706,981902380739747986),(713,309517654471344368206515503124),(731,31133049917330841174982676),(735,128452648465125391567962180),(745,9150409306713055330424),(760,1085489570752618656),(772,4807448595150206818313201607319620),(787,1139531116677685405),(798,4503148070659668846165739286274198),(800,15436906723),(821,40878608940755437874414784485063458950),(823,8560320698774472663204),(829,9335137996365947764900),(844,9335097462319832539309),(866,107598678058758090038738980),(874,10920940921525658525704),(875,1878047778421514265),(876,277330608654923736974124138512),(890,1135039063399170220),(903,131957436039342),(904,131407076245678),(909,609126650177158998776142250116),(949,107599010100150317097787465),(955,15436030071),(977,1085469776657326242),(981,1121523316176773159),(982,9150287705672744869909),(986,138555311210682),(989,1535774205734699037),(990,119688268305299409180672066),(1007,702645113209921557),(1021,1769950938648330244),(1022,1787965337157812228),(1025,1823994134176776196),(1029,93391733318650081631698956),(1030,1261023840260227080),(1031,3547445),(1032,1873515038850056200),(1034,5071218964876397398796687138766994),(1035,3219725),(1048,3514649),(1049,3547417),(1052,136904701313193),(1053,3416349),(1056,3547421),(1058,9076874545743393079471),(1061,138555109138552),(1063,8892285521561394913412),(1067,1117012568382251128),(1075,3547433),(1080,1026913082473914473),(1086,2531609),(1095,3547447),(1096,85770027409433),(1098,1116994424628510761),(1101,1112492474403037332),(1108,1085488470368190623),(1109,16913465464),(1111,1966205),(1118,3481929),(1121,1139543212245459120),(1123,14610298737421724516418),(1126,11363757332347545362452),(1135,3514709),(1137,9076626847213997645974),(1139,13909313428480787251208),(1150,12214837302),(1152,1134987379439861884),(1154,80273342496894),(1156,963850593599782998),(1157,10470006812),(1159,3416421),(1160,3481957),(1165,3481959),(1168,139102919237789),(1169,684627416702812184),(1173,9224480048822248685746),(1175,8191210140077751648279),(1177,71937838568131166416920721),(1179,657604719426961424),(1182,31133566489239492302766102),(1186,626473526762809314453939830934),(1196,68915560935102388437680265),(1200,1117012568181407864),(1226,954875284611965093),(1245,139104999669917),(1258,15089828501747556081668),(1263,1139543212446818480),(1268,711649014467035166),(1280,1121500773102297223),(1282,611612505554079163135789801636),(1284,824258248953725061),(1287,72845344589573134576918664),(1295,8523224525002509770911),(1302,1121531563320213673),(1304,121509860581523),(1327,125358553636981),(1339,136904701305001),(1354,1139543212245295261),(1357,1026930674659663941),(1359,9076883578782177681577),(1363,257517825001475639486164705288),(1365,9224493560170953719986),(1367,1116972980930379896),(1369,1026930674659958889),(1377,8892407130847169839230),(1385,5111761501465225093730987721425028),(1393,63475357754257671850197139),(1412,13489913976),(1430,11363577188362450542617),(1431,3383639),(1433,3383607),(1436,7564052382712138514580),(1438,16711139400),(1441,2810137),(1446,9335137999113988718718),(1447,131951596920856),(1450,139104798736604),(1458,1391646373744869408),(1463,136901412061238),(1464,3416405),(1467,136903023714438),(1470,846777897163399315),(1472,2064505),(1476,131957435981998),(1477,3416373),(1479,1139543211641512124),(1480,1139543210634739869),(1482,8892393620597372477615),(1486,2924885),(1490,3136252766445698842644),(1491,1121531562716209321),(1495,3383655),(1496,2941285),(1497,9335137999664684245200),(1498,522466313918402277334697787524),(1499,139102919516314),(1500,136355549012088),(1501,16644964472),(1502,139104999612573),(1507,7932928714643804045462),(1511,1396185707164614694),(1514,900803498021822473),(1516,8449437548707872874653),(1520,828762948898160788),(1523,11437512784544503373843),(1525,9335097462319832735908),(1526,11437512784544503603238),(1529,1878056576125411396),(1531,9224412492627606724791),(1533,3514711),(1537,10201538584),(1542,15790975923781733097497),(1544,1085498367650955437),(1549,3514697),(1553,1531279404817883209),(1556,99135643779503741924089881),(1560,846777897297813668),(1562,11363577185613537116185),(1563,1121496924677243028),(1568,1139510222534189204),(1570,1261083214357930004),(1574,1121499673590669445),(1575,7379454324941129851014),(1576,828761849185280148),(1578,38386530966984125631946777),(1581,1481748054784114708),(1582,1121499673590669476),(1583,756683907134595081),(1584,1121500773102297238),(1589,3481897),(1591,1265576372316192790),(1594,89464347903039054343880729),(1595,15975263202941212065817),(1603,7748766872050519959116362566647870),(1606,62870636653085369849487502),(1608,72845455256526777146785932),(1611,9076626847213795205143),(1612,66499000599473590939918484),(1620,7822122132367738052740),(1621,89464347903039054343864345),(1622,1139511872942645421),(1625,2150128559605231334346751075393563),(1626,136905372786872),(1627,12819210398),(1628,1121523316177813670),(1629,963857191877664901),(1630,1531279404348022804),(1631,9150553435095270719608),(1639,13208332683068834390054),(1641,314470321470415540720478142508),(1646,2924825),(1652,1878069770868924493),(1655,846777897163235461),(1658,1139548160853319868),(1661,9076843046387410083975),(1665,8523224525002509566087),(1668,75264044810566526567694486),(1669,16644022392),(1670,8449437547608159715461),(1672,8523251547150365401238),(1678,1540287703718486089),(1680,1080961229026295973),(1684,4361173682034490242070852326752391),(1686,954848893111279751),(1687,1540278906014588953),(1688,16107372568),(1689,10201571352),(1693,113648325103574745883770921),(1695,1966201),(1697,1130533264211607716),(1699,9298185943824139460677),(1700,125355601207437),(1703,846777897163571333),(1704,102762421323924269040902169),(1705,1265562078530797588),(1706,27808430103891370167140360),(1707,1878064821992718356),(1708,76472970796818191319736488),(1709,3456759802610970293228846808983953707041439748),(1714,10330559504839942021139),(1716,1026918033095172228),(1719,99135643833552435346219033),(1721,119860593524862),(1722,1878047778421514260),(1728,74960337607122626161082516),(1735,1139542110049312935),(1746,107598678076773038438522948),(1748,9335043396581295685780),(1753,99135754491495030974652441),(1754,108312969494662),(1755,10330505466592283009044),(1756,257506036793989633953746812936),(1765,981902380337037398),(1768,1950076232515371016),(1777,1139543212245352635),(1779,75264044833085625088704680),(1782,1265575273140232260),(1792,609136625549358428175966994566),(1793,72845455265533977341075596),(1796,11437512780695877181465),(1797,12101960372664677203976),(1800,7674638256168252850309),(1802,138555311210687),(1804,16107503656),(1805,131952670646312),(1808,16644374568),(1809,11275313192),(1813,1139548160853319900),(1814,16912810024),(1818,7010591510958125006983),(1822,68915560935102388437680260),(1823,8892375604550803300525),(1827,1121531563320582328),(1828,1121526065091354820),(1832,609136019573626447386241253544),(1834,136904701681848),(1842,3800484189480675475476),(1845,1035925232349929606),(1852,136905372393641),(1853,27808430103891370167156756),(1855,8597029514596345782420),(1857,257522057164172478927826354196),(1864,7637807826662960914582),(1875,9335137996365948010660),(1877,7932955736241568268438),(1880,1693419988264484949),(1882,1261023840260243476),(1891,138552693104724),(1897,131957436039345),(1903,4649007398022665568286),(1905,71335183677961894102401192),(1908,1540287703248609302),(1919,12214804599),(1926,215421516141055859897210675204),(1927,1139548160517439645),(1928,1085489569745600669),(1930,1261055726500126728),(1948,139104060407987),(1962,584377824689863854081204355269),(1963,9076870068535266394151),(1964,963883583378350217),(1966,9076870068535266394247),(1973,954875284611965077),(1979,67102725612504056029503623),(1984,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e4061828b08b9 0x12a44c68e0100c2 0x60c69782070432 0x52c1cf883117f6) (w 0x186351863f0f16 0x60c0ae82071eed 0x23b43f588331632 0x12a42a28d2f098a)) (q (w 0xe9c1338cb90cea 0x18fc3518061111a 0x52c223839f0b32 0x18606a89fd0f16) (w 0x90c430890f05e9 0x1d241b180ef0daa 0x35634b83ab074e 0x35bc2d0851503d1))) (q (q (w 0x2dc445e8bfb1846 0x354444888b111a 0x2a9c08a81070956 0x2bdc6a3869704d2) (w 0x11c03f8b0300c2 0x16ec4da8ad90296 0x2ac458784470b8a 0x132c3c4802d052e)) (q (w 0x2e92018cb210062 0x2ba2030c0d30e92 0x170456480310b66 0x24f450f8b028063) (w 0x834289813902de 0x276c11f800b0012 0x44461b8e3d072e 0x1e3c4da8a370202)))) (q (q (q (w 0x5641b583cd15d2 0x108c63a40d595ee 0x2c0c1e18cb504ce 0x22f40c080910272) (w 0x238446e883310ce 0x351c34b80d5197a 0x1fc3c7829715ee 0x17144da802d1592)) (q (w 0x16ec56c85b315d2 0x2a340ac836b079a 0x2f6469640d58062 0x27f414980f10886) (w 0x5141e288e30786 0xdac4da8a370272 0x24cc4fe40ef8042 0xd0c1338f15131a))) (q (q (w 0xa9c1518845066a 0xe5c4ed823f041a 0x6040808111186e 0x3ba4597882b10be) (w 0x84581868d01de 0x5641e6836b01aa 0x2a343c78297146e 0xb4564807f0062)) (q (w 0x16cc57485c5136a 0x95206ac5bb15b2 0xfda077cee91686 0x34746d981f30a6a) (w 0x2dc459788bd0b22 0x1a34416882b105e 0x316c04840f1895e 0x56630983f68123))))) (q (q (q (q (w 0x2cbc2c78d1d0b96 0x5be45c88b716e2 0x65464386f90ab1 0x25941d2858f07e2) (w 0x2fec4078b711236 0x167447688e511d2 0x12bc3c2868d0eea 0x6543078158832b)) (q (w 0x12bc346816f1b66 0x120c0778149027e 0x2c8408b87750122 0x235447c80eb042a) (w 0x24424489d51006 0x4fc0a480f1030a 0x2ac45878b0301de 0x16cc574802d00fe))) (q (q (w 0x1dd42e289b5022e 0x119a078c5bb15b2 0x19d40b28ed30282 0x3d64146805f00c6) (w 0x2a343c7825116ee 0x3c431f86a30062 0x4fe56485b301aa 0x47c23386e702f1)) (q (w 0xb414b813f0aea 0x3c431f86a306ee 0x14a09fcac901aa 0x1c1c6088675076e) (w 0x158c312878f196a 0x8b401b84a48283 0x14042b180c90282 0x26344ed89fd027e)))) (q (q (q (w 0x28dc10c8215041e 0xc454685c5136a 0x3c431f86a30b76 0xde1038ac901aa) (w 0x87c55585df035d 0x75417f80fd0812 0xd6c4ed840d007a 0xe14109837f04c6)) (q (w 0x392411f82c70606 0x163c24085e30356 0x20b45c58b710b22 0x3c431f8037030a) (w 0xc4546878f052e 0x16cc0168ac900fe 0x17144da811706ee 0x16ec56c80d50eea))) (q (q (w 0x351c12380608063 0x35408b803115ee 0x26d401685bb15b2 0x31da016cac90b8a) (w 0x8d406988e10e92 0x942018c117048e 0x17040164037898a 0x68c2fa85e080c3)) (q (w 0x1841988b1c81a7 0x14040048ad281ab 0x3c631f82511c02 0x2f1a09fc0610639) (w 0x8546aa414186d6 0x56612d81848293 0x2baa0b7c07f04d9 0x103c57441958fce)))))) (q (q (q (q (q (w 0xc45328643032a 0x5bc4e641a3852e 0x12a403341d58346 0x27bc13381391302) (w 0xeac11d8c2919f6 0x22f44848e09179e 0x4c4091888f1066 0x32f46d488e111ba)) (q (w 0x193c56f8749047e 0x1dc434b81870c92 0x1f4c36d8049090e 0x29940b789cd085a) (w 0x19e22387830062 0x7a648988df1979 0x27343018aeb00ce 0xf343cd8a7f02de))) (q (q (w 0x299457481d50f3a 0x161c0b985c70062 0x17a436c40678996 0x163416e853303ab) (w 0x237c11d8d6f1852 0x245448988331836 0x17940ea41f3890e 0x145c236859283ab)) (q (w 0xba11ac4870ed6 0x234440b87fb0152 0x4f40ea82350ab2 0x27340d183cd14fe) (w 0x30a410a80510a66 0x60411d86d51ade 0x20cc43388bd030a 0x121c34b88e111ba)))) (q (q (q (w 0xc453285c700fe 0x5cc03387f103e6 0x2a6457085870996 0x3d44e6402f997a) (w 0x2ba401781010222 0xc45328297032a 0xd44015402f8c86 0x5146378f148057)) (q (w 0x3f407d876080a3 0x2a60588c9080cf 0x356207dc547098d 0x2d941c140fd8712) (w 0x372a09ec35d082e 0x2b320c0c5f30bfe 0x1a8471f41a3805e 0x72470141f38c7e))) (q (q (w 0x726063821d0402 0x326211ac7e715f1 0x35456c423b8bee 0xba420a424395d2) (w 0x34e30f80d2848f 0x9b60ff854b03f5 0xa8e575833115b5 0xb0602b80550779)) (q (w 0x2b72174c36705d9 0x445bb42ff8046 0x6741958e2a8617 0xcac04a4305860a) (w 0x16ec2d981a6865b 0xd6c47e8a8c86b7 0xd7e020884e86b7 0x129432c82611dc5))))) (q (q (q (q (w 0x1314280822d0dea 0x19d433982d30516 0x3b8a081c63f0206 0x12c01442618dea) (w 0xda014c0211cf2 0xc0c13185010012 0x1e2c72481ab045a 0x3a01bc6a30c7e)) (q (w 0xecc72a404b8942 0x16143da8761045b 0x1294130800b05aa 0x2ddc01b85010a12) (w 0x19cc01085bb0b82 0x1e2c3518675051a 0x8b4555428b8c7e 0xb5400581fd0b0a))) (q (q (w 0x1404284826115a6 0x1e2c33c82510512 0x16ec01086a30c7e 0x14a413041fd8b82) (w 0x7f45c482d31dc6 0x1a8c31f85c1006e 0xd6c2d9828b0042 0x8c43d584d8806f)) (q (w 0x1fc36b88611172 0x12045728a490d3a 0xdfa0fecabb159a 0x27345c586030452) (w 0x36e41098861040e 0x8fc163803d054e 0x1a740fe81ab0746 0x2b3455d811700fe)))) (q (q (q (w 0x269c1a285bb0b82 0x17140118ae51492 0x1a8c31f85b3006e 0xde1ad802105da) (w 0x254066821b0051 0x84351863f0dca 0x26dc08b8ada8053 0x1f9c0aa89b6819b)) (q (w 0x55644188310442 0x10641bf87e70199 0x3340aa8e22819b 0x1f9c4ff40cd832a) (w 0x33617680cd02ab 0x684007854701b9 0x1ecc18740dd8bea 0x37421a860b032b))) (q (q (w 0x8431f86330c56 0x7f610f829881bb 0x86e17683391215 0x291c55c807f0425) (w 0x1e8410d89cb134a 0x3740fe8435061e 0x17142d980cd0886 0xb1c01e80ed0b82)) (q (w 0x1b6c3748237047e 0x39240d581dd052a 0xf4c01082ed0f16 0xa4030863f0d46) (w 0xd7c0bc403d8b76 0x1c8403240cd8cb2 0x3762d986310c6a 0x19e400783b50329))))))) (q (q (q (q (q (q (w 0x19411e84350a92 0x18fc3c582990c6e 0x5e600480210d46 0x8820cac7e715b5) (w 0x35d4416818518be 0x89c0ca8d33022e 0x77610382ed086a 0x12c38387e70565)) (q (w 0x2ddc65c404b8f66 0x102c2c283b50a12 0x5e40ee804b1556 0x32d42e284810052) (w 0x2c1b88f6b0076 0x37437384a50012 0x33437480ed05be 0x17040f683d30042))) (q (q (w 0x1e2c31f85b30d46 0x1ecc2eb8aaa8097 0x2fdc1ff81cc81bb 0x18cc06e85850c16) (w 0xdc400582df0096 0x1b9c0768f6b094a 0xec0f680cd0dd2 0x843c585c10b66)) (q (w 0xa431f86a307a6 0xa403085bb007a 0xd6c53b835b006e 0x29f41198a7e8053) (w 0x2a142dd85b316de 0x29dc54480291502 0x1fc40118a8c806f 0xf630187d28077)))) (q (q (q (w 0x1dc40c28d571059 0x3362d98a7e8097 0x35206ec37707b9 0x33454480070fe2) (w 0x16bc01d8a7e819b 0xee0668a7d1512 0x2aa066c5b31575 0x53c1a2809710c2)) (q (w 0x25e066807f0062 0xbb404b811700f9 0x26c2e0818f0046 0x25c2d98318812f) (w 0x2ae2d98306812f 0x171401b8029012e 0x273204bc7f100c2 0x103c066c9cb000e))) (q (q (w 0xa404b83cd0b66 0x1fc4030803b006e 0x20c410a81c2812f 0x34245ea825f10ca) (w 0x4dc62780f301d2 0xbe431986311a5a 0x35641cb8de71a92 0xdac0d88c31189a)) (q (w 0xc1c18c84070cfe 0x3a62e283cd0b66 0x287c65d8ca91c79 0x16cc07482e311c6) (w 0x17143c583cd06d6 0x2aea074c1b10b82 0x2b741838acd0062 0xc404740f38632))))) (q (q (q (q (w 0xbb470c807d0136 0xa404b80e91a62 0xec2e2803703be 0x16ec3f880610b82) (w 0xc42dd8ad480fb 0x17142e089b1158a 0x23e52982ed15e6 0x52204bc7e71635)) (q (w 0x340a04dc5ed0222 0x31345be829f02d2 0xf340ef8a1f041a 0x107414e40e986d6) (w 0xb742c883a11852 0x20bc5b88ce9117a 0x3a44fc822f105a 0x1c030809b13ae))) (q (q (w 0x2c1c55485b315ca 0x2bcc2438771031e 0x17045628a5300fe 0x146c2dd8ad5011e) (w 0xec01b802900fa 0xee3f88060806f 0xbb203ec7e700c1 0x6f4566408f880e)) (q (w 0x2b2c01889b68137 0x3ca074ca5915f2 0xda09bc2ed0046 0x1f9c0744179996a) (w 0xa404d813700c2 0x101c17685bb0b8a 0x5e41e880370d4e 0xa61ad85b30b82)))) (q (q (q (w 0x1b7c3a2846d0f81 0x75446a85590ed6 0x35bc1d084ab083a 0x22f4488895d1852) (w 0x1a5c3b888dd11be 0x8c55d40378432 0x12fc04e40e99592 0xf5c41c41378e0e)) (q (w 0x45c0868c0c82f3 0x5ec2e289b70296 0x1db43c48b13073e 0x2b2c176800701aa) (w 0x2bac0bc80290b82 0x35435388ae821b 0x3520decaeb000e 0x70e5758007115e))) (q (q (w 0x2a6c1728ac30565 0xb7c59c41d58902 0x2b0c076820d05ca 0x19431f8e3f0e12) (w 0x162c61485e315f2 0x81c2ba811f03aa 0x60c080898f13fe 0x1fc274804f00a2)) (q (w 0x161c51d878b1596 0x6f400380d50eda 0x23a445e88e516e2 0x168c476883304ee) (w 0x2964575814b0f12 0x70c0b98029021a 0x179476f40518b82 0x75407841838bd2)))))) (q (q (q (q (q (w 0x1e2c611858b15f2 0x1db42c38029073e 0x434575800701aa 0x32419e41c39596) (w 0x13c6b98ac3131e 0x238410f88331e22 0x172430881c313fe 0x183425481bd0296)) (q (w 0x2b2c0cc87df115e 0x43452c80510b82 0x1c06a876d0052 0x3c520eac17315d6) (w 0x75430d81b71bda 0x664083841d1206 0x1db4589839f02f6 0x1fc014800701aa))) (q (q (w 0x12c4255810d14b2 0x1442e08aeb1596 0x16445f381b683ab 0x20ac20e8b711666) (w 0xc5427f8445105a 0x7542f485e50306 0x1e24589839f02f6 0x296400380d50eda)) (q (w 0x12c42558029021a 0x1442e08aeb1596 0x70c2e481b68307 0x41c3fe87bd0b16) (w 0x20cc5b8833309d2 0x60c2d088ed11ca 0x170456584ab0962 0x52c0de80510952)))) (q (q (q (w 0x1e24589839f02f6 0x2bac00380d50eda 0xe1c014810d14b2 0x17a42f2811c80a3) (w 0x1bc0cc882b0482 0x1db41cf817b04aa 0x45c0a5800701aa 0x2bac58989b7167a)) (q (w 0x43452c805105da 0xc4a028c5c50052 0x2e243878e010a02 0x16cc028406f8c7e) (w 0x4363f380518572 0x16ec055411d936a 0x43403040ab823a 0x2ae2e280aa823b))) (q (q (w 0xe7c3c5870d00dd 0x6aa037c6a30052 0xbfc57b41838cde 0x6de00a82748333) (w 0x37420b7c11102dd 0x1ef461188e1006e 0x2a9c25584b10ffa 0x9a42438115020e)) (q (w 0x17d40db403795e6 0x2b72083c6011462 0xcec56941158346 0x15da081c63f0206) (w 0x241a381cf015a 0x294c3478a4a8347 0x18fc0c1418f831e 0xc7c07841838d46))))) (q (q (q (q (w 0x16140c1838b1556 0x19ac00881030a0a 0xe7c351863f07ae 0x1f4a078c78b0052) (w 0x2fac37785ff071a 0x1c343d781928207 0x2052035c06b0f9e 0xe3403585f30f86)) (q (w 0x12940d58e490716 0x2407886990206 0xa41cf866b0022 0x1a8c3c581ed0c7e) (w 0x8c08e401187ae 0x2aea035c5b3159a 0x29242e0832d022a 0x18401185b30156))) (q (q (w 0x1e2c3538ba7021a 0x4415940f185da 0x4543f580119caa 0x16cc55d8a4915ca) (w 0x5e407880ab0b82 0x63c01b410385da 0x2c1c0a5839f02f6 0x443f88ac500fe)) (q (w 0x166405580290b82 0x1c0308e1b0fce 0xbb40bc806b0206 0x3a2008c5bb01e2) (w 0x24ba01bc7b70b82 0x2fb41d689ef0876 0x1ae3c1835d0212 0x48201bc5b3006d)))) (q (q (q (w 0x2ec13c40e98046 0x4f4138830d105a 0x45c1cf817b042a 0x372c30f83408177) (w 0x6b445486eb153e 0x334301821f07d6 0x4e40a380e90176 0x111c0a88bcf17ce)) (q (w 0x2b340798115090e 0x198408489ef0b76 0xdc265835d0f16 0x8c56e8773143a) (w 0x1e0c00880ab02e6 0xb5c56640bb8052 0x8c56e80370b76 0x2ec44480ab0022))) (q (q (w 0xc2c1ba40bb80a2 0x1f3c555825107f6 0x64c3d785d91c56 0xe7c31780650a92) (w 0x2ec351863f0052 0x1963c5801106ee 0x814599810913dd 0x3d7402f887b05fa)) (q (w 0x10345bb8b2d00c6 0x38ac03387cf04a2 0xa41cf81930f5e 0x14456686a30c7e) (w 0x441bb80230176 0x17e032878b0156 0x151c2a28f5700d5 0x99c2a6806a80c7)))))))) (q (q (q (q (q (q (q (w 0x2ccc0318cb90ce6 0x1f3c2068b2d10f6 0xa41cf878b00ce 0x8c56686a30c7e) (w 0x1ae055801106ee 0x1c3433a828107b9 0x17c03587b101da 0x2874014839f00ca)) (q (w 0x1a8c31f81b31caa 0xddc01180bb00a2 0x1e2c05581730022 0x3b8c182812080bf) (w 0x6cc028805f0dde 0x8c351863f143a 0xdc265801106ee 0x3d54724405f8176))) (q (q (w 0x1ba032c6a30c7e 0x18c65c86730556 0x8fc61a887b1666 0x1a8c31f80290f16) (w 0x441bb8023159a 0x9b44f740638156 0x2aac08483750802 0x23842c28171111e)) (q (w 0x12942c6800b0012 0x19c03181ab0902 0x18ac02880650f86 0x17fc319832b0302) (w 0x395402f85e30be6 0xe7c3c58acd022e 0x441bb80230052 0xdc26580ab02e6)))) (q (q (q (w 0x16cc2dd80bb0c7e 0x21f4466400b823a 0x1064021846902fe 0x3543ba81170296) (w 0xf5c1764011800e 0xde011814c8053 0x16cc55d800700f9 0x170456585bb1572)) (q (w 0xae0158e108087 0x146247824d1d05 0x26202fcd4f05d9 0xbb2031c0e71c22) (w 0x8c71640658266 0x19e71085b31492 0x37a035cc6105d9 0xbb2037c201025a))) (q (q (w 0x65c31b40ab989a 0x53c11186230c4e 0xbb205dc1530362 0x94c17640e98852) (w 0x40e1ca82ec81e3 0xbb2084c39905d9 0xf14176410d84ba 0x4ce1cb82ec823b)) (q (w 0xbb209ec3cd05d9 0x4c417641478736 0x48e09182ec8263 0xbb2093c12705d9) (w 0x95c1764135826a 0x5461e482ec829f 0xbb20b8c36b05d9 0x9641764179884a))))) (q (q (q (q (w 0x60e1bb83e482ff 0x98a0c7c37707c1 0x10b4176419786ee 0x6de21582ec8357) (w 0xbb20decc3105d9 0x83417641c398ba 0x75661b82ec839f 0xbb20eeccef05d9)) (q (w 0x314417641ed995a 0x80617182ec83fb 0xbb2102c51305d9 0x3434176420d91c6) (w 0x3fe07f82ec8427 0xbb210dca0905d9 0x3604176422192b2 0x8b66c782ec8453))) (q (q (w 0xbb2117c36905d9 0x28041764231977a 0x8f668482ec8467 0xbb2126cbd905d9) (w 0x2a54176425197c2 0x95649082ec84a7 0xbb212bc2b705d9 0x31041764259928a)) (q (w 0x97e68882ec84bb 0xbb2130c2f705d9 0x15541764025804a 0x9a65be82ec84c7) (w 0xbb2136c37905d9 0x281417642719136 0x9de19382ec84eb 0xbb213cc27f05d9)))) (q (q (q (w 0x21417640f581ea 0x9fe1bb82f2810b 0xbb2144ce7f05d9 0x36c17640c18182) (w 0x6e00d82ec81b7 0xbb207cc0f905d9 0x2d417641db83b6 0xa2e14882ec816b)) (q (w 0xbb2010c02105d9 0xd5417640a18142 0x5060a082ec851b 0xbb207ec0fd05d9) (w 0x2c56841f383e6 0x2e746a8429195ae 0x1f3c36d85e3030e 0x1c56f42958f9a))) (q (q (w 0xca407342918522 0xa660e782270642 0x28ca14ecdb7158d 0x87c78842a783ce) (w 0xace0cf829e8557 0x422003c00701a9 0x15d403140d58ea6 0x1dd45b8858e80c7)) (q (w 0x273401e8ae8856f 0xf620684170832 0x4a415cc5c515cd 0xb560118128858f) (w 0x2b9a16ecb950401 0x45c07542df8046 0x2b409881d685c7 0x46e08d82ae83af)))))) (q (q (q (q (q (w 0x1f4a157c7e7000d 0x44465e42e58356 0xbce2ff8b8e85db 0x48217bc61d12c1) (w 0x111c5754121945a 0x26ec14a80cc85f3 0x2c3cb82910d06 0xa543a68120852b)) (q (w 0x16ec0118acd15d6 0x171418341218052 0x4862dd834d0242 0x8c14ac12915cd) (w 0xb5418d41218242 0xc1c2dd89b285fb 0x7a608881e885ff 0x1e8c35f84cf0579))) (q (q (w 0x4ac36d823f15ca 0x18ec0f4818705ea 0x16ec56f8acd0d06 0xa5450e800b0052) (w 0x2b744e689a70402 0x6ac0bc8023143a 0x48601182c70242 0x4ae01185bb15cd)) (q (w 0xb3c454861f1b95 0x26043d1822302b6 0x2f9c6ad82e307ce 0x1b5c444882d04e6) (w 0x2874570839f02f6 0x12d44f7863b00a2 0x121c5d2824b0f0e 0x14608b868306ba)))) (q (q (q (w 0x180c2c687bb1399 0x45c17c80510bc6 0xc1c0118acd090e 0xa4401b85c50d7e) (w 0x4ac1a6831b0016 0x8c094812106ba 0x2c0238290806f 0x4ac18d8307022a)) (q (w 0xae2028c03700ce 0x2aba028c0510046 0x14ec0e7826900be 0x54400e81711466) (w 0x174c098821a803b 0xbec1df401d803a 0xa1c22d8eaa8243 0x9b4033412b82da))) (q (q (w 0x61e34181868497 0x1acc32c87550f99 0x170427642738dca 0xe7c12380dd069a) (w 0x158416e40dd852e 0x9cc35980950302 0x2aea123ca1d0dca 0x91c139c0510b82)) (q (w 0xae40058adf01ba 0x2aea123c2970f2e 0x1e5c35986bd00a2 0x9ce3cb827280a3) (w 0x9ec5d98de300ed 0x374123856105ba 0x1b9404a85fb0302 0xae450e844704e6))))) (q (q (q (q (w 0x2b7c14b80510f2e 0x260203bcaeb0016 0x220c41882e308c2 0x2b3413b803d165a) (w 0x132c01b86e5004e 0x14403b80670086 0x9e3cb82b9134e 0xadc4e6882d1019)) (q (w 0x25403f85e30c06 0x170408b80f31576 0x269c04785bb159a 0x39e403387970572) (w 0x45201bc02714fe 0x1acc35e8abb0b76 0x29fc73c8067006e 0x1e5c15c89a7004e))) (q (q (w 0x44c03981ee804f 0x9e013814c806f 0x2b5a01ec17f00cd 0x1a2c0004051818a) (w 0x7fc061851c8003 0x9f409040738406 0x86c02f80330402 0x1de0a7815102e2)) (q (w 0x5c402f834b1ca1 0xbe0178aba812b 0x37610a820b1325 0x37606e82391321) (w 0x26044c5833112fd 0x2c7c18d884a81e7 0x4863f482a28227 0x16f408985b50b7a)))) (q (q (q (w 0xa8a089c5c50b6a 0x16d42de8d0b0fc6 0x1e3c102414d8b8a 0x83c0898c0282ff) (w 0x6043f489fe8303 0x36d40b48e348303 0x4942cb80d508b6 0x17f4032801b045e)) (q (w 0x4843a881b102e2 0x66a00dc7950302 0x7ec00a81c70ada 0x34c1dd80570232) (w 0x35606187510e9a 0xba092c57306ad 0x2b7408a81250112 0x42c0e6402f959a))) (q (q (w 0x66a044c0ad03ba 0x9e45c0410b80ae 0x2f5447341158242 0x1ddc7878d291a76) (w 0x8fc18182cb0602 0x6f4033801f049e 0x1d5c5da847d0b62 0x93438d8a5f05ce)) (q (w 0x110c22c81cf021a 0x50408e820d04ce 0x188c2d680ff01ca 0x60400d811502d6) (w 0x6e089820702e2 0x15b42b981070345 0x2b470883590ac6 0x18a00fc0c70262))))))) (q (q (q (q (q (q (w 0x7c2e9829f0b82 0x58c0b4827d0642 0x8840704063818e 0x740988213015a) (w 0x1e3c06985d310ae 0x18c1df81a90e9a 0x18e0b8845b018e 0x3942044c1310111)) (q (w 0x39e43b081931c2a 0x141c23f800b0f1e 0x142c14f847d0a06 0x8bc0e780890ba6) (w 0x58c0b4816b02e2 0x394404c81ea8113 0x1e3c0e181cb1cf2 0x107c2ba85c10016))) (q (q (w 0x3411b81df1466 0x5c40b480630112 0x265c10789e080c7 0x17042db89ea8113) (w 0x40400589f300ce 0x8d204cc1710266 0x2641368043127a 0x27a40b689ef000e)) (q (w 0x70c4f98269047e 0x83c4fd89ed0016 0x5c411781390036 0x2b60898089039e) (w 0x9840b682af134d 0x2b44db80510266 0x73c0b8822f0362 0x81c00d80630112)))) (q (q (q (w 0x83c4d940518226 0xdb44f5408993f6 0x15d42b9809913f2 0x27b416589ef01ce) (w 0x5b402d80550466 0x2b44f4806505b6 0x2ac0e1813304d2 0x27cc4fa813902e2)) (q (w 0x18c044800b041e 0x266089801b040e 0x2640d5815500c1 0x81c0318089041e) (w 0x1f204cc1130036 0x34c2042c1b1010a 0xc8c07340ab8aea 0x15411980510156))) (q (q (w 0x224042800900b6 0x6c0318099136e 0x268a028c2070226 0x217c2e08baf199e) (w 0x1a141a182670542 0x8fc4d48067077e 0x754109821b0886 0x269c130892303fa)) (q (w 0x264c0b5816902c6 0x2c3c782111356 0x5c40f189b312d2 0x14400d81b10226) (w 0x16ec49e809a80ab 0x260c11f85c112fa 0x2614098821303aa 0x58c0058981126e))))) (q (q (q (q (w 0x55c4c5816b02d2 0x4e402880550432 0x25f2028c01b02e2 0x260c11f8e650b82) (w 0x73c126897f0386 0x834221810100ca 0x1ac0bf898501ca 0x55c4c5800b0f1e)) (q (w 0x156028801b0432 0x2dc42e08cbd1345 0x26a434282a110c2 0x19c126823f0686) (w 0x31414184430386 0x9844c98267039e 0xf0c106810100ca 0x1ac0bf82111356))) (q (q (w 0x26cc4b4800b0f1e 0x44c0b8805503c6 0x156028801b0362 0x15d40738e471ad1) (w 0x17414181c3169e 0x4c413081cf00ae 0x1e3c0bf83c3041a 0x5c40f189b3136e)) (q (w 0x6c0d88113040e 0x28a02dc05500a2 0x348406f80b10886 0xa7c02b805d0506) (w 0x70c0918131040e 0x35240854057839e 0x39e47238293047a 0x73c0e180570aea)))) (q (q (q (w 0x5fc07283c3041a 0x5c4005878f00d6 0x83c02a8051040e 0x2cc0cd405780b6) (w 0x110c02982c10102 0x15d451980c30152 0x380c059896080c7 0x1d343a8829301a6)) (q (w 0x97c1de8119003a 0x1ae0318575023a 0x73c0868269155d 0x1ac042c45b0886) (w 0x212031ca3300c6 0x7c557406b9466 0x1d441498e6b15c6 0x47412f83bd003a))) (q (q (w 0x76031828b00d6 0xb0406a829904e1 0x40a00fc11d077a 0x9340438c8d1ad2) (w 0x7c22d8443039e 0x24061816510ae 0x15c4fd8a33003a 0x14402a805b041e)) (q (w 0x2610381710036 0x6e4ec82151365 0x44c60180091121 0x5fc2dd8d2c803b) (w 0x3740b4801d0036 0x26c200fc1130012 0x39e422940518fca 0xa4c06280430006)))))) (q (q (q (q (q (w 0x5fc1e1820d016a 0x26ac4d6878f02e2 0x14401640038016 0xb62e082ff1cf2) (w 0x7dc057803300dd 0x110c13181f903e2 0x16ec18380950696 0x58c491805f005a)) (q (w 0x25a42d989a70006 0x78c4db8991042e 0x7c06e820702e2 0x7400d878f0016) (w 0x332001c1130012 0x27742d9807d0b76 0x7400d8003042a 0x6a001c1130012))) (q (q (w 0x44c001813d1122 0xc09e801b1806 0x300c4d940098226 0x44c001813d003b) (w 0x180c37682e4803f 0x1460048d3f005b 0x1444c588570c6d 0x4f410386230c4e)) (q (w 0x24301801f0432 0x1940ba40518006 0x14469f898b0636 0x7c10c8003027a) (w 0x2401682d30c06 0x15669f831a80a3 0x1e403886ef0449 0x8ec0dd8e91050e)))) (q (q (q (w 0x180c0d5805500ca 0xba02ac44302d2 0x187c19881fb038e 0xc6c02980bb0186) (w 0x15407a825701e6 0xbe221806702d2 0x8a40e880390565 0x180c0d5828b051a)) (q (w 0x188c095863c8073 0x5c401c8169005e 0x11ec31182e6805f 0x3c0c98019002a) (w 0x1d5c3d786eb04ae 0xbc11882e51152 0x544089820700a2 0x7c10c8003027a))) (q (q (w 0x4ba017c0090c06 0x8c49b8a1d0c46 0x5c006801303be 0x7c10c8009005e) (w 0x14c07481d6805f 0x42c557403980e6 0x2cc70181cf03ae 0x46427c80390102)) (q (w 0xe62ba8171078e 0x15940fa84f903a5 0x73c05883510152 0x1462ba845b0886) (w 0x4140598e0301d9 0x30c01c80810152 0x75c55785d300e6 0x20201cc0510aea))))) (q (q (q (q (w 0x72406383590166 0xaa029c575039e 0x46406485d30342 0x15d430084f90102) (w 0x67c09181d08057 0x144029802b0072 0x4f41038b811316 0x7c10c80090006)) (q (w 0xc09e82a7005e 0xc09e802f062e 0x240c080888013 0xe0898003027a) (w 0x19043b080f71769 0x17c026802504b2 0x3c413681710266 0xa6a004c151037a))) (q (q (w 0x17c004801f8fd2 0x260b881510f2a 0x7e3ca8077003d 0x9616c845f0591) (w 0x94100801f0419 0x5443ca800902f2 0x15c4022400985aa 0x845b8817c803f)) (q (w 0x3640c28777105a 0x963b38acb00fe 0xae43880210115 0xbe01f85f30091) (w 0x12fc2d583b70cf9 0xe63ca86210e0e 0x180c3ef85b10049 0x1160b987d3007f)))) (q (q (q (w 0x35a201fc173007d 0x1f7c39b8229035e 0x1b24012870b0202 0x16c406d87570072) (w 0x1f3c06080fd0092 0x158402286e5007e 0x79c0158adb1ae6 0x1e5c0b980030fd2)) (q (w 0x1e5401785ad00ce 0x5c40ec800905aa 0xf8c07e400985e6 0x20c0da8288804b) (w 0x943d1819d0e6e 0x2477f8a8f0286 0x36c3e7870b0eb2 0x1bb451d85610182))) (q (q (w 0x2be43b287970fa6 0x2610781730712 0x28ca012c7110e5d 0x24040bb81a50b66) (w 0xbe01189008057 0xbe01785ad1211 0x64c0d285b312c1 0x141c28189010a16)) (q (w 0x9a017c02f0056 0x5c01540398046 0xfe30182e48057 0x2fa022c7c905b9) (w 0x121c003876d0d06 0x14635f8066809b 0x19a029c34f00cd 0x1ae4033405581e2))))))))) (q (q (q (q (q (q (q (q (w 0x16e35b806680af 0x19a031c6ab00cd 0xd4c033406587a2 0x1be154806680d7) (w 0x19a038c34900cd 0x53c0334073855a 0x1e60a8806680ef 0x19a040c2b100cd)) (q (w 0xa04033408384fa 0x21e1428066810b 0x19a045c2b500cd 0xa403340958506) (w 0x26615e80668053 0x19a04dc2bb00cd 0xafc03340a38586 0x2a614b829280cf))) (q (q (w 0x65a055c29704c9 0xa5c0c140ad852e 0x333c5d882f4815f 0x1f9c01740b58c76) (w 0x325c168402f920a 0x2fe0a5804c8177 0x19e043806300cd 0xd404582ef005d)) (q (w 0x14c03880ec806b 0x22e31082f680a7 0x2c743758bb712c1 0xba061c7e70e72) (w 0x3e00c8015001e 0x564c5806b0e71 0x1e7a00cc03900c1 0xf4128405780ae)))) (q (q (q (w 0xefc0968098818f 0x33629f818c8133 0xaa069c18b0b55 0xbc2015c00d0026) (w 0x18ec0c386c50412 0x33606680d281ab 0x34e031808502b9 0x3762ff85f3001d)) (q (w 0x195c75389df1329 0x38ac1ff875500a6 0x1b943db802b0712 0x16475840df80b6) (w 0xadc4a1832b0eee 0x14c6f181790836 0x180c06e85610e72 0x1edc01580df0bc6))) (q (q (w 0x16c37287e915b6 0x8c09485b11a7e 0x1f7c08b803e80a7 0x188c4ff4059936e) (w 0x364103820f0c6e 0x15ac2da89b700b2 0x1a7c01181291ae6 0x1d9c3f48acb0eee)) (q (w 0x26dc02c80d881c3 0x18842f885b5040e 0x4a471587af01c2 0x1a7c37287670046) (w 0x3863bb87e91596 0x26dc02c821501b1 0x38430189dd0b6a 0x1d9c01181290eee))))) (q (q (q (q (w 0x1fa4565869f0dca 0x80438480a080b3 0xe24715808d015a 0x1419581b30082) (w 0x164350863f03ca 0x8c09487b70056 0x34fc37287e915b6 0x8c09485b100a6)) (q (w 0x277436d803e800b 0x243c36b82ed030e 0x2c14758894316e2 0x26da020c7770fd2) (w 0x4a402080538b6a 0x4a2020c7e90046 0x2be202cc0230b6a 0x2b2c5598a9b0082))) (q (q (w 0x1b6c2df40418fd2 0x1ac65e873911ba 0x3ac44c787410aea 0x1b5c416894301d6) (w 0x2363b387e9022e 0x18e439886090e6d 0x1c240698071013a 0x14a056c063010a)) (q (w 0x18c05680db011a 0x1d9c3f487b70056 0x14e01181290f22 0x23601f82551699) (w 0xc4046816f13b9 0x1fa45658059136e 0x8ac0d5800880b3 0x36c06780cb13fe)))) (q (q (q (w 0x153c2da89b70062 0x158438384bf0be2 0xac02980590c42 0x2b2c01181290f6e) (w 0x250c1bd40098fd2 0x1bc5f98103151e 0x1f243ae8073010e 0x1cbc3398737026e)) (q (w 0x12fc2f1879100c6 0x1f7c03f81488057 0x158401585b5136e 0x17cc06e89dd1586) (w 0x242f185ff0c06 0x2b2c54d8ab30082 0x1fa457c80230252 0x34fc56d80050b62))) (q (q (w 0x1601181290fd2 0x12004c1bf1d4d 0x2e0401181290b5a 0xae02a81bc800b) (w 0x1e404a816d0281 0x1e40db802a8083 0x34009802e8057 0x2dc408d400d802e)) (q (w 0xee4096809a8027 0x1c404280a2802f 0xca4054405380c6 0x16c33d405580ba) (w 0xdfc57a8481047e 0x2e2c08b82d71aea 0x176032879e80b3 0x20403987110a49)))))) (q (q (q (q (q (w 0x1e5475583c10106 0x196032805680df 0x2cc3738e030049 0x2b5a012c21d0ade) (w 0x2062d980738b5a 0x87c15585f1001d 0x24c36b408d8c46 0x6140f7882d047e)) (q (w 0x10343d7808d0112 0x2bd41c48e2b0dca 0x16c4563807f0062 0x3112049c9b3022e) (w 0x188c0458a0f0112 0x262c097822700d6 0x2564d9811705c6 0x121c04a86d71059))) (q (q (w 0x16c456380df15ea 0x24e2c389b30126 0x16cc04085e31772 0x16cc58f85b31096) (w 0x32dc13f40818b6a 0x315454583c10137 0x16942d38f3915ae 0x22c37582f30b5a)) (q (w 0x28e31189fb163e 0x6c3f58b17015e 0x2a64d988ab163e 0x169c0378087078d) (w 0x18844d980a3031e 0x26c3758f3916aa 0x2a4311808b05e6 0x2c7c45587eb162e)))) (q (q (q (w 0x2e2c009406f8036 0xc458e882d15ea 0x2b5c56385ed053a 0x43c00d85ad0b62) (w 0x16cc04089d91366 0x29404f880a8027 0x78405e831101c6 0x7a406a409b882e)) (q (w 0x19fc0318b010efe 0x11c404d81910186 0x1dd4389844d0c32 0x246445c88431132) (w 0x1ac2ba8069090e 0x359440182e31316 0x4ec463853100da 0x20b475a818500ea))) (q (q (w 0x43c20b8b1d00b2 0x259c3fa8b0b155a 0x1d40ad89fb0276 0x3ad417181851316) (w 0x16406f882d15ea 0x179c2f585ed163a 0x16b42d88ad7158e 0x105c55687130026)) (q (w 0x27644d9810f0036 0x178c2d9808100de 0x16cc58f85b31772 0x15475540138b6a) (w 0x15607d82e70ebe 0x802031c00d01d9 0x34174406d801a 0x206006825880df))))) (q (q (q (q (w 0x6b204dc00d0885 0x3406d409f801a 0x11600680448147 0x26200bc00d002d) (w 0x3e04152400d801a 0x158417180148133 0x37c02c8189105a 0x26cc37285ad15ae)) (q (w 0x22ac5dd805b158e 0x369200ac9d9082e 0x206458080a70d06 0xd8411f82eb00ce) (w 0xdfc0e2806b1516 0x1d403d81610612 0x210448880690372 0x238446e8d55101e))) (q (q (w 0x2b1c5568d51090e 0x1dcc20b89b3021e 0x6c00a8af500e6 0x565dd801313b2) (w 0x22ac30185ad01bd 0x25202cc0151776 0x2b5c08b84871aa6 0x22ac4d980130b5a)) (q (w 0x2eec00a805915ea 0xadc4164015958e 0x43c2d68ad7053a 0x5400989d90036) (w 0x24c56b40139366 0x4c3018bbb0b5a 0x80a009c5b11156 0x16d4009401580aa)))) (q (q (q (w 0x5ac00a40138b66 0x85415b8810802b 0xc457c4055822e 0x2b9a018cacb15b6) (w 0x166685801304d6 0x19e02c80130071 0x6201bc245006d 0xae44d340198026)) (q (w 0x6600c805880e7 0x9c5744075915e 0x1963c7806480f7 0x11e58280471595) (w 0x4c02c87e700f5 0x3a009c01315d6 0x2641c1400f804a 0x20bc1208b8b18d6))) (q (q (w 0xb8c1668037105a 0x1a3408b82190686 0x1e3c02e402580fe 0x38ac3aa8ea6806f) (w 0x6542dd805880bb 0x19c03e40198032 0x64157801280cf 0x1f40088a8e80fb)) (q (w 0xdc008c0190026 0xde02c807500a2 0x24e02c800b1609 0x1ba405882c50e61) (w 0x24a04ac2d306a2 0x17b402a409380fa 0x26c08c800e80ab 0x263c2ba8095023e))))))) (q (q (q (q (q (q (w 0x27fc01286b3043e 0x2c589803113ba 0x1f4008807500b2 0x1c20c85870996) (w 0x11cc07781450272 0xdc00981170122 0x1c02a80930eea 0xdc009807f0032)) (q (w 0x1f459e8058801f 0x19c4db400f801e 0x1402c800f0b8a 0x46313808c801f) (w 0x52004c05b0011 0x26c0af40138c46 0x6606480dc802b 0x3c01e805b00b9))) (q (q (w 0x2c742d682de804b 0xde0308031800a 0x15600781791bc5 0x15e007802900ad) (w 0x16b40188039006d 0x154470540318fce 0x1458f4037813a 0xc62dd803100b3)) (q (w 0x31202ec00700f5 0x19e01880b90062 0x42203ac00f0205 0x3c0a3407b801e) (w 0x236007812680fb 0x5c2048c00f0269 0x3c0d54093801e 0x26600781b6812b)))) (q (q (q (w 0x7b2047c00f011d 0x3c036409d801e 0x296007820c80db 0x8b2037c00f00dd) (w 0x3c11840a7801e 0x17e007805e8153 0x952057c00f04a5 0x3c78640b1801e)) (q (w 0x20600780808167 0x81205ec00f04b9 0x3c13a40c3801e 0x30600780c0818b) (w 0x3e2051c00f0145 0x3c0ed40c9801e 0x8600780208197 0x7ca050c00f0141))) (q (q (w 0x3c09e40cf801e 0x116007804481b3 0xf2014c00f0051 0x3c01f403d801e) (w 0xb6007802c807f 0xa03bc00f00ed 0x3c03c4003801e 0x36e007824a80f3)) (q (w 0xaa063c00f018d 0x3c020402b801e 0x1c2da82c6801f 0x16cc00e400780ce) (w 0x4fc0188007060e 0x762d98b16800f 0x5340034041800a 0x18a003c0071a66))))) (q (q (q (q (w 0xc406780a10e12 0x3742b0804480cf 0x16c01e80250012 0x1643f385b3063a) (w 0xc9403140098b66 0x15400f88c3013a 0x179c2f58cd2803f 0xd8c2c7833f0cce)) (q (w 0x2f3c152873f0e92 0x2dc45998baf18d6 0x1a34416882b105e 0x7c563829d00fe) (w 0x2bc4ec87ad0036 0x9bc0028ad7163a 0x16cc44a817b0062 0x19a00fc78302e6))) (q (q (w 0x2c0458e86e500aa 0x1642d9801f000a 0x1c00487e70b66 0xc6a004c5b300b2) (w 0x7e01882430072 0xc401480c500ad 0x7a012c05b007a 0x7e00480050fce)) (q (w 0xa65848025163d 0x2c7c005804715d5 0x1400f80291612 0x92004c0070012) (w 0x24020401f8b82 0xc41578ad4804b 0x240128ae51636 0x16cc0028a8a8013)))) (q (q (q (w 0x1f9c54640258012 0x240188025034e 0x1fac004c009151e 0xa60308b1c804b) (w 0x106121805d0635 0x960028025163d 0x1fc402e40458b66 0x11401c803a808f)) (q (w 0x32004c009004a 0x1b43a780258106 0x2b5456c805b1d4e 0x1e401e80930062) (w 0x1b201cc00901b6 0x2c5c58e805b004a 0x36c03c803d0126 0x1e5400280650012))) (q (q (w 0x1402040258012 0xc401c80250077 0xe60028d0b004b 0x9401c801f012d) (w 0x32fc0198016803f 0x1b404180a5077e 0xf40498005163a 0x1e5403c80c701b6)) (q (w 0x19400f87f10012 0xc405c40178012 0xc400b8152804b 0xce00f80311d8e) (w 0xcc00b80310075 0x5c3f8801e802f 0x3643ca8e46802f 0xc405b8009004a)))))) (q (q (q (q (q (w 0x4e04d8012803f 0x3743ab85610199 0x243ca838919ea 0x32fc1e340258dca) (w 0x29c197870b0192 0xe2405187550f5e 0x243ca80931c56 0x14c42418cb28067)) (q (w 0x178c06e858d0382 0x15d439a846b0066 0xcdc19f83431316 0x2ab42cc80d7066a) (w 0x20ec56389d90dca 0x1eb414e882d16e2 0x7c2da89b3015e 0x5c00480030b62))) (q (q (w 0xe67b58d428067 0x8fc1798cf500fa 0xcc2388cab081a 0x1b940498031089a) (w 0x845808ac70d1a 0x20c444e882f18d6 0x26cc05787ad053a 0xc2d8801f0b6a)) (q (w 0x4a019c0170012 0x944c580990446 0x5c01083350686 0xe2009c00902d6) (w 0x264065806f05e6 0x99c11f801505a6 0x27ec0098c751956 0x1a344178c6b0066)))) (q (q (q (w 0x1544d98ac7053a 0x1b942da85b10f5a 0x2c5c5808b1d015e 0x840498031000a) (w 0x5c00f80090006 0x1f9c02c87eb00b2 0x4e2d98005163e 0x845828001163d)) (q (w 0xc405c80170012 0xc417e82428003 0xa5200ac7e70026 0x600980150002) (w 0x1e3c0188e4715a9 0x56004800101b2 0x4c00a87e700b9 0x2c6a00ac7eb0002))) (q (q (w 0x2406c878f1c8e 0x2b6a004c001002a 0x2200ac031002a 0x4c0008015008e) (w 0x24403b807a8003 0x2340b380c28013 0x1e40078009005e 0x352004c7950126)) (q (w 0x4e5d788bd0d06 0x2bd200ac0010331 0x456e80050b66 0x2f40d780aa802f) (w 0x5c2cc8014803f 0x180c00840158fce 0x16d42d989b28023 0x24aa00bc00500e6))))) (q (q (q (q (w 0x59c1778081010e 0xac02f802f0b02 0x24c3ca8079001e 0x337402740218002) (w 0x4bc580898b030e 0x1d3436d808b01a6 0xfc5c8809f0092 0x2b1c30180950152)) (q (w 0x9601485b30b62 0x27643d6825b1d69 0x50c2d68ad7004a 0x16cc2d88ac702e6) (w 0x56c00c80e6804b 0x6e42ba806b0446 0x188c2d885b300d2 0x444243804b0033))) (q (q (w 0x16b44ec801b15ae 0x2b1c01289fb0022 0xa40b985b30b62 0x17c05580748057) (w 0x2a42d98759112a 0x41cf8095005a 0xc62d98ad6805f 0x1eb400d807f02b1)) (q (w 0x16cc019c173158e 0xbc2d885ad0062 0x5c0b980150056 0x4a015c0050052) (w 0x179c2f5877f03d2 0x39ec580882b105e 0x121c09c80ad1d6a 0x2944ec87710f5a)))) (q (q (q (w 0x24036809515ae 0x1e54001802100f2 0x16c45568ac71516 0xa40b980150b66) (w 0x12c080801e8007 0x2b1c044848700fe 0x16cc0588ad70182 0x16b43018095005a)) (q (w 0x2b5a004c00102e6 0x16b42d980150066 0xa400a80090027 0x4a004c5b10006) (w 0xc2d880090022 0x1400b802b0052 0x260138ae68007 0x1c2404280370e6d))) (q (q (w 0x178c45e80a300e2 0x121c0c28d55105e 0x6456b801b0f5a 0x2c044fd85ad0022) (w 0x2b1c34b8683004a 0x16cc01481730b62 0xd400640118cfe 0x2c040368053010e)) (q (w 0x1a0c0108079001e 0x2b1c04987950d2e 0x16cc00885b11516 0xa400480030cfe) (w 0x1f9c0028017002a 0xc00e8ae48007 0x8c0144003800a 0xe00180050fce)))))))) (q (q (q (w 0x9245b880b31979 0xb8405a89190bda 0x23a002c0d1009a 0x1fac001400980a2) (w 0xa3a006c0590007 0x457c400f8006 0x10c00640118006 0x16cc05f8aea8027)) (q (w 0x44001800b160a 0x3c0098003151e 0x32009c00d000e 0x172004c0130012) (w 0x1fc4007800d0b66 0x2600180091636 0x2bac009c5b30019 0x170400640158006))) (q (q (w 0xe7c0bd8004802f 0x24007868504de 0x1400b8aca800b 0x4c02e80150022) (w 0x2c14001800f001a 0x16001800d0016 0x36402684af0175 0x2b2c54d80930f1e)) (q (w 0x3c0048785151e 0x5c00380010006 0x54002800d0022 0xc006800b160a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h32 h41 h64 h108 h112 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z3981,Z774,Z774⟩,(R u85 Z1484 85),(R u112 Z2370 112)⟩,⟨⟨Z162,Z3568,Z162,Z162⟩,⟨Z969,Z4057,Z969,Z969⟩,Z1712,Z2649⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R u85 Z1108 85),Z4151,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1889 101),Z2827⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3908,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1310 u28 28),(R u121 Z2106 121),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u112 Z810 112),Z4002,(R u112 Z810 112),(R u112 Z810 112)⟩,Z1525,(R u112 Z2413 112)⟩,⟨⟨Z258,Z3620,Z258,Z258⟩,⟨(R Z1011 u28 28),Z4089,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1757,Z2674⟩,⟨⟨Z488,Z3810,Z488,Z488⟩,⟨(R u85 Z1156 85),(R Z4167 u127 127),(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1915 37),Z2888⟩,⟨⟨Z647,Z3927,Z647,Z647⟩,Z1353,(R (R Z2193 u41 41) u44 44),Z3105⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z4020,Z894,Z894⟩,(R u32 Z1557 32),Z2537⟩,⟨⟨(R Z323 u5 5),Z3660,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1039,Z4108,Z1039,Z1039⟩,Z1810,Z2692⟩,⟨⟨Z517,Z3858,Z517,Z517⟩,Z1194,(R u101 Z1987 101),(R u57 Z2920 57)⟩,⟨⟨Z694,Z3944,Z694,Z694⟩,Z1390,(R u112 (R u108 Z2266 108) 112),Z3183⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3509,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z929,Z4038,Z929,Z929⟩,(R u32 Z1609 32),Z2594⟩,⟨⟨Z401,Z3715,Z401,Z401⟩,⟨(R u85 Z1073 85),Z4127,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u108 Z1846 108),Z2777⟩,⟨⟨Z546,Z3881,Z546,Z546⟩,(R u57 Z1245 57),(R u112 Z2045 112),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z748,Z3962,Z748,Z748⟩,(R Z1443 u96 96),Z2325,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z3985,Z778,Z778⟩,(R u85 Z1493 85),Z2375⟩,⟨⟨Z174,Z3574,Z174,Z174⟩,⟨Z980,Z4061,Z980,Z980⟩,Z1727,Z2655⟩,⟨⟨Z466,Z3773,Z466,Z466⟩,⟨(R u85 Z1112 85),Z4155,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1895 101),Z2839⟩,⟨⟨(R u108 Z600 108),Z3913,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1314 u28 28),Z2135,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u112 Z821 112),Z4007,(R u112 Z821 112),(R u112 Z821 112)⟩,Z1543,(R Z2434 u127 127)⟩,⟨⟨(R Z271 u5 5),Z3639,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1016,Z4095,Z1016,Z1016⟩,Z1765,Z2679⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,(R u85 Z1167 85),(R u101 Z1937 101),Z2898⟩,⟨⟨Z660,Z3932,Z660,Z660⟩,(R Z1363 u28 28),Z2214,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z899,Z4024,Z899,Z899⟩,(R u32 Z1561 32),Z2562⟩,⟨⟨Z335,Z3666,Z335,Z335⟩,⟨(R u21 Z1046 21),Z4112,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1815,Z2697⟩,⟨⟨Z521,Z3863,Z521,Z521⟩,Z1215,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z705,Z3949,Z705,Z705⟩,Z1422,Z2276,Z3204⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z941,Z4043,Z941,Z941⟩,(R u64 (R u32 Z1616 32) 64),Z2618⟩,⟨⟨Z405,Z3721,Z405,Z405⟩,⟨(R u21 Z1078 21),Z4131,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u108 Z1859 108),Z2792⟩,⟨⟨Z555,Z3895,Z555,Z555⟩,Z1256,Z2049,(R u57 Z2950 57)⟩,⟨⟨Z754,Z3968,Z754,Z754⟩,(R u21 Z1449 21),Z2346,(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z785 32),Z3992,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u32 Z1503 32),Z2395⟩,⟨⟨Z183,Z3601,Z183,Z183⟩,⟨Z984,Z4079,Z984,Z984⟩,Z1734,Z2660⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,⟨(R u21 Z1132 21),Z4159,(R u21 Z1132 21),(R u21 Z1132 21)⟩,Z1905,(R Z2858 u127 127)⟩,⟨⟨Z618,Z3918,Z618,Z618⟩,Z1328,(R (R Z2141 u41 41) u44 44),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4011,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1547 u96 96),(R u112 (R u108 Z2472 108) 112)⟩,⟨⟨Z287,Z3645,Z287,Z287⟩,⟨Z1024,Z4099,Z1024,Z1024⟩,Z1774,Z2683⟩,⟨⟨Z502,Z3825,Z502,Z502⟩,(R u85 Z1171 85),Z1958,(R Z2907 u128 128)⟩,⟨⟨Z671,Z3936,Z671,Z671⟩,Z1367,(R u112 (R u108 Z2254 108) 112),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z908,Z4029,Z908,Z908⟩,Z1566,Z2580⟩,⟨⟨(R Z349 u69 69),Z3690,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4117,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1828,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z530,Z3869,Z530,Z530⟩,Z1224,Z2011,(R u121 Z2937 121)⟩,⟨⟨Z720,Z3954,Z720,Z720⟩,Z1429,(R u37 Z2290 37),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z152,Z3525,Z152,Z152⟩,⟨Z946,Z4047,Z946,Z946⟩,(R u32 (R Z1627 u28 28) 32),Z2639⟩,⟨⟨(R Z429 u41 41),Z3735,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨(R u21 Z1083 21),Z4143,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1875 37),Z2797⟩,⟨⟨Z562,Z3899,Z562,Z562⟩,(R u121 Z1274 121),(R u112 Z2054 112),(R u57 Z2954 57)⟩,⟨⟨Z762,Z3973,Z762,Z762⟩,(R u21 Z1461 21),Z2354,(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z794 32),Z3996,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u32 Z1513 32),Z2402⟩,⟨⟨Z191,Z3615,Z191,Z191⟩,⟨Z990,Z4083,Z990,Z990⟩,Z1752,Z2664⟩,⟨⟨Z477,Z3786,Z477,Z477⟩,⟨(R u21 Z1142 21),Z4163,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1910 37),Z2863⟩,⟨⟨(R Z642 u5 5),Z3922,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1338 u122 122),Z2170,(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4015 u127 127),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1552 u96 96),Z2488⟩,⟨⟨(R Z297 u69 69),Z3653,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1031,Z4103,Z1031,Z1031⟩,Z1797,Z2688⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,Z1188,(R u37 Z1969 37),(R Z2911 u128 128)⟩,⟨⟨Z688,Z3940,Z688,Z688⟩,Z1384,(R u112 (R u108 Z2260 108) 112),Z3166⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,(R Z4033 u127 127),Z924,Z924⟩,Z1591,(R Z2589 u122 122)⟩,⟨⟨Z374,Z3708,Z374,Z374⟩,⟨(R u85 Z1065 85),Z4122,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z539,Z3875,Z539,Z539⟩,(R Z1232 u96 96),(R Z2035 u48 48),(R u121 Z2941 121)⟩,⟨⟨Z724,Z3958,Z724,Z724⟩,Z1436,(R u101 Z2313 101),(R u64 Z3219 64)⟩⟩,⟨⟨⟨Z158,Z3560,Z158,Z158⟩,⟨Z959,Z4052,Z959,Z959⟩,(R u101 (R u65 Z1692 65) 101),Z2644⟩,⟨⟨(R u65 Z447 65),Z3749,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1103 85),(R Z4147 u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1880 37),Z2811⟩,⟨⟨Z570,Z3904,Z570,Z570⟩,Z1294,(R u121 Z2093 121),(R u57 Z3001 57)⟩,⟨⟨Z769,Z3977,Z769,Z769⟩,(R u85 Z1475 85),Z2365,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z3982,Z775,Z775⟩,(R u85 Z1487 85),(R u112 Z2371 112)⟩,⟨⟨Z163,Z3569,Z163,Z163⟩,⟨Z970,Z4058,Z970,Z970⟩,Z1723,Z2650⟩,⟨⟨Z460,Z3757,Z460,Z460⟩,⟨(R u85 Z1109 85),Z4152,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1890 101),Z2829⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3910,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1311 u28 28),(R u121 Z2109 121),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3408,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u112 Z812 112),Z4003,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1532,(R u112 Z2415 112)⟩,⟨⟨Z261,Z3632,Z261,Z261⟩,⟨(R Z1013 u28 28),Z4090,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1758,Z2675⟩,⟨⟨Z491,Z3811,Z491,Z491⟩,(R u85 Z1157 85),(R u101 Z1932 101),Z2889⟩,⟨⟨Z648,Z3928,Z648,Z648⟩,Z1355,(R (R Z2194 u41 41) u44 44),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z87,Z3462,Z87,Z87⟩,⟨Z896,Z4021,Z896,Z896⟩,(R u32 Z1558 32),Z2541⟩,⟨⟨Z331,Z3661,Z331,Z331⟩,⟨Z1040,Z4109,Z1040,Z1040⟩,Z1811,Z2693⟩,⟨⟨Z518,Z3859,Z518,Z518⟩,(R u32 Z1199 32),(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨⟨Z695,Z3945,Z695,Z695⟩,Z1391,(R u112 (R u108 Z2267 108) 112),Z3192⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,Z4039,Z930,Z930⟩,(R u64 (R u32 Z1610 32) 64),Z2607⟩,⟨⟨Z402,Z3716,Z402,Z402⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4128,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u108 Z1852 108),Z2778⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,(R u57 Z1248 57),(R u112 Z2046 112),(R u57 Z2947 57)⟩,⟨⟨Z749,Z3963,Z749,Z749⟩,(R Z1445 u96 96),Z2329,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z780 32),Z3986,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1496,Z2380⟩,⟨⟨Z175,Z3577,Z175,Z175⟩,⟨Z981,Z4062,Z981,Z981⟩,Z1728,Z2656⟩,⟨⟨Z469,Z3774,Z469,Z469⟩,⟨Z1129,Z4156,Z1129,Z1129⟩,(R u101 Z1898 101),Z2842⟩,⟨⟨(R u108 Z601 108),Z3915,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1316,(R (R Z2138 u41 41) u44 44),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z824 u96 96),Z4008,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1544,(R u112 (R u108 Z2462 108) 112)⟩,⟨⟨(R Z272 u5 5),Z3641,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1017,Z4096,Z1017,Z1017⟩,Z1770,Z2680⟩,⟨⟨Z497,Z3821,Z497,Z497⟩,(R u85 Z1168 85),(R u101 Z1938 101),Z2901⟩,⟨⟨(R Z665 u69 69),Z3933,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1364 u28 28),Z2222,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,Z4026,Z901,Z901⟩,(R u32 Z1562 32),Z2563⟩,⟨⟨Z336,Z3668,Z336,Z336⟩,⟨(R u21 Z1048 21),(R Z4113 u127 127),(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1818,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z522,Z3864,Z522,Z522⟩,Z1218,(R u101 Z1999 101),(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z714,Z3950,Z714,Z714⟩,Z1423,(R u37 Z2278 37),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z149,Z3521,Z149,Z149⟩,⟨Z943,Z4044,Z943,Z943⟩,(R u64 (R u32 Z1621 32) 64),Z2619⟩,⟨⟨(R u1 Z408 1),Z3722,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1080 21),(R Z4132 u127 127),(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1867,Z2793⟩,⟨⟨Z557,Z3896,Z557,Z557⟩,(R u121 Z1265 121),(R u112 Z2051 112),(R u57 Z2951 57)⟩,⟨⟨Z756,Z3969,Z756,Z756⟩,(R u21 Z1452 21),Z2347,(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z788,Z3993,Z788,Z788⟩,Z1510,Z2399⟩,⟨⟨Z184,Z3608,Z184,Z184⟩,⟨Z985,Z4080,Z985,Z985⟩,Z1735,Z2661⟩,⟨⟨Z473,Z3782,Z473,Z473⟩,⟨(R u21 Z1133 21),(R Z4160 u127 127),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1906 37),Z2859⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,Z1331,(R Z2142 u41 41),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4012,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1548 u96 96),(R u112 (R u108 Z2474 108) 112)⟩,⟨⟨Z288,Z3647,Z288,Z288⟩,⟨Z1026,Z4100,Z1026,Z1026⟩,Z1782,Z2684⟩,⟨⟨Z504,Z3828,Z504,Z504⟩,Z1180,(R u37 Z1959 37),Z2908⟩,⟨⟨Z677,Z3937,Z677,Z677⟩,Z1369,(R u112 (R u108 Z2255 108) 112),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z920,Z4030,Z920,Z920⟩,Z1571,Z2583⟩,⟨⟨Z353,Z3692,Z353,Z353⟩,⟨(R u85 Z1060 85),Z4119,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1834,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z531,Z3871,Z531,Z531⟩,Z1227,Z2024,(R u121 Z2938 121)⟩,⟨⟨Z721,Z3955,Z721,Z721⟩,Z1430,(R u37 Z2296 37),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z155,Z3528,Z155,Z155⟩,⟨Z954,Z4048,Z954,Z954⟩,(R u37 (R u1 Z1666 1) 37),Z2641⟩,⟨⟨(R u65 Z434 65),Z3742,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1085 21),Z4144,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1876 37),Z2802⟩,⟨⟨Z565,Z3900,Z565,Z565⟩,(R u121 Z1277 121),(R u112 Z2055 112),(R u57 Z2955 57)⟩,⟨⟨Z763,Z3974,Z763,Z763⟩,(R u21 Z1462 21),(R u112 Z2358 112),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z804,Z3997,Z804,Z804⟩,(R u32 Z1514 32),(R Z2406 u48 48)⟩,⟨⟨Z192,Z3616,Z192,Z192⟩,⟨Z992,Z4084,Z992,Z992⟩,Z1754,Z2665⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,⟨(R u21 Z1143 21),(R Z4164 u127 127),(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1911 37),(R u64 Z2873 64)⟩,⟨⟨(R Z643 u5 5),Z3923,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1339 u122 122),Z2188,(R u108 Z3088 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4016 u127 127),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1553,(R u57 Z2490 57)⟩,⟨⟨(R Z298 u69 69),Z3654,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1036,Z4104,Z1036,Z1036⟩,Z1799,Z2689⟩,⟨⟨Z513,Z3835,Z513,Z513⟩,Z1189,(R u37 Z1970 37),(R u57 Z2914 57)⟩,⟨⟨Z690,Z3941,Z690,Z690⟩,Z1385,(R u112 (R u108 Z2261 108) 112),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1596,(R Z2591 u122 122)⟩,⟨⟨Z377,Z3710,Z377,Z377⟩,⟨(R u85 Z1066 85),(R Z4123 u127 127),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R Z1843 u44 44),Z2753⟩,⟨⟨Z541,Z3876,Z541,Z541⟩,Z1235,(R u112 Z2042 112),(R u121 Z2942 121)⟩,⟨⟨Z736,Z3959,Z736,Z736⟩,Z1440,(R u101 Z2317 101),(R u64 Z3220 64)⟩⟩,⟨⟨⟨Z159,Z3563,Z159,Z159⟩,⟨Z962,Z4053,Z962,Z962⟩,(R u101 (R u65 Z1698 65) 101),Z2645⟩,⟨⟨(R u65 Z449 65),Z3750,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1104 85),Z4148,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1882 37),Z2813⟩,⟨⟨Z576,Z3905,Z576,Z576⟩,Z1296,(R u121 Z2096 121),(R u57 Z3002 57)⟩,⟨⟨Z771,Z3978,Z771,Z771⟩,(R u85 Z1478 85),(R u112 Z2367 112),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,Z3983,Z776,Z776⟩,(R u85 Z1488 85),Z2372⟩,⟨⟨Z164,Z3570,Z164,Z164⟩,⟨Z971,Z4059,Z971,Z971⟩,Z1724,Z2651⟩,⟨⟨Z462,Z3763,Z462,Z462⟩,⟨(R u85 Z1110 85),(R Z4153 u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1891 101),Z2830⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3911,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1312 u28 28),Z2112,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u112 Z816 112),Z4004,(R u112 Z816 112),(R u112 Z816 112)⟩,Z1533,(R u112 Z2417 112)⟩,⟨⟨Z262,Z3635,Z262,Z262⟩,⟨(R Z1014 u28 28),Z4092,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1760,Z2677⟩,⟨⟨Z492,Z3816,Z492,Z492⟩,(R u85 Z1159 85),(R u101 Z1934 101),Z2892⟩,⟨⟨Z656,Z3929,Z656,Z656⟩,Z1358,(R u108 Z2202 108),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z88,Z3463,Z88,Z88⟩,⟨Z897,Z4022,Z897,Z897⟩,(R u32 Z1559 32),Z2551⟩,⟨⟨Z333,Z3663,Z333,Z333⟩,⟨Z1041,Z4110,Z1041,Z1041⟩,Z1813,Z2695⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,(R u32 Z1200 32),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z697,Z3947,Z697,Z697⟩,Z1392,(R u112 (R u108 Z2268 108) 112),Z3193⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3514,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,Z4040,Z932,Z932⟩,(R u32 Z1614 32),Z2615⟩,⟨⟨Z403,Z3718,Z403,Z403⟩,⟨Z1076,Z4129,Z1076,Z1076⟩,(R u108 Z1855 108),Z2790⟩,⟨⟨Z551,Z3885,Z551,Z551⟩,(R u57 Z1251 57),Z2047,(R u57 Z2948 57)⟩,⟨⟨Z752,Z3964,Z752,Z752⟩,(R Z1446 u96 96),Z2335,(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3338,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,Z3990,Z782,Z782⟩,Z1500,Z2382⟩,⟨⟨Z177,Z3578,Z177,Z177⟩,⟨Z982,Z4063,Z982,Z982⟩,Z1729,Z2657⟩,⟨⟨Z470,Z3775,Z470,Z470⟩,⟨(R u21 Z1130 21),Z4157,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1901 101),Z2851⟩,⟨⟨(R u108 Z611 108),Z3916,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1325,(R (R Z2139 u41 41) u44 44),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z830,Z4009,Z830,Z830⟩,Z1545,(R u112 (R u108 Z2466 108) 112)⟩,⟨⟨Z284,Z3642,Z284,Z284⟩,⟨Z1020,Z4097,Z1020,Z1020⟩,Z1771,Z2681⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,(R u85 Z1169 85),(R u101 Z1941 101),Z2904⟩,⟨⟨(R Z669 u69 69),Z3934,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1365 u28 28),(R u112 (R u108 Z2250 108) 112),Z3129⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z903,Z4027,Z903,Z903⟩,(R u32 Z1563 32),Z2565⟩,⟨⟨Z344,Z3670,Z344,Z344⟩,⟨(R u21 Z1050 21),Z4114,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1819,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z525,Z3866,Z525,Z525⟩,Z1220,(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨⟨Z718,Z3951,Z718,Z718⟩,Z1424,(R u37 Z2284 37),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z150,Z3522,Z150,Z150⟩,⟨Z944,Z4045,Z944,Z944⟩,(R u64 (R u32 Z1622 32) 64),Z2630⟩,⟨⟨(R u1 Z414 1),Z3724,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u21 Z1081 21),Z4141,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1873 37),Z2794⟩,⟨⟨Z558,Z3897,Z558,Z558⟩,(R u121 Z1268 121),(R u112 Z2052 112),(R u57 Z2952 57)⟩,⟨⟨Z757,Z3970,Z757,Z757⟩,(R u21 Z1456 21),Z2348,(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z789 32),Z3994,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u32 Z1511 32),Z2400⟩,⟨⟨Z186,Z3613,Z186,Z186⟩,⟨Z988,Z4081,Z988,Z988⟩,Z1750,Z2662⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,⟨(R u21 Z1140 21),(R Z4161 u127 127),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1907 37),(R u64 Z2861 64)⟩,⟨⟨Z621,Z3920,Z621,Z621⟩,(R Z1336 u122 122),(R u108 Z2154 108),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4013,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1549 u96 96),(R u112 (R u108 Z2479 108) 112)⟩,⟨⟨(R Z294 u69 69),Z3651,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1029,(R Z4101 u127 127),Z1029,Z1029⟩,Z1785,Z2685⟩,⟨⟨Z505,Z3829,Z505,Z505⟩,Z1182,(R u37 Z1960 37),(R Z2909 u128 128)⟩,⟨⟨Z678,Z3938,Z678,Z678⟩,Z1372,(R u112 (R u108 Z2256 108) 112),(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,Z4031,Z922,Z922⟩,Z1572,Z2586⟩,⟨⟨Z359,Z3696,Z359,Z359⟩,⟨(R u85 Z1062 85),Z4120,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R Z1839 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z532,Z3872,Z532,Z532⟩,(R Z1229 u96 96),Z2030,(R u121 Z2939 121)⟩,⟨⟨Z722,Z3956,Z722,Z722⟩,Z1434,(R Z2299 u41 41),(R u64 Z3213 64)⟩⟩,⟨⟨⟨Z156,Z3543,Z156,Z156⟩,⟨Z956,(R Z4049 u127 127),Z956,Z956⟩,(R u37 (R u1 Z1672 1) 37),Z2642⟩,⟨⟨(R u65 Z437 65),Z3745,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1086 21),Z4145,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u37 Z1878 37),Z2803⟩,⟨⟨Z566,Z3901,Z566,Z566⟩,Z1282,(R u112 Z2057 112),(R u57 Z2956 57)⟩,⟨⟨Z764,Z3975,Z764,Z764⟩,(R u21 Z1464 21),(R u112 Z2359 112),(R u64 (R Z3285 u48 48) 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3393,Z35,Z35⟩,⟨Z805,Z3998,Z805,Z805⟩,Z1517,(R u112 Z2409 112)⟩,⟨⟨Z193,Z3618,Z193,Z193⟩,⟨Z1001,Z4087,Z1001,Z1001⟩,Z1755,Z2666⟩,⟨⟨Z479,Z3791,Z479,Z479⟩,⟨(R u21 Z1144 21),Z4165,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1912 37),Z2882⟩,⟨⟨(R Z644 u5 5),Z3924,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1340 u122 122),(R (R Z2191 u41 41) u44 44),(R u108 Z3098 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4017,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u32 Z1554 32),Z2511⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,Z1801,Z2690⟩,⟨⟨Z515,Z3841,Z515,Z515⟩,(R u32 Z1190 32),(R u37 Z1972 37),(R u57 Z2916 57)⟩,⟨⟨Z691,Z3942,Z691,Z691⟩,Z1388,(R u112 (R u108 Z2262 108) 112),(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,Z4036,Z926,Z926⟩,(R (R Z1601 u96 96) u127 127),(R Z2592 u122 122)⟩,⟨⟨Z379,Z3712,Z379,Z379⟩,⟨(R u85 Z1068 85),Z4125,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R Z1844 u44 44),Z2766⟩,⟨⟨Z543,Z3878,Z543,Z543⟩,(R u57 Z1239 57),Z2043,(R u121 Z2943 121)⟩,⟨⟨Z741,(R Z3960 u127 127),Z741,Z741⟩,(R Z1441 u96 96),(R u101 Z2320 101),(R u64 Z3221 64)⟩⟩,⟨⟨⟨Z160,Z3564,Z160,Z160⟩,⟨Z967,Z4054,Z967,Z967⟩,(R u101 (R u65 Z1703 65) 101),Z2646⟩,⟨⟨(R u65 Z450 65),Z3752,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1106 85),Z4149,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1885 37),Z2823⟩,⟨⟨(R Z587 u44 44),Z3906,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1305,(R u121 Z2100 121),(R u57 Z3003 57)⟩,⟨⟨Z772,Z3979,Z772,Z772⟩,(R u85 Z1481 85),(R u112 Z2368 112),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z777,Z3984,Z777,Z777⟩,(R u85 Z1490 85),Z2374⟩,⟨⟨Z173,Z3572,Z173,Z173⟩,⟨Z979,Z4060,Z979,Z979⟩,Z1726,Z2653⟩,⟨⟨Z463,Z3765,Z463,Z463⟩,⟨(R u85 Z1111 85),Z4154,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1894 101),Z2838⟩,⟨⟨(R u108 Z595 108),Z3912,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1313,Z2117,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u112 Z818 112),Z4006,(R u112 Z818 112),(R u112 Z818 112)⟩,Z1536,Z2421⟩,⟨⟨(R Z270 u5 5),Z3637,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1015 u28 28),Z4094,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1761,Z2678⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,(R u85 Z1166 85),(R u101 Z1936 101),Z2897⟩,⟨⟨Z657,Z3930,Z657,Z657⟩,(R Z1362 u28 28),(R u108 Z2203 108),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z898,Z4023,Z898,Z898⟩,(R u32 Z1560 32),Z2557⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R u21 Z1044 21),Z4111,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1814,Z2696⟩,⟨⟨Z520,Z3862,Z520,Z520⟩,Z1214,(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z702,Z3948,Z702,Z702⟩,Z1393,(R u108 Z2273 108),Z3194⟩⟩,⟨⟨⟨Z139,Z3515,Z139,Z139⟩,⟨Z936,Z4042,Z936,Z936⟩,(R u64 (R u32 Z1615 32) 64),Z2616⟩,⟨⟨Z404,Z3719,Z404,Z404⟩,⟨(R u21 Z1077 21),Z4130,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u108 Z1858 108),Z2791⟩,⟨⟨Z554,Z3889,Z554,Z554⟩,(R u57 Z1254 57),(R u112 Z2048 112),(R u57 Z2949 57)⟩,⟨⟨Z753,Z3965,Z753,Z753⟩,Z1447,Z2336,(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z783 32),Z3991,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u32 Z1501 32),Z2394⟩,⟨⟨Z181,Z3579,Z181,Z181⟩,⟨Z983,(R Z4064 u127 127),Z983,Z983⟩,Z1732,Z2659⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,⟨(R u21 Z1131 21),Z4158,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 (R Z1904 u69 69) 101),(R Z2856 u127 127)⟩,⟨⟨Z612,(R Z3917 u127 127),Z612,Z612⟩,Z1326,(R (R Z2140 u41 41) u44 44),(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z61,Z3436,Z61,Z61⟩,⟨(R u21 (R u1 Z836 1) 21),Z4010,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1546,(R u112 (R u108 Z2468 108) 112)⟩,⟨⟨Z285,Z3644,Z285,Z285⟩,⟨Z1022,Z4098,Z1022,Z1022⟩,Z1773,Z2682⟩,⟨⟨Z501,Z3824,Z501,Z501⟩,(R u85 Z1170 85),Z1957,(R Z2906 u128 128)⟩,⟨⟨(R Z670 u69 69),Z3935,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1366 u28 28),(R u108 Z2252 108),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z906,Z4028,Z906,Z906⟩,Z1565,Z2567⟩,⟨⟨Z346,Z3689,Z346,Z346⟩,⟨(R u21 Z1057 21),Z4116,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1822,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z528,Z3868,Z528,Z528⟩,Z1221,Z2009,(R u121 Z2936 121)⟩,⟨⟨Z719,Z3953,Z719,Z719⟩,Z1428,(R u37 Z2285 37),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z151,Z3524,Z151,Z151⟩,⟨Z945,Z4046,Z945,Z945⟩,(R u64 (R u32 Z1626 32) 64),Z2636⟩,⟨⟨(R u1 Z420 1),Z3733,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u21 Z1082 21),Z4142,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u37 Z1874 37),Z2796⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,(R u121 Z1271 121),Z2053,(R u57 Z2953 57)⟩,⟨⟨Z761,Z3971,Z761,Z761⟩,(R u21 Z1458 21),(R Z2353 u48 48),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z791 32),Z3995,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u32 Z1512 32),Z2401⟩,⟨⟨Z187,Z3614,Z187,Z187⟩,⟨Z989,Z4082,Z989,Z989⟩,Z1751,Z2663⟩,⟨⟨Z475,Z3784,Z475,Z475⟩,⟨(R u21 Z1141 21),Z4162,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1908 37),Z2862⟩,⟨⟨Z622,Z3921,Z622,Z622⟩,(R Z1337 u122 122),(R Z2168 u122 122),Z3052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4014,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1550 u96 96),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R Z296 u69 69),Z3652,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1030,(R Z4102 u127 127),Z1030,Z1030⟩,Z1788,Z2686⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,(R u32 Z1187 32),(R u37 Z1961 37),(R Z2910 u128 128)⟩,⟨⟨Z684,(R Z3939 u127 127),Z684,Z684⟩,Z1375,(R u108 Z2259 108),Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,Z4032,Z923,Z923⟩,Z1579,(R Z2588 u122 122)⟩,⟨⟨Z365,Z3707,Z365,Z365⟩,⟨(R u85 Z1064 85),Z4121,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R Z1840 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z533,Z3874,Z533,Z533⟩,(R Z1230 u96 96),(R Z2032 u48 48),(R u121 Z2940 121)⟩,⟨⟨Z723,Z3957,Z723,Z723⟩,Z1435,(R u101 Z2307 101),(R u64 Z3214 64)⟩⟩,⟨⟨⟨Z157,Z3559,Z157,Z157⟩,⟨Z957,Z4051,Z957,Z957⟩,(R u37 (R u1 Z1678 1) 37),Z2643⟩,⟨⟨(R u65 Z441 65),Z3746,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1102,Z4146,Z1102,Z1102⟩,(R u37 Z1879 37),Z2806⟩,⟨⟨Z567,Z3902,Z567,Z567⟩,Z1288,Z2060,(R u57 Z3000 57)⟩,⟨⟨Z767,Z3976,Z767,Z767⟩,(R u21 Z1467 21),Z2362,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3395,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u112 Z807 112),Z4001,(R u112 Z807 112),(R u112 Z807 112)⟩,Z1519,(R u112 Z2412 112)⟩,⟨⟨Z247,Z3619,Z247,Z247⟩,⟨(R Z1010 u28 28),Z4088,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1756,Z2667⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,⟨Z1154,(R Z4166 u127 127),Z1154,Z1154⟩,(R u37 Z1913 37),Z2886⟩,⟨⟨Z645,Z3926,Z645,Z645⟩,Z1341,(R (R Z2192 u41 41) u44 44),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4018,Z883,Z883⟩,(R u32 Z1556 32),(R u121 Z2516 121)⟩,⟨⟨Z308,Z3658,Z308,Z308⟩,⟨Z1038,Z4107,Z1038,Z1038⟩,Z1808,Z2691⟩,⟨⟨Z516,Z3854,Z516,Z516⟩,(R u32 Z1193 32),(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨⟨Z692,Z3943,Z692,Z692⟩,Z1389,(R u108 Z2265 108),Z3178⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z4037,Z927,Z927⟩,(R (R Z1603 u96 96) u127 127),(R Z2593 u122 122)⟩,⟨⟨Z400,Z3713,Z400,Z400⟩,⟨(R u85 Z1069 85),Z4126,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1845,Z2770⟩,⟨⟨Z544,Z3880,Z544,Z544⟩,(R u57 Z1242 57),Z2044,(R u121 Z2944 121)⟩,⟨⟨Z747,Z3961,Z747,Z747⟩,(R Z1442 u96 96),(R u101 Z2322 101),Z3227⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z968,Z4055,Z968,Z968⟩,(R u101 (R u65 Z1704 65) 101),Z2647⟩,⟨⟨Z455,Z3754,Z455,Z455⟩,⟨(R u85 Z1107 85),Z4150,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3907,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1309 u28 28),(R u121 Z2102 121),(R u57 Z3010 57)⟩,⟨⟨Z773,(R Z3980 u127 127),Z773,Z773⟩,(R u85 Z1482 85),(R u112 Z2369 112),Z3322⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
