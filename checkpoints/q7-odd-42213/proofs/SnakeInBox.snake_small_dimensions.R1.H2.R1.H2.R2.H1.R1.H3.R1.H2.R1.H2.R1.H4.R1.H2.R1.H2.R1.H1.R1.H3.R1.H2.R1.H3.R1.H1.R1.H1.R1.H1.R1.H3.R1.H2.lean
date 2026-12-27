import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1562646 : Store4 := (node (node (node (node (node (lf 57349) (lf 11544076420) (lf 14832738445) (lf 1139548160517701820)) (node (lf 113810124955783) (lf 3691421747) (lf 999917878962077846) (lf 3457321)) (node (lf 84023517438318590189256710) (lf 68723570860085) (lf 69825364451415) (lf 3318163)) (node (lf 8117414155484147122316) (lf 35738356260897) (lf 201218077605934) (lf 139648446742556))) (node (node (lf 13221601413) (lf 162730942431240) (lf 14966972559) (lf 17249067261)) (node (lf 46730922074131) (lf 93091568025196665124454420) (lf 14967087323) (lf 3359031)) (node (lf 118209782210711) (lf 139100906021045) (lf 140202699579599) (lf 3285391)) (node (lf 35736342749213) (lf 9445602264933595545776) (lf 1007667) (lf 123157516910646))) (node (node (lf 10134610055) (lf 15906250925) (lf 5839151123) (lf 3293443)) (node (lf 99516071190675) (lf 11437512780695877238806) (lf 68725718556701) (lf 3522881)) (node (lf 119307817394327) (lf 35738356244511) (lf 1585320401323032608) (lf 3383707)) (node (lf 53330676293657) (lf 5839052807) (lf 7852433461) (lf 139652339056726))) (node (node (lf 204809) (lf 12819226791) (lf 121510330671253) (lf 3490073)) (node (lf 1237015) (lf 12416622745) (lf 139103053717709) (lf 3342667)) (node (lf 981886983818403986) (lf 106115691372719) (lf 1603345245595533348) (lf 98966247473176)) (node (lf 123708011454621) (lf 1679437) (lf 16980599003) (lf 123708011454621)))) (node (node (node (lf 1204359) (lf 3154436103) (lf 6376005711) (lf 14093884496544902529086)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 119311441764505) (lf 3195179)) (node (lf 118207768879251) (lf 35738221912093) (lf 105784551419033653416149022) (lf 3473761)) (node (lf 86441664369572614550798358) (lf 1441187619047604256) (lf 140203773255855) (lf 117658348077086))) (node (node (lf 1105927) (lf 1433773) (lf 6510223437) (lf 17249067201)) (node (lf 29139004497941) (lf 101716973625493) (lf 68725987057755) (lf 3506487)) (node (lf 7896026205551422750854) (lf 139101174472885) (lf 9371954918371161194702) (lf 3391859)) (node (lf 53328528793625) (lf 9445602263833815416992) (lf 111830139851395718072385586) (lf 117660629778496))) (node (node (lf 13356032135) (lf 15906349229) (lf 14698602707) (lf 3449251)) (node (lf 117110136283283) (lf 855785096552530070) (lf 123709890978005) (lf 3293511)) (node (lf 119307280490633) (lf 69823350956087) (lf 123709890961569) (lf 3539327)) (node (lf 106113677910173) (lf 14430036103) (lf 2105561) (lf 2064508))) (node (node (lf 83572078723204) (lf 8781505959783715618958) (lf 990909030104334484) (lf 3326235)) (node (lf 17044108140551) (lf 8254873627) (lf 8265136760400524181660) (lf 3424597)) (node (lf 51131384569883) (lf 140200686117039) (lf 1958087) (lf 123155503644696)) (node (lf 123708011454609) (lf 6241755205) (lf 1144052860663316666) (lf 123708011454609)))) (node (node (node (lf 1409359877) (lf 11745419399) (lf 7449731143) (lf 115457101795695841518534718)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 15101272277) (lf 3326251)) (node (lf 100615582834823) (lf 68723570810909) (lf 123710025195679) (lf 3391845)) (node (lf 122606352326811) (lf 106115691389105) (lf 958547) (lf 139648580960286))) (node (node (lf 2617368583) (lf 4094042157) (lf 123709085556881) (lf 17248821441)) (node (lf 46732801155093) (lf 846776247694688404) (lf 53332555767885) (lf 3309885)) (node (lf 10330320810210796666888) (lf 103915996946589) (lf 1843297) (lf 3187075)) (node (lf 18143888220177) (lf 5704818693) (lf 1859795) (lf 139650862661696))) (node (node (lf 1677795335) (lf 4228259887) (lf 12544200348022960848916) (lf 3293455)) (node (lf 99516071190661) (lf 106115288719541) (lf 121510733455517) (lf 3424585)) (node (lf 7969822186296669536392) (lf 69823216705591) (lf 9445746397716005191888) (lf 98965710602256)) (node (lf 123705863954585) (lf 180324605132808) (lf 17181638840) (lf 123705863954585))) (node (node (lf 112710479126669) (lf 4362477585) (lf 12618104422856248672326) (lf 3359007)) (node (lf 47830433718279) (lf 12819325083) (lf 69825498701915) (lf 3359063)) (node (lf 121508719730843) (lf 140200551866527) (lf 1941613) (lf 98966515908636)) (node (lf 1351717) (lf 14027432133) (lf 14020088513050675216444) (lf 1351717)))) (node (node (node (lf 11074084997) (lf 3288653833) (lf 16040730831) (lf 1153061709118554302)) (node (lf 7748434236364146507923) (lf 11363464594523139899412) (lf 6376104027) (lf 3424565)) (node (lf 118208171532435) (lf 106115557187765) (lf 140202833862863) (lf 3539301)) (node (lf 8191075032088930599054) (lf 141300197728433) (lf 974931) (lf 123157382692916))) (node (node (lf 9597689991) (lf 7315365933) (lf 5839167571) (lf 3195139)) (node (lf 83417800140907063963435012) (lf 34638307581975) (lf 53332555702301) (lf 3375425)) (node (lf 1261025489527685128) (lf 7084401006900703232156) (lf 1585320401457348688) (lf 3441021)) (node (lf 53328528777233) (lf 117111747289221) (lf 8389566549) (lf 138552693194836))) (node (node (lf 73733) (lf 11879702695) (lf 12544308438262509764628) (lf 3375385)) (node (lf 117108525670533) (lf 12953526455) (lf 123709890928797) (lf 3162443)) (node (lf 10404369013426366930962) (lf 96114251522628260181950494) (lf 9445746396616225063072) (lf 1179664)) (node (lf 106113677893785) (lf 1695949) (lf 8389615675) (lf 106113677893785))) (node (node (lf 87420906365063) (lf 105564995961004) (lf 12618104422856248573974) (lf 3326247)) (node (lf 30238650327047) (lf 1548349) (lf 53332690001951) (lf 3539287)) (node (lf 121506572181645) (lf 140200551768223) (lf 1639378441399271468) (lf 117658213859356)) (node (lf 434213) (lf 14832738501) (lf 141304224522429) (lf 434213))))) (node (node (node (node (lf 141838207991812) (lf 12080947332) (lf 15906480269) (lf 1153060608667254972)) (node (lf 113811198828687) (lf 3959857203) (lf 999917328870719638) (lf 3506473)) (node (lf 84023517546408279781031942) (lf 35738221977645) (lf 52232909938719) (lf 3375457)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 17114718415) (lf 98966650126366))) (node (node (lf 11074183301) (lf 385069) (lf 8781650092566125265038) (lf 141304359002337)) (node (lf 29139004465171) (lf 11363716799950764670996) (lf 16846119067) (lf 3408183)) (node (lf 118209782145159) (lf 139100906021021) (lf 122609976598687) (lf 3309935)) (node (lf 53328528793629) (lf 9445602264933595545760) (lf 811091) (lf 1490998))) (node (node (lf 11208351879) (lf 12684992677) (lf 14430150867) (lf 3326211)) (node (lf 117108257235091) (lf 11437512784544503480342) (lf 68725718491165) (lf 3547567)) (node (lf 101715631349909) (lf 69823350956091) (lf 141302345490653) (lf 3408255)) (node (lf 53330676293649) (lf 1468220762757849094) (lf 8523800663) (lf 1835104))) (node (node (lf 84122371432583) (lf 16040452263) (lf 990910679573217476) (lf 3522841)) (node (lf 17044108140563) (lf 12953526425) (lf 121510330736797) (lf 3342673)) (node (lf 981886983952621714) (lf 106115691372703) (lf 1603345246266621988) (lf 100065759117336)) (node (lf 106113677861009) (lf 5436448837) (lf 16980598971) (lf 106113677861009)))) (node (node (node (lf 9798992004) (lf 3691307015) (lf 7449747535) (lf 14093884496544902398014)) (node (lf 7674638247921714299016) (lf 12282405043) (lf 15101272279) (lf 3244331)) (node (lf 87421443301511) (lf 68723839311917) (lf 105785658223678075989245982) (lf 3490145)) (node (lf 86441664369572614550798350) (lf 1441187618913386528) (lf 139654017433774) (lf 123155906297886))) (node (node (lf 1543577607) (lf 1532077) (lf 6510223377) (lf 17249050849)) (node (lf 46731190542357) (lf 846777897163571364) (lf 53332555816989) (lf 3522871)) (node (lf 1253401) (lf 106115557073053) (lf 8265145767599913156766) (lf 3506547)) (node (lf 35736342749201) (lf 1613893) (lf 2056419) (lf 123158187999296))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 14430134419) (lf 3514795)) (node (lf 86321931657349) (lf 828762948696850582) (lf 139103322218715) (lf 3342663)) (node (lf 6789122479188201341064) (lf 35738356146207) (lf 141302345474257) (lf 83572547584016)) (node (lf 123705863954589) (lf 117661570228358) (lf 2105529) (lf 2080894))) (node (node (lf 1155085) (lf 1450033) (lf 990910679573102740) (lf 3391773)) (node (lf 30238650343447) (lf 12819341499) (lf 9298167940976811278492) (lf 3473749)) (node (lf 85835946946058649289785356) (lf 140200686117023) (lf 1958055) (lf 1245208)) (node (lf 7084274890716363292816) (lf 7315497029) (lf 2072701) (lf 7084274890716363292816)))) (node (node (node (lf 4630618117) (lf 12282290311) (lf 7449862223) (lf 141304358985919)) (node (lf 1543675923) (lf 12282388627) (lf 14564368537) (lf 3178801)) (node (lf 118207768879239) (lf 95507501207548606221221916) (lf 123710025162959) (lf 3424613)) (node (lf 122606352326807) (lf 141300197744801) (lf 958515) (lf 100067638165556))) (node (node (lf 2617434119) (lf 7315267629) (lf 123159329751244) (lf 1157564759124213952)) (node (lf 29139004465157) (lf 846777897163456660) (lf 68725987057749) (lf 3211583)) (node (lf 10330320810210796666888) (lf 139100905971885) (lf 53332690051153) (lf 3219847)) (node (lf 35736342732825) (lf 565253) (lf 1728691) (lf 117661971955796))) (node (node (lf 73735) (lf 7449485359) (lf 12544308438262509879316) (lf 3178773)) (node (lf 117108257235077) (lf 101717107974297) (lf 139103053766813) (lf 3457353)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 8302034753247350751392) (lf 100065222246416)) (node (lf 106113677910161) (lf 180325276237832) (lf 2056315) (lf 106113677910161))) (node (node (lf 112711552966797) (lf 11215908654132681342992) (lf 12617996332616565440534) (lf 3440927)) (node (lf 47832447000599) (lf 16845889723) (lf 53332690034719) (lf 3408215)) (node (lf 88521223348365) (lf 105015642808479) (lf 8389501005) (lf 100066027552796)) (node (lf 3557138469) (lf 14832771277) (lf 14020088513050138345532) (lf 3557138469)))) (node (node (node (lf 13221568645) (lf 162730942447652) (lf 14027448463) (lf 1153061709118423230)) (node (lf 1220629) (lf 11363716799950764785700) (lf 6376087579) (lf 3473717)) (node (lf 118209782145171) (lf 106115557187741) (lf 140202833862815) (lf 3342701)) (node (lf 8191210140627843104910) (lf 141300197728417) (lf 974899) (lf 1474612))) (node (node (lf 10134560903) (lf 11879686309) (lf 6107603027) (lf 3227907)) (node (lf 83418980732527781374738436) (lf 11437260579116744491030) (lf 68725987057693) (lf 3408193)) (node (lf 1261025489527668744) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3506557)) (node (lf 53330676293661) (lf 13691822212) (lf 8389566517) (lf 123159664394326))) (node (node (lf 1677860873) (lf 12819243183) (lf 121510330785989) (lf 3408153)) (node (lf 117110136348821) (lf 12416639129) (lf 139103322218701) (lf 3195211)) (node (lf 10404369013426501148690) (lf 106115691405495) (lf 6644342821) (lf 139647641436176)) (node (lf 123705863938201) (lf 1794253) (lf 8523833435) (lf 123705863938201))) (node (node (lf 113809185431687) (lf 105564995960976) (lf 999917878962176198) (lf 3375401)) (node (lf 47830836371463) (lf 35738222026805) (lf 69825498701903) (lf 3359067)) (node (lf 6936696433977169445004) (lf 7084410014100092207262) (lf 16913375436) (lf 123155772080156)) (node (lf 303109) (lf 15906480325) (lf 1153060609606910172) (lf 303109))))) (node (node (node (node (lf 1106053) (lf 1368103) (lf 1695823) (lf 2089087)) (node (lf 927837191354310790) (lf 3557187603) (lf 123709622509781) (lf 3522857)) (node (lf 87421443301523) (lf 35738221977629) (lf 69825364418639) (lf 3408225)) (node (lf 1302559) (lf 1441187619047702576) (lf 17114718383) (lf 105563719991326))) (node (node (lf 13221666949) (lf 483373) (lf 1712209) (lf 141304359002305)) (node (lf 46732801122323) (lf 101716973740181) (lf 1810525) (lf 3424567)) (node (lf 6715326495144419672198) (lf 106115557138605) (lf 140202699579551) (lf 3342703)) (node (lf 18144022437905) (lf 9445602264933595480224) (lf 811059) (lf 139650191573046))) (node (node (lf 11208417415) (lf 11611185293) (lf 14698586323) (lf 3350935)) (node (lf 99516339626131) (lf 105015777091735) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 119307817394325) (lf 35738356211759) (lf 123710025179297) (lf 3441023)) (node (lf 88521357631641) (lf 14430101703) (lf 8523800631) (lf 138553498501216))) (node (node (lf 84122371432581) (lf 12819226767) (lf 990910679573217428) (lf 3277083)) (node (lf 30238247673875) (lf 864792845495992472) (lf 139103053717661) (lf 3375445)) (node (lf 1286173) (lf 140200686117047) (lf 1958115) (lf 105563317338136)) (node (lf 123705863905425) (lf 6241787981) (lf 17114816731) (lf 123705863905425)))) (node (node (node (lf 1089541) (lf 1324087980348203014) (lf 5436465167) (lf 14093884496544365527102)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 123709622509721) (lf 3260715)) (node (lf 100615985504407) (lf 68723839311901) (lf 123710025195735) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 106115691421873) (lf 974965) (lf 1294366))) (node (node (lf 4764803079) (lf 1532079) (lf 12396644407632502292496) (lf 17249050817)) (node (lf 29138736029701) (lf 846777897163571348) (lf 68725718605909) (lf 3178813)) (node (lf 18143619768341) (lf 139101174472877) (lf 9371954918371161129118) (lf 3252619)) (node (lf 53328528793617) (lf 630853) (lf 2056403) (lf 1572928))) (node (node (lf 1122313) (lf 8707709976289488437388) (lf 1744981) (lf 3547567)) (node (lf 99516339658901) (lf 855785096552431766) (lf 123709890977949) (lf 3375433)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 123709890896033) (lf 85771570872336)) (node (lf 88521357598865) (lf 5436399685) (lf 17248755897) (lf 88521357598865))) (node (node (lf 86321394720901) (lf 4362477615) (lf 1761367) (lf 3440925)) (node (lf 47830836387863) (lf 12685107379) (lf 1826911) (lf 3490133)) (node (lf 85837127663781805736280084) (lf 105015911309471) (lf 1630375) (lf 139648178307096)) (node (lf 8265006124671624773784) (lf 7315628109) (lf 14020088513050675347548) (lf 8265006124671624773784)))) (node (node (node (lf 4630683653) (lf 100067236438150) (lf 14027448519) (lf 140204578824415)) (node (lf 10134659219) (lf 1482805) (lf 15101272217) (lf 3375413)) (node (lf 118209782161559) (lf 95509714830349899919622172) (lf 140202833862871) (lf 3457381)) (node (lf 105014032031887) (lf 106115557171377) (lf 1007735) (lf 105565196386356))) (node (node (lf 4764917767) (lf 4094009381) (lf 114912791199888) (lf 3162371)) (node (lf 46732801187861) (lf 1499191) (lf 53332555767837) (lf 3277119)) (node (lf 1261025489527685140) (lf 139100905971869) (lf 53332690051105) (lf 3391869)) (node (lf 53328528777241) (lf 5704884293) (lf 137454121795762) (lf 123159530176596))) (node (node (lf 1677795333) (lf 7449600047) (lf 12544308434414017740820) (lf 3277077)) (node (lf 117110136316053) (lf 12416639157) (lf 123709890928845) (lf 3490121)) (node (lf 7969822190145161560200) (lf 69823216672799) (lf 9445746397716005191840) (lf 105562780467216)) (node (lf 123705863954577) (lf 180325276221448) (lf 8523849851) (lf 123705863954577))) (node (node (lf 918828892453707908) (lf 106114751783057) (lf 12618104422856248672278) (lf 3522847)) (node (lf 30238650327059) (lf 12550824091) (lf 53332690001999) (lf 3424599)) (node (lf 103914654638229) (lf 140200551833775) (lf 8389500973) (lf 105563585773596)) (node (lf 368677) (lf 15906513101) (lf 114852565098911132447113276) (lf 368677)))) (node (node (node (lf 10000375941) (lf 162730271342600) (lf 14966972615) (lf 1153061708313116862)) (node (lf 15944596496403) (lf 11363716799950764785684) (lf 8255135771) (lf 3506485)) (node (lf 100615985488007) (lf 139101174472891) (lf 140202699612375) (lf 3211631)) (node (lf 8191210140077751713934) (lf 141300197695649) (lf 1007715) (lf 139650057355316))) (node (node (lf 11208302727) (lf 12685025453) (lf 5704933395) (lf 3252619)) (node (lf 83418980840616371454885892) (lf 11437512784544503578662) (lf 68725718556749) (lf 3440961)) (node (lf 88520954929301) (lf 1564735) (lf 1585320401457348640) (lf 3539325)) (node (lf 35736342700049) (lf 1630279) (lf 958549) (lf 1753174))) (node (node (lf 1677860873) (lf 11879702671) (lf 117112149942421) (lf 3424537)) (node (lf 117110136283269) (lf 106115288703129) (lf 123709890863261) (lf 3244363)) (node (lf 87421711769747) (lf 106115691405471) (lf 1603345246266867780) (lf 85772107743256)) (node (lf 106113677893777) (lf 1794255) (lf 8523833403) (lf 106113677893777))) (node (node (lf 96217938927759) (lf 105564995944592) (lf 999917878962176150) (lf 3408169)) (node (lf 47832447049751) (lf 35738222026781) (lf 53332689936415) (lf 3178845)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 15906472108) (lf 1277980)) (node (lf 3557138469) (lf 13758931085) (lf 1153060609606910140) (lf 3557138469))))) (node (node (node (node (lf 1204357) (lf 3691372583) (lf 5436465223) (lf 14093884496544902529118)) (node (lf 6493974569610265067656) (lf 3959873587) (lf 14564384981) (lf 3162411)) (node (lf 100615582834835) (lf 68723839311925) (lf 69825364418591) (lf 3440993)) (node (lf 34636831121431) (lf 1441187619047702560) (lf 16040714415) (lf 116558836432926))) (node (node (lf 13221798021) (lf 163831125229612) (lf 6510223439) (lf 17249067233)) (node (lf 15944596496389) (lf 103916265447573) (lf 53332555817045) (lf 3473719)) (node (lf 7895918115861830975622) (lf 106115557138589) (lf 140202699514015) (lf 3482023)) (node (lf 35736342749209) (lf 9445602264933327044768) (lf 679987) (lf 116561118134336))) (node (node (lf 13355901063) (lf 15906218149) (lf 14295916691) (lf 3416479)) (node (lf 117108525670547) (lf 855785096552530086) (lf 105181121517887267174711324) (lf 3227975)) (node (lf 101715094446217) (lf 35738356211743) (lf 141302345490593) (lf 3506559)) (node (lf 88521357631633) (lf 13893165191) (lf 7986667575) (lf 139653010145376))) (node (node (lf 79174032212100) (lf 16040583343) (lf 972894631594852500) (lf 3293467)) (node (lf 47830433718291) (lf 4228358203) (lf 139103053652125) (lf 3391829)) (node (lf 51129237069845) (lf 106115691307167) (lf 1859783) (lf 117657945423896)) (node (lf 123708011454617) (lf 7315529805) (lf 17114816699) (lf 123708011454617)))) (node (node (node (lf 872488965) (lf 12282355879) (lf 6375989319) (lf 14093884494345342271550)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 14564384921) (lf 3309867)) (node (lf 118208171548823) (lf 68723570810925) (lf 140202833862875) (lf 3539297)) (node (lf 105014166282395) (lf 141300197744829) (lf 1007733) (lf 138549069316126))) (node (node (lf 1543626759) (lf 12483674284) (lf 123709085573265) (lf 141304224555201)) (node (lf 46730922074117) (lf 828761849185206420) (lf 68725718605853) (lf 3277117)) (node (lf 13745439023113) (lf 139101174472861) (lf 9371950412022486253726) (lf 3449251)) (node (lf 53330676293663) (lf 696389) (lf 2056371) (lf 138551351017536))) (node (node (lf 1677795335) (lf 3288719399) (lf 12544308438262509879364) (lf 3383707)) (node (lf 117108525703317) (lf 855784546461073558) (lf 139103053766869) (lf 3408201)) (node (lf 7969822190145161576596) (lf 69823350956063) (lf 141302345474209) (lf 86871082516496)) (node (lf 106113677910169) (lf 180325276237892) (lf 1777849) (lf 106113677910169))) (node (node (lf 95118293082253) (lf 4362477613) (lf 52232641372183) (lf 3490077)) (node (lf 30238247673863) (lf 12685107355) (lf 53332690034775) (lf 3539285)) (node (lf 85837127663781805736230924) (lf 140200551866551) (lf 130857051930790) (lf 86871887822876)) (node (lf 8265006124671624773776) (lf 7315496973) (lf 14020088513050675347516) (lf 8265006124671624773776)))) (node (node (node (lf 10000343173) (lf 3288653861) (lf 14966989007) (lf 1153061709118554334)) (node (lf 12013723795) (lf 33538661720085) (lf 1008925627905638552) (lf 3391797)) (node (lf 100615985488019) (lf 95509714816837451367415836) (lf 123710025162911) (lf 3506533)) (node (lf 7010483411371519295630) (lf 106115557171361) (lf 974947) (lf 117659824472116))) (node (node (lf 4765048839) (lf 7315234853) (lf 1728595) (lf 3187075)) (node (lf 46732801122309) (lf 34638307680295) (lf 68725987057741) (lf 3350935)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 53332689952801) (lf 3416479)) (node (lf 35736342732817) (lf 5704818693) (lf 1024117) (lf 1736788))) (node (node (lf 1677795333) (lf 7449468943) (lf 102762974726246480931749908) (lf 3277079)) (node (lf 99516339626117) (lf 106115288719513) (lf 139103322218709) (lf 3539273)) (node (lf 10404224882845128286226) (lf 96114251527134608856825886) (lf 9445746397715736690848) (lf 116557896908816)) (node (lf 88521223381137) (lf 181425459019852) (lf 8389615707) (lf 88521223381137))) (node (node (lf 9961593105863934074886) (lf 106114751766673) (lf 12618104419007622332438) (lf 3211559)) (node (lf 47832446984211) (lf 16845856923) (lf 69825498701911) (lf 3490135)) (node (lf 121508719763613) (lf 140200551833759) (lf 68726792233005) (lf 116558702215196)) (node (lf 3557072901) (lf 14027432077) (lf 14020088509751603462204) (lf 3557072901)))) (node (node (node (lf 11074117765) (lf 162730942447624) (lf 16040845519) (lf 1148555359906676926)) (node (lf 29138736029715) (lf 11363716796102272647188) (lf 104576584825608357357961242) (lf 3522869)) (node (lf 118208171532423) (lf 103916399665309) (lf 122610245099679) (lf 3244399)) (node (lf 1318945) (lf 7121298999747529801888) (lf 1007699) (lf 105565330604086))) (node (node (lf 13355786375) (lf 11879686285) (lf 6107619411) (lf 3260675)) (node (lf 86321931657363) (lf 11437512784544503578646) (lf 51132995575837) (lf 3506497)) (node (lf 101715631349911) (lf 35738356244535) (lf 1585320401457250336) (lf 3359103)) (node (lf 53328528744465) (lf 5839118407) (lf 958517) (lf 138552827412566))) (node (node (lf 139273) (lf 16040468655) (lf 121510599237781) (lf 3473689)) (node (lf 6641530511650192507012) (lf 12953526453) (lf 139103322218653) (lf 3293515)) (node (lf 102815008792731) (lf 140200686117051) (lf 1603345246266867748) (lf 86871619387416)) (node (lf 123705863938193) (lf 14631420108) (lf 17114833147) (lf 123705863938193))) (node (node (lf 113810124972175) (lf 1466419) (lf 972895731106496662) (lf 3424553)) (node (lf 47832446984199) (lf 68723839311931) (lf 69825498701855) (lf 3211615)) (node (lf 8117414157133615939732) (lf 1581121) (lf 1957999) (lf 138548935098396)) (node (lf 3557072901) (lf 15906611405) (lf 1153060609606779068) (lf 3557072901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19743e6c72f0e0d 0xb223e8c53d0f9f 0x175430547d38516 0x1f5e2e283550fab) (w 0x113a3ecc43908e9 0x8ba3edc5ed0b3e 0x182a1afc35f06d2 0x1c423eec5990b3e)) (q (w 0x166423947df8e6e 0x193c378847388f2 0x13e423cc1390cb2 0x1704058829c8fc3) (w 0x148423d47e38502 0x1f9e3a086f08fcb 0x1d0435047e98d9a 0x1f5a3f6c6590fd7))) (q (q (w 0x1cdc39a47ef89fe 0x17b43f9c7050fe3 0x1fd62b984b70a7a 0x185a3fbc0f30269) (w 0xbbc0b147f98b5a 0x19620bec17d0306 0x1ff623a87fb8fce 0x200602e87ff8272)) (q (w 0x1aa430585a1057d 0x1bdc324864b0e8a 0x169c23a48038dea 0x16b423248058b36) (w 0xa0415f48078bf6 0x177c2fd480981fa 0x203621c84529017 0x1cfa407c10f08f9)))) (q (q (q (w 0x200c23a48118e82 0x171421c80fd0a0e 0x2056054829c9027 0x205e316862b0f55) (w 0x205c3e286310f5d 0xd741b3822e8f8b 0xd9e0e7815286bb 0x17fa335c7370cd5)) (q (w 0x119240bc5df0c4a 0x1d04372481981aa 0x1cbc336481b8de2 0x1cdc35d466d8d32) (w 0x207e39986da903b 0x1cfc410c7410e05 0x209639786989047 0xb22413c5a30ac1))) (q (q (w 0x1cdc373482986ee 0x1bc2416c7051057 0x19b415048219042 0x1c34385466d82de) (w 0x1a5a417c6bf0e17 0xba40ad4831903a 0x1cbc37442e9893a 0x20ce2cf8606893b)) (q (w 0x182a41ac5df0bf9 0x1d0435c48378692 0x20ee0ec876e9073 0xa6241ec7eb0d71) (w 0x19ba14cc2a30b26 0x3543db42a38c96 0x1c0436f466f8f36 0x20fe11383d70d1e))))) (q (q (q (q (w 0x17fa420c28f0559 0x164422c48438652 0x1914348445188a2 0x110c2324459844e) (w 0x21162d285608d23 0x8ba423c3350bfd 0x149440748498bc6 0x212e2728464901f)) (q (w 0x1a5a426c23b045d 0x1c3434e484f8e6e 0x115414f88518dda 0x1c5439386ea90a7) (w 0x215e2b0845510ab 0x8ba42cc3350559 0x20e439f436f86de 0xa842d384568e7f))) (q (q (w 0x20e638686ec88af 0x1e5242dc5c110a5 0x1eaa42ec79903ce 0x1e2a42fc1db03b2) (w 0x180a430c1db038a 0x176c30548638ae2 0x219e2d982ca90cb 0x211a347c68f044d)) (q (w 0xfe41ef486989be 0x156420e84a110d7 0x1f7423a486d8aae 0x21c625d816e90df) (w 0xea242cc28b10b1 0x1ce2439c1d9065e 0x17c414e8875904a 0x16ec05484bb0622)))) (q (q (q (w 0x21e6397873890ef 0x1d8a43ac8750be1 0x1e4a43dc76105aa 0x21ee43d82db05c2) (w 0xe1c40ec81d0e69 0x19fc39786bc90fb 0x12ec43a829a90ff 0x1d7a43ac5bb0622)) (q (w 0x207c38e475f835e 0xd34440c58107ae 0x221639786f49107 0x221e0d7834f0711) (w 0x1c1c368c72f0da1 0x222e29f83d31113 0x1a92446c5df0c2d 0xaf4352c7450e5e))) (q (q (w 0x17c3a5488f8c16 0x2246396863a8e97 0x8ba449c0030d16 0x1cbc33f48958666) (w 0x22662528468912f 0xab444ac3211129 0xc44886dc9137 0x1cd42f8489187ae)) (q (w 0x1fcc2f8489d8c8e 0x193c35082c0913f 0x1a86140829a8c9f 0xaba450c59d0abd) (w 0x13dc23848a38516 0x1cdc36748a58b86 0xd241c448a78dce 0x22ae14082bc9153)))))) (q (q (q (q (q (w 0xcdc11748ad8b8a 0x7e42b048af8646 0x22ce411860a9163 0x22d61a784ff0a7e) (w 0x1572321c6450c85 0x1c4422786458b46 0x8ba388c6470dce 0xabc156836d0486)) (q (w 0x1bda45bc28b0fa6 0x22e635486f78e1a 0x8ba420c0c51081 0x35c42c48bb8522) (w 0x22b61a488ac917b 0x170425a80b508a5 0x23062ea85f0917f 0x171427f8355111d))) (q (q (w 0x20bc1c3488f8baa 0x171c23848c38a7a 0x20c41c348c58872 0x14f2463c29d1063) (w 0x208429e489f913e 0x20262e388089193 0xb02465c5e7045d 0x3b43f048cd9172)) (q (w 0x1b5638686d48fc3 0x4ec331c64d0cc5 0x23460708138919f 0x1dc2469c3af089d) (w 0x127439c48d58156 0x17c42cf8452893b 0x192432587390dda 0xa325c6990d3a)))) (q (q (q (w 0x1f8a31dc63d0c76 0x16e4325463d85f2 0x192437484528c97 0x17c414e87390b4e) (w 0x4ea324c5b90c96 0x16c09c46998fa2 0x1f4603083d08dd3 0x192605883070c91)) (q (w 0x17b23f1c4590e49 0x22ec16448d787d6 0xa2c15548bb841e 0x19fe3e6867e91b3) (w 0x1aaa342c64d0d09 0xa0414f46ab8c9a 0x193434f47cd8162 0x1a7e44982268c9b))) (q (q (w 0x1502449c2d51145 0x192c14e48a39112 0x192418385a111b7 0x89a324c0b10b72) (w 0xcf430f468b8d16 0x237e24e845291bb 0xf5a470c59d0ab9 0xc6411746dd8dba)) (q (w 0xcc418f822e8633 0x113c2cf85f091c7 0x191e32386e70e6a 0x1b9e3e586210f91) (w 0x1a5e34b87370cb5 0x8c15647358276 0x239e12182ac91cb 0x23a62e080b1053d))))) (q (q (q (q (w 0x197c369c7270da5 0x235605888d491d7 0xe22476c2d511b1 0x10cc04848ef8d7a) (w 0x23ce16a87d291e3 0x23d62e280eb0585 0x23de0e081b50ee9 0x196a47cc5a10c15)) (q (w 0x18d400148fb9056 0xd5447a46358c6e 0x1a0639386808c6f 0x233423b48f58cbe) (w 0x23a632688e8919b 0x23f622988fb0269 0x1f8247fc0ef0271 0x1cbc32e47e18352))) (q (q (w 0x4d4480c6bd0cbb 0x13dc46488a49207 0x24162ef86189193 0xaee161859b0575) (w 0x9542c083430fc5 0xa7a161c6070c16 0x110c23e47e38d2e 0x854145889a920f)) (q (w 0x242603081389137 0x872485c0ad0275 0x16842f8490d83f2 0x11cc410853e921f) (w 0x244e47581389223 0x266063815d0131 0x14f404d88cf0e1d 0x20be417854082bb)))) (q (q (q (w 0x212a48ac3050ef9 0xd544094917888e 0x23362e388cc9027 0x16ec18880b511b5) (w 0x20c6418829a91b7 0x16ec18881a3113d 0xbdc17a85b49233 0xf5c40f86fe85eb)) (q (w 0xe2a285c50b0dff 0xc9418c481f84e2 0x90e121833a8633 0x246e1c4883d0575) (w 0xe2a48ec3ab08d5 0x110c23349039206 0x236e26088da923f 0x2486283834f0c15))) (q (q (w 0x248e16d810d0591 0x249614f85a50abd 0xe9c1d182750631 0xea413b835e924f) (w 0x24ae19389298746 0x17f42d7823b0555 0x20c0cd492d8482 0x66e26084528107)) (q (w 0x18c4497c4910ba1 0x8a4115837c9263 0x1c00281269267 0x24de2c2822e926b) (w 0x1c4a453c8a707a9 0xbac19d471390f2 0x24e6289847a90f3 0x239614588e511d9))))))) (q (q (q (q (q (q (w 0x24ee224850d08f5 0x24f608d844b08fd 0x1516241854508fd 0x206e3ec881b08a5) (w 0xc6e18d832b045d 0x4ca49fc51b0c35 0x16f422a41338cc6 0x237c2f84941875e)) (q (w 0xaaa4a1c4c111bf 0x2516115828d0402 0x251e02380490595 0xaba4a4c7e907a1) (w 0x252e06881550032 0x115a4a6c5070fad 0x115e05a83110982 0xe9c1d483610635))) (q (q (w 0x157642a855c929f 0x11524a8c5710bf9 0x155a4a9c439075e 0x13742ac49558a2e) (w 0x18642b582c692af 0x1c4c2fa495986ca 0x1a6c22b45f58ac6 0x15b416544578dd6)) (q (w 0x256e08a871388fe 0x1c524aec6310ba1 0x5c0a7495f8e4e 0xbac121496182a6) (w 0xaca121c2af055a 0x9641d34963819a 0x966192831906ba 0xe8c1d4827706b9)))) (q (q (q (w 0x9d403e826892cb 0xc9418c825906ba 0xc9c159407d92ca 0x9a62d782ac84b3) (w 0x1154252809b0bfe 0x25442b14967889e 0xacc15681f10b5e 0x169434e82a092a3)) (q (w 0x1c5437688b10e1a 0x130405a8727089e 0x115e0fc83af08ae 0x8ba376c20f058d) (w 0xd94163471586b6 0x25a61d585608e4f 0x5e00b80190565 0xa34426c25b1099))) (q (q (w 0x25ae1d482ad0566 0x110c4b6c0d508cd 0x25c61fa855892df 0x1202321c6430005) (w 0x17c1ea49738a2a 0x25de10982ca92eb 0x25e63d180fd0f19 0xdba1bec2eb06f9)) (q (w 0x8b419d436f86ea 0x113c0b381888677 0x1cbc372867308aa 0x11d437886f50e82) (w 0x19ce2de8439075e 0xdd430c8263058d 0x98416546f18bbe 0xdf437ac28b0fa6))))) (q (q (q (q (w 0x239c157437d8fa6 0x239e28a847c8e5f 0x25ee00380050251 0x5524bec2710eb1) (w 0x1b0c360497f8a9e 0x26061b787d28d83 0xdf24c1c1a10ce5 0xa2c15686f5116e)) (q (w 0x261e1b287d2930b 0x262614586f11129 0x262e01e8043010d 0xb1a4c6c3750dd9) (w 0xdcc376498f808a 0x264e26b84649323 0x8ba4cac25f1195 0x66a18ec32d063a))) (q (q (w 0x24124cbc5c1016a 0x186212fc31d04be 0x10e440d49998b5e 0x266e00d84669037) (w 0x185a33ac6c30ce9 0x175449046c38ad2 0x185c2d5856e9243 0x8bc1b8861a933b)) (q (w 0x25ac1d1499f9196 0x914100496b8652 0xb444c34245803e 0x25be244896e930f) (w 0x23923e6c5c10f99 0xb7c4ae48e585aa 0x20de2e288369343 0x66a458c5bf1161)))) (q (q (q (w 0x170c490419b8b72 0x24b6199892c9243 0x2592401c5c51005 0x16dc3fa496583a6) (w 0x246625d89188feb 0x97a2fac5b70be9 0x74c03e425f8732 0x22de37a88b680fb)) (q (w 0xa22bc5bb08ad 0x18e400146418c82 0xe31f80028c73 0x89a31fc687044d) (w 0x1a3411346878d12 0x1a2636c83d6844f 0xf5a346c6db07ad 0x1b841eb46d98dbe))) (q (q (w 0x127e37d849e87af 0x16a236dc7290b51 0x1d0433845a98e56 0x127e3a0849e8ce3) (w 0x198236dc7370db5 0x1cc431f46618e1a 0x1a2639886888c7f 0x1a1a31cc7330c71)) (q (w 0x1ccc34646878e66 0x1b1e39686c68d1b 0x89a001c7210005 0x1c0432842278e42) (w 0x199e38086668ca3 0x1902364c7010d91 0x1c0436c46418e02 0x19a635b86688db3)))))) (q (q (q (q (q (w 0xb3233cc6b70cf1 0x6bc45a46b79176 0x97e1c6825e8dbf 0x24921c6c31108ad) (w 0x7e42b1445783f2 0x7e4422829a8dc3 0x1cbc00c82008df7 0x1f7c37d4701855e)) (q (w 0xafa37dc5bf109e 0xafa386c34701fa 0x1ca63a487218d56 0x1cae287851907bd) (w 0x15f4396c2490bfd 0x1cce1fd85ad0e63 0x1cde403846508d6 0xfac41f474189ae))) (q (q (w 0xfae2af85610466 0x223430d826706f5 0xf0431d48458bbe 0x11d42398441116b) (w 0x1cc639885fa9177 0x2652492c8030fb1 0xe8c30d861d047a 0x2656292836b074e)) (q (w 0xc7412f8369074d 0x9d413b871484bf 0xe8a1b4c3a90746 0x92c048425f84be) (w 0x268e070847e8e2b 0x251414680230555 0x24b412d822f128b 0x24b64b583a90746)))) (q (q (q (w 0x269615982450305 0x10f621e843b1121 0x269e09d88fb08a1 0xf524d4c4b50156) (w 0x7c42b048a39146 0x113c04d85a30566 0x15f2228c5bd08a2 0x1f7c22849ab848e)) (q (w 0xffc4d549ad9056 0x17fc1208848935f 0x121c2e848498c06 0x26ce2ef861a9363) (w 0x802496c3291259 0xab401189b5848e 0x180c2ff85af0556 0xa344a282ac936f))) (q (q (w 0x9dc13a822e928b 0x26ee072863a9373 0x4da432c4f110c9 0x14f24dec21f0572) (w 0x28434f49bf89e6 0x26f40fa81fb0416 0x1d4a4dec221043e 0xc32b49c19372)) (q (w 0x28401981030caf 0x4ec09c821f015e 0x114a081c6850cc6 0x3bc32145358a6a) (w 0x4ec09c80af0142 0x39405081349387 0x1540278642938b 0x27164e289c3138f))))) (q (q (q (q (w 0x13c443288230a79 0x39415f49c9894e 0x81c22c8643050e 0x87c0fd81f50416) (w 0xa2415f49cb8442 0x271c4e549cd81ca 0xd8c16449c7939a 0xa2c16881211397)) (q (w 0x2746253844e939f 0x129c4e9c4f10a79 0x26fe25389be93ab 0x38e05080e30269) (w 0x275e2fe83ff0af9 0x20ac40887dd08a5 0x276629e87050e06 0x178c2ff49db894a))) (q (q (w 0xc5c11386ae93bb 0x19560018654862f 0xeea255c4ab13a5 0x271c1eb46af804e) (w 0x1aac34289c693a7 0x139406d8464938f 0xffe1ff85fe93bf 0x19024f0c0dd08c9)) (q (w 0xebc1ea49e3813a 0x262c02549e580c2 0x13c07481388097 0x262e07789ba81d3) (w 0x12024ddc0eb057d 0x17642f849e78a46 0x9cc31f869293d3 0x15e6119857884e7)))) (q (q (q (w 0x18fe14582d10559 0x1a4e091811b0015 0xaf24f5c1fb0439 0x8c42fb49ed84a2) (w 0x27a617f89e893df 0x15cc1f188e10bd9 0x2f632a80bc91c3 0x195602a80af0275)) (q (w 0x27c61f483ed0ac5 0x27ce15885af0bfd 0x15e62bc84590e35 0x13ec29f840b0c0d) (w 0x27d61a183868e37 0x14fa4fbc42707a5 0x9c00549f9881a 0xbfc1a0838693f7))) (q (q (w 0x27f621583d48683 0x27ba47fc04f11fd 0x37400549ef8466 0x4ec47a822093ff) (w 0x280e21383c29403 0x182a502c1c902c5 0x1c7c2c04a07867a 0x282e2ee86089413)) (q (w 0xf8e1f183e70fb5 0x26fc07480e31121 0x38c34f4a0d8caa 0x198c1a0865501d2) (w 0x283e137826d0d82 0x27a41f18409107d 0x1cf42a0853d137e 0x9b450786ef0e1e)))))))) (q (q (q (q (q (q (q (w 0x1a7a1f1c4b304de 0x3a4071834b0616 0xe241c583410caa 0x14f438786c10cc6) (w 0x1f3c09c40e38966 0xbfc4fa40e98a7a 0x9b4137868e8cab 0x27d644483d48f9f)) (q (w 0x16043064a0f8a7e 0x284e35c88111423 0x142c4f4881d0681 0xe24185834b107e) (w 0x283432e86bd0716 0x1ad41ac434b8a16 0x27a440e865486b3 0xe2443f821e8a17))) (q (q (w 0x1a2c4f5863a8d6b 0x4e419f80e50572 0x198c342838711fe 0x16dc2f8873d0d82) (w 0x81c1a286b493d7 0xbf45098386941b 0x1bf41a185dd098e 0x1a34344883f0e3a)) (q (w 0xd0c2ee8a109427 0x1a36346883f0e3a 0xe1a38ec43b089d 0x2712508c65d0d7a) (w 0xf5c50987490cc6 0x2856137826d0d1a 0x274e3f5889713a5 0x1832480c9010275)))) (q (q (q (w 0x1cfc306c60f0b2a 0x168441b460f8712 0x285e3f58811057e 0x244a50cc6630271) (w 0xf5250dc3d501d6 0x160250ec65f0da6 0x1dc30886510e46 0xafc01882070b42)) (q (w 0x1fac408818d0c6e 0x3ac09c86590ce2 0x4e2018c5c506aa 0x26b438240778cc2) (w 0x38e1f180e28c23 0x276c301463789fe 0xab410082470136 0xb5414588d911ca))) (q (q (w 0x119c1fc83ba8ca3 0x1c06489db88ca 0x21f643e88c0943f 0x18ec4e287ed1399) (w 0x269a4e2c6dd07ae 0x7c429988930136 0x1a04369821d13ca 0x38410281390cbe)) (q (w 0xb5414587d3058e 0x80446c4a21875e 0x1b9a45ec8bd066a 0x9bc25384b30d1a) (w 0x1c1c10f853d04da 0x197c32e88110d02 0x38410281390cb2 0xb5414587d3058e))))) (q (q (q (q (w 0xebc5078429084e 0x236447282009447 0x24041c44a2585aa 0x4ec47a821c9203) (w 0x22dc46c809b03e2 0x81437a877f11c6 0x4923bfc28b0596 0x287c23e847b008e)) (q (w 0xd2a513c443090e 0x13f421486bf0e16 0x38c451838909e6 0xf421a5c4b307c6) (w 0x1b4c23383e38756 0x4e4005865f01ba 0x11ec070811f077a 0x110c2438a1f08fa))) (q (q (w 0xc2c2ba85f489e7 0x127c3814a2983ea 0x13c421d89d502ae 0x10a4347883f0cce) (w 0x228c51480a1084e 0x26a425985d5134e 0x6560ca808c82af 0x225c21e8209043d)) (q (w 0xe2437786bd089e 0x109c214826d0206 0x142c45180af02ae 0x40e2de84b3134e) (w 0x2892104c5d5113d 0xdf6479837d1266 0x127e232886b08cd 0x40c285834d02ad)))) (q (q (q (w 0x1b62081c5bd0966 0x28320abc4fb09e2 0x1fb415d450b84da 0x13c436e46678272) (w 0x282c3e747ed89f6 0x1b5c36689c71022 0x1b1c2c083c30fa2 0x55c3f683d70e46)) (q (w 0x13c427d83490b8a 0x13c62798a2682af 0x19c438389f90319 0x3ac09c86590cba) (w 0x197413888ee89f7 0x3ac27d81390062 0xf5c2eb8a288063 0x2bc32086430d1e))) (q (q (w 0x269c21384290142 0x13ee1d784b31146 0x27423f6c98b0271 0x109c21486d90876) (w 0x1b4c10f89e50f9e 0x196c32f882b0d02 0x27aa21dc3af0b7a 0x12cc27d82ff0bb2)) (q (w 0x7d411045d98a16 0x1b1436486870f9e 0x27941e884270786 0x4e432f86810da6) (w 0x81c1d7833f0572 0x8942ec42b98416 0x109c50a422589f6 0xebc2588157141e)))))) (q (q (q (q (q (w 0x2bc4e244fb844a 0x228c4d384270852 0x274a2ecc5c51392 0x283c35c86bd084e) (w 0x12c427d81570712 0xebc2e289c90bb2 0x13ee36987d082af 0x5722ecc5c50c11)) (q (w 0x121c2318467094a 0x121c232415d8886 0xef44d146878886 0x284a362c7d10272) (w 0x21943ea853d04de 0x1b0440887090712 0x1b2636b86cd0da6 0x198c2c087490c19))) (q (q (w 0x1b1c070871f0272 0x1b1e1de83c308fe 0x10a436386c90fa1 0x1a2a363ca0f084e) (w 0x872364c43b0fda 0x148c1ef46cd8d02 0x48441447098a3e 0x21ae31088348fdb)) (q (w 0x1f2a279c4f30f19 0x15b42da82c70c26 0xa2c16a89b10ace 0x110c2438a2708f6) (w 0x23d409c45678256 0xf8a47ac21f0c27 0x13fc32f815d0da6 0xef407085670272)))) (q (q (q (w 0x13cc23d847d030a 0xf8e3db8443090e 0x81432e88d10595 0x13ce1c486b50d7a) (w 0x1e3414582d50fd9 0x1b322b3c7a30f96 0x4ec46c865f03e2 0xb2c04d8895040a)) (q (w 0x26a4081877f0dea 0xa2c16a8121116e 0x159c3d1878d075e 0x22f412388d88207) (w 0x1b9c3e48989106a 0x28822b3c2d50f96 0x159c1a580e3067a 0xebc2de89a90efa))) (q (q (w 0x288c32840e38f46 0x1df445e83351266 0x18dc16a89a90f92 0x6143d183af0b7a) (w 0x38c1a784ff0c0a 0x1841f180e38206 0x37444941038f5a 0x1c4c091800b13f6)) (q (w 0x1e8c14582d502ba 0x1edc2218487143e 0x38c3d643e380c2 0x40c276806107c6) (w 0x40e31089b281c7 0x8921f1c12b09e1 0x40c21d87c911fe 0xae619e833f0572))))) (q (q (q (q (w 0x228c0bd84250329 0x17f44cf84a50496 0x177c19a83790bfe 0x1b9c3e481c71366) (w 0x3ac112809b0f1a 0x1df409c88ff0276 0x1f2c28583af1352 0x1b220cac97d04d6)) (q (w 0x8944f480010416 0x1c42000c5bd0966 0x21ac2ff8571094a 0x1b9c3e482258bbe) (w 0x1af41c382f90002 0x65432d865d0fe2 0x142c2de83af04de 0x1b2c50140018f96))) (q (q (w 0x1b444e189e507a2 0x1ad435e820b0cba 0x1f2c15c80010712 0x55a000c50b075e) (w 0x82c33341578692 0x55e1a4815701de 0xf8c3db850b0002 0x38c03087ad056a)) (q (w 0xe1c0b4853c8003 0x19c435e87070312 0x4e43be86590cba 0x127c1a380eb01b6) (w 0x149428e85210f1a 0x1b1a0b4c44309da 0xf7c1dc800b0052 0xc43c6851f0a46)))) (q (q (q (w 0x5a43e585c50692 0x13b4285815d0756 0x1edc2218487143e 0x211c252853c8063) (w 0x1b9c32e85df0e0e 0x3ac1a581390f92 0x1f2c292878d068e 0x55c4d4877d09da)) (q (w 0xc42de83af0a16 0x407180610f5a 0xc620a84328003 0x1f449382670631) (w 0x14f203ec1d312ca 0x12ec29e40e38966 0x5a62d782ae82af 0x120a0cac6290f95))) (q (q (w 0xf442d980e1077a 0x196c36782ad0272 0xebc4d389ad0136 0xe3c472800a8573) (w 0x1841f1828b058e 0x287c23d83c90ada 0xd2e16f8443090e 0xae41c7c4b30f91)) (q (w 0x26a43be43e380c2 0xc9c030843b875e 0xb7c3db83e30907 0xd2e000862d0696) (w 0x13c616f89b10f6d 0xae2285c5b30559 0x1841f189b7094a 0xb7c1a584f10906))))))) (q (q (q (q (q (q (w 0xf2423f42b98002 0x1df21f1c11f0697 0x129425d868701b6 0x198c36886c48907) (w 0x120c29e870f0e0e 0x1840ae83ab0f92 0x18b42768443090e 0x12cc308853c82bb)) (q (w 0x10ec3e483af064e 0x18b416f843b8f6e 0x576276815d00c2 0x120e2d789af0bf9) (w 0x4ec04d82ad0566 0x129429e870f0cc6 0x18421d8329136e 0xae4276815d1362))) (q (q (w 0x222000c00105be 0x1b400d807f082a 0x1c241dd83df08f6 0x119c34383f909a2) (w 0x576221848701b6 0x17d215cc9f50a71 0x9cc0fa85750462 0x182c1a88353137a)) (q (w 0x175432d867d0e86 0x7043d6443b8b8a 0x6c048874c89e3 0xc419383990042) (w 0x27ec1fc82b30776 0xf244ff84670d0e 0x110c2438a1f05be 0x27fc08f876e8063)))) (q (q (q (w 0x9c12c439981b6 0xfe425083bb09d6 0x11fc1cc84670d0e 0x121c50f803108f6) (w 0xc631682df0886 0x6fc018838f0f6d 0x14c40cf81b50352 0xe3e00084f10c5a)) (q (w 0x1f2421d89cf0f45 0x1b3c4f285370f1a 0x6a40e083af135a 0x1edc1ccc061037e) (w 0x6543be8327071e 0x13c416f862d0062 0x6a40da819f0a62 0x1d52018c001037e))) (q (q (w 0xb7c47b878502ba 0x6a40e0819f1362 0x16f4112415d837e 0x1e1c03e8756832b) (w 0x1dbc495874e844b 0x1f43ad438f8f22 0xe621c7c38f132a 0x24b4193878f0966)) (q (w 0x6a40df838f0ede 0x1d621c7c19f036a 0x8941c7807d80fa 0xc40ae84f105be) (w 0x600081a9037e 0xc635c87eb057d 0x2a0aec5c5142d 0xd240ae42258192))))) (q (q (q (q (w 0xe3e32e88ee82bb 0x114a1ccc2710f59 0x13ae29e843b905a 0x2a1ffc3ff10d5) (w 0x208c303451d8896 0x175430345678a7a 0xb544c48a248beb 0x600087bc8c23)) (q (w 0x36c31bc8e30559 0x17f412388ec8ca3 0x18842ef89890c22 0xd3c307461185aa) (w 0x3ac3c4460f89fe 0x1b1620c858a8d6b 0x14fa363c05d13f9 0x103e21383cf081e))) (q (q (w 0x113a364c3fb0775 0x1f6a366c7171072 0x20ac2db8573076a 0x13f429f43b58fe2) (w 0x1bd618385ee89fb 0x1c2626a84c907bd 0x14fa388c48f0ba1 0xb323adc1bf0856)) (q (w 0x18ac2e8477f81c2 0x1f6e31385d08f1f 0x74200817900e9 0x76044808f047e) (w 0x6841a785070ce5 0x23e24a878e80eb 0x5520bcc36504bd 0x12543ed423f8e02)))) (q (q (q (w 0x100631485d084bf 0x11d2339c62d0ba1 0x11f2410c53d1042 0x175448c4823822a) (w 0x22743a1482d89fe 0x12ec18887d50baa 0x5e63128178913b 0x2762312c06502a9)) (q (w 0x219c23f48a3896a 0x42c0a948b7822a 0x54245ec063039a 0x44c0a948d180ca) (w 0x10e441048d980c6 0x10dc252882091db 0x2466013820091df 0x24ae0a7803b02a9))) (q (q (w 0x9c0aa839b0565 0x167c41049658036 0x268e3978200932b 0xdbc48249af855e) (w 0x6bc27c853e937b 0x27161b989229387 0x1862469c5bd11a5 0x1f9c23a49c78b0a)) (q (w 0x32c032814a939f 0x274e2e187d493a3 0x23ce145898f11e5 0x273a4c7c11d12ed) (w 0x14fc36f87030b3e 0x15ac16646df8b86 0x16144cc8726939f 0x139440b4999841e)))))) (q (q (q (q (q (w 0x22cc29e49d5865e 0x276631689b09167 0x27ae07380f10c85 0x27d636e83d71176) (w 0xe7a4fcc5c31035 0x241a0e9c1d31372 0x18a430d4907890e 0x1a46242869093fb)) (q (w 0xdf24ffc4d70c05 0x122c09184810a2e 0x20821bec28b128e 0x251e25484ef087e) (w 0x27be18589ef0715 0x4d2501c0f308ed 0x1192505c69d0cc2 0x197a506c463004a))) (q (q (w 0x6d44d444fb89f6 0xab414789fa9353 0x200a4fdc4690566 0x14f2509c4f70692) (w 0x285627b84b50376 0x203a50bc8510539 0x1872244c4430912 0x2d414e4a218a32)) (q (w 0xbbc19381609447 0x289e197860285df 0x1802515c32f0bfd 0x1c8437c4a2d89ca) (w 0xde42c289048e43 0x21a63158868945f 0x11fa518c42f0aad 0xab2519c47d083a)))) (q (q (q (w 0xb7c1564a3585c2 0x28e62708686946f 0x1c424ddc2811375 0xfe42334a3b85c6) (w 0x257c2b04a3d88ca 0xf143f24a3f8d36 0x290e2c1861c9483 0x53a018c031070d)) (q (w 0x14f2522c2e303b2 0x6a429e4a47835e 0x292e13883889493 0x26ea526c5d5106d) (w 0x11c23e49bb86aa 0x110c243804788f6 0x2946022847e949f 0x1552529c1db0aa9))) (q (q (w 0x13dc5264a558396 0x2966067884a94af 0xe760a6839d02a1 0xe1a52dc9710c05) (w 0xe1a52ec30d0366 0x111c2324a5f834e 0xf14221893894c3 0x118c2d685fa94c7)) (q (w 0x1742532c3f107ea 0x7442974a6785c2 0x29ae1a482be94d3 0x4da536c82b11a5) (w 0x1b40bd4a6f91f6 0x5ee27c853c80db 0x1742538c44908f9 0x124c2e84a738c42))))) (q (q (q (q (w 0x29de26b846294eb 0x54253cc0d5055d 0x22da53dc01b004a 0x14b201fc03d007e) (w 0xc1c1c3452d87b6 0x29fe05887f694fb 0x1472540c8050581 0x1476240847d0792)) (q (w 0x2a0e05f80cb0015 0xa2c16a80db055d 0x12cc2ea8566950b 0x1d7e0e0875e950f) (w 0x164e2c9858d057d 0x2a2605280b70c85 0x582323c4b30c8d 0x201415f416185e2))) (q (q (w 0x1f9c3f580f30b8e 0x924175822e85e3 0x1eda545c5ff0bf6 0x2a4058877d09ca) (w 0x138c26883de951b 0x10ac0d6853e951f 0x2a4e068872e9523 0xc3c14d82370bed)) (q (w 0x1f6211bc7f1109e 0x202407e86a90dee 0x1ae41c24a958b8e 0x29b43824a978fd6) (w 0x12ec186889e94db 0x2a6e212808a9533 0x2682508ca110269 0x9c44804a9d8916)))) (q (q (q (w 0x124c4b6490180b6 0x2a861d78560953f 0x1f72551c1a1070d 0x20cc23a4aa59022) (w 0x2a9e01f81529067 0x1e3a554c5b3055d 0x1c42555c49505c2 0x122c3ed471185c2)) (q (w 0x2abe1708a74955b 0x2ac62ea84f70c0d 0x4ea406c4b31019 0x6c1dd41b18362) (w 0x2ace2338155147a 0x218a0bdc1a902f5 0x92c2be486385f2 0x21544694ab58806))) (q (q (w 0x2ae616d808e956f 0x247255dc4df0bfd 0x105c2ac491d8136 0x131e1f284c6957b) (w 0xea255fc2e30ce5 0x136c52d4ac183c6 0x2b0e17c829a94b7 0x2a562c04d07a9)) (q (w 0xb54479403f807e 0x29961f98a6491e7 0x1b82386c5c70e19 0x12f41da46e18b7e) (w 0xffe2ef83fe876b 0x183a501c5c71405 0x944b2460f835e 0x24060de8900804b))))))))) (q (q (q (q (q (q (q (q (w 0x238222bc5bf08ad 0x171c54048e18b6e 0x20ce2e1883292cb 0xdf236fc4f70dbd) (w 0x18840ca437d953a 0x9ec114827c832b 0x9f62238a1e84f7 0x2ac21ffc62107fd)) (q (w 0xb740124a1f8b86 0xdd61ba8998804b 0x2272470c3e511c1 0xb541be489d8b76) (w 0x129c25883d686fb 0xc041878272894f 0x278e05389e29333 0x16b4123891908d1))) (q (q (w 0xcd442389f30c06 0x1d2a540c4e501b6 0x100c2be474b80c2 0x2ac655a81828807) (w 0x1c942c04ac78c06 0xb9c1a9823908b2 0x181c2f685f1077e 0x204439d847113a6)) (q (w 0x113c37288390fce 0x10e42dc85c5075e 0x7fe0ff829e9593 0x10e41d788a7089d) (w 0x2b2e311888c914f 0xbe422988510531 0x2b362fd85fd094a 0x211a567c4df0ee9)))) (q (q (q (w 0x180a568c5e109a6 0xb542e84ad387f6 0x26dc22f82ac95ab 0x1fac3f3896495af) (w 0x115454484a692cb 0xa7a56cc5c111a6 0x1f6251fc5bf147e 0x66a3fdc1350ff6)) (q (w 0x16842d385f1093a 0x3cc09b419b8b72 0xcbc26f8ac695b7 0x2b7e073847495bb) (w 0x2b8608981090015 0x2b8e07b82890581 0x20ac25e88d7089d 0x194c05c48d78fe2))) (q (q (w 0x10241e940b98c6a 0x1892204c3bf118a 0x3040a7462581a2 0x268c53c4ae58212) (w 0x13e43e049a381aa 0x13dc3c847c189fe 0x15ba3c4c7c10f12 0x2af42aa47c1926e)) (q (w 0x2af6310888c926f 0x3cc07b80ff0171 0x2ba62428a7695cf 0x20a575c7df08ad) (w 0x18cc53a408386f2 0xaf4019810095db 0x14043034101857e 0x140c23a4aef8bb6))))) (q (q (q (q (w 0x141441f450381da 0x10bc1ef4af18a02 0x69c09c4af38862 0xf9429e4af581da) (w 0x12842954af78a7e 0x2bee213883e95f3 0x23e252fc34f14bd 0x124c3db459b8b36)) (q (w 0x6bc46348f98ed6 0x13fc305858f0b36 0xbc3214afd869e 0x59c05181890316) (w 0xbc0c540a38166 0x29454481590312 0x19a437e80a3098e 0x2bdc20583d70d12))) (q (q (w 0x1ae4338853d0a7e 0x1c7a017c6bf0e16 0x10441e085810c76 0xbc1c340a3914a) (w 0x219430585dd15fa 0xd3c30681af0faa 0x7e4418402f89fe 0x13fc1a7859b035e)) (q (w 0xe1a017c02f0b1a 0xbc059c7490d82 0x602017c1af069e 0x1c011801f02c6) (w 0x59e245878e803f 0x2ac2e380f30ff5 0x139c26983de8313 0xe2c19f87ce8817)))) (q (q (q (w 0xefc1e744c7870e 0x6ec0ab458d884e 0x1c7e2c183de82af 0x6460c081910305) (w 0xa7a452c3f915a5 0x2a43bb4ad383f2 0x92c124818295fb 0x1a2437e84c48493)) (q (w 0x8a41168338898b 0x24e04980b88d13 0x1bf627a84ef0db9 0x1602432c5c310c9) (w 0xc14511425384a6 0x12cc5234a238b82 0x2c060fc822095ff 0x2b262ea84f71591))) (q (q (w 0x1862581c663026d 0x284c2394b058c52 0x110c5744b0789ee 0x135c2218a0c95d3) (w 0x219e433847c9613 0x157a4b4c96908d1 0x17b211ac2350472 0x24fa2afc5d7095a)) (q (w 0x184110493f86ee 0x1260248a509617 0x1922528c2970715 0xa0441846498966) (w 0x28341dd8462961b 0x2c4627b8538961f 0x1ca2589c0cf029d 0x2c564018729900a)))))) (q (q (q (q (q (w 0x170c1a480f3149a 0x17b424e88d2962f 0x43c4b0851c893b 0x16fc14d4b1983a2) (w 0x1aec4278b1b83f2 0x88258fc385163b 0xa6a43fc38b10fe 0x26641398b218506)) (q (w 0xebc256871c84e7 0x7d413782208e3b 0xa4c08b809883eb 0xedc2b04099888e) (w 0xfa42a0411783f6 0xf521dbc42907aa 0x82c31d43e980c2 0x70453e49998d16))) (q (q (w 0x12c6258854094fb 0xd0e1a683430d1d 0x55246bc43911ad 0x6c2354b238036) (w 0x3f4402870c964b 0x85c4554b2789f2 0x195c0804217870a 0x195e0ec8b128203)) (q (w 0x18ea413c3af104d 0x73c0944b13816e 0x11c420885f48253 0x93c10644718a0a) (w 0x872594c21d0442 0x18bc4db4037806e 0x88c1ab4b2b8652 0x190435986b10626)))) (q (q (q (w 0xefc1eb42238c72 0x33419389a48627 0xb4c42c42dd85ba 0x76416e4357819a) (w 0xb5c1b282c885bb 0x174c50382c88d63 0xd6c1b0822e8d67 0x176c1eb42c98592)) (q (w 0x1bec11c831486b7 0xe8a2b1c7df0ac6 0xb9c3054a0786c6 0xcbc3cf4b2d8bba) (w 0x12b436e4b2f8ee6 0x2b3c3d54b31897a 0x2c861808b20959f 0xefc1eb86790419))) (q (q (w 0x1df42058ac6841b 0x19e60e8876e8817 0x872016c02d006d 0xb423b80330056) (w 0xb61b2861a8057 0xde1e0805307a1 0x1e4c3ca85df0059 0x1614565402d8f3a)) (q (w 0x876193863e80a7 0x79e0ec81e70ef5 0x1df231fc3450d1d 0xd7a3cac7ad0392) (w 0x3840a74325864a 0x217405a81e69667 0x20ee0e7883a83cf 0x1e6242ec379045d))))) (q (q (q (q (w 0x11da59ac7690162 0x2c43cd44778782 0x2d43b04b378ed6 0x11da59cc8d50eba) (w 0x19e43bd447781fe 0x7343a6467990c2 0x7143c24861838a 0x57c1174b3b9076)) (q (w 0x22bc0c1817f00de 0x72c0f0878480df 0xdcc1b6822e82ff 0x241420f852a86db) (w 0x35c00549059366 0x35e3ae80c5818a 0xc0c0fec1fd0535 0x76c0f2874c967b))) (q (q (w 0xca41348842967f 0x284057864284d3 0x2d433c814a9087 0x94c1c246798136) (w 0x2dc34f42538c12 0xcbc5034b41814a 0x2d0e123822e940f 0x53a5a2c495029d)) (q (w 0x2d125a3c10d03a2 0x2ac3b44b4583b6 0xb244c24b498ef6 0x10ea164c28b0e5e) (w 0x10ee21c8a15096a 0x250e2ea830d1285 0x208255dc62b1575 0x1f625a5c4f9035e)))) (q (q (q (w 0x258a5a6c4f71426 0x12cc5644963866a 0x2d3e31d86fc9593 0xfd42ac8a690aa1) (w 0x1cc42fd83d907b6 0x254442a896694d3 0x15f443548558b7a 0x1b342b0457d87fe)) (q (w 0x29b450a46cd8b7a 0x10e43be87ad096a 0x259e58186f892a3 0x29b62dc84b311f9) (w 0x2a581c1a91041 0x13741ef4b51820a 0x15742274b53899a 0x27f61b589fc8abb))) (q (q (w 0x13e45814b558f06 0xe3e1c781389607 0x280a2c4c5890c3d 0x287409c461f9292) (w 0x2af41338a8a9293 0x268250ec5df0206 0x20a43c64b57892a 0x234a414c0e101da)) (q (w 0x160c5654b599072 0x1f0c12f87ca9597 0x15761d7855c96b7 0x1f1c3d584970801) (w 0x2d7e24b85d096bb 0x2d5627684f916a9 0x1dc446a84b511f9 0x2d8e4f583d696c3))))))) (q (q (q (q (q (q (w 0x22425b2c1db0ef9 0x13e45234b678782 0x170405a843a948f 0x2dae253844e96d3) (w 0x12f625e84ad107d 0x4d21b9c373059d 0x233c3774b6d834e 0x1c36140870c919f)) (q (w 0x295233cc04d0cf1 0xddc4914a558a36 0x103412b868c96df 0x19d43a3818d0c1a) (w 0x1f641f286f90dee 0x13dc21c86df1696 0x170c1a781af1392 0xf9639087d8831b))) (q (q (w 0x170442b85a50541 0x183622a8851081b 0x19d619f83450d3d 0x63236fc28114d5) (w 0x62a0c6c02f0606 0x5660ac86b90ce2 0x23f20c5c33f0c7d 0x155a31fc4b5036a)) (q (w 0x196409a4671892a 0x21460768b6c8e43 0x2af2535c8af0bfd 0x18f25a5c5270b06) (w 0x129437c85ff0c9a 0x170421c881b08ea 0x214a31ec5c70162 0x2db62e081f9075e)))) (q (q (q (w 0x2aea5b8c2810872 0x38433c4abb865e 0x1a1415f88090442 0xcf422786ef0d56) (w 0x2b1c1d1826b094a 0x7e41d7832f10e6 0x10e40f3808f0ef6 0x26c14085c1052a)) (q (w 0x78456e41e7816a 0x79c59a8b390cf3 0x79e14a8b710136 0x20e420483af16d5) (w 0x1a6c34e87e70da6 0x2a242e084390d2a 0x1b542048ad89013 0x19ec341882b0fce))) (q (q (w 0xea413582210cfa 0x134404829b05f2 0x170421c883b0296 0x7e405a809b0502) (w 0x38407e80ff075e 0x1134236853116be 0xe8c0fc8ac28813 0xd5437c883b0c9a)) (q (w 0x10241f287d9067a 0x13dc5b880b516be 0x11b422681e70a62 0x79e14085c30b82) (w 0x1b82204c67f0441 0xb8c3b5467b8ae2 0x23320f3c1e71013 0x158a41dc20b0782))))) (q (q (q (q (w 0x18d41a886f30d5a 0x10e441d83e50fb2 0x2d414085c30b82 0xebc0fc80a5016e) (w 0x8e459683148ac7 0x20444af829b0dc2 0x1bbc37286eb0c9a 0x17042f584a511a6)) (q (w 0x8e61d781f90502 0x1a742c6883915b1 0xbe437d829b0d9e 0x18d43568239158e) (w 0x158c07e80ff1676 0x17ac21c81f9075e 0x26c14085c30b82 0x2d43ba80a5016e))) (q (q (w 0x1b3c562423989ee 0xbe407086fb029a 0x10941d78ac70ac6 0x12542aa855909da) (w 0x8e43d58acf10be 0x17ac04d80b50eea 0x79e0f3876516e2 0x1d64215805f114d)) (q (w 0x7645638369094a 0x17043d1877d065e 0x1dac05a809b05c6 0xb8c04787c303ce) (w 0x10ac4ba42398ed6 0x1d4c4e08ac0862b 0x16bc2f183150d66 0x10342b882f90bfa)))) (q (q (q (w 0x193417181f90dc2 0x1b4c37288110dde 0xebc22a86eb12be 0x1f9c23a80e10b82) (w 0x10e41d784550dca 0x103627b85c30b82 0x8e4206808f0f85 0x1eb40f3876b05c6)) (q (w 0x8e655b86e083cf 0x20d440b8571094a 0xd7c4e3440d875e 0x10342ef832d063a) (w 0x2db2206c4390f96 0xebc0fc88570b4a 0x1ab621c85638b82 0x17041d781f90c19))) (q (q (w 0x10360f3840c8c1b 0x26ca11cc3af0471 0x1ace2ef8619083e 0x17fc2b884a50471) (w 0x10e411cc5df106a 0x13b454a879e8ea7 0x22344de8785067a 0x177c2c28a2f0c32)) (q (w 0x1dd43a98337115e 0x19ec41a4337816a 0x183437582f912be 0x1ec419b83af1282) (w 0x79e21c81e7081a 0x9a43398549092d 0xcde3b082df12d6 0x9a415984831469)))))) (q (q (q (q (q (w 0x2152134c2e30f36 0xca43cd440d875e 0x11b4226833704d2 0x24b42a489b684d3) (w 0x19cc24b83378652 0x120e3b082df08da 0x2afc0a2892d0f35 0x1134134848305c6)) (q (w 0xf7447841e783ce 0x13a40a282410496 0xffc2ff840d0afa 0x177c170844d106a) (w 0x79e0f387ac828b 0x79c120c62d0f59 0x92e0df86e883cf 0x9a607681a90ff5))) (q (q (w 0x9dc2f189d71091 0x9de1d289b904ea 0x774331824b0ea1 0x6243ec87710df2) (w 0xf760cf879301e6 0x20ac3e6855b08a9 0x1bcc37b85a90c9a 0x18f43ec85d30df2)) (q (w 0x170421c80f30502 0x1e6c3d184838162 0x125c33982df05b2 0x79c095846d089a) (w 0x13dc29885c30c5a 0x1df43ca8a068ab7 0x2c435645a98f1a 0x18f64b387d88c1b)))) (q (q (q (w 0x1e6424b82df0ce5 0x25ac56e88d48cf7 0x2cac46a46e98136 0x173c374854903c2) (w 0x19e446a46e98c5a 0x18b4374867305be 0x29bc4a946798136 0x16f43c980f300c2)) (q (w 0xb7c19b85d08dd3 0x1ba631686e90def 0x11b4226867b0cf2 0x2d7a33cc60d0256) (w 0x1d4e316867b85b2 0xb642e883370f35 0x19e43a987618c5a 0x11b4226855b0c1a))) (q (q (w 0x29fa2adc1e70256 0x1a7433088390a6a 0x171c24181f90f9a 0x120e05885c10872) (w 0x1bac326895f08ad 0x2cbc40b45358dde 0x14d445f8453094a 0x177c0fc8acd0ae2)) (q (w 0x9a229ac5c10f4a 0x18fc3c0426989f2 0x120c33d85348cf3 0x4ac21c846d089a) (w 0x2c4298855b0c5a 0xca451b448383ce 0x14d62d785df0f3a 0x9de3c1836b04ed))))) (q (q (q (q (w 0xd7c02684250e29 0x241409c853b0722 0x1d4413b81850352 0x1f9c33187030496) (w 0xf7423a84d30df2 0xb7c3ce8b5511aa 0xad4298843908da 0x12942fe80f30b8e)) (q (w 0x26c29a862d0bfe 0x4ac236844d16be 0x156c24185310c5a 0xca446a427783ce) (w 0x9de0f38277065e 0x24b42de81c90cf1 0x18b43ce879105be 0x2d542de881a86bf))) (q (q (w 0xf7616f8b5e8723 0x113440b84a50722 0x177c298862d08da 0x1dc425a83908a6b) (w 0x177c29a832f0652 0x10e413b826906be 0x171c241855b0256 0x13a2134c1e701e6)) (q (w 0xd9425089050392 0xffc40b82d902f2 0x18b43ce8793005a 0x4ac236844d07ba) (w 0x2d82016c5310c5a 0x26f42de82630efe 0x6d418e836f05b2 0xca43b8879d0f26)))) (q (q (q (w 0x10e4016832d065e 0x156c0f382690c5a 0x18340f3402d8906 0x1f1c37b879c82f3) (w 0x235437441c98c5a 0x177c15a87991576 0x17442a48b5c84c7 0xb7c19489b7125a)) (q (w 0x11b422681c904c6 0x156c0f3862d0256 0x1e4a0e4c179005a 0x1e82131c2df05b2) (w 0xcdc3c942698ea6 0x18b413185d10ec2 0x11b422681c904d2 0x5e401681e70256))) (q (q (w 0xa644318456805b 0xb601687ac82f3 0x2b1c10081cb003d 0x27cc2f18603048e) (w 0x7265a5837a803f 0x4da0f3c2290456 0x1fa446242638d2e 0x26c599426987a2)) (q (w 0xc7634b829884ef 0x183c443825702b1 0xc3e7868f0cca 0xbec4e480fb0c82) (w 0xbc0d7818d0606 0x2dc5b484f7069e 0x134c30040fb814a 0xdc442e41598bc2)))))))) (q (q (q (q (q (q (q (w 0x163401b8ad8831b 0x169414d42579072 0x1bbc253864d0d9a 0x163401b8ad90c86) (w 0x7e41d786fb0d9e 0x29405b85c10872 0x233a181c4390ac6 0x1b5412b432d8366)) (q (w 0x174212bc3af0872 0x16144de433785b6 0x17ec4b8873086bf 0x9e21c8c1db06e3) (w 0x976048808904ba 0xaa1b6c36d0d6d 0xe12015c67d0de6 0x4e21eec6fb0d76))) (q (q (w 0xbe41814483809e 0x8e63e584390472 0xe42181c3f50e61 0x2cdc3be849509be) (w 0x177c3568391816a 0x8e611c87cb0f86 0x128624a81db0ab1 0xce2253c4a51515)) (q (w 0x14c25342eb85d6 0x14e27688fd0206 0xdca081c3030bf5 0x10142054303841e) (w 0xa6c59e82f90586 0x1c5c2b085a50b3a 0xebc12b87470d3a 0x3ec3c681c503f2)))) (q (q (q (w 0x170c2e087c309ee 0x1df401680b50136 0x8e435680b5166e 0x8e659b86ac81f7) (w 0x1bec3ac86cf12e9 0x10941ef82f90862 0xebc2508937158e 0x1df42f084df03b6)) (q (w 0x125405a809b0722 0x3ee07d86ad0472 0x1c6a11cc5eb0dcd 0xb0c1c0858d1112) (w 0x167459e829b0c16 0x1a7438b85610b4a 0x7e41d782570e8e 0xb42e087c309ee))) (q (q (w 0x3ec11c85c30c56 0x8e62e4814e81f7 0x1fe207dc0fb0f35 0x3fc41d42578b06) (w 0xe062428b0886e7 0x2bba041c5270105 0x171c57143918b86 0x102e2e286de880b)) (q (w 0x140a250c2330af1 0x16fc0ff44a7887e 0x45e2de811683ff 0x1bd2274c5bd0e39) (w 0x171c23b45038b76 0x14d62dc864688ef 0x229a11bc5bb046d 0x13040cd45498b7a))))) (q (q (q (q (w 0x156e28b8b188337 0x215a2b1c5b911ad 0x171c1f245798b7a 0x8361e0820c87cb) (w 0x88a306c5c31249 0x144da422385ce 0x16bc30085b313f6 0x36c15984e5055a)) (q (w 0x18ac49742e7866a 0x1236246855a8c1f 0x2c0a2adc5c31699 0x18443e5464781da) (w 0x18fa33dc0fb0cf3 0x1f0c3be80f30b7a 0x1ab651788948c7f 0x258c43582470af9))) (q (q (w 0x14c0c446b7866a 0xb421c80f30366 0x18456d40538bbe 0x1840e089a68313) (w 0x12943b587c3075e 0x1daa366c869108e 0x18fe21c87a30c7e 0xcf43be859300a5)) (q (w 0x196427687eb1366 0x18407981890c7a 0x18fc3d1876b0b8e 0x18842ef802d0d9a) (w 0x21540a4814480a7 0x1e343ac8a2f112a 0x1f9c3698b27062a 0x1bbc37286eb0d56)))) (q (q (q (w 0x1f0c1d785bd08aa 0x29cc12f86b70f46 0xb421c805305c2 0x3ec33d87cb0c42) (w 0xb2c08e893280a7 0x289406b821311e6 0x10ec3ae833510b2 0xb54302837f0b7a)) (q (w 0x137c4db40d78516 0x20ac4a04145866a 0x70409d81498cb6 0xb43e180610872) (w 0x1df419689408877 0xb40308439028a 0x1e8c21d862b05aa 0x5260a48188828b))) (q (q (w 0x1f0a0a2c439028a 0x35c3b4432d92a2 0xd5c1bf832c81af 0x1e8c016814501ae) (w 0x2ae40a2876a81af 0x23c3b1443b81ae 0xa5443d80d70876 0x38411c40d7828a)) (q (w 0x1e342ad840d038a 0xb440984390f86 0x1dac066833505c2 0xdfc196814501ae) (w 0x2aac3b540d7805a 0x3ec02980d7028a 0x20d44a28b4280a7 0xb4c37889890556)))))) (q (q (q (q (q (w 0x5160d9813481af 0x35a11cc64f0cb1 0x2ac3be40d78516 0x10ee04d885905a7) (w 0x170c27b84b51041 0x10e421d876d0eba 0x1d7221dc09b10b2 0x10ec31ec1bb0382)) (q (w 0xe3a21dc0e11692 0x261202dc05b037a 0x26c16a88590876 0x1f2a1c7c02d06fe) (w 0xb43d180f30ab6 0x3ec3e1838f0ed6 0x1bec33e438f80a6 0x1c0c50a877c8877))) (q (q (w 0x1f2c2e184750fce 0xd5c21c846d0f12 0xdfc4c2810d01c2 0x156e16d809b005a) (w 0x1dec3c585c300e9 0x384086855b0f8e 0x3ec1bf8357130a 0xb6c029809b005a)) (q (w 0x18c0254075871e 0x25e43ac88610102 0xae421583df0016 0x18040ac84a509ce) (w 0x9a411d8247077a 0xec402c85af0402 0x24c51a8245001a 0x59419a89631082)))) (q (q (q (w 0xb8414a812b0136 0xdfc19680ff01c2 0xb427b83490c1a 0x1d43e187cb0f46) (w 0x12e029838f01f6 0x1daa03ac6110f45 0x171c476409381e6 0x13b438f888c82b3)) (q (w 0x188401681c102b2 0xffc25280930ed6 0x177c19a8ad1108e 0x1daa03ac0750c42) (w 0x14c03a809385a6 0x251203ac04b01f6 0x1ab420641598642 0xaca134c43912f2))) (q (q (w 0x22541178835048e 0x188404d8268848f 0x7bc54d853a84d3 0x2e40a581bb096a) (w 0x804105800d12f6 0xabc38082bb048a 0x9fc14486ab0e06 0x11d41f286f90fce)) (q (w 0x9a419e825b04ca 0x1614422861909da 0x171c1238229145e 0x35c0ac86b70f46) (w 0xdfc2ef843908da 0x18840958295005a 0x14c03a82e10136 0x162203ac04b01f6))))) (q (q (q (q (w 0x53205cc52706f2 0x72435940d780ca 0x15f41ef82290456 0x2d2419a8ad107fe) (w 0x260a0e4c6110c42 0x1e2c276833d01fa 0x16145178abd0c32 0x56435b82470ef6)) (q (w 0x1e842e381c905c2 0x177c029809b0c22 0x12c07d80750c42 0x7a016c02d06fe) (w 0x137c434833515a2 0x2aac049401f8c56 0xb4029809b003e 0x13b455e401f81f6))) (q (q (w 0x12e3808150805b 0x14e26585110aa9 0x1d644a89dd045d 0x3ee42880ed0ff9) (w 0x1f74303871b1105 0x167c387874915ee 0xedc14184a082b3 0x1b4c387829f08ae)) (q (w 0x198c136884f0fbe 0x4ec500865b0cbe 0x7e42df80610382 0x213c3ef81788393) (w 0x1ff409a417983f2 0x39c505829e8403 0x213c5754247850a 0x9961a1838684b7)))) (q (q (q (w 0x7263cd85eb0391 0x156449b8a6507bd 0x4ec3c6819f00a6 0x135c0bc865b10a2) (w 0x1f0c03084910c56 0x1e6c0e4801f0f6e 0x31c48b40538ed6 0xa0c12784a082f3)) (q (w 0x1c3c14f890d076e 0x213c12d86810da6 0x280432d865f0cc6 0x7e42df80610276) (w 0x6a40da85a88393 0x1eb416c862d0392 0x14c3cd85eb0f46 0x1eb416c860e8393))) (q (q (w 0x9a63e187b70f46 0x14e02981c9003e 0x1daa0e4c4e5144d 0x8c235405380a6) (w 0xe9413a88488507 0x177c396880a850b 0x133c27083de855f 0x89e113835885a7)) (q (w 0x13dc23a843f02b1 0x10542b7432d8b86 0x2a9432c43578d8a 0xd3c283885101f6) (w 0xbf4184868e81f7 0xd661f883ba85fb 0x213c1bcc5bf15a5 0x14c14081890cb6))))))) (q (q (q (q (q (q (w 0x29aa029c76b0f36 0x2bcc21a438f89ca 0x5fe0bf8774874b 0x212c2358733100d) (w 0xeb45b343e589ca 0x2822206c3d507a6 0x11cc41988bb0822 0xf0423c44118b86)) (q (w 0xd34051443580a2 0x27d421f839110ca 0x28e27b85c3084e 0x10d21c8c0f10905) (w 0x9543ee443581e2 0x170c208883308ea 0x115e24887408823 0x294411044738c56))) (q (q (w 0x26c23987c28907 0x198c0ac44a180a6 0x11d421f81c11212 0x1eb43f384f70b86) (w 0xedc051853e82b3 0x28e27b86d50e16 0x2ca414b81f304c9 0x190405186bf0d06)) (q (w 0x2b404f86390cee 0x4bc07888110fce 0x3c60ac87ad025a 0x1eb432c81c11211) (w 0x173c425415981e2 0x8a4181836d0b66 0x1e343ac81c700de 0x14fc252842b0efa)))) (q (q (q (w 0x384076812d0a7a 0x26c078870302b2 0x14c3d184f70152 0xdfc134406f8942) (w 0x204427b841081e3 0x4b600f80f10fce 0x3b43d182d90b51 0x18b41bf80ad025a)) (q (w 0x7741b4412d8152 0x1df43ac82d9065e 0x13dc316875b0f46 0x7c078812d0e06) (w 0x1be029806f0152 0x1bc078c01f0f6d 0x4b62e1886e80df 0xd242058a130d4a))) (q (q (w 0x56607987ad09ee 0x71e3f388110821 0xa14124835d0f19 0x4e43ac819f0352) (w 0x1840e386590496 0x1df4546832f0392 0x2a404d81590c5a 0x128427b80f3015a)) (q (w 0x1be078806f00a6 0x5660e386590271 0xe3a037c06f0f35 0xe3a0eec5df145e) (w 0x177c27282af06be 0x1b04342848283e7 0x1be03787ca8493 0x1c3c132c6631211))))) (q (q (q (q (w 0xa16054877c84d3 0xa120f9c62103e6 0x14aa0eec62103ba 0x1cc4142c3d907b6) (w 0x27542ff8323108a 0x7cc0ee877d09ca 0x11cc03785df0c42 0x14c054809b08da)) (q (w 0x278c0c5405381e2 0x776029879a80df 0x2ea0f9c43f08e9 0x1daa05dc6350ca6) (w 0x81c45541dd83ba 0xa14422429786a6 0xc8e03c80888607 0xd7637d891d0531))) (q (q (w 0x16b41afc3bb14ed 0x50c2ac8a6914ca 0x183c26b862b01a6 0x28b21b6c49308e6) (w 0xa0458d438f9562 0x120e22284628823 0x25a2250c0c30015 0x2c9a288c4370b46)) (q (w 0x2afa2adc7eb0fce 0x1c36445898926 0xbae175857c8b53 0x2a40da8a0b06f1) (w 0x2a418e813a8afb 0x1394515431d860a 0x18364b287208b9f 0xf7a1e9c91307a5)))) (q (q (q (w 0xfec23546358bc2 0x18e62ef880b0e62 0x17f231fc2df0ba1 0x17f615985af1356) (w 0x26dc270845f146e 0x193e31f832905be 0x2bd2329c5ad08c5 0x1644288467780c2)) (q (w 0x7ec1d985608a23 0x135c506835e8b23 0x18d631a873086bf 0x161c10883c70add) (w 0x10fe21f88908b0f 0x60233dc09501bd 0x196457a4683940a 0x124c19b468f85e2))) (q (q (w 0x1a963f18188866f 0xc760d981f90639 0x2abc19b81e705d5 0xb417841e78d66) (w 0x3cc09c86590b06 0xc743cc86110f42 0x1acc19e81b300c2 0xb4c272877b0f56)) (q (w 0x50c2ef8370805b 0x1d0430784d706da 0x16b41af436d8922 0x1ab61cb855886e3) (w 0x2292359c5ff0206 0xd7c2318a650d5a 0x1ab626b86b30b5a 0x17fc36485ad14ed)))))) (q (q (q (q (q (w 0xa9c06e86b393fe 0x25f43a582208d6f 0x1b3626b86b68d8b 0x135c0818a6506e1) (w 0x1b5628c8aca86e3 0x1f3a36fc0810845 0xbf426346e98db2 0x10a425c85408de3)) (q (w 0x1bd613683888973 0x26da378c6f1068a 0x1ca409643298652 0x3f61aa80fd1006) (w 0x4b62ad8703148d 0x9e21a6c34d0de9 0x194c2ff46f5847a 0x52e031814a8ca7))) (q (q (w 0x27aa1c7c4e5071d 0x9bc1c546f780aa 0x75c1c743098612 0x9542c0438f819e) (w 0xa340e945818c0e 0x34c250428d867a 0xb3e08e82ce8c0f 0x2b7a38ac3051545)) (q (w 0x8d418b47178882 0x18044d582b0846b 0xb3e10982ce862f 0x180618281bb1061) (w 0x14fa38dc4270d19 0x562204c05f0812 0x3ee07680fb014e 0x196433187e70659)))) (q (q (q (w 0x10ac20441598272 0x1a32196c1c304e2 0xd34204c2c30bb6 0xefc38ec6c11022) (w 0x222c3878703075a 0x1c7e27b853f141e 0x1c76387871d0e05 0xbf61a682fd070d)) (q (w 0x14fc255826d0e35 0x1c2c11081f50972 0x1af435f8811112e 0xbf238dc1bb0d72) (w 0x1c7425586d90686 0x13dc38f84270852 0xc2618482fd8376 0x1f9c40881fb0145))) (q (q (w 0x13dc35c86bf0e36 0xc24051c0610376 0x70407380f30ee6 0xf7a184c5c300c2) (w 0x22541ff85ff099e 0x177c3c68b4b145e 0x4e432c855b0f96 0x1e8c0e0806101e6)) (q (w 0xd0e0ee876b0cf2 0xc841818a2f00e9 0x177c15787310bfe 0x1da43e38611005a) (w 0xdfc23681dd0686 0x13940f382d2805b 0x6ec0e1874c80eb 0x1e6c12d86ba83cf))))) (q (q (q (q (w 0xc8c0f3897d0716 0x51c00582eb120a 0x30c06980cf0286 0x100c1ed82f90136) (w 0x40c2ff86390ae2 0x11b440582af0e62 0x29d42498aaf06fe 0x1d20a1c7c30bbe)) (q (w 0xe2a03ac14306fe 0x50e0dd8305163a 0x1f2a0f3c0cf07c9 0x79a016c02d00ea) (w 0x1d654081dd0926 0x6ec18283491619 0x1df43d181f90b7e 0x1d40ee83370f36))) (q (q (w 0xc240ac41e7805a 0x96e31e876b00c2 0x117c2fe42af955e 0xbae4db8ad709c2) (w 0x1844c880fb0f19 0x170c3be876b112a 0xa2c557863d09ee 0x1d42e882eb055e)) (q (w 0x3ec16a825a81f7 0x1d401681e7155e 0x28f4357402d8f86 0xacc51a85b312da) (w 0x29e203ac0d50926 0x206423585b31232 0x35403a83330bf2 0x239411240758926)))) (q (q (q (w 0xb1c10788951136 0x77416a828b11e6 0x79e12d87ca81f7 0x16cc51683fb062d) (w 0x17344ef846b0b5a 0x139406d82e7066a 0xcf407d81e6841f 0x1df405182fc81f7)) (q (w 0x13cc0ac826f01ce 0x18f42e1876b00c2 0x79c14582d50dce 0x17ac0ee820f01f6) (w 0x27143d140a38c42 0xbc1ee878d0692 0x1d641c782f9115e 0x83c3cd81f9065a))) (q (q (w 0xeac52c85b30b5a 0x124c06784e508d6 0x8641ea40e789ee 0x10243d18429115a) (w 0x1b3c3a189c50b1a 0xbc37d878d0d46 0x1e6c1c782f9115e 0x39c136826f12fa)) (q (w 0x16b410785c309ee 0x11ac1d58a590b66 0x1b9c24980cf09ca 0xb8403a40e78bd6) (w 0x53c0328b5080eb 0x73445e860702aa 0x1d643c685cb01f7 0x7e4182832d005e)))))))))) (q (q (q (q (w 0x1e6c27b84930efa 0x1d42f580e70dce 0xb601687c30146 0x193c3d6402f8482) (w 0xbe017802d03ba 0xb401785890f59 0x1b341b681dc805b 0x18ac248860f08e6)) (q (w 0x3f2016c02d08da 0xd44305402f8a0e 0xb6420040758bba 0x28fc2d385788147) (w 0x2572073c1f9075e 0xb644e540fd85b2 0x79e188889e82b3 0x2662107c1b50976))) (q (q (w 0x262c1604219840e 0xa0404f80ad0432 0x9062e289ba844b 0x16e405a8a17132d) (w 0x7dc1d8885284b7 0x17841ed873083ef 0x69c3a742af8996 0x6943aa42e7837a)) (q (w 0x264a0d2c2e70f0a 0x110c242838101be 0x2434127822085cf 0x1912175c1f900c2) (w 0x1f7c30184550ae2 0x16c42b742fd9056 0xc262898a308607 0x17da18bc0050249)))) (w 0x4d2190c5f30b1e 0x21fa008c1390022 0xc8e0e0826f0616 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,99512312578073),(1,220453289377796),(8,1261025489527685125),(11,846777897163235461),(14,66800826099900788803485832),(15,16979255381),(18,77681453790995008613195909),(21,15348222541916635693063),(22,16980287575),(23,572022029701013535),(24,292173496603584993957834391574),(27,180325745983495),(31,534855083523314627053924458628),(35,999917878962176135),(36,972895731106242695),(37,65288783476258499906945172),(41,9334863232798682423321),(45,2398355979149095649297),(54,56825417187140972093513861),(55,160951247718098388582639247366),(58,14093884494344268242999),(59,1932061834005889032),(62,9445602261634590695440),(65,9408771818932743168154),(71,139103321915545),(73,85772108210197),(76,959367336615452819),(81,140202229637303),(89,1724914395572043808),(92,1148555357825917087),(93,25388475337673277540712452),(94,25389360799403214108672004),(98,99516339626118),(107,65287897906426778783719557),(113,12987070831177568526368),(115,53881774448660),(116,29319919527889374464360456),(120,16980279383),(125,7969952807728897532049),(126,123709555220663),(128,421969742839342269307199717212789095317508),(129,1153060609606779089),(139,195719647109125),(148,529896674200279170007562338438),(150,3579082729298489434143),(153,15975024496765919461384),(161,3578961113415846068253),(162,10330469431197724491796),(164,3210116319877456404500),(165,55616491349509745386070151),(171,12987070831177568362525),(172,869295345343127702),(174,15237582613718174720022),(176,981889732597473426),(179,139103322169528),(180,1130504673687797908),(188,1139529467276009619),(189,12986944727638752878617),(190,544759509646406076895413289100),(191,8301899612812734611484),(196,1261055728110739476),(197,1819489987813892140),(198,140200551743647),(200,67405731857672160349945996),(202,15385733114479583600708),(205,4612068857384486019092),(210,864777999537676313),(216,10330307299411780313096),(227,15237582613719650844676),(228,9445872506201683009693),(233,58337681405932864185557137),(238,139100301754455),(243,2535603292888472296343973581291549),(249,12618104422856517148694),(250,162732083355656),(251,35061985084641086548377605),(254,11363716799950764785709),(255,1387137825643855877),(256,292182262238213470250569220116),(260,314474553190431072933779046432),(262,27204041017110589860069415),(263,309521886338924840859684020249),(267,6491138631658601506050866701312037),(268,2140070034721686568964),(270,869295345544437908),(273,20936639163825941692445638604686934020),(274,8052884171139521842748726695895061),(275,38083487868852574695555102),(282,7220844863092202050647556176068636),(283,15385147558008279416877),(284,10367601624420723245078),(287,65288783476258500376731796),(288,11437553313092724842521),(289,623979815286658158755778363540),(290,1351821),(291,287228385206301860954808418323),(292,130868618288730361081012232),(293,1261061223655587857),(297,63478060952964682481485113860569940028),(299,1153061707239284943),(300,7121271974300132548756),(301,37782068178777850683736093),(302,62871226944392128122421384),(303,140202833543321),(305,1391626030229389320),(306,238046415101974),(308,194065949990934),(313,51177813426141151448497196557270286352),(315,7969822190145160536085),(317,12886352016),(318,118761551470739),(321,8117540287062857785477),(322,1008928926440464542),(326,477901681466895742756904378431),(331,11437553347727475515439),(332,1387141674136010772),(337,3514653),(343,140754468741339),(348,3579091739247529984008),(349,1396149973036613654),(353,945824577910340324922669670444),(356,9371774752393350267028),(359,855784546461016199),(361,139103053717710),(366,990898033041580185),(371,626465669888815059372287918226),(372,1270082716897075218),(373,162731278065689),(375,8043649714781443809426),(376,15237433991081979469849),(378,124258908332187),(382,8458398706495536186244986965622804),(385,130856045297830),(388,77379554463065167384281233),(393,1837518131829506119),(394,180326417072145),(395,6715326495144419672197),(396,106115557138606),(397,106115557081245),(398,292763114783580168),(400,1711436585126035516),(401,37782510824066178569412616),(402,1148524020670898357),(404,9445872497404247736501),(406,436900845263814673),(411,140751784042649),(413,9298023808193663434908),(416,11806479192865621934111),(421,972895731106103431),(422,1441221704109383712),(427,9371963917873096016038),(428,14027366532),(429,1837538475210555468),(430,1032535088169657762766052040740),(431,9335065929974743187660),(435,65289115531152180200521864),(436,77378373745326616365760657),(439,140200551833772),(440,9445872500154570547409),(441,391858251249369095),(442,9445881489759491514543),(444,169328347856916),(446,9371959417570392973447),(448,1139534415213011077),(454,562996688168853533),(456,1261055726567235591),(460,12885303313),(462,77681453772958617790742664),(466,1013429776953229516),(474,229256563695693),(475,12987985061900783452168),(489,2951794321361308139528),(491,224306412503116),(497,972895731106177159),(500,180325276221465),(501,7220825050611112224953340615049252),(511,140204712763580),(512,140202229637304),(514,1396163716931960851),(517,11437553318590417379350),(518,812115869812244589168069509124),(519,12987985061900917964832),(520,169328817659957),(538,423386195876323335),(541,163282040619061),(542,3136320334185749331972),(543,26297199087456973920190468),(552,881516073602662532766231076932),(555,1153060607929000084),(556,224854020571180),(568,945889557857643590370040889423),(569,139103322153108),(571,1540278906819895303),(572,28412966809682178847457288),(577,990912329042010308),(580,1148536116774953113),(582,1013428126007681177),(590,37783433390988083417751634),(591,8043753310768959438996),(592,959350843269759108),(595,12618104421206980812825),(600,12986944723789992796192),(604,1585320400316006429),(606,37782363340203724858834988),(610,29017651170518961356374044),(611,14906410399176231149600),(628,186925366075477),(629,287231409033736142291944603668),(632,105559626096665),(637,154486081880089),(638,12986944721041146249247),(641,14020088513050138124341),(645,950362887817699476),(648,13135072689507143409700),(654,999917878961684612),(662,9371954918370355814558),(666,15385147560759206117436),(674,8302003222551192674454),(676,414379000178802696),(685,15237447501881062907935),(686,4280131067742616461394),(687,14020088509751603454037),(689,15385147574503235821645),(691,314473646569911886701293961248),(700,3615944689499939045396),(702,3578907068569640706070),(704,945896811412547767346676744255),(707,124258706907271),(710,1477234009930588228),(712,195720855175173),(713,1396180210076278806),(717,1720444882952634419),(724,15906414739),(743,9445872513898264404125),(748,14093884496544365264951),(762,14093884498194169970782),(768,287231407963689860433635999773),(771,117108257235078),(774,232759023551541112353339916308),(775,139103322153144),(776,140204712583349),(777,1337586683192983560),(783,26297162157935633918795784),(786,65288783476248604302254213),(794,1153060607593398476),(795,6789217068525882155156),(797,218254266122244),(799,140751985451189),(800,222652312633348),(801,224851335888900),(803,35666890761360860283920409),(804,4612122914324849532953),(805,11400650838089163833364),(806,3547445),(808,7859141737249454276765),(809,77380587498748243787415740),(810,11806488233050628382752),(811,65289853441461269392728214),(814,3449113),(816,3514649),(817,3547417),(819,18740379517029239962648584),(820,3350811),(821,3416349),(822,19275672069133640936976286897315938316),(823,84122639433780),(824,9445746397715199426713),(825,139102718009528),(826,19647369106213181461676036),(827,1261055728781877273),(829,6641530511650326749316),(831,2892073),(832,3481897),(833,36558191927280464109599749622318907532),(834,3547433),(835,120960709206164),(836,864795044384989340),(837,217707194990636),(838,7748194933777994114737284432904236),(839,232759023920584092863374237704),(840,1013430876867567764),(841,118209782145156),(843,2531609),(844,29319919527889374464344072),(847,2140029502323630850052),(848,11363716799950899028004),(850,287228385280165408339654811668),(853,3547447),(854,77380587521266241924243641),(855,13691822245),(856,9408708772937214402710),(857,633901772974231069892523032708),(858,7895918079571503816727),(859,5192923324204900924559548483018901),(864,3547457),(865,1153061709118423239),(866,1333149062249586724),(867,1477234008655077393),(868,15906414724),(872,3449161),(873,3481929),(874,140204712927439),(876,222657145061452),(877,126035018231867610875183154),(878,217709342736460),(879,71939277558301698171330695),(880,195720318058549),(883,17248010364),(884,3320765255824458596401),(886,855785096552530095),(888,14906410399175895416861),(890,105565801291950),(891,1842020078028251145),(893,229252738285621),(894,1783478785128718412),(895,192970331111500),(896,828761849185075337),(900,123709890928846),(901,3514721),(902,11437373174605322559519),(904,140751918243993),(905,65289927304998759641268374),(906,11806208975238309601309),(907,12618104422856248205331),(915,9408708773487305965734),(917,140202833862860),(919,828761849185280148),(922,1391629878721413128),(923,9445872497405791477908),(927,3137857),(928,9445872500154570547348),(933,10201726985),(941,1585320401456799761),(943,711652310518341665),(964,1144031963700273247),(967,139103322177720),(970,88521356869660),(992,9408857399971791863974),(994,141295566454848),(999,222105711362097),(1000,180324605132825),(1001,855785096552554646),(1002,14093884498194169839678),(1003,14093884498192558907423),(1004,12618104422856248696854),(1005,140202833805496),(1006,1720444882952806462),(1007,3416421),(1008,3579060201952221798408),(1010,9408812373322977894598),(1011,3383639),(1013,3383607),(1014,9408807852679108116639),(1015,14093884498192760234015),(1016,3416445),(1017,3121505),(1018,4612235510914549915680),(1019,10330568524683647590420),(1020,1153061708313116883),(1023,292182262238213470250569220104),(1024,292182262238213470250569220113),(1026,1540282755446104086),(1028,12953526296),(1030,102763306875732796166021140),(1031,9408812373322977501337),(1032,3383679),(1033,572004987136565279),(1034,93091568025196665124397081),(1038,3121473),(1039,1441187618913255441),(1040,292183169190877664491052728342),(1041,8191327264458147291289),(1042,3449141),(1043,1603345244723240996),(1044,77075810226508329184862231),(1045,3416405),(1046,4686035998005518393373),(1047,1445708812874547232),(1048,287221736446443471758726299680),(1051,14093884496543291547703),(1052,3514709),(1054,2629943),(1055,3320765255823988736044),(1056,846777897163399315),(1057,1842018978516606982),(1062,105015844151461),(1063,3416373),(1069,25692699239112873404039188),(1075,67103352950426848959185046),(1076,1139548159779184797),(1078,77379554463061318557016224),(1080,703187724824897537175839735820),(1082,37783433305389451108974621),(1083,37783433305389451108917273),(1084,9298023809294114586780),(1086,314474553190408538990710325280),(1088,499949041896489006),(1090,3449175),(1091,11806488217657465503775),(1093,3579091732649788833800),(1095,38388006895662307465281567),(1096,3320765255821304053764),(1097,100617461989524),(1099,3449129),(1100,959382182505381981),(1102,314474553264218049226603929629),(1104,1603349095094517796),(1105,2576153251072795848445747727147028),(1106,1153060606586691772),(1108,11806488200064608370720),(1109,11437512784544503603238),(1110,11437553318590417379366),(1112,195719646969909),(1113,314473646569853338256736239648),(1114,1787976885586771972),(1115,65289927250955564112724121),(1116,2810167),(1117,119998505701174801837768708),(1118,7969822189595405721735),(1120,14020097521899197399100),(1121,29319919527907518889558048),(1123,287221736446443471758726266900),(1124,38386973855493775927328800),(1125,140204578291884),(1128,65288783350142316842197125),(1129,186923151433810),(1130,810733700538114069),(1132,65289927187891973176565895),(1133,562996686222671901),(1134,1148555359906676799),(1135,309521886338902317915691253780),(1136,1711563579859804237),(1137,103915996954781),(1138,103366375415941),(1139,9408852906269715611798),(1140,15975263202941212065817),(1141,2695449),(1143,547233272554991255436573016086),(1145,104465887043719),(1146,1771058585455820980232),(1147,864776896871931929),(1148,14563311640),(1149,2793753),(1151,1261038134381191175),(1152,292768062317428753),(1153,19647258394216945212899348),(1155,122060220833942),(1156,153933775577110),(1157,10330415389651463372805),(1158,162731277991944),(1159,14020088509750529458227),(1160,29319919505397767626555414),(1162,85766269542453),(1164,13221855397),(1165,19647332212727234408218646),(1167,972895731307806868),(1168,14093884498192089227295),(1169,855784546461016217),(1171,77378373754333815486283921),(1172,77380661164111953577377937),(1173,7969822190145161560199),(1175,140752589594808),(1176,123709353894072),(1177,1144019871287582878),(1178,963857191877664901),(1179,9445746396616225054880),(1180,8302007728900404797638),(1181,1013430327178879174),(1182,972895730301067411),(1183,9445881521098324369567),(1184,186922681647124),(1185,314474553190377023139368640532),(1186,103366643876021),(1187,37783285731457754636484630),(1188,2951785314162053398536),(1189,65288783476258500376731781),(1190,14093884498192089145375),(1191,77378373727311667630702749),(1194,77379554463065167451390111),(1195,77379554463061318959366301),(1196,77380661420819881116754098),(1197,65289927304998759641268377),(1198,123709555220664),(1199,3481957),(1200,7969822190145161576581),(1201,9334881263145278742681),(1207,968391031027835033),(1209,9408852906269715513494),(1211,828762948696719495),(1212,100066162040855),(1214,9664208945),(1215,636369190424472543453699539080),(1216,9408668240540769550486),(1219,1148524020133961878),(1222,1148519072331612335),(1223,828762948696793223),(1224,828762948696924319),(1225,9335065929974743187604),(1226,304568916554973918433837842454),(1229,7969952822021810364549),(1230,9445881514501053399206),(1231,9445881505701738938527),(1232,123709555220661),(1233,7859141737249454104708),(1234,66497856883338167377436820),(1235,27808430103891370167140360),(1236,3579051193653321211912),(1238,126037453499358649667723332),(1239,828761849185075332),(1240,140751918506168),(1247,12986944727088862855199),(1249,12986944724889504325663),(1252,38387748641265069089865760),(1254,11437512784544503373843),(1255,1076464776895717526),(1256,55616491367525793297211525),(1257,14093884498192559169598),(1260,1139528917520490680),(1261,972894631594459268),(1264,8117540287063797440645),(1266,180325611864089),(1267,7969961827575153287318),(1268,14020088509750529499195),(1269,1842020078028251140),(1270,93696104699460627078701094),(1271,940931148534666665823371108384),(1272,1603345245260062756),(1273,77380587498732848476881044),(1274,6936876266711220201467943093215236),(1275,1477234009393643528),(1276,314471832295657678928018063380),(1278,1148555358832697503),(1281,12617964804669589348377),(1286,990910679573217413),(1288,19647332235236435579551764),(1289,103670074941846170930438166),(1292,1950076232515371016),(1293,24181025397202181765144584),(1294,1153061709319749852),(1295,14093884498193632993367),(1296,9445881514501254799550),(1297,11363577191111095369757),(1298,103366375415980),(1300,4612235508164025917485),(1305,972895731106570390),(1307,869298094323679380),(1308,1139528917520588948),(1309,140751918342297),(1310,972894631594926228),(1312,1148536666665402575),(1313,1153061707239252158),(1314,7969862720892540469396),(1316,12986944728738600050713),(1317,1441187619047473169),(1318,14093884498192558989367),(1319,122060220833927),(1321,77379554490089514531528857),(1322,77380661308244735986753693),(1323,115457101809195093984813111),(1324,9335025395928627650713),(1325,77380587521266241387331744),(1326,11806479192865823236121),(1327,11806488200064943775769),(1328,990910679572709523),(1329,1013428677844312271),(1331,140751985352857),(1334,309514329408786528776199782420),(1335,1535741218305245192),(1336,999919528296767638),(1338,140751784050841),(1340,7859141737249454194841),(1341,7969880750134456926341),(1342,96718677692073663508422681),(1344,1153060607123431581),(1345,86321931657350),(1346,959367338091905181),(1347,314474553264276597673174933536),(1351,121510330744989),(1352,1585320401456848913),(1353,6789217068525815013509),(1355,1400655222401368112),(1356,309521886338924840860489351197),(1358,123709488111797),(1359,959382182505652377),(1360,1603345245595672612),(1363,534855083523314630902685024391),(1364,950360688592978068),(1366,140202833797304),(1369,65289853518022463259353236),(1370,1941645),(1372,139103321907353),(1375,139102718009497),(1379,77380587498732847067537556),(1380,4686035998007800537143),(1386,140751985369269),(1392,118207768879236),(1394,65289927187903518518485139),(1395,26296165952668867930267652),(1396,1139534415213011140),(1398,76776087713465529613615257),(1400,38386900045993434027507756),(1401,123709689569425),(1402,10330568530181138620424),(1403,1585320401457225760),(1404,8265145769249180598430),(1405,29319771904421380357472300),(1406,7822122094977765023765),(1407,106390084249006641368277023),(1408,162731278073864),(1410,1148555359906439358),(1411,38386973832966430800666646),(1413,162730942431257),(1415,990910679573217484),(1416,12987079838376689066064),(1417,14647097629632178044934),(1418,948300457841229042642370093078),(1419,38388006882169101775986713),(1421,169328817643570),(1423,2398355985748044693552),(1424,11363757363134139375652),(1425,65289263105105319632732293),(1426,8117540287059636330629),(1432,1783494178157273166),(1439,1013398437112283152),(1440,25691813727839492241530886),(1442,8301863581822666064020),(1443,68010047175525681025196180),(1447,29319956398883712532529156),(1448,716156463525970052),(1449,123709890871453),(1451,123708011618457),(1452,235851418869842),(1453,101165338443872),(1457,27204041026120535947534340),(1458,123705863905308),(1463,1148518522240098457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562646,get4 s1562646 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562646 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f41c3883d0b25 0xbfc57843338692 0x4432143438616 0x1af43f5865d139a) (w 0xc3c0fe436d8d72 0xe3e06d869083fb 0x8bc46582ed12b1 0xdd41d383a3047a)) (q (w 0x12ec46142ed86ca 0xe8a0d0c1a109f2 0x25409343a78636 0xf9611d83a087bb) (w 0x100e07385a31281 0xeea204c6ff0a11 0x2dc080445f947a 0x2c4a080c281014a))) (q (q (w 0x2c420144ab814a 0x13ce19e8a7c8807 0x1aca1f9c3f30aa9 0xdc406f855902ea) (w 0x155206fc4d70e82 0xe3a1b8c50d0992 0x121406f438f89b2 0x1454245847a81bf)) (q (w 0x15c6185818a8a13 0x162614083070061 0x164e05080af0c81 0x28da2e6c48708cd) (w 0x26c22eec28b0632 0x10e40a445e18c52 0x12762dc849c8293 0x11a2f9c513008d)))) (q (q (q (w 0x188c15740478a1a 0x16742c7855c8bf3 0x62c1c4455d8b3e 0x114393458f8f9e) (w 0xb4614582d1130e 0x119a2fec62714a9 0xacc2ffca3d0d5e 0x16842d388de8567)) (q (w 0xa862dc864b0542 0x213c3f8890f1635 0x18e60e1881e8c47 0x18f613881ab0715) (w 0x96a2a4c05f0a91 0x1bf423a425b8622 0x2ee05d863b01e6 0x20ac3ef8827089d))) (q (q (w 0x16cc15946458b7a 0x124c22f8a9e8c97 0x193e309822088bf 0x19e627a83bf08f1) (w 0xa0a348c2810d49 0x9d418d4283804e 0x16ec183883084eb 0x10ac41786388d4b)) (q (w 0x644bf82828d5f 0x109c48846b381a6 0x110c2e646cd89ea 0x9c01185cc8dff) (w 0x184c48640238886 0xf1449c45cd80c2 0x1c6e38482828c27 0x1c7605483110531))))) (q (q (q (q (w 0xe2a38fc3010431 0x2a9a0dbc30d036e 0x18bc356472185ae 0x214034808a8c5f) (w 0x1a240f5823d0012 0x178c0ba833905ce 0x135c2fd860310da 0xf641c086c91326)) (q (w 0x2ba41af83fd07e2 0x18bc23e851708fe 0x143453841758886 0xb9e2688464847b) (w 0x1b6c0fd8441087d 0x11920fdc7df0ac2 0x231a19cc4470192 0xd7e14081b30152))) (q (q (w 0x2834233854f1645 0x11064be8b1e887f 0x2c04b85ff14f1 0x11942a7814f1256) (w 0x24642a7846a812f 0x2c3978a791256 0x25e04b85b3088e 0x25c3598aa9087d)) (q (w 0x6ae0d58a4a812f 0x185c162856912e5 0x187221fc5150c36 0x239c2848569058a) (w 0x122c313843f0b5a 0x11fa162caad0a2a 0x13dc104443f8212 0x95e31382568413)))) (q (q (q (w 0x127621c855d0939 0x2d12284c2930e25 0x1c0c0bd40bf817e 0x464005417b85e2) (w 0x19ea08cc51d023e 0x5d422b80df018e 0x59c245862b0702 0x13dc2dc89f881bf)) (q (w 0x16e421c84ea823f 0xa1c10c41678966 0x3bc105823882eb 0x8e62cc85a711fe) (w 0x115e2e18b150fa9 0xda22aec4f701e6 0x18ea13ac94f04ea 0x1f92028c05700a2))) (q (q (w 0x106420a83698ff2 0x17661a485d88ac3 0x178e247810f14e1 0x11ee243844308f5) (w 0x14b233dc8dd057d 0x1604305452d87b2 0xa4c08d82ca8b03 0x12cc21c86468237)) (q (w 0x1a26069899a8c17 0x2a356c0d31649 0x2565278907012a 0x2922296c52d0775) (w 0x25434346b389fe 0x1b6e2218487141a 0x79a27ec42709f9 0x79e2ea84bb0b76)))))) (q (q (q (q (q (w 0xd9a133c2670b15 0x2a43bc4367821e 0x2a62394c7970ece 0x179c3e0472d8376) (w 0x19de33b87bc8bcf 0x4ea398c11112ed 0x1dac3c68061034e 0x1eb2399c1150242)) (q (w 0x87e3a5821f12fa 0x1fe03f842f0115 0x66e46d80b50335 0x1df43de843904b5) (w 0x7ba12dc7b70f92 0x189c56a41ef8116 0x6de13881b68e83 0x17dc12883e7107d))) (q (q (w 0x27bc4f4838b070e 0x7a60f4830884a3 0x14a20d8c0a90361 0x52a184c3d907b6) (w 0x12a457d414b8216 0x14a657b853d0a7e 0x2cc405080af0c75 0xe1411985ee8bef)) (q (w 0x9542fa45ef8616 0x207446045f593a6 0x1d1e1a4830d070a 0x178a3a5c62d1475) (w 0x171403a451f8a3e 0x11e224804680eb 0x95a21fc44b087d 0x14842b042578a32)))) (q (q (q (w 0x112e2dc855e8893 0x1002017c5c3005d 0x16f455042d785ae 0x7f62dd81fc8abf) (w 0xda2088c1110e41 0x16ac2f343698a42 0x66e188819a8a43 0x1b3222fc0d508bd)) (q (w 0xebc3224561877e 0x16e138805a8bc7 0x1832123c09f048d 0xc340d0427181e6) (w 0x83e2dd820e8343 0x188a0bdc4f902f5 0x2dc0fb45e78b6e 0x18360e186ae83ef))) (q (q (w 0x1c941eb85010b01 0x8a419d435b86b6 0x175c24c85f08677 0x248439f8a5e8b03) (w 0x12c621484b08c47 0xa0411b818b1185 0x545738641060e 0x3fc07b882b089e)) (q (w 0x38c27588210e0a 0x1a200ac4b30872 0x86a004c0070012 0xc4440a40f793da) (w 0x12442fe40ff8b76 0x1334529421b89b2 0x25e06a8096846f 0x6cc1a480b30bb1))))) (q (q (q (q (w 0x13360638a608167 0x148418c83e50555 0x186c2b485850b5e 0x15c41c442ab8c3a) (w 0x1fdc2c987cf098e 0xc6633186c10722 0xf9602a80af026d 0x168415b85ef0431)) (q (w 0x255215bc289050e 0x154a263c51707e6 0xaea275c42f0a26 0xade1a482bf056e) (w 0x9e6115822d04f1 0x1102290ca670f35 0x10e44a044418862 0xd1c030868e8ae3))) (q (q (w 0x151c2a786da8b27 0x1bbc2d288e88a9f 0x2c40fc840301ce 0x100e313893e8163) (w 0x15e642d85a50af1 0x85e35586c1042d 0x2a202c2050809 0x25140e940c18182)) (q (w 0x5060a082ec8b43 0x2a2f7c3631245 0x16cc4d1464180c6 0x64554445f88be) (w 0x52a322c0d50d12 0x504051414b839a 0x10f2051c6b10c52 0x168c11c8407022e)))) (q (q (q (w 0x1b4c4a089e50fa2 0x197c25f882b0fbe 0x6cc09d89a70cb6 0x234a08bc061075e) (w 0x18434c41418b46 0x4d437b813a8473 0x12fe27b85f4887b 0xc2347c3bf13ed)) (q (w 0x11aa143c2ff050e 0x72c4ab42ff8772 0x16e426087468d33 0x1ac62e586c28d5f) (w 0x1b0e221809513b5 0x20fc3a486c10ca9 0x1cfc25f468d8d1a 0x12c225fc5c3069a))) (q (q (w 0xefc44546cd8e0a 0x1b32346c68d084e 0x14cc1e946cd876a 0x27ac3218051086a) (w 0x176c24c82c287a7 0x1b2c20383c28587 0x4bc42183d107aa 0x32e06580d6825f)) (q (w 0x12ec18682510a81 0x14e41f385ec81af 0x12a44404251896e 0x6ec06b425184a2) (w 0xf9e2ea88748787 0x81c355868501ed 0x81e1b086ec81ef 0x11e02385f307bd))))))) (q (q (q (q (q (q (w 0x186a1b0c48506e1 0xeec23443718bca 0x193410b86a0880f 0x3cc1f78408842f) (w 0x19ac199816f0642 0x204452686bb0fe2 0xd2418683870d72 0x3cc143815a82df)) (q (w 0x130c1eb84090cd2 0x2734526849b02de 0xe1c35c87eb1022 0x56e2e28349061a) (w 0x12820b7c34b0015 0xe0622189930702 0x5d217fc4d505fd 0x5cc12641758512))) (q (q (w 0x101c2bd826b0656 0x125c327877d0406 0x15f449a8af9050a 0x1e6c0ee806103f2) (w 0x8bc0cf81930ba2 0x9fc2d9828b0522 0x107c4ac837505da 0x11b431485310c2a)) (q (w 0xd944e780e10256 0x1df4416878c82e7 0x1ef424782d70f96 0x1002101c1d9039e) (w 0x4f43e9422f85c6 0xa2c1c9839b146e 0x26ba09ec2e315aa 0xcf445940c18182)))) (q (q (q (w 0x48c479811d0f12 0x1df400581b50976 0x1f2c2ea80db01ba 0x26c10e80928247) (w 0x1f24259811f0127 0x1ef43db87cb003e 0x5643c6411f8f86 0x28da0acc0e101da)) (q (w 0x26c3ac8457051a 0x20844fc878d037e 0xb7c25984f70c16 0x10e407985b90b8a) (w 0x8840fe8272843b 0x198c342864d0496 0x3fc34b81b08443 0x59e27b81668363))) (q (q (w 0xc0412a80350d3d 0x29405b88b3061e 0x17541048a871042 0x13dc0b385c31192) (w 0xd625984390b82 0x13dc410859f1165 0x79c3ca878c814b 0x1f2c3e484f7005e)) (q (w 0x67c1bf86290c5a 0x78426c855482cf 0x95626c877c83c3 0x9ce3cd88d515f9) (w 0xbdc23485a90d05 0xa160c085ad0946 0x2d8c1a1826f1205 0xec425689f5097a))))) (q (q (q (q (w 0x114c238834d0caa 0x1f9c40886bf08aa 0x1964330882b0ac6 0x10e42dc813b0cb6) (w 0xa262e185d500c2 0x1dac3e486490f6d 0xabe31582ae851b 0xb5e0ee862b0f75)) (q (w 0xf4a17bc50f06e1 0xcae056809f116a 0xd0e2c183c506d1 0x70c18a82490dad) (w 0x129417e405f80be 0x16f409d89a70cb6 0x5f4004825c8387 0x154c0c185170662))) (q (q (w 0x77c218807109ba 0x110c25089da8013 0x29ec06986fe80e3 0x110c249834b00e2) (w 0x76c066823e80e3 0x8fe16c893082fb 0x136406d8283135d 0xa2c16a8491150a)) (q (w 0x24cc43c8a248493 0xb544798977023a 0x2ae406f411d8516 0x1edc315849115aa) (w 0x7743b587bd0162 0xfa06fc79b1572 0x1df44e88153017e 0x18f438a897d167e)))) (q (q (q (w 0xd3c37d86bb070a 0x45424a82db060e 0x3f43d6403f8f96 0x125416d8aad007e) (w 0xfe16d848d0f1a 0xe64183843b1601 0x1944ae87590f5a 0x554083804d0016)) (q (w 0x26c0ed8b451256 0x10e41c685790efa 0xb6c24a803f0f7a 0x7e405883af0ed6) (w 0x1edc06f87c90f36 0x1cf4326871c817f 0x129426c88c10efa 0x27c426240fd860e))) (q (q (w 0x11c40fa88c10586 0x2044340895f0e7a 0x1a5434d864d0fce 0x7d434f41dd8b86) (w 0x1bec33e802b05d6 0x2b404f846b0756 0x77459082990136 0x7e42df87cb0b86)) (q (w 0xc7421b8307089a 0xae03084430f7a 0x7760fc884f06b9 0x4345a389770c0d) (w 0xb6c5ad89210f1a 0x8fc3d684910a62 0x97622187bd0b66 0xac57a84030f19)))))) (q (q (q (q (q (w 0x1d0c12e876b00c2 0x124429881dd0cb6 0x16b411f87ad060e 0x972015c4430f7a) (w 0x3f42f3876b0e86 0x13541ef82570f96 0x16fc222802b094a 0x8fc3d6830703f2)) (q (w 0x248407d878c8057 0x9760db87bd0eb2 0x13642a1877d1046 0xfc12e877c8533) (w 0x118c23283ab019e 0x8fc3d684910532 0xb6c2988b5b0056 0x12942f3403f866e))) (q (q (w 0x1d0c01f425d83ba 0xc1c248825d0d76 0x1a201fc23f0f5a 0xff4046809100f2) (w 0x1e341dd81d507e2 0x3f452f8463141a 0x1aec18384910b7e 0x19f4585826b0d8a)) (q (w 0x1e32046c1f90ed6 0xc7433b877d0436 0x18411f87ad058a 0x3f404687ca81fb) (w 0xac11f87ad0cb6 0x1f2405f803f0ed6 0x952015c79b01be 0xac42781dd0e3a)))) (q (q (q (w 0x1eb4183803f0ed6 0x1f2405f8491047e 0xae3cd81f901be 0x1fc102897d11e9) (w 0x1c6c0708127058e 0x90c38082450046 0xcec37a88930592 0x239406e80610366)) (q (w 0x1df404b800b0ed6 0x24bc3a087ad023a 0x183c11f824904fa 0xac16a828b0922) (w 0x2ac0d989a68047 0x1afc52f403f8982 0x264409c878d0cc2 0xb2417c88e301c2))) (q (q (w 0x1fe3e5828b055a 0x314144837d0f79 0x1d043e5807f0136 0x1e3c3e4803f0efa) (w 0xac16a83af00c2 0x2a03fc0230f6e 0x238c4728841131e 0x69c3c6808d9322)) (q (w 0x1f2401f877d00fe 0x1841d7828b0f1e 0x8c3db802b05aa 0xa2c16a808c80ff) (w 0x2fe4218312811b 0x13a422a80370fa2 0x197c41583b50da6 0x2343c686770cb6))))) (q (q (q (q (w 0x10e43e4803f0efa 0x1fc24587bd003e 0xac03083af0b7a 0x29ba01fc0230f6e) (w 0x24c3de857102b2 0x18401f87ad153a 0x1edc015828b0256 0x1894060403f8046)) (q (w 0x1b040db875903ca 0xc3426088c10e7a 0x1f2408e877d0f5a 0x97c0be8b5b16ae) (w 0xfc3b584951572 0xa2c01187b70b7a 0x1e8c298802b05aa 0xae4c082c88047))) (q (q (w 0xb4576813d02a9 0x1ef438087b711f2 0x344549802b022a 0xb5414587310182) (w 0x12cc2f1403f8ed6 0x7c3ec87c90de6 0x7c43e5803f0b86 0x1ef427c80e11126)) (q (w 0x4343c687c3022a 0x3040688a930056 0x1dac16a828b0e62 0x1cb42ca8994807f) (w 0x6bc471877d0976 0xdbc2db87ad0dda 0xfc30887c90146 0x4343de878d09f2)))) (q (q (q (w 0x2a4c01580e1022a 0x1cc406088e501a2 0xa2c16a87c30ed6 0x1eb40e080e88057) (w 0x18740c983dc807f 0x1c9c176856b0bba 0x18a4168836506ea 0x1fe14582d5130e)) (q (w 0x1f642cf872d0179 0x198c4108011026a 0x1c0c3f387170e1e 0xfc02781c10a7a) (w 0x1df2008c7ad0f92 0x28443db830d0ca2 0x1cbc3c6809b0c16 0x70419e836f06ee))) (q (q (w 0x35a01fc28b1052 0x13e3f886bf0e1e 0x242432d86610cc6 0x251c25d801109ea) (w 0x1f0c3e487ad0382 0x1df406286368023 0xa5401f88f30022 0x1eb43e1898d0f92)) (q (w 0x20a4095846d00fe 0x29b2008c2d50516 0x238c3db82ad0136 0x99439e403f8ca2) (w 0x1df425d830d0be2 0x442ca8599007e 0x1fc3d681c11052 0x1f2409587c308da)))))))) (q (q (q (q (q (q (q (w 0x416a828b131a 0x1f0c30887c90b6e 0x43e140118056 0x25da03fc02b007f) (w 0x3743e4800b0246 0x47c2ee802d0192 0xb543e18159040e 0x11b4015812b0516)) (q (w 0x443e5807f0b86 0x1df43288496811b 0x1754319872d0ba2 0xb543e185eb0b6e) (w 0x24e3d687cb0516 0x2f600f802d0f6d 0x28943c682f90c45 0x1f2404982291322))) (q (q (w 0x13dc04687ad017a 0x443e5807f08da 0xb54145802b0256 0x12a434640118f86) (w 0x175410484bf0fea 0x13cc163402b89ee 0x173433082050d7e 0xac3e588291212)) (q (w 0xc1c0e080610646 0x1fe3e481f90b7e 0x814176819f0b99 0x1b2046c6290e4e) (w 0x74c005815f01b2 0x1e341b18099059e 0x67c0df81a90eb2 0x832036c2070636)))) (q (q (q (w 0x11e44a387f5049e 0x1df403685cd0c9e 0x13dc2e185d5041e 0x2c43db808d0f96) (w 0x1fc3d6815900c2 0x443cd81f90f86 0x2f43e487a30046 0x1a2447786ac80db)) (q (w 0x38408381550016 0x20b43be865703b2 0x181c05187cb0b86 0x17bc3c684f90926) (w 0xd940ec83a680ff 0xe343e5877d0c52 0x1fc3db8439006a 0x61c4e940358f86))) (q (q (w 0x178c37987430fb2 0x1fe2e184f90966 0x55408380650015 0x1edc47c8a830cae) (w 0x9d431487cb00fe 0x68c0d6877d0eb2 0x81c3c68035033e 0x1e6c0fc87c30bde)) (q (w 0x1cc405e87c90022 0x179c3a140358ed6 0x13dc3db89d30966 0x248c3e58aed067a) (w 0x1eb418387c316de 0x179c382407f8f92 0x13e418384b315fe 0x9bc1368528811b))))) (q (q (q (q (w 0x1c14049c3410716 0x1edc47c825d0d76 0x1e3427c81af011a 0xd43d6830700fe) (w 0x1e6c3e1806d0ed6 0x1f243d180230022 0x6bc0494035817a 0x124c07d406d89f2)) (q (w 0xf5c195843c80ff 0x2bdc25484270dba 0x242c5a7853d0a7e 0x7041238391076e) (w 0x1e3403f876b00c2 0x1aec31c875900da 0x213c36986610e16 0xc1c14d869b0d3a))) (q (q (w 0x1e32046c7c90f5a 0x13dc27c87cb13fa 0x5cc582409389da 0x17c204cc36313fa) (w 0x287c2fa868f04a2 0x2044369870b0e7a 0x1a5434d869d0c9a 0x28e2ea85c30536)) (q (w 0x9ac3ad867f1615 0xbe40e9839f0eb2 0x1f2c1f387950146 0x24c1bf83630132) (w 0x7f4294409980c2 0x93c427870f1642 0x1734327865b0cc6 0x1e340d480ed1212)))) (q (q (q (w 0x24c0fc85bf0132 0x33c559409980c2 0x1d62051c5b303b2 0x79c3c681b900fe) (w 0x1f2c051877d105a 0x2643b588f9045e 0x16fc226808d0126 0x9fc05e87c903f2)) (q (w 0xd6a03fc2910b5e 0x1f2c18085f508b2 0x15d42b986290be2 0x1b8413a85970b3a) (w 0x257c39d87590abe 0x20e40ec83150b1a 0x1df436787430dd6 0xe342f188d30ed6))) (q (q (w 0x16fc04980b1075e 0x24e259843903f2 0xc1c58d8b590d39 0x10e425980930f5a) (w 0x9fc2d7807f0f6e 0x1f0c05e87c9006a 0x1e8c01180110f36 0x12cc0a0855e806b)) (q (w 0x1a7441c869b12be 0x13b40e0823880ff 0x1ccc03889070ed6 0x22c41d586ff0136) (w 0x1ef42df85f10b3a 0x1a6c4af8307006a 0x193439e869d0cc2 0x1e6c0fc807f0f6e)))))) (q (q (q (q (q (w 0x8c3e187a30022 0x266349816e8127 0x24a038c11500e1 0x121c04c8a0d094a) (w 0xa4c58d807f0f6e 0x7e43e1827f0b66 0x1e6c18380350f7a 0x24e3d180230022)) (q (w 0x1dac070875f1211 0x256c389865b0fda 0x26c4221825d0c66 0x1f2418387c3090e) (w 0x75c0a740a38f5a 0x66c04d87590efa 0x123c08a82a10c1a 0x28c3db828d0966))) (q (q (w 0xd43de81f90126 0x1e6c3e483070f86 0x1eb43d180230022 0x26c46887588127) (w 0x2c2768579065a 0x11fc2408213086e 0xebc0fc893d116e 0x28e058876b022a)) (q (w 0x18043ac81d70ef9 0x13b419e8961065a 0x219c166800b04fe 0x15b41e482cb0236) (w 0x1dac24781150146 0x28e0fc85bf0162 0x262038c0710f45 0x1df42728179141a)))) (q (q (q (w 0x1c43b58061063a 0x28c3db84870886 0x1e6c3e187ad0126 0x1ef43d180230022) (w 0x142404c4093806a 0x83c3be40a38d26 0x241c51984ed151e 0x1aca060c443090e)) (q (w 0x4843c681a904d2 0x283425280c101c2 0x1f243b585d50146 0x110c4ec80710f96) (w 0x1e6c3e184870bc2 0x1ef43d180230022 0x10fa038c093006a 0x13400583d1077a))) (q (q (w 0x25840a981110d9e 0x1f2425982030bc6 0x1dac24781150e96 0x1c43db80b1075e) (w 0x1f0c01a87bd0126 0x8c008879b03f2 0x2c43db40358f46 0x1c616d876b0f36)) (q (w 0x28cc32d80e11211 0x2a3c3e4830704ba 0x18418e877d09ca 0x121c3d681c1141a) (w 0xc743be40938886 0x2644ed8061018e 0x1eb424384430126 0x2c2c2d283ea8127))))) (q (q (q (q (w 0x2c6c254868f05d6 0x179c36888971642 0x1aec35e884f0fbe 0x26603081f90b7e) (w 0x209433b8b21044d 0x242c5b140a38cba 0x1b4c330868f1212 0x1a6c34e84a9096e)) (q (w 0x1b41138b2113d2 0x9b405187390e0e 0xac04c838b14fa 0x1f2418380610646) (w 0x1c404987bd00a6 0xb643b587ad0382 0x16fc0fc803505b6 0x1e8c3e180110f36))) (q (q (w 0x1cd41bc40118046 0x2b1c55a82848047 0xcbc27285cf0392 0x1ecc3df87290c5a) (w 0x15e2015c09b0f52 0x10b201ac0e70b46 0xefc42186e311c2 0x1cec3e889e5006e)) (q (w 0x1bac41c86d312be 0x7e401a406d837a 0x2a3c5064035875e 0x27bc36c858e80e3) (w 0x24e2dc89e90962 0x7c3e485b91019 0x7f407b868a8133 0x234c03f8b210dde)))) (q (q (q (w 0x28e14085b903f2 0x1902060c4f50785 0x7ca062c14d0196 0xb7c12c40c989de) (w 0xa0407b82208197 0x10a405d40d78b76 0x1c6401b83d50a22 0x2b406b86d70df2)) (q (w 0x7e42be8691013e 0x3cc03082810b8e 0x184c24f40378b76 0x121c23140df8992) (w 0x36c06540e78886 0xeb41b980ba8197 0xa042be80370a22 0x1a44056809f0136))) (q (q (w 0x35c38c86f90b7e 0x3cc2e3806103f2 0x2ee570816e806f 0x34e22180c301a6) (w 0x276a06bc0f30289 0x63c0c040e980e2 0x1ce27180730306 0x1afc19082330715)) (q (w 0xc2c32d86610fe2 0xc843f984b881db 0x4e402886dd0aee 0x70425d809d01da) (w 0xcfc14340518616 0x156c38189c2813b 0x3de5a8814e81db 0x40207ec5250231))))))) (q (q (q (q (q (q (w 0x102c456829f0066 0xd242e286ab0c9a 0x862019c5c10502 0x7f459080f5016e) (w 0x193445582bf06f2 0x7e414085b90d56 0x406089800a816f 0x1f0c31888090ba1)) (q (w 0x41c24a876a820f 0x1adc17241078f86 0x18ac26b84730c1e 0x4362488011056a) (w 0x44615f81750575 0x443e583490f59 0x12541f98670822b 0x46e2c18a208233))) (q (q (w 0xf7a08ec51b0f19 0x4743c681d10232 0xbdc08d87ad068e 0x1f0c19e80110c4e) (w 0x456083876b022a 0x104c440826d163d 0x2934304849907da 0x4861058b40823f)) (q (w 0x16cc28e80d10095 0x136c08185508097 0x11f41e285ad07be 0x288c3be41238902) (w 0x1a8c3db84df109e 0x4fc20583810aaa 0xa0409180e10226 0xc145b28a5a8227)))) (q (q (q (w 0x25f41c1412385f2 0x1562093c19f03ca 0x4f626d81230882 0x44a09fc9370c69) (w 0x1edc00f87bd0a26 0x4fc26584d707be 0x20c2089c281027a 0x44c0cf81db122a)) (q (w 0x1f2c14085bf03f2 0x12543158521011e 0x1aec093408f8022 0xa6c081884f0ab2) (w 0x16fc0fc84db0246 0x1b542ef85f907be 0x18ac2908281011e 0x1ef2047c4950022))) (q (q (w 0x155428a811d0e1a 0x213c3f586bb024e 0x4431384110d2a 0x47c2814103892a) (w 0x85c39e87491182 0xc1c14085c50baa 0x10544ce41138b76 0xd843db411d8b06)) (q (w 0x464224855f07be 0x171c3de85150ce2 0x47e31384950b2e 0x145428d89790f79) (w 0x132411e825a8247 0x46408e83df046e 0x81407081230ce2 0x49c08f88ab057e))))) (q (q (q (q (w 0x213c3f5895f0d76 0x7e420886950d36 0xc1c14082b50206 0x1f2408987cb0c4e) (w 0x12540088115011e 0x15c2081c76b0f86 0x2a08cc7d904ee 0x6ac3ac862511b2)) (q (w 0x1ef428b8ae50f1a 0x1b0441588850232 0x29343a487430e8a 0x4662e284ed0a8e) (w 0x6aa080c1010a39 0x9fc3ac82bf107a 0x25844a5862501c2 0x1234572878d0202))) (q (q (w 0xafc17c8a96823f 0x55413f897d002e 0x2c068894b0c4a 0x5e07081050216) (w 0x26c06689430ef9 0x10e43c68017029e 0x171408f87bd1026 0x25f4357877c802f)) (q (w 0x46400b81e503b6 0x2d6c04b85b70f6e 0x40c3cd82e114ce 0x23c3e484950022) (w 0x5e3b581150f86 0xde40fe8b210241 0x1aac32682971156 0x23e0fc85bb0502)))) (q (q (q (w 0x5e08380170f59 0x1a1c50680c30175 0xc3c38f40978886 0x552061c29b0177) (w 0x84042843303de 0x1a2419d86f5000a 0x12241fc8a4101d2 0x110c06a82b308be)) (q (w 0x21600b8531012e 0x3a608081090a39 0xd41b984ab0145 0x12cc21c85c70502) (w 0x40644787848147 0x26c0478a450eed 0xafc070864d06f2 0x23e14085c50d56))) (q (q (w 0xbbc0058039032d 0x43c4b0836715ca 0xa041bc4039839e 0x17143ea87490c9a) (w 0xf8c01e83028207 0x1e6c572800b0792 0x3a404d84ed0206 0x43c1b38961029e)) (q (w 0xcf4133878d039e 0x4430282e3091e 0xe42d087588207 0xd415c879b0856) (w 0x13428f84b3075e 0x43c0a7809b06ce 0xe624781cf05c6 0x1edc22183e30c0d)))))) (q (q (q (q (q (w 0x53c07484ed0072 0x1e340e7810f12c2 0x5c171848f0206 0x40e08789e68073) (w 0x123c01c83c50f1a 0xb74047879a8073 0x12ec25980970eee 0x1d241aa848f094a)) (q (w 0x4400b80390fde 0x117c012896e811f 0x9617189b1091e 0xafc3be80e10cad) (w 0x943cd8281113a 0xd542e282e3091e 0x13fc3f787490d56 0x9601c8011002e))) (q (q (w 0xebc05b84510f35 0x17c417c80250f6e 0x20ac3ef87f1011e 0x1fbc1aa87490e86) (w 0x171417185b70072 0x962ea80170022 0x9401cc4010f95 0x1d2c3e482e3091e)) (q (w 0x1eb455f87c8804b 0x2d401a408f91f2 0x1f2400f87bc816b 0x1eb4012808f016f) (w 0x41e01287bc811f 0x28c3cd8325124d 0xc543ac81e31252 0x113c31486eb0da6)))) (q (q (q (w 0x2b2421c83af0f96 0x5c00888f90966 0x23c2db810705c6 0x2b2401c41078f5a) (w 0x9400b80110f7a 0x41c117403985c6 0x4a41ce41098f5a 0x9f4002864502aa)) (q (w 0x4415a845f01aa 0x2c4206ac2e314ea 0x1ab40e384a50e06 0x5542158067001a) (w 0x33c3ac80e10216 0x1e343be80fb0cae 0x7e40b3802f07ce 0x29d406a879b0502))) (q (q (w 0x1f2c3de87b709ee 0x23c08380390212 0x443d682e3004a 0x192c51b400d802e) (w 0x11ea012c32701b6 0xca2017c3c50a46 0x1daa01cc62d05be 0x1114173400d801a)) (q (w 0x356259849c811f 0x117a07dc3490225 0x41e24982e10c4a 0x42614081f90d49) (w 0x1d62085c1c50ef9 0x42c18684bb0c1a 0x1a243db410b839a 0x1c0408285b30016))))) (q (q (q (q (w 0x42c0aa814f1256 0x2343db41058f36 0x414046c28103f2 0x341bf80170022) (w 0x1dac3de85b70bd6 0x7e403f8410820b 0x189407b407f860e 0x152207bc1cd117a)) (q (w 0x3dc085c7590856 0x414259807f0f36 0x1ef400680170022 0x13bc04941058ed6) (w 0x442049c4b301c6 0xf3c0c5805908de 0x13bc29b86d907aa 0x2a02cc58d0b8e))) (q (q (w 0x3844e889af051e 0x6ec3be805908ea 0x1c1439d858d0126 0x1b0435587e70da6) (w 0x1b94375882b1072 0x15d40e6814b0dde 0x1e6c08588d30ae6 0xebc259843901aa)) (q (w 0x41424987b70146 0x1ef42e3800d002e 0x24a02cc76b0022 0x1cec3be858d0376) (w 0x33436086d30e0a 0x1bbc375882b1072 0x1fc04c83af0f36 0x23433740938136)))) (q (q (q (w 0x5c00880590126 0x1dac2f5800d06fe 0x140a02cc7bd0b6e 0x19ea046c5b71142) (w 0x2a3c07085830a4e 0x24e22381cd018a 0x24c3be80c102ad 0x22c41d5846708d6)) (q (w 0x16dc2e9859d0bae 0x1a543f582810b8e 0x1a74385869b12be 0x18e43ac864d0e7a) (w 0xc1c208884f0d76 0x1b640c582be8127 0xeac062858d01c2 0x1294254846b099a))) (q (q (w 0x24c43a85f10efa 0x16dc04685730aea 0x1fac0fc82810b8e 0x1a6c4af86d30d2a) (w 0x1d640e6864d0e7a 0x104442786bb0c72 0x21a046c7b7060e 0x50c336826b00d6)) (q (w 0x1df403c81bb0976 0x26c0a380cf0c0e 0x16dc47c87b7011a 0x295c3e581f90502) (w 0x7343de86951022 0x213c35d86390eb2 0xc1c00b80110822 0x3402c82e10f36))))))))) (q (q (q (q (q (q (q (q (w 0xb843cd807f0ed6 0x1dac006801700b2 0x6bc2c440598022 0xad43c68979068e) (w 0x75c083406b8b8e 0x1df400a87590f6e 0xd1c07681a10856 0x1ac3c6879b09f2)) (q (w 0x1dac006801700b2 0x443de85c70b6e 0x6bc02c878c802b 0x560068017002a) (w 0x1f2c244807f0f6d 0x5c008879b01f6 0x12a02cc015001a 0x1c44319880f0a4a))) (q (q (w 0xdfc00b853105c2 0x43c24785eb001a 0x25ba025c059002a 0x12c3c64059810a) (w 0xb8402c404b8ed6 0xdfc00a87110c66 0x5c29885eb001a 0x26b417c853480b3)) (q (w 0x26fc374406b8966 0x1c141a08389081e 0x1b3403586bb0d9e 0xb8402c87b7075e) (w 0x1dac24781090f36 0x440258347035e 0x5600a800d002e 0xd2c033404b8f92)))) (q (q (q (w 0xab40eb80190b66 0xcd44b1814f02a2 0x8443e0401985c2 0x1f2c3108a1c80b3) (w 0x19e00b84ed09fe 0x1ae17083351349 0x82c07c87cf1235 0xd441884ab05f6)) (q (w 0x1ac3cd828103f2 0x1b743ac84a503ae 0x26fc548853d0db2 0x6bc1a384b109fa) (w 0x7dc10c406b8b7a 0xaf42ce823501ea 0x1d42cd815d0fba 0x6543e585c5106e))) (q (q (w 0xe1c118826d05f2 0x1aac3ef88110712 0x1c3c38287030d82 0xd1c0b2801500d6) (w 0x16f400681af0022 0xf7a035c017075e 0x1b9c26984e70686 0x1ac27f80670f96)) (q (w 0x5400b878d0f6e 0x17c3ac40678096 0x1b5c1e8405f92fa 0x10fc3e583bd0066) (w 0x194031800b01fa 0x7e41d7803500be 0x4400680170f6e 0x1e6c026818508da))))) (q (q (q (q (w 0x43c0e28019029a 0x1e3200cc04b00ce 0x230c3ac84ff01ee 0x12e436c40338c1a) (w 0x1b3c38286f1081e 0xcc17c89ad0d76 0x1b9c2e283491392 0x2d43cd852105c2)) (q (w 0x1df41d784b50376 0x4400680170f6e 0x1dba00cc019002a 0xce1c488870376) (w 0xcc135808b12f9 0x10841a4815d0d72 0x1f2c07084ed082e 0x29040818a3308f6))) (q (q (w 0x133c1ef801b078a 0x28e452c89db0042 0x64221891f012e 0x12c008800d002e) (w 0x13b40dd88a28033 0x1b9c074877d0692 0x1e6c29080d1019a 0x34c3db85bd006a)) (q (w 0x54008800d002e 0x1ef2006c0190136 0x3c43de4017805a 0x340258017802e) (w 0x3424787bc801b 0x1dac00a87c9017a 0x561f282b6801b 0x1ad200cc3e50221)))) (q (q (q (w 0x25f448d401b81e6 0xc3405940218692 0xce3d685d50efa 0x1e3201ac57f09b2) (w 0x12e3e187bd0fc2 0x1362e383490149 0x187a02fc30d0ef9 0x1eb2031c7bb00c2)) (q (w 0x1f2c00080f3160e 0xb7c20e80630d62 0x11ac55483cb0756 0xa0c2d684370886) (w 0xef400589e101ba 0x19619c800d0022 0x18642b782610429 0x284c3d640678b06))) (q (q (w 0x171c07984f708ea 0x1f2c035c7c30002 0xb7c2e583df00ce 0x11142358aa90772) (w 0xa0c2d684370b62 0x4415a89e101ba 0xce40058065001a 0x3cc27b820080cb)) (q (w 0x19e47b80010b8a 0xb7c006843700d5 0x1ae00887cb0ba2 0x842d381010f5d) (w 0x22c03388f70036 0x10c18487c3033a 0x8140248045007a 0xbd4179858b0ade)))))) (q (q (q (q (q (w 0x22942f4822d04f2 0xff42da83d907b6 0xa9c06d83bb07e2 0x276c231809b054a) (w 0x3400887cb00d6 0x174416f8065000a 0x19e42db804e807b 0x196c330866300c2)) (q (w 0x171c4a381350efa 0x1263e488f70002 0x3cc000404f8f5a 0xffc027c7c3009e) (w 0x26c15380db0776 0x3400889db08c6 0x174416f8065000a 0xc7c02c4067807a))) (q (q (w 0x186a02cc8e30662 0x8ac0b180730322 0x1640c082b11232 0x36c23583bb07fa) (w 0x199a02cc0050672 0xc403080a702ea 0x171c47b805f0efa 0x122018c00101e6)) (q (w 0x1df2024c00101e6 0x142018c03100de 0x251c018877d0ac2 0x1242e380f30f92) (w 0xc647b87ad0002 0xc6018802d0001 0x16cc22287c300b2 0xb7c01e80670b5a)))) (q (q (q (w 0xa400680110ba2 0x22042b3403d80ca 0x12ec4a387f50ac2 0x13dc2ea877d036a) (w 0x12627b845706a6 0x1f2c2e2800101e6 0xc401c84010f92 0xe62e5800d0022)) (q (w 0x1464ed85b3135d 0x19401480390f85 0x14402cc0db0073 0x194002803d0b96) (w 0x19e236803e807b 0xf42d8805913b5 0x3202cc065000a 0xb7c027406780ce))) (q (q (w 0xfec02c85d10bf6 0x118c04d80db0776 0xf42d585b113b6 0x194002800d0022) (w 0x13e340821e807b 0x3cc0c1819f1211 0xcc40c6852a80b3 0x1ac02c86190ff2)) (q (w 0x198c2b485cb0062 0x416f8a030df2 0x11741fe8063135e 0x1400680110756) (w 0x16b41e483bd0052 0x11141ef84370b66 0x166032803d078e 0x174416f80310f85))))) (q (q (q (q (w 0xa400680110072 0x16423580db00ca 0x1eec27d818880b3 0xe431f803080c7) (w 0xa4006801100c6 0x19401e83c9077a 0x36c04d84630756 0x14ba018c05908ca)) (q (w 0xfc42e585510d32 0x11ac04783bb07b2 0x1401880db071e 0xf640087548073) (w 0x1ef42e280f3162e 0x67c276852f03aa 0x22a202cc3db07b2 0x9ac3d68a4d0e7e))) (q (q (w 0x7ac01d80410116 0x110c1e483e30a8a 0x67c276812b00b2 0x81413887bc80b3) (w 0x26c20e841f0ade 0x120c23585b107be 0x1641dd846301ce 0x15442ac84ed033e)) (q (w 0x4ac08687c90022 0x1f2c3cd8031001a 0x29743be4059800a 0x162031c7490d82) (w 0x1e6c01c82df0b96 0x39c1fe804680b3 0xb7c3d640478886 0x1ae2e5855080cb)))) (q (q (q (w 0x1ac2768b170f79 0x4402c804700ca 0x4ac16f810d0f92 0x1e6c3e58031001a) (w 0x1661a48062808f 0x1643ee84ed00d5 0x1f2c00680110692 0x4343e480470f5a)) (q (w 0xc4006812b05be 0x2242023c79b0072 0x5b40b584af0026 0x1aec3f5866b139a) (w 0xc340ad83870d72 0x16a009c3490b8a 0x4c3bc874d01e6 0xf8421881eb030a))) (q (q (w 0x67c1a485310256 0x8407987bc8027 0x161c1ab842f040a 0x15540cf801307be) (w 0x11ac2d8809b0b96 0xa41d584630906 0x1b0c2ea85d90826 0x1f2c02c8a4d09da)) (q (w 0x34095810d0f92 0x87a009c0050022 0x161c1ab842f040a 0x118c24185b107be) (w 0x3409580050776 0x12bc06b840880c7 0x7ac0c2815b02da 0x197403183e10862))))))) (q (q (q (q (q (q (w 0x1af42aa866b112e 0xc341c385cb0d76 0x176420983490366 0x16452684ed0baa) (w 0x4ac08687c90f96 0x18e0088531001a 0x1de40c488eb07d1 0x13b4361842500c6)) (q (w 0x1f243e58059149a 0x44006812b021a 0x26c3d68013000a 0xe4023835908d6) (w 0x1e6c01882df000a 0x5fc283803c8027 0x6c3de8021033e 0xcec0cf81cb02ca))) (q (q (w 0x172c10282150aaa 0x105420b84190ade 0xb7c00682b515e6 0x443e585c50f36) (w 0x1ac2768b168043 0x1ef43e4800d0022 0xf7c01087ad0f96 0x111422182ff0562)) (q (w 0xa0c2d984370b62 0x4c00589e101ba 0x4ac16f810d0672 0x4e3cd8031001a) (w 0xc41ec8257161d 0x13b40cf87fe8043 0x1b0a01cc5510ab2 0xf601887bd0a2a)))) (q (q (q (w 0x9ec0f5824d133d 0x161421883f707ea 0xf7c06d82a9054e 0x118c241846b0ff2) (w 0x4ac2a8855506b2 0x8431382df001a 0x164c3c640478062 0xf402384ed0a36)) (q (w 0x1eb4018800d0022 0xbfc1ef403d85be 0xf44f080dd088a 0x1e6c01880130042) (w 0x3741418aa88027 0x10bc027402193c2 0x10c15d84230d4e 0x13b42bf856f040a))) (q (q (w 0xd2402c8b170c12 0xf1c2ea85c50256 0x10e3d6803d81e6 0x1df412981b306d9) (w 0x141436c83d70e46 0xd2402c8b170a02 0x1eb407985d50b8a 0x10c1ef83e1008f)) (q (w 0x1eb2021c0290f7a 0xc343bc404f80be 0x13c021405f8f52 0x10e2d884450886) (w 0xa402780470f79 0x5743eb87848053 0x69409886591022 0xec020808900c2))))) (q (q (q (q (w 0xd2c2a784ed01c2 0x10c01486c307c6 0x18c4028809b01b6 0x1f6c3e487cb0ba2) (w 0xd64008800d0f1e 0x118c1dd83e107fa 0x2c02880db0086 0x1f243e586310042)) (q (w 0x4c3c787db0ba2 0x3400883390062 0x118415940138f36 0x1b7c3b7402188b6) (w 0xf4186894d0aca 0xf7c3d683c700b2 0x37404a800b00be 0xa63e4800d0022))) (q (q (w 0x84014850b08cd 0x152c26a84c90b96 0x189c3e5827d0a86 0xa617c84d709b2) (w 0x1eb2018c44301bd 0x1ec04081a50666 0x1ef407980350846 0x12941ef8a4f078e)) (q (w 0x150c2a584d50992 0x135c3e486270f96 0xd60148011001a 0x1eb419981b30ef9) (w 0x1ef4006801101e6 0xd400580dd0062 0x1364252827d0052 0x135c3e486270f96)))) (q (q (q (w 0x160c01987ca8053 0x1f2400680110afe 0x1ec04081ea8063 0x1df2019c5570846) (w 0x1eb44be85b70e8e 0x293201ec42f006b 0x13b4020c7ad00b2 0x443e5803d0066)) (q (w 0xc43e4800d0256 0x6641bd4043878e 0x47420d8587008a 0xbcc0b085ab0a9a) (w 0x1cac08d86170066 0x4415a83c70086 0x1294018800d0256 0x1fc42db85f08067))) (q (q (w 0x67c3d683870d76 0x85408e856f10da 0x174c15882f90676 0x17fc19e85ab0b5e) (w 0x95c08d861708ce 0xc43e48011056a 0xc613e800b01ba 0x17c186894d0edd)) (q (w 0x1eb400d80590666 0x155c0cf803503aa 0x4401887cb007a 0x1f2a00dc7c9001a) (w 0x6c27685190082 0x129400680110066 0x1f2426c84d50992 0x298c014827d09ae)))))) (q (q (q (q (q (w 0x268426a84c907be 0x9616f80248037 0x122014c0010f75 0x4400680f30b8a) (w 0x19cc3e487c30063 0xb7c01284010f96 0x400d87c2804b 0x9600d800d004a)) (q (w 0xedc37889470db1 0x1afc38787c90efa 0x197c33086630da6 0x3cc09c87ad0ac2) (w 0x18400088f70b8e 0xce00680110f86 0x1eac098815d0cb1 0x26c0d2800100c2))) (q (q (w 0x1401d89db003a 0x108429181ed024a 0x3843e584ed082e 0xf145198a4108f6) (w 0x138401483df0886 0x9f4019802d099e 0x34012801b0256 0x1e6c0098011056a)) (q (w 0x1eb4096878c803b 0xa405c87c30067 0x84520816911c6 0x34008845b004e) (w 0x12941ef85cb00a2 0x134427180250c66 0x8600d84e501b6 0x2e43e186470f19)))) (q (q (q (w 0x16cc21b85c70ca2 0x247c23380290b5a 0x342e586330042 0x134427183df0022) (w 0x6c01284e501b6 0x5ec3c64021894a 0x186405c8027867a 0x20c01940358b06)) (q (w 0x17fc158817102ee 0x129401a85ad0b5e 0xf7c01083430052 0x9426884e301b6) (w 0xce00680110036 0xd62d785ff0561 0xd201dc6170ff2 0x9c30c40358b5a))) (q (q (w 0x238c01d8527006a 0xa42c184a50066 0x36c1ef80210686 0x3400d84d109c6) (w 0x8600d87c30022 0x1eb407981c10099 0x3400880290f86 0x276c2918316804f)) (q (w 0x110c1e28a3308f6 0xf7c01087cb004e 0x36c26884e304fa 0x129400d8025003a) (w 0x4ac00882b50026 0x45a009c79b001a 0xfc3cd401b8156 0x4e200ec00d08da))))) (q (q (q (q (w 0x1eb40e088d311f6 0x7c3e484390966 0x1f0c3db806101e6 0x34008801d0052) (w 0x286200ec0130f36 0x2cc446986ef00da 0x187c1df83c10c76 0x5241d780af0142)) (q (w 0x7c3e484390f5a 0x44079801d0a62 0x4c3db800d00c2 0x67c50d878c803f) (w 0x15442aa85fd084a 0xebc00d877d16a6 0x441a185150f6e 0x86313800d00c2))) (q (q (w 0x26c32781f113e5 0x1e340e1897d01d6 0xfd434c819f03be 0x16b430983df14b6) (w 0xcd443484df0c06 0x34008862b055e 0x1af4368812e804b 0x240402d88a901de)) (q (w 0xd244be8759037a 0x198c3f88014804f 0x1b5c36786c10d56 0x29c41de80e107a2) (w 0x1714030850d1276 0x3ac0d38132802b 0x145c526878d0e92 0x242a9809b09da)))) (q (q (q (w 0x4ac27583df0862 0x198c00c400983be 0x113c07086ef0d56 0xf1428984370902) (w 0x12945a98a290c26 0x175401380150012 0x6c3be80250f92 0x171403083af0b7a)) (q (w 0x3400887cb0692 0x1ef401087b70f7a 0x1e6c009801f0f5a 0x18c40334009803a) (w 0x1eda00ac2df0ba2 0x1f0c0188327043a 0x18c400a87c90052 0x19cc20085d10f96))) (q (q (w 0x34008800905be 0x1f0a004c0130f36 0xc62009c0090916 0x234c377806d013a) (w 0xefc1e0863b1662 0x52430f80af0142 0x10e407985c700c2 0x11dc05f4015875e)) (q (w 0x1f9c27485711406 0x196c32c882b076a 0x17dc46940198872 0xf041df84390ae2) (w 0x4400a800c8037 0x88c2ba8110802b 0x129c280844b0b02 0x3cc2e387d90b7a)))))))) (q (q (q (q (q (w 0x7447083d6803b 0x257c39d89e51086 0xefc00d86eb1072 0x1b3c3798a0308ee) (w 0x3cc1f284390d46 0x52405080ab0032 0x187c415801a8033 0x541d780610032)) (q (w 0x1ef400680110872 0x4e3db8013016e 0xafc08885a50b21 0x4c24887c2802b) (w 0x400640138012 0x1d3200cc79b0026 0x67c0da81bf124e 0x103420282aa8037))) (q (q (w 0x13dc27783b30f96 0x1b4c387853b09da 0x196432f86630fd6 0x10ac12586791292) (w 0x4407982df00ba 0x2400680190b92 0x7ea00ec79b0026 0x167c2d18429079a)) (q (w 0x1c3c40284750a76 0x198c27c83c10fce 0x12c33c865b0cb2 0x18448485b70f1a) (w 0x7e236853100fa 0x3cc2e382df003a 0xb43e485c90022 0x4ac00c846d092e)))) (q (q (q (w 0x4c2988009001a 0x12ec3be401d8f36 0x172416f801b003a 0x11b424b802d0f92) (w 0x24006812b0032 0x6e3cd80130a62 0xbc437e89cd0c75 0x82c1d983ad0fd6)) (q (w 0x10ac33389490cb2 0x12ec00f80611212 0x6c19e877d036a 0x4407985c705be) (w 0x125c01687c90b92 0x34095801908da 0x1e6c00985310012 0x1aa40cf80768037))) (q (q (w 0xcf442682bf0752 0x7448c8898803f 0xe8c1d0819f0476 0x9fc2d98061003e) (w 0x36c0658a37128a 0x125c2e4801b064e 0x6423685c701e6 0x34095801105be)) (q (w 0x4c29880090f36 0x20fc1a280148037 0x2740fa89470b6e 0x15842e387ad0f92) (w 0x1a04369870f076e 0x197c33187df0fd6 0x3cc09c865b0cb2 0x34009801b0022))))) (q (q (w 0x125c540800d00c2 0x24006812b08da 0x17243cd80130a62 0x3400d84f10012) (w 0x1b62004c0190026 0x1df437884b90192 0x1f9c35f870f0f5a 0x19e432c86610cc6)) (w 0x2447b80611212 0x3cc2e380130036 0x340008011001a 0xc0130f36)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,52),(1,220453289377796),(6,24),(8,54),(11,2072790),(17,1955580069388444925960),(21,529892744084394108015822241813),(23,118211795869855),(27,36558090346845093793237524786725691417),(28,348486532727087403114256238551214512586760),(41,9334863232798682423321),(56,7969952822025702842501),(71,986407079945412756),(88,5704687641),(93,37781182613461273455771652),(97,51177813426138431365407563392426852356),(115,120960709206212),(125,572025876515315765),(127,11363757328498918924313),(132,4611978786491718869024),(188,1139529467276009619),(196,1261055728110739476),(216,37780887443024900887027720),(227,15237582613719650844676),(228,9445872506201683009693),(240,77379554490087315307241629),(244,77379554463065167384551569),(254,1387177408264028205),(255,1387137825643855877),(274,8052884171139521842748726695895061),(286,1013430327178879126),(288,11437553313092724842521),(299,140202833764559),(305,1391626030229389320),(313,954862087518232597),(337,3514653),(361,139103053717710),(363,9482765982252259278944),(372,1270082716897075218),(401,37782510824066178569412616),(421,972895731106103431),(428,14027366532),(431,287221736446443472858439196697),(444,169328347856916),(466,1013429776953229516),(497,972895731106177159),(520,169328817659957),(611,77379554463065167250063519),(648,13135072689507143409700),(662,9371954918369751449732),(686,38388006895679900456771609),(702,3578907068569640706070),(742,238711673119252502),(777,1013428677844287695),(791,9335065929974743048377),(806,3547445),(809,77380587498748243787415740),(816,3514649),(825,139102718009528),(826,19647369106213181461676036),(835,120960709206164),(837,217707194990636),(843,2531609),(853,3547447),(867,1477234008655077393),(868,15906414724),(873,3481929),(877,122060556394709),(900,123709890928846),(923,9445872497405791477908),(994,141295566454848),(1013,3383607),(1063,3416373),(1080,703187724824897537175839735820),(1083,37783433305389451108917273),(1116,2810167),(1117,119998505701174801837768708),(1156,153933775577110),(1157,10330415389651463372805),(1236,3579051193653321211912),(1261,972894631594459268),(1286,990910679573217413),(1305,972895731106570390),(1313,1153061707239252158),(1351,121510330744989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562646 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1eda004c30506bd 0x7fa009c017090e 0x5602b890b0d2e 0x3400080b10025) (w 0x4058800c8027 0x660308022802f 0x5200dc0170f6d 0x82c2e64015815a)) (q (w 0x98c1bc401d81de 0x2c1f1852c803f 0x110c36d80e7141a 0x18843de80218026) (w 0x4ac000829500a6 0x4c0bc8531001a 0xb942e8402389ca 0x340958011056a))) (q (q (w 0x960098001052a 0x36436440238046 0xcbc39b81c90ca6 0x8c27280130c5a) (w 0x6d43be40238f6e 0x1b1c3ac4027801a 0xa74048869b0da6 0xff417c8397072a)) (q (w 0x1b2403483bb0c06 0x283404d83ab06b2 0xbc169868701ce 0x44140812b07c6) (w 0x19cc00085bf001a 0xa622180130c5a 0x1df43c680eb0af9 0x440008281001a)))) (q (q (q (w 0xac00c40298052 0x44140837f0052 0x414a80530bd6 0x8c013800d0256) (w 0xd24004877c804f 0x9c01286210f96 0x3400085bf0046 0x9e01387ad0022)) (q (w 0xa600882810031 0x6d4000829504e6 0x3401180270eee 0x19cc31787c28047) (w 0x139401040278026 0xd24004877b02f2 0x1f1431082d70f96 0x1edc01380250c56))) (q (q (w 0x4ac00885bf0046 0x17ac0008295001a 0x7a004c0170026 0xb02009c0ad00aa) (w 0xa04355864d0186 0xba443b40178b76 0x3bc00780030cca 0x21c40b680eb01ca)) (q (w 0x1984151813b026a 0x3fc18884bb0d3a 0x405480110502 0x32001c00d036a) (w 0xebc4d4400f80c2 0x2400187b9001e 0x7a41ef4003801a 0x122c11e8631098e))))) (q (q (q (q (w 0x1ed43d987870eae 0x67c0d980b10f4e 0x4dc09d80e101d6 0x1a7433080a90362) (w 0x2400187c901fe 0x3400880010502 0x1b6a001c00d00c2 0x3e22186130e12)) (q (w 0x14543e582410f19 0x34008800f0a2e 0x1fac00187bd0002 0x414080ff0d2a) (w 0x1f243e1800d0022 0x121c3dd400f8012 0xe001800f0922 0x6d400080a90051))) (q (q (w 0x492001c003001a 0x140388a33005e 0x4ac00882b5000e 0x162218487001a) (w 0x7404f83230ce9 0x18400c81f90212 0x1e14081c1002a 0x7c00580e10695)) (q (w 0x1844ed809b018e 0x4140877d000a 0x121c221800d0022 0x2e030801e800b) (w 0x2c2e6809f0175 0x3e14080eb0352 0x196c007884f0821 0x16002801a801f)))) (q (q (q (w 0x6a4009800f1211 0x12007c28101d6 0x3fa001c7bd0006 0x1f22002c0a904c6) (w 0x22e445d40098012 0x3cc2e3868b044a 0xc0008189015a 0x1a540fe800d0022)) (q (w 0x4400082810cb2 0x4c0e340158012 0x13dc0798281002a 0xc2ae835306a2) (w 0x4400680090002 0x13b42888474802b 0x1be438c81e109b2 0x5c24886310efa))) (q (q (w 0x1eb4002809b013e 0x2c00981f90f6e 0x1f0c05880fb00c2 0x3cc2e380010502) (w 0x24008800d0006 0xe9200ac7cb002a 0x119401c825707e2 0x1364047851108d6)) (q (w 0x542e386270922 0x3cc00480050efa 0x400882810006 0x149c5214019801a) (w 0xdc1b58629151e 0x3c003878d0f5a 0x1df438c80190f86 0x1404d809f002e)))))) (q (w 0x2c00981f90f6e 0x414080b100c2 0x2400880f30b8e 0x68003002a) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h50 h56 h64 h115 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u20 := (R (R (R Z4030 u56 56) u84 84) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s1562646 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z932 u81 81) u84 84) u114 114),(R u101 Z1940 101),(R Z3209 u122 122)⟩,⟨Z344,(R u57 Z1239 57),(R Z2221 u123 123),Z3512⟩,⟨Z534,Z1507,Z2394,Z3756⟩,⟨Z722,Z1609,(R (R (R Z2829 u51 51) u53 53) u56 56),Z3960⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1999 101),(R u124 Z3291 124)⟩,⟨Z463,Z1313,(R u101 Z2304 101),Z3572⟩,⟨Z557,Z1533,Z2425,Z3823⟩,⟨Z780,Z1654,(R u57 Z2925 57),Z4056⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1106 85),(R u57 Z2080 57),Z3325⟩,⟨Z488,(R Z1365 u28 28),Z2348,Z3619⟩,⟨Z598,Z1556,(R (R Z2461 u44 44) u64 64),Z3881⟩,⟨Z796,(R u36 Z1774 36),(R u57 Z2956 57),Z4132⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u85 Z1166 85),Z2161,Z3437⟩,⟨Z512,(R u124 Z1436 124),Z2372,Z3670⟩,⟨(R Z669 u69 69),Z1584,(R (R u50 Z2565 50) u52 52),Z3923⟩,⟨Z819,Z1905,(R u121 Z3137 121),Z819⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u20 Z942 20),(R u37 Z1960 37),(R Z3233 u64 64)⟩,⟨Z401,(R u57 Z1251 57),Z2253,Z3519⟩,⟨Z542,Z1514,Z2404,Z3761⟩,⟨Z747,(R (R Z1631 u28 28) u64 64),Z2852,Z3971⟩⟩,⟨⟨Z88,(R u85 Z1060 85),(R u36 Z2022 36),(R u124 Z3297 124)⟩,⟨Z471,Z1328,Z2332,Z3578⟩,⟨Z564,Z1539,Z2429,Z3835⟩,⟨Z784,Z1658,(R u57 Z2929 57),Z4069⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1111 85),(R u121 Z2102 121),Z3333⟩,⟨Z495,(R Z1390 u123 123),Z2356,Z3649⟩,⟨Z606,Z1560,Z2474,Z3886⟩,⟨Z806,(R u115 Z1811 115),(R u124 (R u116 Z3095 116) 124),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1180,(R Z2168 u122 122),Z3449⟩,⟨Z517,(R u21 Z1467 21),Z2377,Z3710⟩,⟨Z681,Z1588,(R u116 (R u115 Z2626 115) 116),Z3931⟩,⟨Z823,(R u37 Z1910 37),(R Z3155 u117 117),Z823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u115 Z981 115),(R u37 Z1970 37),Z3237⟩,⟨Z405,(R u121 Z1274 121),(R u124 Z2261 124),Z3525⟩,⟨Z546,Z1519,Z2412,Z3776⟩,⟨Z754,Z1637,(R u57 Z2917 57),Z3980⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1078 21),Z2052,(R u124 Z3309 124)⟩,⟨Z475,(R Z1339 u122 122),Z2340,Z3603⟩,⟨(R Z586 u28 28),Z1543,Z2435,Z3866⟩,⟨Z788,(R u36 Z1727 36),(R u121 Z2942 121),Z4078⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1131 21),(R Z2139 u44 44),Z3388⟩,⟨Z499,Z1421,Z2362,Z3654⟩,⟨Z615,Z1566,Z2482,Z3901⟩,⟨Z810,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z810⟩⟩,⟨⟨Z288,(R u20 Z1199 20),(R Z2191 u44 44),Z3460⟩,⟨Z521,(R u85 Z1487 85),Z2385,Z3716⟩,⟨Z707,Z1595,Z2753,Z3944⟩,⟨Z883,(R u101 Z1932 101),(R Z3181 u64 64),Z883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u20 Z995 20),(R u101 Z1987 101),(R Z3259 u123 123)⟩,⟨Z455,(R Z1309 u28 28),(R u37 Z2278 37),Z3566⟩,⟨Z551,Z1527,Z2416,Z3783⟩,⟨Z772,Z1647,(R u57 Z2921 57),Z4041⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1085 21),(R u57 Z2067 57),Z3319⟩,⟨Z480,Z1358,Z2344,Z3614⟩,⟨(R (R Z590 u28 28) u44 44),Z1547,(R (R Z2456 u44 44) u64 64),Z3876⟩,⟨Z792,Z1756,(R u57 Z2952 57),Z4122⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u85 Z1156 85),(R Z2143 u44 44),Z3432⟩,⟨Z503,(R u124 Z1427 124),Z2368,Z3661⟩,⟨(R Z643 u5 5),Z1579,Z2487,(R (R Z3914 u56 56) u120 120)⟩,⟨Z815,(R u101 Z1889 101),(R u57 Z3112 57),Z815⟩⟩,⟨⟨Z331,(R (R Z1230 u84 84) u120 120),(R Z2195 u44 44),Z3506⟩,⟨Z529,Z1500,Z2389,Z3724⟩,⟨Z715,Z1599,(R (R Z2777 u53 53) u56 56),Z3951⟩,⟨(R u50 (R u20 Z898 20) 50),(R u101 Z1936 101),Z3200,(R u50 (R u20 Z898 20) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z933 u81 81) u84 84) u114 114),(R u101 Z1941 101),(R Z3210 u122 122)⟩,⟨Z346,(R u57 Z1242 57),(R Z2222 u123 123),Z3514⟩,⟨Z538,Z1511,Z2395,Z3758⟩,⟨Z723,(R Z1627 u28 28),(R u115 Z2849 115),Z3964⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1044 21),Z2009,Z3293⟩,⟨Z465,(R Z1314 u28 28),(R u101 Z2322 101),Z3574⟩,⟨Z558,Z1536,Z2426,Z3824⟩,⟨Z781,Z1655,(R u57 Z2926 57),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1107 85),(R u121 Z2093 121),Z3327⟩,⟨Z489,(R Z1366 u28 28),Z2349,Z3620⟩,⟨Z603,Z1557,Z2464,Z3882⟩,⟨Z797,(R (R Z1791 u33 33) u51 51),(R u57 Z3011 57),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z172,(R u85 Z1168 85),(R Z2164 u122 122),Z3439⟩,⟨Z513,(R u124 Z1439 124),Z2373,Z3696⟩,⟨(R Z670 u69 69),Z1585,(R (R u50 Z2567 50) u52 52),Z3924⟩,⟨Z820,(R u37 Z1906 37),(R u121 Z3138 121),Z820⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u20 Z944 20),(R u37 Z1961 37),(R Z3234 u64 64)⟩,⟨Z402,(R u121 Z1265 121),(R u124 Z2255 124),Z3521⟩,⟨Z543,Z1515,Z2408,Z3762⟩,⟨Z748,(R (R Z1632 u28 28) u64 64),(R (R Z2856 u117 117) u120 120),Z3972⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1062 85),(R u36 Z2029 36),(R u124 Z3302 124)⟩,⟨Z472,(R Z1336 u122 122),Z2333,Z3579⟩,⟨Z565,Z1540,Z2430,Z3840⟩,⟨Z785,Z1712,(R u121 Z2939 121),Z4070⟩⟩,⟨⟨Z139,(R u85 Z1112 85),(R u121 Z2106 121),Z3337⟩,⟨Z496,(R Z1391 u123 123),Z2358,Z3651⟩,⟨Z612,Z1561,Z2475,Z3895⟩,⟨Z807,(R (R Z1813 u97 97) u100 100),(R u124 (R u116 Z3096 116) 124),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z247,Z1182,(R Z2169 u122 122),Z3452⟩,⟨Z518,(R u85 Z1475 85),Z2379,Z3712⟩,⟨Z692,Z1589,(R u116 (R u115 Z2627 115) 116),(R (R Z3936 u56 56) u120 120)⟩,⟨Z824,(R u37 Z1911 37),Z3158,Z824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u115 Z982 115),(R u37 Z1972 37),Z3241⟩,⟨(R u1 Z408 1),(R u121 Z1277 121),(R u124 Z2265 124),Z3545⟩,⟨Z547,Z1521,Z2413,Z3778⟩,⟨Z757,Z1642,(R u57 Z2918 57),Z4034⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1080 21),(R (R Z2058 u100 100) u120 120),(R Z3314 u120 120)⟩,⟨Z476,(R Z1340 u122 122),Z2341,Z3608⟩,⟨(R Z587 u44 44),Z1544,Z2437,Z3868⟩,⟨Z789,(R u50 (R u36 Z1728 36) 50),(R u121 Z2944 121),Z4114⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u21 Z1133 21),(R Z2140 u44 44),Z3412⟩,⟨Z500,Z1423,Z2365,Z3656⟩,⟨Z616,Z1571,Z2483,Z3902⟩,⟨Z811,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3105,Z811⟩⟩,⟨⟨Z293,(R Z1206 u56 56),(R Z2192 u44 44),Z3463⟩,⟨Z522,(R u85 Z1488 85),Z2386,Z3718⟩,⟨Z708,Z1596,(R u50 Z2770 50),Z3945⟩,⟨(R u20 Z894 20),(R u101 Z1933 101),(R Z3182 u64 64),(R u20 Z894 20)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1988 101),(R Z3260 u123 123)⟩,⟨Z459,(R Z1310 u28 28),(R u37 Z2291 37),Z3568⟩,⟨Z554,Z1529,Z2418,Z3817⟩,⟨Z774,Z1648,(R u57 Z2922 57),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),(R u57 Z2070 57),Z3321⟩,⟨Z481,(R Z1362 u28 28),Z2345,Z3615⟩,⟨(R (R Z591 u28 28) u44 44),Z1550,(R Z2457 u44 44),Z3878⟩,⟨Z793,(R (R (R Z1761 u97 97) u100 100) u114 114),(R u57 Z2953 57),Z4124⟩⟩,⟨⟨(R u20 Z158 20),(R u85 Z1157 85),Z2148,Z3433⟩,⟨Z504,(R u124 Z1430 124),Z2369,Z3663⟩,⟨(R Z644 u5 5),Z1580,(R u50 Z2551 50),Z3917⟩,⟨Z816,(R u101 Z1891 101),(R u57 Z3117 57),Z816⟩⟩,⟨⟨Z333,(R (R Z1233 u84 84) u120 120),(R Z2217 u123 123),Z3508⟩,⟨Z530,Z1501,Z2390,Z3733⟩,⟨Z718,Z1600,(R (R (R Z2800 u114 114) u117 117) u120 120),Z3952⟩,⟨(R u50 (R u20 Z899 20) 50),(R u101 Z1937 101),(R Z3205 u122 122),(R u50 (R u20 Z899 20) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z936,Z1958,Z3211⟩,⟨(R Z352 u69 69),(R u57 Z1245 57),Z2250,Z3515⟩,⟨Z539,Z1512,Z2399,Z3759⟩,⟨Z724,(R (R Z1628 u28 28) u64 64),(R u115 Z2850 115),Z3966⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1046 21),Z2011,Z3294⟩,⟨Z469,Z1317,Z2329,Z3575⟩,⟨Z559,Z1537,Z2427,Z3825⟩,⟨Z782,Z1656,(R u57 Z2927 57),Z4064⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1108 85),(R u121 Z2096 121),Z3328⟩,⟨Z491,Z1373,Z2351,Z3644⟩,⟨Z604,Z1558,Z2468,Z3883⟩,⟨Z804,(R u115 Z1808 115),(R u57 Z3012 57),Z4139⟩⟩,⟨⟨Z178,(R u85 Z1169 85),(R Z2166 u122 122),Z3446⟩,⟨Z515,(R Z1441 u84 84),Z2374,Z3707⟩,⟨Z671,Z1586,(R u116 (R u115 Z2621 115) 116),Z3925⟩,⟨Z821,(R u37 Z1907 37),(R u121 Z3143 121),Z821⟩⟩⟩,⟨⟨⟨Z35,(R (R Z962 u17 17) u51 51),(R u37 Z1962 37),(R Z3235 u64 64)⟩,⟨Z403,(R u121 Z1268 121),Z2256,Z3522⟩,⟨Z544,Z1516,Z2409,Z3763⟩,⟨Z749,Z1634,(R u57 Z2914 57),(R (R Z3977 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1066 85),(R Z2035 u56 56),(R u124 Z3303 124)⟩,⟨Z473,(R Z1337 u122 122),Z2335,Z3598⟩,⟨Z566,Z1541,Z2432,Z3854⟩,⟨Z786,(R u50 (R u36 Z1724 36) 50),(R u121 Z2940 121),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z141,Z1128,Z2117,Z3339⟩,⟨Z497,(R Z1392 u123 123),Z2359,Z3652⟩,⟨Z613,Z1562,Z2476,Z3896⟩,⟨Z808,(R u36 Z1819 36),(R u124 Z3097 124),Z808⟩⟩,⟨⟨Z284,(R u20 Z1187 20),Z2170,Z3454⟩,⟨Z519,(R u85 Z1478 85),Z2382,Z3713⟩,⟨Z694,Z1591,(R u116 (R u115 Z2630 115) 116),Z3939⟩,⟨Z826,(R u37 Z1913 37),(R Z3179 u64 64),Z826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z983 u81 81) u84 84),(R u101 Z1985 101),Z3251⟩,⟨(R u65 Z434 65),Z1288,(R u124 Z2268 124),Z3563⟩,⟨Z548,Z1524,Z2414,Z3780⟩,⟨Z764,Z1643,(R u57 Z2919 57),Z4035⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1081 21),(R (R Z2060 u100 100) u120 120),Z3317⟩,⟨Z478,Z1341,Z2342,Z3610⟩,⟨(R (R Z588 u28 28) u44 44),Z1545,Z2439,Z3874⟩,⟨Z790,(R u50 Z1729 50),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4115⟩⟩,⟨⟨(R u20 Z155 20),(R u21 Z1144 21),(R Z2141 u44 44),Z3417⟩,⟨Z501,(R u124 Z1424 124),Z2366,Z3658⟩,⟨Z617,Z1572,Z2484,Z3903⟩,⟨Z812,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z3106 57),Z812⟩⟩,⟨⟨(R Z298 u69 69),Z1216,(R Z2193 u44 44),Z3467⟩,⟨Z524,(R u85 Z1490 85),Z2387,Z3719⟩,⟨Z709,Z1597,(R u50 Z2771 50),Z3946⟩,⟨(R u50 (R u20 Z896 20) 50),(R u101 Z1934 101),Z3183,(R u50 (R u20 Z896 20) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1995 101),(R Z3262 u123 123)⟩,⟨Z460,(R Z1311 u28 28),(R u37 Z2296 37),Z3569⟩,⟨Z555,Z1530,Z2420,Z3820⟩,⟨Z776,Z1651,(R u57 Z2923 57),Z4049⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1104 85),(R u57 Z2074 57),Z3322⟩,⟨Z484,(R Z1363 u28 28),Z2346,Z3616⟩,⟨Z592,Z1553,(R (R Z2458 u44 44) u64 64),Z3879⟩,⟨Z794,Z1765,(R u57 (R u50 Z2954 50) 57),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1158 85),Z2152,Z3434⟩,⟨Z505,Z1432,Z2370,Z3665⟩,⟨Z645,Z1582,(R (R u50 Z2562 50) u52 52),Z3918⟩,⟨Z817,(R u101 Z1895 101),(R u57 Z3118 57),Z817⟩⟩,⟨⟨Z334,(R (R Z1234 u84 84) u120 120),(R Z2219 u123 123),Z3509⟩,⟨Z531,Z1503,Z2391,Z3742⟩,⟨Z719,Z1603,(R (R (R Z2802 u114 114) u117 117) u120 120),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u50 Z901 50),(R u101 Z1938 101),(R Z3206 u122 122),(R u50 Z901 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u20 Z941 20),(R u37 Z1959 37),(R Z3232 u64 64)⟩,⟨Z400,(R u57 Z1248 57),(R u124 Z2252 124),Z3517⟩,⟨Z541,Z1513,Z2401,Z3760⟩,⟨Z730,(R (R Z1629 u28 28) u64 64),(R u115 Z2851 115),Z3970⟩⟩,⟨⟨(R u65 Z71 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2016 36),(R u124 Z3296 124)⟩,⟨Z470,Z1326,Z2330,Z3577⟩,⟨Z560,Z1538,Z2428,Z3830⟩,⟨Z783,Z1657,(R u57 Z2928 57),Z4068⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1109 85),(R u121 Z2100 121),Z3331⟩,⟨Z492,(R Z1389 u123 123),Z2354,Z3645⟩,⟨Z605,Z1559,Z2471,Z3885⟩,⟨Z805,(R u115 Z1810 115),(R u57 Z3015 57),Z4140⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u85 Z1170 85),(R Z2167 u122 122),Z3447⟩,⟨Z516,(R u21 Z1449 21),Z2375,Z3708⟩,⟨Z678,Z1587,(R u116 (R u115 Z2623 115) 116),Z3930⟩,⟨Z822,(R u37 Z1908 37),(R u121 Z3144 121),Z822⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u115 Z980 115),(R u37 Z1969 37),(R Z3236 u64 64)⟩,⟨Z404,(R u121 Z1271 121),(R u124 Z2259 124),Z3524⟩,⟨Z545,Z1518,Z2411,Z3764⟩,⟨Z753,Z1636,(R u57 Z2915 57),Z3979⟩⟩,⟨⟨(R u1 Z99 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,Z3306⟩,⟨Z474,(R Z1338 u122 122),Z2339,Z3602⟩,⟨Z567,Z1542,Z2434,Z3861⟩,⟨Z787,(R u50 (R u36 Z1726 36) 50),(R u121 Z2941 121),Z4077⟩⟩,⟨⟨(R u20 Z149 20),(R u21 Z1130 21),(R Z2138 u44 44),Z3341⟩,⟨Z498,(R Z1393 u123 123),Z2361,Z3653⟩,⟨Z614,Z1563,Z2477,Z3897⟩,⟨Z809,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u124 (R u116 Z3098 116) 124),Z809⟩⟩,⟨⟨Z287,(R u20 Z1193 20),Z2188,Z3456⟩,⟨Z520,(R u85 Z1481 85),Z2383,Z3715⟩,⟨Z697,Z1592,(R (R u115 Z2646 115) u123 123),Z3940⟩,⟨Z827,(R u37 Z1915 37),(R Z3180 u64 64),Z827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u20 Z990 20),(R u101 Z1986 101),(R Z3258 u123 123)⟩,⟨(R u65 Z446 65),Z1305,(R Z2271 u100 100),Z3564⟩,⟨Z550,Z1525,Z2415,Z3782⟩,⟨Z771,Z1644,(R u57 Z2920 57),Z4040⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1083 21),Z2064,Z3318⟩,⟨Z479,Z1352,Z2343,Z3613⟩,⟨(R (R Z589 u28 28) u44 44),Z1546,Z2444,Z3875⟩,⟨Z791,(R u50 Z1732 50),(R u57 (R u50 Z2951 50) 57),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1145 21),Z2142,Z3427⟩,⟨Z502,Z1426,Z2367,Z3660⟩,⟨(R Z639 u5 5),Z1577,Z2486,Z3907⟩,⟨Z814,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3111 57),Z814⟩⟩,⟨⟨(R Z323 u5 5),Z1222,(R Z2194 u44 44),Z3500⟩,⟨Z528,(R u85 Z1493 85),Z2388,Z3722⟩,⟨Z713,Z1598,Z2773,Z3950⟩,⟨(R u20 Z897 20),(R u101 Z1935 101),(R Z3184 u64 64),(R u20 Z897 20)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1998 101),(R Z3263 u123 123)⟩,⟨Z462,(R Z1312 u28 28),Z2299,Z3570⟩,⟨Z556,Z1532,Z2421,Z3821⟩,⟨Z777,Z1653,(R u57 Z2924 57),Z4050⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1105 85),(R u57 Z2076 57),Z3323⟩,⟨Z486,(R Z1364 u28 28),Z2347,Z3618⟩,⟨Z597,Z1554,(R (R Z2460 u44 44) u64 64),Z3880⟩,⟨Z795,(R u36 Z1770 36),(R u57 (R u50 Z2955 50) 57),Z4131⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u85 Z1159 85),Z2156,Z3436⟩,⟨Z506,(R u124 Z1433 124),Z2371,Z3668⟩,⟨Z647,Z1583,(R (R u50 Z2563 50) u52 52),Z3919⟩,⟨Z818,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3132 121),Z818⟩⟩,⟨⟨Z335,Z1235,(R Z2220 u123 123),Z3510⟩,⟨Z532,Z1504,Z2392,Z3752⟩,⟨Z720,Z1606,Z2806,Z3959⟩,⟨(R u50 Z903 50),(R u101 Z1939 101),(R Z3207 u122 122),(R u50 Z903 50)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
