import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1024121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906218149) (lf 3482023) (lf 15906218149) (lf 15906218149)) (node (lf 1556668) (lf 138551887888456) (lf 1556668) (lf 1556668)) (lf 69825498701911)) (node (node (lf 13490266249) (lf 17114783927) (lf 13490266249) (lf 13490266249)) (node (lf 11879686289) (lf 123155906297886) (lf 11879686289) (lf 11879686289)) (node (lf 1925327) (lf 126458870415456) (lf 1925327) (lf 1925327)) (lf 1062975421309026468)) (node (node (lf 999886538786652302) (lf 1148555359906676926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 31339772813353) (lf 13087604776) (lf 31339772813353) (lf 31339772813353)) (node (lf 8265082710607389065360) (lf 138555109113976) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 136904835899561)) (node (node (lf 56628540153895) (lf 3506487) (lf 56628540153895) (lf 56628540153895)) (node (lf 1564735) (lf 136351522422836) (lf 1564735) (lf 1564735)) (lf 2040021) (lf 16040911023))) (node (node (node (lf 1597575) (lf 1024101) (lf 1597575) (lf 1597575)) (node (lf 12819243183) (lf 86871082516496) (lf 12819243183) (lf 12819243183)) (node (lf 1614019) (lf 125358553464916) (lf 1614019) (lf 1614019)) (lf 140202699612375)) (node (node (lf 113810124955783) (lf 16980599003) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450129) (lf 12214255651) (lf 1450129) (lf 1450129)) (node (lf 14832738501) (lf 139653010145376) (lf 14832738501) (lf 14832738501)) (lf 1908841)) (node (node (lf 53328528793617) (lf 8523817057) (lf 53328528793617) (lf 53328528793617)) (node (lf 12819325083) (lf 136350717116456) (lf 12819325083) (lf 12819325083)) (lf 1761367) (lf 1958123)) (node (node (lf 1035927981531652230) (lf 3457353) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17114325179) (lf 123157516910646) (lf 17114325179) (lf 17114325179)) (lf 1117015867253227720) (lf 140203773452463))) (node (node (node (lf 11074084997) (lf 827445) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 86871887822876) (lf 16040583343) (lf 16040583343)) (node (lf 7822338331541218279556) (lf 138552693194836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8265145767599913156766)) (node (node (lf 10671546503) (lf 139105000063196) (lf 10671546503) (lf 10671546503)) (node (lf 103366241173668) (lf 15033172003) (lf 103366241173668) (lf 103366241173668)) (node (lf 14966989007) (lf 139653278580836) (lf 14966989007) (lf 14966989007)) (lf 15638257893)) (node (node (lf 55528894341157) (lf 3375365) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 13087703092) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755446259734) (lf 16980484301)) (node (node (lf 1044931881915941000) (lf 3473751) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 17114325167) (lf 14228676692) (lf 17114325167) (lf 17114325167)) (lf 68725987057693) (lf 130857723101360))) (node (node (node (lf 11208302727) (lf 16712130775) (lf 11208302727) (lf 11208302727)) (node (lf 11879702697) (lf 10603487262) (lf 11879702697) (lf 11879702697)) (node (lf 14027399365) (lf 136353804124246) (lf 14027399365) (lf 14027399365)) (lf 1876069)) (node (node (lf 981871590655615122) (lf 2089087) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366241058964) (lf 16643981347) (lf 103366241058964) (lf 103366241058964)) (node (lf 53331750363153) (lf 16643981419) (lf 53331750363153) (lf 53331750363153)) (lf 136904835915945)) (node (node (lf 810742502202318980) (lf 3522847) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980091053) (lf 123157382692916) (lf 16980091053) (lf 16980091053)) (lf 2040023) (lf 1957999)) (node (node (lf 1925295) (lf 3375457) (lf 1925295) (lf 1925295)) (node (lf 140200551768223) (lf 16644595832) (lf 140200551768223) (lf 140200551768223)) (lf 139103053717709) (lf 2023651)))) (node (node (node (node (lf 1204357) (lf 991333) (lf 1204357) (lf 1204357)) (node (lf 15906349229) (lf 3449251) (lf 15906349229) (lf 15906349229)) (node (lf 12752224432) (lf 139651399532616) (lf 12752224432) (lf 12752224432)) (lf 53332690001951)) (node (node (lf 24740957888517) (lf 2039929) (lf 24740957888517) (lf 24740957888517)) (node (lf 1450157) (lf 136350046027806) (lf 1450157) (lf 1450157)) (node (lf 1925339) (lf 15772418144) (lf 1925339) (lf 1925339)) (lf 1612349146718330950)) (node (node (lf 999903581552427150) (lf 1148553160883421374) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524279136297) (lf 116559507521576) (lf 66524279136297) (lf 66524279136297)) (node (lf 1744981) (lf 139654620758136) (lf 1744981) (lf 1744981)) (lf 16712016041)) (node (node (lf 56628540137479) (lf 3522871) (lf 56628540137479) (lf 56628540137479)) (node (lf 69823216672799) (lf 138550545711156) (lf 69823216672799) (lf 69823216672799)) (lf 1843401) (lf 17114718415))) (node (node (node (lf 1597587) (lf 1024085) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 123154966773776) (lf 16040468655) (lf 16040468655)) (node (lf 55530505183301) (lf 126458065109076) (lf 55530505183301) (lf 55530505183301)) (lf 140202699612319)) (node (node (lf 29139004465157) (lf 16980598971) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 13422362659) (lf 12282405043) (lf 12282405043)) (node (lf 15906480325) (lf 15772450916) (lf 15906480325) (lf 15906480325)) (lf 57731273498697)) (node (node (lf 53328528777233) (lf 8389599329) (lf 53328528777233) (lf 53328528777233)) (node (lf 9224227824150620029082) (lf 138549740404776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 188022797295686) (lf 1925347)) (node (node (lf 89464347826477860678565896) (lf 3293515) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819292335) (lf 136351656640566) (lf 12819292335) (lf 12819292335)) (lf 14967087323) (lf 9372022478413690945710))) (node (node (node (lf 11074183301) (lf 696373) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 116558702215196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 56630687899719) (lf 139652204838996) (lf 56630687899719) (lf 56630687899719)) (lf 1843297)) (node (node (lf 17044376608787) (lf 139105000063164) (lf 17044376608787) (lf 17044376608787)) (node (lf 103366241173652) (lf 15301640227) (lf 103366241173652) (lf 103366241173652)) (node (lf 16040730831) (lf 136354877866086) (lf 16040730831) (lf 16040730831)) (lf 136904835916005)) (node (node (lf 125906229469349) (lf 3482023) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 109963242962996) (lf 12685058221) (lf 12685058221)) (lf 1761493) (lf 16980484269)) (node (node (lf 10994736881380318609442) (lf 3490135) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 17114325151) (lf 15033983072) (lf 17114325151) (lf 17114325151)) (lf 139103322218715) (lf 130857454665904))) (node (node (node (lf 40133315338245) (lf 16712130743) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879702673) (lf 98966650126366) (lf 11879702673) (lf 11879702673)) (node (lf 12175328519692063703106) (lf 138552827412566) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 1062977070778040516)) (node (node (lf 981886983818403986) (lf 1148555360443678942) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1396149973103861798) (lf 16912449571) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14027448521) (lf 16644923512) (lf 14027448521) (lf 14027448521)) (lf 16712016101)) (node (node (lf 1026915284316102788) (lf 3424553) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16980091037) (lf 125356405981236) (lf 16980091037) (lf 16980091037)) (lf 16711950549) (lf 69826438291535)) (node (node (lf 128655344124076) (lf 3440993) (lf 128655344124076) (lf 128655344124076)) (node (lf 9371806279240076607646) (lf 116561655005256) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139103053717661) (lf 2023603)))) (node (node (node (node (lf 1597573) (lf 991317) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (node (lf 1556656) (lf 117661971955796) (lf 1556656) (lf 1556656)) (lf 69825498701855)) (node (node (lf 9961593105863934074886) (lf 16712122600) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1450153) (lf 139648580960286) (lf 1450153) (lf 1450153)) (node (lf 1053962173398220994) (lf 136354475212896) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1612345848116068390)) (node (node (lf 18144022470673) (lf 8523849849) (lf 18144022470673) (lf 18144022470673)) (node (lf 66524279119913) (lf 117659019165736) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832803989) (lf 139654889193596) (lf 14832803989) (lf 14832803989)) (lf 15638012073)) (node (node (lf 127005338443943) (lf 3350935) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819325111) (lf 139650057355316) (lf 12819325111) (lf 12819325111)) (lf 2040033) (lf 17114718383))) (node (node (node (lf 106662426886276) (lf 1024053) (lf 106662426886276) (lf 106662426886276)) (node (lf 12819226791) (lf 136349106503696) (lf 12819226791) (lf 12819226791)) (node (lf 55530236715013) (lf 15772319828) (lf 55530236715013) (lf 55530236715013)) (lf 140202699579599)) (node (node (lf 14295670933) (lf 2072701) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 14227767331) (lf 12550840499) (lf 12550840499)) (node (lf 15906611405) (lf 136354743648356) (lf 15906611405) (lf 15906611405)) (lf 57731273269289)) (node (node (lf 319523) (lf 3326211) (lf 319523) (lf 319523)) (node (lf 12685107381) (lf 139649252048936) (lf 12685107381) (lf 12685107381)) (lf 188022797295638) (lf 2056427)) (node (node (lf 1044931881915957412) (lf 3342667) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (lf 1810525) (lf 130857723298000))) (node (node (node (lf 13221666949) (lf 17114800375) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 123155772080156) (lf 1450033) (lf 1450033)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (lf 12986944728738600452128)) (node (node (lf 32437673631771) (lf 139104999932092) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517749035156) (lf 15435874339) (lf 99517749035156) (lf 99517749035156)) (node (lf 16040845519) (lf 138553901154406) (lf 16040845519) (lf 16040845519)) (lf 16712016103)) (node (node (lf 125905424130181) (lf 3547567) (lf 125905424130181) (lf 125905424130181)) (node (lf 12685058205) (lf 116560312827956) (lf 12685058205) (lf 12685058205)) (lf 1843415) (lf 139104127590573)) (node (node (lf 1433773) (lf 3539287) (lf 1433773) (lf 1433773)) (node (lf 140200551866551) (lf 15302418532) (lf 140200551866551) (lf 140200551866551)) (lf 139103053766869) (lf 129757943038128))) (node (node (node (lf 40134926016521) (lf 17114783975) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450159) (lf 116558836432926) (lf 1450159) (lf 1450159)) (node (lf 1925325) (lf 139652339056726) (lf 1925325) (lf 1925325)) (lf 1062977070778040484)) (node (node (lf 86441664369572614550798358) (lf 1148555360443678910) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1396149973103861782) (lf 17046683683) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 15101206735) (lf 16913358972) (lf 15101206735) (lf 15101206735)) (lf 15638241481)) (node (node (lf 1026919682631049348) (lf 3309867) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 139100905971885) (lf 126455917625396) (lf 139100905971885) (lf 139100905971885)) (lf 1843413) (lf 17114718439)) (node (node (lf 11879686309) (lf 3514795) (lf 11879686309) (lf 11879686309)) (node (lf 12819341489) (lf 117661166649416) (lf 12819341489) (lf 12819341489)) (lf 8265136760400524181660) (lf 2056419)))) (node (node (node (node (lf 1204359) (lf 991285) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 85771570872336) (lf 11879702695) (lf 11879702695)) (node (lf 1540272) (lf 123159530176596) (lf 1540272) (lf 1540272)) (lf 69825364418591)) (node (node (lf 96217938927759) (lf 17114833147) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653521) (lf 12080021539) (lf 11879653521) (lf 11879653521)) (node (lf 15906513101) (lf 138553498501216) (lf 15906513101) (lf 15906513101)) (lf 9076870067985174806694)) (node (node (lf 53328528793629) (lf 8523849825) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819341499) (lf 123156577386536) (lf 12819341499) (lf 12819341499)) (lf 121510330671253) (lf 1941739)) (node (node (lf 819750800968704134) (lf 3547567) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819325087) (lf 116560447045686) (lf 12819325087) (lf 12819325087)) (lf 2040009) (lf 16040714415))) (node (node (node (lf 78582687194285503361908741) (lf 827477) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 16040452263) (lf 139647641436176) (lf 16040452263) (lf 16040452263)) (node (lf 125907840344261) (lf 136353669906516) (lf 125907840344261) (lf 125907840344261)) (lf 140202699514015)) (node (node (lf 47832447049751) (lf 139104127525053) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 14362001443) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 138553766936676) (lf 14027448519) (lf 14027448519)) (lf 57731139051561)) (node (node (lf 55528894308389) (lf 3350935) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091067) (lf 100067638165556) (lf 16980091067) (lf 16980091067)) (lf 188022327394326) (lf 16980484325)) (node (node (lf 1044931881915957384) (lf 3359063) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12819226783) (lf 139650191573046) (lf 12819226783) (lf 12819226783)) (lf 68725987057749) (lf 130857723297968))) (node (node (node (lf 13221798021) (lf 16712130791) (lf 13221798021) (lf 13221798021)) (node (lf 11879702697) (lf 136349911810076) (lf 11879702697) (lf 11879702697)) (node (lf 12101532530700077023300) (lf 125358687682646) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15504023779)) (node (node (lf 50029859676187) (lf 139104060407996) (lf 50029859676187) (lf 50029859676187)) (node (lf 846776247694688404) (lf 1925155) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53331750395977) (lf 139653412798566) (lf 53331750395977) (lf 53331750395977)) (lf 15638257833)) (node (node (lf 125906229502117) (lf 3326223) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (lf 1761481) (lf 9298226494919463764140)) (node (node (lf 1532077) (lf 3318163) (lf 1532077) (lf 1532077)) (node (lf 140200551833775) (lf 16643981379) (lf 140200551833775) (lf 140200551833775)) (lf 139103322218701) (lf 2056439))) (node (node (node (lf 11342585993) (lf 17114783959) (lf 11342585993) (lf 11342585993)) (node (lf 11879686313) (lf 117658348077086) (lf 11879686313) (lf 11879686313)) (node (lf 1794255) (lf 125359358771296) (lf 1794255) (lf 1794255)) (lf 1044961022799544484)) (node (node (lf 86441664369572614550765582) (lf 1148555360443547838) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1396149973036613654) (lf 98967321215016) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14027432137) (lf 17047576702) (lf 14027432137) (lf 14027432137)) (lf 15638241449)) (node (node (lf 1368103) (lf 3473719) (lf 1368103) (lf 1368103)) (node (lf 139100905971869) (lf 15772057652) (lf 139100905971869) (lf 139100905971869)) (lf 1745097) (lf 16040911055)) (node (node (lf 15906250925) (lf 3457383) (lf 15906250925) (lf 15906250925)) (node (lf 12752224432) (lf 136352864600136) (lf 12752224432) (lf 12752224432)) (lf 1826911) (lf 2056371)))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (w 0x9ea1a3c1130295 0x3c403d427b8506 0xa1413740e981d2 0x94c13f81a484df) (w 0x1840a8825384e2 0x2f2141c113035a 0x89c1184285805e 0xb8c0e782da8693)) (q (w 0xc440e783088697 0xd3e0fb8230869b 0x39e07380ef00f5 0xd460b0816705f5) (w 0xd4417f815f061d 0xb4c0af82d486a7 0xb4e113823482bf 0xd56161815d058d))) (q (q (w 0xd5e13f828104e1 0x8ca13cc2790329 0x7ec0594359844e 0xd7604f807a86b7) (w 0xc721afc0a5020d 0xc3a10cc2150432 0x8da1b0c2e1005a 0x9dc1354363839e)) (q (w 0x1ce039811b04ba 0x1ea12ec0a501fd 0xbe4006426b80fa 0x55c0b3831884ef) (w 0xbfc0ac82fc82af 0x3d403d415782ae 0xbe60e781ee81eb 0x7160e280a500dd)))) (q (q (q (w 0x8ea17ec0db020d 0x37403d4365844e 0x93c12640d181a2 0x93e13e8272849b) (w 0x5040f6436784c2 0x7cc09381d68283 0x9ec12d412783de 0x95612a826283af)) (q (w 0x1ea032c06500f5 0xa04134425b819a 0x9a60ea819c84c7 0x89213dc2270479) (w 0xd9c0a74369842e 0x34c12d414f817e 0xd9e12382e484b7 0x414080809b04b5))) (q (q (w 0x4040ea80e886d7 0xdb611380d70466 0x8cc0ff807d0161 0xdc039407f80fe) (w 0x6d41124035806a 0xcf412d4073842e 0x16c05841b581ae 0x2fa1b7c077015a)) (q (w 0x274082425f84be 0x38c017825e86e3 0x41c05180e684bf 0xa0413f43738202) (w 0x21e043810484ff 0xa06069825b01ce 0x40408380a101cd 0x26c01380928143))))) (q (q (q (q (w 0x34c12d828101ce 0x28c03d40278142 0x40408380e501d6 0x26e05181068127) (w 0x9cc13e8261017d 0x73c1194273829a 0xa06105834084fb 0x41c135c08904d5)) (q (w 0xdd605980b9015a 0xdc21bbc09d04b5 0x22c11e437981d2 0x934000437b820a) (w 0x414075825a8003 0x44c0a7424d820e 0x3d607b80f4829f 0x41207bc1130349))) (q (q (w 0x3ac1b841a581ce 0xdc606c80cf00f6 0xdf606c80cf00f5 0x9ea1bfc21305c1) (w 0x9621c0c37d0116 0x30c167425984ce 0x30417540c385c2 0x24a061c0c3018a)) (q (w 0x26a062c24d06ee 0x71c119409b81a6 0x404059837503fe 0x7dc121424d81ae) (w 0x7240f542418482 0x446084811083d7 0x1fa07bc1ab01ed 0x944007407f81ba)))) (q (q (q (w 0x46e136811a801f 0x32121c26504ad 0xb0400641098212 0x95e17a800c84a3) (w 0x32132c2f10019 0xb44006426785e6 0x2e0058124801b 0x492002c0050249)) (q (w 0x3f41c040098012 0x240058276824b 0x2f2136c33b000a 0x80c18440bd84aa) (w 0x81c16d4277840a 0x3c408242c18406 0x412078c37d024a 0x3c408040eb81d6))) (q (q (w 0x4e00980b081e3 0x1ec092c36f015a 0x41c080807f0112 0x91c1a142d1849a) (w 0xbce113823e85e3 0x2ca168c0d705a1 0xbca092c0ad024a 0x5d413642f5843e)) (q (w 0x89c1ac8235025a 0xdbe0e98358825b 0x2ae06b80ab0165 0x16a084c0170211) (w 0x2412b437583a6 0xdba12bc0050016 0x49403d40dd81ba 0x8ac119436f81a2)))))) (q (q (q (q (q (w 0x426004810886ef 0x9c1b5809104b5 0x27403d40278142 0x8ec19f40a18146) (w 0x3a2051c1c9039a 0x28407f40dd81ba 0x4e00980b28477 0xd260e881790691)) (q (w 0x8ea0a3c147016d 0xdd40584125824a 0x7dc0fd82330026 0x2c6110827a8027) (w 0x24a11dc1cf0461 0x554162436b86e2 0xdd612382cc86e3 0xe0604d80e90201))) (q (q (w 0x8921c1c1590589 0x5ec16943858376 0x6cc11240db81b6 0xd5c0d141b3842e) (w 0xd3c1c2438782a2 0x854179434f839e 0xe2e0f282408713 0xe360f1818f0481)) (q (w 0x75411380d90465 0x2f605e827483ab 0x9321c7c1cf0339 0x35c1af424d805a) (w 0x1b404681048723 0x73c1bb40998132 0x4c4099824086ef 0xe560e182248727)))) (q (q (q (w 0x37e11380df04f9 0x8ea1c9c39303e1 0x840e24397844e 0x2ae01680aa8043) (w 0x24002800b04c9 0x25c1ae41c5861a 0x16600b8058812f 0x2c201dc0c90075)) (q (w 0x31c03d40b181ea 0x20e11a82310106 0x54201dc03b0081 0x10608980f706ae) (w 0xab2063c2b70189 0x81415c40c982c2 0x9960ae82ad02ca 0x3dc1598053071d))) (q (q (w 0x44c0a5827104fe 0xaf415a82ab0302 0x7e410a821702ce 0x56415781c3044a) (w 0x52e13282b1009a 0x39a10bc05704d1 0xadc083810100fe 0x22c1b7426981ae)) (q (w 0x89c10a823d06da 0x38c07f82bd00fe 0xa6406b82b701c2 0x52c06382a904d2) (w 0x984127814c8297 0x60c0a58272849f 0x1341348299005e 0x99415880c70552))))) (q (q (q (q (w 0x1340ac82ae809b 0x31e10e827a809b 0x294092414b83ba 0xadc06b80ff04fa) (w 0xaf411382b701ba 0xac402682b90492 0x4ac088404d84ca 0x58410582ac824b)) (q (w 0x96a0eec04d0576 0x26e1c0809b06f2 0xaec15b8245057a 0x1360ee82b9009a) (w 0x3240268213054d 0x7760f2837c8193 0xa9c06482070571 0x25c083404d809a))) (q (q (w 0x7d409981ea8193 0x7441ac413383de 0x5e00b811083d7 0x42210ec2150709) (w 0x86c11241098016 0x4ae095823684c3 0x66c0ce8129002d 0x982132c1cf069e)) (q (w 0xcac12b42618386 0x9a6123831c84af 0x6160c281830639 0x61414f81810549) (w 0xd0404d82f0830b 0xd12139c0d70676 0xa6619e809b0492 0x35c0b082730496)))) (q (q (q (w 0x2b4064427386be 0x9cc191802d0166 0xa7e12283288193 0x584192810501d2) (w 0x25c06b832701a6 0x9cc19180c9019a 0xa2402582908193 0x11c024828684e7)) (q (w 0x13401a404984e6 0x60268000806b 0x1360b081530631 0x88c02681590609) (w 0x14004826684e7 0x7b2133c3230016 0x4aa143c1d1027e 0x77413d412b8252))) (q (q (w 0x1bc008806c83bb 0x19e03381a68023 0x4740cd80170339 0x8ca0d3c1cb038e) (w 0x99a144c1c7039a 0x4640cd42918496 0x584107830c854f 0x554148833a8553)) (q (w 0x48c090811d02b2 0xa4607e8289067a 0x2cc016820b0619 0x80419e42ab83f6) (w 0xab619d80fd0512 0xcfc05180f30321 0x99c12381230242 0x47415582ad02ca))))))) (q (q (q (q (q (q (w 0xa2419e81230242 0x502051c29101fa 0x48408e81c90152 0x84c18640fd838e) (w 0xb7c103833b02c2 0x56c0d340a38146 0x66c0f6811901fa 0x72c0e381c90376)) (q (w 0xcf40da823281fb 0x73410382df0402 0x46619d81c700f2 0x8f207ec32b01fa) (w 0x80c19d4141842a 0x7340e480a30282 0x6d414440a381fa 0x99a03cc079067a))) (q (q (w 0x47403c8165048e 0x28c19f81230242 0xcec10180fc80f3 0x84416f407980f2) (w 0x66a03cc0fd00f2 0xa0a02cc19d00b2 0x1e40f740a3805e 0xcaa03cc1c70392)) (q (w 0x1e603c82a90376 0x46207ec10b022d 0x42e168807980f2 0x3a208bc1b50171) (w 0x1e403d40e980f2 0x39e03c80e680f7 0x96a08cc079024d 0x1e41b9411d80f2)))) (q (q (q (w 0x31603c80c48243 0x3d2091c07904d5 0x1e404940f580f2 0x49e03c81a48127) (w 0x3420a0c07906f9 0x1e400240d180f2 0x2603c8008800b 0x3c2005c0790015)) (q (w 0x1e401340f180f2 0x28603c80a0804f 0x37204dc0790135 0x1e41b540dd80f2) (w 0x20e03c808282b7 0x25a058c0790161 0x1e4084409780f2 0x19603c80648213))) (q (q (w 0xd1203cc07903b9 0x1400641a58136 0x3a2006c00b0012 0x69e0808107013e) (w 0x6d602980990239 0x37606b80dd04b9 0x2e002800b04a1 0x33c07480970209)) (q (w 0x25a0d3c1a701b2 0x396083810101ca 0x33c0a0809701d5 0x3e41c540e581ca) (w 0xa401d804281d7 0x4d40c840298062 0x342018c2f304f6 0xa1c11981f50116))))) (q (q (q (q (w 0x2a01dc1d1027e 0x27c07340098012 0x49a005c101020e 0x2c06c80cf012e) (w 0x10e0df81ee8017 0xda2045c0a10205 0x60c0a640978372 0x79c0f8409f805e)) (q (w 0x49e0c5826c81f3 0x4fe0e781bf0339 0x492088c1290221 0x2d40cf819d002a) (w 0x44200ac1f903f6 0x7e409f819b00aa 0x8b41a5834f070a 0x89202ac1c10332))) (q (q (w 0x560e08053002a 0x83c19681bf0369 0x49a029c20506be 0x83c19740b5831e) (w 0x59410583268223 0x442092c39100a6 0x91c0a18167002a 0xe52092c053024a)) (q (w 0x82c1a24127842a 0x4940e18225042a 0xb6a029c39100a6 0x59416c4125841e) (w 0x4a610282e1048e 0xb8c094812705c9 0x49e102805305c2 0x7d2094c0530249)))) (q (q (q (w 0x4a402a81cf054e 0x70c052822503f2 0x14c17081270286 0x892029c213040a) (w 0x2f40a640558382 0x49e0ea80e8817b 0x89c0a080e906f5 0x4d4179412981b2)) (q (w 0x49209ac227047a 0x16209fc3850216 0x4940dd81990696 0x4920a6c0d901ae) (w 0x4fc0fb827d0026 0x8b409f81f9029a 0x2f2009c21300a6 0x3a205ec18701c6))) (q (q (w 0x36402e412583a6 0x5360928358827f 0x5ac136414b8296 0x2f601780bc830f) (w 0x1ea0c7c15b05d5 0x41c044807f06ee 0x67e06b807f8202 0x42a05ec0bd0545)) (q (w 0xb220dac391033e 0x4ec0fa41b986be 0x8a4050810f0212 0xddc0fe819d0336) (w 0x31a084c1cf04fa 0x24408240c783d2 0x6fe06b837e821f 0x48417580c30179)))))) (q (q (q (q (q (w 0xcb2049c0af0126 0xd0c1088101024e 0x24e00981b90126 0xb84107807f0659) (w 0xbe203fc0130126 0x6ac082832d0122 0x6fc03f40918352 0x31a009c2050026)) (q (w 0x1fe0a080d901d2 0x22a049c1bd0211 0x24c181408b81ce 0xddc05040bd8662) (w 0x78c0c3823e818f 0x74c0e880b101ea 0x8841138359046a 0x67409580168163))) (q (q (w 0x73c13e81fd0336 0x7f402c40178376 0x1c01440f58462 0xa60dd8264800f) (w 0xa2003c11f000d 0x7ca014c38503f2 0x902084c13b03ce 0x7bc0be808902d6)) (q (w 0x8ec0e781bd0076 0x9f406881e501be 0x1840a7403b844e 0x9d412a80ba8113) (w 0x5d40bc80088177 0x5cc0bb81c48013 0x44040805c81a3 0x5e413640df80da)))) (q (q (q (w 0x5ac0e2411f82ea 0x5d40bc800c8257 0x8ac0e9808a8277 0x502045c235046e) (w 0x53e0828107011a 0x3d2084c109023d 0x4240e7809301b2 0x24c06780a10282)) (q (w 0x16c05b40f5837a 0x2c40768078816f 0x1fc0a540b18442 0xd6409280fe80ff) (w 0x9f40ba825681db 0x4261a4822705a6 0x5d411783930321 0x44c1c341258482))) (q (q (w 0x764047802105fe 0x52e0508104811f 0x84417f80f50659 0x3d616480af0506) (w 0x33c0a5c0e70295 0x844196416b81b2 0x93c1424173818e 0x306071802f0182)) (q (w 0x22a0bbc2c9031e 0x1c033417982f6 0x7dc0fe8131025e 0x3bc0e9823303e2) (w 0x77c0ad810301ce 0x1ac0eb8194800f 0x7bc0e780de80cf 0x4b2032c1b700ca))))) (q (q (q (q (w 0x2d41c680eb0282 0x3d2035c34901e6 0xa8c0c1802f034e 0x1fc175833300d6) (w 0x28c175406b8162 0x1ae103806a8163 0x4c1a9815b0161 0x3a058c1810592)) (q (w 0x94015810d0036 0x90c000802300a2 0xdc019811b006a 0x409b80fc8003) (w 0xcb40e780428003 0x23c0d181db0002 0x9bc042833905ee 0xf4138827f04c6))) (q (q (w 0x54413a8259007e 0xa5c02381810226 0x18c04880a505fa 0x54413a8255017e) (w 0x39417580e3005e 0x44c05281810282 0x294083801306a6 0x5da000c2a30162)) (q (w 0x50405081e100ca 0x60405780d9019e 0x604060400f8666 0x3c0dc82a3031e) (w 0x61a180010546 0x2ec1a3400f82d6 0x5cc030810301c2 0x6bc033401b8302)))) (q (q (q (w 0x12c09c801d009e 0x2a4063828d065a 0x6c1998007012a 0x22c14b816d023e) (w 0xbac061800f02f2 0x2c1a9815b0592 0xd0c0c080af0026 0x603582070002)) (q (w 0x79409283970581 0x33c07480a100f6 0x5240c980d701b2 0xa6c05182be800f) (w 0xe4001805b022e 0x28401881fb0196 0x3b407480a5013a 0x89c13e8149045a))) (q (q (w 0xb72001c35903a6 0x3a4001803106b6 0xd640e9814900fe 0x3e1ad815e8007) (w 0xd640e980dd016d 0x4c001800e8037 0xd640e980e90062 0xb3a001c1490326)) (q (w 0x1400d400f86b6 0x60c120829b03c6 0x884007800302fe 0x74c074803103f6) (w 0xd6413e8175028a 0x89c0c9800705a6 0x40a4834901b6 0x80c14180bc8007)))))))) (q (q (q (q (q (q (q (w 0x3241664005805e 0x1ea002c0d7000a 0xddc0f7821703c2 0x73c0cb81b1018e) (w 0x1419b82030662 0x1617280d70326 0xa9400280ab05dd 0x52400182e5030a)) (q (w 0x3aa001c2490002 0x33c006807b0316 0x3cc1c680d701b2 0x141018108800b) (w 0x160798349071a 0x39c02b81470341 0x31c0fe81ff01fe 0xcc40e7836304fa))) (q (q (w 0x1417280d70406 0xe00182490002 0x1603a807701f5 0x4001824d05c1) (w 0x854094814c8003 0x60b080008007 0x1b4008813f0465 0x81c16c400781be)) (q (w 0x28407c400f864a 0x3a00dc0cf0282 0x3da00ec00102ba 0x42c00e402380c2) (w 0x7fc01680b2804b 0x7401280d704fa 0x74064800e803b 0x60b0815d0002)))) (q (q (q (w 0x4aa007c20705a9 0xe2409a82d303d6 0xc3c10a80030252 0xa740b58120803b) (w 0x8c030827f04be 0x7418982c30616 0x400983090406 0x8c0ad82e68047)) (q (w 0xc24101830f00e6 0x8e009800105f6 0xa7402f802f0081 0x6041c8800b000e) (w 0xe54185831303ee 0x70c0528097003a 0xc3c011826105ce 0xbec18483070406))) (q (q (w 0xc3a003c0010026 0x594000801304ee 0x29c0374007800e 0x9f406b800e803b) (w 0x1c1248313044e 0x1a011c0130002 0xc1c011830f0052 0xb52011c0130002)) (q (w 0x4c0038207033e 0x4c000830f0002 0x34409e801a804b 0x940e7834f002e) (w 0x400980070046 0x5e0008276800f 0x1c00b8167061d 0x1e200bc0010026))))) (q (q (q (q (w 0xec049805903f2 0xd340ea8127037a 0xc1c11682490626 0x4541a9401b8332) (w 0x5c00d80070026 0x69c0008013000e 0xc1c18782490626 0x1c0b380130002)) (q (w 0x40b180068003 0x1e04e81408003 0xa02001c00301e1 0x23404340178026) (w 0x8e10f83648037 0xc1a007c205001d 0x32012c165048e 0xb5a006c18d0312))) (q (q (w 0x48c083402b8002 0x20409940318202 0xb8a019c07500fa 0x56416b40358002) (w 0x83c16a4035806a 0xd9c10e82db02c2 0xde01a816505b2 0xee102803985c2)) (q (w 0xaa01ec24b05c5 0x924170403f82aa 0xb6201ac22d006a 0x8a01ac035007e) (w 0x8da01fc1e3031a 0xbd2020c1d10252 0xac01181e50106 0x1040064023844e)))) (q (q (q (w 0xb94015821f0046 0xec16a400d806a 0xf2006c00d0276 0xfc00640238056) (w 0x92c12482e305ca 0x524011400d8072 0x7600f801c8047 0x7200fc205002d)) (q (w 0x4165401d8386 0xd60b383008057 0x59401cc2050681 0xb2c0d780348077) (w 0x6cc197403d8072 0xd201ec039007a 0xe401e8335035a 0x84c17140358596))) (q (q (w 0xcd40398038807b 0x10e0b380388083 0xc040898253068d 0x10403080350086) (w 0x6040d240358596 0xec193803d006a 0x86c1c28110806b 0x14c01c803505da)) (q (w 0xe614c8326806b 0xd0414c815d064d 0x55401c403b82c2 0xec18880350636) (w 0xe40ac83408073 0xec18880350636 0xb8401182d88073 0x3416c4023806e)))))) (q (q (q (q (q (w 0x360ae802305ae 0xb84006820505a9 0x64034400d806e 0x46200cc06d00e2) (w 0x70c0648015021e 0x8e052816502ce 0xc6404d82450639 0xd7c08e80d30046)) (q (w 0xc5a011c1b50072 0x57400740378422 0x26c006400f836a 0x3c100831a8077) (w 0x6d4103800c807b 0xf418a824b0636 0x1060da800c807b 0xd2021c0d70019))) (q (q (w 0x55c023c0130416 0xd2025c3510446 0xc42009c013048e 0xc4a01ac31b006a) (w 0x314006404f840a 0x5bc0b8829280a3 0x82c104830880a7 0x16e059800c80af)) (q (w 0x32004c0090469 0x15c165405f81aa 0x8540018161070a 0x164019819c8007) (w 0x1cc1c281bb03f2 0xb1c00183748067 0xb2c00083828007 0xb22001c1650006)))) (q (q (q (w 0x2202bc003040a 0xb2c1138129007e 0x87c00182c90496 0xb14125802a8013) (w 0xb0c00182c90012 0x50c1aa82cd00ae 0x2410282c28013 0x402004c0030592)) (q (w 0x22003c105000e 0x914004402b8492 0xfe00182c88013 0x24165800106e1) (w 0xb1a001c0030592 0xe01f80030056 0x32004c0cd0019 0xb4006402b81a6))) (q (q (w 0xfe05c800c805b 0x17202bc0ad0019 0x9c0064059815e 0x176064800c804f) (w 0x3200ac0150019 0x8c00640398072 0x8e0578032801b 0xc6200bc0170631)) (q (w 0x15418c403382ca 0x6604c801880ab 0xc6418b820f04e5 0x4402c405580aa) (w 0xa4002814f0032 0x58400380a50386 0x1cc0b3800b001a 0xc6402a82150436))))) (q (q (q (q (w 0xcc1238314800b 0xc6c18c80550432 0x73c0114005800a 0x140208211062e) (w 0xec13440058632 0x10418d8033062a 0x2e02b8030800f 0x3618e821d006d)) (q (w 0x8e412380050635 0xcc18a8007001a 0x1e01e80058632 0x12006c0010631) (w 0x3c0aa80018002 0x3e0a98006800b 0xe2008c245061d 0x8141924019848a))) (q (q (w 0x1c007830702b2 0x92c007c00702aa 0xa602080388047 0x91c01440238046) (w 0x1c0ac83430053 0x1e01d8023001e 0xcc2007c2f10649 0x16a009c31f0026)) (q (w 0xcda005c03f0016 0x81400b40238112 0xc601d8312802f 0x2c02180390022) (w 0x5240b2801702ca 0x9e2008c15d000e 0xa2a00bc26f0272 0x1241508295008a)))) (q (q (q (w 0x17400e81688067 0x7600381490042 0xd0c03980230095 0xca4152802f0496) (w 0x224190402185de 0x91419280730096 0x91c17482a1005e 0x6c00e80030042)) (q (w 0x2a408280e101f6 0x2c02180390012 0x9c003803b0022 0x24015814a8037) (w 0x92c14f40098016 0x4401d80430072 0x10c01c800f0016 0x3e01d80110016))) (q (q (w 0xa3c1528017013d 0x614029824705de 0x5400140178292 0xbc10780890026) (w 0xc1c150832101c6 0x58400b832905d2 0x3c039804b02ce 0xec00d80090066)) (q (w 0x10c01c805f000e 0xe02880110016 0x13a002c0050031 0xc01680050076) (w 0x59400f8360800b 0x160028003000e 0xb40028029060d 0xc01680310006))))))) (q (q (w 0x84c001c007008e 0x5640b08034800b 0x88c0ac8000800f 0x8440014001800e) (w 0x8740128312800f 0x1400080070612 0x81c001400182c2 0x524026830e800b)) (w 0xd02003c0010426 0x41068007001a 0x3000a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h76 h80 h81 h92 h96 h108 h120
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u58 (R u57 Z2947 57) 58),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1109 85),Z3830,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z4112,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,Z2388⟩,⟨⟨(R u76 Z187 76),(R u121 Z3038 121),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u96 Z1222 96),Z3972,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u101 Z1896 101),Z4134,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2592 u122 122)⟩,⟨⟨(R Z772 u80 80),(R Z3261 u128 128),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1396,Z4021,Z1396,Z1396⟩,⟨Z2059,Z4165,Z2059,Z2059⟩,Z2688⟩,⟨⟨Z945,Z3578,Z945,Z945⟩,⟨Z1553,Z4047,Z1553,Z1553⟩,(R u108 (R u76 Z2265 76) 108),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u58 (R u57 Z2951 57) 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1157 85),Z3897,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4116,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2420⟩,⟨⟨Z344,(R u121 Z3137 121),Z344,Z344⟩,⟨(R u120 (R u96 Z1228 96) 120),Z3985,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u101 Z1936 101),Z4140,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2647⟩,⟨⟨Z786,(R u64 Z3270 64),Z786,Z786⟩,⟨(R u85 Z1487 85),Z4031,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2170,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z988 u81 81),Z3656,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1583 96),Z4056,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u108 Z2270 108),Z2850⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u58 (R u57 Z2955 57) 58),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1170 85),Z3940,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1760,Z4122,Z1760,Z1760⟩,Z2430⟩,⟨⟨(R u76 Z543 76),(R (R Z3205 u122 122) u128 128),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3999,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u101 Z1986 101),Z4147,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u120 Z2674 120)⟩,⟨⟨Z901,Z3329,Z901,Z901⟩,⟨Z1533,Z4037,Z1533,Z1533⟩,(R (R Z2195 u44 44) u59 59),(R u120 Z2793 120)⟩,⟨⟨(R Z1041 u92 92),Z3721,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u96 Z1588 96),Z4082,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2345,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u121 Z3028 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 Z1215 120),Z3961,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u108 Z1855 108),Z4130,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2541⟩,⟨⟨(R Z666 u69 69),Z3211,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1340 u92 92) u122 122),Z4011,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2029,Z4156,Z2029,Z2029⟩,Z2682⟩,⟨⟨(R Z930 u81 81),Z3467,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1541 96),Z4041,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u108 (R u76 Z2259 76) 108),Z2806⟩,⟨⟨(R u85 Z1068 85),Z3758,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1599,Z4098,Z1599,Z1599⟩,Z2372,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1111 85),Z3861,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z4113,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,Z2389⟩,⟨⟨Z264,Z3052,Z264,Z264⟩,⟨(R u120 (R u96 Z1223 96) 120),Z3978,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u101 Z1901 101),Z4136,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z775 u80 80),(R Z3262 u128 128),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1403,Z4023,Z1403,Z1403⟩,⟨Z2117,Z4166,Z2117,Z2117⟩,(R u120 Z2691 120)⟩,⟨⟨Z956,Z3579,Z956,Z956⟩,⟨Z1572,Z4048,Z1572,Z1572⟩,(R u108 (R u76 Z2267 76) 108),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u58 (R u57 Z2952 57) 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1159 85),Z3909,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1724,Z4117,Z1724,Z1724⟩,Z2424⟩,⟨⟨Z476,(R u121 Z3138 121),Z476,Z476⟩,⟨(R u121 Z1265 121),Z3993,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 Z1937 101),Z4143,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2650⟩,⟨⟨Z792,(R u64 Z3276 64),Z792,Z792⟩,⟨Z1496,Z4032,Z1496,Z1496⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z1015,Z3668,Z1015,Z1015⟩,⟨(R u96 Z1584 96),Z4062,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u101 Z2304 101),Z2858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u58 (R u57 Z2956 57) 58),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z3950,Z1180,Z1180⟩,⟨Z1773,Z4123,Z1773,Z1773⟩,Z2435⟩,⟨⟨Z619,(R (R Z3206 u122 122) u128 128),Z619,Z619⟩,⟨(R (R Z1337 u92 92) u122 122),Z4001,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u101 Z1987 101),Z4151,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2675⟩,⟨⟨Z924,Z3335,Z924,Z924⟩,⟨(R u96 Z1537 96),Z4038,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u108 (R u76 Z2253 76) 108),(R u120 Z2794 120)⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z3722,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 Z1589 96),Z4086,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2358,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨Z154,(R u121 Z3029 121),Z154,Z154⟩,⟨(R u96 Z1216 96),Z3964,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4131,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R Z2588 u122 122)⟩,⟨⟨(R Z669 u69 69),(R Z3258 u128 128),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1363 u25 25) u59 59),Z4013,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨(R u120 Z2043 120),Z4157,(R u120 Z2043 120),(R u120 Z2043 120)⟩,(R u120 Z2684 120)⟩,⟨⟨(R Z932 u81 81),Z3510,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1542 96),Z4042,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u108 Z2261 108),Z2823⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z3760,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1605,Z4103,Z1605,Z1605⟩,Z2374,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 (R u57 Z2949 57) 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z3881,Z1129,Z1129⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z4114,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,Z2392⟩,⟨⟨(R Z323 u5 5),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z3980,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4138,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z779,(R u64 Z3265 64),Z779,Z779⟩,⟨Z1409,Z4024,Z1409,Z1409⟩,⟨(R u108 Z2156 108),Z4167,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u120 Z2692 120)⟩,⟨⟨Z969,Z3613,Z969,Z969⟩,⟨(R u96 Z1580 96),Z4049,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u108 (R u76 Z2268 76) 108),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u58 (R u57 Z2953 57) 58),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1166 85),Z3915,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1728,Z4119,Z1728,Z1728⟩,Z2425⟩,⟨⟨(R u76 Z501 76),Z3158,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1268 121),Z3995,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 Z1939 101),Z4145,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2657⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3327,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u96 Z1527 96),Z4033,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z1037 u92 92),Z3670,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u96 Z1586 96),Z4063,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2329,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z3026 121),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,Z3952,Z1182,Z1182⟩,⟨Z1818,Z4124,Z1818,Z1818⟩,(R Z2457 u44 44)⟩,⟨⟨Z621,(R (R Z3207 u122 122) u128 128),Z621,Z621⟩,⟨(R (R Z1338 u92 92) u122 122),Z4003,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u101 Z1998 101),Z4152,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u120 Z2678 120)⟩,⟨⟨Z925,Z3339,Z925,Z925⟩,⟨(R u96 Z1538 96),Z4039,(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u108 (R u76 Z2256 76) 108),Z2797⟩,⟨⟨(R u85 Z1060 85),Z3724,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1592,Z4088,Z1592,Z1592⟩,Z2361,(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨Z160,(R u121 Z3036 121),Z160,Z160⟩,⟨(R u120 (R u96 Z1217 96) 120),Z3970,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u101 Z1892 101),Z4132,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2589 u122 122)⟩,⟨⟨Z747,(R Z3259 u128 128),Z747,Z747⟩,⟨(R (R Z1364 u25 25) u59 59),Z4015,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨(R u120 Z2045 120),Z4159,(R u120 Z2045 120),(R u120 Z2045 120)⟩,(R u120 Z2685 120)⟩,⟨⟨(R Z934 u81 81),Z3524,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1544,Z4043,Z1544,Z1544⟩,(R u108 (R u76 Z2262 76) 108),(R u120 Z2837 120)⟩,⟨⟨(R u85 Z1103 85),Z3763,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u96 Z1634 96),Z4104,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2377,(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 (R u57 Z2950 57) 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1156 85),Z3896,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z4115,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,Z2401⟩,⟨⟨Z334,(R u121 Z3132 121),Z334,Z334⟩,⟨(R u120 Z1227 120),Z3983,(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u101 Z1934 101),Z4139,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2646⟩,⟨⟨Z781,(R u64 Z3267 64),Z781,Z781⟩,⟨(R u85 Z1475 85),Z4025,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2161,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z983 u81 81),Z3620,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1582 96),Z4054,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u108 (R u76 Z2269 76) 108),(R u120 Z2842 120)⟩⟩,⟨⟨⟨Z61,(R u58 (R u57 Z2954 57) 58),Z61,Z61⟩,⟨(R u85 Z1168 85),Z3917,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1750,Z4121,Z1750,Z1750⟩,Z2428⟩,⟨⟨Z531,Z3204,Z531,Z531⟩,⟨Z1288,Z3997,Z1288,Z1288⟩,⟨(R u101 Z1985 101),Z4146,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2663⟩,⟨⟨Z898,Z3328,Z898,Z898⟩,⟨(R u96 Z1530 96),Z4034,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2790 120)⟩,⟨⟨(R Z1040 u92 92),Z3716,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u96 Z1587 96),Z4064,(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2341,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z3027 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1213 96),Z3958,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z1839 u44 44),Z4125,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2516 121)⟩,⟨⟨Z622,(R (R Z3210 u122 122) u128 128),Z622,Z622⟩,⟨(R Z1339 u122 122),Z4006,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2022,Z4153,Z2022,Z2022⟩,(R u120 Z2680 120)⟩,⟨⟨Z927,Z3390,Z927,Z927⟩,⟨(R u96 Z1539 96),Z4040,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u108 (R u76 Z2258 76) 108),Z2804⟩,⟨⟨(R u85 Z1062 85),Z3756,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1597,Z4097,Z1597,Z1597⟩,Z2369,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u121 Z3037 121),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u96 Z1219 96),Z3971,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u101 Z1895 101),Z4133,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2591 u122 122)⟩,⟨⟨Z749,(R Z3260 u128 128),Z749,Z749⟩,⟨(R (R Z1367 u25 25) u59 59),Z4017,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u120 Z2049 120),Z4161,(R u120 Z2049 120),(R u120 Z2049 120)⟩,(R u120 Z2686 120)⟩,⟨⟨Z936,Z3577,Z936,Z936⟩,⟨Z1545,Z4045,Z1545,Z1545⟩,(R u108 (R u76 Z2264 76) 108),(R u120 Z2838 120)⟩,⟨⟨(R u85 Z1106 85),Z3789,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z4111,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,Z2382,(R u121 Z2941 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
