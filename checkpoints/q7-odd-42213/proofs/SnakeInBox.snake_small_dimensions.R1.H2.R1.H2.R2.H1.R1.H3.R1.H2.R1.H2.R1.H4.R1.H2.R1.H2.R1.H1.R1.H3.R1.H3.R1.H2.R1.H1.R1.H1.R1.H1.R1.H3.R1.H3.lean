import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2561011 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819341499) (lf 140754603065566) (lf 9518817198302440767492)) (node (lf 927837191354310790) (lf 12101532530700077023300) (lf 3318163) (lf 927837191354310790)) (node (lf 8117414157133615890572) (lf 122610110881991) (lf 1015862) (lf 8117414157133615890572)) (node (lf 101716705222823) (lf 66528037642313) (lf 101716705222823) (lf 101716705222823))) (node (node (lf 13221601413) (lf 35738356211759) (lf 3350935) (lf 13221601413)) (node (lf 86321931657349) (lf 14027432133) (lf 3408249) (lf 86321931657349)) (node (lf 35736342749201) (lf 122060556427418) (lf 1925240) (lf 35736342749201)) (node (lf 12684992677) (lf 1941613) (lf 12684992677) (lf 12684992677))) (node (node (lf 22541666164743) (lf 1441187619047702560) (lf 3244331) (lf 22541666164743)) (node (lf 118208171532423) (lf 14027448463) (lf 9664659472) (lf 118208171532423)) (node (lf 106113677910161) (lf 53332689936415) (lf 106113677910161) (lf 106113677910161)) (node (lf 35737416622121) (lf 140203773452463) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 110511187370117) (lf 46734143692805) (lf 3522881) (lf 110511187370117)) (node (lf 102815008792731) (lf 123709085556937) (lf 11275272232) (lf 102815008792731)) (node (lf 11611218085) (lf 1585320401457250336) (lf 11611218085) (lf 11611218085)) (node (lf 106114751766673) (lf 991319) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1597573) (lf 68723570860085) (lf 140203706269886) (lf 1597573)) (node (lf 7674638256168252850312) (lf 12101532530700077006856) (lf 3490145) (lf 7674638256168252850312)) (node (lf 52231030448159) (lf 122060287959190) (lf 12885778496) (lf 52231030448159)) (node (lf 8560118009301034123400) (lf 13282196226605860044840) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 1543577607) (lf 69823350956063) (lf 3326221) (lf 1543577607)) (node (lf 30238247673875) (lf 14832738501) (lf 3506553) (lf 30238247673875)) (node (lf 35736342732825) (lf 53332555767885) (lf 35736342732825) (lf 35736342732825)) (node (lf 15906218125) (lf 13429788191944845393964) (lf 15906218125) (lf 15906218125))) (node (node (lf 22541666230281) (lf 141300197695665) (lf 3424565) (lf 22541666230281)) (node (lf 1261025489527685128) (lf 62127843434569) (lf 109961363914776) (lf 1261025489527685128)) (node (lf 123705863938201) (lf 123710025195679) (lf 123705863938201) (lf 123705863938201)) (node (lf 62125695672361) (lf 1974385) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 9887797121270329483268) (lf 13758931077) (lf 3424585) (lf 9887797121270329483268)) (node (lf 120409073885339) (lf 132505178579089) (lf 12885426230) (lf 120409073885339)) (node (lf 30239724216359) (lf 9445746397716005191840) (lf 30239724216359) (lf 30239724216359)) (node (lf 132504104607913) (lf 843831) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 1597587) (lf 68723570810925) (lf 141303419248833) (lf 1597587)) (node (lf 46730922074131) (lf 8560262142083443769480) (lf 3178861) (lf 46730922074131)) (node (lf 8191210140627843104910) (lf 123709622509769) (lf 13422755912) (lf 8191210140627843104910)) (node (lf 1532077) (lf 132506789404873) (lf 1532077) (lf 1532077))) (node (node (lf 11208302727) (lf 140200686117051) (lf 3522841) (lf 11208302727)) (node (lf 30238650327059) (lf 8707854109071898083468) (lf 3391869) (lf 30238650327059)) (node (lf 53330676293649) (lf 68725718556701) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819226791) (lf 15906480301) (lf 12819226791) (lf 12819226791))) (node (node (lf 84122371432583) (lf 9445602264933327044768) (lf 3408183) (lf 84122371432583)) (node (lf 119307280507017) (lf 62128917192777) (lf 10469965852) (lf 119307280507017)) (node (lf 106113677861009) (lf 140202833862863) (lf 106113677861009) (lf 106113677861009)) (node (lf 62126769446929) (lf 13577312604388730732592) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 112710479126669) (lf 43435608825863) (lf 3244363) (lf 112710479126669)) (node (lf 88521223397525) (lf 8855446076609906966728) (lf 688182) (lf 88521223397525)) (node (lf 127004935774343) (lf 129757942939812) (lf 127004935774343) (lf 127004935774343)) (node (lf 169328817643556) (lf 208915598770236) (lf 169328817643556) (lf 169328817643556)))) (node (node (node (lf 2483134469) (lf 105565801365676) (lf 3187075) (lf 2483134469)) (node (lf 46732801155093) (lf 1053962173398220994) (lf 3408241) (lf 46732801155093)) (node (lf 35736342749213) (lf 6376087579) (lf 126458870415456) (lf 35736342749213)) (node (lf 7315267629) (lf 893035) (lf 7315267629) (lf 7315267629))) (node (node (lf 13355901063) (lf 140200551866527) (lf 3457321) (lf 13355901063)) (node (lf 87421443301511) (lf 7449731143) (lf 3359103) (lf 87421443301511)) (node (lf 106113677910173) (lf 123160135155868) (lf 106113677910173) (lf 106113677910173)) (node (lf 16040583343) (lf 140203907735783) (lf 16040583343) (lf 16040583343))) (node (node (lf 84122371432581) (lf 1614019) (lf 3375425) (lf 84122371432581)) (node (lf 7969822190145161576596) (lf 123709085573321) (lf 1335350) (lf 7969822190145161576596)) (node (lf 1351717) (lf 140202699579551) (lf 1351717) (lf 1351717)) (node (lf 132504104607919) (lf 9445818464106941382832) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 96217938927759) (lf 127008023109831) (lf 3424597) (lf 96217938927759)) (node (lf 6936696433977169445004) (lf 1531274456545656852) (lf 876598) (lf 6936696433977169445004)) (node (lf 10920940888539839889416) (lf 127558852591782) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1396149973036613654) (lf 2089087) (lf 1396149973036613654) (lf 1396149973036613654))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 140754603065534) (lf 1106053)) (node (lf 6493974569610265067656) (lf 12101424440460528091144) (lf 3408225) (lf 6493974569610265067656)) (node (lf 1302559) (lf 119311441649815) (lf 17046683702) (lf 1302559)) (node (lf 97318121824393) (lf 66528037642281) (lf 97318121824393) (lf 97318121824393))) (node (node (lf 11074183301) (lf 35738356211743) (lf 3416479) (lf 11074183301)) (node (lf 83572884127876) (lf 14832771277) (lf 3424633) (lf 83572884127876)) (node (lf 53328528793617) (lf 1810525) (lf 16107110512) (lf 53328528793617)) (node (lf 11611185293) (lf 68727060930637) (lf 11611185293) (lf 11611185293))) (node (node (lf 40134925950983) (lf 1441187619047604256) (lf 3309867) (lf 40134925950983)) (node (lf 1253401) (lf 16040714383) (lf 85772107743256) (lf 1253401)) (node (lf 123705863954577) (lf 69825498701855) (lf 123705863954577) (lf 123705863954577)) (node (lf 26941189333009) (lf 9372026984762366017742) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 92919001391241) (lf 13758963909) (lf 3547567) (lf 92919001391241)) (node (lf 120407194837147) (lf 114912724066449) (lf 442420) (lf 120407194837147)) (node (lf 11342749829) (lf 1585320401323032608) (lf 11342749829) (lf 11342749829)) (node (lf 132504104607917) (lf 991287) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 35738221977645) (lf 141304358904033) (lf 1335431)) (node (lf 7674638256168252833928) (lf 8560262142083443769540) (lf 3514795) (lf 7674638256168252833928)) (node (lf 105014031999119) (lf 118761685827734) (lf 12885884992) (lf 105014031999119)) (node (lf 8560118009301034107016) (lf 16175145191) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 4764803079) (lf 34638576148511) (lf 3408153) (lf 4764803079)) (node (lf 17044108140551) (lf 13758931085) (lf 3539321) (lf 17044108140551)) (node (lf 53328528777241) (lf 68725987057749) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707709976289488437388) (lf 16175177933) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 40133852274697) (lf 7121298999747529801888) (lf 3473717) (lf 40133852274697)) (node (lf 1261025489527668744) (lf 62128917192783) (lf 10201530392) (lf 1261025489527668744)) (node (lf 106113677893777) (lf 123710025162959) (lf 106113677893777) (lf 106113677893777)) (node (lf 35737416572945) (lf 62129722695761) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 86321394720901) (lf 918844288368394372) (lf 3457353) (lf 86321394720901)) (node (lf 981886983952621714) (lf 132506252353737) (lf 548918) (lf 981886983952621714)) (node (lf 56628003282983) (lf 9445746397716005126304) (lf 56628003282983) (lf 56628003282983)) (node (lf 132503030800529) (lf 712759) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 873787397950718084) (lf 68723570810909) (lf 141304291786976) (lf 873787397950718084)) (node (lf 46732801122323) (lf 12175328519692063703106) (lf 3342701) (lf 46732801122323)) (node (lf 8191210140627843072142) (lf 123709622509721) (lf 983124) (lf 8191210140627843072142)) (node (lf 1532079) (lf 132506789404841) (lf 1532079) (lf 1532079))) (node (node (lf 13355786375) (lf 106115691307167) (lf 3522845) (lf 13355786375)) (node (lf 30238650327047) (lf 1695823) (lf 3416479) (lf 30238650327047)) (node (lf 87045020344130017658339344) (lf 123709890977949) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11745419407) (lf 1080994218401956012) (lf 11745419407) (lf 11745419407))) (node (node (lf 92918464454791) (lf 9445602263833815416992) (lf 3473719) (lf 92918464454791)) (node (lf 101715094446217) (lf 53331750363153) (lf 10603642910) (lf 101715094446217)) (node (lf 123708011454617) (lf 140202699612375) (lf 123708011454617) (lf 123708011454617)) (node (lf 97318524493969) (lf 9445818464107210014928) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 112710479093893) (lf 98531217821735768159698950) (lf 3293515) (lf 112710479093893)) (node (lf 103914386186389) (lf 8855378520966094717072) (lf 14362001462) (lf 103914386186389)) (node (lf 783718705347707014) (lf 1892455) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 169328817643540) (lf 208915598639164) (lf 169328817643540) (lf 169328817643540)))) (node (node (node (lf 9463472261) (lf 1564735) (lf 3227907) (lf 9463472261)) (node (lf 46732801187861) (lf 1679437) (lf 3457393) (lf 46732801187861)) (node (lf 18144022437905) (lf 1558297154291458074) (lf 15033368672) (lf 18144022437905)) (node (lf 4094009381) (lf 909419) (lf 4094009381) (lf 4094009381))) (node (node (lf 13356032135) (lf 140200551768223) (lf 3506473) (lf 13356032135)) (node (lf 118208171548823) (lf 7449862223) (lf 3383707) (lf 118208171548823)) (node (lf 123705863954589) (lf 123160135041180) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040452239) (lf 132507192058063) (lf 16040452239) (lf 16040452239))) (node (node (lf 92918464454789) (lf 1630403) (lf 3408193) (lf 92918464454789)) (node (lf 7969822190145161576584) (lf 132506252353743) (lf 983075) (lf 7969822190145161576584)) (node (lf 29140078370853) (lf 140202699514015) (lf 29140078370853) (lf 29140078370853)) (node (lf 106114751766697) (lf 9445818463007429755056) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 113810124972175) (lf 127008023044231) (lf 3490133) (lf 113810124972175)) (node (lf 8117288054694580748428) (lf 186923151433748) (lf 1925174) (lf 8117288054694580748428)) (node (lf 10920940892388331929608) (lf 130857387475110) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115288604825) (lf 1720444884026638398) (lf 106115288604825) (lf 106115288604825))))) (node (node (node (node (lf 1204357) (lf 1548349) (lf 140754602934462) (lf 1204357)) (node (lf 7674566190327676371080) (lf 12101532526851584983048) (lf 3440993) (lf 7674566190327676371080)) (node (lf 18144022454295) (lf 122609976533143) (lf 123158187999296) (lf 18144022454295)) (node (lf 8560081976655523119240) (lf 62129453998121) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 13221666949) (lf 69823350956087) (lf 3449251) (lf 13221666949)) (node (lf 1237015) (lf 15906513101) (lf 3449251) (lf 1237015)) (node (lf 53330676293663) (lf 53332555817045) (lf 1015928) (lf 53330676293663)) (node (lf 12684992653) (lf 68727060930605) (lf 12684992653) (lf 12684992653))) (node (node (lf 22541666164741) (lf 1441187618913386528) (lf 3326251) (lf 22541666164741)) (node (lf 1261025489527685140) (lf 1712209) (lf 86871619387416) (lf 1261025489527685140)) (node (lf 88521223381137) (lf 123710025195735) (lf 88521223381137) (lf 88521223381137)) (node (lf 62125695688745) (lf 8855513644349823500462) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 110512261243017) (lf 112713432342661) (lf 3342663) (lf 110512261243017)) (node (lf 102814874558611) (lf 132506252353741) (lf 876596) (lf 102814874558611)) (node (lf 11611185285) (lf 123709890961617) (lf 11611185285) (lf 11611185285)) (node (lf 132503030833297) (lf 1040487) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 1597575) (lf 68723839311925) (lf 141304358904001) (lf 1597575)) (node (lf 84672462880915) (lf 7969930299079227113608) (lf 3539297) (lf 84672462880915)) (node (lf 8191075032088930599054) (lf 999917878962077846) (lf 983107) (lf 8191075032088930599054)) (node (lf 10994736881380318609442) (lf 15638257865) (lf 10994736881380318609442) (lf 10994736881380318609442))) (node (node (lf 9597689991) (lf 34638307647519) (lf 3424537) (lf 9597689991)) (node (lf 30238650343447) (lf 15906611405) (lf 3187075) (lf 30238650343447)) (node (lf 35736342700049) (lf 53332555767837) (lf 35736342700049) (lf 35736342700049)) (node (lf 7449468967) (lf 16175177901) (lf 7449468967) (lf 7449468967))) (node (node (lf 40134926016521) (lf 9445602264933595545760) (lf 3506485) (lf 40134926016521)) (node (lf 119307280507029) (lf 53331750395977) (lf 86871887822876) (lf 119307280507029)) (node (lf 123705863938193) (lf 140202833862871) (lf 123705863938193) (lf 123705863938193)) (node (lf 62126769446953) (lf 13577312605488510992432) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 95117487743109) (lf 1630279) (lf 3490121) (lf 95117487743109)) (node (lf 85837127663781805736280084) (lf 123709085524113) (lf 1597494) (lf 85837127663781805736280084)) (node (lf 30239321546759) (lf 9445746397715736690848) (lf 30239321546759) (lf 30239321546759)) (node (lf 132504104607889) (lf 25233924200) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 1409359877) (lf 106115557187741) (lf 141303352131776) (lf 1409359877)) (node (lf 29139004497941) (lf 1794253) (lf 3211631) (lf 29139004497941)) (node (lf 8191210140077751713934) (lf 119311441666201) (lf 14362280022) (lf 8191210140077751713934)) (node (lf 1053944579064430754) (lf 128108608430249) (lf 1053944579064430754) (lf 1053944579064430754))) (node (node (lf 10134610055) (lf 140200686117039) (lf 3293473) (lf 10134610055)) (node (lf 87421443301523) (lf 6376005711) (lf 3441021) (lf 87421443301523)) (node (lf 88521357631641) (lf 123709890863261) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040452263) (lf 1957999) (lf 16040452263) (lf 16040452263))) (node (node (lf 92919001325703) (lf 565315) (lf 3506487) (lf 92919001325703)) (node (lf 6789122479188201341064) (lf 62127843385361) (lf 10604183582) (lf 6789122479188201341064)) (node (lf 303139) (lf 140202699612319) (lf 303139) (lf 303139)) (node (lf 132503030849705) (lf 9445818464107210014896) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 112711552966797) (lf 127008023060679) (lf 3342667) (lf 112711552966797)) (node (lf 103914386186381) (lf 51132995510293) (lf 15033172022) (lf 103914386186381)) (node (lf 1384489) (lf 130857454854342) (lf 1384489) (lf 1384489)) (node (lf 169328347742228) (lf 1711436585126035516) (lf 169328347742228) (lf 169328347742228)))) (node (node (node (lf 13221568645) (lf 35738356244535) (lf 3252619) (lf 13221568645)) (node (lf 46732801122309) (lf 7315529805) (lf 3482023) (lf 46732801122309)) (node (lf 35736342749209) (lf 14967087323) (lf 15436021862) (lf 35736342749209)) (node (lf 3020201997) (lf 1941739) (lf 3020201997) (lf 3020201997))) (node (node (lf 7305658333200028598407) (lf 1581121) (lf 3522857) (lf 7305658333200028598407)) (node (lf 118207768879239) (lf 14027448519) (lf 83572547584016) (lf 118207768879239)) (node (lf 88521357598865) (lf 1826911) (lf 88521357598865) (lf 88521357598865)) (node (lf 8781505959783715618958) (lf 132507192058031) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 110510650499205) (lf 1613893) (lf 3440961) (lf 110510650499205)) (node (lf 7969822190145161560200) (lf 123709085573265) (lf 1335416) (lf 7969822190145161560200)) (node (lf 29139809902597) (lf 1585320401457348688) (lf 29139809902597) (lf 29139809902597)) (node (lf 97318390276241) (lf 1040505) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 96217938911367) (lf 7896134315035445444742) (lf 3539285) (lf 96217938911367)) (node (lf 8117414157133615939732) (lf 186922681532436) (lf 16107044918) (lf 8117414157133615939732)) (node (lf 10920940892388331913224) (lf 66527500754985) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12886417576) (lf 141304358756543) (lf 12886417576) (lf 12886417576))))) (node (node (node (node (lf 1335429) (lf 68723839311931) (lf 1153061708313116862) (lf 1335429)) (node (lf 7674638256168252850316) (lf 12101532530700077023240) (lf 3473761) (lf 7674638256168252850316)) (node (lf 52229017165847) (lf 122060287959238) (lf 126456722931776) (lf 52229017165847)) (node (lf 8560118005452542083208) (lf 66527500509225) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 7231862348606289805445) (lf 35738356146207) (lf 3547567) (lf 7231862348606289805445)) (node (lf 17044108140563) (lf 14027432077) (lf 3473785) (lf 17044108140563)) (node (lf 18143888220177) (lf 68725718605909) (lf 17046683768) (lf 18143888220177)) (node (lf 15906349229) (lf 13429734148749316948012) (lf 15906349229) (lf 15906349229))) (node (node (lf 40133852209157) (lf 141300197728441) (lf 3391797) (lf 40133852209157)) (node (lf 1261021641035644936) (lf 53331750412361) (lf 10200989720) (lf 1261021641035644936)) (node (lf 106113677893785) (lf 140202833862875) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737416605737) (lf 9372026984762365821102) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 7379454313395251101828) (lf 13490495621) (lf 3408201) (lf 7379454313395251101828)) (node (lf 120407060603027) (lf 123709085556881) (lf 983092) (lf 120407060603027)) (node (lf 1368103) (lf 8302034753247350751392) (lf 1368103) (lf 1368103)) (node (lf 106114751733905) (lf 1040439) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 1335443) (lf 68723839311917) (lf 141304358772929) (lf 1335443)) (node (lf 1220629) (lf 8560262138234951729288) (lf 3342697) (lf 1220629)) (node (lf 8191210140627843104918) (lf 122060220711062) (lf 1597560) (lf 8191210140627843104918)) (node (lf 1433773) (lf 15638257833) (lf 1433773) (lf 1433773))) (node (node (lf 10134560903) (lf 106115691405471) (lf 3473689) (lf 10134560903)) (node (lf 30238247673863) (lf 15906480269) (lf 3219847) (lf 30238247673863)) (node (lf 53328528744465) (lf 68725718556749) (lf 53328528744465) (lf 53328528744465)) (node (lf 11879702695) (lf 132507057627309) (lf 11879702695) (lf 11879702695))) (node (node (lf 40134926082057) (lf 9445602264933595480224) (lf 3522869) (lf 40134926082057)) (node (lf 101715631349911) (lf 62128917192781) (lf 10469425180) (lf 101715631349911)) (node (lf 123708011454621) (lf 123710025162911) (lf 123708011454621) (lf 123708011454621)) (node (lf 62125695639569) (lf 13577312605488242360368) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 95118293082253) (lf 56630151028807) (lf 3195211) (lf 95118293082253)) (node (lf 85837127663781805736230924) (lf 132506252353681) (lf 13422362678) (lf 85837127663781805736230924)) (node (lf 127005338443943) (lf 9445746396616225063072) (lf 127005338443943) (lf 127005338443943)) (node (lf 33538661720085) (lf 208915598770268) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 4630585349) (lf 106115557073053) (lf 3162371) (lf 4630585349)) (node (lf 46730922074117) (lf 1794255) (lf 3342703) (lf 46730922074117)) (node (lf 1318945) (lf 123159866572952) (lf 14362312790) (lf 1318945)) (node (lf 1417261) (lf 132506789159081) (lf 1417261) (lf 1417261))) (node (node (lf 11208351879) (lf 140200686117023) (lf 3178789) (lf 11208351879)) (node (lf 118207768879251) (lf 7449747535) (lf 3539325) (lf 118207768879251)) (node (lf 88521357631633) (lf 123160135155916) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819226767) (lf 110621361574202983892762670) (lf 12819226767) (lf 12819226767))) (node (node (lf 110511187370119) (lf 581699) (lf 3350935) (lf 110511187370119)) (node (lf 7969714099905612644488) (lf 62128917192721) (lf 442403) (lf 7969714099905612644488)) (node (lf 1368227) (lf 140202699579599) (lf 1368227) (lf 1368227)) (node (lf 106114751783057) (lf 9445818464107209818288) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 87420906365063) (lf 127007083520135) (lf 3391829) (lf 87420906365063)) (node (lf 121508719730843) (lf 186923151433796) (lf 15435874358) (lf 121508719730843)) (node (lf 10920940892388331929636) (lf 130857454854310) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1387141674136010772) (lf 1711436585126035516) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 10000375941) (lf 35738356244511) (lf 3326211) (lf 10000375941)) (node (lf 86321931657363) (lf 7315497029) (lf 3539313) (lf 86321931657363)) (node (lf 53328528793625) (lf 14832853147) (lf 983147) (lf 53328528793625)) (node (lf 7315234853) (lf 1958123) (lf 7315234853) (lf 7315234853))) (node (node (lf 1122313) (lf 1441187619047702576) (lf 3162411) (lf 1122313)) (node (lf 118208171532435) (lf 16040730831) (lf 9664118800) (lf 118208171532435)) (node (lf 106113677910169) (lf 53332690034719) (lf 106113677910169) (lf 106113677910169)) (node (lf 1450033) (lf 140203773452495) (lf 1450033) (lf 1450033))) (node (node (lf 92919001325701) (lf 46734412161093) (lf 3506497) (lf 92919001325701)) (node (lf 87421711769747) (lf 132505178595473) (lf 11274731560) (lf 87421711769747)) (node (lf 10773096719422698307588) (lf 1585320401457348640) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 132503030833321) (lf 991335) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 927837190414786694) (lf 40136939708425) (lf 3391835) (lf 927837190414786694)) (node (lf 8117414157133615939724) (lf 1761367) (lf 983094) (lf 8117414157133615939724)) (node (lf 92919941079177) (lf 57731273269289) (lf 92919941079177) (lf 92919941079177)) (node (lf 12416516248) (lf 140203773386943) (lf 12416516248) (lf 12416516248))))))
set_option maxRecDepth 65536 in
private def p2561011 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121621684a50909 0x8c611882350329 0xc1a294c09903e5 0x12cc258452b86ae) (w 0xfbc297c4830a5b 0x40410180ea8a63 0x2540f940eb81f6 0x8bc11981948a67)) (q (w 0x8ce259845a845f 0x1382237c4af08dd 0xda2257c50b03f6 0x12942244535881e) (w 0x14de1dc84028893 0x120c29cc4b308ed 0x13a40fd84de8a77 0x9d41bc453d898e))) (q (q (w 0x122624584888a7f 0x15061b0845f88be 0xc2a2a1c233088d 0x12bc265430b84ea) (w 0x15162528478895f 0x11622a3c34f0611 0x4d408644598976 0x110c2408472821b)) (q (w 0x111225dc18d0526 0xa42222c18d0842 0x111a2a4c28f0542 0x143c009454b8966) (w 0x14ec1b1450f89ba 0x116622c84b88a77 0x11ea25cc5430489 0x1294251447b8916)))) (q (q (q (w 0x110e221818c8947 0x12d22a6c0e70641 0xfcc0f984498892 0x112622483f28a9f) (w 0x150c0f9455183ee 0x8ce11984b08aa7 0x28406e45558482 0xa4c23784948aaf)) (q (w 0x494114824288df 0x11a62528468892b 0xfca2acc3a107e1 0xfca258c4230962) (w 0x107a297c3630a5e 0x11dc17b441f8842 0x55c0b944218846 0xbea0b9c03b02af))) (q (q (w 0xfba196c32d0136 0xbec23c8425096a 0x93a23cc3a1084b 0x15541f9455b840a) (w 0x7cc2a182408aab 0x157604c82fa8a87 0xfc22afc2d106c5 0x122c2364561874a)) (q (w 0x10c6213843088db 0x94c1288217045d 0x151425a448b8272 0x83422485288ac7) (w 0x107420d80008893 0x1076106854e8837 0xfca2b2c0e1021d 0xa7c1f74567840a))))) (q (q (q (q (w 0x10f6213843c853f 0x15a61688385050d 0x38407f456b809e 0x15be04c81f48adb) (w 0xbea213c427089d 0x120c211c42308ee 0x1106220818c889f 0x126a238c4710525)) (q (w 0x126e2438477893a 0x10aa2b8c36307a2 0x11aa223c4470966 0x1ac080446b893a) (w 0xbf612e82fc8ae7 0x22bac5390855 0x43a20bc419082e 0xfac280441981be))) (q (q (w 0x127421c45178a2e 0x31224ec42f0873 0x2942bbc2fb0aea 0x15ee2ba82fa8af3) (w 0x10b622e84a50859 0xd8a252c2390811 0xa9c178445f88be 0xcb2153c0890106)) (q (w 0x26c2a7432d8a76 0x80c10c453b8426 0x1fe0d9807e8407 0xd9a2bec1cb0489) (w 0xcc429d457f869e 0xf6415283d48a77 0x6ce0d980808b03 0x8c22c1c33105f5)))) (q (q (q (w 0x1616126825303c2 0xc1a2c3c3c10329 0x85c0ca4589868a 0x53c129458b842a) (w 0xfd62b183f48b1b 0x93412981e3045d 0xb6c1a5836c8ac7 0xd1419983688b1f)) (q (w 0x164e136837a8b23 0x6bc1284595876a 0x94c0f0822e835f 0xcc1bc424d849a) (w 0x620f80008b2f 0xc2220fc2770521 0xed42044599869a 0x118623184608b37))) (q (q (w 0x160a2cec2ef0115 0x8e420245838136 0xdc0d9459f832a 0xde01b807e8367) (w 0xf1203fc39f0785 0x96c13e43c3873e 0x96612c826a84fb 0xeca135c39f078d)) (q (w 0xe641d4439d873a 0xe9e1cc83a68753 0xeda12bc25704e5 0x5540af42738736) (w 0x57e0a0824c82ab 0xa4a0c6c43f0319 0x11d4149424d88e6 0x12cc23f831a8527)))))) (q (q (q (q (q (w 0xece23184328637 0x10d20c6c4ad0319 0x120412643b78902 0xf1622b8428849b) (w 0x4a12dc25b0025 0x4414c401389da 0x2600482988023 0x4a006c00d0531)) (q (w 0x44287401389b2 0xa662908009001a 0xeae1d582e507a5 0xf1e1c983b907a9) (w 0xd641e9c2370809 0x94611a82508853 0x652219c4b903e1 0xa4a21ac1e103ae))) (q (q (w 0xd7a21fc2cb059e 0x7341224457867e 0x11ce218849e88c7 0x137429084350981) (w 0x140c11b84d288eb 0xc96192845688ff 0x24604880a70189 0xa62227c44f06bd)) (q (w 0x2b42bb445786a6 0x12b603780828903 0x322259c2cf06c5 0xd8a020c0410156) (w 0x30428744b98656 0x81c1f944d9817e 0x11404b80ca89db 0x15de21884aa808b)))) (q (q (q (w 0xfb22d0c3b907b1 0xee420345778aee 0x169613a83748b47 0xa1a1c8c3b90722) (w 0x13c06545a7809e 0x81c10f82408b53 0x10241dc8414840f 0x11b425445ab880a)) (q (w 0x9b419e830c8b5b 0xa741f740a5814a 0xf4e20683d2853b 0x16be0e081c70885) (w 0xfea216c42d0195 0x100a1fdc24308b2 0x78e20681e30462 0x155222cc48109a9))) (q (q (w 0x11420d4225844a 0x322020c0410122 0x1402022c17b093a 0x7414540918656) (w 0x6e41e140c98522 0x994171828c8373 0x1dc041426580ba 0x95e23282568517)) (q (w 0xc1a148c34106c1 0x8341f842e386a6 0xcec14a833886c3 0xcee24484a88673) (w 0x78a1f8c2d906d9 0x2ec2a344658772 0xe841b8449d8626 0xc601885968a8f))))) (q (q (q (q (w 0xd7c24185390b05 0x16406e45978656 0x10fa2d9c0a10b63 0x126c1b143c5878a) (w 0x16406a443f879e 0x10d4245449b8142 0x92a0afc15f042a 0xf6a2dac141086a)) (q (w 0xbac1b645b785d6 0xf8c28645b98622 0x16f61dc84008b77 0xa12039c07301d5) (w 0x53c1b542858b5a 0x16fe21381f48b5b 0xe618380390611 0x10122e0c20d0a51))) (q (q (w 0xe720dcc4010372 0xd1c190439d8352 0x1716030828c8b87 0xf3a107c20f0ac1) (w 0x11722b0c1d105aa 0x7341e7445d88d2 0xba4038808a88d3 0x13ae2dd84ea8b8f)) (q (w 0x10a2120c20d0481 0x2740004429881e 0xcac21045bb8126 0x172e1c083ec8b93) (w 0x173616c82e10019 0xfda100c2010329 0xb0c1e1419f833e 0x67c0f843c38376)))) (q (q (q (w 0x67e296854b0422 0x64e0c781930431 0xdc21fbc343089d 0x124065444f84ba) (w 0x136c1f184d68093 0x136e19582fa89af 0x32a2e7c2d306c5 0xca42594127824e)) (q (w 0x174625b83f28967 0xc2a2e9c32b0a9d 0xabc1ce430b816e 0xc2e18a830a855f) (w 0xbda14ec32f0539 0x14b429c832f053e 0xf841f184f2853f 0x13fc1f58514873b))) (q (q (w 0xdec1cf858687d7 0xb9419a836a86f7 0x6dc0d28200873f 0x43c08680fb01fa) (w 0xbc019830c821b 0xce13a8588805f 0x20d2c4d7082d 0x135c20d400189ae)) (q (w 0x105e26b84428403 0x110220dc4d70889 0x135c0c6444189ae 0x110e26b84ba831b) (w 0x102222c4d70b5d 0x135c2dd404189ae 0x27c050850e8977 0x161e1c685a489af))))))) (q (q (q (q (q (q (w 0xa4a2c4c2d1079d 0x162c2c645a58002 0x128e25183ec8b1b 0x16be0a9831306dd) (w 0x6a60d481a70201 0xbe05e802f01ad 0x16421a806d0105 0x97e12f85a48b77)) (q (w 0x12aa2c9c1670b25 0xf8c27d45a58b7e 0xe2c1bb44fb8a42 0x16fe08d80ca8a43) (w 0x110a2eac099018d 0x56422745d7874a 0x176605d80d4889f 0x7e07f801f01f9))) (q (q (w 0xfba07ec32b0891 0x2ec18640ff864e 0x125e20d8496861b 0x1242216c42d0489) (w 0x11141224491831a 0x15fe188857e888b 0x8022edc2ed06cd 0xd8a2eec44102da)) (q (w 0x27410043298652 0xaec15a83ce8bbf 0x6660cc817c856b 0xdd201ec0770079) (w 0x17861c582bb8772 0x178e0e481c50881 0x1796197832708e1 0x179e10f82270881)))) (q (q (q (w 0x148203ac0750201 0x7341e845218772 0x8c627d82308bd3 0x8ba0cac4fb0329) (w 0x13ec245422f89f6 0x162e27d858a8917 0x167a2b1c4fb0ac5 0x13ec004459f89f6)) (q (w 0x161627d85848013 0x3221ac4fb0869 0x13ec008400d89f6 0x78e27d81e28023) (w 0x16d2232c4fb08c9 0x13ec0af45b589f6 0x173627d85cc82bf 0x1632086c4fb0219))) (q (q (w 0x13ec2dd458d89f6 0xaee1c682ba89f7 0x131a2ddc23b0329 0x1ac01345eb8132) (w 0x17be03c80828bdb 0x4322f8c43702a9 0x97a05ac0b501be 0x3c05a410d84c2)) (q (w 0x97e16d836a816b 0xfd20aac19b02a9 0x66e2c183310426 0xabe1b882af004d) (w 0xdda1fac33d0b35 0xccc14c43bd877a 0xb7417382988b37 0x173e09885ce8be7))))) (q (q (q (q (w 0x422ebc3a30bad 0xf322fac333066a 0x166a15bc3d1056e 0xb8414c459b866a) (w 0xcbc19384428bef 0xe9e24883a68bf3 0x4ce09983b7082d 0xede09782d706c5)) (q (w 0x10b220bc2390ac9 0x10b6096804b03a2 0x14a2248c3e709fd 0x160c109847d084e) (w 0x51c2c582528acb 0x4c40e8824284a7 0x17ee03c81948b07 0x1222b4c04d0ad1))) (q (q (w 0x9540864049825e 0x1f603e8194821b 0x10dc2b781550a51 0x8e611c85ba82ab) (w 0x8fa12ac0a10ae5 0xc4401944378aa6 0x154e1a9830e8067 0x175a27dc00709f5)) (q (w 0x54427d456f8732 0x2d604f80b489f7 0x9ca13fc27f02f5 0x38c0874497892e) (w 0x16ee26b80d88ae7 0x4c416b845f0b05 0x26e04d84ce8b07 0x13022ebc4910a4d)))) (q (q (q (w 0xfa428e45fd8b06 0x180624280c48bff 0x13c1c385770195 0x180e03d81128aef) (w 0x212302c54d0021 0xd9a00ec021003a 0x12c288408585e6 0xd1c2de46078982)) (q (w 0x14602880d48c13 0xfb2305c3e3098d 0xe04277433b8676 0x5342ed460d89fa) (w 0xcde18f83368bb7 0x40407c82a306ca 0xc4418343658116 0x5341b5460f869a))) (q (q (w 0x1846195842486d7 0xd8428446138132 0xeec1ba436189ca 0x139620885ac8777) (w 0x1772062c0990189 0xe142c4450982d2 0xddc0b983748b13 0x6be0d881ae82e7)) (q (w 0x149a2eec3e309e1 0xd2c1f8461587ca 0x96c18343f18622 0x185e2ff84fe84b7) (w 0x25c065801705f1 0x120c29c848d0862 0xefc13c8374802f 0xefe1098532812f)))))) (q (q (q (q (q (w 0x1482299c3df0a0d 0xea201dc5e10076 0x8fa1d4c41b0926 0x8340f9441b841a) (w 0x1866189836c8927 0x3c009c3e30025 0x1022003c00b000e 0x177a005c1130586)) (q (w 0x1c26e400f8126 0xd061a0835c89bb 0x177e207834d0c31 0xfba203c415080d) (w 0x128c25a43a38746 0x4b412244a387e6 0xbb42bf412d83a2 0x4e009850e85db))) (q (q (w 0xfca30cc359061d 0xcbc1d1461b864e 0x175602785d48747 0x31230ec0790b15) (w 0xcac1ae40c5823e 0xe61a280388c3f 0x4a29ac1530a69 0x173400886218012)) (q (w 0x4c42be42e185c2 0x72c09082448afb 0xeee13c83ba848b 0x173604582c10105) (w 0x117c2be46238296 0x73420d445f85a6 0x2d609a80b48afb 0x3ee07d82030201)))) (q (q (q (w 0x1ce14a833500e5 0x96a0ddc1bb0101 0x80e18480c1017e 0x94a12dc35907a5) (w 0x162a128c14704a2 0x122c09c856303b2 0xe140e483d083b3 0x94e1f184e28393)) (q (w 0x6ea020c04108e1 0xcec1b141bb8586 0x92c30e81108587 0x178401d827c87a7) (w 0x122e15e852a84fb 0xde2129c25309cd 0x9ac13a838d036a 0x15c146407f80fe))) (q (q (w 0x6d61c583ba80af 0x75c21a858b0ad9 0xa3620685a284d7 0x2021ddc2c70521) (w 0xc0420441b7836e 0x1405080728603 0xaac12c40058292 0x14b410740218042)) (q (w 0xe1c1f640738942 0x29c0558200841f 0xe1c142820e84b3 0x474266420f809e) (w 0xaae19584b0850b 0x144c292853b09a1 0xc6e193831a899b 0x142093c095024d))))) (q (q (q (q (w 0x1c11840518172 0x2e6177836a800f 0x13ea088c0e10221 0x51412a436b8322) (w 0x138e0a985de84ab 0x2a0a1c14305d9 0xe641d4400b86b6 0x9ae0a5826a85db)) (q (w 0x12c21d4c13108bd 0xd8217ac20d05ea 0x102c30443618732 0x139e20785ac88bf) (w 0x9a166c2cd0651 0xa8407d81010342 0xe3429f40278546 0xb741a583668653))) (q (q (w 0x10de114843685bb 0x13ee07380b70119 0xd561aa81350ae5 0x1752295c3e30a01) (w 0xccc190453f8aea 0xeb400340e381c6 0x7a420683c70a6e 0xeb620685a08643)) (q (w 0x1420b9c38b02e5 0x2dc2cc4051827a 0x48c1b143c78626 0xf3a29bc2d70247) (w 0x12a4244835d07ea 0xdc21fac4a708ee 0xed42c44563854a 0x636110818c8adb)))) (q (q (q (w 0x2a0e4c3a50391 0xa22005c0bb046e 0xa5c0dc4047808e 0x97e1a8825e8373) (w 0x17ba0b9c3b902e5 0x442135c58b04d6 0x44621a81e1045e 0xcb21a8c35708ad)) (q (w 0xd4c0dc432d8656 0x115e04c85d2874b 0x49e1df8447024d 0x38a1dfc0990af5) (w 0x8240f940e38692 0x111e1f185228693 0xc2c13a80570025 0x26426d4057862a))) (q (q (w 0x13f22b9c4a10a72 0xc741b74447888e 0x2642d2431d86da 0x113e1d0844e8aeb) (w 0x2217ac2f50841 0xd1c202426984d2 0xd0c2a08494868f 0x108614e84428687)) (q (w 0x153a19bc33701f1 0xbd6195820d05ea 0x125618480bd0025 0x125624a80b70611) (w 0xd0a20fc031083d 0xc41474343824a 0x34310427784ee 0xcd42fa8333001b)))))))) (q (q (q (q (q (q (q (w 0x36008800c8667 0xeda008c6010971 0xc22024c049090a 0x8740c64309817e) (w 0x48e1698122831b 0x8dc1ac80bf0831 0xf8c27044858272 0xd6e1ad86028973)) (q (w 0x44a25cc4b909bd 0xf6a078c11501e2 0x122c27141158716 0x17441d980ee87b7) (w 0xba404540ef8662 0x42e08581b685d3 0x6de0bd8593050d 0xb820fbc15b03ed))) (q (q (w 0x53c26842d985b2 0xb6401981b885c3 0xce1a6836d0b72 0x166c2c885f706dd) (w 0x14420dcc3f10622 0x171402b436d8b52 0xd64186405784ea 0x122e13a8306861b)) (q (w 0xe7a26fc3e70a4d 0xd4c200439f8276 0x13861f184e88803 0x64426084750959) (w 0x6660ad81988323 0xd3427182a30a69 0x6360c685f0895b 0x145229ac1590aa1)))) (q (q (q (w 0x84c2804515873a 0xf7c28c4541899e 0x164e1ef84f68a33 0x2279c3e109e5) (w 0x16401340018056 0x109c2e0402780e2 0xb4430f402b8956 0x11ce23980ca8b43)) (q (w 0xcda2aec5390ab9 0xaa619c80210552 0x12e219bc00f05f5 0x14fc17d41fb83f6) (w 0xd161a282988673 0xbca05ac0b50a1d 0x176a14ac297052a 0x5400042978622))) (q (q (w 0x11e2000c2890502 0x1742f68371011e 0xd3c209401584ce 0x4e4242824f021e) (w 0x2bc0d2405d81be 0x24427840a98152 0x2be25d848e8123 0x1234054842702a9)) (q (w 0x26427583630022 0x2a615481008023 0x12e20aac2750c1d 0xf8c27a418b8316) (w 0xa261a685d6834b 0x1762154c3e30b25 0xbec278434f827e 0x123e29c847987c6))))) (q (q (q (q (w 0x2f605b80bd0a1d 0x12fa29fc3e309f9 0x14de27a84d30a6e 0x20202ac0550971) (w 0x7841b5808b0582 0x54602c8151031e 0x78619a82e50b5d 0x4a0c3c1870971)) (q (w 0xaf41ec42c18616 0x17841dc827d08ca 0x5ca13ec38b081a 0x100c28d82350642) (w 0x220b9c40d0772 0x188c045831f0546 0x91c124810101f2 0x8c4127400980d6))) (q (q (w 0xc4c1ed40f9881a 0x4a408c84c4848f 0x46414284c28233 0x135408e84ca8233) (w 0xfb424784a08253 0x13c41c082530132 0x12e2124c4ff0122 0x2ec30c4285872e)) (q (w 0xd601a810a857b 0x126a005c13f0015 0x102c12f410b828a 0xc7e1ab848a84bf) (w 0x12b2019c3110065 0xe6c24b43218626 0x15e18a8056866b 0x5421b5c399074d)))) (q (q (q (w 0x4e408841518006 0xe0611884048223 0xf4a135c14104d5 0x76c25c41418282) (w 0x7760ee84b883b7 0x12e20efc1df0971 0x7a425c41e783ce 0xe3e1c784b883d3)) (q (w 0x12e21c9c3930971 0x7ac25c4395872a 0x7560ea84b883d7 0x12e20e9c1d30971) (w 0x60c25c41818302 0x18e03184b88307 0x12e2032c0650971 0x16c25c405f80be))) (q (q (w 0x14e02984b880b7 0x12e20b7c16f0971 0x58425c417182e2 0x58e0b184b882c3) (w 0x12e20bfc17f0971 0x61425c41898312 0x55e0ba8156830b 0x7fa033c17500cd)) (q (w 0x5d40fe41ff82ea 0x17605f805c82eb 0x2fe18a8065051d 0x55a0fec1fb04a1) (w 0x83411241b18362 0x7ac0a6859c844b 0xba2128c06b029b 0xf04203428f83d6)))))) (q (q (q (q (q (w 0x17e428942e98476 0x6521cbc50d0a3e 0xd120eac1df03aa 0xb404341df8696) (w 0x324009402d8116 0xe3403f82bf083e 0x23203fc2750b0e 0x88c2a140c981ca)) (q (w 0x1fe185807e81cb 0x37c070807d0a1d 0x54203ec10f0226 0xe3c1bc406d80da) (w 0xa2e029828a82a3 0xef215fc1730a31 0xeaa185c39302de 0x8dc03643458716))) (q (q (w 0x3417983470702 0xc4c2718321092a 0x1b61a684dd048e 0xeb42c082db0019) (w 0xee422f839303d2 0xb6e1d783d6848f 0x163c2c881e10019 0xab400641e182a6)) (q (w 0xc441f8831d06de 0x15402f8012863b 0x17340d9808280ab 0x7740c581890346) (w 0x924263405f80c6 0x62627a84ef09fa 0xd020d1c25d0b91 0x113c17c4249858e)))) (q (q (q (w 0x32163c5750c22 0x6fc1fa42f980f6 0x16c00943218496 0x3d4145826b0683) (w 0x79c125814101ee 0x51c2ab40f58296 0x506165829081ef 0x32135c2d90afd)) (q (w 0x4f609e835506b6 0x3fc15b842107a1 0x140404882c681ff 0x131c145c4a10a72) (w 0x7bc17d42918bd6 0x26c2a08534858f 0x24403281fd0316 0x8f426384f50a7a))) (q (q (w 0x2b4062409b89ba 0x6ac15282f0818b 0x62e037808b0b9a 0x172c25082f50a01) (w 0x13bc27484fd09ea 0xde413d81ba8357 0x6aa0d9c1b306ee 0x741b841ab87c6)) (q (w 0xf3425f82c50742 0x33c0df8561079e 0xddc0c38185076a 0x20a00ec163071e) (w 0x3414a81810042 0x141b380dd055e 0x133c0a483330142 0x11dc00e85010a76))))) (q (q (q (q (w 0xf1c02a83ed094e 0x58c2cc80bb0366 0x25c189834d092a 0x761f182a9071e) (w 0x182c00e83e309dd 0xf8c306401d8356 0x7629f801d019f 0xfb41f1802b0a01)) (q (w 0xe74270801d019e 0x2fc13382c0803b 0xca40b88275072a 0x14ac07e81a48057) (w 0xae015860b017f 0xb8c18f85490019 0x9d41ca8065062a 0x7401584e080cb))) (q (q (w 0xe72015c39d0552 0xaa400e802b02aa 0x17b427d8012803b 0x171c0ac825d001a) (w 0x7ac0a281f105ee 0x12fc213854500c6 0x23c2e784b7096a 0xbd420e848307e6)) (q (w 0x13bc27a84cf0122 0x14ac1f1820d0a76 0xaa400e81b50076 0xe4427080bf0c16) (w 0xae1ce82a9003a 0x2fe205834d0b79 0xaa400e802b073a 0xc0418280da803b)))) (q (q (q (w 0x7ec12581830812 0x14c40d185468057 0x58402f85370906 0x7ec1958007046e) (w 0x17e154838f028e 0xdd40b7858b0055 0xfb2015c14706ee 0xac1e0858b0642)) (q (w 0x133c0a3838f00be 0x624168853b03f6 0x137427e84ef0c1a 0x1404195801d0552) (w 0x4a015c3e309ea 0x5423f84d300ba 0x56425f811f03ce 0x120c0fa83b706c6))) (q (q (w 0xf2c23e8539084e 0xa440b883ed08f2 0x18442a782050652 0xfe42f584c7099e) (w 0x741ca853b088e 0xf8c19582a900ca 0x13cc0d2802b0a56 0x25c006401587c6)) (q (w 0xae1dc840d0802 0x145c309809b04f9 0xe8426e85810056 0xe4c1dc840d07aa) (w 0xaa400a817303d2 0x1b200ac3e3003a 0x176207824700ca 0x40402d854d0145))))))) (q (q (q (q (q (q (w 0xb9c0378083001a 0x12c2df405f8666 0x85c0d9805f097e 0x1c11b847f03b6) (w 0x25c199840509ce 0xfb42558431071e 0x53c019860d09de 0x131c280853b099e)) (q (w 0x103c12383f90bd6 0x541ce805d069a 0x94c1f182a9003a 0x762378272802b) (w 0x4dc03781dd0115 0xae2c0802a8097 0x7a420683b90726 0x14c060803c80bb))) (q (q (w 0x177201ec27b02e2 0x74c0de4015802a 0xf040b7823b00f2 0x28e00781f28137) (w 0x3062808573098d 0x14b4274820d07e5 0x14041c183ed0942 0x341328536819f)) (q (w 0xb8c18f8495061a 0x5f2080c275062a 0xcdc2218043038a 0x13ac124833f08e2) (w 0x5dc0d6833482b3 0x4ca0b9c589056a 0x5640b981c5039e 0xb0c1f9820903de)))) (q (q (q (w 0xe8c2d084790392 0xfe408084ef05a2 0x14e4255843d06e6 0x12a424484a10a5a) (w 0xe0c1f684a708ee 0x140429d84f90186 0x13d404880cf047a 0x15a067c0150552)) (q (w 0x3427782c504c6 0xd5c1a985a106ba 0x140404880cf067a 0x12a424482a909ea) (w 0x15e00a838307da 0xb240218271050d 0x15e1f180568123 0x18142a9827b0025))) (q (q (w 0xe3414540cf801a 0xe0c1f684c70bd6 0xaa402b80150312 0x83c164810c80af) (w 0x13d2080c3830b4e 0x15e29f83e300ae 0x103c0a9803300d9 0x133c2d984be80db)) (q (w 0x118c122811702ea 0xfb429d84ab08c2 0x14ac10683130706 0x54e0aa84ee8267) (w 0xf8c27481330029 0xf8c24e84d28267 0xc4c24a806d0266 0x1322099c057069a))))) (q (q (q (q (w 0xacc19982970122 0x12f407f80a30ade 0x87c2f3811d0232 0x914275861b044e) (w 0x11b423b841b08c6 0x1cc23084270a5a 0x12ac25084a9094e 0x734081838307da)) (q (w 0x14b41b04073841a 0x8f41f680730942 0x541c18057069a 0xdea039c52b0266) (w 0x162c10a826d035e 0xc6c2c28101042e 0x2ac0828107097e 0x15dc2ea811b014e))) (q (q (w 0x133c207814f02a6 0x131c0ff85eb09d2 0x128429d84f909ba 0x12a423684ab0862) (w 0xaa400a838307da 0x1cc295813300ae 0x14a4263407387c6 0x8341f684ab084e)) (q (w 0x13a2051c0150706 0x140405184d30852 0xf8c039813300ae 0x10202bc39d0a7e) (w 0x1062598141064a 0x7202bc05704a5 0x17a415b83cd053a 0xae4234401d839a)))) (q (q (q (w 0x1ce02782c9050e 0x15e1f1805709e1 0xe3413b83c102ad 0x28e13185870652) (w 0x4c0b280590315 0x12142c58435032a 0x44c03b8079082e 0x16609f80bb046e)) (q (w 0xc9416683bb0499 0x83419584a2814f 0x164c1c884ee8157 0x15c05580ff870e) (w 0x13d41ce8501002a 0x13bc1c884f68157 0x2ae05582528203 0x40e2328567049d))) (q (q (w 0x30429681470552 0x86c26e83ed0942 0x103429d84cf0656 0x5407f805709d2) (w 0xaac25040ff80ae 0x3fe07f8252820b 0x3fa08cc28d0b25 0x3fe1ce85010156)) (q (w 0x3fc08ec2bf0a09 0x2ae1f180570156 0x86c205834d0809 0x2ac1f080570a2a) (w 0x3fe04780fa8157 0x1404099c20d04a5 0xfb42558461047e 0x16ac283413f8156)))))) (q (q (q (q (q (w 0x15a0a0c13f07be 0x13a208cc1410232 0x40c2c9413f827e 0x14b4244835f022e) (w 0x13741f684a10952 0xcac02b840d067a 0x140408c813f057e 0x8fa081c3e300ae)) (q (w 0xfb425584610266 0x59c16381768233 0x15c2998521020a 0x14e4255843d0656) (w 0x4ce00a83ed0942 0xaa2086c0430219 0x15c099840d0b7a 0x78c16d413384a6))) (q (q (w 0xd7416284e9000e 0xff419e805709ba 0xd4c1ab800d07fe 0x47419581330676) (w 0x2ac02b85010232 0xec0d840078206 0xf8c003403b8a42 0xaa2003c3e10a2a)) (q (w 0xf8402b8515017e 0x40402b4007800e 0x1c055c38706fa 0x52003c4f3002a) (w 0xf8c00340ab8156 0x4140a3855a800f 0x133c274840d0182 0x30600381bf00ae)))) (q (q (q (w 0xfba080c20907e5 0x14b414f84ed06d6 0x71c1f684a10656 0xec06041038382) (w 0x14ac081853b07da 0xaa41e48015000e 0x6941f1825300ae 0x1e1f184f30156)) (q (w 0xf8402b80bf0a29 0xf8c27882a9000e 0x117c1a2800c800f 0xd0200ac3b90816) (w 0x52c153405380a6 0x20e0ee808280af 0x222055c071051d 0x22609b85c705f2))) (q (q (w 0x171c04482df0019 0x7ec125408983d6 0x43414340c1828e 0x8e403e41038502) (w 0x41626e806b00de 0x144a086c22309fd 0xd0a08cc5250656 0xba208ec1cd05a2)) (q (w 0x83421b413386b2 0x8e403c80f0827f 0x4dc20b80fb032a 0xe7c006407989ba) (w 0x3c609d825f0816 0x1cc1cb81990039 0x50c288804f070a 0x143428f812d0982))))) (q (q (q (q (w 0x10e4193820d06e6 0x12dc225847708d6 0x15f4110821d084e 0x14942e0854b08b6) (w 0x3c430b84ff0a46 0x132c289832301c6 0x149c08c851b069a 0x1564158401d8922)) (q (w 0x1ce00684d904d2 0x5841d882fd06e1 0x11ec25b807300f2 0x1c42e0844d084e) (w 0xe3c2f98097001a 0x8f430b842d0982 0x9ac288820d0132 0x3c429285230276))) (q (q (w 0x74265834d01c6 0x124429385130646 0x13fa006c1190a36 0x4a4292820d01ca) (w 0x144c04c800d09aa 0x63c07d400d8996 0xb404380d30102 0x4fa00ec0710b8e)) (q (w 0x8f40df81e501fe 0xb400e85ba80e7 0x135411e807100e6 0xc4033401d8a4a) (w 0x35c28e85870716 0xfec04783e5076a 0x130409081cb0a86 0xb9411480bd003a)))) (q (q (q (w 0xd340ef8527000a 0x127426a833d0696 0xc4c0a48525041a 0xda420585d6803b) (w 0xc4c0a4801d005b 0xc603180aa803b 0x52418982890059 0xc8c08c851b001a)) (q (w 0x464144851a805b 0x135c0ba85b080cf 0xd9c2f98039092a 0x3aa038c3130292) (w 0x1254030801b052a 0x5d4249808f01ba 0x1304122845b0a96 0xf1c292820d00e2))) (q (q (w 0x135411e84910a4e 0x19c1b3802d093a 0x146c00683130292 0x20a00dc3230232) (w 0x1ac0c982190102 0xe4074849504aa 0xd9c16e85f30b86 0xf1c02a83130292)) (q (w 0xe3c04b82f28073 0x141f4851d02aa 0x394047802f0a1e 0x83401c84c10242) (w 0x124429383c70a4a 0x19c1b3801b09fe 0x52424e84d5005a 0x8f4191800d0626))))))))) (q (q (q (q (q (q (q (w 0x144a006c1190a36 0x134400dc5250662 0x7da006c00d005b 0x46428d402f8422) (w 0x11e130804680c3 0x17c17982a10ac5 0x76c10b81610366 0x25c2028231046e)) (q (w 0xcc1a685ff071e 0x137427f840f029e 0x175c1a6802d09ce 0x184006850b0646) (w 0x46c23983ce80bf 0x19e02781cf05aa 0x1ce21c846b036d 0x46c1da80cb085e))) (q (q (w 0x13c0e782d500ce 0x11d42c64067870a 0x100407483c103fe 0x103c26085f30b86) (w 0x19c26e834d09ce 0x26430b842909aa 0x53c01985110a26 0x17c2eb840f005a)) (q (w 0x142c26583230a46 0x185a019c061001a 0x18420885d7048e 0x17e019800d0a16) (w 0x144c1b7833105c1 0x1494191831105d6 0x7fc0ec40678822 0x964022407989ba)))) (q (q (q (w 0x1794221816b0386 0xd24023828704de 0x10bc2a5846b005e 0x135408d836d0856) (w 0x2e416284c100f2 0x143428f832309ca 0xc9c2658099009e 0x10440168513065e)) (q (w 0x144402f837f0a4a 0x34285803300ce 0xd3430a402d80c2 0xb6030851d005a) (w 0xb40da80150bad 0x78200ac0610066 0x137a016c3130822 0x134427f802d00da))) (q (q (w 0x142c00a80610036 0xc641e2400d801a 0x67400c80ed00d2 0x15441d982cf05ae) (w 0x174419680ef0b2e 0x3429282130a26 0x4ac291850d0a3e 0x132c26880950a36)) (q (w 0x1ac02d8622802b 0x4e403d811309b2 0x3842fd401983ce 0x6400f805b00ae) (w 0x8bc0f381390406 0x5c008401b89ba 0xc3a008c2d10abe 0x2642bc835904ea))))) (q (q (q (q (w 0x264008851108b2 0x132c291800d0a26 0xa8c00d40118a4e 0x79c18b82f10316) (w 0xe542a38424802f 0x240128023002e 0x162c03584050116 0x3d400c80990026)) (q (w 0x79c01e809b00a6 0x144c1ac8237090a 0x47c09784d50982 0x149c2ff8011022e) (w 0x54265800d07ce 0x13fc26e851b0a4a 0x4602e85d68013 0x149c1f4805d0a39))) (q (q (w 0x2627f800907ce 0x1492009c25b09bd 0x5e289801581fa 0x146c26580090a16) (w 0x660ff815e8013 0x6e21584830081 0x7e289853b0a49 0x17542b580a506b9)) (q (w 0xb4421584670906 0x26428883170846 0x132c2898009001a 0x137400c40238a36) (w 0x135408f83f68033 0x130429384130032 0x3428980990092 0x7c268851b0a46)))) (q (q (q (w 0x6626580090a16 0x1dc1e181570651 0x16d40eb8111094a 0x8dc0a581ff0496) (w 0x6a012c4dd06b2 0x9426a811f0aba 0x149422b82050046 0x130400f84d10032)) (q (w 0x142c28980990092 0x132c286851f001a 0x2629180090a36 0x146c00480170995) (w 0x5e006854e8013 0x4e27f80130a15 0x2200cc2070889 0x31427f40098026))) (q (q (w 0x3400484d5077e 0x5426585130a36 0x2628d84cb0a26 0x84c2658095002d) (w 0x16fa009c4d10a4a 0x33a00ac4c10c0e 0x166c04083a50006 0x188c2f982e7006a)) (q (w 0x31c01f808b0322 0x46c260806f0af6 0x76c26a80ad0902 0x10141188235046e) (w 0x175c1a6840f09fe 0x132c00685130132 0x242858013029e 0x2b419c400389ba)))))) (q (q (q (q (q (w 0x5e265809909fe 0x1244293842909aa 0x144c2888009001a 0x652001c50b0006) (w 0x13742c5401b89ba 0x8e26e859e803f 0x762012c4dd08c9 0x137407c402f89ba)) (q (w 0xd626e807c8067 0x16201ec4dd03a9 0x1594265404189ba 0x103c26f40458a4a) (w 0x114268814f0372 0xc004851309fe 0xfc0a640038a16 0x54056806f018e))) (q (q (w 0x96c01983bf09aa 0x153c10283e70a4e 0x4c0a785130132 0x7a40048525001a) (w 0x13fc265850b0006 0x144c0cd8524802b 0xc740a784d10742 0x10440f482850b6e)) (q (w 0x142c001801505d6 0x45428e40158012 0xf941d082ef03da 0x1344093819b0982) (w 0x1354214802f0a4e 0x340ff8513002e 0x142c00184110a4a 0x132c00a804f0012)))) (q (q (q (w 0x53c0dc40158a22 0xc20880150026 0x144a001c0090a16 0xc00685250892) (w 0xc5403f40038996 0x28c14c40098006 0x26004831f05c6 0x4e00180650bad)) (q (w 0x5613a82bb0bad 0x36c06c809f00a9 0x2f402a80f6802f 0x13340a38017016e) (w 0x4c429740178006 0x42c287402f85a6 0x116c00c403380a2 0x6610681250962))) (q (q (w 0x149406b808f0839 0xd641848055008b 0xc00681350176 0x12bc00b4047899a) (w 0x5e28580030186 0x12605980b10401 0x524189800d0089 0x94405e8003099a)) (q (w 0x89409084c100c6 0x149400b84ff001a 0x149c26680030626 0xd40ed80c0808b) (w 0x1541a780a101e6 0xd6411b8485021e 0xd600184cd028e 0x13e13d817102a1))))) (q (q (q (q (w 0x14614c80e70119 0x5fc00d81a906e1 0x6a029c38f02de 0xddc1e0801f00ea) (w 0x6a029c38f00a6 0x5fc0b083770782 0x14402982ad06e2 0x120c0d1838f012e)) (q (w 0x18c06484c10246 0x13c26b80d500aa 0x185c006803509aa 0x142c0a380c3095e) (w 0x14442eb85250a26 0xd628d8003099a 0xf04010801f0151 0xe3c0b18375055e))) (q (q (w 0x33406880bd0606 0x5c0a385d7006a 0x185c26680030a16 0xc0a285fc802f) (w 0x1354086800d099a 0x7e2668003026a 0xbc401382a30169 0x774082804b0b9a)) (q (w 0x634219402189ae 0x83409881d10b06 0x13040318020804f 0x65c20e809d004e) (w 0x4cc1ac802309fe 0x175c266851f001a 0x5c11e8415003e 0xc2898525009e)))) (q (q (q (w 0x7e30b851b0a46 0x7c26a81250a5d 0xb440068525041a 0x146c00b85110a46) (w 0x11841208524803f 0x4941118363091a 0x7c05d84d509fe 0x3429182d1002e)) (q (w 0x5e28d85110006 0x4630b80110a15 0x2ba00fc20d005d 0xa0414183890052) (w 0x68c228846703f2 0xdc4136816704ba 0x69c0d082c50a42 0x2241b2804b0aa6))) (q (q (w 0x41409e821b00c6 0x23c00f84c10062 0xf400d8525083a 0x175c1ac84170616) (w 0x1334286800d026a 0x441c983c906e6 0x5c27f85110a36 0x6e00185130c2e)) (q (w 0x149417a845b0481 0x6c26a81250446 0x13fc28d80110a26 0x88c2aa401b802e) (w 0x149426a820d024a 0x6c2eb8047003f 0x13fc28d8011001a 0x2ec00f401b802e))))))) (q (q (q (q (q (w 0x5c27f80110036 0x4628d8003001a 0x14b408083a30885 0x15a42ca8588802f) (w 0x10ec21e846d093e 0x24c26d401b839e 0x14e429681010a12 0x12642b681b6803f)) (q (w 0x7c1c282d108ce 0x5ec0be815b02ba 0xdc02681cf0036 0x44c27f80410982) (w 0xd6400582370a4a 0x147c286800d0176 0x148c1c2851b0c2e 0x144c266850b028e))) (q (q (w 0x144400885d70006 0x71413f80008017 0xcfc22182930206 0x11ac24485a10492) (w 0xb4422984550872 0x41c1b14001870a 0x5dc21d84890b42 0x1241f985e303de)) (q (w 0x24c284800103f2 0x4041d18423013a 0xe14168852d033e 0x1094104856e8003) (w 0x95c081401b8a9e 0x5b400d80930976 0xcfc08381f902d2 0x120c2d0824906c6)))) (q (q (q (w 0xe14168845108ce 0x143400682ff0002 0x144430b83730a3e 0x149400885130a36) (w 0x168419f80168003 0x10ec23684890122 0x10c1f981ef02f2 0x274049800f0a12)) (q (w 0x14b40cf844105f6 0xd8a007c3850a72 0x3c24185a10212 0x34000822b045a) (w 0xb44008851f0a1a 0x149428985110a36 0x148c00584d509fe 0x121c1da80728003))) (q (q (w 0x13409885cf087e 0x2e0e6838505a2 0x86c143845d0af9 0x37c15e810f04da) (w 0x3540198359007e 0xb441f381750a4e 0x133409a823d070a 0x23c27f80030176)) (q (w 0x2c2608525083a 0x3430b851b0a46 0xbb414d83508017 0x89c106820b080e) (w 0x90c231821b043e 0x149c24683b508c2 0x4741b1843f0ae2 0x3400584d5024a))))) (q (q (q (q (w 0x146c11e838505a2 0x14440008523039a 0x96c2eb40018022 0xec20c400b8002) (w 0x5d4293803306b2 0x133409a861707ce 0x130427f80030176 0x83420e83a9011e)) (q (w 0x34005850b0a4a 0x4008851b0a22 0x10341dc802a8017 0xf9c293838b004a) (w 0x428584ff0c2e 0xbd424180a68003 0x147c28685250032 0x3428981250a22))) (q (q (w 0x2c26a80110a36 0xe404240018002 0x25c24a859b000a 0xe3c1f38527069a) (w 0x8f4189849d09fe 0xc26681490c2e 0x3e24e80028017 0x8a41f982330af9)) (q (w 0x1b42eb4011841a 0x5e00180010a16 0x5a00cc29506cd 0xc1a005c0010016) (w 0x6e1a6831304f2 0x166c14c80710031 0xd3424a80050036 0x2c29280110a4e)))) (q (q (w 0x5c11e800f09aa 0xc4c30b800d0a46 0xc26680010292 0x185c05f8044800b) (w 0x4002800f09aa 0x9e41a583068017 0x142c005801d0b36 0x41898005005a)) (q (w 0x630b84cd0006 0x22002c6170026 0x413a8003062a 0x400a80050c2e) (w 0xf8c000c3eb0c2e 0x161ee80008007 0xe00280030a05 0x94c00180070001)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2561011 : (runProg 5 (evenMask 217) (s2561011,get4 s2561011 0) p2561011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h59 h64 h91 h114 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2561011 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1475 85),(R (R Z3258 u123 123) u125 125),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z352 u69 69),(R Z1839 u44 44),Z3756,(R Z352 u69 69)⟩,⟨Z723,Z2201,(R (R Z4063 u91 91) u126 126),Z723⟩,⟨Z1020,Z2664,Z1020,Z1020⟩⟩,⟨⟨(R u65 Z68 65),Z1558,Z3328,(R u65 Z68 65)⟩,⟨Z496,(R u101 Z1932 101),Z3859,Z496⟩,⟨Z785,(R (R Z2325 u105 105) u125 125),(R Z4157 u124 124),Z785⟩,⟨(R u85 Z1107 85),Z2753,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z149,(R (R Z1629 u28 28) u64 64),Z3521,Z149⟩,⟨Z556,(R u101 Z1988 101),(R Z3915 u124 124),Z556⟩,⟨Z811,Z2391,Z811,Z811⟩,⟨Z1187,Z2850,Z1187,Z1187⟩⟩,⟨⟨Z182,Z1727,Z3619,Z182⟩,⟨Z647,Z2048,(R Z4031 u124 124),Z647⟩,⟨(R u114 Z922 114),(R (R Z2460 u44 44) u64 64),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1222,(R u59 (R u57 Z3002 57) 59),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1507,(R (R Z3263 u123 123) u125 125),(R u65 Z23 65)⟩,⟨Z404,(R Z1844 u44 44),Z3762,Z404⟩,⟨Z734,(R (R Z2219 u105 105) u123 123),Z4073,Z734⟩,⟨Z1040,(R Z2669 u50 50),Z1040,Z1040⟩⟩,⟨⟨(R u1 Z90 1),Z1563,Z3380,(R u1 Z90 1)⟩,⟨Z515,(R u101 Z1936 101),Z3863,Z515⟩,⟨Z789,Z2340,Z789,Z789⟩,⟨(R u85 Z1112 85),(R Z2778 u50 50),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z158,Z1650,Z3566,Z158⟩,⟨(R (R Z590 u28 28) u44 44),Z2017,Z3928,(R (R Z590 u28 28) u44 44)⟩,⟨Z816,Z2412,Z816,Z816⟩,⟨Z1195,Z2859,Z1195,Z1195⟩⟩,⟨⟨(R Z270 u5 5),(R u114 Z1757 114),Z3654,(R Z270 u5 5)⟩,⟨Z654,Z2053,(R Z4050 u91 91),Z654⟩,⟨Z941,Z2484,Z941,Z941⟩,⟨Z1226,(R u59 (R u57 Z3014 57) 59),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1518,Z3310,(R u65 Z32 65)⟩,⟨Z463,Z1869,Z3810,Z463⟩,⟨Z774,Z2254,(R Z4111 u124 124),Z774⟩,⟨(R u85 Z1062 85),Z2679,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1583,Z3439,(R u65 Z117 65)⟩,⟨Z524,Z1957,Z3874,Z524⟩,⟨Z797,Z2348,Z797,Z797⟩,⟨(R u85 Z1166 85),(R u114 Z2798 114),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z172,Z1657,Z3574,Z172⟩,⟨Z600,Z2028,(R Z3958 u124 124),Z600⟩,⟨Z820,Z2416,Z820,Z820⟩,⟨Z1202,(R Z2885 u64 64),Z1202,Z1202⟩⟩,⟨⟨Z288,Z1772,Z3665,Z288⟩,⟨Z698,Z2058,(R (R Z4054 u91 91) u106 106),Z698⟩,⟨Z972,(R u114 (R Z2590 u113 113) 114),Z972,Z972⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1548 u90 90) u126 126),Z3318,(R u1 Z41 1)⟩,⟨Z475,(R u101 (R Z1904 u69 69) 101),Z3827,Z475⟩,⟨Z780,(R u37 Z2291 37),Z4134,Z780⟩,⟨(R u21 Z1080 21),(R u37 (R u21 Z2710 21) 37),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1595,Z3512,(R u65 Z129 65)⟩,⟨Z543,(R u37 Z1970 37),Z3880,Z543⟩,⟨Z806,(R (R Z2378 u106 106) u126 126),Z806,Z806⟩,⟨(R u85 Z1170 85),Z2837,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z178,(R u101 (R u65 Z1692 65) 101),Z3614,Z178⟩,⟨Z614,Z2042,(R Z3986 u91 91),Z614⟩,⟨Z883,Z2427,Z883,Z883⟩,⟨Z1217,Z2910,Z1217,Z1217⟩⟩,⟨⟨Z334,Z1808,Z3710,Z334⟩,⟨Z718,(R (R Z2139 u41 41) u44 44),(R Z4059 u91 91),Z718⟩,⟨(R Z1013 u28 28),(R (R Z2644 u113 113) u123 123),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1362 u25 25) u28 28),Z3211,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),(R (R Z3259 u123 123) u125 125),(R u65 Z19 65)⟩,⟨Z400,(R Z1840 u44 44),Z3759,Z400⟩,⟨Z724,Z2205,(R Z4064 u91 91),Z724⟩,⟨Z1021,Z2665,Z1021,Z1021⟩⟩,⟨⟨(R u65 Z69 65),Z1559,Z3331,(R u65 Z69 65)⟩,⟨(R (R Z509 u90 90) u106 106),(R u101 Z1933 101),Z3860,(R (R Z509 u90 90) u106 106)⟩,⟨Z786,Z2329,(R Z4162 u124 124),Z786⟩,⟨(R u85 Z1108 85),Z2767,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z151,(R (R Z1631 u28 28) u64 64),Z3524,Z151⟩,⟨Z565,(R u101 Z2000 101),Z3918,Z565⟩,⟨Z812,Z2392,Z812,Z812⟩,⟨Z1188,Z2853,Z1188,Z1188⟩⟩,⟨⟨Z184,(R u114 Z1750 114),Z3620,Z184⟩,⟨Z648,Z2050,(R (R Z4034 u90 90) u91 91),Z648⟩,⟨(R u114 Z925 114),(R (R Z2461 u44 44) u64 64),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1223,(R u59 (R u57 Z3003 57) 59),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1511,Z3298,(R u65 Z26 65)⟩,⟨Z405,Z1865,Z3763,Z405⟩,⟨Z767,(R (R Z2220 u105 105) u123 123),(R Z4076 u124 124),Z767⟩,⟨Z1041,(R u114 Z2674 114),Z1041,Z1041⟩⟩,⟨⟨(R u1 Z92 1),Z1565,Z3433,(R u1 Z92 1)⟩,⟨Z517,(R u101 Z1938 101),Z3864,Z517⟩,⟨Z790,Z2341,Z790,Z790⟩,⟨Z1128,(R u114 Z2791 114),Z1128,Z1128⟩⟩,⟨⟨Z159,Z1653,Z3568,Z159⟩,⟨(R (R Z591 u28 28) u44 44),Z2019,(R Z3937 u124 124),(R (R Z591 u28 28) u44 44)⟩,⟨Z817,Z2413,Z817,Z817⟩,⟨Z1199,Z2871,Z1199,Z1199⟩⟩,⟨⟨Z284,(R Z1760 u106 106),Z3656,Z284⟩,⟨(R Z670 u69 69),Z2054,(R Z4051 u91 91),(R Z670 u69 69)⟩,⟨Z943,Z2485,Z943,Z943⟩,⟨Z1227,(R u59 (R u57 Z3015 57) 59),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1519,(R (R Z3311 u124 124) u126 126),(R (R u65 Z34 65) u69 69)⟩,⟨Z469,(R u37 (R Z1888 u5 5) 37),Z3817,Z469⟩,⟨Z775,Z2256,(R (R Z4121 u106 106) u124 124),Z775⟩,⟨(R u85 Z1066 85),Z2680,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1587,Z3458,(R u65 Z118 65)⟩,⟨Z529,Z1958,Z3875,Z529⟩,⟨Z798,Z2359,Z798,Z798⟩,⟨(R u85 Z1167 85),(R Z2803 u126 126),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z173,Z1658,Z3577,Z173⟩,⟨Z605,Z2029,(R Z3965 u91 91),Z605⟩,⟨Z822,Z2420,Z822,Z822⟩,⟨Z1214,Z2906,Z1214,Z1214⟩⟩,⟨⟨Z291,Z1791,Z3668,Z291⟩,⟨Z703,Z2060,(R Z4055 u91 91),Z703⟩,⟨(R Z983 u91 91),Z2594,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1553,Z3321,(R u65 Z62 65)⟩,⟨Z478,Z1905,Z3829,Z478⟩,⟨Z782,(R (R Z2299 u41 41) u61 61),(R Z4138 u124 124),Z782⟩,⟨(R u21 Z1081 21),(R u37 (R u21 Z2716 21) 37),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1599,Z3514,(R u65 Z130 65)⟩,⟨Z545,(R u37 Z1972 37),Z3881,Z545⟩,⟨Z807,(R (R Z2381 u106 106) u126 126),Z807,Z807⟩,⟨(R u85 Z1171 85),Z2838,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z179,(R u101 (R u65 Z1698 65) 101),Z3615,Z179⟩,⟨Z616,Z2045,(R Z4011 u124 124),Z616⟩,⟨Z894,Z2428,Z894,Z894⟩,⟨Z1219,Z2911,Z1219,Z1219⟩⟩,⟨⟨Z335,Z1811,Z3713,Z335⟩,⟨Z719,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z4060 u91 91),Z719⟩,⟨(R Z1014 u28 28),(R (R Z2646 u113 113) u123 123),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1437,(R (R Z3235 u61 61) u64 64),Z1437,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1500,(R (R Z3260 u123 123) u125 125),(R u65 Z21 65)⟩,⟨Z401,(R Z1842 u44 44),Z3760,Z401⟩,⟨Z725,Z2214,Z4070,Z725⟩,⟨Z1038,Z2666,Z1038,Z1038⟩⟩,⟨⟨(R u65 Z70 65),Z1560,Z3333,(R u65 Z70 65)⟩,⟨Z512,(R u101 Z1934 101),Z3861,Z512⟩,⟨Z787,Z2330,(R (R Z4165 u124 124) u126 126),Z787⟩,⟨(R u85 Z1110 85),Z2768,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z155,(R (R Z1632 u28 28) u64 64),Z3525,Z155⟩,⟨(R (R Z588 u28 28) u44 44),Z2011,Z3919,(R (R Z588 u28 28) u44 44)⟩,⟨Z814,Z2409,Z814,Z814⟩,⟨Z1189,Z2855,Z1189,Z1189⟩⟩,⟨⟨Z187,Z1751,Z3651,Z187⟩,⟨Z650,Z2051,(R Z4044 u90 90),Z650⟩,⟨(R u114 Z928 114),Z2472,(R u114 Z928 114),(R u114 Z928 114)⟩,⟨Z1224,(R u59 (R u57 Z3010 57) 59),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1513,Z3299,(R u65 Z27 65)⟩,⟨(R (R Z455 u89 89) u105 105),Z1866,Z3764,(R (R Z455 u89 89) u105 105)⟩,⟨Z772,(R Z2221 u123 123),(R Z4097 u124 124),Z772⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u114 Z2676 114),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1570,Z3434,(R u65 Z115 65)⟩,⟨Z518,(R u101 Z1939 101),Z3866,Z518⟩,⟨Z794,Z2342,Z794,Z794⟩,⟨(R u21 Z1142 21),(R u114 Z2792 114),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z160,Z1655,Z3569,Z160⟩,⟨Z595,Z2022,Z3940,Z595⟩,⟨Z818,Z2414,Z818,Z818⟩,⟨Z1200,(R Z2881 u64 64),Z1200,Z1200⟩⟩,⟨⟨Z285,Z1765,Z3658,Z285⟩,⟨Z694,Z2055,(R Z4052 u91 91),Z694⟩,⟨Z944,Z2486,Z944,Z944⟩,⟨Z1228,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1529,(R (R Z3316 u124 124) u126 126),(R u1 Z37 1)⟩,⟨Z471,(R u101 Z1891 101),Z3820,Z471⟩,⟨Z776,Z2258,(R Z4130 u124 124),Z776⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2683,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1588,Z3473,(R u65 Z125 65)⟩,⟨Z539,(R u37 Z1960 37),Z3876,Z539⟩,⟨Z804,Z2370,Z804,Z804⟩,⟨(R u85 Z1168 85),Z2806,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z175,(R u37 (R u1 Z1666 1) 37),Z3578,Z175⟩,⟨Z612,Z2030,(R Z3978 u124 124),Z612⟩,⟨(R u21 (R u1 Z836 1) 21),Z2424,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1215,Z2907,Z1215,Z1215⟩⟩,⟨⟨Z293,Z1799,Z3670,Z293⟩,⟨Z705,Z2135,(R Z4056 u91 91),Z705⟩,⟨Z989,(R (R Z2641 u113 113) u123 123),Z989,Z989⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z3183 u58 58) u61 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1554,Z3322,(R u65 Z65 65)⟩,⟨Z479,(R u37 Z1908 37),Z3830,Z479⟩,⟨Z783,(R u101 Z2304 101),(R Z4151 u124 124),Z783⟩,⟨(R u21 Z1082 21),(R u101 (R u85 Z2736 85) 101),(R u21 Z1082 21),(R u21 Z1082 21)⟩⟩,⟨⟨Z139,Z1606,Z3515,Z139⟩,⟨Z547,(R u101 Z1985 101),Z3895,Z547⟩,⟨Z808,Z2382,Z808,Z808⟩,⟨Z1180,Z2839,Z1180,Z1180⟩⟩,⟨⟨Z180,Z1712,Z3616,Z180⟩,⟨Z617,Z2046,(R Z4012 u124 124),Z617⟩,⟨Z897,(R (R Z2456 u44 44) u64 64),Z897,Z897⟩,⟨Z1220,(R u59 (R u57 Z3000 57) 59),Z1220,Z1220⟩⟩,⟨⟨Z343,Z1813,Z3715,Z343⟩,⟨Z720,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z4061 u91 91),Z720⟩,⟨(R Z1015 u28 28),Z2656,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u124 124),Z3247,(R (R (R Z1442 u90 90) u91 91) u124 124),(R (R (R Z1442 u90 90) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1504,(R Z3262 u123 123),(R u65 Z22 65)⟩,⟨Z403,(R Z1843 u44 44),Z3761,Z403⟩,⟨Z731,(R (R Z2217 u105 105) u123 123),Z4072,Z731⟩,⟨Z1039,Z2667,Z1039,Z1039⟩⟩,⟨⟨Z87,Z1561,Z3339,Z87⟩,⟨Z513,(R u101 Z1935 101),Z3862,Z513⟩,⟨Z788,Z2335,(R Z4166 u124 124),Z788⟩,⟨(R u85 Z1111 85),(R Z2776 u50 50),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z156,Z1645,Z3564,Z156⟩,⟨(R (R Z589 u28 28) u44 44),Z2016,(R Z3924 u91 91),(R (R Z589 u28 28) u44 44)⟩,⟨Z815,Z2411,Z815,Z815⟩,⟨Z1193,Z2856,Z1193,Z1193⟩⟩,⟨⟨Z190,(R u114 Z1754 114),Z3653,Z190⟩,⟨Z651,Z2052,(R (R Z4047 u90 90) u124 124),Z651⟩,⟨Z936,Z2483,Z936,Z936⟩,⟨Z1225,(R u59 (R u57 Z3012 57) 59),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1515,Z3300,(R u65 Z31 65)⟩,⟨Z459,Z1868,Z3800,Z459⟩,⟨Z773,(R (R Z2222 u105 105) u123 123),(R Z4098 u124 124),Z773⟩,⟨(R u85 Z1060 85),(R u114 Z2677 114),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1582,Z3436,(R u65 Z116 65)⟩,⟨Z520,(R u101 Z1941 101),Z3868,Z520⟩,⟨Z795,Z2346,Z795,Z795⟩,⟨(R u85 Z1156 85),Z2795,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z161,Z1656,Z3570,Z161⟩,⟨Z597,Z2025,(R Z3945 u91 91),Z597⟩,⟨Z819,Z2415,Z819,Z819⟩,⟨Z1201,(R Z2884 u64 64),Z1201,Z1201⟩⟩,⟨⟨Z287,Z1771,Z3663,Z287⟩,⟨Z697,Z2057,(R Z4053 u91 91),Z697⟩,⟨Z969,Z2487,Z969,Z969⟩,⟨Z1305,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1540,Z3317,(R u1 Z39 1)⟩,⟨Z474,(R u101 Z1895 101),Z3825,Z474⟩,⟨Z777,(R (R Z2275 u106 106) u124 124),(R Z4131 u126 126),Z777⟩,⟨Z1076,Z2692,Z1076,Z1076⟩⟩,⟨⟨(R u65 Z126 65),Z1589,Z3488,(R u65 Z126 65)⟩,⟨Z542,(R u37 Z1961 37),Z3879,Z542⟩,⟨Z805,(R (R Z2376 u106 106) u126 126),Z805,Z805⟩,⟨(R u85 Z1169 85),Z2832,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z176,(R u37 (R u1 Z1672 1) 37),Z3613,Z176⟩,⟨Z613,Z2031,(R Z3985 u91 91),Z613⟩,⟨(R u85 (R u65 Z868 65) 85),Z2425,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1216,Z2909,Z1216,Z1216⟩⟩,⟨⟨Z331,Z1801,Z3708,Z331⟩,⟨Z707,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z4058 u91 91),Z707⟩,⟨(R Z1011 u28 28),(R (R Z2642 u113 113) u123 123),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z3184 u58 58) u64 64),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1556,Z3327,(R u65 Z66 65)⟩,⟨Z486,(R u37 Z1911 37),Z3832,Z486⟩,⟨Z784,(R u101 Z2311 101),(R Z4156 u124 124),Z784⟩,⟨(R u21 Z1083 21),(R u101 (R u85 Z2742 85) 101),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R (R Z1628 u28 28) u64 64),Z3517,Z141⟩,⟨Z551,(R u101 Z1987 101),(R Z3902 u91 91),Z551⟩,⟨Z809,Z2386,Z809,Z809⟩,⟨Z1182,Z2849,Z1182,Z1182⟩⟩,⟨⟨Z181,Z1723,Z3618,Z181⟩,⟨Z645,Z2047,(R Z4018 u91 91),Z645⟩,⟨(R Z906 u50 50),(R (R Z2458 u44 44) u64 64),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1221,(R u59 (R u57 Z3001 57) 59),Z1221,Z1221⟩⟩,⟨⟨(R Z349 u69 69),Z1822,Z3735,(R Z349 u69 69)⟩,⟨Z721,Z2170,(R (R Z4062 u91 91) u124 124),Z721⟩,⟨Z1018,Z2657,Z1018,Z1018⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3257,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2561011 ok2561011)
