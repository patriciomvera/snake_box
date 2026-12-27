import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521223381137) (lf 46734143692805) (lf 13208364209916567142438)) (node (node (lf 7379382255801213173892) (lf 109961632350236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 14027432077) (lf 139104127590573)) (node (node (lf 1237015) (lf 17047027838) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 119311441649815) (lf 696373)) (node (node (lf 981886983818403986) (lf 1925204) (lf 981886983818403986) (lf 981886983818403986)) (lf 7084401006900703232156) (lf 69825364418591) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 1368227) (lf 98530627489893313900199942) (lf 66527500755017)) (node (node (lf 96217938927759) (lf 10603888670) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 16040730831) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 123709622395033) (lf 68726792364093)) (node (node (lf 8117414157133615939724) (lf 15033262176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672799) (lf 140202699579599) (lf 3244349))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (lf 56628540137479) (lf 57729259970569) (lf 132506789388489)) (node (node (lf 7674638256168252833928) (lf 1597603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11216124826914795126800) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 12819341499) (lf 1810525) (lf 140204511707326)) (node (node (lf 8191210140627843072142) (lf 138553901154406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200551833759) (lf 123710025212121) (lf 3490121))) (node (node (node (lf 9739988966106397196292) (lf 117657945423896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128104447385737) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 29139004497941) (lf 12080971828) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607889) (lf 8265082710607389065360) (lf 2056419)) (node (node (lf 972861642219094152) (lf 17047249022) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187765) (lf 1008927827197264028) (lf 3383707)) (node (lf 53328528777233) (lf 869299194305052832) (lf 130307497681061) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 112713432342661) (lf 128108608413863)) (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 15906611405) (lf 1957999)) (node (node (lf 17044108140551) (lf 12080283700) (lf 17044108140551) (lf 17044108140551)) (lf 34638307581975) (lf 999917878962176198) (lf 16712007896)) (node (node (lf 51131384569877) (lf 17046683732) (lf 51131384569877) (lf 51131384569877)) (lf 9298023808193998979228) (lf 123710025195735) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 127008023060679) (lf 66528037642313)) (node (node (lf 927837190414786694) (lf 126454441230366) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 16040845519) (lf 131407143362735)) (node (node (lf 118209782161559) (lf 12214689846) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 1008925627905540248) (lf 139105000063196)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117051) (lf 9371954918371161194702) (lf 3408193))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 127005338443943) (lf 114912455614661) (lf 128108474212521)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 10330428900450345598996) (lf 688195) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819325107) (lf 68725987057749) (lf 3162371)) (node (node (lf 18144022470673) (lf 16644923512) (lf 18144022470673) (lf 18144022470673)) (lf 9371810785588751483038) (lf 123709890961617) (lf 3293515))) (node (node (node (lf 110510650499207) (lf 10201423896) (lf 110510650499207) (lf 110510650499207)) (lf 8560081976655523119240) (lf 1695939) (lf 68727060930661)) (node (node (lf 46732801187861) (lf 1597608) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 14430134419) (lf 1859763)) (node (node (lf 32437673631771) (lf 125357748158536) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 1826911) (lf 3326223)) (node (lf 53330676293657) (lf 106115624206496) (lf 1062977070778040516) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 1026932878448541828) (lf 1071984270166769830)) (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 1695823) (lf 69826572574799)) (node (node (lf 47832447000599) (lf 126455917625396) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 999917328870719638) (lf 16712007896)) (node (node (lf 88521223397525) (lf 14362173526) (lf 88521223397525) (lf 88521223397525)) (lf 35738356211759) (lf 140202833862871) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 118211393151111) (lf 128108608659625)) (node (node (lf 114908697043081) (lf 138549069316126) (lf 114908697043081) (lf 114908697043081)) (lf 12819226767) (lf 53331750412361) (lf 9372026984762365821102)) (node (node (lf 100615985488007) (lf 139650191573046) (lf 100615985488007) (lf 100615985488007)) (lf 66524816023605) (lf 1794139) (lf 139104060407996)) (node (node (lf 122606352326807) (lf 15772450916) (lf 122606352326807) (lf 122606352326807)) (lf 106115691307167) (lf 1843297) (lf 3522881))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 128106595131529) (lf 136904835670185)) (node (node (lf 12013756563) (lf 15436374118) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 114912724066449) (lf 132507192074417)) (node (node (lf 88520954929301) (lf 15301640259) (lf 88520954929301) (lf 88520954929301)) (lf 1548349) (lf 68725987057693) (lf 3252619)) (node (node (lf 35736342749209) (lf 138554572243056) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238779568176) (lf 1013431976714764448) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 1679437) (lf 110016824868412175078228012)) (node (node (lf 99516339626131) (lf 15033761888) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 1531274456545656852) (lf 991333)) (node (node (lf 120407194837147) (lf 136352864600136) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 53332690001999) (lf 3408153)) (node (lf 106113677910173) (lf 581699) (lf 1062977070777794724) (lf 3424615)))) (node (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (lf 8265006124671624773784) (lf 47833655336967) (lf 66527500755045)) (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (lf 8707709976289488437388) (lf 6375989319) (lf 140203907735783)) (node (node (lf 87421443301523) (lf 138550545711156) (lf 87421443301523) (lf 87421443301523)) (lf 104465887019174) (lf 136903762043081) (lf 17114816731)) (node (node (lf 121508719730829) (lf 138552827412566) (lf 121508719730829) (lf 121508719730829)) (lf 69823350956063) (lf 140202833862815) (lf 3506487))) (node (node (node (lf 2617368583) (lf 11275468816) (lf 2617368583) (lf 2617368583)) (lf 8412490009117514285188) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 7674566190327676371080) (lf 12080930868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 62128917192781) (lf 62129856913457)) (node (node (lf 6715326495144419672198) (lf 125357211287616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1531963) (lf 14967070931) (lf 210015244501054)) (node (node (lf 105014031999119) (lf 139653278580836) (lf 105014031999119) (lf 105014031999119)) (lf 140200551866551) (lf 1585320401457348640) (lf 3227975))) (node (node (node (lf 40133852209159) (lf 105563317338136) (lf 40133852209159) (lf 40133852209159)) (lf 8486322024707295297670) (lf 8560226109437932765320) (lf 9150634525732254580904)) (node (node (lf 15944596496403) (lf 16643981347) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 123709085524113) (lf 1085498367919587504)) (node (node (lf 119307817394325) (lf 1597547) (lf 119307817394325) (lf 119307817394325)) (lf 35738221912093) (lf 139103053766813) (lf 3350935)) (node (node (lf 18143888220177) (lf 139654889193596) (lf 18143888220177) (lf 18143888220177)) (lf 11806208974138999439392) (lf 15504023779) (lf 3277149))) (node (node (node (lf 110512261111941) (lf 11275567132) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 7315628109) (lf 139104396091597)) (node (node (lf 99516339626117) (lf 1925288) (lf 99516339626117) (lf 99516339626117)) (lf 103366241173668) (lf 188022797295638) (lf 1024085)) (node (node (lf 120409073868947) (lf 15033172052) (lf 120409073868947) (lf 120409073868947)) (lf 103915996946589) (lf 53332689936415) (lf 3522841)) (node (lf 123705863954585) (lf 1859779) (lf 61029808136231) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 97926681079912863791333380) (lf 1612349146650951718)) (node (node (lf 7379454313395251101828) (lf 10469670940) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 17044108140563) (lf 105565196386356) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 122609976631495) (lf 2039929)) (node (node (lf 981886983952621714) (lf 16107044948) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808194401697948) (lf 69825364353055) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 1466531) (lf 118211393167559) (lf 66528037642341)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 14027448463) (lf 132507191861423)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558581) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 8117414157133615890572) (lf 15772418144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216607263) (lf 122609976598687) (lf 3277117))) (node (node (node (lf 10134560903) (lf 125353990062096) (lf 10134560903) (lf 10134560903)) (lf 10846928735012479320070) (lf 12101532530700077023300) (lf 132506789388457)) (node (node (lf 1234000593027235859) (lf 13423108168) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751783081) (lf 123709085573321) (lf 13577312605488510992432)) (node (node (lf 31337759285257) (lf 139650862661696) (lf 31337759285257) (lf 31337759285257)) (lf 12685107379) (lf 53332555817045) (lf 140204511576254)) (node (node (lf 8191210140077751713934) (lf 16107044971) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200551768223) (lf 123710025212065) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 123155503644696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 128104984289417) (lf 1695949) (lf 1925347)) (node (node (lf 46731190542357) (lf 12215189558) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 2056403)) (node (node (lf 972865490711134344) (lf 13422461000) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557187741) (lf 1135030266232520860) (lf 3178761)) (node (lf 53330676293661) (lf 106115624304816) (lf 130307766132933) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 125907571875973) (lf 1071984270166999238)) (node (node (lf 42333143965709) (lf 126454307012636) (lf 42333143965709) (lf 42333143965709)) (lf 11879686285) (lf 14832738445) (lf 69826572574823)) (node (node (lf 30238650343447) (lf 117659824472116) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835849238) (lf 999917878962176150) (lf 2040040)) (node (node (lf 85837127537679366701088780) (lf 123159664394326) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1564735) (lf 140202833862875) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 118210990497927) (lf 132506789404901)) (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 16040714383) (lf 140203773255855)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023607) (lf 1117015867454570648) (lf 139105000063164)) (node (node (lf 86441664369572614550765582) (lf 139653010145376) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691372719) (lf 8265145767599913156766) (lf 3440961))) (node (node (node (lf 11208351879) (lf 139647641436176) (lf 11208351879) (lf 11208351879)) (lf 100616656707719) (lf 119310502125765) (lf 136905372803273)) (node (node (lf 10403111059) (lf 15033720928) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 123709085573265) (lf 13577312604388730732592)) (node (node (lf 10330428896601853558792) (lf 1597524) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819325083) (lf 53332555767837) (lf 3187075)) (node (node (lf 35736342749213) (lf 16912449643) (lf 35736342749213) (lf 35736342749213)) (lf 9371806279240076607646) (lf 123709890961569) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 15771828248) (lf 92919001325703) (lf 92919001325703)) (lf 1044928033423917192) (lf 1794255) (lf 62129722662989)) (node (node (lf 83418980840616371454885892) (lf 13423149128) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170899) (lf 14698569875) (lf 1728691)) (node (node (lf 50029859676187) (lf 126457259802696) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021021) (lf 53332690034775) (lf 3522835)) (node (lf 53330676293649) (lf 106115489988768) (lf 1062977070778040484) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (lf 15906218149) (lf 5436465223) (lf 69826572574767)) (node (node (lf 47832446984211) (lf 12080472116) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835849238) (lf 123709622509769) (lf 17114833147)) (node (node (lf 103914654638235) (lf 15772336214) (lf 103914654638235) (lf 103914654638235)) (lf 35738356211743) (lf 123710025162911) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 85771570872336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 127008023044231) (lf 136905372803303)) (node (node (lf 114910844559501) (lf 139648580960286) (lf 114910844559501) (lf 114910844559501)) (lf 16040583343) (lf 62127843434569) (lf 9372022478413690945710)) (node (node (lf 118208171532423) (lf 12885590080) (lf 118208171532423) (lf 118208171532423)) (lf 66524279119897) (lf 6376104027) (lf 2089087)) (node (node (lf 122608365609119) (lf 131956697071716) (lf 122608365609119) (lf 122608365609119)) (lf 140200686117039) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 13356032135) (lf 11275534360) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 128107668971721) (lf 9150666052579048063176)) (node (node (lf 14161240211) (lf 1335403) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 84122774184073) (lf 15302418532) (lf 84122774184073) (lf 84122774184073)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3260675)) (node (node (lf 53328528793625) (lf 139654083887216) (lf 53328528793625) (lf 53328528793625)) (lf 11806208975238779568160) (lf 1013431976714698912) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 139648178307096) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 6241787981) (lf 139104396091621)) (node (node (lf 86321931657349) (lf 15302197348) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 1761367) (lf 991317)) (node (node (lf 120407060603027) (lf 138551887888456) (lf 120407060603027) (lf 120407060603027)) (lf 106115557073053) (lf 69825498701911) (lf 3424537)) (node (lf 123705863954589) (lf 1614019) (lf 1892455) (lf 3457383)))) (node (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773776) (lf 56629748359175) (lf 57731273498697)) (node (node (lf 9961593105863934074886) (lf 105563719991326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 7449862223) (lf 132507192058063)) (node (node (lf 100615582834835) (lf 139650057355316) (lf 100615582834835) (lf 100615582834835)) (lf 104465887019158) (lf 119311441666201) (lf 17114816699)) (node (node (lf 6936696433977169445004) (lf 139652339056726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705591) (lf 140202699612375) (lf 3522871))) (node (node (node (lf 2617434119) (lf 105562780467216) (lf 2617434119) (lf 2617434119)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 136904835915945)) (node (node (lf 7674638247921714299016) (lf 12215148598) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 62128917192777) (lf 62129722695729)) (node (node (lf 7895918115861830975622) (lf 126456722931776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228358203) (lf 14967070875) (lf 1720444884026638398)) (node (node (lf 7010483411371519295630) (lf 15435915366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200551866527) (lf 12986944728738600452128) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 13087473688) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402149) (lf 8560262138234951729288) (lf 893035)) (node (node (lf 46730922074131) (lf 16644333688) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 132505178546321) (lf 1085498367919390896)) (node (node (lf 720660063086346376) (lf 16643981379) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311901) (lf 139103322218701) (lf 3449251)) (node (lf 35736342732825) (lf 106115691421873) (lf 8634112179769926238370) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 98966515908636) (lf 92919001391241) (lf 92919001391241)) (lf 1532067) (lf 14027432133) (lf 139104396091565)) (node (node (lf 702645114753925252) (lf 16107503728) (lf 702645114753925252) (lf 702645114753925252)) (lf 103366241173652) (lf 188022327394326) (lf 1024053)) (node (node (lf 837756402579759250) (lf 15301640276) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971885) (lf 69825498701855) (lf 3440925)) (node (lf 106113677910161) (lf 1613893) (lf 1612349146718330950) (lf 3342701))))) (node (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 97926681115943859833552900) (lf 131407277777095)) (node (node (lf 7379454317793297612932) (lf 117658213859356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315365933) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 30238247673875) (lf 13087703092) (lf 30238247673875) (lf 30238247673875)) (lf 34638441930775) (lf 118211661586583) (lf 8121032761)) (node (node (lf 1286173) (lf 16643981396) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (lf 1859747) (lf 127007486189767) (lf 62129454227529)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 14966972615) (lf 140203773452495)) (node (node (lf 100615582834823) (lf 125356540198966) (lf 100615582834823) (lf 100615582834823)) (lf 31339772813337) (lf 136903761928345) (lf 139105067180221)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 12101532530700077023240) (lf 136904835899593)) (node (node (lf 10134659219) (lf 688163) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 132505178595529) (lf 111225344864161882050265136)) (node (node (lf 84626873552489231146975240) (lf 13422362691) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12685107355) (lf 53332555816989) (lf 140203706269886)) (node (node (lf 1318945) (lf 16108052592) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 123710025179345) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 125354526933016) (lf 84122371432583) (lf 84122371432583)) (lf 792726454291169416) (lf 1679555) (lf 2056427)) (node (node (lf 46730922074117) (lf 12886278208) (lf 46730922074117) (lf 46730922074117)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 2056371)) (node (node (lf 972865490711117960) (lf 117661166649416) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472891) (lf 1135028616763637916) (lf 3211529)) (node (lf 35736342700049) (lf 106115624304800) (lf 130307766132901) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 125907840311429) (lf 1071984270166999206)) (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (lf 15906250925) (lf 15906480269) (lf 62129856897103)) (node (node (lf 47830836387863) (lf 123157382692916) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973103861798) (lf 972895731106496662) (lf 2040024)) (node (node (lf 85837127663781805736280084) (lf 125358687682646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356244535) (lf 123710025195679) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 127007083520135) (lf 136904835916005)) (node (node (lf 1187857) (lf 131951999451166) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 8781650092566125265038) (lf 9372026984762366017742)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136281) (lf 1117012018962432152) (lf 139104999932092)) (node (node (lf 88521357615255) (lf 126459138850916) (lf 88521357615255) (lf 88521357615255)) (lf 106115691372703) (lf 9371954918371161129118) (lf 3473729))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 127005875314855) (lf 114912455614601) (lf 136905372803241)) (node (node (lf 12013723795) (lf 15301640227) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 123709085556937) (lf 132507192107241)) (node (node (lf 10330428900450345598984) (lf 14362894422) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16845889723) (lf 68725987057741) (lf 3195139)) (node (node (lf 53328528793629) (lf 17046683755) (lf 53328528793629) (lf 53328528793629)) (lf 1581121) (lf 1013431976714764496) (lf 3391829))) (node (node (node (lf 110511187370119) (lf 131951596797976) (lf 110511187370119) (lf 110511187370119)) (lf 1044931881915957384) (lf 1794243) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 1376340) (lf 86321931657363) (lf 86321931657363)) (lf 12550856883) (lf 981902380672499858) (lf 137454121795762)) (node (node (lf 87421711769747) (lf 13422649416) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 69825498701915) (lf 3277077)) (node (lf 88521357631641) (lf 1597507) (lf 1044961022799544484) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084274890716363292816) (lf 56630151028807) (lf 1908841)) (node (node (lf 918828891648401540) (lf 10940039198) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 6376005711) (lf 69826438291535)) (node (node (lf 47832447049751) (lf 131953475846196) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036613654) (lf 136904298930391) (lf 16980599003)) (node (node (lf 121506840682645) (lf 131955757547606) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956087) (lf 140202833862863) (lf 3424567))) (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 8486466157489772093634) (lf 132506789404873)) (node (node (lf 114910844690577) (lf 1376291) (lf 114910844690577) (lf 114910844690577)) (lf 16040452239) (lf 62128917192783) (lf 1974385)) (node (node (lf 118209782210711) (lf 117660629778496) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023577) (lf 6376087579) (lf 210015244632158)) (node (node (lf 105014032031895) (lf 136354743648356) (lf 105014032031895) (lf 105014032031895)) (lf 140200686117023) (lf 1585320401457348688) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 98966247473176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6715398561535624495238) (lf 8560262142083443769540) (lf 9150666052579048063144)) (node (node (lf 7748434236364146507923) (lf 1925283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 123709085556881) (lf 132507057856689)) (node (node (lf 119307280507029) (lf 15435874371) (lf 119307280507029) (lf 119307280507029)) (lf 33539064504349) (lf 139103322218715) (lf 3293443)) (node (node (lf 53328528793617) (lf 138555109113976) (lf 53328528793617) (lf 53328528793617)) (lf 11806208975238779502624) (lf 1013431976446263456) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 86871887822876) (lf 92919001325701) (lf 92919001325701)) (lf 1417379) (lf 6241755205) (lf 132507057823949)) (node (node (lf 99516339658901) (lf 15436415078) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995733) (lf 52232641372183) (lf 991285)) (node (node (lf 102815008776339) (lf 139651399532616) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 53332690001951) (lf 3473689)) (node (lf 88521357598865) (lf 1630403) (lf 61029942616103) (lf 3506535)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 319523) (lf 56630687948871) (lf 66528037642343)) (node (node (lf 87420906365063) (lf 13087522846) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 14027448519) (lf 132507192058031)) (node (node (lf 118207768879251) (lf 13087719478) (lf 118207768879251) (lf 118207768879251)) (lf 100617260679318) (lf 136903762043033) (lf 16846119099)) (node (node (lf 8117288054694580748428) (lf 125359358771296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 122610245099679) (lf 3211577))) (node (node (node (lf 4764917767) (lf 13087408144) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 1646665) (lf 128108608430249)) (node (node (lf 7674638256168252850316) (lf 12886237248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446957) (lf 53331750363153) (lf 62129722499121)) (node (node (lf 7896026202252887867526) (lf 12885778496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094124059) (lf 14698569883) (lf 1720444884026638398)) (node (node (lf 8191075032088930599054) (lf 131956831289446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 105015642808479) (lf 1585320401457250336) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289447) (lf 8560262142083443769480) (lf 909419)) (node (node (lf 29139004465171) (lf 16912769148) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607913) (lf 132506252353681) (lf 1085498367650955440)) (node (node (lf 7969714099905612644488) (lf 16644595832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661785629) (lf 139103322218653) (lf 3514795)) (node (lf 53328528777241) (lf 106115691421857) (lf 1876069) (lf 3277151))) (node (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064430754) (lf 14832771277) (lf 132507057627309)) (node (node (lf 810731505810817156) (lf 16644374648) (lf 810731505810817156) (lf 810731505810817156)) (lf 99517749035156) (lf 1540282755446259734) (lf 827477)) (node (node (lf 981871590655615122) (lf 15435874388) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 52232909938719) (lf 3522845)) (node (lf 123705863954577) (lf 46734412161093) (lf 1612349146718330918) (lf 3260783))))) (node (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 125907840344261) (lf 131407277777063)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 11879686309) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 47830433718291) (lf 109963242962996) (lf 47830433718291) (lf 47830433718291)) (lf 31339772698647) (lf 122609976533143) (lf 206716307046456)) (node (node (lf 51129505521685) (lf 16912449620) (lf 51129505521685) (lf 51129505521685)) (lf 9298010295745849426076) (lf 105785658223678075989245982) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 113812943986823) (lf 66527500738633)) (node (node (lf 113810124955783) (lf 125354929586206) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 16040714439) (lf 140203773452463)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136309) (lf 1117015867454570696) (lf 139104127525053)) (node (node (lf 86440483642843358226989070) (lf 136354475212896) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115691405471) (lf 140202699514015) (lf 3375425))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 12101532530700077006856) (lf 136904835899561)) (node (node (lf 10403094675) (lf 1335380) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 114912858284177) (lf 13577312605488510795824)) (node (node (lf 10330320810210796666888) (lf 13423370312) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845873339) (lf 53332555767885) (lf 1148555359906676926)) (node (node (lf 18144022470681) (lf 16643981419) (lf 18144022470681) (lf 18144022470681)) (lf 9371810785588751548590) (lf 123710025179297) (lf 3260747))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957412) (lf 1794253) (lf 1941613)) (node (node (lf 46732801155093) (lf 1376323) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 14698602707) (lf 1859795)) (node (node (lf 17044376608787) (lf 123158724870216) (lf 17044376608787) (lf 17044376608787)) (lf 103916399665309) (lf 1135030266232406172) (lf 3293449)) (node (lf 53328528744465) (lf 869299194305052832) (lf 130307497435301) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 123705863905425) (lf 918844288368394372) (lf 1044962122311188646)) (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 8707854109071898083468) (lf 62129856897071)) (node (node (lf 30238247673863) (lf 125356405981236) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973103861782) (lf 999917878962077846) (lf 16712007896)) (node (node (lf 85837127663781805736230924) (lf 126458199326806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956091) (lf 123710025162959) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 125906229469349) (lf 127008023109831) (lf 128108608659657)) (node (node (lf 26939175837705) (lf 136350046027806) (lf 26939175837705) (lf 26939175837705)) (lf 16040452263) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 1117015867454455960) (lf 1139548160517701820)) (node (node (lf 105014166282391) (lf 15301697636) (lf 105014166282391) (lf 105014166282391)) (lf 140200686117047) (lf 9371950412022486253726) (lf 3506497))) (node (node (node (lf 11208417415) (lf 86871619387416) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 119310502125705) (lf 132506789159081)) (node (node (lf 14161207443) (lf 15302156388) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 10330428900450345582600) (lf 15033983072) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 9224227824150620029082) (lf 53332555702301) (lf 3227907)) (node (node (lf 18144022437905) (lf 136355548954736) (lf 18144022437905) (lf 18144022437905)) (lf 35738356228129) (lf 8302034753247350751392) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 136349643374616) (lf 110512261111943) (lf 110512261111943)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 99516071190675) (lf 14362673238) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 51132995510293) (lf 1024121)) (node (node (lf 102815008792731) (lf 131954818023496) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 53332690034719) (lf 3375385)) (node (lf 88521357631633) (lf 565315) (lf 1062975421309026468) (lf 3359079)))) (node (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (lf 8264866511433774596240) (lf 56630687899719) (lf 62129454243941)) (node (node (lf 918828892453707908) (lf 11275583518) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 7449747535) (lf 110621361574202983892762670)) (node (node (lf 47832446984199) (lf 136351522422836) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 123709622509721) (lf 16980598971)) (node (node (lf 121506572181645) (lf 136353804124246) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956079) (lf 123710025097375) (lf 3473719))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 6493974569610265067656) (lf 1376419) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 53331750395977) (lf 62129856946225)) (node (node (lf 118209782145159) (lf 123158187999296) (lf 118209782145159) (lf 118209782145159)) (lf 11511308769138242404404) (lf 14967087323) (lf 210015244632126)) (node (node (lf 105014032031887) (lf 138553766936676) (lf 105014032031887) (lf 105014032031887)) (lf 105015911309471) (lf 12986944728738600452128) (lf 3293509))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 7969930299079227113608) (lf 8855486620552901755048)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 132506252353737) (lf 1085498367919587536)) (node (node (lf 119307817394327) (lf 15436636262) (lf 119307817394327) (lf 119307817394327)) (lf 35738221977645) (lf 123709890977949) (lf 3326211)) (node (node (lf 53330676293663) (lf 139654620758136) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238511067168) (lf 1013430876934635680) (lf 3539287))) (node (node (node (lf 110511187370117) (lf 10940022812) (lf 110511187370117) (lf 110511187370117)) (lf 1532077) (lf 7315497029) (lf 132507057823917)) (node (node (lf 99516071190661) (lf 1376363) (lf 99516071190661) (lf 99516071190661)) (lf 103915996881045) (lf 188022797295686) (lf 1024101)) (node (node (lf 120409073901723) (lf 14362001492) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472861) (lf 69825498701903) (lf 3490073)) (node (lf 106113677910169) (lf 1728707) (lf 57731273252903) (lf 3539303)))) (node (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 1351843) (lf 56630687883271) (lf 62129454243913)) (node (node (lf 113809185431687) (lf 109961766567966) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 14966989007) (lf 140203907735759)) (node (node (lf 87421443301511) (lf 12214501430) (lf 87421443301511) (lf 87421443301511)) (lf 104465886920854) (lf 136904298930377) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 126458870415456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 140202699612319) (lf 3391803))) (node (node (node (lf 4765048839) (lf 9664364560) (lf 4765048839) (lf 4765048839)) (lf 56628540203047) (lf 40136939708425) (lf 136905372803301)) (node (node (lf 7674638256168252850312) (lf 1335363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446929) (lf 62127843385361) (lf 62129454063665)) (node (node (lf 7896026205551422750854) (lf 136352327729216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1414164371881811994) (lf 9224371956933029675162) (lf 140204511707358)) (node (node (lf 8191210140627843104910) (lf 136354877866086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200551833775) (lf 1585320401323032608) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 10201235480) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402121) (lf 8560262142083443753096) (lf 1941739)) (node (node (lf 15944596496389) (lf 17046986878) (lf 15944596496389) (lf 15944596496389)) (lf 132503030800529) (lf 8855446076609906966728) (lf 1085497268139327664)) (node (node (lf 972865490711134356) (lf 16913031292) (lf 972865490711134356) (lf 972865490711134356)) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3547567)) (node (lf 35736342732817) (lf 106115557105825) (lf 130307766132963) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 13087506460) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 15906513101) (lf 139104127590605)) (node (node (lf 810733704834072708) (lf 16912810108) (lf 810733704834072708) (lf 810733704834072708)) (lf 846776247694688404) (lf 122610110881943) (lf 827445)) (node (node (lf 981886983952629915) (lf 876628) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905906333) (lf 69825364451359) (lf 3359007)) (node (lf 123708011454623) (lf 55531042054213) (lf 1612345848116068390) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf4a229c45309bd 0x238a4edc1cb0726 0x105c27b49dd8656 0x10742b884f693bf) (w 0x1dcc40a87e493c3 0x2796173831a93c7 0x279e07c822d0601 0x9f24f4c3a10e71)) (q (w 0x12b21d4c3a90766 0x60c2cb81c100a2 0x60e13c82a50552 0xbea4f5c57509f9) (w 0x168428449ed86de 0x27c641387ce93df 0x209c3c949f38f76 0xc3c4fbc76f13eb))) (q (q (w 0x39c4fdc14913f3 0x2086411882093fb 0x18324ffc2b50151 0x4440a44a018dd2) (w 0x281634587369407 0x5ea503c6e30e7d 0x1dba0c8c191018e 0x282e27c8a0993e2)) (q (w 0x1f443ad882b0e71 0x283e08a830e941b 0x2092508c7130e51 0x47c00a4a13904e) (w 0x45427d4a158232 0x286650684f8942f 0x143a50dc1150b02 0x27aa50ec58f0846)))) (q (q (q (w 0x19cc4bd49eb821a 0x58a50fc983130e 0xec413e4a2183f2 0x7dc0b14a23874e) (w 0x289e2928962944b 0x28ae42f8a29930a 0x28b6292852312cd 0x28b44d3852112e1)) (q (w 0x217428f8862945b 0x1cb242eca2d10de 0x19443884a2f8e26 0x22bc0ff893e9463) (w 0x208c3d44a33934e 0x28d640f87c28f53 0x1f8251bc371145d 0x28ee4128a39904e))) (q (q (w 0xdec3964a3d8b7a 0x14844b14a3f8e26 0x1f842de4a4192f2 0x1d743f485bc9487) (w 0x10ac02a475d8f5e 0x1fcc40487d2948b 0x29261e0831e948f 0x1f32525c3c10635)) (q (w 0x13c43f18a4d9046 0x191c49c4a4f8b6e 0x16da528c8e5127e 0x28e43e74a538fc2) (w 0x13da2dbc5b714ab 0x295427b4a578f9e 0x296e126860e94b3 0x10a43074a5d8852))))) (q (q (q (q (w 0x1fa63f587e894bf 0x1d741ea4a618f5e 0x20bc3f485ba94c7 0x299e214850c94cb) (w 0x1ce2534c5930a15 0x1c4c3954a6b947a 0x29be215850e94db 0xc32538c3950e71)) (q (w 0x209c3d34a738656 0x29de4fa87a694eb 0x56a53cc64b0e21 0xb3c13e4a7b83da) (w 0x241c292891694fb 0x26041d48988920f 0xb741f54a7f918e 0x2a0e246872e9503))) (q (q (w 0x1cba542c4d70bad 0x2002543c5410cce 0x19cc3984a89904e 0x2a36372872a9517) (w 0x11843c687df0f91 0x92c18e4a8f84e2 0x2a4e17582fa9523 0x5254ac2dd07c5)) (q (w 0xdc43964a978856 0x7dc1da83e89533 0x2a761a8872c9537 0x1e3e13887590f1d) (w 0xdc411383a907c5 0x2a861be872c953f 0x2422551c71704f9 0xbea552c88301ea)))) (q (q (q (w 0x11ec22e4aa785ce 0xa1c13e447b88b6 0x236c4ae80149553 0x157c33c873092bb) (w 0x146c29289969557 0x25c428e8964955b 0xdf417d4aad955a 0x2ac6122831e955f)) (q (w 0x20921dcc3b904f9 0xfd454b4a7594ea 0x87c110826a952f 0x204e40a88129567) (w 0x16245374ab58f56 0x1fbe41387ee956f 0xc7255cc6730dad 0x1c5429f4abb8dd6))) (q (q (w 0x2afe2ad85cc957b 0x20923c6c78d04e1 0x157455048259512 0x14dc241846e9513) (w 0x2b062ea85d7094a 0x5ce27581730a7d 0x2b0e167822704dd 0x13e2562ca751409)) (q (w 0x1f843e7c7610f9e 0x52564c5bd158f 0x47444ac895113a 0x228a44ec123024e) (w 0x2274464894d142a 0x231c50a88a0913b 0xc7445d4a159296 0x2aba565c2210446)))))) (q (q (q (q (q (w 0x46c00a4aaf85ce 0xb741364acd824a 0x2b344984acf8c9e 0xddc1f54acd92c2) (w 0x7842dd4ad18406 0xc2e53b830a95a7 0x16a256ac3950619 0x7040dd84a50a76)) (q (w 0x16a638e86ec8a77 0x20ac56bc8150fa1 0xf5a56dc4f715b3 0x20543de4add8732) (w 0x1114570c7e515bf 0x1cfa572c5bd15c7 0x20543ca4ae78e26 0xc34574c82b0f2b))) (q (q (w 0x15cc52b4aeb8e72 0x17b4149868494af 0xa4c1374aed8bd2 0x9f2577c685051a) (w 0x13da578c36906f6 0x1e4a3adc75b0fa2 0xb9c17e47d19472 0x13de2b984f69473)) (q (w 0x14fa579c6fd10c9 0x17a257ac1710ab2 0xd441ea4af78cfe 0x2bee33f85ea95f3) (w 0x2bf617887170dd9 0x2bfe1b5837f04f9 0x29aa580ca3b0e71 0xf1a581c3990af6)))) (q (q (q (w 0x2c160e081bd0696 0x9f23abc7590ead 0xbf417d83b7051e 0x1f523acc2e713ca) (w 0x2c1e3cc87d58fd6 0x1ce2549c0f11525 0xbb413e4b098716 0x2c3607c8aae9617)) (q (w 0x1c2a587c7150dd9 0x12ec2de46098c12 0x2c4e1d283e49623 0x16e258aca6107a5) (w 0x12ec2df4a5994b2 0x2c6652a85b8962f 0x1f0258dc71b04f9 0x1d7c3bc47c18fd6))) (q (q (w 0xfa41b98a228ef3 0x16f258ec1f107d6 0x12bc2df4b1f8982 0x1d443a780009643) (w 0xaac15183e28e9f 0xaac15183e68ea3 0x1b7423f86869647 0x139c2d44b258db2)) (q (w 0x944585831a964f 0x35c2784b298442 0x2cb617382f89657 0x2ca4176834d0dd9) (w 0x2cbe128822104fa 0x9f23afc75f0f35 0xca456a479b8492 0x2cc60b781a095ab))))) (q (q (q (q (w 0x16fa599c2331659 0x1e241384ae195c2 0x1f163e284608f13 0x9f259ac36104f9) (w 0x201a59bc37906ce 0x2ce63f388079012 0x26da59dc5bf0d96 0x1bf44dc4b3d8dfa)) (q (w 0x2d0637e88f2967f 0xbea5a1c70111c1 0xa3c17d4b45805a 0x42c1d089fc851f) (w 0x1dd440487be968f 0x1d843c98ad48eeb 0x2b563d583d68f7f 0x53c5a4c9e30b7d))) (q (q (w 0x2d3634085ea9697 0x21f25a7c10b0625 0x1dc243ec1e903ba 0x1d240004771949a) (w 0x1c0448c47498e96 0x24661d08b4e8e97 0x280c504ca0909f5 0x152c2dc4b4f8222)) (q (w 0x19963328b1a96a3 0x2c6e38c859f0e8d 0x2d4e471832911c9 0x1eac3b9c8150ee5) (w 0x2d5e1eb8b558292 0x13da5acc3930625 0x1d0258cc5731632 0x1ea43e64b5b8e26)))) (q (q (q (w 0x1f3602e814e8f53 0x295e3f0876114ad 0x20fa5aec6f712f5 0x1bec4c34b5f817e) (w 0x1d843c9831096c3 0x13f452a85bc8ec3 0x23bc2b989008f27 0x298653085be96c7)) (q (w 0x21e25b2c4bb0f25 0x14743874b678a96 0x2dae03880b896d3 0x137a5b6c5250e1d) (w 0x2dbe05f80b70902 0x58a50dc3a11435 0x15c2224b7183ea 0x2dd652a85b496e7))) (q (q (w 0x161c2308a350fb5 0x2dae0468b6a946b 0x592054c2ad0151 0x4543c94b7780fe) (w 0x2cd61b68b3496f3 0xe0e1c182770711 0x1c22185c30b07ad 0x164c2e743898a3e)) (q (w 0x2df637c897896f7 0x1ce25aacb5507b1 0xc6a5bfc5810732 0x11fc36c4b818242) (w 0x3409d4b838dba 0xb2459a4b858022 0xbe25c3c3e907ca 0x3ea5c4c72b0bca))))))) (q (q (q (q (q (q (w 0x1a041d44b8b818a 0xdc439583e5171b 0xb541d44b8f8e26 0x1c325c8c3e507d6) (w 0xa1c17c4b938a2a 0x2e56146872b0dca 0x1cd25cbc0a1017d 0x5ac5474b998d16)) (q (w 0x2094364416b82d2 0x2e7640a882a9737 0x1c2a39ecad90e79 0x9dc1e446338c66) (w 0x17643074b9f84e6 0xc09d4ba18c5a 0x1a9c13e4ba3800a 0x2e9e2c78508974b))) (q (q (w 0x2d161738b451659 0x2ea627385890a11 0x4bc5d5c4e90a19 0x2ebe097895c975b) (w 0xa1e1f582870601 0x2ec61d785910e85 0x9f25d9c10d1141 0x1d0a1b9c36306e6)) (q (w 0x1bf449c4bb58b32 0x2ee6322870e976f 0x291c27d4bbb8a3e 0x8e417c4bbd8c02) (w 0x51a5dfc27705d2 0x2f0622287758eea 0x2f0e02880530639 0x2cb4062802d12b9)))) (q (q (q (w 0x1ac25e2c2e705f6 0x20544024bc7894e 0x2f263f886c3100b 0x2aec18d82ab04ad) (w 0x8f42fe4bcb8dd6 0x2f265e485fc979b 0xbf25e7c04502c5 0x2f4607b81650046)) (q (w 0xfa25e9c58113d1 0xeac1b94bd58596 0x2c4a5ebc3e907d6 0xb5c165827d06e6) (w 0x13342eb4b1397ae 0x2e743f84bd98ab6 0x1fce40487f2973b 0x2b2a404c5930ba9))) (q (q (w 0x163c2ea4bdb8252 0x155c2e84bdd8992 0x40418e4bdf8b12 0x840af4be1847a) (w 0x18b43874be382c6 0x2f9e07a830097cb 0xfa23dec8050f79 0x2cd451188058546)) (q (w 0xb545114be986da 0xada5f5c3e507d6 0x2fa451182c90142 0x2fa65f5836d166a) (w 0xea459a82d507d5 0x2fb61098b870766 0xfaa5f7c6e505f5 0x12242e58683051a))))) (q (q (q (q (w 0x9f25f8c72b0e5a 0xfac1d283ab05ae 0x94418c4bf387ca 0x1cb42ae80fa97eb) (w 0x9f25fbc0030016 0x5bc1a74bf9874a 0x2ff656c84f897f7 0xc025ffc3af0631)) (q (w 0x67a600c0210046 0x1bcc4c34c0382de 0x13c12a4c058dde 0x1caa12ac2ab062e) (w 0x1a2c4be4c078ce6 0xa945544c099306 0x302e023860e9553 0x2aa2143c36d050d))) (q (q (w 0xfac17d830105d2 0x303e37482f8981b 0xbf2608c4bf088d 0xaa43a04c138dd2) (w 0x305e23f85d6982b 0x306632084d70db9 0x260dc48d012d 0x2240b547578eae)) (q (w 0x2260e4818d031e 0x143a0b5c5890a1d 0xb2c59a418d8b22 0x307e129831c983b) (w 0xfac1f483ab1669 0x308e1a083c89843 0xbf21dcc3bf0771 0xabc18c4c25846a)))) (q (q (q (w 0x1c4c1df8741184f 0x2794155831c9853 0x29d439d4c2b85ce 0x30be34583d5185b) (w 0x1a2c36487bd0889 0x30ac61147bd897e 0x10b422e4c2393ca 0xa3e14782fc9863)) (q (w 0x30ba619c5910a15 0xc7a617c5810732 0x30d639d823d0716 0x7023d8c7b30f61) (w 0x30de1de831f055a 0x279261cc2a3063d 0x105c2ff4c3b8772 0x16045fe8b7e987b))) (q (q (w 0x30ac3ac8c22987f 0x2792620c2e705f6 0x28c2564c43875e 0x1a2c20b8bbc988b) (w 0xb9c6148af0977b 0x31263328740988f 0x312e0ff8a2307d1 0x3136005800301f5)) (q (w 0x1fc2627c04f0631 0xc0c5ed47f1902a 0x2f6e1548664902b 0x31461ba836504f9) (w 0x314e1398279070d 0x315662882a916b5 0x30e61d58c3907d1 0x1d6e41585810eb5)))))) (q (q (q (q (q (w 0x19923c0c7b30f01 0x315e3a287430d42 0xb9c62cc1211495 0x308460e8bf298b7) (w 0xdb416b83ea983b 0x317e37085ee98bb 0x199413e83bb0e85 0x1b9432f872a98c3)) (q (w 0xdc41f282fb181a 0x2e54551872c981b 0xb9c175813e98c7 0xa41488238827f) (w 0x27fe25589fe8523 0x952054c04b0151 0x87c14842558442 0x1ace33086b28523))) (q (q (w 0x10ea356c6610d59 0x1984357443b87ea 0x10d61fa84348d5f 0x176a21cc3f50871) (w 0xfd421b45db87f2 0x13b61fb84ec886f 0x103a208c3f30821 0x144c50e440f87e6)) (q (w 0x9661108258943b 0x1ac212bc22104ad 0x197c34146b18cc2 0x1a1632f86848d07) (w 0x8e2343c65f0d0d 0x87c11b4239843e 0x8ee10f823a846f 0x2f1a554c21f1551)))) (q (q (q (w 0x3d44f64bc78cc2 0x19c632d867093db 0x101210ec21d0485 0xfbc201424387de) (w 0x10161f884208807 0x2b32210c65d0d2d 0x8045b5469791be 0x2dae30d8c3c959b)) (q (w 0x2e5261ec5190e1d 0xfcc5604b9586f6 0x2d1e1928b469583 0x2efa32fc65f15dd) (w 0x7ec5f54aef84f6 0x27f619289fc977f 0x2fa25dec61f1779 0xa9c0c14be983f6))) (q (q (w 0x2a7e10f8a9e8307 0x1ef23accc2b0eb1 0x1d5400047bd8c3e 0x1d363a680008eab) (w 0x30a000c7530001 0x1e1413840c38ed6 0x1dae3c382708ea7 0xcfa138c78b04e1)) (q (w 0x1f0c230433f8f3e 0x1e1e3e384608f0b 0x11823c5c7c908c1 0x209c3bf44618f96) (w 0xcfe411833e8eff 0x1df23bbc7eb0eed 0x1ecc061477d8f66 0x1d4e40e87528187))))) (q (q (q (q (w 0x1daa3a6c81f0e99 0x207c3c2476b903e 0x1e0e40787828f0b 0x1ee23cfc80f0f69) (w 0x1ffc3fe47b3901e 0x63ff80008f6b 0x1e1a138c7ff04e1 0x1f7c3b347878ffe)) (q (w 0x1ede3ef87b68ecf 0x1e2a3aac7df0ea9 0x1e943b4478b8fbe 0x11a623480148ed3) (w 0x521fbc3f70029 0x256400a43f387e6 0xfb61f680148f4b 0x521fac3f50029))) (q (q (w 0x119400a43f987f2 0x11b6236801488cb 0x523dcc8e90029 0x251c00a47c392a6) (w 0x1f264a580148f8f 0x523e5c95f0029 0x253400a47df92c2 0x1ff648e80148fd7)) (q (w 0x523ffc9570029 0x253c00a480f90b6 0x207e4828014903b 0x52411c83d0029) (w 0x4c237401590fe 0x209e460846e8027 0x11ba004c00908dd 0x2354413400f801e)))) (q (q (q (w 0x176e11285da88df 0xfb23d2c8d30f49 0x8941fc43ed917e 0x1ee645b87b887f3) (w 0x1f1a3e1c8cf0f85 0x231c3e447c79186 0x1f2e46e87ca8f93 0x1faa3efc8df0fbd)) (q (w 0x22ec3fe47eb9192 0x1ffe46887fe8ffb 0x2072407c851101d 0x22e440f481d9196) (w 0x208e41b8822903f 0xc7a00ac8770029 0x75c58148279652 0x20f61ed8c54906f))) (q (q (w 0x8e20c1c00b0305 0x216e17e828f0046 0x24007801312b9 0x102c22f487f9392) (w 0xfca45dc64109ae 0x257245fc1250236 0x283a460c1250236 0x1d7c18748cb8726)) (q (w 0x3a474c83111ab 0x17f2482c58b0b2a 0x1cb248ec68b186a 0xbea4a3c683052a) (w 0x1b9438d828f070a 0x8bc17582fc9297 0x253e1dc831a929b 0x11724a9cab507a5)))))))) (q (q (q (q (q (q (q (w 0x25ea4abc4d70c9e 0x257e37989598de2 0x2b9c3a182b30789 0x8b417e49618e26) (w 0x189c4b14a0f85ce 0x188c4c1462792f6 0x92c1fb462392f6 0x251c3944b039576)) (q (w 0x1bbc37889b6928f 0x1bc437a890e9653 0x49408d87b897d7 0x1d141448bda986b) (w 0xfa25edc3e50e86 0x3156628883d0766 0xf9416482d517f1 0xeac1f44bf987d6))) (q (q (w 0x2fe462882c918cb 0x315662a83e498cf 0x22ba634c1e9162d 0xac405b4c6b8b4a) (w 0xb417c4c6d854a 0x2bbe57782e918df 0xf945ca82a504fa 0x13c2638cc0d07d6)) (q (w 0x38c0a787718ee2 0x2b842234c738a96 0x1224149868295c3 0x1cb41468aa298eb) (w 0x1c4c3a14aa38e62 0x31c61b88c7098ef 0xbec01682930471 0x1cc439686e505f2)))) (q (q (q (w 0xba457782fa98f3 0xb54164827c95df 0x31ee082874e85ab 0x1ce263ec3a11141) (w 0x12e42304c7f8ada 0x3c43e44c81896a 0x3216371850c9907 0x2a1e2df8a870d95)) (q (w 0x2fea643c56f0b71 0x12242b04c8985d2 0x16742738af49917 0x4b406a4af58e2a) (w 0x3c40b682eb09d2 0x1e2c3fc8670991b 0x323e51d85b88ff3 0x32462a1856d18fe))) (q (q (w 0xc6a649c105061d 0xb9c64ac135075a 0x32662b685b8992f 0x150c6434c9b8a86) (w 0x36c0818148990f 0x327e2448682993b 0x31dc254859b10fd 0x1c5c3964ca196b6)) (q (w 0xd7c13887a29947 0x6000876c84e3 0x1cea3b6c5451931 0x1cb23d1c3a10af6) (w 0x29b46508c998912 0x167443f4ca18e26 0x329e2858ca58b46 0x17ea654c0d90ea9))))) (q (q (q (q (w 0x104c21489bf0d16 0x32b625c85be9957 0xc3a63dc10f18f5 0x4cc5374caf8216) (w 0x32c65ae898694df 0x2572659c5a30a1d 0x2eba65ac12d0266 0xa8439b4baf826e)) (q (w 0x19ec1d4429f853e 0x32de1e08c768543 0x88433082af15e1 0x600080ea9973) (w 0x17ea01ec03d0bfd 0x2242075c4990936 0x2a9a65dc37106de 0xec01e4cbd86e2))) (q (q (w 0xf63bc881a8077 0x1f1265fcaf105fd 0xdc45964cc18962 0x36c06c85529987) (w 0x1f143c3874f0fb2 0x331e372872c998b 0x332e1b88cc985fe 0x182a666c03d0e0d)) (q (w 0xc41f94ccf8852 0x334e25e844699a3 0x1f0a66ac2510641 0x335e0048013001e) (w 0x1c1a668c21f19a1 0xc8255ac3d9156a 0x1a7c5734cd9826a 0xdec33d8a6c99b7)))) (q (q (q (w 0x337e00983f499bb 0x4c004800f0fd5 0x2ac05d49939326 0x33741dc87428157) (w 0x2b8c2df4ce18e26 0x1dcc3d583d295c7 0x30b661683d699c7 0x33962af855910fd)) (q (w 0x315a673c9f5061d 0xea46244ce98752 0x143a675c2d70596 0x21fa676c1010826) (w 0x1c5c3954cef9556 0x323e647873899e3 0x31dc57382b318c1 0x2d1411c4cf399ba))) (q (q (w 0x14409c4cf5965a 0x33d267bc50b0a12 0x2e7e4f28c23173e 0x1fda668c00f19a1) (w 0x15b43c547f78ebe 0x27dc1894cf98aee 0x15dc2b687c499f7 0x161e299858699fb)) (q (w 0x33fe4c485a51141 0x2cd2680c2931659 0x2efc5f48b870566 0x15442dc4be983f6) (w 0xb5c165827c9a07 0x88c10f82f89a0b 0x342666e83a89a0f 0x3ea685c6e505f9)))))) (q (q (q (q (q (w 0x2fa441f4d0d832a 0x343e46389811142 0x211a688c2e107d5 0x210a423c9c517d2) (w 0x337a4e2c9b117d2 0x1e9a66fc4230856 0x2ce42dd4d1399ce 0x102422f45bb8d96)) (q (w 0x345e17482fe9a2b 0x346623d841108b5 0x2b5268dc39519cd 0x136c22e4ad58ee6) (w 0x198c2ed4d1d80d2 0x117401284548bb7 0x347e20884548cc7 0xc0c2828acb1795))) (q (q (w 0x2cb41be80fa8a0b 0x31bc17d4bcb9472 0x348615986ae98df 0x29b2691cc7715ce) (w 0x2b141eb4c999932 0x10ac09b850e9a4b 0x34a627483f69a4f 0x1a2c2dc8a3b0e69)) (q (w 0xb3405080bc9a57 0x1a841e187409a5b 0x34c66238cf49a5f 0x2bc2699c3bd17e9) (w 0x27405b4d359856 0x34c4680872a9a6f 0x14a2680c713188e 0x17c6694d318c96)))) (q (q (q (w 0x27404687fe99a7 0x7bc64680bf0182 0xe4c63587469a73 0xe4c1874c6b8716) (w 0x16f269ec10b1a77 0xfc20240eb81d6 0xe4411f830c880b 0x350612083109a7f)) (q (w 0x3ac24b84930bf5 0x124e1df831881d7 0xfc41f784431289 0x2fc00f80bc87df) (w 0x350e2bc85bc892f 0x14226a2c2450631 0x42c5ac4d478b36 0x182c304860c96b3))) (q (q (w 0x181425384389a93 0x352e28e870c8c0b 0x158e2b384670ac5 0x20622b3c575112d) (w 0x12f42de4d4d8fd2 0x1bcc4764d4f83ce 0x2d460f18b509aa3 0xbea6a9c63f1681)) (q (w 0x130c2ea4d5581ea 0x23b26acc5971aaf 0xc8c4714d5b9686 0xec41de88e51abb) (w 0x358635787409abf 0x25a6aecd5d11c1 0xa2c013848b032e 0x23ca145c0b9017e))))) (q (q (q (q (w 0xd343954d638de2 0x2e54172827d0ce6 0x23e41b883eb054a 0x3dc0b24d65916e) (w 0xa1c1d44d6780ee 0x35a637788fe850f 0x28126b5cd5111f9 0x170c3964d6d9426)) (q (w 0x253c1498a6c9adf 0x23f26b8cb2d05ce 0x35d63868d738de6 0x1c5c61583c90635) (w 0x5646ba4d7785ce 0x35e617382fb11da 0x2d026bdc58109f1 0xb9c0a88c35184a))) (q (q (w 0x35e457888ed1856 0x1bb26bcc8b711f2 0x15542f08d7d89da 0x1cac39680ef15de) (w 0x308c62083c9165a 0x22dc47c8c2b0636 0x6941e68d7705ce 0x1143dc45e189e6)) (q (w 0x31045e8816301de 0x22dc47c8517063a 0xb9c18e4c2385ce 0x58c2918d729aef) (w 0x3dc3dc8d77008a 0x1d646bc88ed01de 0x22dc47c85e1112e 0x35e41e68c2311de)))) (q (q (q (w 0x2fe45ca82e48bc3 0xdc460e8c211872 0x35c25fcc8b711f2 0x2fe447285e1188e) (w 0x17866bc88b711f2 0x30945fccb4111d9 0xb9c2f08c3501ee 0x3086291870c8bc3)) (q (w 0x20a611c6730e51 0x20e0b180ff0016 0x31526b8c28d05c9 0x35c43984c55875e) (w 0x34146324d7187d6 0x2fce5f9836518a2 0x30846bcc6f511f9 0xa2a2f0c5e111c2))) (q (q (w 0x3c032809f0996 0x3dc1f287b91aca 0x30341b88c7101de 0x156c2aa88b711f2) (w 0x1fcc2fd4d7f9686 0xa946314d818fa6 0x23841b883e507d6 0x35fc61088fd064e)) (q (w 0x178447188b711f2 0x201c3604d7f91da 0x277461088fc9b07 0x17846bf8d8591ca) (w 0x35fc1088d849aff 0x1be447f45e18bc2 0x178647685e11aff 0x23fc6c2c6f911d9))))))) (q (q (q (q (q (q (w 0x1ef620b87bc9b0f 0x163c6c4c0470871 0x302a6c5c50b0a1a 0x1140b04c0b808a) (w 0x12ec5644d8d863a 0x2b1e56385b89b1f 0x1cec41587f10bf9 0x364e094850a9b23)) (q (w 0x29b26cacd4d0b79 0x1a8462883e30d9e 0x159c47746cf96b6 0x365e03881648acf) (w 0x1b2a6ccc9f113bd 0x1b41fb4d9b8982 0x367e38088ec9b3b 0x2cea6d0c6fd11d9))) (q (q (w 0x105c3c94da38982 0x10e23c9c4bb0aea 0x13a4286850b094a 0x369e08f81629b4b) (w 0x17ea6d4c06503ea 0x1cea20ac68d082a 0xe642bd8dab8d16 0x1b2459c85be9b5b)) (q (w 0x35d66ba88ec9b5f 0x36c662e83a907c9 0x83415c8da31071 0x368e1f283e3038a) (w 0x5926d9c541158d 0x17b26dac15f0086 0x316c44b4db79826 0x316e4778b630aea)))) (q (q (q (w 0x3026dcc4c111f5 0xddc43c4dbb811e 0x36fe340872e9b7b 0x37066ba85251ad5) (w 0x23e41d58aa317ad 0x370e1bb8203116e 0x3716101837707c9 0x2c042da4dc39b86)) (q (w 0xebc44b89010af6 0x15046e2838b075a 0x370447584bb1b86 0x29aa6e1c5e111e2) (w 0x225c480857b039a 0x12ec1c583ad075e 0x32f40aa89e494d7 0x21e453588ed1686))) (q (q (w 0x37044758d751b86 0x29ae6c385e111e2 0x33a444b82d71535 0x23e42b48b630aea) (w 0x293a674c8ef116e 0x3a425e88f307fe 0x20e431f88e10a96 0x8343858cbd10f2)) (q (w 0x2fcc0e281590406 0x23b467486f911fe 0x35ac45b88f90a3a 0x37044758a6b11f6) (w 0x3a62f088f11aea 0x35a2527c51d1ad5 0x2f6c54d4a6b86e2 0x15d444b81f7076a))))) (q (q (q (q (w 0x178447888b711de 0x2f6e6ba8a4f0ad2 0x33a633b82330bd5 0x23c45ed8a4f16c5) (w 0x2b1a527cd750bc2 0xdc46c34bdb839a 0x225a6e2cd5b1b87 0x2e441da883903aa)) (q (w 0x71445b88f907ca 0x23ec1d48da29723 0x1c1447986730d02 0x199c45b88f90de2) (w 0x361447f87130e56 0x1c166e285e111e2 0x2e3c2f281590601 0x1c2c5a087130e56))) (q (q (w 0x23fc38288fd11da 0x35d445b88f91b0a 0x83468847059b8a 0x12f425d883911f6) (w 0x35966b283e49a23 0x284c0fb89e9112d 0xf926d1c5b50fc2 0x1f845098da31612)) (q (w 0x17844788d110b6a 0x238c5278dc111d6 0x1c144808dc501d2 0x152c4f6887881d3) (w 0x150439688ed0dca 0x23fc2a488ec8e0b 0x23c40748705149f 0x23ea074cdc50bc2)))) (q (q (q (w 0x3a46ad47058ce6 0x2c263168b4081d3 0x2b5c4ef8d1191ea 0x1c2c48087391056) (w 0x2c243854da38e26 0x27c44ef88f51613 0x8e41804dc58fc2 0xac44708acd01ea)) (q (w 0x19ec339827d1abe 0x20e447d8879112e 0x12f425d81e303ae 0x23e42da85b9095e) (w 0x23ac2f088f1116e 0x371407488e51b82 0x368c395872d0a82 0x35d428e88ef11da))) (q (q (w 0x35ac1c58dc111d6 0xedc5778d5c959b 0x75c47d88970ce6 0x23c42da85b90976) (w 0x23946e088eb0bc2 0x1cb42a08dc501d2 0x147447788ed0e56 0x2b341a68d5111fa)) (q (w 0x2b366e088eb1aea 0x12ec47d86731681 0x1cb42a08dc50b6a 0x2e044714d5d8e56) (w 0x24041cc8395112e 0x357437287131b46 0x23c428e88ef11da 0x37044758d750bc2)))))) (q (q (q (q (q (w 0x357656680e911ca 0xb9c6378c350635 0x23f419889dd11c2 0x3a44728acd1aba) (w 0x277455388e0959b 0x1a045a04c358662 0x225c1dd83c304fa 0x15d43898a6d0e86)) (q (w 0x14744778b6311da 0x35762b488b711f2 0x139c3958c8b0e59 0x1ee45e185110dc6) (w 0x3bc07b82e718b6 0x30d4470815501ea 0x357447e833113ba 0x17844788acd0ad2))) (q (q (w 0x2b3607488e51aea 0x3b607680f30f71 0x225c4f881d71485 0x30d6080812109f2) (w 0x1cf64ef868b0e79 0x1cf44f883cf1485 0x16f21e7c4bb13be 0x2e02521c1d70aea)) (q (w 0xc1c4714b81877a 0x277c27d85ff18b6 0x176447a84170c3e 0x27c43f786fd11e6) (w 0x152c0f185bf0fc2 0x1c04470837d10f2 0x3a447284f3159a 0x23c46e088eb0976)))) (q (q (q (w 0xf0c3a143078bc2 0x2d8c2ba8713112e 0x13da62dc4f30ad2 0xabc30789010826) (w 0x23d43168d490d4e 0x1f844f88c5b13be 0x78c47085bf15e2 0x22dc47c854b0e02)) (q (w 0x18b41598d4889ef 0xf3c61a88f5104e 0x12ec07488e511f2 0x17844788dc111d6) (w 0xabc61a831e879f 0x240438983b90e82 0x316c19188e3079e 0xdf457f837f11c2))) (q (q (w 0x22dc47c84f710f2 0x13cc6ba8527159a 0x23ac25d80e911ca 0xc1c2f088f11b82) (w 0x354c38543079682 0x13de20b8b18879f 0xc1c413c3cf11f5 0x37046ba85e10a4e)) (q (w 0x34d2183c8ed09e6 0xcc44ee88e10252 0xc1c477851d11fa 0x35d445b88f9159a) (w 0x17aa074c0e911ca 0x18fc38543078bb2 0x23b40748d7e8bc3 0x277639c890081d3))))) (q (q (q (q (w 0x20e2566c2b3184d 0xf5410c80af016e 0xe2c1de82b1054a 0x2be0438057079a) (w 0x1c34613c51911d5 0x86405b883900be 0xa8c27c88ef026a 0x2be0578319055a)) (q (w 0x51c0c78057010e 0x1ec43bc877d13e2 0x38c2dc87ed0fc2 0x2abc43c81e90b62) (w 0x2bc4615810106a2 0x23fc47c82e705f6 0xf345a988b71b0a 0xcbc470833511fa))) (q (q (w 0x21e47680e910a6 0x21e4043854b11d9 0x23841e68b53155e 0x23fc0748853065e) (w 0x2bc0c74c359b0a 0x1de43be89f1028e 0x4043f687e10f62 0x2bc42a58c2b0b72)) (q (w 0x84013887906a2 0x22dc47c8b0d168a 0xcd447e81e90b62 0x23fc1e68b5305ce) (w 0x30d447680d71b0a 0x3a4429832f11c2 0x2be31c870a804f 0x23cc11985d9165d)))) (q (q (q (w 0x13c405788eb07fe 0x2cb42dc87e3149a 0x21e457882570a96 0x3c40648c2b063a) (w 0x23b401387b9018a 0x22dc47c8c3501ae 0xf345a982e703d2 0xcd447e832f11c2)) (q (w 0x361447f80e910a6 0x2cbe1298ba0804f 0x279461d838b13b9 0x1f8450988b711f2) (w 0x13e447749dd8b72 0x8cc4ee8101026e 0x2d042dc87e113e2 0xf345a98bcb03d2))) (q (q (w 0x2c0018d8511fe 0x214c19788e1004e 0x313c4f249dd81d2 0x11644754c3585ce) (w 0x1fa42de84af0976 0x179c47d8dad105e 0x1cbc44b85e50ce6 0x9f4022834d076e)) (q (w 0xb9c5e18c2b063a 0x22dc11983b91202 0x18fc55c45e791f2 0x1cec25788fb0d12) (w 0x1f8441785bd1b5a 0x225c27c89f10faa 0x40409b813111de 0xee447a89010bce))))))))) (q (q (q (q (q (q (q (q (w 0x150463c8233165e 0x22dc47c82f713ba 0xe2c1738bc303d2 0xcbc4708bcb186a) (w 0x361447f83cd16a6 0x3a4429833511fa 0x9e013800b0006 0x9c5578b67010d)) (q (w 0xcbc47083cd16a6 0x361447f80e910a6 0x1c4c623872c804f 0x9e01388ec810f) (w 0x20f404b80bb042d 0x114c517837506ee 0x12402184670a6e 0x13fc09d8ba30b56))) (q (q (w 0xb5417240498362 0x2d6c1f182a9051a 0x2aa27fc8b711f2 0x11ac0018c0108a6) (w 0x6542b0821701f6 0x2e5414b830118e2 0xed41d482930d02 0xba417584ff0766)) (q (w 0xdc407488b711f2 0x342436740ab946e 0x179e027825688a7 0xd8e1b182d51639) (w 0x2e4444b883910f2 0x23e40e981e703ba 0x27760748853116e 0xc7c61482ef0091)))) (q (q (q (w 0xc9415786ab11c6 0xfa45ad8c770d9e 0xdc441e83a911c2 0x22dc47c837518a2) (w 0x1c2c38680e910a6 0x1a2415c86c28093 0xbe241ecb5b07c6 0xa4c19288e10156)) (q (w 0x20f41d783a911c6 0x214c45b88f911f6 0x2ae333861501d2 0x201c05582a10d9d) (w 0x32642a085b90fce 0x1c2c0248a6d145e 0x16c445b88f90e1a 0x361447f89dd0e26))) (q (q (w 0x5f2024c02711ca 0xd3c06281950a6e 0x31dc36784ff0362 0xb9c62a8cbd14da) (w 0xdc451b83af1886 0xccc19688e111c6 0x23fc389804911fa 0x214c45b88f91b0a)) (q (w 0x12601388e501d2 0xc64062804f0f71 0x5f617380ab8636 0xe9413e82331ac5) (w 0x330c637817d0756 0x239445b88f9197a 0xcb447182e7004e 0x3a4429833311c2))))) (q (q (q (q (w 0x238453588fd1ad2 0x3a442988fd0666 0x35220bec02711ca 0x23ea150c62d0bb2) (w 0x1cd434584ff8bc2 0x2ae6316870a907b 0x23ea41ec83d11ea 0x23ac471864b123a)) (q (w 0x13e44ef81010222 0x18540be80e910a6 0x2fe248ec0491202 0x124480817d107a) (w 0x20f62dc87e11426 0x27c43f78a131239 0x2cbe6c084fc923b 0x2d9e3f386671b05))) (q (q (w 0x1c2c345862d11e9 0x16f43f08a130e6a 0x5f46d088f30976 0x23cc27f80491202) (w 0xfaa024c17d1b42 0x20e25c8c20705aa 0x1c5c5c8864b1b72 0x1f841bb85bd0e5a)) (q (w 0x23d42a5891d10f2 0x146431c88ed11de 0x22dc47c870d0e16 0x15040be802711ca) (w 0x293c02488eb107a 0x291c2ff4049907a 0x20f6231856082fb 0x30f2412c8250d81)))) (q (q (q (w 0xd8c5df491d8c8a 0x20e40ee887906c7 0x1240e9889703ce 0x23e445b80e910a6) (w 0x3402013c02711ca 0x1be447f8c471666 0x238447688b711f2 0x214c4728b53065e)) (q (w 0x2b34332404981d2 0x2e461dc87450e86 0x2e425dfc60704ad 0x15a445b88f90092) (w 0xcbc47082e7004e 0x3a44298b5311ca 0x2cb41198b408093 0x23b407d83791797))) (q (q (w 0x310e074800b0006 0x1ee45a28af11afd 0x23b430485110192 0xedc13e8c4304ae) (w 0x310461589e5063a 0x2d8c2bd8897026a 0x23f417380491202 0x2d4c197833511c2)) (q (w 0x214c45b88f911ca 0x126013856901d2 0x51c02f86fd0805 0x100e67e879f18f6) (w 0x7ee0fd82d507c1 0x225c47c88b717d1 0x12401389010af6 0x310e1cd87368f3f)))))) (q (q (q (q (q (w 0x32ec63c81f11ac9 0x15242a588ff10f2 0x106c3a74c4f8a82 0x18b406d88f518b7) (w 0x1de44798cfd0806 0x1fb420083ff07fa 0x313c2df8ae315c2 0x23b447584bd00be)) (q (w 0x1c3438585190c2a 0x238c3cf883903ce 0x2d8c2bd8897192e 0x23dc47388b51202) (w 0x12401380e910a6 0xed463b8d7e8807 0x1e7e02480270ad2 0x1d3c06d8103028d))) (q (q (w 0x1e7c44b856f0f8a 0x10041fe84990836 0x22d402f8cd315c6 0x3a442988f711ce) (w 0x40e02489dd004e 0x17ec47f868915cd 0x51c278843f0df2 0x36c62d8ae2887f)) (q (w 0x42c21f814301ca 0x1e143e2879d066e 0x214c47b88e7116a 0x27741e6856901d2) (w 0x9c2bc856f0092 0x13c40a18ae0866f 0x2fa444b833707fa 0x22dc47c81031072)))) (q (q (q (w 0x23d430a82f30e06 0x1fb43bc84bb0c5a 0x1f843f787e3149a 0x23ec58b87e515be) (w 0x3a442989dd0bc2 0x124385864511d6 0x40e2018bf911da 0x40c2a08a37149d)) (q (w 0x23fa081c0490806 0x1d0c5b14143946e 0x1b9437580530a22 0xcde2b4831b063e) (w 0xeb4480857b112d 0x4c42b34403875e 0x2ffa19bc337026e 0x1d143728acd177e))) (q (q (w 0x60221fc70b0e86 0x11ac0e181c103e2 0x146412b8439055a 0xbbc288850b0c12) (w 0xc6c18f86eb05da 0x2d8c2bd8897026a 0x100c19b843f1202 0x40c470832511c6)) (q (w 0x9c2b480e910a6 0x29ac02441038092 0x40c47e833311c2 0x2a9a156c0e910a6) (w 0xcde1738c6f0156 0x23844718403055a 0x40c47e8333065a 0x3a442980270092))))) (q (q (q (q (w 0x12602f87bc804f 0x13ea081c05f1821 0x105c27d42ad93e2 0x10fe15487448807) (w 0x4340e78a0b028d 0xf94143889701ae 0x370c2b485c70b32 0x20e4074885300be)) (q (w 0x23c445b88f917da 0xebc19b4287804e 0x1cac5c68bf08acf 0x23fc389845318ee) (w 0x22dc47c86f9050e 0x23bc386851f11d6 0x238c19688fd1726 0x3a44298dc30ace))) (q (q (w 0xa1e476802711e2 0x2e541e581ff07d5 0x51a2b3c27304ee 0x20e443c805f01c6) (w 0x214c0e282130416 0x51e01388f101d2 0x2e40e380990355 0x31bc04b8879010a)) (q (w 0x156c2e4855d17ee 0xb54631834d0692 0x31c41f58d65054a 0x1de43c08147181a) (w 0x225c2c084f90fae 0x23e41c585671446 0x147c4758dc3116e 0x44418182871202)))) (q (q (q (w 0x9c4788b9311de 0x1f3a042c0e910a6 0x51c44b876f0b02 0x26601388f103fe) (w 0x2641f280851afd 0x370c07488530222 0x2e4c477851f11d6 0xa1c480802711e2)) (q (w 0x43404c83ea810b 0xeb41d288971552 0x2144718b2d066e 0x2e4c28f88ef11d6) (w 0x23c4074885311f2 0xa1c4808dc3004e 0x2166ba88ed1ae6 0x26615687bb0889))) (q (q (w 0x1cda0a3c4d70dbd 0x84c63341ab973a 0x2160428d5a850f 0x240404385c115cd) (w 0x17ec47f86890d16 0x105c45b88f90df2 0x1bf4479863f11f6 0x1c34476851f11d6)) (q (w 0x9c4788b9311de 0x23845a9870b0c2a 0x239419a88fd065e 0xcde0748853010a) (w 0xcda2b3c3791665 0x105c27d87d30fe6 0x23bc386851f11d6 0x239419a88fd1726))))))) (q (q (q (q (q (q (w 0x23c40748853010a 0x159c07d4337804e 0x1d64005800304fa 0xc7444b8257076e) (w 0x40408689e51856 0x17cc37e88f3066e 0x23bc17388b711f2 0x23845a988ed1726)) (q (w 0x23f401388f1065e 0x214c04288e5066a 0x23b43858d1101d2 0x214472833511fa) (w 0x3092013c0e910a6 0x135c2ea408581f2 0x44427d40e98a26 0xf941a58aa8866f))) (q (q (w 0x774639456787d6 0x152c3b881488adf 0x5222bcc0e303ba 0x7a40a445c781c2) (w 0xca41eb45c98652 0x13c23b8c3930c13 0x28323c2c0e30a96 0x2d423cec573072a)) (q (w 0x23543eb479f8ae6 0x1ef635087448f77 0x23563a282b50381 0x277608a857517b5) (w 0x182a527c4dd0ba5 0xc02535c6a5084a 0x1a6439f4ae1845e 0x2cce205845695c7)))) (q (q (q (w 0x5825a8c3770e61 0xddc3964b5380fe 0x159e2b3830096c7 0xcda5c6c5990e89) (w 0x347a5dfc81113e2 0xdd43954bdb8cc6 0x17225f6c6810e26 0x17525f8c0d713f2)) (q (w 0x12942864bf78996 0xe4c6474c118a16 0x1bf44a84c4f83d2 0x316e0718b4e92a3) (w 0xc3a534c51514d1 0x319e0858c63864a 0x31ce0fa807b02b5 0x2546473864712a1))) (q (q (w 0x319a645c7a713b5 0xe545024c678742 0x1424028850a9977 0x3446218850e99a7) (w 0x75c1eb4d1f8266 0x25444a44d358726 0x354e099851092a3 0x17aa6aec5150e11)) (q (w 0x103c2f64d5f8ce6 0x7cc2e84d6395f6 0x35a6323870a9acb 0x5326bac63f0e21) (w 0x34843a14d8180be 0x19443854d218e7e 0x368e30a870a9b07 0x9b26dcc5251461))))) (q (q (q (q (w 0x1bcc4ad4dc180d6 0x370e218851092b7 0x1cb26e2ca2307c1 0x20443834dc78dc6) (w 0x372e1a2872c9b93 0x5ea6e6c3750e59 0x1b8c6694dcb9b96 0x305e60b87309b9f)) (q (w 0x29ba6e8c1db07a5 0x101c22b4a6f8b26 0x7441e94dd3899a 0x3a6ebc3931bab) (w 0x33c255bca1d156e 0xa9436d4cf18ce6 0x34460938d109bb3 0x49c2158dd3156d))) (q (q (w 0xa5c3424ab780da 0x376e2ec85ec9ba7 0x1d1255ec5891579 0xc3a6eec49f0942) (w 0x12fc3644ddf872a 0xa543424de1857e 0x378e2738cd28d0b 0x1c3a6f2c64d0e11)) (q (w 0x1f041f74de78c76 0xfbe30f85fb0fea 0x1c2a3fac5190e19 0x13a4533495192a2) (w 0xfc434583ee94cf 0xe5439b43ef928a 0x37a651e873a928b 0x1c2a6f5c101061d)))) (q (q (q (w 0x1934385464b8c96 0x1c4c1be8c069bdb 0x25464a8895a9bdf 0x1b624adc4c50db9) (w 0x25226f8c6df0942 0x1a8c36c495192a2 0x37d60f183d29be7 0x143c036849f08ad)) (q (w 0x3d40cf4df7824e 0x93c1354df98406 0x37f6273850a9bf7 0x117a6ffc0ef1299) (w 0x1b40b14e0189ae 0x3632702c1251c07 0x1ec41ec4d8d824a 0x38263898c229c0f))) (q (q (w 0x16b2705c24d0639 0x14945dc4e0d88ce 0x336e2ca8cda9c1f 0x28e20bac175069d) (w 0x12142084e11845e 0x1f22709c4550cc6 0x260400780090026 0x32261dd8c889c2b)) (q (w 0xb3413e8665166e 0x3dc3e442d985b2 0x10cc6944e1781de 0xbe2219c50f0a16) (w 0x29f2694c22f05d2 0x131c6224a7d8586 0x105630f8414988b 0x240078013101d)))))) (q (q (q (q (q (w 0x139c55e4e1990d6 0xd2c0c04abd8aaa 0x130c266800e8697 0x188431489bc9c37) (w 0x387e1dc8b5a9c3b 0x38864fa8111061d 0x1ca414a834104f9 0x6541f54e238e5a)) (q (w 0x71c2e34e258602 0xa400f82648b8f 0xb40108264803f 0x351e2738d468053) (w 0x16f21a5c34b0379 0x143a713c4bd03aa 0x1aba714c1290a2e 0x13e2715c2b50956))) (q (q (w 0x284c5bf4e2d8ae6 0x2dac52384fc9c5f 0x147c3864a47882e 0x338e67181489c63) (w 0x3512719c2890051 0x4a42864e358756 0x2a4609b8a909c6f 0x2312714c5911c51)) (q (w 0x283a46cc8d90de6 0x841354a0f81ee 0x43461f4e39845a 0x156c341872a9c77) (w 0x191c37e88cc9c7b 0x2d32462c70b118a 0x7dc1f248cd8466 0x22d646288b49c7f)))) (q (q (q (w 0x2362462c69916b5 0xd4439748b5916a 0x1b2c55a85410cce 0xafc26081eb0b7e) (w 0x333e2ec8cce91b3 0x1cda720c0f70601 0x12142074ae995d2 0x39162b987349c87)) (q (w 0x34a26e2c1f71b89 0xea45ea4e4786c2 0x2f566d88c5d166a 0x317630684a7086d) (w 0x256a6d8c06b02b5 0x8a4137495b8d3e 0x392617683188453 0x2dda542c5211509))) (q (q (w 0x151c6564b778a42 0x392e2ae872c995b 0x444726c79d1c59 0x39461628b969c9f) (w 0x1a0a729c49f0bad 0x1d40b24e55851a 0x29762ec8a5c9caf 0x103a533c11d14cd)) (q (w 0x134c36f40318062 0x156c60b4e598cf2 0x12362468dd2982f 0x299a537c51314dd) (w 0xca45ac4a678a36 0x374e1b78df896b3 0x29725b6c63916d9 0x1c4c4a54a5d8c62))))) (q (q (q (q (w 0x34f61948d3c9297 0x32626d2c00b1b49 0xca46eb4c998e26 0x2ade28d8ab69baf) (w 0x1fe20c1c46b0305 0x233c4e247f98cb6 0x211e46b8846938b 0x1cf26fcc36f1c49)) (q (w 0x1f4424473d8ae6 0x1bc4ae4e2591fa 0x3145d54e5b91fa 0x14345658b029757) (w 0x89c6614b03975a 0xc0058d0c9cbb 0x150c2a384609a1b 0x22d406f8ca89cbf))) (q (q (w 0x33460098cd09953 0x398638a85591541 0xc2731c4850e61 0x41c27d4e658906) (w 0x174c26b852c9ccf 0x282c0a44e698ba2 0xc3619d830c9417 0x335a19dc4170bf5)) (q (w 0x1c4c3764cd79362 0x19ec1bd87309cd7 0xde01b821c9cdb 0x1a0a083c10709f1) (w 0xc07f4e6f88fe 0x44c1884e718016 0x365e07b8d969ce7 0x39d608e80ef02bd)))) (q (q (q (w 0x26b273bc101148d 0x15d44cd4e798dee 0x15cc4594e7b8af6 0x26d273dce7b1146) (w 0x1a9c3a34e7d8dee 0x35ee08a8d7a9cff 0x21d2740c6ef134d 0x20ca41ac83503c2)) (q (w 0x75641a81cd03aa 0x198630986611749 0x1fe241ace530ba1 0x1fe636086c90506) (w 0x143a51eca3d1731 0x143a5d2c04f00a6 0x1cea729c043008e 0x10a45d44b9b9736))) (q (q (w 0x3a160fe81bc9d07 0x15f6086857d09f1 0x3a1e4a386810e51 0x16e2744c6290e0d) (w 0x222745c5bd08e6 0x22d43a44089916a 0x1d3645a874c8e93 0x1d3a3abc8b50ead)) (q (w 0x22d43aa474f916a 0x1e3645a878c8eab 0x1e223c7c8b50f1d 0x22d43a94789916a) (w 0x1dae45a876a8ea7 0x9c2547c8b5151d 0x22d46624271916a 0x645a8000998b)))))))) (q (q (q (q (q (q (q (w 0x1b7a45ac8b518f5 0x375263dc2b9095e 0x191c3874dd58732 0x18ec32389ac9d1b) (w 0x25dc28e885e9d1f 0x1e1e3c387d89d23 0x9923ecc62f199d 0x185c6c84ccf80f6)) (q (w 0x1d243b14e938d16 0x1e0c10e406380c6 0x194461e421d8f12 0x1d8e25d8b9a8e93) (w 0x282a5cdc4bb0d91 0x3a5e0718e958222 0x4c004800f1039 0x133c36b49a39346))) (q (q (w 0x1d5c2304e998cf2 0x340e0f18d029d37 0x31dc29b84a91c31 0x29b451b848916b6) (w 0x1bcc42f4e9d86e2 0x3a8637e885e9d3f 0x3a741d48bed10ca 0x142a435c86b10a2)) (q (w 0x398a74ec4e9025e 0x1c542b04e638906 0x99a751c72b0e62 0x1ca2011c26d0046) (w 0x3844414ea58dca 0x145c2eb4ea781ce 0x8843cd4ea98422 0x602755c6110f37)))) (q (q (q (w 0x572069c0d30a7a 0x29120c0c1271ca6 0x14f60938ba51ca6 0x10ce21984390a1d) (w 0x29160e8810d1415 0xe0613982790701 0x3ab62b8856b0f89 0xc6c585c2451615)) (q (w 0x2c2c4a74eaf863e 0x3dc6124b0b863e 0xc3c53b89da9d63 0xff474d49db8726) (w 0x94017816494ef 0x1bcc4e44eb3881e 0x1834029860a9393 0x58c06281649d6b))) (q (q (w 0x19be3378a8e9d6f 0x179e18c85e70635 0x1d8275cc4170885 0xbc2074ebb8222) (w 0x2f3e0278bce9d7b 0x1e762b9879d09f9 0xe1255dcabb0a15 0x3afe17c82fd01ea)) (q (w 0x3b0620f811709f5 0x2002761c6fd1301 0x3b1e5cd8ec59ada 0x36262868d8902b9) (w 0x2a3a764c0530871 0x12ec51e468f8d1e 0x23a439d4ecb8ae6 0x3b362b98111072a))))) (q (q (q (q (w 0x2baa767c7ef0675 0x3b342b9879d0bf2 0x1e7608883950652 0x39144158ad713bd) (w 0x74c51e4ad78ae6 0x15cc2da4aeb8af6 0x3b0c4d84e458976 0x23e647c870b0c8e)) (q (w 0xe5408888e914e1 0x105c56d8b989363 0x2b6e082814894e3 0x1cd62bb86950e69) (w 0x2dea761c38f0e6d 0xa0c3604b7b8a26 0x23e44e44ecd8d92 0x27265098b9891f3))) (q (q (w 0x14b2768c5470b7d 0x3b4e2e985d109b2 0x18025a8c55d16a1 0x8f41894ed5847a) (w 0x254e4a987068627 0x2d4a76bc025081d 0xa143654b538a36 0x23e647c89809db3)) (q (w 0x125624d84950d91 0x260607c80f10f85 0x3ea65bc599196d 0x3b6e65e8cc3005a) (w 0x26da76ec6c11385 0x1b2a76fc925197a 0x2c8c1904ee1857e 0x2c8e47c83e71546)))) (q (q (q (w 0x3b8e33986410dbd 0xfaa772c0f5155d 0x21ac4394ee786e2 0xc6a774c85510e2) (w 0x88413e4eeb875e 0xc6c18e83a50756 0x8447734eed91f2 0x2c8e6638b229ddf)) (q (w 0x152663c6810bdd 0x1aac5734ef1813a 0x22f465f89409de7 0xc62481c8f91206) (w 0x13ea65fc2230442 0xebc3a14ef58226 0x3be637085e89def 0x17a277dc6a715cd))) (q (q (w 0x61c1e94efd8c56 0x176477e41878312 0xea647c83a88313 0x2b0213ec8f904f9) (w 0x23e45114ac191f2 0x2a7e47c8a9e9447 0x2c723acc8f90eb1 0x23e45924b1d91f2)) (q (w 0x2bfe47c8afe964b 0x2bb259bc8f9166d 0x23e459a4aed91f2 0xdce47c8372966b) (w 0x2f5a5c7c8f9171d 0x23e460e4bd791f2 0x2aa647c8aa8983b 0x312a1dcc8f90771)))))) (q (q (q (q (q (w 0x23e46284c4b91f2 0x2bc647c8af098a3 0x3102630c8f918c1 0x23e46234c4191f2) (w 0x30ee47c8c3a988f 0x253a5c3c8f9170d 0x23e4004494f91f2 0x31c647c8c708013)) (q (w 0xb52551c8f91545 0x23e400742d591f2 0x4e47c8012801f 0x3382482c8f91209) (w 0x23e46794ce191f2 0x33ae47c8cea99e7 0x1b3a229c8f908a5 0x23e45f446cf91f2))) (q (q (w 0x341647c8d0497d3 0x21a680c8f91a01 0x23e45ea408791f2 0x342647c8d0897ab) (w 0x31525f9c8f917e5 0x23e45894c5591f2 0x337e47c8cde9627 0x2ada5c8c8f91721)) (q (w 0x23e40fd4ab791f2 0x159e47c856683f7 0xa1a1b1c8f906c5 0x23e4711428791f2) (w 0x387e47c8e1e9c47 0xb6253ec8f914f9 0x23e470d42d991f2 0x371647c8dc49c37)))) (q (q (q (w 0x3aba668c8f919a1 0x23e47554eaf91f2 0x1e6e47c879a9d57 0x207a47cc8f91615) (w 0xe443c64b0b8012 0x3bfe5ff87fc9dfb 0xdc4780cd0718e1 0x5440aa85d09e07)) (q (w 0x87c11082fd063a 0x28fe1738a3f1722 0x24009800f0ffd 0x3c1e31e84549e0b) (w 0xea2061c1670185 0x59e1f483eb06da 0x2cd4784c3a907c9 0x59e0b382c3059e))) (q (q (w 0x380603f864f1c01 0x2c2a785c2451669 0xea2585c013001e 0x3c361f283eb059e) (w 0x3c3e111821f05f9 0x1c00682211dfd 0x1d0a77fc0110446 0x4841e08a4b0dca)) (q (w 0x2a7c1748a7c9e23 0xdc4683830105f6 0x34266848a94953f 0x3c4e00480130f71) (w 0xea478aca7d07d1 0x3c5e786837506ca 0x34261b88d071a11 0x2a8c72387171c79))))) (q (q (q (q (w 0x2a041618b9514fa 0x29f2540c3711dce 0x38f61f583e5074a 0xd946288a7d18c9) (w 0x34bc6304c659c7a 0x3c661e187bc9a5f 0x3c6e1548cb904c9 0x2a9a78ec3c304f9)) (q (w 0xba44b04f1f988e 0x29c1a581c09e43 0x19246db40a7823e 0x18c46ed434b845e) (w 0x376e1028b769b6f 0x255e290807f12ad 0x20ca791c6a115e1 0x106427d4f2583ca))) (q (q (w 0x38062908e008833 0x3c84793c3c318ed 0x3c3c57082fd15e2 0x91c1354f29845e) (w 0x23561e188d49e57 0x1cbc04780910d05 0xf0c73f4f2d8346 0x3cbe46a8c609cff)) (q (w 0x20ca08bc1170831 0x51a20cc1ed03ea 0xcac42b48338c9e 0x50c4724f31866a) (w 0x3cce1178db68287 0x2e161108b850639 0x3cd603f852102c1 0x28ba79bc0a1016d)))) (q (q (q (w 0xb4c13e4f3995fe 0x4342e34f3b858e 0x315677f8c548b8f 0x23c77fc16f04f9) (w 0x3cf657f81a3033e 0x9f279fc22f1659 0x3cb21dbc3bd076e 0xbec18086e5045e)) (q (w 0x3ba442c4f2d86fa 0x23e61dc88f89dd3 0x1cac36f82a915e1 0x3a6633c84cf1d32) (w 0x2bc479d86a10db5 0x1ca4395847d06d2 0x2cb27a0c7130cf2 0x29402a4f43844e))) (q (q (w 0x3c00a4f45848e 0x358200ac0090026 0x3c44372824d0b4e 0x29261e08a4b1492) (w 0x208a525c6e90bd5 0x1ec03a88431bfe 0x14845104d6180d6 0x135c32786dc9e23)) (q (w 0x115c3248e6e9e8f 0x39be03f852108b6 0x116c22b864f09c9 0x3d2e02182649e93) (w 0x3d361d782cf07d1 0x1e6c73f86e10cc1 0x3c789466184fa 0x3d3e1d2827c9e27))))))) (q (q (q (q (q (q (w 0x382a7a8c54b1125 0x300c13e4f5385ce 0x1b945414c0395fe 0xbec7968227012a) (w 0x2564f383010346 0x2a0e10f8cc311b9 0x3cb61b88bef1531 0xdec57883b71561)) (q (w 0x192453e826e9eab 0x56a7abc22f1c8e 0x288a7acc06b023e 0x38fc1f58f5b859e) (w 0x3d7653e8c4a9c7f 0x3d3a7afc37506ca 0x341c5404f4f8756 0x9b4321823a9ec3))) (q (q (w 0x14847024f6384ca 0x29de2008a769c0b 0x36e06d80e50ead 0x3d964db8aaf1111) (w 0x3cfa7b3cf551e7d 0x26b446889c115e2 0x2bc415282649ed3 0x3db6318826a9ed7)) (q (w 0x1fc7884f6f849e 0x3dc626485d29e23 0x35c2349c6930d85 0x11cc2214d7198a2) (w 0x9342fe89ba88e7 0x3dce18e865d047a 0xdca6edc0f51bb5 0x2f5e71e8bd70586)))) (q (q (q (w 0x38f610f8a391171 0x183a7bac3b71a89 0xe2262ec63b18ba 0x2f1c30643898ca2) (w 0x223c071886e978f 0x17c424680329eef 0x123659c86c88067 0x1a5c44980e310e5)) (q (w 0x1a5e06b83031882 0x4040908c3f115d 0x21d43cf88a49ef3 0x221c07188629ef7) (w 0x21d4071884e9efb 0x13e41c58a0c9eff 0xa3c7768c40941b 0x82c5eb4f8185ce))) (q (q (w 0x3e0e71a8b3497af 0xef41db8b371e85 0xbde17b8f6a9f0b 0x3e141528f4b0275) (w 0xb9c59b82450632 0x2cb41138c3a9e97 0x38ce71983b69877 0x314001812501f5)) (q (w 0x2cd47a78ab09ed7 0xb9c7c14f8586da 0x24e049819a9f07 0x21223adc75b16fd) (w 0xb144df89cf0092 0xa469986430572 0x21bc07d813b1c72 0x13cc7bc80c51ed6))))) (q (q (q (q (w 0x1261228e1105ce 0x26fc45784170eb5 0xdf40248f531eaa 0x24fc46d8f3f15e2) (w 0xc7a024c22f1986 0x9ac1528e5b018a 0x38443248e3904ce 0x275a3adc245045e)) (q (w 0x1d6c4b880490926 0x26d479f8af1048a 0x12617388db13aa 0x2372249ce111ec9) (w 0x8bc79f8f4b06fa 0x3d5631d870a9e97 0x92c59b8f3f1301 0x3d96615831d0442))) (q (q (w 0x1a2c3e987f30675 0x1c2c7478f798806 0x4046f68d691366 0x3e260aa85289f0f) (w 0x1be437e8f870091 0x3d9c4564f8b8de6 0x28146f689b313a2 0x17fc3f9882d16fe)) (q (w 0x3da411e8221082e 0x2794615831d0716 0x1241738f8b1ea6 0x17fe37986f90dfa) (w 0x1242ff8d6912d1 0x17fe37986f90dfa 0x26042b98a0d1869 0x13cc0808f4b133a)))) (q (q (q (w 0x3d940c2849301e2 0x124e17381850926 0x26cc4c0c68b1b21 0x28364ce8ded0ae6) (w 0x1bf40248d830bfd 0x3bb22ffc6f30df2 0x25a44db8e5d1f0e 0xe24385864714a2)) (q (w 0x3b6a528c2e70de6 0x1c3406281550926 0xc0c4db89391dbe 0x2dfe57889408927) (w 0x1c71c8f83048a 0x3140aa8f4b01f6 0x191c7088f3f0e1e 0x2dfa249c4f30926))) (q (q (w 0x8845068f3f1f0a 0xc741c58f69047a 0x124c7a989e51856 0x12417385ff14a2) (w 0x124e37986f90dfa 0x15740628f6b0275 0x21c6108f1f196e 0x21e4db88cf1372)) (q (w 0x26e40438c471875 0x21e6b489b7119e 0x1c3478f86511f11 0x26dc46789b90e16) (w 0x10ec22c4087810e 0x21e6b480868877 0x2bc4385825b1659 0xc746b48221136e)))))) (q (q (q (q (q (w 0x124c17380871856 0x1be437984f30092 0x1d6c57840498dfa 0x27544da89711e7e) (w 0x8ac5a6408791b6 0x245c6b4890e8927 0x12637986fd0092 0x17fe08c811f12b9)) (q (w 0x32223adc69d0c19 0x13e2332c27d0cca 0x9ba506c1150aea 0xcda528c64f058e) (w 0x75c563417d82fa 0xb0c3324b7f8aea 0xed40f883e1059e 0x4545bf4c3586de))) (q (q (w 0x7e46b385fe96ff 0x25c42d8886f10ba 0x32264ee88ae9877 0x33be38a859719dd) (w 0x2dc00f84d5012d 0x2841628249017e 0x3c4200fcaf106f6 0x39a261dc9711876)) (q (w 0x27541be8a8919de 0x165c7b84cef83e6 0x30ee0a08c3a9cd3 0x1c9c16386a30db5) (w 0x29c4ae4edf95e2 0x257278fc0ef01ee 0x167c43f4f4b80d6 0x358416282649ea7)))) (q (q (q (w 0x3d964da822f1092 0x3d640ad807512b9 0x8f45de89be9ecf 0x2bc44248f65003e) (w 0x7e61d81f911b6 0x3d9633986430bd5 0x21fc2ad867f1d49 0xbf479485950b16)) (q (w 0xbdc21f4f29845e 0x19fc123890504ca 0x8bc517872915e2 0xdf45f3443f8e26) (w 0x10d425281c097cf 0x91c0528f4505ee 0xa940e042f795e2 0x170478f887e886b))) (q (q (w 0x1b9439685550ab6 0x3dbc51082f705f2 0x3d9c07b895d00d6 0x37fc46d8f1103f2) (w 0x9f217bc22f17ce 0x2d6c4eb4f11969a 0xa9415489bf185e 0xafc13582650c7a)) (q (w 0x2944424804f139e 0xd44578820f027e 0xc0479a8b7705fa 0x72c03f88db09e6) (w 0x29464578ddb111e 0x26fa617c2111501 0xc54201823d1eda 0xf543d389f513e2))))) (q (q (q (q (w 0x273c00f81df057e 0xc0460983511eca 0x4042ff80f700ea 0x2f9c44784f305ee) (w 0x24fc1ca89b5045e 0x30fa00fc8db185e 0x7c45781df822a 0x7e46d8c2f127e)) (q (w 0x258217bc5ff05ed 0xbdc79082f906d2 0x1ac21f855b120a 0x275c79480f712ba) (w 0x13cc4968971003e 0x30bc4da8dff045e 0x303c788401f91b6 0x9bc1518af11a52))) (q (q (w 0x1fc32482f784d6 0x71427b443f845e 0x1ac7b78163137e 0x2b1a27bc95d0bfe) (w 0x5840b28101038a 0x15cc27b80f700ea 0x29da27bcdff045e 0x13c427d81138226)) (q (w 0x1f8c3f08a4d13e2 0x29642df856b0ae2 0x35c0e28417097a 0x5840b189bf1092) (w 0xd40358f6f1b52 0x1d1a2ffc95d0bfe 0x2bc40d781b11e36 0x1d4180816102ca)))) (q (q (q (w 0x275c38985ff01ee 0x10fc4b88dff09ee 0x2f9c447854b11b6 0x149c2a58c89045e) (w 0x223c21f801f134e 0x236c496895117ce 0x7e4da822f09e6 0xca40ed839519c5)) (q (w 0xdf449f888f1eee 0x6c6437835106e2 0x1b941758a8901f5 0x27540d8830105f2) (w 0x1bf44da822f0df2 0x2bc227bc86f0222 0x70a2ffc3011e4e 0x2bc41e18745056a))) (q (q (w 0xbac06280c705f2 0x166454485ff01f6 0x236c27b89d70e26 0x26d411786f913aa) (w 0x3de44df40c78dfa 0x3d942f689cf0c62 0x6c41808c0f005e 0x1bcc4378111045e)) (q (w 0xca420b8b4e920b 0x235449f89bf038a 0x236c57883711cfe 0x1a0478e4a778e26) (w 0x29dc6948a6d18ee 0x1c4c2cc8a891eee 0xc09e890513ae 0x236c49680c7000a)))))))))) (q (q (q (q (q (w 0x26d437c89d509e6 0x1bcc4b8886f0dfa 0x275448284f6818f 0x25c437e89b50df2) (w 0xca44ed413d8de6 0x13de1a88371127e 0x21fc13e85951de5 0x29b42aa855b0d02)) (q (w 0x223c27b8d29145e 0x4f44eb87131512 0x275446d80c7115e 0x44437e89b50df2) (w 0x31e379892d10de 0xfcc13e8e5b1e55 0x17b45a682eb005e 0x34a41808c0f05f2))) (q (q (w 0x4f6324822f11b6 0xe2c2b48cb90e89 0x3a5c5aa82b904ce 0x275c19481db19c6) (w 0x6c449f888f1eee 0x4f41a8837106fa 0x1be44ea80c70c92 0x44437e89b5045e)) (q (w 0x31e379892d10de 0xe2c53e820707c1 0x353c39c893f1092 0x1f8441780fb0b92) (w 0x1f5406b82eb0ef2 0xc0417c87d713e2 0x6c448284f91a52 0x44411788db0ae6)))) (q (q (q (w 0x26fa482c6f310de 0x15a420984170cc2 0x13dc74b8c5b115e 0x24fc43e888f0652) (w 0xdc41be837b06d2 0x3dba27bc11111b6 0x105c4df86311816 0x24fc19481e9169e)) (q (w 0x236c07d895d186a 0x198606b886f045e 0x26fc58b8a550805 0x223c31881dd0a96) (w 0xc0401789e70bda 0x2b224edc22f181e 0x1984457857503a6 0xbac4e784bb13b6))) (q (q (w 0xc0460782f91eca 0x8bc48289d709ee 0x13de379886f0222 0x104c3f68b2108a9) (w 0x15e462d877907f6 0x3ddc19485c90a96 0xdf449f887d111e 0x25c4324813d06e2)) (q (w 0x31c4d3852b09ee 0x24b400f886f0222 0x26d437c89d509e6 0x7e02486f30dfa) (w 0x2cdc13e82e91aa9 0x1f0c08c88a6818f 0x15e67ac88a689ef 0x73449c89c5114d))))) (q (q (q (q (w 0x17aa330c1e303c2 0x2cdc18049059c86 0x35a44db49c581ea 0x7c37c86fd13b7) (w 0x295637c8b3c93cf 0xdc478785ff12c1 0x31722ffc30106d2 0x29de124826b00d6)) (q (w 0x5641748a7d07d5 0xdc43868d0705f2 0x110c2b581129593 0x105c4ef89e10806) (w 0x29dc4d64113822e 0x27c456f81131d1e 0x12ec2df87e10fca 0x26744d9854b03c6))) (q (q (w 0x2bc449c8c211bda 0x13cc1808c1306e2 0x2f9c44488cf12d2 0x27863d8880c822f) (w 0x29de7478dfb1359 0x1f944f88adf0225 0x12ec0f185bf0fc2 0x37b456489b31272)) (q (w 0x2224610899d0a96 0x1f0c0358a7717ce 0x249408b80ef01ee 0x44e4a886fd12d2) (w 0x183462e82a91b81 0x31c6aa82490dd2 0x1a0c53640c786fa 0x87c06341179932)))) (q (w 0x1832063c63b044e 0x7142bc4a778d12 0x1f0c39e8ecb0742 0x45c17589ad1372) (w 0x13cc1be8d55018e 0x26744b4822d044e 0x31e6f689b31842 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(15,614072969614363113974894600244),(17,1044931881915957381),(19,1376313),(20,792726454291046533),(24,112163609419941),(25,5111761501465224958596606862622853),(27,1324087980348203017),(29,1612345848115683335),(30,3088665),(36,6752269496495165317172),(49,21763099804354644795244548),(65,294037199370835180202467677949806809055364),(66,1031423832416821381),(67,614073574520278516832366526536),(68,3166850113202627131669033295454382120826470417),(73,56825896815999337094086789),(74,5132043907440586469611377580548244),(76,31435281403777291066195976),(83,4503234736435614099234905578946695),(84,113260906021007),(85,7010587004609248796804),(87,16711999689),(97,15975019995365315346451),(99,23112771393442872460002001057885238265676747694135),(105,116010960257179),(109,15089819494548301324294),(116,8892344075504382976160),(117,108211847831768195266109472),(118,756691059329900678),(129,99136086640974748669124625),(131,1540282755445891091),(137,23112771393442872480314122431663831824793210642517),(139,9408979020254293754028),(158,626472621728732638758105849976),(159,7896021713497137275014),(161,9408830369026970452032),(163,8892393620598513279152),(179,9408708771837098868896),(181,8302021240249378193558),(185,9224371956933029240979),(186,75564874335441879278280851),(190,31435871731111196889497625),(192,67103352950413652806238343),(193,557135889458790364289495687303),(195,96717496956336108350971925),(196,1085497268072390852),(198,9408852906269715513494),(200,837758051981418645),(213,197370860912702),(216,42041865872275714446441564618491355158),(234,711654512695975969),(239,572004985794387999),(253,58337681405932862709162129),(270,32038674285319895036256262),(276,8560081978854747472005),(283,810742502202318980),(284,1026915284316102788),(285,1026919682631049348),(289,11953940565911115702276),(298,105014636109975),(299,1035923583082487942),(300,1035927981531652230),(312,307041168527758110209454997532),(318,102266259734690),(323,9335065917328345809041),(325,66800826099900788803485832),(327,99517749108884),(328,125355601207437),(335,210015244132399),(336,136905171460325),(342,227054990180374),(362,869296994543485073),(364,631422264494694302494345109649),(379,626467786025364097802358243464),(387,1062977070912282788),(389,160950945523586523114898718742),(390,11437256077716543168550),(393,11437733460926311882774),(411,1540278906014588953),(413,13208364209916567281737),(415,1878035133500973082),(421,8449514117048363720852),(433,869283799195951249),(441,869298643609600157),(448,864795044384989340),(449,1135012671898681500),(452,136904298799273),(468,1148524020670759074),(475,860288145685758111),(476,1148522920622260386),(487,136905372270677),(502,80273342496835),(503,7379269648765816537155),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(513,1540287703248609302),(514,12027664488512367419431),(519,112163609419908),(520,125358017388676),(522,1612350795918467145),(524,725166961448943632),(528,13503584176538181550126),(537,4503229787095005882048728666259588),(538,67101913924231918769062030),(539,963883583378350214),(540,1035941177416278150),(541,4706088545150464936051577227116678),(543,76473007604734096521314457),(553,9408979020801700700322),(560,15053020595190753755202),(562,923326993851793540),(564,932334193106534532),(566,986377388634980484),(567,119860593524899),(569,99135754550044025355288644),(573,8560262140434176327816),(582,13023910283276955811888),(585,9335097462319832473769),(586,13577312602189103489072),(587,7674638256168252850309),(630,119861130453138),(635,68914417101837637952241694),(639,136904566964336),(642,69521167678161807717236870),(669,5152286701149998147341654684778638),(670,67103352950436192794558599),(689,138553499295900),(691,7121289988698373578900),(695,29319587378422851043532808),(702,1540281106178498585),(707,105785658223679725256687646),(724,1017933926403367090),(731,12654903335411828523040),(733,2292179711696774801765023678332960),(739,84628017358723585962909721),(740,84628386334138555909193748),(749,15436906723),(752,16712081637),(755,8486358058452854882472),(767,77078356052833091903062164),(770,1076488417469587590),(772,96716463925153332906426393),(785,1080989263015518292),(787,1026930674324283476),(793,16712081639),(805,16712081609),(815,76171182140357687318487176),(816,8412530504126200815645),(817,8560262142083443769477),(818,631406246227570903356657623197),(823,20771479616327491572077834781940203566),(824,13429788191944442740780),(833,1080994217999302828),(834,1135039063399170237),(835,1135037413527748780),(839,18777597050402363529304283675741339692),(841,111225861386506744799559727),(843,42206883541955744334651728619371143189),(854,1144046262788341966),(855,1080995317645164718),(856,1144046262788145326),(857,1144045712428351662),(871,9408979020801700774050),(898,1139541013221933168),(922,1720444883556900943),(926,38387564200849228427763774),(932,136903627710633),(933,138550545711189),(934,1769950938648330244),(935,1787965337157812228),(936,106115489980583),(937,1751958533056086060),(938,1823994134176776196),(939,1842008532686258180),(940,6752323571581363339412),(941,8892375605650314879142),(942,1445708813008764960),(943,3547447),(944,1860017436120891414),(945,2576145827361938038853907807453232),(947,3318025),(948,3350799),(949,1769972931565568044),(950,12987079838376621506589),(952,96716463893624286150385689),(953,3449113),(954,12138101729434332725256),(955,3514649),(956,3547417),(958,3547421),(959,3383583),(960,3547423),(961,3252519),(962,12544222866020157857817),(963,12876304794493026664514),(964,1783483730447679532),(965,14942340130748496445506),(966,1819512527466643500),(967,1842030525603495980),(969,279805582297411222430007156758),(970,3449143),(973,1040433780048076967),(974,38387195238940657437827097),(975,106390158035979087915786269),(977,14093884489946423025695),(978,80273342496875),(980,2793793),(984,3547457),(985,3252551),(986,3285359),(987,3318085),(988,92368775725188),(989,1544768760807088150),(990,1148550411030347951),(991,15237582597774584889369),(992,3514697),(993,1026900988382969956),(994,14610298737421724516418),(995,900800198816596040),(996,80273342496852),(997,1134987379439861884),(998,84627500849877976820645893),(999,227055460081686),(1000,2892087),(1002,3514711),(1004,1071983720276877513),(1007,1143994578694602878),(1012,3514721),(1013,963850593599782998),(1015,3383655),(1016,3449191),(1017,3481959),(1018,16711868617),(1019,2941239),(1020,500916249433740747871160036878566971506754),(1022,819735405523927094),(1023,1035908187637710950),(1026,869299193432563872),(1027,3481969),(1028,8302007728900270194847),(1031,684627416702812184),(1033,3449209),(1034,118209782243481),(1038,1008886589873487968),(1039,810728206269186100),(1040,3416445),(1041,657604719426961424),(1042,14130714927699797540944),(1043,136900472864853),(1049,8892393616748611764393),(1050,1013430876934627488),(1051,572010484359241759),(1054,1008927827197288604),(1059,8855306449625140822032),(1069,8412530547011919970441),(1070,977347096280104984),(1077,9408978994412616089624),(1086,864776896871931929),(1087,1117012568181407864),(1098,711649014467035166),(1102,689133764974657566),(1114,14647012062339038109700),(1117,72846230253995843654844549),(1119,7268841412844082880644),(1120,9150409303414520447096),(1122,1148557009375518910),(1125,11437373174605389684767),(1126,9335097462319832539309),(1130,9408839372927153725590),(1132,500954135271504590834185972977202096439313),(1140,1724912745901907990),(1148,9408663730893022838934),(1153,475422778704764485921533329460),(1154,70126147164357731277897860),(1155,8006697660043565269044),(1164,93696436745360301518741529),(1166,136904567349449),(1186,1720444884026400823),(1187,9335178533160573698252),(1189,9408969986663605567636),(1190,1031423831812767891),(1191,9408663734191759048854),(1192,67),(1193,36573843258877928788131872),(1195,8892344063958369771673),(1196,15301812308),(1197,9408924972659309617328),(1198,1116972980930379896),(1199,1867897),(1200,77078356052838589796892830),(1216,38387564205356127059689510),(1225,981902380337037398),(1233,1008926177124515936),(1240,38386863152499239160307737),(1250,6678505071188846551193),(1252,1860056472676524126),(1261,1135044006637437028),(1262,3579082729297818148893),(1263,1540287703718486089),(1264,3023169),(1265,2892057),(1266,104465887043734),(1267,623976489928646156174087594036),(1268,1720444882952577055),(1269,12618009843414641926169),(1270,869294245831483545),(1271,9408812373322977894598),(1272,3383639),(1273,2810185),(1274,3383607),(1275,2547993),(1276,1265545583910117398),(1277,18740416487078581047050260),(1278,25691961310803128658108438),(1279,131401304367238),(1280,1071984270166614182),(1281,84628017358724685541613588),(1282,1720444884228038718),(1283,140203706269907),(1284,154487222747158),(1285,28412966746631784064270356),(1286,1540284404713578527),(1287,824258248953766021),(1288,140204713017564),(1289,3383679),(1290,689133764974641182),(1291,1540278906014588959),(1292,572008835561537558),(1293,69824827285535),(1294,1013428127551529110),(1295,1067421288924741716),(1296,8302007698110253547656),(1297,869299742987010207),(1298,7969862721992052097160),(1299,1121515614495211592),(1300,977365239832674376),(1301,977347095474798616),(1302,977365239832772680),(1303,140204712886460),(1304,136903694819497),(1305,9150310206077084893214),(1306,2555846082063747991168796903096350),(1307,1148557007965921461),(1308,100617461989524),(1309,3137889),(1310,38387564200849228897583136),(1311,631425892895669318738989457561),(1312,977365238222061640),(1313,12986944724889504325663),(1314,28412966787177375252815892),(1315,31133566520765789206003734),(1316,631421962337012868181298192534),(1317,1062977070777655460),(1318,3416405),(1319,8892344075504718184593),(1320,23112760238987050945138641540755158212688778813505),(1321,15200554017583746646048),(1322,16913301589),(1323,1589840493960421446),(1324,3579091739247999762464),(1325,8560329705973257527465),(1326,8523427204579471057065),(1327,8560329705974398525606),(1328,1445708812874547232),(1329,240188780329896536974230421536),(1330,14130642861308592652320),(1331,1040449724912705683),(1332,9187491976835109216406),(1333,9408884439714182586569),(1334,140204713017532),(1335,1013428127148531847),(1336,4685981958111276752969),(1337,11437526296993122934822),(1338,3137857),(1339,1044962122310926447),(1340,136905372664009),(1341,5866771764703841648776),(1342,869296994543542434),(1343,869299742986715220),(1344,76472859994752709825937568),(1345,869295345544487036),(1346,8892344074403931488409),(1347,500954135271504611083693451522241779335200),(1348,1139548159779184797),(1349,1139543212245614780),(1350,139104060145843),(1351,262470492037476332793191841836),(1352,968374537145360519),(1353,103366241001619),(1354,1085473625820594345),(1355,7933005284632488460420),(1356,1139548159443738805),(1357,1148524019664019609),(1358,139104999931965),(1359,9408978994412616229012),(1360,1139548159443640477),(1361,9335043396581027332258),(1362,689132662241525788),(1363,103366375415956),(1364,105015844151461),(1365,1139543210634739869),(1366,977365239832690760),(1367,1139511323186667668),(1368,855784546259771542),(1369,127554691555464),(1370,36573843258876829008003104),(1371,8449622213886123122823),(1372,16711999717),(1373,8191327264456335212694),(1374,1139534415481462938),(1375,9335065933273479381197),(1376,8302007725051375820960),(1377,8560158544446727987336),(1378,1445725306958438462),(1379,3579091739247999451158),(1381,10939973686),(1382,131403921899695),(1383,8892235973167320187016),(1384,1139516820409262233),(1385,106389051217826614903808017),(1386,10367362937489166041120),(1387,4685968447312595968073),(1388,3137879),(1389,84626873656075871068520467),(1390,96718751334929821528752159),(1391,3449161),(1392,1031427680908943508),(1393,1148555360108077278),(1394,257520848090832965900962103304),(1395,140204713033950),(1396,170982581846078),(1397,38387564200849227957657625),(1398,76171182117838041390874820),(1399,1026924081684324520),(1400,1139514621721690274),(1401,125354526810136),(1402,1139531116677685405),(1403,9335097462319832735940),(1404,11806767423241975103520),(1405,9335097462319832735908),(1406,1139534964633067667),(1407,1139514621251829917),(1408,194072325898302),(1409,534855084039823469914153320502),(1410,5152281742740121736583994464714894),(1411,2810167),(1412,136904701182037),(1413,981897982156111924),(1414,1139511323186667653),(1415,1139534965237235890),(1416,12987016787982039982112),(1417,8892199938872273272989),(1418,13023694084103609974816),(1419,12987016787981905764384),(1420,4685909894469454970912),(1421,1148548761561579679),(1422,869291495978688669),(1423,12987016787982039646225),(1425,5131994381678839590510823631749270),(1426,76171219038349435975631020),(1427,1017933926738911410),(1428,16913301625),(1429,1531305793096949828),(1430,103366375415972),(1431,33249297426092078395867158),(1432,66497856896837421320347788),(1433,69218973103236599478550661),(1434,869298644079460514),(1435,851279847053607069),(1436,3023201),(1437,279807093712985204193264795680),(1438,138553766936661),(1439,139653278580821),(1440,15302197333),(1441,12080971861),(1442,103366375415941),(1443,38386530966984125631946777),(1444,1265564827779727392),(1445,240188175866946180767973277704),(1446,9335097462319832473764),(1447,26296719373020321737285652),(1448,1139540463197888669),(1449,7933005268139210096788),(1451,160950945523554989120541605908),(1452,11437274089914821238809),(1453,140204713033918),(1454,15301845076),(1455,62870636594528677679235088),(1456,16912121909),(1457,1139548159443738781),(1458,279803768798001336046537932822),(1459,13024468731280420044880),(1460,136904768675993),(1461,13208332683068834390054),(1462,136904701452441),(1463,4868332964281059952614886513688712),(1464,7969709596305985249416),(1465,12101681162682389569606),(1466,1544788004811014224),(1467,8301940149613870915732),(1468,240188780588218512398285537311),(1469,68010194889103605864071327),(1470,15033409632),(1471,3579082729298489434143),(1472,824256600089026713),(1473,1085498367650930864),(1474,7896030720146971803800),(1475,7121298995897762578577),(1476,76473782512126769952628914),(1477,702645114888167556),(1478,1148548761964232863),(1479,77078356084364336608592032),(1480,9408839377326408302754),(1481,16711950551),(1482,139100369068205),(1483,62870636662092569238446216),(1484,1720444884228038750),(1485,111225344864159682557190192),(1486,3137895),(1487,628942455813065196065067876502),(1488,1121523316177813670),(1489,963857191877664901),(1490,999917878961823879),(1491,8302007728900404797638),(1492,1013430327178879174),(1493,972895730300788883),(1494,972895730301067411),(1495,9150553435095270719608),(1496,9408965501208202059959),(1497,711616575517696023),(1498,1148555359033999519),(1499,125357211164736),(1500,136904567357641),(1501,136904567431369),(1502,38387564200843729929814038),(1503,1697904892972556313),(1504,2109568691251538281200733216997384),(1505,109413689344135),(1506,74960337616136971368841336),(1507,628946084066479763372562038950),(1508,34156213174255431560069158),(1509,6936800029964013731925),(1510,1612380483202383975),(1511,972869339471618183),(1512,7969808689242353901701),(1513,1720444882482815007),(1514,9408924951217087725728),(1515,8301904128514037399709),(1516,9335065929974206242976),(1517,70126110225837986101665990),(1518,8892344072205848141984),(1519,8302021240249377882269),(1520,100617259638807),(1521,972865490711134341),(1522,136904701681880),(1523,1139510222534189209),(1524,869294244757758097),(1525,15302295673),(1526,1148557008569901229),(1527,138001327235220),(1528,368935450556524960226581094422),(1529,9335137974922383736992),(1530,1040435979809603759),(1531,8302034751047723122833),(1532,1867944),(1533,75564874335441879278280861),(1534,210562785665046),(1535,1148524020133937318),(1536,103366240837765),(1537,5131994375935777747448446611333268),(1538,2064505),(1539,1139548160853319868),(1540,1080990362929848404),(1541,1044962122310688903),(1542,9334921795541790883988),(1543,124807187701924),(1544,972895731106570390),(1545,124806717800596),(1546,1148555356685082799),(1547,9335065929974206136480),(1548,8892402626148500578480),(1549,1067447680156934276),(1550,8892199938873548357792),(1551,1040432131183132807),(1552,16711950489),(1553,1139548160853319900),(1554,1031423832416747653),(1555,1121515618656649288),(1556,1148557005482770607),(1557,100617462079638),(1558,314470018906806646048475709472),(1560,70126220906302428157116551),(1561,9408852906269715611798),(1563,8191178623676855869590),(1564,869295345141809302),(1565,614086268241384489682369183816),(1566,136904768676041),(1568,76773873919511505545642132),(1569,1720444884026351671),(1570,71939277553794800009076881),(1571,9408978992213727289506),(1572,9408911438768468492450),(1573,8301904124665948029087),(1574,85772108734599),(1575,314466089898014497342797111321),(1576,1139516821281816738),(1577,1135011022027219100),(1578,9408978994412750372918),(1579,9408924967160610390178),(1580,1148518522240098457),(1581,215427259092119380839597580313),(1582,616563963369094323334083297414),(1583,1130533264211607716),(1584,9408839372378203242655),(1585,11437260579116945711126),(1586,9334921796641772290208),(1587,11437553313092724842521),(1588,106389641527147772022104089),(1589,5172633493913001082869988163313719),(1590,7047444454062500708488),(1591,103366241173637),(1592,76472970675217152016138400),(1593,6235715653377287422097),(1594,1080994217999442085),(1595,140204712902846),(1596,9335079442970970595496),(1597,1085497268138287153),(1598,711638565750562871),(1599,1720444883154198590),(1600,123314603042287727034376258),(1601,6678428501746964791380),(1602,1130522268155822230),(1603,12986944727088862855199),(1605,124521757767283154895495197),(1606,968373436358566035),(1607,4685909895569302077472),(1608,4685909893919564873760),(1609,11437260579666835742739),(1610,968380035039117471),(1611,968380035039142047),(1612,140204712763580),(1613,12987079838376621940768),(1614,84627943571735746252578835),(1615,1080994217999442092),(1616,77078356169944824760729720),(1617,139102986404027),(1618,9150589481488032718968),(1619,614083549412853626103112319096),(1620,14942159953224739758086),(1621,7261716721353962852079568195297384),(1622,12987016787981436035104),(1623,11437260579666835791897),(1624,16913301588),(1625,7969961827575153287318),(1626,9150553421901131186296),(1627,1148557008301383839),(1628,1139542110049312935),(1629,14093884491596093202487),(1630,1139516820879220884),(1631,12752183459),(1632,980480551227314684194674253890),(1633,1139516820879220900),(1634,168797668150216573936684183442075429158916),(1635,9335083949869669654692),(1636,9335043396581295685780),(1637,9335043399330074755220),(1638,154489504727096),(1639,6494015113553259995281),(1640,981897982156251301),(1641,999917878962176135),(1642,8523251546600273993878),(1643,1026940575633997924),(1644,7932955736241568268447),(1645,1148557009375469775),(1646,1148557009375109293),(1647,65894390187793823386845316),(1648,77078356138423475190014114),(1650,9335169515514481582200),(1651,1860020734723022870),(1652,8892375604550803300525),(1653,9408924975956904779938),(1654,999917878961037335),(1655,337600155543030895469460037365098485874808),(1656,1139543212245352635),(1657,77078356138423475055640735),(1658,8412562074958963245224),(1659,549710667370013839713662861458),(1660,122408425186410819356295234),(1661,10367349423391681855510),(1662,119688342092277903713206338),(1663,1004420922860011550),(1664,77078356079855239423131810),(1665,12987070831177568362525),(1666,1085473625552068770),(1667,12617949347),(1668,9408979020801700700329),(1669,138000857333908),(1670,995384038536683655),(1671,869294239522209808),(1672,8191327264457945718919),(1673,1445689569004937238),(1674,70125667467949770584162437),(1675,846779546430898324),(1676,70126110225834137407783044),(1677,15237582597774652137494),(1678,72846340893919642727358599),(1679,8191327264457945768071),(1680,9408965509455546138830),(1681,9408979020254428250318),(1682,314470925933212750347128668192),(1683,8191327264457543311495),(1685,38387564200849228897681440),(1686,72845455265533977341075596),(1687,77078245457959032194351263),(1688,75264524651116067173351576),(1689,1040432131183337631),(1690,96717644530285399425548319),(1691,53198639737299335484866695),(1692,38219666111918883185151430578186289254),(1693,11437274090465717903382),(1694,1396151622303997977),(1695,11437445232199427612719),(1696,11437445227251557908487),(1697,12986944721041146249247),(1698,855784546461147305),(1699,1148538315999994054),(1700,1121527164670107874),(1701,16711868569),(1702,3088737),(1704,1376377),(1705,8191322758108935348359),(1707,8302034751047723458720),(1708,8302007724501753921695),(1709,1474728),(1710,136904768757975),(1711,9335137996365948010660),(1712,6678482547141717557264),(1713,76473118411324069437014148),(1714,8302034753247350349981),(1715,7969898762884168753285),(1716,16711983273),(1717,2031784),(1718,1860056472676524094),(1719,9335178524913900683425),(1720,5132043907440770905526367662899344),(1721,16644374613),(1722,136905372770520),(1723,100617462005910),(1724,16644374581),(1725,1540300897387995167),(1726,9224389970231691722898),(1727,16912810069),(1728,84627500849877976820662289),(1729,16711753897),(1730,1376381),(1731,2064552),(1732,38219686411668413205998678092641648788),(1733,569520428118590078569229238409),(1734,7969817696441138839687),(1735,34155733495849772466307094),(1736,38387453524891684802379814),(1737,8191327264458147291289),(1738,1697910392141512736),(1739,7969808679346279424133),(1740,1860043277261791305),(1741,111225344855152483302244369),(1742,63778253305456582278062212),(1743,1376309),(1744,1376357),(1745,2039913),(1746,8486475169636828758163),(1747,7969714103204348756103),(1748,972864940955279495),(1749,14093884491596093440062),(1750,115457101755155197662339103),(1751,279807698175895011507852148768),(1752,6235720156976914792583),(1753,8153897781426361991190),(1754,972865490711117959),(1755,1040457421158686884),(1756,136902687924377),(1757,62870636653085369849487496),(1758,1139516821281767452),(1759,9335178527112722612397),(1761,8191322758109539254407),(1762,58337607564905675761115289),(1763,139102986592444),(1764,226507516346424),(1765,76473782453540939986329746),(1766,1139548159443738797),(1767,1130525566757953671),(1768,96716463925156082222342169),(1769,8117436686676624883865),(1770,96718751334932021088870425),(1771,11806208974138932191257),(1772,8892402629995650343087),(1774,140201759989950),(1775,11437553318590484504598),(1776,111225344864159680946511889),(1777,999919528296767623),(1778,136905372663977),(1779,136904701575337),(1780,38387453493361538668937248),(1781,1396198901773959223),(1782,16712081577),(1783,9408979020804116619421),(1784,1085497268139319472),(1785,8892393620597305114799),(1786,96717644530288698296041501),(1787,534855084371945943980223701127),(1788,8154330174825319137437),(1790,999919528296767638),(1791,1031423831812808851),(1792,8892344063958235553945),(1793,7969898751338826875015),(1794,8301940157310452310151),(1795,15975173134797358104608),(1796,1148557009375502556),(1797,1040432131183288470),(1798,9371954918370355814558),(1799,136904567234713),(1800,1031424932129874068),(1801,71637415128356456089854150),(1802,119860593524820),(1803,815235655193903188),(1804,981897982155882520),(1805,1013429776953188487),(1806,1080990362527146057),(1807,9408979019151762096290),(1808,15237402452140289875993),(1809,9335178522162974015650),(1810,1117003217701371920),(1811,12986944728737324982289),(1812,9408852905718818726041),(1813,131957436235919),(1814,1540300898059345942),(1815,1860056470931382303),(1816,16711950537),(1817,3874408230946910919270644692721797),(1818,869295345343258793),(1819,7969961829224420925593),(1820,8560104494653659848837),(1821,572004985794191385),(1822,100616253898804),(1823,58337607533374980677165209),(1824,846776246755074181),(1825,130305551278212),(1826,106390158108042179981795401),(1827,1031430430090764457),(1828,104466155495590),(1829,1139548159779242141),(1830,4685909891719199383574),(1831,4685909891719199383577),(1832,62870599741582824055120008),(1833,999917878961578119),(1834,1080994217999302833),(1835,7969754636150751002757),(1836,9335137996365679403184),(1838,9334921796642577686697),(1839,123314344747336099095494722),(1840,139102919237789),(1841,139101979844796),(1842,121509458256037),(1843,1540278906014343187),(1844,8892344074404334141599),(1845,1148557008368713906),(1846,1139543211641315501),(1847,4868365156464516008258654713487513),(1848,98966516703367),(1849,11437373169657520111635),(1850,7969961813278951940243),(1851,45640750174646680762785830),(1852,126459139039334),(1853,1144031963700273247),(1854,136354743689336),(1855,9408965504507206557855),(1856,136354475253856),(1857,8523409192380991725769),(1858,68010268423848631332905102),(1859,9335178533160036696237),(1860,1693419987928686648),(1861,1585320401457225760),(1862,136904567357609),(1863,1121524411662123108),(1864,1121515609998917656),(1865,38387564200851427920691238),(1866,28412966746644428917776404),(1868,626473226634503924777362038946),(1869,262470492037476332790507159556),(1870,999917878961954963),(1871,10201538584),(1872,10201374744),(1873,9335115473968086614172),(1874,139104060407987),(1875,85765463941141),(1876,8302025743298779947161),(1877,71939646596761015184359593),(1878,119687567288493311217205314),(1879,7010587001310781128854),(1880,1031423832416788613),(1881,7969912284130894413977),(1882,1071984270166999175),(1883,972865490711109768),(1884,99135754595085519656919108),(1885,15237402448841687744537),(1886,112163609419925),(1887,623979815102177205570130706585),(1888,1540287703248461831),(1889,1720444884026400827),(1890,1661898089072222270),(1891,2576145827361938065877154839117872),(1892,1035941177416278183),(1894,13577312605488242360365),(1895,15237506058024617959497),(1896,12986944723789992796192),(1897,614086269754247217544588099729),(1898,13208620918393929523270),(1899,112163609419913),(1900,111225344837124888237309997),(1901,76471679358095995268432018),(1902,111230030337156604477898832),(1903,5132046383623634482143119891832994),(1904,111225344855152482161532945),(1905,9335137994715271078064),(1906,1139511323186667673),(1907,1139516820744962208),(1908,5608377720134768689176),(1909,1148524020133937302),(1910,869295345343234198),(1911,9335065917328211706009),(1912,59847953106111429574983815),(1914,1540278906014588947),(1915,1148555358832697527),(1916,1130533264413204676),(1917,1148557008704356527),(1918,122105418783589787358388268),(1919,6420241645857945133211),(1920,76472970675221001179300000),(1921,9335079428127093751968),(1922,1035947774888738918),(1923,69823436013043914066395305),(1924,9408708775685590892704),(1925,58337644489923968843964578),(1926,9408708775685389566112),(1927,12148039828),(1929,119860593524904),(1930,7121298998647011426464),(1931,9408978994411810865312),(1932,1148550411030225055),(1934,9408699767386824523935),(1936,631425892784853725417055871134),(1937,77078356138432821441503394),(1938,5756032705080064180249),(1939,1148557008099991711),(1942,1139531664957284500),(1943,77077212129509544016732310),(1944,819738703185846329),(1945,1040457421158785193),(1946,8301940149613401129108),(1947,53199193144132843315757192),(1948,9408979009255553384605),(1949,1085469776657326242),(1950,5131994375935408803559223275454609),(1951,1031427681043259561),(1952,77078356138414129206861986),(1953,846777347407716521),(1955,8892402623947866505385),(1956,37222765392544992020978127761417830536),(1957,74959636504734939191738488),(1958,9408708772936878989472),(1959,869299743725289634),(1960,9371648620262064889941),(1961,77078171589909150117912696),(1962,16711999657),(1963,69218419633349396719222920),(1964,6235720160275651002503),(1965,7121303497298836471967),(1966,68009198634299442997772447),(1967,76472859994757107872448671),(1968,76472859994756558921998496),(1969,596741507091464576815783280772),(1970,9335137994716478775460),(1973,824244503850426503),(1977,108205613165573941303795816),(1978,55314924076484029475733663),(1979,9150287705672744869909),(1981,7139962825381313670526424177975326),(1982,8264843990133075779605),(1983,5829873772402676318229),(1984,9371770247692936200340),(1985,7121294493398921978018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c9a2bcca571c89 0x45c52c8af10ad2 0x26cc2bc89b90cc2 0x105c747870a8af3) (w 0x152c4ee88a70af2 0x3d406345799bda 0x30844ce85791112 0x31e4b48227043e)) (q (w 0x24922bcc8011bc1 0x12408986fd018e 0xbda063c9e7003e 0x103a089c22f1566) (w 0xfe46b142f795f6 0x37fc089807500d6 0x7c0638647045e 0x31e00f8db913ce))) (q (q (w 0x2b5a330c6f9136d 0x2b6450249e78d16 0xdf45f74a578806 0x37b44d94a599512) (w 0x2b267aa89ad0d16 0xc3c54c83291271 0x1d04573838b0b82 0x2b244dc870d0e26)) (q (w 0x1d7c3f9833b0d12 0x26b420187d70fa6 0x1c322e0c1111eaa 0x21942e087d38a52) (w 0x295437e8969124a 0x31c00f804909e6 0x17ac0178e428093 0x1be449740c78bda)))) (q (q (q (w 0x7c6b480488b83 0x1fce37e899c8093 0x122497c6fd1249 0x19ba00fc01f1b06) (w 0x1be44a040498cda 0x29564f083d68cdf 0x226644c83b50e85 0x35a4487c6fd121d)) (q (w 0x7e379801f122e 0x26d2564c55d19dd 0x2b540a64ad78dfa 0xf5a56ac05f057e) (w 0x76c4fd4ad98576 0xc3c3e88c689643 0x2d5635587468fa3 0x2b525f7c7131769))) (q (q (w 0x15746b24ad583ca 0x30d62918de4985f 0x22f261fc4c91dbd 0x1ac1fc48bd9506) (w 0x190c0898f6500ea 0x2b9a541c22f1bfe 0x18c40634c898d4a 0x105c4df85d919c7)) (q (w 0xb1c60c4cef92e2 0x101c2f84d298d42 0x2bc46034d4f8cea 0x3d4a694c7131a52) (w 0x14dc2b04d558b4e 0x2b8460780c69ac7 0x370632885289acb 0x3c326edc6fd1365))))) (q (q (q (q (w 0x37961b88a9f02b2 0x22662b485751131 0x1c5c13e879b0eb5 0x1eec2014dfb8dc2) (w 0x390e380801e8f77 0x52a349c2bb0d25 0x38ac3a3414b80b2 0xedc7574e5b8382)) (q (w 0x6ae0d585fc9d1f 0x110a74bcbc307e9 0xa8c12c49f393e6 0x2dce5b9815a9d5f) (w 0x1b22765c23d0621 0x26276fc4af0572 0x2dd44ef4099882e 0x13042df4b758976))) (q (q (w 0x2b047004ef383ce 0x2922560c4d712ae 0xc8247cc8f904e6 0x286c4574a49877a) (w 0x133c36f4e01925a 0x3c462c5887e9e1b 0x232a78dc1d10291 0x291250bca17160e)) (q (w 0x107474d4b078aea 0xafc1eb441d883e 0x28c05f4e9b83d6 0x7ac3ae8e9a9e3f) (w 0x156c43f4f278982 0x155443f4f298aaa 0x21745ec85d11ab2 0x21745ec4f2b92e2)))) (q (q (q (w 0x21fa7a2c9a712e2 0x366a7a9cd590b1a 0xe3477e4d9b857e 0xd945118f149dfb) (w 0x3c560fb8e3f06ea 0x3caa79cc55d1e71 0x3cae4d3886f03f2 0x3d9661186e11ec9)) (q (w 0x3d4a7b3c3991b55 0x25c442e8f2b1e8a 0x3cae4d3886f03f2 0x37ca7a9c68114d9) (w 0xdae1b58aff1e76 0xdac6788f3b1be1 0x29121b5c6430ce6 0x381c4064df18b02))) (q (q (w 0x101c77c87289c0f 0x43478d4ef98cfe 0x23e609088f89e37 0x15cc08a8bfd0f45) (w 0x3d6e7ad83e497fb 0x37063858dc10e19 0x7fc7af8f5b07d5 0x2a8e1528aa29eb7)) (q (w 0x3d7e4298c2111e1 0x222e4408b6d1115 0x1aa425484ab1609 0xad429d8ba08d53) (w 0xad635882af0566 0x1c3429dc52511d5 0x3da65f683a896db 0xa345364f6d8e86)))))) (q (q (q (q (q (w 0xf9446189750752 0xddc56882030a4a 0x33aa445c88b0e1a 0x220432b8ad10da2) (w 0x1c2c29288c312ea 0x1b4644585f30e1a 0x2fb41bb82031e11 0x149446189751102)) (q (w 0x2b42368c70d0da2 0x222e32b88890daa 0xea400882231af9 0x1c4c101855907ca) (w 0x14dc63b4ceb945e 0x33ac43b85610752 0x28bc4458bed0bbe 0x30843858a6d1932))) (q (q (w 0x1cfc3668d208bbf 0x28bc2b0846b0a6e 0x21de3898a6d1932 0x177c36a85dd0cad) (w 0x29b443b818515a2 0x31da2efcc210e16 0x1b5638987410952 0x214a445c37111c1)) (q (w 0x14a2675ce4316da 0x3034796870d0b96 0x2a3242ac85110aa 0x2a3618082fb0bca) (w 0x244448689e71229 0x17843168a8d1afb 0x3c26610870b1682 0x246c37e8a8d1371)))) (q (q (q (w 0x2154445870b1e12 0x31e242ac43d09e6 0x3c261b88c710b96 0x3b9c1f28b951445) (w 0x3dc678088e09edf 0x9f438b82e91711 0x246a5c4cd07172a 0x17843168b891afa)) (q (w 0xf941f582a51ee2 0x30840ac888b0e16 0x33ac42a88530e1a 0x17fa42ac7011c86) (w 0x3c0429b829302b2 0x18b42b08d01022e 0x114c43b8a6d1932 0x230c0c28a3706e2))) (q (q (w 0x1ccc38186d1120e 0x1c2c38685250a46 0x564180890e8da3 0x45c146829307d6) (w 0x29b42ef862d0c66 0x1c2c386852509e6 0x277c0e285b68bbf 0x245448883e90976)) (q (w 0x1d0436786a70552 0x31441d488990a96 0xdc445c890d10f6 0x1b442ef837506ee) (w 0x1c4c774870d0a46 0x390c38f88550e66 0x14dc69045b78e02 0x2a3407a856108d6))))) (q (q (q (q (w 0x18b43898c990e5a 0x390c2db88e48bbf 0xad635482b48b6f 0x13cc354c0af0fa5) (w 0x1b3e2d885b70282 0x1b463858d310e19 0x1f4e2d8814109e6 0xf9441c81c5163d)) (q (w 0x27c41c58be90fc2 0x2ff427c8a19112e 0x23ec1b8868b0222 0x238447a88b711c6) (w 0xc723e9c5730fa6 0x3ec12b8855818a 0x31e40ca8d0d04e6 0x32f46388cf5168a))) (q (q (w 0x21ee1b88d0705ce 0x1c2c294864511c2 0x1b3c38087d30e1a 0x50472184f30b62) (w 0xec45c446cf8b6e 0xdc40ff8ee707ca 0x225c1d087ba8fa7 0x23ac31687d311ea)) (q (w 0x444386851f1e12 0x22dc47888e30e16 0x1f4e013870111c2 0x14a4057864510f5) (w 0x2be385870d121a 0x2d1405582331e9d 0xb9c65e8cc31e12 0x1c3447088b706e2)))) (q (q (q (w 0x1b3c38087d3015e 0x16dc0a08e4309e6 0xc643a885e68157 0x1b3e3228528815f) (w 0xa3431c8df910ed 0x1c3231cc5290526 0x1a0a367c70b0d9e 0x29b438686cf0c72)) (q (w 0xdc438586d11932 0x1c0447089010286 0x504721871f09e6 0x50e2d880ab0b6e) (w 0x1c342e58b8f1e11 0x23c438088e1146e 0x2ac0a18901116e 0x3d4c63040ab9c86))) (q (q (w 0x50e63b83c315e2 0x2ae72180ab11c9 0x29b41f2828d0751 0x16de1bb820315a2) (w 0x1aba31cc6fd135d 0x35a447b46cf855e 0x368c05586fd135e 0x1b4633d83a88157)) (q (w 0x288a29dc53b10a5 0x1f4e39583e30cf6 0x1b4646286d114d9 0x223a43bc53710fd) (w 0x18944e7487b8a96 0x8d42f6488b936a 0x31441f348998816 0x334426286de87cf))))))) (q (q (q (q (q (q (w 0x17a438a8d05080e 0x29f413646df8bd6 0x1b8436f48c39566 0x1b7e3398c0719e2) (w 0x2aca462c6a716b5 0x1a9c306490780fe 0x29f43cd8266921b 0x1764723822f0926)) (q (w 0x245615486ae9223 0x30e2559c701122d 0x2aca58fc1f70242 0x22c0444b898156) (w 0xdc45594089831e 0x63e5e3860e8117 0x245c47e813d15ad 0x2f1e05589710e02))) (q (q (w 0x31441ba83a91189 0x2ac0458bc6918b 0x1b7e32086de8117 0x3b8a5e3ce5d1e9d) (w 0x10c0404bfd89ae 0x2400787c68103 0xeb465f4c618026 0x22e379808a98e3)) (q (w 0x34125c4c6f31711 0x8bc6b24cbf99e2 0xdc430a8ad719a3 0x390c045843d1712) (w 0x1bcc05589c711fa 0x9f43cd890c8117 0x2bde2038af6921b 0x2ac04586f3127d)))) (q (q (q (w 0x2ae1668b968117 0x1d0a166c6a30dad 0x387c1dc869f10ee 0x29b4396867b0cf2) (w 0x387a351c71311b6 0x13b2366c67b0d9a 0xeec78e44ed8a72 0x21de2ae8a2e8a73)) (q (w 0x2e2183c62b060d 0x1abc5ad4b89898e 0x2e415382e2972f 0x157c39442a78182) (w 0xad415042e38cfe 0xad60f48e948543 0x105c4ef84ef13e5 0x251a277c4bb16ea))) (q (q (w 0x1b545cb49df88fe 0x277e4ef872893e7 0xf42524c2511491 0x1a343474b9793c2) (w 0x1344048848e8d1f 0x123e33f84070abe 0xf62675cf110ba1 0x3a0a3aec1eb0eba)) (q (w 0xb9c7584cf58a26 0x353e3208d4e9a63 0x33ca29ec51b0a79 0x88c5c24cf38b4a) (w 0x199659b8664970b 0x3152589c20b1625 0x3740614c558606 0x3762908ac08187))))) (q (q (q (q (w 0x2c0a3accf0f0eb1 0xb9c7904ac18606 0x29e00580a69607 0x38fa4abc9571cdd) (w 0x196c0244d6583ee 0xfc61f8841c8093 0x1a3a20ec6311221 0x3c3c620468f8cba)) (q (w 0x26c619489b09223 0x2a4a04ac37d0129 0x186c19d4c4186fa 0x35f61b88f608677) (w 0x388a053c46b014d 0xc6a6fccc771df6 0x8cc07d83b7018a 0xb9c5968b4505f6))) (q (q (w 0x2b2c0aa8b849c7f 0xee2737c3031c7a 0x39bc6808c471ea6 0x1c3461485e70782) (w 0x2404614c2e705e6 0x34065848b4309e6 0x2d02737c14312c1 0x2c1c2b488970286)) (q (w 0x22dc013808b056a 0x23c45dd8b40960f 0x23ac4718853160e 0x2db45a18d011202) (w 0x3a0e2cc814296db 0x23c40ed8a8910f1 0x1c4c0458b07169e 0x50c44b4b07804e)))) (q (q (q (w 0x2dd40a1cb7f0ad2 0x177c1be88790a96 0x1bf447985e111f6 0x214c610870b11e2) (w 0x238c45b8417160e 0x34044808b6d11ea 0x177e5a1808b1612 0x1cc2583c6fd12d1)) (q (w 0xdf42ae8b2d0bca 0x2dd60fc8d5896db 0x27945788bcb076d 0x7a450581011856) (w 0x9c71888f10ae6 0x27e45014b7f916e 0x30bc43c81db1797 0x286447885690a3e))) (q (q (w 0x238c1ca81111c9a 0x22c6f8889716fe 0x383c5a04b7f804e 0x2d0c4758b7f10a6) (w 0x8f45de4b7f8bbe 0xedc61583190202 0x209a5dec37b15e2 0x23ea413c57314e2)) (q (w 0x17845b68e3f177a 0x214c6f888971682 0x209c4788c210e16 0x238c1738b0911ea) (w 0x2c2645b80270116 0x20e40fa82a11681 0x225c31988fb1e4e 0xad4080811510a6)))))) (q (q (q (q (q (w 0x13cc47885731c9a 0xc0c0138733079a 0x2db60458b09072a 0x19fc5dec4cb1e25) (w 0x157473087310ba6 0x27d41894c2f86fa 0x280c209876f1742 0x30bc43c81db18b6)) (q (w 0x23cc2b4883903fa 0x44437e8a1915aa 0x286c44b8b6d072a 0x9c045863311f6) (w 0x2db42d88f5f1612 0xc4c41388f48627 0x23cc52b8704904f 0xdf42ae86fd0e62))) (q (q (w 0x4445a781db10f2 0x22c5848395004e 0x23c418988f5082e 0x30844294313904e) (w 0x2dfc41388f10626 0x390a189cb430bbe 0x1c2c30a8647135e 0xc4e18985df8dfa)) (q (w 0x1c160f2805f029d 0xfaa15ac3290569 0x2aca413c72b1caa 0x1b843974a198626) (w 0x38241b58ce494af 0xe2c4f2436b91b6 0x1f840808a130e72 0x152c0f1879f158e)))) (q (q (q (w 0x15cc50c8ee5111e 0x2c26045831313ae 0x1c7c21e86fd010d 0x2db618988fd1432) (w 0x33bc1be887b1631 0x26d41178e111e7e 0x21bc0f489d70dfa 0x286404583131612)) (q (w 0x24b44d388fd16da 0x1c7c564487b8626 0x2c2618988fc9593 0x76c4578ac9111d) (w 0x3ca2564c86f03a2 0x8bc79f8f65187e 0x1bf44da8b0911b6 0x21ec189892d1432))) (q (q (w 0x189400f88fc90f7 0x10f404388fc9633 0x1bf44968a190e3e 0x338c7084b6d8626) (w 0x26fc2ec88fd045e 0x2dfe4b889d714e2 0x187c5788d33137d 0x22bc47e8e431e7e)) (q (w 0x236c4e38b7f0b02 0x286449682e713ae 0x1bf44da887b139e 0x21ee1898b6d12e2) (w 0x22c43789b113ad 0x26d24d8c31310f6 0x1bf40d88b09027a 0x21ec50c886f0222))))) (q (q (q (q (w 0x23f209ec31313ae 0x4f437e89b5087e 0x4f61898a1911b6 0x1bf44da8a8311f9) (w 0x15cc4d881b19432 0x26c618989d7134e 0x3b5a5b6ca8315ad 0x2dfe799811315f6)) (q (w 0x26d45d0c5d9045e 0x23f472186150c4a 0x26c44e7873d137e 0xe5450c89c7134e) (w 0x25c44eb808b10f6 0x2f2a39ec313027a 0x13cc4378ac90222 0x22c43d83951432))) (q (q (w 0x1cf639e831313ae 0x398c36b869d15e1 0x17a411a840f09a6 0x19cc31585d9060e) (w 0x273c0d8873c89a7 0x271c58c41b18626 0x2dfa39ec97105e6 0x185430f89bf0bb2)) (q (w 0x26d447e8e43045e 0x28644e381b10e7a 0x6c6189813d12e2 0x1764799807505ed) (w 0x26d44df822f0226 0x2db44e786250c3e 0x9c4378e430c2a 0x4f44b881b10652)))) (q (q (q (w 0x22c18989c710f6 0x3c8c70f413d9432 0x6c666e88db0d46 0x3a645788d551e31) (w 0x1c4c46d8641180e 0x34ba17bc97115ae 0x45445786a39aaa 0x6c44968cdd0e26)) (q (w 0x1cf646d88fd1e82 0x286409e82f7139d 0x34ec45742f78626 0x13e43eb875f05ee) (w 0x273c39e81b1125a 0xc4c0458a19027a 0x269c6948ad68e7b 0x1cf417b88af0aea))) (q (q (w 0x4f44e788db12e2 0xbde18988fd1432 0x3d0466e87130d45 0x2db443746a391b6) (w 0x1a8c4578a450e7b 0x4f44e788fd0116 0x285a43dc3131432 0x15a457189bf082e)) (q (w 0xbdc35188af10f6 0x273c0d8892d11fa 0x1c4c50c808b0626 0x1a9462242f7827a) (w 0x5dc1a746a38b4e 0x9f443f83bb05d2 0x29ac4668af715e2 0x236c31785d91cfe)))))))) (q (q (q (q (q (q (q (w 0x21ee4df834f8e26 0x3d0a4d8c1db0291 0xc641df83b915e2 0x21c30b89bf049a) (w 0x21e46d871f05ce 0x21bc50bc43f15ad 0x25c446d8111148b 0x271c7218087125a)) (q (w 0x2b261898a19027a 0x25c446d82b51489 0x22c7218087125a 0xc4c50c813d138e) (w 0x1dba15ac2f71612 0x17245a785f70ec2 0xd3c43789bf03d2 0x22bc37e89b5087e))) (q (q (w 0x236c15a85690aea 0x390c043892d12e2 0x286409e89c70116 0xbdc5848ac90626) (w 0x1de44d88a44856b 0x25c446d84f90fae 0xbdc5848ac90116 0x269c3898a89111e)) (q (w 0xc4c50c813d056a 0x26d42fb887a869f 0x1dbc37e89f50622 0x3cac0ed89b1169e) (w 0x390c043892d12e2 0x2c2456489c70116 0x1c4c544888f05ee 0x286409e82b5134e)))) (q (q (q (w 0xad61a785690626 0x3c6a188c8db142d 0xe4c188886f13f2 0x24b456482b5115e) (w 0x25c45848e43010e 0x28640458313138e 0x345a15ac2f7027a 0x2d34063890d06d2)) (q (w 0x26d44df822f0bb2 0x390c30a86250c3e 0xbdc15a843d1612 0x286418988db138e) (w 0xca439e42b5827a 0x6c64e781b1125a 0x21c49683291489 0x286446d89710362))) (q (q (w 0x2c2472182b5027a 0x21e18989c70116 0x187c4da8ba1137d 0xbde21e86150c4a) (w 0x2c2472180870362 0x22c50c813d056a 0x58a043c313138e 0x17bc228840b117e)) (q (w 0x1a0439586e1169a 0xf941d28f4f1552 0x20d4675413d87d6 0xad62ca8d568363) (w 0x25c47a281b11e52 0x38c43c41b1934e 0xc4e06b8aaf0623 0x21342b9854b158d))))) (q (q (q (q (w 0x35c557831310e6 0x78c0f4884c8627 0xc4e0808f7d0626 0x238c0888e4d1201) (w 0x24421a7c8530116 0xf3406b8aaf0626 0x2d0c478834f0116 0x14943864313810e)) (q (w 0x2222228c313069f 0x27c43f0879f0dfa 0x4042f08b3f09f2 0x17de04583cd1222) (w 0x1a5c37e8d311371 0x35c7878ee5079a 0x220425d888c8d2f 0x1f843cf8f7b1486))) (q (q (w 0x17dc34b84f913e2 0x40477284f31cf6 0x22c1e689110242 0x34c43f945f781ae) (w 0x46c09285f7103a 0x22c5a183cd1222 0xc4c228808701ae 0xa840fa88388bef)) (q (w 0x225c08088f51e4e 0x286c7268a71072a 0x23ac01388fb11c6 0x24042b983cf1682) (w 0x23c404583cd09e6 0x23f418984510bee 0xc4e3548c288543 0x2b1a1e7c36915dd)))) (q (q (q (w 0x2a842a08b410286 0x7a4071811110f2 0x13cc189885311c6 0x2d0c0458713010e) (w 0x13ba0a1c8b70542 0x311c47a8e6f0ad2 0x2a3431688fb06d2 0x185429d8b410bc2)) (q (w 0x50c0a0870b0e1a 0xf3404380d7116e 0x50e1508b430116 0x7ac2608a611d35) (w 0x169c1e18b548543 0xa9429b87448627 0x190474c86d90ac2 0x1a846f78c230ce6))) (q (q (w 0x11463898c0715e2 0x2e22038c07102b9 0x23f2277c08f0146 0x214a0a1c8f10286) (w 0x35c52c83118622 0x14ee0f985d28a6f 0x21a2d3c4cb0ba5 0x30845a181430a6e)) (q (w 0xd041e241438286 0x2c121c0c38113e6 0x8447814435886a 0x17de40387968a6f) (w 0xfca0a1c14311f9 0x2534089840b00de 0x177c0a1434b8696 0x24b234bcab30bbf)))))) (q (q (q (q (q (w 0x21bc7bb8e4f155e 0x1aa62ef808701ae 0x21c06b834b15ad 0x50c721861511b6) (w 0x1a5c2ef8971138e 0xaf415d878e8697 0x22c5b686a88e7b 0x1c0448b89a70286)) (q (w 0xdac7bb46a98bbe 0x275c37e89b51506 0x21c38089170d52 0x1a5a1b5c5df0286) (w 0xd2c1b589cf05ee 0x177c4e381431c86 0x21c06b8a588697 0x50a1b5c6970696))) (q (q (w 0x21c1b58f7716da 0x2be2354c5df0d2e 0x4fc3eb82fb0f62 0x104c028839309f6) (w 0x230468c82bf125a 0x83c080822d1092 0x10fc4578a51038a 0x21745bb8f3500fe)) (q (w 0x273c17b89711876 0x223c7bb80e30d52 0xd2c2d8869706d6 0x13cc0458e430c2a) (w 0x271c0a1808701ae 0x1b5a043c5df11b6 0x301c26b8af10d42 0x22e339871308a2)))) (q (q (q (w 0x38e2aa858d0ba1 0x238a043c6f3010d 0x5dc29f4143872a 0xf601e814885ef) (w 0xd2e5788ca304f9 0x89446f86990c19 0x18744b5436b8442 0x21c476445192de)) (q (w 0x123624685bc8bbf 0x28ba34bc9e30291 0x33340a746a9918a 0x1d8637a89088daf) (w 0x1e5e2cb80a30381 0x1e7e2aa855b1c29 0x28c0e0849f017d 0xf9455183ea8faf))) (q (q (w 0x21c7aa8984903b 0x8c149823a909b 0x15cc563402384ce 0x22fe152827c90f7) (w 0x247a426c84d0bbd 0x21c3b048c1810e 0x1574441484d909a 0xfe41fa8a5a91bf)) (q (w 0xd4c1ac878c921b 0xd541ae878c929b 0xd766388b8486ab 0x27ce38985991bf1) (w 0x1f3a4fcc32d1c41 0x2fbc45047cf8222 0x15cc3e74a179312 0xadc77f81be8f9f))))) (q (q (q (q (w 0x280250cc4a1093e 0x2612500cea50da6 0x7a44a94a458dea 0x29160438a4494a3) (w 0x68c046816d0f91 0x12ec6ca4a59833e 0x4447164a5b9d12 0x2a367aa88ec94c3)) (q (w 0x363a551c1e51b01 0x5cc0094aaf8ae6 0x118c23385aa958f 0x21c5468a448b57) (w 0x3a246a68c68948b 0x2be60f78f3c9593 0x3a2c2de876d1981 0x2e604e80b89613))) (q (q (w 0x314258cc0751e95 0x2d0e1f483eb0556 0x10da368c8c50da1 0xdac3098635094a) (w 0xdae0068221044a 0x282a21bc07f159d 0xccc252c10d01c2 0x1b6433980228667)) (q (w 0x2b8a505c6370f36 0x1ccc368869906d6 0x89c17c436b8e26 0x1f4c51186e50da3) (w 0x1f4e1b882dd152a 0x25c2567c9f51195 0x23825a7c84900be 0x9dc1e248e19ad2)))) (q (q (q (w 0xf0c7114b6d84e6 0x8f473b4b7f8e26 0x301a5c2c3190636 0x3b2c3074b898dc2) (w 0x16040e383329743 0x13f45f08b6a8667 0x13f620b89f10fde 0x124c79d8df304f9)) (q (w 0x190c33986e10e2e 0x88c1b882f896d7 0x38742284bcb843e 0x8bc37282f888a3) (w 0x17325f0c3711532 0x1acc36d4c2f8986 0x30fe23783f69877 0x23ec475861f11e9))) (q (q (w 0x2fce1088bf298b7 0x1b6a2cac5951911 0x3cec13e84c90cf6 0x1d145bf83bb0f3e) (w 0xeee46385991e32 0x1e7c638ce6d0695 0x1a6e463869b0d3a 0x4342e3ca090b8d)) (q (w 0x1a242b48b2e8d3b 0xb7e16f826c9413 0x3226394867f1c29 0x372651c6791c29) (w 0x153c2df40dd8422 0x322a671c4b71983 0xe2c5804c8b959e 0x7745014ceb8b72))))))) (q (q (q (q (q (q (w 0x33be68388b89407 0xf641e982bd1df9 0x12e625c8cc09a03 0x154a19dc6890675) (w 0x15142dc45538f0e 0x151464047878ad6 0x3142640c5bd0b72 0x2fc1f583e90562)) (q (w 0x330616d807b041a 0x34044a6839115b1 0x44a683c78b15b3 0x208a68bc07b0c62) (w 0x3410f8221199e 0x3b72667c011000e 0x340268cc65b0cba 0x31ec55a4d29929a))) (q (q (w 0x2dfe5bf874498f7 0x1114221801d0485 0x34be6a687068487 0x1843b28ef50e99) (w 0x104c27a8ba08e9b 0x111400e874c89eb 0x254420b8ec10886 0x1d3625c8d06888b)) (q (w 0x3c7a3b2c417177d 0x1bd448d4ba1898e 0x44e32481129237 0x2f1e1b88bc71529) (w 0x3922699c22f1985 0x173a461c8c3074a 0x32a44a64d3b841e 0x31441ee8d449a9b)))) (q (q (q (w 0x2f2c45c4d458dd6 0xcb41568dc89aab 0xcb40a44d598222 0x45468d4d818222) (w 0x26c46548d289b1f 0xc243004d9583b6 0x3b3a184c7ef055a 0x105c6ac4dc98d16)) (q (w 0x27e61ca89f89be3 0x1f3665487cd0ea9 0x2f026f9c4850e5d 0x15a42464df9897e) (w 0x50c480448d8d12 0x270c25d8d188287 0x383e379897e9a33 0x272a708c6f51225))) (q (q (w 0x1c044bf4e1d8df2 0xa4c36686829c43 0x2cb45368c990bca 0x3874366c70b188e) (w 0x271c710891312fe 0x273449488d31c1e 0x383e70789c69c3b 0x3842716c24d11ed)) (q (w 0x116a71fc12913ca 0x2d4c03f8ac1005e 0x188447b896d0a36 0x180c2fe84130c2a) (w 0x3842301c1290cba 0x8f4560c31d05ce 0x2b02301c1290c06 0x1fc430189bb1c5a))))) (q (q (q (q (w 0x38fc1c587371056 0x271c49481290cba 0x2e4c70746039a96 0x4dc3d2465d9322) (w 0x38e46094ac1825e 0x2b04280860f045a 0x382c6f3863b049a 0x4d47b94ac185ce)) (q (w 0x2bac40088ab0fde 0x270c30f84bb1a32 0x2b046f6896d1376 0x264447b82e70e92) (w 0x21a643489a11c1e 0x19744348e211225 0x24a44c88e1d0c06 0x19760f585bc8c07))) (q (q (w 0x142c28685a30871 0x22ae1b08d0490d3 0x5ea402c2ab1009 0x6b406583450326) (w 0x37f4494c72d1227 0x174438a8991957a 0x21c4cb89a18aaa 0x1bf44c649c3930a)) (q (w 0x138c36987089583 0x27864f086c69bcf 0x382e26b8bbb13bd 0x1ca4233846b1bce) (w 0x270c6f3c7150aaa 0x15542e881fd0b9a 0x3aac2248f329387 0x1874344897d11da)))) (q (q (q (w 0xda438386c70c2a 0x1eb44848813100e 0xd441ec86f50f56 0x12bc39689df1d0e) (w 0xafc39486671306 0x257a224c4d71306 0x1eb627186c79846 0x24cc41f83350892)) (q (w 0x119c235808710be 0x1eb2224c5550e2a 0x383e38a846708d6 0x25dc55e81ad1bf9) (w 0x7e40fe89c30892 0x17342e881c503fe 0x1bcc4e141ad8aaa 0x9ec0bd41ad835a))) (q (q (w 0xd140c881608893 0x24a4287844d0e5a 0x17340d68715157a 0x379a226c5550ba2) (w 0x35a4013492989ba 0x1b0440687b11baa 0x263c4cd861f0d16 0x84c5f289351a42)) (q (w 0x24a42718683132a 0x1ca41a88667052a 0x228c43089650e5a 0x119c23589a1132e) (w 0x173425785d10e2a 0x1bcc04381ad0aaa 0x85454c8ab28d07 0x265c55e872d0326)))))) (q (q (q (q (q (w 0x1c5434184d91c16 0x6b42aa85cd0ba2 0x265a341c6f3010e 0x173438a8e0b089a) (w 0x155434186f3010e 0x265c61a88ee889b 0x83c22684e31322 0x11ac04386f30d06)) (q (w 0x17342e8871508ce 0x83c3d6444d8aaa 0x174438a846708d6 0x383a341c5550b9a) (w 0xe2c63b47ad8aaa 0x18a44a989891253 0x258c4c183351c76 0xd44450885f12ee))) (q (q (w 0x24cc26e87150e5a 0x6b434187ad0426 0x15542e885cd038a 0x642341c44d1342) (w 0x191c4764191868a 0x173438486d313be 0x1c5434189850e52 0x2612341c44d0aaa)) (q (w 0x15544ef86d39776 0x23b2384c4d70e2a 0x3cd4476443f887e 0x2a643b047ad842a) (w 0x64438487ad1323 0x174429f89130326 0x1a0c22684d9035a 0x1c542aa872d0b9a)))) (q (q (q (w 0x31dc19989888323 0x85454c83dd1212 0x64e42f88a11106 0x64c10acaa10ec1) (w 0x64c21f87608327 0x139c5dd8977130a 0x1c5439689df0322 0x136446381ad0ba2)) (q (w 0x15542e6868309ae 0x155410a4191889a 0x308c4bd41938e2a 0x6b630e86191306) (w 0x189c3148c231305 0x3b4c41f421592c6 0x76642f81c503b2 0x1e9a199c2e71ee9))) (q (q (w 0xe541e9843f93f2 0x1924136444d866a 0x2dfc4a382af0552 0x247c22689891e32) (w 0x119c02b88ed0666 0x231c578837b06a2 0x1a0e38a85550e5a 0x20644be81ad0e0d)) (q (w 0x5344c487771cfe 0x113619a8111089a 0x113448f833311d9 0x2bc41bd83510d06) (w 0x1c542aa872d118e 0x6b449489528667 0x38ec4c48efb12fa 0xccc45041ad866a))))) (q (q (q (q (w 0x14b457881d9035a 0x644463885f1106 0x2a6449981930e06 0x15543b0872d06a2) (w 0x26220d6c9770e2a 0x7661c5839918ee 0x2bc41908a491d91 0x1bd4484872d05ce)) (q (w 0xe5448f81350a22 0x76463b88a11312 0x8544a988c70716 0x24ca0ecca9d066a) (w 0x7660ec83339322 0x220c0ec81db0665 0x6b428984e710be 0x155438a846b0326))) (q (q (w 0x155419941938322 0xcec4be41ad8e2a 0x308c57183bb12f6 0x11144f9897c83b3) (w 0x23b40ec84e3015a 0x16c4520846708d6 0x1fbc4f888c70282 0x1c1c40c87c11022)) (q (w 0x145c4bb81ad0656 0x1c540c88521042a 0x64c0fc85d3095e 0x345c47641d98aaa) (w 0x138c4be884d13be 0x119c23586b51b92 0x290429085550e2a 0x204428b89770b62)))) (q (q (q (w 0x1b1c4c143339312 0x7e42e981d90666 0x8540d6832b0e0e 0x15540c881930a42) (w 0x3a1c1a541d98e2a 0x25f44848efb15c6 0x4544c484030dea 0x27c40ec88a103be)) (q (w 0x119c19587071022 0x85446385b11482 0x25dc38a85550a42 0x6b40c881930a2e) (w 0x77e51f876083b3 0x287c7998a7112f9 0x283c20786f112be 0x220c0e58953004e))) (q (q (w 0x1ca41a887611512 0x1c7c2c083990e5a 0x2bc210ac989042a 0x1d84090872d186e) (w 0x77c10a88a103f2 0x25dc0d681d9123e 0x145c2908a41118e 0x16c438a84670326)) (q (w 0xf1a0c9c1910aaa 0x89437641ad8566 0x244c55841d98446 0x77e39683dd18a2) (w 0x372a10ac0110891 0x335413e43338e2a 0x10e46e6833b9e9e 0x32c0bc80d10a22))))))))) (q (q (q (q (q (q (q (q (w 0x82c10a83330016 0x2af42aa846b03fe 0x64428984e70e2a 0xdd439843bb8b12) (w 0x144421c833b0cf6 0x2c065817901a2 0x119c23584e30666 0xcec21c40cb89ce)) (q (w 0x11ac005817901a2 0x5ec1a28b2281a3 0x14047438f4f01a2 0x32c527871508ce) (w 0x2af40c885130ba6 0x372a065c5890aaa 0x1c540658511025e 0x16242aa84e7157a))) (q (q (w 0x28416a83e68197 0x27fc500832081a3 0x10e406884e30152 0x4d40e08511009a) (w 0x119c2358177075a 0x2d8c065404d89ce 0x144c55e8715009a 0x16242aa85d30322)) (q (w 0xeec273871503b2 0x1c5410a81de809b 0x2a601381ff0aaa 0x242a065cd450e59) (w 0x14fa068c909010e 0x1c5401380cb1ade 0x8ea054c0a90aaa 0x32e13682650bca)))) (q (q (q (w 0x2ac45d187290102 0xf741ef8c51048a 0x155454c80a906ea 0x84c0ff804d0e2a) (w 0x4ea040c0270422 0x2e8c17780cb00de 0x31441228ab10632 0x1ca41ba83dd07be)) (q (w 0xd740408a990e5a 0x13438a8555004e 0x3bda040c21103fe 0x1c044bb40a98b16) (w 0x155454c890b0197 0x258a09dc715009a 0x242202fc83f00be 0x22842c0885f094a))) (q (q (w 0x1c542aa8a991106 0x20410881ff038a 0x21c4c4813b010e 0x20638a80a90276) (w 0x4ee4648c6511dd 0x23b20bbc081009a 0x31942ef417998ca 0x2040bb8087118e)) (q (w 0x82c043813a8103 0x5e2026c04d0102 0x204105804d118e 0x8cc7a783e4809b) (w 0x3bb2040ccc306e2 0x31447682e71cba 0x5e41058cbd1db6 0x1bfc484413b918e))))) (q (q (q (q (w 0x4ee4bd813b02ef 0x35a44c28d330ec1 0x142209dc8ed0276 0x163c61741798846) (w 0x3b6c0978eec82f7 0x25720ecc2e71cba 0x1bcc55941df8de6 0x4ec5eb81d9042b)) (q (w 0x1bd446d41d99726 0x76445e82ef9172 0x7665c983cd0e3e 0x2b02190c6f310dd) (w 0xcee04383339ad2 0xcec1aec6f3132d 0x7660ec813b010e 0x4ec19dc08711dd))) (q (q (w 0x144c0bc43ad83b2 0xa6c04441798b1e 0xfda1ddc35118a2 0x5e46938e9d0cc6) (w 0x163c28984c30846 0x2e4c0ec88fc878f 0x1bcc09d41d9875a 0x163c6ab413b83b2)) (q (w 0x205446441d98a26 0x30e4094835c875b 0x844610813d18a2 0xeb4043813b0a42) (w 0x4f609d88ed010e 0x2f8c1aec01301fd 0x84409481d902be 0xcec47643ad8a42)))) (q (q (q (w 0x2f642ae83ad07bb 0x4f4781804d0a42 0x231a09ec13b0422 0x3fa1d6c8c9010e) (w 0x31946be8eb7000e 0x157409e807f16ee 0x4f609d85210422 0x38540438e371325)) (q (w 0x4c00483f507ee 0x2f6409e883508de 0x84402685211c0a 0x4a42d7413d8276) (w 0x305c6288b1f1872 0x174441a85d709c6 0x4f41088c55009a 0x13609d828717e6))) (q (q (w 0xf9e4c980871c29 0xf941b88d9f01a1 0x13428b8d710756 0x8445f98c65050e) (w 0x20541d6404d8276 0x13609d804d01a3 0x8440688c650675 0x20429b433b8276)) (q (w 0x4ec10880d118ca 0x177c19d89768103 0x4ec10880d118ca 0x57c5f180828677) (w 0x20419d85170252 0x15740688c65050e 0x4ec108813d009a 0x14243738612809b)))))) (q (q (q (q (q (w 0x17b437385088103 0x127400784388107 0x4ee379891681a3 0x3c4a09ec21511d9) (w 0x135470a421589aa 0xcee2c78bf6850f 0xa942aa82e51e26 0x32fc1f28c17103a)) (q (w 0x14dc1b88cef172a 0x8446ad82f31dde 0xa404b42e58a2e 0x33045a18c6d09aa) (w 0x2b440b2837518a2 0x1ec1f583e9199e 0x25e10880ad05b6 0x54c21c816b0025))) (q (q (w 0x3d8c5058e7101fe 0x9e41398d7d0a2e 0xfa41598ad1100a 0x54e10882e50586) (w 0x138c754855506b9 0x25c1088d7d02a6 0xb941618ad10a2e 0x5ae380898482a7)) (q (w 0x257c48b435d8dea 0x1b84306863106ba 0xfa415988051afa 0x362c39482110586) (w 0x3fc08e8eb709d2 0x54c2ad8ea908fe 0x2b4428b8d7d1a96 0x54e10882e50586)))) (q (q (q (w 0x4744ae86f5103d 0x145c0a9815f1b6a 0x8441728d7d1a96 0x54c0148e5682a7) (w 0x145c10882c3100a 0x16240c8402985ca 0x305c1778c5082a7 0x8446be8d4b0a2e)) (q (w 0x2c2c37a887e875b 0x54c6a58029075a 0x145c17282111afa 0xd5406187548053) (w 0x1b14406877d0112 0x8fc120872b0cce 0x8f404089bf0d16 0x273c4e3850f0202))) (q (q (w 0x1a2c36240898392 0x36dc39589bf0cce 0x30c2fb83148187 0x275c44789cf0112) (w 0x1bd44968849115e 0xe2c287810112a2 0x2422041c0830c2a 0x13404189170de6)) (q (w 0x124404b8d7d1a96 0x20d4759855d0a82 0x48c2508ae7095e 0xfac15c83e50a1e) (w 0x2f7423182e5104e 0x163c10885d5093a 0x35c1a685170052 0x5c72b802d14fa))))) (q (q (q (q (w 0x314423483eb07ca 0x143c08e812705ca 0x163c10885d5093a 0x99200bc5170052) (w 0x395c01682c3100a 0xbbc234801700ea 0x12742878127023a 0x35f4014858f0baa)) (q (w 0x352c28b821105ca 0x1fc1618264802f 0x54c5ec88051e26 0x84400b81d90a2e) (w 0x3fc4ab8b508053 0xb945bb8d7d059e 0xfcc66f8c5107d6 0x24007801308de))) (q (q (w 0x76428b815317b2 0x3fa016c211002e 0x2ddc6be82c315a2 0x2aa41f240838422) (w 0x20c11b8eef06e2 0xb413982790052 0x7640a980090026 0x145c108801717b2)) (q (w 0xa62c98138802f 0x5c02685090a1a 0xb6289815319be 0xeec63387950ef5) (w 0x3ddc4478849122e 0x21bc49689c7115e 0x20e1b88951130a 0x20c044c6f30ec1)))) (q (q (q (w 0xdc42ae8541009a 0x20c48d89d68107 0x3a041c72b06e2 0x144c0a9802d02f2) (w 0x28740ff8138805b 0x25e006846f03b2 0x10442f186450105 0x84c729845708ba)) (q (w 0x5ec0ec858f038a 0x29bc70d800f0922 0x337c01686e307ee 0x54c00b804d012e) (w 0x99409e402d8a26 0xdc41ef823b1726 0x115c731840706ea 0x2f642668043009e))) (q (q (w 0x23f2041c42b0a26 0x194455940979726 0x19444764097812e 0x321454c8097130a) (w 0x25e2ad85130856 0x25a061cc850e51 0x384c6428a990112 0x144c2ad80c30cfe)) (q (w 0x20e041842b099a 0x87c6658701103d 0x3ec04184650f92 0xb42ad8bd90416) (w 0x24016c513002e 0xc09c40838026 0x15dc348873a812f 0x53c00e84f08187))))))) (q (q (q (q (q (q (w 0x29343f6877901ca 0x187c75c40ff8fc6 0x1a94217860a827b 0x4dc09783f2846f) (w 0x53400d81488477 0x90420f817c85cb 0xc562c88c7685df 0x5d21aac213017d)) (q (w 0x37ea1b2c71706ca 0xa7453943758c6e 0xeb63758508853b 0xeee1fa83f70a11) (w 0x24ca20fc8c11241 0x16340c944498de6 0x1e3c3fd8670889b 0x216c0ab8b5e88cf))) (q (q (w 0x389c15282b1095e 0xf2441b8e170e1a 0x38bc5c281250fc2 0x25e44c48e7b173e) (w 0x13cc6108c29079e 0xb9c0d283cd12fa 0x31b459b42b192f6 0xbf417d885b0522)) (q (w 0x20fc4418aa50402 0x13f43f08e271a06 0xbcc4638575170a 0x25e2100c97b05ce) (w 0x261c10082919842 0x25da100c97d0562 0x96c47642b19a96 0x1c3c46383b90632)))) (q (q (q (w 0xf2617382fd051e 0x46c3e4822d11d9 0xbf46c683c91f02 0x23b21e4c2e7118e) (w 0x385c7b5831d0496 0xf2617383c901ea 0xc741dc8155051d 0x31221e7c2e70632)) (q (w 0x181c70b828f0772 0x1296173825304a2 0x154449989ed1105 0x36643f085b51486) (w 0x13f62ba82e70976 0x8045c283af1265 0x260c326863f12f6 0x261c252897d09fa))) (q (q (w 0x15d41e7870b0d9a 0xb9c4638c591142 0x28ac1588c2112f2 0xf3e1e481410e06) (w 0x12960ab81591f01 0x24cc2f08ded0401 0x1c0c51582b1183a 0xf241e784a50282)) (q (w 0x31c44c34201918e 0x1f842dc8d030a82 0x1d645528d9903c6 0x24cc45081211702) (w 0x279c4c18c1d0402 0x28ac17382f312fa 0x26242b981410e06 0x12941588c2112f2))))) (q (q (q (q (w 0x80646383c9079e 0xc743ac82531c2d 0x802158c2e70242 0x2fd459a44a58c66) (w 0xbec41b89331e9e 0x262417388c7051e 0x80415888a1079e 0x25e425289830976)) (q (w 0x1c0c1e48a2b1842 0x307c70b42b18282 0xf2410082b102aa 0x1bdc4c3420185ce) (w 0xf266f688ec8563 0xfa41e7c2ed1a09 0x12f457244a58bce 0x14de6cc87e089fb))) (q (q (w 0x23b22d7ca430aea 0x231c2d788a111f2 0x3a444f389890976 0x1c0c5158a8d12fa) (w 0x25e41e489830282 0x1b3a2d7c70d0a46 0x1b943a187410952 0x24cc1d78eeb063e)) (q (w 0x25e44f389890b5e 0x1c342918a2b1d22 0x2a344be81410e06 0x26222d7c3c91306) (w 0x28ac0ab89e718aa 0x25f40a087030e1a 0x25dc1e48983151a 0x25e449985af0252)))) (q (q (q (w 0x8044848b611842 0x80620b8b6482af 0x504381870d1456 0x75c2ba81010bef) (w 0xf244c18a8d12fa 0x484450812912ee 0x48614881570b5e 0xefc70f8a0918ed)) (q (w 0x1a744418f3904e6 0x186c46386f7130e 0x48442f832f082e 0x228465b82b082af) (w 0x1b34158415782ae 0x25ec46381571212 0x96c7c18b2c82af 0xb9c3858bff0cae))) (q (q (w 0x17c0708df884b7 0xd5444181c5107e 0x97412f8bd71e9a 0x1abc38582571bba) (w 0x2e443a282731c56 0xc6c5c2804f0ad2 0x217c21e88c717fe 0x105c30d85f30242)) (q (w 0x1d02070c3af0d6a 0x38437287431412 0x24cc1d7825b1212 0x10f446386b502ae) (w 0x105c4bd861b0be6 0x55e1e4898281c3 0x1b9418d40e181c2 0x43445083c1176a)))))) (q (q (q (q (q (w 0x48442f80e10202 0x95e546897c81c3 0x370447640e181c2 0x386070812109e6) (w 0x231c1228af10561 0x96c719831884b7 0x231c5a2822d1472 0x96c596425d85ce)) (q (w 0x231c747831d044e 0x4ac3e4425b85ce 0x4ae12e825b0262 0x16045388f5512f9) (w 0x37b44c1812b1142 0x3844c4897b11da 0x25ea070c97b02ee 0x9432f412b8dfe))) (q (q (w 0x96e043897882ef 0xb9c7c186d11e9d 0x391c329425d93ca 0x99413582dd14fa) (w 0x88c13a8ebe84bf 0x237213ac27b043e 0x18ec3dc427b8df6 0xac632387b88523)) (q (w 0xbf413a80871c2d 0x232410f800d0446 0x1bfc40f42759a96 0x44003800d04ea) (w 0xc7672187b88637 0x9ea18dc31b11b5 0x233c31f85eb0ce6 0x207c112821f0636)))) (q (q (q (w 0x1c00688db04ea 0x36e43dc42758022 0x9ee00680070022 0x9ec3e3861f0639) (w 0x340038011118e 0x236c6a588c911a6 0x9d6428827511ae 0x3462e863b120d)) (q (w 0x23443dc82250442 0x214446d8d4b04ea 0x89600680070022 0x175213ac673060d) (w 0x1bcc463427b8a2e 0xc6e18787fc860f 0x90a18ec47508e5 0x254a121c6690d7a))) (q (q (w 0x1644573435583ae 0xf0626a85ce877f 0x17ba1e4c64f0f71 0x1c4c60344738cfe) (w 0x896183822488eb 0x906120841b0c01 0x14222d7c701118d 0x1c043e446018ad2)) (q (w 0x231c37c88dc8c0f 0x8962d782251aaa 0x294213dc59104f5 0x29545cd45af866a) (w 0x19c637e87c28cbf 0x19c2341cd69116d 0x231c00680070022 0xc9e193830e8d3b))))) (q (q (q (q (w 0x34003801103bd 0x3634e8683118e 0x10162fe84050bf5 0x202201ec03d0e0d) (w 0x11f42e845fd83fe 0xafc0f283d88d07 0x1af626c8b7a8d3b 0x1ffa362c5150a11)) (q (w 0x77a309c23d0c26 0x2e4c43f46c78d8a 0x1194234846d0de6 0x1f22367c00d0f92) (w 0x1c2628e86d183be 0x341fb83f50a1a 0x1d8637987c88eb3 0x75c70c889d0eb1))) (q (q (w 0x11b436789a303d2 0x13cc006846508d2 0x1c263848e188d9f 0x1f2c3acc6f90f91) (w 0x1f241fb86c68ef7 0x1b1e00683f50b22 0x1c0c52d852f0c01 0x4a418d4601887a)) (q (w 0x206c288875f0202 0x257452d8e890ad2 0x341fb83f51a96 0x21fc6b486708637) (w 0xfdc1fa831b0c02 0x1b1c4d186cf0f72 0x34236846508d2 0x31843a481de8637)))) (q (q (q (w 0x119423487b90636 0x77e3e4800d08da 0x207a18dc07d08b5 0xca419787fd0d9a) (w 0x388a197cd4b101e 0x30ac77289e50ac2 0x38643fe881f0252 0x257419a832b0662)) (q (w 0x11b438981df065e 0x1b1c006846508d2 0x77c37787ca83bf 0x335c1588aec865f) (w 0x11a41fc87c90dfa 0xfcc35a846d08ca 0x21fc0ef82b1801a 0x11942368469065e))) (q (q (w 0x31dc3e541df801a 0xe4c44a85a50eb2 0x39aa0efc1df0716 0x77c3fe877b05ce) (w 0x77e00683f907ee 0x77e0ef8607103d 0x1ffc34482911a91 0x1f845098f670e76)) (q (w 0x14643e384bb0b7a 0x16c42bd85ad0776 0x34234846d07f2 0x1f7c44a83990d9e) (w 0x18ec486429183be 0xa445c989a2865f 0x34232846908da 0xcbc4e487fe8523)))))))) (q (q (q (q (q (q (q (w 0x16f43f087b9001a 0x14644d187c70976 0x14442868a690ad2 0xfd42368291026a) (w 0x341fb846508d2 0xa460ef87df0d9e 0x1efc6d586890c25 0x341fa83f9185a)) (q (w 0xe541eb87a71426 0x1e54187432f8652 0x7bc5f880948663 0x1d3463480150a82) (w 0xac419887ab0fca 0x2b544fe8823103e 0x15b42bb87c70f92 0x268c08081390a32))) (q (q (w 0x15a436285110776 0x11b41f687a50d6a 0xfdc232846907ea 0xe540a086cf001a) (w 0x1ff419481df0fbe 0x182a00ac7b90522 0x36ac34487ff0c76 0x341fa83f90e76)) (q (w 0xfb608083308563 0x143428a8b111345 0x194418d43ed87da 0x1fa41f68c610a32) (w 0x208c158882b105e 0x1ee400a832f057e 0xa443fe83950652 0x11a41fa83f308da)))) (q (q (q (w 0x1b3c00683f708ca 0x5636881df0fbe 0x1c220efc335061d 0x11b42348465002a) (w 0x1c3443f4015801a 0x11b423484650ec2 0x101200ac015001a 0xfaa148c7c50f66)) (q (w 0x3cfa158c3e51552 0x35a43dc431b9f06 0x11b423486fd19ae 0x1b443e4800d08ca) (w 0xfb63da87dc865f 0x334a0cdc08f0335 0x162466943f98b1e 0x11b637c89d4880b))) (q (q (w 0x18064c285ad810e 0xd0413983b30709 0x1b842418df2870b 0x184e37989768c0f) (w 0x19c608d81250fd5 0x2762362c0690171 0x34a2363c0870a92 0x16fa367c1050f9a)) (q (w 0x2da368c4b70a9a 0x9f2384c0c10946 0x143a39dceed05da 0x2e9a254c4a70952) (w 0x16246fe4759885e 0x1d8616e82668b13 0x29e2342c3710d09 0x19f4786477b8a32))))) (q (q (q (q (w 0x139624f84e48f2b 0x1e9666f84230011 0x3a4a3d6c47d08bd 0x6bc2ea47b3872a) (w 0x238448789088f6b 0x32b407582908f8f 0x16fc6b687e08523 0x1c123eec4bb0f97)) (q (w 0x175a382c4bd1692 0x74456e47df8412 0x17b424281768fd7 0xf8a0bbc2310bd6) (w 0xf8a3fdc741122a 0x23a439c43cf879e 0xb2c6288cbe8ffb 0x33606686ec8fff))) (q (q (w 0x10e233ac6750311 0x1d3a407cd471bc6 0x16fa40ac05d00b2 0x281c4f7481f9a5e) (w 0x37f2411c4a1093a 0x2b4a41bc51d0246 0xec6a048518982 0x216e7b486d48077)) (q (w 0x16f244ac1231449 0x183a44ec57b03a6 0x10a42ec862f055e 0x872356c6ad0d62) (w 0x1644691403f807e 0x1de03b8d9c843b 0x3832148cc9b0521 0x168457346b188c6)))) (q (q (q (w 0x2e234fc69f1173 0xe4c1aa40b980ca 0x22f61d08de886ab 0x77a460c39514a1) (w 0x1c1c40d875f072a 0x234667e8b089193 0xb2416a83731661 0x234e38c8d208593)) (q (w 0x1d0c71182b315cd 0x12c46a148d78e26 0x18261ca860891c3 0x124e2ec86310925) (w 0xae0158487081d 0x1f22243ca7507a5 0x23a606280210086 0x1f26092811b0f91))) (q (q (w 0x22fe1a08289117d 0x261247cc6ef130d 0x13a409c490792be 0x242e2c88509031a) (w 0x29da487c4d10d89 0x1ec16f4913847a 0x104c76a8cd885bf 0x4d4285850f0dd6)) (q (w 0x16a627585a8922b 0x279248bc341154d 0x3260648917019e 0xd3455380c513c9) (w 0x176406486ed068e 0xd6c44140c985ce 0xa5459640cf9266 0x94413e82330bd6)))))) (q (q (q (q (q (w 0x94606480110bb2 0x215612882e710a9 0x8cc2f5829505fd 0x246e37c8984922f) (w 0x2b3413e49298dde 0x9443068855122e 0xb9c2ec80110192 0x22640638c248193)) (q (w 0x2f0c3074251846a 0x94e17385d904a6 0x324129890d0f71 0x3417385d904a2) (w 0x9462738b0e8193 0x8d4004840d08e5 0x5c42c68e8484a7 0xa3c4a78910881b))) (q (q (w 0x18c46a8428f85ce 0x3e419744738192 0xac2f7460f81e2 0x18b423988fc8f73) (w 0x2182064c0c90c62 0x331a239c85f010e 0x132c05d462d8466 0x16b44cb40bb8146)) (q (w 0x21c4cb4855930a 0x2ff4269490d930a 0x76c30482b912be 0x39a45558e1489a7) (w 0x220c46f837d03e6 0x10fc45084d3089a 0x213404388c71c76 0x231c54088ec887f)))) (q (q (q (w 0x2282269c84d010e 0x134c0ff89119436 0x21c279836b1312 0x162c651872886d7) (w 0x1c4c2ca873f0f3e 0xdac499843f1312 0xdae043884d0d36 0x3dba21fc2130675)) (q (w 0x9d2269c1ff06e2 0x62633981891cca 0x8d417d82eb065d 0x1ccc53f469b8602) (w 0x19042f549178de6 0x5bc0df49478ce6 0x16b637985ac82df 0x642338c1290ce1))) (q (q (w 0x167441b41918b16 0x1076006841c906f 0x1e5a4abc52116e9 0x7dc7ac479783fa) (w 0x264e5e58bc69323 0x2a213dc21104f5 0x144c0bd40a98e32 0xd961d3836482f7)) (q (w 0x1af21d3c4e70809 0x1684411440583fa 0xb7e32682de8d7b 0x2daa411cbcb1bc9) (w 0x132c14349a1801a 0x119e32d8466850f 0x3cba4d1cf0f1f01 0x21740d849c3801a))))) (q (q (q (q (w 0x22e320808a8363 0xb2242ec61f1b91 0x3c3c1474207840e 0x26630f8098851f) (w 0xa72164c1ef14b1 0x79c382429d873e 0x1c166088d88873f 0xe0a251c4a31431)) (q (w 0x1aec12143818702 0xe0e0f1874c8487 0x16b235dc3291b29 0x101c33a474d8e06) (w 0x155c2c6853a8ceb 0x155e1dc8c568a77 0x19de33b82d3028d 0xcba183c3070771))) (q (q (w 0x5c40b689c98012 0x3ccc117890493b3 0x15ec45e49058bb2 0x2634043897a917b) (w 0x53408780da93bf 0x12dc76849fd829e 0x1d5c06d8ada93ff 0x27f64fe805d00b2)) (q (w 0x17b2500c449127d 0x28263178a078816 0x282e2ec862f14bd 0x283e3398c5f180d) (w 0x682487c091121d 0xec45118373011e 0xe5424389448343 0x18fc6ae43b183b6)))) (q (q (q (w 0x164c3418808890f 0x2026043897c8d07 0x2866265858f0b9d 0x10e2512c809131d) (w 0x17346e78509099a 0x25f2515c6e308c6 0x1af42ea4a3f8de6 0x1dd63ba81029483)) (q (w 0x261a524c61f1c85 0x2922527c647167a 0xe2447f4a499396 0x2926524897294a3) (w 0x17640bb89050e95 0x18ec7218625136e 0x272c35a8a491382 0x261c528897311fe))) (q (q (w 0x186c4ed41779332 0x18cc4e08e4312e6 0x261c528817713a2 0x5de4cc88ff1396) (w 0x5dc28a8a4f0e1d 0xafc304417791fe 0x29f4133463383ca 0x13d231dc22f1c8e)) (q (w 0x257c27ac6310bb2 0x13d44e0474b9012 0x100c476874b1652 0xcb437784f909f6) (w 0x1e411444f58222 0x13e637989d48453 0x1d4227dc23104dd 0x167c3a1474b98a6))))))) (q (q (q (q (w 0x191c59e47518e32 0x7c6d184f89013 0x7e4e588ff0e02 0x32024dbc1d30079) (w 0x43a787571d5a 0x3dc0778e968e9f 0x20245b4475785ce 0x13e44c3801f1332)) (q (w 0x146c70144f9930e 0x13a46194809824e 0x23fa4e0c517023a 0x30c1c144f989f2) (w 0x1e4436b805b0582 0x25343a987551952 0x1fa43048c7f053a 0x4143d8875f1426))) (q (q (w 0x20641a98359021e 0x2304464881b1022 0xe5419a81e90e0e 0x109c22e405b92a2) (w 0xa7612688c28187 0x3452160cacd0bcd 0x27f4230438380f2 0x53408480da884f)) (q (w 0x11843e28815029e 0x12c42de40db993a 0x27fc47080da8213 0x3cc03840db990e) (w 0x24243e3813a80e3 0x41c17283f081e7 0x15d40e989eb021a 0x43603c84fa820f)))) (q (q (w 0x36a09dc51b1129 0xa5c60d40db83a6 0x52e087814a852f 0x20421f8c46b11a5) (w 0x127c05344fb9d76 0x2fc05b848109be 0xbea053c09d00ca 0xf92240c2eb01de)) (q (w 0x22ac1f4475386e2 0x2bbc682479187ca 0x1f1616e83710ffe 0x27923e3ca8b18f1) (w 0xf9a338cd310ce2 0xad65ec8191056a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,7932757550916841644097),(11,1139534415212847257),(15,138546787311701),(17,71637415128336662732808358),(19,1376313),(20,557140423225784329681402740870),(21,13423386765),(22,628950012817067022547109953668),(24,112163609419941),(25,5111761501465224958596606862622853),(27,1324087980348203017),(29,108210298305266000912113671),(30,36573843218329037118291988),(31,32039153918684608174850087),(36,309519165997544756919495245870),(38,139103321989303),(45,2576165633193640785307732891901977),(47,900799095948648457),(49,21763099804354644795244548),(56,65287897924442826694860933),(59,7785431311701242953865),(64,71939609662750368669941926),(65,5152358504997523792227912499404993),(66,1031423832416821381),(67,16979255381),(68,1474681),(69,77078356138427324688670882),(73,56825896815999337094086789),(74,626470203544961933733667250324),(75,6715326495144419672197),(76,34155954825249611298553864),(83,39881383628527908515178591336019402887),(84,1148541614736023735),(85,72845455265533977341075592),(87,69520355926840925008314536),(92,62870046294220767264604295),(93,68009715098090362155139208),(97,70125667467950870095790215),(99,8560320698774136848533),(100,127008962437301),(101,14362001461),(102,1126024165750661267),(103,864776898751397949),(104,8486484173537817460935),(105,116010960257179),(109,58491711151697928791387780509860093977),(110,8892344063958034227353),(112,9187505470033550278729),(113,9335065931624211546271),(116,8892344075504382976160),(117,108211847831768195266109472),(118,756691059329900678),(121,1474612),(127,106691098164737344025075717),(129,99136086640974748669124625),(131,465552803077886753028389880931784568594457),(132,12986944728737727979552),(134,8560320685028630929541),(137,9335083936124767641736),(139,9408979020254293754028),(144,136901479833684),(149,15301509173),(157,7933005281333752307848),(158,99136086636478846428848196),(159,7896021713497137275014),(161,1144014372185055295),(163,8892393620598513279152),(165,84627500849890621204365319),(169,1139534415481471191),(171,16711024724),(179,9408708771837098868896),(181,16643981365),(183,67102393593621030745907342),(185,9224371956933029240979),(186,75564874335441879278280851),(187,138555177050236),(188,1013428127752904905),(189,1013430876867518665),(190,31435871731111196889497625),(192,67103352950413652806238343),(193,557135889458790364289495687303),(195,96717496956336108350971925),(196,9335137995816192155848),(198,9408852906269715513494),(199,76775645027646455489609894),(200,1148557008301678808),(201,9335065933273679994964),(205,56825896815999337094086801),(208,4462608015390717002396293422858385),(213,4685968447862754230310),(214,9372022455321329352886),(216,631425893743940267971311108120),(234,711654512695975969),(236,1013428127551529120),(239,93696215424967663081955350),(253,58337681405932862709162129),(256,279805582297442755326731616278),(259,544751954487240799467821211788),(266,8302016732800855900305),(270,77078356133924276428005582),(274,1335320),(276,8560194570494967881861),(283,9408884439714182652111),(284,1026915284316102788),(285,7932987261437885997188),(288,108202919607636518232317959),(289,54504919637412299927791182603600052273),(296,1139534965237276850),(297,76473007717344430653874309),(298,105014636109975),(299,16710942804),(300,1035927981531652230),(301,139103254085719),(302,7121267470700840763542),(303,41210733318775585007646596844171313288),(312,307041168527758110209454997532),(314,1139543212379906212),(317,9408852905719489896601),(318,102266259734690),(323,1013429776952729684),(325,66800826099900788803485832),(327,864791745917010068),(328,267919558568477607174841064820129045995182326215622688),(331,130302598029444),(334,8560329687830308921480),(335,210015244132399),(336,34155733486830477845659665),(339,4868293345967529398097962876371080),(342,227054990180374),(344,869298094659117216),(346,77078356066362584697741472),(352,8818579599613347905704),(356,544750442665860970481552769108),(358,8892393620597372477615),(362,869296994543485073),(364,631422264494694302494345109649),(367,9187564009137426866321),(369,1139548160047816861),(370,10330428900450345598981),(375,3837386685925652897799),(379,75566055071195379099197599),(387,1148522920622260345),(388,1022571721747150195295640870967),(389,160950945523586523114898718742),(390,11437256077716543168550),(392,756690509506453525),(393,1148555357825917087),(394,1148557008301646014),(397,8449478081104519176354),(398,12101532537847171063878),(400,136349643087896),(403,11437526295343385714710),(407,9798992004),(408,1896049531741986838),(409,1121513966301528149),(411,1540278906014588953),(413,8302007728900203085969),(415,1878035133500973082),(421,9335043392732535292066),(423,16711753881),(426,299612925157333124148669898783),(430,2031669),(433,869283799195951249),(434,9334921798841399500947),(437,626470506182443339002996514841),(441,869298643609600157),(442,76473819441644812828483746),(448,5172608729670351969484379883028636),(449,70125667467949770584432773),(450,9408974489714014150812),(452,136904298799273),(463,240188175608732309326825422865),(467,1013430327178879111),(468,1148524020670759074),(470,999917878962077875),(472,314470017836872968476582715417),(475,860288145685758111),(476,1148522920622260386),(477,67103352950414751847989380),(479,1148557009174143191),(480,68010268698602297154076817),(483,70125999540869394259697826),(484,8892380092751898787972),(487,72844901930781155238764706),(494,16980295848),(499,1139530566855147724),(502,3006815),(503,7379269648765816537155),(504,1148549861811667163),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,8302007728900404797575),(513,1540287703248609302),(514,8302025743298309906577),(518,68010157743385838343037070),(519,112163609419908),(520,125358017388676),(522,1612350795918467145),(524,725166961448943632),(526,9335092958717990576297),(527,139102583701558),(528,13503584176538181550126),(531,3122248622473400868261741403772090590672715801),(537,4503229787095005882048728666259588),(538,5152281742740121750094793346826382),(539,8892235973167320187033),(540,1035941177416278150),(541,4706088545150464936051577227116678),(543,8302007728900203356305),(546,56831149707677812535844777337190285328),(548,12885893184),(550,9335065931620386021460),(552,1080990367828877417),(553,9408979020801700700322),(560,15053020595190753755202),(562,923326993851793540),(563,37480722248663321169739820),(564,932334193106534532),(566,138555109081173),(567,119860593524899),(569,139102583455768),(570,1148557009375502524),(573,8560262140434176327816),(576,103366240968851),(579,1121528813736173783),(582,591802740562287875329559494688),(583,9335083938325132976273),(585,1139537714687090857),(586,13577312602189103489072),(587,7674638256168252850309),(593,34730280319139297086324912641604313245),(594,4888630225235805230506009062293664),(596,1076479072627450006),(604,12987016787980898795549),(617,9335065917328211591327),(626,8855446084306689687696),(630,122609909522578),(631,512567931169877181789862240392),(634,846844683086724166981721186329),(635,68914417101837637952241694),(636,16912687228),(637,13909236875534600028185),(638,257520848090801439051752808456),(639,136904566964336),(642,69521167678161807717236870),(667,1589827299619561545),(668,1148522919883980959),(669,1013430326641549469),(670,8191322753158112985223),(681,2515281262251981731506388558430236),(683,9408924967160140628130),(689,138553499295900),(691,7121289988698373578900),(695,29319587378422851043532808),(700,124523528879920601868279825),(702,1540281106178498585),(707,105785658223679725256687646),(708,1013430327178879126),(714,1148557008704381135),(723,8302034753246746378385),(724,1017933924859789459),(725,1008928926440464542),(726,16643711061),(727,36573843402994766265679897),(731,9408978994411341062297),(733,2292179711696774801765023678332960),(736,138550679609398),(739,215422725103773467923101982742),(740,84628386334138555909193748),(749,15436906723),(751,16979918935),(752,16712081637),(755,8486358058452854882472),(763,41375324857280447547148614008142299158),(766,8302007728900270465183),(767,77078356052833091903062164),(768,16643981399),(769,7181353014),(770,1076488417469587590),(771,1139535514053419196),(772,96718751334929271772938265),(775,99516339626118),(777,14362288214),(785,1080989263015518292),(787,1026930674324283476),(790,9335083949869669720237),(793,96718751551107551914565649),(796,15301697621),(797,70126147015728496335175842),(805,16712081609),(814,12986944728737795022865),(815,18777576763039185704515063686598361120),(816,138553766740053),(817,8560262142083443769477),(818,77075699505508196780597405),(823,138551350698048),(824,8449464570305636933718),(826,1085494519158907081),(827,72846340952479632224264361),(833,8302007728900068868255),(834,8855504620655411175605),(835,1135037413527748780),(839,279808000370424893023302664236),(841,111225861386506744799698991),(843,13023653535211940134932),(845,1031427680908771462),(846,96718234826097957221376017),(847,1148557009375387855),(849,77077544328550300773507217),(852,9408979015305954599074),(854,76775645059170552631640265),(855,1080995317645164718),(856,1144037465621373086),(857,1144045712428351662),(861,3568500366793346693032449944603238202729480198),(862,1148536666665394383),(866,62871558931741709610090631),(867,9371513496330056687701),(870,9408979025199076122786),(871,1961803823506102849459480448224586518935529353112981790726),(872,12987070831176427577376),(873,1031448023215833172),(874,140204712779966),(875,36573843218329037118275592),(879,76473450452703651844030626),(898,4665489063924366819391797042790548),(900,7637744768020833730696),(922,1720444883556900943),(925,7121267466852751392918),(926,15089945617330784911409),(932,136903627710633),(933,9298028306845488439452),(934,8120885333),(935,263407994123709836569747424195309331632810708187529220),(936,140202430939295),(937,1139516821348982944),(938,1823994134176776196),(939,7342628399584885547157),(940,8523409190731657134287),(941,8892375605650314879142),(942,240188780329896535874450358289),(943,3547447),(944,8892375584755768672420),(945,2576145827361938038853907807453232),(946,13909308950172276285465),(947,3318025),(948,3350799),(949,1769972931565568044),(950,12987079838376621506589),(952,96716463893624286150385689),(953,3449113),(954,18777454991820515133793556875901542408),(955,3514649),(956,3547417),(957,136905372655817),(958,3547421),(959,3383583),(960,3547423),(961,3252519),(962,12544222866020157857817),(963,12986944727088997072925),(964,1783483730447679532),(965,14942340130748496445506),(966,1819512527466643500),(967,1842030525603495980),(968,8892199942721839055008),(969,279805582297411222430007156758),(970,8892375591354986004653),(971,8301967182756440096913),(973,1040433780048076967),(974,38387195238940657437827097),(975,1139534415615606868),(977,14093884489946423025695),(978,8043748802220925706402),(980,2793793),(982,70125851971419304699134088),(984,3547457),(985,314470925933374897526504087590),(986,68010268680583499658551447),(987,3318085),(988,8707894651363813261453),(989,31133049917342388127719446),(990,1148550411030347951),(991,15237582597774584889369),(992,3514697),(993,1026900988382969956),(994,9335137974922249642146),(995,9335137989766126411944),(996,824242854582845524),(997,314470925933356882029489668128),(998,67297846542059583611342566561849425926),(999,15237582615368918556697),(1000,18777313061996523439871318722867306518),(1001,76473450290563068531589279),(1002,3514711),(1003,512564606734553706001419346056),(1004,1071983720276877513),(1006,314470925933356882029019906080),(1007,8302025743848535466129),(1012,3514721),(1013,96718751334929821528743961),(1015,3383655),(1016,3449191),(1017,125359358738517),(1018,16711868617),(1019,2941239),(1020,500916249433740747871160036878566971506754),(1021,631424986754742951079503708348),(1022,4685896367175817945110),(1026,106114617499808),(1027,3481969),(1028,968384431541919879),(1031,631418941461512557183219908808),(1033,3449209),(1034,14647043593583743614985),(1038,9335043399330544500896),(1039,36573843403009610880581664),(1040,3416445),(1041,77078356030321141080203417),(1042,14130714927699797540944),(1043,626473226597592421681140826272),(1049,8892393616748611764393),(1050,1013430876934627488),(1051,1121516718168203417),(1054,1008927827197288604),(1059,8855306449625140822032),(1062,139103724535895),(1064,106389641527148872808505361),(1066,16644751480),(1069,9408979014205570556066),(1070,15237582624166085582921),(1076,569517707998579934007720591494),(1077,9408978994412616089624),(1083,1148557008301424797),(1085,4685909894469454659606),(1086,864776896871931929),(1087,1117012568181407864),(1093,9150666049822886010953),(1100,8560320698774204096645),(1102,12987079838375883300889),(1114,14647012062339038109700),(1116,1148557009174061263),(1117,72846230253995843654844549),(1118,38387453493353840409575455),(1119,105016045478050),(1120,2576165632588919476965449583222809),(1122,9408979015304142626978),(1125,11437373174605389684767),(1126,9335097462319832539309),(1128,65803925514002631188444720421774032925),(1130,9408839372927153725590),(1131,1148557008100360354),(1132,500954135271504590834185972977202096439313),(1135,1139534415614607388),(1136,12986944720490987782175),(1140,83023128240212),(1148,16912425044),(1153,475422778704764485921533329460),(1154,70126220964844823924514948),(1155,16644866132),(1157,5172571587238781630184716607094918),(1158,139104865665144),(1159,61964864567030738534408327),(1160,711638565952061495),(1161,1044962122310475815),(1162,59487456041162079727955041471888687207),(1163,1148524020670759033),(1164,93696436745360301518741529),(1165,16644022392),(1166,136904567349449),(1172,2031741),(1175,125356540076086),(1186,1720444884026400823),(1187,9335137994716479037604),(1189,9408969986663605567636),(1190,14905446628856040898589),(1191,9408663734191759048854),(1192,67),(1193,36573843258877928788131872),(1195,1013423729102020761),(1196,15301812308),(1197,9408924972659309617328),(1198,1116972980930379896),(1199,1867897),(1200,77078356052838589796892830),(1216,38387564205356127059689510),(1224,7121204408210355814535),(1225,9335137974922383892649),(1232,9335183037310023884969),(1233,1144014922813980820),(1240,84627205701971148200394772),(1243,299612925157292575807024316436),(1248,1148541614467260563),(1249,9408839371277886283926),(1250,6678505071188846551193),(1252,981897982155833478),(1260,7600977380114030616710),(1262,3579082729297818148893),(1263,139103523487844),(1264,11843318662559812943920),(1265,2892057),(1266,104465887043734),(1267,4685981958111478079561),(1268,1720444882952577055),(1270,869294245831483545),(1271,9408812373322977894598),(1272,3383639),(1273,77078356093389130666623135),(1274,3383607),(1275,2547993),(1276,124826276893188572544688153),(1277,18740416487078581047050260),(1278,8296198800007900205062366265868313),(1279,12986944723789791436832),(1280,16644571200),(1281,693275741660924309344107044884),(1282,1720444884228038718),(1283,8560320698774203957381),(1284,8523427210626784854149),(1285,1040457422434017446),(1286,1540284404713578527),(1287,9335137994714465665188),(1288,140204713017564),(1289,3383679),(1290,689133764974641182),(1291,9335065915675252523038),(1292,68010194893611054184792209),(1293,69824827285535),(1294,1013428127551529110),(1295,1067421288924741716),(1296,8302007698110253547656),(1297,869299742987010207),(1298,139103657705574),(1299,1121515614495211592),(1300,977365239832674376),(1301,621515421257923492424256774349),(1302,977365239832772680),(1303,140204712886460),(1304,136903694819497),(1305,9150310206077084893214),(1306,2555846082063747991168796903096350),(1307,1148557007965921461),(1308,100617461989524),(1309,3137889),(1310,38387564200849228897583136),(1311,15436030054),(1312,77077323035183658147897504),(1313,12986944724889504325663),(1314,139103723774005),(1315,31133566520765789206003734),(1317,1062977070777655460),(1318,3416405),(1321,15200554017583746646048),(1323,1139540463332327612),(1325,36574175444404036694376480),(1326,8523427204579471057065),(1328,12618144956902162227225),(1329,240188780329896536974230421536),(1330,14130642861308592652320),(1331,1040449724912705683),(1333,9408884439714182586569),(1334,140204713017532),(1336,4685981958111276752969),(1337,11437526296993122934822),(1341,5866771764703841648776),(1342,869296994543542434),(1343,869299742986715220),(1345,9335137994713458876569),(1346,8892344074403931488409),(1347,500954135271504611083693451522241779335200),(1348,1139548159779184797),(1349,1139543212245614780),(1351,262470492037476332793191841836),(1352,968374537145360519),(1353,103366241001619),(1354,1085473625820594345),(1355,7933005284632488460420),(1356,1139548159443738805),(1357,1148524019664019609),(1359,9408978994412616229012),(1360,1139548159443640477),(1361,84627500890423567606530065),(1362,689132662241525788),(1363,103366375415956),(1364,105015844151461),(1365,1139543210634739869),(1366,977365239832690760),(1367,38387564173822132165541910),(1370,36573843258876829008003104),(1371,8449622213886123122823),(1372,16711999717),(1373,8191327264456335212694),(1375,9335065933273479381197),(1376,125358687567957),(1377,8560158544446727987336),(1378,1445725306958438462),(1379,75566055071188231870718099),(1380,299615645240548861401681559577),(1381,10939973686),(1383,15237402453789557317663),(1386,279796514173059892656782622737),(1387,136354743648341),(1388,8194885795656482901272291365355549),(1391,3449161),(1392,1031427680908943508),(1395,140204713033950),(1396,170982581846078),(1397,38387564200849227957657625),(1400,1139514621721690274),(1401,125354526810136),(1402,1139531116677685405),(1403,9335097462319832735945),(1404,626464157218677831915835392145),(1405,9335097462319832735908),(1406,1139534964633067667),(1407,1139514621251829917),(1408,194072325898302),(1409,77078356052838589461323934),(1410,5152281742740121736583994464714894),(1411,125357748035656),(1414,1139511323186667653),(1417,8892344059559316570269),(1418,13023694084103609974816),(1419,12987016787981905764384),(1420,9150346253019401756792),(1421,1148548761561579679),(1422,869291495978688669),(1424,160950945523586512668665757716),(1426,76171219038349435975631020),(1427,1017933926738911410),(1428,16913301625),(1429,1531305793096949828),(1430,103366375415972),(1431,33249297426092078395867158),(1433,69218973103236599478550661),(1434,869298644079460514),(1435,851279847053607069),(1436,3023201),(1437,279807093712985204193264795680),(1438,138553766936661),(1439,139653278580821),(1440,15302197333),(1442,103366375415941),(1443,38386530966984125631946777),(1445,240188175866946180767973277704),(1446,9335097462319832473764),(1447,9150485859658302169097),(1449,7933005268139210096788),(1450,9408965499558397722799),(1451,160950945523554989120541605908),(1452,11437274089914821238809),(1453,140204713033918),(1454,15301845076),(1459,13024468731280420044880),(1460,136904768675993),(1462,864796144030818462),(1463,4868332964281059952614886513688712),(1464,7969709596305985249416),(1465,6653026537057266510814269764345926),(1468,240188780588218512398285537311),(1469,68010194889103605864071327),(1470,15033409632),(1473,1085498367650930864),(1474,470472529852196690280275697737),(1475,7121298995897762578577),(1476,1139543212245672124),(1477,702645114888167556),(1478,1148548761964232863),(1479,77078356084364336608592032),(1481,16711950551),(1482,139100369068205),(1483,13613989894462315626544),(1484,1720444884228038750),(1485,111225344864159682557190192),(1486,3137895),(1488,62569327548896197049720968),(1490,999917878961823879),(1492,1013430327178879174),(1493,972895730300788883),(1494,972895730301067411),(1495,9150553435095270719608),(1496,9408965501208202059959),(1497,711616575517696023),(1499,125357211164736),(1500,136904567357641),(1501,136904567431369),(1502,8302016732800721682577),(1503,1697904892972556313),(1504,2109568691251538281200733216997384),(1506,74960337616136971368841336),(1508,34156213174255431560069158),(1510,1612380483202383975),(1511,972869339471618183),(1512,7969808689242353901701),(1513,1720444882482815007),(1514,9408924951217087725728),(1515,8301904128514037399709),(1516,9335065929974206242976),(1517,70126110225837986101665990),(1519,8302021240249377882269),(1520,9335083946570933510313),(1523,1139510222534189209),(1524,869294244757758097),(1525,15302295673),(1526,1148557008569901229),(1527,1148557008301441183),(1532,1867944),(1533,75564874335441879278280861),(1534,9335137994716411928752),(1536,103366240837765),(1537,5131994375935777747448446611333268),(1538,2064505),(1539,1139548160853319868),(1540,1080990362929848404),(1541,1044962122310688903),(1542,9334921795541790883988),(1543,124807187701924),(1545,124806717800596),(1546,1148555356685082799),(1547,9335065929974206136480),(1548,8892402626148500578480),(1552,16711950489),(1553,1139548160853319900),(1555,1121515618656649288),(1557,100617462079638),(1560,70126220906302428157116551),(1565,628946386445504106124769886382),(1566,136904768676041),(1567,65894242622850078675615876),(1568,139100368904339),(1569,1720444884026351671),(1570,71939277553794800009076881),(1571,9408978992213727289506),(1573,8301904124665948029087),(1574,85772108734599),(1575,314466089898014497342797111321),(1577,1135011022027219100),(1581,1080990367829262441),(1585,11437260579116945711126),(1588,106389641527147772022104089),(1589,5172633493913001082869988163313719),(1591,103366241173637),(1593,6235715653377287422097),(1594,1080994217999442085),(1595,140204712902846),(1597,40047780596127804537194623967536021536),(1598,711638565750562871),(1601,6678428501746964791380),(1602,1130522268155822230),(1604,76473782494107425654292564),(1605,26296534923594534450618397),(1606,968373436358566035),(1607,4685909895569302077472),(1608,4685909893919564873760),(1609,11437260579666835742739),(1610,968380035039117471),(1611,968380035039142047),(1612,140204712763580),(1613,12987079838376621940768),(1615,1080994217999442092),(1616,77078356169944824760729720),(1618,9150589481488032718968),(1619,614083549412853626103112319096),(1620,14942159953224739758086),(1621,7261716721353962852079568195297384),(1622,12987016787981436035104),(1623,11437260579666835791897),(1624,16913301588),(1625,7969961827575153287318),(1626,9150553421901131186296),(1627,1148557008301383839),(1628,1139542110049312935),(1629,14093884491596093202487),(1630,1139516820879220884),(1633,1139516820879220900),(1634,168797668150216573936684183442075429158916),(1636,9335043396581295685780),(1638,154489504727096),(1640,8560320684479680520361),(1641,999917878962176135),(1643,1026940575633997924),(1645,1148557009375469775),(1646,1148557009375109293),(1648,77078356138423475190014114),(1649,12986944719391476154397),(1650,9335169515514481582200),(1651,1860020734723022870),(1652,8892375604550803300525),(1653,7047228246642347704352),(1654,999917878961037335),(1656,1139543212245352635),(1657,77078356138419626764943519),(1658,1040455223679312073),(1659,549710667370013839713662861458),(1660,122408425186410819356295234),(1661,10367349423391681855510),(1663,1004420922860011550),(1664,8194885795656482901274490455908384),(1666,1085473625552068770),(1667,3568273057008844520987282489614879135558271005),(1668,9408979020801700700329),(1669,138000857333908),(1670,995384038536683655),(1671,869294239522209808),(1672,8191327264457945718919),(1673,1445689569004937238),(1676,13577884560991651110985),(1677,15237582597774652137494),(1678,72846340893919642727358599),(1679,8191327264457945768071),(1680,9408965509455546138830),(1681,9408979020254428250318),(1682,314470925933212750347128668192),(1684,67132504438017907927222610865932206109),(1685,38387564200849228897681440),(1686,72845455265533977341075596),(1688,1031424932129742981),(1690,96717644530285399425548319),(1691,53198639737299335484866695),(1692,38219666111918883185151430578186289254),(1693,68010268698602297355346065),(1694,1396151622303997977),(1695,11437445232199427612719),(1697,12986944721041146249247),(1699,1148538315999994054),(1701,16711868569),(1702,2150098845719558013830939430526982),(1703,1085493418036633764),(1704,1376377),(1705,8191322758108935348359),(1706,139101174259764),(1708,4464580488032411901977),(1711,9335137996365948010660),(1712,6678482547141717557264),(1713,1008928926910218396),(1714,7121289982101438062745),(1715,7969898762884168753285),(1716,16711983273),(1717,2031784),(1718,1860056472676524094),(1719,9335178524913900683425),(1721,16644374613),(1722,136905372770520),(1723,100617462005910),(1724,16644374581),(1725,1540300897387995167),(1726,9335065917328211648672),(1727,16912810069),(1728,84629271876933286239608852),(1729,16711753897),(1730,1376381),(1731,2064552),(1735,124826276740054089982205983),(1736,38387453524891684802379814),(1737,8191327264458147291289),(1739,7969808679346279424133),(1741,111225344855152483302383633),(1743,1376309),(1744,1376357),(1746,8486475169636828758163),(1747,7969714103204348756103),(1748,972864940955279495),(1749,14093884491596093440062),(1750,115457101755155197662339103),(1751,279807698175895011507852148768),(1752,6235720156976914792583),(1753,8153897781426361991190),(1754,972865490711117959),(1757,62870636653085369849487496),(1758,1139516821281767452),(1759,9335178527112722612397),(1761,8191322758109539254407),(1762,58337607564905675761115289),(1763,139102986592444),(1768,96716463925156082222342169),(1769,8117436686676624883865),(1770,96718751334932021088870425),(1771,11806208974138932191257),(1772,8892402629995650343087),(1773,131956697071701),(1774,140201759989950),(1775,11437553318590484504598),(1776,111225344864159680946511889),(1780,38387453493361538668937248),(1781,1396198901773959223),(1782,16712081577),(1783,9408979020804116619421),(1784,36573843430028459395964953),(1786,96717644530288698296041501),(1787,534855084371945943980223701127),(1790,999919528296767638),(1791,1031423831812808851),(1792,9150404802562061434967),(1795,13613989893362535497760),(1796,1148557009375502556),(1801,71637415128356456089854150),(1802,119860593524820),(1803,815235655193903188),(1804,981897982155882520),(1805,1013429776953188487),(1810,1117003217701371920),(1811,12986944728737324982289),(1812,9408852905718818726041),(1813,131957436235919),(1816,16711950537),(1818,869295345343258793),(1822,100616253898804),(1824,846776246755074181),(1826,106390158108042179981795401),(1827,1031430430090764457),(1829,1139548159779242141),(1830,4685909891719199383574),(1831,4685909891719199383577),(1832,62870599741582824055120008),(1833,999917878961578119),(1835,7969754636150751002757),(1836,9335137996365679403184),(1837,5172633491494854327299237135769750),(1839,123314344747336099095494722),(1840,139102919237789),(1843,1540278906014343187),(1844,8892344074404334141599),(1849,11437373169657520111635),(1850,7969961813278951940243),(1852,126459139039334),(1853,1144031963700273247),(1854,136354743689336),(1856,136354475253856),(1857,77078356084381928794636447),(1860,1693419987928686648),(1861,1585320401457225760),(1862,136904567357609),(1869,96718234970215894479208465),(1871,10201538584),(1872,10201374744),(1873,9335115473968086614172),(1875,85765463941141),(1879,1035927981732978822),(1882,1071984270166999175),(1883,972865490711109768),(1886,112163609419925),(1888,1540287703248461831),(1889,1720444884026400827),(1890,1661898089072222270),(1891,2576145827361938065877154839117872),(1892,1035941177416278183),(1894,13577312605488242360365),(1900,111225344837124888237309997),(1903,13577744987886713684072),(1904,111225344855152482161532945),(1906,1139511323186667673),(1908,5608377720134768689176),(1910,869295345343234198),(1911,9335065917328211706009),(1912,59847953106111429574983815),(1913,12987016787981905371153),(1916,9335097462319430082761),(1918,14905446628856175190060),(1922,1035947774888738918),(1923,69823436013043914066395305),(1925,58337644489923968843964578),(1929,119860593524904),(1930,9334921788944721109145),(1931,9408978994411810865312),(1938,5756032705080064180249),(1942,1139531664957284500),(1944,819738703185846329),(1945,1040457421158785193),(1947,53199193144132843315757192),(1948,9408979012004332454045),(1949,1085469776657326242),(1951,1031427681043259561),(1955,8892402623947866505385),(1956,37222765392544992020978127761417830536),(1959,869299743725289634),(1960,9371648620262064889941),(1962,16711999657),(1963,69218419633349396719222920),(1965,9335065917327406284959),(1966,68009198634299442997772447),(1971,115457101755155197461012511),(1972,9408979014204631015586),(1974,77078356178959722744389794),(1979,9150287705672744869909),(1983,5829873772402676318229),(1985,7121294493398921978018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ca3ffcbd501e5 0x391c0794895966a 0x64e2c581929157 0x11722c5c37101e5) (w 0xfe400748c39dbe 0x18ac67443f9874e 0xe6c19f462b8bb2 0x216c7b487fa867f)) (q (w 0x261a3fdc00d0e26 0x1bcc4bd48c98a96 0x69408f84f691a7 0x168c2ce8cd6823f) (w 0x2c605884ac89ef 0x60e2658183017d 0x1aac15b80b30959 0x11c05840b39372))) (q (q (w 0x13c25180be8163 0x263215bc7c30086 0x21c33044a39c9e 0x24427b84ad931a) (w 0x1bcc4da44f792f6 0xadc66b490992f6 0x7040b8816d05aa 0x2440f781bf02de)) (q (w 0x23c51184f7011a 0xbc45fd42b7919e 0x9f41b987c30e3a 0x28c050809d19ae) (w 0x23c4678a23056e 0x2fea15bc08d0122 0x1c740b982f10332 0x27466b827d0f86)))) (q (q (q (w 0x23c46780a30142 0x5ce27b808d0122 0x60c4ce8e4d0165 0x1440278925131a) (w 0x1f0c09881330086 0x5b413e810119ae 0x6fc0b781c102e2 0x23c0f788cf02e6)) (q (w 0x24e427b808d0122 0x128c4324043856e 0x1544ce811f0266 0x2c405f849d0996) (w 0x9f40d682ab054a 0x26e41db89251272 0x12b2027c8cf0a72 0x9e458280518266))) (q (q (w 0x233c29c83b7009e 0x5c402881bc809f 0x2440f7804f19ae 0xadc27b897b011a) (w 0x12b2027c08f0086 0x1f0c0b681bd025a 0x2344bd81ef009e 0x65c29f404f89ee)) (q (w 0x13ac1a6834901aa 0x6dc66b827d0f86 0x6e405180a1013a 0x23427b8043009e) (w 0x10e467808f0122 0x31a2027c70101e5 0x14619481e9162a 0x7a02ac94b01e5))))) (q (q (q (q (w 0x2ab4058c0870df2 0x369a059ca270e06 0x464197411f80da 0x1c3208fc11f0233) (w 0x2c44c140b38166 0x5be6f688ea825b 0x5ce4cc801f130d 0x60e1b887c507d5)) (q (w 0x1c3428c80b11329 0xfc20cbc96f1306 0xaac12c41998b36 0x6de37c8172835b) (w 0x65c0b7c64b02dd 0x6e60438982832f 0x359c73a8809065d 0x7063798982837b))) (q (q (w 0x6f20cbc197139e 0x15ec3fe41bd8a36 0x9e6085832d0742 0x29b451b8c750601) (w 0x1fc7ab42a586e2 0xb56785863a856f 0x4dc1a4c12f065d 0xa7631e829c869b)) (q (w 0x4341c182290d0d 0x13416e864f028e 0x16442ab438389ae 0xc7c3a5873a8947) (w 0x179a256cf4f13ca 0xd0e62983870686 0xd0a057c3cf015d 0x1b6c31a82c105ce)))) (q (q (q (w 0x135c02683df028e 0x18d42148662828f 0xf1c35986dc870f 0x15940bd43cf89ae) (w 0x5ee359846308d6 0x1b6a275c04d1651 0xeac1ed829502f6 0xf6e26b804d1e9e)) (q (w 0xf7e16583df0949 0x1b6c0a3827302f5 0xf7c1f484d7009a 0xb020a3cb1307b6) (w 0x16445d887450dca 0x8451c417b875e 0x13ac1a182351176 0x1340578147052a))) (q (q (w 0xe1c0bd80071626 0x2be289838309ae 0x34141e7864109d5 0x5ec05783a50756) (w 0x144c1c38383000e 0xb5c3ca40af89ae 0x1e414e843a828f 0x102423180030c9e)) (q (w 0x217c3a68860852b 0x135c14a8d50853b 0x1bcc4c440af815e 0x8a40868686852b) (w 0x13416e864f1066 0x2be0cb80af1aa2 0x134086c6ef02e5 0xb0637988828453)))))) (q (q (q (q (q (w 0xa4c359824d0ec1 0x3d1c419868704e6 0xd0e02682dd0c9e 0x128c1f18c530d65) (w 0xc6c52e86771e9e 0xd0c05487a48637 0xf1c28984d717b6 0x3d1c1e3831b001a)) (q (w 0x13416e800d17ae 0x8ec1fa84548153 0x115211dc137025e 0x1e94007801307e6) (w 0x144c1e3823b0b12 0x135c05488b70637 0x2eb42c487a48153 0x3a1a1c513025e))) (q (q (w 0x144c09b83a7143a 0xc6c1a183c88707 0x22da18dc38309ae 0x8a418d80a90c9e) (w 0x30ea054c0af032e 0x3d3c1d58d050cfa 0x12b218dc463074a 0x193c5eb81470476)) (q (w 0x51e28984d7009a 0x18d436d817b0d65 0x9cc16b87950cfa 0x135c0268b13095a) (w 0x51e006814708c6 0x51c09b812f08c9 0x2bc0548229001a 0x1bbc4b940a9832e)))) (q (q (q (w 0x258a054c0a9009a 0xdc402740af8de6 0x264c1b887c6809f 0x2ca416a8f3e825f) (w 0x1bbc47f88dd0c9e 0x4de07980af032e 0x220a0a3c4f910e1 0x25e20bdc5490aa2)) (q (w 0x18d418d42298de6 0x3a8c1d784cf0f2a 0xf8c0ca82390cf6 0x1f140978c6f0dbe) (w 0xdc46618cbd0306 0xb9c09b8d551326 0x2bc054819701e6 0x4be12d898a8153))) (q (q (w 0x124c1ba81891845 0x8e64f083d8826f 0x54a11dc5a90025 0x5dc4d4425b8a2a) (w 0x386070896284e7 0x175a16ac6fd123d 0x21c44242d789aa 0x2ae45fc431b9106)) (q (w 0x3844bb43439eaa 0xdd637c8b5c81c3 0xe0e2ac855f1c29 0xe1e44180f91905) (w 0xfda1d2c55d0fbd 0x1960ae807100ca 0x1c608883291361 0x1d7208cc11902bd))))) (q (q (q (q (w 0x49c197415d857e 0x4c00a83e68757 0x562ad8009001e 0x323a1d7c1231965) (w 0xf1e2bd83a1039a 0x2e21e4c4250d45 0x302c61840b983ea 0xbee17d80f2879f)) (q (w 0x7d46d48d970231 0x2841e181be8233 0x199459b819a87b7 0x66e078816d07b6) (w 0x27221edc009187d 0x346c3b743df801e 0x4440f4887a87e7 0xf7e00983de8813))) (q (q (w 0xf7a16bc20905ad 0x82416b8bdf0676 0x67404684e28413 0x37a20cec00313b2) (w 0x21c49a42d78d22 0x1bf44bc433b9266 0xdd400f4425933a 0x1a9445c443b810e)) (q (w 0x119637e893288ab 0xf6e11d800f07b5 0xcc44a6810f0f99 0x1bf44c1449392a2) (w 0x23ba252c9b30947 0x157c1ef44ad984e 0x2c0444e44cf8ab2 0x13ae2bd83a109c7)))) (q (q (q (w 0x1a0a27bc05f0299 0xbc411d453f83fe 0x155e26683de8477 0x12a22b2c6f912c5) (w 0x8741df86bd0f6a 0x1bf44b145898b22 0xec619483b08b53 0x25922f3c3291ba1)) (q (w 0x18d65c98963010e 0xe2431a856502ed 0x15960ed8f248713 0x30e1ef8e1b0185) (w 0x18d644b81d111c9 0xbde273859d05ed 0x23ca1b7c36f01e5 0x35fa2cecda10bc2))) (q (q (w 0x23ba325c8ed010e 0x23aa33bc64b1726 0x1474429467b94e2 0x279c25d88ef15d6) (w 0x36ba33ec34311ea 0x1d4c1f181c50572 0xe2c38080f306e2 0x361447f868b0e6e)) (q (w 0x23c447684bb0c3e 0x23ec1a188f50cee 0x27f447143718b3a 0x16cc4068c950ef2) (w 0x2e6436088971cbe 0x1b94333867d0e6a 0x21e41bb872d0e62 0x239c1b885410a96))))))) (q (q (q (q (q (q (w 0x23fc34588f7004e 0x23b425d861f1b0a 0x279c477851d10a6 0xd0c47a867711e2) (w 0x1cc21b8c59d11f6 0x16ce2a0854b1b7a 0x77441c836310f1 0x225c2d985bf1de6)) (q (w 0x1fa4360889d0cce 0xdc4416882f100e 0x23bc28e88ed10a6 0x22dc4f3861f0976) (w 0x23c41a188f50d16 0x23fc2ce88fb0cee 0x177c25643639b0a 0xd8e6c288ff06c6))) (q (q (w 0x1c2c32b804f0ff5 0x14644768d8511fe 0x16741b189010686 0x13e386864b11de) (w 0x16fa1b1c68b1179 0x129c57343718d2e 0x35ca28cc5a113de 0x3ca2cec8ed009e)) (q (w 0x13c6bc45b398de 0xebe21183ae8c97 0x37da32bc915112d 0x7a4429467d8846) (w 0x204450989448d07 0x1a846ec87408d23 0x143c02985048d2f 0x14160948d931576)))) (q (q (q (w 0x3ca351c0b111dd 0xebc78940f581ea 0x3ca1d7c51d106e 0x19438246b393ca) (w 0x48c1d7851d1b4a 0x225c43c883910a6 0x75c0f181eb03d2 0x23941a188b7038a)) (q (w 0x166c4074065809e 0xbac07943af88d6 0x6fc45f80b685d7 0x1c165a280f2816f) (w 0x2244af841d1aa1 0x213426988a08e6b 0x28da39dc8c71af6 0x26242ca884d0f3e))) (q (q (w 0x1cee279812f0e76 0x34243e989111311 0x21c46386f501e6 0x105c3108d588e97) (w 0x35446be80888e9b 0x4bc50d88a103fe 0x21c38388110f9e 0x13ea3aec4f3065a)) (q (w 0x1d7419d89450bf2 0x1c1c6ac88111426 0x21c4be832d09e6 0x33c41b4808889f7) (w 0x1e740978bfd1e76 0x1d2c19d408989e6 0x18644c188d30112 0x25f427d861d11da))))) (q (q (q (q (w 0x22604388c709e6 0x21c4f887cf0e75 0x257c20e88ec89f7 0x1866044884d010e) (w 0xc6c46f860f1805 0x7140ed824f0492 0x8f435c830b11da 0x1a241b586111306)) (q (w 0xcdc4a2812f0826 0x1f5441888cd14c2 0x257c3cc875f0bb2 0x186419d8395061e) (w 0x44446384f30c2a 0x21c1968a1b1142 0x204219bc089109a 0xdae196870713f2))) (q (q (w 0x20441b584fb0891 0xcb404483370e0e 0x2446968afe8113 0x39a429d8e151556) (w 0x237c0fe88c709ba 0x1b143074337830a 0xef41db8af9011e 0xa744bb8089123e)) (q (w 0x7f446385130a42 0x174a1b5c18511be 0x7f42c98af5050e 0x14b21dec18511be) (w 0x25f404883430172 0x15a42cb8a7107be 0xa1c4b189771306 0x7f414385d30173)))) (q (q (q (w 0x262419b818511be 0x3cc1de837d10ee 0xb2226ec0f31cc2 0x10341ef42c98c1e) (w 0x22448f81310f2e 0x243c4c2885f06d6 0x137428f84d90a42 0xef44bb82c9013a)) (q (w 0x3cc1be88771312 0xb260c288df03fa 0x3f457c8e5111d9 0x231c26c852100d2) (w 0xbcc0c288df03fa 0x1a6001800b0592 0x16642c980b91311 0x237c0fe853b0ba6))) (q (q (w 0x2e60348337030a 0x24cc4be83230f75 0xe2c0d0884d123e 0x6fc4bb81010262) (w 0xa1c0b88af5081a 0x1a44b180b90b8a 0x237c0fe88c7013a 0x1a616482f3030a)) (q (w 0x2bfc01080a1016d 0xcbc725808d033a 0xa1c4ec8715158e 0x135426584d90b8a) (w 0x61446f81fd118e 0x174a034c069066e 0x1a40fe818511be 0x123c5f5898480d3)))))) (q (q (q (q (q (w 0x25f453889630a3e 0x26241ef8977109a 0x16642cb858d0b26 0xb2417980690ad2) (w 0xe92034c3371306 0x1744034858d050e 0x6140fe88df00d2 0x2de35e827a80d3)) (q (w 0x1d5205cc87d0079 0xde407940198032 0x4c611380f281fb 0x3ca0b8c2f901e5) (w 0xd84079419d85fa 0x6fe1b680f28343 0x3ca113c2ff01e5 0x3e4079427b8602))) (q (q (w 0x3c607880f281f3 0x3ca077c0ef01e5 0x8b407940f781ee 0xb2617380f2845b) (w 0x3ca173c2f501e5 0xd9c07942e985d2 0xbe61b480f285eb 0x3ca117c22f01e5)) (q (w 0x8d407942338466 0xbf61be80f2846b 0x3ca17fc37b01e5 0x2b0c07943019542) (w 0xcde59680f28647 0x3ca1b0cb0d01e5 0x28e40794367966e 0xdae5c780f286d3)))) (q (q (q (w 0x3ca1b6cc0101e5 0x2bc40794379972a 0xdf662380f286f7 0x3ca1d2cbc501e5) (w 0x2f4407943bd9856 0x13765c380f2881b 0x3ca27dcc0f01e5 0x3234079452d9826)) (q (w 0x4fe09f80f28a77 0x3ca2c6ccbd01e5 0x338407945979986 0x174e66e80f28b8b) (w 0x3ca30cccf301e5 0x325c07946b9954e 0x1d2e51b80f28e77 0x3ca3aeccc901e5))) (q (q (w 0x343c07947619972 0x1e5e54480f28f2b 0x3ca229c45301e5 0x211c079479d97d2) (w 0x1eee69c80f28f6b 0x3ca3e1cd6701e5 0x159c07947c795c2 0x1f3e54c80f28acf)) (q (w 0x3ca042c08501e5 0x37bc07947d39c2e 0x1f7e6e980f28fab 0x3ca3fecdff01e5) (w 0x39d407942d985b2 0x20366cb80f29013 0x3ca407c86b01e5 0x3bbc07948339a62))))) (q (q (q (q (w 0x213677280f2908f 0x3ca430cd7701e5 0x2c0c079486b9346 0x21de7c180f290e3) (w 0x3ca43ec9ed01e5 0x3ccc07948859eae 0x199633280f2913b 0x3ca45cca9301e5)) (q (w 0x59c07948bb9e7e 0x233e6be80f282cf 0x3ca46ecc0d01e5 0x35840794095812a) (w 0x243e79680f291e7 0x3ca488ca9f01e5 0x208c07949359a12 0x25164e280f29047))) (q (q (w 0x3ca2ffc5ff01e5 0x2a0c079494b97ce 0x25be74180f2929b 0x3ca20ec41d01e5) (w 0x334407948cd919a 0x263662080f292e7 0xe0244cc89901e5 0x2f84079438185e6)) (q (w 0x22e04580f29327 0x8a1a5c34b01e5 0x44c079402385e6 0x97e12f80f28227) (w 0x3ca12ec25d01e5 0x1a1407942f38d9a 0x134e26980f28d0b 0x3ca147c28f01e5)))) (q (q (q (w 0x2414079425384a6 0x183e30780f28d9b 0x3ca34dc69b01e5 0x324079462d8c5a) (w 0x18ee31d80f28193 0x3ca482cd0b01e5 0x1d5c07949999c82 0x19c633880f28eaf)) (q (w 0x3ca0dec1bd01e5 0x1e4407941838306 0x1d4e3a980f28f23 0x3ca1c3c38701e5) (w 0x120407947c58f8a 0xade15b80f28903 0x3ca315c62b01e5 0x46407942a5854a))) (q (q (w 0x3ce0cd80f28233 0x29fa0cdc2571309 0x95e4bb88a11436 0x268e4cb8e0113ad) (w 0x36aa4e2c5d91411 0x175c2b484af104a 0xf7a2e8c68b0ba2 0x228241acc17106a)) (q (w 0xe2442949c9810e 0x228a4e5c43d10de 0x263a451c8a1010e 0xdea4c7c19b010e) (w 0x178c42d8a6d0702 0x394c06184570822 0x54c2c8890b0006 0x129c26184630b12)))))))) (q (q (q (q (q (q (q (w 0x342898f39043a 0x30e18a83bf0566 0xe0638d82e90dd9 0x89a2abc4c30aad) (w 0xfc217ac2e905ea 0x1754074855719ea 0xba413e40e98b22 0x20412a874687e3)) (q (w 0x143c53586a50c7a 0x10a428486e70dc6 0x15542ad87a48103 0x1626044896284ab) (w 0xe2c1ca8393142d 0x178c39a89328bc7 0x37606e85de8bc7 0x177e2ca879f145d))) (q (q (w 0x66c38dc73512f9 0x274653f83e29217 0x2244b1874d0e35 0x714311803c8e37) (w 0x274449a8f1717da 0x231c196871b1312 0x217c4bb81110b16 0xadc48f8a7d01ae)) (q (w 0x256445d88ab0f8e 0x360c4c2858b118e 0x2614514870c8e9b 0x1d363a688ec93a3) (w 0x274447682b712b1 0x1ffa4e8c43d118e 0x166c39f49d9841a 0x8c36c47198e32)))) (q (q (q (w 0x8e597823d0d12 0x1cfe08a8575148d 0x120c3728ebd044d 0x2a2c60386df141e) (w 0x188438344838b16 0x7e043801e8dbf 0x6724edc6ad0fb1 0x83c40649e1875a)) (q (w 0x27962c88a40901b 0x9724f5c2c1111d 0x21dc1648a91074a 0xfcc2e443a591b6) (w 0x27b616583e287e7 0x25da4f7c6fd12ed 0x3a3447749fd9582 0x28264cb852313fa))) (q (q (w 0x265a507c3950fb9 0x7ac32f43338666 0xccc4bb4a17857e 0x16d451d87a28667) (w 0xcce19988ee8b6b 0x1b665ad88bf0db1 0x1e8e17e80f505f5 0xcca51bc0f502c9)) (q (w 0xb341bd4a398c26 0x36606c874e859b 0x41a3a7c5731a55 0x7f42e741078afa) (w 0x19722bec839095e 0x29947b3465d897a 0x290625d8de89477 0x23ba523c5570b99))))) (q (q (q (q (w 0x19ee28a851f0cf6 0x23b4524c7010d65 0x364401b8144949f 0x1c143c480e70f06) (w 0xaec0d48351067a 0xe643f581d11baa 0xd34094889710a6 0x9c47b8101026a)) (q (w 0x23b400f88ef0d16 0x20c43c087790f62 0x17ea01bc3031732 0x290201fcd91007e) (w 0x23dc01f40e783d2 0x2e6441587f10d16 0x8cc19b403f8606 0x1c041de837b04fa))) (q (q (w 0x6a647688b70672 0x199c1e883510e61 0x6a401f86930576 0x9c01b8a4f0716) (w 0x20b440388310f62 0x23fc2ce88e51732 0x4d452440379b0a 0xf441c58399112e)) (q (w 0xdc15e86c3050a 0x1ec4477868b004e 0x2e6441688071062 0x23b400f859d11ca) (w 0x352c42940379b0a 0xfe476801f11de 0x23dc0f480e70521 0x23b400f868b11ce)))) (q (q (q (w 0x76c24985e681cf 0x2eec10488eb10f2 0x1de441588f70cf6 0x18cc41c875f1926) (w 0x9c4c0823f007e 0x354447e87330286 0x1ec401b88e311de 0x16744728b991062)) (q (w 0x6a66c288ed003e 0xfc0d480e711e1 0x1fc43f480370286 0x1ccc5cc882b105e) (w 0x16744728d5111fa 0x30f462d40379b0a 0x354447e86b50be6 0x23b46c2801f11de))) (q (q (w 0x35ac27f80370c2a 0x166c33f8f12806f 0x235c1ee8a110b42 0xfe48088b71b0e) (w 0xd0c6b54037806e 0x23407c81a281cf 0x23d41a18d728347 0x1b0201bc8ed006e)) (q (w 0x344478941a98966 0x21e428e883701da 0x1940f481e310a6 0x119c72f8471141e) (w 0x23b447388f70f1e 0x361c38f804f11ca 0xa145cb8b9a81db 0x187c01380ed057a)))))) (q (q (q (q (q (w 0x3b602788e50d16 0x50c0768ec50d81 0x238c6b5804f11ca 0x23d4345861f0e66) (w 0x1a0c11c40ed8976 0x1acc48a83570a3a 0x22dc13f82bd076e 0x13c4728135004e)) (q (w 0x82636088010fde 0x27fc27880d700c9 0x397c238823387fa 0x1fa4104878f151e) (w 0x1b04401880b149a 0x12ec30f88e711ee 0x1474282420991da 0x1f741c58a488473))) (q (q (w 0x239c47b878f1cbe 0x13c47281e911da 0xa147038b9a84ff 0x214c0f4827f057a) (w 0x13c47282090472 0x23d4345861f004e 0x35cc076c0ed026a 0x15ec2b68577112e)) (q (w 0x34ea104c56911da 0xe9c21c42398a2e 0x50a13fc5151752 0x1fbc6b6838b122a) (w 0xf02148c68b0e66 0x20046f0883903fa 0x225c13f8f130522 0x10f42b484910b06)))) (q (q (q (w 0x145447a868b0c3e 0x852148c04f11ca 0x7f429885cf1432 0x13cc2b488970b0a) (w 0x2ef42e6421591e2 0x2a3c47f847104b6 0x1f6c10a857f0092 0x1b0441c82830ed6)) (q (w 0x239c47b8de10d92 0x239447885150ad2 0x195c0a14049809e 0x1fbc762838b0732) (w 0x145434587331002 0x17320a1c04f11ca 0xa440a18049095e 0x8244788d6b0a2a))) (q (q (w 0x187c01b85690bba 0x12607388f50d16 0x1354265827f1e25 0x23946f088390b9a) (w 0x1bcc47e804f0a2a 0x23b439b882d100e 0x23d4345861f087a 0x225c325873a8413)) (q (w 0xe3c1ce88e311ca 0x8ca104c2090736 0x1fa43fc84710a8e 0x20b44178a4d100e) (w 0x239438f8ec31052 0x15dc6b5804f1b0e 0x82447884bb0ada 0x187c2b488ed11ce))))) (q (q (q (q (w 0x3b1a104c8f50d16 0x13c47283970576 0x35cc10ac68b0c3e 0x1b22119c8f511da) (w 0x50c15d8de10afa 0x35ac027851511ca 0x1a2c30f8569112e 0x12411988f111ea)) (q (w 0xdc07385dd0412 0x18d415d8d2484b7 0x23d4013804f11ca 0x8e44298d7301ce) (w 0x23b425784bf1072 0x69411988f10ad2 0x824024825b0746 0x6962ee803701ce))) (q (q (w 0x23940a182bb0d91 0x69437988fd009e 0x824024823311e2 0x1774476861f0d16) (w 0x39c47a80370ad2 0xff425b8442806f 0x173451580d08093 0x35ca068c6e30a12)) (q (w 0x23b401b88fb0bc2 0xdc48e88ea806f 0x1a8c01f8d5111fa 0x148c6ba403791da) (w 0x23b433b8d72807f 0x1b0459c8c6881cf 0x352c333868910a6 0xd0c5368ae718b6)))) (q (q (q (w 0x168425d8d5111fa 0x1f5417e8f1311f6 0xdc2a085590abe 0x23fc07388f111d6) (w 0x23b46c2801f11de 0xa9a0a1c59d11ca 0xbfc02b85a50432 0x11f464c814f1a46)) (q (w 0x15843bc84630916 0x1ad463481990fda 0x20e41a1887903c6 0x15044768311073e) (w 0x23944788d4b10a6 0x1b620d2c0270b3a 0x301c339837b0d42 0x22dc0d288fb0c7e))) (q (q (w 0x1c4c07388eb006e 0x361400f88ef11fe 0x23b46b9814311da 0x85407641439b3e) (w 0x15a42b68ec3112e 0x23945cc8dad0d16 0x23f41a1804f11ea 0x1f9450988131d12)) (q (w 0x23bc47580270fc2 0x37d2013c8ed003e 0x283c47140ed872a 0x157c07a884d00ca) (w 0x23941a188f50a82 0xe2c3384065809e 0x78c50787dd11c6 0x178447d806510f2))))))) (q (q (q (q (q (q (w 0x39c47880370a82 0x50c48088ff11d6 0x361400f88ef1b3e 0x23941a188f511da) (w 0x2e62032cd6b009e 0x1f840138a130aee 0x15042ee88fb162e 0x24046c288eb006e)) (q (w 0x7a41a188f50286 0x13c472806510a6 0x178407388f11ad6 0x12b438740279ad6) (w 0x2cac11340378c8a 0x361c043803680cb 0x10f44768d5111fa 0x144c5dc4027804e))) (q (q (w 0x348c41e88d6806f 0xf6a073c3430332 0x176c1c08b270ab6 0x21c434c896111ae) (w 0x336c1df85c50c32 0x64452341438b22 0x520d2c5130b22 0x9c5a040158aaa)) (q (w 0x1a941ef402791da 0x6941df80c30ab6 0x1dec14a89d68413 0x3c00483ba842b) (w 0x1a7c55f801308de 0x54c26b82150b22 0xe2402742158a26 0x10f437989d7009f)))) (q (q (q (w 0x54c10a82091312 0x8560a083030a26 0x8664cd80871311 0x184a119ce311219) (w 0x1bd43a64239810e 0x85610a82330472 0x217c29082110569 0x2afc70c42338472)) (q (w 0x54c10484d70d3e 0x82600b85130b22 0x6c212dc2331395 0x8cc12d82111c62) (w 0x6c621e85b10412 0x6c443980170431 0x26120d8c303042a 0x174430a861d0e22))) (q (q (w 0x2822104c2111216 0x82210ac0870472 0x1ca445186670742 0x65c2ab871501c6) (w 0x6c421e8a850bae 0x38e10a82110a42 0x1d7c1c483271219 0x27446d58831004e)) (q (w 0xe8408a80dd032e 0x255c2ea88a30ad2 0x242c071879f0986 0x14840d8843d12ee) (w 0x37623982150422 0x1b945d585b30059 0x170c6b78507121e 0xc82071c58b0a26))))) (q (q (q (q (w 0x37400b885f1726 0x1b8c2e1850881bb 0x9a104c72b0e62 0x121426684291e0e) (w 0x2e4c32a42198a26 0x5144fb8c628467 0x32141f181010716 0x33212dc3250e4a)) (q (w 0x3a9c12d850d09d2 0x32143e740cd89d2 0x98c01680cd01c6 0x115c02b823300f2) (w 0x173424280dd1c26 0x82c0e284cd0ab6 0x6c4399851317b2 0x19fc10c85db0cf2))) (q (q (w 0x228437988ae819b 0x2612071c1450216 0x1de4071832d15ae 0xf8c1c587391062) (w 0x1e401680d501ae 0x3740d8873300ae 0x1ce206ac43d0712 0x28cc1d08cab173a)) (q (w 0x35422f861512be 0x1c5c392817f14fa 0x54c0d885b10dca 0x714242867f0a7e) (w 0x65c0068bd90416 0x141c2b483cd0cf2 0x156c2e680cd0a06 0x10f41c484cd0a26)))) (q (q (q (w 0x185c3fb8caa81ab 0x26d44df83a1195e 0x1f3c192895f1466 0x6c42d8838901aa) (w 0x65c33f8bd901ba 0x156c1e6843d0cf2 0x9c06682190a26 0x144c0a98082819b)) (q (w 0x1600280968107 0xb404bc4e902f1 0x130c50e85fd000a 0x1ccc18180cd0106) (w 0x144c06e81410362 0x3365c9835c805b 0x108c0ec82090b16 0xd7206ac02d0a26))) (q (q (w 0x156c398858b0e1a 0x144c01680d50106 0x184a016c1b10e66 0xb406e81b10112) (w 0x20c027890c8107 0x9a016c43d005a 0x2e4c437404f8586 0x9a041c6f508e6)) (q (w 0x1bfc4bd80d59d1a 0x5c10a890d0a46 0x9a041c6f50106 0x38e48680dd9ad2) (w 0x223c424855d0b4d 0x2d1c0e281c7039e 0x5e67ad8026828b 0x216c4eb8145115e)))))) (q (q (q (q (q (w 0x163c5c9898511b6 0x26d2041c08301c6 0x20e04189df1726 0x20a0a2ca131885) (w 0x3c12041c6f50dfe 0x24320bfc87f0686 0x340bc41b19bda 0x33404380ca82f3)) (q (w 0x5e42e388a28197 0x44419283770636 0x258c485841708e6 0x3340658977005a) (w 0x286c7ad88a082f3 0x9c0bc8a2f1312 0x334065879f12ee 0x2432041c00d0106))) (q (q (w 0x5c37a80cb9842 0xde412b40838106 0x355442384d307ca 0x162c00b8211042a) (w 0x12fc04c40cd8106 0x262438d81b08133 0x17c04c8983126a 0x9c4678213107e)) (q (w 0x20c4bb890b0222 0xb44b180cd10be 0x18544b986268133 0x84c27b4179804e) (w 0x217c01388cf038a 0x33442f832d199a 0x2645c9898502f2 0x26601680830b16)))) (q (q (q (w 0x7fc0e3c8cf004d 0x26408588a1039f 0x266066808310be 0x3420ecc083039d) (w 0x346371858f0eb2 0xffc085888b0ee9 0x273c4248b4f1eee 0x26d443788af12e2)) (q (w 0xf7c33f86f30413 0x714105821303fe 0xb40668099106a 0x7fe041858b0e62) (w 0xfd41dd80291909 0xfe4004801308de 0x1b8c06881ff0cf2 0xb418187cf0e62))) (q (q (w 0x20c5c980cd0b16 0x170c0e3402982a6 0x10ca068c0290106 0x24009846f0272) (w 0x87c1134009801e 0x3e23480fb0446 0xbac009c58b05f5 0x71e3798ad68273)) (q (w 0x13a409c80c50a15 0xbea062c0d10106 0x3ec0078431075a 0x1574041858b018a) (w 0xa42ad80d10012 0xc0c01680cd02a6 0x316116827a801f 0x8b41b681ad04bd))))) (q (q (q (q (w 0x1b6c3398659152a 0x12a421787c50dba 0x1c00180050a1e 0x34400484c9001e) (w 0x3342c5802d0606 0x156c0a980831726 0x1604181cf0052 0x5c45e084130759)) (q (w 0x12fc4b9822f0c2a 0x2d3c7bb82090216 0x22bc4b889cf1092 0x233c0e286f310de) (w 0x163c21f81d9004e 0x15742ad800507be 0x2e4c2c581530052 0xb406680990106))) (q (q (w 0x172c4c981c6800b 0x2640418b93119e 0x38a002c027000a 0x1e00280990472) (w 0x1400386fd13bd 0x1aec46f40058132 0x28bc3d3876f1306 0x2624673823f1bda)) (q (w 0x286c20b817d12fe 0x254430d89ef010e 0xcec1c9810b0652 0xbbc4f74007800a) (w 0x1c0c4c7861b000e 0x35342f340078686 0x20fc034888300e2 0x339c3d3876f1546)))) (q (q (q (w 0x25fc088832912a2 0x2fbc4c44009810e 0x8fc004838b072a 0x21c20b817d05de) (w 0x1c45189ef0013 0x263c30d80050676 0x11ca003c3430e06 0x1e4ef80071842)) (q (w 0x1c4ef86f11219 0x21c0d88982800f 0xe4c6898dd6801f 0x66c31280091142) (w 0x21c194800f13be 0xd444af84730222 0x140438933000e 0x9c4af80cb13fa))) (q (q (w 0x1b344cc8472800f 0x262452289f9045e 0x178c1e883510bbe 0x206c3d888110c62) (w 0x21c499832b0e0e 0x26843cf4009800a 0x270a007ca8b180e 0xa542cc8a6d0d02)) (q (w 0x3c4c18d6d0053 0xf4420183510202 0x289446588a30f62 0x10f400380270012) (w 0x206c3af881113e2 0x21c499832b0e0e 0x1a245c6402d800a 0xe2c1ca8309052a))))))))) (q (q (q (q (q (q (q (q (w 0x232c451802d00e3 0x1d7c0048a25082e 0x10f4383881b1022 0x21c499832b000e) (w 0x6e2016c027000a 0x18843148a25026e 0x20e04388c7087a 0x64c2ca879f1911)) (q (w 0x2ec1f340cb8e26 0x2bec0158025089a 0x8bc44e86cd1146 0x32c4c48a451b1e) (w 0x4dc4c182bf107e 0xcac46385d90c62 0xae400280871266 0x2fc04e87d28177))) (q (q (w 0x20fc4798c73050e 0x1bd44a68983057e 0x228c0808473089a 0x105c4658403177e) (w 0x177421e80bb144a 0xb415c881113e2 0x1c1c40d875f038a 0xcac00380270106)) (q (w 0xb600280871266 0x1c1c40880bb0011 0x1404389330656 0x1c1c03888108013) (w 0x1404389330656 0x260c42e802880e3 0x404239800f03f2 0xf4c2018bbf06a2)))) (q (q (q (w 0x105c46588a300e2 0x27c40168009144a 0x206c40887b10ebe 0xcac01380830e0e) (w 0x1c21e80051266 0x7d40534009810e 0x1cac64f872c801f 0xb611580268053)) (q (w 0x21ba038cded004d 0x190c01340838dde 0x2ee45d8026814f 0x18ea065c24d004d) (w 0xc8c31888ab0f36 0x232444840d18c62 0x1bcc48f40e382f6 0x145c1088e56826f))) (q (q (w 0x5f65388a2c82a7 0x23420c9c07b004d 0x524671805d116a 0x6c63bb87e9029e) (w 0x73e231846b0ac1 0x7660138d6913f9 0xc3a0ffc8250e6d 0x12fc770420995d2)) (q (w 0x84e31b80268417 0x269a10ac64f004d 0x8b401342198de6 0x8ae22982a48447) (w 0x3a02116c26f004d 0x162c27c82339a96 0x3dc212823504f6 0x54c01342399472))))) (q (q (q (q (w 0x54e51c80f70472 0x5c11cc6ef09f1 0x8444048b9312ba 0xdbc13d40178a2e) (w 0x95e0988026849b 0x54c51c80170451 0x96c6a589a684b7 0x5e51c8153002e)) (q (w 0x58c0a9c06b004d 0x98e323802684b7 0x9a13fc2b7004d 0x8a44d34283849e) (w 0x358c3e742879a96 0xa462878c850d62 0x44c208867d1e91 0x1b6036842b0006))) (q (q (w 0x162c3a5848914d9 0x162c37c84f88227 0xa1e1438a38854b 0x1d02153c22f004d) (w 0x162c11c42b5920a 0xb0e37482fa856f 0xa1c108851704b5 0x5e51c8017024e)) (q (w 0x93212dc6eb05f5 0xbac0ce424d81ea 0x564148428781de 0x162c35c87570252) (w 0xf1c4e942919aaa 0xc26495888d115a 0x266209cc0ef0271 0x358c6fe4235846a)))) (q (q (q (w 0x16dc0a881cf07be 0x3c5c411874b0226 0x16c411c800d1222 0xc4600b80271472) (w 0xc864dc86fd1311 0x1bbc27c894d12bd 0x159c3ef4325804e 0x38c07a836f0406)) (q (w 0x3d404a43278a82 0xcbc0938db0812b 0xd5e09c858b018a 0x22f44af841d1811) (w 0x220c45084bb039a 0x194a1aec9891306 0x4c41918265049e 0x1ae035800d1b8a))) (q (q (w 0x93e06283ab16a5 0x2a5c03686b10a1d 0x83407b8151065e 0x6f403f813b049e) (w 0x4e42c5800d0a36 0x258c1ae891e80db 0x7dc148813b8de6 0x93e2d8806d0406)) (q (w 0x257a09dc0f50275 0x1ee414c42919156 0x1ac098868109f6 0x1ae2c5800d1b8a) (w 0x4ec035829114f9 0x3dc197812704ba 0x4e4036824f06ae 0x8e4381800d0b62)))))) (q (q (q (q (q (w 0x28e40138311064a 0x1bdc27c413b802e 0x1fc442806d136a 0x1b600685b10e92) (w 0x2252127c51d1d19 0x22bc0fb8d65100a 0x24b4068825f078e 0x275c1d28b19111e)) (q (w 0x1ff4117824d049e 0x4ec036800d06ea 0xd8a068ca39002e 0x223c03588af039a) (w 0x26fc53e824d065e 0x1074455822f046a 0x12ec09c858b001a 0x24b456b89cf12e2))) (q (q (w 0x352c4c289d7074a 0x4ec03680d109f2 0x252035ca39002e 0x26142a5888f0406) (w 0x1ac19385411a96 0x5e00b813b1472 0x8bc3218b1904dd 0x37b44c28ad70ffa)) (q (w 0x5e09d801705ba 0xfac1f282e91551 0x80c126887d00d7 0x25654b850c80db) (w 0x34608e812712b9 0x13e200bc017004d 0x352c2c5811d9236 0x80e13280268273)))) (q (q (q (w 0x28e2117c249004d 0x9a09cc13b0272 0x352c48d42358f8e 0x3282124c13b1472) (w 0x2b5c12484f91ed2 0x4e46a5898511b6 0x5e51c813b002e 0x584023825b0a19)) (q (w 0x6c0304139824e 0xb646dd86648037 0x1b9417d40618156 0xba4158827a8157) (w 0x15244ee413b85f6 0x269c496888f115e 0x30541f14249803e 0x2ac12b83a904fa))) (q (q (w 0xbec174827b043e 0x93e12b8916849b 0x96e4bc85751141 0x4540e68aaf12c5) (w 0x6e448f888313a2 0x5c279812f1392 0x7c2c6824d1312 0xc220dcc4f9002e)) (q (w 0x9764d2888d0aa2 0x97e45789e91259 0xd0c4938bd31151 0x5ec722425f84be) (w 0x279c12f882f0fd2 0x39e212fc0170ae6 0xd0c4b585251772 0x7342a8874e84cb))))) (q (q (q (q (w 0x9941a7889f1102 0x9244c24265802e 0x92600b825f04ca 0x5f437b80d51339) (w 0x22941a18581133e 0x5f600b8249134e 0x22cc44986c713b9 0x5f449889891356)) (q (w 0x6e4126801704ba 0x1b411a895f0d72 0x13cc37789a280db 0xbea0dcc01702fb) (w 0x13cc6da815f027e 0x4fe0368211002e 0x4fc29186b90371 0x87c46e84f9049a))) (q (q (w 0x1b6036821104f6 0xcbc53e82eb02e9 0x3144c88a231b8a 0x9ec10f80ab0262) (w 0xbea036c02700da 0x149c0b2406b80d6 0x4c63778984818b 0x22bc4478551078d)) (q (w 0x1bcc4d1413f925a 0x7dc12681b882bf 0x21ea0bac2c90276 0x24b44d388af022a) (w 0x1cb4603854112be 0x5d427c801f1312 0x71403680ab0592 0x5c126813b03ee)))) (q (q (q (w 0x4fc4eb40ab85f6 0x38c647413b934e 0x1c405541759cf6 0x286c491406d80da) (w 0x2ae00b89ab114a 0x1aa0dcc6ef13ad 0x1ae13d806d0422 0x3d72036c4f302bd)) (q (w 0x6840df806d11b6 0x5f2036c0170de6 0x1b44638a7d1896 0x13e40d081bf002e) (w 0x9c610806b0b16 0x1b4006816680db 0x294a036c211004e 0x1aa0afc9f1097a))) (q (q (w 0x9fc270417d854a 0x2c945c186dd1bba 0x22541d489d90d42 0x1b4035858b037e) (w 0x6840a082251a0a 0x854270421180d6 0xad210fc5ab1bba 0x87c36d86870bca)) (q (w 0x276435087bd0b56 0x5c27988950752 0x1b4035858b037e 0x6846828a9b0422) (w 0x8460be88c700d6 0x5c4c285f70335 0x22844c181150dde 0x5c4bc891f04b6))))))) (q (q (q (q (q (q (w 0xfa40e2858b09f2 0x6fc1d4806d1536 0x1ac0be88c70422 0x221c0e488408423) (w 0x9a0e4c1d5114a 0x231c10881a114fa 0x66a0bec06b02fa 0x1f845098b990dde)) (q (w 0x20fc0bd857310a2 0xdbc00b88831312 0x1be44bc858b09f2 0x5f4036858b09f2) (w 0x7340ba41d580d6 0x2ac44189890f2a 0x1e7426e838b0df2 0x340ea80ad041a))) (q (q (w 0x13e41b7801709e6 0x5f4036806b0b16 0x1ec16f80c48157 0x83400b84f3086e) (w 0xf2c402807b804e 0xdbc12e82e107d2 0x1ac2c584f90342 0x834055817d00da)) (q (w 0x1ed4110807a818b 0x1b405680c50f3a 0x2c400b407b8156 0xfa41658982815b) (w 0x2b446388951446 0x2ac03581bf03ee 0x4ec15b806a818b 0x1ac2c584f906de)))) (q (q (q (w 0x4ee062817d00da 0x1be40ba8c7d123d 0x57c506417589e6 0x5d4498884b1166) (w 0x57e2798e7b02f6 0x57c0bac0b112f1 0x9740e4813b02de 0x5f4055807b018a)) (q (w 0x162c27c836f002e 0x47a036c06d00d6 0x21dc013407b8f86 0x225471a80268157) (w 0x1b4164806b1c7a 0x1b6026823880d7 0x1b448f80cd0471 0x59c013406d8de6))) (q (q (w 0x1b4486811c818b 0x1b6610801709e6 0x2612066c0ad13a1 0x96c2dd411d8de2) (w 0x7140fb82b90976 0xf8c2a08667143e 0x1d2c536836b1ed2 0x50411284f90b16)) (q (w 0x188400b806d12f2 0x1bbc4bd80cd12c6 0x389a08ec985023a 0x834450883f0a6e) (w 0x1bbc27c818303ee 0x26244f385731306 0x5041128985023a 0x1b44bc80cd12c6))))) (q (q (q (q (w 0x564386411d802e 0x1ac0a082250306 0x33ac3c8411f823a 0x22843ca81f703c2) (w 0x260c08f80e3078e 0x89407a89e70ae6 0x3344b18aa50282 0x247c00b806d12f2)) (q (w 0x1b6035811d0242 0x262438681590189 0x894035811d00da 0x5e00b80b10282) (w 0x25f40cd87350471 0x1bec00bc0ad002e 0x1b6380801680d7 0x5ca056ca31004d))) (q (q (w 0x289c05640c59a96 0x352c19989e712c6 0x2644bc87030336 0x1b40628121123e) (w 0x96c0e28b78815b 0x89478a8f171142 0xccc0cd84170282 0x1c3451484bb1a96)) (q (w 0x25e438180ad1312 0x314090891f0132 0x1cfa056c02700da 0x228412d81150046) (w 0x9c78a864d05ba 0x105c2f0897b0c36 0x25e405680b31306 0x66c090891f0132)))) (q (q (q (w 0x5c6a58333018a 0x1b40a082250e06 0x1944013402380d6 0x1b6135802680d7) (w 0x89a04cca67065d 0x145c05b40ad81f2 0x187c31489be8167 0x46c077828e816f)) (q (w 0x3362b48b84818b 0x46e42486f3107d 0x4761648a91004d 0xcbc08fc24b004d) (w 0x223c0ed886e8277 0x59e6b6881082bf 0xdec0b7c257066d 0x5b4078819e82fb))) (q (q (w 0x166c2d083de82db 0x67e7988ac88307 0x9a0d0c6f31259 0x50411241c984d2) (w 0x75600b880e839b 0xbda0f0c2f106c9 0x168c68f41f78e3a 0x2062d08080841b)) (q (w 0x27b2074c51301d1 0xd0c69042118766 0x8863898f6c843f 0x2302112c1d10ee1) (w 0xcac1aa4235865a 0x4600880f28473 0x572079cd550455 0x1c9c166415d8982)))))) (q (q (q (q (q (w 0x90e33682428457 0xb241818acb129d 0x92e16780268493 0x9a126c2d1004d) (w 0xb6c013425d85a6 0x99616e802684bf 0x9a134c631004d 0x18f4013426b8c92)) (q (w 0x9fe163802684df 0x9a148c2c5004d 0x1fc013407d80fa 0x1d603a802680ff) (w 0x9a039c073004d 0x1bc013406780ce 0x916122802680df 0x9a123c247004d))) (q (q (w 0x1e401342318462 0x986130802680f3 0x9a133c267004d 0xa9c2f6402784da) (w 0x146c03f845a84db 0x11142578060854b 0x1860c284190326 0x4be2798009025d)) (q (w 0xac61e186a70e89 0x14e40da80fd0125 0x142a049c0f9035e 0x329407ec5110896) (w 0x102c65a85f1080e 0x15ec62741b58be2 0x219c011893a856b 0x9fc13e42b78686)))) (q (q (q (w 0x102c019425d84ba 0x85422e40338462 0xe404d42c580fe 0x25dc2c988a08073) (w 0x6a634681a88137 0x10606080410179 0x3adc0b18125065d 0xb1c0a9832e858f)) (q (w 0x58e0c98162858f 0x12841e78663065d 0x1f6431785d90d5a 0x98c5b442cb8852) (w 0xb3e13187f2859b 0x1842168c2b90391 0x252169c42d0506 0x5c407b81510dd6))) (q (q (w 0x82204ac48104f6 0x82619683a10216 0xb6607b822304f5 0xb6e1168eaf00d9) (w 0xbb418f824504f9 0xda216ec94f0772 0xa1c19742df854e 0x9860a9807504c2)) (q (w 0xb8618c88bf04cd 0x1ca41bd847d0d2d 0xbb638986791932 0xb4a178c4750bb5) (w 0x8b217bc2150d32 0x91c022827d04ae 0xbee12b8170808b 0xc26109822f0eb5))))) (q (q (q (q (w 0x146448b86eb05f5 0xa217dc58b0daa 0xc461e28b6d0682 0x14f403b8b33065d) (w 0x15541ef407789d2 0x3964018431f8ab6 0x1b8412e85e91abe 0x345458c23068e)) (q (w 0x247a018c0a70ce6 0x1364998005009a 0xc42191c31f11ad 0x1c4c0598e2900ee) (w 0x12ac28c86bd0566 0x6bc2c883bf063e 0x69412a8513031a 0x1de0748315001a))) (q (q (w 0x8ac059cb891abd 0x3a600680a7054e 0x63605382a70be1 0xa62022c04504cd) (w 0x696016808f049a 0xb6340802d0bd5 0x95614682930459 0x4a41de817d0491)) (q (w 0xb2420682c682fb 0x218407b813a8493 0x25b209dc0c5051e 0xbfc0b7428d9a32) (w 0x5bc05d802882df 0x4a409d402986fa 0x3438980288253 0xa3e19a8e9e8053)))) (q (q (q (w 0x3012149c73d08c1 0xc9637a82c78052 0xa0476c4327826e 0x9c15386528503) (w 0x95c4a240278406 0x153c2a68270866f 0x9c11e830d151e 0xafc299883f0326)) (q (w 0x16fc15c82bd0576 0x34d411c88e114b6 0x1ec44a8870303ae 0x20643f4881b0ebe) (w 0x1c1c40b8807051a 0x260c25d84510656 0x934007423992c6 0x396c07a87d30a72))) (q (q (w 0x20fc0c981f502b6 0x344c3871311b2 0x205c40388190fd2 0x3e4c184510e0e) (w 0x2a940f6849916e5 0x14cc2a8817b146a 0x1f0452d85bf0da2 0x12ec38388190fd2)) (q (w 0xcdc441417b9142 0x7140f189c311aa 0x33fc091800f02f6 0x2544006873309e6) (w 0x1c1c40b8807051a 0x260c4b184510656 0x1bd437982391142 0xe34347400f864e)))))))) (q (q (q (q (q (q (w 0x11dc55a856b050a 0x19741058de11d36 0x111409e81eb057e 0x260c25d800f12ee) (w 0x201c379896312fa 0x1ec44f887c10fd2 0x206c4088819102e 0x2544228832b0e0e)) (q (w 0x8a42248141064e 0xe4c08581de801f 0x2a3c24c85fa827b 0x1a243608ecd08f2) (w 0xe2c1c683910e8e 0x5ee299856912a2 0x104c0d4831d1469 0x404397850f0cce))) (q (q (w 0x5ec2d781df06a2 0x1fbc4a8873309e6 0x201c40c87c11022 0x15a42a084bb102e) (w 0x4f40f48a5b0a66 0x1c4c383881b0ebe 0x5ec27a897682f7 0x27c440d875f130e)) (q (w 0x34020bdc7071022 0x6a412187210f6e 0x1d9451a84950932 0x14cc09e817b0a9a) (w 0x260c0cf81e914b6 0x1bcc4b1885f12fa 0x1d7c3e08807051a 0x206c40c88170f62)))) (q (q (q (w 0x11443998f310e0e 0x14bc193830312a2 0x8a42248703001e 0x1bb417c82f0801f) (w 0x166c273887112c2 0x5f430c82ed07be 0x5ee0e687130d3e 0x3140aa81510491)) (q (w 0x207a062c2df0276 0x11d42a0835118f6 0x4ee0538e090ce6 0x55600786f502f5) (w 0x8b40bdc075065d 0x251417a827f008a 0xa9c14380a701ea 0x5560aa8c0482fb))) (q (q (w 0xb241dc80cd11a5 0x3362e980c50b8a 0x4ee310813b12bd 0x78c41f80611105) (w 0x1f04450813b03d6 0x204440c89f1159e 0x33448f832b0e0e 0x50431088c70dea)) (q (w 0x3c0aa8c0512ee 0x186379896312fa 0x217c0f4813b1809 0x258c4be8061051e) (w 0x8a4224800f0de6 0x27940fc8310801f 0x87418a83bf0d56 0x2782030c5170e26))))) (q (q (q (q (w 0x129c25482a702a2 0x8741df806113ca 0x164428b84f90252 0x2f424b829680c3) (w 0x7142b282b90e56 0x12841e983d106f6 0x1e5c1c58e2b0566 0x1c4c10e8315077e)) (q (w 0x1bac11340bd801a 0x6040bd81648253 0x4ee28b80f5040a 0x2fc048809f07bd) (w 0x132c1ef40418082 0x182020c04109aa 0x27e00786f50dde 0x206c3d880bd1809))) (q (q (w 0x27c42f828f0e0e 0x1bcc49986f508a2 0x4ec067409f801e 0x1862c889c100c2) (w 0x1b0c3e682bb1a51 0x247c649824103b6 0xe2c34488df0cce 0xefc517872b0052)) (q (w 0x25fc4c38713062a 0x201c37789831292 0x1ec43af87790fde 0x1c1c40d8811102e) (w 0xd44030885f051e 0x114400786f5013e 0x1bcc4be893312c6 0x24014891e80c3)))) (q (q (q (w 0x18437a8c0512ee 0x18600786f312c6 0x50c34f831f0061 0x3c0308c050dea) (w 0x332018c6f3118e 0x247c4bb88c70dea 0x2447c409f980a 0xab204fc09f12ee)) (q (w 0x247c6028cb71766 0xa3c36f8bbf1022 0x25dc20b809f10be 0x1bcc4b1897d0062) (w 0x1c0c500800f00c2 0x44c17d83de801f 0x92c02786648063 0x1861da81f107c2))) (q (q (w 0x14bc1d780311809 0x3c38186f5002e 0x27e0268c048063 0x3c1e686f30062) (w 0x2ac05d895e8063 0x247a066c8c7017b 0x217c31080cd1be2 0x1bcc4b1897d12ee)) (q (w 0x3c37a80170062 0xc625a8d42801f 0xb72066c55716f5 0x1a040d240cf8f92) (w 0x1b4151837a8277 0x9ac153822d012a 0xf7a04ac51b00fe 0x9141bd41438b36)))))) (q (q (q (q (q (w 0xc1c1a683190b66 0x546164816f129e 0x2bd4332831307bd 0x1c4c17e848f0276) (w 0x166c438825082ab 0x22c17685db07be 0x14e20b2c6190d3e 0x343a18d2109de)) (q (w 0x4cc197417b83de 0x1b8c136889901fa 0x9ac29d817b0dc2 0x6f20bdc07d0b4a) (w 0x5440614095812a 0x1de006800f00ee 0x17ac1fd86e900c9 0xb42032c6670be2))) (q (q (w 0x59403b40c3847a 0x1de00686f5001e 0xd9a0c0c205146d 0xa9c05d82e1048a) (w 0x19920c9c2c904d6 0x27404780bf0522 0x1e5a05fc07d0d8a 0x91c16d419f8e26)) (q (w 0x69603f894500da 0x20fa0d4c27f0459 0x231c38988d902aa 0x205c40388190fd2) (w 0x1c8434e41558e0e 0x5ec41f8d9b1de6 0x4f44508155130e 0x1ec43af87e9100e)))) (q (q (q (w 0x1c1c40d8819102e 0x9ac15381a510be 0x187446386f5001e 0xcac4bc897d1306) (w 0x257c3798933123e 0x5540a88c0482ab 0x55637988c70dea 0x4cc62681290a21)) (q (w 0x640c541298856 0x1aec65481050dae 0x14d469f803b1a52 0x3ac68385450b72) (w 0x1df43f787e90972 0x20643d8875f0ef2 0x217c383881b1022 0x25244bf88c7012a))) (q (q (w 0xcac0f189830c3a 0x3c0a8891f12be 0x220c4be88c70dea 0x1bcc499897902aa) (w 0x1dc6024019980a 0x59460240198032 0x231c37a800f0032 0x3140d240198de6)) (q (w 0x3c4af826b054e 0xee37988c70dea 0x104c2fc88c30391 0x15c7398e67047a) (w 0x3604172814d0002 0x1de43af81111d82 0x201c40889f11036 0x9ac30e8707102e))))) (q (q (q (q (w 0x64c48f4077854e 0x25244638077012b 0xa3c0f48959030a 0x25e401d852b10be) (w 0x24cc37a800f0e06 0x25f44c1801912ee 0x1fc0c0403b8de6 0x292c11340778a42)) (q (w 0xf6436183510cce 0x8f42fc81c90572 0x402b8e731cce 0x3604172814d01ae) (w 0x206c3bc875f0f62 0x4441538817100e 0x1c1c40889f11d82 0xcc19740018c3a))) (q (q (w 0x2fc2cc83870022 0x228426c807d00d2 0x7140f281d1107e 0x1dc42f8185118e) (w 0x404a401184d6 0x2524463826b0022 0x1dc42f81851306 0xec03b828f12be)) (q (w 0x25dc49986f5001e 0x6379897d0032 0x5c44c388cd07e1 0x2ad41a8835b09f6) (w 0x247c15c82470656 0x314116806d05b6 0x1874463826b054e 0x3c03f897d1306)))) (q (q (q (w 0x220c4bc81e30dea 0x4637989330002 0x341a019c1e30f0d 0x444af403b8656) (w 0x155c0c88c048023 0x1b416d805308ba 0x1bd403f826b054e 0x2882034c00f0a42)) (q (w 0x1ee29081f900f6 0x1a6008806912bd 0x231c12b8223019d 0x58408f87d2812b) (w 0x22fc10140bf90c2 0x1a243a040cf862e 0x33c18c823d1792 0x203402a811b057e))) (q (w 0x4943e487d305b2 0x261c3348095017e 0xb24062897b0052 0x1fc008852100d2) (w 0x231c37a800f0e06 0x25f44c1861d1266 0x8c0010de6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9408920467959163625593),(2,139103321989175),(3,9335079445721493610551),(4,76472860089295311148228663),(6,163),(7,140203169218681),(8,9408920467959163592825),(9,1139516820543406132),(10,9335065932723051700289),(11,12953264180),(12,1148544363246649465),(13,9739988968855646052358),(15,8322211925),(17,16711688345),(19,614090803521128584700480258100),(21,13423386765),(22,1139538264443338925),(24,12987016787981033013279),(25,12986944727088997343261),(27,1121522216397889737),(28,9961593105865477586959),(29,3568283947207985035594738907818255219693977629),(30,36573843218329037118291988),(31,1121528813736173721),(32,557138910629564697202163515527),(33,8412431456273702166628),(34,70124560519167617329586228),(36,99135754568062822179741766),(38,139103321096256),(39,12953460911),(40,2292152473388247490218667104722969),(45,2576165633193640785307732891901977),(47,900799095948648457),(48,77076142290410862833541172),(49,21763099804354644795244548),(50,6896593738637736247949122121408564),(51,9731907719),(53,16712016073),(54,127554490237064),(55,13490004103),(56,2040049),(57,9731907717),(58,10268778629),(59,1013420427614298164),(60,13490004101),(61,8301940144115842875444),(62,13490069641),(63,13490135177),(64,9408879927867479810249),(65,136349643415576),(66,1031422181739896884),(67,16979255381),(68,76471974253766605508370457),(69,77078356138427324688515124),(73,631407152220891777286089515060),(75,1013428127551529107),(76,8523364146484884848772),(77,1013432517476909086),(79,123703178985536),(83,16175145189),(84,7121267437711665987636),(85,869298644213579828),(86,6936777502618954014772),(87,13422764104),(88,712789),(89,9335137996365947699364),(91,1117019159009239113),(92,3894608917767221163033456753688596),(93,125906699345972),(94,869295344269074484),(97,1044925282630639655),(99,8560320698774136848533),(100,127008962437172),(101,15503646887),(102,68010194902618253036880031),(103,57733181580107307937882248),(104,9150553418602596302968),(105,116010960257179),(106,16711983320),(108,2157838287861430981179370899007974044736021354118555680772),(109,58491711151697928791387780509860093977),(110,2040037),(112,9187505487083564621908),(113,138548934877277),(115,5172640921855542077620071496433820),(116,76473450452714647967096884),(118,792320012116377257676275900445),(119,84122639949876),(120,86321663205428),(121,9408979013654874849332),(122,86321931657268),(123,84122639835188),(124,86321663090740),(126,8191322758109136986262),(127,106691098164737344025075717),(129,99136086640974748669124625),(131,56830176156968597781772357289642287129),(132,12986944728737727979552),(134,16913186937),(137,1148557006959288372),(139,9408979020254293754028),(140,7969709596305851031604),(142,118209782014004),(144,136901479833684),(148,36890438098804921939714766952058642484),(149,15301509173),(150,16107044951),(151,9334597489634342150199),(152,16644022356),(155,12214804534),(156,65289927205902523059724340),(157,9335083928977405091985),(158,11437526296992652976153),(159,614073271440214840638880809057),(161,1148540514956067020),(162,1860056472474837047),(163,16912449560),(165,84627500849890621204365319),(169,10268778631),(171,16711024724),(174,34155733495837676966182929),(175,9150287705672744706081),(177,972865490711134353),(179,1697926886091186238),(181,16643981365),(182,66497856775239681491230772),(183,139100503253044),(184,103366039732276),(185,16913186940),(186,15033172055),(187,138555177050236),(188,7379544372741266898996),(190,8892362056913650917428),(191,981897982155620454),(193,140202699579596),(195,96717496956336108350971925),(196,9335137995816192155848),(198,1085497267937902644),(199,76775645027646455489609894),(203,16107044936),(204,1148549861811642583),(205,8053899348),(206,97867541938228),(207,1148557008301170740),(208,136351656353846),(209,66497856775238581174181940),(212,1085495065290506376),(213,4685968447862754230310),(214,1035932929870848134),(216,4783682726141453019239735569762428659135881236),(218,41210855092472251018873273622220497016),(219,16913186901),(220,139654620758141),(222,968384431541919796),(223,106115557072948),(224,16107118704),(227,16644866133),(228,1044931881714614408),(231,123160135065756),(234,1148557006152826904),(236,16711860310),(239,93696215424967663081955350),(240,1139516821147476115),(251,990912328974688415),(253,58337681405932862709162129),(255,38387564232380474274218046),(256,279805582297442755326731616278),(257,96768164659336),(259,544751954487240799467821211788),(260,4686017990753968709657),(262,972895730904850567),(264,1148550409084174511),(265,16175145191),(266,16175145161),(268,136354475016277),(271,9408965514404019552462),(272,9408979014206577189026),(273,11074052148),(274,11806208971389683359769),(275,846774597487591476),(276,15033376864),(277,5132046386948660105942762339450932),(278,127555161325704),(279,15503581351),(280,15369281669),(281,1008924524299657312),(282,314473343821889584590508974105),(283,9408884439714182652111),(285,1017926779175133331),(288,108202919607636518232317959),(290,12282355879),(291,11745419399),(293,12953460909),(294,11879686289),(295,9408708777334388236340),(297,76473007717344430653481012),(298,130307698565256),(299,11611185204),(300,1035927981531652230),(301,1008893184325640276),(302,132503634845858),(303,12953460881),(304,128103373414452),(305,16712016101),(306,16174817457),(307,127555161342116),(308,15638257893),(309,15638241481),(310,1044961022799544372),(311,15638257865),(312,307041168527758110209454997532),(313,138555176222816),(314,1139543212379906212),(316,4686017983607143129113),(317,103365100077108),(318,102266259734690),(319,16174686383),(320,13577312602188096708653),(321,15503515783),(323,90170222338100),(325,66800826099900788803485832),(327,83571004416057),(328,11879702673),(329,2292174755704676234238833057022001),(330,17046683769),(334,117657945710616),(335,210015244132399),(336,34155733486830477845659665),(338,8560257634635324358809),(339,15369281588),(344,1148544913472086175),(346,38386973855481679487164441),(347,136896043286552),(352,10469974044),(353,124807187431476),(354,8892303535410215698585),(355,1148549858656722996),(356,12282388532),(357,628946084029577262529404018834),(358,136904567349401),(359,1121524415353061461),(361,1071984270166794375),(362,12214640694),(363,314470925711982435748956061728),(364,103364361756724),(365,8560325178182092259462),(367,125906363514932),(368,70124671231164953828556962),(369,1139548160047816861),(370,10330428900450345598981),(371,103915862532148),(372,12550823988),(373,12013690932),(374,9408979020802505850932),(375,3837386685925652897799),(377,9408979025199075967028),(378,842263300809064500),(379,1148550411634417799),(380,139100906020916),(382,139100905775156),(383,139100905906228),(384,1139548159443443764),(387,1148522920622260345),(388,132506655146159),(389,160950945523586523114898718742),(397,139102583488540),(399,139103322218702),(400,17047519358),(401,9408979012007554039970),(402,140203840168057),(407,9798992004),(408,1896049531741986838),(409,14362280022),(413,139102583783488),(415,15385156547615750807578),(417,2040039),(420,968374535333134468),(421,9335043388884110295092),(422,118209782145156),(423,16711753881),(432,1139511321575858228),(433,314470925933356875430741934111),(435,851275997957562420),(436,100616321007668),(438,103363288014900),(439,106115556941876),(440,240188175866946180767973294100),(441,869298643609600157),(442,1867901),(444,139100100599860),(445,1139514621251829812),(449,1139532215585316948),(450,9408974489714014150812),(463,240188175608732309326825422865),(470,999917878962077875),(472,38387453349227657217417241),(475,860288145685758111),(478,100617059221556),(479,1148557009174143191),(484,9408879922918737567889),(495,14631420108),(502,3006815),(503,7379269648765816537155),(505,314466088827941205981486301204),(507,950348591616016516),(514,8302025743298309906577),(516,38386973855493774786355225),(519,112163609419908),(522,1612350795918467145),(527,139102583701558),(528,13503584176538181550126),(530,15302656096),(531,3122248622473400868261741403772090590672715801),(538,5152281742740121750094793346826382),(540,1035941177416278150),(541,15301533781),(548,12885893184),(552,1080990367828877417),(554,1148557008704299215),(562,12885729344),(563,37480722248663321169739820),(564,932334193106534532),(566,138555109081173),(570,1148557009375502524),(573,8560262140434176327816),(577,76473450452699251851149364),(579,1121528813736173783),(582,591802740562287875329559494688),(583,9335083938325132976273),(593,16107044965),(594,16107995248),(596,1076479072627450006),(604,12987016787980898795549),(615,139103053660317),(625,38386973864497125548875801),(626,8855446084306689687696),(629,4685909887870237401113),(630,122609909522578),(634,846844683086724166981721186329),(637,124807187562548),(638,257520848090801439051752808456),(662,124805576818740),(668,1148522919883980959),(669,968361341596360756),(681,2515281262251981731506388558430236),(689,138553499295900),(695,29319587378422851043532808),(700,124523528879920601868279825),(707,105785658223679725256687646),(708,626436047737679108764867158041),(709,139101174472756),(710,1139516820878950452),(714,1148557008704381135),(715,1139516820879081524),(724,13422600264),(726,16643711061),(729,103366039478324),(730,314470019017617731374211850271),(736,138550679609398),(740,84628386334138555909193748),(749,15436906723),(751,9408979015306290102356),(752,16712081637),(767,77078356052833090762080308),(768,16643981399),(769,7181353014),(770,1076488417469587590),(771,1139535514053419196),(772,96718751334929271772938265),(775,86321663098932),(777,14362288214),(785,1080989263015518292),(789,1085494519158644788),(790,9335083949869669654580),(793,96718751551107551914565649),(796,15301697621),(815,18777576763039185704515063686598361120),(816,138553766740053),(818,77075441242078467832651828),(823,138551350698048),(826,1085494519158907081),(834,8855504620655411175476),(840,1697926885889548343),(845,1031427678694064180),(847,1148557009375387855),(852,9408979015305954599074),(855,1080995317645164718),(857,104465886789684),(861,3568500366793346693032449944603238202729480198),(871,1961803823506102849459480448224586518935529353112981790726),(873,1031448023215833172),(874,140204712779966),(875,36573843218329037118275592),(900,7637744768020833730696),(908,140203706245335),(933,1148557007965921332),(936,140202430939295),(937,1139516821348810804),(938,1823994134176776196),(942,9335043396580154703924),(943,3547447),(944,1139542110049198132),(945,2576145827361938038853907807453232),(947,3318025),(948,3350799),(950,12987079838376621506589),(953,3449113),(955,3514649),(956,3547417),(959,3383583),(962,12544222866020157857817),(964,1783483730447679532),(965,14942340130748496445506),(966,1819512527466643500),(969,279805582297411222430007156758),(975,1139534415615606868),(977,1139508572796952628),(978,8043748802220925706402),(980,2793793),(982,70125851971419304699134088),(984,3547457),(985,314470925933374897526504087590),(989,38219666111917371400678599988664385588),(990,1148550411030347951),(991,15237582597774584889369),(992,3514697),(997,314470925933356882029489668128),(998,67297846542059583611342566561849425926),(999,1139548159443738676),(1000,18777313061996523439871318722867306518),(1003,512564606734553706001419346056),(1012,3514721),(1015,3383655),(1016,3449191),(1018,16711868617),(1021,77078356133924276696260796),(1023,9408924951215812640820),(1027,3481969),(1030,8302007694811181654068),(1034,14647043593583743614985),(1038,9335043399330544500896),(1039,36573843403009610880581664),(1040,3416445),(1043,626473226597592421681140826272),(1049,1031424930250530868),(1066,16644751480),(1076,569517707998579934007720591494),(1077,1144014920733589556),(1098,869298643609600052),(1100,8560320698774203703348),(1114,14647012062339038109700),(1116,103364630306868),(1119,105016045478050),(1122,9408979015304142626978),(1126,9335097462319832473652),(1128,65803925514002631188444720421774032925),(1130,9408839372927153725590),(1132,500954135271504590834185972977202096439313),(1140,83023128240212),(1148,16912425044),(1153,475422778704764485921533329460),(1155,16644866132),(1156,16644866148),(1161,1044962122310475815),(1164,93696436745360301518741529),(1165,16644022392),(1166,136904567349449),(1172,2031741),(1175,125356540076086),(1187,9335137994716479037604),(1189,1139500876215558196),(1192,67),(1193,36573843258877928788131872),(1197,9408924972659309617328),(1199,1867897),(1200,77078356052838589796892830),(1207,77078356084381927519543348),(1222,139098758209588),(1240,84627205701971148200394772),(1243,299612925157292575807024316436),(1250,1040457421494190213),(1261,76775645023141755612676297),(1265,2892057),(1267,4685981958111478079561),(1269,16644276252),(1272,3383639),(1273,77078356093389130666623135),(1274,3383607),(1277,18740416487078581047050260),(1278,15302574166),(1279,12986944723789791436832),(1281,693275741660924309344107044884),(1282,1720444884228038718),(1283,8560320698774203957381),(1285,1040457422434017446),(1289,3383679),(1290,689133764974641182),(1291,2292184663456931848695686485180433),(1295,1067421288924741716),(1297,869299742987010207),(1308,1753174),(1309,21103786600415720133422095515993243679),(1310,38387564200849228897583136),(1311,15436030054),(1313,12986944724889504325663),(1318,3416405),(1323,1139540463332327612),(1325,36574175444404036694376480),(1329,240188780329896536974230421536),(1333,9408884439714182586569),(1337,11437526296993122934822),(1341,5866771764703841648776),(1347,500954135271504611083693451522241779335200),(1351,262470492037476332793191841836),(1355,7933005284632488460420),(1362,689132662241525788),(1371,8449622213886123122823),(1378,1445725306958438462),(1380,299615645240548861401681559577),(1383,15237402453789557317663),(1386,279796514173059892656782622737),(1388,8194885795656482901272291365355549),(1391,3449161),(1401,125354526810136),(1402,1139531116677685405),(1403,9335097462319832735945),(1404,626464157218677831915835392145),(1405,9335097462319832735908),(1406,1139534964633067667),(1410,5152281742740121736583994464714894),(1411,125357748035656),(1419,12987016787981905764384),(1421,1148548761561579679),(1422,869291495978688669),(1424,160950945523586512668665757716),(1426,76171219038349435975631020),(1427,1017933926738911410),(1437,279807093712985204193264795680),(1438,138553766936661),(1439,139653278580821),(1445,240188175866946180767973277704),(1446,9335097462319832473764),(1447,9150485859658302169097),(1450,9408965499558397722799),(1451,160950945523554989120541605908),(1452,11437274089914821238809),(1454,15301845076),(1459,13024468731280420044880),(1460,136904768675993),(1463,4868332964281059952614886513688712),(1464,7969709596305985249416),(1470,15033409632),(1473,1085498367650930864),(1477,702645114888167556),(1481,16711950551),(1488,62569327548896197049720968),(1490,999917878961823879),(1495,9150553435095270719608),(1499,125357211164736),(1510,1612380483202383975),(1511,972869339471618183),(1538,2064505),(1540,1080990362929848404),(1548,8892402626148500578480),(1552,16711950489),(1553,1139548160853319900),(1570,71939277553794800009076881),(1574,85772108734599),(1588,106389641527147772022104089),(1589,5172633493913001082869988163313719),(1595,140204712902846),(1605,26296534923594534450618397),(1607,4685909895569302077472),(1608,4685909893919564873760),(1609,11437260579666835742739),(1612,140204712763580),(1613,12987079838376621940768),(1618,9150589481488032718968),(1619,614083549412853626103112319096),(1622,12987016787981436035104),(1624,16913301588),(1626,9150553421901131186296),(1629,14093884491596093202487),(1634,168797668150216573936684183442075429158916),(1641,999917878962176135),(1649,12986944719391476154397),(1650,9335169515514481582200),(1654,999917878961037335),(1659,549710667370013839713662861458),(1660,122408425186410819356295234),(1661,10367349423391681855510),(1663,1004420922860011550),(1664,8194885795656482901274490455908384),(1667,3568273057008844520987282489614879135558271005),(1670,995384038536683655),(1678,72846340893919642727358599),(1690,96717644530285399425548319),(1691,53198639737299335484866695),(1694,1396151622303997977),(1699,1148538315999994054),(1701,16711868569),(1703,1085493418036633764),(1705,8191322758108935348359),(1711,9335137996365948010660),(1713,1008928926910218396),(1718,1860056472676524094),(1749,14093884491596093440062),(1751,279807698175895011507852148768),(1753,8153897781426361991190),(1759,9335178527112722612397),(1761,8191322758109539254407),(1763,139102986592444),(1771,11806208974138932191257),(1773,131956697071701),(1775,11437553318590484504598),(1776,111225344864159680946511889),(1780,38387453493361538668937248),(1781,1396198901773959223),(1796,1148557009375502556),(1810,1117003217701371920),(1816,16711950537),(1831,4685909891719199383577),(1839,123314344747336099095494722),(1854,136354743689336),(1860,1693419987928686648),(1861,1585320401457225760),(1871,10201538584),(1872,10201374744),(1882,1071984270166999175),(1886,112163609419925),(1888,1540287703248461831),(1889,1720444884026400827),(1892,1035941177416278183),(1908,5608377720134768689176),(1910,869295345343234198),(1912,59847953106111429574983815),(1913,12987016787981905371153),(1916,9335097462319430082761),(1918,14905446628856175190060),(1944,819738703185846329),(1947,53199193144132843315757192),(1960,9371648620262064889941),(1979,9150287705672744869909),(1983,5829873772402676318229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0435d839103bd 0xb1c48f40298222 0x1d7c3bc89f10052 0x1c1c40d88110f62) (w 0x220c008885f051e 0x1bd44c1861d0002 0x25f44a4897f1266 0x6379801912ee)) (q (w 0xb6a008c08b1809 0x257a00cc06d00a6 0x231c0084029854e 0x1bd4379800112be) (w 0x162c3fd4001801e 0x97c03e822c8023 0x209c0ca856080a7 0x1d2c2c580f30332))) (q (q (w 0x18202ac7130226 0x1bd4014406186de 0x35c08589b68053 0xdbc030827b1142) (w 0x1a600b885f065a 0x2d72008c01100a9 0x3bcc41f805304d6 0x1a4008898701c6)) (q (w 0x20643f4800d0052 0x217c19689790e0e 0x25f430e86f5002e 0x10f400081970de6) (w 0x3a2c0834011801e 0x25fc450825b03a6 0xb9406c402992f2 0x220c0ee8a030972)))) (q (q (q (w 0x444177802900c2 0x27c43f4801112ee 0x206c40888190ef2 0x25fc00689790e0e) (w 0x65c4be861d1292 0x217c196800f087a 0x1bcc00086f5002e 0x41e6891f013e)) (q (w 0x3437a80bd0de6 0x1bc12c40118002 0x854108822d04ce 0x9941f1824f04ca) (w 0xa621e86b50152 0xf7c26d859f042d 0x2c945c186dd1832 0x22541c286a10f7a))) (q (q (w 0x162c00b895b0ffe 0x99401481bf06de 0x400886f5042a 0x137a000c00d001e) (w 0x304384829908fe 0x262007c24d011e 0x10a413782a50816 0x2712008ca0b0506)) (q (w 0x139c57e832f0462 0x2bdc01683df04fa 0x8bc14185d904de 0x11ec1ef40299416) (w 0x1fc28d8d470102 0x382202ac42904de 0x133c2b040698312 0x8843548c990b36))))) (q (q (q (q (w 0x20622a800d118a 0xcbc13e86a71d69 0xb6416182e904ae 0x3d43d1898d1296) (w 0x29ac014408b85fa 0xf7a014c26f0bb2 0x23e34f82ed0e32 0x31c13e82e90339)) (q (w 0x176431582a70612 0x17fa04ac213001a 0x8dc0638afb0286 0x2662ec8269054e) (w 0x5c2054c1e3103d 0xc1c18c40bd85d2 0x2fe16480cb02de 0x29ac13e823b065d))) (q (q (w 0xa9c33a89c50612 0xbdc10985d90c56 0x1214342827a8183 0xa9c2f585ed018e) (w 0xc8a062c5d904d2 0x165419140cb8b22 0x15c42de40d98b22 0xcc25c803b096a)) (q (w 0x3244af403383c6 0x257a01dc6f50002 0x402a86f50132 0x161a02acc050076) (w 0x1b0424d842107da 0x2a1c39882bb0cce 0x4f445082b106f6 0x15a43af87e9100e)))) (q (q (q (w 0x206c40c88170a82 0x18a47448ac914b6 0x17cc00687330976 0xcac27989830002) (w 0x217c0f4803b123e 0x1c4c379897900aa 0xa44af403b8dea 0x4006803b12c6)) (q (w 0x257a01dcc050de6 0x401d89330102 0x1c1a01dcc050de6 0x204469a8a430d7e) (w 0xcac56787a70fc2 0x1d2c0e98db280ab 0x45402a893303aa 0x1bd405f891f0aea))) (q (q (w 0x46202ac6f30002 0x13d442f4099954a 0xcc46c883f0132 0x1d7c4f887e9100e) (w 0x204440c88170f62 0x149c3148e891036 0x25244bf870312c6 0xcac4bb89791306)) (q (w 0x2be435382d28133 0x68c0b680d7065e 0xe0c08881e9007a 0x7bc04583c910be) (w 0x2364441883f05fa 0x1ec43f488070066 0x1c1c40d8819102e 0x1c4c4a4897f001a)))))) (q (q (q (q (q (w 0x247c19580551142 0x9bc37986f5017e 0x14e43a840338002 0x2bdc53588cd07be) (w 0x9bc01986230bb2 0x247c389800d0132 0x228400086f5017e 0x25e401d897700aa)) (q (w 0x31da019c6f31306 0x1d2c1da80611ac6 0x228401989330226 0x260c37a800d00aa) (w 0xec379897712f2 0x3646024033980a 0xee0008033001a 0x27ac1a88c8b1141))) (q (q (w 0x540cf85df13e6 0x400687030b2a 0xcac01989830dea 0xec4bb8325123e) (w 0xcc04f8c050de6 0x1a44af40338de6 0xee60280010066 0xcc01d80c112bd)) (q (w 0x600680010dea 0xce1978a971aa5 0xcbc019852f19a5 0x13ec063403b801a) (w 0x156307869a807b 0x152030c2e9164d 0x12a4065405586de 0x2043fd4069877e)))) (q (q (q (w 0x23c350837a8103 0x4cc6e1408b88ea 0x19c039832e811f 0xd9c12b800e80cf) (w 0x3e00683c30a72 0x10e47648047004d 0x9ac118822c804f 0x1b3c35d404780f2)) (q (w 0x2667a8898880e7 0x2c1204fca571abd 0x1fa406d40bf8556 0x3063d587af0ee6) (w 0xb5a065c3ef12a9 0x1a546f440d98aee 0x172206dc5770962 0x15ec27140e399f6))) (q (q (w 0x3b40d887ae81d7 0xdfc09d40ed83c6 0x4461188a06820f 0x3cda08cc20f02c5) (w 0x1a2c0ff411b8522 0x496167870a823f 0x1c2c13187010255 0x22d40a6412b82d6)) (q (w 0x2d3c27e413b902a 0x28f209ec9711092 0x1742b741438af6 0x3413e405d8802) (w 0x5460068a22829b 0xdca0aac00d1639 0x341bd4161801a 0x59600683f682c7))))) (q (q (q (q (w 0x1e920b5c00d08d1 0x340fd416d801a 0x60600683b682f7 0x25ba0c4c00d0cc9) (w 0x341a5418b801a 0x64e006881c8323 0x14e20cbc00d05e5 0x341034199801a)) (q (w 0x6fe00688be834b 0x8aa0e6c00d0905 0x3407341d1801a 0x5f6006817c81cf) (w 0x972067c00d019d 0x3402241d5801a 0x2ae00680aa808b 0x24a0edc00d05c1))) (q (q (w 0x340144093801a 0xce00680328053 0x22a034c00d00d1 0x1eb477c400d801a) (w 0x16d2045c26b080e 0x5441f241df8af6 0x75c2bd8a3a83cb 0x131421182c483d7)) (q (w 0x92c0f241ed8a36 0x47a0f2c15503e2 0x180c4e6893d072a 0x8340b541f98cb6) (w 0x7ee37e897c82d7 0x592090c121123d 0x79c09e416589d2 0x13c0b0413d9092)))) (q (q (q (w 0x5320aac15503ca 0x1ac38541618496 0x7fe26383de83cb 0x81603c806f065d) (w 0x8e44d8023109d 0x357a090c12110bd 0xcca103cc230dc2 0x7740d8420b8162)) (q (w 0x4ae37a812a841f 0x261a107c951041d 0x13c0b0404d809a 0x846000893082c3) (w 0x26aa109c0011285 0x29c05942158002 0x33e4084878a8167 0x4260f18ce30eda))) (q (q (w 0x7fa10bc04d12f1 0x7c4b141ff89a2 0x1bcc10b421d92ca 0x7cc57a80cc842f) (w 0x7ce0008974819b 0xb2a110c0011311 0x25e28989db012e 0x1860a6812b00c1)) (q (w 0x8ae34586910e0d 0x1fc41878ced0bf5 0x8c6418882b0ebe 0x31a211bc04f0299) (w 0x1fa43d389b1030e 0x34f43cc89f50eee 0x81a0c3c10b0726 0x81e09582a7014e))))))) (q (q (q (q (q (q (w 0x17aa11cc2f50299 0x75c3c9423b89f6 0x21ba121c11503af 0xcbc07782499d3e) (w 0xbe4017827f008a 0x63427d852d02c6 0x29c15386731abe 0x7dc10d40458256)) (q (w 0xf7c68e81d5179e 0x64116806d05b6 0x7b4008807f1a9e 0x4ac0be80a7054e) (w 0x301409f41ed8a36 0x1b9c28681590376 0x6740df8345018e 0x75402582e902e2))) (q (q (w 0x49c116806d0032 0x29c153809502a6 0xf340be856303da 0xb6a025c12b0b62) (w 0x6e209fc32f00ea 0x7b404a813f0096 0xa9c0be82870ac6 0x4ac2d883cd014e)) (q (w 0x28e402281470106 0x12c000891a8097 0x1392022c045028e 0x1174287804b816a) (w 0x4fc00c822d024e 0x9ac03f81bd0116 0x4ac15382870022 0x2f40a640838a36)))) (q (q (q (w 0x1b41bc824702c6 0x22e0958153045a 0xb64036822f02c5 0x22c197813f00ea) (w 0xa4a03ac12b050e 0x254c2b6854f06a6 0x37a406c881f0cbe 0x12ec195839503c6)) (q (w 0x260c48f88831812 0x22e4a8897f12c6 0x12ec05440958de6 0x274c44980990656) (w 0x25604a821103e6 0x12ec2a581e30f95 0x273c4478971072a 0x26fc4c2892d13ae))) (q (q (w 0x1d430a8269012a 0xa9c0a3894b0106 0x4ac2d880451472 0x117423d804a8107) (w 0x8b40368019174a 0x9ac03f81bd027e 0x4ac15382870022 0x24a404140118a36)) (q (w 0x12e37c81468033 0x192041c001130a 0xae41238b3b02c6 0x4fc0a9822d00da) (w 0x1f8c52682a7050e 0x94a032c12b0b7e 0x3dc2d0859b0a5a 0x91c0d6832f0e8e))))) (q (q (q (q (w 0x1b2c34482b90406 0x1c4c15382870d82 0x2f3410140958256 0x4ac15382b90d6e) (w 0xf543448c6a8133 0x58c04a80991b5e 0x1fb43d8871306a2 0x1f9c40387e10fde)) (q (w 0x98449689bf0b7e 0x223c2a581e300ca 0x4ac4c282a71296 0x53433380948133) (w 0x13c41fd862d0bde 0x13ec13d82e901ae 0x194130809902e2 0x201c3f18a4d016e))) (q (q (w 0x152c0f185bf0fce 0x2614153894b111e 0x1d2032c12b0976 0x20c032809584d2) (w 0x6400089cf12e2 0x11415385b10022 0x66124812b1472 0x4ac109801710e5)) (q (w 0x4ac00b8448808b 0x1b2041c01900cb 0x20c74f4099848e 0x21bc00b893e8107) (w 0x4ac00c80830153 0x54c0d481628033 0x9d46af813f09f6 0x4ac1538287014e)))) (q (q (q (w 0x22a05acc050107 0x252c30a826904d6 0x13cc0b9801f00ea 0xa54377812b054e) (w 0x3a7c00c80b50002 0x1d4300801880eb 0xa2412a823a8033 0x1d609582a7045a)) (q (w 0x64032c0651d3d 0x6609580190152 0x27d453985f50761 0x8d41e988830f4e) (w 0xe540f4835105fa 0x44c486ef130e 0x3f475e408b8256 0x15a44fd86070202))) (q (q (w 0x1cbc06b8541191e 0x1ba4373808b044e 0x357c0c6897d0dc2 0xe544c38a1f04ea) (w 0x17744bb89890dde 0xa9c35a81e90002 0x4dc379812b014e 0x22e00c81411e62)) (q (w 0x1bcc0008e4f1311 0x6404580a9826e 0xf7c2d1803a8117 0x371c3ae867f01f2) (w 0x14ec57a82fd0e62 0x8bc0c840bd8256 0x25f42ec8a0b169a 0x1854314861d12c6)))))) (q (q (q (q (q (w 0x50405e888300b6 0x261c4c1897f0b62 0x262413c88a10dde 0x3e609582a70002) (w 0x2e8414582a90471 0x5b40ff8c450146 0x133c2af810703de 0x4ac03e82a715ea)) (q (w 0x276c30e897c80fb 0x1f444181cf00b6 0x323c4b1883f0ad2 0x3e42a08ac90542) (w 0x260c4bf81e90b62 0x22843778987072a 0x25dc000898904f2 0x2a404581370de6))) (q (q (w 0x16e00c81411e62 0xdbc45c836d065d 0xa9c0e6408b8256 0x5e402f86d68147) (w 0x79c0f880fb008e 0x5ec027883f07c2 0x35c0a08151029a 0x5c417482eb04f6)) (q (w 0xaa023c12b054e 0x92c316829904d6 0x13ec023802d0d02 0xcb415388f90b16) (w 0x44c482791142 0x6402d89330256 0x326c21340478de6 0x8b403a8236809f)))) (q (q (q (w 0x1540b8806f05d2 0x4ac13582a706de 0x11e023813680b7 0x275433982fd013d) (w 0xa9c4c285410a92 0x31a02fc12b014e 0x13ec116808b00de 0xa9c1b7826504f6)) (q (w 0x3af2037c12b014e 0xad411388af036a 0x63437486e70c0e 0x19cc17e8d5f13ae) (w 0x7c4ea8997001a 0x17c037893f1236 0x273c4c282a7014e 0x11c49680190256))) (q (q (w 0x251c37381b480bf 0xa9c37c89d50ce6 0x19042048997130a 0xad4457812b139e) (w 0x377a037c9850a96 0x182414f8789116a 0x1e64417835906a6 0x1740d880ed0f5e)) (q (w 0x26144e3806f12e2 0x265a037c32903ba 0x261400f89d5001a 0x1bc4eb86f90256) (w 0x28a006c9cf130a 0x24fc4e7846d0256 0x5044c28f77001a 0x64496805f111e))))) (q (q (q (q (w 0xfca006c04712a2 0x1d7445780d70216 0x15244ea82fd017a 0xca42d881410a82) (w 0x261449f8e4f132e 0x329403e405f8256 0x4ac15380bd091e 0x1b9c056803a80df)) (q (w 0x1d6095853b0dd2 0x22bc424806f08d9 0x50402f82b50542 0x265c19485b1054e) (w 0x24fc4c283951c9e 0x1ea4683406f8256 0x3fc00e8cad0f0a 0x53c082810f00c6))) (q (q (w 0x152c19481e91362 0x1fb46568d06803b 0x743bb87790f5e 0x36200ec32903d2) (w 0x152c150801d096a 0x3244037888f1eee 0x24fc0f48329072a 0x10f44e389850282)) (q (w 0x162c39189d4803b 0x17c427d866706a2 0x20843c283fb04da 0x212477987e3149a) (w 0x16c44780530a96 0x4ac13582a7130a 0x8f471281c880a7 0x2d5c07182b9057e)))) (q (q (q (w 0xca40f4810b0726 0x6245aa83de80c7 0x4ac3898af50332 0xd40188cc480df) (w 0x22643cc832f0fd2 0x89c37482eb1a7a 0x22bc03180d701ca 0x36fc33f818300de)) (q (w 0x265c38982fd0e5e 0x150c2a3801f13aa 0x271c4c285410a92 0x24fc0f4826b054e) (w 0x4ac029801d13ae 0x2bec016806e806b 0x265c17e85a500ea 0xa9c4c2801f13aa))) (q (q (w 0x22bc37c80758256 0x26140a085b100c6 0x275c49f826b054e 0x1f60958053003a) (w 0x53414882470391 0xb41028849065e 0x1ba417582a11132 0xbf445782270726)) (q (w 0x9ac2d889d500ea 0x1be409582a705ea 0x50401a807d01ae 0x275c49f8329130a) (w 0x24b40068053003a 0xd602389510032 0x1ba437580fd0bd9 0x1f6095826b054e)))))))) (q (q (q (q (q (q (q (w 0x4ac44c81650dd9 0xaa422781c88117 0x66458d86af055e 0x1a0433f842302da) (w 0x1b9c0da850b0a22 0x9ac153807d0116 0x16944ea80290e26 0x4ac4c2801f132e)) (q (w 0x117c28084588053 0xdc403c840b095e 0x1e61358101196a 0x34c0cc80a50385) (w 0xcc17f816305f2 0xa400580030252 0x27544cb85a500f2 0x5047bb82a7003e))) (q (q (w 0x4ac4c2888f0a96 0x3ddc03188af0df2 0x7a419489d7006a 0x9ac029893f003a) (w 0x640a08951054e 0x1ad4023892d130a 0x397a001c12b001a 0x69c01880390ed2)) (q (w 0x1dbc3bc877f0fda 0x42c0f4814901c6 0xbac67b400b8726 0x2c06b82270dd6) (w 0x1504398867f0306 0x27542d881410a5e 0xaec1c9810b15aa 0x271c4a880c11a6a)))) (q (q (q (w 0x22bc27589d7127e 0xc4b884bb125a 0x7c4cb8019001a 0x1f440958047130a) (w 0xaf415d8271067a 0x3041c98dd71a6a 0x26144a888af0216 0xc4b8892d138e)) (q (w 0x6449f82a7001a 0x11c4ea82fd030a 0x1694037400b8256 0x1cc44eb86810cfe) (w 0x7c4cb854100be 0x4ac4ea82fd130a 0x2dbc046816a803b 0xae40a680a10236))) (q (q (w 0x3bf41af83d70672 0x7bc3d08d010502 0x41445a8755020e 0x13c442480570882) (w 0xe7c5a581490296 0x50429786b5138e 0x6144ea84bb0b62 0x3fc00f89970a76)) (q (w 0x1de43d881e9130a 0x201c3f18a4d0fda 0x4ac4b88c690fce 0xb8c6f58ca68053) (w 0x7c4cb89d7072a 0xc64ea893f130a 0x334c30280930e8d 0x1d428583ad0076))))) (q (q (q (q (w 0x1b9437580310b4a 0x1d7c01480d7044e 0x14ec00e8c690fda 0x24b44a882fd0016) (w 0x34001852f12e2 0x27542d880190282 0xa9c4c2801f132e 0x2e0958047127e)) (q (w 0x1fb43aa87b115b1 0xdc46348059020a 0x3ddc2a5805d1696 0x24fc0f4800b111e) (w 0x261400c814112a2 0x25c425d892d138e 0x2e00680470006 0x9c09e80910349))) (q (q (w 0x15a46528ce50826 0x4cc669820d0a1a 0x16c40a0852f00aa 0x2dc4c2801f132e) (w 0x1bac4b886b5018a 0xa9c4ea858b02e2 0x4041b8401d8256 0x31342a581dd10d2)) (q (w 0x13ac457801d111e 0x5c44eb80d70dd6 0x162c062808104f6 0x14bc35a892d0016) (w 0x12ec2d880190282 0x2754006800312e2 0x11c4c2801f132e 0xd8a005c12b054e)))) (q (q (q (w 0x2d9c2f7402783a6 0x152c0ee802f162e 0x22bc00e888f01f6 0x275c175868b004e) (w 0x13ec0b889bf016e 0x162c062808104f6 0xa9c0058329127e 0x24b400c81410b62)) (q (w 0xc4b884bb0d6a 0x7c4cb89d5001a 0x1be40958047130a 0x28e2001c047130a) (w 0x260c5b4800b803e 0x3613185e110da 0x9ea001c0dd0005 0x27fc0274019807a))) (q (q (w 0x1eac3d787730fd2 0x6200ec32903d2 0xa9c13180198256 0x54401140298256) (w 0xfac2a0837903be 0x162c3a9868b0326 0x216415b81471dd2 0x7c0ec40238256)) (q (w 0x217a018c6f9005f 0xfc42f4033816a 0xd40198984806b 0xce4c1800312f2) (w 0x81c18f84c901d1 0x4ac001808310c6 0xe60958170806b 0x9ea01dc12b044d)))))) (q (q (q (q (q (w 0x4ac077403d8256 0x11e09580f6807f 0xb22027c12b05d5 0x4ac17340538256) (w 0x16609582e880ab 0xbf202ec12b0b15 0x4ac180405f8256 0x1be09586b280c7)) (q (w 0xda203ac12b06c1 0x4ac0b140798256 0x20609583bc80fb 0x14ea041c12b09f5) (w 0x4ac2c6408b8256 0x2460958596811b 0x1d2a049c12b04e1 0x4ac3b0409f8256))) (q (q (w 0x28e09587ba8143 0x1f3a052c12b0b65 0x4ac04240a98256 0x2b60958832810b) (w 0x21aa05ac12b1205 0x4ac2ff40bd8256 0x34e095818a8183 0x65a071c12b1319)) (q (w 0x4ac06440e58256 0x3b609580f08193 0x183a077c12b01e9 0x4ac0d140f18256) (w 0x3de095880c81eb 0x9b207cc12b03a1 0x4ac15340fd8256 0x5e095801681ff)))) (q (q (q (w 0x44a079c12b01e5 0x4ac00941058256 0x41e09581388027 0x95a089c12b0445) (w 0x4ac14341278256 0x4de09582608253 0xb7a05dc12b0175 0x4ac16c41398256)) (q (w 0x1de0958076827b 0x1ea0a4c12b02dd 0x4ac074407b8256 0x476095811c81d3) (w 0x312055c12b0155 0x4ac00740c58256 0x4ae095819e801f 0x4a41358ab7027d))) (q (q (w 0x54c04c414f81fe 0x4a400c813f00fa 0x1bcc4e7401981fe 0xcc0a3800d006a) (w 0x252006c0330df2 0xc114403381fe 0x269c2f089a4806b 0x2df204ac003006a)) (q (w 0x132407440998006 0x3a64c382070f3e 0x2cc18f84c901f1 0x2ce05380ff040e) (w 0x121c0598c0513a9 0x42c19840f9812a 0x24a209fc3950652 0x3e607c8095090e))))) (q (q (q (q (w 0x28e400486f30b11 0x2540868001052a 0x3a2004c0f9001a 0x360b98a39010e) (w 0x2400685e11235 0x226a004c09501f2 0x332006c8b1000a 0x240e040878aba)) (q (w 0x35628a80d4819b 0x2404a80cd139e 0x2540968994812b 0x2cc2e040098012) (w 0x247c00189231256 0x59c4cf40098012 0x259c019832b1d12 0x1ad41668011134e))) (q (q (w 0x5c49b83950012 0xc43181470006 0x4600188630466 0x259c01a891d134d) (w 0xec444340958006 0x267c1a8805f0d16 0xd44d383430052 0xc0048095087a)) (q (w 0x44407d40358022 0x86202dc05b04d6 0xe4027805b0052 0x24dc02e8083007a) (w 0xc4bc80ff006a 0xc4d480110282 0xc0ba40118132 0x4600880031316)))) (q (q (q (w 0x37840808119107d 0x20b43af8807061e 0x30244b18cbb1062 0x1ad44be814f08a2) (w 0xe5400480110a2e 0xcc16689850656 0x51c008885f009a 0xdc43740298de6)) (q (w 0x34408c4035829e 0x20046f0884901ee 0x644b886151ada 0x243458517059a) (w 0x2e4c4378035137e 0x21bc49f83950066 0x51c00280291726 0xa637780198022))) (q (q (w 0xa443782cd1235 0x6600c801101aa 0x1bcc65d809b0461 0x13cc345861d0412) (w 0x144c51f8395065a 0xc0048011042e 0x52014c6ef0032 0xae420281fd1742)) (q (w 0x18cc3048e251092 0x1449f808702be 0x32ec49f40158282 0x30a019c9d5000a) (w 0x18cc1128b591c4a 0xcc41887b10ebe 0xce4ea8005127e 0xcc4578ac50029))))))) (q (q (q (q (q (q (w 0x2754002893f072a 0xa44c289bf0df2 0x35407f800904d6 0x8aa00ac0190022) (w 0x85a014c009065a 0x1ad422880290006 0x1bbc00c80150012 0x28144df4029947e)) (q (w 0x1449f83950012 0xa400880d513aa 0x10404e84348067 0x3d46f58067065e) (w 0x157402f8af50116 0xd60fe8593000a 0x223c0af87cd15b1 0x212409f88af006a))) (q (q (w 0x1fc43198c930482 0x20ac3d8875f0ef2 0xe5419480331062 0x25444ea8005127e) (w 0x640a089c70e66 0x25c405b89bf0d16 0x35400480150052 0xa44c286f90022)) (q (w 0xea00ac01101aa 0x2462014c14d00b2 0xce19682091226 0x1a24306823d0f7d) (w 0x2d201ac8110d22 0xb408d814d00b2 0x344a0883b03fa 0x1f040818033006a)))) (q (q (q (w 0x3a2440d88190ebe 0x6419680af0c52 0xac1fd80c5018e 0x17ac242840f004a) (w 0x44399809701fe 0x9a407e80090d6a 0x5fa006c0150bb2 0x1834217822f00c2)) (q (w 0xa200cc5f30c16 0x722014c0a1045e 0x64014818f0552 0x35400689d5005a) (w 0x12142078025018e 0x1ccc04b80ff0bd6 0x3f400486b50022 0x24a400a85d904d2))) (q (q (w 0x2752004c01101aa 0x5a419f400d84e6 0x5c499401586a6 0x72c185401990be) (w 0x228415c823d022a 0xb0403d822d00da 0x6403b807f072a 0x9ac4bb80ff053a)) (q (w 0x22447c401992c6 0x1bcc4bb89630032 0x258a00cc0090022 0x2410540258da6) (w 0x660088019004a 0x92014c32b00c9 0x28e401480258162 0xa419680248053))))) (q (q (q (q (w 0x2400880191472 0x6600486128023 0xc00c812f1809 0x37400488550022) (w 0x4611089848013 0x4200cc215134d 0x1bcc00840258df2 0x11c06840298012)) (q (w 0x145c2c880690182 0x4407f886f0096 0x275c4cb80030032 0x32015c0090052) (w 0x644eb812b004a 0x9600180290012 0xe2c457810b1641 0x32016cc7701a6))) (q (q (w 0xc016800d8df2 0x447bb888f13ae 0x32016c1410012 0xb4002c93f000a) (w 0x275c2c8802b004a 0xc00c8029132e 0x442d680090022 0xcac022400d8012)) (q (w 0x12000c001065a 0x64000802b0652 0x3400480110006 0x37400480110b5a) (w 0x247c06a81a08003 0xe00180011246 0xc48f80b11241 0x9140ed40018002)))) (q (q (q (w 0x261c001c0a700fa 0x2ec07f80531306 0xc4ea40058002 0x2ec07f8053139e) (w 0x1437980dd0002 0x2b4094832e8007 0x2612002c00101fe 0xc4c186ef0bc2)) (q (w 0xcba001c0030df2 0x4e4029808501da 0x20403e40098002 0x1bbc05c89870202) (w 0x35c05d83350c3a 0x25f400483cd0272 0x474002885f0192 0xe00189790002))) (q (q (w 0xe00180dd1309 0x2ebc002c021019d 0x1f412280810632 0x3fc02986f313aa) (w 0x1be400081390176 0xe06e80030013 0x20418c88e9019d 0x2ec07f8053048a)) (q (w 0x23e2006c0010272 0x2ec4c2800d00fa 0x2400180d50002 0x1f2001c00301aa) (w 0x2600080bb001a 0x244c380dd0261 0x24001800a8013 0xd32001c0090df2)))))) (q (q (q (q (q (w 0x9140408319000a 0x1f4337400580a6 0x3fc0558933000a 0xc00080bb0272) (w 0x4048833a800b 0x6dc002800301fe 0x39f2000c009000a 0x4ec46840038dde)) (q (w 0x1fa41078ce301be 0x1cc4f18108800b 0x2619481e915b2 0x27d43b98c930009) (w 0x163d387ab0f5e 0x243f2810f0661 0x182456c82bb0212 0xca40f48395000a))) (q (q (w 0x260008906800b 0xcba005c001038e 0xf2006c0e300ea 0x2e2a008c32f0226) (w 0x5240528eed001a 0x5c029811d011a 0x3c4008400d80ba 0x66000895e8023)) (q (w 0x78400980a501f5 0x4e02e801700b2 0x1e405e81130691 0x32c2010c11d01e2) (w 0x433040258002 0x9601280298dfa 0xdd2015c18100dd 0x3bc083402d8002)))) (q (q (q (w 0x7bc69b40338a3a 0x210c15c804300ce 0x9c50b865f114e 0xcc43281e90652) (w 0x17c4928011072a 0x1a2c39980e30042 0x12ec1a189ad0c3e 0x1c44d987f512d2)) (q (w 0x106c00d40358002 0x1d9c3c2844709e2 0x119c3c683fd0092 0x2b7c4038ec30d82) (w 0x1f943f38a4d1426 0xaec15e87e30fc2 0x152c6d785bf057e 0x12ec01a888903c6))) (q (q (w 0x26cc4b4868b0c3e 0x26bc49c897b135a 0x1c43fa871f0686 0x1fd42d4801b8002) (w 0xd6005802503b2 0x185c2a9866b023d 0x1f8201bc71f0dfa 0x14458b8093028a)) (q (w 0x37a415e856d006e 0x12ec06d865f03f2 0x1a2c0d5823f006a 0xe5419484a30c2e) (w 0x7a44a881850e3e 0x38c00880331d42 0x1c4399801b00be 0xb54005802503b2))))) (q (q (q (q (w 0x76439980210036 0x3bc201bc00b004a 0x127424f87d7017e 0x7bc04e80a316de) (w 0x4cc42282b900ce 0x7445486330c12 0x7a425d80d901d6 0x25ac4de897d072a)) (q (w 0xdc4dd892710ce 0x1ccc01089510686 0x38c03880110066 0x940ec87f500be) (w 0x76400d84650016 0x2dc200ec00b004a 0x5445040218246 0x20fc20a8021151e))) (q (q (w 0x20ac15f82bd0fe2 0x36ac3b1823f1052 0xe5434586170f66 0x20fa00ac54f0a8a) (w 0x1a2c0108d6d0af2 0x15ec00a81ea8043 0x185c44180211142 0x254437e83950976)) (q (w 0x5437e8120802b 0x128c28e8b69026e 0x12ec0fc8ea100e2 0x1ccc2518617006a) (w 0x940ec801b00e2 0xd0c0fd801d0016 0x2c01281d90036 0x52409a802a802b)))) (q (q (q (w 0xae3fa85a88043 0x22840028021123d 0x1fd425d80cb1106 0x7e40a186fd0686) (w 0x128c01584bb0c4a 0x1c4399801b03d2 0xd0c00a81fb03b2 0x2c01281d90036)) (q (w 0x76400d8465003a 0x4212800b004a 0x560008af2800b 0x25a200dc0010949) (w 0x50a00ec0010b52 0x215c4278023038a 0x249401388a68043 0x9c45040238002))) (q (q (w 0x8401186fd123e 0x12ec38f8017079a 0x249c27588a88043 0xf341a18021056e) (w 0x73c21c40218976 0x1bac62680a90a22 0x49c01c803d0dca 0xfac0a881af0366)) (q (w 0x554009816107c6 0x1743fa80170686 0x1094010801c8027 0x94006801b0026) (w 0x1400587f500e2 0x1600581d90002 0x22006c0011211 0x1bdc0028009803e))))))))) (q (q (q (q (q (w 0xbc0ab400d801a 0xb4006800509e6 0x4e093803c801b 0x66c4f381e50439) (w 0x13cc00f8019130a 0x41ba800d000a 0x107a002c001084a 0x5dc10e8001000e)) (q (w 0x5e37b8146801b 0x1200cc14b00e5 0x44fe800b1726 0x14718800c8037) (w 0x2c016801b09e6 0xc004801a801b 0x147c07040038002 0x13cc002801f0e1a))) (q (q (w 0x400680030036 0x29ea001c00106ea 0xc190400581de 0xc4c440098002) (w 0x1c0c6a58332801b 0xc14531401b8016 0xd442b4820102ba 0xafc25d803d0182)) (q (w 0x1d0c2468740803b 0xafc00e81270332 0x12ec0ad81f5107e 0x1bdc0b9871303c6) (w 0x90c45080051106 0x1c44c1834312fa 0x13cc4bd8c2102ea 0x87a00ec0010016)))) (q (q (q (w 0x1cb464c81cf1ac6 0x13b446a401f8e26 0x7c02a807d0dda 0x1c3400e803f02b2) (w 0x1437b81730e26 0x25ec4b182431142 0x1ac090897d1306 0x13cc0ba870b0c2a)) (q (w 0x1c41a185db0036 0x400580091842 0x1421d801a800b 0x15a410040058002) (w 0x17c18d80c103c6 0x4f4089801709e6 0x258c0eb8a15008e 0x25f44c1897912f6))) (q (q (w 0x308403883430036 0x4040058009069e 0x2a002c001000a 0xdd401740179a96) (w 0x40058005002e 0x1409b870a800b 0x4c08b40058016 0x217a009c00100e2)) (q (w 0x160028015000a 0x220c073818719fd 0xc2d883291306 0x20fc02b800e802b) (w 0xe7c5a586d512c2 0xe0c13b818301ae 0x4c00885411a1a 0x38c03181171932))))) (q (q (q (q (w 0x12ec294801500be 0x5041e685b103d2 0x247c19480711306 0x258c3868713000a) (w 0x344c3870b00d6 0x1a007c0010016 0x258c00789791726 0x247c4c3870b00d6)) (q (w 0x41ba80010016 0xe4375808e800f 0x9dc093818312c2 0x45c64c8011099e) (w 0xf3402f80e300c6 0x4005871300e2 0xbc3fa8b06801f 0x46000800b000e))) (q (q (w 0x40018b3f000d 0x1c46ed80068027 0x2cf200ac0010016 0x3dfc00c40178002) (w 0x1de46eb863910ea 0xa6c2de87ed0f62 0xd4403e85690b4a 0x5c007801f01ce)) (q (w 0x254419480150976 0x140f485b10282 0x1c40088007005e 0x24bc000800b0026) (w 0x1a002c001000e 0x492002c0050df2 0x1c005802f1726 0x1600386f9000a)))) (q (q (q (w 0x2c00680e51961 0x1bf4003c001000a 0xe00080031372 0x1c00180e50051) (w 0x2edc001c00b000a 0x1600189330002 0x3cc00f8195104d 0x1743898105013e)) (q (w 0x2c002800900e2 0x465880058002 0x1c0028660800f 0x1600386fd0002) (w 0x1400183750099 0x145c980310002 0x16 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h64 h92 h106 h123 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z814,Z1727,(R Z2619 u59 59)⟩,⟨⟨Z189,Z3949,Z189,Z189⟩,(R u21 Z1078 21),(R u101 Z1935 101),Z2797⟩,⟨⟨Z512,(R Z4033 u20 20),Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2205,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R Z669 u69 69),(R Z4119 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1547,Z2401,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z868 65) 85),Z1787,Z2655⟩,⟨⟨Z334,(R Z3970 u106 106),Z334,Z334⟩,(R u21 Z1133 21),(R u101 Z1987 101),Z2841⟩,⟨⟨Z544,Z4055,Z544,Z544⟩,(R Z1393 u123 123),Z2267,Z3178⟩,⟨⟨Z721,Z4135,Z721,Z721⟩,Z1572,Z2425,Z3601⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3909,(R u65 Z115 65),(R u65 Z115 65)⟩,Z956,Z1834,Z2685⟩,⟨⟨Z405,Z3992,Z405,Z405⟩,(R Z1205 u20 20),Z2031,(R Z2880 u64 64)⟩,⟨⟨Z565,Z4077,Z565,Z565⟩,(R u85 Z1475 85),Z2329,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,Z1598,Z2462,Z3658⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3930,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1031,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z471,(R Z4017 u20 20),Z471,Z471⟩,Z1228,Z2059,(R u121 Z2939 121)⟩,⟨⟨(R Z615 u92 92),Z4102,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1527,(R Z2377 u106 106),Z3341⟩,⟨Z792,(R Z1653 u92 92),Z2574,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,Z818,Z1751,Z2630⟩,⟨⟨Z261,Z3953,Z261,Z261⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2806⟩,⟨⟨Z517,(R Z4039 u106 106),Z517,Z517⟩,Z1358,(R Z2217 u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z690,(R Z4123 u106 106),Z690,Z690⟩,Z1552,Z2409,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,Z1799,Z2664⟩,⟨⟨(R Z349 u69 69),Z3974,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z2851⟩,⟨⟨Z548,Z4059,Z548,Z548⟩,Z1400,(R Z2271 u106 106),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z747,Z4139,Z747,Z747⟩,Z1583,Z2429,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,Z969,Z1845,Z2689⟩,⟨⟨(R u65 Z441 65),Z3998,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2045,(R Z2884 u64 64)⟩,⟨⟨(R Z588 u44 44),(R Z4081 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u85 Z1484 85),Z2341,Z3317⟩,⟨⟨Z779,Z4157,Z779,Z779⟩,Z1603,Z2472,Z3668⟩⟩,⟨⟨⟨Z174,Z3934,Z174,Z174⟩,Z1038,(R u101 Z1894 101),Z2764⟩,⟨⟨Z478,(R Z4021 u20 20),Z478,Z478⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z621,Z4106,Z621,Z621⟩,Z1533,Z2382,Z3390⟩,⟨Z796,(R (R Z1657 u92 92) u128 128),(R Z2588 u122 122),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,Z822,(R Z1763 u106 106),(R Z2645 u123 123)⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,(R u85 Z1108 85),Z1958,Z2814⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,(R (R Z1365 u25 25) u59 59),(R Z2222 u123 123),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z698,Z4127,Z698,Z698⟩,Z1558,Z2414,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,Z925,Z1809,Z2677⟩,⟨⟨Z392,Z3979,Z392,Z392⟩,(R u85 Z1169 85),Z2016,Z2856⟩,⟨⟨Z555,Z4064,Z555,Z555⟩,Z1407,Z2276,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z757,Z4143,Z757,Z757⟩,Z1587,Z2435,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3921,(R u65 Z129 65),(R u65 Z129 65)⟩,Z980,Z1860,Z2693⟩,⟨⟨(R u65 Z449 65),Z4004,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,Z2050,Z2892⟩,⟨⟨Z592,Z4087,Z592,Z592⟩,Z1500,Z2345,Z3322⟩,⟨⟨Z783,Z4163,Z783,Z783⟩,(R Z1628 u64 64),(R Z2484 u128 128),Z3719⟩⟩,⟨⟨⟨Z178,Z3938,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2778⟩,⟨⟨Z491,(R Z4025 u20 20),Z491,Z491⟩,(R u121 Z1280 121),(R (R Z2139 u41 41) u44 44),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z648,Z4111,Z648,Z648⟩,Z1539,Z2387,Z3433⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,Z826,Z1774,Z2649⟩,⟨⟨Z300,Z3964,Z300,Z300⟩,Z1128,(R u37 Z1969 37),Z2837⟩,⟨⟨Z539,Z4048,Z539,Z539⟩,(R (R Z1389 u92 92) u123 123),Z2257,(R u121 Z3143 121)⟩,⟨⟨Z717,Z4131,Z717,Z717⟩,Z1563,Z2418,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3900 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,Z932,Z1814,Z2681⟩,⟨⟨Z401,Z3984,Z401,Z401⟩,Z1182,Z2025,Z2866⟩,⟨⟨Z559,Z4071,Z559,Z559⟩,Z1447,(R u101 Z2313 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z767,Z4147,Z767,Z767⟩,Z1592,(R (R Z2458 u44 44) u64 64),Z3645⟩⟩,⟨⟨⟨Z150,Z3925,Z150,Z150⟩,Z988,Z1867,Z2697⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,Z1224,Z2055,(R Z2907 u128 128)⟩,⟨⟨Z604,Z4093,Z604,Z604⟩,Z1514,Z2365,Z3328⟩,⟨⟨Z788,Z4167,Z788,Z788⟩,(R Z1632 u64 64),(R u121 Z2516 121),Z3746⟩⟩,⟨⟨⟨Z183,(R Z3943 u20 20),Z183,Z183⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2793⟩,⟨⟨Z502,(R Z4029 u20 20),Z502,Z502⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z663,(R Z4115 u106 106),Z663,Z663⟩,Z1543,Z2391,Z3439⟩,⟨Z810,(R u101 (R u65 Z1704 65) 101),Z2613,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,Z815,Z1735,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z190,(R Z3950 u106 106),Z190,Z190⟩,(R u21 Z1080 21),(R u101 Z1936 101),Z2802⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,Z1341,Z2207,Z3052⟩,⟨⟨(R Z670 u69 69),(R Z4120 u106 106),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1549,Z2402,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z873 65) 85),Z1796,Z2658⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z2842⟩,⟨⟨Z545,Z4056,Z545,Z545⟩,Z1395,Z2268,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z723,Z4136,Z723,Z723⟩,Z1573,Z2426,Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z957 u20 20),(R Z1839 u44 44),Z2686⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3994,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1213,Z2042,(R Z2881 u64 64)⟩,⟨⟨Z579,Z4078,Z579,Z579⟩,(R u85 Z1478 85),Z2330,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z776,Z4154,Z776,Z776⟩,Z1599,Z2465,Z3663⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3931,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1034,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z472,(R Z4018 u20 20),Z472,Z472⟩,Z1230,Z2060,(R u121 Z2940 121)⟩,⟨⟨(R Z616 u92 92),(R Z4103 u106 106),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1529,(R Z2378 u106 106),Z3351⟩,⟨Z793,(R (R Z1654 u92 92) u128 128),Z2579,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,Z1754,(R Z2641 u123 123)⟩,⟨⟨Z262,Z3954,Z262,Z262⟩,(R u85 Z1105 85),(R u101 Z1940 101),Z2811⟩,⟨⟨Z518,Z4040,Z518,Z518⟩,(R Z1362 u25 25),(R Z2219 u123 123),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z693,Z4124,Z693,Z693⟩,Z1553,Z2411,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1800,Z2674⟩,⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),(R u101 Z2000 101),Z2852⟩,⟨⟨Z550,Z4061,Z550,Z550⟩,Z1401,(R Z2272 u106 106),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z749,Z4140,Z749,Z749⟩,Z1584,Z2430,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,Z1846,Z2690⟩,⟨⟨(R u65 Z443 65),Z4000,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2046,(R Z2885 u64 64)⟩,⟨⟨(R Z589 u44 44),(R Z4082 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u85 Z1487 85),Z2342,Z3318⟩,⟨⟨Z780,Z4158,Z780,Z780⟩,Z1605,Z2474,Z3670⟩⟩,⟨⟨⟨Z175,Z3935,Z175,Z175⟩,(R Z1039 u92 92),(R u101 Z1895 101),Z2765⟩,⟨⟨Z484,(R Z4022 u20 20),Z484,Z484⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z622,Z4107,Z622,Z622⟩,Z1536,Z2383,Z3410⟩,⟨Z797,(R (R Z1658 u92 92) u128 128),(R Z2589 u122 122),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z823,Z1765,(R Z2646 u123 123)⟩,⟨⟨Z290,Z3960,Z290,Z290⟩,(R u85 Z1109 85),(R u37 Z1959 37),Z2815⟩,⟨⟨Z528,Z4044,Z528,Z528⟩,(R Z1366 u59 59),Z2254,(R u121 Z3132 121)⟩,⟨⟨Z700,Z4128,Z700,Z700⟩,Z1559,Z2415,Z3572⟩⟩,⟨⟨⟨Z87,Z3896,Z87,Z87⟩,Z927,Z1811,Z2678⟩,⟨⟨Z395,Z3980,Z395,Z395⟩,(R u85 Z1170 85),Z2017,Z2858⟩,⟨⟨Z556,(R Z4068 u106 106),Z556,Z556⟩,Z1410,(R u37 Z2278 37),Z3211⟩,⟨⟨Z760,Z4144,Z760,Z760⟩,Z1588,Z2439,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3922 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,Z982,Z1861,Z2694⟩,⟨⟨(R u65 Z450 65),Z4007,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,Z2051,Z2897⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,Z1503,Z2354,Z3323⟩,⟨⟨Z784,Z4164,Z784,Z784⟩,(R Z1629 u64 64),(R Z2485 u128 128),Z3721⟩⟩,⟨⟨⟨Z179,Z3939,Z179,Z179⟩,(R u85 Z1060 85),(R u37 Z1907 37),Z2790⟩,⟨⟨Z496,(R Z4026 u20 20),Z496,Z496⟩,Z1288,Z2170,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,Z1540,Z2388,Z3434⟩,⟨Z807,(R u101 (R u65 Z1692 65) 101),Z2594,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,Z827,Z1775,Z2650⟩,⟨⟨(R Z323 u5 5),Z3966,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,(R u37 Z1972 37),Z2838⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,(R (R Z1390 u92 92) u123 123),Z2258,(R u121 Z3144 121)⟩,⟨⟨Z718,Z4132,Z718,Z718⟩,Z1566,Z2420,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3903,(R u1 Z102 1),(R u1 Z102 1)⟩,Z934,Z1817,Z2682⟩,⟨⟨Z402,Z3986,Z402,Z402⟩,Z1191,Z2028,Z2872⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,(R u21 Z1449 21),(R u101 Z2317 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,Z1595,(R Z2459 u64 64),Z3652⟩⟩,⟨⟨⟨Z152,Z3927,Z152,Z152⟩,Z1019,Z1868,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z463,Z4012,Z463,Z463⟩,Z1225,Z2056,(R Z2909 u128 128)⟩,⟨⟨(R Z612 u92 92),Z4097,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1516,Z2369,Z3333⟩,⟨Z789,Z1634,Z2537,Z3752⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,(R u85 Z1069 85),(R u101 Z1932 101),Z2794⟩,⟨⟨(R Z507 u106 106),(R Z4030 u20 20),(R Z507 u106 106),(R Z507 u106 106)⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z665 u69 69),(R Z4116 u106 106),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1544,Z2392,Z3454⟩,⟨Z811,Z1712,(R (R Z2615 u49 49) u59 59),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,Z816,Z1737,Z2626⟩,⟨⟨Z191,Z3951,Z191,Z191⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z2803⟩,⟨⟨Z515,Z4037,Z515,Z515⟩,Z1347,Z2211,(R u58 Z3067 58)⟩,⟨⟨Z671,(R Z4121 u106 106),Z671,Z671⟩,Z1550,Z2404,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z875 65) 85),Z1797,Z2659⟩,⟨⟨Z343,Z3972,Z343,Z343⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2849⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,Z1397,Z2269,Z3193⟩,⟨⟨Z724,Z4137,Z724,Z724⟩,Z1580,Z2427,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,(R Z1843 u44 44),Z2687⟩,⟨⟨(R u65 Z434 65),(R Z3995 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2043,Z2882⟩,⟨⟨Z586,Z4079,Z586,Z586⟩,(R u85 Z1481 85),Z2333,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z777,Z4155,Z777,Z777⟩,Z1600,Z2466,Z3665⟩⟩,⟨⟨⟨Z172,Z3932,Z172,Z172⟩,(R Z1036 u92 92),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z474,(R Z4019 u20 20),Z474,Z474⟩,Z1231,Z2061,(R u121 Z2941 121)⟩,⟨⟨(R Z617 u92 92),Z4104,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1530,(R Z2380 u106 106),Z3352⟩,⟨Z794,(R (R Z1655 u92 92) u128 128),Z2580,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,Z1757,(R Z2642 u123 123)⟩,⟨⟨Z284,Z3957,Z284,Z284⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z2812⟩,⟨⟨Z519,Z4041,Z519,Z519⟩,(R (R Z1363 u25 25) u59 59),(R Z2220 u123 123),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z694,Z4125,Z694,Z694⟩,Z1554,Z2412,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,Z923,Z1801,Z2675⟩,⟨⟨Z353,Z3977,Z353,Z353⟩,(R u85 Z1167 85),Z2009,Z2853⟩,⟨⟨Z551,Z4062,Z551,Z551⟩,Z1404,(R Z2273 u106 106),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z751,Z4141,Z751,Z751⟩,Z1585,Z2432,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,Z971,Z1851,Z2691⟩,⟨⟨(R u65 Z446 65),Z4001,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,Z2048,Z2886⟩,⟨⟨(R Z590 u44 44),Z4084,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u85 Z1488 85),Z2343,Z3319⟩,⟨⟨Z781,Z4160,Z781,Z781⟩,Z1606,(R Z2482 u128 128),Z3708⟩⟩,⟨⟨⟨Z176,Z3936,Z176,Z176⟩,(R Z1040 u92 92),(R u101 Z1898 101),Z2767⟩,⟨⟨Z486,(R (R Z4023 u20 20) u106 106),Z486,Z486⟩,(R u121 Z1274 121),(R Z2112 u106 106),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,Z1537,Z2385,Z3417⟩,⟨Z804,Z1659,(R Z2591 u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z824,Z1771,Z2647⟩,⟨⟨(R Z296 u69 69),Z3962,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u37 Z1960 37),Z2823⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,(R (R Z1367 u25 25) u59 59),Z2255,(R u121 Z3137 121)⟩,⟨⟨Z710,Z4129,Z710,Z710⟩,Z1560,Z2416,Z3575⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,Z929,Z1812,Z2679⟩,⟨⟨Z399,(R Z3981 u20 20),Z399,Z399⟩,(R u85 Z1171 85),Z2019,Z2859⟩,⟨⟨Z557,Z4069,Z557,Z557⟩,Z1413,(R u37 Z2291 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z762,Z4145,Z762,Z762⟩,Z1589,(R (R Z2456 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨Z139,Z3923,Z139,Z139⟩,Z983,Z1865,Z2695⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,Z1222,Z2052,Z2898⟩,⟨⟨Z595,Z4089,Z595,Z595⟩,Z1506,Z2358,Z3325⟩,⟨⟨Z786,Z4165,Z786,Z786⟩,(R Z1630 u64 64),(R Z2486 u128 128),Z3722⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,(R u85 Z1061 85),(R u37 Z1910 37),Z2791⟩,⟨⟨Z497,(R Z4027 u20 20),Z497,Z497⟩,Z1320,Z2188,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z656,Z4113,Z656,Z656⟩,Z1541,Z2389,Z3436⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),Z2601,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z842 1) 21),Z1782,Z2652⟩,⟨⟨Z331,Z3968,Z331,Z331⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z2839⟩,⟨⟨Z542,Z4052,Z542,Z542⟩,(R (R Z1391 u92 92) u123 123),Z2259,(R u121 Z3150 121)⟩,⟨⟨Z719,Z4133,Z719,Z719⟩,Z1569,Z2421,Z3582⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3905,(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,Z1818,Z2683⟩,⟨⟨Z403,Z3988,Z403,Z403⟩,Z1197,Z2029,Z2875⟩,⟨⟨Z562,Z4073,Z562,Z562⟩,(R u21 Z1455 21),(R u101 Z2320 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z772,Z4150,Z772,Z772⟩,Z1596,(R (R Z2460 u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z1022,Z1869,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z465,Z4014,Z465,Z465⟩,Z1226,Z2057,(R Z2910 u128 128)⟩,⟨⟨Z613,Z4098,Z613,Z613⟩,Z1517,Z2371,Z3337⟩,⟨Z790,Z1635,Z2541,Z3754⟩⟩,⟨⟨⟨Z186,Z3946,Z186,Z186⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),Z2795⟩,⟨⟨(R Z509 u106 106),(R Z4031 u20 20),(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2195 u44 44) u59 59),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R Z666 u69 69),(R Z4117 u106 106),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1545,Z2395,Z3458⟩,⟨Z812,Z1723,(R (R Z2616 u49 49) u59 59),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,Z817,Z1750,Z2627⟩,⟨⟨Z247,Z3952,Z247,Z247⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z2804⟩,⟨⟨Z516,Z4038,Z516,Z516⟩,Z1349,Z2214,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z684,(R Z4122 u106 106),Z684,Z684⟩,Z1551,Z2408,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,Z920,Z1798,Z2661⟩,⟨⟨Z344,Z3973,Z344,Z344⟩,(R u85 Z1158 85),(R u101 Z1996 101),Z2850⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,Z1398,(R Z2270 u106 106),Z3204⟩,⟨⟨Z745,Z4138,Z745,Z745⟩,Z1582,Z2428,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,Z968,(R Z1844 u44 44),Z2688⟩,⟨⟨(R u65 Z437 65),(R Z3996 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2044,(R Z2883 u64 64)⟩,⟨⟨(R Z587 u44 44),Z4080,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1482 85),Z2340,(R Z3263 u123 123)⟩,⟨⟨Z778,Z4156,Z778,Z778⟩,Z1601,Z2468,Z3666⟩⟩,⟨⟨⟨Z173,Z3933,Z173,Z173⟩,(R Z1037 u92 92),(R u101 Z1891 101),Z2753⟩,⟨⟨Z475,(R Z4020 u20 20),Z475,Z475⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z619,Z4105,Z619,Z619⟩,Z1532,(R Z2381 u106 106),Z3357⟩,⟨Z795,(R Z1656 u128 128),Z2586,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,Z821,(R Z1760 u106 106),(R Z2644 u123 123)⟩,⟨⟨Z287,Z3958,Z287,Z287⟩,(R u85 Z1107 85),Z1957,Z2813⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R (R Z1364 u25 25) u59 59),(R Z2221 u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z697,Z4126,Z697,Z697⟩,Z1557,Z2413,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,Z1808,Z2676⟩,⟨⟨Z365,Z3978,Z365,Z365⟩,(R u85 Z1168 85),Z2011,Z2855⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,Z1406,(R Z2275 u106 106),(R Z3209 u122 122)⟩,⟨⟨Z756,Z4142,Z756,Z756⟩,Z1586,Z2434,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3919,(R u65 Z128 65),(R u65 Z128 65)⟩,Z972,Z1853,Z2692⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1219,Z2049,Z2889⟩,⟨⟨(R Z591 u44 44),Z4086,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1496,Z2344,Z3321⟩,⟨⟨Z782,Z4162,Z782,Z782⟩,Z1612,Z2483,Z3716⟩⟩,⟨⟨⟨Z177,Z3937,Z177,Z177⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨Z488,(R Z4024 u20 20),Z488,Z488⟩,(R u121 Z1277 121),Z2135,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z647,Z4110,Z647,Z647⟩,Z1538,Z2386,Z3432⟩,⟨Z805,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3784⟩⟩⟩,⟨⟨⟨⟨Z35,Z3862,Z35,Z35⟩,Z825,Z1773,Z2648⟩,⟨⟨(R Z298 u69 69),(R Z3963 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1961 37),Z2832⟩,⟨⟨Z532,Z4047,Z532,Z532⟩,Z1384,Z2256,(R u121 Z3138 121)⟩,⟨⟨Z715,Z4130,Z715,Z715⟩,Z1562,Z2417,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3899,(R u1 Z91 1),(R u1 Z91 1)⟩,Z930,Z1813,Z2680⟩,⟨⟨Z400,(R Z3982 u20 20),Z400,Z400⟩,Z1180,Z2022,Z2863⟩,⟨⟨Z558,Z4070,Z558,Z558⟩,(R Z1416 u20 20),(R u101 Z2304 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z764,Z4146,Z764,Z764⟩,Z1591,(R Z2457 u44 44),Z3639⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z985,Z1866,Z2696⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1223,Z2054,(R Z2906 u128 128)⟩,⟨⟨Z598,Z4090,Z598,Z598⟩,Z1511,Z2359,Z3327⟩,⟨⟨Z787,Z4166,Z787,Z787⟩,(R Z1631 u64 64),(R Z2487 u128 128),Z3724⟩⟩,⟨⟨⟨Z182,Z3942,Z182,Z182⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2792⟩,⟨⟨Z499,(R Z4028 u20 20),Z499,Z499⟩,Z1331,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z660,(R Z4114 u106 106),Z660,Z660⟩,Z1542,Z2390,Z3437⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),Z2604,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z862 65) 85),Z1785,Z2653⟩,⟨⟨Z333,Z3969,Z333,Z333⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z2840⟩,⟨⟨Z543,(R Z4054 u106 106),Z543,Z543⟩,(R (R Z1392 u92 92) u123 123),Z2266,Z3158⟩,⟨⟨Z720,Z4134,Z720,Z720⟩,Z1571,Z2424,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3907 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,Z954,Z1822,Z2684⟩,⟨⟨Z404,Z3991,Z404,Z404⟩,Z1202,Z2030,Z2878⟩,⟨⟨Z564,Z4076,Z564,Z564⟩,(R (R Z1470 u25 25) u61 61),Z2325,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z774,Z4151,Z774,Z774⟩,Z1597,(R (R Z2461 u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨Z159,(R Z3929 u106 106),Z159,Z159⟩,Z1025,Z1870,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z470,Z4016,Z470,Z470⟩,Z1227,Z2058,(R Z2911 u128 128)⟩,⟨⟨(R Z614 u92 92),Z4100,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1525,Z2375,Z3339⟩,⟨Z791,Z1646,Z2568,Z3756⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,Z1076,(R u101 Z1934 101),Z2796⟩,⟨⟨(R Z510 u106 106),(R Z4032 u20 20),(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1339 u122 122),Z2203,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z668 u69 69),(R Z4118 u106 106),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1546,Z2398,Z3460⟩,⟨Z813,Z1726,(R (R Z2618 u49 49) u59 59),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
