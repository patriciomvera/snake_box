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
private def s2713990 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 18144022470681) (lf 138550545711156) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705591) (lf 123710025195735)) (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 10847144907794593103878) (lf 139651399532616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 47833655336967) (lf 66527500755045)) (node (node (lf 46730922074131) (lf 86871619387416) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 5436465223) (lf 132507192058031)) (node (node (lf 10330428900450345598984) (lf 12080930868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 100617260679318) (lf 999917878962077846) (lf 16980484285))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 139650191573046) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833775) (lf 1843297)) (node (node (lf 95118293082253) (lf 3260783) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289447) (lf 131955757547606) (lf 128104984289447) (lf 128104984289447)) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 99516071190661) (lf 15771828248) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 8781650092566125265038) (lf 62129722499121)) (node (node (lf 32437673631771) (lf 15033720928) (lf 32437673631771) (lf 32437673631771)) (lf 1414164371881811994) (lf 1117015867454455960) (lf 17114833137))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 106113677861009) (lf 13423370312) (lf 106113677861009) (lf 106113677861009)) (lf 11806208974138999439392) (lf 130307766132901)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609442) (lf 136354743648356) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 119310502109321) (lf 893035)) (node (node (lf 47830836371475) (lf 123155772080156) (lf 47830836371475) (lf 47830836371475)) (lf 12282405043) (lf 114912858284177) (lf 1859763)) (node (node (lf 85837127537679366701088780) (lf 17046986878) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221977629) (lf 68725987057741) (lf 1144052860462170336))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 16643981379) (lf 125905692598437) (lf 125905692598437)) (lf 55530505183301) (lf 1612345848116068390)) (node (node (lf 7674638256168252850312) (lf 11275468816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685025453) (lf 17047576702) (lf 12685025453) (lf 12685025453)) (lf 1925339) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 13087522846) (lf 118209782145171) (lf 118209782145171)) (lf 846776247694688404) (lf 981902380672499858) (lf 16712007896)) (node (node (lf 86441664369572614550765582) (lf 16912810108) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 69825498701915) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 1106053) (lf 1106053)) (node (lf 53328528793625) (lf 13087719478) (lf 53328528793625) (lf 53328528793625)) (lf 69823216607263) (lf 123710025162911)) (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (node (lf 100616656707719) (lf 15435874388) (lf 100616656707719) (lf 100616656707719)) (lf 98530627489893313900199942) (lf 66527500755017)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 11745419407) (lf 6375989319) (lf 140203773255855)) (node (node (lf 119307817394327) (lf 12886237248) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813337) (lf 123709622509721) (lf 69826438225983))) (node (node (node (lf 10000343173) (lf 3473719) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 12885590080) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588751548574) (lf 12986944728738600452128)) (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447385737) (lf 125359358771296) (lf 128104447385737) (lf 128104447385737)) (lf 8486466157489704943750) (lf 136905372803301)) (node (node (lf 810733704834072708) (lf 139648178307096) (lf 810733704834072708) (lf 810733704834072708)) (lf 132503030849681) (lf 62128917192783) (lf 13577312605488510795824)) (node (node (lf 87421711769747) (lf 15436374118) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 6376087579) (lf 17114800353))) (node (node (node (lf 4764917767) (lf 3227975) (lf 4764917767) (lf 4764917767)) (node (lf 8265006124671624773776) (lf 14362894422) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953559217) (lf 1062977070778040484)) (node (node (lf 88520417992841) (lf 3359103) (lf 88520417992841) (lf 88520417992841)) (node (lf 1433763) (lf 15772467302) (lf 1433763) (lf 1433763)) (lf 8560262138234951729288) (lf 1925347)) (node (node (lf 47832446984199) (lf 15771861020) (lf 47832446984199) (lf 47832446984199)) (lf 12282388627) (lf 123709085556881) (lf 991333)) (node (node (lf 121506572181645) (lf 1376323) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311901) (lf 139103322218715) (lf 1135043461647171776))) (node (node (node (lf 13745036271621) (lf 3375445) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (lf 55530236715013) (lf 128108608413863)) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 138555109113976) (lf 15906218149) (lf 15906218149)) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 118209782145159) (lf 123155906297886) (lf 118209782145159) (lf 118209782145159)) (lf 34638441930775) (lf 188022797295686) (lf 17114816731)) (node (node (lf 122608365609119) (lf 12080144436) (lf 122608365609119) (lf 122608365609119)) (lf 139100905906333) (lf 53332690001951) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 18143888220177) (lf 123157516910646) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372703) (lf 122610245099679)) (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427527) (lf 16643981396) (lf 127005338427527) (lf 127005338427527)) (lf 127007486189767) (lf 66528037642313)) (node (node (lf 46731190509573) (lf 13087473688) (lf 46731190509573) (lf 46731190509573)) (lf 16040452239) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 119307817394313) (lf 1597603) (lf 119307817394313) (lf 119307817394313)) (lf 35737953542169) (lf 136904298930377) (lf 1720444884026638398))) (node (node (node (lf 11074117765) (lf 3244349) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954585) (lf 126456722931776) (lf 123705863954585) (lf 123705863954585)) (lf 35738356260913) (lf 15101321433)) (node (node (lf 87420906365063) (lf 3539313) (lf 87420906365063) (lf 87420906365063)) (node (lf 1044928033423917192) (lf 131956428636256) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12101532530700077023300) (lf 136904835899561)) (node (node (lf 30238247673875) (lf 11275567132) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 53331750395921) (lf 132507192107185)) (node (node (lf 120409073901723) (lf 1925283) (lf 120409073901723) (lf 120409073901723)) (lf 12550824091) (lf 9224371956933029675162) (lf 16980582625))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 15302418532) (lf 319523) (lf 319523)) (lf 565315) (lf 1892455)) (node (node (lf 114908697043081) (lf 3473791) (lf 114908697043081) (lf 114908697043081)) (node (lf 1925307) (lf 139653412798566) (lf 1925307) (lf 1925307)) (lf 1695949) (lf 62129722662989)) (node (node (lf 87421443301511) (lf 139648446742556) (lf 87421443301511) (lf 87421443301511)) (lf 11363464596172608667668) (lf 132506252353681) (lf 1024085)) (node (node (lf 8117414157133615939732) (lf 14362673238) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 123709890863261) (lf 3227907))) (node (node (node (lf 9740205138888510980100) (lf 3473751) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6641602578041397330052) (lf 123158724870216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907571875973) (lf 131407143297191)) (node (node (lf 10403111059) (lf 123154966773776) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 15906513101) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 15771877406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973103861782) (lf 119311441748167) (lf 2072701)) (node (node (lf 105014031999119) (lf 117659824472116) (lf 105014031999119) (lf 105014031999119)) (lf 35738356244535) (lf 69825364451415) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 15772074038) (lf 53328528777233) (lf 53328528777233)) (lf 105015911309471) (lf 140202699579551)) (node (node (lf 15944059559941) (lf 3539303) (lf 15944059559941) (lf 15944059559941)) (node (lf 8486322024707295297670) (lf 125358687682646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007083520135) (lf 128108608659657)) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446959) (lf 16040714439) (lf 62129856913489)) (node (node (lf 972861642219094152) (lf 1335380) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531963) (lf 1117015867454570696) (lf 17114718399))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (node (lf 106113677893785) (lf 136352327729216) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779568176) (lf 8302034753247350751392)) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 876589) (lf 126459138850916) (lf 876589) (lf 876589)) (lf 119310502125765) (lf 136904835670185)) (node (node (lf 47830836387863) (lf 13087506460) (lf 47830836387863) (lf 47830836387863)) (lf 132503030800529) (lf 62128917192721) (lf 2056419)) (node (node (lf 51131384569883) (lf 16644333688) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026805) (lf 53332555816989) (lf 16980385985))) (node (node (node (lf 13355835527) (lf 3539273) (lf 13355835527) (lf 13355835527)) (node (lf 1859747) (lf 1597547) (lf 1859747) (lf 1859747)) (lf 1728707) (lf 61029808136231)) (node (node (lf 6493974569610265067656) (lf 85771570872336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094042157) (lf 16644923512) (lf 4094042157) (lf 4094042157)) (lf 1695939) (lf 139104396091621)) (node (node (lf 118207768879239) (lf 98966650126366) (lf 118207768879239) (lf 118207768879239)) (lf 103915996881045) (lf 8855446076609906933904) (lf 696373)) (node (node (lf 1302559) (lf 1376363) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 1135030266232520860) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 3293533) (lf 92919001325703) (lf 92919001325703)) (node (lf 30239724199943) (lf 15772221512) (lf 30239724199943) (lf 30239724199943)) (lf 1026932878448541828) (lf 1071984270166769830)) (node (node (lf 14161240211) (lf 131951059927056) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 13758931085) (lf 69826438291503)) (node (node (lf 84626873552489231146975240) (lf 139648580960286) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 100617327796375) (lf 122609976533143) (lf 16980599021)) (node (node (lf 8191210140627843104910) (lf 12080472116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356211743) (lf 69825364418591) (lf 3408153))))) (node (node (node (node (node (lf 286727) (lf 3277083) (lf 286727) (lf 286727)) (node (lf 35736342749213) (lf 139650057355316) (lf 35736342749213) (lf 35736342749213)) (lf 69823216705567) (lf 123710025195679)) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059377319) (lf 14362001492) (lf 100617059377319) (lf 100617059377319)) (lf 56629748359175) (lf 57731273498697)) (node (node (lf 46731190509587) (lf 10200834072) (lf 46731190509587) (lf 46731190509587)) (lf 11879702671) (lf 6376005711) (lf 140203773452495)) (node (node (lf 10330428900450345582600) (lf 12214255651) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104465886920854) (lf 999917328870719638) (lf 16980353213))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 12885450816) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833759) (lf 53332690051153)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402121) (lf 136353804124246) (lf 128104447402121) (lf 128104447402121)) (lf 8486466157489772093634) (lf 136904835915977)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 1712209) (lf 62129454063665)) (node (node (lf 50029859676187) (lf 15301640227) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 1794139) (lf 17114833121))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 123705863905425) (lf 688195) (lf 123705863905425) (lf 123705863905425)) (lf 12953575613) (lf 128108474179749)) (node (node (lf 44533509398543) (lf 3219847) (lf 44533509398543) (lf 44533509398543)) (node (lf 1433773) (lf 138553766936676) (lf 1433773) (lf 1433773)) (lf 8560262142083443769540) (lf 909419)) (node (node (lf 47832446984211) (lf 125354795368476) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 123709085573265) (lf 1728691)) (node (node (lf 85837127663781805736280084) (lf 12080971828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 53332555702301) (lf 1144052860462170304))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 16644595832) (lf 99517145063557) (lf 99517145063557)) (lf 42336097181701) (lf 13208364209916567142438)) (node (node (lf 7674638256168252833928) (lf 98965710602256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15906250925) (lf 136355548954736) (lf 15906250925) (lf 15906250925)) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 100615985488007) (lf 109961766567966) (lf 100615985488007) (lf 100615985488007)) (lf 103366241058964) (lf 1531274456545656852) (lf 17114833147)) (node (node (lf 105014166282395) (lf 17047027838) (lf 105014166282395) (lf 105014166282395)) (lf 103915996946589) (lf 53332690034719) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1204357) (lf 1204357)) (node (lf 35736342749201) (lf 109963377180726) (lf 35736342749201) (lf 35736342749201)) (lf 106115691405495) (lf 123710025097375)) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875314855) (lf 876628) (lf 127005875314855) (lf 127005875314855)) (lf 98531217785703672605851654) (lf 66528037642341)) (node (node (lf 29138736029701) (lf 100065759117336) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 5302181903) (lf 9372026984762366017742)) (node (node (lf 119307280507017) (lf 548899) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 136903762043081) (lf 210015244632158))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954589) (lf 117660629778496) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751483038) (lf 1585320401457250336)) (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792726454291169416) (lf 126458870415456) (lf 792726454291169416) (lf 792726454291169416)) (lf 1646665) (lf 132506789388489)) (node (node (lf 810733705035423876) (lf 86871887822876) (lf 810733705035423876) (lf 810733705035423876)) (lf 106114751766697) (lf 53331750395977) (lf 13577312605488242360368)) (node (node (lf 102815008792731) (lf 876579) (lf 102815008792731) (lf 102815008792731)) (lf 12819325107) (lf 14967070931) (lf 17114800321))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 8265006124671624741008) (lf 15033172035) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953559201) (lf 1044961022799544484)) (node (node (lf 97317584773263) (lf 3383707) (lf 97317584773263) (lf 97317584773263)) (node (lf 1532079) (lf 131956831289446) (lf 1532079) (lf 1532079)) (lf 8560262142083443769480) (lf 2056427)) (node (node (lf 87421443301523) (lf 131951865233436) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 132506252353737) (lf 991317)) (node (node (lf 121508719730829) (lf 1597608) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810909) (lf 123709890977949) (lf 3162371))) (node (node (node (lf 40133852209157) (lf 3391829) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 131407143526599)) (node (node (lf 10403094675) (lf 109960827043856) (lf 10403094675) (lf 10403094675)) (node (lf 12684992653) (lf 139654620758136) (lf 12684992653) (lf 12684992653)) (lf 7315497029) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 125354929586206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 188022797295638) (lf 17114816699)) (node (node (lf 87421577519247) (lf 13087703092) (lf 87421577519247) (lf 87421577519247)) (lf 7084401006900703232156) (lf 69825498701903) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117047) (lf 140202699612319)) (node (node (lf 7379454313395251101828) (lf 3424615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298439) (lf 16912449620) (lf 127005875298439) (lf 127005875298439)) (lf 113812943986823) (lf 13282196222757368004680)) (node (node (lf 46732801187861) (lf 109961363914776) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715618958) (lf 16040730831) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 13422362659) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524816023605) (lf 123709622395033) (lf 1720444884026638398))) (node (node (node (lf 13221601413) (lf 3277117) (lf 13221601413) (lf 13221601413)) (node (lf 106113677910161) (lf 12885778496) (lf 106113677910161) (lf 106113677910161)) (lf 35738356228145) (lf 15101305049)) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 1044931881915957384) (lf 136354475212896) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12101424440460528091144) (lf 128108474212521)) (node (node (lf 47830433718291) (lf 98966515908636) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833297) (lf 62128917192777) (lf 16175194289)) (node (node (lf 981886983818403986) (lf 16107044899) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 1810525) (lf 16980582593))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 15435874371) (lf 1351843) (lf 1351843)) (lf 581699) (lf 61029942616135)) (node (node (lf 114910844559501) (lf 3506559) (lf 114910844559501) (lf 114910844559501)) (node (lf 1053944579064430754) (lf 16107044971) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1679555) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 10603487262) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995749) (lf 8855446076609906966728) (lf 1024053)) (node (node (lf 8117414157133615939724) (lf 15033761888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 139103322218653) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 3490135) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 125357748158536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907840311429) (lf 1071984270166999238)) (node (node (lf 12013723795) (lf 125353990062096) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 14027432077) (lf 69826572574799)) (node (node (lf 1253401) (lf 131951999451166) (lf 1253401) (lf 1253401)) (lf 1396146674501730326) (lf 122610110881991) (lf 8389501021)) (node (node (lf 7010483411371519295630) (lf 123157382692916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356244511) (lf 52232909938719) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3260715) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53330676293661) (lf 131953610063926) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866551) (lf 140202699514015)) (node (node (lf 42333143965709) (lf 3228009) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824421) (lf 126458199326806) (lf 97318121824421) (lf 97318121824421)) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605713) (lf 13893165199) (lf 62129856913457)) (node (node (lf 972865490711134344) (lf 14362001443) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228358203) (lf 1008925627905540248) (lf 17114587327))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863938201) (lf 138551351017536) (lf 123705863938201) (lf 123705863938201)) (lf 11806208975238779568160) (lf 15504023779)) (node (node (lf 113810124955783) (lf 3473785) (lf 113810124955783) (lf 113810124955783)) (node (lf 385059) (lf 15301697636) (lf 385059) (lf 385059)) (lf 110514274869385) (lf 9150666052579048063176)) (node (node (lf 30238247673863) (lf 109961632350236) (lf 30238247673863) (lf 30238247673863)) (lf 8855301943827497320616) (lf 101553901283135817486237712) (lf 2056403)) (node (node (lf 51129505521685) (lf 16912449571) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026781) (lf 53332555767885) (lf 16712081633))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 1925315) (lf 1351717) (lf 1351717)) (lf 1859779) (lf 1612349146718330950)) (node (node (lf 7674566190327676371080) (lf 86871082516496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7315267629) (lf 16912449643) (lf 7315267629) (lf 7315267629)) (lf 1794255) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 100066161770526) (lf 118209782161559) (lf 118209782161559)) (lf 103366241173668) (lf 14698602707) (lf 2039929)) (node (node (lf 86440483642843358226989070) (lf 1925288) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557138605) (lf 1135030266232406172) (lf 3326211))) (node (node (node (lf 110511187370119) (lf 3211615) (lf 110511187370119) (lf 110511187370119)) (node (lf 56628540203047) (lf 131954818023496) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 7748434236364146507923) (lf 136349106503696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 15906480269) (lf 110621361574202983892762670)) (node (node (lf 10330320810210796666888) (lf 1376291) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642742935) (lf 999917878962176198) (lf 16980599005)) (node (node (lf 8191210140627843072142) (lf 15772057652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823350956087) (lf 69825364353055) (lf 3424537))))) (node (node (node (node (node (lf 286739) (lf 3293467) (lf 286739) (lf 286739)) (node (lf 53328528793629) (lf 105565330604086) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672815) (lf 123710025162959)) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218610196615) (lf 15033172052) (lf 96218610196615) (lf 96218610196615)) (lf 56630687948871) (lf 66528037642343)) (node (node (lf 15944596496389) (lf 10939990040) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 7449747535) (lf 140203773452463)) (node (node (lf 88520954929301) (lf 12215148598) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 123709622509769) (lf 1139548160517701820))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 13087801408) (lf 88521357631641) (lf 88521357631641)) (lf 140200551768223) (lf 1585320401457348688)) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121808009) (lf 138552827412566) (lf 97318121808009) (lf 97318121808009)) (lf 7896134315035445444742) (lf 136904835915945)) (node (node (lf 702645114753925252) (lf 136349643374616) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030849705) (lf 53331750412361) (lf 13577312605488510992464)) (node (node (lf 10404369013426366930962) (lf 15302156388) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685107379) (lf 6376104027) (lf 17114833089))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 123708011454617) (lf 1597524) (lf 123708011454617) (lf 123708011454617)) (lf 12953575601) (lf 130307497435301)) (node (node (lf 26939175837705) (lf 3391869) (lf 26939175837705) (lf 26939175837705)) (node (lf 1417379) (lf 139653278580836) (lf 1417379) (lf 1417379)) (lf 7969930299079227113608) (lf 1941739)) (node (node (lf 47830836371463) (lf 126454307012636) (lf 47830836371463) (lf 47830836371463)) (lf 12148170899) (lf 123709085556937) (lf 137454121795762)) (node (node (lf 85837127663781805736230924) (lf 12215189558) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221912093) (lf 68725987057693) (lf 1144052859925168320))) (node (node (node (lf 13745036271623) (lf 3342667) (lf 13745036271623) (lf 13745036271623)) (node (lf 125906229469349) (lf 16912449603) (lf 125906229469349) (lf 125906229469349)) (lf 55531042054213) (lf 1612349146650951718)) (node (node (lf 1204243) (lf 100065222246416) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 138554572243056) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 118208171532423) (lf 10603888670) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 1761367) (lf 16980599003)) (node (node (lf 105014166282391) (lf 100067638165556) (lf 105014166282391) (lf 105014166282391)) (lf 139100905971885) (lf 53332690001999) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 53328528793617) (lf 12214501430) (lf 53328528793617) (lf 53328528793617)) (lf 106115691405471) (lf 140202833862815)) (node (node (lf 110512261177481) (lf 3539297) (lf 110512261177481) (lf 110512261177481)) (node (lf 127004935774343) (lf 1925204) (lf 127004935774343) (lf 127004935774343)) (lf 98531217821735768159698950) (lf 62129454227529)) (node (node (lf 46730922074117) (lf 105563317338136) (lf 46730922074117) (lf 46730922074117)) (lf 12819226767) (lf 7449862223) (lf 9372026984762366017710)) (node (node (lf 119307817394325) (lf 1597475) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023607) (lf 119311441666201) (lf 210015244632126))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 88521357598865) (lf 123158187999296) (lf 88521357598865) (lf 88521357598865)) (lf 9371810785588483047582) (lf 1585320401323032608)) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1044931881915957412) (lf 15033262176) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 44535120437257) (lf 132506789388457)) (node (node (lf 1237015) (lf 10469269532) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 62127843418185) (lf 13577312604388730732592)) (node (node (lf 120407194837147) (lf 1925155) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 14967070875) (lf 17114734785))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 8265006124671490523280) (lf 15033983072) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 869299194305052832) (lf 1062975421309026468)) (node (node (lf 114910844559503) (lf 3408255) (lf 114910844559503) (lf 114910844559503)) (node (lf 1925295) (lf 136354877866086) (lf 1925295) (lf 1925295)) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 100615582834835) (lf 136349911810076) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 123709085524113) (lf 991285)) (node (node (lf 6936696433977169445004) (lf 13423149128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 125905692565637) (lf 13422461000) (lf 125905692565637) (lf 125905692565637)) (lf 97926681115943859833552900) (lf 131407143526567)) (node (node (lf 12013707411) (lf 9664364560) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 7315628109) (lf 69826572574823)) (node (node (lf 7895918115861830975622) (lf 126454441230366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579666835849238) (lf 188022327394326) (lf 16846119099)) (node (node (lf 105014032031895) (lf 109963242962996) (lf 105014032031895) (lf 105014032031895)) (lf 9298023808194401632412) (lf 53332689936415) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 106115691307167) (lf 140202699579599)) (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 17046683732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023060679) (lf 132506789404901)) (node (node (lf 83418980840616371454885892) (lf 10201235480) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 14027448463) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 13423108168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 136904298930329) (lf 17114816703))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954577) (lf 15772155968) (lf 123705863954577) (lf 123705863954577)) (lf 35738356228129) (lf 15101272273)) (node (node (lf 96217938927759) (lf 3375481) (lf 96217938927759) (lf 96217938927759)) (node (lf 1044931881915941000) (lf 138553498501216) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 12101532530700077023240) (lf 136905372803241)) (node (node (lf 17044108140551) (lf 100066027552796) (lf 17044108140551) (lf 17044108140551)) (lf 106114751733905) (lf 53331750363153) (lf 16175177905)) (node (node (lf 981886983952621714) (lf 16107462768) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 53332555817045) (lf 16980517089))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 15436636262) (lf 1368227) (lf 1368227)) (lf 1614019) (lf 61029942616103)) (node (node (lf 97317584773257) (lf 3539327) (lf 97317584773257) (lf 97317584773257)) (node (lf 1417261) (lf 16108052592) (lf 1417261) (lf 1417261)) (lf 1794253) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 10940039198) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995733) (lf 8855378520966094717072) (lf 827477)) (node (node (lf 8117414155484147122316) (lf 15302197348) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 139103053652125) (lf 3260675))) (node (node (node (lf 92918464454791) (lf 3539287) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526040113556504708) (lf 126457259802696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 918844288368394372) (lf 1071984270166999206)) (node (node (lf 14161207443) (lf 126453501706256) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 14832738501) (lf 69826572574767)) (node (node (lf 18143619768341) (lf 136350046027806) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579666835849238) (lf 119311441649815) (lf 68726792364093)) (node (node (lf 8191075032088930599054) (lf 125356405981236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823350956091) (lf 69825364451359) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 136351656640566) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866527) (lf 9371954918371161194702)) (node (node (lf 9887797121270329483268) (lf 3309933) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 92919941079177) (lf 14362173526) (lf 92919941079177) (lf 92919941079177)) (lf 118211393151111) (lf 136905372803303)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446957) (lf 16040845519) (lf 62129856716849)) (node (node (lf 972865490711117960) (lf 14362632278) (lf 972865490711117960) (lf 972865490711117960)) (lf 4094124059) (lf 1117015867454570648) (lf 1148555359906676926))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 106113677893777) (lf 139650862661696) (lf 106113677893777) (lf 106113677893777)) (lf 11806208975238779502624) (lf 8634112179769926238370)) (node (node (lf 927837190414786694) (lf 3506553) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 876591) (lf 15772450916) (lf 876591) (lf 876591)) (lf 119310502125705) (lf 8855486620552901755048)) (node (node (lf 47830433718279) (lf 10469670940) (lf 47830433718279) (lf 47830433718279)) (lf 8855301943827497320592) (lf 123709085573321) (lf 2056371)) (node (node (lf 51131384569877) (lf 16912769148) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311931) (lf 68725987057749) (lf 16712081601))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 16107044931) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 1612349146718330918)) (node (node (lf 7674638247921714299016) (lf 9663963152) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7315365933) (lf 16913358972) (lf 7315365933) (lf 7315365933)) (lf 1925327) (lf 132507057823917)) (node (node (lf 100615985488019) (lf 105563719991326) (lf 100615985488019) (lf 100615985488019)) (lf 103366241173652) (lf 14430134419) (lf 206716307046456)) (node (node (lf 86441664369572614550798358) (lf 16107503728) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 1826911) (lf 3350935))) (node (node (node (lf 110512261111943) (lf 3277151) (lf 110512261111943) (lf 110512261111943)) (node (lf 56628540137479) (lf 136352864600136) (lf 56628540137479) (lf 56628540137479)) (lf 56630151028807) (lf 1908841)) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (lf 3154436111) (lf 8707854109071898083468) (lf 140203907735783)) (node (node (lf 10330428900450345598996) (lf 1376419) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465887019174) (lf 999917878962176150) (lf 16980598973)) (node (node (lf 8191210140077751713934) (lf 131953475846196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823350956079) (lf 105784551419033653416149022) (lf 3473689))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749209) (lf 12214362166) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672799) (lf 140202833862871)) (node (node (lf 110512261111941) (lf 3473761) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005338443943) (lf 15301640276) (lf 127005338443943) (lf 127005338443943)) (lf 56630687883271) (lf 62129454243913)) (node (node (lf 29139004497941) (lf 11275534360) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 5436465167) (lf 131407143362735)) (node (node (lf 119307280507029) (lf 12885426211) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558581) (lf 136904298930391) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631633) (lf 109964048269376) (lf 88521357631633) (lf 88521357631633)) (lf 9371810785588751548590) (lf 1585320401457348640)) (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104984289445) (lf 139652339056726) (lf 128104984289445) (lf 128104984289445)) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 810733705035423890) (lf 138548666662936) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751783057) (lf 62127843434569) (lf 13577312605488510992432)) (node (node (lf 10404369013426501148690) (lf 15435874339) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 6241869851) (lf 17114800369))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 8265006124671624773784) (lf 14362001475) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575585) (lf 1062977070778040516)) (node (node (lf 44533509398537) (lf 3416479) (lf 44533509398537) (lf 44533509398537)) (node (lf 1532077) (lf 15435915366) (lf 1532077) (lf 1532077)) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 47832447049751) (lf 10469859356) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 114912724066449) (lf 1024121)) (node (node (lf 88521223348365) (lf 12886278208) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 1144050660901912768))) (node (node (node (lf 40133852209159) (lf 3178833) (lf 40133852209159) (lf 40133852209159)) (node (lf 125905424130181) (lf 16913031292) (lf 125905424130181) (lf 125905424130181)) (lf 46734143692805) (lf 131407277777095)) (node (node (lf 1812127763) (lf 105562780467216) (lf 1812127763) (lf 1812127763)) (node (lf 11611185293) (lf 139654083887216) (lf 11611185293) (lf 11611185293)) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 118209782210711) (lf 117658348077086) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930791) (lf 52232641372183) (lf 16980598971)) (node (node (lf 122606352326807) (lf 105565196386356) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971869) (lf 69825498701911) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 53330676293663) (lf 117659958689846) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 140202699612375)) (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 16107044948) (lf 127005875364007) (lf 127005875364007)) (lf 118211393167559) (lf 66527500738633)) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 119307280490633) (lf 1335363) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136281) (lf 136903762043033) (lf 210015244501054))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 106113677910169) (lf 125357211287616) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 123710025212121)) (node (node (lf 9961593105863934074886) (lf 3506545) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8560081976655523119240) (lf 15772418144) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 57729259970569) (lf 136904835899593)) (node (node (lf 17044108140563) (lf 10940022812) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833321) (lf 62128917192781) (lf 16175194349)) (node (node (lf 120407060603027) (lf 1335403) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 14698569883) (lf 16980582641))) (node (node (node (lf 10134560903) (lf 3375433) (lf 10134560903) (lf 10134560903)) (node (lf 1335331) (lf 15301640259) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 97316510998665) (lf 3441023) (lf 97316510998665) (lf 97316510998665)) (node (lf 1532067) (lf 138553901154406) (lf 1532067) (lf 1532067)) (lf 12175328519692063703106) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 132505178546321) (lf 1024101)) (node (node (lf 8117288054694580748428) (lf 1376340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3195139))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 117661166649416) (lf 125906229436549) (lf 125906229436549)) (lf 125907840344261) (lf 127008828350631)) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (lf 15906218125) (lf 14027432133) (lf 62129856897103)) (node (node (lf 7896026202252887867526) (lf 10604077086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973103861798) (lf 1540282755446259734) (lf 9372081034554964132026)) (node (node (lf 105014032031887) (lf 12080283700) (lf 105014032031887) (lf 105014032031887)) (lf 1564735) (lf 69825498701855) (lf 3293449)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 12214689846) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117023) (lf 122609976598687)) (node (node (lf 1155085) (lf 3506535) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118210990497927) (lf 136904835916005)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622097) (lf 14966972615) (lf 62129856946225)) (node (node (lf 972865490711134356) (lf 688163) (lf 972865490711134356) (lf 972865490711134356)) (lf 66524816023577) (lf 136903761928345) (lf 17114718431))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 88521223381137) (lf 131954281152576) (lf 88521223381137) (lf 88521223381137)) (lf 35738221944865) (lf 15101272225)) (node (node (lf 113810124972175) (lf 3424633) (lf 113810124972175) (lf 113810124972175)) (node (lf 385069) (lf 139653010145376) (lf 385069) (lf 385069)) (lf 12101532530700077006856) (lf 132506789159081)) (node (node (lf 30238650343447) (lf 105563585773596) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 62127843385361) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 16643981347) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 68725987057755) (lf 16980517057))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 1925187) (lf 1466531) (lf 1466531)) (lf 1630403) (lf 57731273252903)) (node (node (lf 114910844690577) (lf 83572547584016) (lf 114910844690577) (lf 114910844690577)) (node (lf 3288703013) (lf 16643981419) (lf 3288703013) (lf 3288703013)) (lf 1925325) (lf 110016824868412175078228012)) (node (node (lf 100615582834823) (lf 11275583518) (lf 100615582834823) (lf 100615582834823)) (lf 99517816152213) (lf 8855446076609906966672) (lf 827445)) (node (node (lf 8117414157133615890572) (lf 15436415078) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 1008927827197264028) (lf 3293443))) (node (node (node (lf 110510650499207) (lf 3277149) (lf 110510650499207) (lf 110510650499207)) (node (lf 1368103) (lf 13422649416) (lf 1368103) (lf 1368103)) (lf 1026930679425286276) (lf 1044962122311188646)) (node (node (lf 12013756563) (lf 15771762704) (lf 12013756563) (lf 12013756563)) (lf 3288719375) (lf 15906480325) (lf 69826438291535)) (node (node (lf 13745439023113) (lf 138549069316126) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973036613654) (lf 118211661586583) (lf 1711436585126035516)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211759) (lf 69825364418639) (lf 3375385)))) (node (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 53328528744465) (lf 138550679928886) (lf 53328528744465) (lf 53328528744465)) (lf 105015642808479) (lf 9371954918371161129118)) (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402149) (lf 15772336214) (lf 128104447402149) (lf 128104447402149)) (lf 127007486173319) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 10201423896) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 16040714383) (lf 62129722695729)) (node (node (lf 17044376608787) (lf 15033172003) (lf 17044376608787) (lf 17044376608787)) (lf 4228341787) (lf 1117012018962432152) (lf 17114833145))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 123705863938193) (lf 13422362691) (lf 123705863938193) (lf 123705863938193)) (lf 11806208975238511067168) (lf 1876069)) (node (node (lf 927837191354310790) (lf 3539321) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 483363) (lf 131956697071716) (lf 483363) (lf 483363)) (lf 128106595147913) (lf 9150666052578913616040)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497287824) (lf 132505178595529) (lf 1859795)) (node (node (lf 85835946946058649289785356) (lf 17046683683) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977645) (lf 53332555767837) (lf 16711950529))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552453) (lf 16107724912) (lf 95119098552453) (lf 95119098552453)) (lf 46734412161093) (lf 13208364209916567142438)) (node (node (lf 7674638256168252850316) (lf 10939924496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686309) (lf 17046683755) (lf 11879686309) (lf 11879686309)) (lf 1794243) (lf 139104127590605)) (node (node (lf 118208171532435) (lf 10603749406) (lf 118208171532435) (lf 118208171532435)) (lf 99517749035156) (lf 14698569875) (lf 16712016089)) (node (node (lf 86441664369572614550798350) (lf 16644374648) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 53332690034775) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 10846928735012479320070) (lf 138551887888456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 56630687899719) (lf 62129454243941)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 1695823) (lf 132507192058063)) (node (node (lf 10330428896601853558792) (lf 12080021539) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465887019158) (lf 972895731106496662) (lf 16980484317)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 105785658223678075989245982) (lf 3490073))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bbe10183f90875 0x15a2578c38d1389 0x17942b44af388fe 0x177c2674af5890a) (w 0x2bde31686270a5e 0x2be63fd88b91109 0x48c13483e306c5 0x2bf61a0837e95f7)) (q (w 0x2bfe091826306c5 0x1482580c4070f1d 0x6d430581fb00ba 0x2c0e1658301060a) (w 0x2aa582c6a7098d 0x17a42b74b0789f2 0x2c2e1ee835c9613 0x213c586c8cb10d9))) (q (q (w 0x2c464658824961f 0x2c561b88b138fee 0x2c660878b1782fa 0x2312580c5ef1601) (w 0x13d40ea48c5918e 0x1d0433a41d589f2 0x2c7609f817c9637 0x37258fc6ed0f19)) (q (w 0x2c8627180ad0166 0x73c0eb83a70369 0x2c8e58687f6836b 0x233c3c74b258ad6) (w 0xdc2593c86f0fc2 0x48400d4b29828e 0x232c4644b2b8232 0x52c0a8801a965b)))) (q (q (q (w 0x15aa598c09f165f 0x2cce0a385f9164e 0x2cd6302848f0b01 0x2a1a584c1391611) (w 0x2cde5478a930db2 0x2ce63d987b11459 0x2ce455a87bf1475 0x2cf6118819a9677)) (q (w 0x1036206841505a5 0x29b259fc22f0335 0x24545a0ca910b2e 0x165c2ca8a709687) (w 0x2acc2c98a7c968b 0x164448c4b45968a 0x2d165a289251226 0x2d1e4f987b11401))) (q (q (w 0x1e7c51d4b4993fe 0x1ecc51e4b4b8f56 0x21725a5cb4b15da 0x232c4404b4d9186) (w 0x18ac5a8c8c9169f 0x2d56440862a96a7 0x18aa5abc6850e55 0x20fc5acc7e51112)) (q (w 0x2bac3d28a3896b7 0x21c25aecb4b15d2 0xe0a5afc895115a 0x108c1bf4b618846) (w 0x2d96463886a96c7 0x2d3c4364b679106 0x1f7c441862c96d3 0x21b42b44b6b90d6))))) (q (q (q (q (w 0x15a25b7c7e916db 0xa2c33b4b7196d2 0x2dd624a867696e7 0x20fc5bbc88b1111) (w 0x2dee5ad843c96f3 0x2df64698b770c51 0x15f25bfc4950afd 0x2d4c3c74b818c12)) (q (w 0x2e1624b85809707 0x9741328abd05a5 0xfec3c74b8784a6 0x2e2e1c6836e9713) (w 0x20da5c6c28d00c1 0x2c4441b4b8f9196 0x2e4e21f836f1723 0x27fa5cac32b05a5))) (q (q (w 0x7d25cbc9ed0b2e 0x13ec3c24b99844a 0x16cc36687849737 0x2e7e3cf8a80973b) (w 0x1d825d0c8cb1149 0x170c2674ba38d72 0x2e4421f4ba58b72 0x207443f8862974f)) (q (w 0xe025d4c2c1099e 0xd141ae4bab8512 0x2ebe24b801a975b 0x207a5d8c25d06c5) (w 0x219440fc2c10fba 0x2ed614483829767 0x27ba5dbc28900c1 0xd725dcc93d023e)))) (q (q (q (w 0x13bc2654bbb8682 0xb7c1694bbd8992 0x2f064638820977f 0x298e4dc8a630035) (w 0x2f0e2c685971545 0x2f0c53e858f14dd 0x2f1614586789787 0xe0a5e3c3e706b9)) (q (w 0x106c1694bc98506 0x2e3e5c788c89797 0x28a25d7c457175d 0xac25e6ca85048a) (w 0x22da5e7c25304aa 0x2f4641d88b79172 0x16025e9c6011709 0x232c4474bd58c12))) (q (q (w 0x2f5e3a18380911f 0x138a5ecc7650b61 0x20741604bdb8b9a 0x23265d088c897bb) (w 0x1a9c5d0c28d0565 0x2f8628c871297bf 0x6be2af81af0b61 0x2f8e195825d0569)) (q (w 0x15aa5f2cb8f163d 0x22045f3c7e910da 0x6725f5c62b17d3 0x6a5f6c239023e) (w 0x53c4b0c95512c2 0x259a5f7c15502b2 0x2fbc4ce8a49165e 0x2664597896497e3)))))) (q (q (q (q (q (w 0xe044c24bf3948a 0x2f1a5fac25504ae 0x53400d4bf78682 0x179c5f54bf982ae) (w 0x29ac5fc8a2097f7 0x2ff65c8843a97f3 0x29ca5ffc74f14e5 0xa2c4e84c018eae)) (q (w 0x30163248a869807 0xdb2374c6e90e6d 0xfec5c9436d9722 0x301e1fd836e9727) (w 0x302618382ff0899 0x302e51487ab1529 0x2ff61fd8bfd06dd 0x2a52606c11d0339))) (q (q (w 0xa2c4e74c0f8f4e 0x304e27b86e69823 0x7cc28b85ad0c39 0x1db43a245ad83f6) (w 0x305e3ab891a982b 0x306648687b3124d 0x24021e5c3c10796 0x21cc2b44c1b841e)) (q (w 0x179c1b7882b0fca 0x22e44374c1d87f6 0x15a4610c8cf183f 0x309633487609847) (w 0x83c613c3ff087d 0x30ae45c88529853 0x18ac25a8c2d910a 0x209e45c8826985f)))) (q (q (q (w 0x1e3c1b78c31919e 0x206445987d09867 0x179c5b64c35800e 0x192c17486e696db) (w 0xba415a4c378c8e 0xb4a61cc6e705c6 0xd7461dc3d707ca 0x1f844378568987b)) (q (w 0x1d143ca837e987f 0x2d3c41247958692 0x242c1458906969f 0x310e1a0835e9883) (w 0x15a2622c74f1235 0x231c4284c478bce 0x1d44493485190d6 0x1d82625c9151893))) (q (q (w 0x18842b28c4d8b36 0x246a627c4ab0cd2 0xb8c3248c518eaa 0xbfc19f833d0536) (w 0x23fc1e58bfc867f 0x24042e68387041e 0xeac0fe85b11212 0xb4c2ba83b10686)) (q (w 0xa2c196890b0ec2 0x2484334827704aa 0x1e7c49487b3121a 0x19bc2ad87650e8a) (w 0xa41b143cb85fe 0xb4c12f83e5056a 0x24241a283430036 0x16c2629c921070e))))) (q (q (q (q (w 0x240462ac1ad0b9a 0x1d9410d820f11fe 0x23fc0d6890098af 0x16cc2df85ef0b62) (w 0xcfa62cc62d0c56 0x20941b78c530796 0x315c62c88810fd2 0xa2c143890b07f6)) (q (w 0x156c3b28745120e 0x9dc12a845709c6 0x2484337866900be 0x313c48b849b122a) (w 0x1e7c49487b3121a 0xf2e3d789230a66 0xcb462bc34305a5 0xe1c6298909067e))) (q (q (w 0xa1c48583fb06de 0x248413b82550516 0x1fa44128907121a 0x19a402f84571102) (w 0x1b7c323433f8cde 0x31661db843c98a7 0x1d8262dc6df0c91 0x1d1262ec6690ae2)) (q (w 0x31861a58c5f8ece 0x11cc130801b05a6 0x318e36f86470c92 0x3142632c38706dd) (w 0x95422b828718c6 0x19bc48a892100be 0xf2c62e89070cd2 0x7ea1e5cc4f122e)))) (q (q (q (w 0xfa41694c5d844e 0x191c62843d987b2 0x18842a984ef09e2 0x17545ed4c678956) (w 0x1b8c01b84fc97b7 0x3ac27182d30036 0x75c0e981ad0356 0x6ba634cbdb07b2)) (q (w 0x27c271801b0eca 0x31ae5ed8c690146 0x156c3b2833f0e89 0x994324433f8cde) (w 0x246c48489070dbe 0xcfc27187590eaa 0x115c2df821b0c5a 0x126c490866f0cd2))) (q (q (w 0xcfe4918533121a 0xcfc47f822718d5 0xc2405e80bf18ce 0x17c12a84570796) (w 0x2454490866f0cd2 0x1ecc62789170936 0xcfe3cf89290f5e 0xb4c00d803505e1)) (q (w 0x75c0e9876701d6 0x13c427980cd0f0a 0x2fc1ec8c6b0aa6 0x2f6c12a8309017a) (w 0xf2e5a8878e819b 0x2e0e1ff85ef1705 0x7ec0fa83ad084d 0x1f6e3ee87da989f))))))) (q (q (q (q (q (q (w 0x192c17187351825 0x1f761328649056a 0xd7420c82e505a5 0x304e1a08afd06be) (w 0x1892633c11b0035 0x2c042f788d316ee 0xcfe19f8c4a98db 0x21ca637c7b31891)) (q (w 0x3c40b74c719116 0xc1c14785ad03f2 0x23fc4808c6b0612 0x7fc10d820f11ae) (w 0x189431385230a72 0x17c12a862108ae 0x245c49485e71242 0x2eb608d8bac98d7))) (q (q (w 0xf9c639caff0036 0x30741c389071212 0x2fda63ac47b08ae 0xfbc3c74c778236) (w 0x31ee1a382d298f3 0x310263ec12317ed 0x31ac2df88ff18ea 0x15a443687e91102)) (q (w 0x312c3cf89290bce 0x9544918c6f121a 0x245c248805f04ee 0x245419f8913092a) (w 0x1ebc624433f88f6 0x319219fc915067e 0x2e244854c4187f6 0x1f843a288cf0682)))) (q (q (q (w 0x187443785ab0eca 0x24a42ee85650ad2 0x245c2b987608b57 0x1ecc3cf890d0b56) (w 0x1d643a88909124e 0x188419f851708f6 0xcfe48a866f0cd2 0x24522d5c7650e89)) (q (w 0x14cc315461d8eb2 0x31965bc843a9897 0x2dc43134c6b8c4e 0x31be299862c96e3) (w 0x27ba63acb690c4d 0x21cc2b64c7f8ea6 0x32061ba882b0fca 0x21cc3f2882b06e5))) (q (q (w 0x2832642c56f1907 0x1dac1694c879822 0x321609f8c849913 0x215a645cc1d1389) (w 0x321450248579116 0x323611381f6990b 0x602400c7e71001 0x14e43154c8f825a)) (q (w 0x324e08489329923 0x1a64ac5230c59 0x12ca3e8c7d30fa2 0x7da3e9c56310a2) (w 0x156c60a48518356 0x27b423289f4992f 0x279414589c29933 0xa3c63d837e9937))))) (q (q (q (q (w 0xe423b4c9d84aa 0x328607e8562993f 0x1d12651c34106b5 0xb4c64e8347075e) (w 0x20b2652c28f04aa 0xd1400d482d8fce 0x32a614382d2994f 0x74a655c38b180d)) (q (w 0x1f9c4114cad8356 0x1f4e29987d29047 0x328a61acc350581 0x13dc23a4caf84d6) (w 0x1f74324864b005a 0x30b43164cb184ca 0x32d622e864a9967 0x32de3b5834b0e89))) (q (q (w 0xb0265cc5330961 0xa2c50d48199032 0x288265dc38b13ba 0xe2c65ec9e30516) (w 0x217e42f84ce997f 0xb4a660c3dd18e5 0xf541694cc387a2 0x98c6534cc587c6)) (q (w 0x24da653c36306ba 0x22aa663ca35198a 0x332644388ab915a 0x12c2665c62d0e5a) (w 0x1194346862d185a 0x33364ea8c2d8a66 0x12c2667c7551585 0x2b12668c4650d1a)))) (q (q (q (w 0x2b92669cac30f3e 0x2b9a66ac79f0f4e 0x335e66a8aed0f5e 0xb4a66cc7551589) (w 0x1d546694cdb865a 0x11d40168c3899bb 0x337e324864b09ee 0x98400d8cb705a5)) (q (w 0x1d842b88cdf04ce 0x2bb43d389e1050e 0x17c12a845715ba 0x32de24a866f0cd2) (w 0x6c169855d18c1 0x280a66fc26704c2 0x1d141a18ce18eb2 0x1b7c16984e30ab6))) (q (q (w 0x337c32487790dc2 0x1e7c57089e3050e 0x19a402f825508ae 0x337465b849b0cde) (w 0x208446387f8996f 0x33763aa89d49043 0x27344ea8cd113b9 0x18ac44287e110a6)) (q (w 0x1d644e14ce38442 0x333666689cc99cb 0x252a673c1091275 0x1f9c4584ce98212) (w 0xd723f3c8410e5a 0x31744ab4ceb806a 0x16fc2f788e11262 0x10fc316862b063e)))))) (q (q (q (q (q (w 0x20943f488371102 0xc2418383fb06de 0x9dc12a8295138a 0x256015809498bb) (w 0x16cc2df81d71261 0xb9401a826d199a 0x4243e94ced85ce 0x13f4498845d0b7e)) (q (w 0x1d9421584e318d2 0xd243a2837f0ef6 0x23840368ced0036 0x11ec22b80d90ab2) (w 0xb7c16389db0c42 0x33322acc2e905ce 0x4ac498826b0b7e 0x1dec63b8ce48ef7))) (q (q (w 0xdfc21581e301f6 0x11ec22b801b0692 0x9a467241e3858e 0x7bc3bd80fa8fa7) (w 0x15641bf80cd017e 0x1f4c00d81e30692 0x276c62e828f194a 0x188423d89c70442)) (q (w 0x1ebc3d9878704aa 0x273429980950ae6 0x32dc3b085750ae2 0xcfc24a849b0ea2) (w 0x115c02f86690cde 0x78e172835c812b 0x31dc1a08ca50ef6 0xe441c589c3138a)))) (q (q (q (w 0x6c4ed89c70442 0x17c12a847b08ae 0x9a465245598cde 0xe441c589c3138a) (w 0x2542ac89db138e 0x1ecc19f84950cde 0x19a43b085710aea 0xb4a04ac7af13ba)) (q (w 0x156612e834518be 0x27d23bdc75913f9 0x31763aa87d38eb2 0x279262fc75913cd) (w 0x279a634c3910716 0x33b66348a050712 0x135c36284750c8d 0x1b2c3a24cdf99be))) (q (q (w 0x337c62e83450ab2 0x17c12a84570036 0xa1c24a866f0cd2 0x98c1338c5c8ab3) (w 0x1d842b880950ab2 0x101c58c40958cd2 0x1ebc3bd4559826e 0x1fa44128c068ef7)) (q (w 0x252a66fc7f718bb 0x3f40848ca707ce 0x1d9c1a1874499df 0xad447c832d05a6) (w 0x33bc0c1806300da 0x286c2b8822119be 0x29ec51b8ad51976 0x115c3bd87af0ec2))))) (q (q (q (q (w 0x19bc02f827704aa 0xcfc3a88cb7092a 0x1ecc143828b012a 0x1df43a24cbb8cd2) (w 0x28641694cdf86b6 0x9541db83e517fa 0x16fc6164cef84ee 0x282c49a8a1319e3)) (q (w 0x2e9e5d38caa99e7 0x192c6798cf587f6 0x33bc6538aff006e 0x9dc12a847b08ae) (w 0xcb44734cf780be 0x289c51a806d05a6 0x18c15a831519ee 0x32d45174cf984aa))) (q (q (w 0x289c2998cd10966 0xc5401482b4996b 0x32d46778cf7194e 0x60c3fe87e310aa) (w 0x95423d845719f2 0xdc3254cf780be 0xf9457d8ca719e6 0x11ec22b8a1905a6)) (q (w 0x192c6168a2e99f3 0x329c49b80370b7e 0x28d416983e515f6 0x33ee23d8457144e) (w 0x33bc67b80fd194d 0x115c67c8cfb0716 0xb4a677c05f04aa 0x85451a893715f6)))) (q (q (q (w 0xd0c00d8cef0442 0x95422b8cdf068a 0x3346274cdf80be 0x28d449b895d019b) (w 0x7fc11082150412 0x22b442a4cef8c42 0x32d467cc7fd19ef 0x89c0664cb58306)) (q (w 0x7f406581f6819b 0x1d9c3a283b10756 0xad4473832d05a6 0x257465a806300da) (w 0x28144f38559021e 0x32d66768a27146a 0x32606580c90569 0x16fc22e864b1285))) (q (q (w 0x14cc668862d0966 0x21543fd87e1110a 0x282a065c7fd0fc6 0x1fa441280cb1956) (w 0x43c64940cb8fee 0x1f8c06581828fc7 0xec41d581f68197 0xcb416987670e8a)) (q (w 0x3240658063056a 0x9dc31080bd019a 0x1c546778cb519da 0x95422b805f0f0e) (w 0xeac0fe40bd88f6 0x3263b387450762 0x23ca07bc0f70699 0x29417848558eaa)))))))) (q (q (q (q (q (q (q (w 0x19242718855065a 0x1d143bc877d0eca 0x109c16981fd01ee 0x115c3c380bd0192) (w 0xbc2052c25519be 0x18c06583d90142 0x2e9a05ec32d056a 0x33cc15a83fb062a)) (q (w 0x1e1400d8bdb0102 0x1d9c3a283a50696 0x11ec22b80bd05a6 0x3263ac89e4817b) (w 0x20406e831519ea 0x1b9400d84fb09e2 0x9dc12a82c70696 0x138a065c7150516))) (q (q (w 0xb4c07b86e30b62 0x1dfc3bc87450196 0x9dc12a8457017a 0x2fc145866f0cd2) (w 0xb4a05ec05f050e 0x1b842d887450762 0x1924271877f0ef2 0x2f442a40cb98c6)) (q (w 0x32d467680a50196 0x17c3c3871519de 0xa2c1438cdf08ae 0x11ec12a86690cde) (w 0x25c46468948814b 0x2ff42ac83c101ee 0x27ec47b84270e8a 0x29416886cb1432)))) (q (q (q (w 0x33bc65a8ced04ee 0x115c02f87870e2a 0x19bc145828719be 0x29623d82550cd2) (w 0x60a05eccf51431 0x43c66883a599f2 0x282c4f28a1300da 0x14e405e80cb19ea)) (q (w 0x33bc65a80a5063e 0x15d42b88cdf19da 0x11ec22b87610ae6 0x19bc02f827704aa) (w 0xa2c3c3849b092a 0x1c5433487b3050e 0x2f618f8cf4814b 0x1fa4065c8251955))) (q (q (w 0x884315888110ab 0x32ec04a80a491ef 0x29619f8751196e 0x23824a4cb6b0ac5) (w 0x4b418f81fb044e 0x25c61fd8b1919ea 0x7ec11380bd11c1 0x89c04f81d6817b)) (q (w 0x6c18f812311c2 0xf9c05e815f1726 0x17bc4ab89711386 0x14cc22b822111ee) (w 0x2f622b8bdb138e 0x11743ef886b0ac5 0x18b432588830fbf 0x24c42df8109199a))))) (q (q (q (q (w 0x255a435c5330442 0x138c2f785b1035a 0x1e1437086e319c6 0x276c5ed871508f6) (w 0x20ec21f497188ae 0x214c18a87e116d7 0x27540548cd105e2 0xdfc32484e307de)) (q (w 0x25c439e87790eca 0x15cc2ba8571194a 0x126c11085330ec2 0x328c4e1839108ae) (w 0x1254435828f07b2 0x9544ed86690cde 0x177405e40a988f6 0xc24183838b11ee))) (q (q (w 0x276c0548295138a 0x9dc12a847b10d6 0x1254337866900be 0x32dc4e385330936) (w 0x29404a833f0ea2 0x2a603688e0812b 0x18b204ac7b30129 0x1de60c180bd95f2)) (q (w 0xdd23f0c6e10c91 0x2544e6486b826e 0x277204ac0a5092a 0x85449b49718f5e) (w 0x2544b84b938442 0x2d943fc4095814a 0x287c13b80ca814b 0x1f343e580068197)))) (q (q (q (w 0x280465889e08f97 0x29fc2328ac30eb2 0x329c4f04ba795ba 0x17c12a845701fa) (w 0x2784639894e97b7 0x115c5ed85630b7e 0x28025edc05f04aa 0x2e9c5ed8c638eb2)) (q (w 0x21a421d83b708ae 0x19a406587e9106e 0xe2c11084950cde 0x32e65b8a1f07f6) (w 0x32c5d3c28b13c1 0x32c3de8a3a8197 0x2e9c50f40cb95ca 0x30b2646c38917b7))) (q (q (w 0x253c56185bf042a 0x11ec22b8cc11962 0x9546318add14fe 0x1254065866f00be) (w 0x101c4354c938cd2 0x1f1464989e090d7 0x32c38a87870c42 0xcfc3a88095196e)) (q (w 0x33046048294812b 0x85451d894f07ba 0x32e12a81ff0442 0x287c09f8c830ad9) (w 0x319a641c27708f6 0x3314651835d006a 0x2e9c6414c678682 0x2e9e04a8aa5067e)))))) (q (q (q (q (q (w 0x4fc58e8b230ad9 0x2c8e2df8626963b 0x2d2c66085e7129e 0x287c065838b1476) (w 0x323450082550516 0x16fc10a86268197 0x32e06589e09907 0x311c5a5838b17b5)) (q (w 0x32c44087e910da 0x17c23d8457174e 0x32e04a8aa5067e 0x6c07780e90f29) (w 0xd04651835d006a 0x2e9e3658c888f2b 0x1da63b486130f39 0x2f6e12a828f18cd))) (q (q (w 0x32264e2838b138d 0x2d2a065c7510195 0x319c49b4c8d997e 0x88410a8a3513ce) (w 0x179c22b87590c4e 0x311c43687e91102 0xa2c4e34c6788f6 0x270c5ed89309927)) (q (w 0xa2c649839113b6 0x16fc63389d0994b 0x115c145828f194a 0x31ca633c05f04aa) (w 0x189c2df893507b2 0x311c43687e91102 0xe2c5078a190bce 0x329623d84570442)))) (q (q (q (w 0x320c49b8cc718e5 0x311c43687e91102 0xa1c6528a2b0bce 0x32346338ced1912) (w 0x11ec22b87b30f3e 0x319e3b8805f04aa 0xcfc63382771909 0x28ac3b88b4b0bce)) (q (w 0x11ec06587b3012a 0x320e06587b31926 0x1fea642c7eb00e1 0x323641d87fb9172) (w 0x329621f8c9382fa 0x326e5018c1d1935 0x32d613b847b13e2 0x24c463b8c7d0035))) (q (q (w 0x17c12a84570516 0x24d460e895098ef 0x16b40318c8e996f 0x14e4472822701c2) (w 0x1fdc440862b0a46 0x286c4ad886d0fd2 0x11ec2f38c1d188e 0x323e4f182210c42)) (q (w 0x271465dc3f906e9 0x4e443987e51056 0xc1c17f8c8f1612 0xf9c63982950612) (w 0x11ec22b8c77196e 0x32d402f827704aa 0x1e7c3d78c830eb2 0xcfc04a80cb18ce))))) (q (q (q (q (w 0x179c63a8c4698ef 0x42458e8cbd18eb 0x88423d8c770b7e 0x32c633879f1906) (w 0x300c63bc33f012a 0x301c5074c03812a 0x320c63382771806 0x25463b879f154e)) (q (w 0x300e412833f0196 0x133c42d87cd1909 0x17ac2f0852f0a72 0x18b401f8025095a) (w 0x5f40c185630c4e 0x1fa43fb88691102 0x8842df81091806 0x291c19f8c671906))) (q (q (w 0x2a843cf8aa7153a 0x32c3d7809518ee 0xf9c63989d0807f 0x32d463b803f127e) (w 0x115c3cf8c830eb2 0x32c633805f04aa 0x24d201fc33f012a 0x4e44ad40958b7e)) (q (w 0x12b603581828197 0x2eca3e6c4951505 0x31cc49e8ba50776 0x18b418e8319076e) (w 0x20dc440843f0876 0x31745458a43132e 0x14cc4e788f70bd6 0x30741fd87cd14da)))) (q (q (q (w 0x95423d84570716 0x1e7c54a805f04ee 0x28a411087af151e 0x321c19f803f0f66) (w 0xfc6084869807e 0x3342f78964974b 0x273c47688f7050e 0xf0418f8533127a)) (q (w 0x29b424d85730aea 0x1f345418bfd19ea 0xe445d28a0d183a 0x8843b0886913de) (w 0x2a345148a95151e 0x9dc310847b08ae 0xfc19f866900be 0x3363d7879f0f66))) (q (q (w 0x18ac44087e916d9 0x1c7431548698a66 0x2e963ab8a1291ef 0x21a650588691435) (w 0x9541438c3b194d 0xa541a08c3c9767 0x1d3c4ea4c0384aa 0x31764408626987b)) (q (w 0x1ba2633c86d0ad9 0x1e7400d87c504de 0xd741b1873d068a 0x110464681808dd3) (w 0x1f3409f8c6698ef 0x2224316853314da 0x20dc41f87e90fca 0x1f9601f833f08f6))))))) (q (q (q (q (q (q (w 0x18b4313850315ed 0x4fc63387e91102 0x2bde3a78a869113 0x22243e68c679962) (w 0xb0440e87d910c6 0x10ec18e831907e2 0x1e9c54787e50882 0x28341c58bfd152a)) (q (w 0x17141e489cf0516 0x19a413b847b08ae 0x2a2c52189970cde 0x33401f8a93151a) (w 0x31ca3ecc33f0442 0x1f9612a8287198a 0x115c3ec893d139e 0x1f6601f8a8d00be))) (q (q (w 0xfc40ec287139d 0x8542e28c5c9113 0x2f6c5b6893d0fd2 0xcfc02f847b08ae) (w 0x1f6460585e7151a 0xcfe01f80cd1526 0x273c5498a8d18cd 0x19a433784570f9a)) (q (w 0x2bda3e6c03f019a 0x166c14a84bd0fba 0x22243e68565067e 0x18845468a930ec2) (w 0x19bc334805f04aa 0x60a19fc0cd007e 0xcfc63f47cd8216 0xfe066803f1526)))) (q (q (q (w 0xdca066c7531525 0x37a19fc7e9104a 0x2da431547d98142 0x22262f387e98ade) (w 0x2db64e885e713c5 0x279a639cb790c59 0x27c43d9879f1936 0x163c23d82771402)) (q (w 0x320e01f86690ec2 0x163c4e88c8b13c5 0x300c14789c70f3e 0x11ec13b87b31766) (w 0x165c2c784a509ba 0x95459586690ec2 0x321622b803f00be 0x253c14a83dd1811))) (q (q (w 0x2b0c2df81ff1962 0x220466886250c56 0x311c43688cb109e 0x9545a58a3b0bce) (w 0x2d2e53f85331526 0x253c561821b19e1 0x2d2c4f087e51962 0x19a402f845708f6)) (q (w 0x321e53f8a930cde 0x335c3de8c1d1475 0x9dc50f8c8715ca 0x5342b04c8788f6) (w 0xe8c1d48afd0e8a 0x310c1ae82e505a6 0x321c645c341051e 0x320c5958c85154a))))) (q (q (q (q (w 0x165c25284dd09b6 0x115c12a87610b1e 0xfc337866900be 0x18ac21a878e9907) (w 0x232c45c8881119e 0x179c623886d10de 0x27f44f38a030a66 0x27c43d787b30f3e)) (q (w 0x11ec3ad8b971402 0x19a464187610b1e 0x16b44ab486f807e 0x321631081ff041e) (w 0x2774643c5330fd1 0x2714647c147139a 0x188423d85ad12ae 0x21a264dcc850bce))) (q (q (w 0x16fc49848698bce 0x255c1128c75196b 0x326c4348c8f139e 0x32162f3847b190a) (w 0x88c21a837711c9 0xc40eb85b30c4e 0x52c0d983e706c6 0x95413b81f9165e)) (q (w 0x323c4344b2f825a 0x20ac5978957041e 0x21cc465888b1102 0x62c2b780e110da) (w 0x179c642812d0312 0x143c28b84db08f6 0xc1c17f82cb0a36 0x2cac25284dd1806)))) (q (q (q (w 0x278c02f845704aa 0x1e7c3d987af138e 0xa3c4e885970b1e 0x129426e8bb31806) (w 0x320c3b085970b1e 0x9544378b2b0cd2 0x21b622b803f00be 0x86c6168c7519ad)) (q (w 0x32c44a78ac30b7e 0x19bc23d89e10fca 0x17c22b84a509ba 0x2a4c2cb8a7f10de) (w 0x1d842c7886d154a 0x2b92439c03f0cd2 0x21cc51d8b4b0f7a 0x129426e866f08f6))) (q (q (w 0x21bc02f859708ae 0x1d842c7886d154a 0x2cac645803f0cd2 0x129426e84db10de) (w 0x9543b0858f0b2e 0x19bc334805f08ae 0x1d64549486d807e 0x21ce2df894e90df)) (q (w 0x36a597c58f0ec1 0x1d644364b4b80fe 0x1d825d9c28b139e 0x13cc2a94c038b2e) (w 0x2cba641c0e101b2 0x3072642c03f0cd2 0x27144e88c8b870e 0x2a846458a1a991f)))))) (q (q (q (q (q (w 0x22459880da9917 0x326e4728b31989e 0x86c111895b196e 0x307443481ff041e) (w 0x115c23d825504ee 0x23ba60ec42f0f0e 0x88c4b3893f1662 0x2cc6217820f0436)) (q (w 0xc7c477808901c1 0x2cc6598843f062a 0xc7c49f823711dd 0x7fc5fe843f0782) (w 0x209446588371662 0x307450783fb1882 0x146c287851704aa 0x1e1c02f8457094a))) (q (q (w 0x209613b847b1916 0x88c4ad8c9b1269 0x21a40ff820f0436 0x9544128387141e) (w 0x146c287851708f6 0x1e1c02f8457094a 0xfc14387af085e 0x323c6428bb310da)) (q (w 0x2ecc436847b04ee 0x101c5994825990a 0x256e3ac8a2890d3 0x21b44128b318f66) (w 0x2cce3ac8a94904b 0x300c412879f10da 0x21b2412c03f0cd2 0x66a412c82510de)))) (q (q (q (w 0x15f44e8486d845a 0x30763a988249767 0x1d12645c7511049 0x28321d9c3b30762) (w 0x2d3443d4c8f8ea2 0x3625a6c5ff099e 0x106c3ce4c9b8612 0x954165876b052a)) (q (w 0x1dae047819c8837 0x6ca658c12d0ad9 0x32de0fd81f90296 0x209465ec75113dd) (w 0xf6c6614c1d983a 0x106c17283ec9983 0x2f6c1458c430f2a 0x19bc02f845704aa))) (q (q (w 0x2592172c7ab0ce2 0x7fc1178889028e 0xd0450682951812 0x2cac23d8ca706ba) (w 0x106e22b805f04aa 0x28346368cb712c9 0xb4c49e828f0b8a 0xf741e8844b0886)) (q (w 0x2a3c299841b07b6 0x302c5148a6d0f7a 0x209412a8c8b1506 0x146c28b84db09ba) (w 0x30743b08597094a 0x321422b803f0cd2 0x319c14a441b80be 0x19bc38a87c505ca))))) (q (q (q (q (w 0x10bc28b8b2b0c42 0x13744128771103a 0x115c3b08597094a 0x95460e805f190a) (w 0xb9620d8669007e 0xb945478c75181d 0x331449e85c50436 0x209423d8255103a)) (q (w 0x17c22b84a509ba 0x165c6428a830836 0xfc3348c1d0ec2 0xbfc18386e885cb) (w 0xd0400d829504d2 0x329c1b1835d068a 0x1d44172426984aa 0x143c20d842f04d2))) (q (q (w 0x129426e84d10a2e 0x2cac64287610b2e 0x1dc460e803f04aa 0x17c33486710c42) (w 0x158201fc82508ae 0xdb421f426981ea 0xdb63ac8a8485cb 0x192220dc6090c71)) (q (w 0x1376325844389ee 0x1ec4337c75315d9 0x1d82338c03f156e 0x84c58e46e98b2a) (w 0x1f9451089510212 0x2a9c54a89e30516 0x1ba44948c250b0e 0x115c23d86711406)))) (q (q (q (w 0x28f4570866900be 0x19c601f8ab70f7e 0x19c465f86e91251 0x19a455b87bf147a) (w 0x1d445424671807e 0x1f9664984408f2b 0x1ea43cf87951569 0x1e3a338c03f0ce2)) (q (w 0xdfa40ec5f907fe 0xc2405f482582a6 0x126c248859a9113 0x296c13487449657) (w 0x9a636584e10d92 0x1e2a52dc1091269 0x23243954bdb8dda 0x303e45c88ce9813))) (q (q (w 0x10aa3c9cc210f25 0x19da60ec2c3058e 0x319e34b8c258c76 0x31b6005800902d9) (w 0x328a642c70505a5 0x15ea645c34119d6 0x15fa653c55b0c02 0x298a65bc1610aba)) (q (w 0xf841694cbf82c2 0x1d5451743d387a6 0x330e357876087c3 0x2d7c2b64cc78b22) (w 0x9cc1ad4ccd8cc6 0x5ea66fc2c70686 0xe02671c4b519f2 0x298a675c05d00be))))))))) (q (q (q (q (q (q (q (q (w 0xd7465180e9006a 0x14643884cef8682 0x1bdc37c8ba899e3 0x33e631d867499e7) (w 0x164467dc6a30ec1 0x33fe45c88a899fb 0x2f5c1bf8307052d 0x9dc32e4d018e86)) (q (w 0x3416028819a9a07 0x4840ce802b06bd 0x303e60788929a0f 0x1932684c8710ad1) (w 0x22b444a4d0b86b2 0x22b60ad8bf4912b 0x95417f8157052d 0x3032686c37d06fe))) (q (q (w 0xa40cb4c0d810a 0x1a5c3b04d0f8336 0x344e08f83629a23 0xdf2429ccff10a5) (w 0x6ac1da4cff851e 0x345e610856a9a2b 0x3466014802b06c5 0x74268dc6eb0ce5)) (q (w 0x1d2c5494d1d8356 0x16c14a4d1f8e8e 0x66a690c30706f6 0x1bb45444d238b12) (w 0x11fc53d4d25951e 0xc045df4d279542 0x34a60298676977f 0x1924695c74106b5)))) (q (q (q (w 0x34be29b84b69a5b 0x1a698c74106bd 0xa4c1c047db8fb6 0x34d623f86629a67) (w 0x2f2a69bc3a30855 0xb2c1f64bcb8842 0x34ee137835e9a73 0xe0269ec30b06f9)) (q (w 0x34fe1a08afd060e 0x10f46a0cb8f0f21 0x214c25a4d438dda 0x214e29b86ed0e56) (w 0x34de57e8d3f1a6d 0xd7a6a2c4990995 0xffc6a141e383c6 0xfbc1c14d478bf2))) (q (q (w 0x352e1d487449a93 0x10f2420c8431081 0xfbc1be4d4d87fe 0x35465e58afc9a9f) (w 0x20726a9c47f0cc1 0x34da6aac5f91a2e 0xd041ae8d3f1826 0x356605b85209aaf)) (q (w 0x3336376847f1999 0x356e028805701b1 0x4926aec0ef0e89 0xdf26afc0110012) (w 0x303c3c84d6180b6 0x11fc37686631ac7 0x224e45c88929acb 0x346a45cc3651159))))) (q (q (q (q (w 0x18ec3394d1b88f6 0x233c2fc8c3e9acf 0x2036421880c987f 0x2d8a6b4c153032d) (w 0x35b61a08d6b82a6 0x5c61a0834502e1 0x35be01882e704e5 0x2222583c033160d)) (q (w 0x954690488980ae 0x35be1298d6e9a43 0x1dba1a6c2570699 0x1b1c389476f8d96) (w 0x1c2e363870a8e27 0x1c3a254c4570951 0x1b1c386470f8d8e 0x128e22b84a28e1b))) (q (q (w 0x18f2253c457094d 0x115c252463d88b6 0x158622c8560894b 0x11d223cc45508f1) (w 0x115423b447588aa 0x2cd62c28b3488ef 0xa6214ac2550529 0x95414b429984aa)) (q (w 0x1c463638710852f 0x1b9a372c6c50dc9 0x94c13946e78d8a 0x9c6129827084e7) (w 0x2f8213ac25304e9 0x115464f4be18d8e 0x3de1d880f6993f 0x33c21d8c253177d)))) (q (q (q (w 0x47c5854bbf8d8e 0x1b5e36086d69617 0xa0213fc25104fd 0x1144236428184a2) (w 0x11ae228846a88db 0x1232244c4530911 0x114c245448d88a6 0x1bee36186fa8917)) (q (w 0x2fe25efc07d17bd 0x1a0c6a94bf99382 0x354e2c5876099e3 0x30e22acc3890ab1) (w 0xb3c66f4c398d8a 0x2c661c48b1899bf 0x359267ac38b19e9 0x1a1c6664d658d0e))) (q (q (w 0x33ce3618cf2999b 0x304a181c3031605 0x1a1c4294b039a7e 0x2c8600a8b2090a7) (w 0x1a3ebc7d7000d 0x1f5400347cf8f9e 0x1f5640b82c0800f 0xe82160c81b0581)) (q (w 0x216c26743a1905e 0x206e42e84ce902f 0x133a417c861099d 0x2194267485b90c6) (w 0x202e465880a899f 0x1ffa1d0c8c70741 0x210c40447ff9116 0x205e46088169013)))))) (q (q (q (q (q (w 0x1f523e7c8c30f9d 0x230c40d47d59186 0x204645988109037 0x226a421c8b31091) (w 0x228c45048499166 0x1e451800690bb 0x20ba160c8a30581 0x21fc3f7482f9146)) (q (w 0x1fc643f87f08fdf 0x211a402c87f1009 0x21fc425484790fe 0x218643f88789097) (w 0x216a3ebc87f0fad 0x20d43f9485b90fe 0x201e41a88068fe7 0x6a40ac8351029))) (q (q (w 0x116400d44d989b2 0x115622a801a88b3 0x6a41ac98d0035 0x113c00d486394b2) (w 0x115e22b801a889f 0x6a22dc45b0035 0x137c00d44d389a6 0x21964e5801a89bf)) (q (w 0x6a43cca510035 0x291400d487f9482 0x226e512801a9117 0x6a450ca670035) (w 0x297c00d48a394d6 0x2306524801a9167 0x6a461ca090035 0x244400d48c794aa)))) (q (q (q (w 0x2446526801a9197 0x6a4c6c9eb0035 0x24e400d48e991d2 0x6600c84e28037) (w 0x138a49cc99109c5 0x54271400f801e 0x138e4d88938802b 0x3da31ec2590c79)) (q (w 0x93c41a40f784ae 0x218e4d78862906b 0x116a227c98f089d 0x25f4432445b84b2) (w 0x21e64d2887890cb 0x222a43fc99510fd 0x262444d488b9332 0x22864de88a09137))) (q (q (w 0x22ca451c9c11145 0x267446048b3936a 0x230e4c288c29183 0x232a463c9a9118d) (w 0x268448848cb920a 0x24e64c0898c9223 0x6a46fc8df11d1 0x32741c1401b925e)) (q (w 0x24be1078b8291d3 0x1f72181c0110605 0x2459047dd8d62 0x78c0158272930b) (w 0x64531498d86be 0x264656c800f002a 0x26c60ab814d08a9 0x272e0ab814d14c5))))) (q (q (q (q (w 0xdc24f5c3f91651 0x289646a8a09905a 0x19241a186dd07d9 0x994698836306be) (w 0xc0419e4a418d5a 0x9941a2835e948b 0x29365e5837e9493 0x2a1a528cbd10875)) (q (w 0x29663a58a558e92 0x297e4f6847f13ed 0x299e4fe86ed13ed 0x29ae1a0826306bd) (w 0x2c864b5868f12c5 0x1a3e543868f14d9 0x2e0e543868b151d 0x304e5eb828908b1))) (q (q (w 0x32763a387491585 0x35c60ab814d10c9 0x23ae53d831f11d5 0x35ce37e828b0ce9) (w 0x35d60b48d5b0701 0x25d26bbc22118dd 0xd41ad4d798c32 0x337e66f83431af7)) (q (w 0x158a6bec533096d 0x4240c180a5814a 0x32cc25b4d7f8b7e 0xd0c66f835c9967) (w 0xcc419382d299bf 0x360e09887d09b03 0x133a6c2c5e10f1d 0x222a6c3c5290a5e)))) (q (q (q (w 0x1b443924d898236 0x18b45ce872c9b17 0x178e2f18626973b 0x31526c6c3431a29) (w 0x31563b286110ab6 0xd142ae815f01f5 0x1b5a6c7c11b0352 0x133a44ec85b113a)) (q (w 0x2d443134d918bd6 0x16d42f08d851b27 0x365e09883709b2b 0xd040b3841106fd) (w 0x366e2f086269b33 0x16d42f14d9d8b6a 0x404097817c8bc7 0xf3c1608832825f))) (q (q (w 0x1e00387f48583 0x9ca3fac5b91b35 0x17bc3c8483385be 0x18444c84d9b880e) (w 0x3fc3eb4d9f8c2e 0x368e376865a9b43 0x3c00a80191135 0x369e36687249b4b)) (q (w 0x36a605880a101b1 0x1e3a6d5c52f0c59 0x4ec6c14dad8806 0x2e160b28b849b07) (w 0x1e3a6d7cb2d0fed 0x2bdc5494db1965a 0x36d630b85809b67 0x36de0af816514c5))))))) (q (q (q (q (q (q (w 0x1e3265fc169197d 0x1e3217cc2f505f2 0x205c4334db98d86 0xc2c61d453b8a76) (w 0x228240bc2550d8e 0x452433c16902c2 0x1243304007800e 0x45608681828093)) (q (w 0x36ee284850d0cb5 0x36f61ef83dd129d 0x1226dfc3df1775 0x200445f4049808e) (w 0x2bb430c89769b83 0x371661d83609b87 0x328a6e3c52510bd 0x3fc2e34dc987be))) (q (q (w 0x20bc3e888770202 0x1b0c3c54dcb90be 0x373e6e0875c9b9b 0x25da6e8c4950ce5) (w 0xe422a4dd38846 0x6400a88789bab 0x94c6ea4dd7801e 0x11045e8875c9bab)) (q (w 0x37660b3838497a3 0x36926edc5dd0b01 0x6422b4da5946a 0x1c0414786749bbb) (w 0x3c00a88c09bbf 0x1e726f0ca9f0032 0x20ec21d4de38e72 0x32340c14de58ff6)))) (q (q (q (w 0x379e5968790991b 0x26426f4cd41087d 0x1e126f5c5d50b9a 0x2c441b84ded8ece) (w 0x1ff467b84b69bdf 0x37ce23d85809be3 0x30c45804df5825a 0x364c3c74b0190d6)) (q (w 0x25dc2f78aec9b27 0x328c64582729bef 0x37ee38086789bf3 0x15f42bd805d02d5) (w 0x34dc60e8df89bfb 0x178442d4d3795fa 0x2c4c1ba4dff8bd6 0x217a700c1811627))) (q (q (w 0x17fa701c5eb0bc2 0x379c44045ff8b4a 0x2a5430c89649c0b 0x38260b38b629c0f) (w 0x189a298c5310c59 0x94c1ad4e0b8b8a 0x2be43154e0d84ae 0x1cfc33b4e0f8306)) (q (w 0x125c6ee4e118b06 0xca406f4ddd891e 0x384e6f788368653 0x385624786170af5) (w 0x132270bc34306c1 0x37ba70ccbbd08f2 0xc2c14a4def87f6 0x2daa70dc6770ce6))))) (q (q (q (q (w 0x153c2654b6b8ff6 0x1b2431e454f80ee 0x132c01684c28c7b 0x37bc41b843e9c3b) (w 0x2fd46804e1f87f6 0x4922bbc3650aee 0x38866218ca307ce 0x10fa6bdcd7b06b9)) (q (w 0x157422c4e2397ca 0x189c5a8878a9c4b 0x389e20f8cfe96a3 0x362714cd3f1875) (w 0xffc6f44e2b8162 0x4dc4b34e2d8bde 0x38c628987109c5f 0x149425885090c55))) (q (q (w 0x2c404f88c69c67 0x89c6c780e101c6 0xfe46bc879c9c6b 0xfe41b84d7987de) (w 0x19c2464e37826e 0x18aa71cc4b70962 0x12c2444dbb9b76 0x38ee03182ae8913)) (q (w 0x38f61fb827b06dd 0x360c71fc27d06e5 0x39065ee88190fae 0x36ec28285010cb5) (w 0x390e210837c9b77 0x114c22884b1147d 0x38401380de9c8b 0x17b62f6862a9c8f)))) (q (q (q (w 0x15ea724c28306f9 0x1a846b94e4b8c1e 0x32ee09b8cba9ae7 0x1e1c33986710ce9) (w 0x199c28c84a68ce3 0x145c2bc84a48ccf 0x13542ec457980ba 0x2ddc45e45d98bb6)) (q (w 0x87c29a862a8bb7 0x38401380ac9c9b 0x1d2c4e74e4f81be 0x2c8e10d8b229ca3) (w 0xd72729c12d0705 0x33944e74e55823e 0x10a4165842c9caf 0x10b63a489d48853))) (q (q (w 0x21604281210339 0x277a72cc74713c1 0x2cb458f4e5b9ca2 0x397e3d889e09cbb) (w 0x1ec4730c74b13bd 0xd041c04e63939e 0x399e66e89ce9ccb 0x1c92734c74d13bd)) (q (w 0x1d444f04e6b9156 0x398e4e78e631cdb 0x2784737c751139d 0x214e23f88529ce3) (w 0x34a2739c053094d 0x1ecc4f04d2980a2 0x39de02883809ceb 0x1440cc4e798336)))))) (q (q (q (q (q (w 0x1e7c4f14e7b8702 0x2fa65f486269cfb 0x197273fc47f16e1 0x1e44740c8cf1126) (w 0x3a160ad857c9d07 0x672743c5db0c55 0x3a2e08e8e8980fe 0x2bca746c07310c9)) (q (w 0x35344f14e8f961a 0x1ebc4ee879f063e 0x56c5eb857e9a9b 0x15ac1b4878e9d23) (w 0x273a1b4cb0d165a 0xd145854e938eb2 0x65c0278d1910ca 0x47c11c8bed07ba))) (q (q (w 0x17742f48bb29617 0x2fb63aa89ce9767 0x35c274ac5bd13c1 0x39b26b8c3411a76) (w 0x1fa274bc9cf07ce 0x14cc74cc5e908fe 0x27744ab89d11d37 0x1aa40a88159139a)) (q (w 0xd143b088650d5e 0x3a5c1b1835d04de 0x4b458589c70446 0x277c08f8d1113ae) (w 0x398c4e98d7115e2 0x270c58589c7023e 0x2dea74bce671d26 0x24c1db80531bb6)))) (q (q (q (w 0x30ba049cd3b06ba 0x1d0c5d9857f08f6 0x24e4e680630126 0x24c4e881471d31) (w 0x2f2a049c9cd07f2 0x2bf46218d5704d6 0x14cc18f8093138a 0x1abc35489cd13ba)) (q (w 0x34444eb87610cfa 0x88c060897d13b6 0x255c0cc8b0b138e 0x398408f8197044a) (w 0x273c73189d31d2e 0x24e74989c31cce 0x17a41f38e9517d1 0x255c4e8835d041e))) (q (q (w 0x21940a5814f068a 0x674096804f00fe 0x24c4708237032e 0x274c08f8b0b138e) (w 0x273c74989c31cc6 0x9f418e8c348127 0xedc1bb843d04f6 0x219400e826f06c6)) (q (w 0x6840cf814f02b2 0x25ec2b581dd13a2 0xfe409689d91392 0x39b2060cd71138a) (w 0x3042f789e30f3e 0x2104416880d161a 0x14cc316888d1102 0x1abc35489cd13ba))))) (q (q (q (q (w 0x86c4e785bf0ec2 0x2742060cd1113ae 0x2c2e2f48bb30aba 0x15fc2be8517094d) (w 0x39fc4e84b7b8aba 0x27344328b0b16f6 0x664045807300fe 0x86c4e785bf0182)) (q (w 0x2192060cd1113ae 0x6740a5815100fe 0x3044ab822d032e 0x2c2e0a8819a8183) (w 0x39f25d9c073045a 0x30d63a889e1125e 0x35c6377847d0cb5 0x27344ee85331869))) (q (q (w 0x255c3b086af0d52 0x48408c88651766 0x24ba060c9cf0182 0x1bb43c84c358a66) (w 0x39fe1ff85ef1bb7 0x24c447080c119b9 0x274c74989c30126 0x2192060c9cf1cc6)) (q (w 0x33243164e958232 0x14e43768e978e56 0x19f44ee89e3063e 0x275c3b087af0f3e) (w 0x1d544f089d51a22 0x86c4e785bf0ea2 0x24c4988e6313a6 0x24e4e78e610182)))) (q (q (q (w 0x277c060ce6f1ce9 0x24c4e38e759ca2 0x2fee29c8bfa8127 0x9ce01c864304e5) (w 0x190e0cb804f0339 0x11aa74ccd310c95 0x255a235c7cb108a 0x27445b685e91ada)) (q (w 0x3a763708784908b 0x3a7e04985971cb5 0x1922750c3df1cb1 0x2202751c6dd04d6) (w 0x8145f4436986d2 0x3a9e1ae8ce49d4b 0x219274acc8b1d29 0x3392754c117023a))) (q (q (w 0x1fc4704e959d2a 0x3aae0ff82230326 0x275c1498e951d4d 0xe041f782771aca) (w 0x278c4e78b6d06fe 0x2774049858f13a2 0x398c4e98e9f139a 0x2c341078b549acb)) (q (w 0x4b40a9856b12ae 0x3a9e1a08ce49d2b 0x3ab6339803f0ce9 0x271c74a8ea71ac9) (w 0x1e7c4e78b6d1cea 0x14cc049858f13a2 0x273472d87af13ba 0x359673189d31d3e)))))))) (q (q (q (q (q (q (q (w 0x47c7558e8d0325 0x86c111893111c2 0x346c4eb4e8d83fe 0x2cb457985690f22) (w 0x3a343158881161a 0x346e1fd8741068a 0x46474683690c55 0x398c4e98d1b06ba)) (q (w 0xe1c4e18e9f139a 0x275a68dce75138e 0x9dc37586ed0cea 0x20b446983770f22) (w 0xd7443a8c710e82 0x346c09681870ad6 0x24c1c383fb1386 0x27342998e75138e))) (q (q (w 0x346e73189d31d3e 0x1e4e57986ed0f25 0x1e4c586843516a9 0x2712746c53315e6) (w 0x2db44ee8d1b1aca 0x1d7c3d789d113c6 0x274c72d858f0f3e 0x18aa68dc0931cc6)) (q (w 0x27126b2c20f0bd2 0x15b4330884506d6 0x275c23f868715e6 0x223c3aa89d50c76) (w 0x86c3168881161a 0x270c1f389310b7e 0x271c2b28d1b0eb2 0x3a7c4e685331cea)))) (q (q (q (w 0x2db2422ce6313a6 0x311a753c5650f3e 0xc2c33b89e308f6 0x275c34b8ead0e0a) (w 0x22045868ea715e6 0x86c4e1862d1876 0x25f44ed85bf0eb2 0x1a5c1878eac9d57)) (q (w 0x3a3474a89d711d2 0x14cc73a89c713b6 0x398c4e98e9f139a 0x3a9c1c389c51cfa) (w 0xf9c1ec83e91386 0x25f44ed8eab1262 0x159404985991a36 0x27342998e75138e))) (q (q (w 0x211473189d31d3e 0x11fc63a484599ba 0x166442289709d1b 0x159474f80931cc6) (w 0x56c7144845939e 0x277c1c98af11386 0x346c42289d10b1e 0x271c049897d13b6)) (q (w 0x18ec32440939cea 0x273c0498e6c908b 0x1a5c31d86468127 0x2d417f80d895e3) (w 0x38a63c789e29a37 0x238269ec30f1a79 0x10f412380c501b2 0xfbc20f830d0602))))) (q (q (q (q (w 0x31604b8063085e 0x238274ac58b1399 0x255c12380d91a9a 0xbfc2b589d102ce) (w 0x316062837d0612 0x5ec0e28063012e 0x21044008809161a 0x424313888d1102)) (q (w 0x2fdc49882210c42 0x30ec69f812d076e 0x27844ed834106ba 0x10bc644897d1cde) (w 0xe444e1839713be 0x25e4e78093120e 0x24c404b85bf139d 0x270c2178c8917ee))) (q (q (w 0x278404989070722 0x3140e24d4d9cde 0x20044048b0d02f6 0x4b444688811082) (w 0x30ec2df8d3f0c4e 0xa40178931076e 0x25f44ed8c7d1916 0xe5c4ef82210c42)) (q (w 0x27842178c890682 0x35344e780fd1cde 0x24c48383911386 0x2cb43cf8e28805f) (w 0xfbc2df86271102 0x3a408d8afd1262 0x35344e7802f10ca 0x270c2178c890442)))) (q (q (q (w 0x241c1cb89df0722 0xbe73789e10126 0x38a2062c29318cd 0x276c57e8d5107de) (w 0x189c4408b2d12fa 0x5a42b589d09a9b 0x2c341358d4d025a 0x88466e86271102)) (q (w 0x27842178c891c42 0xbc00880091cde 0x24c48383911386 0xd046b08afc9a9b) (w 0x19fc7408b1e9ac3 0x9dc14989d70dda 0x277460e81630702 0x37e43cf89e30f5e))) (q (q (w 0xfbc1a0842f13aa 0x131c4e64df99ac2 0x2ddc31585230a66 0x19144ee8e7f11a6) (w 0x1e144ab86410db2 0xb4c02883af0832 0xd046758d3f0702 0x25f41358bcb13c6)) (q (w 0x39fc4b8464193b6 0x255c2b58c7111a6 0x4b40b4816313a2 0x2f2c4eb89e30c82) (w 0x16cc6fc826b018a 0x25f44ed83591a9a 0x35841a08ceb0442 0x32241c889c31c42)))))) (q (q (q (q (q (w 0x277c73789e1085e 0x240498907072e 0x25a017c02f0022 0x32240178bf7196a) (w 0x241c1c889c3085e 0x273c73789e10126 0x3a402d8864805f 0xd0404bc37f06fa)) (q (w 0xb4c135842c8c83 0x35ec320840f0816 0x25f44ed8dbf1b92 0x27141a0802f138e) (w 0x241c1ca89c3071e 0x3a844ef8e590126 0x241c4ef83951386 0x10b601789c70126))) (q (q (w 0x190634b863b1d59 0xbc4e387b30859 0x39aa017ce6f13c2 0x1c92216c8870d9a) (w 0x1abc6a948c99192 0x35363cf8e70996b 0x271c1cb8dbf93be 0x33ea6fcc093120e)) (q (w 0x9ac66e4cfb8b16 0x4941f18e219946 0x24c0088009139e 0x322c61d8e6c9c53) (w 0xfc2c180ef10ca 0xb4c7148297139e 0x34fc57e83810832 0x17bc4ab81671aae)))) (q (q (q (w 0xd046fc89e316da 0xe441cb89c313be 0x25f44ed89c71912 0xbc2ee8093120e) (w 0x8cc6c0844c807f 0xfc3d98e6c8467 0x10043c64b6d939e 0x278c2f789569bf3)) (q (w 0xfa208c4130822 0x277c1ca89c31d42 0x104e049890716da 0xd046bd80971775) (w 0x270c4e284110826 0x2db44ef8395071e 0x24c483802f007e 0xfe0368852805f))) (q (q (w 0x15b204bc06d1a5d 0x11fc2b64395961a 0xbc3df89d28823 0x2f6a209c9cf1cc2) (w 0x303c3c648539842 0x34be1f18cae96db 0xbc4e987b11ce1 0x104c4e3839713be)) (q (w 0x34ea017c093120e 0x11942b140938246 0x16dc2ef8be88827 0x3966128836e9c53) (w 0x1d12735c13f0ad9 0x1d645214e9f8c76 0x35fe10a8d7e9d43 0x16fc052c0a502f9))))) (q (q (q (q (w 0x2992753c109042a 0x1d445214eab8ea2 0x18b2758ca651d5f 0x1a942534eb3842a) (w 0x41c0be4eb58d72 0xe2c110817c9d6f 0x3aee3a78a4e9d73 0x10fa750cea113d1)) (q (w 0x3afe1fc8ebd8716 0x3b0608485bf0ac5 0x3b0e2f383fb164d 0x1ecc3cf8a2314d2) (w 0x2722762c4531cd6 0x12c42998a5d0d6a 0x33dc22884530cfa 0x3b2637586409d8f))) (q (q (w 0x294c6688791149e 0x3b2e3c98cf711a6 0x21d2591c5e71645 0x17a47524a099412) (w 0x1d2c5214ea5828e 0x19ca767ca611d9b 0xd8a768c7030922 0x23c0cc4ed384ca)) (q (w 0x22d45868e6a9dab 0x3f458a8eb89daf 0x3b665d189c8962b 0x3b6e2be85170afd) (w 0x3b7611083f91b25 0x290a5b3cb671d81 0x293a76fca4f0eaa 0x42458e4ee18eaa)))) (q (q (q (w 0x2e062c38b809dc7 0x3b9611680890325 0x3b9e41c8b651d81 0x189a709ce130875) (w 0x3aec5324ee9841e 0x3bae1fd8b1e9d77 0x2722776c67d0ec1 0x1742be4eef8d62)) (q (w 0x13dc3724ef18af6 0x11442298cb89de7 0x3bd624e85809973 0x83c21f4ef782ca) (w 0x358c32d4ef987f2 0x288c53486ed07f6 0x1ebc3d9879f14ba 0x5942c14d6388a6))) (q (q (w 0x3bf63d78a649df7 0x192a77fc6d90c91 0x3c0e62d8f0188ea 0x3422782c05b0afd) (w 0x114c3518a3f1d8e 0x29a43cf8eb09a13 0x3c1e0a881fa9d8f 0x2e8a784c5e717b5)) (q (w 0x1e41594f0b8b2e 0x3c3e10f8c909e1b 0x1132788c74b14c1 0x22d43ae4f13881a) (w 0x3c5e109843a9e2b 0x3c662a2846f0989 0xfe478dc2070875 0x2cd45e980149e3b))))))) (q (q (q (q (q (q (w 0x2f4e0ac8ef4966b 0x56424b8f191669 0xbbc3734b3580f6 0x3c6631d864a9deb) (w 0x1caa78fc3fb06e1 0x1b9a790c31f0a6e 0x1a943b04f2385da 0x225c42b8e449e4b)) (q (w 0x3ac2793c6870cb6 0x3ac67668a610f62 0x294c37586411d75 0x31c44698f090f16) (w 0x292c2f384530ad2 0x1ecc3d58a691d62 0x31c42998eca9d77 0x15a451f8a4310e2))) (q (q (w 0x3b2e2f384530b2e 0x19f46848d6314a5 0x3b144878ecb0ec2 0x1e1c2f383fb0f8a) (w 0x281c38a8eb11496 0x34267638ebb1446 0x2bcc3438b0f1c89 0x7da6b1ca3f0a66)) (q (w 0x15745bf4ebb87de 0x291c2c58ed896ff 0x1bb47934d099a12 0x1e32762ca3f08a6) (w 0x281e5038ec787f6 0x281c37586411dbd 0x288c722884f165a 0x14cc7628a530f66)))) (q (q (q (w 0x1e7c5348d09147e 0x3ac45258eaf14ca 0x1e0401b8362940f 0x192c3248c5b08ea) (w 0x2d4c3c84a2384ca 0x18ec5118ea09c8b 0x19f434689c9149e 0x14cc7628a53140e)) (q (w 0x1e7c5348d09147e 0x3ac45258eaf14ca 0x293e0968370940f 0x290c684c7511df9) (w 0x290c7888a0714ba 0x3a8610d843a940f 0x160403d85110989 0xa341584eaf82b2))) (q (q (w 0x3b662ad857c9d63 0xac277ec1191491 0x1ec0cd4f098516 0x2982794c1571e4f) (w 0x358a795cecd0ec2 0x1e7c5258a690bce 0x55c73d4f2d8f62 0x3cbe42084409cf7)) (q (w 0x3caa796cf2d1d55 0x1a6c4e44eef9dde 0x3cc67778ece9e57 0x272431d82670c95) (w 0x32e46b1867d14a6 0x17a453287af14ba 0x292c51f8a430ea2 0x3b3453085950b2e))))) (q (q (q (q (w 0x114c2b6887119ee 0x56c5238f31025a 0x257c0ab814d089e 0x23a2799ca0702a6) (w 0x281c52b898f1796 0x3cd4130864a9e6b 0x3cac4e4863b1e66 0x29741f78eca9e57)) (q (w 0x3ab4174872f11d2 0x2bc43258a4b148e 0x295c2ca858f0d2e 0x18ec5038f331e62) (w 0x3b2e7678f2b14d2 0x3b3e3438d0914b9 0x223c5b082770cc1 0x17a44278a6912be))) (q (q (w 0x29746b18cb90bce 0x28fc5218ecf1a12 0x163c2cb8a4b148e 0x294c7668a610b2a) (w 0x114c7988f331d96 0x257e5218ee1140e 0xe02530c74306fd 0xdc0cc4d098516)) (q (w 0x14c7484d63805a 0x135430f4e9180a2 0x1aa47968a5c9d97 0x11dc688876114a6) (w 0x3b36521895f1ac6 0x32e453287af14b9 0x1e7c5324cb98ea2 0x114c6238a690ea2)))) (q (q (q (w 0x32c47664ee19486 0x114c7708a4b0b2a 0x32e665c8a429963 0x32e452587b11d55) (w 0x290c658887119ee 0x3bbc23b4cb1947e 0x291c0ad858f1ac6 0x32c6503895f1962)) (q (w 0x3b7c65cc5971985 0x358e7768cb19962 0xb4755cf091391 0x257c5038477193e) (w 0x28fc7678a530cfa 0x290c6588d630b2e 0xb401c8eaa88ef 0xb4a64fc67d140e))) (q (q (w 0xe041c18347061e 0x295c4c7828b04c2 0x13dc32489c9140e 0x18ec64f89b108ea) (w 0x3b3c52984770c82 0x16542cb8a4b147e 0x263c658867d1ac6 0x11de521895f140e)) (q (w 0x3c424afc08f0335 0x310a23bca4308ee 0x21c15849b184ca 0x222a52bc6a71497) (w 0x2a3400a800f0032 0x32c620e8d8c993f 0x358e08c81211115 0x16042be84a11c49)))))) (q (q (q (q (w 0x12840588b8c9b1b 0x38963548b2e971b 0xd6a755c3050e21 0x2e52766c2650686) (w 0xc941594b958642 0x16942674ecf850e 0x1bf433c4edf89da 0x10042028ba89dc3)) (q (w 0x3bbe01c8270880b 0x2dca788c3e7126d 0x15046ac4f2b8c76 0x35c63438d709ab3) (w 0x3cb6111820f11b5 0x3cc61c883871215 0x37b260dc2211835 0x232a799c2d307b2))) (q (q (w 0x248400780150032 0x30ec74e82d29e6b 0x6ca79bc41f0832 0x151400a4f39875a) (w 0x342c3c24f3b8a7a 0x2b2a685c73f0e76 0xdc279ec6890d22 0xb4a79fcb11027e)) (q (w 0x9c1554f418746 0xa41554f438062 0x156c7254f45806a 0x3ce679c81f49c97) (w 0x83629a820d0c55 0x1c3a795c69b1e55 0x15aa7a3c3110a3e 0x1d444dd4f498bce)))) (q (q (w 0x3d363d989869e97 0x179c3a88b891376 0x3d2a7a7c82d11aa 0x3d2e7a789bf0f3e) (w 0x65c68781171069 0x52c74588349e9f 0x15aa745cbb31e9e 0x2ca40a3882b18e2)) (w 0x1653 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1703885830509216145507382959587332),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,1376313),(31,314470925933311835585707712529),(36,1612345848115683335),(66,7969898762884168753285),(73,1031423832416821381),(74,6715317457704702353462),(75,99136086640974748669124625),(82,227806659411186194648897077268),(84,756683907134595081),(94,1265564827779727392),(96,16711688360),(98,9187519006128649724039),(100,100067638419510),(101,6715326459403781218327),(102,16912121909),(123,100067639189659),(138,84627943571735745849786373),(151,84627943571735746252578835),(184,7896021713497137275014),(215,9224371956933029240979),(218,544759509646406076895413289100),(234,7564052382712138514580),(241,99517749108884),(262,12986944728737324982289),(281,579414276066963901515499298961),(308,129206979018903),(312,810742502202318980),(313,1049447026616762533),(314,1026919682631049348),(319,1324087980348203014),(320,1324114368627269638),(330,819750800968704134),(331,1035923583082487942),(332,1035927981531652230),(352,2515281252579394438835855339831324),(370,160950945523586523114898718742),(380,210015244132399),(385,4564081965550534640428572447301767),(404,72845455265533976401526924),(415,1860017436120891414),(422,837769598330101906),(436,13023973324874504937527),(438,15033172021),(458,227054990180374),(464,1878035133500973082),(466,12138209819673881640968),(472,1053947328648847525),(473,124258908332187),(485,194072325898302),(489,8633945525139679756445),(492,9335106447525364908189),(496,125357211164736),(514,21103644591356310488466181658901839906),(518,8633945526239057166495),(520,1540287703248609302),(521,12544240884268099248148),(525,68010194893611054251901087),(532,1144019871287656606),(534,13024468731280420044880),(545,8560320698774472663204),(551,80273342496835),(554,887298196832829572),(555,896305396087570564),(556,950348591616016516),(557,124804368744580),(565,2028429149014349121198275170451460),(566,11953940565911115702276),(570,112163609419908),(571,1253443),(572,125358017388676),(580,12027664488512367419431),(581,12027736546106405347334),(582,12027736550504854511622),(593,1035945575865450695),(594,963883583378350214),(595,1035941177416278150),(596,1035945575865442438),(598,84627500849877976820645893),(615,15053020595190753755202),(617,923326993851793540),(620,932334193106534532),(622,1044961022799618212),(623,986377388634980484),(625,119860593524899),(664,12986944727638081798161),(669,2271892346101135253292025345753104),(679,72846340893919642727358599),(684,38386530966984125631946777),(688,119861130453138),(699,69521167678161807717236870),(700,122608969900183),(725,1139534965237235890),(726,5152286701149998147341654684778638),(748,138553499295900),(749,3088737),(753,12986944727088862855199),(758,12986944721041146249247),(767,105785658223679725256687646),(782,10200981528),(798,15436906723),(800,1121527164602982497),(801,972865490711117959),(819,1076488417469587590),(823,139654889193525),(824,9408961004756541432034),(839,1026930674324283476),(875,13429788191944442740780),(882,1080994217999302828),(883,1135039063399170220),(884,136904768757913),(893,13503584176538181550126),(901,1144046262788341966),(902,1144046262788341934),(903,1080995317645164718),(904,1144046262788145326),(905,1144045712428351662),(948,1148548761561579679),(949,7969898756287098986644),(951,1144052860663316666),(956,240188175866946180767973277704),(957,1139547607002906709),(969,38387564200847579160322110),(970,15033409632),(997,14351864145614343290884),(998,84626873647068671813681157),(999,14499438098204019703812),(1000,14647012050793696116740),(1001,125356405981269),(1002,14499618255385133416482),(1003,14942159955973048942596),(1004,62870636653085369849487502),(1005,15089733908562725355524),(1006,623997044066210344282984095880),(1007,1878109352683544596),(1008,9335097462319832473764),(1009,810733700538114069),(1010,160950341060645181805954252820),(1011,11843318661460032880688),(1012,29319919505397767626555414),(1015,3318025),(1016,3318029),(1017,3350799),(1018,12987079838376621506589),(1021,3449113),(1023,3514649),(1024,3547417),(1026,3318043),(1027,3350811),(1028,3547421),(1029,3383583),(1030,3547423),(1032,3252519),(1034,3350823),(1035,1139542110049312935),(1036,14610298719827390726178),(1037,14499618272979467206722),(1038,1720444882482896927),(1039,15089914065743839068194),(1040,2531609),(1041,3547445),(1042,855784546461016217),(1043,3449143),(1046,3547447),(1047,14794766178158820032578),(1049,1026918033095172228),(1050,80273342496803),(1056,3547457),(1057,3252551),(1058,1062977070912282788),(1059,3318085),(1060,3252585),(1061,3318087),(1064,67102393593621030745907350),(1065,1544804498760589406),(1066,15237582597774584889369),(1067,3514697),(1069,14942340130748496445506),(1070,3285359),(1071,14610298737421724516418),(1072,3318109),(1073,80273342496875),(1074,92368775725188),(1075,9298127387684947132540),(1076,69824827285535),(1077,93696436745360301518741529),(1078,7969709596305985249416),(1079,16912449589),(1081,9297861642867715055701),(1084,1026900988382969956),(1087,900800198816596040),(1092,113260906135695),(1093,80273342496852),(1095,3383655),(1097,3449191),(1098,3481959),(1101,864771401797632064),(1102,2515288693821595319438654726225964),(1104,1134987379439861884),(1105,1143994578694602878),(1109,3481969),(1110,968374536138596406),(1113,1080944183911415920),(1115,3449209),(1116,118209782243481),(1120,963850593599782998),(1121,819735405523927094),(1122,3416445),(1123,1035908187637710950),(1124,14130714927699797540944),(1125,684627416702812184),(1135,657604719426961424),(1140,8634116662475879710870),(1141,8855337954475728445489),(1147,106389641590200916993515552),(1160,1008886589873487968),(1175,572010484359241759),(1180,810728206269186100),(1188,29319845709414273399390228),(1197,12885426229),(1199,7969898756287098986646),(1200,711649014467035166),(1208,139104932397168),(1218,38884340957047103400135936313234882695),(1222,8412530547011919970441),(1224,1117012568181407864),(1240,1031424932129874068),(1253,9150409303414520447096),(1269,11437373174605389684767),(1283,1491011),(1284,1544768760807088150),(1297,76473118411324069437153449),(1298,1724912745901907990),(1312,623994626029937016361509421204),(1314,8855301951524280041616),(1316,1031423831812767891),(1317,8560194566646207381637),(1318,77077654900915705845399702),(1319,1396198901773959223),(1320,13909137799641668452384),(1322,15301812308),(1323,8523301078498788278405),(1324,1867897),(1325,6715317451105014849557),(1327,8486403092793753395252),(1328,116011228913814),(1329,1116972980930379896),(1331,8855473082259450224692),(1333,824258248953725061),(1399,96716463916146683877253149),(1400,1121526065091354820),(1401,1540287703718486089),(1402,1540287703919812687),(1403,15301845076),(1404,2892057),(1405,99517413433477),(1406,104465887043734),(1407,846776247090651269),(1408,38386973693346594202837017),(1409,70728912771027388083650708),(1410,69823140833611887920095368),(1411,108313439240333),(1412,12618009843414641926169),(1413,7969714103204348756103),(1414,3383639),(1415,2810185),(1416,3383607),(1417,10367349423391681855510),(1418,368935450556524960226581094422),(1419,18740416487078581047050260),(1420,25691961310803128658108438),(1421,1071984270166614182),(1422,26296719373020321737285652),(1423,1720444884228038718),(1424,8412616104406569263134),(1425,106390158035979087915786269),(1426,154487692648470),(1427,188574767759422),(1428,3468379733113595944991),(1429,8523404687681248616600),(1430,3383679),(1431,136904768675993),(1432,139104931545141),(1433,17046683701),(1434,579425157690738635072842440839),(1435,1067421288924741716),(1436,139104931807296),(1437,136897519943744),(1438,8302007698110253547656),(1439,7969862721992052097160),(1440,977365239832674376),(1441,977347095474798616),(1442,977347096280104984),(1443,1121495271584038964),(1444,810716110701461556),(1445,62870046267194771252543621),(1446,2555846082063747991168796903096350),(1447,2892087),(1448,4685968444013859799072),(1449,1724931989905735712),(1450,1855536379099480096),(1451,111225640025578959729721392),(1452,1932097572764778528),(1453,1445708813008764960),(1454,69277555032128),(1455,2941271),(1456,1148518521434792086),(1457,1148518522240098454),(1458,3416405),(1459,13023838211936606199833),(1460,2892119),(1461,10367362937489166041120),(1462,197370860912702),(1463,227055460081734),(1464,3579091739247999762464),(1465,8560329705973257527465),(1466,8560329705974398525606),(1467,3514721),(1468,2892097),(1469,69521204589664901186871430),(1470,14130642861308592652320),(1471,8523368657784314970259),(1472,9187491976835109216406),(1473,1080989263015518292),(1474,8191327264457543114887),(1475,6863004042621361627236),(1476,1720444882952658999),(1477,11437526296993122934822),(1478,571993284148365625049220186247),(1479,3137857),(1480,2629943),(1481,864776896871931929),(1482,8633945523490613698722),(1483,8006697660043565269044),(1484,67101249760377172994998414),(1485,9335178522163913654413),(1486,500954135271504611083693451522241779335200),(1487,1139547608345198664),(1488,8560329678483520290951),(1489,136903694819497),(1490,125356539822133),(1491,1148555905367113890),(1492,2150158270771006118241827568320546),(1493,824256599686299783),(1494,103366241001619),(1495,7933005284632488460420),(1496,846776247359185044),(1497,972864940955279495),(1498,855784545856962695),(1499,59848580340445931772117127),(1500,689132662241525788),(1501,103366375415956),(1502,8560262140434176327816),(1503,1144046262788087982),(1504,3416373),(1505,977365239832690760),(1506,8781695141206178586793),(1507,1139510223473713300),(1508,855784546259771542),(1509,9408893424920318804130),(1510,725163659089313856),(1511,127554691555464),(1512,36573843258876829008003104),(1513,8191327264457945718919),(1514,8302007728899599098006),(1515,116010759012502),(1516,9335052421375286984858),(1517,1720444884228038750),(1518,14905446625006743552034),(1519,1040442026653720711),(1520,1144045712428294318),(1521,8560158544446727987336),(1522,1445725306958438462),(1523,227055460081686),(1524,3579091739247999451158),(1525,3579091736498750619670),(1526,1376357),(1527,968358042658701342),(1528,689133764974657566),(1529,689133764974641182),(1530,10939973686),(1531,1139511323186667668),(1532,9371635123209427206198),(1533,38387564173822129413996561),(1534,38385793119740826197737504),(1535,125357748363336),(1536,125357747929141),(1537,136904768561305),(1538,8707908162160278929492),(1539,11437553318590484504614),(1540,14130714927699528908848),(1541,136897654063168),(1542,7969898751339095335045),(1543,3137895),(1544,127005875298388),(1545,63777589254200074196631684),(1546,1017933926403367090),(1547,125354526547992),(1548,1121479878420987928),(1549,711652310518341665),(1550,1144019871287582878),(1551,3449175),(1552,3137879),(1553,210562785665094),(1554,1044962122512515238),(1555,96718751334929821528752159),(1556,96718751479049957943935007),(1557,3449161),(1558,279804977834523939713378205728),(1559,257520848090832965900962103304),(1560,3137847),(1561,4685896367175817945126),(1562,4685981954811332403231),(1563,623994323983129723818510745796),(1564,76171182140357687318487176),(1565,9335106447525834768546),(1566,15302197373),(1567,1724948482110308383),(1568,11437553318590417379366),(1569,100617461989524),(1570,125354527137816),(1571,1540300898059345990),(1572,138548666343448),(1573,12987016787982039982112),(1574,9187523506980571906200),(1575,5152281742740121736583994464714894),(1576,125354526810136),(1577,9335097462319832735940),(1578,1139531116677685405),(1579,8633891476446593253538),(1580,11806767423241975103520),(1581,9335097462319832735908),(1582,1855536379099578400),(1583,105565196558400),(1584,1139534964633067667),(1585,138550545711189),(1586,13023694084103609974816),(1587,1121523316177813670),(1588,819754092590473241),(1589,240188780772618394743259725856),(1590,963857191877664901),(1591,12987016787981905764384),(1592,3514711),(1593,1445708812874547232),(1594,4685909894469454970912),(1595,160950341060645181805954252808),(1596,210019539738718),(1597,8633900483645847994530),(1598,1139511323186667653),(1599,12080619604),(1600,26296719400042470800932886),(1601,4868332964281059952614886513688712),(1602,77077839598069161934553250),(1603,279803768798001336046537932822),(1604,864791195288018969),(1605,103366375415941),(1606,11843061914494528815112),(1607,12214837302),(1608,12987016787982039646225),(1609,11843061914494528831508),(1610,1585381974309830688),(1611,1017933926738911410),(1612,8412616116498780954676),(1613,53199193175658590463164552),(1614,16913301625),(1615,119860593524820),(1616,1531305793096949828),(1617,103366375415972),(1618,160950945523554989120541605908),(1619,1013430327178879174),(1620,70730683680981960566825122),(1621,11437553318590417256473),(1622,66497856896837421320347788),(1623,1031427681043259565),(1624,77078245219249011094184093),(1625,257520848017045989605989679112),(1626,136904567349449),(1627,972895730301067411),(1628,136904567234713),(1629,93694149349095161534341145),(1630,12080619572),(1631,9150553435095270719608),(1632,8633945525140149616802),(1633,136904567357641),(1634,8633927506343123763357),(1635,136904567431369),(1636,3023201),(1637,279807093712985204193264795680),(1638,38387564200843729929814038),(1639,138553766936661),(1640,99136086627470547662479430),(1641,1121521659997552740),(1642,140204443664496),(1643,136897654390896),(1644,139653278580821),(1645,70729023433484029572432017),(1646,15302197333),(1647,1026924081684324520),(1648,139650057355349),(1649,2109568691251538281200733216997384),(1650,12080971861),(1651,7379400237759766667285),(1652,8855139778500810186773),(1653,109413689344135),(1654,864791196093325337),(1655,74960337616136971368841336),(1656,13208332683068834390054),(1657,2576140873485644109582156943425570),(1658,38385793097218428873474073),(1659,3481929),(1660,1071984270167023782),(1661,136904701567177),(1662,136904701649097),(1663,1040435979809603759),(1664,69521019978091384634785926),(1665,1612380483202383975),(1666,7969745628951496278151),(1667,7969808689242353901701),(1668,1040432131183288470),(1669,626468994951359375908892221589),(1670,69520245214845787398537369),(1671,972865490711134341),(1672,136904701681880),(1673,846776246755106969),(1674,75564874335441879278280861),(1675,210562785665046),(1676,103366240837765),(1677,52896666541324006669254792),(1678,66497856896837421320347796),(1679,2064505),(1680,105014636109975),(1681,8302003195060381991048),(1682,1080990362929848404),(1683,8855401035659521876039),(1684,1044962122310688903),(1685,124807187701924),(1686,8707908163811157647524),(1687,1031424932129906845),(1688,124806717800596),(1689,1040432131183132807),(1690,108202919607636519171989542),(1691,628942455813065196065067876502),(1692,9298023808193663434908),(1693,1031423832416747653),(1694,131403921899695),(1695,100617462079638),(1696,1445725306757038142),(1697,2576145825245948775514051426254880),(1698,70126220906302428157116551),(1699,2576145825245690521095919175467039),(1700,100616455241791),(1701,1017928977191755954),(1702,17114800296),(1703,100617260679231),(1704,77077654900917355112841366),(1705,136904768676041),(1706,572004985794191382),(1707,628944269201794618008427217044),(1708,71939277553794800009076881),(1709,6494006103054195196039),(1710,1126024163603161235),(1711,85772108734599),(1712,104465887043719),(1713,815235655193903188),(1714,12986944724889504325663),(1715,1071984270167023814),(1716,7969817686545936883860),(1717,1148518522240098457),(1718,1148518522441425049),(1719,125355601207437),(1720,1612350795918467145),(1721,9408924972110828724393),(1722,532369531816794499237045960839),(1723,106389641527147772022104089),(1724,5172633493913001082869988163313719),(1725,103366241173637),(1726,99136086640987943144554504),(1727,29319587378422851043532808),(1728,8633945523490613641361),(1729,119988322814686348131360772),(1730,1720444883154198590),(1731,123314603042287727034376258),(1732,6678428501746964791380),(1733,111225344864159682825683021),(1734,69823657410009289765077124),(1735,968373436358566035),(1736,1010197459362789713817104908354),(1737,4685909895569302077472),(1738,4685909893919564873760),(1739,11437260579666835742739),(1740,968380035039142047),(1741,14093884489946423025695),(1742,12987079838376621940768),(1743,9150589481488032718968),(1744,1002751380351690879196421210116),(1745,13208440776058102145094),(1746,981897982156210240),(1747,13577871053491706593360),(1748,435807185773826451725500874887),(1749,12987016787981905797152),(1750,1720444882952609823),(1751,3137817),(1752,227057674731582),(1753,16913301588),(1754,7969961827575153287318),(1755,9150553421901131186296),(1756,210015244607550),(1757,108211847831768195266109472),(1758,869298644079050780),(1759,17114136696),(1760,3088665),(1761,9298163434072474353694),(1762,626468388717372965990725599380),(1763,980480551227314684194674253890),(1764,1139516820879220900),(1765,1382790497486574173689316830798016512346079236),(1766,210015244607582),(1767,154489504727096),(1768,8781695141208057897161),(1769,9408974489713611079710),(1770,108312969494662),(1771,8634103167071704154212),(1772,7932955736241568268447),(1773,14093884491596093440062),(1774,579421832775745762476176982148),(1775,8892375605650314944687),(1776,981902380337037398),(1777,1148548762098712766),(1778,10367362937489434542112),(1779,1860056472475123774),(1780,314470018906806646048475709472),(1781,9335169515514481582200),(1782,1139540462862303419),(1783,15237582597774652137494),(1784,10367538587771379154952),(1785,999917878961684551),(1786,999917878961037335),(1787,9372080983420290474079),(1788,1720444884026351671),(1789,8892375605648435830950),(1790,549710667370013839713662861458),(1791,122408425186410819356295234),(1792,153521491862174761383691993096),(1793,119688342092277903713206338),(1794,1589840494832894014),(1795,1004420922860011550),(1796,1148536114761842847),(1797,12987070831177568092189),(1798,12617949347),(1799,240188780329855988082560630792),(1800,70126220933327874010955926),(1801,19647332235249631732432918),(1802,7969961829225025052831),(1803,846779546430898324),(1804,70126110225834137407783044),(1805,70126220951332925597876358),(1806,8560262142083443769477),(1807,38385793101725877462630422),(1808,6936800029964013731925),(1809,314470925933212750347128668192),(1810,1121528813736091801),(1811,1040432131183337631),(1812,4612122917624860639254),(1813,53198639737299335484866695),(1814,314470019017487107191661133855),(1815,7895918079571503816727),(1816,1144046262788169902),(1817,871608923411475773052359835680),(1818,38219666111918883185151430578186289254),(1819,11437274090465717903385),(1820,54504960150234700186573878032471719961),(1821,8560081976655523119113),(1822,11437445232199427612719),(1823,11437445227251557908487),(1824,28317776302989068642133190450432394051868013248516),(1825,1148518522240229542),(1826,38387453493361538668937248),(1827,7674638256168252850309),(1828,855784546461147305),(1829,1148538315999994054),(1830,12986944728737324933137),(1831,515044718053547161499015979150),(1832,1376377),(1833,104465886920727),(1834,846776247694631065),(1835,1474728),(1836,1396149973103861795),(1837,2031784),(1838,1860056472676524094),(1839,136904298528892),(1840,16644374613),(1841,1843368),(1842,100617462005910),(1843,1867944),(1844,16644374581),(1845,1540278906014588953),(1846,16912810069),(1847,1376381),(1848,2064552),(1849,1035941177416278153),(1850,1581224),(1851,824256598411124871),(1852,65288746569249658001080455),(1853,7969817696441138839687),(1854,139104932397182),(1855,115457101755155197662339103),(1856,1724939137402593318),(1857,38387453524891684802379814),(1858,8191327264458147291289),(1859,1697910392141512736),(1860,7969714099905478402181),(1861,65287897933452225174183971),(1862,38387195238943407693439008),(1863,1860043277261791305),(1864,7969961814377993674887),(1865,1376309),(1866,1121515618656649288),(1867,279807698175895011507852148768),(1868,8560320682280187363476),(1869,279805582297411222430007156758),(1870,9335178527112722612397),(1871,1126026915805282482),(1872,96717644530288698296041501),(1873,8892375604550803300525),(1874,3579082729297818148893),(1875,29319587378422851043532822),(1876,756691059329900678),(1877,1144046262788145329),(1878,9187550532977523703905),(1879,534855084371945943980223701127),(1880,8560329674634894049415),(1881,12986944727638283100185),(1882,9187528000683587739782),(1883,84626873647068672082255894),(1884,84628386334138555909193748),(1885,8191075032088930598975),(1886,96716463925153332906426393),(1887,96716463893624286150385689),(1888,12544222866020157857817),(1889,12655038445049581412407),(1890,7379269648765816537155),(1891,1720444884026400823),(1892,1121523316177100897),(1893,9371954918370355814558),(1894,1031427681311695017),(1895,8892375605646892277896),(1896,9408884439714182586569),(1897,1031427680908943508),(1898,7969898756286629200020),(1899,1697904892972556313),(1900,999919528296767638),(1901,972895731106570390),(1902,314466089898014497342797111321),(1903,123314455468334038047637570),(1904,9408924972660920205478),(1905,215427259092119380839597580313),(1906,6235715653377287422097),(1907,11843246591219194896409),(1908,12986944728738600329247),(1909,14093884491596093202487),(1910,16711876713),(1911,887308094182588581),(1912,999917878962176135),(1913,1080994217999245484),(1914,1135039063399170189),(1915,8191327264457945768071),(1916,96717644530285399425548319),(1917,8191322758108935348359),(1918,1031423831812808851),(1919,9335137996365948010660),(1920,70126147164359930502480004),(1921,76473118411324069437014148),(1922,7969961829224420794503),(1923,67102393472023290648313991),(1924,8560329682331811217544),(1925,136902687924377),(1926,8560081976655523029127),(1927,12987016787982039588881),(1928,9334917296341484306460),(1929,579414275993122874328551260319),(1930,226507516346424),(1931,96716463925156082222342169),(1932,1044962122512498852),(1933,96716463925156082222358553),(1934,96716463916146683877253145),(1935,11437553318590484504598),(1936,111225344864159680946511889),(1937,1135039063399170237),(1938,136904701575337),(1939,7969898751338826875015),(1940,7969898763983680381063),(1941,1040457421293019305),(1942,711647912471830561),(1943,15975173134797358104608),(1944,819738699427684405),(1945,626468995135826796303411855517),(1946,981897982155882520),(1947,42041906548524034904347471845721915551),(1948,4503234731599910820776388678795406),(1949,8634089656273023344775),(1950,1080990362527146057),(1951,15237402452140289875993),(1952,8633936517940425097378),(1953,792726454290980997),(1954,792726454291046533),(1955,131957436235919),(1956,1540300898059345942),(1957,94003169390483124005560355),(1958,139104931545123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713990,get4 s2713990 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713990 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265a7a7c751132d 0x2cb440e4f4b9e96 0x33c45af856e9ea3 0x1d544cb4b5f88fe) (w 0x3d4e145837c99e3 0x322c1ae80e91069 0x35841be82831876 0xd044d6824f15fa)) (q (w 0x6e4061843c9eab 0x3d52061c0af034a 0x30a0dcc5e718f2 0x20bc26788030fe6) (w 0x189c27385070b4e 0xaec00280030c56 0x7744d5898b057e 0x21044068b7703c2))) (q (q (w 0x17bc10788d511a6 0x167a28a6a8007 0x268c4c98b5f134d 0x1ac435c86a50bf2) (w 0x13c0b482b31336 0x6e2061c12d04a2 0xe3d8899f0006 0x30c41a81611336)) (q (w 0x26fc4bd812d000a 0xc04210898712a6 0x103c69f841f060e 0xc66f400587de) (w 0x4b41f7842f0856 0x5a44cd816312a6 0xd041ae80e9106a 0x26b40028c3b1916)))) (q (q (q (w 0xe7a68787049e 0x20d431e83af1ab9 0x974144828b05a6 0x25ec1a089ad049e) (w 0x1e7c4df80030702 0x30ec1ad835d1916 0xd0412789ad000a 0xc132897a8007)) (q (w 0x93c0028c3b06b6 0x25ea001c341135a 0x5f2001c0031eaa 0x3d3c4dd40059bca) (w 0x3922001c0030187 0x71c06e41b9881e 0x5a45d541c781c2 0xafe3a589968577))) (q (q (w 0xe0018507936e 0x20d2401c12114d5 0xac241ac1190242 0x35524ddc2630052) (w 0xa3c67c4b5f8272 0x154412180e098f3 0x357632e89a699f3 0x3c526f2c7b10a0d)) (q (w 0xab27a6cc071622 0x3b341698b95050e 0x1a144bd89a704ca 0x93c36c86e11366) (w 0x3d3e33e83df135a 0x1f827aac7551345 0xedc3c24f5784d6 0x1cb45e885b30d9a))))) (q (q (q (q (w 0xc7c29c82230c5a 0x9943598d2c9eb3 0xd7412e8c569a5b 0x315e4d6824f06c6) (w 0x160a5c6c0751719 0x37427adc7450cd6 0x1ebc4d94dd18c76 0x19743ae86ed136e)) (q (w 0x20a45888895116a 0x315a414c251180e 0x20d6143828d106a 0x268a7aec7b30a0d) (w 0x1e34375864119e2 0x269c678c82d11aa 0x26fc1fd8829180e 0x94415f89b70f3e))) (q (q (w 0x37944cf80031306 0xaca15fcf5d130e 0x64641a87610322 0x94458f86ed1d01) (w 0x269c35281909053 0x1e7c4df83fb1052 0xe2c4db890312f6 0xc4c182bf071a)) (q (w 0x2c6a0c8cf5d130e 0x6341ae8c57060a 0xafe35288350ec2 0x315e21f8b911cb1) (w 0xe2c4db82bf1205 0x260c4bd8c57071a 0xafe18a81ff0006 0x26fc740c79f0a0d)))) (q (q (q (w 0xc4c182bf07f6 0xafe0c88f5d130e 0x2374766832319b5 0x2ddc4558f5912f6) (w 0x1d744d188bd1176 0x1e7c4db8749071a 0x260c4d6824f0ec6 0x336e6f2899f0006)) (q (w 0x336c4df83fb1051 0x260c0c882bf134e 0x6467ae89870006 0x19046338305177d) (w 0x20d44cb87551346 0x260c1c5890312f6 0xafe6f2899f0006 0x23744cd858f1d15))) (q (q (w 0x179c4818953125a 0x884107821b0446 0x269c15f8c571866 0x26fc3e383fb1052) (w 0x260c128831519b6 0x1c546f2899f0006 0x6460c88f5d130e 0xc4c18cf11cb1)) (q (w 0x3d5215fcde5133e 0x20d4156899704ca 0xe2c481897b0d4a 0xfec41489a7057e) (w 0xc4c189bf0f8e 0x3a044c387151bca 0x35720c8cf5d0322 0xafe12886eb0e0a)))))) (q (q (q (q (q (w 0x159c2d285c31699 0x36ec38e862b0c5a 0xa1c4d3865d0cc2 0xfbc05a82bf0626) (w 0x2bbc21d837312a6 0x223c5bb897b11ba 0xc5418f8841105a 0x2f4445f88b5117a)) (q (w 0x1e7c4db838d0eba 0x26ac4c582510f0e 0xda459142bf8436 0x163c4cb899b0bce) (w 0x240c4bd86a50ec2 0x2ff4414838b134e 0xafc4df87c707f6 0x30ec1f3892d0436))) (q (q (w 0x3d744c38191076e 0x260c4d6824f04a2 0x1c546f2899f0006 0x26fc1c68f4c8323) (w 0x1edc3d089b7130e 0x9440c889b30f5e 0x266a0c8c0031306 0x264c3c885e71aa6)) (q (w 0x37944cf86870dda 0x93e3d789b30cfa 0x268c15fc63b1445 0x19f467d89930d1a) (w 0x266a414c7af1366 0x37944cf88291e96 0x20b446a824f134e 0x260c1fd8251180e)))) (q (q (q (w 0x141c4bd81910006 0x4841b1424f937e 0x316c3c0847504a3 0x18ec13286490c96) (w 0x300c4c9868d1346 0x141e3d789b30cfa 0x269c3438f0b1325 0x25ec3d789b30a0e)) (q (w 0xe341c589b71206 0x6440018983049e 0x268c7a78d2c8007 0x1a44345897b1326) (w 0x1edc3d989b3136e 0x3a04001424f87be 0xe0c8824f130e 0x11d20c8cc310f19))) (q (q (w 0x141e016824f89ee 0x1e2a001c0030185 0x171431640c38bce 0x20a61438dfa8d17) (w 0x3b3241ac22f1e25 0x146425248dd87a2 0x64a496c6751207 0x1bf4338495380f2)) (q (w 0x260e1a3837c92f7 0xbbe27d82ef0dc9 0x36aa3b5c5930ed5 0x3b0c7a449878b76) (w 0x10ea4c9c13f1317 0xd1c68a499b87fe 0x25ee34e897a933f 0xc4bf8759132d))))) (q (q (q (q (w 0x25fe041819c8007 0x11d24cbc14f16fd 0x303c5ed49a38072 0x11de23b890e934f) (w 0x265a487c4fb1de9 0x1a0402449978b1a 0x26b61c58cba9357 0x3b3a4d9c1651719)) (q (w 0x1a8c60149b78d42 0x26fe3608ede8d47 0x368a414c6a11051 0xe2c71b4b7f8cfe) (w 0x2dee0088b7a971b 0x2cd25fec38b1e39 0x136c1814b358b1a 0x2276360889c8607))) (q (q (w 0x288a603c20f1c59 0x2c0954a238d62 0x179c3c94127824e 0x277c04688fa8257) (w 0x277c03e8a628f27 0x13d427c81d298af 0x15fc5fa8c129977 0x16ec2674bf5996e)) (q (w 0x4146d04cb78b6a 0xc2354cdb8006 0x33c6099856c88d7 0xab2592cb2502f9) (w 0xe6c1b74d2d8d62 0x357623f865a86df 0x36861c7813f02fd 0x9fa6d1cabd1bad)))) (q (q (q (w 0x4cc2b54dab8082 0x1e414482b09baf 0x4400481289bcb 0x37ee0a183728253) (w 0x65a716c1211d11 0x2a9a71bc14f0232 0x25e272cc5ef0bd2 0x396672c89670bce)) (q (w 0x3a0643c874914c5 0x2ad2744c7050f39 0x1b1c6424e8b8e8e 0x14d453d4c858cf6) (w 0x174c3c24ecf8a72 0x3bd630385829dbf 0x1c9439582db1139 0x2d4e5a98bda913b))) (q (q (w 0x74418682eb1e81 0x7de0fb8b99039e 0xbae02d805f0b01 0x3c4e02780530b01) (w 0x1e2a604cc090f21 0x8d40fa4f1d8be2 0x4e42f9856a9e83 0x122e426848a8be7)) (q (w 0x3d2e2a48543001d 0x6027a6c6910eb9 0x139c3134f4f840e 0xc6794f558c56) (w 0x1f2e00187ca99e7 0x1f6a3e7c0030f9d 0xc3e847db8006 0x1f5e00187d68fa3))))))) (q (q (q (q (q (q (w 0x207a5eec00317b9 0xc40c481f8006 0x1f5600187d49033 0xb025d4c0031751) (w 0xc6e542c18006 0x1e00180069b97 0x39026c1c0031b05 0xc2024e418006)) (q (w 0x10161ff8f1a8007 0xaca78dc6b10ec1 0x2ae27aec0790512 0x24527afc6a50d62) (w 0x2a3a7b0ca830b1e 0x3d965498f638f5e 0x92408b811d14c5 0x2f0c0ad81990336))) (q (q (w 0x17bc3c74f679546 0x204c1404f6987fe 0x20bc43b4f6b8fae 0x21de34c8dd0905f) (w 0x311c565847b1789 0x163c53d8aa115e6 0x286c49187610b2e 0x14ec18d8ba89ba3)) (q (w 0x5160a2856a8637 0x19d27b6cb1b0701 0x3dbe31d828b0d36 0x287a7b8c0890555) (w 0x28342de8f738f5e 0x282a7bac5331436 0x189c3158f751e16 0x234c5bb8f310bde)))) (q (q (q (w 0x210421d802f070e 0x83c1ff8f6911aa 0x14cc3ab8abe9e63 0x234c5bb85ef0c56) (w 0x10ec01786b10d6a 0xffc7b488d51082 0x1ae43588c01041e 0x2354420843b005e)) (q (w 0x3dd610783ff1ed2 0x210421d83910c39 0x83c1ff8f6911aa 0x1c8c7418a748c3b) (w 0x374238ec5330e3a 0x21ba6e8c7870e1a 0x1c746e88f778f5e 0xacc13b828b0506))) (q (q (w 0xe1c1c888cf183e 0x234c5bb862b1e16 0x3cc47ba861d0bde 0x10f418a843b005e) (w 0xffc7b488d51082 0x14d447e471d841e 0x14cc47c4dd194fe 0x37443d78ecf11d6)) (q (w 0x18ac785871d0112 0x18742f788d316ee 0x210421e843b005e 0x83c1ff8f6911aa) (w 0xb9c056461d8ea6 0x37401a81c709f2 0x16347b38199099a 0x1c76255856502b6))))) (q (q (q (q (w 0x12a426587591685 0x249431080bf0e3a 0x3ccc4a640bf8956 0x16fc130864515d2) (w 0x2d0c01c84790b7a 0x16cc56c84cb098e 0xe6492808f0956 0x11ec2478c471545)) (q (w 0xa0c05f84d10072 0xad41598bcf0516 0xe64928f5d011e 0x1cdc056851f01b9) (w 0x2fe26886d91e66 0x9d206ec75315d1 0x1c4c39b40bf817e 0x99c36c80bf0c8b))) (q (q (w 0x3743ab8ac104c2 0xacc5e7828b0506 0x23ec5718089056a 0xe453e820d0a66) (w 0x189c31585b30a46 0x7643c3834f085e 0x2ddc4678c1f0bde 0xbc21e831511a6)) (q (w 0x24941c38a1d15b2 0x10ec1c883930c3a 0xffc7b488d51082 0x14cc5714039841e) (w 0x2fe35986ad14fa 0x18ac05f87571581 0xe4c017861d0072 0x234c4208b770876)))) (q (q (q (w 0x17bc1ff8f6911aa 0x19fc7414039841e 0x1f2c3f540bf8dda 0x2240cd407180e2) (w 0x204413f40dd846e 0x1ae46a9420d9032 0x18762998c088727 0x1e4238ec5330e55)) (q (w 0x1e40cd47378bce 0x1fae09f8b248f97 0x5448848eb8212 0x30265578019001e) (w 0x382a798c7db099d 0xd144654e0b8436 0x2452799c35b1a32 0x1d5448a4f5d8e96))) (q (q (w 0xacc01582ac9ecf 0x3dd6083893c9ed3 0x3de63a086a70ce9 0x19e4654c2551951) (w 0x3e42d781b29ef7 0x3634253858081f3 0x9b6136864e8367 0x16be10381391649)) (q (w 0x363614684a10ced 0x3df62f285df10bd 0xdfc63dc28318f5 0x31ec5264f7f8706) (w 0x48469d4c7b8706 0x3e0e5e5879c9f03 0xfe41b88b9115dd 0x2e4622f8f3095df)))))) (q (q (q (q (q (w 0x191c4d1c9a30c91 0x2b663a58ad89f0b 0x1b2436284d71f09 0x3e1602984a489af) (w 0x3e1e33a805f0ce5 0x6727c4c7511519 0x198a7c5c19b01d2 0x1b545d44df39be6)) (q (w 0x3e3e23d8b7e9f1b 0xcfa7c8c47f0961 0x1f6c2454f93827e 0x3e5601b84748917) (w 0x3bbe3248eef0c8d 0x15aa7cbc11d0325 0x16c6824f998286 0x88409f8e1e9a0b))) (q (q (w 0x179c761856e9c3f 0x3e6e6d888369d87 0x19227cec47b19a1 0xb441668abd170e) (w 0x1292168c6c90d8a 0x15f2362c5870b22 0x54c1c14b8797ae 0x3e861a0837c9f3f)) (q (w 0xe027d1c34506b5 0x2af27d2c34104d2 0x207a7d3c4d70eaa 0x27ea7d4c3b9077e) (w 0x47c1f64fab8eb2 0x15b27d6c35b06be 0x10fa7d7c4870292 0x52c7724fb18442)))) (q (q (q (w 0x1d545464fb3822e 0x3ede72e88a49f6b 0x2f5c2c14fb98e3a 0x39cc0ca4bd782ce) (w 0xfbc7294e738afe 0x3c1602f8f049ca7 0x193a7ddc05f094d 0x276a14dc2a10536)) (q (w 0x1bc45d442a185a2 0x3ef61c587ea8de3 0x3e263d98f8915b9 0x2bcc55e8b0f19a1) (w 0x29e426b853308fe 0x3ab45648c03151a 0x1ebc56a86c90d8e 0x2b845978a9f0bce))) (q (q (w 0x135e3d88aaf0f3e 0x29e62f3853316a5 0x4fc1fd8a250f21 0x2fc1684b0f8bce) (w 0x2bf400883ef052e 0x1d1413482770ac2 0xb3436583411f4a 0x2b543cf8ae109c2)) (q (w 0x2abc7568ac90f5e 0x3eac36486c70f62 0x179c5878a19151a 0x3ab456486ed0aca) (w 0x1ebc56a86c90d8e 0x135c490879f15c2 0x1ec45578f89146a 0x2a342c58fa684d3))))) (q (q (q (q (w 0x9a61348a9f0ec2 0x276c4fd8fb505a1 0x135c49082690722 0xa82134cf89146a) (w 0x2b743a989fb0e9e 0x2c34208426984d2 0xb364478d5c8543 0x179c76186591865)) (q (w 0x4fc1fd838b161e 0x135e2998b5485a3 0x30c4678c1f15e5 0x8245a940c38bce) (w 0x179c31244e18bde 0x3ed455e46258a66 0x9a64ed82690d62 0x2e22363cc8d0881))) (q (q (w 0x1b261fd813f144a 0x1b2e23f8c2317b5 0x248658f8b8f0871 0x5f24edc06b1b05) (w 0x1bdc3c549fb8262 0xfd43c64a198bd6 0x106e2c2841a946b 0x189c31585b71b0d)) (q (w 0x4cc09e87da953f 0x1cac16d8724955f 0x9a61348ad8957b 0x69a564cb2d17b5) (w 0x16ec31641a781ce 0x4fc020837295ab 0x2b763ea880e95b3 0x2b8628185090961)))) (q (q (q (w 0x2f7256ecadd0501 0x193a5aac3fd07ea 0x198a25fc4bf0976 0x308e1c18c0384ee) (w 0x14c2619c0831f2d 0x29443ae45318b82 0x3236016847494a3 0x1cb2761c58d1da9)) (q (w 0x9a45464ed585ba 0x1434281872a84d3 0x48c08d88788a07 0x1f6c243856c951b) (w 0x46c07d4f89955e 0x3c461ef8f109f2f 0x1cb27d2c72515a5 0x9bc4324fa7863e))) (q (q (w 0x3ed608f8bf69f57 0xb4a7dfc2930ced 0xe04205840f04aa 0x19327e0c26906fe) (w 0x2c40304fc38dc2 0x3f1e27686d69f8b 0x3f2655485d31285 0x279c4c48dc51475)) (q (w 0x9541be4dc584d2 0x50c2b64fcb84ae 0x27604e81be9f9b 0xdc20dfc1571141) (w 0x1b841384fcf8286 0x6f40dd843a84e3 0x6f613482d28377 0x1032169c2691309)))))))) (q (q (q (q (q (q (q (w 0x9a4474440d84d2 0x26161348b0291d3 0xf623eec2690fb9 0x9a466243d984d2) (w 0x30de1348c369607 0xf4a660c2691981 0x9a41d843d384d2 0x2f2e1348bca8763)) (q (w 0x355a61dc2691875 0x9a46a84cc584d2 0x29361348a4c9aa3 0x3602007c269001d) (w 0x9a400a4d5784d2 0x661348018802b 0x2cd26c0c2691bb9 0x9a41194b3584d2))) (q (q (w 0x37761348f368467 0x3cea5cac2691729 0x9a47a54f3784d2 0x7de13481f69e77) (w 0x3dfa41ac2691069 0x9a47c14f4b84d2 0x3dee1348f7a9eff 0x31ea654c2691951)) (q (w 0x58c1c1426984d2 0x24ac6b6895098f7 0xfdc5ee4f83926a 0x6400a88c69fa3) (w 0x1a847704fd3801e 0x98436e86489fab 0x94c1af4fd78d5a 0x108c1344fd984ae)))) (q (q (q (w 0x64432426982a6 0x13ac3924fdb801e 0xc1440b82aa9fbb 0x3f8621281bc9fbf) (w 0x54405d8f3903f5 0x9943598e988177 0x3ce634d8f189d33 0x3f8e1dc83bf17b9)) (q (w 0x1daa7f2c3c91261 0x43c4f94fe78476 0x12042b64fe99232 0x3fae14282b08903) (w 0x3fb6491810f13f9 0x1f8c47f81131211 0x27d4087891a8227 0x28405186e49fdf))) (q (q (w 0x2c127f8c1d70f0a 0x3a227f9c5410922 0x5242404e89884a 0x89411688d88903) (w 0x24ac11b88da9feb 0xe344854ff59fea 0x1adc1594ff7872e 0x99479c4ff98672)) (q (w 0x3ff65e58e489ff7 0x10845e58b031761 0x23c2c981989763 0x400605a80d89fff) (w 0x400e23d8f2b14bd 0x6f25dac1571769 0x6f2802c325065e 0x74405090078356))))) (q (q (q (q (w 0x328a804c3d903ae 0x10640de500b84ca 0x9947f8500d883e 0xf9c1ae83630e7a) (w 0x1e1427d80aaa01f 0x1cf412e87b51fe2 0x395476981d706c6 0x3fc61f3811f15fe)) (q (w 0x27144988fb51385 0x404e12e8ca2a023 0x405614280b900c1 0x3c00c80150035) (w 0x40661118c90a02f 0x7da52dca5b1215 0x48c46541f78352 0x192280dc8ff0236))) (q (q (w 0xd045d5501d8e82 0x23cc77e88dea03f 0x408603c80890106 0x287a811c5931679) (w 0x1adc2ab41bf837e 0xaaa812c4c9098a 0xd246845027809e 0x3a2439c8c84a053)) (q (w 0x3f6a642c1bd1952 0x102c0de4fdb802a 0x40b62df8950a057 0x3f40848bf712a1) (w 0x40c61a08d08a05f 0x34761ec8d1d0379 0x1a9c684874116e5 0x3f3c17d8280a067)))) (q (q (q (w 0x140426742fb9bf6 0x18ac6ce8f55155e 0x114c2f38175021a 0x2ac39e8b9a82eb) (w 0x75c1ae900f04ba 0x26f2055caff06c6 0x31ea280c2531b92 0x40345e44b9b8512)) (q (w 0xaca63dc3e51876 0x2e5415a500fa00a 0x40d613288dd0d66 0x40de03c81510325) (w 0x40aa0fbc14b03ed 0x164c794502b881e 0x2e462338b909e53 0x40e60ae81631221))) (q (q (w 0x406080810d0fb5 0x40ee5618bf71285 0x7da81ecc7b2015 0x30ec80541f7802e) (w 0x40fe55c89a9159e 0xaaa820c41f1791 0xac2821cc3b0602 0x411e14690458d36)) (q (w 0x3c62811c08f2045 0x2efc7b74f1984ca 0xd1c80750499e56 0xa2c8198d09097a) (w 0x21440de500f8d6e 0xfbc6114851a01a 0x95c68489a89847 0x413603c887ea097)))))) (q (q (q (q (q (w 0x2b1a827c4e70961 0x1b0c13b828b0cba 0x3f9a829c38120a3 0x8c40cb4fe7823e) (w 0x310c4c0505582a6 0x4034724505784a6 0xd041ae81e31606 0x58c0ae8a629c93)) (q (w 0x1a944968676a0b3 0x1ae42c88760925b 0x41765df8674a0b7 0x417e4a681091249) (w 0x418611d8595032d 0xee327890f0075 0x24a2487ccc90e55 0x2fe4831c9510212))) (q (q (w 0x2fe607e8365198a 0x4b40a98d5512e9 0x253c5918ab4a0cb 0x24ac5918968a0cf) (w 0x25040848918a0d3 0xe0c1878bbea0d7 0xa2c8198d091ef2 0x15ac0ba85689ef3)) (q (w 0x2c9a0bacc7116ee 0x3312593c56b07de 0x3f061a081e31f82 0x404a819c1b91981) (w 0x41b620f900d1606 0x228a1acc3592085 0x55c21089611aaa 0x34fc1be812d029a)))) (q (q (q (w 0x2c0c72482630506 0x47c72a90571886 0x409c0b64e498682 0xa0c1be906d0602) (w 0x198a813c3411606 0x410e3768b1f181e 0x415e22d84590e89 0x3a400481570249)) (q (w 0x41c6260859aa0df 0x1ea43278761056a 0x40ac5e450738d62 0x40ca1edc3db1982) (w 0x2da464850338682 0x1cd43e250758ad6 0x41de05381cc8e6b 0x41e635a83251ed1))) (q (q (w 0xaca525c6b91495 0x6f4197900f1f0a 0x1d841878bbf0a32 0xe0c3528b1b16e6) (w 0x403e1c083470e82 0x257a61fcc3f1039 0xfc47d495f8b2e 0xc541918acd15c6)) (q (w 0x26ec7a28e270d5a 0x41bc492812502da 0xd042b2906501d2 0x30fa01fc2831362) (w 0x31ec566897508fe 0x30ec1f3803f2062 0x372451c89b92016 0x3a41c1403f84ca))))) (q (q (q (q (w 0xab4158830118ae 0x9944d886b31376 0x390c5754c3f8506 0xa0c61f8a7d007e) (w 0x2ba4560900b1876 0x40ea01fc3411372 0xf9c4de4c7b9362 0x390e132900b204e)) (q (w 0x25ac5548c35157d 0x21e40b187b10f5e 0x46c2b28e431586 0x409e0db8c7b0246) (w 0xa24581900b1519 0x40ee69f838104aa 0x6dc7248c7b204e 0x22546ae4e498682))) (q (q (w 0x409e20886ed10e2 0x40fa832c7b11585 0x9dc141828b199a 0x1ec40928ae51376) (w 0x1ac44d886e901d2 0x419609687bb20ca 0x179c2df821b17d1 0x41ee3aa89431552)) (q (w 0x26c43b081870b35 0x4b4832907b0d62 0x1d443aa803f0aca 0x40f44b950658e96) (w 0x419a81ecabf15ca 0x2c7c81e87af0f76 0x22545bb88d1103a 0x95423f8661112e)))) (q (q (q (w 0xe041f7903f04ee 0x41948188afd1a7e 0x1d5401f83411c92 0x116a724c74b0ea2) (w 0x19244018efd1bca 0x1d843d887810b36 0x29fc35882652016 0xfc2b28e4914e6)) (q (w 0x39263a587510eaa 0x2a342f38b271ac1 0x15940968e431552 0x40ec0db8c7b0236) (w 0x2c9e1a081b718f6 0xad414d8c3b0e69 0x26ec04380370506 0x402c0748125001a))) (q (q (w 0x4b483d89b104ca 0x3a0a39ac42f0f0e 0x179c55f8c7b8dda 0x40ee5618aa90f5e) (w 0x2ad444085e71b61 0x40ec8058c3b20ce 0xfbc81f827704aa 0x40c457e8d3f0702)) (q (w 0x416c7858b270e6a 0xfc1a08e490d72 0x1cd63a587510eaa 0x28ba593c6211675) (w 0x28ea59dcac30f66 0x40cc1418db19876 0x390c092800d1376 0x402c3b080e9030e))))))) (q (q (q (q (q (q (w 0x159459d86b11362 0x402c1ed8db09677 0x40fc13b82552076 0x2bf469f838107de) (w 0x1cd45938b3b2062 0x1d443aa803f0682 0x1ec457643db8e96 0x12a426347358f52)) (q (w 0xcf437384d10a8e 0xad414d8c3b05c2 0x21c01b82830516 0x41bc092800d1376) (w 0x61c72187150b36 0x402c3b080e919ae 0x334c35889b104ca 0x63c839429b8e6a))) (q (q (w 0x2bb417082ed056a 0xe8c61d8b0307da 0x26c4132900b0ec2 0xe0412a8cd30d62) (w 0xd0414d8afd1a7e 0x40cc8058cd28537 0xfc1ed829b0a02 0x1d543a8874b0aca)) (q (w 0x402c61f8c3a807f 0x26e45748ac114fa 0x1e2c76489f687b7 0x9843f0450197b6) (w 0xe0c80687410e6b 0x4e413b89590702 0x27dc53389090cba 0x400c0968f2b1e16)))) (q (q (q (w 0x224c2b4856b08f6 0x179c28088cf183e 0x1ec43cf89f31406 0x27d43d786b113fa) (w 0xfc4ff89811402 0xfe3a587510eaa 0x298a593c08d1ff1 0x19d259dc14b02a2)) (q (w 0x2e9c6584c3f8e02 0xc9415a4ba7837a 0x2fa26d8c6b71963 0x2e9a721c5e9041e) (w 0x8a4226832b0642 0xaca724c3dd082e 0x390a7fcc325050a 0x21459d4e43828e))) (q (q (w 0x18844928b450462 0x3a944ba500394fa 0x3d0c2a480aca077 0xc8c14380e101b2) (w 0x3d0e61d83e5016a 0x400e53e90032045 0x400a81ec7b515d1 0x2ec531500382e6)) (q (w 0x298a81fc1190242 0xc8c155506580f2 0x2b0413288fb2042 0x64c0418a62a043) (w 0x1d46d45067a06e 0x9dc6668acc9b53 0x30ec47d90211e86 0x3d0e80182311372))))) (q (q (q (q (w 0x408636c86ad0c91 0x344a839c4111599 0x145c0fd4d1387ce 0x2e480a83590946) (w 0x7ea1accc3b050a 0x2e415590158602 0x1b8431881bd050a 0x40fc4c8507b8f0a)) (q (w 0x41ec2e485cf0c5e 0xd64766835b0e7a 0x298c03c9047167a 0x408c11890670242) (w 0x9946898efd1372 0x18be3f081bc86b3 0x351c811c7a315d5 0xc7c15886a7159a))) (q (q (w 0x36c447d805b15c6 0xedc61d824302e2 0xd8c7ff876b06be 0x80c04789b90aca) (w 0x351e4ba8fe7129a 0x2b326d8c6a71d61 0xddc2088277208a 0x10f441b8b11161a)) (q (w 0x2b8c7a18217063e 0xd8c69883b72042 0x4b459d81210106 0x344c4a6856506b2) (w 0x28e41fd8ac104ca 0x51c6aa43598f72 0x1ee451c835912ea 0xd6650e8a7d2046)))) (q (q (q (w 0x30ec7668d2b0c5d 0xdde15882b505fe 0x18be132808f0d66 0x66c56681ff1d19) (w 0x298c59d8079208e 0x4b40ff8be89d1b 0x4840418199033a 0x3bf413285e71d1a)) (q (w 0x3d0e0a18b909d1b 0x2d9458685630ada 0x177c2f288831102 0x11fc29a8b710c5a) (w 0x2b3447d80fd03fe 0x411c5d981990336 0x298c59d803d00f2 0x79c7ef879c9677))) (q (q (w 0x6640ce8c3b03ca 0x2cec090808306c6 0x3bf47468aeb0ec6 0x16fc4dc862f14fa) (w 0x40ec1328d13129a 0xd6455985990b7e 0x281c689894d0c5e 0x9942b289b9143a)) (q (w 0xfec00243599582 0x417c59dc38b0426 0xf7c1f38a39129a 0x41ca746c925076e) (w 0x192c415869b18e2 0xe2c1fd847506e2 0x1ee476f8a390dbe 0xd6c39e8345024a)))))) (q (q (q (q (q (w 0x2ba474683631a56 0x1d5456082650ea2 0x408c53e8925027e 0x2b3276fc75115d2) (w 0x192c571869b204e 0xd8c69580372042 0x249409f82651d1a 0x3b7c8118fdf8e96)) (q (w 0x2b043a88ae9143a 0x3b7e3a58a7d0eaa 0xf7c51c838b15dd 0x315c7f54aef876e) (w 0xd1401b8455037a 0x34ac1ad864b0fc2 0x9944dc8ecd06c6 0x3a348114c578d66))) (q (q (w 0x1d445748edf18ae 0x249409f87551582 0x113276fc74b143a 0x23ec1f78b95047a) (w 0x3ae4726878f1472 0x200444088d3024a 0x2c3463880fd068a 0x3b341b1835b10ea)) (q (w 0x179c7468fdf0ad6 0x249409f82651372 0x32145664e4d8e96 0x25d42ee847b08fe) (w 0xe2c57788eb1dc6 0xf5c51c8b93129a 0x26e41ef83e707ca 0x34a482348eb827e)))) (q (q (q (w 0x2c7423f8acd0d36 0x392451c838b0442 0x9944dc812514c6 0x1042577c0fd124a) (w 0x16fc5668c6f16d2 0x192c4a6869b042a 0x34ac1b1803715fe 0x8245f54b6984ca)) (q (w 0x2da457789750bd2 0x40841a28ae30a66 0x23ac1b18d2b06b6 0x4fc1328e4d15d6) (w 0x130a475c74b124a 0x117423d888d192a 0x16fc7538ee31002 0x253482f838b1d72))) (q (q (w 0xf7c1f38a391726 0x23ac53e86b318ae 0x4fc76f8ab30b3a 0x159450e8359124a) (w 0x1d54560875115d2 0x230a1acc03f0e96 0x1ad465844c38296 0x20c03c88a091d7)) (q (w 0x6f41a18e5495df 0x52c4b54b699606 0x40dc4b54c8590f2 0xfb43de86e6992b) (w 0x19241a182ed09ee 0x3b4c698835f0c96 0x1922658c2650d62 0x2c0c1b14e49849e))))) (q (q (q (q (w 0x1ac43744e4d823e 0x50c3e88f7c9d4f 0x10442b4845f08ce 0x225c5b28c710ac6) (w 0x2b3c23f86611122 0x484450803d208e 0x253c65885bf01fa 0x9dc17f8ab51c9a)) (q (w 0x2bbc15a82b11d4e 0x2b0c35882651dfa 0x1d5450f89bd14fe 0xd6401f8a070ea2) (w 0x143c23c84cc8287 0x333a448ce1909a2 0x3c2c0a14cb18ea2 0x1e4496414386b2))) (q (q (w 0x3d0a753c2870562 0x2bd420884b10bbe 0x1206240847f15e6 0x12047af8ea71571) (w 0x22044428b0d1856 0x16fc10d85330c5a 0x1ec43d78aa9157e 0x34c41ef8c3b145e)) (q (w 0x2694539856506c6 0x22c2579cd131286 0x3ac455c4af59082 0x30ac2404ea79ebe) (w 0x18b44408885161a 0x2afc51785330436 0x2aa42df87af0f66 0x3a9c68989430f62)))) (q (q (q (w 0x464090887900f2 0x1d545398a1315e6 0xc147864481940e 0xa1c3a08675125a) (w 0x94c1f38b691caa 0x19d2579c6a504ba 0x3ac63c68b698dd6 0x29e420381ff1929)) (q (w 0x2ae456288790256 0x3954579879f068a 0x29cc131856507ce 0x1ebc55f87b11552) (w 0x39561fd83ca992b 0x334c51785e70c4a 0x2afc3b885bf0f66 0x47c64a46258f5e))) (q (q (w 0x1ec455486251286 0x2294790462594e6 0x1d543128a12992b 0x50c1ac803f0902) (w 0x34c43c086488903 0x2f3c1bb4cd386c6 0x116c781437784ca 0x3bf41bb808300f2)) (q (w 0xd6424086b104ca 0x50e1ac8f0b0286 0x29fa240c0832099 0x1d445614ecd8ea2) (w 0x30e37680c29dbf 0x2afa610cc21163d 0x30c55c4ee38f5e 0x1ebc7928ac5157e))))))))) (q (q (q (q (q (q (q (q (w 0x1ec42cd8aa90f3e 0x1594658875514e6 0x1922781c14306b2 0x18ec78c87dd0a0e) (w 0x1b9a283c2650d62 0x192417684f70f76 0x1ac469883630c96 0xdc1274f0d84ca)) (q (w 0x2c7a127c64b0c92 0xfec44a8f4391a2 0x248c376890d1aba 0x35764858929123a) (w 0x287a7afc751159d 0x2c7c51b4fdf8ea2 0x5fc1c58367147a 0x198413b82b100c6))) (q (q (w 0x31c4400889511a6 0x4fc735887510e2 0x35747af847f1fbe 0x1efc76680fd04ca) (w 0x1ac43d48f0d0f76 0x1d842cd87b10a0e 0xfc2b28f030d62 0x32c2283c14306b2)) (q (w 0x36c2438c3590f62 0x50c628489580fa 0x205c18282ac9abb 0x34c41b18ead1876) (w 0x134423c8b049b63 0x19e41828eab1c62 0x1f41468bdf0932 0xd0c12e81bc960b)))) (q (q (q (w 0x2c0c781c35d06c6 0x3f9e3a88ab49e1b 0x1fa26d4c32d1b51 0x1fa62f28529090a) (w 0x3fae091811b1141 0x28ba811c20917d1 0x1eac57650278e9e 0x2aa281dc7511476)) (q (w 0x2f6c50a503f8eaa 0x230c3d78b051436 0x296c1f38aff175a 0x234c4c987870d72) (w 0x411681f85e702ea 0x2bfc5d68b051221 0x1ebc582504787ce 0x1d54509504d8d72))) (q (q (w 0x40fc2f382211f7a 0x3ef63cf8cd9208a 0x32c47de87b307c1 0x50c01f88711aba) (w 0x1f72438c3590a0e 0x3a646988d5d8982 0x3ef635c876104ca 0x1ae431d8d5d1e31)) (q (w 0x3e363698f8ca08b 0x1f41f78de30fb9 0x1bac32c88a106ea 0x253c44e811b0246) (w 0x177431f85bf0c46 0x419e04688fc9bc7 0x11742918539098e 0x2b3c6f180a50c5a))))) (q (q (q (q (w 0x1d845729045130e 0x2c44455888d0f4e 0x2bb42f285df08f6 0x2c743fb87fd1002) (w 0x3ae44c587510fd6 0x8847ef813f0716 0x1ae45038c491fce 0x378e7de80fd20b6)) (q (w 0x2bfc5d6807d1141 0x28ec6de894f206a 0x3ef62de85bf137a 0x2fa481a821f20cd) (w 0x1d442f389bd1476 0x1d4451d5067827e 0x3f7c833903aa0e7 0x378c6248fe71f7a))) (q (q (w 0x141c0a1803f20b6 0x31aa6f1c87106b2 0x179c2df8b2306d2 0x24341fd82171232) (w 0x29241db83df2036 0x24a44658f3311ae 0x28b21b4c2651216 0xedc1ef89411676)) (q (w 0x29241ad80fd0236 0x2adc488813f068a 0x115259dc2651422 0x3cce7ec8e991492) (w 0x3ef6461811b1269 0x262c451811b12a1 0x11aa81dcfbd027e 0x7142b1809b0132)))) (q (q (q (w 0x220c09e880916ca 0x179c5918be9111a 0x8845038a2111ca 0x177475d40998b7e) (w 0x2fa44c5800512f2 0x26409f838b1d4a 0x3ac074835b076e 0x49412680e5068a)) (q (w 0x88481d81b70b7e 0x226a002c0fd085e 0x1ecc7888937175a 0xf7c7d140998b7e) (w 0x3ae50288c30137 0x3c4446c8bad11bd 0x228a0e2c215043e 0x2fa42f38a3d0136))) (q (q (w 0x264075813f038a 0xda459d8f33000a 0x1f4043808d0f62 0x9946f183770f3e) (w 0x12ac35c88710c7e 0x50c1ac803f0a0e 0x172c2e88018800b 0x26e57a843e8133)) (q (w 0x2802075c5e92045 0x27d20a1c0050ea2 0x1ec40a141c58eaa 0x9363a5800513fe) (w 0x27f21acc0050389 0xc7c471446b8f5e 0xfec627861d045a 0x1c444f3851d0a3e)))))) (q (q (q (q (q (w 0x256414386eb0f66 0x4b40a38c670c82 0x311c2b5847b14be 0x11ac38a89ed13ca) (w 0x280c2f3874b13fe 0x2bc43758da68a0f 0x234c28048e58c82 0x179c2838c710a03)) (q (w 0x1d2c4ff846b1406 0x66c11289588a0f 0x2c8c09681471266 0x234c60f8b770ad6) (w 0x279c1fd8ddb119e 0x1ebc4fb87b313fa 0x179c04785970d46 0xd643cf8a030a0e))) (q (q (w 0x27943a589ff1212 0x9344f98143007e 0x262c4f34359800a 0x280c3d989e5027e) (w 0x9344f983590f3e 0x143a589ff0286 0x1d545604005807e 0xc7c5b581808287)) (q (w 0xc6421f424d80da 0x141e504856a86b3 0x25e61b88b4f1aed 0x602502c7090f39) (w 0x11d461b4a5f9be2 0x2dae67b84b4969f 0x1fda126c21d0499 0x1e422d42a18542)))) (q (q (q (w 0x1ab41bb90210106 0x93a67bc2651dfa 0x2b3431d8de38d36 0x193a6f8ca7d08fe) (w 0x93a752c6db08de 0x2afa75dced31a56 0x28242084f118eaa 0x3e8e3ac80049413)) (q (w 0x403a0bfc06702fd 0x3d1c3ce50218516 0x11c43274f4783f6 0x24b2811c6b304ce) (w 0x41ee31d90678516 0x130a7a5d00d1e95 0x1e6458d44c382a2 0x41f61458d090706))) (q (q (w 0x110283fc5e91dd1 0x1972840c62d16f2 0x33ac22b508396da 0x421e352907ca10b) (w 0xa62619c2251865 0xad4158908985fe 0x423613b8372a117 0x423e0ae81631141)) (q (w 0xe1c2f483f91651 0x424634d8f089653 0x424e29183150e55 0x425610f85390c59) (w 0x41c615a90710c9d 0x11165ca84451305 0x874036831f0d8d 0x5340ab887e8d8f))))) (q (q (q (q (w 0x42664088f7ca12f 0x426e12982550559 0xa2c5b984bd0565 0x121c2428f30a13b) (w 0x3cc629c872a890f 0x427e111831f087d 0x6f2850c0b701c1 0x427a851c32d0646)) (q (w 0x429629c822316b6 0x3c7a853c3171bd1 0xfc47e850a9870e 0x42ae1ff8dda9fa3) (w 0x207a6a1c31f1a85 0x17e42d750ad85e6 0x22c679788b08b5f 0x14e418f890f2031))) (q (q (w 0x1c94664862a921f 0x51c68b8d9a9993 0x1ec44e94d9b8bce 0x147428f8c4e9e5f) (w 0x16b463350af8e0e 0x1c44185830f0622 0x240c70d45ada15e 0x1f846ea86469207)) (q (w 0x2e6442881a90dc2 0x1a5c383851f0a3a 0x319a428c1530c76 0x214438884a50616) (w 0xe0c20f8bbe90a3 0x54c4288293018a 0x21460748380818b 0x2e6623d827718cd)))) (q (q (q (w 0x2c92228c4511721 0x80609c85f90402 0x141e2fc84070a0d 0x271a5c8c30b0705) (w 0x2b4a858cfa30f66 0x2aea859cac70186 0x1ecc51950b58eaa 0x1ae44ec50b1a162)) (q (w 0x18ec1278db0a16f 0x271c5178a3104ca 0x165c513868d0d0e 0x19f43d78761146e) (w 0x42c44868c5f1312 0x13041bb4c5f8f66 0x166c3aa8a2f1e32 0x19f42b289c70ec2))) (q (q (w 0x28c40b986212162 0x1ecc62f875913ce 0x193c3c08d2a98bf 0xddc3b084c10c96) (w 0x271c5138a2f04ca 0x28dc62f86870cfe 0x19f43ac89e70f5e 0x2ce659c87b32162)) (q (w 0x27e262fc75913ed 0x51c2834f198eb2 0x42c62df894c8a0f 0x9c632382710c95) (w 0x42e6238826f0c95 0xaca85dc05b0ced 0x2f3a85ecbcf172a 0x42fe4ca8bcf811e))))))) (q (q (q (q (q (q (w 0xab2860c7050ce9 0x99439a8b951952 0x3ce2861c63b11ba 0x2422862c47104ce) (w 0x11ec70c50c78eb2 0x432e3ac89fea193 0xf7c86550cd9672 0x417682e8676a19f)) (q (w 0x27fc4ef8c570285 0x433c59c8a7d0eb2 0x13c04850cf9672 0x3c00a887ea1a3) (w 0x1d2c86750d38032 0x20864108350a19f 0x3aea866c74b2199 0x19f40a18ebb84ca))) (q (q (w 0x433c25590cd07be 0x2ce456b89df1f46 0xe8c1be50cd8e96 0x6f465490c0a19f) (w 0x314e2378c52a183 0x2ce4866874b1471 0x267e4cf81bc9673 0x1e12866c2131281)) (q (w 0x3f8286ac7650b9a 0x1a544224fe1883a 0x435e0a9819a908b 0x1e14370900d133d) (w 0x16b62d68640933f 0x1bac37686411429 0x436e11087eaa1b3 0x25ca481c0091205)))) (q (q (q (w 0x9c2594ca1b1652 0x4376004827188ea 0x262a062c2250189 0x3142d68a1b025a) (w 0x2ce42178565044a 0x3165588641136a 0x3f8a86fcaf50871 0x10d45ac50e18632)) (q (w 0x14cc38e861d115e 0x1bc637786f0886b 0x17542a380a309f9 0x110227ec6df08de) (w 0x3e025acc22316b6 0x54c2614b5b8682 0x3a963558ea48987 0x122a7c0c08d1fe5))) (q (q (w 0x2c0c5d3448b88a6 0x3fc611d8ff0974f 0x3c0a786cfd91e19 0x3f644c24f039c1a) (w 0x2fd61b28bf4930b 0x2ea70fc38b1c3d 0x1c0c85740bb8022 0x4276353909c9fe7)) (q (w 0x121a7c6c6c11f19 0x1a6c861445388a6 0x1bc636186f0890f 0x2c3a662cfd91989) (w 0xe2c3644b0f8716 0x2ae1f380aa8d93 0x2eb2000c00105f5 0x174c7f842fb87ce))))) (q (q (q (q (w 0x36a61138da89fe3 0x7da05dc4db0175 0x42410041f7822e 0x3ae09c80ea8403) (w 0x267a6d8c6a51b61 0x1e7c573499f87b2 0xfbc7d850af8f5e 0x438e3aa8a72a187)) (q (w 0x4032872c7551571 0x34fc57e8c3b1c42 0x179c1108b25025a 0x25f401787b113a6) (w 0x4fc4c58f2e9c43 0x16bc4ab8e21138a 0x33722d7c02f1672 0x27342d789071972))) (q (q (w 0x2d422d7ce7d19ca 0x190410d85bf0dd6 0x3886558894b0bce 0x15942cd8d1119b9) (w 0x3b245a850e78956 0x1d5410d85bf13aa 0x274c2f390e72022 0x3b261a787b11672)) (q (w 0x25c62f386cb12e1 0x3b2676489d71e5e 0x238411685ad19b9 0x255c3d789dd214a) (w 0x436c0968147120e 0x15944e985e71316 0xd940178787085e 0x1ec459c8ec907f6)))) (q (q (q (w 0x3b244b889d69d93 0x339473e85af1e5e 0x25c63cf8ce08b5f 0x27ca670ca771f45) (w 0x3c2c4944e7d8eb2 0x3382764c79f1502 0x6f2670c67d0d72 0x267c39c87670e6a)) (q (w 0x1e441a38d4ea023 0xcb41918719037a 0x220446982b30c56 0x238c5868c71011a) (w 0x3de409690750ad6 0x179c4c087870516 0x353e4fe89f9000a 0x57449c82671495))) (q (q (w 0x107c1418f4b1736 0x292e4c090110586 0x179c73f81391a2d 0x256452589329a2f) (w 0x27d42d98d170b7e 0x27dc533867f16a2 0x143d789fd1a9e 0x27b44f285e70442)) (q (w 0x1ec43ac89f313f2 0x2e8a525cb3919c2 0x1d6448489ed172e 0x292e4b885af1496) (w 0x262c3ac87b113e5 0x257a5cbcb39027e 0x2c8c80c812d1fea 0x234c60f8b770ad6)))))) (q (q (q (q (q (w 0x299c3c88d9b119e 0x1a8c3d785e713fa 0x1d6448489ed1692 0x25c452583fb172e) (w 0x257e2d78b390ee2 0xbec8368b0502d9 0xa6a525cf7918fa 0x15943b88a210eaa)) (q (w 0xa6e59c879f085e 0x252c1f3900b1495 0xdf40968be90b7e 0x26d41a0828b1ef2) (w 0x1e7c2b287af1436 0x2d443298c749497 0xf9c8058f108ca7 0x252c2df86529693))) (q (q (w 0x2b4c56580051692 0x179c1a78a4b1436 0x1c6400246538f5e 0x234c3158dcd0f22) (w 0x15ac5868c711102 0x3de41be812d07de 0x179c1a783410516 0x1f41bb8b048e33)) (q (w 0xf9c17d8aff1186 0x2d4486c8a129497 0x292c49a85bf0eaa 0x1ebc2f3879f0e32) (w 0xf9c80590e49693 0x2a340b18f4a972f 0x2e5c68b875512d6 0x328c706900b04ba)))) (q (q (q (w 0x2a3659c83e717ee 0x19fc5a885bf1285 0x2e5e2f390e50dda 0x1e0468bc4c10c9d) (w 0x353e805837704ca 0x2a346a78b97007d 0x2ce4110834f0ec2 0x21c81d8f32807f)) (q (w 0x284c2df837700fa 0x14376867f16a2 0x2d2401f8a17142a 0x5cc3cf834f0ca6) (w 0xfe59c82210bce 0x28443b08d4f207d 0x5cc14d8c4d007e 0xfe67087b10aca))) (q (q (w 0x242c3b08d4f18a1 0x194e33f80048537 0xdda14dcf0b0535 0x425c8718fc1031e) (w 0x282c48988030ec2 0x1e7c01f829b132a 0xfe2d7895f19c2 0x1a4a14dc65706e5)) (q (w 0x3df4424829b0eaa 0x2c4444690af130e 0x2c743f587f71002 0x4fc1c582211d72) (w 0x1401f8365140e 0x1ec455b834f15be 0x16bc59c895f0f3e 0x40fa14dc5af1d92))))) (q (q (q (q (w 0x1a4e09f8b391316 0xddc03e80871675 0x33843cf87b10d26 0x4fc59c898b06ca) (w 0x1a4c3d88a708d27 0x1a4e59c813f1316 0xda603e808706d1 0xda23f5cf0b18a1)) (q (w 0x1fac1bb808d011e 0xda63108ce10f3e 0x438c1bb8efd0901 0xda667083691226) (w 0x14317867f1551 0x268448c8aab1562 0x1ebc3d88a71155a 0x1a4c1b48b451e4a))) (q (q (w 0xd3c01f83650536 0x3e8a01fc5af12be 0x1a347d1429ba16a 0x120656f8ae706d3) (w 0x1a4e810815720f5 0x1fae10e806d0305 0x1d84401c7b10b35 0x21260b984ab0aca)) (q (w 0xa6e33e86b10535 0x24bc4b548499092 0x14cc55c902102a6 0x1ebc2f38abf0d96) (w 0x15944d28a131552 0x4c349495f8f0e 0x1a1c62f8693a0f6 0x1d842cd895f0ef6)))) (q (q (q (w 0x12ac3aa85650536 0x1ec40648b390f0e 0x1a4c0618ac68193 0x1ec455d8ad3155a) (w 0x247c50b87550f5e 0x12ac2b280c91f46 0x248a064c8490f0e 0x3c943d7891d0d0e)) (q (w 0x38823bdc4ab0b36 0x2ac45948acb018a 0x2ce423587af157e 0x3161b287870956) (w 0x234c62086550f21 0x311c43a8c71105a 0x1ebc4fe8ab10bce 0x3241fd80c508fe))) (q (q (w 0x21243bd87551672 0x3a9c43c40c58aca 0x4b47fa85ac951b 0x2ddc2b590191646) (w 0x256446788d3183e 0x19043758d9b0f22 0x1f4c3ac89f71653 0x1e1c21785650bce)) (q (w 0x39f438a83fb06ca 0x15943bd80c50d0e 0x1d5459c80c91092 0x3162d7803f12e2) (w 0x16bc0628f191f45 0x1ebc24040c58f62 0x1d840c788028193 0x1f4e1bb826519a6)))))))) (q (q (q (q (q (q (q (w 0x166a064c0c91589 0x12ac2b2876112be 0x21261c590da9007 0x48408c818f1519) (w 0x2ae479286251b62 0x1a1c7714625934a 0x200c424877b0c4a 0x2aa455d85e71f46)) (q (w 0x12ac3e980c90eaa 0x2ce414d879f0aca 0x16bc01f80c50f62 0x1e12062d0cb007f) (w 0xfbc57e45af8e72 0x22040968b2d0f1e 0x16fc10d8b2317d2 0x179c0628fb5129a))) (q (q (w 0x1dee59c803f15d6 0x1dc4255875507b5 0x200e01f89df018a 0x37c41f390b118e9) (w 0x2b0413289b12016 0x24941108aeb0eaa 0x31459c803f0ef6 0x287455989df1006)) (q (w 0x1dc481e477b807e 0x25c601f89de9007 0x122a3bdc7b50ef5 0x277a245c6f30dda) (w 0x277a546c68d000a 0x3143b884ab07b6 0x2cee01f8755143a 0x277c1328de31361)))) (q (q (q (w 0x2bac3658acd0c76 0x389c5664b4994fa 0x3e8c80586871876 0x2d242fc897513be) (w 0xd0457589b915ae 0x1dec57180c5143a 0x2cec53e87551582 0x1b24575477b807e)) (q (w 0xfc3bd8b39124a 0x25c462b8ac08d93 0x249409f87551d1a 0xfc575877b018a) (w 0x2b0431789de9677 0x3144dc8b3b0eaa 0x33dc4ef4b3b807e 0x1b2406287551582))) (q (q (w 0xfc5758ab30bce 0x2d2667b81428d93 0x3fec1bb8c5b1919 0x1a3415f8ac0972f) (w 0x2b344ef8fa30cfa 0x2acc3648ae30256 0x1dec1fd80c515ae 0x2cec53e8aeb1672)) (q (w 0xfc40146c9807e 0x1b2601f8ae30d92 0x29f41a78ad71519 0x2b3431d8b968ef7) (w 0x3e8c132867d0d0e 0x1b243bd8ac113be 0x2cec53e80c515ae 0x1e8457146c9807e))))) (q (q (q (q (w 0x200e364803f0ef7 0x2a3630d87031ab1 0xd0c1dac1b10769 0x30ec0de8991083a) (w 0x3a247688f5718a6 0x1d8c4dc86990c76 0x2cee109817c883b 0x10845e58c3b2025)) (q (w 0x19fc566828b06fa 0x26e43b8834107b6 0x2494317814287b7 0x29f44dc813f172f) (w 0x2b5c7d183db143a 0x310601f80c50d92 0x29f44dc8849172d 0x2ce47d183db143a))) (q (q (w 0xfc06286c915ae 0x1fda424c80312e2 0x3ae458e8657067e 0x10744928acd0442) (w 0x25d43aa8ac10c5e 0x26e442485dd0bd2 0x3e8c1ed8a1d14fa 0x3143648ad71672)) (q (w 0x200c4b88c41007e 0xcfc3d18ab2867f 0x385a19fc03f0d92 0x1f8412790c107ae) (w 0x2b0456682650c76 0x3e8c33e868d0d0e 0x200c19f84ab12e2 0x31401f89b915ae)))) (q (q (q (w 0xe2c5cb433f8d92 0x29f43bd83db143a 0xcfc36480c51372 0x2b5c59c89711f46) (w 0xafc566433f807e 0x19f434686871582 0xcfc3bd82bf8956 0x31436489711f46)) (q (w 0x24c201fc03f15ae 0x31607e8bf70212 0x23fc2f385bf17d1 0x3f45fb80c51252) (w 0x86c11088fe818b 0x4b483580c5067f 0x4fc4c589e2818b 0xf6e4838b39138a))) (q (q (w 0x3f45fb80c51989 0x274c1ed8b39085e 0x2faa062c03f19ca 0x148c4e985651cb2) (w 0x158426d84a9098a 0x1df40ce874503fe 0x4b40a6815304e6 0x78c1ae898d1cf6)) (q (w 0x33941a08c43198a 0x1d8401f80fd0aca 0x32e4351863d0f66 0x65a139c0c50b2e) (w 0x4b44ab88e1045a 0x27744c58869214a 0x179c4e283fb005e 0x1ebc2cb80fd13c6)))))) (q (q (q (q (q (w 0x31401f89d31672 0x2d6c562427384e6 0x3ed42178bf90eaa 0x252a1edc0fd1fb2) (w 0x41a46b2893b0a66 0x15ac58688811646 0x159472c87af07b6 0x33140a9812d1f6a)) (q (w 0xf6e07e8b39085e 0xf6c4888b5b207d 0x10bc662814d02ae 0xfc07e8b3919ca) (w 0x238220ec0c504e6 0x275c85285ad045a 0x1b2c1fd8957025a 0x27744e288691316))) (q (q (w 0x1ebc66e89cd005e 0x10bc2b289e30bce 0x9cc20e89d31672 0x3163cf89df018a) (w 0x88c29c8c73213d 0x186c2128a0484e7 0x131603f8194883b 0x19c2062c0c513bd)) (q (w 0x16b631d86970e06 0x31230dcce71225 0x1bd46f440c58f62 0x19c680a8c4e8caf) (w 0x20da062c0c513bd 0x1bd67d886c99e7e 0x2c443fd8ad90301 0x3fba3bdc8371076)))) (q (q (q (w 0x14023f0c03f0eaa 0x280c7f685e702ea 0x43c4fc879f0f5e 0xd1c8514175807e) (w 0x431a280c37d0566 0xfc7f487e102ea 0x31478581758f62 0x14cc4648dcc8fc3)) (q (w 0x1b0c5568ad30bce 0x27d2401cfa30d82 0x1a1c34689f70d26 0x1e7c4f687af13fa) (w 0x212638a846a8d27 0x1a344fb8b2913e9 0xfec42489fd0d0e 0x280c2f3869313ca))) (q (q (w 0x27e400289ed0f3e 0x15943f0875913e6 0x2ce421780c502ea 0x40bc51041758f62) (w 0x2fdc67446939252 0x1f8607e8a1b1246 0x376c38c808d11e9 0x234c60d82b32032)) (q (w 0xfbc20f83011102 0x15ac1be8b0d18e2 0x41ac09682830bce 0xd045fb8cc51876) (w 0xfc07e8fd91776 0x5d43cf8b39085e 0x194c5094719818a 0x292c1b18a1504ca))))) (q (q (q (q (w 0x1c6452d8a1707ce 0x313434987af0fc2 0xd3c01f80fd0aca 0x3140ba8ce10f3e) (w 0x2b1433f8ad08ca7 0xd8c4518265160a 0xf9c17d800515fe 0x3f48318adf15ce)) (q (w 0x5d43cf834f007e 0x264c5584693818a 0x122c3c847199246 0x2fa463a8b2d0292) (w 0x2c8c10d85bf1102 0xbec47f81110293 0x264c2f383fb01ca 0x413446540e59672))) (q (q (w 0x36c413180e504ca 0x3f47ec8993123a 0x5d459c879f007e 0x3b4c82340e5818a) (w 0x3948358aab07ce 0x1a4c38c803f01fa 0x31467081750f3e 0x39659c86530f5e)) (q (w 0x122e55489931235 0xddc238807d08a9 0x247a3f0ce991492 0x19fc4388aad05a2) (w 0x1c6407287e10916 0x3f641a787af0d26 0x2ce4670803f01fa 0x39632980c502ea)))) (q (q (q (w 0x244c5388993173d 0x39659c865301ca 0x159407284ab1899 0x3248598aac8917) (w 0x122c33e86b110e2 0x166c3cf8f250f5e 0xd3c2b280e50956 0x522072c0c502ea)) (q (w 0x2bcc49d81110206 0x29ec33f8a751b62 0x29cc50583fb0f5e 0x1f4c1ed80050bce) (w 0x3c2c5388a77173e 0xd3c2b28ce10f3e 0xfc07e80c51fb2 0x40e0728b3902ea))) (q (q (w 0x1a3450d83db1561 0xfc4af87af1006 0x1f4c06480e51672 0x1e7c08185650956) (w 0x12088c0c502ea 0x1d5431241498d06 0x159425587d30222 0x3140ba80e50206)) (q (w 0x2b4c0a48abe81cb 0xfec1a780e50256 0x1f4c06487af0222 0x2ce408185650956) (w 0x32606281750f3e 0x2ac4554868d0009 0x1f4c3d780c9155a 0x3140ba834f0aca))))))) (q (q (q (q (w 0x31414d81030956 0x39686580c98f62 0x417c4c98bf71439 0x32401f80fd124a) (w 0x3f43f081428207 0x3e8c33e89b9007e 0x32453e8ad7018a 0xc6440f411181ca)) (q (w 0x30ec781412b863a 0x2ce45a481028293 0x1d644ff8ab3018a 0x1e8457541038192) (w 0x392081c0c90206 0x4440818ae3057e 0x32456b80c51f46 0x25d411580aa8207))) (q (q (w 0xe2c57585070f6a 0x2fdc49287a3143a 0xfc07e8ff10ba6 0x40c59c80c9018a) (w 0x2d24062411181ca 0x39401f811120be 0x210462c41758192 0x15b40b8887506ba)) (q (w 0x287423d805d07f2 0x23ec4e58e19063e 0x7fc121812d04c6 0x23c31789751a8e) (w 0x400c5a2876b1ffe 0x5d457182bf14fa 0x4444a6905f0212 0x19f4081862101ca)))) (w 0x3f42b28b391f46 0x26e456b80c5007e 0x1fc74b0192 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096762224659),(1,2576128490155799620174094440783916),(2,6235476935654773530676),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,1376313),(28,4685909879624235917343),(29,5111761501465224958596606862622853),(31,16979255381),(36,1612345848115683335),(56,21763099804354644795244548),(66,7969898762884168753285),(73,1031423832416821381),(74,6715317457704702353462),(75,99136086640974748669124625),(76,1013431426018943123),(77,13613989894462047125536),(78,386605299501656585157741767432309592686596),(82,227806659411186194648897077268),(84,756683907134595081),(85,626470203544961933733667250324),(93,67103020661321796974485639),(94,1265564827779727392),(95,38387564200851427920691238),(96,16711688360),(97,4685981958111478079561),(101,6715326459403781218327),(102,16912121909),(110,7969754634501483577489),(117,436899747228540953),(123,100067639189659),(124,116010960257179),(128,15089819494548301324294),(137,810733705034899477),(138,84627943571735745849786373),(147,98966516727957),(148,98966516703367),(149,15089945617330784911409),(151,84627943571735746252578835),(161,136354743648341),(162,1540282755445940231),(164,9334867748498441519252),(191,84627500849874128328622087),(200,170982581846078),(211,10404369013426501148695),(215,9224371956933029240979),(217,4503229787095005882048728666259588),(218,544759509646406076895413289100),(220,869295345343258793),(221,96717496956336108350971925),(222,102266259734690),(223,76167972019532010070442038),(226,125356405858356),(227,62870636581021727692275848),(234,7564052382712138514580),(241,99517749108884),(251,67103500276667713489936531),(256,38386604889070058491584537),(262,32038674285319895036256262),(281,58337681405932862709162129),(294,279796514173059892656782622737),(295,8560320698774136848533),(296,846776246755074181),(308,77075773283475643096621209),(310,8707908163811694452869),(312,5132024103121443053809331965591684),(313,34155733486830477845659665),(314,1026919682631049348),(319,1324087980348203014),(320,1324114368627269638),(330,819750800968704134),(331,1035923583082487942),(332,1035927981531652230),(336,1265568125979009046),(349,968374537145360519),(352,307041168527758110209454997532),(358,15237506058024617959497),(360,38387195238940657437827097),(361,4422080338314117699579800034803847),(370,160950945523586523114898718742),(373,999917878961823879),(375,131957302001805),(380,210015244132399),(381,139100368904339),(385,557135889458790364289495687303),(397,1248986025796747394734326425294449235749904430),(404,72845455265533976401526924),(415,702645111263600673),(422,837769598330101906),(428,96718234826099056733184032),(436,51081285320315832667643977),(438,15033172021),(439,11437256077716543168550),(443,9335097462316812542088),(457,136903627710633),(458,227054990180374),(464,1878035133500973082),(466,12138209819673881640968),(472,105015844151461),(473,124258908332187),(474,75565944255605904046964895),(485,194072325898302),(489,869298643609600157),(492,1139514621251829917),(496,125357211164736),(514,96718751334932021088870425),(518,869299742987010207),(520,1540287703248609302),(521,12544240884268099248148),(525,68010194889103605864071327),(526,1148555357825917087),(532,1144019871287656606),(534,13024468731280420044880),(538,21103786617748996414291212758858276912),(545,8560320698774472663204),(546,7121267468501817540770),(551,80273342496835),(552,262470492295739760873408970758),(553,262474421489161483201370275844),(554,887298196832829572),(555,896305396087570564),(556,950348591616016516),(557,124804368744580),(565,1139547607002906676),(566,11953940565911115702276),(570,112163609419908),(571,548888),(572,125358017388676),(576,628946081741717063397290975305),(579,76473081517817778801025186),(580,12027664488512367419431),(582,12027736550504854511622),(593,1035945575865450695),(594,963883583378350214),(595,1035941177416278150),(596,1035945575865442438),(598,84627500849877976820645893),(607,8707894637619850805385),(609,716156463525953590),(610,65287897906426778783719557),(615,15053020595190753755202),(617,923326993851793540),(619,15200626076827186176032),(620,932334193106534532),(622,1044961022799618212),(623,986377388634980484),(624,38387564200849227957657625),(625,119860593524899),(638,9335083938325132976273),(640,574461608957117673024051617928),(641,13577312602189103489072),(664,12987070831176427241489),(669,2271892346101135253292025345753104),(679,72846340893919642727358599),(684,38386530966984125631946777),(688,119861130453138),(699,69521167678161807717236870),(700,122608969900183),(725,1139534965237235890),(726,1148554809681158351),(727,1139540463332327612),(748,138553499295900),(749,3088737),(753,12986944727088862855199),(758,12986944721041146249247),(761,1540281106178498585),(767,105785658223679725256687646),(781,7379400274594278998037),(782,2576145827361938038853907807453232),(791,76473007604734096521314457),(798,15436906723),(800,1121527164602982497),(801,972865490711117959),(802,5152328797761643523430703074508974),(811,2576145822524795756710762406862880),(819,1076488417469587590),(823,139654889193525),(824,5152281742740121750094793346826382),(837,12987070831176628568093),(839,1026930674324283476),(849,136904701452441),(866,9187491977934352736390),(867,279796514173050885457527865361),(868,11843201542577732378649),(869,4685981958111276752969),(875,13429788191944442740780),(882,1080994217999302828),(883,1135039063399170220),(884,136904768757913),(888,279808000370424893023302664236),(890,240186664156296375064135598105),(893,13503584176538181550126),(901,1144046262788341966),(902,1144046262788341934),(903,1080995317645164718),(904,1144046262788145326),(905,1144045712428351662),(910,111225344864159682557190192),(922,9335097462319832473769),(923,14093884489946423287870),(948,1148548761561579679),(951,1144052860663316666),(956,240188175866946180767973277704),(957,794783801424073806498626715655),(969,1117003217701371920),(970,15033409632),(997,7969754636150751019143),(998,84626873647068671813681157),(999,1769950938648330244),(1000,1787965337157812228),(1002,1769972931565568044),(1003,1823994134176776196),(1004,62870636653085369849487502),(1005,1842008532686258180),(1006,76171514145718916993065096),(1007,1878109352683544596),(1009,810733700538114069),(1010,160950341060645181805954252820),(1011,11843318661460032880688),(1012,34155954870289456265691158),(1013,84627500890423567606513681),(1015,3318025),(1016,3318029),(1017,3350799),(1018,12987079838376621506589),(1021,3449113),(1023,3514649),(1024,3547417),(1026,3318043),(1027,3350811),(1028,3547421),(1029,3383583),(1030,3547423),(1032,3252519),(1034,3350823),(1035,1139542110049312935),(1036,1783483730447679532),(1037,14499618272979467206722),(1038,1720444882482896927),(1039,1842030525603495980),(1040,10367340416192292880404),(1041,3547445),(1042,855784546461016217),(1043,3449143),(1044,1085494517078286505),(1046,3547447),(1047,12876304794493026664514),(1049,1026918033095172228),(1050,58337607564905675761115289),(1056,3547457),(1057,3252551),(1058,1085497268072390820),(1059,3318085),(1061,3318087),(1064,824256599484965011),(1065,1544804498760589406),(1066,15237582597774584889369),(1067,3514697),(1069,14942340130748496445506),(1070,3285359),(1071,14610298737421724516418),(1072,3318109),(1073,80273342496875),(1074,92368775725188),(1075,9298127387684947132540),(1076,69824827285535),(1077,93696436745360301518741529),(1078,7969709596305985249416),(1079,16912449589),(1081,9297861642867715055701),(1083,1071983720276877513),(1084,1026900988382969956),(1087,900800198816596040),(1092,113260906135695),(1093,80273342496852),(1095,3383655),(1096,70126110225837436143992964),(1097,3449191),(1098,1040442026183917703),(1101,864771401797632064),(1102,500916249433740747871160036878566971506754),(1104,1134987379439861884),(1105,1143994578694602878),(1109,3481969),(1110,968374536138596406),(1112,13613989893362535497760),(1113,1080944183911415920),(1115,3449209),(1116,118209782243481),(1120,963850593599782998),(1121,819735405523927094),(1122,3416445),(1123,1035908187637710950),(1124,14130714927699797540944),(1125,684627416702812184),(1134,1031430430090764457),(1135,657604719426961424),(1138,7464543298107294409687738402742352),(1140,1040435979809554582),(1141,9187564012436163166344),(1147,106389641590200916993515552),(1153,4848070369274782622717381442863237),(1159,34156213156237184156049425),(1160,1008886589873487968),(1168,314470925933212750347397169200),(1174,616563963369094323334083297414),(1175,572010484359241759),(1180,810728206269186100),(1188,29319845709414273399390228),(1193,6235720156976914792583),(1197,12885426229),(1200,711649014467035166),(1212,18777313061996523439871318722867306518),(1213,1148554810352263394),(1215,7969754636150751002757),(1217,104466155495590),(1218,824258248282652820),(1219,12987016787981436035104),(1221,4685909891719199383574),(1222,8412530547011919970441),(1224,1117012568181407864),(1225,4685909891719199383577),(1227,1040449724912705683),(1229,96718751334932021088878623),(1231,5132068668962635871980456785469597),(1233,71335183677961895713243333),(1235,1616862092798517342),(1237,13208413748962577801223),(1238,11437274089914821238809),(1240,1031424932129874068),(1241,8523364128893101547655),(1243,1085494515534733448),(1245,8560104494653659848837),(1247,15053034108739421585474),(1261,119988581118654520838250505),(1269,11437373174605389684767),(1277,84626873656075871068520467),(1282,9408965499558397722799),(1283,1491011),(1284,31133049917342388127719446),(1292,1720444883556900943),(1297,76473745600622575561908393),(1298,1724912745901907990),(1306,1720444884026400827),(1312,623994626029937016361509421204),(1314,8855301951524280041616),(1318,9408663734191759048854),(1319,1396198901773959223),(1320,36573843258877928788131872),(1322,15301812308),(1323,8523301078498788278405),(1324,1867897),(1327,2109568691251464602314677927723016),(1328,116011228913814),(1329,1116972980930379896),(1331,8855473082259450224692),(1333,824258248953725061),(1340,38387564200849228427763744),(1350,77077544328550300773507217),(1359,8276094665860639745236720700375072),(1367,15089828501747556081668),(1374,13577312605488242360365),(1380,1860056472676524126),(1386,12986944723789992796192),(1388,93694961005834403882016775),(1390,32040297616812779986280454),(1392,12101532538946816909380),(1399,9297920205609078169724),(1400,1121526065091354820),(1402,3023169),(1403,15301845076),(1404,2892057),(1405,99517413433477),(1406,104465887043734),(1407,846776247090651269),(1408,38386973693346594202837017),(1409,851279847053607069),(1411,108313439240333),(1412,12618009843414641926169),(1413,7969714103204348756103),(1414,3383639),(1415,38387453493357689371549721),(1416,3383607),(1417,10367349423391681855510),(1418,368935450556524960226581094422),(1419,18740416487078581047050260),(1420,25691961310803128658108438),(1421,1071984270166614182),(1422,26296719373020321737285652),(1423,1720444884228038718),(1424,8412616104406569263134),(1426,28412966746631784064270356),(1427,1085478022457639057),(1429,8523404687681248616600),(1430,3383679),(1431,136904768675993),(1432,139104931545141),(1433,17046683701),(1434,8449622213886123122823),(1435,1067421288924741716),(1437,84627205701971148200394772),(1438,8302007698110253547656),(1439,7969862721992052097160),(1440,977365239832674376),(1441,977347095474798616),(1442,977347096280104984),(1443,1121495271584038964),(1445,62870046267194771252543621),(1446,2555846082063747991168796903096350),(1447,623994323909329235074046558340),(1448,4685968444013859799072),(1449,38387564200849228897583136),(1450,14905541226988472623148),(1451,111225640025578959729721392),(1452,240188780329896535874450358289),(1453,1031424932129742981),(1454,69277555032128),(1455,572004985794191385),(1456,1148518521434792086),(1457,1148518522240098454),(1458,3416405),(1459,13023838211936606199833),(1460,1044962122310926447),(1461,15680200880999730036744),(1462,197370860912702),(1463,227055460081734),(1464,3579091739247999762464),(1465,8560329705973257527465),(1466,8560329705974398525606),(1467,3514721),(1468,2892097),(1469,8486475169636828758163),(1470,14130642861308592652320),(1471,13208440776058035019846),(1472,9187491976835109216406),(1473,1080989263015518292),(1474,8191327264457543114887),(1475,8191327264456335212694),(1476,1720444882952658999),(1477,11437526296993122934822),(1478,1396151622303997977),(1479,3137857),(1480,1076464776828543126),(1481,864776896871931929),(1482,869296994543542434),(1484,1121523316176773159),(1485,855784545857036423),(1486,500954135271504611083693451522241779335200),(1488,8560329678483520290951),(1489,136903694819497),(1490,125356539822133),(1491,77075699505508196780597405),(1492,262470492037476332793191841836),(1493,824256599686299783),(1494,103366241001619),(1495,7933005284632488460420),(1496,631407152995754114171500994708),(1497,972864940955279495),(1498,855784545856987271),(1499,59848580340445931772117127),(1500,689132662241525788),(1501,103366375415956),(1502,8560262140434176327816),(1503,1144046262788087982),(1504,3416373),(1505,977365239832690760),(1506,8781695141206178586793),(1507,1139510223473713300),(1508,855784546259771542),(1509,1148522920622260386),(1510,725163659089313856),(1511,1044945625811280025),(1512,36573843258876829008003104),(1513,8191327264457945718919),(1514,8302007728899599098006),(1515,8191322751510859006111),(1516,9335052421375286984858),(1517,1720444884228038750),(1518,1819512527466643500),(1519,1040442026653720711),(1520,1144045712428294318),(1521,8560158544446727987336),(1522,1445725306958438462),(1523,227055460081686),(1524,3579091739247999451158),(1526,1376357),(1527,968358042658701342),(1528,689133764974657566),(1529,689133764974641182),(1530,65289927250955013417255044),(1533,38387564173822129413996561),(1534,11806208974138932191257),(1535,125357748363336),(1536,125357747929141),(1537,13208620918393929523270),(1538,8707908162160278929492),(1539,38387453493345594139607071),(1540,1008926177124515936),(1541,136897654063168),(1542,7969898751339095335045),(1543,3137895),(1544,127005875298388),(1545,63777589254200074196631684),(1546,1017933926403367090),(1547,125354526547992),(1548,1121479878420987928),(1549,711652310518341665),(1550,1144019871287582878),(1551,3449175),(1552,1544804498760589374),(1553,886420382019098321365909422143),(1554,1044962122512515238),(1555,96718751334929821528752159),(1556,96718751479049957943935007),(1557,3449161),(1558,279804977834523939713378205728),(1559,257520848090832965900962103304),(1560,3137847),(1561,6235715655576512020613),(1562,4685981954811332403231),(1563,76171182117838041390874820),(1564,76171182140357687318487176),(1565,1139514621721690274),(1566,15302197373),(1567,8892375605650314879142),(1569,100617461989524),(1570,125354527137816),(1571,1540300898059345990),(1572,138548666343448),(1573,12987016787982039982112),(1575,5152281742740121736583994464714894),(1576,125354526810136),(1577,9335097462319832735945),(1578,1139531116677685405),(1581,9335097462319832735908),(1582,1855536379099578400),(1584,1139534964633067667),(1585,138550545711189),(1586,13023694084103609974816),(1587,1121523316177813670),(1588,819754092590473241),(1589,240188780772618394743259725856),(1590,963857191877664901),(1591,12987016787981905764384),(1592,3514711),(1595,160950341060645181805954252808),(1596,8781695141208258961583),(1597,38387564205356127059689510),(1598,1139511323186667653),(1599,12080619604),(1600,26296719400042470800932886),(1601,4868332964281059952614886513688712),(1602,68914417101837637952241694),(1603,279803768798001336046537932822),(1604,864791195288018969),(1605,103366375415941),(1606,112163609419913),(1607,12214837302),(1608,12987016787982039646225),(1609,11843061914494528831508),(1610,124523528879920601868279825),(1611,1017933926738911410),(1612,8412616116498780954676),(1613,53199193175658590463164552),(1614,16913301625),(1615,119860593524820),(1616,1531305793096949828),(1617,103366375415972),(1618,160950945523554989120541605908),(1619,1013430327178879174),(1620,1040433780048076967),(1621,11437553318590417256473),(1622,66497856896837421320347788),(1623,1031427681043259565),(1624,16913301589),(1625,257520848017045989605989679112),(1626,136904567349449),(1627,123314344747336099095494722),(1628,136904567234713),(1629,7564052382712339865754),(1630,12080619572),(1631,9150553435095270719608),(1632,869298644079460514),(1633,136904567357641),(1634,9371810781190369230996),(1635,136904567431369),(1636,279807698323500492044639010848),(1637,279807093712985204193264795680),(1638,38387564200843729929814038),(1639,138553766936661),(1640,99136086627470547662479430),(1642,140204443664496),(1643,136897654390896),(1644,139653278580821),(1645,14942159953224739758086),(1646,15302197333),(1647,1026924081684324520),(1649,2109568691251538281200733216997384),(1653,109413689344135),(1654,864791196093325337),(1655,74960337616136971368841336),(1656,1540278906014343187),(1657,314470321470415540720478142508),(1658,38385793097218428873474073),(1659,9335137994713458876569),(1660,72846082459332233862955144),(1661,136904701567177),(1662,136904701649097),(1663,1040435979809603759),(1664,69521019978091384634785926),(1665,1612380483202383975),(1666,972869339471618183),(1667,7969808689242353901701),(1668,1040432131183288470),(1669,626468994951359375908892221589),(1670,69520245214845787398537369),(1671,972865490711134341),(1672,136904701681880),(1673,1139510222534189209),(1674,75564874335441879278280861),(1675,71335183677956947709296777),(1676,103366240837765),(1677,52896666541324006669254792),(1678,5131994375935777747448446611333268),(1679,2064505),(1680,105014636109975),(1681,8302003195060381991048),(1682,1080990362929848404),(1683,8855401035659521876039),(1684,1044962122310688903),(1685,124807187701924),(1686,9187509969790390550692),(1687,1031424932129906845),(1688,124806717800596),(1689,1040432131183132807),(1690,108202919607636519171989542),(1691,628942455813065196065067876502),(1692,9298023808193663434908),(1693,1031423832416747653),(1694,131403921899695),(1695,100617462079638),(1696,1445725306757038142),(1697,2576145825245948775514051426123793),(1698,70126220906302428157116551),(1700,100616455241791),(1701,1017928977191755954),(1702,17114800296),(1704,9408663735841026490518),(1705,136904768676041),(1706,572004985794191382),(1707,869296994543485073),(1708,71939277553794800009076881),(1709,6494006103054195196039),(1710,5111783783479127144862077337116841),(1711,85772108734599),(1712,104465887043719),(1713,815235655193903188),(1714,12986944724889504325663),(1715,1071984270167023814),(1716,7969817686545936883860),(1717,1148518522240098457),(1718,1148518522441425049),(1719,125355601207437),(1720,1612350795918467145),(1721,9408924972110828724393),(1722,532369531816794499237045960839),(1723,106389641527147772022104089),(1724,5172633493913001082869988163313719),(1725,103366241173637),(1726,99136086640987943144554504),(1727,29319587378422851043532808),(1728,65894390187793823386845316),(1729,14647012062339038109700),(1730,1720444883154198590),(1731,123314603042287727034376258),(1732,6678428501746964791380),(1733,111225344864159682825683021),(1734,8560329705974398263431),(1735,968373436358566035),(1736,1010197459362789713817104908354),(1737,4685909895569302077472),(1738,4685909893919564873760),(1739,11437260579666835742739),(1740,968380035039142047),(1742,12987079838376621940768),(1743,9150589481488032718968),(1744,84629271876933285769805832),(1745,1026940575633997924),(1746,981897982156210240),(1747,13577871053491706593360),(1748,6383334645262242160775),(1749,1324087980348203017),(1750,1720444882952609823),(1751,3137817),(1753,16913301588),(1754,7969961827575153287318),(1755,9150553421901131186296),(1756,210015244607550),(1757,108211847831768195266109472),(1758,869298644079050780),(1759,17114136696),(1760,3088665),(1761,9298163434072474353694),(1762,475422778704764485921533329460),(1763,980480551227314684194674253890),(1764,1139516820879220900),(1765,168797668150216573936684183442075429158916),(1767,154489504727096),(1768,9298059812248247607377),(1769,9408974489713611079710),(1770,108312969494662),(1771,1540282755445891091),(1772,7932955736241568268447),(1773,14093884491596093440062),(1774,5132068668962635908014202881851551),(1775,8892375605650314944687),(1776,981902380337037398),(1778,8560113501852780404871),(1779,1860056472475123774),(1780,314470018906806646048475709472),(1781,9335169515514481582200),(1782,1139540462862303419),(1783,15237582597774652137494),(1785,7261652348774667755357265938145318),(1786,999917878961037335),(1787,9372080983420290474079),(1788,1720444884026351671),(1789,11437373169657520111635),(1790,549710667370013839713662861458),(1791,122408425186410819356295234),(1792,153521491862174761383691993096),(1793,119688342092277903713206338),(1794,1589840494832894014),(1795,1004420922860011550),(1796,1148536114761842847),(1797,12987070831177568362525),(1798,12617949347),(1799,240188780329855988082560630792),(1800,70126220933327874010955926),(1801,19647332235249631732432918),(1802,7969961829225025052831),(1804,70126110225834137407783044),(1805,70126220951332925597876358),(1806,8560262142083443769477),(1807,38386973832963681350451225),(1809,314470925933212750347128668192),(1810,1121528813736091801),(1812,4612122917624860639254),(1813,53198639737299335484866695),(1814,7969808679346279424133),(1815,7895918079571503816727),(1816,1144046262788169902),(1817,871608923411475773052359835680),(1818,38219666111918883185151430578186289254),(1819,7969961813278951940243),(1820,54504960150234700186573878032471719961),(1821,8560081976655523119113),(1822,11437445232199427612719),(1823,11437445227251557908487),(1824,3456759802610970293229149224906298101430632452),(1825,3579082729298489434143),(1826,38387453493361538668937248),(1827,7674638256168252850309),(1828,70126147164357731277897860),(1829,1148538315999994054),(1830,6678505071188846551193),(1831,515044718053547161499015979150),(1832,1376377),(1833,100616454529047),(1834,1589840493758914615),(1835,1474728),(1836,1144031963700273247),(1837,2031784),(1838,1860056472676524094),(1839,136904298528892),(1840,16644374613),(1841,1843368),(1842,100617462005910),(1843,1867944),(1844,16644374581),(1845,1540278906014588953),(1846,16912810069),(1847,1376381),(1848,2064552),(1849,38219686411668413205998678092641648788),(1850,1581224),(1851,824256598411124871),(1852,65288746569249658001080455),(1853,7969817696441138839687),(1855,115457101755155197662339103),(1856,1117018061712441476),(1857,38387453524891684802379814),(1858,8191327264458147291289),(1859,1697910392141512736),(1860,9408965504507206557855),(1861,138553498476640),(1863,1860043277261791305),(1864,7969961814377993674887),(1865,1376309),(1866,1121515618656649288),(1867,279807698175895011507852148768),(1869,279805582297411222430007156758),(1870,9335178527112722612397),(1871,1126026915805282482),(1872,96717644530288698296041501),(1873,8892375604550803300525),(1874,1085493418036633764),(1876,756691059329900678),(1877,1144046262788145329),(1878,9187550532977523703905),(1879,534855084371945943980223701127),(1880,115460976102903057294024766),(1881,12986944727638283100185),(1882,9187528000683587739782),(1883,84626873647068672082255894),(1884,84628386334138555909193748),(1885,8560320684479680520361),(1886,96716463925153332906426393),(1887,96716463893624286150385689),(1888,12544222866020157857817),(1889,7933005268139210096788),(1890,7379269648765816537155),(1891,1720444884026400823),(1893,9371954918370355814558),(1894,138551887568968),(1895,1080973868241920017),(1896,9408884439714182586569),(1897,1031427680908943508),(1898,111225344837124888237309997),(1899,1697904892972556313),(1900,999919528296767638),(1901,972895731106570390),(1902,314466089898014497342797111321),(1903,138553766740053),(1904,9408924972660920205478),(1906,6235715653377287422097),(1907,11843246591219194896409),(1908,12986944728738600329247),(1909,14093884491596093202487),(1910,16711876713),(1911,71335183677961894102401192),(1912,999917878962176135),(1913,1080994217999245484),(1914,9408852905719624155286),(1915,8191327264457945768071),(1916,96717644530285399425548319),(1917,8191322758108935348359),(1918,1031423831812808851),(1919,9335137996365948010660),(1920,70126147164359930502480004),(1921,846776247426293908),(1922,972895731106242695),(1923,67102393472023290648313991),(1924,8560329682331811217544),(1925,136902687924377),(1926,815247201408360596),(1927,12987016787982039588881),(1929,999917878961578119),(1930,226507516346424),(1931,96716463925156082222342169),(1933,136904567357609),(1934,1720444884026613847),(1935,11437553318590484504598),(1936,111225344864159680946511889),(1937,1135039063399170237),(1938,136904701575337),(1939,7969898751338826875015),(1940,8301940157310452310151),(1941,1040457421293019305),(1942,711647912471830561),(1943,139104932397152),(1944,111225344864159682556985361),(1945,69218419579299602711494788),(1946,981897982155882520),(1947,1013429776953188487),(1948,1040457421158686884),(1949,1013429776952729733),(1950,1080990362527146057),(1951,15237402452140289875993),(1952,68010268423848631332905102),(1953,1909596068577599550),(1954,792726454291046533),(1955,5172633491494854327299237135769750),(1956,1540300898059345942),(1957,6752283043033209102486),(1958,1693419987928686648),(1959,84627205701972247712022536),(1960,1860056470931382303),(1961,1040435979809603753),(1962,1585320401457225760),(1963,9335097462319832539309),(1964,500954135271504590834185972977202096439313),(1965,619042261483807790925434208406),(1966,10201538584),(1967,138553900974165),(1968,1121515609998917656),(1969,139104931938388),(1970,136897520074836),(1971,10201374744),(1972,1044931881915957381),(1973,30830043577577798159613956),(1974,8781695141205171814550),(1975,1071983720276615337),(1976,6494015113553259995281),(1977,1121528810581229622),(1978,702607724915138581),(1979,136905371910197),(1981,71939646596761015184359593),(1982,119687567288493311217205314),(1983,77078245444448234050519202),(1984,8523328117690751852689),(1985,54709649410832983379918876),(1986,963883583378350217),(1987,1071984270166999175),(1988,1012738319093439244299231444996),(1989,972865490711109768),(1990,309519165997544756919495245870),(1991,13208765042928458195045),(1992,99135754595085519656919108),(1993,15237402448841687744537),(1994,112163609419925),(1995,63475284052849770200481939),(1996,1540282755446136851),(1997,176480139853886),(1998,99139259521503217662427209),(1999,855784545655709849),(2000,104465887043750),(2001,761166618121920597),(2002,111230030337156604477898832),(2003,111225344855152482161532945),(2004,15089914069593136472110),(2005,8449424029661579591814),(2006,623979815102177205570130706585),(2007,1540287703248461831),(2008,96717644530288698027540505),(2009,6235715655576511996049),(2010,1139511323186667673),(2011,1661898089072222270),(2012,2576145827361938065877154839117872),(2013,1035941177416278183),(2014,55012803184930330922893340),(2015,8560329705973257527431),(2016,9371770247692936200340),(2017,9335083949869669654692),(2018,59847953106111429574983815),(2019,13429788191944442880044),(2020,9335079443514820132892),(2021,12752183459),(2022,1540278906014588947),(2023,11437373172956122243091),(2024,14905446628856175190060),(2025,1035947774888738918),(2026,9408924972108949561510),(2027,1085493419445690537),(2028,12148039828),(2029,119860593524904),(2030,111225344864159681416372293),(2031,138550679609398),(2032,1148522919883980959),(2033,14905446628856040955950),(2034,756690507694350397),(2035,138553498271829),(2036,8264952076524132671509),(2037,9297974251003831173244),(2041,591805161882311353947127013526),(2042,725163654659670032),(2043,819738703185846329),(2044,8892375574860163776647),(2045,1040457421158785193),(2046,77075773310500540066898082),(2048,53199193144132843315757192),(2050,1085469776657326242),(2051,6420241645857945133211),(2052,5131994375935408803559223275454609),(2053,1031427681043259561),(2054,860288145685758111),(2055,5152348603290450520519535800631446),(2056,42041541452769047333196274784535830685),(2059,981897982155915292),(2060,12987016787982039916561),(2061,6678405983748827086872),(2062,1062977070777655460),(2063,824258248953741447),(2064,628948804112603823305607364758),(2065,1062975419631083653),(2066,37222765392544992020978127761417830536),(2067,125357211492416),(2068,1040432130579153043),(2069,869299743725289634),(2070,9371648620262064889941),(2072,1040432131384615062),(2073,7121294493398921978018),(2074,69218419633349396719222920),(2075,6235720160275651002503),(2076,8264965591174996852832),(2080,824254950418931862),(2081,38387564205356125449076774),(2082,623997043955529874894266736809),(2084,76775645023141753464930473),(2085,824251651481321574),(2087,99135754550044025355288644),(2088,13208693008427788361832),(2089,108205613165573941303795816),(2090,8302007711304795758740),(2091,9224173766658688598148),(2092,9150409306713055330424),(2093,136904298799273),(2094,76775645027646455489609894),(2095,9150287705672744869909),(2096,9187491944945446731924),(2097,9371648634557662142485),(2098,74959636504734939191738488),(2099,616563963369094323335022846086),(2103,824244503850426503),(2104,39216931961727311283654044256719634584),(2105,138551350698048),(2107,56825896815999337094086789),(2108,9187564012436163182725),(2110,9408884439711296594070),(2111,12986944727638753157151),(2112,240188175866986728559863005216),(2113,4685968447862754230310),(2114,7342628397935618048132),(2115,9408961000904961892502),(2116,1035927981732978822),(2117,70126183859670450447646854),(2118,1396207697464320022),(2119,9297983259302731743356),(2120,8523427186985137373320),(2121,13577744987886713684072),(2122,12987016787981905371153),(2124,89162190343223924555874370),(2125,127555161366691),(2126,69823804988457783896965289),(2127,96718234970215894479208465),(2128,62871780364728738858016904),(2129,837766848812695697),(2131,2576138394884560044429112944885777),(2132,11437553318590417379350),(2133,115457101755155197461012511),(2134,1842068461975978028),(2139,136904835670123),(2140,8560320698774204096645),(2141,8560329705973257265287),(2142,8560158547195238596744),(2143,1044928033222500424),(2144,631419546256495266526410383522),(2145,96721112662291392766541849),(2146,1040457421494231173),(2148,70126110225834133247000647),(2150,8264843959344669401113),(2151,851283146192601254),(2152,7379382259649973657732),(2153,981897982156275784),(2154,1139540462795194525),(2155,7969817686545936883848),(2158,5132024103121443053809331965591687),(2159,13613989894462315626544),(2160,122105677222655503727239217),(2161,125357748035656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713990 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2712062c74106fd 0x6c42d840c987f6 0xe141f7879081cb 0x19dc33c87410dd6) (w 0x311c2b5847b025a 0x40e2f38b0d165a 0x19d2088cdc102f9 0x95412c89c10dfa)) (q (w 0x1d041a390c082e3 0x5d61458bcb06fa 0x29d20d8c30f2091 0x273a14dca7b0d0a) (w 0x195c5ee42bf807e 0x43841dc83bf16aa 0xf6e3d88a84870b 0x28a2245c5430c71))) (q (q (w 0x2be40be45078f66 0x194e6e781828c4b 0xe0232bc74d13dd 0x10fa349c25704aa) (w 0x1c665aa843b21c2 0x6b40f58f3b01b5 0x182c05b81fa83d7 0x7ec28880e08ed7)) (q (w 0x412c80747d3816e 0x1f861458651210e 0x1a94833805d16e5 0x21262f38be89007) (w 0x28a2438c3010379 0xe444f7495f807e 0x28324afc03f12be 0x2dac3fe4971807e)))) (q (q (q (w 0x272e3d98a908ffb 0x24f24f9c31d16a9 0x115c5b94a218ba6 0x97c7844a4988b6) (w 0x574524900d1497 0x6c47b74a5b82c6 0x27c11581ea8363 0xeec1e28bdc83d7)) (q (w 0x10ec4f9844095e7 0x2c165868f4893e7 0x1c644f982b71fc5 0x27ce03a8fc48e33) (w 0x2f9a591c38f1e7d 0x1e8c54a4b29827e 0xd4416b84409673 0x179c59442d7877e))) (q (q (w 0xc4c80381f89653 0x25a4c5130a22 0x2dae40c87d71022 0x3ac25cbc03f1229) (w 0x1d345484b9f8e72 0x2fde1108a5097d7 0x222a5fcc03f17d5 0x7440eb809f0352)) (q (w 0x3d342998e869883 0x313601f89ee988f 0x4fc7a44c5797f2 0x31762f38c5c98b3) (w 0xacc28083152185 0x60480c806311da 0x88441b87f71102 0x2a14081812d0bce))))) (q (q (q (q (w 0x1ec414587e11eca 0x15945068a291332 0x1ecc352803f0ee2 0x1ecc4af410398ae) (w 0x40e15f8c570206 0xafe01f83db18ad 0x315c15f898b0a0d 0x40e01f8103027e)) (q (w 0x2a52065c13f0195 0x2fe408182bf8f3e 0x176c6bb4103807e 0x40c62645019e9a) (w 0x5160a287d08bb7 0x371a4afc2272011 0x2fe67aa862b0fea 0x23822edc5db172d))) (q (q (w 0x5348144b97863e 0x291660e8a4498bf 0x36a639c47b13e5 0x20c8324c758162) (w 0x33863ab8aa899a7 0x1654672cf25139d 0xfc5428c5719cf 0x41c5924c578bb6)) (q (w 0x4fc1c48215164b 0x351e12e835a99d3 0x29f24f5cb1113d5 0x60a6a7c8fb00da) (w 0x20840c147fd8ffa 0x366e84686769043 0x36c612c897b1351 0x94c12b83df06b5)))) (q (q (q (w 0xa6e79e829a9b83 0x275a271c4e308b1 0x371e4ee89cd0d0e 0x37364a282151239) (w 0x14ac6e7c5c30c59 0x37c61d381f29bc7 0x385e31383ef0795 0x2602710c13f1415)) (q (w 0xc747e84e0d9c1a 0x373a713c4410876 0x5040a24dcf8a5e 0x20bc2e341418ad6) (w 0x151c2a08fda828b 0x177c2dc8626905f 0x189c2dc8d869cfb 0x10243c84e878c56))) (q (q (w 0x2bcc1fb83589d1b 0x3a6642d83599c4e 0x94c12a8f7111bd 0x3a9e00b800d0026) (w 0x3e92758c0410fa1 0x389a764c6c10d86 0x942364ee395e6 0x1f3a236c4b50962)) (q (w 0x1f3e03787ed1f9a 0x159e23d85671b35 0x12c425a80250f9d 0x1f3e23b847f1f5e) (w 0x1fb642d8fe31c4d 0x3b5a6cdcdcf1d31 0x4fc75b4ed788fe 0x15062a090a09d6f)))))) (q (q (q (q (q (w 0x30ea788c6b306ed 0x3c661a083e51ffa 0x37223e6c7cd0fad 0x176c48e4f3b84ca) (w 0x13c427786469e7b 0x102c4c144f18aa6 0x90c31c4983a17a 0x37066e089809e93)) (q (w 0x4fc1c783951e29 0x4fc1c7817c9e2b 0x2cec66d8ee29ee3 0x1bb41664f798426) (w 0x3c6678c900a859b 0x1f5a591c3fb1645 0x1e12256ccdb095a 0xa2c7d04fa589ee))) (q (q (w 0x3f3603c89109f43 0x28c451386cb146d 0x3a3c3fb4fed8bce 0x86c11188d89fdf) (w 0x395672a862a9fe3 0x1c3a064c0c913c5 0x326c1554ffd8a32 0x27c1318e4d0646)) (q (w 0x326e0448237001a 0x3ffe24a86a70ced 0x3b2656985331d91 0x2b6c801c7511515) (w 0x40263a58a8aa00f 0x2b6a807c74d13f1 0x1d6454550138ea2 0x404e3cf9012a02b)))) (q (q (q (w 0x2b7c8048ad71516 0x40268048ad6a053 0x2762817c75313f1 0x2bf4807503b8516) (w 0xdc264503d82b6 0x1634761808f17ea 0x19f434489d914ee 0x1b0c332865d08f6)) (q (w 0xd048074bf582b6 0x2fd413b900f8702 0x40ec8074bf582b6 0x233c4498bf5158e) (w 0x1b0c81e83ef0f1a 0x29da5faca1702b6 0x403e33e8ec9216e 0x2b1c58f90511a91))) (q (q (w 0x1e426a4c67d0d4a 0xe0c5c383ef0bba 0x2cb46a489d8a077 0x2b4c80788a5111e) (w 0x1ec43d78aad0ec2 0x27626a4c58f02b6 0x15fc78285171d6a 0xdfc3a187610afa)) (q (w 0x2aea28bc58f02b6 0x3a0c5638d110e9e 0x163c3b086c30cfa 0x2b6c28b83ef04ee) (w 0x2db432f4eb59a92 0x1d8433e8669158e 0x3ad42ee858108f6 0x9dc2c7815b0d86))))) (q (q (q (q (w 0x40ba28bc51707de 0x2b6c28b83810682 0x2b5a28bc15b1a92 0x145e50b851717ea) (w 0x359a334c7b12011 0x19a48034bf58dfe 0x5840b488628cd3 0x359e2df8a8a9a93)) (q (w 0x19dc13189bb1a61 0x1a941458d490aea 0x35261a08d091e4a 0x414a75ac7af200d) (w 0x22944b7888f02ce 0x1a1c2998ec909c2 0x3ad453b8ac715a6 0x35261a083931a92))) (q (q (w 0x276275ac12d1f81 0x2ab48048a9d1a92 0x1ac48084aad923e 0x40544fc4d49a082) (w 0x40a428b8669155a 0x2b9228bca17153a 0x122a334cab50f76 0x3994094448b8c16)) (q (w 0x1ebc06641298512 0xc7c556ca8f142f 0xf0410b8837087a 0x19f4692872aa00f) (w 0x402654787611e4a 0x40247b085e72031 0x20f441f88ab16ee 0x2a3c18f8539087a)))) (q (q (q (w 0x2a1410d8173142e 0x88c3154a178782 0x15fc30b84a6a013 0x223c64a500f8afa) (w 0x8b432e8a2911da 0x343c5478d25167e 0x29b433e86b50546 0xd2478587611116)) (q (w 0x3e7c1bf8bb504ee 0x3e7e0a98f251512 0x2cf47cf83ef142d 0x8b44768b3f1452) (w 0x4a46b189ef127a 0x54c86b82250332 0x285e3588af68253 0x1e7c5498f9f8ec2))) (q (q (w 0x1d82094c129152a 0xd24151c3810546 0x4a404180791116 0x534151412982a6) (w 0x20c03c888b0692 0x15d467584a48547 0x19d433b83810dfe 0x19cc02f8294a023)) (q (w 0x1d5454c42958cea 0x1ca657a8728a02b 0x1d1280cc30f084d 0x236a814c25704b2) (w 0x27c2817c21d040e 0x2a0a81ec9ef007e 0x1b4536503f8eb2 0xfc445406d91da))))))) (q (q (q (q (q (q (w 0x412e247857aa08f 0xaca826c74b14c5 0x2742828cf690122 0x16148255053807e) (w 0x414c4e7504b8c0a 0x419601f8998a0a7 0x37866f0803f193d 0x419e2bd873f0cf5)) (q (w 0x3f6a4ffc74b13fd 0x152464f50698a92 0x41b63ac8a90a0d7 0x1e4232bc74b0cad) (w 0x158a83ac5eb0de6 0x20040868183004a 0x964418b65111a 0x5f27c8c6871f21))) (q (q (w 0x1f6c83dc1810042 0x20ec58887fb1b2e 0x31c315508d906e 0x3cfc3fb88810302) (w 0x3ac40c040c7827e 0x20046cb837520f6 0x133c298888d105a 0x206440f80c70bca)) (q (w 0x10fc1e383bd062e 0x1b2409f8e290876 0x1e143b187c6818f 0x18ec34b86728a63) (w 0x38a62db84ce8d93 0x60402080430cc1 0xc6429d40419356 0x1d0c2bd4043862e)))) (q (q (q (w 0x115c22c857a862f 0x19862de888a8a77 0x28a24b8c971141d 0x227c36b49ab8e96) (w 0x14bc6c546d7903e 0x1ba450b89ce8a5f 0x273a50bc7b11526 0xcec1694d8b8d4a)) (q (w 0x92426885111c4a 0x7a430f8d37183a 0x34143cd855b088e 0xbac7828e910512) (w 0x34fc57e811f1ac6 0x7a61a0815b0702 0x7a40f18bcb1f81 0x2a0c7b0815b15fa))) (q (q (w 0x285c1a081731332 0xdf414f89ce83d3 0x78c3b089991796 0x273a14fc34106be) (w 0x3f040a6888b04c6 0x26641af8e7b053e 0xa244e7429f8682 0x47c6b1906f0702)) (q (w 0x78a14fc341053e 0xdf41c08bcb030e 0x304454442d38682 0x14cc31588811d1e) (w 0x1e9c6058a8f041e 0x259416985e90f0e 0x2a141a089991ad6 0x1d6c5a181e9142e))))) (q (q (q (q (w 0x15ba169c29f02e6 0x382c60f8bb91d6a 0x3d4440e8881119e 0xcee23f85e7069e) (w 0xcec2b7c7af1525 0x285c54287bd1452 0x5cc3ad8b4303d2 0x266414f82d3152a)) (q (w 0x382c7b2433b9512 0x26145dc8e8f1102 0xcec514896502a6 0x2a240618a8f0f7a) (w 0x5cc3ad8b43069e 0x285c5428a950bce 0xcee14f82d303d2 0xe044c282931ac5))) (q (q (w 0x222a3cdc34102a6 0x5040ab814d003a 0x16dc5dc885f1f82 0x307c5bb86271c16) (w 0x233c46985250a56 0x2a4c107881d125e 0x290c3de87af1452 0x1d6c5a1834f1516)) (q (w 0x285c54285e702e6 0xa7c16981e9152a 0xcec3cd89651332 0x40ac67f8cc0803b) (w 0x78c1ae892f1452 0xb4c54a83411332 0x14cc19d879b12ca 0x285c542801d151e)))) (q (q (q (w 0x5cc3ad829f1686 0x61c6998d62803b 0xd0414f833b003a 0x5067cd843a803b) (w 0x192a0f4c3c10071 0x292c445429f8d2e 0x317c0ba81570316 0x2a544cc86a50fc2)) (q (w 0xb4e4e78ce50b1e 0xb4c3518c3514d9 0x33219dc15312ca 0x27bc19d879b8a0e) (w 0xc3c7b6433b803a 0x2076161828f11d2 0x26642b29021139d 0xb4e19d82d30f0e))) (q (q (w 0x362c1698b2f1505 0xb4c6738a8485a7 0x259409489ce85a7 0xcee1e180388253) (w 0x744f782d31559 0x23a63a78a9285a7 0x30ba4c2c01d18fd 0xe44b24a4b8a6a)) (q (w 0x26164c2856e8073 0xc7c556c23711d9 0xffc0f4861d127a 0x19f45368d250bde) (w 0x1e7c3b08f0b152a 0x744f78f9f1526 0x66c4c28a8f05a6 0x1ecc0664c118546)))))) (q (q (q (q (q (w 0x27bc608879a985f 0x2cb48034c11803a 0x27bc69283ff0f1a 0x30d64c282d3003a) (w 0x23b461a87a91529 0x2f3411d8243127a 0xa8c0cd8c11150a 0x2202094c129139e)) (q (w 0x35942f482a39d1e 0x1d3c1718c04979b 0x2a4c041825f056a 0xa243cf875f1116) (w 0x1d041a489cf04d2 0x26645e689651ad6 0x3d840618a950a66 0x1d6c5a182d31512))) (q (q (w 0x2a144c28a8f02e6 0x2592134c1290b2a 0x14cc1348b61179a 0x2a247b080c3152a) (w 0x2d0c4c28a8f05a6 0x165454281730eb6 0x1eac51442698252 0x2a140618a9504d2)) (q (w 0x4a42ca8b431ec2 0xb4c54481730eb6 0x2a52094c985151e 0x2d0c60642698f4a) (w 0x27ba5b0c17314da 0x2d823cdc01d0f36 0x29e429c893d155a 0x7a6107892f03d2)))) (q (q (q (w 0x321a066c79f0199 0x1e7c5494a7988fe 0x7a40668a94955b 0x2a2400e89ef0eb6) (w 0x2a0c4c28a8f05a6 0x222c0a9896502b6 0x1e6c094814d02ae 0x7450b8a84803b)) (q (w 0x4a6074816c803b 0x23a20f4cce51511 0x1d82169ca870f3e 0x18842cd89cf0d6a) (w 0x30c54785650956 0x7a400e82d3152a 0x159425586210b36 0x1ec454941e9803a))) (q (q (w 0x7a4169ca8515ee 0x1ad63528f0883d3 0x1e6e7b4832f2019 0x4122474c02d1871) (w 0x13bc3224985903a 0x20c52444ef89a2 0x317c14582b11bca 0x285e0418fcc8c8b)) (q (w 0xe4408382a11675 0x2d8601f8a848543 0xd048198d472055 0x1e9c5764bcd95fa) (w 0x95412c8676980b 0x30464ce8495181b 0x94c12b82c51f59 0x3ffc8454c35859e))))) (q (q (q (q (w 0x22e44be86b9011e 0x4c12c825504a6 0x422c044833c9173 0x94c00982c5055a) (w 0x26f263fc2c904aa 0xc7c7534c878ea6 0x321c49c4ce7862a 0x3400b879f186a)) (q (w 0x22b44614d378026 0x22b6009800d002e 0x26a46a3c6a510c9 0x1d4c61a89809b17) (w 0x1f7c6854de58ee2 0x1d5431689a51106 0x40a42df821b0a66 0x358c00d89a1136a))) (q (q (w 0x1df43c0878301fa 0xd7c68987b10f5e 0x3412b801706b6 0x21923c1c2530026) (w 0x3400b87df8d62 0x223c7c74d0b8026 0x17745f888a50b02 0x339c30e8c070e3a)) (q (w 0x159432886ed0d7a 0x21e433e89b510fe 0x362c009800d002e 0x1ebc3b089a11a16) (w 0x27041fd858f0f62 0x21fc3c18939070e 0x22b400b800d0026 0x22e469b8de5137a)))) (q (q (q (w 0x4c00680171136 0x1a4c261842a8d7b 0x3400b88c31f96 0xb3e16782c90026) (w 0xd7c61a803f1ac5 0x2674129801304ae 0x1d5c49c44c38d7a 0x5c00680130986)) (q (w 0x1b6464347839372 0x1e0c4d286a90c92 0x130c49c825904a6 0x5c00680131372) (w 0x1ac43ab88788f07 0xd9432888ad98fe 0x130c49c8787059e 0x5c00680131372))) (q (q (w 0x3400988650f06 0x22b44be42cf802e 0x1e0c261893906ca 0x4c00b89050ca2) (w 0x42fa261c9b9001a 0x29e44ca897d0d72 0x1ea44d0820f0bd2 0x35ac3498961025a)) (q (w 0xb3c45184c31186 0x1af44ce889b04ae 0x5c00680131372 0xb3e4828783136a) (w 0x4c49686a5179d 0x26a4432825904aa 0x24144dc86bd059e 0xb3e009800d002e)))))))) (q (q (q (q (q (q (q (w 0x2662261c6d91089 0x38ec4be46bd8e96 0x14cc38e84b5062a 0x22f442b825504a6) (w 0x219225ac8bb1156 0x13a482747838d36 0x1b3c390846c89d3 0x1b3e1078a5088db)) (q (w 0x2692422c5490c71 0x1a9c432489b8d36 0x22e636f864c915b 0x198a167c6bd059d) (w 0x266213ec27d0906 0x1d3c43c46638eb2 0x2f3e3ac888a94f3 0xe52345c5330d15))) (q (q (w 0xe565968b1f1ca6 0x37044cc87511379 0x3832331c663059e 0x2fda61ac3b70786) (w 0x94c26e4c7f872e 0x303c83a44dd84b2 0xfec7a14c879ae2 0x16943f68e0c99cf)) (q (w 0x31bc31583b709da 0x234c4208b770876 0x22ac3928b1f11aa 0xe2c4d7898f19ce) (w 0x88429986ed07f6 0x1fb6343842f059e 0x1fb204dc09b0e39 0x1bb404d8319190e)))) (q (q (q (w 0xb3c1c5822107f6 0x1b9a3f6c687085e 0x1e7c643c64909ba 0x96412982c50d62) (w 0x94c366864c99cf 0x1d8c3ce4d3784b2 0x1e244e08d6b8f92 0x1e261f785dd0dd6)) (q (w 0x263c5d483f31699 0x334444d43f3935e 0x13fc284870f096a 0x1d8c3ce899907e6) (w 0x177416487151382 0x215c1108c470b4a 0xc744be83ef117a 0x1c94276871d0632))) (q (q (w 0x1a443ae88bb1156 0xb3c1cb85010a66 0x5c0069047085e 0x37fc5aa43f38026) (w 0x226e4d7898f096b 0x13b444d83f30f91 0x1e2438e8725063a 0x311c29986210e2a)) (q (w 0x22ec45585010442 0x10bc16783970eba 0x5c0068a630d22 0x276c0c143f38026) (w 0x3f47de817d0f13 0x2bcc4c083611946 0x95c42d885f1fc6 0x263c1298013001a))))) (q (q (q (q (w 0xedc21782cf135e 0x21e466889989137 0x2b84392845d1a6e 0x3400b850d0a12) (w 0x222a4c7c5330026 0xc644c7889b0b76 0x200442b88ab1f62 0x22f445d85a51082)) (q (w 0x1d746238501117e 0x5c348839714a2 0xb3c1108013001a 0x59c349489b885e) (w 0x3400b87ed1186 0x1e7c4e047ed8026 0x21e24d7c5e7131f 0x263c4dc49db8eaa))) (q (q (w 0x1fb44aa4a519136 0x23044638a510bde 0x3444d89b9135e 0x19d23f6c013002e) (w 0x4c00680171a8e 0x351a4d7c25904aa 0x2946009800d002e 0x2944606879f177d)) (q (w 0xb2438a87ed135e 0x263a164c89b1372 0x1fb64d786eb0f22 0x1fb44638ddb131d) (w 0xb243158881165a 0x14cc009800d002e 0x26e421782cf0442 0x34b44ed42c99136)))) (q (q (q (w 0x10f401783151332 0x22344208c350876 0x94c009800d002e 0x10bc167822104aa) (w 0xb244de889b1372 0x1fb43308c6e8fdb 0x3400b82c9137a 0x10bc16782210026)) (q (w 0x230c6ec89548593 0x95c00b83fb07fe 0xfbc12a8013001a 0x30b464389a48cc3) (w 0x29442de8c0d08f6 0x19844e0879f137a 0x94c16287151332 0x10bc167822104b2))) (q (q (w 0x1fb616483f31352 0x26a43f6892d10c9 0x954009800d002e 0xb241f984ab04b2) (w 0x230c1c58b1c8fdb 0x26041af8fcb01fa 0x4c0068257002e 0x11fc21782cf04a6)) (q (w 0x10bc16782210ea6 0x30c4e0879f137a 0x1fb416483ef07e6 0x26f46738a7884af) (w 0x19844e087150f3e 0x95c46082c907e6 0x21940098017001a 0x95e0098017001a)))))) (q (q (q (q (q (w 0x96412982c5190d 0xb263a38a62858b 0xfce4d287df0589 0x4c006801713b5) (w 0x5c82646619332 0x1fb64cc8013001a 0x1fb43d98d0b0589 0x198412b89890e2a)) (q (w 0x1974244865a84af 0x19864568c108913 0xb12088c1110eb9 0x1c543b88a790d5e) (w 0x2654009800d002e 0x25f2162c7ed04ae 0x5c460858b1746 0x26f48328013001a))) (q (q (w 0x1fb412b8995058a 0xfcc3a789bc84af 0x4c00680170e2a 0x413412b89a10f62) (w 0x3400b80131332 0xc7c10e844084af 0xfce2a6841a858b 0x231a3f6c5870af5)) (q (w 0x2f5244dc2770cf6 0x2642456c58902aa 0x136426f874b0f62 0x24b612b888b09a6) (w 0x116422b87ed0591 0xb2649688a104ae 0x47c0ce808910c9 0x235441690a91272)))) (q (q (q (w 0x4b40ad88c31712 0x405c46f85890afe 0x81c101820b1e6a 0x181c30488a312c2) (w 0x115c26f82c90bba 0x95c22c84d309b2 0x413444542c983fe 0x15fc496c58f0c0f)) (q (w 0x262612b845908ae 0x26224c7c74b1115 0x8841078f3517e2 0x136426f82c91812) (w 0xb262b2825709a6 0x222a4c4c92d1e69 0x1e7c82649958ea2 0x23426449a99116))) (q (q (w 0x26a43a388a0935f 0x368c3ef8c369383 0x136422d888b0eaa 0x115438a84df09a6) (w 0x26444d487df84ae 0x134c26f84d91382 0x276c44549a984ae 0x276e5e789389383)) (q (w 0x231c3758d471d59 0x220459690ab0f22 0x162c43f85330c56 0x18842f7861f0a76) (w 0x95c26c84df08b6 0x228c4b083ff0592 0x1a945244a519352 0x2c763588a7895c3))))) (q (q (q (q (w 0x22845c4c8650ec2 0x294460485870f62 0x95c26984d909be 0x2b8456488c694a3) (w 0x18ac440886504ae 0x162c604887f0a66 0x160c2bf8b810bba 0x115c26f8a5102ce)) (q (w 0x95c22c84d309b2 0x29464d488a30592 0x21546ed86eb1135 0x95c22b845b1bd2) (w 0xfec21f8837165a 0x209c1b8489b8716 0x89c58a80aa904f 0x366c6bb90170b66))) (q (q (w 0x1f7c413883b110a 0x93458c88df1272 0x17842f5887f1116 0x3024096816b0b16) (w 0x17743f685830a76 0x137c22788630e2a 0x116426984d908ae 0xfec0b982c904ae)) (q (w 0x230c1c589a91146 0x19ca055c86514a2 0x376c37588c70d4a 0x95c22b845b0f22) (w 0x21fe09688268fbf 0x15fc2c38c4b1811 0x1ae44d7487f90fe 0x2ddc43f90d30b16)))) (q (q (q (w 0x237c3ef88cf11a6 0x2194055889b063e 0x294446183fb0716 0x136422b845509be) (w 0xb2412b845909a6 0x2ae30389a91146 0x26223efc39706e1 0x137c26c84d30156)) (q (w 0x47c80b487f84ae 0x22841e183c91272 0x22412187b1033a 0x10fc18f88df10ca) (w 0x137c6f788370876 0xf0e12b84d309b2 0x1ec44508b1d0dd1 0x263c4c883c3005e))) (q (q (w 0x5540ad861f1186 0x116422b857f025a 0x3cd44d488a30592 0x137c26c84d30156) (w 0x15ea164c87f04ae 0x95c22c845710fe 0x21fc2bf42c98592 0x3cd416483ff17e2)) (q (w 0x137c4d488a30156 0x116426984d908ae 0x230a055c56504ae 0x15940ad8bf1080e) (w 0x116422b857e8593 0xb2649682c904ae 0x19dc339830b0e21 0x1e0c6a38e808787))))))) (q (q (q (q (q (q (w 0x116c22b87870786 0x1e0e12b84d90e2a 0x2ac6d287bf0c0d 0x95c26984df09b2) (w 0x17ac16d800290ff 0x1c945ab85a509da 0x2ddc45590951922 0xe3c3ae88bd1176)) (q (w 0x14e410f86ed0d0a 0x434c2c586068007 0x187c29d84e10a66 0x2ac6d28d9912c2) (w 0x231c16488cb0f0e 0x136443f8c090f06 0x226e12b84df09a6 0x237c1ef87670465))) (q (q (w 0x1c543ad80030f82 0x2ac6d2844f10c6 0xb2446583ef0f0e 0x21fc6048783118e) (w 0x95c26f84d309b2 0x226c461840712c2 0x1d7c61b8a78925b 0x228422a845b0e2a)) (q (w 0x13640558da50f66 0x24e612b84d309be 0x1c7466f8cb521a5 0x234418a82a71156) (w 0x17740f38bdb089a 0x1bb42bd857f0ec2 0x24e43b0867d07a2 0x1ecc3b783d106b6)))) (q (q (q (w 0x116c3a2892d1322 0x2ac6d2845908ae 0x1e0c46383ef0f0e 0x134c26c887f1812) (w 0x101c4b0825709be 0x27020f3c89b1186 0x22845c4875f186e 0x115422d87150f66)) (q (w 0x134c26c80ab1b4a 0x237a1e8c25709be 0x1f0400183df0466 0x79c1a183d114c6) (w 0x226c461840712c2 0x369422788630e2a 0x232c1f787870156 0x30243c188c70592))) (q (q (w 0x137c26984d910fe 0x210c244400384ae 0xc4ed41e790be 0xb263a888a08007) (w 0x181a227d0332015 0x217443e43d187a2 0x1e0e3a788a08ebf 0xb2242ec0a10399)) (q (w 0x137c1e8888b1bc2 0xb2612b84d309b2 0x19ec339828b0d7d 0x182c11880ba87a3) (w 0x18063008ef08c17 0xfc431c75115d1 0x131a43fca9110fb 0x13d47d2489b8a8e))))) (q (q (q (q (w 0x1d2c54144f58e72 0x46409088c09187 0x24b60ab901e918f 0x24e60a681571181) (w 0x262603c80831181 0x3e624c7c07718e9 0x3b8a000c0012132 0x26be09889a9895a)) (q (w 0x31da4e0c1490f89 0x1d45d049db8716 0x29e62e0862c94a3 0x191a570c49b17e9) (w 0x3b62323c6a90db6 0x1d5c56246db8c22 0x2c661618710962b 0x11e03380470301))) (q (q (w 0x73258ed0bb1c35 0x131a078c0e901e2 0x1dda03bc49900ee 0x7da1e6c3cd0daa) (w 0x18ec14f41f7844a 0x2d5e19b82ac853f 0x6ca5c4c3df1e45 0x14442ab41b38c12)) (q (w 0x3604247800e8aaf 0x24861fd89209743 0x28025d1c3fb017d 0xe4c4e14bd58f3e) (w 0x27b6500903d13da 0x79a5b6c3fb16d9 0x28020f3c9871b76 0x17840d34c09989a)))) (q (q (q (w 0x202456481c31676 0x220421884331002 0x16fc6378e97111a 0xffc1fa89330226) (w 0x242411085330d0e 0x22ac6d382f0834f 0x31bc74b8887062a 0x267c0e244318a66)) (q (w 0xf6405384310b66 0x97c4848221034e 0x403c00188050b1e 0x1cf43a1834916aa) (w 0x41041bf868705aa 0x2e6c4fe8a671e96 0x27944ac87af02ce 0x26041f783fb07fe))) (q (q (w 0x30244f88a0113f2 0x27b425589ef0ca2 0x712001cbd51406 0x256450089811a92) (w 0x20043c48826814f 0x4043c688d5119e 0x27946348b6d04fa 0x380c2f58cb70d0e)) (q (w 0x14cc3768e450b76 0x29a0d3c9f913d2 0x30244f881a702ce 0x39142d985ef12b2) (w 0x27b429986ed0006 0x29e4f78bd51406 0x30cc0fb87cb0a75 0x24242c78155044a)))))) (q (q (q (q (q (w 0x27c44c085b3014e 0x17bc4ac85dd1812 0x14cc37680031c8a 0x29e5ea8a0313da) (w 0x14cc3168e5d1101 0x16fc0538932834f 0x27bc5ea8a03034e 0x372001c00313da)) (q (w 0x2564471858f02aa 0x83c11189331212 0x372a053c21b0442 0x41ec0c0817d00ce) (w 0x189c7aa87f70a4a 0x4dc1e58def0c56 0x2f43f540dd8bde 0xc23540bd8a6a))) (q (q (w 0x30244f88a01014e 0xc3d989e68007 0x3e744fa40039402 0x27bc29986410cf2) (w 0x7de26886e4838b 0x3844031812d14bd 0x10c625788e487b3 0x60c760845d1932)) (q (w 0x221c4008b651156 0x16fc637888d1106 0x279c05384ab0226 0x280400189f70f66) (w 0x27b42998c0913e2 0x44e4f781731266 0x3092235c58f1e49 0x3b0464c89850aea)))) (q (q (q (w 0x16fc637888316ca 0x33b4792828b13de 0x12ac5ea89330226 0x279c05386a513da) (w 0x11ac4848a010f66 0x30244f8800313ee 0x2efc7b6411393fa 0x391229dc575103a)) (q (w 0x59c1f789590bde 0x1d043758d091ea6 0xa2c29d8b730cf2 0xf6415947899406) (w 0x26c72283150bba 0x27d464c86eb0d1a 0x1a942558c670cf2 0x279c0538bd51406))) (q (q (w 0x11ac4848a010f66 0x30244f8800313ee 0x372a1ecc9ed0a66 0x3ae4316898720ea) (w 0x1ac3ff8b7711aa 0x3804415882d00ce 0xfec6ca853306ea 0x18ac4c38e028f97)) (q (w 0xc7418c82c0900b 0x20b47d8843b06de 0x1ac259481d9082 0x210c6c18451091a) (w 0x223446a880520ea 0x4ec098881d10b2 0x14cc4fc89e90f96 0x7f2246c3fb1b2a))))) (q (q (q (q (w 0x3d6c187831101ee 0x23540e28b9f177e 0x30244f889ed10b2 0x27941fd89fd0d4a) (w 0xc4fb87b313ce 0x7165ea8a031402 0xc647b5806b0229 0x20047d88d97008e)) (q (w 0x15c40e28841105a 0x9dc1ec85730aea 0x365406e8959091a 0x1e244f28c6907f6) (w 0x1a944fc89e913de 0x279c0538bd51406 0x11ac4848a010f66 0x30244f8800313ee))) (q (q (w 0x6dc4f689fd0a66 0x27dc35287610226 0x270c50087af0006 0x81c6134003968e) (w 0x37665e8002814f 0x192432584f711d1 0x28943c7411384ce 0x7160b38582822b)) (q (w 0xf6603580670fa1 0x3b62063c221018d 0x5d2246c58f02aa 0x2de416244b385be) (w 0x38fa3c4c38b212a 0xffc3c840498092 0x55459f478f8bde 0x17bc104862a8f23)))) (q (q (q (w 0x1d0c1bc85828f97 0x1a64185867686f3 0x1c2c38884950c76 0x836025820c8e17) (w 0x3b2a0f3cd9d03cd 0x1a54570480589a2 0x1b3e1fc86ce903b 0x363242cc74b1771)) (q (w 0x3912471c63b0d36 0x5841c048e5880e 0xf2c77448e98692 0xfec5fb49098bde) (w 0x25667018bf89267 0xc9c6ab83d31959 0x260629285ec864f 0x1e724c2c3ad10e1))) (q (q (w 0xc3c38849878ae6 0x270e1fd8ebc933f 0x1cd631d869b0e69 0xce01984f908e9) (w 0x27968558c0f16fd 0xdc15a87310c9d 0x98c4d886ad0052 0xab4867900493cf)) (q (w 0x1ab4132900b0682 0x27b65c7843a93d3 0xe5c57e83ef0f1a 0x1cbc399907093eb) (w 0x1ab43b087bb0b06 0x2a4410989f493ef 0x28a46b1891513ee 0x3bc28e893d1982))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c5f08b0301d2 0x27a414482831116 0x994375899913ce 0x2a5480583b71362) (w 0x13c07482c88e27 0xa0c5e482ab1e8a 0x2a3c386830f060a 0x1c4e4d882650e26)) (q (w 0x424479c84bb049d 0x1c4c31d869b1e56 0x222a25dc2651362 0x1c4e0748029009e) (w 0x317c81881571115 0x55c0a6888a93cf 0xe8c170887093d3 0xa244fac2ab10e3))) (q (q (w 0x9946b18079176a 0x2a3a4fbd00b1362 0x19f434282ad064a 0x28a414183970eba) (w 0x402c1328f3b1876 0x27de4cc89f7122a 0x27dc4fcc7471525 0x1e1c25d8f6f1512)) (q (w 0x2a5478c89f88977 0x12ee52c89990976 0x42444fbca591521 0x27f613180810d6a) (w 0xe5c1b190331451 0x20040bd818101fa 0x4b44cc84bb117e 0x26ec621417ba062)))) (q (q (q (w 0x12ee131828b0d4a 0x24f4036821102f5 0x295c0908123122a 0x12ec548828b04c6) (w 0x27f64fe8a6b11da 0x266485183a306b5 0x81c4b24a018682 0x222c819815d1452)) (q (w 0x1d4548817b06c6 0xaac35280630e26 0x3e844cc8a01055a 0x279c48a90310516) (w 0xaac35390d082f7 0x21c46514a01855a 0x3e844cc817b1402 0x27f44f390310516))) (q (q (w 0x1dc268847882f7 0x29b452287111c62 0x2a0c33c81e90e66 0x3a4445816919d6) (w 0x40c414583411e06 0x2f2c815826504c6 0x5ec153825d201a 0x26647d088710602)) (q (w 0x1de0bd826513ee 0x2da20bdc547131d 0x41c49f42a784ee 0x34222a3c9f1122e) (w 0x300c6ec49e782ce 0x15f42c0874308f6 0x12647df49f182ce 0x28062af8c1493fb))))) (q (q (q (q (w 0x2bf2501c3a31775 0x3be0778a0301ea 0xebc5dd80e915f9 0x18ec07787450752) (w 0xf2449e40ef8682 0xbb465143a99452 0xa3c0de826b0c92 0x280e07780170c76)) (q (w 0x2146501834110a1 0x9ac32482ed06c1 0x297e3a88a90944b 0x34f40de4a678e8e) (w 0x280c33a8851144a 0xd0431d801701de 0x42e41278d3a81df 0x15846a5485184de))) (q (q (w 0x1b7426d8361037a 0x42e432484a5049e 0x26d2501c00904de 0x2b8612982570986) (w 0x25da59dc75112c9 0xf5c0de4b3f96be 0x11cc51283610dce 0x280c3258649049e)) (q (w 0xa4c22b826f2172 0x19d43398c7904aa 0x95607783410c76 0xdc12789fd08a9) (w 0x18ec1358a250c96 0x19da501c0ef0682 0xd0431d829319d6 0x28945248864944b)))) (q (q (q (w 0xd0431d885101de 0x1cbe397864890a3 0x21441298257136a 0x22ca12ac63b04aa) (w 0x12847df48658592 0xf5c37f86e69167 0x11cc1b08649001e 0x18ec22a80371baa)) (q (w 0x28947d5864a944b 0xa3c50181bd192e 0x19dc7958673181a 0x95445980ef0682) (w 0x137478040ef8c76 0x1254428800d04a6 0x3be31d825501de 0x16aa12ac2571369))) (q (q (w 0x11cc45c428f8ab6 0x3d022d5c26f001e 0x32ba428c1ad0c06 0x24aa45cd02b1982) (w 0x5a46994a03840e 0x78c5268cc4944b 0x1a6c7284b478682 0x48c4324b6981de)) (q (w 0xcc3264b6d8236 0x1a5c5b489de96f3 0x245a077c0ef0d36 0x3f0a5b4c915007e) (w 0x82c4b44b8f84d6 0x1d4c5524b9f91e2 0x2f263a88ae4976b 0x2f56548887d1545)))))) (q (q (q (q (q (w 0x2f86548803f1545 0x13e627d84f915e1 0x13ee5df82cb0edd 0x1154432869f0991) (w 0xa1c581445588ae 0x93c7698a410cea 0x1a7e350863b04ca 0x2bfc81b8bad1115)) (q (w 0xb225fbc225023e 0xd8c137835d068a 0x1b6435586489807 0x26d412c82531813) (w 0x165486b425784ae 0x4fc64049b58462 0x303e0d581f8981b 0x952608cdb104a9))) (q (q (w 0x1d2c43e417182e2 0x24e60ad893890fb 0x18ba246c6110919 0x2b84243425784ae) (w 0x18be11a876a890f 0x18023b5c69517e9 0x8d41f946018ab6 0x103e20788b887e7)) (q (w 0x1b5a45cc54320d5 0x3f647e046d78d82 0xb3634382cc97eb 0x13ba60ac3891d6d) (w 0x8f419344ef89ee 0xc9e7ec8b46847b 0x10a5a3c2271881 0x87c05e4043857a)))) (q (q (q (w 0xaf676d8e72817b 0x2d2237ac38b0de9 0x10c18d45158a2a 0xc6e38f846c8087) (w 0x3de2020c6810081 0x1d6c43e446d8716 0xd2486288648d03 0x23746548b568e3f)) (q (w 0x21f631d8ea304ca 0x2f2a5a4d02b1ea5 0x3c43246bd8d7a 0x30960d681a916af) (w 0x18ec7fd82651c91 0xb439882b4984f 0x994613869f0c92 0x1a7e43e863b1ff6))) (q (q (w 0x2392398c2c31a71 0xfc543487d8bde 0x4ec08048e59532 0x2b52616c1830302) (w 0x372c75c4ad58a56 0x30b403580671b06 0x16f4110885f099e 0x27ea61ac5bb0b6a)) (q (w 0x1ac03387db0202 0x1c3c7bf49fb985a 0x75a163c2c70596 0x192a616c5d307ce) (w 0x312e34c8c4188e2 0x2dd21cdc39b06e1 0x1daa5bac63b0d32 0x18ec3238015093e))))) (q (q (q (q (w 0x5ee051817a8ed7 0x10341e980a103a5 0x1ac45ff4415882a 0x29dc0028a6f165e) (w 0x29b477687b114fe 0x3b1a5ffc9cd0b2a 0x313610983fb13da 0x343c0cd80530365)) (q (w 0x55445685890462 0xca62a883288367 0x2062456c03f1511 0xc3c3864c6987b2) (w 0x59424e81fb0a42 0x2db404f8c2c98ef 0x31e611f8d8f10ca 0x18162a186050c71))) (q (q (w 0x2a22640c8ad1535 0x3f5c0de4c878e96 0x3d4a648c741068e 0x2c636816f14b6) (w 0x224644884a882df 0x2a4a64cc6871f45 0x3262656c6b1199e 0x416c4f04caf95b6)) (q (w 0x32be6578a7e997b 0x18ec0898c2718c5 0x1a947d1868d1586 0x2b6c38a8caf159e) (w 0x2a4c65e8a7f13c2 0x19a63108669154a 0x28261fd838b1411 0x19a42c38cad0ec1)))) (q (q (q (w 0xc7c4e1466993c2 0x223c6814cad843a 0x81c64980a6995f 0x32f6096816712ee) (w 0x159e34d863b0acd 0x2b3a456c8ad14b2 0x273c4568c9d0ace 0x1d1c2b5856d0822)) (q (w 0x25da2b3c13f071e 0x15b61f783ff104a 0x2096145909d2021 0x2b0c2278c631525) (w 0x113e57289bd0cfe 0x146484e853b1f09 0x1d845b98b95217a 0x1eac3a083471636))) (q (q (w 0x87c5fd48ad8516 0x23404788fd124e 0x1a344338a7f154a 0x4b456190bd1ed2) (w 0x3424824840b0656 0x22b40dc8f531692 0x2bb42278acf0516 0x19f44de8ae50f56)) (q (w 0x6e63de8669156a 0x19a4205c74b15d1 0x13440048b4e889f 0x219e31d83c31c36) (w 0x113c55a85e71809 0x1bac39b48ad8816 0x11ec770867915da 0x2ad45868b2d0ad2))))))) (q (q (q (q (q (q (w 0x22b4205869d089e 0x226e237889a8ad3 0x47c4a7821b1b25 0x47c439844f156a) (w 0x2b3c0618a7e90e7 0x2fee2cb90d6915b 0x2282602c6b1199d 0x2e6c06283490226)) (q (w 0x4e44bb842316c6 0x40d46674349825a 0x318e3de840a9737 0x2b0c31d8113184d) (w 0x29fc343868d159e 0x2b0a64ecae50cfa 0x1a8c81a8acf0cfe 0x2e6a662c9bd011e))) (q (q (w 0x220478788fd011a 0x249c09f856b161a 0x318c5728c9d198a 0x6e45768a1f0bce) (w 0x113c55a89bd0f56 0x1d64002840b0006 0x22520dccadb13c2 0x3c345d38b6d04ba)) (q (w 0x1d548228ac29737 0x2b6c0028c9d1e4a 0x278420587590006 0xb1c2688c3898c7) (w 0x2fa484785dd2046 0x3ac1a480c512ee 0xcfc6af85bf0532 0xb841f68927129e)))) (q (q (q (w 0x34ac7858b0310e2 0x1f143ee87391a62 0x2ad40dc8a3b137a 0xac417f8c9d089e) (w 0x19fc5618265056a 0xc5728c63159e 0x1d64002867d0816 0x287a075cadb13c2)) (q (w 0xedc17687891aa2 0x253c327835b0b7e 0x23f4260834501d2 0xb247998b6d124e) (w 0x1f4047808d0ec2 0x9943e280eb010e 0x318c567867f1586 0x19f44de8ae5193a))) (q (q (w 0x6e451d8adb000a 0x1d64001844f156a 0x2b3a075c40b13c2 0xa7434188810ad2) (w 0xd7c56182230c56 0xd1477e88fd1ba2 0x2bbc0448a7f0232 0x264c1fd8927011e)) (q (w 0x6e451d8adb000a 0x3ac3d38aed0bce 0x102c3ac89e10006 0xc9a14ec44f156a) (w 0x2cfa0c7c18b031e 0x1e9c5768bf5211e 0x21c51d892701d6 0xc0dc818f0b36))))) (q (q (q (q (w 0x287c3b08565089e 0x2b6c002867d053a 0xb1e4f0840b0eb2 0x253c57e85bf1c2d) (w 0x2284163811b01d2 0x166c110808700fa 0x287c3b0818f124e 0x1433e8565053a)) (q (w 0x179c0dc8a3b15b6 0xc07587a715da 0x2ad4205875913c2 0x179c6c9418f889e) (w 0x16fc7f5894e853b 0xe041f78289053a 0x2bb42278ab515fa 0xd044f080eb0f4e))) (q (q (w 0xa7620587590006 0xeb4583824b03a5 0x10ac2638b271606 0x35841448ff9183a) (w 0x228484790850a46 0x253c44081230c56 0x15ac2d985bf161a 0xa7409680e917d2)) (q (w 0x1e9c57685e7137a 0xc1a0818f01d6 0x2ad40dc8a3b0442 0x159422781730b36) (w 0x2b6c002867d0ec2 0x92e4f0840b0eb2 0x36b421e85050085 0x234c49783ff0f1e)))) (q (q (q (w 0x25dc2da85bb1082 0x423c5f4887518e2 0x29ac09683b70ad6 0x12ac1258bf51776) (w 0x29940b982210b36 0x1c540dc8a3b0aca 0x3ac3d38aed0bce 0x1d84001844f156a)) (q (w 0x1d6456d80050cfa 0x6fa021c9e10816 0xd945fa8a6b029a 0x10c493856d10e6) (w 0x179c0dc8a3b0682 0xc07587a715da 0x2ad4205875913c2 0x179c4394043889e))) (q (q (w 0x287c4c9892707f6 0x3ac3d38aed0086 0x2ad420587590006 0x6fe0dc8a3b089e) (w 0x29fc2cb88911c31 0x98c5678ac30d06 0x3fe447589b704ca 0x2904667424b8cfa)) (q (w 0x249c0df824b1e1a 0x63c0218a1f1326 0x28ec07587a715da 0x1d6400180050372) (w 0x113c55a840b13c2 0x442001c56515b6 0x301459740438412 0x102c5498003154a)))))) (q (q (q (q (q (w 0x163479340eb9526 0x3ac4f0418f82b2 0x6fe24984ca81d7 0x29e2125c28b1305) (w 0x17942ef84cf1b0e 0xef4709429d953e 0x2ddc846829c858f 0xb9441f82790693)) (q (w 0x88409f83191f62 0x4fc1a4883e84f3 0x102e09f877a8693 0x4202227c3ff1211) (w 0x124e10d83c90b8a 0x3caa282c9fb099d 0x166a2b4d0870aea 0x97c52b456d8aca))) (q (q (w 0x1a6c13086448d07 0x244016826c8ef7 0x424419682e3097e 0x5d4130877b055a) (w 0xa2c795869b00ba 0x14cc2e28eb2897f 0x60409a81008ef7 0x133c42f83d90306)) (q (w 0x14943154101825e 0x2b544c08100825f 0x47426241018bc6 0x27bc06e89fe898b) (w 0x375c83d845281bb 0x17a41048b090272 0x178e2c6879088a7 0xa62080c2090201)))) (q (q (q (w 0x4ec0bf45e980a2 0x1e3e7c988b482ff 0xf640bb839b1031 0x144405d41779b2e) (w 0x38406c84f30aa6 0xd7205dc0b100e6 0x2b22a9c3450232 0x24e457e40ad89e6)) (q (w 0x330406e44f396b6 0x21ce46e80dc8f23 0x132a1efc3df01b9 0x1a547514875a126) (w 0x10041d046958c76 0x22462df8a928743 0x23760ec81511909 0x368a475c7531585))) (q (q (w 0x1482484c6170c22 0xc0c07040d181a2 0x34c29043038a86 0x34e56287090626) (w 0x382068c05301a1 0x21e4027805b0a2a 0x14564c98a988627 0x1c2654c803f1dbd)) (q (w 0x242654380a31212 0x260e543874b1581 0x6a46ab83131b45 0x7e460781fb035a) (w 0x242404f80a3044e 0xc4e4d280a1081a 0x21e43b6834b1a29 0x2c46d181bd07a6))))) (q (q (q (q (w 0x103418980b7016a 0x27c05180a1134a 0xd2c0e58d148627 0x6f443c876d035e) (w 0x2dc05a80b11b46 0x27c05180a1134a 0x262c06941af9212 0x284c54c83031552)) (q (w 0x594027805d00b6 0x4b46d1887902c6 0x7ec0d681a9037a 0x26940d781f9181e) (w 0x27c05180a1044e 0x34e1898a2f1212 0x23740b285151235 0x143c2a180611552))) (q (q (w 0xc1c18080d101c2 0x284c51781bd2032 0x26947f08ac5201a 0x6be0b2870881a3) (w 0x403406882cb189e 0x7d2068c9a51fc2 0x3446d181ad035e 0x2a1c04f80a3044e)) (q (w 0x28406983131212 0x7d40af870881a3 0x89c06888790352 0x346484809f150e) (w 0xeac07d81c90b61 0x6f443c855f075e 0x2d405881ef1b46 0x34c06881f1016e)))) (q (q (q (w 0x284051809f1212 0x1d6406e40d1934a 0x8846328d7681a7 0x1d4c06e415f8716) (w 0x7261cb8f4c835f 0xdf468484bf0361 0x1d4400141b18516 0x1ef453d41cb807e)) (q (w 0x7d603d8b0a83e3 0x7d4189c14b10c9 0x32e43a78abe83eb 0x7c43de87b315ca) (w 0xf4e0e58a8e83e3 0x2a9425fc0031525 0x2a3c3d98bc88a2b 0x16c63ac8a8e8abf))) (q (q (w 0x145246ec7530a29 0x1d4c3344909a0a6 0xa661838298934b 0x157a4f7c7510a29) (w 0xfc547455f8f7a 0x38dc0c7886493ff 0x1d2c547418f810a 0x295e2af8ae31483)) (q (w 0x4520c7c58d031d 0x4dc1c784070bde 0x29960479034822b 0x29e60b4816110c9) (w 0x1f8e06e87e31ee9 0x1a0648a8681122d 0x145254fc74b1529 0x1d2c49e4aef8e8e)))))))) (q (q (q (q (q (q (w 0x1440278382960f 0x2c2e3a58a6c9613 0x24f2593c0eb124d 0x2a1259fc5bd0b8a) (w 0x2d8454b4bc98e96 0x1c441618eee96c3 0x303e0698a0c980b 0x303c31d8a231389)) (q (w 0x303c2c58970981f 0x9bc7774c0f9a22 0x30dc37384750c92 0xb0c14884a509a2) (w 0x18ec14a86750ce6 0x28346078fde8523 0x3fec6ae8c26981f 0x110261bc6970c76))) (q (q (w 0x163c28a47298e52 0x32444124c398ec2 0x1a5c6ef87332136 0x280400c4c638c76) (w 0x319600e89149403 0x1f8261ccc39124d 0x237406e48039006 0x32463a88a8e990b)) (q (w 0x3cac40185690a75 0x1a5c31d828b1e36 0x15a66318f1a8a77 0x318e60780ef1cad) (w 0x1f12239c473001d 0x19a264eca970bb6 0x19a455a4cc1835e 0x1b1628c86c4998b)))) (q (q (q (w 0x24da668c7511451 0x28a44ae8a2b0402 0x27f438f4201921a 0x15a412a853b0362) (w 0x1a5c6078c631ede 0x12cc35a41b18c76 0x427428c84bd1d56 0x1a9412a8b730cea)) (q (w 0x57422d44b38516 0x1a0c16f8c1d112a 0x14ee3a08f530516 0xcf463684791f01) (w 0x954222853b201a 0x1e6438884d10516 0x14ee3a08d3d1ea6 0x9545a489c104e9))) (q (q (w 0x9743d98c848ad3 0x5740748569183a 0x3da41568bdf08b6 0xa2c69e87990a76) (w 0xe4c3f08cfd0d46 0x1d8425987411ea6 0x5d42b4453b8d4a 0xacc07482df0602)) (q (w 0x12f40b78a490d6a 0x3d4c29d8bc50932 0xe4c3f084b30e82 0x9543b086a319fa) (w 0x200a0b7c28b0d4a 0x5d63a08b730aea 0xa2c83e879906fa 0xe0a259c6a50ec2))))) (q (q (q (q (w 0x1d84145837d02ea 0x119405241758d4a 0x28b45388fe90722 0x3747e48919150a) (w 0x324c7d840a58b66 0x17bc30e453b8722 0x244c49489010d1a 0x301a2b4c91b1246)) (q (w 0x28a454a89650722 0x7fc05285690eb2 0xc401a81b7039a 0x1b943c286b50bae) (w 0x30743e28081075a 0x11144388a450856 0x12ec7b480dd062a 0x2cbc3f68bd714f2))) (q (q (w 0x1bac1f7828b04aa 0x267c28e84db09a2 0x3424096873f0e72 0xc3c5df8b730e82) (w 0x6c40b784b302ea 0x2d7c4b540358d4a 0x1d3c052ca99158a 0x28ac1b48a2e8857)) (q (w 0x136e5198a37144e 0x248c48f8369122d 0x136c2158b451236 0x1dc1ad82df201a) (w 0x1ec433486210eb6 0x95422288710b36 0x2dcc3a080350516 0x5d4259830f177e)))) (q (q (q (w 0x1a940d8816f0ec2 0xb7e3d88cc080ef 0x28a21b4c1e914d9 0x1dc16f442b89b6) (w 0x6c40b787610b36 0x37a01ac0350d4a 0x1de60e82e7088e 0x6f413a83a31e05)) (q (w 0x29240ae80e900ee 0xab4159804f0122 0xa2c12a80351ed2 0x34244cf851f1c62) (w 0xc3c5df8b730e82 0x6c40b784b302ea 0xc45a540358d4a 0x92c1598a49148a))) (q (q (w 0x54c0c4818b02ae 0x342401a864518be 0x38c428f8b730e82 0x12cc187899f177e) (w 0x1a943b0828b04aa 0xd60d8816f02ea 0xacc01880db1489 0x6240c590850496)) (q (w 0x9543228c5f02a6 0x151c29d40318516 0x176c60d8091922e 0xfbc16f87c5193a) (w 0x954222831502ea 0x10ac06e828b02de 0x1ad406a80cf01e2 0x30740748bbb04ea)))))) (q (q (q (q (q (w 0x4b4636816d148a 0x954438828b088a 0x338a067c16f02ea 0x1a3408385370422) (w 0x289c517893711ce 0x24206ac90d146e 0x1f1464e85db1fe2 0x73406e80d505be)) (q (w 0xa4040802703c6 0x296c806908500c6 0x33c0ae81ed03ca 0x95418a844510e2) (w 0x4b423d83ef0516 0x1294287851b0062 0x1d840ba805d0aea 0x2a0a013c6a502de))) (q (q (w 0x355424040918ea2 0x2a02067c09103d2 0x246a06aca6f1aaa 0x2cec06a80cf014a) (w 0xbec3e286690856 0xbec3e240cf9c9e 0x9d40678637048e 0x115c0ae80771692)) (q (w 0x9c7b482ad20a2 0x5d414582550062 0x146c28784d1025a 0x1a943b08575094a) (w 0x3312013c05d02de 0x317c2cd40318ea6 0x1a943b0825508ae 0x97c322407782de)))) (q (q (q (w 0x1ea4211807718da 0x15d439c80271efe 0x3db458d857900ba 0x5d401a8bc50cea) (w 0x6c4145816f0ec2 0x2aa013c6a504aa 0xd617d83e715fe 0x283203bcdff0e31)) (q (w 0x6c450980cf8eaa 0x3192013c02701ab 0xf1c40f40db8ea2 0x6260d88c3c82df) (w 0x7a649e803f127d 0x399a108c42119fd 0x2fea013c0270362 0x3312045c08b045a))) (q (q (w 0x6c455487af0e9e 0x1ccc412424b804e 0x2a0a12fc28b0cea 0x1d4457b42df86d2) (w 0x9c3dd824a85cf 0x17342ea8c9e8497 0x1ccc7b4845686d3 0x1a747568b731166)) (q (w 0x354474824b004e 0x28ec0d890268857 0x111601387bd0f5e 0x1206013869d165d) (w 0x1d84512845b04bd 0x9c34e83410976 0x97e06a828b11d2 0x12964f387410855))))) (q (q (q (q (w 0x6c406e825f05bd 0x1e6c52444b381aa 0x259c0ae816302ea 0x1e9c34e899d2042) (w 0x5d606a828b004e 0x5d44cc84a512c9 0x92c14584b30676 0x6243a8844501aa)) (q (w 0x32f418a8f6882eb 0x34241c8810f1492 0x1d0406e8a930576 0xa2c215825f11d2) (w 0x2a94240892713c2 0x35434e8175137a 0x5d622280270f5e 0x62601387af097e))) (q (q (w 0x1d8412586210b35 0x36a125c0270d3a 0x35606a818902e6 0x92a0c4c74f1285) (w 0x3560ba856501aa 0x5d649e81231b11 0x6c467d82e70a29 0x35606a80270f5e)) (q (w 0x1d4401387a7152a 0x9c38a80d519ae 0x3560e58aa6804f 0x1c4470d84d121b9) (w 0x30fa0d8c63b177e 0xb43ee424b850e 0x18ec6138ffb1446 0x3744f1825f8d2e)))) (q (q (w 0x3c9219dccd90eb2 0x278c06a833b0b16 0x131403984588677 0xcec54a4195832a) (w 0x1eac6688a3a8677 0x10ae3cf80270716 0x28a2222c1730ad9 0x1d4c25f44818396)) (q (w 0xa72252c34f0206 0xfc45478a8b103e 0xd94503843b07ee 0x22343ff883f0442) (w 0x4fc75c81cb1002 0x4b3804e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,465557787682868470582723969438175105310739),(1,138546787311701),(2,6235476935654773530676),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,136901479833684),(18,106691098164737344025075717),(19,16711999542),(23,1376313),(24,138555175993397),(25,13423386765),(26,626462646319689254757636907073),(28,47757255784667922332876853),(29,5111761501465224958596606862622853),(31,16979255381),(32,7261795921103104352243127010140167),(33,299612925157292575807024316436),(35,84627500849881825581146119),(36,108210298305266000912113671),(54,900799095948648457),(56,21763099804354644795244548),(59,3568292113984791155454160513537519604778573856),(66,7969898762884168753285),(69,9187383872848443678865),(72,14362320982),(73,1031423832416821381),(74,6715317457704702353462),(75,99136086640974748669124625),(76,1013431426018943123),(77,18777576763039185704515063686598361120),(78,386605299501656585157741767432309592686596),(82,76775202224683752536678425),(83,96718751334929821528743961),(84,756683907134595081),(85,7932757550916841644097),(86,941346890590560388),(93,39881383628527908515178591336019402887),(94,240188175608732309326825422865),(95,38387564200851427920691238),(96,16711688360),(97,4685981958111478079561),(98,124807321936022),(99,170158797699022534937725346075079180754961),(100,1144014372185055295),(101,819741999438700567),(102,140204443336757),(103,12214640694),(104,8412431456273702166628),(105,1474645),(106,139652339056725),(109,136901479604248),(110,1474612),(114,75566055071195379099197599),(117,16912687228),(119,127008962437301),(120,6936696433976968110220),(123,100067639189659),(124,116010960257179),(128,58491711151697928791387780509860093977),(129,9335092931772841107481),(136,36573843218329037118291988),(137,76171182117838041390588037),(138,4686017983607143129113),(147,98966516727957),(148,7895918115861831000198),(149,15089945617330784911409),(151,12986944728737727979552),(160,38386863053418398359158816),(161,136354743648341),(162,2515281262251981731506388558430236),(164,9334867748498441519252),(175,2292152473388247490218667104722969),(183,123617277219031559224901678),(184,127558852305022),(186,815233455163605020),(187,28317776262155184692762592952390481968274702770185),(189,61964864567030738534408327),(191,84627500849890621204365319),(196,125354795573276),(199,8855405539813536039065),(200,170982581846078),(202,35893435875760034625076810092987433105),(211,314470925933356882029019906080),(215,1474685),(216,2832539045850401072616812236083396202278011048),(217,68010010381126071458455705),(218,544759509646406076895413289100),(220,1135013217291657301),(221,96717496956336108350971925),(222,102266259734690),(223,70125667467950870095790215),(226,8191322758108935544991),(227,62870636581021727692275848),(228,13872496541111801094169),(229,712789),(234,7564052382712138514580),(241,99517749108884),(243,267919558568477607174841064820129045995182326215622688),(244,139102583488540),(245,557121078272726585324201902213),(248,1121502420355907656),(250,594276508267553502920076091524),(251,1080994217999327404),(256,529896371083358032262706233400),(262,32039153918684608174850087),(264,1148544910854865071),(281,58337681405932862709162129),(286,544751954487240799467821211788),(293,8892375605650314879145),(294,279796514173059892656782622737),(295,8560320698774136848533),(296,846776246755074181),(298,1966243),(299,9335083936124767641753),(303,9187519006128783925417),(308,139101173956692),(310,8707908163811694452869),(312,5132024103121443053809331965591684),(313,34155733486830477845659665),(314,1026919682631049348),(316,1393950400152250763834673875405440948430561305),(318,108202919607636518232317959),(319,1324087980348203014),(320,1324114368627269638),(327,1139534965237276850),(328,41875550234859311318177533112903712936),(330,71939646596776408078729384),(331,1035923583082487942),(332,1035932929870848134),(333,1080990367828877417),(334,8276094665860639745236720230613024),(335,1121523316177797284),(336,255041944922882352690147565590),(337,1589827299619561545),(339,1044962122310475815),(349,968374537145360519),(350,4665489063924366819391797042790548),(351,139104932053076),(352,307041168527758110209454997532),(354,96718234826097957221376017),(355,309504657153575814756886118422),(356,80273342496881),(358,15237582624166085582921),(359,12886237208),(360,38387195238940657437827097),(361,136904499265620),(363,792374714829082662683344633876),(367,9187505487083564621908),(370,160950945523586523114898718742),(371,1867901),(373,999917878961823879),(375,131957302001805),(380,210015244132399),(381,139100368904339),(385,4564054720894298257203219592708231),(393,8855153311844110745732),(395,999917878962077875),(397,54504919637412299927791182603600052273),(403,864791745917010068),(404,72846082454832482526281868),(413,139654688727166),(415,702645111263600673),(420,29322770549351392047225261630135126036204256174086),(422,837769598330101906),(428,8194885795656482901272291365355549),(436,1139532215585316948),(438,15033172021),(439,11437256077716543168550),(443,9335097462316812542088),(444,8191322751510859112615),(450,67128589932964404224782481017440477216),(457,136903627710633),(458,1022593786930862528104986501190),(461,11437256077716543168534),(464,15385156547615750807578),(466,12138209819673881640968),(468,864776898751397949),(472,105015844151461),(473,124258908332187),(474,75565944255605904046964895),(481,76775645027646455489872070),(485,194072325898302),(486,14020088508101261893661),(488,5030631864864080937448332884230327),(489,16107044951),(492,14647043593583743614985),(493,139104931807316),(495,139101174472756),(496,125357211164736),(505,8302025743298309906577),(514,96718751334932021088870425),(517,97019507009774634582351879),(518,869299742987010207),(519,8449478085502700003490),(520,1540287703248609302),(521,12544240884268099248148),(522,4462608015390717002396293422858385),(525,68010194889103605864071327),(526,1148555357825917087),(532,1144019871287656606),(533,1148554809679749145),(534,13024468731280420044880),(536,500937021014793877947694687402670017781769),(538,21103786617748996414291212758858276912),(545,8560320698774472663204),(546,1008925626965090329),(551,572010485164548127),(552,262470492295739760873408970758),(553,465552803077886753028389880931784568594457),(554,571993587560425658023180025988),(555,896305396087570564),(556,950348591616016516),(557,124804368744580),(565,1121523315238051993),(566,3568500366793346693032449944603238202729480198),(569,1031444175261311109),(570,112163609419908),(571,548888),(572,125358017388676),(576,12885614656),(579,9335092958717990576297),(580,886463599641382996313480216648),(581,68010194893606652984156305),(582,1121516718168203417),(585,37782510891631169438613533),(593,1035945575865450695),(594,126999431913497),(595,1035941177416278150),(596,1035945575865442438),(598,67297846542059583611342566561849425926),(601,2776769486673300601722688209755645641125732372),(602,2576128492272046993798201755557932),(609,1139543212379906212),(615,15053020595190753755202),(617,923326993851793540),(619,15200626076827186176032),(620,932334193106534532),(622,127558718431395),(623,986377388634980484),(624,38387564200849227957657625),(625,65894242622850078675615876),(628,12101532537847171063878),(631,628946386297930151885222052014),(632,594281345004146902877802709192),(633,8449464570305636933718),(634,1139535514053419196),(636,1121523316177870989),(637,76776087835077566113988807),(638,9335083938325132976273),(640,299615645240548861401681559577),(641,13577312602189103489072),(642,3122248622473400868261741403772090590672715801),(643,139104931708992),(650,16913186940),(651,7181353014),(663,111225344864159682825822285),(664,626472622134718654160500687036),(672,62569327548896197049720968),(679,72846340893919642727358599),(681,103366240968851),(683,8855446084306689687696),(684,38386530966984125631946777),(687,16711688304),(688,119861130453138),(691,846844683086724166981721186329),(695,136905371910228),(699,69521167678161807717236870),(725,76473007717344430653874309),(726,1148554809681158351),(727,1139540463332327612),(728,16107044917),(748,138553499295900),(749,1139537711398584407),(753,7933005281333752307848),(756,1035927981531652233),(758,12986944721041146249247),(761,1540281106178498585),(767,105785658223679725256687646),(768,1013430327178879111),(770,68010194893611054184792209),(771,136349240836228),(773,8301967165713808564359),(781,7379400274594278998037),(782,2576145827361938038853907807453232),(786,13023653535211940134932),(791,8301967182756440096913),(798,15436906723),(800,1121527164602982497),(801,972865490711117959),(803,9187564042126802657476),(809,36573843218329037118275592),(811,1474681),(816,69822882408029478682918998),(817,1335320),(819,1076488417469587590),(820,138555177050236),(823,139654889193525),(824,5152281742740121750094793346826382),(832,117657945710616),(837,106390084321065883868069917),(839,1026930674324283476),(841,12282257558),(842,1085494519158710445),(847,5111763977345377464972032626466978),(849,136904701452441),(862,1148522920622260345),(866,9187555032727920631942),(867,279796514173050885457527865361),(868,1121527164602982598),(869,4685981958111276752969),(871,299612925157333124148669898783),(875,37480722248663321169739820),(877,986407080079646870),(882,1080994217999302828),(883,1135039063399170220),(884,136904768757913),(888,279808000370424893023302664236),(890,29319661151891647279530009),(893,13503584176538181550126),(900,125358687682645),(901,76775645059170552631640265),(902,1144046262788341934),(903,1080995317645164718),(904,1144046262788145326),(905,83023128240212),(908,8194885799887981708993058002346016),(910,111225344864159682557190192),(916,2292184664665230442980263334379552),(919,8892407131397664030884),(920,1135012671898640540),(922,1139537714687090857),(923,14093884489946423287870),(943,3006815),(948,1148548761561579679),(949,75264524642111616764641415),(951,1144052860663316666),(956,240188175866946180767973277704),(957,106390084321065883868045337),(961,1134987379439861861),(964,279803768724115273412065304593),(967,13909236875534600028185),(968,869298643609600052),(969,1117003217701371920),(970,15033409632),(997,12987079838375883300889),(998,67297846524725400636117739498574512134),(999,56831149707677812535844777337190285328),(1000,1787965337157812228),(1001,512564606734553706001419346056),(1002,1769972931565568044),(1003,1823994134176776196),(1004,62870636653085369849487502),(1005,1842008532686258180),(1007,93696215424967663081955350),(1009,98966515687445),(1010,160950341060645181805954252820),(1011,11843318661460032880688),(1012,34155954870289456265691158),(1013,84627500890423567606513681),(1015,3318025),(1016,3318029),(1017,3350799),(1018,12987079838376621506589),(1021,3449113),(1022,2109568691251538389290972765913096),(1023,3514649),(1024,3547417),(1026,1144037465621373086),(1027,3350811),(1028,3547421),(1029,3383583),(1030,3547423),(1032,3252519),(1034,3350823),(1035,1139542110049312935),(1036,1783483730447679532),(1037,14499618272979467206722),(1038,1085494519158989007),(1039,1842030525603495980),(1040,148569731631237256790002532360),(1041,3547445),(1043,1896049531741986838),(1044,1085494517078286505),(1046,3547447),(1047,981899631222128785),(1049,1026918033095172228),(1050,58337607564905675761115289),(1056,3547457),(1057,3252551),(1058,68010268698602297154076817),(1059,3318085),(1060,4685909894469454659606),(1061,3318087),(1064,68010157743385838343037070),(1065,1544804498760589406),(1066,15237582597774584889369),(1067,3514697),(1068,689132664724553756),(1069,14942340130748496445506),(1070,56825896815999337094086801),(1071,14610298737421724516418),(1072,3318109),(1073,138555109081173),(1074,131951194325124),(1075,42208100627672544263590085647870116008),(1076,69824827285535),(1077,93696436745360301518741529),(1078,7969709596305985249416),(1079,16912449589),(1080,105016045478050),(1081,1031430430090666036),(1082,61149193859985030140541259505046765672),(1083,1071983720276877513),(1084,1026900988382969956),(1086,38387453493353840409575455),(1087,16643981399),(1092,113260906135695),(1093,80273342496852),(1095,3383655),(1096,1134975282328608797),(1097,3449191),(1098,1040442026183917703),(1101,70126147069782688925884552),(1102,500916249433740747871160036878566971506754),(1104,1134987379439861884),(1105,1143994578694602878),(1109,3481969),(1110,623991300413729154540505931863),(1112,13613989893362535497760),(1115,3449209),(1116,1013429776952729684),(1120,963850593599782998),(1121,14362288214),(1122,3416445),(1123,7896021699202881994838),(1124,14130714927699797540944),(1125,684627416702812184),(1134,16913186869),(1135,657604719426961424),(1137,1040457422433755271),(1138,139103523487844),(1141,138553766740021),(1147,106389641590200916993515552),(1153,4848070369274782622717381442863237),(1156,14362673276),(1159,34156213156237184156049425),(1160,1008886589873487968),(1168,314470925933212749247617097776),(1174,824258248953766023),(1175,572010484359241759),(1177,2576165632588919476965449583222809),(1180,824242854582845526),(1188,29319845709414273399390228),(1193,6235720156976914792583),(1196,65803925514002631188444720421774032925),(1197,12885426229),(1199,626464157218677831915835392145),(1200,711649014467035166),(1208,139102583701558),(1212,18777313061996523439871318722867306518),(1213,1148554810352263394),(1215,7969754636150751002757),(1216,12986944720490987782175),(1217,16644866148),(1218,860284847150874779),(1219,77078245444445487419154622),(1220,7895967656007152246870),(1221,4685909891719199383574),(1222,8412530547011919970441),(1223,62871558931741709610090631),(1224,1117012568181407864),(1225,4685909891719199383577),(1226,80273342496893),(1227,1040449724912705683),(1229,96718751334932021088878623),(1231,1144046262788145343),(1233,71335183677961895713243333),(1234,138555177050165),(1235,1616862092798517342),(1236,1961803823506102849459480448224586518935529353112981749766),(1237,12885893184),(1238,11437274089914821238809),(1239,1961803823506102849459480448224586518935529353112981790726),(1240,1031424932129874068),(1241,8523364128893101547655),(1242,9187491959239500570760),(1243,1085494515534733448),(1245,8560104494653659848837),(1247,15053034108739421585474),(1249,96718751334929271772938265),(1253,139101173907540),(1261,160950341023751693658535149576),(1266,314470925933374897526839713823),(1268,824242854582845524),(1269,15237402453789557317663),(1270,14130498728526183071776),(1271,16913186901),(1272,59487456041162079727955041471888687207),(1273,59848063818106017361830023),(1274,57733181517058012800630920),(1275,16644866132),(1276,16912425044),(1277,8296198800007900205062366265868313),(1279,139104327958615),(1280,8338856175002692501651),(1281,5829873724570430832665),(1282,9408965499558397722799),(1283,1491011),(1284,314467903028403933861705359382),(1291,8264902537481343279200),(1292,1720444883556900943),(1296,1139534415614607388),(1297,76473745600622575561908393),(1306,1720444884026400827),(1312,16107118704),(1317,257520848090801439051752808456),(1318,9408663734191759048854),(1319,1396198901773959223),(1320,8560329678483520364679),(1322,15301812308),(1323,16107708528),(1324,1867897),(1327,16644022392),(1328,116011228913814),(1329,1116972980930379896),(1330,69218419633349396719222937),(1331,2031741),(1333,824258248953725061),(1340,1080982120351064196),(1350,77077544328550300773507217),(1359,17046683769),(1366,140204443664468),(1367,15089828501747556081668),(1374,13577312605488242360365),(1380,1860056472676524126),(1386,12986944723789791436832),(1388,93694961005834403882016775),(1390,32040297616812779986280454),(1392,139103724937379),(1399,16913186937),(1400,1121526065091354820),(1401,14905446628856040898589),(1402,3023169),(1403,15301845076),(1404,2892057),(1405,99517413433477),(1406,104465887043734),(1407,846776247090651269),(1408,38386973693346594202837017),(1409,851279847053607069),(1410,1860056471602651158),(1411,10469974044),(1412,104465886683271),(1413,13422764104),(1414,3383639),(1415,38387453493357689371549721),(1416,3383607),(1417,10367349423391681855510),(1418,139653278580789),(1419,18740416487078581047050260),(1420,1144046262788145325),(1422,70126220951332925597876375),(1423,1720444884228038718),(1424,8412616104406569263134),(1425,124826276893188572544688153),(1426,232759023588502154495438037014),(1427,16912449560),(1428,15237582615368918556697),(1429,8523404687681248616600),(1430,3383679),(1431,136904768675993),(1432,139104931545141),(1433,17046683701),(1434,8449622213886123122823),(1435,1067421288924741716),(1436,139103321440340),(1438,8302007698110253547656),(1439,85770296369245),(1440,977365239832674376),(1441,977347095474798616),(1443,544750442665860970481552769108),(1446,2555846082063747991168796903096350),(1447,623994323909329235074046558340),(1448,4685968444013859799072),(1449,38387564200849228897583136),(1450,14905541226988472623148),(1451,8855419053362740609158),(1452,240188780329896535874450358289),(1453,1031424932129742981),(1454,69277555032128),(1456,139103255052384),(1457,1148518522240098454),(1458,3416405),(1459,13023838211936606199833),(1460,139102583455768),(1461,36997716954740925359774937684685196073509790466052),(1462,1080963426908545158),(1463,227055460081734),(1464,3579091739247999762464),(1466,1040457422434017446),(1467,3514721),(1468,8707894651363813261453),(1469,8486475169636828758163),(1470,14130642861308592652320),(1471,13208440776058035019846),(1472,9187491976835109216406),(1473,1080989263015518292),(1474,8191327264457543114887),(1475,8191327264456335212694),(1476,8855504620655411175605),(1477,11437526296993122934822),(1478,1396151622303997977),(1479,9335083949869669720237),(1480,1076464776828543126),(1481,864776896871931929),(1482,869296994543542434),(1483,756683909819277361),(1484,1121523316176773159),(1485,42374010715938123200496993443794641053),(1486,500954135271504611083693451522241779335200),(1487,8264852992934283845665),(1488,8043748802220925706402),(1489,314470925933374897526504087590),(1490,125356539822133),(1491,77075699505508196780597405),(1492,262470492037476332793191841836),(1493,824256599686299783),(1494,103366241001619),(1495,7933005284632488460420),(1496,631407152995754114171500994708),(1497,972864940955279495),(1498,138552827101237),(1499,59848580340445931772117127),(1500,689132662241525788),(1501,103366375415956),(1502,8560262140434176327816),(1504,3416373),(1505,977365239832690760),(1507,1139510223473713300),(1508,15033376864),(1509,1148522920622260386),(1510,7121267470700840763542),(1511,80273342496821),(1512,36573843258876829008003104),(1513,8191327264457945718919),(1514,16644751480),(1516,9335052421375286984858),(1517,1720444884228038750),(1518,1819512527466643500),(1519,1040442026653720711),(1520,139104865665144),(1521,8560158544446727987336),(1522,1445725306958438462),(1523,227055460081686),(1524,3579091739247999451158),(1525,16643686453),(1526,1376357),(1527,968358042658701342),(1528,689133764974657566),(1529,689133764974641182),(1530,1144014922813980820),(1531,56826192004438012806242388),(1532,65803925514002631188525785215066701853),(1534,11806208974138932191257),(1535,9187491968584946090036),(1536,125357747929141),(1537,8449455562004655816817),(1538,42207857236282629327687354801838260392),(1540,9335137994716479037604),(1541,136897654063168),(1542,26296719400042470800932889),(1544,140204443983974),(1545,63777589254200074196631684),(1546,84628017354219986402648089),(1547,125354526547992),(1548,1121479878420987928),(1549,711652310518341665),(1551,3449175),(1552,1544804498760589374),(1553,886420382019098321365909422143),(1554,72543150154257864512987270),(1555,70126220964844823924514948),(1556,96718751479049957943935007),(1557,3449161),(1558,76472859940697968619978892),(1559,136902150357045),(1560,3137847),(1561,6235715655576512020613),(1562,3122248623636637641182137018831449457473019929),(1563,623997043955529874892924461188),(1564,1135044010865295384),(1565,1139514621721690274),(1566,15302197373),(1567,8892375605650314879142),(1568,8560320698774203957381),(1569,100617461989524),(1570,125354527137816),(1571,36574175444404036694376480),(1572,138548666343448),(1573,8523427210626784854149),(1574,314470017836872968476582715417),(1575,5152281742740121736583994464714894),(1576,125354526810136),(1577,9335097462319832735945),(1578,1139531116677685405),(1579,1139537711398125655),(1580,12618144956902162227225),(1581,9335097462319832735908),(1582,15200689127221835259936),(1584,1139534964633067667),(1586,136901479268376),(1587,1121523316177813670),(1588,2150116177182228783602249391816713),(1589,240188780772618394743259725856),(1591,12987016787981905764384),(1592,3514711),(1593,51083240913905368058355783),(1594,62870046294216368882516103),(1595,345766766297050945559740203866483701432455),(1596,5132043908952739868304146605154438),(1597,38387564205356127059689510),(1598,1139511323186667653),(1599,36573843402994766265679897),(1600,139103657705574),(1601,4868332964281059952614886513688712),(1603,15436030054),(1604,864791195288018969),(1605,103366375415941),(1606,112163609419913),(1607,12214837302),(1608,16107151472),(1610,124523528879920601868279825),(1611,1017933926738911410),(1612,51081285320316932179271753),(1613,6678482549341814923397),(1615,119860593524820),(1616,1531305793096949828),(1617,103366375415972),(1618,160950945523554989120541605908),(1619,1013430327178879174),(1620,1040433780048076967),(1621,11437553318590417256473),(1622,96718751551107551914565649),(1623,1860078462707761255),(1624,16913301589),(1625,257520848017045989605989679112),(1626,136904567349449),(1627,123314344747336099095494722),(1628,136904567234713),(1629,7564052382712339865754),(1631,9150553435095270719608),(1633,136904567357641),(1634,138555176222816),(1635,136904567431369),(1636,279807698323500492044639010848),(1637,279807093712985204193264795680),(1638,38387564200843729929814038),(1639,138553766936661),(1640,12885925952),(1641,9150346253019401756792),(1642,140204443664496),(1643,136897654390896),(1645,14942159953224739758086),(1646,15302197333),(1648,125359358738485),(1649,2109568691251538281200733216997384),(1650,136904701575252),(1652,29319919505384022590332953),(1655,74960337616136971368841336),(1656,1540278906014343187),(1657,314470321470415540720478142508),(1658,38385793097218428873474073),(1659,9335137994713458876569),(1660,72846082459332233862955144),(1664,69521019978091384634785926),(1665,1612380483202383975),(1666,972869339471618183),(1667,7969808689242353901701),(1670,69520245214845787398537369),(1672,136904701681880),(1673,1139510222534189209),(1674,75564874335441879278280861),(1675,71335183677956947709296777),(1676,103366240837765),(1677,52896666541324006669254792),(1678,5131994375935777747448446611333268),(1679,2064505),(1680,105014636109975),(1681,8302003195060381991048),(1682,1080990362929848404),(1683,8855401035659521876039),(1684,1044962122310688903),(1685,124807187701924),(1686,9187509969790390550692),(1687,1031424932129906845),(1688,124806717800596),(1689,1040432131183132807),(1690,108202919607636519171989542),(1693,1031423832416747653),(1695,100617462079638),(1696,1445725306757038142),(1697,2576145825245948775514051426123793),(1698,70126220906302428157116551),(1702,17114800296),(1703,9150485859658302169097),(1704,9408663735841026490518),(1705,136904768676041),(1706,572004985794191382),(1708,71939277553794800009076881),(1709,6494006103054195196039),(1711,85772108734599),(1712,104465887043719),(1713,815235655193903188),(1714,12986944724889504325663),(1715,58830382407709),(1716,7969817686545936883860),(1717,631424382291869182459486142654),(1718,1148518522441425049),(1719,125355601207437),(1720,1612350795918467145),(1721,9408924972110828724393),(1722,532369531816794499237045960839),(1723,106389641527147772022104089),(1724,5172633493913001082869988163313719),(1725,103366241173637),(1726,99136086640987943144554504),(1727,29319587378422851043532808),(1729,14647012062339038109700),(1730,1720444883154198590),(1734,8560329705974398263431),(1735,968373436358566035),(1736,1010197459362789713817104908354),(1737,4685909895569302077472),(1738,4685909893919564873760),(1739,11437260579666835742739),(1740,968380035039142047),(1742,12987079838376621940768),(1743,9150589481488032718968),(1744,84629271876933285769805832),(1748,6383334645262242160775),(1749,1324087980348203017),(1751,3137817),(1753,16913301588),(1754,7969961827575153287318),(1755,9150553421901131186296),(1756,210015244607550),(1757,108211847831768195266109472),(1758,869298644079050780),(1759,17114136696),(1761,9298163434072474353694),(1762,475422778704764485921533329460),(1763,1080990367829262441),(1764,1139516820879220900),(1765,168797668150216573936684183442075429158916),(1766,8486204919017993150497),(1767,12987016787980898795549),(1769,9408974489713611079710),(1773,14093884491596093440062),(1774,5132068668962635908014202881851551),(1776,1139530566855147724),(1777,12986944719391476154397),(1779,1860056472475123774),(1780,314470018906806646048475709472),(1781,9335169515514481582200),(1782,1139540462862303419),(1783,15237582597774652137494),(1784,57430950143215849929097358),(1785,7261652348774667755357265938145318),(1786,999917878961037335),(1787,9372080983420290474079),(1788,1720444884026351671),(1789,11437373169657520111635),(1790,549710667370013839713662861458),(1791,122408425186410819356295234),(1793,119688342092277903713206338),(1794,1589840494832894014),(1795,1004420922860011550),(1796,1148536114761842847),(1799,240188780329855988082560630792),(1800,70126220933327874010955926),(1801,19647332235249631732432918),(1802,7969961829225025052831),(1805,70126220951332925597876358),(1806,8560262142083443769477),(1807,38386973832963681350451225),(1808,7379517332449589927959),(1809,314470925933212750347128668192),(1811,8194885795656482901274490455908384),(1812,1010196854899879905402200621122),(1813,53198639737299335484866695),(1814,7969808679346279424133),(1815,7895918079571503816727),(1817,871608923411475773052359835680),(1818,38219666111918883185151430578186289254),(1819,7969961813278951940243),(1820,54504960150234700186573878032471719961),(1822,11437445232199427612719),(1824,3456759802610970293229149224906298101430632452),(1825,3579082729298489434143),(1826,38387453493361538668937248),(1827,7674638256168252850309),(1829,1148538315999994054),(1830,6678505071188846551193),(1832,1376377),(1834,38386973864497125750399008),(1836,1144031963700273247),(1837,2031784),(1838,1860056472676524094),(1839,136904298528892),(1840,16644374613),(1841,1843368),(1842,100617462005910),(1843,1867944),(1844,16644374581),(1845,1540278906014588953),(1846,16912810069),(1847,1376381),(1848,2064552),(1850,1581224),(1851,824256598411124871),(1852,65288746569249658001080455),(1854,12986944727088997072925),(1855,115457101755155197662339103),(1857,38387453524891684802379814),(1858,8191327264458147291289),(1859,8276094662233603991441753449431069),(1860,9408965504507206557855),(1861,138553498476640),(1862,14093884489946221633567),(1865,1376309),(1866,1121515618656649288),(1867,279807698175895011507852148768),(1868,3568273057008844520987282489614879135558271005),(1869,279805582297411222430007156758),(1870,9335178527112722612397),(1871,1126026915805282482),(1872,96717644530288698296041501),(1874,1085493418036633764),(1876,756691059329900678),(1877,1144046262788145329),(1878,9187550532977523703905),(1879,534855084371945943980223701127),(1884,84628386334138555909193748),(1885,8560320684479680520361),(1887,96716463893624286150385689),(1888,12544222866020157857817),(1889,7933005268139210096788),(1890,7379269648765816537155),(1891,1720444884026400823),(1892,13577884560991651110985),(1894,138551887568968),(1895,1080973868241920017),(1896,9408884439714182586569),(1898,111225344837124888237309997),(1899,13909308950172276285465),(1902,314466089898014497342797111321),(1903,138553766740053),(1905,67132504438017907927222610865932206109),(1906,6235715653377287422097),(1907,11843246591219194896409),(1909,14093884491596093202487),(1911,71335183677961894102401192),(1912,999917878962176135),(1913,1080994217999245484),(1914,9408852905719624155286),(1915,8191327264457945768071),(1916,96717644530285399425548319),(1917,8191322758108935348359),(1918,1031423831812808851),(1919,9335137996365948010660),(1923,67102393472023290648313991),(1926,815247201408360596),(1927,12987016787982039588881),(1928,9335083936124767641736),(1929,999917878961578119),(1930,4464580488032411901977),(1931,96716463925156082222342169),(1933,136904567357609),(1934,1720444884026613847),(1935,11437553318590484504598),(1936,111225344864159680946511889),(1937,1135039063399170237),(1938,136904701575337),(1940,8301940157310452310151),(1942,711647912471830561),(1943,139104932397152),(1944,111225344864159682556985361),(1947,1013429776953188487),(1950,9334863232799689334808),(1955,5172633491494854327299237135769750),(1956,68010268698602297355346065),(1958,1693419987928686648),(1959,84627205701972247712022536),(1962,1585320401457225760),(1963,9335097462319832539309),(1964,500954135271504590834185972977202096439313),(1965,619042261483807790925434208406),(1966,10201538584),(1967,138553900974165),(1968,1121515609998917656),(1969,139104931938388),(1970,136897520074836),(1971,10201374744),(1972,1044931881915957381),(1976,84629271876933286239608852),(1977,1121528810581229622),(1979,136905371910197),(1981,71939646596761015184359593),(1982,119687567288493311217205314),(1983,77078245444448234050519202),(1985,54709649410832983379918876),(1986,963883583378350217),(1987,1071984270166999175),(1988,1012738319093439244299231444996),(1989,972865490711109768),(1990,309519165997544756919495245870),(1992,99136086636478846428848196),(1994,112163609419925),(1995,63475284052849770200481939),(1997,176480139853886),(2000,1040435979809628329),(2003,111225344855152482161532945),(2004,15089914069593136472110),(2007,1540287703248461831),(2008,96717644530288698027540505),(2009,6235715655576511996049),(2010,1139511323186667673),(2011,1661898089072222270),(2012,2576145827361938065877154839117872),(2013,1035941177416278183),(2018,59847953106111429574983815),(2019,13429788191944442880044),(2021,12752183459),(2023,11437373172956122243091),(2024,14905446628856175190060),(2025,1035947774888738918),(2026,9408924972108949561510),(2029,119860593524904),(2030,111225344864159681416372293),(2031,138550679609398),(2032,1148522919883980959),(2034,756690507694350397),(2035,138553498271829),(2038,594280739471172763566899650624),(2039,1265568126448885833),(2040,702640713217089569),(2041,591805161882311353947127013526),(2042,725163654659670032),(2043,819738703185846329),(2045,1040457421158785193),(2046,1080995317645107374),(2048,53199193144132843315757192),(2049,1024107),(2052,12986944728737795022865),(2053,1031427681043259561),(2054,860288145685758111),(2055,569517707998579934007720591494),(2057,140204443525205),(2058,125358687567957),(2060,9372022455321329352886),(2061,6678405983748827086872),(2062,1062977070777655460),(2066,37222765392544992020978127761417830536),(2070,9371648620262064889941),(2071,711647910324084761),(2072,1040432131384615062),(2073,7121294493398921978018),(2074,69218419633349396719222920),(2076,8264965591174996852832),(2077,945851479941213921694813511790),(2079,14362001461),(2081,38387564205356125449076774),(2085,1013428127752904905),(2089,16980295848),(2090,8302007711304795758740),(2091,9224173766658688598148),(2092,9150409306713055330424),(2093,136904298799273),(2094,76775645027646455489609894),(2095,9150287705672744869909),(2096,9187491944945446731924),(2097,9371648634557662142485),(2099,71939609662750368669941926),(2100,8302016732800855900305),(2102,16643981365),(2103,824244503850426503),(2105,138551350698048),(2106,14093884491595690663998),(2107,56825896815999337094086789),(2108,9187564012436163182725),(2109,10330428900450345598981),(2111,12986944727638753157151),(2113,4685968447862754230310),(2114,7342628397935618048132),(2116,1035927981732978822),(2122,12987016787981905371153),(2125,127555161366691),(2127,96718234970215894479208465),(2131,2576138394884560044429112944885777),(2133,115457101755155197461012511),(2134,1842068461975978028),(2140,8560320698774204096645),(2144,631419546256495266526410383522),(2148,70126110225834133247000647),(2150,8264843959344669401113),(2154,1139540462795194525),(2159,13613989894462315626544),(2161,125357748035656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713990 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea414e90ad1735 0x2a3c2cd8a8b12ca 0x12ee0b985650c42 0xa7440f83f704f1) (w 0x12fe1108365140e 0x281c25983bd0975 0x8843288c1106ca 0x1fdc4f587a71e4a)) (q (w 0x72c400888d0856 0x12ce013813f1d72 0xf1c3f2831d151d 0x9c09f81cb0966) (w 0x12ce3d382210856 0x1f6a25dc7a71921 0x1ddc14e85c10002 0x2c4458688c516ee))) (q (q (w 0x20e441f840b0042 0x1b5422089db106e 0xae41e384bb063a 0x4fc1b28a070ca2) (w 0x6110842b004e 0xd245bb83f1097d 0xd94503883f0816 0xfc4163429d8442)) (q (w 0x3f3c0bb80708573 0x281c13c80c70876 0x2b6483d829d06ca 0x223441688010302) (w 0x4fc11082b9097e 0xfdc5b58fd080e3 0x60483d8ad900e2 0x12fc446882d1002)))) (q (q (q (w 0x88415c8365140e 0x10ac0009003027e 0x12cc25d8651004e 0x12943cf851501ba) (w 0x1eac19d85650902 0xc4c0cb40018676 0x18ec0898c3680e3 0xc7c5ac40c78d4a)) (q (w 0x5de3a889148227 0xb3c173869f018d 0x12ac3528771085e 0x1d4c06e8f251686) (w 0x14cc72a42798eb6 0x2fda14ec5e7004e 0x190413a42b987ce 0x36a4158849f1d56))) (q (q (w 0x222c1468fc514a2 0x3ecc4c5812d1866 0x7a447682b90112 0x83c10d822312ca) (w 0xcec5428f61053a 0x3c942358a6d151e 0x1a8c3d7879f0f62 0x9c13c89151526)) (q (w 0x31c17342758d4a 0x1ecc5498f250f7a 0x28a43d98a93035e 0x9d63a881af84ea) (w 0x262213cc3f91c25 0xfc80a83771dfa 0x9d428a86a501a6 0x2da46244275835e))))) (q (q (q (q (w 0x314213ac1af04ea 0x1a94597839304be 0x3a7a13ac1af04ea 0x34a14ec7670696) (w 0x2192069c1af04ea 0x34c48341af82b2 0x640558de084eb 0xae62e7800f002a)) (q (w 0x364a163c1551b69 0xc4e2f78407040a 0x6c21a4c0d31cdd 0x9c1b285ad0e0e) (w 0x124454641b18d2e 0xf1e06989d48697 0x3512205c443053d 0xd7406e442b9a52))) (q (q (w 0x2ecc71680708887 0x190c0554071845a 0x163c71b811f1c5a 0x1a5c59782748157) (w 0xd244844275878e 0x2c6213ac27501a6 0x3721a4ceef0f5e 0x8de11b80ab8156)) (q (w 0x34e13a80d317d9 0x7e213ac3cb11ed 0x21721e3c0b5084a 0x6a41e38ba71606) (w 0xc4406f43c78236 0x38ba235ceab0e22 0xf246264481827e 0x127e00784e28923)))) (q (q (q (w 0x2572252cfe513c1 0x8841048b930352 0x12ee5948c5c8967 0x124649f84911455) (w 0x271a25fc4a10cf1 0x545ab44a5894a 0x4fc1108848898b 0x138e7928e6689b7)) (q (w 0x174404c85cb0989 0x131600c84c48133 0x18ec1488903169d 0x9bc239829e8a37) (w 0x1dbc16582948a77 0xd1426a8e9f09f6 0x219c31d8865169e 0x155214ac02706ca))) (q (q (w 0x2461281cf013e 0x15563798e448a8f 0x3d3a271cd1109c5 0x2e647354569826e) (w 0x233c4168c1f06ea 0x4fc1fd8ec711aa 0x166a1bac02701a6 0x138c06981730f76)) (q (w 0x1a5c31d840a8adb 0x28a401f8a2a8817 0x12441ba82008af3 0x158474f8357036a) (w 0x102c00881fb09f6 0x1bac4cf84d509f2 0x1b1402e851900b2 0x322443382910a36)))))) (q (q (q (q (q (w 0x18c419d8cc5018e 0x1ea43d886370c66 0x9c1b2859b0ada 0x138c06e80d302e6) (w 0xe2c1ba40598d2e 0x3720dac0d3004e 0x274c100c4e3018e 0x3032148c4e30b22)) (q (w 0x1b2433a847b04ee 0xcec1fd81b50dd6 0x2d841c5829112f6 0x1642c88a2d152e) (w 0x18ec27180d3004e 0x97c4e940598d2e 0x37402c85870b16 0x1d54542405989c6))) (q (q (w 0x161c148caa9036b 0x1c221abc05909c6 0xb4c1ab80590eaa 0x161c515405980b2) (w 0x1d440dc42d3945a 0x15945b08059150a 0x192479183628373 0xa54137824f0816)) (q (w 0xa5643385710942 0x1a5c12f87b30f56 0x162c0da8aa90c76 0x9c1b281b9152e) (w 0x37402c87bd09c6 0x6d43df8058836b 0xd9414a859a80b3 0x138c0698173004e)))) (q (q (q (w 0x18ec3de80590c42 0x3743d986970f56 0x2b0a0dac4ab1cce 0x32c46d941b985ce) (w 0x1ef43d980c7052b 0x2a62063c0dd09c6 0x6d21abcaa50e9e 0x3b3c47c40c7818e)) (q (w 0x6d6255862d18de 0x1884271844501a5 0x271a1bac4ab00b2 0x36bc3c544458442) (w 0x3f411380a90306 0x7542ee861f03fe 0x32241d985831976 0x2c0c3758787018e))) (q (q (w 0x325c40e80150ed6 0x37434a81bd0686 0x128458e86410e02 0x138c06981730b36) (w 0xd9425580590c42 0x124631d869d004e 0x1cec68a8b0112ad 0x128463382770922)) (q (w 0x9c1b280c71912 0x5cc2cd83431606 0x12ac31084e301a6 0x1c0406e8695037a) (w 0x3e5a248c0590c82 0x15c42ba84570766 0x325c29d84911c36 0x9c1b281bd0686))))) (q (q (q (q (w 0x37434a863b0d3a 0x34c0b9859b103a 0x1c04255862109c6 0xa7a248c0590c82) (w 0x3412984dd08ea 0x399c255869d0922 0x1c6c6fc82c084a7 0x270c71c8319063a)) (q (w 0x221422f88411856 0x57c42684cf111a 0x281c61a89fb18de 0x14cc1108d9506ca) (w 0xa02248c3fb20ea 0x20541cd836f0276 0xc6418e84cf1752 0x22344e1843b15aa))) (q (q (w 0x12443ff8801107e 0x281c5888b2d20ea 0x8841fd8d9506ca 0x2b546c8862a8503) (w 0xa043fb888113f6 0x273c4ee8d950a66 0x8841b28a0713b2 0x34c644865107f6)) (q (w 0x164063802706ca 0x6dc3b889c70737 0xdd41298e71018e 0x94c6a6833a84a7) (w 0x28ec12f82e684a7 0x3743d780c70956 0x1d444bb449184a6 0x1fec2b484dd92ca)))) (q (q (q (w 0x2eb41db843b1076 0x14c2cd845b1b1e 0x92c4db907900c6 0x138c0b982871052) (w 0x3743d784ab0c42 0x12441fd80d30442 0x1a943d3833b004e 0x12fa125c05904a6)) (q (w 0x1a94756845b051a 0x1fdc2ee8de6897f 0x18c02781831c22 0x13ee14684a10566) (w 0x1ccc27d878310f1 0x46c2cd84bf0dd6 0x92c78680fd0246 0x12ac31084e302e6))) (q (q (w 0x34c11080dd0f5e 0xcec013849107f6 0x16412986a50f4e 0x99439786408497) (w 0x1a9406e80590c76 0x14641c5824a8a33 0x94c06980270922 0x2db46c6859a8497)) (q (w 0x146e1f387c48923 0x1f1425082fb10c9 0x3da433b82b31f0a 0xa1c18287070e0a) (w 0x146a248c4911e1a 0x1286786835d0e0a 0xc5465283f909b9 0x4b40b2804f0566))))))) (q (q (q (q (q (q (w 0x18843e287971eb6 0x4b403044dd8442 0xa947558ca50a3e 0xd6c1fd84fb062a) (w 0x13743cf83e70676 0x128407e8b6d0b36 0x1d0439f866d0cd6 0x9c37584910e72)) (q (w 0x12ac31084e302e6 0x94c35280dd018e 0x34c02c82210496 0x46c25f859a80c3) (w 0x37406981730246 0xa9602c862109c6 0xf9c3e2898706ad 0x78c1ae82cb1ef6))) (q (q (w 0x1ce43a082a51e1a 0x188427180611d5a 0xdd406384ab00b2 0x92c12986a501ba) (w 0xd5e3aa8a2880c3 0x31c0308375945e 0x18ec248864080c3 0x188427180d302e6)) (q (w 0x37406384ab00b2 0x92e12582530d4a 0x92c030838b06e9 0x18606380d3004e) (w 0x10a428e81651eb5 0x12843cc871116da 0x1cfc3a08739061e 0x28a412f83e08497)))) (q (q (q (w 0x37406382538956 0x166c6c784be861f 0x3ab41528d3104c6 0x188427180d302e6) (w 0xf8606e86a500b2 0x46c2cd84fb20ad 0xd0c1d780fd0246 0x1ccc80c8f0d2136)) (q (w 0x10a41f086eb0e02 0x5cc1b287a70676 0x31c255862109c6 0x1a9406e806107de) (w 0xc3c11080270716 0x166a1f0c0d300b2 0x25aa125c4910496 0x1fec2b489770e9e))) (q (q (w 0x1f14031883b084a 0xedc1f382b30876 0x3c341ae82870602 0x190475682a50e82) (w 0xe2c11083e10496 0x9c1b286a5061e 0x138c06e80d302e6 0x31c25580590c42)) (q (w 0xcea125c06107de 0x273c6a687510736 0x5cc2cd8565138e 0x12ac02c862109c6) (w 0x31c069824b036e 0x162187c7a7054b 0x271a1aec0d3088a 0x191a1cdc0c70496))))) (q (q (q (q (w 0x156c2cd41d583aa 0x280400a849e87c3 0x89c0548182888b 0x191c0ea8cbb01fa) (w 0x18ec74f83e1088a 0x16431084e302e6 0x10a40698c890956 0xc3c1ae802706ca)) (q (w 0xd0c063824b054a 0xeb41d783a301ba 0x23544008c3d00c2 0x1bac37f90191d8e) (w 0x92c152802706ca 0xcec1cd80c700c2 0x190461e4061861e 0x18602c824b00c2))) (q (q (w 0x1ebc030824b13c1 0x313419d4061854a 0x1ebc4bd86eb094a 0x34c013863b0c82) (w 0x31c66e8931138e 0x2a64e7805900c2 0x158c4ea845d0861 0x2d9445581830826)) (q (w 0x223444188871002 0x2a44ee853318de 0x1642df80c71726 0x34c03089310212) (w 0xb9c7b240a9939e 0x1c5428c87af1962 0x179c26b41d58152 0x28ac51b824b9652)))) (q (q (q (w 0x1fdc0dd817c854b 0x4fc59484bb106e 0x17ac74c41bb87f6 0x22046e7862b0fea) (w 0xc3e1b28a07106e 0x118440c83d91965 0xc7418c83bb0b86 0x281c4e18ea11d32)) (q (w 0x2c446cb868d06ca 0xc3c5968d8520ea 0x360a1aec3fb0a66 0xe6e71c818108d2) (w 0x373c42f884307b2 0x20fc61587fb16ee 0x41d46c2835d1076 0xc3c5888b2d1b2e))) (q (q (w 0x2a74550868d0a66 0x281c32881bb1532 0x252a0ddc3fb06ca 0xa940dd893f0496) (w 0x30d46bb41bb9726 0x1fdc42788811c66 0x250c14084650d1a 0x281c49e894b128e)) (q (w 0x359c6bb424b86ca 0xa062998881061e 0xf6461587fb0735 0x217c346883b1086) (w 0x16fc5458a8706ba 0xd945038d771b9e 0x41d45888d970a66 0xfec1408b2d1b0a)))))) (q (q (q (q (q (w 0x2bcc09d84ac854b 0x36e41b28a07104e 0x20044e18ea10632 0xa9444688851082) (w 0xa045888b2d1b2e 0x1d547b2428187f6 0x19441258281157e 0x18843e287711726)) (q (w 0x75419d81bb0aca 0x34c02c80c700c2 0x1860638375004e 0x1f14030863b1445) (w 0x31c25580590c42 0x1860ea80a901ba 0xa520ddc755151d 0x2a4030879f0402))) (q (q (w 0xe2c129406183aa 0x34c0308c8901ba 0x1860138365018e 0xe4c054c9931505) (w 0x9c3d3833b14da 0x273c030805901a6 0x31e2af8a29151e 0x138c0eace9513a1)) (q (w 0x162c550424b80c2 0x138c01f87af14f6 0x29fa129c0c700c2 0x1d44140c5150b16) (w 0x31c271806104a6 0x39bc10082e6818f 0x80606387710e2a 0x94e536858b1505)))) (q (q (q (w 0x92a14ac6a50495 0x1841008281007e 0x381431342a589c6 0x3f45e3861a861f) (w 0xa9412f90e286bb 0x138c2c5806101ba 0x2341bb901484bf 0xfec13988ef054a)) (q (w 0x31c537879f0676 0x1ecc51580270716 0xa0401f80dd052a 0x97c27180610402) (w 0x273a12fc0d300b2 0x97c12980590002 0x606984e300c2 0x2a4c00084db0a0d))) (q (q (w 0x34c013825f04a6 0x804030805909c6 0xfc5878a288003 0x387c44088f684bf) (w 0x97c5148def0442 0x97e09f803f0bce 0x34c013802f0496 0x92e3d98059018e)) (q (w 0x3fec01684c1184d 0x1344755429586ee 0xd7412e84fb0dca 0x1ce43a08d2b0f0a) (w 0xd457f8d8d097e 0x8841fd83e705f6 0x166c513893b0716 0x18840698173004e))))) (q (q (q (q (w 0x31c3c385b30e2a 0x16412985bf0f66 0x1a9403082950002 0xd606e84e30496) (w 0x1ce475581f70f09 0x126412e86770cf2 0x2194146889517be 0x7a41f382fb15fe)) (q (w 0x16cc06387150b16 0x402c82530b7e 0x138c3528061052a 0x1bac25f41f781ba) (w 0xd41f382fb15fe 0x16fc0fb859b1276 0x138c069817304a6 0x403080590c42))) (q (q (w 0x606e824b0f0e 0xfc12f838b1451 0x34c01387b30002 0xcea000c0c700b2) (w 0x80414080010f3e 0x1d64000c4e300c2 0x40c3ac8252806b 0x16600080d3069e)) (q (w 0x2030c7571531 0x40c81f40c78eae 0x40e0698001069e 0x1a5c31d89a315e1) (w 0x1b846548c6683ef 0x2f640fb82710ae6 0x40c02c84ab09aa 0x3dc3a186970c76)))) (q (q (q (w 0x41a7834d0016 0x28a2100c02706ca 0x7fc410810f0072 0xacc0e781fd00c6) (w 0xedc1f583110ae6 0xf0c3d987351952 0xcec3888eab133e 0x1e7c1a4878504b6)) (q (w 0x131436f840b09f2 0xd3407980ed0402 0xd3c1b2873d01ee 0x34c01380010712) (w 0x190434b863b0206 0x1d647638a288073 0x1562076c7f7165a 0x3ce4ae8a290412))) (q (q (w 0x4dc46d8063038d 0x88475c87eb0306 0x7f407e812701e6 0xe241a7817301f6) (w 0x11c5458adc81e7 0x32ac3ac82d90772 0x210441689c30876 0xe241fd8ec711aa)) (q (w 0x3b407984b312b6 0x15c42ba857310ca 0x1ecc47182f30622 0x1c44755899f0786) (w 0x1e7c1a484730676 0xa3c26286df15e2 0x34c01386510072 0x19043758001069e)))))))) (q (q (q (q (q (q (q (w 0x164255863b09e2 0xe608185870d2e 0x11e2e685d50989 0x2a3c49e83c102bd) (w 0xcec4ad83fb0eb2 0x9c3d987352182 0x2b8434b863b00b2 0x34c01c80470b66)) (q (w 0x1dfc60240478002 0x18ec000834f0f3e 0x190401c80470d2e 0x40c2c387af06da) (w 0x19041b640398002 0x161c000879f0e22 0x40c3d780390596 0x33d418a82b48073))) (q (q (w 0xa7c1b6802d0442 0x238c2ae886504ce 0x9c19d8c6704ee 0x161c59586730362) (w 0x1a5c31d80d302e6 0xd3c08180590956 0x1ebc01c85ad0002 0x11e00087b312b6)) (q (w 0x43c3f1822700d9 0x7fc3ff817d0302 0x5ac1b981f91056 0x3a7c2c183ab025a) (w 0x1d9c02383b3053a 0x147428f81bd11c6 0x1b8413b830b0362 0x2cac0fb8c670ce6)))) (q (q (q (w 0x2b843d7803909a2 0x5cc1b2863b0d2e 0x9c0008389069e 0x161c02c84ab01a6) (w 0x31c54340278206 0x9e0008759004e 0x101c01cc3cb0f95 0x9c67240478bde)) (q (w 0x1d4c0004027806a 0x1662a284c4806b 0x4013803510dd 0x9e3a88a6c8003) (w 0x313201ac75514d9 0xe2c78b40c78716 0x3b63d889a481a7 0x9c33440f397fe))) (q (q (w 0x19a2013d05b0f62 0x2f9420240f78e9e 0x3cdc0df40fb87fe 0x330c1ba4103898a) (w 0x330c3aa8db2824f 0x330c0dc81270f66 0x271a093c1270f66 0x9b20b5c957040e)) (q (w 0x184407241b185c6 0xf7406e40e58ab6 0x1c341828e468373 0x356405b855d08b2) (w 0x3f6c5d086171c2a 0x21f20dfc82f12fa 0x189431641c78dda 0x179c10a8b50839f))))) (q (q (q (q (w 0x8060608e6083ef 0x39a2125cd7b01b9 0x123c163425b8182 0x9b64f8895684bf) (w 0x241a138c48f1d5d 0x2cb4763428f8442 0x15da14ec8b5052b 0x3a145c3858100be)) (q (w 0x72c4e8429f82b6 0xb1e08f80dc854b 0x163c246825f1fb5 0xc4657e80dc84bf) (w 0x1b6c7ed8ba11b69 0x65415e433b92fa 0x55412f858f16f6 0x255c49888e1120e))) (q (q (w 0x83c10d82230442 0x271c000897d03fe 0x185c7ed41958182 0xd161a280dc857b) (w 0xd6a1a4cc8b01b9 0x1e121a6cef50e86 0x109c3e181c50e76 0x39421a6c59f069a)) (q (w 0xd7632b8a59090e 0x15941b9c7b916c1 0x11fc3448f1486eb 0x22d459483728713) (w 0xdce2b2838f0eba 0x15e476386590f1d 0x3c5445a8b2d06e6 0x2a241c785650eba)))) (q (q (q (w 0x1ed45b04373807e 0x15e21cdc56505a2 0x1a14547839b0f6e 0xfc2b28a8906e6) (w 0xdd6594837486e7 0xfc52c8487139d 0xe6e0b983730bb6 0x7a45108b6d1a39)) (q (w 0x7fc109828d050e 0x9dc38d82e5139e 0x1bac3da8679151e 0x39ac7638b6108f6) (w 0x31c446a8f5718b2 0x2964415882d0c76 0xe6c2bc83fb06e2 0x4fc4cc85650cfa))) (q (q (w 0xfc1c7886912ca 0x7a60b983730bb6 0xe3c3ae8b231169 0xdcc1ba89aa86e7) (w 0xe3c0f4875d116a 0x84c08382d683d3 0x1f640f7841486e7 0x2832198c40d0662)) (q (w 0x2ee48068b6903d2 0xf9c0e981d10142 0x2a54548874d01ba 0x315454187a30f62) (w 0x8d40db8a21035a 0x1b8c1a643759332 0x14c18083b1130a 0x7b44c78c7501be)))))) (q (q (q (q (q (w 0x2db45dc81ef0356 0x3741f38c2d03a6 0x8d40db8a210662 0x18c43d880a31332) (w 0x7be3d88bea8357 0x257c050898f16d9 0x7a4506841f201a 0x16142c986811506)) (q (w 0x6dc51082351332 0x2d1c03983028663 0x266408f895f03a2 0xf9c0db8a21046a) (w 0x1afc7084073816e 0x26cc7f9829301de 0x12740b28c770a42 0xcc4039859f18f2))) (q (q (w 0x3740d58c9f016e 0x18c454a8a9103de 0x1e8c3dc87b10c6a 0x5940fd8073846a) (w 0x182462a8c790162 0x167a05bc7b5046a 0x1cc3d886311e0e 0x37405b87b5046a)) (q (w 0xdd40fc40738162 0x2c40398603035a 0x2db45a34073846a 0x18bc42884c4823f) (w 0xcc40f48a0d02c6 0x164c0bd8a91122a 0x2c403985910a9a 0x2a5405b8a83023e)))) (q (q (q (w 0x8d406e83e70f46 0x1d343da81b71442 0x2952039c7b11522 0x288424584c509fa) (w 0x2a443da8235036e 0x2de03986030f62 0x20040778da11419 0x72433c88bf0d7e)) (q (w 0x18c03a8f8500a2 0x3f45dc8c75122a 0xd3c1f38c2d023e 0x29b43658a8918ae) (w 0x11ac5148a91016e 0x2a0c05187b90f62 0x182454a88b9098a 0x18842ee860d0c06))) (q (q (w 0x1cc24587b5151e 0x2de11a81b71442 0x283433d83891511 0x377402e805b133e) (w 0xbbc42881f9122a 0x74c86a80b11772 0x3741f3811f03a2 0x29b424587b51332)) (q (w 0x2a443d187650a9a 0x1cfc62a8a830f62 0x18e445c81ad17b2 0x8d40db8a2100e6) (w 0x1ec4548874d016e 0x1ce5c9811080bb 0x37200fc01f0fad 0x97406e40b787c6))))) (q (q (q (q (w 0x5ee1ad80dc823f 0x3720d5c35f01b9 0xd8406e41ad95f6 0x74e1b180dc8393) (w 0x3720f7caff01b9 0x46c06e41238246 0x46608c80dc8237 0x372090c12101b9)) (q (w 0xd0406e41f984c6 0x98e1a980dc84bb 0x372149c35501b9 0xf5406e42ef8686) (w 0xcc61eb80dc8607 0x372132c26501b9 0x9bc06e426b84d6 0xd061f380dc84df))) (q (q (w 0x3721a1c3e501b9 0x328c06e434d97c6 0xd5663e80dc86a7 0x3721adcb0301b9) (w 0x346406e435f9886 0xd8e6b680dc86c3 0x3720f1c1e301b9 0x33bc06e43759876)) (q (w 0xe6e6a880dc8713 0x3721d5cd3f01b9 0x34ec06e43ad9a0e 0xece69580dc875f) (w 0x3721e1cd3101b9 0x29ac06e43d59b1e 0xf764c680dc87af 0x3721f0cdc901b9)))) (q (q (q (w 0x366406e43e39776 0xf9e6de80dc87cb 0x3721f5c81701b9 0x38d406e440b9ac2) (w 0x21604280dc8827 0x37220acd2f01b9 0x358c06e40938126 0x10a64dd80dc884f)) (q (w 0x372218c9b101b9 0x38dc06e44459dfa 0x119671680dc88c3 0x372234cb5b01b9) (w 0x399406e446b9f6a 0x122e5fa80dc88e7 0x372248d03301b9 0x406c06e449da06a))) (q (q (w 0x128681880dc893f 0x372259cffb01b9 0x2eb406e44bb974e 0x135680580dc897f) (w 0x37226bcbb101b9 0x95c06e44dd9f06 0x138e72680dc84af 0x372278cd1301b9)) (q (w 0x33dc06e437786ee 0x121e24380dc89f3 0x37227dcf5701b9 0xbec06e45199d76) (w 0x146e85c80dc85f7 0x315a0a4c14901b9 0x3e8406e451d869e 0x148678880dc8a3f))))))) (q (q (q (q (q (q (w 0x3721a7c34f1e79 0x2f3406e453b9936 0x15665c480dc8a8b 0x3722b0c92d01b9) (w 0xc9c06e440f881e 0x15a62d580dc864f 0x3722b6cc2701b9 0x300c06e457196da)) (q (w 0x15de5c780dc8ae7 0x372077c0ef01b9 0x13cc06e425184a2 0x63e0c780dc89e7) (w 0x3722c5c8c701b9 0x154c06e417582ea 0x164653280dc8aa7 0x3722cfc69501b9))) (q (q (w 0xf1c06e407180e2 0x2a440008a8881bb 0x16ae31d8c4a878f 0x2302244c6ed0911) (w 0x35f22d6c16302ba 0x223c32e43a5874a 0x9ec18c8cf48b97 0x1ac23183a48b9f)) (q (w 0x37e47208ba90216 0x1a1c5888b2d1b2e 0x14cc72285e10bd6 0x3ea44df410b8dda) (w 0x229421d8d770e4a 0x17ac08588371102 0x173c04d8e45063a 0xfec37686870442)))) (q (q (q (w 0x2592085c3870a66 0xfc4b343a5807e 0x14f402c446392ca 0x14f626b851e80b3) (w 0x173e17783030391 0x6f22e8c3c30c95 0xef40b745d785de 0x419c690879c82df)) (q (w 0x160476887030d4e 0x12542bd873f0e76 0x176e52b8a368af7 0x2ce21dac2ef0769) (w 0xd74514460387f6 0x7a413446038c06 0x164450689151506 0xf7c4cc8a5509aa))) (q (q (w 0xa134c7b31522 0x1c2c43b4003807e 0x187e12184648c37 0x1b2a312cb071299) (w 0xe242a245f98bf2 0x26e4248825d0576 0x47408b84d28713 0x18c612987608c5f)) (q (w 0x2742319d0151505 0x2a8c2ca86331e36 0x18d63d78aa28c67 0x2a9a31bc3fb034d) (w 0x2a6c10d86370f3e 0x99480a46418002 0x1904322c93f09e2 0x18d45508aa31786))))) (q (q (q (q (w 0x65a323c633152e 0xd0416381ef17e2 0x18dc49f81ff041e 0x2a5c0008a9b0c82) (w 0x2a9c31a8aa10c66 0x18d655186470f3e 0x29bc3aa82571531 0x16fc32242578c6a)) (q (w 0x1d643198a9704ae 0x95e0488aa51456 0x18ce18f82230135 0x18212bc2571505) (w 0x3d82030caa31e36 0x2a8c03081730eb2 0x162c49c8baa80c3 0xc9a2c5c25d0242))) (q (q (w 0x1842c583d71272 0x2a92030c257141e 0x2a8c03080910f66 0xb1c221406193a2) (w 0xb1c0ce40918682 0x162e461806084af 0x32e0658481141d 0x120624b8f130991)) (q (w 0xe0a31acb611d15 0x17cc229440f881e 0x17942428b6e88a7 0x234c78e8144890b) (w 0x2fa44408c711eaa 0x179c3768be70ad6 0x8d431c456b8fd2 0x40222f9c8e10a46)))) (q (q (q (w 0x184415e45358a6a 0x18465be90aa857b 0x2c7a320c5331c89 0x8845a9464593da) (w 0x7544e989070a66 0x39444ef85870b1e 0x1d64188464793a2 0x5e2335c9cf0caf)) (q (w 0x43c4088e831b56 0xedc1ce83491032 0x81c202831903ba 0x255c48383ff014e) (w 0x4b40b38a7902b6 0x1bb438a802f13b2 0x21044e7800313a2 0x2f6c46a880d1002))) (q (q (w 0x83432d40a786ca 0x884320410f9d06 0x1bb44ec810e82f3 0xd945ed88cf1126) (w 0x35a43178930821f 0x7fc10d8bb3057a 0x23844978b5312ae 0xa7c4e686330a66)) (q (w 0x25f43d88cb913a6 0x277c3768651005e 0x9ac1a9420d9ca2 0x1d641d58375037a) (w 0x9ae4e7897d0732 0x191c7d8820d120d 0x43c18c87b113a6 0x29c33583ef04d6)))))) (q (q (q (q (q (w 0x274472889df005e 0x271c5ed88d51082 0x273c00189e11cea 0x59c32b40a79cde) (w 0x10e41f783ff12ae 0x29c18e872705ba 0x21044e886ed005e 0x2f6c46888ab11aa)) (q (w 0x273c0018e75138e 0xb7421c40a79cde 0x97a087c31d0e4e 0x27344ab86af18a6) (w 0x836017871d1852 0x227c4988fa9046d 0x1c843148fc70b7e 0x427c470820d086e))) (q (q (w 0x1e143d8873913a6 0x274431f89d90d9a 0x43c4f089cf0006 0x2cba087c3b7005e) (w 0x14cc4e6820d8d5e 0x278408787251e5e 0x43e4e7800313a2 0x3a8449887590155)) (q (w 0x2e5c0ff87b113a6 0x241c08784390876 0x273c00189d113c2 0x79a055c02f1082) (w 0x27244ec822102f2 0x274c4e780030dda 0x31ec13d80ab1cc6 0x2ddc05389c50192)))) (q (q (q (w 0x234446988931156 0x1e1c5ed88d5119e 0x271c72889df0dda 0x371a053ce6f1cea) (w 0x277c38a86511aa6 0x39bc00189d11ca2 0x29e053867d139e 0x2ae4e787af1cd9)) (q (w 0x266a053c0a713ba 0x396a087c3ff1f36 0x8044e340a7814e 0x8067288dbe82f3) (w 0x29e053823793c6 0x75a12fc0011cb5 0x39820ebc09f0246 0x273c05389d70002))) (q (q (w 0x9ae2938724814f 0x12347548bd31fb5 0x86c48389310b1e 0x139431b81950442) (w 0x276440f86d7196e 0x3044e389cf1392 0x1c7215ece710ee2 0xaf418e82dd21be)) (q (w 0x271c3768687005e 0x3edc39242bd8182 0x3044e380c9057a 0x1a1c3c389c51cb6) (w 0xaf629989d70dda 0xefc2c7828f0e51 0xc74806831113e2 0x59c017897d05aa))))) (q (q (q (q (w 0x229444780c1138e 0x3f40ca428f8e4a 0x101622f8ad50ac6 0x207c5d48cb709ca) (w 0x22bc5b28b77051e 0x27244ec8725114e 0xa3e4e785330d0e 0x195a14fc58f053d)) (q (w 0x207c65b81a707de 0x8844e789c913b2 0x1c7221bc0c1138e 0x10dc18e82dd1162) (w 0xa3c14f89070442 0x1a1c01780c1138e 0xaf40b389d70dda 0x17ac4ab8e61051f))) (q (q (w 0x17744e785ef0bc2 0xaf62c48f48853f 0x161c6538601094d 0xfbc4f880c8886f) (w 0x1bb43c3888f1cba 0x238411a8844891b 0x3f6c24688a51e42 0x13fc2fd8957086e)) (q (w 0x1bb434384ab0bba 0x3044e3858713ae 0x18e43029068891b 0x255c2fe82350b46) (w 0x13fe4e985650bba 0x13fc2fa8f8d1cbd 0x238416d87d510f6 0x2764790872b0e4a)))) (q (q (q (w 0x271c4e985871392 0x9b406442db8182 0x223c7db83ef07fe 0x161c3768787114a) (w 0x3ea136c0c1138e 0x1ec44838957094a 0x18e415e8235047e 0x3c8416d88e10a46)) (q (w 0x161c4e3848d04da 0xa7c4e98e5b0182 0x29c2ee863f005e 0x97c4eb86ed0d0e) (w 0x1ec4252843a81f7 0xbc31c81ff047e 0x3f6a11fc0c1138e 0x8fc2a48543086e))) (q (q (w 0x161c4e38f2111c2 0x22ac3a589df0182 0x1e3446a88d11082 0x1bb434384ab139e) (w 0x96c1f2423f93ae 0x100c4e289c712ae 0x8fe11f840107ea 0x227427285bb0809)) (q (w 0x234c5b288ab16ee 0x1dc451a88cd11a2 0x396c0608e71138e 0x274c29985e10bd6) (w 0x17744e789c9047e 0x8fe4eb86ed0d0e 0x271c1fe83191f71 0x96e37686870182))))))))) (q (q (q (q (q (q (q (q (w 0xa7e4eb89cf1cc2 0xc6479085f30e55 0x3042c389c704da 0x1a1c2ee89571cb6) (w 0xa7c4e989d70dda 0x97c31f823f01f6 0xc6471142db814e 0xbc06089c702d6)) (q (w 0x241c730825f13ae 0x148c29b88e1057a 0xa7c4e985dd139e 0x3ec16d840903b2) (w 0x18fc053825f047e 0xaf618c872a82d7 0x277c06089c704da 0xa7c4e9816b0e96))) (q (q (w 0x1a1c376823f01f6 0x29c2ee863f139e 0x12c2053c25f13ae 0x398207dc45f0a56) (w 0x273c05389dd0156 0x29c65a89cc814f 0x274a053ce5113be 0x11bc4ab81030bde)) (q (w 0x17742408b851e26 0xa9405382368157 0x96c14740a7939e 0x17742f08a3512ae) (w 0x271c5ed8e7f0dda 0x277c00080c113ae 0x221459688b71e9a 0x27444e6802f1102)))) (q (q (q (w 0x3a82081c9cf0006 0x18dc4e2416b87f6 0x1754163846b032a 0x271c00089d70b66) (w 0xfbc27941958182 0x86c31b81a7138a 0x1ebc4ee81951262 0x398c4e980a70b66)) (q (w 0x8044f189e1139a 0x39bc00189d11d26 0x271c00089d7139e 0x2f6a0cace5b0182) (w 0x22040818b2d0bd6 0x16cc31f89dd18de 0x278c73789cd014e 0x88400089d70402))) (q (q (w 0x3044e38195120e 0x30673189d31cb6 0x302081cee702d5 0x39bc4f08e5b0f5e) (w 0x1abc0ea87608183 0x273c01f80c10956 0x398431080a70bb2 0x89c0df4195939e)) (q (w 0x23842f780ab12ae 0x16cc0178273061e 0x173435782210f0e 0x75405381950baa) (w 0x1bb425589cf007e 0x39c482987af13ba 0x277c00089d70182 0x59c19d402f9ca2))))) (q (q (q (q (w 0xbc1ff80c912ae 0xfc82985d503aa 0x65472889df1ce2 0x30425580a7139e) (w 0x8344ef402f8f0e 0x273c0e589d10e96 0xbe01789070182 0x8da053cca10391)) (q (w 0xbe4e78179005e 0xbe0178e6313a5 0x17ac31182bd1751 0x3062e482b88157) (w 0xbe4e7802f19b9 0x326553803f1529 0x5e64b2874b12e9 0xba0cac55d2095))) (q (q (w 0x2cb46fc41a78642 0x26440008fd2837f 0x19f428c868e83ab 0xf7c2214201805e) (w 0x1d2c0a1420d868a 0x8fe0fc81d2846f 0x1ec4472874917c1 0x15b41288b6884b7)) (q (w 0x2a5428e8b2304ca 0x180c21c83b70f46 0x210445a86210d36 0x28a41c6875d117e) (w 0x2a7a12fc7b9007e 0x2a3c72e826d8f46 0xbc12f8c810f6a 0x1d7445a84ab04b6)))) (q (q (q (w 0x1ee401f8a29071a 0x97c1fd826c84bf 0x97e3dc803f1452 0x9b634887b513fd) (w 0x994259802d0569 0x320434d851d0ada 0x1e8c5478a95059a 0x188412f83150f6a)) (q (w 0x9b43ae88b50956 0x28a41c6825b005e 0x282212dc7b9007e 0x8b405d425f827e) (w 0x9b6772802e8177 0xdf2147c9a716fd 0x147c017429f93ea 0x986130802e854b))) (q (q (w 0x330a15cc0c31245 0x1d1c49242bd9686 0xb6e356802e859b 0xba187c4a1005d) (w 0xa2c017432189aa 0x2cfc448894e8677 0x25604a8a0c87cb 0x25fa200c74b1419)) (q (w 0xba201c589048a 0x355455144058112 0x360c4ac44098b12 0x60c0be8de300d6) (w 0x34b221bc7ff16ee 0x23243c6443984ca 0xc441a485ac8903 0xfec1ff8a0f12ce)))))) (q (q (q (q (q (w 0x574094448d87de 0x1296205831110ca 0x212c2d38d770911 0x9fc40788131036) (w 0x7740f082fd0a16 0x2ddc1c0852f025a 0x12c40688931156 0x233c46888d304ee)) (q (w 0x39fc4f280bf11aa 0x129480689671cb2 0xf8c54c811f0cfe 0x135412e83530692) (w 0x26745238a9d141e 0x454d8aa10dda 0x1d6c03089170442 0xdc2025caa7091a))) (q (q (w 0x2a8437680bf8322 0x2a9c24680011536 0x1ec454b804b0716 0x245c3d7802f0f3e) (w 0x1ecc515875b00c2 0x2dfc63988ee8323 0x7764208893195a 0x24fc541843703cd)) (q (w 0x9dc23d89f30ae2 0x32b432e8b7f11de 0x234c420889316ee 0x291c54e88d5119e) (w 0x3f41c582210dda 0x1bb43c68aa10cfe 0x3c6c260847483cf 0xecc62d864b06c2)))) (q (q (q (w 0x9fe358826506ee 0x18448b848d03cd 0x2a840008a9b0eb6 0x233c14281dc83cf) (w 0xd1458f82c911aa 0x5240e9844303f2 0x32c13f8a9903ce 0x12c1b28191025a)) (q (w 0x454d899d091a 0x2a843ad8061122e 0xbc3cf8aa70f5e 0x1ec454b87b31456) (w 0xfec5f280d28097 0x38405680d88197 0x350c0b688ef009e 0x3d41f78871061a))) (q (q (w 0x1d141be8e59048e 0x283c14183ab0b5a 0x994131863d0196 0x2a9c0008a9b133a) (w 0x18448b8a2b0442 0x24fc1db8a970eb6 0xd7c0638a0e815b 0x245c0008a9b0dda)) (q (w 0x2b2069c75b00c2 0x13c09440ad83f2 0x12941d5829f201a 0x2a6a07ac2930506) (w 0x18448b80010196 0xedc1a0893f0eb6 0x2a9c3d98a2b0096 0x32e3d78aa10f3e))))) (q (q (q (q (w 0xa0c07a8029053d 0x34c14980cb141e 0xdd41a0893f015a 0x12c1db877d0686) (w 0x26743d987b11456 0x1ebc550875b00c2 0x12e3cf8aa7005e 0x2b63768295106d)) (q (w 0x3e9a025d03f0095 0x1a8401740cb8a6e 0x3d635b802e81a7 0xba094c74b1565) (w 0xad4017414983f2 0x9bc22581d282db 0x646090819d0522 0x2c0c88a17005d))) (q (q (w 0x2c2c781288017 0xba005c58b150a 0x162c090800b0806 0x6463a380ea8017) (w 0x1efc53181dd8f72 0x79e2c4824508c2 0xba123c1b903a5 0x79c5e44263823e)) (q (w 0x118213fc00b0b16 0x2acc2c785530896 0x2c0f3891104fe 0x1e4017400b8b16) (w 0xba13fc19b03cf 0x1d3c55482938d62 0xa563d98b2f198a 0x2aca164c28d005d)))) (q (q (q (w 0x409214ac2951792 0x24290847904e2 0x3aa03dc07b092e 0xa542c542718ea2) (w 0xbf6132802e852b 0x9fa186c7410885 0x56414a82450b12 0x110a005c58b0016)) (q (w 0xb1c12342458e86 0x4641a281aa848f 0xa56330845484ff 0xdde0ad84470621) (w 0x942106c1190419 0x1edc0c7425184de 0xf8e3d2819084df 0x100e56287551529))) (q (q (w 0x1d1c07584f914b1 0x5644a94447805e 0x8341ef823f10ca 0x29642438d248897) (w 0x2594299820510fa 0x115654a8a8f127a 0x118653685bf1275 0xd34155828d0d75)) (q (w 0x1e412a8835023e 0x8fc0d78ec280f3 0x1ec4028580835f 0x4840c28865175e) (w 0x23c2f181af0482 0xf7c12a858d04de 0x1154506407b841a 0xddc0d7c74b14da))))))) (q (q (q (q (q (q (w 0x188403d8239045e 0x6be16381ae845f 0xbc211cc87314b1 0x47c37083b316f2) (w 0xf7c12a883500f2 0x1e411c8b9480f3 0x21940ac8545035e 0x1ec117844b0242)) (q (w 0x1d6c12a8621041a 0xbc1f184470322 0x3aa0d7c00b0b16 0x1ec560822f8e9e) (w 0x18841c9808f093a 0x163c78d407b84aa 0x18843b882e70f82 0x71a11cc58b0016))) (q (q (w 0x253403c8975040a 0x2b345ca824710ca 0x121c439826504a2 0x14cc10683df04aa) (w 0x28740a18ae314fa 0x1ecc5488aeb0712 0x6bc03d823901d6 0xad2005c58b0016)) (q (w 0x111413286ad19a6 0xcdc3de8a910286 0x23ea005c1af0016 0x2ebc2bf407988ca) (w 0x53c0ac8a6280f7 0x2e005802e8287 0xba106ca5f01d5 0xa1c01742398556)))) (q (q (q (w 0x2c3d58a5e847f 0x1e1c2178b5d035e 0x15fa005c1af0016 0x5640cc8053048a) (w 0x86010806e8333 0x2a42037cf1b005d 0x171418941af8e8e 0x90650e8975129a)) (q (w 0x2baa075c7b701d5 0x72c00542458e8e 0x9460e58a84848f 0x9963a58ad70009) (w 0xba042c08503e9 0x319454841f58922 0x7745f0820c84df 0x7763df800b0aca))) (q (q (w 0x159454882690321 0xbc25581f10016 0x165c09341f1848e 0x2c2178265024f) (w 0x19fc0938ac0841b 0x1644217874b041a 0x7c40b98663005e 0x9a41178a86824f)) (q (w 0x15940178591024e 0x49e00581730cc6 0x3aa0f8c3e31521 0x2a540618a8f0e8e) (w 0x49c5368a9103e2 0x3ae00581dd150a 0x29b406187bd151d 0x2c0ee8a85024e))))) (q (q (q (q (w 0x10bc0758c0b01d6 0x642005c00b0396 0x2c54483c706ba 0x3ae3a9800b848e) (w 0x2dea093c7590015 0x53e2c78001029e 0x49c0eec7b31525 0x1ae401740eb81d6)) (q (w 0x7c6158802e824f 0x16342b289970529 0x8be09181c8841b 0x2a6a123c11f06a5) (w 0x1a4456642658002 0xa0c14f42698d0e 0xf5c125802906ea 0xd6a0fcc1f904ba))) (q (q (w 0x9747e5837d0506 0x27c03f80d8850f 0x55c0a6830912c2 0x2f2c1438d0d06fa) (w 0x110c0f1832706b6 0xd8c26e88db058e 0xb3c3c3825d06ca 0xbfc1ee80d8851b)) (q (w 0x27c25d80b50506 0x127c46581ad0126 0x2d8c1be816302ba 0x235c19f842304ba) (w 0x83c111828d1836 0x10bc16781ff0436 0x1d2c3d4892481b3 0xa3606c8919122a)))) (q (q (q (w 0x24fc0adc15b1a45 0x24f44a38941000a 0x140ad8966852b 0x80c4b4896f12ca) (w 0xad4271867d052a 0x7fc161832d023e 0x14ec4b0415b8112 0x222467c42959256)) (q (w 0x219448884d90672 0x4841eb429f8112 0xdf40a6829f0557 0x9740ad8bcb0736) (w 0xd8c06c842f059e 0x258206cc28d0ac2 0xc9a0adc8df0416 0x56c14fc14d0232))) (q (q (w 0x15841b1842f0556 0x366017828d01b2 0xc4203cc07914c5 0x84c103892b0846) (w 0x46c4b0415b81b2 0xe6c26b8289035a 0xc445b186930702 0x81c12e815b005e)) (q (w 0xa1c0f7415b81b2 0x25a481c842313a6 0x91c25d41ef9282 0xa1c7e5837d0506) (w 0x91e017842304ba 0x5e2146c74b12c9 0x56c0f782470f52 0x36411082070426)))))) (q (q (q (q (q (w 0x91c3d48624848f 0x81c109815b03de 0xa9206cc0d90442 0xf5a0adc0d90846) (w 0x1a8412c90850852 0xa2c12e8d731faa 0xecc3cc83d083df 0x15c408f9085112a)) (q (w 0x135c5e5835b0246 0x147c10881ef04aa 0x3bc000825d005e 0x35bc0e941ef81b2) (w 0x974108835b01e2 0x5c074853d01de 0x3c606c81ff03de 0x7be10982031201))) (q (q (w 0x7be0f78a0311fd 0x36400082030c49 0x364000817901e2 0x81c48c40f182b6) (w 0x6a0adcc1b12d2 0x24aa108c9110436 0x2462123c21b041e 0xc3a12cc33f219a)) (q (w 0x258206cc0d901e2 0x48408c801b0406 0x1894101817881e3 0x1fc46d41798b2a) (w 0xa2e4958961042e 0x82c00d807f11b1 0x6740a6828b0406 0x6e0ff81970c86)))) (q (q (q (w 0x6c078906f1cf1 0x6e0ff825d02f2 0x3c647d874b11d9 0x6c0a9825d1ced) (w 0x2c45db802e82f3 0x26d4312821701e2 0x3ca40d984a302f2 0x7fc12e860b1a66)) (q (w 0x54c2178173059e 0x1d2c4c841798036 0x219426c84df0f76 0x48408c842709a6) (w 0x3c20d9c173059e 0x1654312821704da 0x54c0bc81b320aa 0xc9a00dc42f0036))) (q (q (w 0x6c0a982c7085e 0x259c590800482f3 0x82c4b7897512ca 0x5e4218808901e2) (w 0x65c2c4859320c2 0xbc0ff801b058e 0x25d410580788113 0xeb4432407983fe)) (q (w 0x27a20d9c25d0f76 0x82c146428b8e96 0x1e4145807f01e2 0x55c0a6818b0366) (w 0x1e60bc81ff0112 0x22600d846b0321 0x2244ba840915d5 0x64c0ce812d0b2a))))) (q (q (q (q (w 0x6c163817900f2 0x258200dc0d903fe 0x2e7a03cc911041e 0xf5c4e940899e5a) (w 0x53403c8121041e 0x1e600d815302ae 0x25a410d829512ad 0x55c0a6808900f2)) (q (w 0x250203cc01b02a6 0x138c7f888f1042e 0x64c03f802b0756 0x5cc16781ff0242) (w 0x1fe03c801b085e 0x23c20a6c2c7064d 0x5344a0821704da 0x54e00d842f00f2))) (q (q (w 0x5e65428b6104e1 0x5e40c5c2bb005d 0x5340a981190422 0x6c217825d12d2) (w 0x24fa0a6c07f00f2 0x21644a6858f0396 0x91c7f882111766 0x6c16381191772)) (q (w 0x534245821b00fe 0x64a03fc0d900f2 0x2244a082c7080a 0x1fc0ec8203041e) (w 0x6e0ff801b00f2 0x118a03cc2071eba 0xbec1aa89610316 0x62a03fc25d12ee)))) (q (q (q (w 0x1d1c03f408984ba 0x36a4017407980f2 0x7ac0e6407fa01a 0x2bba0a6c09f06c2) (w 0x1d6c078874b00ba 0x6c7ae821d00f2 0x54e143802e81e3 0x42140e28c13005d)) (q (w 0x1a4c188900d035a 0x3c40b3860907aa 0x23c203cc25d00f2 0x2462078c8d70442) (w 0x1f1a0bcc21d0446 0x9744658d750666 0x8845e4418b8eb6 0x40340d680a10316))) (q (q (w 0x59c1ea86930622 0x56c06c81ff085e 0x6c03c817901e2 0x3d7411086348317) (w 0x1e603c801b0316 0x24441a983b11ab5 0x48c08d835b0142 0xe041d5900d0832)) (q (w 0x9744d083110916 0x356c41983528317 0xd6c20a80a11b52 0xeac8068123093e) (w 0xb3c188848b0702 0x10bc12e818b0442 0x56c0db80d903fe 0x62e00d817901e2)))))))) (q (q (q (q (q (q (w 0xd6c0158d1b06f9 0x110c0d5809f201a 0x127c465802b83c6 0x6460db825d059e) (w 0x268481c81230055 0x58c0ae81910442 0x56c0bc80f10316 0x6c0ff842f04ba)) (q (w 0x153404c85468057 0x391c19485430a92 0x26605a8123013e 0x62e82c87bb10c9) (w 0x5740b182ff0132 0x26612e841f06fa 0xd6c0c581230299 0x26e20a6c15d02c6))) (q (q (w 0x2640a682550f76 0x241410389548133 0x13543aa80a4829b 0x12fc4b08169005e) (w 0xd6c06c820712ca 0x2492052c01b029a 0x258a0c5c975040e 0x153401789731932)) (q (w 0xec44b380e10aa2 0x154027840b12ca 0x2944b082cb02d2 0x25bc1a48353097e) (w 0x62c000820712da 0x1e40ff802b0132 0x10e44b5404f8036 0xc1c180802f0e9e)))) (q (q (q (w 0xd6c1a0866902a6 0x62c0a68207009e 0x1e40ff802b0132 0x17e448e404f8036) (w 0x127c1eb40558002 0x15448b816914f2 0xbc01387bb1246 0x62c02789011252)) (q (w 0x6c06c81ff0132 0x13e0158079036e 0x127c46583d7005d 0x82c480816302ba) (w 0x13c0db801b11ae 0xd5407b88f280ab 0x57446f8123075e 0x87481788fb02c6))) (q (q (w 0x1e412e804f00aa 0xa24017404f8056 0x48c08d88df00ab 0x97410e848b0702) (w 0x127a04cc04f01b2 0x296245838100aa 0x6c06c825d0132 0x29204cc04f036e)) (q (w 0x6dc00d80d904ba 0x15443240a5809e 0xe043dd811b0246 0xac06c825d0916) (w 0x12fc531402b809e 0x107c806835b035a 0xc4206cc3111372 0x25d44dc80d900fe))))) (q (q (q (q (w 0x26405282070056 0x2492015c079009e 0x22d2027c94d0426 0x1541c040799cba) (w 0xac0f7816304ba 0x84c583407f8036 0x98c1a940998056 0x6c04c8f5c814b)) (q (w 0x340478d8c448133 0x1ec45c085870cd2 0x421782cf02ce 0x2da406d866881b3) (w 0x1fc12c81ef01b2 0x6c0158099009e 0xe041d5829681b3 0x1449e40db84ba))) (q (q (w 0x9c3dd894b0d0e 0x25144a3893f005e 0x3c6c0c440058002 0x1ec42c380db0cd2) (w 0x364109800502ce 0x1fc04c804f0002 0x6c01581ef04b2 0x6a408d81d0800b)) (q (w 0x18f463081bc8037 0xdd41a984d5023e 0x5842ae83ab0942 0xbc15d81f912c2) (w 0x25dc4aa83a512ce 0x1854262402784ba 0x3fdc280402b8c1e 0x2663a58a1c80ff)))) (q (q (q (w 0x219206cc2af005d 0x16206dc8a10f5e 0x1db407240598a96 0x3de30b8ef681cb) (w 0x15ea078c17901e1 0x81c75f411f8c2a 0x54e1c78932829b 0x3720b1c38d0d9d)) (q (w 0x46b540dd802e 0x44e29c811282d3 0x40a0bcc6d30635 0xcac01741038716) (w 0x62e196802e8313 0xba0c8c32f005d 0xcdc01741a9866a 0x6ce34d802e835b))) (q (q (w 0xba0e6c6b3005d 0xc9401741d18d4e 0x78e191802e83b3 0xba046c08d005d) (w 0x20c017408f811e 0x206040802e8107 0xba03ac075005d 0xa0c017407d80fa)) (q (w 0x7be142802e83d7 0xba0fcc267005d 0xaa40174087810e 0x846156802e8417) (w 0x15aa017c2b3005d 0x36c30342178006 0x96617e864a81b7 0x99e2c6808f0991)))))) (q (q (q (q (w 0x19ca06dc99501b5 0x219437e817108ae 0x219406988a308b6 0x159412d8b6082e3) (w 0x9b602a80da84b7 0x5a6212870502d1 0x3f840f680b720ed 0x15f205bc12303ca)) (q (w 0x367c0f2c5830972 0x11c46db864f08de 0x17bc76e41ed8c9e 0x6440ec81bc84e3) (w 0x7e4238803a8507 0x23c07a84ca8077 0x11602280ae81eb 0x2be541860912c9))) (q (q (w 0x37a135c6ef04d5 0x1922026c0e3009a 0x36a06fc63b0366 0x38e7c5819b02ae) (w 0x38e07181e701b5 0x36a0abc4050335 0x1c2c289842b1c3a 0x125443b86990c76)) (q (w 0x5440a580da850b 0x5461498b2e8297 0x19e2143c31501b1 0x1ea144c4990592) (w 0x5ec09081850e86 0x2fa03dc55303a6 0x2fe1c78407026e 0x40ec2ee82771be5)))) (q (q (q (w 0x1bb44478b2d17b6 0x4840a481d28517 0x5b484481f0851b 0xa5e0f581bc852b) (w 0x29345e583470706 0xaa63439042854b 0x1bb44478c231cb9 0xab617e835e8557)) (q (w 0x20c105827f01b5 0x21c4108420b83ce 0x98c0b642af86fa 0x1460f78051037a) (w 0xac6069823f187d 0x3c00a801901b5 0x563dc8a28801f 0x6616d82fd0c9d))) (q (w 0xbc2028c0510421 0xace13080a10316 0xad637082610c91 0xaee0f38083179d) (w 0xb2e17182e902d9 0x38e12e83ad01c5 0xc9c239812104d9 0x26d853e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,8322211925),(2,100609676443681),(3,207993875794555023565875363844),(5,12953264180),(7,14631420108),(10,139103321096256),(12,1085497267937902644),(13,66497856775239681491230772),(14,136901479833684),(15,14942159947176620400646),(16,9739988968855646052358),(18,106691098164737344025075717),(19,824245601549320222),(21,1148549861341847756),(23,127555161342088),(24,138555175993397),(25,13423386765),(26,13422600264),(28,38386973864497125548875801),(29,623994323909329221326392590469),(31,16979255381),(32,7261795921103104352243127010140167),(33,299612925157292575807024316436),(34,9961593105865477586959),(35,4685909887870237401113),(36,108210298305266000912113671),(37,139104932773974),(38,7674638256168252833927),(39,9150287705672744706081),(40,70124560519167617329586228),(42,12282290311),(44,123709689569481),(46,9335065898634903167060),(48,117658012811350),(54,900799095948648457),(55,16711983320),(56,72543518886474056333402164),(57,3894608917767221163033456753688596),(58,9731907719),(59,3568292113984791155454160513537519604778573856),(60,1697926886091186238),(61,4381532849361112675177053857980468),(62,13490004103),(63,3691774918210722217164906250641433),(64,9731907717),(65,10268778629),(66,594276508267553502920076091444),(67,13490004101),(68,118209782014004),(69,9187383872848443678865),(70,13490069641),(71,13490135177),(72,1139508572796952628),(73,1031422181739896884),(74,819740900598718518),(75,99136086640974748669124625),(76,136351656353846),(77,18777576763039185704515063686598361120),(78,386605299501656585157741767432309592686596),(82,103366375350324),(83,841856052795360005665344487476),(84,64682217259272730778722329),(85,2255928479160136203067266650506206944778497282638321500204),(86,11843381714603527905335),(87,1013432517476909086),(91,631407152220891777286089515060),(93,4868332962466785702914012541493383),(94,240188175608732309326825422865),(95,4686017990753968709657),(96,9335065932723051700289),(97,4685981958111478079561),(98,124807321936022),(99,38387453349227657217417241),(100,139654957023358),(101,111225344855152481691770897),(102,140204443336757),(103,12214640694),(104,8412431456273702166628),(105,16175145191),(106,139652339056725),(108,1044931881714614408),(109,9798992004),(110,631416521322206814367086944308),(111,129757876101284),(113,7969817686545534173236),(114,990912328974688415),(117,16711688345),(118,16711950389),(119,127008962437172),(120,1008889889078911009),(121,1121520015696404552),(122,8892303535410215698585),(123,972895730904850567),(124,116010960257179),(125,99135754568062822179741766),(128,58491711151697928791387780509860093977),(129,2576106205723566224386490624090137),(133,172882219891467664330413567687934874132505),(135,38386863053417298578898975),(136,36573843218329037118291988),(137,34155733495837676966182929),(138,4686017983607143129113),(140,84122639949876),(141,86321663205428),(143,9408879927867479810249),(144,84122639835188),(145,86321663090740),(147,16712016073),(148,136354475016277),(149,15089945617330784911409),(151,12986944728737727979552),(160,38386863053418398359158816),(161,9150553418602596302968),(162,2515281262251981731506388558430236),(164,11074052148),(165,87421443301508),(166,11806208971389683359769),(167,1121514518138265747),(168,136904567349401),(169,314473343821889584590508974105),(171,972865490711134353),(173,1008893188150665249),(175,2292152473388247490218667104722969),(177,36573843402994766131421215),(180,631421964108125508378056581279),(181,792320012116377257676275900445),(182,127555161325704),(183,15089999660526313381934),(184,1040411787265081470),(186,671110017394835484),(187,10201571352),(188,6653432572926306143529196893814833),(189,103366039732276),(191,84627500849890621204365319),(196,12953460909),(197,11879686289),(199,8855405539812126695476),(200,16174686381),(202,1013428127551529107),(204,65289927205902523059724340),(211,12953460911),(212,12953460881),(213,97867541938228),(214,16174817457),(215,16644022356),(216,8560320682279919001733),(217,15638257893),(218,106394327211814426788831264),(220,106115556941876),(221,16107044965),(222,102266259734690),(223,1860056472474837047),(226,8191322758108935544991),(227,314470925933356875430741934111),(228,846774597487591476),(229,712789),(230,15638241481),(231,240188175866946180767973294100),(232,15638257865),(233,103365100077108),(234,981897982155620454),(235,66497856775238581174181940),(236,16174686383),(238,136902150684756),(241,11879702673),(242,8191322758109136986262),(243,10268778631),(244,9334624524976001572889),(245,12282355879),(246,41210855092472251018873273622220497016),(247,11745419399),(248,127554490237064),(250,869298644213579828),(251,38387453493360439626801177),(252,15369281669),(256,7379544372741266898996),(261,128103373414452),(262,69823399088004176815374468),(264,127555161342116),(267,172884047721946165269810483385545120776214),(279,6936777502618954014772),(281,58337681405932862709162129),(283,16644866133),(284,96768164659336),(286,544751954487240799467821211788),(287,15503581351),(288,614073271440214840638880809057),(290,139654620758141),(291,711654509541597217),(293,103366039478324),(294,279796514173059892656782622737),(295,8560320698774136848533),(296,15033172055),(297,1121515609998917704),(298,1966243),(299,7969714102104837128244),(300,1044961022799544372),(301,9334597489634342150199),(302,12282388532),(303,38387195193896964582727705),(304,15369347237),(305,11611185204),(306,136903559790678),(307,8560257634635324358809),(308,1117019159009239113),(309,111225344855152483705151561),(310,864791744037961780),(311,100613367693336),(312,38386973855481679487164441),(313,34155733486830477845659665),(314,314470926228504788307146055712),(316,19647258430258387085418518),(318,108202919607636518232317959),(319,90170222338100),(320,1135044009858662472),(321,132503634845858),(322,628946084029577262529404018834),(323,1044926384022028337),(324,1071984270166794375),(325,8377170021391626157596037717229671),(326,103364361756724),(327,4685981958111746572358),(328,15302656096),(329,16712016101),(330,8560325178182092259462),(331,837770147548946594),(332,1035932929870848134),(333,1080990367828877417),(334,1697926885889548343),(335,864791744037937204),(336,255041944922882352690147565590),(337,1589827299619561545),(338,1148518521837469846),(339,1044962122310475815),(340,38387564200836033147289638),(341,1022593786340566717746348089414),(342,125906363514932),(343,70124671231164953828556962),(344,132506655146159),(345,8707894630471280337041),(346,1139538264443338925),(348,594257162724064806676216750104),(349,84122438541365),(350,75264081785085926536970264),(351,139104932053076),(352,307041168527758110209454997532),(354,96718234826097957221376017),(355,86321931657268),(356,15503515783),(357,130307698565256),(358,136349643415576),(360,38387195238940657437827097),(361,9187455935386055524416),(363,792374714829082662683344633876),(365,16175145189),(367,9187505487083564621908),(370,160950945523586523114898718742),(371,1867901),(373,999917878961823879),(375,12550823988),(380,210015244132399),(381,139098758209588),(382,15369281588),(385,103916399468596),(390,124807187431476),(392,104465886789684),(395,999917878962077875),(400,125906699345972),(408,139100906020916),(413,15503646887),(415,702645111263600673),(416,139100905775156),(417,139100905906228),(418,12013690932),(421,9408879922918737567889),(423,9334737104521325355032),(427,12885729344),(428,8194885795656482901272291365355549),(429,851275997957562420),(431,100616321007668),(432,103363288014900),(436,1139532215585316948),(438,15033172021),(439,11437256077716543168550),(441,792374714829082662683344609305),(442,1139514621251829812),(444,8191322751510859112615),(450,67128589932964404224782481017440477216),(458,1022593786930862528104986501190),(464,15385156547615750807578),(468,864776898751397949),(469,100617059221556),(471,1031422181135917108),(473,124807187562548),(474,75565944255605904046809140),(481,124805576818740),(483,8053899348),(485,194072325898302),(486,14020088508101261893661),(489,16107044951),(490,968361341596360756),(492,14647043593583743614985),(493,139104931807316),(495,139101174472756),(496,1139516820879081524),(498,138548934877277),(499,869298640253255708),(501,1139542110049198132),(505,8302025743298309906577),(512,12214804534),(513,17047519358),(514,10268844169),(518,869299742987010207),(519,69218124440399974285623348),(520,1540287703248609302),(521,38219666111917371400678599988664385588),(525,68010194889103605864071327),(526,1148555357825917087),(531,689132665597231156),(534,13024468731280420044880),(538,21103786617748996414291212758858276912),(539,4783682726141453019239735569762428659135881236),(545,103366039601204),(551,572010485164548127),(552,262470492295739760873408970758),(553,56830176156968597781772357289642287129),(556,950348591616016516),(560,900805693891387464),(564,1031424930250530868),(566,3568500366793346693032449944603238202729480198),(570,112163609419908),(571,548888),(576,38387564232380474274218046),(578,1860043277463117903),(581,1144014920733589556),(585,37782510891631169438613533),(594,594275903398918904926748835892),(595,1035941177416278150),(596,1035945575865442438),(598,67297846542059583611342566561849425926),(602,2576128492272046993798201755557932),(605,77075441242078467832651828),(607,103364630306868),(609,1139543212379906212),(610,131956026753228),(615,15053020595190753755202),(620,932334193106534532),(621,38386973855493774786355225),(624,38387564200849227957657625),(625,6420205617060791918644),(628,12101532537847171063878),(631,628946386297930151885222052014),(632,1139500876215558196),(634,1139535514053419196),(637,9335097462319832473652),(638,9335083938325132976273),(640,299615645240548861401681559577),(641,13577312602189103489072),(642,3122248622473400868261741403772090590672715801),(643,139104931708992),(650,16913186940),(651,7181353014),(653,8560320698774203703348),(664,626472622134718654160500687036),(666,12986944728737325260817),(672,62569327548896197049720968),(679,72846340893919642727358599),(682,314470925711982435748956061728),(683,8855446084306689687696),(684,8855504620655411175476),(687,16711688304),(691,846844683086724166981721186329),(692,76473007717344430653481012),(695,136905371910228),(696,1080950232232017972),(697,8449455543861774262324),(699,9335083949869669654580),(700,139102583783488),(709,14362550358),(719,1085494519158644788),(725,1040457421494190213),(727,1139540463332327612),(728,16107044917),(741,1860047126223708198),(743,842263300809064500),(744,8560320682279046381620),(747,806240002354987060),(748,138553499295900),(749,16107044928),(756,1035927981531652233),(758,12986944721041146249247),(767,105785658223679725256687646),(776,21103786600415720133422095515993243679),(781,76775645023141755612676297),(782,2576145827361938038853907807453232),(783,8302007694811181654068),(792,1121523856336126024),(793,2292184663456931848695686485180433),(802,314470925933212750347397169184),(809,36573843218329037118275592),(819,1076488417469587590),(823,139654889193525),(824,5152281742740121750094793346826382),(832,117657945710616),(837,106390084321065883868069917),(862,1148522920622260345),(867,279796514173050885457527865361),(869,4685981958111276752969),(875,37480722248663321169739820),(883,1135039063399170220),(884,136904768757913),(888,279808000370424893023302664236),(890,29319661151891647279530009),(893,13503584176538181550126),(903,1080995317645164718),(905,83023128240212),(908,8194885799887981708993058002346016),(910,111225344864159682557190192),(920,1135012671898640540),(923,14093884489946423287870),(943,3006815),(948,1148548761561579679),(956,240188175866946180767973277704),(957,106390084321065883868045337),(964,279803768724115273412065304593),(968,869298643609600052),(969,1117003217701371920),(970,15033409632),(998,67297846524725400636117739498574512134),(999,56831149707677812535844777337190285328),(1000,1787965337157812228),(1001,512564606734553706001419346056),(1003,1823994134176776196),(1007,93696215424967663081955350),(1011,11843318661460032880688),(1015,3318025),(1016,3318029),(1017,3350799),(1018,12987079838376621506589),(1021,3449113),(1022,2109568691251538389290972765913096),(1023,3514649),(1024,3547417),(1027,3350811),(1028,3547421),(1029,3383583),(1030,3547423),(1036,1783483730447679532),(1041,3547445),(1043,1896049531741986838),(1046,3547447),(1056,3547457),(1059,3318085),(1065,1544804498760589406),(1066,15237582597774584889369),(1067,3514697),(1069,14942340130748496445506),(1071,14610298737421724516418),(1072,3318109),(1073,138555109081173),(1074,131951194325124),(1077,93696436745360301518741529),(1078,7969709596305985249416),(1079,16912449589),(1080,105016045478050),(1082,61149193859985030140541259505046765672),(1087,16643981399),(1095,3383655),(1097,3449191),(1101,70126147069782688925884552),(1109,3481969),(1110,623991300413729154540505931863),(1121,14362288214),(1122,3416445),(1134,16913186869),(1138,139103523487844),(1141,138553766740021),(1159,34156213156237184156049425),(1168,314470925933212749247617097776),(1188,29319845709414273399390228),(1196,65803925514002631188444720421774032925),(1197,12885426229),(1199,626464157218677831915835392145),(1208,139102583701558),(1212,18777313061996523439871318722867306518),(1216,12986944720490987782175),(1217,16644866148),(1223,62871558931741709610090631),(1225,4685909891719199383577),(1236,1961803823506102849459480448224586518935529353112981749766),(1237,12885893184),(1238,11437274089914821238809),(1239,1961803823506102849459480448224586518935529353112981790726),(1249,96718751334929271772938265),(1253,139101173907540),(1269,15237402453789557317663),(1271,16913186901),(1275,16644866132),(1276,16912425044),(1282,9408965499558397722799),(1283,1491011),(1292,1720444883556900943),(1306,1720444884026400827),(1312,16107118704),(1317,257520848090801439051752808456),(1318,9408663734191759048854),(1319,1396198901773959223),(1322,15301812308),(1323,16107708528),(1324,1867897),(1327,16644022392),(1328,116011228913814),(1331,2031741),(1340,1080982120351064196),(1366,140204443664468),(1367,15089828501747556081668),(1374,13577312605488242360365),(1380,1860056472676524126),(1386,12986944723789791436832),(1402,3023169),(1403,15301845076),(1404,2892057),(1410,1860056471602651158),(1411,10469974044),(1412,104465886683271),(1413,13422764104),(1414,3383639),(1415,38387453493357689371549721),(1416,3383607),(1417,10367349423391681855510),(1418,139653278580789),(1419,18740416487078581047050260),(1423,1720444884228038718),(1426,232759023588502154495438037014),(1427,16912449560),(1430,3383679),(1431,136904768675993),(1432,139104931545141),(1433,17046683701),(1434,8449622213886123122823),(1435,1067421288924741716),(1438,8302007698110253547656),(1439,85770296369245),(1440,977365239832674376),(1441,977347095474798616),(1446,2555846082063747991168796903096350),(1449,38387564200849228897583136),(1450,14905541226988472623148),(1454,69277555032128),(1457,1148518522240098454),(1458,3416405),(1459,13023838211936606199833),(1460,139102583455768),(1464,3579091739247999762464),(1466,1040457422434017446),(1467,3514721),(1471,13208440776058035019846),(1473,1080989263015518292),(1477,11437526296993122934822),(1478,1396151622303997977),(1480,1076464776828543126),(1481,864776896871931929),(1486,500954135271504611083693451522241779335200),(1488,8043748802220925706402),(1489,314470925933374897526504087590),(1490,125356539822133),(1492,262470492037476332793191841836),(1495,7933005284632488460420),(1498,138552827101237),(1500,689132662241525788),(1502,8560262140434176327816),(1504,3416373),(1508,15033376864),(1509,1148522920622260386),(1512,36573843258876829008003104),(1514,16644751480),(1517,1720444884228038750),(1518,1819512527466643500),(1520,139104865665144),(1522,1445725306958438462),(1524,3579091739247999451158),(1527,968358042658701342),(1529,689133764974641182),(1532,65803925514002631188525785215066701853),(1534,11806208974138932191257),(1536,125357747929141),(1540,9335137994716479037604),(1546,84628017354219986402648089),(1547,125354526547992),(1548,1121479878420987928),(1551,3449175),(1552,1544804498760589374),(1557,3449161),(1559,136902150357045),(1560,3137847),(1564,1135044010865295384),(1568,8560320698774203957381),(1571,36574175444404036694376480),(1575,5152281742740121736583994464714894),(1577,9335097462319832735945),(1578,1139531116677685405),(1581,9335097462319832735908),(1584,1139534964633067667),(1586,136901479268376),(1588,2150116177182228783602249391816713),(1589,240188780772618394743259725856),(1591,12987016787981905764384),(1599,36573843402994766265679897),(1600,139103657705574),(1601,4868332964281059952614886513688712),(1603,15436030054),(1606,112163609419913),(1607,12214837302),(1608,16107151472),(1610,124523528879920601868279825),(1611,1017933926738911410),(1618,160950945523554989120541605908),(1622,96718751551107551914565649),(1623,1860078462707761255),(1626,136904567349449),(1627,123314344747336099095494722),(1628,136904567234713),(1631,9150553435095270719608),(1633,136904567357641),(1634,138555176222816),(1635,136904567431369),(1636,279807698323500492044639010848),(1637,279807093712985204193264795680),(1638,38387564200843729929814038),(1639,138553766936661),(1640,12885925952),(1642,140204443664496),(1643,136897654390896),(1645,14942159953224739758086),(1648,125359358738485),(1649,2109568691251538281200733216997384),(1652,29319919505384022590332953),(1656,1540278906014343187),(1657,314470321470415540720478142508),(1665,1612380483202383975),(1666,972869339471618183),(1675,71335183677956947709296777),(1679,2064505),(1682,1080990362929848404),(1683,8855401035659521876039),(1690,108202919607636519171989542),(1696,1445725306757038142),(1703,9150485859658302169097),(1705,136904768676041),(1711,85772108734599),(1714,12986944724889504325663),(1720,1612350795918467145),(1723,106389641527147772022104089),(1724,5172633493913001082869988163313719),(1727,29319587378422851043532808),(1729,14647012062339038109700),(1737,4685909895569302077472),(1739,11437260579666835742739),(1742,12987079838376621940768),(1743,9150589481488032718968),(1753,16913301588),(1755,9150553421901131186296),(1757,108211847831768195266109472),(1761,9298163434072474353694),(1762,475422778704764485921533329460),(1765,168797668150216573936684183442075429158916),(1766,8486204919017993150497),(1767,12987016787980898795549),(1769,9408974489713611079710),(1773,14093884491596093440062),(1777,12986944719391476154397),(1780,314470018906806646048475709472),(1781,9335169515514481582200),(1782,1139540462862303419),(1783,15237582597774652137494),(1784,57430950143215849929097358),(1786,999917878961037335),(1787,9372080983420290474079),(1789,11437373169657520111635),(1790,549710667370013839713662861458),(1791,122408425186410819356295234),(1793,119688342092277903713206338),(1795,1004420922860011550),(1796,1148536114761842847),(1799,240188780329855988082560630792),(1801,19647332235249631732432918),(1807,38386973832963681350451225),(1808,7379517332449589927959),(1811,8194885795656482901274490455908384),(1812,1010196854899879905402200621122),(1813,53198639737299335484866695),(1822,11437445232199427612719),(1825,3579082729298489434143),(1826,38387453493361538668937248),(1829,1148538315999994054),(1838,1860056472676524094),(1854,12986944727088997072925),(1859,8276094662233603991441753449431069),(1860,9408965504507206557855),(1862,14093884489946221633567),(1867,279807698175895011507852148768),(1868,3568273057008844520987282489614879135558271005),(1869,279805582297411222430007156758),(1870,9335178527112722612397),(1872,96717644530288698296041501),(1874,1085493418036633764),(1884,84628386334138555909193748),(1888,12544222866020157857817),(1890,7379269648765816537155),(1891,1720444884026400823),(1892,13577884560991651110985),(1894,138551887568968),(1896,9408884439714182586569),(1898,111225344837124888237309997),(1899,13909308950172276285465),(1903,138553766740053),(1905,67132504438017907927222610865932206109),(1909,14093884491596093202487),(1912,999917878962176135),(1913,1080994217999245484),(1916,96717644530285399425548319),(1917,8191322758108935348359),(1919,9335137996365948010660),(1927,12987016787982039588881),(1935,11437553318590484504598),(1936,111225344864159680946511889),(1944,111225344864159682556985361),(1955,5172633491494854327299237135769750),(1958,1693419987928686648),(1964,500954135271504590834185972977202096439313),(1966,10201538584),(1967,138553900974165),(1968,1121515609998917656),(1969,139104931938388),(1970,136897520074836),(1971,10201374744),(1976,84629271876933286239608852),(1977,1121528810581229622),(1979,136905371910197),(1982,119687567288493311217205314),(1983,77078245444448234050519202),(1987,1071984270166999175),(1988,1012738319093439244299231444996),(1990,309519165997544756919495245870),(1992,99136086636478846428848196),(1994,112163609419925),(2007,1540287703248461831),(2013,1035941177416278183),(2018,59847953106111429574983815),(2024,14905446628856175190060),(2030,111225344864159681416372293),(2031,138550679609398),(2032,1148522919883980959),(2035,138553498271829),(2038,594280739471172763566899650624),(2039,1265568126448885833),(2042,725163654659670032),(2043,819738703185846329),(2046,1080995317645107374),(2048,53199193144132843315757192),(2054,860288145685758111),(2055,569517707998579934007720591494),(2057,140204443525205),(2062,1062977070777655460),(2070,9371648620262064889941),(2094,76775645027646455489609894),(2095,9150287705672744869909),(2097,9371648634557662142485),(2102,16643981365),(2105,138551350698048),(2106,14093884491595690663998),(2109,10330428900450345598981),(2111,12986944727638753157151),(2113,4685968447862754230310),(2122,12987016787981905371153),(2127,96718234970215894479208465),(2131,2576138394884560044429112944885777),(2148,70126110225834133247000647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2713990 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292167cec914ed 0x3a406d40a58686 0xdd402a824b0886 0xa9435e837d03d6) (w 0x10043a6825d014a 0x3a612a875b0f92 0x3d72171c251152d 0x4ac26742e9872e)) (q (w 0xb6616c8ed48257 0x8e401782fd0d75 0xc2613184e28603 0x2ea42e185c10581) (w 0x1014180827706de 0xc6418f85a511da 0x311c3168315063a 0x83c77c81631302))) (q (q (w 0x21041b28a070eb6 0x22f45bb88bf105a 0x1d7445d88ab059e 0x2a3c299829b071a) (w 0x62c05d416394da 0x3d1c16384271fc2 0x23b4202822d0326 0x95454987631eb2)) (q (w 0x22ec45588bd16ee 0x64e547829b0eba 0x5540c987710f91 0xe343c3875b1c0e) (w 0x1d343a5816312ca 0xfc4378416381d2 0x13ac5e885df05ba 0x14d40658f21213e)))) (q (q (q (w 0x1f3c7c88223063e 0x2a3c29981631506 0x22ac3a58a6d1512 0x2104586885716ee) (w 0x22fc45a88bd1176 0x281c14d838d0eba 0x26ac0b980e906ca 0x4dc3ef40cb9792)) (q (w 0x142432d416387f2 0x1c9455e84ed1752 0xfc41fb879d0dd6 0x17741b28a0707de) (w 0x13a45a641938b4a 0x1604366847b04d6 0x1f7c1db812d0f0a 0x1e1c2b2819318fe))) (q (q (w 0x22d44478365140e 0x22ec45588bd10ae 0x16942ee85b30a66 0x20b40b18221188e) (w 0x64e3b1875d117e 0x2a4c0c985671505 0x22d458688bf105a 0x211c71341938eba)) (q (w 0x142413581790eea 0x170476b8b4d0a06 0x311c2d281630326 0x2a24547807f0442) (w 0xb3c3a58a6d122a 0x210441688571156 0x1d7445f88bd1176 0x281c14d87871fee))))) (q (q (q (q (w 0x32c2d080e906ca 0x1fe5e489ab0eb6 0xa7c0c3818501c5 0x1fa065c2ad04da) (w 0x20c06d407f8f42 0x173c0ec805102da 0x9fc16d82c709c6 0x1fc68f40e385fa)) (q (w 0x3a63d08d1e80ff 0x13120bcc7430391 0x13407080a30166 0x15242a184c4809b) (w 0x1e8c68f404d809a 0x34d203fc07f0167 0x4c06d418584ee 0x12ea006c017001a))) (q (q (w 0x9dc10840138612 0x6240d384ba802f 0x61e20b8229089a 0x1fe03f87a51a3d) (w 0x29620c9c0151a3d 0x17b2136c1f50642 0xc7c798429f8a52 0x16602c841a859f)) (q (w 0x114a159c6e10565 0x20046b2907f09ce 0x2ddc45a8b0d117e 0xbfc1ba42dd917a) (w 0xbf40b6807b03e2 0x1ee2c6808f039a 0xdf412581eb06e9 0x29452686bd14f2)))) (q (q (q (w 0x1074007424b84ba 0x13f41598c550976 0x63a184c7630682 0x1d04053407b80f6) (w 0x1b34327864908ba 0xa1e13b8286814f 0xd6a11dc23b04ad 0xbf419082af03d6)) (q (w 0x12ea12bc25d039a 0x2c405080e103c6 0xa52050c08d131e 0x23c27181f103de) (w 0xc3e0ec816c81c3 0x1d8c7ac830911d9 0x22ac45e8b771332 0x25943e4875d1176))) (q (q (w 0x1d7445f882d02c6 0x73417e80e1122a 0x26643a6807f0eb6 0x2a145448a8f0d0a) (w 0x1d2c5148a0d071a 0x92c68f430994b2 0x1d2c4cc874d0612 0x357c0bc85828613)) (q (w 0x7020bcc49702ca 0x336c0988653003e 0x38f40248ee308da 0x3a642dc86270b52) (w 0x223c5bb8dcf1b76 0x210441688011012 0x1d7445f88b5117a 0x2a2c4cc807b122a)))))) (q (q (q (q (q (w 0x86c54786851486 0x92c5068a59071a 0x2a244cc874d00fe 0x28a45428309127a) (w 0x3a40598d1f0e96 0xbf406580e0803f 0x1d3403f8a59039a 0x362024c74b1332)) (q (w 0x9dc23d865910ea 0x1c0318dfb19e2 0x3ebc7b8907b0302 0x22fc400882d027e) (w 0x22ec45588b5161a 0xbf40e686850eba 0x38612b8a0c80f7 0x6dc521899900f6))) (q (q (w 0x2454174822114aa 0x1d6c54280490b3a 0x2a0c514874d00fe 0x1d2c5448a8f003e) (w 0x164c047823a8093 0x1b3480e81c880f7 0xc542208727076e 0x33c413b865901b2)) (q (w 0x3f400380631bf6 0x21047b8907b0302 0x22ac45f8801105a 0x3ebc09f82fd1176) (w 0x1a143ae88b5161a 0x37401d8864800f 0x174050860d02ea 0x23b44b2854d011a)))) (q (q (q (w 0x26640ff821d040e 0x73403d8915036e 0xec00380e08077 0x2a3c5218999039a) (w 0x296403d8915036e 0x1fc024807b05d2 0x7c5418a290e9a 0x175a003c74b1512)) (q (w 0xecc0bd8a9309f6 0xe345e883b70792 0xa54506831503de 0xbf4065816d03e2) (w 0x2a3c3428999039a 0x1d3403f808f1512 0x1c49e8a850436 0x39f201dc74b1452))) (q (q (w 0xe3474c40498436 0xee01d8a5880bb 0x164c11880851679 0xee059803a810b) (w 0x2861bd88710471 0xebc3e88041150d 0x41ec43280fd01fe 0x4b402d815d00e6)) (q (w 0x9742118b6306fa 0x217c4b28e99141a 0x373c16e84850092 0x28a41098a431516) (w 0x22fc4008841127a 0x22f45bb88b5111e 0x10654786850eba 0xba402080b31509))))) (q (q (q (q (w 0x1d34003803b122a 0x7c5418a891452 0x17c14a40078e96 0xbf452c401f83e2) (w 0x1e07480068077 0x1060d4808d02d9 0xea02fc1b9030d 0x4dc021403b8e9a)) (q (w 0x17c0e9896501fa 0x2c48a838f0372 0x1040e68af68087 0x2a4c1f2909511da) (w 0x95401d80430f4a 0x2a143ae88bd16ee 0x1d340058915071e 0x295c3a58a890d0a))) (q (q (w 0x28340c9807f000e 0x9b43a58007085e 0x1eb400382550e9a 0x11c41064007800e) (w 0x12540e8808f04ce 0x16aa01dcb750592 0x156c630817103f2 0x314c15a800f037a)) (q (w 0x8fc164863b03a2 0x2ef4262404396ea 0x23c2c68e4b023e 0x74a02fc49503a2) (w 0x192403fc24f0f02 0x3e1a065c63b05fa 0x98c0b881bd0e0a 0x13c4146830d05de)))) (q (q (q (w 0xd04163809105f6 0x3b4402140918f0e 0x10e0e887870c76 0x93c0de82ef0355) (w 0x18ec2cf82fd0562 0x32a069c0d3001a 0xbbc0bd40cb8366 0x29435e837c81bb)) (q (w 0x74a070c25d0676 0x192c12784f70ab2 0x18ec0d982fd0c92 0x14a42f2862a81d3) (w 0x86c0248dcf00ba 0x1c0778a588093 0x32c52c405d8e9a 0x347c003805f0e9a))) (q (q (w 0x1bec3af85fe80bf 0xc6436687250a1a 0x5a41ba8b9d0a62 0x2ddc455816312ca) (w 0x22ec2d985dd105a 0x140462388bf117a 0x1d6c29986911e9a 0x1c328800d0f0e)) (q (w 0x28341c68565151e 0x2454110842f00ba 0x1d8c3a58a8500be 0x10c52c405d8e9a) (w 0x1c006805d14da 0x28a202ecd1f0e96 0x1d2c02e805f8f4a 0x1c8c3ae405d9a3e))))))) (q (q (q (q (q (q (w 0x220445a8ef91aca 0x17c1c689eb106e 0x1c3a680e1141a 0x2ee403840cb8e96) (w 0x1c42b3891480e3 0x22ac0248f5911da 0x21044168b0d16ee 0x22fc45a88bd1176)) (q (w 0x29b42cc86911e9a 0x2a3c5218a8b0eb6 0x1c61c68a83150a 0x5c44af87050511) (w 0x4440eb801b01fa 0x24541b4813f0442 0xd0411380910696 0x1247ac893d11da))) (q (q (w 0x22ec4208b771156 0x1e1c3ae88bf117a 0x1d8c5218a8b001a 0x28341c680cb12ca) (w 0x7443a5874d01c2 0xed40de401b800e 0x3f843098e890f02 0x3b4432484fb098a)) (q (w 0x2e0c31d82fd18a6 0x3403881d10036 0x1d340708a0d0ec6 0x2a0c0658965000e) (w 0x1d2c5478a8500ba 0x2cc68f874b00be 0x3dfa003cd1f0f42 0x6e16184211722)))) (q (q (q (w 0xdfc3ce8ffd06f1 0x6e39e801b0706 0x1264328baf1df5 0x219402485a11de1) (w 0xecc127405d801a 0x1c62b8857280bf 0x1c2048c2ef192d 0x374c50f40718372)) (q (w 0x1d404088648167 0x3eec029830080eb 0x6c1bf4053894e 0x7e40b6401b801a) (w 0x11b2040c087039a 0x59c00d40cb935e 0x24dc102895c8037 0x39c0d240e1848e))) (q (q (w 0x2a5207fc1e103be 0x2b9c6378111a05a 0x1b0c7638516823f 0x58e2d78efe82bb) (w 0x2ea20b4c307189d 0x4020b8ccf31d1a 0x20ec41f87fb16ee 0xb541a38296830f)) (q (w 0x25da0c9c37f0706 0x2bb40598dc30036 0x3b14529401b943e 0x6962f585548167) (w 0xb3a0d4c1271aa5 0x66a0e0d09f15ea 0x746202822502aa 0x77e420882305ad))))) (q (q (q (q (w 0x235417b880d01fd 0xadc37c81711bd2 0x149437b8e4481ff 0x22646dd41718bd6) (w 0x2c4c75c41e1911a 0x22045968a18840b 0x81e29285eb0c56 0x1c6201cc5ef0071)) (q (w 0x171c0f088611082 0x1ebc83641e1828a 0x6942198434841b 0x14cc0a281e10bd6) (w 0x7842f08b5283c3 0x29840e241e18a66 0xfbc1fd8a0d02ce 0x13a40e2c47b1cba))) (q (q (w 0x229445489651856 0x332439285dd0bde 0x290c54581e109da 0x7444b241e18a66) (w 0x83c47689151ec2 0x7462b282230442 0x6dc3b881e114d9 0xafc6928a8f078e)) (q (w 0x41b40e8820d0002 0x74683681a90eb2 0xf1c54786870c61 0x244a0f0c67d0aca) (w 0x742109c91d0d0e 0x1d64836820d03c2 0x5ac21b883e83a3 0x39c04e420d8436)))) (q (q (q (w 0x1c640be84ad0fe2 0x2104400880903be 0x383c446806700d6 0x41c363821b0c56) (w 0x27629983910782 0x2b61c380ad02d5 0x7444a685bf1521 0x9bc056809483bf)) (q (w 0x24f41e08a8f078e 0x1d643d7879f0222 0x2aa10ec1d103be 0x2cb44558a35157a) (w 0x27403b8837107a 0x16e42e184610a66 0x118434383910436 0x290c547821d0352))) (q (q (w 0x349449e83c71516 0x1ebc3cf81110eb2 0x1de0ef800103a2 0x21ba055c13704f1) (w 0x1de03b81d18ea6 0x341f7819316a9 0x6f41a3837e8327 0x2aa20efc00d201a)) (q (w 0xf6a10ec7570f62 0x1de03b803100ee 0x2f6a111c3e90565 0x1d6403b4231919a) (w 0x7e60fc8c4080ef 0xe0c15a81eb03bd 0x1dc54840c5818a 0x90c0ab40778eb2)))))) (q (q (q (q (q (w 0x8ee29984e082af 0x1202121c1e32001 0x1dc59842478dda 0x2b942de8a8e80ef) (w 0x41b403b81d08497 0xf646c1818080ef 0x23ec6a78a4a8303 0x1ec4662425594fa)) (q (w 0x17bc5a942578c42 0x119c0358d7e84c7 0x210440089a884cf 0x31a2136c13b0262) (w 0x60c17a839f01ce 0xdcc0e18441039e 0x8841e081071d42 0x189c6f184b481cf))) (q (q (w 0x20fc44683731d42 0x1fe43ff88011782 0x18b2137c3c10442 0x20fc7018b770a56) (w 0x384c21d8c6b1b06 0x1b9a13cc3fb0442 0x734040864f0362 0x6f600681bc8363)) (q (w 0xd6a144c00d0819 0x343c8428d801a 0xac60068bca852f 0x1162159c00d06e9) (w 0x3426c42b7801a 0xb3e0068ba08593 0x4032119c00d0465 0x3425d42d5801a)))) (q (q (q (w 0xb7600684e285af 0x8f2174c00d1fc1 0x34438423d801a 0xbde006840e85eb) (w 0x4a071c00d01c5 0x340504013801a 0xa0e00682828143 0x7d2028c00d00a1)) (q (w 0x3415741f5801a 0x2de00680b6855f 0x10a152c00d0549 0x340244043801a) (w 0x1261e080ac801b 0x2b610785ef0c21 0x66c0cb81170575 0x14fc24780f4822f))) (q (q (w 0x8ec4b240f58b1a 0x24545448a8f14da 0x208c40480e6832f 0xaac2ee81c481cf) (w 0x2cb44b2816717b6 0x14cc4408a0d015a 0x29b40f08d770216 0x2a245218a8b151e)) (q (w 0x41b40008077122a 0x41b42c3836d0eb2 0x7448368b311666 0x4d40338ce2838b) (w 0x1d6406641358906 0x7160e280cda0da 0x30ba0e8c75914d9 0x2a220f0d06d0eb2))))) (q (q (q (q (w 0x283211dc0010eb2 0x281c54a8a290216 0x28cc1fd82468217 0xaae360851715be) (w 0x35dc0b3828b1101 0x42c54a8a29032e 0x14cc34382ab0002 0x1dc83681c50476)) (q (w 0x16c43ac856503c2 0x41b40e2806e8217 0x336066810b182e 0x742085c0f70591) (w 0x1bc10e40cd819a 0xc483681c5019a 0x2a22066d06d019a 0x47449541978eaa))) (q (q (w 0x6740cd815517de 0xfec02481c11fea 0x2b45d286ed070e 0x3ac2c7823b12b6) (w 0x14cc0a782bb02a2 0x1243ac801c8093 0x19f40a88077162a 0x41b4066858f0ec2)) (q (w 0x3340a88ce10b62 0x1d5c4754049a0da 0x283203bc79f02a2 0x1dc024401d803a) (w 0x41b407680cd20da 0x33483681511802 0x1de1e0816a8093 0x12683681a90091)))) (q (q (q (w 0x3232066c55d056d 0x9840b6864f09de 0x3b616181910dba 0x41b402487531eed) (w 0x8442f4816c8093 0x223c0c28394823b 0x3e420a7c47f0dda 0x223c42b88a51fba)) (q (w 0x9520b5c52d112e 0x3a1a0c2c8fb043e 0xf645578f7d0546 0x170c09987fd00d6) (w 0x8841c881070542 0x2c92035c47f0a66 0x11020c8c2210722 0xa8c5fc419b8fce))) (q (q (w 0x179c7f7818307b2 0x4cc08382210722 0x1be4853419d8542 0x1f443eb881916aa) (w 0x502032c06500d2 0xba2034c3fb070e 0x2c405d81fb0316 0x17145b840bb845a)) (q (w 0x30c49d41418436 0x62e4a5894512a2 0x30c5828e211225 0x248c06189128383) (w 0x12b40c941c5923a 0x2742e1826f18d6 0x45298ac71596 0x67204ec3910782)))))))) (q (q (q (q (q (q (q (w 0x2740618a5d15a6 0x64409e8133025a 0x8c7c4409d8bce 0x22041a881831d0e) (w 0x214c5648bc10fee 0xe4408383c10462 0x8e2f381910266 0x28fc53b8a7514f6)) (q (w 0x3fb40e28001013a 0x200407341078002 0x2472073c88d1082 0x276000809d0572) (w 0x43a988ad15c9 0x19bc0248bb520da 0x2a3c0618a888307 0x32020c8c0011682))) (q (q (w 0x28c20c9c0010186 0x305450a809d0f66 0xd3c315888d1002 0x179c00080c30a66) (w 0x27683680490096 0x6740e2c7b3146d 0x2b2c52e8ad31246 0x1240258001013a)) (q (w 0xae46e6409da0da 0x12c0c5809d042a 0x27683680010092 0x70450587f71829) (w 0x41a0cec913042a 0x244c10a819d0f66 0x62c04e8a7514f6 0x41b400080490096)))) (q (q (q (w 0x1ac0738d76813b 0x1a1c3d98a3d0722 0x2b7c5738a810a66 0x2744948ad114d2) (w 0x12402580010316 0x1ae02482e320da 0x41b403580310306 0x1840c9906c8063)) (q (w 0x18401f8a8f0092 0x29b402480c90092 0x60c0248061007e 0x124018806104a2) (w 0x1240008c808063 0x1e7c018403fa0da 0x12446e4031a0da 0x12c5da40318062))) (q (q (w 0x2a52035d06d0092 0x283204ec0030bce 0x141a073cce90006 0x1da083d06d0006) (w 0x2a5437683fb1a82 0xfc0018107070e 0x249c07587c4807f 0x2834836809d007e)) (q (w 0x1ac04e80e70006 0x286c1e08068807f 0x27401f85db15ce 0x1ecc2bc403f80d6) (w 0x249c0758a3a80d3 0x85410d806900ef 0xfe8368049007e 0x41b4024879f0a29))))) (q (q (q (q (w 0x774514403f807e 0x27683680698006 0x2a245458a430045 0xc0008a8f152a) (w 0xc632809d20da 0xc8368aad20da 0x243404588e68047 0x86403b87b301c2)) (q (w 0xfc01182150436 0x8e035803120da 0xc648a80eb1451 0x24f2011c7530045) (w 0x1d4449e403f8006 0x8c024893f007e 0x245a011c04905c6 0x3ac491403f80c2))) (q (q (w 0x95c8364061946e 0x2a92011c0230ea6 0x41b4034806b8096 0x1943e640698092) (w 0xefc1dc83851002 0xe447878113111a 0x30c439b40658442 0x1bb41c383fb1e3e)) (q (w 0x22e3cf80c880ef 0x6dc55682170191 0x32045218a8b0046 0x1ac0018a930002) (w 0x276110804920da 0x39e2cd806f05bd 0x23b4062822305a9 0x179c3ab806511ca)))) (q (q (q (w 0x39c0938aad0192 0x4f409c897112ca 0x274096813f0266 0x464080690046) (w 0x5cc5218a8b1526 0x41b40358003150a 0x1dc04540658092 0x7454980011902)) (q (w 0x41b4024806b0006 0x45c0c8808a80ef 0x4b40a38965044a 0x2da400e802300ee) (w 0x12403580031526 0xc542806520da 0x1a4024906d00d6 0x41b40358003151e))) (q (q (w 0x8e83682570092 0x196043807d01b5 0x8a034c01d1229 0x12428a40238ea6) (w 0x1d4c83680230f5e 0x1260e5803e8047 0x8a03bc215086d 0x281c03b40238e9a)) (q (w 0x54549407786ca 0x1c9c293812a802b 0x1c55b408b8e4a 0x37fc097885a813b) (w 0x31610d8de30fea 0x29b2064c0151509 0x322075ca6f0006 0x315402c40c98e96)))))) (q (q (q (q (q (w 0x1c54a40598456 0x44e2e08e28820f 0xa1208bc16101b5 0x4be2c2861b032a) (w 0x242099c0d51529 0x1d72048c1bd0046 0x196a09cc6ed053a 0x20b444983711bea)) (q (w 0x6f209ec8d5119e 0x162c48b4161834e 0x62e1d986488307 0x6460a3820f1d35) (w 0x64e106810504f1 0x8440f882f51611 0x17bc087405580aa 0x201c07f816e821f))) (q (q (w 0x17042db8113077a 0x17bc1ff844f021e 0x124c18a811c81ff 0x3d74492410f8e62) (w 0x14406d81190227 0xacc198803703b2 0x3bfc00c83b30786 0x8c16d82fd0db2)) (q (w 0x341407282488233 0xa54007854f0506 0x3a9400f816d03e2 0xbf407a803b011e) (w 0x163401180e305b6 0x7cc68f824081cb 0x93c39f857f031a 0x5ec0d582f5074e)))) (q (q (q (w 0x7c141805705de 0x79c0ac816d03e2 0x39416d82fd01a6 0x188421780e30bb2) (w 0x20c14a40f58046 0x3d4122408381b6 0x176407280d30106 0xb6c17e80e304fe)) (q (w 0xb340118621085e 0x34e0c18119164e 0x2c9c069800714bd 0x35c2ab40d38232) (w 0x10bc06987c681af 0x2ef406b40e58c42 0x7c400f82eb0996 0x23c0c7808302da))) (q (q (w 0xbf413f803b039a 0x2c9a00fc58d0046 0xee0038a910ea2 0x7bc66582b3014d) (w 0x79c0b681f1062a 0x2d9417e827f0106 0x29e011862d1106 0x185430783c30ad1)) (q (w 0xa6406d879d0242 0x1bac18a823903de 0xbf413f87250e5a 0x8e206bc0230ec6) (w 0xbf418a87171a06 0x1bac6bc40f58046 0x35c07a8e97087a 0x21043b183b70566))))) (q (q (q (q (w 0x22ac440888f111a 0x2874566862d110e 0x16fc10d80a70416 0x2a4417e84f1129a) (w 0x1b3406b40f58046 0x11742bb864d037a 0x74c17780fd0ac6 0x82c07a817b0766)) (q (w 0x220c5b28269014e 0x86c31688871156 0xbf4278894d0b7e 0x29e01185331522) (w 0x18ec0d9807f01bd 0x2b8c53e803b014e 0x188400f80e5000e 0x8c0c180d305fa))) (q (q (w 0x37b40de403b8226 0x8c00589aa80ff 0x7c2069c03b014f 0x34c7ae40d783de) (w 0x24940058a3881a7 0x8c01d80d301cb 0x79c18782b28077 0x130c77f80830766)) (q (w 0x8c17e827f05b6 0x10bc31087c71a3e 0xea069cf5d000e 0x62a01dc0d310fe) (w 0xbf40b682e10596 0x29c7ae40d38046 0xec072803b014f 0x1954063403b8046)))) (q (q (q (w 0x24f441b8b111716 0xedc1a081530876 0x1d1c54983fb0442 0x3960118007152a) (w 0x13d409681e51f29 0x16cc6c985dd162e 0x3940e4878501fa 0x2a2439c87410e7e)) (q (w 0x2cdc2618eff0032 0x2a543a383fb1526 0x884003863f1506 0x8c16d82fd0e2a) (w 0x5cc7fb84010e96 0x264c54a40e58076 0x394200874b000e 0x10bc3e340e58076))) (q (q (w 0x39607280070c42 0x6e425f836101b5 0x1b432940f58046 0x8a409280810402) (w 0x69c476844d043e 0x5cc14481bd0466 0xbbc1a281d301fa 0x1b601182fd02f6)) (q (w 0x15dc17881cd0065 0x1b415a86e10312 0xbf44fc83df0766 0x2a5408a8965071e) (w 0x3945148023000e 0x1412003c74b0076 0x34c0b0406d9b3a 0x5ec03e82ef02da))))))) (q (q (q (q (q (q (w 0x73417e81b900e2 0x1c20040818046 0x1b641a08162800f 0x2a442d985bd15d2) (w 0x39601182db05fa 0x5b407a807d049d 0x6e40d681d30766 0x3d601182db05fa)) (q (w 0x7244ba81ed1f29 0x1d0439f84f504e2 0xd0477f8aeb0032 0x2ba455187a10db2) (w 0x3d451c8a5f0006 0x2a4417e82db01ca 0x287401d802315c6 0x1cfc0f64019800e))) (q (q (w 0x1d4457486d91812 0x136c5518a9105fa 0x25d40118ae30d56 0x39654885bf04e2) (w 0xbe440c8d831e3d 0x234c1e283bb1386 0x10dc106883f1056 0x2b5c0728a7d04ce)) (q (w 0x3961c582151522 0x2bac3a887a115d1 0x3965718a9101ca 0x28e457187b710c5) (w 0x5cc548905f01ca 0xec50e8019129a 0x1f1a00cc007140e 0x3d631080e58f0e)))) (q (q (q (w 0x1d0439f822f00b9 0x392089c02307aa 0x2ba2072c6210e2a 0x1b341db83df0eee) (w 0x117412c864f0766 0x220c5b288c51d82 0x1042df88fb212a 0x1c545488081129a)) (q (w 0x10601181cd05fa 0xc7c13b879301b1 0xfe46528205062a 0x4561c58221026e) (w 0xba416b8a05001d 0x3e011876318aa 0x2ddc01e829f1b95 0x2e3428d882b01b6))) (q (q (w 0x4340e48741068a 0x3c4ba811501fa 0x1e1474e86df0056 0x2ba455187630682) (w 0x16f42da85bb0006 0x1c5456b8a910b66 0x28e411081cd05fa 0x8c02080e515d6)) (q (w 0x316c15a800e807b 0x2a8c1a086190226 0xbf4548800315d2 0x25d43a8810d8046) (w 0x2a440b98621022a 0x28e40e682fd0e2a 0x8c02080e515d6 0x78c0f780d88227))))) (q (q (q (q (w 0x19447d80db037a 0xd14139851b056a 0x25d40e483f90e82 0x1884574810d0682) (w 0xbf42e781cd0e2a 0x44c07e87510046 0xe2c5488173007a 0x1040728aeb1472)) (q (w 0x281c01d8a1d0032 0x794325403d800e 0x73417e87410e86 0x3343a240658046) (w 0x362066c0230a36 0x1c3c1858305097a 0x123c16782e90ed2 0x15f42c186e10dbe))) (q (q (w 0x194066873f03da 0x10c3b181cd05fa 0xc551861915d2 0x131a021c0231522) (w 0x11c429184cd0aea 0x4b46db81cf010e 0x2e40fe4065839a 0xacc19880f905d2)) (q (w 0x240bc800d0686 0x186403280430022 0xbf40018ae91546 0x25342df817320be) (w 0x25d43a880231522 0x2bac01e905f022a 0x28e407282210716 0x5cc17e81cd0082)))) (q (q (q (w 0x1c50e8a910076 0x3601180190e2a 0xa7c02287f3196d 0x2004405888d03b6) (w 0x8840be82050fee 0x37f2008c3f9026e 0x3f40e48743068a 0x14c436f802b0022)) (q (w 0x5cc2d087150b66 0x4dc1268ae90c42 0x61c77c831907f2 0x2bac51c8ad7140e) (w 0x14cc50e8975008e 0xec00c800d14fa 0x1c54880031546 0xb041ce89790046))) (q (q (w 0x2ff477c831d0632 0x25d409b818707f2 0x287456b8a91140e 0xbf400c800d14fa) (w 0xd040db803b1472 0x46011800715d2 0x1b8436f8619001d 0x16cc07a853115d6)) (q (w 0x2a440018aa30c42 0x3e0118ae90682 0x90c641809f0215 0xe6418a81bd016a) (w 0xb647e883cf087e 0x88c11388311c4e 0x12bc0988d830fae 0x5fc2b188fb00c6)))))) (q (q (q (q (q (w 0x2b5c05e877902fa 0x18840b985a10e2a 0xf540db8ae90a66 0x2a4401280031546) (w 0x223440088410442 0x221c455888316ca 0x960118a7d1aee 0x3bc433380b70f39)) (q (w 0x4342be831700ba 0x1cf43a187c70c32 0x3c01280fd0392 0x281c1a0801107aa) (w 0x342d08715143a 0x188401d81730032 0x2a440018aa315d2 0x8c0038a3905fa))) (q (q (w 0x1f5c4208358801f 0x35dc0338131111a 0x16fc1338779039e 0x884007894d20be) (w 0xec0b98a071472 0x14cc50e8ad71522 0x64003800d14fa 0x614051823c801f)) (q (w 0x367c6f5847b00a6 0x3bc407b857f0bba 0x5cc2d0807102ca 0x2a440018aa30c42) (w 0x29f438a80e904d2 0x2ba41ef817b0e86 0x73a008c02305fa 0x16fc10a900f025a)))) (q (q (q (w 0x25d4008894d1abe 0x2bac07e8743008e 0x3a43d281d302f6 0x1c5450e800f07be) (w 0x188401d81730b42 0x640068a7d0a66 0x2a440018aa315d2 0x3e01182fd000e)) (q (w 0x1932012c209038d 0x85401b8c6f085a 0x444a681250b7e 0xd14376802512ea) (w 0x5ec566826915d6 0x3a43d281d30766 0x3c1c58a3907be 0x287401d817305fa))) (q (q (w 0x3453e85330e2a 0x1c5488ae90032 0x1c54887510046 0x2cbc001858a800f) (w 0xa4c3d78923151e 0xaf2006c007164e 0x122007c4ab0eb6 0x46003875b196a)) (q (w 0x24f2007c007001e 0x11fc2f380e30282 0xf1c0188a6d152a 0x1aa4597858b0eb6) (w 0x3c0e580230f4e 0x1aa4597858b001a 0x660068177000e 0xae05d85dd0281))))) (q (q (q (q (w 0xbfc009833d1296 0x52c0b680d303e2 0x240f387c512e6 0xfc69380831c86) (w 0xbf4149815104fe 0x1dc4125875b0c42 0x248c0068061085e 0x286c00380011596)) (q (w 0x360118019001e 0x3e0018cb500d5 0x40200cc0071eca 0x4dc1e58def0fee) (w 0x2b6c1c58df712ee 0xc0c06e403b87f6 0xb42e8403d8046 0x1440b680db0246))) (q (q (w 0xbf41ea803d0506 0x17c0e9403d8046 0x834021c3b70083 0xec01e894f0212) (w 0x1ebc66b8adb0502 0x1aa417e87a700de 0xe2c2b7800300d6 0x1ebc51d403b8046)) (q (w 0x647b987bd0076 0x66003800d140e 0x1e9c65a80a91529 0x323c2af87511452) (w 0xee00c8007001a 0x171401e80ff12c9 0x64a022ca8b167e 0x259401e893d0752)))) (q (q (q (w 0x166c1038045089e 0x18843d38a9500de 0x88421786a902e6 0x2a2c3ad83c70716) (w 0x334201ec75114da 0x281c01e80070f7a 0x1c006803b0032 0x2a3a00cc019191e)) (q (w 0x3e5478751001e 0x1fec5bb8ad500d9 0xe2c110883b107e 0xec021843a8077) (w 0xa4c66b83fb02e2 0x8c1c5822105fa 0x29ec0008acb15a6 0x2b940e28a8f001e))) (q (q (w 0x3400c8a1b1922 0x2a0a006ca07000e 0x1d6c1e380c302a2 0x2c9c65c8a6d057e) (w 0x1e1c3e2400f922a 0x6621787150c42 0x4c19e802b1279 0x34c0f8896505fe)) (q (w 0x11fc0c88bf302da 0x20c01f800903ce 0xbf4149815104fe 0xf1c38a80010c42) (w 0x3c018842f0eb6 0x245465c8a6d001a 0x6454a8023000e 0x3400787710062))))))))) (q (q (q (q (q (q (q (q (w 0x8c0204009800e 0x16fc07e8948801f 0x193c47f83c308ba 0x3c3c083410c92) (w 0xa4c0a889130a66 0xc01f8b2705fa 0x3465a80230eb6 0x1d6c0048003007e)) (q (w 0x15c42e84013800e 0x8c17e807d0982 0x7c417f82d68033 0xbf400c816d01a6) (w 0xb2c1f6402b8046 0x174417786490982 0xbf40d581d30786 0x1d4400940318046))) (q (q (w 0x4400440138012 0xf60a880068023 0x8c17e8293001d 0x6f46f880e0807f) (w 0xbfc02b805b05ba 0x5b406981f105ea 0xfc13f808303ce 0x7fc00082fd0526)) (q (w 0x4c2178023000e 0x1d40b640418022 0xa342cd81e307aa 0xbf4149803f0ec2) (w 0xcfc07880438046 0x4c008804102b6 0x3438a80070c42 0x1d6c0a880488023)))) (q (q (q (w 0x3062009c0070012 0x2400880130ea2 0xf44854009800e 0x1c3ad80490012) (w 0x1bd2004c009141a 0x25940b683f9062a 0x8c17e802b0032 0x23b404682948023)) (q (w 0xea401887891abe 0x330c5498011167e 0x2a0c1688a950f3e 0x10bc0b987150002) (w 0x340048cb50d5e 0x46011800705fa 0x4e4c9875100d5 0x4c06a879f13dd))) (q (q (w 0x1c0048cb50022 0x4e001806a8023 0x4454481cb1535 0x460038001196a) (w 0x2aa00cc3fb0c89 0x2ddc0da402b8716 0xb140cd883f0ee6 0x259402188ed063e)) (q (w 0xe2c11087150056 0x18840b9803f076e 0x1e7c5498a6d0a66 0x43c49e402b952a) (w 0x2a543cf8a930056 0x29b429986870032 0x884217800d0002 0xa4c17e80090716))))) (q (q (q (q (w 0x1c008803f076e 0xec49d40198046 0x11740ae90750206 0xd0441b864f165a) (w 0xfec3e2843b0f02 0x10bc38a86210f0e 0x8c1db838b0442 0xe2c0c38bfc8057)) (q (w 0x1b341e186488063 0xc7c363819b01fa 0xc44bb804311fa 0x5cc53f85330d0e) (w 0x404c1db838b0442 0x1c5401f83410f8a 0xa4c17e842f0c42 0x3450387510046))) (q (q (w 0x6400380110012 0x2234179826c8063 0x14cc08f82b3039e 0x1f14088906312a2) (w 0x1c543108a8115be 0xe2c110842f02e6 0x35dc766403d8046 0xc54220883f16ee)) (q (w 0x1e7c1f28731023a 0x640158031007a 0x1d841db859b0aca 0x281c17e8293007e) (w 0x5cc00380010c42 0xe2c0068221085e 0x6601180090022 0xfc3cf802b15a1)))) (q (q (q (w 0x2b3c00182fd0526 0x8c0008a890ea2 0x1c50380110032 0x4a008c00d0012) (w 0x283400cccb50ea2 0x2d9a015c0070022 0xc63278c6f08ba 0xd043c08935012a)) (q (w 0x28340048221001a 0xbf401f80111416 0x8c00382930056 0x460088a0d1fbe) (w 0x2a0c49e83e503ed 0x34943d98cb50102 0x438a87ab152a 0x84465788808057))) (q (q (w 0xa5c49e81a70ef6 0x29b401f86870372 0x2a545498d250056 0xbf414987ab0f66) (w 0x1d6c1e387150002 0x64015ca290046 0x1c00680090022 0x6e41a087c48033)) (q (w 0x1e04018403d8046 0x24dc3e28a270b7e 0x1c543c3803d1726 0x172c44040318c42) (w 0x29fc10a868718de 0x1d4401186ed07ce 0x11241f2821104ee 0x1e1c01e80310f66)))))) (q (q (q (q (q (w 0xfc01587150c42 0xc6011829305fa 0x1d6c018875116b9 0x1ecc7af40318056) (w 0x400c80311462 0x1c00680110056 0x8c0bd40078012 0x3601181c88013)) (q (w 0xd12008c02303a5 0x8c12e40198046 0xc601182ee8057 0xd0201ec02307bd) (w 0x8c18840418046 0x116011828c8087 0xa5a023c02306bd 0x8c15940498046))) (q (q (w 0x14e01183aa80a3 0xf5202bc0230765 0x8c1f0405b8046 0x17e01182c080bb) (w 0x104a030c02307d5 0x8c04940638046 0x19e011846880cb 0x122a035c0231b89)) (q (w 0x8c17d406d8046 0x1f601180ee80e3 0x46a043c02302e9 0x8c16340938046) (w 0x27e0118570812b 0x75a051c0230245 0x8c30f40a98046 0x2d601182f68157)))) (q (q (q (w 0xbf205bc02304b1 0x8c00540b98046 0x2ee01184a48017 0x662013c023004d) (w 0x8c0a440bd8046 0x160118004819b 0x82a06ac02304fd 0x8c19040dd8046)) (q (w 0x38e01182ac81c3 0x29203dc02300f5 0x8c04240a58046 0x2260118088810b) (w 0x3a2072c02303e9 0x2cd404140238046 0x3a605c80d5039a 0x20c02881e701ad))) (q (q (w 0x20e05c80d5001e 0x37c0d98781001d 0x35e097800f8172 0x3f9a06fc0071791) (w 0x2ac40038a850f5e 0x3be00380df1566 0x2ba2078c0070f29 0x3bc3dd87b51a3e)) (q (w 0xe2c09b882681eb 0x1eec53340f787f6 0x36a07ac0f501de 0x1ee44ae40a38146) (w 0x174c02c40f992ee 0x3fe07a8a4080b3 0x2b8c080c58700dd 0x3be07a80ef01fe))))) (q (q (q (q (w 0x3d407783d31541 0x3d3403c8aaa81df 0x2acc538800f071a 0x3bc38a8151003e) (w 0x1c0058a2d07f6 0x3e0038919164e 0x2c00787710f89 0x1e1c07787151232)) (q (w 0x32d4559400f800e 0x7e0038a7101be 0x10437680c71281 0x401f8aab076e) (w 0x7c25580df1566 0x7e007800701de 0x2040e681f90249 0xfc09440798e2a))) (q (q (w 0x44004801900f2 0x7c516803d00ae 0x1c54280ef0172 0x1c55a800f02e6) (w 0x1c128400981e2 0x260048007152e 0x3c84096815711d9 0x234441688ab06e2)) (q (w 0x34945368eeb11aa 0x1c5454480e90536 0xfec07780090b12 0x35c0a88a91071a) (w 0x3bc38a8915002a 0x1d2c59380090f0e 0x3a43d88924801f 0x2ac0a18156802b)))) (q (q (q (w 0x39744528f2111f6 0x5440418a7d0cfa 0x2b3407786ed0b12 0x35c3d88925002a) (w 0x3c3d88a3907f6 0x3bc38a8b270f72 0x1d1c007c0090f0e 0x24940a88a5e802b)) (q (w 0x3c0048101002a 0x3bac057813c801f 0x1bb434280bf0e96 0x321c1fd838f0aca) (w 0x3bc00480c90b0a 0x563a3800f000e 0xfcc11a85410181 0x270c3c988fb062a))) (q (q (w 0x28e402c804f195a 0x28e200cc1730f72 0x7e57487b91dd6 0x5344d68793050d) (w 0x2354420882d195a 0x2ba43dc8a39003e 0x25d45f28018803f 0x1ee451c83fb003e)) (q (w 0x2a44566875115d2 0x2e407781cd002a 0x5600780090202 0x66077838f0271) (w 0xa6c00c80070191 0x3c00a80ef0e2a 0x2b3200ccc870e8e 0x28e41fd80ef163e))))))) (q (q (q (q (q (q (w 0x240808ae90f72 0x2c4338401f8032 0x293c03a80db009a 0x10462a805b0152) (w 0x8d430487b90ba6 0x13c2568358807b 0x3dc4ba803d129a 0x32b46cb827d11f6)) (q (w 0x210441688011126 0xe2c00f88d5119e 0x2ba43dc8a3907f6 0x2b5c3c38715140e) (w 0x2b34376800f02e6 0x5400c8a7d04d2 0x1d44004810101de 0x2408080191522))) (q (q (w 0x6f4018800c802b 0x2fc153886a801b 0x9dc42a4019871e 0x22d414e86eb0cea) (w 0x6f4018806a803f 0x239c11a82b50486 0x6400f80f91476 0x22f44168857012e)) (q (w 0x2c2c3488f4d117e 0x8c127800f071e 0x11d4016803308ba 0x4bc05c864909ee) (w 0x3bc38a80090f0e 0x5431d81b3016e 0x8fc04881d4801f 0x194433986750936)))) (q (q (q (w 0x18411f800c8033 0x417418280d8801b 0x2ba415a8019001a 0xb41278101001e) (w 0x2e432484f708ea 0x1c540048787025e 0x18ec0d980b701de 0x240808a67002a)) (q (w 0x244c0798a7c801b 0x566628ae8801f 0x661dd81a10741 0x2e48a800b1451) (w 0x9dc0a3820305c9 0x5b40f88965062a 0x23c1fd8b07010a 0x2e4340800b00f6))) (q (q (w 0x2e53681cd1506 0x2a0c00581e913f1 0x2407787150e96 0x331c548400b801a) (w 0x4c5f0401f94da 0x343a880238a2a 0x2e004800b003e 0x2a8a00bc315002d)) (q (w 0xe3c551402d84ca 0xe3405340318306 0xf60e5801e8067 0xf2019c0310066) (w 0xc60188033071e 0x3c1c587bf144d 0x2c018875b198e 0x230a005c00d0012))))) (q (q (q (q (w 0x96c68f400f801a 0x2f540058007001e 0x5c841400f801a 0x1bb400bc92107f6) (w 0xc6109891d121a 0xb4c3768687002d 0x28a200bc75b005a 0x5c3a883c704be)) (q (w 0x1ec43df85150062 0xfc1db806f0dd2 0x3c000875b0526 0x2407780070172) (w 0x5e00584ab001a 0xb60c1838b1455 0x233c1b58c1f0821 0x11fc1fd8ec70552))) (q (q (w 0xc648e890d0dda 0x333420883671841 0xc41c5813f1462 0xa4c37487bf005a) (w 0x2c00b800f0002 0x260778009001a 0x2aca005c1071521 0x1d44005400d813a)) (q (w 0x243a5800a801f 0x1e8c00780148017 0x2c004800d15d6 0x1e7c7f3400b800e) (w 0x2c0038a85156e 0x1ea4099400d8012 0x24005800d0202 0x283408080988013)))) (q (q (q (w 0x1e00380091422 0x1c50681cb141d 0x7ac15740078012 0x2a4c004c2db00a2) (w 0x38405c802b151e 0x24574400b800e 0x38405c802b15c6 0x113c013400d800e)) (q (w 0x6f41d1804302ce 0x2b9455a80ed07ca 0x335c0f58051008a 0xa4c65a82af19aa) (w 0xac3a5800d0202 0x1c07080b900fa 0x1d2c011400d8016 0x2e005800d001f))) (q (q (w 0x2e403380d501b5 0x59c0ef400d800e 0x2a5459f844f12ca 0x32d43d38a8501da) (w 0x1f43a38a910202 0x15404381b70e62 0x38407180b905b6 0x563b8842f000e)) (q (w 0xfbc5f4812d0085 0x2a5459f85e71b26 0x2a443dd87a7150a 0x6dc00a8a830e8e) (w 0x2a3c16d8055010e 0x1407080e30172 0x2c3a8800b000e 0x19404980da8017)))))) (q (q (q (q (q (w 0x5600380e30056 0x6b402481eb0421 0x2e45478a2905b6 0x5e005800701c2) (w 0x39451b80091475 0x1c07080b90056 0x2600b87510016 0x2a4c096805300a1)) (q (w 0xe5c342874700e6 0x10bc07180fd01c2 0x245403e8a89002a 0x2a140038089001a) (w 0x11f4095400b8012 0x1b4c378871d0cbe 0xf343bb81a30342 0x231444788ab0386))) (q (q (w 0x220444389651012 0x1a2c704888d1106 0x14454983e50f8a 0xabc343827703d6) (w 0x2a44037829304a6 0x2a240438a850016 0x2e403e802b1486 0x38c07e80e1076e)) (q (w 0x1421780090e2a 0x541b285650a2e 0x282005c0070112 0xdf465f800d8052) (w 0x2ba402881eb00a6 0x38405c802b0e96 0x5e3a8800701c6 0x1b3413540238016)))) (q (q (q (w 0x67c22e84510c9e 0x22ac0e18ec10346 0x220c443880916ca 0x1a1c6bb8135111a) (w 0x253c00d85bf0a66 0x30e46628281159e 0x38c07e83b700fa 0xd942b28517000a)) (q (w 0x1bc0058089002a 0x7ac02887c50f0e 0x38401580b9055e 0x10bc00380230526) (w 0x2c3a880090e2a 0xdf438980a08017 0x2e401581eb00a6 0x5600380e301c2))) (q (q (w 0x2a4400a805113f1 0x40400dc00701c2 0x2c08080170016 0x38400a80508017) (w 0xbb468b4017800e 0x1c07080b901a6 0x1344254889a8047 0x5b401b833d0362)) (q (w 0xa9415887130176 0x39c6af87c50046 0x6bc00e806f0526 0x2e41b28015008a) (w 0x2438a80e101c6 0x1c03e800b085e 0x22a00ac0171526 0xff41fa816b1f1a))))) (q (q (q (q (w 0x199445285f70be2 0x1b2c13b86ed0552 0x2a54343847f029e 0xa4c3d4801f055e) (w 0x2a4c00a801b0eb6 0x290c5448a83002e 0x2e403e802b1516 0x2c004800701c2)) (q (w 0x54005800e802b 0x29e2005c0150ea2 0x7ac029837d001a 0x144839400d8056) (w 0x2e40728a29001a 0x1c5400380e101c6 0x15e2004c00b0012 0x2c05c800700ba))) (q (q (w 0x1c4c05a400d8012 0x1240d381eb0472 0x38c07080b91452 0x27ba003c00b000e) (w 0x1e0038009001a 0x378c082818112b1 0x312004cb7700ee 0x8841ac80cb15f2)) (q (w 0x365c004400b8716 0x20ec41f8b110ff6 0x4ec4134009906e 0xc64062800b110a) (w 0xfec00489c306b2 0x27da004c38b0442 0x1c11b800b800e 0x36c0668010801b)))) (q (q (q (w 0x1c52c400f813e 0x5604980a28023 0x11c03680cd022d 0x36ca00ac089002a) (w 0x1c76f4017800e 0x10a00bc0170eaa 0x1c173401b85aa 0x163c04a80bc803b)) (q (w 0x1d41138e2a803f 0x25ac479831501a2 0xe2c01286330136 0xfec00f891b0442) (w 0x540208a13001e 0x1a1c376878700e2 0x29cc29980011572 0x1c3d78abf0352))) (q (q (w 0x158c24180208047 0x3ec3f78ec1096e 0x1c9436b8bdd08be 0x2cb461588ab146a) (w 0x2204442888716ca 0xc7c18c831d1106 0x86c2df8e970c5a 0x1a1c29980231286)) (q (w 0x2ae455f8a730dda 0x455d8a2f150e 0x1c3d781a90ee2 0x12c0d480350043) (w 0x91a011c00d002e 0x1d5433f81450da2 0x6fc44040258ee2 0x940af8c6f00be)))))))) (q (q (q (q (q (w 0xaac722831d0bc2 0x8c29981710136 0x19fc376908304f6 0x1dc41fd838b0376) (w 0x3d9c1108a07036e 0x104038800f003e 0x1ebc3c38021002a 0x33c00680170096)) (q (w 0x12c3c380150042 0x3f12012c00d002e 0x143c28887d302d2 0x89c05880631906) (w 0x59447a831500ea 0xec4b68cad1386 0x88429981a50072 0x29d45658a8907f6))) (q (q (w 0x945638a15123a 0x1e1c00a8a070002 0x1c43d7800f003e 0x5c02581a90082) (w 0x12c0108357001a 0x21b2007c00d002e 0x644b2401582aa 0x23b46b880151752)) (q (w 0x233c18f831d1126 0x376c30e827b119a 0xfec376867f1746 0x23b200cc5c30b72) (w 0x1bb400a8e5d192a 0x17bc00c80ac802b 0x19fc49e801512ca 0x11dc3aa83fb0a66)))) (q (q (q (w 0x543aa8068802b 0x6ec2c78b2f01ba 0x14cc1558f670f5e 0x1e1c0dd867f0046) (w 0x5c02580210f5e 0x40cb800f001a 0x3400b804b0042 0x2940b3801a802b)) (q (w 0x6e0d480348033 0x259400480191419 0x6a429980b3127a 0xaac13187550002) (w 0x6ec00d85330d1a 0x1ebc3c380210442 0x400a81970096 0x3400b804b0042))) (q (q (w 0x12c0108357001e 0x1c148800d002e 0x343d980168013 0x1c4c140098012) (w 0x24001800a801f 0x1452005c00f0e9e 0x242b280131ec6 0x72c48a400f8016)) (q (w 0x3e00e800e802b 0x88470f8275161d 0xfec00780090bce 0x3348648b7e802f) (w 0x9dc46781f11126 0x2e8c6ed8b43011e 0x179c1fd8017002a 0x3ac0938a871452))))) (q (q (w 0x1d6c00983c70186 0x242b2800f0016 0x14403f4015800e 0x7ac0f1802e802f) (w 0x131c2d98ef3002e 0x23b4440808d0c4e 0x243c564852308f6 0x2940028b53051e)) (q (w 0x179c0938015141a 0x46928a290a2a 0x3ac543867f0e2a 0x1d6c00983c70186) (w 0x242b2800f0016 0xc01d000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,123158188253281),(1,8322211925),(3,229),(4,15033426006),(6,248),(8,121),(14,125),(299,16711950460),(328,15302656096),(371,1867901),(513,17047519358),(650,16913186940),(1253,139101173907540),(1366,140204443664468),(1639,138553766936661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2713990 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0xc28a80111395 0xb9c00080090aca 0x95c0038291000e 0x6003800d05ce) (w 0x2a52001c0070806 0xb9c0068aad0002 0x1c6674001800e 0x3400180010f3e)) (w 0x3a 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  intro h20 h44 h58 h64 h92 h106 h123 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2713990 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z778,Z4048,Z778,Z778⟩,Z1566,Z2409⟩,⟨⟨Z179,Z3758,Z179,Z179⟩,⟨(R Z959 u20 20),Z4113,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1774,Z2649⟩,⟨⟨Z463,Z3919,Z463,Z463⟩,(R u85 Z1157 85),(R u37 Z1959 37),Z2839⟩,⟨⟨(R Z590 u44 44),Z3984,(R Z590 u44 44),(R Z590 u44 44)⟩,(R (R Z1391 u92 92) u123 123),(R Z2221 u123 123),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z796,Z4064,Z796,Z796⟩,Z1597,Z2435⟩,⟨⟨Z287,Z3822,Z287,Z287⟩,⟨Z1022,Z4129,Z1022,Z1022⟩,Z1811,Z2680⟩,⟨⟨Z499,Z3935,Z499,Z499⟩,Z1213,Z2009,Z2875⟩,⟨⟨Z621,Z4000,Z621,Z621⟩,(R (R Z1470 u25 25) u61 61),(R Z2275 u106 106),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z820,Z4080,Z820,Z820⟩,(R Z1632 u64 64),Z2580⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4145,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1859,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z525,Z3952,Z525,Z525⟩,(R u121 Z1265 121),Z2044,(R u121 Z2943 121)⟩,⟨⟨Z693,Z4016,Z693,Z693⟩,Z1512,Z2343,(R u128 Z3311 128)⟩⟩,⟨⟨⟨Z139,Z3666,Z139,Z139⟩,⟨Z922,Z4097,Z922,Z922⟩,Z1724,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z404,(R Z3900 u20 20),Z404,Z404⟩,⟨(R u85 Z1104 85),Z4161,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1901 101),Z2797⟩,⟨⟨Z554,Z3968,Z554,Z554⟩,(R Z1339 u122 122),(R Z2112 u106 106),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z749,(R Z4032 u20 20),Z749,Z749⟩,Z1540,Z2385,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z784,Z4052,Z784,Z784⟩,Z1573,Z2415⟩,⟨⟨Z184,Z3762,Z184,Z184⟩,⟨Z970,(R Z4117 u106 106),Z970,Z970⟩,Z1787,Z2655⟩,⟨⟨Z472,Z3923,Z472,Z472⟩,(R u85 Z1167 85),(R u37 Z1969 37),Z2852⟩,⟨⟨Z598,Z3988,Z598,Z598⟩,Z1397,Z2256,Z3231⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,(R Z4068 u106 106),Z806,Z806⟩,Z1602,(R Z2459 u64 64)⟩,⟨⟨Z293,Z3828,Z293,Z293⟩,⟨Z1031,Z4133,Z1031,Z1031⟩,Z1817,Z2684⟩,⟨⟨(R Z510 u106 106),Z3939,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1218,Z2019,(R Z2883 u64 64)⟩,⟨⟨Z645,Z4004,Z645,Z645⟩,(R u85 Z1482 85),(R u37 Z2291 37),(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z827,Z4084,Z827,Z827⟩,(R u128 Z1647 128),(R Z2589 u122 122)⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨(R u85 Z1065 85),Z4149,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1868,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z532,Z3956,Z532,Z532⟩,(R u121 Z1277 121),Z2052,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z715,(R Z4020 u20 20),Z715,Z715⟩,Z1516,Z2358,(R u128 Z3316 128)⟩⟩,⟨⟨⟨Z152,Z3707,Z152,Z152⟩,⟨Z926,Z4101,Z926,Z926⟩,Z1728,Z2630⟩,⟨⟨(R u65 Z434 65),Z3905,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1109 85),Z4165,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1910 37),Z2804⟩,⟨⟨Z558,Z3972,Z558,Z558⟩,Z1347,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z760,Z4036,Z760,Z760⟩,Z1546,Z2389,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,Z4056,Z788,Z788⟩,Z1585,Z2421⟩,⟨⟨Z189,Z3786,Z189,Z189⟩,⟨Z981,(R Z4121 u106 106),Z981,Z981⟩,Z1797,Z2664⟩,⟨⟨Z477,Z3927,Z477,Z477⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2856⟩,⟨⟨Z609,Z3992,Z609,Z609⟩,Z1406,Z2266,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z810,Z4072,Z810,Z810⟩,Z1608,(R u128 Z2467 128)⟩,⟨⟨Z331,Z3832,Z331,Z331⟩,⟨(R Z1039 u92 92),Z4137,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R Z1839 u44 44),Z2688⟩,⟨⟨Z515,(R Z3943 u20 20),Z515,Z515⟩,Z1222,Z2026,Z2889⟩,⟨⟨Z660,Z4008,Z660,Z660⟩,(R u85 Z1490 85),Z2325,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4088,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2594⟩,⟨⟨Z392,Z3884,Z392,Z392⟩,⟨(R u85 Z1073 85),Z4153,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1889 101),Z2765⟩,⟨⟨Z543,Z3960,Z543,Z543⟩,(R Z1309 u25 25),Z2057,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z720,(R Z4024 u20 20),Z720,Z720⟩,Z1527,Z2370,Z3321⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3721,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z930,Z4105,Z930,Z930⟩,Z1754,Z2639⟩,⟨⟨(R u65 Z443 65),Z3909,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1128,(R u101 Z1934 101),Z2813⟩,⟨⟨Z564,Z3976,Z564,Z564⟩,(R (R Z1364 u25 25) u59 59),Z2198,Z3158⟩,⟨⟨Z767,Z4040,Z767,Z767⟩,Z1554,Z2394,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z792,Z4060,Z792,Z792⟩,Z1591,Z2427⟩,⟨⟨Z258,Z3792,Z258,Z258⟩,⟨Z988,Z4125,Z988,Z988⟩,Z1801,Z2676⟩,⟨⟨Z488,Z3931,Z488,Z488⟩,Z1191,(R u101 Z1996 101),Z2865⟩,⟨⟨(R Z615 u92 92),(R Z3996 u106 106),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1447,(R Z2270 u106 106),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z815,Z4076,Z815,Z815⟩,(R Z1628 u64 64),Z2483⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,⟨(R u21 Z1048 21),Z4141,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1846,Z2693⟩,⟨⟨Z519,Z3948,Z519,Z519⟩,Z1227,Z2031,(R u121 Z2939 121)⟩,⟨⟨Z681,Z4012,Z681,Z681⟩,Z1501,Z2333,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4093,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2613⟩,⟨⟨Z400,Z3896,Z400,Z400⟩,⟨(R u21 Z1078 21),Z4157,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1894 101),Z2790⟩,⟨⟨Z547,Z3964,Z547,Z547⟩,Z1331,Z2062,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z724,(R Z4028 u20 20),Z724,Z724⟩,Z1536,(R Z2378 u106 106),Z3326⟩⟩,⟨⟨⟨Z175,Z3747,Z175,Z175⟩,⟨Z953,Z4109,Z953,Z953⟩,(R Z1763 u106 106),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z450 65),Z3914,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z2824⟩,⟨⟨Z586,Z3980,Z586,Z586⟩,Z1381,Z2214,(R u128 Z3186 128)⟩,⟨⟨Z774,Z4044,Z774,Z774⟩,Z1559,Z2401,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z780,Z4049,Z780,Z780⟩,Z1569,Z2412⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z967,(R Z4114 u106 106),Z967,Z967⟩,Z1775,Z2650⟩,⟨⟨Z466,Z3920,Z466,Z466⟩,(R u85 Z1158 85),(R u37 Z1960 37),Z2849⟩,⟨⟨(R Z591 u44 44),Z3985,(R Z591 u44 44),(R Z591 u44 44)⟩,(R (R Z1392 u92 92) u123 123),(R Z2222 u123 123),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z797,Z4065,Z797,Z797⟩,Z1598,Z2437⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1025,Z4130,Z1025,Z1025⟩,Z1812,Z2681⟩,⟨⟨Z502,Z3936,Z502,Z502⟩,Z1214,Z2011,Z2878⟩,⟨⟨Z622,Z4001,Z622,Z622⟩,(R u85 Z1475 85),Z2276,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z821,(R Z4081 u106 106),Z821,Z821⟩,(R u128 Z1636 128),Z2583⟩,⟨⟨Z363,Z3868,Z363,Z363⟩,⟨(R u85 Z1060 85),Z4146,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1865,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z528,Z3953,Z528,Z528⟩,(R u121 Z1268 121),Z2046,(R u121 Z2944 121)⟩,⟨⟨Z694,(R Z4017 u20 20),Z694,Z694⟩,Z1513,Z2344,(R u128 Z3312 128)⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨Z923,Z4098,Z923,Z923⟩,Z1725,(R Z2619 u59 59)⟩,⟨⟨Z405,Z3901,Z405,Z405⟩,⟨(R u85 Z1106 85),Z4162,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z555,Z3969,Z555,Z555⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2139 u41 41) u44 44),(R u121 Z3132 121)⟩,⟨⟨Z753,(R Z4033 u20 20),Z753,Z753⟩,Z1543,Z2386,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z4053,Z785,Z785⟩,Z1580,Z2417⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨Z971,(R Z4118 u106 106),Z971,Z971⟩,Z1788,Z2658⟩,⟨⟨Z473,Z3924,Z473,Z473⟩,(R u85 Z1168 85),(R u37 Z1971 37),Z2853⟩,⟨⟨Z600,Z3989,Z600,Z600⟩,Z1400,Z2257,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z807,Z4069,Z807,Z807⟩,Z1603,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z296 u69 69),Z3829,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1036 u92 92),Z4134,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1818,Z2685⟩,⟨⟨(R Z511 u106 106),Z3940,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1219,Z2022,(R Z2884 u64 64)⟩,⟨⟨Z647,Z4005,Z647,Z647⟩,(R u85 Z1484 85),(R u101 Z2313 101),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z828,Z4085,Z828,Z828⟩,(R u128 Z1648 128),(R Z2591 u122 122)⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u85 Z1066 85),Z4150,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1869,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z539,Z3957,Z539,Z539⟩,(R u121 Z1280 121),Z2054,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z717,(R Z4021 u20 20),Z717,Z717⟩,Z1519,Z2359,Z3317⟩⟩,⟨⟨⟨Z156,Z3708,Z156,Z156⟩,⟨Z927,Z4102,Z927,Z927⟩,Z1735,Z2632⟩,⟨⟨(R u65 Z437 65),Z3906,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1110 85),Z4166,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1911 37),Z2806⟩,⟨⟨Z559,Z3973,Z559,Z559⟩,Z1349,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z761,Z4037,Z761,Z761⟩,Z1547,Z2390,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z789,Z4057,Z789,Z789⟩,Z1586,Z2424⟩,⟨⟨Z190,Z3787,Z190,Z190⟩,⟨Z982,(R Z4122 u106 106),Z982,Z982⟩,Z1798,(R Z2671 u20 20)⟩,⟨⟨Z478,Z3928,Z478,Z478⟩,Z1180,(R u101 Z1987 101),Z2858⟩,⟨⟨(R Z612 u92 92),Z3993,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1407,Z2267,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z4073,Z811,Z811⟩,Z1611,(R u128 Z2473 128)⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨(R Z1040 u92 92),Z4138,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R Z1840 u44 44),Z2689⟩,⟨⟨Z516,Z3944,Z516,Z516⟩,Z1224,Z2028,(R u128 Z2894 128)⟩,⟨⟨(R Z669 u69 69),Z4009,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),Z2329,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4089,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2600⟩,⟨⟨Z395,Z3885,Z395,Z395⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4154,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1890 101),Z2767⟩,⟨⟨Z544,Z3961,Z544,Z544⟩,Z1319,Z2058,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z721,(R Z4025 u20 20),Z721,Z721⟩,Z1529,Z2371,Z3322⟩⟩,⟨⟨⟨Z172,Z3722,Z172,Z172⟩,⟨Z932,Z4106,Z932,Z932⟩,Z1757,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z446 65),Z3910,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1129,(R u101 Z1935 101),Z2814⟩,⟨⟨Z565,Z3977,Z565,Z565⟩,(R (R Z1365 u25 25) u59 59),Z2201,(R u58 Z3175 58)⟩,⟨⟨Z771,Z4041,Z771,Z771⟩,Z1556,Z2395,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3522,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z793,Z4061,Z793,Z793⟩,Z1592,Z2428⟩,⟨⟨Z262,Z3795,Z262,Z262⟩,⟨Z1016,Z4126,Z1016,Z1016⟩,Z1808,Z2677⟩,⟨⟨Z491,Z3932,Z491,Z491⟩,Z1196,(R u101 Z1997 101),Z2866⟩,⟨⟨(R Z616 u92 92),Z3997,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u21 Z1449 21),(R Z2271 u106 106),(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z87,Z3616,Z87,Z87⟩,⟨Z816,Z4077,Z816,Z816⟩,(R Z1629 u64 64),(R u121 Z2516 121)⟩,⟨⟨Z344,Z3862,Z344,Z344⟩,⟨(R u21 Z1049 21),Z4142,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1848,Z2694⟩,⟨⟨Z520,Z3949,Z520,Z520⟩,Z1230,Z2034,(R u121 Z2940 121)⟩,⟨⟨Z684,Z4013,Z684,Z684⟩,Z1503,Z2340,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z883,Z4094,Z883,Z883⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z401,Z3897,Z401,Z401⟩,⟨(R u21 Z1080 21),Z4158,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1895 101),Z2791⟩,⟨⟨Z548,Z3965,Z548,Z548⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2102 121),Z3052⟩,⟨⟨Z745,(R Z4029 u20 20),Z745,Z745⟩,Z1537,(R Z2381 u106 106),Z3327⟩⟩,⟨⟨⟨Z176,Z3752,Z176,Z176⟩,⟨Z954,Z4110,Z954,Z954⟩,Z1765,(R Z2646 u123 123)⟩,⟨⟨Z455,Z3915,Z455,Z455⟩,(R u21 Z1140 21),(R u101 Z1941 101),Z2832⟩,⟨⟨(R Z587 u44 44),(R Z3981 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1384,(R Z2217 u123 123),(R u128 Z3187 128)⟩,⟨⟨Z775,Z4045,Z775,Z775⟩,Z1560,Z2402,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z781,Z4050,Z781,Z781⟩,Z1571,Z2413⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z968,(R Z4115 u106 106),Z968,Z968⟩,Z1782,Z2652⟩,⟨⟨Z470,Z3921,Z470,Z470⟩,(R u85 Z1159 85),(R u37 Z1961 37),Z2850⟩,⟨⟨Z592,Z3986,Z592,Z592⟩,(R Z1393 u123 123),Z2254,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4066,Z804,Z804⟩,Z1599,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨Z1027,Z4131,Z1027,Z1027⟩,Z1813,Z2682⟩,⟨⟨(R Z507 u106 106),Z3937,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1215,Z2016,(R Z2880 u64 64)⟩,⟨⟨(R Z643 u5 5),Z4002,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1478 85),(R u37 Z2278 37),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z822,(R Z4082 u106 106),Z822,Z822⟩,(R u128 Z1641 128),Z2586⟩,⟨⟨Z365,Z3874,Z365,Z365⟩,⟨(R u85 Z1061 85),Z4147,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1866,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z530,Z3954,Z530,Z530⟩,(R u121 Z1271 121),Z2048,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z697,(R Z4018 u20 20),Z697,Z697⟩,Z1514,Z2345,(R u128 Z3314 128)⟩⟩,⟨⟨⟨Z146,Z3670,Z146,Z146⟩,⟨Z924,Z4099,Z924,Z924⟩,Z1726,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z406,Z3902,Z406,Z406⟩,⟨(R u85 Z1107 85),Z4163,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1905,Z2802⟩,⟨⟨Z556,(R Z3970 u106 106),Z556,Z556⟩,Z1341,Z2170,(R u121 Z3137 121)⟩,⟨⟨Z756,Z4034,Z756,Z756⟩,Z1544,Z2387,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z786,(R Z4054 u106 106),Z786,Z786⟩,Z1582,Z2418⟩,⟨⟨Z186,Z3764,Z186,Z186⟩,⟨Z972,(R Z4119 u106 106),Z972,Z972⟩,Z1791,Z2659⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R u85 Z1169 85),(R u37 Z1972 37),Z2854⟩,⟨⟨Z604,Z3990,Z604,Z604⟩,Z1401,Z2258,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z808,Z4070,Z808,Z808⟩,Z1604,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1037 u92 92),Z4135,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1831,Z2686⟩,⟨⟨Z512,Z3941,Z512,Z512⟩,Z1220,Z2023,(R Z2885 u64 64)⟩,⟨⟨Z648,Z4006,Z648,Z648⟩,(R u85 Z1487 85),(R u101 Z2317 101),(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z829,Z4086,Z829,Z829⟩,(R Z1653 u92 92),(R Z2592 u122 122)⟩,⟨⟨Z389,Z3882,Z389,Z389⟩,⟨(R u85 Z1068 85),Z4151,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1870,Z2753⟩,⟨⟨Z541,Z3958,Z541,Z541⟩,Z1282,Z2055,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z718,(R Z4022 u20 20),Z718,Z718⟩,Z1520,Z2365,Z3318⟩⟩,⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z928,(R Z4103 u106 106),Z928,Z928⟩,Z1737,Z2633⟩,⟨⟨(R u65 Z440 65),(R Z3907 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1111 85),Z4167,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1913 37),Z2811⟩,⟨⟨Z560,Z3974,Z560,Z560⟩,(R Z1362 u25 25),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z762,Z4038,Z762,Z762⟩,Z1550,Z2391,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,Z4058,Z790,Z790⟩,Z1587,Z2425⟩,⟨⟨Z191,Z3789,Z191,Z191⟩,⟨Z983,(R Z4123 u106 106),Z983,Z983⟩,Z1799,Z2674⟩,⟨⟨Z484,(R Z3929 u106 106),Z484,Z484⟩,Z1182,(R u101 Z1988 101),Z2859⟩,⟨⟨Z613,Z3994,Z613,Z613⟩,Z1410,Z2268,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z812,Z4074,Z812,Z812⟩,Z1612,(R u128 Z2478 128)⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R Z1041 u92 92),Z4139,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R Z1843 u44 44),Z2691⟩,⟨⟨Z517,Z3945,Z517,Z517⟩,Z1225,Z2029,(R u128 Z2900 128)⟩,⟨⟨(R Z670 u69 69),Z4010,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1496,Z2330,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4090,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2601⟩,⟨⟨Z396,Z3886,Z396,Z396⟩,⟨Z1076,Z4155,Z1076,Z1076⟩,(R u101 Z1891 101),Z2768⟩,⟨⟨Z545,Z3962,Z545,Z545⟩,Z1320,Z2060,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z722,(R Z4026 u20 20),Z722,Z722⟩,Z1532,Z2375,Z3323⟩⟩,⟨⟨⟨Z173,Z3724,Z173,Z173⟩,⟨Z934,Z4107,Z934,Z934⟩,(R Z1760 u106 106),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z447 65),Z3911,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),Z2815⟩,⟨⟨Z566,Z3978,Z566,Z566⟩,(R Z1366 u59 59),Z2205,Z3178⟩,⟨⟨Z772,Z4042,Z772,Z772⟩,Z1557,Z2398,Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z794,Z4062,Z794,Z794⟩,Z1595,Z2429⟩,⟨⟨(R Z270 u5 5),Z3816,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1018,Z4127,Z1018,Z1018⟩,Z1809,Z2678⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,Z1197,(R u101 Z1998 101),Z2869⟩,⟨⟨(R Z617 u92 92),Z3998,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u21 Z1455 21),(R Z2272 u106 106),(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨Z817,Z4078,Z817,Z817⟩,(R Z1630 u64 64),Z2537⟩,⟨⟨(R Z349 u69 69),Z3863,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1052 21),Z4143,(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1853,Z2696⟩,⟨⟨Z521,(R Z3950 u106 106),Z521,Z521⟩,Z1232,Z2042,(R u121 Z2941 121)⟩,⟨⟨Z690,Z4014,Z690,Z690⟩,Z1504,Z2341,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,Z4095,Z920,Z920⟩,Z1712,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z402,Z3898,Z402,Z402⟩,⟨(R u21 Z1085 21),Z4159,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1896 101),Z2792⟩,⟨⟨Z550,Z3966,Z550,Z550⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2106 121),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z747,(R Z4030 u20 20),Z747,Z747⟩,Z1538,Z2382,Z3328⟩⟩,⟨⟨⟨Z177,Z3754,Z177,Z177⟩,⟨Z956,Z4111,Z956,Z956⟩,Z1771,Z2647⟩,⟨⟨Z459,Z3916,Z459,Z459⟩,(R u21 Z1141 21),Z1957,Z2837⟩,⟨⟨(R Z588 u44 44),(R Z3982 u20 20),(R Z588 u44 44),(R Z588 u44 44)⟩,(R (R Z1389 u92 92) u123 123),(R Z2219 u123 123),(R u128 Z3188 128)⟩,⟨⟨Z776,Z4046,Z776,Z776⟩,Z1562,Z2404,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3449,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z783,Z4051,Z783,Z783⟩,Z1572,Z2414⟩,⟨⟨Z183,Z3761,Z183,Z183⟩,⟨Z969,(R Z4116 u106 106),Z969,Z969⟩,Z1785,Z2653⟩,⟨⟨Z471,(R Z3922 u20 20),Z471,Z471⟩,(R u85 Z1166 85),(R u37 Z1962 37),Z2851⟩,⟨⟨Z595,Z3987,Z595,Z595⟩,Z1395,Z2255,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z805,Z4067,Z805,Z805⟩,Z1601,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z290,Z3827,Z290,Z290⟩,⟨Z1028,Z4132,Z1028,Z1028⟩,Z1814,Z2683⟩,⟨⟨(R Z508 u106 106),Z3938,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1216,Z2017,(R Z2881 u64 64)⟩,⟨⟨(R Z644 u5 5),Z4003,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),(R u37 Z2285 37),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z826,Z4083,Z826,Z826⟩,(R u128 Z1642 128),(R Z2588 u122 122)⟩,⟨⟨Z372,Z3875,Z372,Z372⟩,⟨(R u85 Z1062 85),Z4148,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z531,Z3955,Z531,Z531⟩,(R u121 Z1274 121),Z2050,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z708,(R Z4019 u20 20),Z708,Z708⟩,Z1515,Z2354,(R u128 Z3315 128)⟩⟩,⟨⟨⟨Z150,Z3689,Z150,Z150⟩,⟨Z925,Z4100,Z925,Z925⟩,Z1727,Z2626⟩,⟨⟨(R u1 Z417 1),Z3903,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1108 85),Z4164,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1907 37),Z2803⟩,⟨⟨Z557,Z3971,Z557,Z557⟩,Z1346,Z2188,(R u121 Z3138 121)⟩,⟨⟨Z757,Z4035,Z757,Z757⟩,Z1545,Z2388,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z4055,Z787,Z787⟩,Z1584,Z2420⟩,⟨⟨Z187,Z3784,Z187,Z187⟩,⟨Z980,(R Z4120 u106 106),Z980,Z980⟩,Z1796,Z2661⟩,⟨⟨Z475,Z3926,Z475,Z475⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2855⟩,⟨⟨Z606,Z3991,Z606,Z606⟩,Z1404,Z2259,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z809,Z4071,Z809,Z809⟩,Z1606,Z2462⟩,⟨⟨(R Z323 u5 5),Z3831,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1038,Z4136,Z1038,Z1038⟩,Z1834,Z2687⟩,⟨⟨Z513,Z3942,Z513,Z513⟩,Z1221,Z2025,(R u128 Z2887 128)⟩,⟨⟨Z651,Z4007,Z651,Z651⟩,(R u85 Z1488 85),(R u101 Z2320 101),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z830,Z4087,Z830,Z830⟩,Z1659,(R Z2593 u122 122)⟩,⟨⟨Z391,Z3883,Z391,Z391⟩,⟨(R u85 Z1069 85),Z4152,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2764⟩,⟨⟨Z542,Z3959,Z542,Z542⟩,Z1288,Z2056,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z719,(R (R Z4023 u20 20) u106 106),Z719,Z719⟩,Z1525,Z2369,Z3319⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3719,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z929,Z4104,Z929,Z929⟩,Z1750,Z2636⟩,⟨⟨(R u65 Z441 65),Z3908,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2812⟩,⟨⟨Z562,Z3975,Z562,Z562⟩,(R (R Z1363 u25 25) u59 59),(R (R Z2195 u44 44) u59 59),Z3155⟩,⟨⟨Z764,(R Z4039 u106 106),Z764,Z764⟩,Z1553,Z2392,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,Z4059,Z791,Z791⟩,Z1589,Z2426⟩,⟨⟨Z247,Z3791,Z247,Z247⟩,⟨Z985,Z4124,Z985,Z985⟩,Z1800,Z2675⟩,⟨⟨Z486,Z3930,Z486,Z486⟩,Z1190,(R u101 Z1995 101),Z2863⟩,⟨⟨(R Z614 u92 92),(R Z3995 u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1413,Z2269,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z814,Z4075,Z814,Z814⟩,Z1620,(R u128 Z2480 128)⟩,⟨⟨Z335,Z3860,Z335,Z335⟩,⟨(R u21 Z1044 21),Z4140,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z1844 u44 44),Z2692⟩,⟨⟨Z518,Z3946,Z518,Z518⟩,Z1226,Z2030,Z2908⟩,⟨⟨Z671,Z4011,Z671,Z671⟩,Z1500,Z2332,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4092,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2604⟩,⟨⟨Z399,Z3895,Z399,Z399⟩,⟨(R u21 Z1077 21),Z4156,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1892 101),Z2778⟩,⟨⟨Z546,(R Z3963 u20 20),Z546,Z546⟩,Z1322,Z2061,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z723,(R Z4027 u20 20),Z723,Z723⟩,Z1533,(R Z2377 u106 106),Z3325⟩⟩,⟨⟨⟨Z174,Z3746,Z174,Z174⟩,⟨Z936,Z4108,Z936,Z936⟩,(R Z1762 u106 106),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z449 65),Z3913,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1132 21),(R u101 Z1937 101),Z2823⟩,⟨⟨Z567,Z3979,Z567,Z567⟩,(R (R Z1367 u25 25) u59 59),Z2211,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z773,Z4043,Z773,Z773⟩,Z1558,Z2399,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,Z4063,Z795,Z795⟩,Z1596,Z2432⟩,⟨⟨Z284,Z3817,Z284,Z284⟩,⟨Z1019,Z4128,Z1019,Z1019⟩,Z1810,Z2679⟩,⟨⟨Z497,Z3934,Z497,Z497⟩,Z1202,(R u101 Z2000 101),Z2872⟩,⟨⟨Z619,Z3999,Z619,Z619⟩,(R u21 Z1461 21),(R Z2273 u106 106),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z818,Z4079,Z818,Z818⟩,(R Z1631 u64 64),Z2541⟩,⟨⟨(R Z352 u69 69),Z3864,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1053 21),Z4144,(R u21 Z1053 21),(R u21 Z1053 21)⟩,Z1854,Z2699⟩,⟨⟨Z522,Z3951,Z522,Z522⟩,Z1233,Z2043,(R u121 Z2942 121)⟩,⟨⟨Z692,Z4015,Z692,Z692⟩,Z1511,Z2342,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z921,Z4096,Z921,Z921⟩,Z1723,(R Z2617 u49 49)⟩,⟨⟨Z403,Z3899,Z403,Z403⟩,⟨(R u85 Z1103 85),Z4160,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1898 101),Z2796⟩,⟨⟨Z551,Z3967,Z551,Z551⟩,(R (R Z1338 u92 92) u122 122),(R u121 Z2109 121),(R u128 Z3095 128)⟩,⟨⟨Z748,(R Z4031 u20 20),Z748,Z748⟩,Z1539,Z2383,Z3331⟩⟩,⟨⟨⟨Z178,Z3756,Z178,Z178⟩,⟨(R Z957 u20 20),Z4112,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1773,Z2648⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R u85 Z1156 85),Z1958,Z2838⟩,⟨⟨(R Z589 u44 44),Z3983,(R Z589 u44 44),(R Z589 u44 44)⟩,(R (R Z1390 u92 92) u123 123),(R Z2220 u123 123),(R u128 Z3198 128)⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,Z1563,Z2408,Z3437⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
