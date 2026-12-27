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
private def s1872449 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 66528037642343) (lf 141838207991812) (lf 141838207991812)) (node (lf 1482900) (lf 2089087) (lf 1482900) (lf 1482900)) (node (lf 12101532530700077023300) (lf 3539297) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15101272217) (lf 100067638165556) (lf 15101272217) (lf 15101272217))) (node (node (lf 47832447000599) (lf 1941613) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 141304224751857) (lf 1548349) (lf 1548349)) (node (lf 15906513101) (lf 3539321) (lf 15906513101) (lf 15906513101)) (lf 16980353243)) (node (node (lf 8191210140627843104910) (lf 139654017630414) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356211759) (lf 3424537) (lf 35738356211759) (lf 35738356211759)) (node (lf 53331750395921) (lf 1245208) (lf 53331750395921) (lf 53331750395921)) (lf 123710025195735)) (node (node (lf 56628540203047) (lf 17181909224) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758963909) (lf 3244363) (lf 13758963909) (lf 13758963909)) (node (lf 188022797295638) (lf 100066161770526) (lf 188022797295638) (lf 188022797295638)) (lf 9445746396616225063072))) (node (node (node (lf 9740205138888510980100) (lf 66528037642313) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1396149973103861782) (lf 1720444884026638398) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 8560226109437932765320) (lf 3309933) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904298930329) (lf 131953475846196) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 118209782161559) (lf 139104396091621) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738221977645) (lf 141304224555201) (lf 35738221977645) (lf 35738221977645)) (node (lf 1695823) (lf 3359103) (lf 1695823) (lf 1695823)) (lf 16980353229)) (node (node (lf 35736342732825) (lf 13577312604388730732592) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956063) (lf 3359031) (lf 69823350956063) (lf 69823350956063)) (node (lf 132506252353737) (lf 131951596797976) (lf 132506252353737) (lf 132506252353737)) (lf 140202833862815)) (node (node (lf 163831125229612) (lf 17114833147) (lf 163831125229612) (lf 163831125229612)) (node (lf 1630279) (lf 3424599) (lf 1630279) (lf 1630279)) (node (lf 999917878962176198) (lf 1474612) (lf 999917878962176198) (lf 999917878962176198)) (lf 15839592677))) (node (node (node (lf 15944596496403) (lf 16712016103) (lf 15944596496403) (lf 15944596496403)) (node (lf 12752183446) (lf 1153061709118423230) (lf 12752183446) (lf 12752183446)) (node (lf 1695949) (lf 3482023) (lf 1695949) (lf 1695949)) (node (lf 1810525) (lf 139650191573046) (lf 1810525) (lf 1810525))) (node (node (lf 10330428900450345598996) (lf 1957999) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472885) (lf 9482761497348356702400) (lf 139101174472885) (lf 139101174472885)) (node (lf 14966989007) (lf 3506559) (lf 14966989007) (lf 14966989007)) (lf 69825498701915)) (node (node (lf 53328528744465) (lf 1024121) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551833759) (lf 3440961) (lf 140200551833759) (lf 140200551833759)) (node (lf 1794259) (lf 98966515908636) (lf 1794259) (lf 1794259)) (lf 1843297)) (node (node (lf 62126769446957) (lf 68726792364093) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211393167559) (lf 3211615) (lf 118211393167559) (lf 118211393167559)) (node (lf 14564384969) (lf 1753174) (lf 14564384969) (lf 14564384969)) (lf 1612349146718330918))) (node (node (node (lf 12147990677) (lf 16712016101) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136281) (lf 141304359002337) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241787981) (lf 3424633) (lf 6241787981) (lf 6241787981)) (node (lf 68725987057693) (lf 126459138850916) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10604478619) (lf 69826572574799) (lf 10604478619) (lf 10604478619)) (node (lf 138551351550108) (lf 3293443) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040714383) (lf 1179664) (lf 16040714383) (lf 16040714383)) (lf 69825498701903)) (node (node (lf 123705863954577) (lf 1024053) (lf 123705863954577) (lf 123705863954577)) (node (lf 11806208975238511067168) (lf 3547567) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 120960776175764) (lf 123155772080156) (lf 120960776175764) (lf 120960776175764)) (lf 1585320401323032608)) (node (node (lf 16174686353) (lf 1153060609606910140) (lf 16174686353) (lf 16174686353)) (node (lf 126457663258823) (lf 3408225) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904298930391) (lf 1966192) (lf 136904298930391) (lf 136904298930391)) (lf 1908841)))) (node (node (node (node (lf 1409359877) (lf 62129454243913) (lf 1409359877) (lf 1409359877)) (node (lf 12617949332) (lf 69826438225983) (lf 12617949332) (lf 12617949332)) (node (lf 12101532526851584983048) (lf 3359079) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16711885001) (lf 105565196386356) (lf 16711885001) (lf 16711885001))) (node (node (lf 47832447049751) (lf 68727060930661) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738222026805) (lf 141304224751841) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832738501) (lf 3219847) (lf 14832738501) (lf 14832738501)) (lf 15101305037)) (node (node (lf 1318945) (lf 1974385) (lf 1318945) (lf 1318945)) (node (lf 35738356211743) (lf 3473689) (lf 35738356211743) (lf 35738356211743)) (node (lf 62128917192777) (lf 98966247473176) (lf 62128917192777) (lf 62128917192777)) (lf 123710025162959)) (node (node (lf 1441928) (lf 17181909208) (lf 1441928) (lf 1441928)) (node (lf 15369576645) (lf 3260747) (lf 15369576645) (lf 15369576645)) (node (lf 188022327394326) (lf 105563719991326) (lf 188022327394326) (lf 188022327394326)) (lf 1876069))) (node (node (node (lf 10268844169) (lf 128108608659657) (lf 10268844169) (lf 10268844169)) (node (lf 1396146674501730326) (lf 141304358985967) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 8560262138234951729288) (lf 3285391) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136903761928345) (lf 138550545711156) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 118209782210711) (lf 139104127590605) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723839311925) (lf 141303956250849) (lf 68723839311925) (lf 68723839311925)) (node (lf 5436465223) (lf 3383707) (lf 5436465223) (lf 5436465223)) (lf 16980353181)) (node (node (lf 53328528777241) (lf 8892402629997261095088) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691372703) (lf 3473719) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709085524113) (lf 139648178307096) (lf 123709085524113) (lf 123709085524113)) (lf 122610245099679)) (node (node (lf 7315267629) (lf 16980599003) (lf 7315267629) (lf 7315267629)) (node (lf 56630151028807) (lf 3473751) (lf 56630151028807) (lf 56630151028807)) (node (lf 999917878962176150) (lf 1490998) (lf 999917878962176150) (lf 999917878962176150)) (lf 15571132612))) (node (node (node (lf 15944596496389) (lf 136905372803301) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772813337) (lf 1153061708313116862) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794253) (lf 3506545) (lf 1794253) (lf 1794253)) (node (lf 53332555816989) (lf 126457259802696) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 10330428896601853558792) (lf 69826572574823) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472861) (lf 3195139) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040730831) (lf 3539327) (lf 16040730831) (lf 16040730831)) (lf 53332690001999)) (node (node (lf 53330676293657) (lf 991333) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 3473729) (lf 1581121) (lf 1581121)) (node (lf 14564237461) (lf 100066027552796) (lf 14564237461) (lf 14564237461)) (lf 1585320401457348688)) (node (node (lf 62126769446929) (lf 1711436585126035516) (lf 62126769446929) (lf 62126769446929)) (node (lf 127008023060679) (lf 3293535) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711885015) (lf 1835104) (lf 16711885015) (lf 16711885015)) (lf 15973810407))) (node (node (node (lf 1237015) (lf 15638241481) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 141304359002305) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755205) (lf 3449251) (lf 6241755205) (lf 6241755205)) (node (lf 12839492372788972978204) (lf 131956697071716) (lf 12839492372788972978204) (lf 12839492372788972978204))) (node (node (lf 88521223397525) (lf 139654084813030) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 3547567) (lf 1564735) (lf 1564735)) (node (lf 1712209) (lf 98965710602256) (lf 1712209) (lf 1712209)) (lf 69825498701855)) (node (node (lf 123705863938201) (lf 827445) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806208974138999439392) (lf 3457353) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1761367) (lf 139648446742556) (lf 1761367) (lf 1761367)) (lf 9445746397716005191888)) (node (node (lf 131954281685136) (lf 1153060609606779068) (lf 131954281685136) (lf 131954281685136)) (node (lf 126458200178887) (lf 3473761) (lf 126458200178887) (lf 126458200178887)) (node (lf 136903762043033) (lf 2031736) (lf 136903762043033) (lf 136903762043033)) (lf 62129454243941)))) (node (node (node (node (lf 2617319431) (lf 66527500755017) (lf 2617319431) (lf 2617319431)) (node (lf 12617949332) (lf 210015244632158) (lf 12617949332) (lf 12617949332)) (node (lf 12101532530700077023240) (lf 3424615) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 14564270233) (lf 109963242962996) (lf 14564270233) (lf 14564270233))) (node (node (lf 47832446984199) (lf 62129722662989) (lf 47832446984199) (lf 47832446984199)) (node (lf 35738222026781) (lf 141304224751809) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906480325) (lf 3391869) (lf 15906480325) (lf 15906480325)) (lf 16980386013)) (node (node (lf 35736342749209) (lf 13577312605488510992464) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823350956087) (lf 3522841) (lf 69823350956087) (lf 69823350956087)) (node (lf 53331750363153) (lf 100065759117336) (lf 53331750363153) (lf 53331750363153)) (lf 140202833862871)) (node (node (lf 1900720) (lf 16712007896) (lf 1900720) (lf 1900720)) (node (lf 15369609413) (lf 3293515) (lf 15369609413) (lf 15369609413)) (node (lf 1540282755446259734) (lf 109961766567966) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 130307766132933))) (node (node (node (lf 13490135177) (lf 15638257893) (lf 13490135177) (lf 13490135177)) (node (lf 1556663) (lf 1153061709118554334) (lf 1556663) (lf 1556663)) (node (lf 8560262142083443753096) (lf 3375473) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6376104027) (lf 139650057355316) (lf 6376104027) (lf 6376104027))) (node (node (lf 117658348617879) (lf 131957302001868) (lf 117658348617879) (lf 117658348617879)) (node (lf 35738221912093) (lf 141303956250817) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449862223) (lf 3441023) (lf 7449862223) (lf 7449862223)) (lf 1826911)) (node (node (lf 53330676293661) (lf 2056403) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117047) (lf 3522871) (lf 140200686117047) (lf 140200686117047)) (node (lf 8855378520966094717072) (lf 86871887822876) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 122609976598687)) (node (node (lf 1450033) (lf 139654890217690) (lf 1450033) (lf 1450033)) (node (lf 56630687899719) (lf 3539287) (lf 56630687899719) (lf 56630687899719)) (node (lf 972895731106496662) (lf 1572928) (lf 972895731106496662) (lf 972895731106496662)) (lf 1892455))) (node (node (node (lf 10537345173) (lf 16175145189) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 1148555359906676926) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794255) (lf 3539313) (lf 1794255) (lf 1794255)) (node (lf 68725987057741) (lf 131954818023496) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 10330428900450345598984) (lf 62129856897103) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100905971869) (lf 3227907) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040714439) (lf 85771570872336) (lf 16040714439) (lf 16040714439)) (lf 69825498701911)) (node (node (lf 106113677910169) (lf 991285) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356228145) (lf 3506497) (lf 35738356228145) (lf 35738356228145)) (node (lf 120960776290500) (lf 105563585773596) (lf 120960776290500) (lf 120960776290500)) (lf 1585320401457348640)) (node (node (lf 12953460881) (lf 141304224768189) (lf 12953460881) (lf 12953460881)) (node (lf 127008023109831) (lf 3318163) (lf 127008023109831) (lf 127008023109831)) (node (lf 14564384921) (lf 1867876) (lf 14564384921) (lf 14564384921)) (lf 15571148998))) (node (node (node (lf 30238650343447) (lf 16712081641) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279119897) (lf 141304358969585) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315628109) (lf 3473785) (lf 7315628109) (lf 7315628109)) (node (lf 15101305051) (lf 131956831289446) (lf 15101305051) (lf 15101305051))) (node (node (lf 103914386186389) (lf 131957436235982) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244535) (lf 3211529) (lf 35738356244535) (lf 35738356244535)) (node (lf 53331750395977) (lf 85772107743256) (lf 53331750395977) (lf 53331750395977)) (lf 69825364418591)) (node (node (lf 123705863905425) (lf 206716307046456) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595480224) (lf 3490121) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 52232641372183) (lf 1294366) (lf 52232641372183) (lf 52232641372183)) (lf 8302034753247350751392)) (node (node (lf 1540277) (lf 1139548160517701820) (lf 1540277) (lf 1540277)) (node (lf 1646665) (lf 3490145) (lf 1646665) (lf 1646665)) (node (lf 15101272265) (lf 2064508) (lf 15101272265) (lf 15101272265)) (lf 66527500755045)))) (node (node (node (node (lf 1122313) (lf 66528037642341) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 210015244632126) (lf 1499191) (lf 1499191)) (node (lf 128106595147913) (lf 3457383) (lf 128106595147913) (lf 128106595147913)) (node (lf 16711884953) (lf 123157382692916) (lf 16711884953) (lf 16711884953))) (node (node (lf 118208171548823) (lf 13429788191944442740780) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723839311931) (lf 141304224686305) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906611405) (lf 3416479) (lf 15906611405) (lf 15906611405)) (lf 15101304989)) (node (node (lf 53328528793625) (lf 13577312605488242360368) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823350956079) (lf 3309867) (lf 69823350956079) (lf 69823350956079)) (node (lf 62127843385361) (lf 126454038577176) (lf 62127843385361) (lf 62127843385361)) (lf 140202833862863)) (node (node (lf 1900680) (lf 140754200363224) (lf 1900680) (lf 1900680)) (node (lf 125358017413317) (lf 3359063) (lf 125358017413317) (lf 125358017413317)) (node (lf 119311441748167) (lf 139648580960286) (lf 119311441748167) (lf 119311441748167)) (lf 129757943210180))) (node (node (node (lf 1220629) (lf 16175145191) (lf 1220629) (lf 1220629)) (node (lf 1499286) (lf 1153061709118554302) (lf 1499286) (lf 1499286)) (node (lf 181425459019852) (lf 3457393) (lf 181425459019852) (lf 181425459019852)) (node (lf 9224371956933029675162) (lf 109963377180726) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1253401) (lf 138554573168844) (lf 1253401) (lf 1253401)) (node (lf 106115557138589) (lf 9482770504547611443392) (lf 106115557138589) (lf 106115557138589)) (node (lf 14027448519) (lf 3473791) (lf 14027448519) (lf 14027448519)) (lf 53332690034775)) (node (node (lf 35736342700049) (lf 2048210) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200686117023) (lf 3375425) (lf 140200686117023) (lf 140200686117023)) (node (lf 1761491) (lf 1277980) (lf 1761491) (lf 1761491)) (lf 140202699579551)) (node (node (lf 62126769446959) (lf 2072701) (lf 62126769446959) (lf 62126769446959)) (node (lf 56630687883271) (lf 3277149) (lf 56630687883271) (lf 56630687883271)) (node (lf 15101272279) (lf 1638472) (lf 15101272279) (lf 15101272279)) (lf 1612349146718330950))) (node (node (node (lf 12147957909) (lf 136904835899593) (lf 12147957909) (lf 12147957909)) (node (lf 66524816023607) (lf 141304359002361) (lf 66524816023607) (lf 66524816023607)) (node (lf 14631420108) (lf 3375481) (lf 14631420108) (lf 14631420108)) (node (lf 53332555702301) (lf 139651399532616) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 972865490711134344) (lf 62129856897071) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105565801316508) (lf 3252619) (lf 105565801316508) (lf 105565801316508)) (node (lf 16040845519) (lf 86871082516496) (lf 16040845519) (lf 16040845519)) (lf 53332690001951)) (node (node (lf 123705863954585) (lf 1024101) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806208975238779568160) (lf 3522881) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 120960776290452) (lf 109961632350236) (lf 120960776290452) (lf 120960776290452)) (lf 1585320401457250336)) (node (node (lf 16174817457) (lf 1153060609606910172) (lf 16174817457) (lf 16174817457)) (node (lf 117661570236615) (lf 3375457) (lf 117661570236615) (lf 117661570236615)) (node (lf 123709622509769) (lf 1884262) (lf 123709622509769) (lf 123709622509769)) (lf 15973802182))) (node (node (node (lf 47830836387863) (lf 16712016073) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524816023577) (lf 141304358969537) (lf 66524816023577) (lf 66524816023577)) (node (lf 14027432133) (lf 3506553) (lf 14027432133) (lf 14027432133)) (lf 139103322218715)) (node (node (lf 103914654638229) (lf 139654084813006) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823350956091) (lf 3375385) (lf 69823350956091) (lf 69823350956091)) (node (lf 62128917192781) (lf 86871619387416) (lf 62128917192781) (lf 62128917192781)) (lf 105785658223678075989245982)) (node (node (lf 123708011454617) (lf 140754200363224) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 3195211) (lf 1613893) (lf 1613893)) (node (lf 188022797295686) (lf 98966650126366) (lf 188022797295686) (lf 188022797295686)) (lf 9445746397716005191840)) (node (node (lf 12617949332) (lf 1153060608667254972) (lf 12617949332) (lf 12617949332)) (node (lf 44535120453641) (lf 3514795) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711950553) (lf 2080894) (lf 16711950553) (lf 16711950553)) (lf 57731273498697)))))
set_option maxRecDepth 65536 in
private def p1872449 : Prog := (q (q (q (q (q (q (q (q (w 0xb9a1cfc0ed02bd 0xcac16442e78656 0xc9619383248593 0xa1a193c0210061) (w 0x93414643a18466 0x55411480e68747 0xe960a8826b04ee 0xafa01cc03b0071)) (q (w 0x9a413b403b85ce 0xe9e1958328857f 0xea6134829b04f5 0xb7a1d5c01702ad) (w 0x9a413d42df8646 0xebe05883a8875b 0xca6194832b05ed 0xbaa1d8c29704bd))) (q (q (w 0x79a175c3070622 0xbfc17e41e78452 0x386070815485fb 0xeb213cc26904f1) (w 0x5c1c643ad8532 0xb1c17a82e48767 0x55a1dac069021e 0x6ac0ab43b7829e)) (q (w 0x1fe05a807e8773 0xb4418cc31b0631 0xc0e19583028777 0xd72034c2c700d1) (w 0xdaa013c371004e 0x38c0f542c7811e 0x60e0c182648657 0xcb4174c31b05d1)))) (q (q (q (w 0x9a4146415f82be 0xef60a181d8851b 0xb721dfc17304bd 0xaec16242dd85fe) (w 0xadc15a8000858b 0xade15d82cc856b 0xc3a15dc2e1021d 0xb8617d82cd8622)) (q (w 0xb6a17fc2a104c1 0xb0e16182db8622 0x84193803b02c5 0xb0618d82c08077) (w 0xc3e00d800f0061 0xd2193c269051d 0x61c13242c38586 0x5ae0a7816a8783))) (q (q (w 0x6fc08782df05e1 0xbc60c3825e85bf 0xf0e0f5812503d1 0xcb21e2c2330509) (w 0x5fc131431b8636 0x8fe09a823e878f 0xc1a182c31b0609 0xa416343078622)) (q (w 0x58417383168053 0xc6e066808c8623 0xa216bc2d905ad 0x6940ab42d9810e) (w 0xae615c80008793 0x43a000c2b30001 0xb9408742b385c6 0x61918000821f))))) (q (q (q (q (w 0xbca159c30b0565 0xbd415c42e385ea 0x43e17a810e8573 0x222172c1130749) (w 0xeec06b42f3856e 0x7f4103839c85eb 0xc2e116827683fb 0x98a191c0530779)) (q (w 0x9a414843a582e6 0x89611282448523 0x89e0878309044d 0xc261c880cf06c1) (w 0xc2406580cd06cd 0x49e093827a8613 0xae20d4c1a901c1 0x8cc0f742b98022))) (q (q (w 0x4b6096824486c3 0xa421b3c0f302d1 0x2c403e40d181a2 0xbbc008819a8723) (w 0xeee15d82b3056a 0xf2e05d80a101ad 0x2421e6c0b106f9 0x53c1b343cf8056)) (q (w 0x6c4087436782e2 0x6340df41b18372 0x53c0b98156837f 0x9e614b827882af) (w 0xd3a1e8c2970521 0x2bc03e43d38032 0x9e21eac34f015f 0xca41424127824e)))) (q (q (q (w 0x64041432983aa 0x7406180888107 0x5ee0bd8262803b 0x75a1ebc2fd063d) (w 0x98a0a2c051028a 0x98a0c4c1890546 0xf5c0eb429f853e 0xa86150826287b3)) (q (w 0x3ae11a80eb03dd 0x76211ac2330511 0xea21edc24705c2 0xe920d5c0b30356) (w 0x53c0aa43a5854a 0x5ae0b9816a8753 0xf760be80e302a9 0x58a1dbc16f076d))) (q (q (w 0x3b40b143df85ce 0x77409d824687c3 0x7760d2827e8277 0xf8e04a80530061) (w 0xbb21f2c18704c5 0x6041d542ed85e6 0x5240bb81da85e7 0x5e4155825e8757)) (q (w 0xf9e11481e884bf 0x99a1f4c21904c1 0x87c0c143eb8426 0x53c0b881a887db) (w 0x5600a83b88353 0x17e154805f03bd 0x91a0acc0e302b1 0x992039c073028e)))))) (q (q (q (q (q (w 0x7e412e41478422 0xaa607c816884cb 0x98a1d4c0e30751 0x6940aa4263852e) (w 0x69414c82be8773 0xfbe00b8080857f 0x35a1f8c21d0781 0x2d41aa40ab8156)) (q (w 0x3ae10180ea87e7 0x81610282090739 0x382044c0210111 0x4e411e40e18346) (w 0xb2c18381f08273 0x87414e826083e3 0xa160da8284853b 0x7d40f9813501ed))) (q (q (w 0x4c609881e081ef 0xb9209ac1710751 0x7ec1b041e18342 0x7604a801c83f7) (w 0x49e14b8269024d 0x1fa009c0130571 0x87417f407f8032 0x9fe092827e8573)) (q (w 0x93a165c0ed03dd 0x94c1bd428b8516 0x4c609881de85cb 0xee2146c2970519) (w 0x1ac11342ff82de 0x342035c245048e 0x82412e42278532 0x75c08c81d4860f)))) (q (q (q (w 0xace15982ee86c3 0x91a120c2410495 0x48c13f424b8286 0x6cc0d782ba8247) (w 0x2260498088835f 0xbfa049c14f0551 0x940b141b3829e 0x14c06c402581de)) (q (w 0x58e18182ca81df 0xa1419682e9073d 0x57c1e2427f836a 0xc4412e415f81da) (w 0xaa61d383c4850b 0x22a055c0530155 0x1a2002c021000a 0x97205fc0c7017e))) (q (q (w 0x72411340c785ea 0x2c605883f28393 0xe3205ac0b50759 0xd7c1c583870392) (w 0x7241cb42278702 0xcda15dc38f06ca 0xdb202bc05700ba 0xf34042405d819a)) (q (w 0x3060608068810b 0x1a2066c31b06d5 0x79a051c0a30152 0x25c1a240a9842a) (w 0x29c1da4097813e 0x29e05380c683cf 0x402174c39106f9 0x2041b441018232))))) (q (q (q (q (w 0xbbe10880f68233 0xdf2123c2e1048d 0xbac0fd41898312 0xb861ea836c83f7) (w 0x7a2130c21104c1 0xc52175c229042a 0x8b413c42f585ae 0x8c40f94127824e)) (q (w 0x8cc13f4287850e 0xbfe19783a084ff 0xe0a17ac2f501b1 0xdb2059c3510166) (w 0xbb41f042e985d2 0x3ea176c3d10176 0x11401840fb825e 0x4be1668248808b))) (q (q (w 0x11205ec0bd0181 0x4dc1484045803e 0x99a060c269051e 0x19a0c5c18b042e) (w 0x85e1a0836f001a 0x22a03bc07700c9 0x8041cc408b83e2 0x8f419341f18736)) (q (w 0x486090830a8493 0x9da060c0c10491 0x5cc04941218242 0x2ae04d80aa8127) (w 0xb2a124c2a3078d 0x124018427783fe 0x7c60fe81f0851f 0x7f61bc820706e9)))) (q (q (q (w 0x81e1ca82010725 0xcaa123c24703ad 0x60c177420b8416 0xa9413042a38422) (w 0x9541b4426186f6 0x29405680688623 0x29612a837a80d3 0x45a056c17d02b1)) (q (w 0x14c06340e581ca 0xc1c0a183d882b3 0xd640e4834c862b 0xc8a18dc35306b6) (w 0x412191c30707ae 0x9340aa41058586 0xb0e129837482ab 0x2da00bc0170109))) (q (q (w 0xeb40a882f3002a 0x2da00ac181034a 0x16c09983a305e6 0x71c0c0813103b6) (w 0x2161d7831080b7 0x21205bc205040d 0x9341dc4085834a 0x6940ee827b03ca)) (q (w 0x4ce0cb81d88263 0x12c1a7413d827a 0x2c405941c78682 0x2ce0aa827a8163) (w 0x2f20aac07d06d1 0x79606d80d700e2 0xda20cdc2b30335 0x432102c25507de))))))) (q (q (q (q (q (q (w 0x38c0c2800d0436 0x81e1f78388821b 0x792126c3ef0709 0x28c0f2406980d2) (w 0x6ac1a641e5821e 0x9ee19f83630096 0x66a159c02107c1 0x5920cdc245023a)) (q (w 0x4f40d781d701fe 0x4ac0c983ba81ff 0x75c0ea836102ca 0x6bc0a081328257) (w 0xaf407f80090256 0xc00882b50002 0xe1c8836c8003 0x261c881ab06a1))) (q (q (w 0x241aa807f0705 0xc401a80050002 0xcd2004c02104de 0xa6c0d580dd00ea) (w 0x20c1c14011819e 0x2c413d801106aa 0x10c025804700a2 0xb1417382fd0012)) (q (w 0xc8418b831f056e 0x9541a0809904ba 0x1fc19e4009840a 0x10e10283408023) (w 0xc5c173826f0001 0xb1401a831f05fa 0xd3a000c25d0642 0x14000836900fe)))) (q (q (q (w 0xb141f18035056e 0x10c010825d0642 0x814043809704aa 0x66c0ec40018012) (w 0xc74166831f05fa 0x1340088342800b 0x2412a800100a6 0x6d41bf4001840a)) (q (w 0x97418b82e702c2 0x402180990042 0x86c07181088003 0x46000836a8013) (w 0xa4201ac0030621 0xdfc1b6829b0612 0x86c195404b835a 0x56405d808c809b))) (q (q (w 0x14603e809f0142 0x27c047801b0509 0x1d60088043006a 0x6d40db80510095) (w 0x10c000801100ea 0xbac1ba40018622 0x13405b401184a6 0x12e1f783408087)) (q (w 0x82c1bc820906dd 0x1d60fe800080a3 0x20e1a382010691 0x14403a80430001) (w 0x6008800100ea 0x3408680fb0215 0x20c006c0e3030a 0x460fc81f1016e))))) (q (q (q (q (w 0xda2028c3b30695 0x72401640758722 0xb61b5837f0122 0x124147801300d1) (w 0xdb2009c021004a 0x86c0064025810a 0x16c00a8116801b 0x8ac0d283ad0532)) (q (w 0xbac0084015857e 0x16e00083728023 0xb2a012c02506fd 0x17c1b64069860a) (w 0xde41b7815f035a 0x60417581a5004a 0x56c161800d00b6 0x144040838c804b))) (q (q (w 0x17e119816280a3 0x97402b80d50275 0x17c186831700e6 0x57c0de81ad0466) (w 0x15c03483a080af 0x14412682070466 0x3401280d3002a 0x56c00882550302)) (q (w 0xb0c02d82eb034a 0x1d41b6400d8682 0x5617382b28023 0xc6a00fc01f07c1) (w 0x2ec016402580fe 0x56c03e80a101ae 0x7c11380250092 0xbc000826f002a)))) (q (q (q (w 0xb9c19082d700b6 0x604f825d062e 0xd5a00ac04d0729 0x1341c28397016a) (w 0x22c03080138026 0xc5c17382c505ae 0x840d282eb002a 0x27c12e83210002)) (q (w 0x8dc009401f80b6 0xc8416282d7003e 0x27c12e831705ce 0x6941758001002a) (w 0x2041c2401380b6 0x13415d4015815a 0x4c00a800f008a 0xb1402d81a50002))) (q (q (w 0x604f825d0642 0xe1419d814b0011 0x6402683568013 0x3a4003804f0012) (w 0xf7c14780330062 0x5741544009801e 0x17c00a800903de 0x95400083790466)) (q (w 0xc8418b82c50606 0x16c17581a504ba 0x3401a809f0586 0xddc16182eb0086) (w 0x26046836a8003 0xb0c106815b01ed 0x4161820b0002 0x36091822c8003)))))) (q (q (q (q (q (w 0x44c08a81e10299 0x5241ee81208027 0x5440cf826b0026 0x67c0ef81db00b2) (w 0xf2401c818e8027 0x77c0cf826b02a2 0x5a2009c013033e 0x560e1817701e2)) (q (w 0xa22009c1c10025 0xeda00fc1b90472 0x4fc11240258032 0x44408f8240805b) (w 0xc61198376805f 0x94412a801706d1 0x19c005807a802f 0x9641be400b80ca))) (q (q (w 0xa6014836a8067 0x84c0f482290065 0xe61f8837a806b 0x864021c25b06e9) (w 0x2e1f783690016 0x2a022c2970181 0x2e1bd83410072 0x9a401cc14f049d)) (q (w 0x13e08d8100809b 0x4028c25106f9 0x7da02cc37100af 0x814005405b81e6) (w 0x41c07c400b8682 0x5ac01b816d039a 0x5d40a780550782 0x72c0e68116806f)))) (q (q (q (w 0x9c01b80a480ab 0x7b4005834106e2 0x9fc1bc402786ba 0xdfc1b9821306de) (w 0x98c12482f10316 0xdd41be8187054a 0x95412d825906f6 0xdba01bc00b0682)) (q (w 0xdc013405f843e 0x3f410f8216804f 0x18612b8374806f 0x19600582a50065) (w 0xdd41bc81fb02c9 0x87401181bd01da 0x5ec17883710432 0xdfc01b836f00ca))) (q (q (w 0x2c1a08187053e 0xdba011c0a5004e 0x9640c44027806e 0xab41f240378682) (w 0xdc1b9827f06f2 0xd0400582d906e2 0x2c066837f004e 0xb6402c402786d6)) (q (w 0x9c1bd834106d6 0x12c1b440238046 0x94403540238046 0x474106823d0252) (w 0x63418e82cd048a 0x27c1918315060e 0x14c0f181f90462 0xde40a180d30016))))) (q (q (q (q (w 0xde10c837a804f 0x65416f4027804e 0xc0c093827706fa 0xc340c680a10186) (w 0x91c1ed80db01b2 0x50c12180530496 0xdd4069800b012a 0xb8c0df404b8502)) (q (w 0x79a032c0c3017a 0x284093837d032a 0x75c0c6806501ae 0xc0c17e8277077a) (w 0x90c029830d0626 0x34c00580950286 0x9e2032c28106ea 0x88c1be80450796))) (q (q (w 0x1c40378065048a 0x50c12180530096 0xdd4069800b012a 0x7416f404b86ee) (w 0xb41de81d7031a 0xc0c16682fd04ee 0xb3c16982d50592 0x4a4140822d0096)) (q (w 0xddc11e823b0222 0x90c10c821106ea 0x34c00580530286 0x7a00ec23103f2) (w 0xbfa00fc0eb060a 0x7940aa402d818a 0x75c050811d031a 0xb5c17e80d7077a)))) (q (q (q (w 0x9141d083330662 0x31404a802d059a 0x2c02981430466 0x92a016c20301a6) (w 0x7c016404b85ea 0x314119804b00de 0x34c005809500a6 0xf0c117401f8406)) (q (w 0x864146802d83d2 0xb4c111812e8097 0x1b410c80d906ea 0x414003806300ce) (w 0x34c00582c70036 0xac413482948037 0x8c4141837f0526 0xdfa031c0bb035a))) (q (q (w 0x1a61b88065809a 0x6c405f406b8002 0xdd401381e880db 0xdf415882230526) (w 0x474036837f00d6 0x92c12280710442 0x74412180bb00c6 0x14c18a81ad0286)) (q (w 0x97418e82cd0646 0x824069800b013e 0x4b41da402786f6 0x31c053819504e2) (w 0xc74166818d00a6 0xb5c077806f00e2 0x2c04f825d0642 0x28c0aa406381a6)))))))) (q (q (q (q (q (q (w 0x192035c0a1021e 0xc41bf40658372 0x3a4026823103ee 0x1ac0cb804f000a) (w 0xdf4000837100ca 0xb74077806f00c6 0xc8418f818d05ae 0x31c12e83150646)) (q (w 0x14c0a18209013e 0x23a002c0d30016 0x7e00f836b0056 0x8407b82ed06ed) (w 0x3441b58095003a 0xdfc1ae8297051a 0x3f40ad81b5036e 0x760d680d30016))) (q (q (w 0x86002837b00d2 0x840dd801f06b9 0xdec00e837106ee 0x8440f9401f800a) (w 0xec40b3824e8043 0x7d411f802b84d2 0xdc400f80210422 0x141bd8243003a)) (q (w 0x7d4015837e803b 0x8c4108828901ee 0xdc200fc0fd0042 0x8d41bf839f009a) (w 0xb9c1d3801f06ee 0x50c00e81d705ee 0xdec069800b00a6 0x6405c401d800a)))) (q (q (q (w 0x661b481550102 0x2c18082d70156 0x7e00e837d01a6 0x6a015c3d30101) (w 0x14c0a1808901da 0x26c101800506f6 0x2c05582cf0592 0x6e00e837d01a6)) (q (w 0xdc40b5830f02ad 0x2ac16882c10036 0x644002837b0136 0xef40a181d7035a) (w 0x34c0058053003e 0xda200dc01d06fa 0xef40cc801b0056 0x34c0058053003e))) (q (q (w 0x8fa00dc01d06fa 0x7d41df814f0516 0x8410880f7003b 0x141bd801b06ee) (w 0x7ca002c0fd0486 0xddc1218211003a 0xdac1e7835c8037 0x7605d80c50192)) (q (w 0xbbc002801b004d 0x1401380fd06ee 0xdac04a803a8037 0xda4040808d001e) (w 0x96407680d30016 0xdf4069800b00a6 0x9c13f837f008a 0x7b412180050176))))) (q (q (q (q (w 0x114019400f8036 0x3c1b8801d06fe 0x90c00280bb004e 0x18200fc01b03da) (w 0xf402081390096 0x55404080b9007e 0x2ec022837d01a6 0xda400d81ed0486)) (q (w 0x741bf81cf003e 0x3c1b88005004e 0x2400280c306ba 0xc42002c0050176) (w 0x26002825105d2 0x8d4118802106ed 0x75c17b83a70512 0x50c0148341008e))) (q (q (w 0x1741bf81bb0176 0xdb404680cb06ba 0xdac004837b000a 0x57c1778376801f) (w 0x241bd800f06e2 0x32c1bf835d0376 0x3f41b5808d00ba 0xdea007c00506da)) (q (w 0x4130401b84a2 0x1400b836c803f 0x9540578368802f 0xd0404c8315038e) (w 0x3c002836d002e 0x5e10c802c801f 0x9cc111802186ea 0x6640e982f9064a)))) (q (q (q (w 0xb840aa837d0142 0x50c121836900ea 0x3c1bd800506da 0x5e1218016804f) (w 0xdb400b82a507d1 0x10c007837b000a 0x1841be400f804e 0xb40288036802f)) (q (w 0x9b200bc243002e 0x53c049824f022a 0xa9410c83be804f 0x6d41b8800906f6) (w 0x3c002836d06fe 0x33c0224009802e 0x400f835d06f6 0x7e0268371036e))) (q (q (w 0x6d41b883a505c9 0x7c004837506fe 0x141b6800f002e 0x4dc1b340058486) (w 0x4d4161400980b6 0xd7402383290322 0x8cc01181ad00aa 0x141b7800906ee)) (q (w 0x5c40d480f102d2 0xdfc0a7800506de 0x260008371009a 0xabc13e83cd0621) (w 0x9ac09a830b045a 0x13400481170342 0xdbc0e882430352 0x41b8826f000a)))))) (q (q (q (q (q (w 0x274008400986f6 0x24028400f813e 0x60c1b7400986f6 0x17a008c009000a) (w 0x160088009000a 0x9b2004c25706f9 0x53c12780270382 0x90c00480208023)) (q (w 0x77400680b2802f 0x92400b400d834a 0x31a00bc00506e6 0xdc4026837f003a) (w 0x34c005800f0002 0x80403e80a106f6 0x2c024801706f6 0xa1a00fc34f01a6))) (q (q (w 0xb441d3831904ca 0xdfc00e80d7059e 0x2c024800f009a 0x41b8834f01a6) (w 0x7d2007c01706f6 0x4c09880e501ea 0x2840b781b3001a 0x90c00f8377001e)) (q (w 0x41b8800506e6 0xe001801706f6 0x9d4000803906e1 0x5c1bd800300fa) (w 0xe00b837b00a2 0x141b981a70049 0x5c1bd80590006 0x68c0ce81168007)))) (q (q (q (w 0xdec0018310800b 0x5e40b44003802e 0xaac1f5400d838a 0xe0018378801f) (w 0x1dc00140138152 0x760be80e0802f 0x97a00fc125005d 0x7041d540218426)) (q (w 0x53c00a8117000a 0x51c0b982a2804b 0x560a78014804f 0x9200ec14f0039) (w 0xc12b837d054e 0x7600e813506ea 0x1600e80150009 0x3200ac02306ed))) (q (q (w 0x440a7811101f2 0x36013802101ce 0xdf400180210035 0xc10a800307ce) (w 0x9bc006801a8023 0xb92002c003000a 0x5bc002837d0542 0x16001801106ea)) (q (w 0x4006c2b906f5 0xc00283710012 0x854001400186ea 0x400780028013) (w 0xdc402b837b02fe 0xa841be4001800a 0xdec0b9800300c2 0x5a002c3710586))))) (q (q (q (w 0xc00a800b041e 0x87400380668017 0x1e161837b0006 0xb6c19c82fb0289) (w 0x3b400f810300f2 0x2c06f836f01ce 0x9c1bb8003043a 0xa0400382c306f6)) (q (w 0x140008373036a 0x6161837b07da 0xdec000829d06fd 0xdba000c0030586) (w 0x9c1bb81ff07da 0xdd4172800106ea 0x1600180350003 0x464156815304cd))) (q (w 0xc10983e70032 0xdf2002c0050002 0x141bd825105d6 0xb0a000c0030002) (w 0x341be80010026 0x7aa001c37d0006 0xc03080090002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872449 : (runProg 5 (evenMask 217) (s1872449,get4 s1872449 0) p1872449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h20 h44 h58 h64 h81 h92 h106 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1872449 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2652,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3211,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R Z1839 u44 44),Z3764,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u106 Z2262 106),Z4034,(R u106 Z2262 106),(R u106 Z2262 106)⟩⟩,⟨⟨Z522,Z2753,Z522,Z522⟩,⟨Z1500,Z3301,Z1500,Z1500⟩,⟨(R u101 Z1934 101),Z3864,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u106 Z2361 106)⟩,⟨⟨Z774,(R (R Z2858 u87 87) u117 117),Z774,Z774⟩,⟨Z1558,Z3434,Z1558,Z1558⟩,⟨Z2026,(R u81 Z3921 81),Z2026,Z2026⟩,Z2409⟩,⟨⟨Z954,(R (R (R Z3100 u92 92) u122 122) u123 123),Z954,Z954⟩,⟨(R u106 Z1749 106),Z3665,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z3965,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,Z2487⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2664,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1364 u25 25) u59 59),(R (R Z3236 u59 59) u64 64),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z1867,Z3816,Z1867,Z1867⟩,⟨Z2268,Z4046,Z2268,Z2268⟩⟩,⟨⟨Z548,Z2790,Z548,Z548⟩,⟨Z1511,Z3306,Z1511,Z1511⟩,⟨Z1958,Z3880,Z1958,Z1958⟩,(R u106 Z2372 106)⟩,⟨⟨Z789,(R Z2885 u64 64),Z789,Z789⟩,⟨Z1563,Z3572,Z1563,Z1563⟩,⟨Z2054,Z3936,Z2054,Z2054⟩,Z2418⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z3132 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1765,Z3719,Z1765,Z1765⟩,⟨(R Z2217 u123 123),(R u81 Z3984 81),(R Z2217 u123 123),(R Z2217 u123 123)⟩,(R (R (R Z2589 u82 82) u113 113) u122 122)⟩⟩,⟨⟨⟨Z460,(R u84 Z2682 84),Z460,Z460⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),(R Z3260 u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R u101 Z1889 101),Z3830,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2329,Z4064,Z2329,Z2329⟩⟩,⟨⟨(R Z588 u44 44),Z2806,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1539,Z3316,Z1539,Z1539⟩,⟨(R u101 Z1986 101),Z3885,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2385⟩,⟨⟨Z795,(R u58 (R u57 Z2947 57) 58),Z795,Z795⟩,⟨Z1598,Z3616,Z1598,Z1598⟩,⟨(R u121 (R u106 Z2096 106) 121),Z3944,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,Z2435⟩,⟨⟨Z1197,Z3178,Z1197,Z1197⟩,⟨Z1796,Z3752,Z1796,Z1796⟩,⟨(R u106 Z2251 106),(R u81 Z3998 81),(R u106 Z2251 106),(R u106 Z2251 106)⟩,(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u106 Z504 106),(R u84 Z2688 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1404,Z3293,Z1404,Z1404⟩,⟨(R u37 Z1907 37),Z3860,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2345,Z4141,Z2345,Z2345⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2814,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1550 u86 86) u93 93),Z3325,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨(R u101 Z2000 101),(R u81 Z3899 81),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2390⟩,⟨⟨Z812,(R u58 (R u57 Z2953 57) 58),Z812,Z812⟩,⟨(R Z1631 u64 64),Z3620,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R u106 Z2169 106) u122 122),Z3952,(R (R u106 Z2169 106) u122 122),(R (R u106 Z2169 106) u122 122)⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u84 Z1227 84),(R Z3206 u122 122),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3759,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2255,(R u81 Z4010 81),Z2255,Z2255⟩,Z2647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3231,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R Z1842 u44 44),Z3784,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u106 Z2263 106),Z4035,(R u106 Z2263 106),(R u106 Z2263 106)⟩⟩,⟨⟨Z531,Z2764,Z531,Z531⟩,⟨Z1501,Z3302,Z1501,Z1501⟩,⟨(R u101 Z1936 101),Z3868,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u106 Z2366 106)⟩,⟨⟨Z777,Z2859,Z777,Z777⟩,⟨Z1559,Z3436,Z1559,Z1559⟩,⟨Z2028,Z3923,Z2028,Z2028⟩,Z2413⟩,⟨⟨(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92)⟩,⟨(R u106 Z1752 106),Z3666,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z3966,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,Z2541⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2676,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1365 u25 25) u59 59),Z3239,(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨Z1868,Z3823,Z1868,Z1868⟩,⟨Z2269,Z4048,Z2269,Z2269⟩⟩,⟨⟨Z557,Z2796,Z557,Z557⟩,⟨Z1513,Z3307,Z1513,Z1513⟩,⟨(R u37 Z1959 37),Z3881,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u106 Z2374 106)⟩,⟨⟨Z790,Z2908,Z790,Z790⟩,⟨Z1585,Z3577,Z1585,Z1585⟩,⟨Z2055,Z3939,Z2055,Z2055⟩,Z2421⟩,⟨⟨(R u21 Z1080 21),(R u121 Z3137 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1771,Z3721,Z1771,Z1771⟩,⟨(R Z2219 u123 123),(R u81 Z3986 81),(R Z2219 u123 123),(R Z2219 u123 123)⟩,(R (R (R Z2591 u82 82) u113 113) u122 122)⟩⟩,⟨⟨⟨Z470,Z2684,Z470,Z470⟩,⟨Z1397,(R Z3262 u123 123),Z1397,Z1397⟩,⟨(R u101 Z1891 101),Z3831,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2333,Z4107,Z2333,Z2333⟩⟩,⟨⟨(R Z589 u44 44),Z2811,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1542,Z3319,Z1542,Z1542⟩,⟨(R u101 Z1987 101),Z3886,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2387⟩,⟨⟨Z796,(R u58 (R u57 Z2948 57) 58),Z796,Z796⟩,⟨Z1606,Z3617,Z1606,Z1606⟩,⟨(R u106 Z2158 106),Z3945,(R u106 Z2158 106),(R u106 Z2158 106)⟩,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z1202,(R (R Z3182 u61 61) u64 64),Z1202,Z1202⟩,⟨Z1799,Z3755,Z1799,Z1799⟩,⟨(R u106 Z2252 106),(R u81 Z4000 81),(R u106 Z2252 106),(R u106 Z2252 106)⟩,(R (R (R Z2642 u83 83) u113 113) u123 123)⟩⟩,⟨⟨⟨Z512,(R u84 Z2689 84),Z512,Z512⟩,⟨Z1406,Z3294,Z1406,Z1406⟩,⟨(R u37 Z1910 37),Z3861,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2354 u42 42),Z4144,(R Z2354 u42 42),(R Z2354 u42 42)⟩⟩,⟨⟨Z698,(R (R Z2854 u87 87) u117 117),Z698,Z698⟩,⟨Z1553,Z3339,Z1553,Z1553⟩,⟨Z2011,Z3901,Z2011,Z2011⟩,Z2392⟩,⟨⟨Z816,(R u58 (R u57 Z2955 57) 58),Z816,Z816⟩,⟨(R Z1632 u64 64),Z3656,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2170,Z3960,Z2170,Z2170⟩,Z2482⟩,⟨⟨(R (R Z1232 u86 86) u87 87),(R Z3207 u122 122),(R (R Z1232 u86 86) u87 87),(R (R Z1232 u86 86) u87 87)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3761,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2259,(R u81 Z4012 81),Z2259,Z2259⟩,Z2648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z2655,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R Z1843 u44 44),Z3787,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u106 Z2264 106),Z4038,(R u106 Z2264 106),(R u106 Z2264 106)⟩⟩,⟨⟨Z532,Z2765,Z532,Z532⟩,⟨Z1503,Z3303,Z1503,Z1503⟩,⟨(R u101 Z1937 101),Z3874,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u106 Z2367 106)⟩,⟨⟨Z783,(R Z2880 u64 64),Z783,Z783⟩,⟨Z1560,Z3439,Z1560,Z1560⟩,⟨Z2029,Z3924,Z2029,Z2029⟩,Z2414⟩,⟨⟨(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92)⟩,⟨(R u106 Z1755 106),Z3668,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2195 u44 44) u59 59),Z3969,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z2579⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u84 Z2677 84),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R Z3258 u123 123),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123)⟩,⟨Z1870,Z3826,Z1870,Z1870⟩,⟨(R u37 Z2278 37),Z4049,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z2802 u86 86) u117 117),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1514,Z3308,Z1514,Z1514⟩,⟨(R u37 Z1972 37),Z3883,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2382⟩,⟨⟨Z793,(R u121 Z2940 121),Z793,Z793⟩,⟨Z1586,Z3579,Z1586,Z1586⟩,⟨Z2060,Z3940,Z2060,Z2060⟩,Z2426⟩,⟨⟨Z1182,(R (R Z3155 u93 93) u117 117),Z1182,Z1182⟩,⟨Z1773,Z3724,Z1773,Z1773⟩,⟨(R Z2220 u123 123),(R u81 Z3988 81),(R Z2220 u123 123),(R Z2220 u123 123)⟩,Z2594⟩⟩,⟨⟨⟨(R u106 Z498 106),(R u84 Z2686 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1400,(R Z3263 u123 123),Z1400,Z1400⟩,⟨(R u101 Z1895 101),Z3832,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2343,Z4110,Z2343,Z2343⟩⟩,⟨⟨(R Z590 u44 44),Z2812,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1545,Z3321,Z1545,Z1545⟩,⟨(R u101 Z1996 101),Z3896,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2388⟩,⟨⟨Z809,(R u58 (R u57 Z2950 57) 58),Z809,Z809⟩,⟨Z1611,Z3618,Z1611,Z1611⟩,⟨(R (R u106 Z2164 106) u122 122),Z3946,(R (R u106 Z2164 106) u122 122),(R (R u106 Z2164 106) u122 122)⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u84 Z1225 84),Z3188,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1808,Z3756,Z1808,Z1808⟩,⟨(R u106 Z2253 106),(R u81 Z4002 81),(R u106 Z2253 106),(R u106 Z2253 106)⟩,(R (R (R Z2644 u83 83) u113 113) u123 123)⟩⟩,⟨⟨⟨Z518,(R u84 Z2691 84),Z518,Z518⟩,⟨Z1410,Z3295,Z1410,Z1410⟩,⟨(R u37 Z1913 37),Z3862,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u106 Z2356 106),Z4150,(R u106 Z2356 106),(R u106 Z2356 106)⟩⟩,⟨⟨Z703,(R (R Z2855 u87 87) u117 117),Z703,Z703⟩,⟨Z1554,Z3352,Z1554,Z1554⟩,⟨Z2022,Z3918,Z2022,Z2022⟩,Z2401⟩,⟨⟨Z821,(R (R (R Z3077 u44 44) u59 59) u64 64),Z821,Z821⟩,⟨Z1656,Z3658,Z1656,Z1656⟩,⟨Z2188,(R u81 Z3962 81),Z2188,Z2188⟩,Z2483⟩,⟨⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R Z3209 u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1818,Z3762,Z1818,Z1818⟩,⟨(R u106 Z2260 106),(R u81 Z4014 81),(R u106 Z2260 106),(R u106 Z2260 106)⟩,Z2649⟩⟩⟩,⟨⟨⟨⟨Z141,Z2658,Z141,Z141⟩,⟨Z1341,(R (R (R Z3233 u59 59) u61 61) u64 64),Z1341,Z1341⟩,⟨Z1854,Z3789,Z1854,Z1854⟩,⟨(R u106 Z2265 106),Z4041,(R u106 Z2265 106),(R u106 Z2265 106)⟩⟩,⟨⟨Z545,(R Z2778 u53 53),Z545,Z545⟩,⟨Z1504,Z3304,Z1504,Z1504⟩,⟨(R u101 Z1939 101),Z3875,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u106 Z2368 106)⟩,⟨⟨Z784,(R Z2884 u64 64),Z784,Z784⟩,⟨Z1562,Z3524,Z1562,Z1562⟩,⟨Z2030,Z3933,Z2030,Z2030⟩,Z2416⟩,⟨⟨(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),(R (R Z3104 u92 92) u122 122),(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3716,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2198,Z3980,Z2198,Z2198⟩,(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨Z459,(R u84 Z2680 84),Z459,Z459⟩,⟨(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R Z3259 u123 123),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3829,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2325,Z4053,Z2325,Z2325⟩⟩,⟨⟨Z565,(R (R Z2803 u86 86) u117 117),Z565,Z565⟩,⟨Z1538,Z3315,Z1538,Z1538⟩,⟨(R u101 Z1985 101),Z3884,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2383⟩,⟨⟨Z794,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z794,Z794⟩,⟨Z1589,Z3614,Z1589,Z1589⟩,⟨(R u121 (R u106 Z2093 106) 121),(R u81 Z3942 81),(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,Z2427⟩,⟨⟨Z1191,Z3158,Z1191,Z1191⟩,⟨Z1785,Z3746,Z1785,Z1785⟩,⟨(R u106 Z2250 106),(R u81 Z3994 81),(R u106 Z2250 106),(R u106 Z2250 106)⟩,(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u106 Z501 106),Z2687,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1401,Z3291,Z1401,Z1401⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3858,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2344,Z4113,Z2344,Z2344⟩⟩,⟨⟨(R Z616 u92 92),Z2813,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1547 u86 86) u93 93),Z3322,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨(R u101 Z1998 101),Z3897,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2389⟩,⟨⟨Z810,(R u58 (R u57 Z2951 57) 58),Z810,Z810⟩,⟨(R Z1629 u64 64),Z3619,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R u106 Z2166 106) u122 122),Z3949,(R (R u106 Z2166 106) u122 122),(R (R u106 Z2166 106) u122 122)⟩,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u84 Z1226 84),(R Z3205 u122 122),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3758,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2254,(R u81 Z4004 81),Z2254,Z2254⟩,(R (R (R Z2646 u83 83) u113 113) u123 123)⟩⟩,⟨⟨⟨Z519,(R u84 Z2693 84),Z519,Z519⟩,⟨Z1413,Z3297,Z1413,Z1413⟩,⟨(R u101 Z1932 101),Z3863,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2358⟩,⟨⟨Z709,(R (R Z2856 u87 87) u117 117),Z709,Z709⟩,⟨Z1557,Z3432,Z1557,Z1557⟩,⟨Z2025,Z3919,Z2025,Z2025⟩,Z2408⟩,⟨⟨Z822,(R (R Z3099 u122 122) u123 123),Z822,Z822⟩,⟨Z1712,Z3663,Z1712,Z1712⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z3964,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,Z2484⟩,⟨⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z3210 u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1825,Z3763,Z1825,Z1825⟩,⟨(R u106 Z2261 106),(R u81 Z4016 81),(R u106 Z2261 106),(R u106 Z2261 106)⟩,Z2650⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872449 ok1872449)
