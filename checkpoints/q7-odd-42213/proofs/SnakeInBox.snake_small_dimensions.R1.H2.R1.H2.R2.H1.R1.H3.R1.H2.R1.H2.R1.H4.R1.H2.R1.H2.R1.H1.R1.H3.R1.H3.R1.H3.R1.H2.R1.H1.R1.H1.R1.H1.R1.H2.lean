import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2722853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (lf 1044931881915957412) (lf 44535523123217) (lf 8121147495)) (node (node (lf 113811198828687) (lf 16912810108) (lf 113811198828687) (lf 113811198828687)) (lf 103915996881045) (lf 1117015867253227720) (lf 3187075)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 139100905971869) (lf 15101321377) (lf 3547567)) (node (lf 18144022470673) (lf 1630279) (lf 1941739) (lf 3506547))) (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 6107603027) (lf 13872496543863466164280)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 1107989974220161190) (lf 53332555767885) (lf 3490067)) (node (node (lf 10330428900450345598984) (lf 136353669906516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115691405495) (lf 107598678076773038304034852) (lf 3457357)) (node (lf 106113677910169) (lf 44535120437257) (lf 62129856897103) (lf 3408255))) (node (node (node (lf 11208417415) (lf 10604232734) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 14832804037) (lf 139105000063196)) (node (node (lf 46731190509573) (lf 12885450816) (lf 46731190509573) (lf 46731190509573)) (lf 4094124083) (lf 139103053652125) (lf 3522845)) (node (node (lf 981886983818403986) (lf 15033303136) (lf 981886983818403986) (lf 981886983818403986)) (lf 869299194305052832) (lf 9076870068535266394310) (lf 3178845)) (node (lf 1351717) (lf 1794255) (lf 958547) (lf 126453501706256))) (node (node (node (lf 110512261177481) (lf 1032227) (lf 110512261177481) (lf 110512261177481)) (lf 12148170899) (lf 14430150809) (lf 8523817057)) (node (node (lf 7822230218758660702340) (lf 14362001475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570810925) (lf 105785658228184424664121374) (lf 3375413)) (node (node (lf 8117414155484147122316) (lf 15436071014) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55530505183301) (lf 66528037642313) (lf 3375461)) (node (lf 56628540137479) (lf 15906611405) (lf 2056371) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 385069) (lf 62128917192777) (lf 8523800663)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241058964) (lf 6376104027) (lf 3260675)) (node (node (lf 118209782145171) (lf 13422649416) (lf 118209782145171) (lf 118209782145171)) (lf 35738356211759) (lf 6913040483) (lf 3342661)) (node (lf 53328528793625) (lf 47833655336967) (lf 1941613) (lf 3408249))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 14698602707) (lf 8523849851)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 9076653868811560468630) (lf 51132995575837) (lf 3277079)) (node (node (lf 10805780617) (lf 125358687682646) (lf 10805780617) (lf 10805780617)) (lf 106115691307167) (lf 1044961022799544484) (lf 3391829)) (node (lf 106113677893785) (lf 12101532530700077023240) (lf 69826438094895) (lf 3244417))) (node (node (node (lf 40133852209159) (lf 12885426211) (lf 40133852209159) (lf 40133852209159)) (lf 106114751783057) (lf 1761367) (lf 139104060407996)) (node (node (lf 99516071190675) (lf 123158187999296) (lf 99516071190675) (lf 99516071190675)) (lf 12685107355) (lf 69825498701915) (lf 3178789)) (node (node (lf 51131384569883) (lf 126459138850916) (lf 51131384569883) (lf 51131384569883)) (lf 106115624206496) (lf 9076870068535266164902) (lf 3211615)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 1007715) (lf 136349106503696))) (node (node (node (lf 7379454317793767399558) (lf 1376323) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 837769598330101906) (lf 16711868617) (lf 8523620417)) (node (node (lf 30238247673875) (lf 15301640259) (lf 30238247673875) (lf 30238247673875)) (lf 106115557187741) (lf 123710025162911) (lf 3506485)) (node (node (lf 86441664234464075638292494) (lf 16644923512) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 55531042086981) (lf 136904835915945) (lf 3539301)) (node (lf 96218610196615) (lf 5436465223) (lf 1126035161941164210) (lf 125354526933016)))) (node (node (node (node (lf 106662426886276) (lf 125354795368476) (lf 106662426886276) (lf 106662426886276)) (lf 1532077) (lf 101553901350691461298487312) (lf 7986667575)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93696104730989123407855654) (lf 8255135771) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216705591) (lf 1876069) (lf 3457353)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 68726792429645) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 123155906297886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 51132995510293) (lf 2072701)) (node (node (lf 46731190509587) (lf 125356540198966) (lf 46731190509587) (lf 46731190509587)) (lf 35737953558553) (lf 139103322218715) (lf 3490073)) (node (node (lf 50029859676187) (lf 14362214486) (lf 50029859676187) (lf 50029859676187)) (lf 860289795624386718) (lf 61029942616103) (lf 3539285)) (node (lf 106113677861009) (lf 745549) (lf 7584211053) (lf 86871082516496))) (node (node (node (lf 40133852274697) (lf 14362001443) (lf 40133852274697) (lf 40133852274697)) (lf 797232803100295312) (lf 12618104422856248672278) (lf 8523604031)) (node (node (lf 99516071190661) (lf 15772155968) (lf 99516071190661) (lf 99516071190661)) (lf 12550824091) (lf 53332690001951) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 680003) (lf 66527500755045) (lf 3375457)) (node (lf 125905424130181) (lf 6241755205) (lf 679987) (lf 86871619387416))) (node (node (node (lf 9887797121270329483268) (lf 14362673238) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 31339638464533) (lf 15101239449) (lf 8389533761)) (node (node (lf 30238247673863) (lf 1597552) (lf 30238247673863) (lf 30238247673863)) (lf 106115557138605) (lf 1843297) (lf 3473719)) (node (node (lf 122606352326811) (lf 1925246) (lf 122606352326811) (lf 122606352326811)) (lf 125907571875973) (lf 128108474212521) (lf 3506535)) (node (lf 127004935774343) (lf 7449862223) (lf 8389566565) (lf 10201464856)))) (node (node (node (node (lf 4630585349) (lf 10469900316) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 123709085556881) (lf 16577781975)) (node (node (lf 82814444134824463330082835) (lf 12080472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93696104730988573316399126) (lf 1810525) (lf 3178765)) (node (node (lf 31338296188937) (lf 125358553464916) (lf 31338296188937) (lf 31338296188937)) (lf 69823216672799) (lf 59930162274341) (lf 3244363)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 2617434119) (lf 15771877406) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 12544308434414017740820) (lf 8389369917)) (node (node (lf 29138736029701) (lf 12214730806) (lf 29138736029701) (lf 29138736029701)) (lf 66524816023605) (lf 139103322218701) (lf 3326235)) (node (node (lf 102815008776339) (lf 125359358771296) (lf 102815008776339) (lf 102815008776339)) (lf 96716463925156082222497824) (lf 108203214782563847118798886) (lf 3473751)) (node (lf 303139) (lf 1679555) (lf 111225344864161882050265136) (lf 109960827043856))) (node (node (node (lf 110512261111943) (lf 1925155) (lf 110512261111943) (lf 110512261111943)) (lf 3557187603) (lf 14430036119) (lf 8523849841)) (node (node (lf 117110136348821) (lf 12885934144) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977645) (lf 52232909938719) (lf 3244331)) (node (node (lf 121506840682645) (lf 15772467302) (lf 121506840682645) (lf 121506840682645)) (lf 1728707) (lf 66527500755017) (lf 3162467)) (node (lf 1026915284316102788) (lf 100344827939109294114897932) (lf 2023635) (lf 100065759117336))) (node (node (node (lf 1171471) (lf 1376363) (lf 1171471) (lf 1171471)) (lf 93091568025198314593337364) (lf 16711950537) (lf 7584096321)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472877) (lf 53332555735073) (lf 3244351)) (node (node (lf 8191210140627843104910) (lf 138555109113976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8412670172896167502018) (lf 893035) (lf 3457393)) (node (lf 128104984289447) (lf 14966972615) (lf 7852564533) (lf 86871887822876))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 53331750412305) (lf 8121147479)) (node (node (lf 927828394321764486) (lf 1376382) (lf 927828394321764486) (lf 927828394321764486)) (lf 103366241173668) (lf 1008923978503880856) (lf 3195139)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 139100905906333) (lf 15101305041) (lf 3178821)) (node (lf 53328528793629) (lf 47834058006599) (lf 1958123) (lf 3539315))) (node (node (node (lf 10000343173) (lf 11275583518) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 5704933395) (lf 16712130793)) (node (node (lf 12013723795) (lf 12080627764) (lf 12013723795) (lf 12013723795)) (lf 1107989974220161174) (lf 68725987057749) (lf 3522835)) (node (node (lf 10330428900450345582600) (lf 138552693194836) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115691405471) (lf 130307766132901) (lf 3457359)) (node (lf 123705863954585) (lf 57729259970569) (lf 62129856897071) (lf 3441023))) (node (node (node (lf 1122313) (lf 1376291) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 14832803989) (lf 139105000063164)) (node (node (lf 46732801187861) (lf 109964048269376) (lf 46732801187861) (lf 46732801187861)) (lf 4228341787) (lf 8265136760400524181660) (lf 3408159)) (node (node (lf 981886983952621714) (lf 136354475212896) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115624304816) (lf 9076870068535266394278) (lf 3244381)) (node (lf 55528894341157) (lf 1925327) (lf 958515) (lf 9664552976))) (node (node (node (lf 110512261243017) (lf 12080971828) (lf 110512261243017) (lf 110512261243017)) (lf 12550856883) (lf 15101255881) (lf 8523817025)) (node (node (lf 7822230220957885309060) (lf 14362894422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723570810909) (lf 123710025195735) (lf 3391797)) (node (node (lf 8117414157133615890572) (lf 917611) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 55531042054213) (lf 136904835916005) (lf 3391845)) (node (lf 10846928735012479320070) (lf 14832738445) (lf 1859795) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 483373) (lf 53331750363153) (lf 8523800631)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 6241869851) (lf 3293443)) (node (node (lf 100615985488007) (lf 15772221512) (lf 100615985488007) (lf 100615985488007)) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 53328528793617) (lf 56629748359175) (lf 68727060930661) (lf 3449251))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 14430134419) (lf 8523833435)) (node (node (lf 15944596496403) (lf 116560447045686) (lf 15944596496403) (lf 15944596496403)) (lf 35737953558581) (lf 68725718556701) (lf 3375385)) (node (node (lf 720660063086346376) (lf 126458199326806) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911309471) (lf 1062975421309026468) (lf 3424597)) (node (lf 123705863938201) (lf 12101532530700077006856) (lf 131407143362735) (lf 3342721))) (node (node (node (lf 13745036271621) (lf 1597475) (lf 13745036271621) (lf 13745036271621)) (lf 106114751766697) (lf 52232641372183) (lf 8523833439)) (node (node (lf 99516339626131) (lf 125357211287616) (lf 99516339626131) (lf 99516339626131)) (lf 12819325107) (lf 53332690034719) (lf 3227941)) (node (node (lf 51131384602653) (lf 15301697636) (lf 51131384602653) (lf 51131384602653)) (lf 106115489988768) (lf 9076870067985174806694) (lf 3244383)) (node (lf 125905692598437) (lf 6241787981) (lf 1007699) (lf 138548129792016))) (node (node (node (lf 7379454317793767399556) (lf 1597608) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1482805) (lf 16711868569) (lf 8389599345)) (node (node (lf 47830433718291) (lf 15435874371) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472891) (lf 123710025097375) (lf 3522869)) (node (node (lf 86441664369572614550798358) (lf 16912449643) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55531042021381) (lf 128108608430249) (lf 3359079)) (node (lf 127005338443943) (lf 6376005711) (lf 8121131109) (lf 126454038577176)))) (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (lf 1925295) (lf 123709085573321) (lf 16712130791)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 93696104730989123407855638) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 13422805064) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823216705567) (lf 57731139264549) (lf 3490121)) (node (lf 53328528777233) (lf 127007083520135) (lf 110016824881924623630434348) (lf 3219847))) (node (node (node (lf 1543577607) (lf 125354929586206) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 12544308438262509879364) (lf 68727732019293)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023607) (lf 139103053766869) (lf 3522841)) (node (node (lf 10404369013426501156891) (lf 136353804124246) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1581121) (lf 57731273252903) (lf 3359063)) (node (lf 123708011454617) (lf 745551) (lf 62129856946257) (lf 11275468816))) (node (node (node (lf 9740205138888510980100) (lf 15033172003) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1466419) (lf 12618104419007622332438) (lf 69827243532351)) (node (node (lf 117110136316053) (lf 12885819456) (lf 117110136316053) (lf 117110136316053)) (lf 9224227824150620029082) (lf 69825498701903) (lf 3227943)) (node (node (lf 85837127663781805736230924) (lf 138553766936676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 811075) (lf 57731273498697) (lf 3408225)) (node (lf 125906229502117) (lf 5167947789) (lf 111830139851395718072385586) (lf 10200834072))) (node (node (node (lf 918828891648401540) (lf 15033761888) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661720085) (lf 16711852233) (lf 8389402689)) (node (node (lf 47830433718279) (lf 16643981379) (lf 47830433718279) (lf 47830433718279)) (lf 106115557138589) (lf 6510338141) (lf 3506487)) (node (node (lf 105014166282391) (lf 16643981424) (lf 105014166282391) (lf 105014166282391)) (lf 125908377247941) (lf 136904835670185) (lf 3539303)) (node (lf 127005875364007) (lf 100949364644900102929432590) (lf 8389566549) (lf 136349643374616)))) (node (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (lf 7315234829) (lf 123709085524113) (lf 16577781943)) (node (node (lf 10134659219) (lf 15772057652) (lf 10134659219) (lf 10134659219)) (lf 105015642841239) (lf 53332555817045) (lf 3244301)) (node (node (lf 10330320810210796666888) (lf 126458065109076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823216607263) (lf 107598678076773038304280644) (lf 3260747)) (node (lf 88521357631641) (lf 1646665) (lf 1067481769849749676) (lf 3506557))) (node (node (node (lf 4764917767) (lf 10604118046) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 102762974726246480931749908) (lf 68726792364093)) (node (node (lf 46730922074117) (lf 136351656640566) (lf 46730922074117) (lf 46730922074117)) (lf 66524279119897) (lf 139103322218653) (lf 3375389)) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (lf 106115691421857) (lf 108203214755541699262988326) (lf 3490135)) (node (lf 319523) (lf 1794253) (lf 974965) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 917539) (lf 92918464454789) (lf 92918464454789)) (lf 3691405331) (lf 9076798001593970114710) (lf 8523849825)) (node (node (lf 117110136283269) (lf 13422362691) (lf 117110136283269) (lf 117110136283269)) (lf 35738221977629) (lf 69825364418639) (lf 3260715)) (node (node (lf 6936696433977169445004) (lf 15435956326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1859779) (lf 66528037642341) (lf 3195235)) (node (lf 1026919682631049348) (lf 15906513101) (lf 2023603) (lf 105563317338136))) (node (node (node (lf 43432789811215) (lf 1925288) (lf 43432789811215) (lf 43432789811215)) (lf 93091568007182266614972436) (lf 15101141145) (lf 14167666970339222224960)) (node (node (lf 47832446984199) (lf 1032259) (lf 47832446984199) (lf 47832446984199)) (lf 139101174472861) (lf 6510321697) (lf 3277119)) (node (node (lf 8191210140627843072142) (lf 16644030584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7822338331541218279556) (lf 909419) (lf 3482023)) (node (lf 128104984289445) (lf 16040714439) (lf 7852433461) (lf 10469269532))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 53331750395977) (lf 8121147447)) (node (node (lf 26939175837705) (lf 100067638165556) (lf 26939175837705) (lf 26939175837705)) (lf 103366241173652) (lf 1117010369560772760) (lf 3227907)) (node (node (lf 100615582834823) (lf 125357748158536) (lf 100615582834823) (lf 100615582834823)) (lf 1564735) (lf 15101304993) (lf 3227973)) (node (lf 18144022437905) (lf 56630151028807) (lf 1925347) (lf 3252619))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 6107619411) (lf 16712122600)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 1107986125593821334) (lf 53332555767837) (lf 3178773)) (node (node (lf 10805780631) (lf 14228111444) (lf 10805780631) (lf 10805780631)) (lf 106115691372719) (lf 1062977070778040516) (lf 3178833)) (node (lf 106113677910161) (lf 12101532530700077023300) (lf 69826438291535) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 12080021539) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 14295802005) (lf 139104999932092)) (node (node (lf 46732801122309) (lf 116561118134336) (lf 46732801122309) (lf 46732801122309)) (lf 8254873627) (lf 1826911) (lf 3440927)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 106115624304800) (lf 8781695141208057757862) (lf 3277149)) (node (lf 55528894275589) (lf 1794243) (lf 974931) (lf 15771762704))) (node (node (node (lf 7379382255801213173892) (lf 12215189558) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282388627) (lf 16711950551) (lf 8523751521)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 95509714830349899919622172) (lf 123710025195679) (lf 3424565)) (node (node (lf 1302559) (lf 1925232) (lf 1302559) (lf 1302559)) (lf 46734143692805) (lf 128108608659625) (lf 3457381)) (node (lf 10847144907794593103878) (lf 15906480269) (lf 1859763) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 62127843385361) (lf 7986798679)) (node (node (lf 7674638256168252850316) (lf 109963242962996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307581975) (lf 6376087635) (lf 3326211)) (node (node (lf 118209782210711) (lf 13422690376) (lf 118209782210711) (lf 118209782210711)) (lf 69823350956087) (lf 15504023779) (lf 3375433)) (node (lf 18143888220177) (lf 56630687948871) (lf 62129722662989) (lf 3506553))) (node (node (node (lf 13221666949) (lf 116558836432926) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 1744981) (lf 16980599003)) (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 31339772813337) (lf 105181121531399715726917660) (lf 3408153)) (node (node (lf 17044376608787) (lf 14362173526) (lf 17044376608787) (lf 17044376608787)) (lf 105015642808479) (lf 1892455) (lf 3473749)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 131407344877774) (lf 83572547584016))) (node (node (node (lf 40133315338245) (lf 13422362659) (lf 40133315338245) (lf 40133315338245)) (lf 106114751766673) (lf 12618104422856248672326) (lf 8523735135)) (node (node (lf 117110136283283) (lf 126456722931776) (lf 117110136283283) (lf 117110136283283)) (lf 12819325083) (lf 53332690001999) (lf 3309861)) (node (node (lf 85835946946058649289785356) (lf 15772450916) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 565315) (lf 1908841) (lf 3318163)) (node (lf 99517145063557) (lf 7315529805) (lf 811091) (lf 9664708624))) (node (node (node (lf 24740957921293) (lf 13423149128) (lf 24740957921293) (lf 24740957921293)) (lf 29140480991253) (lf 15101239497) (lf 8389599297)) (node (node (lf 30238650343447) (lf 1925187) (lf 30238650343447) (lf 30238650343447)) (lf 139100906021045) (lf 1008928926708908190) (lf 3359031)) (node (node (lf 86441664369572614550765582) (lf 16913358972) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 97926681079912863791333380) (lf 136904835899593) (lf 3408231)) (node (lf 100616656707719) (lf 7449747535) (lf 8121131093) (lf 10201423896)))) (node (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 128655344124076) (lf 123709085573265) (lf 16712130775)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 93696104703966975552176150) (lf 14967087323) (lf 3383707)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 34638307647519) (lf 55531981545509) (lf 3162443)) (node (lf 35736342700049) (lf 127008023109831) (lf 139104127590605) (lf 3416479))) (node (node (node (lf 2617319431) (lf 126454441230366) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 12544200348022960848916) (lf 68727731888189)) (node (node (lf 29139004497941) (lf 12214689846) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136281) (lf 139103053766813) (lf 3244315)) (node (node (lf 10404369013426501148690) (lf 138552827412566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356260897) (lf 61029808365607) (lf 3408215)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 7584211025) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 15301640227) (lf 92918464454791) (lf 92918464454791)) (lf 3691421747) (lf 12618104422856248573974) (lf 115457101795695841518534718)) (node (node (lf 99516339626117) (lf 136352327729216) (lf 99516339626117) (lf 99516339626117)) (lf 1548349) (lf 69825498701855) (lf 3309863)) (node (node (lf 103914654638235) (lf 15301853284) (lf 103914654638235) (lf 103914654638235)) (lf 1614019) (lf 66528037642343) (lf 3514795)) (node (lf 125906229436549) (lf 7315628109) (lf 2056439) (lf 11275534360))) (node (node (node (lf 918828892453732493) (lf 15302197348) (lf 918828892453732493) (lf 918828892453732493)) (lf 93089501971846011145191444) (lf 14295834777) (lf 8121098337)) (node (node (lf 47832447000599) (lf 16644595832) (lf 47832447000599) (lf 47832447000599)) (lf 139101174472885) (lf 53332690051105) (lf 3522871)) (node (node (lf 122608365609119) (lf 16912449648) (lf 122608365609119) (lf 122608365609119)) (lf 117111747289221) (lf 1117020816129425608) (lf 3178861)) (node (lf 1035923583082487942) (lf 14027448519) (lf 8389566517) (lf 138548666662936)))) (node (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 941365585509941392) (lf 16577650871)) (node (node (lf 10403094675) (lf 12080513076) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 68725718605909) (lf 3211535)) (node (node (lf 10330428900450345598996) (lf 15772319828) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 96111964126363120197550110) (lf 107598678076773038304280612) (lf 3293515)) (node (lf 106113677910173) (lf 40136939708425) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 12544308438262509764628) (lf 114852565098911132447113276)) (node (node (lf 46732801155093) (lf 138550679928886) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023577) (lf 139103053717709) (lf 3391773)) (node (node (lf 837756402579759250) (lf 15033262176) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691323553) (lf 108203214782563847118569510) (lf 3539287)) (node (lf 417827) (lf 1925325) (lf 1007733) (lf 123154966773776))) (node (node (node (lf 92919001325701) (lf 16643981347) (lf 92919001325701) (lf 92919001325701)) (lf 12282405043) (lf 15101255893) (lf 8523849793)) (node (node (lf 7822122132367603810436) (lf 14227767363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723839311925) (lf 52232641437727) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1613893) (lf 62129454227529) (lf 3309923)) (node (lf 1368103) (lf 14832738501) (lf 2056419) (lf 10201096216))) (node (node (node (lf 9961448981879765196806) (lf 1376368) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 93091568025196665124454420) (lf 16711950489) (lf 14167657960940944228416)) (node (node (lf 84022336846697872777953286) (lf 1597566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996946589) (lf 12986944728738600452128) (lf 3350935)) (node (node (lf 1318945) (lf 16912466044) (lf 1318945) (lf 1318945)) (lf 8412634141899923931268) (lf 876643) (lf 3359091)) (node (lf 128104447385737) (lf 16040845519) (lf 2023543) (lf 11275567132))))) (node (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 62127843418129) (lf 8523800679)) (node (node (lf 44531361882121) (lf 105565196386356) (lf 44531361882121) (lf 44531361882121)) (lf 99517749035156) (lf 1794139) (lf 3252619)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (lf 35738356244535) (lf 1013431976714698912) (lf 3260741)) (node (lf 35736342749209) (lf 56630687899719) (lf 2056427) (lf 3375481))) (node (node (node (lf 10000375941) (lf 100066161770526) (lf 10000375941) (lf 10000375941)) (lf 12684992653) (lf 5839151123) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220062870) (lf 68725987057693) (lf 3211543)) (node (node (lf 10805780629) (lf 123159664394326) (lf 10805780629) (lf 10805780629)) (lf 106115691372703) (lf 1062977070778040484) (lf 3375445)) (node (lf 123708011454623) (lf 12101532526851584983048) (lf 69826438291503) (lf 3539327))) (node (node (node (lf 40133315338247) (lf 12214255651) (lf 40133315338247) (lf 40133315338247)) (lf 106114751783081) (lf 990909030104334484) (lf 1139548160517701820)) (node (node (lf 83417800140907063963435012) (lf 117660629778496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819341499) (lf 53332690034775) (lf 3522847)) (node (node (lf 51129237069845) (lf 15033417824) (lf 51129237069845) (lf 51129237069845)) (lf 869299194305052832) (lf 9076843046387410583718) (lf 3342685)) (node (lf 10773348923200854310916) (lf 1925339) (lf 974899) (lf 9664593936))) (node (node (node (lf 7379454317793297612932) (lf 12886278208) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12550824083) (lf 15101255833) (lf 8523751489)) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (lf 106115557187765) (lf 123710025162959) (lf 3473717)) (node (node (lf 52231030448159) (lf 16643981419) (lf 52231030448159) (lf 52231030448159)) (lf 55530236715013) (lf 136904835915977) (lf 3506533)) (node (lf 100617059377319) (lf 1695823) (lf 1728691) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 62128917192721) (lf 7986798647)) (node (node (lf 7674638256168252850312) (lf 116560312827956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 93694038668630720082395158) (lf 6376087579) (lf 3350935)) (node (node (lf 118209782145159) (lf 136352864600136) (lf 118209782145159) (lf 118209782145159)) (lf 34638576148511) (lf 1053968771944571074) (lf 3408201)) (node (lf 35736342732825) (lf 56630687883271) (lf 62129722662957) (lf 3539321))) (node (node (node (lf 13221798021) (lf 117658348077086) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 51132995625029) (lf 16980598971)) (node (node (lf 29139004465171) (lf 123157516910646) (lf 29139004465171) (lf 29139004465171)) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3473689)) (node (node (lf 32437673631771) (lf 15772336214) (lf 32437673631771) (lf 32437673631771)) (lf 864796144299262110) (lf 57731273482279) (lf 3490133)) (node (lf 123708011454621) (lf 647245) (lf 131407344681134) (lf 85771570872336))) (node (node (node (lf 40133852209157) (lf 14227767331) (lf 40133852209157) (lf 40133852209157)) (lf 106114751733905) (lf 12617996332616565440534) (lf 8523735103)) (node (node (lf 99516339658901) (lf 12885778496) (lf 99516339658901) (lf 99516339658901)) (lf 16845889723) (lf 69825498701911) (lf 3326245)) (node (node (lf 85837127537679366701088780) (lf 15301738596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 581699) (lf 62129454243941) (lf 3342687)) (node (lf 125906229469349) (lf 5436448781) (lf 811059) (lf 85772107743256))) (node (node (node (lf 42333143965709) (lf 14228455508) (lf 42333143965709) (lf 42333143965709)) (lf 33538930286629) (lf 16711950549) (lf 8389533793)) (node (node (lf 47830836387863) (lf 917571) (lf 47830836387863) (lf 47830836387863)) (lf 139100906021021) (lf 1004422578034032798) (lf 3408183)) (node (node (lf 88521357615255) (lf 1032299) (lf 88521357615255) (lf 88521357615255)) (lf 125908377215173) (lf 136904835899561) (lf 3457383)) (node (lf 127005875314855) (lf 6375989319) (lf 8121131061) (lf 15771828248)))) (node (node (node (node (lf 2483101701) (lf 15771861020) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 123709085556937) (lf 16712130743)) (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (lf 93696104730989123407757334) (lf 9224371956933029675162) (lf 3326217)) (node (node (lf 31337759301641) (lf 123159530176596) (lf 31337759301641) (lf 31337759301641)) (lf 69823216672815) (lf 57731139018789) (lf 3195211)) (node (lf 53328528744465) (lf 127007486173319) (lf 139104127590573) (lf 3441021))) (node (node (node (lf 4764803079) (lf 10604077086) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 12544308438262509879316) (lf 8389501021)) (node (node (lf 46731190542357) (lf 15772074038) (lf 46731190542357) (lf 46731190542357)) (lf 35737953542169) (lf 139103322218709) (lf 3277083)) (node (node (lf 102815008792731) (lf 14362329174) (lf 102815008792731) (lf 102815008792731)) (lf 4362575905) (lf 108203214782563847118798918) (lf 3424599)) (node (lf 8264866511433774596240) (lf 1695949) (lf 7584194641) (lf 13087408144))) (node (node (node (lf 92919001325703) (lf 15435874339) (lf 92919001325703) (lf 92919001325703)) (lf 3959857203) (lf 14967038103) (lf 8523849849)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (lf 33539064504349) (lf 69825364451415) (lf 3195179)) (node (node (lf 121506572230805) (lf 15435915366) (lf 121506572230805) (lf 121506572230805)) (lf 1630403) (lf 62129454243913) (lf 3539297)) (node (lf 810742502202318980) (lf 7315496973) (lf 2023651) (lf 98966247473176))) (node (node (node (lf 918828892453707908) (lf 15436415078) (lf 918828892453707908) (lf 918828892453707908)) (lf 93091568025198314593337380) (lf 16711852185) (lf 8121098305)) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (lf 106115557073053) (lf 6510338081) (lf 3277117)) (node (node (lf 8191210140627843104918) (lf 1032304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377182341) (lf 1117020816129196200) (lf 3285391)) (node (lf 97318121824421) (lf 16040730831) (lf 7852564565) (lf 10201579544)))) (node (node (node (node (lf 4630814725) (lf 10470015004) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 5839167571) (lf 2039929)) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (lf 855784546461073558) (lf 51133398294557) (lf 3358995)) (node (node (lf 10330428896601853558792) (lf 14227996756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 96114251527134608856825886) (lf 107598678058756990325784612) (lf 3342667)) (node (lf 123705863954589) (lf 57729259986953) (lf 69826572574823) (lf 3383707))) (node (node (node (lf 10134560903) (lf 138549069316126) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 14832804051) (lf 139105067180221)) (node (node (lf 29139004465157) (lf 12214845494) (lf 29139004465157) (lf 29139004465157)) (lf 4228358203) (lf 139103053717661) (lf 3440925)) (node (node (lf 981886983952629915) (lf 15772418144) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557105825) (lf 128108608413863) (lf 3440987)) (node (lf 811043) (lf 1695939) (lf 958563) (lf 125353990062096))) (node (node (node (lf 110512261111941) (lf 16912449571) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 16711868629) (lf 8523817073)) (node (node (lf 7822230220957885309074) (lf 14228676692) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 33538661785629) (lf 69825364418591) (lf 3326251)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 46734412161093) (lf 66527500738633) (lf 3342691)) (node (lf 56628540203047) (lf 15906480325) (lf 2056403) (lf 13087473688))) (node (node (node (lf 96217938927759) (lf 16644374648) (lf 96217938927759) (lf 96217938927759)) (lf 93091568025198314593222676) (lf 16711753881) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 116561655005256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100905971885) (lf 123710025212065) (lf 3522881)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 1007723) (lf 3391859)) (node (lf 792726454291169416) (lf 1712209) (lf 8523817079) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a4bfc3870899 0xa8a14fc29f0bb6 0x73414442a784ba 0x107c228498181aa) (w 0x17ec142889e9307 0xeb62b583ac930b 0x113a3b1c7950ec5 0x1ccc227c4550b8a)) (q (w 0x134409086ab0d2a 0x261e268844e88ab 0x9542fd80bd04f1 0x262e3cf87329313) (w 0x1e7c376498d8e1a 0x47414986ab0ddb 0x264605e898f84aa 0x19fc34086c9038d))) (q (q (w 0x3d408e49938006 0x265e4c586aa932b 0x26662e385d108a1 0x266e07c82550525) (w 0x1e724cec41f086d 0x3e4229479d8f3e 0x261a4cfc41f0c22 0x69c41f498781de)) (q (w 0x8524d0c94511ae 0x14da4d1c3230652 0x11f448149a58a12 0x11ec48749a788fe) (w 0x1f9a4d3c9a71286 0x1fcc4d4c7e108f2 0x1e5435e49a7934e 0x1ccc3cf87268d7b)))) (q (q (q (w 0x20f40d388d49357 0x1e2c35f49ad9286 0x68441849af8dca 0x26ac21c49b18366) (w 0x107c2f6844d1367 0x1a543be85d2936b 0x1b963c586e48d2b 0x1df63b7877b0e71)) (q (w 0x147a4dbc6ed0dc1 0x1e5439449b98b9a 0x23542b788ca9377 0xabc13d49bd90ce) (w 0x54c4d7827c937f 0x124416281349383 0x12463c5872a858b 0x1cae0a9843b0d7e))) (q (q (w 0x270e489847b128d 0x2716415847b1061 0xb4a4dac6031369 0x1a9c07e49c78c5e) (w 0x123c24584fc81fb 0x1a9e2ed82848917 0x26fa4e4c24b0429 0x170c13a49bf84aa)) (q (w 0x185449b427584fe 0x272e0e7828284ff 0x273644e80d3123d 0xed436e874d0e39) (w 0x7b415249cf841a 0x274e130828493a3 0x10f24eac2f50c89 0x191221ac4350b82))))) (q (q (q (q (w 0x1a3c36f443d85aa 0x1e543c446df841a 0x7b414f49d78dc6 0x19124edc32713b3) (w 0x18244bd49dd8602 0x2786317821493bf 0x1b8a4f1c21d0429 0x23d400849e58f2a)) (q (w 0x279e3aa86e891eb 0x1dec39649e98e5e 0x147c21c89eb8eca 0x1fc42ad87e893db) (w 0x27c6180828493df 0x1cba4f9c1e7053d 0x66c418472f8eaa 0x1624324419b8356))) (q (q (w 0x27d64dd87888357 0xca419182210429 0x1dae3cf876a93ef 0x18b424b49f98ec2) (w 0x27f6333897293f7 0x174421c49ff92f6 0x1b7636e820c9403 0x280e2b581f10409)) (q (w 0x1912502c4bb13b9 0x1a443774a078baa 0xabc12a86e30526 0x1a4630285ef137e) (w 0xd2a4f8c25d13e1 0xa42504c1a905f6 0x174413c4a0b861a 0x1e8c3c58736941b)))) (q (q (q (w 0x283e3c286848f47 0xbb617682ff0429 0xed40018a0f0e31 0x28463c28718941f) (w 0x1892509c25d050d 0x14fe29f8a158c26 0x182450bc4cf0899 0x1ca43ca870e9433)) (q (w 0x149a50ec3a51437 0x9541484a1f8b2a 0xbbc18182149443 0xc0e347868c85df) (w 0xed434c87910e29 0x1a3e2e6851a8d1b 0x1bcc511c7550e75 0x274e06589d2944b))) (q (q (w 0x852513c0cb13e1 0x3544f84a2984c6 0x28b631685e89457 0x17ec25280c3086d) (w 0x28c633787f0945f 0x28ce46583631185 0xd1a51ac6110899 0x19bc4694a3785aa)) (q (w 0x22c42c588b89473 0x28d620f8a349477 0x266a51eca25089d 0x28fe156899b8c22) (w 0x113c520ca250529 0x1152521c0f504aa 0x1d54389445581de 0x291632d89768e27)))))) (q (q (q (q (q (w 0x268a359c6930d65 0x6741a5834905ee 0x29261b18432948f 0x1e5a3ffc0b70ffd) (w 0x1a1400147978922 0x19bc4bb46858d0e 0x10dc4d58a168d0f 0xd0a50bc41f0c12)) (q (w 0x10da525c2390466 0xd1a526c27b0ba2 0x2252527c2390466 0x22a2528c88d06c6) (w 0xa8a529c8b106c6 0xa0a52ac1f31452 0x1a4c37a4a5784ba 0x29660f582148deb))) (q (q (w 0x9ea52dc2b11415 0x297605e82ad04aa 0x2412349c6930dd5 0x295a375c36b06ca) (w 0x10241d24a5f83a6 0x1b6636c820c94c3 0x85238cc7190769 0x1dec3bc4a6385ce)) (q (w 0xd8c2ae83a48ef3 0x299e33c897694cb 0x1b8e37187950d59 0xa12534c7630e1d) (w 0x88c1424a6b8056 0xadc15888848447 0x2294156888694db 0x2f413d4a6d94da)))) (q (q (q (w 0x182c52d4a6f8bf6 0x3b418c899094b7 0xc0440c4a718c16 0x1c463bd871094e7) (w 0x2f43ff4a758d5e 0x9a605282688fff 0x29de204840f0f71 0x149a53cc0510f65)) (q (w 0x6444014a7b8b2e 0x26ec3564a7d8332 0xa540c43914ff 0x25d233fc6810cfe) (w 0x129421b46818cca 0x2a164c586e09507 0x3d44ca899708a5 0x114a543c41f0c22))) (q (q (w 0x29fc08e4a899482 0x29fc21b4a8b886e 0x21941588866951b 0x11560c48454951f) (w 0xa3e14b85c7051d 0x290a14bc0ef104d 0x2e40914a438c22 0x1ac44f382788173)) (q (w 0x2a4653a812093cf 0x220a549c0a9088d 0x285a54ac871099e 0x2a5e06185fb094a) (w 0x10da544c6111511 0x114a54cc51d13d6 0x28963088299144a 0x251a531c2f114c5))))) (q (q (q (q (w 0x26dc13c4a9b88fa 0x290e1568a42953b 0x289254fc79f0ec1 0x1952550c31901f2) (w 0x113a551c5370b92 0x14da552c38709be 0x2002553c4530b9a 0x12ac4ce4aa9816e)) (q (w 0x148c1414aab816e 0x26c06e4aad8c86 0x178410e8282955f 0x46a558c2210c86) (w 0x10341d44ab3932e 0x2ade2558436956b 0x4be0978131139d 0x195255cca7f0235))) (q (q (w 0x151a3d1c9830f46 0x2aee30985630a1a 0x2af600380050221 0x2afe1a4821f0689) (w 0x2b0621c8a1b0755 0x5fc05b8ab90871 0x9745358a569573 0xd8c4dc843894d7)) (q (w 0x42447a4ac38bee 0x2b1e280845a958b 0x10da564c4df12f5 0x2aaa565c9831356) (w 0x25b45314aab8be6 0xbdc10a4acd85ea 0x2a3408d42f785d2 0x2b3e2fb8438951b)))) (q (q (q (w 0x114a568c8cb1466 0xa0a569c53d0efa 0x2b56108825f03b2 0x46a56bc1af0695) (w 0x1db253ac3a914ea 0xfec2d74ad98f2a 0x2b6e53483a687f7 0x150a4c6c98d074d)) (q (w 0x26ac2294add8a1a 0x107c3068387133a 0x1d543b8853a95bf 0xbda39dc73b0b9e) (w 0x2b861a4834b064a 0x1834229873b1449 0x1e5e3cb863c8e77 0x1d543b34ae38876))) (q (q (w 0x2b9e4f5851a95cb 0x1dba574c5890c85 0x2b64394476f8ef6 0x25f426f883e8e53) (w 0x1dec3b24ad9926a 0xd2c12689a28ecb 0x17841424aeb868a 0x1264054864515db)) (q (w 0x1482577c4330872 0xa140e085e115d2 0x8841a54ae98512 0x19141f085050b36) (w 0x262c3c34af18c86 0x12dc25d80dc95e7 0x2bd6002800b0c8a 0x10da57bc3210429))))))) (q (q (q (q (q (q (w 0xe1c4864af993ea 0x2a7c3994afb9262 0xe1c1b184530a3e 0x8d44f14a9f8a12) (w 0xa14144825f13c7 0x17941414afd8696 0x2c0632c897295ff 0x10341d54b0392f6)) (q (w 0x2c1e2f28286960b 0xa584c2370691 0x1b409743038606 0x1b60c0815102a6) (w 0x298a097c3050689 0x6061a58349064a 0x2c2e45c80f91075 0x5aa586c1d5050d))) (q (q (w 0x1b1421c8433028e 0x1cdc3cf878b0e4e 0x107c1b184510e66 0x8f415041478bee) (w 0xa9c11c82a48d8b 0x1cde10a873384ba 0x14e23c5c5d50c5e 0x88c1434b0f8a12)) (q (w 0x1c00281128447 0x1bfe38086fe8227 0xcb414f823b02f5 0x2c46119829e8477) (w 0x18341c385090a75 0x167c1c38ad29627 0x27c2f44ad38c12 0x1ac4572851e813f)))) (q (q (q (w 0x17dc55c811b0b9a 0x2a3c3ed4ae582fe 0x69c4d18348951f 0x2c00280dc962b) (w 0x2c6602082a0962f 0xbac10a4b1b8222 0x152c4ae4b1d85f2 0x17ec0618ab6963f)) (q (w 0x2c7e1c08b1e956f 0xd22590c50d0a81 0x2b2a588c3251622 0xc9c14f4acb883e) (w 0x1b1e38086c69647 0x1c124efc60313bd 0x1c161b683b51422 0x198c508c67712ed))) (q (q (w 0x19b433b8974964b 0x19042ee852a8cdb 0x17842c086428a57 0xbd41a2828515fa) (w 0x19ac32f897c95fb 0x2ac44f08644964f 0x24441b189529653 0x16b62c185ac9657)) (q (w 0x143a1ccc3570731 0xd541bc450f86b6 0xdfe1aa837e86f3 0xdf21bdc35506f5) (w 0x160c2d7437d86aa 0x166e2c0859a8b5f 0xa9a2cec5810b39 0xb4413442a78c2e))))) (q (q (q (q (w 0xb4630b862484d3 0x164a1fdc58307f5 0x6ec0f145938af2 0x7960dd81e483c7) (w 0xe421b6c34d06d9 0x15f42854391869e 0x71e0dc81c68a17 0x26fa4c4c2ad1311)) (q (w 0x42c4ed49bf8bde 0x280e02c8a0293b7 0x2c4a52ec5fb14b9 0x18344bf4b138aa6) (w 0x26162f6898492ff 0x2a92505c60b1415 0xbfc5584aa581de 0x29c61568a709563))) (q (q (w 0x2baa52ac61b14a9 0xab44c84aeb834a 0x2a8e3038aa29323 0x2b92569c55715a5) (w 0x183454f4ae5816e 0x264e0dc8992953f 0xa345c68b0005 0x1a2400146838d06)) (q (w 0x1a2634f80988007 0x26234fc6a10131 0x1b5c10640998d46 0x83636d820c8d43) (w 0xed2351c7150769 0x1c6c1da46d78e2e 0x1c5638e83b48db7 0xf621dac71f0769)))) (q (q (q (w 0x1c8c1f943d98e42 0x124e39f849287e7 0x142a38bc75f0a15 0x1d74285471b8eb6) (w 0x142e3ac850a8e3b 0x174a38fc77f0ba5 0x1e042e947218f06 0x1a263cf86888ba7)) (q (w 0xf6238fc7950e3d 0x1dec1f943d98ef6 0x1ac63aa86b087e7 0x1b0234fc7550d3d) (w 0x1c0404c46c18e02 0x1a8e3c886a28133 0x1a0a285c7910a15 0x1e4c35046838f26))) (q (q (w 0x1b5e3c986d68d43 0x1b2a380c7930e35 0x1e1436946cb8f0a 0x1c2e3c2870a8da7) (w 0xa383c7770e0d 0x1ddc10640038eee 0x1b6e3bb86da841b 0x1c52345c74d0d15)) (q (w 0x1bf436747158e9a 0x1ae637e86b88d9f 0x4234bc6fd0d2d 0xd6400843bf877e) (w 0xd561aa801086b3 0x4237ec84b0021 0xd6c008435786ae 0xee61dc801086b7)))))) (q (q (q (q (q (w 0x421e2c3c50021 0x237c008471b90d6 0x1cfe47c80108e47 0x423a6c8fd0021) (w 0x238c008475591e2 0x1d6e3ef80108eb3 0x423aec8e70021 0x1edc008475f9116)) (q (w 0x4640380108eef 0xf22007c00f0791 0x341e440098012 0xf260df8716801b) (w 0x142a38bc1bf0e39 0x6fc380450b837e 0x1c7652a829e8e03 0x23d23bdc553153d))) (q (q (w 0x25a4004800d001e 0xc2c07c82928eff 0x7bc30d85468617 0x1e0e37a82928f03) (w 0x1e162cd82290c89 0x280c101821d03b5 0x266a3c8c1f10ad6 0x9e23c9c319055e)) (q (w 0x984143479593ae 0xe1c44b479f839e 0xe2434247b7911a 0x1f7e228844f084e) (w 0x201e26e84d90e29 0x212e44e859f112d 0x21ae4aa83631225 0x974445c1cd050d)))) (q (q (q (w 0x22742ad889491bf 0x25542ad897691c7 0x22c42ad88b891cf 0x156c2b0890491e3) (w 0x23f6301898291f3 0x29562a8855b12b5 0x22523c2c7850c81 0x1a2254fc5eb0bde)) (q (w 0x2bda344c259025a 0xd2c1a28249049a 0x2cb6192834895ef 0x2cbe57b8b1d0492) (w 0x97c598c02b0505 0x8d410a8ad595aa 0x2bf41a583451562 0x108c2108a0e9667))) (q (q (w 0x2cde05b8434966b 0x48c59cca7f0869 0x2cf625280b71677 0x173414481c10a3d) (w 0x17dc21a84330152 0x2d06112859a967f 0x2cfe4dd8763167d 0x191414183e11681)) (q (w 0x2d062ea85db0c86 0x27944dd8a0104f1 0x191411089e09403 0xbd459949e18c92) (w 0xac11281d89667 0x19142f08283050a 0x2b541424b438c92 0x92410a4ad584be))))) (q (q (q (q (w 0x3a4342424d849a 0x3fc00186a8968b 0x1aa612d829281ff 0xc9c1514b4781d2) (w 0xc9c4204b49821a 0x39c08e4b4b917e 0x18bc32240e7815a 0x24006874c969b)) (q (w 0x167c29b4b4f92e2 0xd025a9c50916a3 0x147442a4b55864e 0x2d125abc1b9037e) (w 0x3b41494b4581e2 0x2d6e2c5851a96b3 0xafc18f820d0df5 0x1bee1828346863f))) (q (q (w 0x10ca562c10f1589 0x164a5aec351069a 0x164e2bc86a30eea 0xa12392c6a30e49) (w 0xec29d477584ba 0x10d41b48b348077 0x20725afcb5d086e 0x1dd25b0c2f505e6)) (q (w 0xe401d4b6385ea 0x2d96359878e8077 0x146a5b3c6210242 0xbd452b4b698a12) (w 0x2b405584ae96d7 0x1c6436d86850e8a 0x12be2f086448157 0xea5b6c3d50a35)))) (q (q (q (w 0x19025b7c6010a12 0x102c1d54b718b12 0x2dd60f982a896e7 0x2dde2bc857d0a35) (w 0x3c004800d0eb1 0xc941a14b79925e 0x2df6182834296f7 0x76652b8a6b03b1)) (q (w 0x1c625bfc6f50ee5 0x2d3a264c4d30992 0x2dda5a7c971001e 0x12f40064b818ec6) (w 0x2e160ac80dc9707 0x116a5c3c1ad0695 0x13f25c4c0e50702 0x1d8c28d4b8b8ea6))) (q (q (w 0x3c0068754971b 0x16142874b8f92ca 0x2cc659882848a1f 0x2e4633c867312e9) (w 0x20ba51cca3911ad 0xfdc2d74b9381da 0x2dce0288b72972b 0x17c41b085910a35)) (q (w 0x2e5e5ae88dc8b23 0x2e663b3872f0865 0x2d145cdc1e10529 0x2e7636e86d90d16) (w 0xfa61f683e90a6d 0x10d21f6c1e70541 0x2e725cfc36b0176 0x17b45654b9d8c1e)))))))) (q (q (q (q (q (q (q (w 0x150429f85429743 0x50e05081428a7f 0x234047802100ed 0x220432c88828043) (w 0x2e9632f887c9747 0x2ea643f8ba79106 0xd2c11a8ab104a1 0x195c4414bab85ea)) (q (w 0x220a5d7c881175b 0x2ece43e8bb18cce 0x219a27fc4ff0c89 0x11f45d44bb39766) (w 0x2ede1828aa2976b 0x2b8e2e485cd15c5 0x1e6421d85cb0c79 0x146c3b387650e5e))) (q (q (w 0x1e6632b88808877 0xe9a5dcc65910f9 0x158443e4bbb86c6 0x2ee65dc8882977b) (w 0x220c5dfc66510f9 0x2f0e2ad887c9783 0x27dc3214bc590ea 0x27de52382fb068a)) (q (w 0x2f1e2d083850a6d 0x21ca5e4c59f1105 0x2ed65da8bcb9782 0x2f3633f870306d9) (w 0xd125e7c6651105 0x262c4c14bab9756 0x10e4138851e97a3 0x2f4e2fb89bb0ec6)))) (q (q (q (w 0x26ac524c5f71491 0x9043624bd592fe 0x2f5e30689828d8b 0x97430b8b19054d) (w 0x22e04581b697b3 0x1c6a59bc363166d 0xa8c150809b0082 0x2f76028811a97b7)) (q (w 0x184c5efc5630c49 0x113c3be853697c3 0x14242f88b5a97c7 0xea408b844e96b7) (w 0x2b2a5f2c7131446 0xd8c4f64be78c12 0x17dc284855317d3 0x2cc45ed877497d7))) (q (q (w 0x1445824bed84ba 0x262c3b58aa697df 0x21f417a8ba2954f 0x2fc65dc88809747) (w 0x2ac419881a70695 0x46a5f9c20f0422 0x1ecc3fe8051016e 0x1f540be81b5035e)) (q (w 0x2fd65e08873176a 0x2240bf807902d9 0x2cc403b87fd00ce 0x12e428184bb15ea) (w 0x93459482cf0596 0x2bf41a58bab046a 0x1cf435986c717ea 0x268c41184df1306))))) (q (q (q (q (w 0x2e8c43d830517e6 0x220c304847910da 0x119443880f50516 0x2ed43ea8bc110e6) (w 0x1aac26f8bd080cf 0x21cc0d38bf51046 0x2b0203bc6091782 0x21dc2b1887506c6)) (q (w 0xd140338bf08113 0x2ed43ea80f500ee 0x21c423c886d1746 0x220c5e0887308ca) (w 0x3bc03b834a80cf 0xc9c190882313c6 0x219430b8a5717da 0x11e4438886d00ce))) (q (q (w 0x2ed43ea887b08ca 0x220c5d18bc110e6 0x18bc112873680cf 0x295c32286490baa) (w 0xad44328505175e 0x2ed43ea806710fe 0x2f04439887b1746 0x21cc0d780dd0136)) (q (w 0x1dd412e8b311782 0x19c43f82b510ca 0x2e8c5da87d510de 0x140e19089e28597) (w 0x21ec16583450302 0x21fc15a886514ae 0x2ed43ea886f00ce 0x11bc43940679746)))) (q (q (q (w 0x295a0c0c0671782 0x1c341d442cb8a06 0xad4237887e8a07 0x21cc5da87d510ca) (w 0x12dc32447379782 0x11bc43f87991583 0xc941908215044a 0x2e8c43d873714ae)) (q (w 0x2f0443980671106 0x2fb425b8a068e6f 0xad45d688651102 0x1f5439b818110fe) (w 0x2e8c5e08873176a 0x5240b5406780ce 0x12644f0834a8303 0x21c40778be700ee))) (q (q (w 0x2c7423c846510da 0x21bc05e85fb10f6 0x21fc5e0887308de 0x208c44183250576) (w 0x218c1568865064e 0x22045da87d500ce 0x119443840779772 0xc9c41184df0e6f)) (q (w 0x21fc15688651106 0x1f5403388630576 0x1dc5e08873176a 0x1e66573843880ef) (w 0x1c441d3811708a5 0x10e4393872d1316 0x2f2429e4b29883e 0x114c072829f03ba)))))) (q (q (q (q (q (w 0x2e8e306898b0ed6 0x2cba55ac0511569 0x2e8c2814b2f836a 0x1442068089070e) (w 0x153420f8b2f0f66 0x1894436887110fa 0x2ee4440847908ca 0x21bc2fd80bd00ee)) (q (w 0x21fc432861708de 0x19c43182bb055a 0x21cc5da87d510f6 0xbf452f40679782) (w 0x19e0338bb280ef 0x10e2044c41f15a5 0xd8c21a42fd8d1e 0x14242a7851c9747))) (q (q (w 0x122424684369757 0x6ec0de8290891b 0x2eb607a84528523 0x1e1a5d7c9b308a5) (w 0x64459e4bb38dda 0x129459c811c967b 0x2d7259cc0b70322 0x4725aec4a30be6)) (q (w 0x66408e4bb5816a 0x15343124bb98562 0x2dc25284349793 0xe9420488ee97a3) (w 0x2fc650c88fa97db 0x18441a8834f1759 0x2fd64f4827897e7 0x26225fbc67511dd)))) (q (q (q (w 0xa2221ec693087a 0x30c13c4bf9839e 0x2ff611281d697f7 0x19125ffc2fb0c91) (w 0x69c1a24c0185f6 0x190c25e859a9807 0x301e25f8646980b 0x302647d865f11dd)) (q (w 0x1cf2605c6cb038d 0x1a4c3b447838f06 0x303e05b8a86981b 0x95407682ad0525) (w 0x304e2ab88ee9823 0x305647b867111dd 0x23ba60bc56910d1 0x306647b88fb0cb2))) (q (q (w 0x26ca608c3191821 0x238446e8bf3017a 0xd341a8846508de 0x30762b788689837) (w 0x298260fcb5311f5 0x2bba610c34d069e 0x2224611c8050602 0xd4421c80bd016e)) (q (w 0x15bc47485f7069a 0x11ac3ee4c258e5a 0x1dbc60f4c25984a 0x23a42a6834f184a) (w 0x23ac43488ef0ade 0x306422f88dd182e 0x307e30a86249833 0x305c60f4c199832))))) (q (q (q (q (w 0x229c60c860f11d6 0x10e405b8c229833 0xd341a88c1b1112 0x2fcc39a89bb11ee) (w 0x306e472847d0fba 0xd442fd80bd0871 0x305c3124c23869a 0x167c47d4c178c26)) (q (w 0xd4c1a785570a6e 0x1dbc23c88db0c22 0x11f43ee8bf30e72 0x1c7a5f9c8e511de) (w 0x2fcc4754c258c4e 0x309e028812097e7 0x30644708c1717e5 0xdbc2924bf3914e))) (q (q (w 0x27740ab828486df 0x15cc31285d50bb6 0x222440288690602 0x2d746118bd111ee) (w 0x23745d687351376 0xd3c23f84730fba 0x2384308834d06a2 0x55e5f988a71832)) (q (w 0x2d761a8834f17e1 0x304c1a6834f17d9 0x236c5ae87390e22 0x3064470815716bb) (w 0x55e5f98c1711d6 0x191202bc0570409 0x94c2f44bed8bbe 0x304e60488f297e7)))) (q (q (q (w 0xb24322415782ae 0x306617c8644982f 0x1c7a60bcc170279 0x95413c4c2984aa) (w 0x6bc179815c9857 0x2a405b8889100a 0x2e5c21c8c230932 0x201646e834d06a2)) (q (w 0xd341a88a810239 0x80411c83489503 0x30b62f68620972f 0x27ea617c50d0a51) (w 0x27d431049fb89c6 0x30ce0d98afc9863 0x1a525facbf50871 0x8a42ce4c358c52))) (q (q (w 0x201460a88c0986f 0x26ec0ab88f70be6 0xd3c1a88bad0e6a 0x229c23288e10c22) (w 0x11bc46e847d0fba 0x29ea0abcc0911e6 0x155c5a8421d843a 0xd3c30988fb11d6)) (q (w 0x3074312480586a6 0x17dc47488ef100a 0x1dbc0ab86311836 0x236c3088bad0e72) (w 0x11e447088dd0fba 0x23cc232846f08fa 0xd441a784f11812 0x19944724157914e))))))) (q (q (q (q (q (q (w 0xa1a0abc8fb02ae 0x47a402c529088a 0x55c47748a794fe 0x23765c6873482af) (w 0x178c2948bfd0a49 0x55c30d8bde8bc7 0x2d744704b519826 0x11f4235847f11ca)) (q (w 0x2d444758c0911e6 0x1c344c58bf096a3 0xd441a7855d1842 0x11fc46d48e991d2) (w 0x23ca474cb5111d2 0x2dc2474c8e90cea 0x1c7a5a8c51b0932 0x23a44774b5d84da))) (q (q (w 0x2fdc23588f291d3 0x2392470c8e911c2 0x238660988e108fa 0x13b2474c1ef0549) (w 0x4e41694b718776 0xb4e0e78a128273 0x248a5efc4450a51 0x25e25f8c8c50ce2)) (q (w 0x2fde4b988d50ce2 0xa525fec0bd1329 0x8dc2d74c099332 0x73c12f82828b5f) (w 0x272612389c89827 0x273a60ac61b0541 0x75a4e7c311062e 0xc04401402f805e)))) (q (q (q (w 0x2a405b86a703af 0x200c2fb8a829837 0x1a9c0e783011196 0x107c23c88c9050e) (w 0x2a0e2ed8469118e 0xa0410382330405 0x17dc465428185da 0xa0c24c81cf086e)) (q (w 0x10c08d4c1d8c8a 0x3074180828114fa 0x1cd435989bb1506 0x306c2678bd70e7a) (w 0x23345368a8f11b2 0x176c30986170c46 0x232408a88d10baa 0x11a4463841f08f2))) (q (q (w 0x14ec11881e28503 0x14343c04a6d8a6e 0x2a0e2ab8bc694fb 0x16ee2e185bb0525) (w 0x170e05980c50605 0x24006800f0eb5 0x10a44fd475b8fde 0x15844ad49fb8962)) (q (w 0x17bc3104a8f8ab2 0x26641494bc78576 0x1bb407a86111837 0xb1c10a4c1d9316) (w 0x308632286410452 0x2e3e4b28009171d 0x7fa61cc17f1769 0x29f261dc02b0046))))) (q (q (q (q (w 0x302c36c4a7d8aca 0xa5401e84529817 0x1e3c3c386f51316 0x19a44304c3d81f6) (w 0x288c20f8bac987f 0x11bc37987d3109e 0x214c505838708fa 0x184c61f886110ae)) (q (w 0x30fe30881bd0376 0x2154620c56f1085 0x4745b286209887 0x1dee20f877a988b) (w 0xe1c589877d089d 0x31262b98842988f 0x18bc1128b7b0429 0x19143248b4303f6))) (q (q (w 0xbd43128b6b0886 0x312e30b885916c6 0x29ac142809b0df9 0x2f6415081e705da) (w 0x185c12e8859054e 0x30ee61d88de989b 0x313e4268c4710ad 0x15cc2b484df10aa)) (q (w 0x43c10288510ade 0x314607281bb007e 0x6ec2b98569189d 0x137c30b8625189f) (w 0x1e7c428885518a7 0x314437e81090136 0x218442180e51876 0xcb411c82351042)))) (q (q (q (w 0x2b523cfc6170e66 0x2154199832f18a6 0x2144085882101ca 0xa1404d86fd021e) (w 0x1e7c1768a6b04ba 0x5645a1432f90b2 0xb2c1a580dd18a2 0xa7419788491896)) (q (w 0x1bf40858821020a 0x29ac12e82850136 0xcbe42c879f05da 0x1bf428782cf013d) (w 0x7240f681ef042a 0x27e30b825d10b2 0x218419782a51086 0xa0c1428a6b0c2e))) (q (q (w 0x97442c879f05da 0x143e0e78842865f 0x1e7c1768283065e 0x210a197c25d10b2) (w 0x2182197c32f189a 0x208402081fb18a2 0x19c442d410b8216 0x1e7e19781fb90be)) (q (w 0x210a56ac46510a5 0xb2c1024c3b8ad2 0x2f6401f80410216 0xa14141809b0dfa) (w 0x10612e885914d6 0x298c085c32507d9 0x1e7c42488430082 0x10630b825d10b2)))))) (q (q (q (q (q (w 0x216453181fb1091 0x185c020832f0e66 0x210c0e7809e83f7 0x7ec53582850506) (w 0x1041538733054a 0x14ea020c61704ba 0x6fc0dd860d070e 0x7ee2cf8538813f)) (q (w 0x2742165c0db1115 0xd8c28f432f821e 0x1e7e0df81b90dfb 0x237a4e8c67710b5) (w 0x2d9409140d181a2 0x2d9632f885a91bf 0x1045ecc85d10c2 0x2d965b2885c8083))) (q (q (w 0x2b72625c043040d 0x167c42d4add83e6 0x2ecc14a4c4d8a72 0x2ece0de81bb0c42) (w 0x12e4628c59b0c85 0x31562ad885a98a7 0x1e3c37a8a0b10c1 0x18140de81bb185a)) (q (w 0x158442d42b38566 0xb3c6098af09417 0x6cc1a589c9068a 0x282c159884905ea) (w 0x10442388591086 0x11ec426847d10ba 0x2152159c471109e 0x69c09742cf98aa)))) (q (q (q (w 0x3b437a88210522 0x18143108bb30f1e 0x4be0208847056a 0x27542f089cb1085) (w 0x17ac4278855096e 0xacc3e9812f0bda 0x4be4e8884905ea 0x8544e481eb0401)) (q (w 0x210c42b81cf1826 0x21642cb885b0aaa 0x149a148c54d05ea 0xa4432185dd0a1e) (w 0x15344e8884905ea 0x4be09782cf025e 0x107c18283871449 0x3d44278345109a))) (q (q (w 0x215c237850508f2 0x185430989d510a2 0x6ec17a86250baa 0x1f4c0208847037a) (w 0xa46097885d0566 0x214423c8c3f1099 0x212415884650c4a 0x1f4c02088470522)) (q (w 0xa46097885d0566 0x213a167c0f50529 0x274620f850f88de 0xe1c3b88a23175a) (w 0x215c428860f1626 0x15a4232884d10aa 0xa4442185730ade 0xacc3e9812f10ba))))) (q (q (q (q (w 0x4be02088470376 0x218442b84cf188d 0x2182148c1bb0c26 0x189462782b3899e) (w 0x201424142918522 0x73c31285d70bb6 0x3d414888550ade 0x45402088470892)) (q (w 0xa4609788530736 0x1dac29c859f10c1 0x216c2fb879f0ec2 0x15bc2b4885510ae) (w 0x185422f8625109e 0x6fc0dd829110a2 0x1ce43b78c4c900b 0x215c20f84cf08a2))) (q (q (w 0x184c42780f510c2 0x11a4312847310a2 0x6ec402884d0ae6 0x214c0208847037e) (w 0x73c2cd4805825e 0x190c14183e11562 0xc1417a89d50686 0xa5414c8a5b0502)) (q (w 0x213c4c1873d0dea 0x3d4148884d08e6 0x18544308851099e 0x153431285d50bb6) (w 0x211c0de81bb100a 0xa0609788530082 0x183c312856910ad 0x11dc42742918bfa)))) (q (q (q (w 0x1dc43898a650533 0x216c58983870812 0x15a4426885510ae 0x214c0dd85730ade) (w 0x1f4c2358851025e 0x10442382910502 0x27c2ab885a87c3 0xe1c51a87390ede)) (q (w 0x215c427884d099e 0x184c23b847f10c2 0x11ac42883e10c4a 0x211c14882810fa6) (w 0xa0609788530082 0xd121f0c1d314f5 0xa0442148058342 0x282e33a885a8503))) (q (q (w 0x2172512c2f50685 0x4bc42982811416 0x211c1488842825f 0xf7c1bd42818082) (w 0x217c337885a8523 0x1a521bdcad5025e 0x27460df81bd13a2 0x2eac2a68a1510ad)) (q (w 0x162c4e887610a3a 0x17c60df81b90be2 0x215c42780891099 0x11bc23c80f510c2) (w 0x11f431287d30c26 0xdec4288c410376 0x2182020c041108e 0x10442a85f10c52))))))))) (q (q (q (q (q (q (q (q (w 0x2144140812f10be 0x1cd45d6404186f6 0x10442d40898e3e 0x6fc0dd81fa8083) (w 0x4bc337885e83f7 0x10642d804110a6 0x2174097866b10bd 0x304a020c85b0082)) (q (w 0x634091412f85ce 0x218432c885a8503 0xdee624884c85cf 0x6f40dd82ad059d) (w 0x1e7a167c041108a 0xabc31045f193f2 0x29744db82ce93a3 0xb3e02088450372))) (q (q (w 0x27e61f2822b0b35 0x120609580630901 0x282e426879f10a9 0x7ec42b85670ac6) (w 0x1a54430876d0ec2 0x6fc0de86270e3e 0x153402088450bf6 0x191417d87fa94b7)) (q (w 0x292421c84990186 0x1e7c1b187670e5e 0x310c02088450bf6 0x2f6442d8a5b0a9a) (w 0xdec173885f083e 0x6844fb437b97b2 0x2a8454b88210ff6 0x11fc429884d070e)))) (q (q (q (w 0x184c430885708fa 0x6ec1bd86250baa 0x1044228859037a 0xb9c42f8bd9083e) (w 0x27a167c2cf0fa6 0x215c42a884d0be2 0x15342b4856f0ae6 0x189402088450bf6)) (q (w 0x27e42388430c2e 0x216a1bdc4bb0c89 0xb3c42488610cce 0x143c04fcbd9013e) (w 0x133c1c38a42859f 0x218442b884d0fa6 0x184c2398477108e 0x21140dd86250c2e))) (q (q (w 0x214c04f884f0082 0x177c22342cf859e 0x1fec25f8c070a1f 0xa6604f82988be3) (w 0xb542c4835d0be1 0x2d5c28f80a9016a 0x1a4c3b1827b04ee 0x17e458987730eda)) (q (w 0x15a4426885510ae 0x6f40dd85730ade 0x10442281bf0372 0xb9c42f809f109e) (w 0x1f4c42182cf0a9a 0xacc5f241b98532 0x10241c38b130ee2 0x215442d885710a6))))) (q (q (q (q (w 0x15bc2b4846f109a 0x1f4c0dc88430ae6 0x27c42781bb0532 0x1c7a04fc2cf0a9a) (w 0x27c5b241b98c56 0x6ee30d8adc813f 0x218204fc09f10c1 0x30ec42e41bd83f6)) (q (w 0x27c30688570c06 0x17f4301885d0c4a 0x117c428409f813e 0x15cc50541bf813e) (w 0x213c2fd854d0ade 0x7ee0208845037e 0xa6604f8c1f10a1 0x27e04f846b10a1))) (q (q (w 0xd8c21c85c50379 0x213442b876b0e5e 0x15a43b0876710aa 0x210c0fd856f0ae6) (w 0x153404f87d3017a 0x6fc42785fb10b6 0x2d9414c8041108a 0x23843ee404190c2)) (q (w 0x6f61a98716813f 0x142a0dfc3530791 0xd4c38041fb86a6 0xace611809e8533) (w 0x14fa167c55116dd 0x180c61642e78c26 0xcbe30e832e86a7 0x2d4a1e4c0af0d11)))) (q (q (q (w 0x1844185450b8a9e 0x14fe3088bac8617 0x1e422f8c2ad17f9 0x17ec5004689800a) (w 0x16fe2df8ae28e03 0x2e5a38bc6031741 0x2a0404f4791848e 0x1f4e3068aa68f3f)) (q (w 0x30223eec6111879 0x1403547fb8c22 0x1c071406980d2 0x175c2a4400781be) (w 0x181c285406b8a8a 0x38e2fb877a81bf 0x23d2285c0590d11 0x2daa2a2c87f00b2))) (q (q (w 0x2c5c245498392 0x12841da4005800a 0x2bb44ee46898936 0x36625f80d90602) (w 0x58a3bdcb5d0871 0x210e324882193f2 0x2f1c15d87010f11 0x2f1c15d8794908b)) (q (w 0x71413d47958bde 0x21260208bcc908f 0x2772426c5d50c49 0x1922427c62d096a) (w 0x262c3fd485187be 0x3ac22947fb8dda 0x214e3068387084e 0x17e413d8c0d0a3d)))))) (q (q (q (q (q (w 0x4744cb898290ab 0x216607a8ade90af 0x142442dc3870a6d 0xad407a811e90bb) (w 0x25d432b897690bf 0xd40f14861964e 0x265e33a897691c3 0x1134075838d141d)) (q (w 0x13824eec04117ae 0x114a36bc6d70e92 0x146a3a4c60d070e 0x17041b089f78b1a) (w 0x1a9406343618b9a 0xd4a063c0410cfe 0x280647e86a595e6 0x110401883e300e9))) (q (q (w 0x282e0f585748883 0xf1c4b48657169d 0x282c5318acd0786 0x1104223837706ea) (w 0x6c419f81ff040e 0xa2417982f100ba 0x179c23a80d3039a 0x25a21bac4770596)) (q (w 0xd244e4837790c2 0xddc4d1444185ea 0xddc12f844086ef 0xbd4165825d0226) (w 0x4ac0e6828905e2 0x174230847706ea 0x195c4cb405d81a6 0x135426889368227)))) (q (q (q (w 0x20bc267884086eb 0x19d44ba437586ea 0x19644bd41138226 0x11064b9837792f2) (w 0x19d44b244618226 0x157c486467592d2 0x25ea47cc8f9129e 0x11dc2304a0b8cb6)) (q (w 0x18144564a0f85ea 0x18444994a438c06 0x2e0a521ca431176 0xe5c23089d50966) (w 0x8142ba854b06ae 0xd0c1a582410252 0x11d41098a4b048e 0x17842ed8bf908ee))) (q (q (w 0x34c14282610bca 0x4a433a82148253 0xa1412f847700ba 0x34c50782890392) (w 0x251460289d480bb 0x17840e489470cae 0x34c5fc82850512 0x4a623b805d1286)) (q (w 0x11dc4a18657128d 0x4a402e82f5128a 0x4a632f894080bb 0x102c4864357928e) (w 0x3c3bb4397881e 0x103e3e2800d0012 0x3d407b80fb018d 0x3bc0c3812088c3))))) (q (q (q (q (w 0x1b6020806c88eb 0xa259c0410cfd 0x10434140038082 0x19fe0208b348ceb) (w 0x1a12181c0410605 0x10434546838082 0x1a2e02086dc8d0b 0x1b6236ec0410dbd)) (q (w 0x10435046d98082 0x836020820c8d43 0x2d7a36fc0410fbd 0x10407f47c58082) (w 0x2ae02080aa81ff 0x2d1218fc041063d 0x1045ce47df8082 0x273e02089ce941f))) (q (q (w 0x302a2e1c0410b85 0x15bc4a440418082 0x11dc48f4a5b8ad2 0x1b540f24a818fe2) (w 0x12542764aa78d0a 0x1a1436a81e2892b 0x256a276c0950076 0x2b562b4857315f6)) (q (w 0x14340f785650a85 0xa940f3821495bb 0x2b8e2ea85e10c5e 0x1db2578c2d1117d) (w 0x142442e836317a6 0x14245f44af38c1a 0x2cd63098960964f 0x2d1630880f510ad)))) (q (q (q (w 0x2502533ca67128d 0x299c5a9c6670cd2 0x24006875c96af 0xed25aec93f001e) (w 0xbdc56b4b5f8606 0x2d9632f87f095af 0x5860b0817102c5 0x27420b8c3dd10a1)) (q (w 0x9410043dd8c0a 0x17843204025840a 0x2dbe0bf8a7090a3 0x20ac404891311fe) (w 0x1fe25c1c8a9111a 0x25825c2c185031a 0x202a5cbc5ff0c02 0x150a5cec0bd016a))) (q (q (w 0x2e862f285db0ad6 0xd1a56dcadb0a35 0x11325d6c2290442 0x2ece2ff84db0706) (w 0xe1c1c485c3037d 0x3f633a80fc979b 0x1c625e9c0ef10ad 0x28a25ecc4cd098e)) (q (w 0x185c14f82a303ce 0x17ec16d8bfa9453 0x19dc33588d697d3 0x30161af8b5e97fb) (w 0x21ea474c61b11d1 0x184c3128c078ad2 0xab407a82929813 0x1142605c2550c22))))))) (q (q (q (q (q (q (w 0x20e430484df01de 0x302c45b832712e2 0x1cc439386f51316 0x26ec5264839860a) (w 0x29363c787890d26 0x307e2c085870c85 0x308e38c870b0721 0x25c261dc23103c9)) (q (w 0x162c21d4c3d8cbe 0x10ee2fd82e30956 0xdba61fc66512e1 0x25c21b7c5850b02) (w 0x1acc08f4c418cb2 0x31262e7885a9887 0x307a5aec66516b9 0x84e109896d159a))) (q (q (w 0x1ba4626c6b11871 0x315625b891c989f 0x130a62bcc3d12c9 0xf1c1de8c5988fa) (w 0xbec2c385810c82 0x25b462b8969183e 0x316c25b8b5c98b7 0x25c41e383c3077a)) (q (w 0x161c2c0864112ca 0xdbc2614c5b92da 0x155c4a6890b08f2 0xf1c1de854d0a9e) (w 0x11e423984c286df 0xea262ec3c7077a 0x24bc1c3899d1436 0x247426185fb08ca)))) (q (q (q (w 0x286e24c83c7077a 0x14450d846f16b9 0xef462e890b081a 0x205c05a83c70786) (w 0x226c62d875b06de 0x307c320821305f6 0x161c4b68c5712d2 0xf0c127840f0b02)) (q (w 0x25944b883bd078e 0x25c44b2865910f6 0xf0c60389588787 0x25642c2858305ce) (w 0x315c4b442e78786 0x3d422742e785ce 0xa542e8853e8787 0x149c01785248b07))) (q (q (w 0x149662a893e805f 0x286e24f84a90e31 0x2852063c683018e 0x40c14f4c078ad2) (w 0x9ce139843498ab 0xb9c468866712c9 0x16cc42e42e792e2 0x176c1414c5794ca)) (q (w 0x26240c8852498b7 0x1f4c35586e1023a 0x24bc1c3859f01ea 0x2d4485836f12e2) (w 0x205c62e89590c2a 0x226c50a862505aa 0x84c60f864105f6 0x16044b2858712da))))) (q (q (q (q (w 0x11f461f893e86df 0x31041b7452592ca 0xdbe4b285250fde 0x2346468866712e1) (w 0x22da1b7c96506de 0x22da1b7c36f05a2 0x226c31282ad0c2e 0x2ca21b7c36f0426)) (q (w 0xdba45bc363070e 0x259429287ef1882 0x1b521b7c96511a2 0x1fba292ca6d0d0a) (w 0x30c05a891d08ee 0xef423b8c58987f 0x3d42924c59878e 0x48c08e8049009e))) (q (q (w 0x262c3b586b110a6 0x94c13c86e10dd2 0x24bc2f4860d070e 0x644261845f087e) (w 0xf1c1de858709e2 0xdbc2a688ed0b0a 0x31744858817187e 0x14242fc8c590fde)) (q (w 0x2cda1decc0912b2 0x24bc1a4841f1072 0x11bc2328505123a 0xb5417383bd127e) (w 0xbd444d88170932 0x31643f78c5d1216 0x16043208c1f05f6 0x70413a42e78b0e)))) (q (q (q (w 0x25342b7887a877b 0x2592173c36f05ce 0x188c1b743c78cca 0x19644b242e785ce) (w 0xb9e173896d12e2 0x2bca1e3c3c712e1 0x24bc48e859f083e 0x226c23584b712e2)) (q (w 0x161c4b682130c82 0x2564173854d0b02 0x15bc4a689651812 0x24fc1b785731216) (w 0x10fe4b28c41078e 0x247405a860d116d 0x12dc40b85f9125e 0x190417d889b08ca))) (q (q (w 0x161c4b68213183e 0x2564173854d0b02 0x242c2b7894d1812 0xf1c49f836f0ae6) (w 0x2594620843f0fde 0x84e4b288d110f6 0xf0a173c2d504f1 0x10c102436f899e)) (q (w 0xd8c38043c383ba 0x1c9420843c7817a 0x112c07a8a6c8823 0xb3e2848601059e) (w 0x211221fc4db0769 0x3cc1814581817a 0x30f44b4458581d6 0x160a109c9650426)))))) (q (q (q (q (q (w 0x160e07a8037006a 0x161e283841b0909 0x1b42099c2c30265 0xc9c1a442c38d42) (w 0x180636881e48bd3 0x7fa311c4bb17fd 0xd8c59f47258382 0x205e1b189b88fdf)) (q (w 0x180c0c380ef1889 0xc0c1c78452830f 0x65402948398b0a 0x1b6c3a284ac832b) (w 0x12343a384ac8db7 0x262c229844d0b0a 0x10e41e8834d0f0e 0x1e244dd841f086e))) (q (q (w 0x21ee1d984ac908b 0x3720ebc2f503ad 0x226e5b18b6b0056 0x21143a083ef0d45) (w 0x10e41e8848d095a 0x1e244dd841f086e 0x31142c28688908b 0x10dc30184f5099a)) (q (w 0x1e244dd841f0bda 0xbd45a148b786a6 0x614099869e91a3 0x14c5a3825b031a) (w 0xed435c86970606 0xf441b1836b0b06 0x10e44ca885f091a 0x14fc1f785ed086e)))) (q (q (q (w 0x180c07a8983083e 0x6bc25d884291db 0x247617a834a9217 0x20fa497c5d50a8d) (w 0x20c249fc8bd1646 0x258a4a6c19d035e 0xe7438249598cbe 0x114c08f83ef0032)) (q (w 0x13d400c8122873b 0x10dc3c786b3116e 0x1e244dd841f0872 0xe7245bc5ed06a6) (w 0x10e41e88983091a 0x1bda1cec41f086e 0x9d2106c2e5041a 0xbec48542e58296))) (q (q (w 0x106c00480728def 0x165431684850826 0x191428381630456 0x6bc25d862305f6) (w 0x293c154422b8426 0x19141a385d513c2 0xdc0ca441b8426 0x142461a8844832b)) (q (w 0xc0c1c8818d04b2 0x47c622803700a6 0x1a5c2c2870b08a6 0x180c26d83b50e32) (w 0x1e1c4c5878f0d66 0xdac246843707a2 0x107c05e843906c6 0x17b41a987891376))))) (q (q (q (q (w 0xe4632f88d280a7 0x12361b2838316bd 0x852385c2130f15 0x84c1518321064a) (w 0x127c2548b5e8f17 0x15f434a40c18182 0x30cc457490b8afe 0x24724b2cb630fb2)) (q (w 0x18ac34a49698366 0xd8c1af848d179a 0x106a4b6c0b3083e 0x195c46b441b895e) (w 0x2d8c3ec44af8cc6 0xe0c1b649718fae 0x1d043a286a30e0e 0x6f2256c3d1095a))) (q (q (w 0x6f61c183870e2a 0x1c14381838d03f5 0x18d434a81bd06da 0x25020dec3d1095a) (w 0x24343f881fb88f6 0x200417d88a48d47 0xebe1d7887a8e07 0x10dc21c83d11091)) (q (w 0x228c5b188be8e0f 0xef4295471592fa 0x24f425d8814877b 0xd7c1c4848c8a57) (w 0x1d063168b4e891b 0x1a7a3a2c1a30ff1 0x2dac449469f81ee 0x20564a288af1192)))) (q (q (q (w 0x1a52058c0b10181 0x3dc35440c18ca6 0x30612d80c10ca7 0x1fdc4a38c3311b1) (w 0x84c10a425b9146 0x1aa610989a2842b 0x291a38ec2130e39 0x84c177487b8426)) (q (w 0x268e1098a6285df 0x2b8217bc21305ed 0x84c4f149b98426 0x291e1098aea93c7) (w 0x2c72531c2131629 0x84c1764ae18426 0x26109800885db 0x2bda575c2131665))) (q (q (w 0x84c4f04af38426 0x936109824c93c3 0x3a006c2130019 0x84c597400f8426) (w 0x2c561098c2095ef 0x28a24e4c2131391 0x84c56b4a298426 0x29661098a5895af)) (q (w 0x3f2109c21315c5 0x1f4204ac09f012a 0x3f64d887e7034e 0x26c60d481b3101d) (w 0x224a571c0090ebd 0x10e24b2c94512ca 0x104c5a740b18162 0x19ac4bb4b1d882e)))))))) (q (q (q (q (q (q (q (w 0x262599c97d165f 0xaec45b4099825a 0x2f457c8bc6979b 0x17b444387db15f3) (w 0x228c57c87f697ff 0x91c17b4c098bda 0x95415787dc983f 0xfbc1f583a48fbb)) (q (w 0x30863ee85c287d7 0x1fe2619c9ab0e91 0x1fe64a6880f034e 0x2dc5fc82f3103d) (w 0x30d605487f712aa 0x2b8e007800d15c5 0x2a444986f70ffd 0x30fe4e48340987b))) (q (q (w 0x1bdc40f4c418d52 0x31663fb80a9016e 0x300e4208b4b1805 0x6bc4278b1d0a0d) (w 0x1bc1ec484f8976 0x19ec1b4858d080e 0x24c34187a90e32 0x244c427889b103e)) (q (w 0x114c01b804b00a2 0x13640778185151a 0x2bdc3e68c0309ba 0x1e241a982b5117e) (w 0x1c9c39689bb1316 0x265c4a38c59086e 0x1fdc47d8c0905ea 0x17b420f842d0a22)))) (q (q (q (w 0x218431884c50c06 0xad43c483528127 0x2dac21b88bf1376 0x255460481cf186a) (w 0x107c5d380930fee 0x24e43086030bda 0x1c6a1ecc2eb1391 0xd22203c009001e)) (q (w 0xb344e4458d9392 0x12ec504834502ba 0x96c061881f05f6 0x251c0d981150152) (w 0x4bc3178c5284b7 0x91c55889c913c2 0x2722166c2f5123a 0x19ee1a583450642))) (q (q (w 0xbac57089c91659 0x22fc3d4c67b0e37 0x1e2416688a313a2 0x6cc12d84371376) (w 0x24c4418997128e 0x218430185ed083e 0x2f43ec409391b2 0x107c610484f910a)) (q (w 0x2a3601d8a6c93a3 0x2c76181803708a5 0x66405685850242 0x2cb6301841f057a) (w 0x2b40778b1d08e9 0x2b6301841f057a 0x224a23ac565185d 0xbb258ec7e7017a))))) (q (q (q (q (w 0x2bb45024c09845a 0x24a617c3011843 0xe242294093964a 0x314e284851e986b) (w 0x22720f4c1e90405 0x1f5a62ec7f1017a 0x317e3ff87cf0186 0x318644a80bd0fd1)) (q (w 0x203a61ac0fb1869 0x21720cdc19b0e8a 0x160c05547458e52 0x2cb2055c0bb0242) (w 0x13cc04941218176 0x2cb615e88b68b07 0x107c29f82b50d49 0x61e15e81868d4b))) (q (q (w 0x13d425080ab116d 0xfbc07a84890c06 0x1e3c35986f50d4a 0xad41a987871316) (w 0x4860908b2c8157 0x1b5c0c380bb0159 0x24c24485ed076a 0x2ee08289d8815b)) (q (w 0x1a0c32981330d3d 0x274413d8439003e 0x107c15787dd04aa 0x1bd43c686030bda) (w 0x1e244dd878f0d26 0x3d41ce41058d72 0x4ce30185ed11da 0xcde091833704e9)))) (q (q (q (w 0x1cfa27ac0ef1871 0x220441f88d713b6 0x1d3c2e184388d3f 0x122436b84e107a2) (w 0x1d1c08287428d4b 0x12242f686a5075e 0x1e244dd841f0fba 0xebe0d38826820b)) (q (w 0xaec077817f1889 0x73c52b46b98c06 0x1d1e31888608e87 0xcae196832b0429) (w 0x7744aa829f00ee 0x23a44b0853d134a 0x1374229884101ca 0x1de12e83ef07e2))) (q (q (w 0x276c40f8a270e99 0xbd45988375094a 0x26c44d432d84ba 0x27541668213035e) (w 0x1c542a4832d128e 0x25f424c842d1146 0x19ea196c8bf11b2 0x17a23a7c1af05f6)) (q (w 0x300c0d383d987b2 0x1d3c40f86b91082 0xcb405e8bcd128e 0x24c2f6844911b2) (w 0x1d1c4be88fb1106 0x1a22196c7f7117e 0x1e3c35984cd0242 0xaf41a987871316)))))) (q (q (q (q (q (w 0x1b6c1e884388243 0x5144f880770152 0x122430185ed083e 0x25f447d88830126) (w 0x30243a140778e8e 0xb3c29e895503c6 0x23a433a89610da2 0x39407980eb0032)) (q (w 0x311409183ef07e2 0x2dc0c780ad0872 0x97403b881f0952 0x220c30185ed083e) (w 0x1acc45f874712fa 0x262c3c489bb0f1e 0xaf41a987870ed6 0x23ec3fb832d0242))) (q (q (w 0x7c19b40778126 0x1d1c30188450032 0x4843c786930d66 0x2f421c809311f6) (w 0xd4c3c489bb083e 0x1c20f1c5ed057a 0x53419c8219010a 0x1ad41548135060a)) (q (w 0x1a0c30d81ef0d36 0x9d429b801912c2 0x94c2e782570246 0x78c5f4818f05b6) (w 0x114c07280f301d6 0xf4405683ef07e2 0x228c05e81870872 0x262c3b5812100ee)))) (q (q (q (w 0x1acc34986c11376 0x1e3c3c487870dfe 0x1fdc19682bd06a6 0x122430185ed083e) (w 0x22fc47d88830126 0xbec09b8c3e80ef 0x684081881f02ee 0x13441ba84a51696)) (q (w 0x21645f84c50892 0x2144a381b30f51 0x10e2042c8bf11b2 0x2c9404240ad8e52) (w 0x1dc3a3897d1106 0x287421c40778126 0x10b41158c58810b 0x1fdc05b881f0152))) (q (q (w 0x48433b88d88243 0x26ec4c5813312ee 0x1e1c3c686f50d66 0x251c1a9878f0f12) (w 0x11243fb80ab056a 0x23ec04984c50c3e 0x2ae03b874712fa 0x2ac0d98a1111b1)) (q (w 0x2362090c583128e 0x28440a6c947059a 0x160c3a3897d1106 0xb9c1a241778242) (w 0xc2c18288d904b6 0x10720c3c2551336 0x291c324847b07b6 0x9e446c82d50a0e))))) (q (q (q (q (w 0x1a940618be907ce 0x26ec0c38841020a 0x1e3c3c486f50d26 0xf7415787dd04aa) (w 0x251c09081771146 0x25f403b80ab0b06 0x126444188fb0e8e 0x17b420f84c50126)) (q (w 0x24e2f68af880ef 0x280204ac0c50129 0x42055c0f5056a 0x46004800f001a) (w 0x41644982d31271 0x1fc2090caa90fb1 0x2eaa0bbc819016e 0x9943af41878b62))) (q (q (w 0xe0c24680b083c7 0x2c624f85ed083e 0xd0a04cc2590131 0x70c13b421985f2) (w 0x96601f81fe84af 0x9ec31a85150d29 0x7c0de42778f2a 0x180c3ca827b04ee)) (q (w 0x92c10c41bd869e 0x9de00684068433 0x251a154c3210429 0x84c4ea42bd932e) (w 0x226c21b809b0932 0x1c542a4874f0152 0x1cd44dd874712fa 0x17b420f842d1306)))) (q (q (q (w 0x1fdc05588bf0c06 0x2d52167c8a31106 0x79c4d1828303ee 0x3bc4208b23034e) (w 0x228c12e82cf01ca 0x220c3fb80ab117e 0x7e40fb8528859f 0xa8c1a089550bae)) (q (w 0x277412982f706d6 0x2adc24e81bd103e 0x1e3c34984f111f6 0x1e1c4c5844d01e6) (w 0x10e41e8835d1696 0x2f45e387891376 0x107c30180930bda 0x7bc4b081e7034e))) (q (q (w 0x39407788411646 0xaf416782bb1402 0x1dc3fb80ab117e 0x2b8460141bd9106) (w 0x2c8c0f381bd12fa 0x280407280ef1082 0x22fc15e82cf0576 0x220c03b87f70156)) (q (w 0x129440f41bd91b2 0x6cc0a6886083ef 0x6f445182bd09e2 0x25f20a6c8d91106) (w 0x22fc33d8b2f0e36 0x23644418a01055e 0x19ec5888ae0859f 0x85c1b1899285a7))))))) (q (q (q (q (q (q (w 0x26fc13c8439003e 0x1e3c3c486931376 0x9541ee87dd01ee 0x96c16988bf055e) (w 0x3944e18b2f12fa 0xaf427881b3059e 0x107c46c81bd029a 0x23ec44180770bda)) (q (w 0x2dc4f8881e80ef 0x2c9403b414d8152 0x6f612e88e880ef 0x15ac47485e50f01) (w 0xaf65d2807684b7 0xb3e3ed89710fe9 0x1da173c5890a39 0x4dc620430b8cc2))) (q (q (w 0x4ce15a8132826f 0x1da196c13702b9 0x93c03943378cae 0xcb40ad834107c6) (w 0x2b6209bc1370d52 0x4de09b88310dee 0x73409b8afd1039 0x1fe45fc82890392)) (q (w 0x3f457e413796c2 0x2a409b80b70fea 0x75c6108802826f 0x23243ed88d7016e) (w 0x22ba09bc0a9026e 0xad4622415b875e 0x2d8c0adc15b01ea 0x180c0be80fd1342)))) (q (q (q (w 0x1f9c16687f4865b 0x22bc5b189448673 0x1e2c083869e8683 0x2bf441f88bd04ba) (w 0xa2435381c9039a 0x41c445869e875f 0x22f40f3825d127e 0xebc17a8acd107e)) (q (w 0x26ec4c58132820f 0x1e1c3c686f50d66 0xebe1a9878f0f12 0xf8e14582b502ae) (w 0x17b41968339020e 0xcb65a0878a820f 0x152444d87430136 0xbd44a6842d04ba))) (q (q (w 0x5f407e89a102b6 0x271a0adc6030bda 0x7343ae89c9013a 0xc9c12e891d05ea) (w 0x22bc4a2881513b6 0xb3445e409d9062 0xfc61668860839b 0x276083815b013a)) (q (w 0x137c19b8449026e 0xf8c15e830b00ee 0x4dc083815b0672 0xaf418584df066e) (w 0xeba083c44900ee 0xe4403b4137856a 0x1dc083839082b7 0x317c1158c3c820f))))) (q (q (q (q (w 0x1f5c449842d0152 0xebe1ec867a8673 0x69c19c8137110a 0x221c3eb88a1104a) (w 0x112408388891126 0x131418582bd0c3e 0x41e19b807709be 0x4de40e8b631001)) (q (w 0x4dc0d7867b0399 0xb3c1a080b716c2 0x2ac5b241378152 0x1dc19b8137039b) (w 0x4de15e81070616 0xcdc15e830b0139 0x2bb44ea409d826e 0x1264430834185ea))) (q (q (w 0x17b416780ef17ce 0x12642c48a98859f 0x2754321850907b3 0x1fa40de82130fd6) (w 0x226c3a181c10136 0xbd43a78b6b0a92 0x10b43f387f50fb2 0x8544e48b7a8427)) (q (w 0xbd42a489d50c5e 0x197c24c88b910c2 0xb3c10980ef17ce 0x1dc2f6841f013a) (w 0x4dc19b830b057a 0x41c03b81cd020e 0xeba04ec0770722 0x197c44e4107834e)))) (q (q (q (w 0x27603b809d026f 0x4bc2b889c9040d 0x92c35441cd839e 0xb3e402834b0427) (w 0xbe417589c914c5 0x4a21f1c2cf075f 0xaa2203c1b30cc2 0x152405d82a9864a)) (q (w 0x27420380768177 0xc2c0948076813b 0xaf404e83f10617 0x26ec577409d82b6) (w 0x27409b415b8e6a 0x541d3409d80ee 0x301215ec3650872 0x11ec45443f186ca))) (q (q (w 0x26ec15e4407915e 0xaf63c687130f12 0x6e2082c105115d 0xfec56e41b9837e) (w 0x272244c61b14fa 0x257a04ec0770cc6 0x12ba246c8cd020e 0x2c8c62a85e1162a)) (q (w 0x8ec24681ef11d2 0x40c32b86630346 0x14f401c8094893b 0x26ec3b587d30872) (w 0xffc1d2870f0e1a 0x68c24e8507070e 0x197c326883b1282 0x180c2f6841f022a)))))) (q (q (q (q (q (w 0x137c26784c5013a 0x1fc201cc49900ee 0x2f1c3f84095817a 0x25421c89bb0f12) (w 0x180c2f6841f0cbe 0x229224ec077013a 0xf8c45e44af87c6 0x68c3318657114a)) (q (w 0x127401c8827115e 0xe603b84df099e 0x7bc24ecb2311a5 0x160e1c3848d0a6f) (w 0x14de081865f0a6d 0x123429e81dd0939 0x250408185830a6e 0x137c26786031076))) (q (q (w 0x40e326865f0cae 0x1f9c3e881070fe9 0x133c135810317fe 0x1c9c3b5809309be) (w 0x195c04e83530572 0xe421989bb0f12 0x1dc30185ed083e 0x22f40d183e28207)) (q (w 0x209c45787d9114a 0xd4c15c86570206 0x24c21989bb0f12 0x180c2f6841f0072) (w 0x1dc26f84cf013a 0x30c0cd812a8073 0x11ec48641038152 0x1dc267865f1282)))) (q (q (q (w 0x41c3ed40398072 0xae63e8812b8fea 0x10e44dd8789178e 0xcdc331865f012a) (w 0x27430185ed083e 0xd4e01c807709be 0x1f9c21c89f5178d 0xd4c13585ed163a)) (q (w 0x274301841f0072 0x22e201cc077099e 0x1dc01c83538cbe 0x198c03b4039974e) (w 0x25d408388d2893b 0x1dc19b849d0cbe 0x137c32f883a8a6f 0x243229bc53700ee))) (q (q (w 0x14dc09445838cbe 0x12ba29bc077099e 0xcdc45e86630346 0x133c29b8827115e) (w 0x2e20d1c07709be 0x161400c801f05ca 0x17b415d8053073a 0x10c4267809d0c06)) (q (w 0x136c26b83d1076a 0x1a4c359834d00ee 0x262c3c489bb0f1e 0x2743018bc70f0e) (w 0x14c15c87e680a7 0x133c1e886db093a 0x1dc26d84d709be 0xcdc0d18039069a))))) (q (q (q (w 0x1f9c331812a8173 0x1dc26f87d1099e 0x180c04e80b90126 0x2e619b81a3083e) (w 0x14c1e886570db5 0x68c05c87d90126 0x133c04e8603083e 0xd3403b84db09ae)) (q (w 0x2b841a240398072 0xe601c8ba680a7 0x24e32f866311a5 0x1da05cc6611281) (w 0x1d3c3ed412b86a6 0x9ac05e8c5f0fea 0x19ec38d88608347 0xae603b80930366))) (q (w 0x25d4172c1071075 0x127646987f101de 0x12be01281db0401 0x127450082bb0fe1) (w 0x1dc15c86630cbe 0xc2c19b8039013a 0x1b4c38c40398256 0x257))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(2,8154415732221512163463),(3,954862087519273109),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(16,515044718053547161499015979150),(18,1044931881915957381),(23,71335183677961894102401192),(28,51081580468222661287911478),(29,108203214755541699262603271),(32,32040223829836485148057604),(41,1139516821348925600),(43,8560081976655523029127),(46,8265100717857529208985),(51,1376313),(52,900812294652559497),(53,1071984270166769830),(54,3166850113202627131669033295454382120826470417),(59,4649124500410815144021),(66,2353017031244464421442125558218772),(68,20273120547284908965784668117808857113),(69,37222603058978762911321896711393214600),(73,12885942393),(74,684608721716158485),(76,1072080858955935917306779172883),(78,4464589504578656575540),(79,548888),(85,36573843389496063554936857),(86,13245284709214980702228),(88,3791291398029953091947922503852494398293164038),(92,123153826127984),(93,76471679358095996140855431),(96,4605525854735443687072302089335079348677828627),(99,144295177574126863061208438789530416365572),(104,824258248953766021),(108,139102516584605),(111,13208440776058035019846),(113,31133566489239492302766102),(115,84627943571735746252578835),(126,869283245211238424),(127,212945636025492529259076435972),(129,378854991757508693059210297365),(130,67706081564503874487107636),(131,9335065917328345866399),(133,9076667379610442653865),(137,16912425057),(144,6715317487940734992405),(148,123153826127968),(149,10884056434532395089986),(151,1031430430090764457),(153,39190326541199315507580780537013566795643286134804),(155,98964570316852),(156,75564874335441879278280851),(161,981886983952621719),(163,160630060596891669320068071977207424327702),(166,76471310414177080487125013),(171,1491011),(173,849303338444652480900824186948),(176,67405731857672160349945996),(184,139101979844796),(187,702645112270397461),(192,5801001907481576369783034735730710),(195,107598678099294884866072612),(202,653654104027164259058037366788),(205,725163659088871452),(209,4563995297958728541978322287370261),(213,139102986403949),(220,69294284817879467326913182124965773362),(221,8781695141208258961583),(222,1040432131384615062),(223,224307217989731),(227,1315106069726666756),(230,8449514115399096279176),(235,1139514621720789020),(236,8412562074958963245224),(241,6752319077325906935860),(242,1324114368627269638),(244,8560077473055761301639),(251,702630817612669013),(253,110511187165280),(262,307041168638452088749129302044),(265,869299743322611871),(266,12483674284),(268,1139516821348917417),(270,9335097462319832506541),(273,99517749108884),(277,344406966037087996774185218892144567320724),(285,8191178623676855869590),(294,106115355779217),(299,762606126775075623240781414445),(300,6494015113553259978887),(301,8523301094442847772822),(308,100067639189659),(313,102762089250996398223433765),(314,11363464596172608667668),(315,119860593524904),(319,136905774579798),(320,84626873538978432130621448),(327,11437260579666835849238),(328,1067469673342738564),(331,6715326459403781218327),(332,216060880781411),(335,104465886920854),(339,1121500773102297238),(340,106115691372716),(345,186922681524277),(350,933441852307251169904795631621),(353,1328620168083259436),(354,1270082716897075218),(357,959366238378991749),(358,9335065917328211648672),(359,7121289982101303845017),(360,16712007863),(361,9334921796641772273814),(370,76472859994753809337155614),(371,107603142224867673034735652),(374,139100905971886),(375,139100905914525),(379,106115557081245),(382,7221379653189542463486212480466964),(385,1842008532686258180),(399,311992928795602618697247981598),(405,105015642783903),(406,5132014188719394347099830604890262),(407,968374537145360519),(412,344406965895083886101792406486083472621589),(416,1139531664957284500),(425,100064081944630),(426,108311694327940),(427,15033376864),(428,116008275722372),(429,124804368744580),(432,107598567378292547061915721),(438,11953940561512800755716),(439,103367843486942513972305945),(442,117658348167263),(443,138555109081201),(444,1026937276964864197),(445,1139548159779242141),(446,1026932878649892996),(447,1026937276964839556),(456,105561640083520),(459,109957673000977),(460,1035941177416278150),(462,255945842735248666623579901933974877940053347114598420),(470,69823140833611887920095368),(471,9335065917328748519583),(474,15053020595190753755202),(476,112709740839044),(478,51180409871725902642736388696281882644),(479,113809252466820),(481,1044931881914916873),(482,120406322233476),(483,1032472521277227706945060118553),(484,124824616379946375282081811),(492,39382862074884064666140883026037735444),(494,13872496542763148828725),(496,9335097462319832539309),(497,76472859994746112152166553),(500,108203214755541699263078479),(501,12101532538946816909380),(502,9076653868811560542377),(504,2150158272886700121074969509773318),(505,128452427041132916653998094),(509,16040648878),(515,819739251263995958),(519,981897982155816976),(520,2271892347914856037619194541916176),(525,626464157919780223451028258966),(538,1531274456545656852),(541,20771479603946580317128939724305834004),(542,1072132547803592818863674662937),(543,1010197459362780703868869771330),(544,16913465464),(551,1540282755446259734),(554,29319661174406345270697992),(560,215421516141055859897210675204),(570,1040457421158686884),(576,5030592243528567645568295047970964),(580,1040457420286312617),(581,12986944727088527310875),(582,569520426900897776078892613696),(584,3449173),(585,126941712488478997090025498),(586,1008928926910234782),(598,1382790498649770401601173323471359296974061572),(599,70126110063690805182537894),(601,1751936540138848260),(612,119688342092277903713206338),(630,3991994021096221501338927721835645101815275524),(634,84628017358723585962909721),(639,9335178524913900683425),(641,15200585535083281694728),(645,8523422693281852891271),(647,1130524467044843668),(658,487303957653347351237809703419572113162244),(661,1139532208941039644),(671,12617964804669589348377),(674,9150490364358582894712),(676,9334921796642577686697),(704,299617156656046268773577433113),(705,109959686594632),(706,15089828501747556081668),(707,5030594721826793206153853552230545),(710,869299194170777760),(712,107599010100150317097787465),(713,307042983687519092713074475052),(717,130307430383788),(718,138554371571884),(726,16040902862),(727,16040706225),(733,11437508280944943357974),(735,309517654471344368206515503124),(737,15089819494550180372486),(745,129359564235807841105625138),(753,70126147096801536703266948),(760,84628017489329076144701465),(768,1765467132109578246),(785,1139540463197888669),(809,93696104843582412694151187),(822,16912425025),(826,1769950938648330244),(829,869298094457823392),(831,262468981064678267941168398340),(832,138546988941409),(833,1787965337157812228),(834,1823994134176776196),(835,8456740961),(836,123314344747336099095494722),(837,1819512527466643500),(838,9924825742699498405954),(839,107598678076773038304157764),(840,36572293687334791498874900),(841,3547445),(843,3350793),(848,1769972931565568044),(849,61579094196248),(851,135802303979668),(852,106115691282591),(856,3514649),(857,3547417),(860,2454458795566247611678402633998356),(862,3416349),(864,3547421),(866,1108016912255041711),(867,3547423),(869,3252517),(871,3350821),(873,3252519),(875,2555846082366163931527589801771038),(876,1783483730447679532),(877,2515281263158786803703400460992540),(878,1842030525603495980),(879,8052963399303364416785811996065796),(881,2531609),(882,3449141),(885,1026930671908069381),(886,3383607),(890,3547447),(891,9335079445720085012628),(893,869298093987987519),(894,881448370657337264749968695332),(896,126033652947595385855451156),(897,9334903781686459678748),(898,2150183033198643116711202311913476),(899,462803294846866626547828058846120799944708),(901,9335183005420965167254),(904,3481929),(905,3514697),(906,7121109814474292248628),(907,36573474445607390108893204),(908,14610298737421724516418),(910,1040435979809554582),(911,126035018231867610875183154),(912,130568490055422470280331314),(913,954843394345042004),(914,792726454290939941),(917,19275672131039408277628379748389519372),(919,3514709),(921,1107986125795221654),(923,136904298528854),(925,2109625640725028670359478737354774),(927,1134987379439861884),(928,1139548708260118654),(929,1031427681043259561),(930,844310774163060106250831978569),(932,12618036865013211799574),(934,80273342496894),(935,9335065917328345866397),(938,80273342496880),(940,963850593599782998),(941,981897982155882520),(945,3416421),(946,3481957),(949,3383655),(951,3481959),(954,103366375415956),(955,657604719426961424),(956,3481969),(957,567647482688692376538747111976438147227685),(958,2941271),(959,1117012568181407864),(960,8560329705973257527465),(961,103669742742809814099181590),(962,1139548159980830924),(965,9076667379610442629270),(968,8560158541147924627616),(969,93696437038111870624899103),(970,299617156655933670535884644372),(971,103065538357668497993728060),(972,2353026940507877405000005461770260),(974,3383679),(975,35061985017088740197318676),(977,2576168112700718162342352488218646),(980,1139516820879122592),(987,8486403092793753395252),(994,56494542842846765292210624021519187972),(1001,124825649627337670324174870),(1006,113945723002602888676941831),(1007,14647012062339038109700),(1015,1032498818955718821412696924233),(1020,869283245211238428),(1021,124825059254940277282226198),(1023,810733700538114069),(1027,122407650373614628820762655),(1034,67705896988974545163960372),(1035,881448370657337257603008897060),(1040,71637267518359673010102420),(1052,67963718160773255194799747774682382340),(1057,76472970796818189708927124),(1059,762606126775057607192802918405),(1060,247610980104290664207699984388),(1061,1035926878865449012),(1062,16846364904),(1063,6715425574331791884309),(1064,139104060407987),(1065,12618036865012607426579),(1066,2109620692288900960889202582781972),(1067,2393557092255555536847344857432084),(1068,2353014557480190524965911041089556),(1069,886400735498763035597200875593),(1070,886400735498763035597402202185),(1071,84629271876933285769805832),(1072,2064505),(1077,1026930674659663941),(1085,106114684543133),(1101,626461740068109465145184551058),(1107,12580931673594418855944),(1128,9335079442971306139816),(1134,103669669163025493486485572),(1135,13909097250749998596104),(1136,1324087980348203017),(1137,1026919679208005684),(1139,125352782274665),(1140,1040432131183288470),(1144,1026920778719633462),(1146,1116972980930379896),(1148,125357748330601),(1150,12618117933655130808342),(1157,15237542093418975084594),(1166,1139516820744962208),(1175,9261310487124506099878),(1190,869283249305419806),(1196,8523817067),(1202,554655473731441513964490883096),(1204,9335065917328211706009),(1206,2531777676972782361470447016266904513563188129192325849094),(1215,12618036868861838114889),(1216,846776247090651269),(1217,12618104422856248696854),(1218,9150431835156351197269),(1219,12618009843414641926169),(1220,11363577188362450542617),(1221,3383639),(1222,12654934849062871531528),(1223,2393477854722759352341153754300436),(1224,292179541232660548004851425302),(1225,30225580658762184805892100),(1226,84628017358724685541613588),(1227,8456708193),(1228,1540282755446104086),(1229,93694961032856553415680031),(1230,12544308438262644121620),(1231,12617964806318856790047),(1233,106115557138606),(1234,108203214782563847118823494),(1235,65977140707352),(1236,1121479876542005272),(1237,2810197),(1238,9150310206077084893214),(1239,2531613),(1240,869283249036984348),(1241,12654988898856275050516),(1242,36573474423088291454156820),(1243,2548021),(1244,869295345208918173),(1245,3416405),(1246,1049444274347475008),(1247,11363739315200122454036),(1248,19275672069133640936976286897315938316),(1249,84121096028232),(1250,711652860207104030),(1252,106115355779241),(1253,1031427680909017257),(1254,689132664120836148),(1255,2576128490155799620174094440783916),(1256,8296438971256370539775313614118933),(1257,103366241001619),(1258,1139548159443738805),(1259,3088693),(1263,16643973207),(1264,1139531664621707438),(1265,105015844151461),(1266,3416373),(1267,84931318742799567664070676),(1268,2793781),(1269,2924885),(1270,2353017036080758018233946767392788),(1271,1026904286045216792),(1273,855784546259771542),(1275,881448370989392170525762625604),(1276,15906668685),(1277,1139534415481462938),(1278,136347965653057),(1279,16643981377),(1280,36573843389496063554945046),(1281,1040442026653720711),(1282,1139548159779184797),(1283,139104798605500),(1284,1139516820409262233),(1285,136347831435361),(1286,93091568128783305247465492),(1287,28317776302989068642133190450579977017154502541316),(1289,100617461989524),(1290,16712007911),(1291,314471832406338143370275766292),(1292,12618144956902162448454),(1293,119687567270473414545522717),(1295,9335097462319832735908),(1296,93696104730989123407880230),(1297,3514711),(1298,1139516821348982960),(1300,9187334333253415149718),(1301,1139511323186667653),(1302,9335160511064878760114),(1303,12544222866021097578525),(1304,83571273113624),(1305,8412616123095850721344),(1306,12617996332616766767159),(1307,869299193499615293),(1308,138551350796352),(1309,1026920778988101686),(1310,1400671166997774358),(1311,93694961032856003525468185),(1312,103669742715787666243502102),(1313,136353804632183),(1314,8389525601),(1315,106115489849489),(1316,12544240884268099321929),(1317,106115489980583),(1318,933441851864529297840772775956),(1319,869298093920936096),(1320,8412616116498780954676),(1321,8412616117598292582454),(1322,126451958227045),(1323,103366375415972),(1324,1040433780048076967),(1325,1121524411662123108),(1326,11363577185613537116185),(1327,1031427681043259565),(1328,99136086640987943144570948),(1330,99136086627470547662479430),(1331,15033417793),(1332,2924873),(1333,103366375415941),(1334,7261830582517546880698291272990726),(1335,93090424309049696622772249),(1336,38386530966984125631946777),(1337,1139514621721182236),(1338,2109568691251538281200733216997384),(1339,900799097895395409),(1340,756683907134595081),(1341,9335097462319832473764),(1342,1040457421293019305),(1343,2793753),(1344,136896714539032),(1345,108203214796074095909396553),(1346,2810165),(1347,215427259092119380839597547540),(1348,215426352397754669868924583958),(1349,2352987320683521464206593913700372),(1350,7261830582517546880698291272990743),(1351,126451958227017),(1352,12138209819673881657352),(1353,990909030104334357),(1354,117659019255903),(1355,38386973832974677473402909),(1357,136899466346592),(1358,93998262389909286474366996),(1359,125356406153333),(1360,314463067140644518311135330335),(1361,7748766872050519959116362566647870),(1362,103367843513964111937658905),(1363,30830043577577798159613956),(1365,12544348967910376710169),(1366,76473782512126769952628914),(1367,7822122132367738052740),(1368,139100369068205),(1369,12654610563498200170504),(1370,99136086640974748803342353),(1371,12544348966810663952413),(1372,2352969988615760482746069625782280),(1373,1121523316177813670),(1374,963857191877664901),(1375,106115624181920),(1376,1139540463198052540),(1377,881516070503235676836121051156),(1378,9150553435095270719608),(1379,74357239909522245437104278),(1380,1116958684661604383),(1381,292188911588520833979833827348),(1383,12544240880419607183380),(1384,841868142865338988141386137620),(1385,314470925933311840535187865622),(1386,9187528005079620517959),(1387,1013416030843027613),(1389,2353026940507877404993407586697224),(1391,287233222348656069942127542292),(1392,139101174472878),(1393,981897982156111924),(1394,17282012679044234912215606724978196488),(1395,103065206253218178899132484),(1396,7221164273386064983183097988948036),(1397,9335079428127093751968),(1399,841875698208940199251429441604),(1400,136904767946806),(1401,869298094457749649),(1402,76473782476075430529114247),(1403,1139534413736370321),(1405,963880278937100359),(1406,1139516820744831124),(1407,124807187701924),(1408,136347965694072),(1409,16644022392),(1410,99136086640974748669059080),(1411,124806717800596),(1412,1076466426565746848),(1413,819742001116930071),(1414,1031423832416747653),(1415,108203214782563847118823462),(1416,869295345141809302),(1417,13208332683068834390054),(1419,954848893111279751),(1420,9076653868811560345735),(1421,4990002658265853808802149428289682),(1422,8264952076524132671509),(1423,614092617205122999913261350983),(1424,9076870068535266418886),(1425,869295344537821334),(1426,991297),(1427,2353017036685331608505703947599892),(1428,160632553102207862073846506903507935895572),(1429,9298185943824139460677),(1432,103366241173637),(1433,16912466041),(1434,136905774579814),(1435,102762421323924269040902169),(1436,29319587378422851043532822),(1437,227806659411186194648897060872),(1438,29319587378422851043532808),(1439,1032498818955718821412696924228),(1440,1139546510713127093),(1441,9335079442970970595496),(1442,232759024658426834214059188244),(1443,93696104730989123407650835),(1444,9076766464300138512543),(1445,869299739899117598),(1446,139102986404027),(1447,119860593524862),(1448,7221164292122016912313637610954820),(1449,15033425985),(1451,1835073),(1452,767558489956262898957153460249),(1453,107599010140684363347304516),(1454,8265123243004034801777),(1455,262470492037476332790507159556),(1457,1139516820879220884),(1458,83571407527960),(1459,2454463750953809414853244248834056),(1460,107598678076773038438522948),(1461,1139516820879220900),(1462,881448370657337264750505599044),(1463,38386530966984125564821529),(1464,1008928925903593630),(1465,99135754568056224505602065),(1466,74357461157846294518423702),(1467,13134604256868827963460),(1468,981902380337037398),(1470,106115489988671),(1471,2941239),(1472,15385107033861393260612),(1473,524947029663407545651055624217),(1474,711654505246302225),(1475,869298093987963025),(1476,9076798001593969074199),(1477,15348127970173423058976),(1478,126034796825896133218549828),(1479,119860593524848),(1480,16912228417),(1481,7895918079571503816727),(1482,16040730798),(1483,15436030071),(1484,13171497736768634634308),(1485,767558491468895913001336619015),(1486,954848886466486293),(1487,12544240884268098854917),(1488,8781690621112601616550),(1489,12544240884268099248148),(1490,11275329657),(1491,1376377),(1492,2031784),(1493,107598678099293235598630948),(1494,1067459227310989472),(1495,2393611561617284210693924337139732),(1496,11275214913),(1497,103367843595028905834700873),(1498,84626873647068672082255894),(1499,7748766891393960289271083610914886),(1500,84628386334138555909193748),(1501,99135754586077220420763656),(1502,92367097765961),(1503,11275329633),(1504,1376353),(1505,92367097765989),(1506,125355600846953),(1507,13872496543862660440089),(1508,16712122473),(1509,1835176),(1511,11275214945),(1512,12544222866020157857817),(1513,2393557092255555536847345260109844),(1514,255046176938135870873455444041),(1515,12618036868861838139414),(1516,119687567288493311217205314),(1517,74355948493304303493226628),(1518,84627500741787737271730193),(1519,8560320698775009263765),(1520,16711999717),(1521,2393596711475411674350242536931350),(1522,8701411239907704825711267949256729),(1523,314471832295657678928018063380),(1524,93090424349583742737989661),(1525,31133566480230643780583444),(1526,139102986592444),(1527,99136086640974748669124625),(1528,1135023667215736916),(1529,1126035161941164083),(1530,2352969988615760613365304105779220),(1531,138555109671032),(1532,1031427680908943508),(1533,762606126184779812882075762717),(1534,138551350993009),(1536,1139548159443738781),(1537,8301904131259929903134),(1539,16711999657),(1541,11437373172956055117849),(1542,2924853),(1543,215427259092119380839597580313),(1544,93696437024583479422345241),(1545,1031427681311695017),(1546,1040435979809603750),(1547,76473782453540939986329746),(1548,1139548159443738797),(1549,6937351642940008279125071646613526),(1550,124825059254943575884357657),(1551,869298643810984093),(1553,2150187984958800258232302042628102),(1554,126039777491838627939500082),(1555,84627500849877976820662289),(1556,1032478869355459468289500438581),(1557,93091568025198314727579668),(1558,13872496543862660702264),(1559,1139534412930850964),(1560,12581224458703797551160),(1561,12581143376865792696342),(1562,103367511400510442348929031),(1563,138554371571901),(1564,84626873647068122326442006),(1565,1324119320187691014),(1569,15975132583156976353288),(1570,2454463750953809414853244248834068),(1571,31133566520765789206003734),(1572,886400735498763035596462563379),(1573,1044931881915940873),(1574,129659360427713059084247062),(1575,93391585839274183843061782),(1576,9335178526561893056684),(1577,107598678058758090038738980),(1579,3992279860610786933614043718385138235538481222),(1581,135802303979684),(1582,810731503327289365),(1583,810733705034899477),(1584,8412526029114077519893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722853,get4 s2722853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9215cc217038d 0x6e201cc0770072 0xd941b183f10606 0x317c11586f68373) (w 0x1202115c42d0152 0xf8c488430b8336 0xc2c23d882b1186 0xf943ad430b8336)) (q (w 0xbec27584e502c2 0x1fd411584bb0c46 0x1f9c3e887db18be 0x586054842d0616) (w 0xe9418183cb0769 0x1e3438983f1057a 0x7c28a88488457 0xaf621c827b07a2))) (q (q (w 0xaf4061816110f9 0x9ac30f84490456 0x1a4c14581570fba 0x195c33187931376) (w 0x136c26b86610cbe 0x1e2420f864b0e3e 0x112c0728c0b0ca6 0xabc03b86510526)) (q (w 0x1e3c37a860304aa 0x2742f6803907ba 0x30c0b08ba68457 0x8ac219843707e2) (w 0x194c1498c0b01ca 0x112426b84db0ca2 0xabc13586030c3e 0x55c20f87dd04aa)))) (q (q (q (w 0x1e4c3c489bb0516 0x17b41ee878f0dea 0x195c3318039013a 0x1952115c0770cc2) (w 0x95a15eca211876 0xc441a286d905aa 0xaf40df8305062e 0xf2c36d862b0e3e)) (q (w 0x24c08180430756 0x10c434186750da2 0x95430180c513a2 0x1e34389879d0d26) (w 0xe1c5d980e50cae 0x1e244dd80b10336 0x1f743c3898b146a 0x8ac50080f7083e))) (q (q (w 0x19841458157055e 0xf743c786f50f26 0xe404e80770bda 0xe1c0dc84390fe2) (w 0x1f7412a86031766 0x26ec1458157083e 0x2ac03b865f0f12 0xf743c3898b146a)) (q (w 0x8ac50080f70bda 0x24e01c809d055e 0x2c613580c302c1 0x198432f80930d45) (w 0xe411580ab00ee 0x25b4058887c8127 0x3940498433086e 0x8ac0558a351402))))) (q (q (q (q (w 0x198c32b865f0cc2 0x1bd44dd898b0f26 0x55c3c787890f0e 0xabc12a83dd0fba) (w 0x1dc04e80390516 0x17b430f841f0892 0x25bc4ac80398c06 0x307c4dc40398072)) (q (w 0x24e0d480778cf6 0x2adc25582e30f2d 0x206c05b87f2813b 0x26943be87488157) (w 0xe6c44b87b70c1a 0x142446e87488163 0x2dc3fb41618b16 0x2dc3f3419b903e))) (q (q (w 0x9041fd41a9901e 0x96c4748ba1053e 0x6bc03b41b983de 0x8ae17988d8837f) (w 0x1b6a085c10b1345 0x964088425787a2 0x96e2b98af084b3 0xfb215ec3f10871)) (q (w 0xa1411189a30552 0x42a111c61704ba 0x142456d410b84ba 0xaf64dd82bc8617) (w 0x255419bc56f05a1 0x72e0e58a7a8897 0xa140e080a913d9 0x229c21c447b8506)))) (q (q (q (w 0x10e453f89948903 0xda436d449d883e 0x14de1ed850689cb 0x17a620f8c331491) (w 0x26ec3588a230739 0x180231ac6ef0de6 0x165c10a42998532 0x194e53d82148c03)) (q (w 0x194a331c1b30599 0x8cc1768c1315fe 0x15c4119c203040e 0x2a1a329c1cf00c6) (w 0x15140f44677870e 0x9840168355042a 0x2bfc141852914f6 0x15c40e78c130512))) (q (q (w 0x1d2400e846083d3 0x1d8c4c584390a3e 0xe94387870d1376 0x7620f8509070e) (w 0xd2a1aac5b30749 0xa0c093825f1392 0x27ac577446185ea 0x31a34ac5f715d2)) (q (w 0xe9c52483eb002a 0x262c389872f146a 0x3dc07d87610ece 0xe1c59380e30a3e) (w 0xd8c2fb841f0a12 0x17dc5cc851e802b 0x8ce0e78232818f 0x25d43f886290111)))))) (q (q (q (q (q (w 0x14fc3fa40898c12 0x1dc438f8a230c52 0x182404480df0eda 0x37c3f840898a12) (w 0x1c9c4c5876b0a7e 0x107c1b183870872 0x1c4458243eb8bee 0x80a34fc72d00a2)) (q (w 0x3d40b046a383ba 0x25f4435897712c2 0x17dc20f87f71226 0x1a962fb879882c3) (w 0xa4a37bc0150fd5 0x65429f46ff8dde 0x1ac4511811d023e 0x1cf20cac2b101ea))) (q (q (w 0x3d4071471b9886 0x48418086948e53 0x1c4462b47478152 0x10e4393872d0ed6) (w 0xe1c45c87470d4a 0x301c459860d0a12 0x1d1e1b185f7083e 0x2dc158818f0939)) (q (w 0x2dc61788088eb7 0x30bc408475d8152 0x16723afc0a9016e 0x14a4293822907be) (w 0x73c2b78b070512 0x149c01682908453 0x176c143802d8a52 0x78439d42918bae)))) (q (q (q (w 0xdfc1d643df871e 0x8dc2d78b95076e 0x7c4501839300d6 0x72410a406b80b2) (w 0x7c6142828904be 0xc0c0ca86f3168d 0x2a41ec42378562 0x142432189d50382)) (q (w 0x24ec2ea8c5b0d4e 0x17dc603862505ea 0x27521bfc9391192 0x77c29c4393909a) (w 0x274c3bb43ad8b46 0x6440cb81d70f5e 0xf660e086a283af 0x10ca2cecae70865))) (q (q (w 0xa3a2d7c5f716a2 0x65411b803d0de6 0x1b6c34b818f181e 0xda41b58431076a) (w 0x30d20cac0f5083e 0x8de20f8a491356 0x184461a83891319 0x1dbc3d28aa2851f)) (q (w 0x169422687391446 0x2352218c38d09b6 0x25e433185a593fe 0x1a8e01c8b028d2f) (w 0xe43f989430d2e 0x197433889768d2f 0x1cee23e89408db7 0x1dde39d86591535))))) (q (q (q (q (w 0x1f643f381bf0f9d 0x1df636d87770fb6 0x1df23c9c6711281 0x11f45ab477d8956) (w 0x19241dc859a8f2f 0x2ec06880c9039e 0x259440a82f50a92 0x11f445788c9128a)) (q (w 0xbd423d40bb8f2e 0x17dc28483630fb6 0x1fc43f087e90cce 0xb4412e84790ade) (w 0x1f9c3f587f70fea 0x301c20f80bb0fb2 0x1fda05dc77d0932 0x3263bb87f10cb2))) (q (q (w 0xbd4068c1270cf5 0x11f4464894512ca 0x229433188bc824f 0x49e3cb8127115e) (w 0x11ec072873305d9 0x17dc28485e906c6 0x11e42b787e10fd2 0x1fd4168825d0c2e)) (q (w 0x49c3ec87e70fd6 0x107c60380bb0192 0x137c5f340bb8d2e 0x37404d870a8193) (w 0x9743ba8b310c8a 0x1a5e01c89fc824f 0xbd42a4874f024d 0x1a5e34b897a824f)))) (q (q (q (w 0x454216812711aa 0xb9a3bec03912f2 0x257432187650a12 0x10dc0de870b0e5a) (w 0x72406e85f70136 0x295c59889510382 0x97421687430eea 0x199c46a41bd8156)) (q (w 0x25ec17a897305cf 0x1df424c84bb037a 0x22ec4a186a312f2 0x6f608a8039083e) (w 0x1dd646981bf1031 0x28cc466850908f5 0x207c12e81bf0456 0x12ac3ba865912aa))) (q (q (w 0x15bc2f98c07083e 0x112416885730906 0xd8c23d422b885a 0x253c486810b0a12) (w 0x1dd612e88d312b6 0x255448980ef0bd1 0x23640858c0312c2 0x1b6c11587750cb2)) (q (w 0x15bc2f98c07083e 0x112416885730906 0x6f430b8115085a 0x1df632c88be8457) (w 0x2eba115c22b1172 0x206439980b701ca 0xd8c23d830105da 0x24344a785f70a12))))))) (q (q (q (q (q (q (w 0x199c4ba895b15aa 0x301c20f84490c12 0x15cc2b7861704ba 0xc044be479985a2) (w 0x1f74435847a8fbb 0x97460389610a12 0x17dc16885730ade 0x1c9c3b589a48fbb)) (q (w 0x2dc35284390b62 0x20741c3860d0a12 0x107c488895f1656 0x16c442e48058bee) (w 0x142439386a50ed6 0x244c43584390c1a 0x17dc20f814d12c2 0x25dc3ee814d900a))) (q (q (w 0x15cc603856f083e 0x1e663cc844b05a2 0x1dd63ba85f7129d 0xc0428485f708f5) (w 0x235c51988cd137a 0x15cc2b7825d037e 0x37c05b80ac88f7 0x28cc4668803070e)) (q (w 0x2b62fb841f1186 0x1f761668505024d 0x11242418805015a 0x254a401c115085a) (w 0x11ec40189bd0fba 0x301c01c841f0eea 0xb442b984830ade 0x185c08a842d0892)))) (q (q (q (w 0x1f740a6844a8fbb 0x120c3cc877508f6 0xb4430b856f0ae6 0xe420f8449085a) (w 0x18920a6cc07022a 0x11ee2b781cf0522 0x11e445487471162 0x8ac0a688af117a)) (q (w 0x10b405d8115037a 0x53633289728177 0x8ae01c81bd92f6 0x1d1e33c866912ed) (w 0x2364111810b01a1 0x120c3a387750cca 0xb4430b856f0ae6 0x13c420f8449085a))) (q (q (w 0x22e2068c22b180e 0x199445c42238cde 0x2ec06888bf0eeb 0x34631b8b8c8177) (w 0x260a3ccc03913fd 0x46c355898b1592 0x126406447dd80a2 0x4b403d8b5e8193)) (q (w 0x5ac0b6804b008a 0x12a435986c70236 0x260c5f3873d093e 0x55c308831909be) (w 0x25ec096c0f50516 0x243c0f489510bee 0x206c05587c90fba 0x26b40d781b501ea))))) (q (q (q (q (w 0xb3417a87f302fa 0x25e43cc88d50cc6 0x250c05d86110d46 0xe4505416b8072) (w 0x17dc1b18aee8d47 0x2fe457f802c8fbb 0xe40de816a9007 0x1974333897482d7)) (q (w 0x25dc338897c900b 0x8a2402c805102b 0x146a114c1cf005a 0x21ac52485090c6e) (w 0x8a448985f312aa 0x1d2439a89bb0ec6 0x251c07a84791226 0x175c59a87f712fa))) (q (q (w 0x8a620f842d0c4a 0x5aa068c0d10e69 0x135c0ca46378f2e 0x1f743ad8a72832b) (w 0x253a3cbc41f06c6 0x26ec2dd879708f6 0x1d2439e87350dea 0x11e407a82b1121a)) (q (w 0x18dc5ab895b0fe2 0x107c216830d0cce 0x2ec0b58805180e 0x18de0c786768b77) (w 0x1d8c3cb85b70a35 0x14fc00e87351376 0xe1c28487f70eb6 0x107c2fb836312c2)))) (q (q (q (w 0x301c4aa828b02ae 0x11e423d88051536 0x2ec2dd8913085a 0x120a00ec16b08f2) (w 0x745ab45b78ae6 0x257c32c895a803b 0x244432c890c8b77 0x1e5e32c894e8cef)) (q (w 0x11f40b5480592a6 0x251432c8940908b 0x1672444c845109b 0x222454d488b86c6) (w 0x1ca437b488982d6 0x2a412982870382 0x107c2fb83eb0112 0x20141c3828b02ae))) (q (q (w 0x213423c847b0cee 0x5ac603842d0b76 0x2ea37bc8890176 0x25540b58c0702c2) (w 0x1bdc114856f0ae6 0x5860b580bb1112 0x240c49c87450fb9 0x24ec20f842d08f6)) (q (w 0x167c17a8229980e 0x211449d89411192 0x58460380bb0c22 0x1bde0b5847f003a) (w 0x20d426f8319028d 0x5f40d781a71026 0x252446680f5059a 0x51e30889070fd6)))))) (q (q (q (q (q (w 0xc043ed80ad11a5 0xfac054869505ea 0x2f72056c41f06c6 0x6d43e987bf0d56) (w 0xb342cf80f502fa 0x232c4a787e90ebe 0x11ec0a38387015a 0x1ca66038479085a)) (q (w 0x2024415812d0f71 0x5f40d781a7036a 0x24143ae85f7059a 0x11ec39487e11186) (w 0x316a394c42d08f2 0x18941bf8745839e 0x167c17a82290ae6 0x1ca449d89411192))) (q (q (w 0x1bdc20f8c070c22 0x58400e816b0176 0xdfe0288ab88453 0x207c42087cd0bee) (w 0x69c0da895510d6 0x107c46c82cd035e 0x251c489842d08f6 0x1bdc23c89468def)) (q (w 0x8a454d87f701ea 0x5ac05d801d02c2 0x58632d8974803b 0x1bde00e82298cca) (w 0x2432394c68712f9 0x1bdc39447dd8cde 0xbd40ad46f7803a 0x234c4bf85f706c6)))) (q (q (q (w 0x11ec4ad890d129e 0x301c20f842d08fe 0x2434056894e82b7 0x301c4ad842d08f6) (w 0x20163a28b40815b 0xbd405685730c4a 0x1994267815b11a6 0x70423040ad8cd2)) (q (w 0x244c43580150d2a 0xa2c0ab841f12c2 0x1d1c46c82f5022a 0x2ec00e80ad180e) (w 0x10b40b5847f08f6 0x11fc23d89550dee 0x7437b80ad085a 0x201200ac0bb02d6))) (q (q (w 0x18945ab88d905ea 0x2b400a84830ae6 0x5ac00e84f10dee 0x56224842d0176) (w 0x228c00ec6591139 0x1d22056c0151142 0x2ee28485e901a2 0x1bd43b78c490525)) (q (w 0x18443a4873d0e72 0x56e33388a281a3 0x41c412416b913a 0x3d40778461910a) (w 0x212c23e80b10fae 0x107c23c888d1146 0xe444f8c07112a 0x1a5633288a28163))))) (q (q (q (q (w 0x5ac44380b11126 0x165c35440b1913a 0xebc0b5c643068a 0xc6455146f7834e) (w 0x1e9437b882509be 0x14fc39c8a230ede 0x11e423e87b70fae 0x175442586651126)) (q (w 0x301c31288971146 0xb44442815b110e 0x2b444e80b10ade 0xe420f8015113e) (w 0x1cd44dd877a815b 0x17ec20f874901c6 0x147a058c50906c6 0x1d8c38f843904da))) (q (q (w 0x308a0adc5fb1376 0x260c22984db006e 0x107c3568735023e 0x9b6024811e806f) (w 0xdc4c18839087d 0x26dc6054037883e 0x1fc445c830d1312 0xe1c06f443f92ee)) (q (w 0x9ac23e8c608a3f 0x1ac4397839c8ef7 0xe7637086e91316 0xcac51447b79312) (w 0x1ede07a87b68657 0xdc43ebc5d70a51 0x15cc48341d183a2 0x1b8c08e48058ad2)))) (q (q (q (w 0x107c5ea482584ea 0xa3c01a8a889073 0x26cc4bf428f8712 0x2121c4c41f06c6) (w 0x107c1b18409070e 0xe1c3e98502810b 0xf6452e45038b3e 0x18d41ce8565052a)) (q (w 0x2f447985fb12a2 0x302a1ecc255055a 0x145421c48458dea 0x222613288f49097) (w 0x2c42f486330a35 0x1d8c2fd850906c6 0x17a620f87490e6a 0x1102319c5fb17e9))) (q (q (w 0x6143e444418072 0x22de3288844914f 0x1cc40b386f5147d 0x107c21b8acb1516) (w 0x237607780bd0bf6 0x262431983630739 0x184405e85fb083e 0x234a476c0f504aa)) (q (w 0x1b6c49fc8d90cb2 0x183430888b292cb 0x2b6c021810292db 0x11f43fa41038d4a) (w 0x2596220896512e3 0x1a942848c071199 0x234c4658a330b16 0x107c19b84790db6)))))))) (q (q (q (q (q (q (q (w 0x2b44b280bd0882 0x19c408a843e931b 0x2f42fd87b6887f 0x2b416e843e8f6f) (w 0x10fe32c88d885bb 0x26344b282dd127d 0x21741aa86a485bb 0x257c3068509070e)) (q (w 0x1cb43b58711180e 0x2cac48884390e4e 0x107c19b847912a6 0x1cc419a884486ab) (w 0xd8c4768439093a 0xadc05e85fb083e 0x25d4333897c927f 0x1e4a16ec2dd11ae))) (q (q (w 0x164409546738ce6 0x4ae26684c7151a 0x19ca263c56f0c49 0x714341467385ba) (w 0x164406380f717b2 0xd8c28485e91072 0x1cb43b28611046e 0x31e20f84a31492)) (q (w 0x19cc16e8a391191 0xb745c8894481ef 0x167207bc0f711ae 0x162c06184ab0b7e) (w 0x256c40982d506c6 0x11e40df867b120e 0x17ec49d87eb0366 0x1f3c21d87f0846f)))) (q (q (q (w 0x9ac23e81bf18be 0x203a16ec3630a12 0x250203bc9b100ee 0x1f9c03b80c30876) (w 0x1de284836305ba 0x269c03b8c07046d 0x258203bc039083e 0x19643f842378b76)) (q (w 0x1646603823685bb 0xe1c20f80890fed 0x17ec23e87d904aa 0x40a044c59100ee) (w 0x2502081c3630bf6 0x22bc07c81030b16 0x17a407280890fce 0x183403b841f070e))) (q (q (w 0x244a03bc5910a12 0x19dc48940898cb2 0xe403b89a68207 0x1de22080f7015a) (w 0x256a2c8cc0712b5 0x1644220459d8ad2 0x2f622c8c0770cde 0x4ac41c45bb8da6)) (q (w 0x142406383870bd2 0x1c9c3b580ad0c1a 0x107c524872d0eca 0x1dc04f85910946) (w 0x28c423f87dc818f 0x1de2208077018e 0x31e60381bf1025 0x8da095cc071025))))) (q (q (q (q (w 0x20ea11bc4410ad2 0x7742c58a3b1646 0x1a9429f80e501de 0x14241c385e91626) (w 0x1dac4c585110c1a 0x107c1b184390e4e 0x25822c8c0bd0bf6 0x22e22dfc95b0cb2)) (q (w 0xc1460585e98cb2 0x76a174c2e9068a 0x83c11c8791004a 0xba44e48ad70692) (w 0x22e2174c26b035e 0x4ac17186591312 0x1cc434986f505d2 0x59c170831e8257))) (q (q (w 0x26244c18295045e 0x3d41568c0b0be2 0x1acc37a861104aa 0x1c9c4c587310d26) (w 0x107c21c88bf05c3 0x4ac05680bd0bf6 0x164411b848305a2 0x10b41cd83630872)) (q (w 0xccc2fd841f0892 0x454288844101ee 0x4ae0568077017a 0x40a11bc0891219) (w 0x21344a341038256 0x4ae220810308f2 0x196c16882e10445 0x128c21b81030ae6)))) (q (q (q (w 0x107c03b80bd0256 0x3dc19980ad0bf6 0x2a6c3fb40778882 0x4ae04988108207) (w 0x110416e847d1099 0x22c2111c4410206 0x196c111412b8256 0xb74343822285bb)) (q (w 0xc643fc83448447 0xb5417182dd860a 0xab431a88ed0526 0x302a174c25501ea) (w 0x164631a82d516fa 0xb5417182dd1815 0xba42f442dd8c6a 0x17ec3cb833702ae))) (q (q (w 0x2f403b844101ee 0xba630480ad0446 0x19ce49c84791209 0x3d415685910f6d) (w 0x22a22c8c0bd0bf6 0x1eda33bc8af08f2 0x19dc07a82ad05ba 0xba4339833702ae)) (q (w 0x110407b85fb0c12 0x2b411180bd00ee 0xc140be834485bb 0x2a1c343c2d505d3) (w 0xe1c47686350526 0x258412a80f5055a 0x301c578815712da 0x17ec4aa856f066e)))))) (q (q (q (q (q (w 0x11e448946d3817a 0x1b4c3c9c9470f23 0x110407b80ad05ba 0x120a03bc22300ee) (w 0x196c170825b84b6 0x1dc27884a3086e 0x10b41118115017a 0x2b42fd841f0892)) (q (w 0x1de22080f70666 0x11f4111c6811289 0xb7603b84410fea 0x2622170c35512e9) (w 0x22f460585f10d0e 0x1bd4359869305c2 0xb8605e85fb0e62 0xab40e0839d14dd))) (q (q (w 0x22f43eb825501ea 0xd8c2b783370c4a 0xb8421c835d1656 0x17ec20f84791222) (w 0x1dc47b844101ee 0x2b416e80bd0c12 0x257a07bc0770446 0x85c18f4223980e)) (q (w 0xb4216ec295045e 0x3dc4be42e18ae6 0xe345af407780ee 0x7c21c40f7871e) (w 0x27944dd827b0e0e 0x128438243558bf6 0xd5421c84370002 0x71a000c5fb1376)))) (q (q (q (w 0xd5613c827b05b2 0x2fa421c84e5086d 0xe362fd89e51376 0x10dc229801f0959) (w 0x288c5f4827b0872 0x1bbc37989e51376 0x9542fd841f0526 0x12863c189828883)) (q (w 0x12b61c08a7d12b9 0x135c186838d0dfd 0xaac12a841f09b6 0x12c425c877e871b) (w 0xf8c564883c89cb 0x1a1e3f988d50366 0xe403b89430d2e 0x7841c78a888d2f))) (q (q (w 0x1a5c267897a871f 0xbec42146978072 0x2a4061881b0976 0xd8c4d346d38366) (w 0x1cd44dd86d30872 0x1e6446a89df1306 0x1dc05685fb083e 0x250c34b85110fe6)) (q (w 0x3e445d46978072 0x6cc1f182d3107a 0x1a5c072879911aa 0xe43f980771286) (w 0x1aa42c6422b8456 0x68416782f905d6 0x135c18684408343 0x206a167c2ab0c22))))) (q (q (q (q (w 0x91c4f042d38186 0x163650482fb0883 0x2a8a0c0c14b0301 0x11d44ae859f01ee) (w 0x60413e81c1003e 0xf4424f835d12e6 0x30c04c8be70872 0x17ec20f858d1036)) (q (w 0x954115895111e6 0x1b1c4bd8319015a 0x1cd44dd873d0d26 0x288c3d287390ede) (w 0x1ea445d80f91306 0x6cc4ef83e3107a 0x1e6434388d50fe6 0x8ae01c80771286))) (q (q (w 0x126425d82d317cd 0x1ea445d80f90456 0x6cc1f1883d12f6 0x250c3cc88d50d0e) (w 0x1fcc03b80ad0bf6 0x8ae01c81bd0072 0xb4e26c84dd04ad 0xcd439e86931311)) (q (w 0x2f45a289830942 0x3d412a8611056e 0x2fa437185f087c7 0x136612a82b7031e) (w 0x279436e82d91311 0x1ab434483070612 0x2ee426689911516 0x163c4b941998332)))) (q (q (q (w 0x70c13e85cf0a3a 0xc4c18d81490d16 0xed403d816d02d2 0x11402583030d0a) (w 0x1a4c04c87630236 0x1cf439a86b30d8e 0x2f9c4c184a9093e 0x23cc2fd841f0c12)) (q (w 0x1d3c40d80ad017a 0x1ea40be8af70f92 0x20f4564822b01de 0x1dc3cc88d5020e) (w 0x1ee01c897b0072 0x11402580511091 0x2644dd811b0872 0x12a439e87350d66))) (q (q (w 0x107c3048be71306 0x11607780bd0bf6 0x23cc056807b12f6 0x1f243a7881b0456) (w 0x2b243d4817d15ee 0x1e6446a8107107a 0x3002025c03900ee 0xb7c4c4407b8c5a)) (q (w 0x279436b89cf0293 0x2a2c35683d107de 0x17c424e8a871322 0x121c03d881b031a) (w 0x1f2420b84130efe 0x10b42c38507090a 0x23cc2fd841f0892 0xab407a80bd022a))))))) (q (q (q (q (q (q (w 0x250c0d38165098a 0x93c1828a3680f7 0x1a4c3e48c0b1312 0x206c398818d0dea) (w 0x126425d8a8b086e 0x17ec20f81a700f6 0xab407a8943017a 0x161c453849c80f7)) (q (w 0x10b40a281af05a6 0x250c08a88f30892 0x1a2a0a2c499098a 0xc3c18a89e50292) (w 0x12a44c886ad100e 0x51440d817f1872 0x17ec03d883d11ba 0x3d405e88f30c62))) (q (q (w 0x85c106407b855a 0x8bc0a582bf028b 0x1a4c14a898914ba 0x2b2c250873d0dea) (w 0xab403d8b451306 0x22ec521825501ea 0x17ec22489430096 0x8ac05e80770c62)) (q (w 0xe43cc88d5015a 0x12940c88a8a8097 0xe40de804a8293 0x52e1c682ce8097) (w 0x18ac1f8416581ea 0x83620583a882d3 0x24ea115c73b0fe1 0x12a167cc0708fa)))) (q (q (q (w 0x2b405e82d38456 0xc0e60387ea85b3 0x22ca16cc66705b1 0xb62183c59d05a2) (w 0xb4445c42d98cd2 0x12c187c59d0613 0x10e40c782568627 0x1acc4dd811d0566)) (q (w 0x1d2456f873d0e6a 0x95e15b85fb083e 0x29b42e7850906a9 0x13c34286cd0daa) (w 0x1a4c3b58711074e 0x10e439887270e5a 0x3cc15b85fb07e2 0xc4c1c3825701d6))) (q (q (w 0x182431880ad083e 0x136c03b88ef05b2 0xb4c0b282d309ae 0xb643048631015a) (w 0xc3a0b2c07711de 0xcdc4a7425787c6 0xd8c189c8b9061f 0x113439a89bb0872)) (q (w 0xb4c1f18257070e 0x2b42fd841f02ca 0x59616c86090096 0x95e4a084791219) (w 0xc1a0b2c04b02ca 0xb4e603830f0712 0x1f620b2c66902c9 0x243216cc8a908fe))))) (q (q (q (q (w 0xb3c181431588fe 0xc6e16886768607 0x199c0b24355900a 0x26ec3b185ae82cb) (w 0x1d2405887350c4e 0x14241b1860d083e 0x56c31385ae8163 0x13b20adc9bb0ec6)) (q (w 0x1db458989a50b46 0xd8c28480b102b6 0x3141c3860d083e 0xcdc3bd89388713) (w 0x27c1c488bf071b 0x26921dac22b0606 0x1c3c3b68a650b66 0xd8c28486a502b6))) (q (q (w 0x104e22588be8817 0x8ac1da84178816 0x107c181860d070e 0x112e6038960876b) (w 0x1a143b686d51519 0x7140ad80eb01e6 0x2c9c1b185090162 0x183405e85fb083e)) (q (w 0x23bc1898485870e 0x18341c38417076a 0xed405e841f0896 0x2b403b804b02ca) (w 0xb4433c859c8627 0x105c60388b2882f 0x121e1c48976882f 0x25da266c679061d)))) (q (q (q (w 0x17ec2668487010a 0x21604f88bf082e 0x13c404281150905 0x1124216839b0626) (w 0x59403b804b015a 0xb442b98912810b 0x12c0b28085117e 0x12c3a38102810b)) (q (w 0xd7424e431382ca 0xcd42ee8529082f 0x297460586450382 0xe7431a82d50ade) (w 0x244c49f88ed12aa 0xaac2fd84bb08f2 0x207c05e828b02ae 0xcd607a861109b2))) (q (q (w 0x18442fd841f0331 0x2f414581570556 0x251a0ccc0f507c6 0x2141898199066a) (w 0x12c03b80ad02ca 0x21623e88ae80ef 0x24e20b2c389071a 0x212155c4c708fa)) (q (w 0x59420582ab0c2e 0x1824115809f083e 0x269c1818387076a 0x102c3f440858072) (w 0x1f643f383370346 0xc0c3048387010a 0x107c4d3822b076a 0x232a042c6310072)))))) (q (q (q (q (q (w 0xd8c0ad412b8256 0xcdc3ba41658a12 0x2a5c39a81650256 0x133c20f838712fe) (w 0x1994183412b8c12 0x16ea095cc070256 0xe944bf8a8d080a 0x59438787350eda)) (q (w 0x107c28480b106c6 0x25541c3860d015a 0x4ac578856f12c2 0x1124216839b0906) (w 0x2142788c07013e 0xe5c5c5412b815a 0x28bc3dc84d11376 0x5f40d8882b094a))) (q (q (w 0x24c3d481a11012 0xb442b984831186 0x214278812b05b2 0x2b420f8449085a) (w 0x24e332894e810b 0x1a2438f81690865 0x2a8c21885c30a6a 0x17ec550831903c2)) (q (w 0x26ec26782550c22 0x1e9439c876f0e6a 0xe1c20f8a191446 0x684469412b8166) (w 0x12642c688d28347 0x20ec07c812b1596 0x133c04f85fb0346 0x21405686110cca)))) (q (q (q (w 0x2b454b86651032 0x62c27e412b870e 0x93c24c84090f9a 0x207c504858d12ee) (w 0x262c4dd8751145e 0x21041ba899f0e6a 0x107c22488d90342 0x21405683870256)) (q (w 0x62e332895a8257 0x4ae603812b12c2 0x1fdc0d1c6650fe1 0x244a095c12b0363) (w 0xaae23f890d0cca 0x6c216cc6a90689 0x269a095c12b0556 0x26415e43078c3e))) (q (q (w 0x10c439e8735093e 0xc644cf8adf07be 0x1bdc3e882bd81f2 0xfac3f484c70baa) (w 0x9ac20f87cf18be 0x184404f80ad0bf6 0xc4e60387eb070e 0xdec1a5862f1391)) (q (w 0x1fda19ac2fb035e 0x1f6c3f383350626 0xc4e042812b060e 0x68406182bd1061) (w 0x17ec20f847d101e 0xe1c308809f015a 0xaf623e88c8813f 0x4ac1838313013e))))) (q (q (q (q (w 0x1de42dc409f810a 0x167c32187390b12 0x2504317899f081a 0xcd44e488310f7a) (w 0x91417d83870342 0x27c15e8a09049e 0xc4c042812b060e 0x40c189812b059e)) (q (w 0x15cc56840858256 0x70410183450ade 0x29740ee804305aa 0x26ec14a811f1312) (w 0xc1437a86b30d26 0x12840be873d0e6a 0x2f420f885708a2 0x27e15680f504aa))) (q (q (w 0x21ec081c2130689 0xbec1ba812b833a 0x133c40f88d90407 0x3d41568149013e) (w 0x2f42fd841f0892 0x2b5418442138c1a 0x9162248a970cca 0xaf640082e11011)) (q (w 0x4ac41382e11055 0x16dc31242cf81de 0x2b2c24c86450baa 0x91415e82fb059e) (w 0x4542fd8449085a 0x91626784f1017a 0x91445282e11185 0x22e2122c2130c1a)))) (q (q (q (w 0x133c122866505a6 0x96c10980bd0bf6 0x454224842d0426 0x80c409425b89e2) (w 0x3d4156809f0292 0x17ec20f84490c22 0x52660388cd017a 0x22ca101c5b705a1)) (q (w 0x80c603825b0292 0x10b4224811509e2 0x126421e873c8293 0x17ec20f8acb08a2) (w 0x291a12dc611017a 0x1ef44c482cf85aa 0x2a2c398818d0d26 0xab405e85fb086e))) (q (q (w 0x262c060803685a7 0x2794284836b0dda 0x26243db86330dc2 0x1264254864505aa) (w 0x107c418880f05a6 0x95430880bd0bf6 0xa2c0ab82ad01ea 0xd2a01bc4d709be)) (q (w 0x69c1d780c18206 0x11e4169c82b0207 0xdc17d812a85c3 0x18942ea82e11062) (w 0xb4c481403789be 0xde26f80370ae6 0x2a1c16a82e91815 0xfac1c388ed0c6a))))))))) (q (q (q (q (q (q (q (q (w 0x2f408a85fb006e 0x2b415680f50c22 0x131a169c28b02ae 0x232c24c82d5140e) (w 0x230c1f5885911da 0x17ec16988c908f2 0xab40a480bd022a 0x2b40428611013e)) (q (w 0x1102169c28b02ae 0x23b424c859105aa 0x17ec3c888590162 0xab407a8611017a) (w 0x23641458157015a 0x2140a482d3128e 0x69c06042d3815a 0x20d426f89608183))) (q (q (w 0x241c47682d50182 0xb4c466893b08f2 0x1844156809f02ae 0x2b404281490516) (w 0x1bac07b409f980e 0x1cf439a809902b6 0x2f8c15e84a9093e 0x137c19a8acb08a2)) (q (w 0xb8446d850901de 0x80c2b986730b3e 0x19dc168833704ae 0x17ec20f8449085a) (w 0x182405680bd022a 0x56e10188ae81ef 0xc7455185b50cf9 0x45c10582090752)))) (q (q (q (w 0x173c13e8279038e 0x1be436486d114da 0x1a0c25986750f56 0x3cc07580ef0b0a) (w 0x20ca08bc3870c12 0x2b4a104c827066e 0x5fc45c811b0786 0x95e45887030ade)) (q (w 0x20440be80450f7d 0x95c19b87a915ee 0x1acc1d789c90412 0x1cd44dd82b30e7a) (w 0x107c3048387089a 0x45c17d82eb017a 0x56c30f863105aa 0x10b422481150292))) (q (q (w 0x1dbc388873d0d26 0xacc51187a50e72 0x2f44dd843906ca 0x113439a81650bf6) (w 0x45e20f8609070e 0x253c1a1859f176d 0x175431784c71392 0x10dc24c81170c8a)) (q (w 0x26ec0b2876f0f4a 0x113439a87391446 0x182405e85fb083e 0x12141044117870e) (w 0x45c26f81031052 0x52404f815b01ee 0x11240428115015a 0x12144de40f7885a))))) (q (q (q (q (w 0x229446088c305a2 0x56c23c861f01ee 0x4540568149013e 0x3de2168449010a) (w 0x1f04077836306fd 0xb4457b883514b6 0x22cc1aa848d018e 0x301c318841f119a)) (q (w 0x10b4224811502b6 0x121420588ee818f 0x107c3c883870826 0x112408a815b017a) (w 0x524063860d085a 0x27c06380f70bf6 0x2b404281490bf6 0x27e5208450810b))) (q (q (w 0x21ca063c0fb071d 0x278207bc7d508fa 0x2efc07b40fb846a 0x2f8449c40f7810a) (w 0xbec1bd41179276 0x285430b88b28293 0x2145df41658c4a 0x14e58880528413)) (q (w 0x220a12bc47f10d9 0x3de07b82b3810a 0x244a15ec2f510c5 0x95c3ea42d388fe) (w 0x2bac2828b4284af 0x2ac435442e185ea 0x2ab2174c91d068a 0x2ac410a862f04be)))) (q (q (q (w 0x2d1427d8be6860f 0x2f42fd84cf01ea 0x3bc0c488568613 0x10e428a88748627) (w 0x174c34989bb14ba 0x189c39e87351446 0x3d412a825b1306 0xc7605e85fb083e)) (q (w 0xc2219ac24d068d 0x2144324309855a 0xa921aac0f70612 0x83c06e81f50136) (w 0x29ac5a18159000a 0x9745b18aeb03b2 0x70c161400585ea 0x2974188831703ca))) (q (q (w 0x1bd43498c0b052a 0xd8c21c828f0e62 0x2f42fd8609083e 0x260a0acc25501ea) (w 0x8f45ca41d98e36 0xe042838abb0a82 0x262c4ce84530932 0x47c35686ab1376)) (q (w 0x2f42fd8609083e 0xa642e941e58a1a 0x189c5118035062e 0x76404f84a10a22) (w 0x107c18e825b1306 0x3d405e85fb0c12 0x85c020403584aa 0x29740278311062e)))))) (q (q (q (q (q (w 0xe742b181e51816 0x23b40ac88750c6a 0x208c0d3847910da 0x3d401a84c509be) (w 0x17ec304887310ca 0xd60ab852d017a 0xd8c3d9869f0871 0x21f4436887515ee)) (q (w 0x18942b385630906 0x107c224842d006a 0x19c05e85fb022a 0x10638d8748806b) (w 0x1ecc31783050669 0x144322817d1816 0x126454382d50c6a 0xe1c47680b10082))) (q (q (w 0x3d423c886d10b2 0x55c43b887310ca 0x2f42fd8609083e 0x9320acc03500ce) (w 0x694579834905d6 0x137c0ec41e5864e 0x14a0fac60901de 0xfc2029c327034e)) (q (w 0x14c411423d869a 0x14402081f501ca 0x2bdc23c87b310da 0xd40ac887710e6) (w 0xd620f80bd00ce 0xc1a020c5670c49 0x69c48e83450652 0xc64068405385ea)))) (q (q (q (w 0x21dc43e88230b3e 0xb84436856300a6 0x219431280f508f2 0xd420f886310e6) (w 0x15b4002405380ce 0x189444984830082 0x2f6c0e982a8800b 0x2d8c5b582e114d6)) (q (w 0x1443182f504ba 0x10b4104803500a6 0x3dc08a80850892 0x1430b8354800b) (w 0x5f40b58822806b 0x2a442b83130083 0xbd414280f51682 0xd4431806710ca))) (q (q (w 0x182407b8085099e 0x1430b85db0baa 0x137c0bf8856806b 0x21b2029c60901de) (w 0x3d405880d188f2 0x1edc16a816a8163 0x208c0d380b110ea 0x21dc07a825b09be)) (q (w 0x214033887310ca 0x184c2ea860901ee 0xd4002861702ae 0x56617a8b408163) (w 0x7d626f83190941 0x2a40b580531045 0xa140ac85050ffa 0x21cc17a89d5140a))))) (q (q (q (q (w 0xd4058886300ce 0x21400285d50bb6 0x1344189400581ee 0x1600282b2806b) (w 0x178445182f50509 0x21400288668163 0x25bc3328962800b 0xd8c3524085800a)) (q (w 0x21e20b5c94b01ef 0x242407b894b098e 0x15f42bc841f08f2 0x82623e87ed017a) (w 0x2a405b852b0681 0x252c23d887884b7 0x11e4484825b01ee 0x15f42bc841f085a))) (q (q (w 0x3de49e847d0fda 0x24f407b82091131 0x21600288cf010a 0x114429c828d0ca9) (w 0x3de39a876d0f42 0x21e2104c5fb1851 0x10dc2fb894b039e 0x12643538c5b0152)) (q (w 0x82444c82f513aa 0x107c26780f71376 0x17542be857b0afe 0x184c4ab896f0bfa) (w 0x242207bc617116a 0x8243b6885b08f2 0x15f42bd857f083e 0xa3e0d382d884b7)))) (q (q (q (w 0x20dc26f83190f45 0x11f43f680f5051e 0xbd462d8643044a 0x3dc49e825b1132) (w 0x185c4b78957116a 0x2142ea85fd0c26 0x142bf857b119e 0x10e2042cbc9000b)) (q (w 0x1a4c4dd8a5d0a2e 0x3d44c1873d0e6a 0x3de05e85fb083e 0xfcc350869d00f9) (w 0x126c52e8001042e 0x77c29987350e72 0xe740cb84f9057e 0x27c250898317ce))) (q (q (w 0x3d45a287b7018e 0x17ec267841f04aa 0x630480bd006a 0x14fa03ec66511a5) (w 0x21ca063c11f073e 0x256a068c55301a2 0x1fac23f89070aba 0xaac3f841978c26)) (q (w 0x140cb85530a9e 0x11f43f54197810a 0x154c4d3425b9276 0x1430f819704b6) (w 0x2cd20cbc0850c26 0x21f20c5c6130316 0x1eb212bc2570aae 0x5f40c98349049e))))))) (q (q (q (q (q (q (w 0xa6604989548327 0xf9c10480b302d1 0x7842978a170866 0x12d45508499171e) (w 0x20ec4dd858d0982 0x2a5c0d087351032 0x22e450c85fb04aa 0x155c1c3889d12ee)) (q (w 0x11fc14c847b0556 0x10b40c582570362 0x55c2fe8005083e 0x2ce0cb80850c2e) (w 0x96c4d385570455 0x184c002861f0166 0x56444b40b3810a 0x184c4598b350612))) (q (q (w 0xab406341698c2e 0x1c9c44b86b31316 0x21dc21c81470e62 0x2dc23c890706c6) (w 0x5a449d81491026 0x107c59a88b301ea 0x185c30985d5000a 0x14440598115010a)) (q (w 0xc2443140c78bee 0x185c441886502b2 0x91410988be828f 0x153c44e41698c2e) (w 0x14440a3816902b2 0x21405980c70aa6 0xdc3c94147800a 0xde068855301ee)))) (q (q (q (w 0x19dc01b81591139 0x31c2a9854f028e 0x185c2fe80050a22 0x21da01bc0b3010a) (w 0x225c17a8283039e 0x22cc59a85db0612 0x225a063c6130c2e 0x1bdc23d883516de)) (q (w 0x524409847910ee 0x22cc4a480c71276 0x184c2ea842d166a 0x5f454340c78c2e) (w 0xb541828533068a 0xe7413c8c0b052a 0x3d412a82ad0c6a 0x19da068c0bd0bf6))) (q (q (w 0x219445c855702d2 0x185c0ab85fd01a2 0x2140598037018e 0x1045a240d1800a) (w 0x11e44398a95006a 0x2a443e855710da 0x21d443182f5050a 0x176c2ea844900ce)) (q (w 0x56444a40358bfa 0x11e433288928083 0x22744518557111a 0x52617a89ca828f) (w 0x1401a8041028e 0x52445840358bb6 0x34401a8865110a 0x176c0598037018e))))) (q (q (q (q (w 0x234a01bc0850c2e 0x155c46940418a9e 0x1f6c23f80b39186 0xdc30988cd000a) (w 0x10400240c7810a 0xdc0428613119a 0x4298809e8083 0x3d420f8255055a)) (q (w 0x75c08d4001899e 0x10c03080590152 0x221c0e78233050e 0x260c39e86b30002) (w 0x11e40e888c9099e 0x10446580b30736 0x229406380f510ce 0x55c01b88d9119a))) (q (q (w 0x176c2fe86130c2e 0x6002854d010a 0x11fc484855712c5 0xde2a68a1512ae) (w 0x14fa020c54f12c5 0x1bbc39a82950a66 0x107c12a82ad0412 0x10401a80f50c1a)) (q (w 0x255c3128617116a 0x233c01b87ed142a 0x1534000857f0afa 0x3e40fa4001800a) (w 0xd610e82a8800b 0xd2a002c2550009 0x6ea01ac345006a 0xbe457082a91612)))) (q (q (q (w 0x21fa01ac50d006a 0xde00080390096 0x1632020c0010299 0x1044d340618976) (w 0x11d2020c00112f6 0xd7413e80858382 0x30c56584390302 0x1a4c4dd80611036)) (q (w 0x260c39e87350d8e 0x22ec07c831904aa 0x6843d48687107a 0x25cc2ae887f12a2) (w 0x107c0a689430366 0x18242fd80010fe6 0x2ce2ae897280c3 0x1844bd40c792a2))) (q (q (w 0x44ae80370082 0x250c331887e80c3 0x25ec3f989730cca 0xdc40ea852881a3) (w 0x1ae03588f4828f 0x403080d1113d 0x180c157800480c3 0x526123834281a3)) (q (w 0x30520acc4890552 0x1820b4c2a904ca 0x19120c0c7f716ca 0x7ea0c5c62d0962) (w 0x21b40c086610cbe 0x6844e2419780c2 0x6c406884068363 0x4940dc41b18cf6)))))) (q (q (q (q (q (w 0x6cc07e80d1115e 0x34445440fd8362 0x6840d9882b0cf6 0x65c33080fd1206) (w 0x812092c0610302 0xd445441b19392 0x240c41581b301a2 0x18c47c81a10cc2)) (q (w 0xbe41758a590362 0xdc2a68197024a 0x24ea092c18100c2 0x1ea40d981978cc2) (w 0x68441a80d11166 0x604030812510ee 0x25042ad8938824b 0x4944cb89c28377))) (q (q (w 0x2782092c0610302 0x20ec0548b0b0192 0x2bf41a28035046a 0x25040d98969051e) (w 0x198432f850d07c2 0x218c5e2854d0bda 0x49403080370faa 0x80201ac125057a)) (q (w 0x73c0e589c914b2 0x6ea064c50d025e 0x3244f786630cc2 0x494030854d026e) (w 0x65a01ac037006a 0x1fac44b88770cc6 0xd60928061006a 0x153445180c911cd)))) (q (q (q (w 0x194c52a8948825f 0x220c0978907112e 0xdc09280350fee 0x56445c403580c2) (w 0x6840e5883b01a2 0x153447c87f10a1a 0x227406488f8824b 0x2a3c4bb854d024a)) (q (w 0x4961cd856110fa 0x40615481010e39 0x40445c80d112ed 0x9441d80570eaa) (w 0x1fc444e81a11392 0xbd417582f914b2 0x158443e8125151e 0x18401b854d006a))) (q (q (w 0xde52c81b0806b 0x25bc44c866101f9 0x258c2ad894b0192 0x15344ab87ed10f2) (w 0x242400089670072 0x18c01b4057806a 0x15c17c82eb10f2 0x15344ab87ed1212)) (q (w 0x401a89670072 0xdc2b08962806f 0x401a89670072 0x1ea40d980b8806b) (w 0x194c44e80d11172 0x684486894f1076 0x15443f8887d12ee 0xd402080390aaa))))) (q (q (q (q (w 0x1060de8942806f 0x15e0a9806f00d9 0x25ca030c55512ed 0xd443f804b0aae) (w 0x1b60008967006e 0x1b4037c5590071 0x1ea01ac035006e 0xde3048967099e)) (q (w 0x3dc0ec804307b1 0x2f407a82ad006e 0x1b630489670096 0x10c60a83210361) (w 0x6e408d81110146 0x1cf428886b30a16 0x206c3e48983008a 0x3040da80ef09be))) (q (q (w 0x250c0be89ad035e 0x22ec0de87a903de 0x454224860900da 0x2f4135800111e6) (w 0x21fc4bd856b006a 0x1ee000895d121e 0x15ac4e9898100d5 0x4b43e4406b83d2)) (q (w 0xb340da817d135a 0x259c01a814d1286 0x3052051c5f70002 0x9740f785490552) (w 0x206c05580a28173 0xd408a842d00d6 0x2e445d81e912a2 0x227c43f897b0002)))) (q (q (q (w 0x44ae890f00f6 0x22ec0b4854480d7 0x272403681b1004a 0x25ec43f856b14b2) (w 0xbe417582f5113e 0x2574487803500d6 0x2f4c4d6406b8002 0x3094322407b82fa)) (q (w 0x27c24c87350a5e 0x3d412a8be717ae 0x2f42fd860d083e 0x6f403d87a8813f) (w 0x12c306809f1176 0xd405e800112ce 0x20f408388ba80f7 0x133c26f80371286))) (q (q (w 0xde000803500f6 0x25ca03dc5490551 0x7a44a8809f8a9e 0x12c01b80a3913e) (w 0x2ae000896710fe 0x206c3e4809f0089 0x5f43a78af709be 0x6f43d48943135a)) (q (w 0x23cc01a82ad1176 0x28c00089670096 0x259c43f804b0156 0x243c000897b0002) (w 0x10204fc06b0002 0x1ffc029883d075e 0xbd417d881b006a 0x39442b40a38002)))))))) (q (q (q (q (q (w 0x1ea44f9817d0157 0x4051897a81a3 0x10c5598bd68147 0x26b410280e51592) (w 0xaa40f389f302fa 0xab445d81bd0f52 0x12c4e4854d0146 0xbe4035896710fe)) (q (w 0xbec3ff8ae105d6 0x27c17a889f006a 0xd344da406b8002 0xfc032409f869e) (w 0x2064029883a81fb 0xd1a029c74f020e 0x126418281018882 0x2d1438b84a102fa))) (q (q (w 0x14c45c80f504aa 0xaec05e887d1282 0x496330889d0c06 0x4b424c81271171) (w 0x206407780b70e2e 0x6bc0be883b0f8e 0x250416680c1036a 0x494330896310fa)) (q (w 0x4962f68115085a 0x225c24483250291 0x45405e8c61109e 0x49632f8124824f) (w 0x228a096c17d0df5 0xae44c4412f817a 0x1b3c451814994ba 0x641e8836d0e12)))) (q (q (q (w 0x4bc0ec87170872 0x1cf439a86931376 0x107c15a80f511fa 0x25dc2ad85ed0c06) (w 0xaec055412f8072 0x258409381b902fa 0x22fc3d488a31226 0x15543018883025e)) (q (w 0x2ae01c89770ab6 0x153447380c912c1 0xe42aa88830193 0x2ae09289770156) (w 0x49608a80bd0671 0x1a4437785130e3d 0x180c328864b1816 0xe420f825501ea))) (q (q (w 0x30441d41278bda 0x133c26f887d1282 0x220c097c65f0156 0x2a2a0a6c03500d6) (w 0x228c05e84f309ee 0x3d415a85ed083e 0xd4097897682b3 0x5a603580390ab6)) (q (w 0x1ac09781590155 0xb746054159806a 0xe7431a87b714ba 0x3d415a85ed0c06) (w 0x228c12a828b02ae 0x59c20b84748303 0x258452e8c0b0382 0x17b401c88a311ce))))) (q (q (q (w 0xe7431a8181056a 0xad42f6860312de 0xa2c0ab803501ea 0x11240ac812500c2) (w 0x4bc05584c50072 0x534000803500d6 0x91c244406182d2 0x22fc47389610686)) (q (w 0x258424489548157 0x155445f80ab064a 0xe40b4806112ee 0x53401a806b025e) (w 0x25dc2aa80c880c3 0x4bc03080391106 0x12ba030c03500d6 0x3dc47840ab83ce))) (q (w 0x2ac2ad8603113a 0x32601c854d0a22 0x32444e812711e1 0x156c5e189c90156) (w 0x1ffc01c854d0a22 0x193 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139547600761561152),(1,1805979735667294212),(2,314472436500281526968836857887),(3,954862087519273109),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(10,54710128814497624928985140),(14,98964570349620),(16,515044718053547161499015979150),(18,1044931881915957381),(22,70126147164364328548991125),(23,71335183677961894102401192),(26,9334921743859576209432),(27,2821306996841672734539643785724235842528411701),(28,66527433515093),(29,108203214755541699262603271),(32,16644833400),(34,1416233448673656675450938572140052191968960529),(37,9150346227178059522133),(41,2821350553815690169752069893822463801869672468),(43,3166850113202627106908418604445470220431294481),(46,8265100717857529208985),(48,76471679380562311593394240),(51,1376313),(52,900812294652559497),(53,76471679074317536932200512),(54,2821381866107482700165095732431575712675569689),(55,544992185599828041),(59,6235476935654773530689),(61,9334921801040758481065),(62,105561639886912),(66,1040457421158686757),(68,109959552311368),(69,37222603058978762911321896711393214600),(73,125352849211489),(74,684608721716158485),(76,1072080858955935917306779172883),(78,309521886338974375509729124381),(79,4464535452037144928276),(81,5131927531707017290812697715671096),(85,574473093752453557095543177385),(86,6235476935654773530676),(88,9335183010916308336692),(89,1116958685332807753),(92,9335092938926110187689),(93,170160459376033757968297982934666850107414),(96,1013416031648293023),(99,1117018059967373385),(100,2152275111650374064114786053832116657585823769),(104,23112146920851569099385876835997753150846026326036),(108,139102516584605),(111,13208440776058035019846),(113,31133566489239492302766102),(115,84627943571735746252578835),(125,1139531664823124145),(126,7379382259649973657732),(127,212945636025492529259076435972),(128,76472675527316921807872160),(129,1139534413736255647),(130,67706081564503874487107636),(131,9335065917328345866399),(133,9076667382909313130665),(137,16912425057),(139,1121519459363487840),(144,6715317487940734992405),(148,123153826127968),(149,869298093518217373),(150,869298093987192865),(153,39190326541199315507580780537013566795643286134804),(155,98964570316852),(156,75564874335441879278280851),(161,981886983952621719),(162,307041168638452088749129244700),(163,8560320698774204096645),(164,762659319474357768217977626628),(165,95044010419382208240436718137709315305234449939218452),(171,1491011),(173,616561847306179115721171927094),(176,138546988843105),(178,136904767750198),(181,4624656817023669537657511744184340),(184,139101979844796),(187,702645112270397461),(195,107598678099294884866072612),(197,139103322202300),(201,477902285376272578382578032664),(202,3506505071890655281380902382630163422357140175828677957070344546568036377),(204,262472607989742583567708758041),(205,702645113209921557),(209,83571407331352),(212,8264843990133075779605),(213,139102986403949),(216,8560158547195238596744),(222,16643981409),(223,1013416031312748701),(227,1315106069726666756),(229,9335097462319832473769),(230,8449514115399096279176),(236,2393557092255555536843496365391880),(241,6752319077325906935860),(242,1139516820879040657),(248,846776247426293908),(251,702630817612669013),(257,75263897376242568776720536),(262,99135754568056224639754248),(266,12483674284),(268,1139516821348917417),(273,1135044006637437030),(276,16912474209),(283,13422796872),(285,8191178623676855869590),(286,262470492295739760873408970758),(294,106115355779217),(300,4340871461158526861009240978546834),(308,100067639189659),(310,84627500849874128328622087),(313,102762089250996398223433765),(314,11363464596172608667668),(315,119860593524904),(319,136905774579798),(320,84626873538978432130621448),(328,74659729681894429093699748),(331,6715326459403781218327),(335,104465886920854),(339,1121500773102297238),(340,106115691372716),(354,1270082716897075218),(357,959366238378991749),(358,9335065917328211648672),(359,106113543577661),(360,16712007863),(361,136899466346568),(364,869298093719552159),(370,76472859994753809337155614),(371,1116998269227958385),(372,9334921799391356649631),(374,139100905971886),(375,139100905914525),(379,106115557081245),(382,7221379653189542463486212480466964),(385,1121489222793691160),(389,2353026940507951205480501307015176),(391,1121496923871510628),(394,136899466231880),(397,1121523857007116342),(399,311992928795602618697247981598),(405,9187302802008508194966),(406,5132014188719394347099830604890262),(407,968374537145360519),(411,136904567087273),(416,1139531664957284500),(425,100064081944630),(427,15033376864),(428,116008275722372),(429,124804368744580),(432,107598567378292547061915721),(439,103367843486942513972305945),(442,117658348167263),(443,138555109081201),(444,1026937276964864197),(446,1026932878649892996),(456,105561640083520),(457,9335174025162362724533),(459,109957673000977),(460,1035941177416278150),(462,3445625765726124080235595550005454488379506708),(470,886400735609443500039457923119),(476,112709740839044),(478,51180409871725902642736388696281882644),(479,113809252466820),(482,120406322233476),(483,1032472521277227706945060118553),(484,124824616379946375282081811),(494,13872496542763148828725),(497,28412966877254317213392921),(500,108203214755541699263078479),(502,9076653868811560542377),(509,16040648878),(519,981897982155816976),(520,2271892347914856037619194541916176),(525,626464157919780223451028258966),(538,1531274456545656852),(541,20771479603946580317128939724305834004),(543,105561505800256),(549,136900540088422),(551,1540282755446259734),(554,29319661174406345270697992),(560,626465669077009695287204544542),(573,9187509989583680348329),(576,2352969988615760595333861085446152),(580,1040457420286312617),(581,12986944727088527310875),(584,3449173),(585,126941712488478997090025498),(586,1008928926910234782),(598,74961850249144416401670215),(601,1751936540138848260),(611,136905708314793),(612,119688342092277903713206338),(626,9335169517714511872120),(634,84628017358723585962909721),(639,9335178524913900683425),(641,2576145825548512370900123770863624),(647,1130524467044843668),(655,108203546837467422882717769),(658,487303957653347351237809703419572113162244),(661,1139532208941039644),(667,8744770122915042140320),(671,12617964804669589348377),(676,9334921796642577686697),(704,299617156656046268773577433113),(705,109959686594632),(713,307042983687519092713074475052),(717,130307430383788),(722,16644571256),(726,16040902862),(735,15436062822),(753,70126147096801536703266948),(756,100064081977398),(768,1139541013222080686),(785,1139540463197888669),(794,3467926510924654703377131268278102849885487124),(795,17115575225838181532014974427151409172),(822,16912425025),(825,1121521658252492872),(826,1769950938648330244),(827,1121496369216421942),(829,869298094457823392),(831,262468981064678267941168398340),(832,138546988941409),(833,1787965337157812228),(838,9924825742699498405954),(839,107598678076773038304157764),(841,3547445),(842,98963630596148),(849,9150148067694473830485),(852,106115691282591),(856,3514649),(857,3547417),(860,2454458795566247611678402633998356),(862,3416349),(864,3547421),(866,1108016912255041711),(869,3252517),(876,1783483730447679532),(877,1024065),(879,8052963399303364416785811996065796),(881,2531609),(882,3449141),(886,3383607),(890,3547447),(894,881448370657337264749968695332),(896,126033652947595385855451156),(901,9335183005420965167254),(904,3481929),(905,3514697),(906,7121109814474292248628),(908,14610298737421724516418),(911,126035018231867610875183154),(912,130568490055422470280331314),(913,954843394345042004),(914,792726454290939941),(916,16912466017),(917,19275672131039408277628379748389519372),(919,3514709),(921,1107986125795221654),(923,136904298528854),(927,1134987379439861884),(928,1139548708260118654),(929,1031427681043259561),(930,1112515014659842217),(931,794689),(932,12618036865013211799574),(934,80273342496894),(938,80273342496880),(940,963850593599782998),(941,287228386387037615004250775577),(942,626465669335268569740485009429),(943,626466576951970492645053243413),(945,3416421),(946,3481957),(949,3383655),(951,3481959),(955,136899466338400),(958,100063947661366),(959,1117012568181407864),(960,8560329705973257527465),(962,1139548159980830924),(965,9076667379610442629270),(968,136904298184776),(970,299617156655933670535884644372),(974,3383679),(975,35061985017088740197318676),(980,1139516820879122592),(987,160630891486083492514140395989268169138201),(994,56494542842846765292210624021519187972),(1001,124825649627337670324174870),(1003,1112516666678870180),(1007,14647012062339038109700),(1015,1032498818955718821412696924233),(1021,124825059254940277282226198),(1023,810733700538114069),(1025,574473397053909695618010652836),(1034,16912465985),(1035,881448370657337257603008897060),(1040,71637267518359673010102420),(1042,148569731631237256790002548756),(1057,76472970796818189708927124),(1058,15975272215088604815385),(1059,762606126775057607192802918405),(1060,247610980104290664207699984388),(1061,841834289289515617164657467412),(1062,138553498525792),(1064,139104060407987),(1065,12618036865012607426579),(1066,2109620692288900960889202582781972),(1068,2353014557480190524965911041089556),(1070,886400735498763035597402202185),(1071,84629271876933285769805832),(1072,2064505),(1077,1026930674659663941),(1085,106114684543133),(1092,9150409317707030757496),(1093,2353026940507877405003853953908809),(1101,626461740068109465145184551058),(1115,130870905874168127435481113),(1128,9335079442971306139816),(1135,13909097250749998596104),(1136,1324087980348203017),(1137,1026919679208005684),(1140,1040432131183288470),(1144,1026920778719633462),(1146,1116972980930379896),(1148,125357748330601),(1157,15237542093418975084594),(1175,9261310487124506099878),(1190,869283249305419806),(1196,8523817067),(1206,126456051982423),(1208,1135044010395533336),(1215,12618036868861838114889),(1218,9150431835156351197269),(1219,12618009843414641926169),(1220,11363577188362450542617),(1221,3383639),(1223,2393477854722759352341153754300436),(1225,30225580658762184805892100),(1227,8456708193),(1228,1540282755446104086),(1229,93694961032856553415680031),(1233,106115557138606),(1235,65977140707352),(1236,1121479876542005272),(1238,9150310206077084893214),(1239,2531613),(1241,12654988898856275050516),(1242,36573474423088291454156820),(1244,869295345208918173),(1245,3416405),(1247,11363739315200122454036),(1248,19275672069133640936976286897315938316),(1252,106115355779241),(1254,689132664120836148),(1257,103366241001619),(1258,1139548159443738805),(1259,3088693),(1263,16643973207),(1264,1139531664621707438),(1265,105015844151461),(1266,3416373),(1267,84931318742799567664070676),(1268,2793781),(1269,2924885),(1273,855784546259771542),(1275,881448370989392170525762625604),(1276,15906668685),(1277,1139534415481462938),(1278,136347965653057),(1279,16643981377),(1282,1139548159779184797),(1285,136347831435361),(1286,93091568128783305247465492),(1287,28317776302989068642133190450579977017154502541316),(1289,100617461989524),(1291,314471832406338143370275766292),(1293,119687567270473414545522717),(1295,9335097462319832735908),(1296,93696104730989123407880230),(1297,3514711),(1298,1139516821348982960),(1301,1139511323186667653),(1302,9335160511064878760114),(1303,12544222866021097578525),(1310,1400671166997774358),(1313,136353804632183),(1314,8389525601),(1315,106115489849489),(1317,106115489980583),(1318,933441851864529297840772775956),(1319,869298093920936096),(1320,8412616116498780954676),(1321,8412616117598292582454),(1322,126451958227045),(1323,103366375415972),(1324,1040433780048076967),(1326,11363577185613537116185),(1327,1031427681043259565),(1328,99136086640987943144570948),(1331,15033417793),(1332,2924873),(1335,93090424309049696622772249),(1336,38386530966984125631946777),(1338,2109568691251538281200733216997384),(1339,900799097895395409),(1340,756683907134595081),(1342,1040457421293019305),(1343,2793753),(1344,136896714539032),(1345,108203214796074095909396553),(1346,2810165),(1348,215426352397754669868924583958),(1349,2352987320683521464206593913700372),(1351,126451958227017),(1352,12138209819673881657352),(1353,990909030104334357),(1358,93998262389909286474366996),(1359,125356406153333),(1362,103367843513964111937658905),(1363,30830043577577798159613956),(1365,12544348967910376710169),(1367,7822122132367738052740),(1368,139100369068205),(1370,99136086640974748803342353),(1374,963857191877664901),(1375,106115624181920),(1376,1139540463198052540),(1377,881516070503235676836121051156),(1378,9150553435095270719608),(1379,74357239909522245437104278),(1380,1116958684661604383),(1383,12544240880419607183380),(1389,2353026940507877404993407586697224),(1391,287233222348656069942127542292),(1392,139101174472878),(1393,981897982156111924),(1394,17282012679044234912215606724978196488),(1400,136904767946806),(1401,869298094457749649),(1402,76473782476075430529114247),(1403,1139534413736370321),(1405,963880278937100359),(1406,1139516820744831124),(1407,124807187701924),(1408,136347965694072),(1409,16644022392),(1410,99136086640974748669059080),(1411,124806717800596),(1414,1031423832416747653),(1415,108203214782563847118823462),(1419,954848893111279751),(1420,9076653868811560345735),(1421,4990002658265853808802149428289682),(1422,8264952076524132671509),(1423,614092617205122999913261350983),(1424,9076870068535266418886),(1426,991297),(1428,160632553102207862073846506903507935895572),(1429,9298185943824139460677),(1432,103366241173637),(1433,16912466041),(1435,102762421323924269040902169),(1436,29319587378422851043532822),(1437,227806659411186194648897060872),(1438,29319587378422851043532808),(1439,1032498818955718821412696924228),(1440,1139546510713127093),(1442,232759024658426834214059188244),(1444,9076766464300138512543),(1445,869299739899117598),(1446,139102986404027),(1447,119860593524862),(1449,15033425985),(1451,1835073),(1452,767558489956262898957153460249),(1453,107599010140684363347304516),(1454,8265123243004034801777),(1457,1139516820879220884),(1458,83571407527960),(1459,2454463750953809414853244248834056),(1460,107598678076773038438522948),(1461,1139516820879220900),(1462,881448370657337264750505599044),(1463,38386530966984125564821529),(1464,1008928925903593630),(1465,99135754568056224505602065),(1466,74357461157846294518423702),(1467,13134604256868827963460),(1468,981902380337037398),(1471,2941239),(1472,15385107033861393260612),(1473,524947029663407545651055624217),(1474,711654505246302225),(1475,869298093987963025),(1476,9076798001593969074199),(1479,119860593524848),(1480,16912228417),(1481,7895918079571503816727),(1483,15436030071),(1485,767558491468895913001336619015),(1486,954848886466486293),(1487,12544240884268098854917),(1489,12544240884268099248148),(1490,11275329657),(1491,1376377),(1492,2031784),(1493,107598678099293235598630948),(1494,1067459227310989472),(1496,11275214913),(1498,84626873647068672082255894),(1500,84628386334138555909193748),(1501,99135754586077220420763656),(1502,92367097765961),(1504,1376353),(1507,13872496543862660440089),(1509,1835176),(1511,11275214945),(1512,12544222866020157857817),(1519,8560320698775009263765),(1521,2393596711475411674350242536931350),(1522,8701411239907704825711267949256729),(1525,31133566480230643780583444),(1526,139102986592444),(1527,99136086640974748669124625),(1528,1135023667215736916),(1529,1126035161941164083),(1531,138555109671032),(1532,1031427680908943508),(1533,762606126184779812882075762717),(1534,138551350993009),(1536,1139548159443738781),(1539,16711999657),(1541,11437373172956055117849),(1542,2924853),(1543,215427259092119380839597580313),(1544,93696437024583479422345241),(1546,1040435979809603750),(1547,76473782453540939986329746),(1548,1139548159443738797),(1549,6937351642940008279125071646613526),(1550,124825059254943575884357657),(1551,869298643810984093),(1555,84627500849877976820662289),(1557,93091568025198314727579668),(1558,13872496543862660702264),(1560,12581224458703797551160),(1563,138554371571901),(1564,84626873647068122326442006),(1570,2454463750953809414853244248834068),(1571,31133566520765789206003734),(1573,1044931881915940873),(1574,129659360427713059084247062),(1575,93391585839274183843061782),(1576,9335178526561893056684),(1577,107598678058758090038738980),(1581,135802303979684),(1582,810731503327289365),(1583,810733705034899477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c44e89630f6d 0x49630182b501ef 0xd4c068c2a901a1 0x78c60a41278c06) (w 0x225c0128205007e 0x155415481e713e6 0x49c15d889d110a 0xe42a6809f024a)) (q (w 0xad40ab80f6813f 0x209207bc6030516 0x8040be80e50382 0xaa40f387a913e6) (w 0x49601c854d06a6 0x492082c4610209 0x133c07b81050576 0x2e944e4809f09be))) (q (q (w 0xbe416a8ae10192 0x10b408a800705d6 0x27e17a82fb0ffe 0x4ca064c51111c5) (w 0x262c48586b10e5e 0x262437086e90dda 0x17b4301841f04aa 0x55c06488f101ef)) (q (w 0x144444189c90156 0x228a055c0390a9a 0x1ffc145815701ee 0x32616a82f505f6) (w 0x9d43cf896f0739 0x5f42f686030576 0xaa44f980e50f52 0x79c10081c11146)))) (q (q (q (w 0x32444189c9117e 0xe42a68ae10156 0x1ffc17582f905aa 0x18404f82f505f6) (w 0x2522030c03500d6 0x12a035c94f0aaa 0x257204fc9670166 0xab4051803700da)) (q (w 0x11201bc0350002 0x26b440d87c91592 0x1ea40df8af702fa 0xdc45d81bd1286) (w 0x23cc44f887f013e 0xde03080350002 0x7641d1839f1369 0x11607a82b50072))) (q (q (w 0x1bbc31a857d0e3d 0x114328864b1816 0x182420f80bd04aa 0xad401c855f0bda) (w 0x116145815701ea 0x143424481cb01a1 0x182454788f91172 0xe42b0854d10fa)) (q (w 0x14c4a0406d8736 0x11403684cf1172 0x21f444e82bb017a 0xd401b80390ac2) (w 0x73c401403580c2 0xbd42a680c7006f 0x184216839b006a 0x44b3887f0096))))) (q (q (q (q (w 0x21f401b894e808b 0x158417a839b085a 0x11401c854d0abe 0x25ea01ac061006a) (w 0x25da01bc0350002 0xe40308561006a 0xe4446a4035806e 0x30aa000c0350002)) (q (w 0x446c4037855e 0xd63348001806a 0x11643e8bb10001 0xba025c62f0c01) (w 0x1922017c6410bba 0x12e17786450096 0x97416540538976 0x1b62ae836080c3))) (q (q (w 0xda04fc5ef07b9 0xd4433f40378bde 0x2ae2fc88468147 0x2122059c60d10b9) (w 0x2bc04c40c9869a 0x2be30783ac8133 0x272068c5fb1499 0x1824002409d8bea)) (q (w 0x3de3068be2800b 0x1ae2082c0c30875 0x6440c94125816a 0x4be2fb87c4824f) (w 0x2ca099c30113a5 0xd8c56740b38aa6 0x80c2b988a8829b 0x242403b415995e2)))) (q (q (q (w 0x10b4169815882cf 0x153403b41598892 0x56423c8af11212 0x6620acc0450002) (w 0x107c12a85fb1216 0x2ee435588a30c22 0x5a64a380f50002 0x606489847f0fed)) (q (w 0x59e2a6857302cd 0x244c23c81690301 0xd40ad415982b2 0x56e08a8449085a) (w 0x56c0b4c4f10635 0x269a0adc00102ce 0x1140ad8181806a 0x15f4390415b82b2))) (q (q (w 0x302c0a586f50afe 0x107c12a85fb07c6 0xa2c0ab830d0c12 0x22320a5c0f50cd2) (w 0x19a40a5889308f2 0x56c0c080010c62 0x5a45ab415982b2 0x56e022800102ce)) (q (w 0x4489847914cd 0x2a2c1f7819482d3 0x63c3ad8c0f168a 0x423c8b56831f) (w 0x28140c788088327 0x11ec33985d50bee 0x64c48489030c4a 0x18c407a82b10cd2)))))) (q (q (q (q (q (w 0x18440b3841f085a 0x4186828b02ae 0x5640ad81690302 0x15f40b54159808a) (w 0x1da0adc0770af2 0x14fc1cf816796ee 0x1c9c396898b0eca 0xd8c2fb814d0902)) (q (w 0x5a615880f5083e 0x25bc4bb855d00ed 0x25dc2ab844a82d7 0x564000818180ee) (w 0x5920c7c96f008a 0x155c45c41938aa6 0x1dc1688165032b 0xb4445a41658002))) (q (q (w 0x15bc0ad416582ca 0x22720adc41f0a9a 0x18c40b2814b0cce 0x64a0a5c00102b6) (w 0x24e20b2c00102b6 0x2d4c00041938cd2 0x258c332893c832f 0x6862ab87f08333)) (q (w 0xc0a0dcc197031d 0x1fb403b81a109e2 0x63c0a581b908fa 0x52e000804502b2) (w 0x5ae4aa816b0001 0x5ac2ae80351281 0x59c216839b08f6 0x17dc0a6872d0eca)))) (q (q (q (w 0x64c000841f06c6 0x10b41cd847b02d6 0x5a43f540358002 0x59c00081650aa6) (w 0x17dc0a6872d0eca 0x596000841f06c6 0x252440882b10c6d 0x28140b288b10fd2)) (q (w 0xb4423e8c070baa 0x52c23d80350c4a 0x1140ac839b02b6 0x1ee201ac42d0002) (w 0x303413e414b882a 0x56e4ff800082b3 0x2dfc29d4035806a 0x59e3af87e882cb))) (q (q (w 0x31720b4c4150a0d 0x2f4451816b8cce 0x5ac3fb80350002 0x11fc0b5c0350002) (w 0x44b78180831f 0x65c0c780451226 0x20b5c16b08fa 0x11f44d4418196ae)) (q (w 0x11e427880350eba 0x204a0c7c18102d6 0x1fb20c9c7eb016e 0x154c071807701ea) (w 0x4840e0819302ce 0x17542ed8a05050e 0x2a423e862505a2 0x10b423d8001006a))))) (q (q (q (q (w 0x5ac0c08c0708f2 0x1db201ac18f008a 0x2cc2fb83631702 0x1dc2bd89571296) (w 0x301c0c780350a9a 0x40c0847908f6 0xd6022816b085a 0x56a022c2ed03e1)) (q (w 0x157c43a4035806a 0x2ef443640e390da 0xd459280008243 0xbb45a682148003) (w 0x1ae52a806a82b7 0x241a0b3c5dd0c89 0x21ba0b5c90d0aaa 0x6b44dc41818002))) (q (q (w 0xd1c12489e0831f 0x65e0f982148327 0x3ee1a280fb0695 0x76a0d0c56905a1) (w 0x6e61008025044a 0x143a0ddc2350429 0x20840b186470052 0xa625b819f01ae)) (q (w 0x150c3c086c507f5 0x186c32281670bc2 0xfc44440d783de 0x6c44f982a1004a) (w 0xbac570833b067e 0x12dc0f7861b01ae 0x1c6206bc1a10f52 0x114436f842500da)))) (q (q (q (w 0x58e02887b080db 0x114418b8427154d 0x18444c58c1d0ff6 0x67e07a828b02ae) (w 0x13bc1fe83f90a95 0x6862ea85dd0c5a 0x6c617d81af01f5 0x1fec0cf803d089d)) (q (w 0xa5a01ec98b01ea 0x301c441419f81ea 0xd2c11c8ae083a3 0x1a5444e41d78692) (w 0x2ae05f80aa83b3 0x6f405fc661132d 0x2bc16f831e837b 0x1bb43b582791816))) (q (q (w 0x47435686ab13ca 0x2d407a8255055a 0x2be284854f0bf2 0x11444cc85c104f1) (w 0x1ab435589e51316 0xaec07780b5023a 0xab462686f283c3 0x266a0f1c0f91816)) (q (w 0x7a618c80f9147a 0x306a0f7c0a91889 0x1e3c3c386f51316 0xa0a0f9c6030c42) (w 0x14448741f58392 0x84419841fb8f92 0x262c4c34203841e 0xc640f142098d56))))))) (q (q (q (q (q (q (w 0x84625f8c0083c7 0x84e45f82ad0fed 0x211210eca910751 0xdbc07b873d0c9e) (w 0x133c2848553070e 0x17340b2422b81ea 0x2e3a0b2ca89052a 0x82405742338c5a)) (q (w 0x3d405a8191023a 0x82602887cc815f 0x3ec42081ad08aa 0x207c25f82fb0256) (w 0x25bc46c8387015e 0x81412787cc815f 0x64410e804300a2 0x131c2ea8211103e))) (q (q (w 0x5944aa81dd0ade 0x183412a80f5015e 0x10242ab84770fee 0x25842398913070e) (w 0x113a057c8d9180e 0x1f344c581e506ea 0x87408e80510d56 0x86419541658892)) (q (w 0x3bc4208b4b0433 0x63a11ac8bf01ca 0x2d43e6881f049e 0x8d410e816500a2) (w 0x2bc45f87a902fa 0x10242ab84770fee 0x25842398913070e 0x2eaa057c8d9180e)))) (q (q (q (w 0x16c40ee87670e4a 0xdd407b8c4717ca 0x1443e681e5049e 0x10242ab84490086) (w 0x1f4a0b2c509070e 0x1c341388763030e 0x5941d48a750e1e 0x8d40be89550bf2)) (q (w 0x84c15687a9066e 0x155c2048387015e 0x11dc3fb84731226 0x25dc46c8c0712c2) (w 0x2f042788b57037a 0x454040af83b2 0x20640938bb482cb 0x17546058211060a))) (q (q (w 0x1cf426386f50d66 0x3d4156836f129e 0x11cc57d890d0456 0x454603895b0892) (w 0x13c45ab88d302ca 0x7645e080af0cca 0xc9c10c4127837a 0x61e07280ef1076)) (q (w 0x19d441d84270131 0x23843e386d103ca 0x46c024804f00a2 0x1acc45c88ef016a) (w 0x1f1c028820c8133 0x1c4404c8819035a 0x3dc39e87390b4e 0x14240c3844f188e))))) (q (q (q (q (w 0xb44187817d0a9a 0x59409388b90f52 0x11cc4ad890d15f6 0x133c33288d3180e) (w 0x2d5c0ec8bc1015e 0x2660de84f10892 0x8fc1f283db0115 0x166c0fe83430652)) (q (w 0x7d414189c9042a 0x192407d85e10c5e 0xbd45a0862513aa 0x2c41078c508117) (w 0x22c25e844303e2 0x17417a80d904d6 0x15bc2218392815f 0xbd405780b197f2))) (q (q (w 0x49e5ab88d8815f 0x6f45e084f1015e 0x178462840af8132 0x110c0228285041e) (w 0xbd406c808b097a 0xbd4058804580ba 0x2bc334866511a6 0x13c40de80991782)) (q (w 0x78204cc8730117 0x7ca057c4df02fe 0x2c607c84df0632 0x2ba06cc17d03dd) (w 0x4b462240af8c06 0x1bd415d80f51816 0x3e63018bc70f1e 0x1e52096c2b50161)))) (q (q (q (w 0x191440f82d5016a 0x63461341658422 0xde05a8036830f 0x141a0c7c4df03d1) (w 0x78c40d41e1935a 0x7be1c380f683d3 0x250a0f8c2f50e89 0x7f604581f386ae)) (q (w 0x1fda106c7410f09 0xe4446c420f96ca 0x2840a04219964a 0x1aa4040817b02f2) (w 0x2bc41d81a709d6 0xbac5708819113a 0xb5417c82fb05ea 0xdc44e40818782))) (q (q (w 0x49417240379032 0x49640c889d1172 0x207a0a0ca8f02d5 0xb5417d8795016a) (w 0x5c454980f882d7 0x177c31789c902d6 0x17bc301820d02ca 0xbec01b417184aa)) (q (w 0x69c0bcc10105aa 0x5c432f812d1076 0x1bd43498c0b060a 0x9ac2f78bc70f1e) (w 0x11c41078603096e 0xd020b8c1fd174e 0x228c2f582cd01b2 0x40c41d40d992aa)))))) (q (q (q (q (q (w 0x197c4a785eb025a 0x3d415a817101b2 0x11c41078603096e 0x207a0b8c1fd174e) (w 0x41c0df884109ea 0x6fc092417b917e 0x1acc0bd865f1172 0x17bc15d8bc70f1e)) (q (w 0xee2092c60304d6 0x1c2c0668b411632 0x97403d854900c2 0x22fc38a82f513aa) (w 0x186318820d1146 0x1c2c5a080cd1635 0x1ec2a48b63020e 0x22e417a89d504ba))) (q (q (w 0x494030865f113a 0x11c410784b702e2 0x1860fe8ba70892 0x1840b8c46d11f1) (w 0x16545a7406183fa 0x5940b5862d1582 0xa0a0bdc4b704aa 0xbd44ea81cf0bc2)) (q (w 0x228c0bd8124841b 0x834238820f0c06 0x7f425b8ba700c2 0x302c182817882f7) (w 0x20ec37a8693034e 0x2f1c092812d0f1e 0x5ec32f889d0bde 0x834238820f0c06)))) (q (q (q (w 0x7f425b8ba700c2 0x15842368912825b 0xe7c486417992ee 0x217c328846d089e) (w 0x1bb44c586b11816 0xdc05a86e10dd2 0x227416a82fb1032 0x83409681790cbe)) (q (w 0x83c07a84b700c2 0xde0fe8ba708e2 0x2b0432285950465 0x2bc172417b896e) (w 0xbec01b88191172 0x197c44e817b05aa 0x184106812d02f2 0x7f425b8471041e))) (q (q (w 0x6bc40f4037974e 0x2d41828bad00c3 0x2b0407c8c0b0b36 0x9543c7816b0dea) (w 0x3d415a80d90c42 0x25542f58603096e 0x228c03d8a24815f 0x83c0578125117e)) (q (w 0x1e1431789c908e2 0x7f401b83b7096e 0xa41be407b974e 0x20ec223881908da) (w 0x3e405880a9016a 0x7d444e82bb024a 0x253c56085eb0b36 0x272403d865f0102))))) (q (q (q (q (w 0x1e142ef85e10c5e 0x11c45d3820f076e 0xa60fe84b7006e 0x3e408080b500c1) (w 0x18bc60589c9060a 0x1e3c0b2816b0dea 0x17bc5e3812504aa 0x11c410786031146)) (q (w 0x12dc5d38029041a 0x1aa4080406183fa 0x165c058883b034e 0x2b042f782bb024a) (w 0x18432f8081113a 0x2e9c1078029041a 0x7f425b803708e2 0x16ac0f585428053))) (q (q (w 0x165c23682150282 0x59c2ea862f02e2 0x197c0408ac10c8a 0x83c014854d02f2) (w 0x7f425b803708e2 0x243a014c219174e 0xa443f403783de 0x7d42cd8ac080c3)) (q (w 0x12dc3c285e105ea 0x68428081d680f7 0x1e9c32a859f12ba 0x1ec44f8c0b0dea) (w 0x20f418c80611392 0x1fcc4ef84c509d6 0x25ec33388d508e2 0x18bc313844912e6)))) (q (q (q (w 0x12dc3c2862d0efe 0x1dca040c02903fa 0x167c28f8037116e 0xde48780f50a12) (w 0x152c0f183f503c1 0xbec52c85ab1036 0x2be46a82f915c2 0x2c60d781e91359)) (q (w 0xdc4ae80af0696 0x21fc4e4807b113e 0x18b43bf808108da 0x1e142ea85dd0c5e) (w 0x1fcc4a884b70116 0x25ec33388d508e2 0x1ee01481fd12e6 0xf4358804f023d))) (q (q (w 0x2d413c86e10dd2 0x3d416a82fb1036 0x40c43f403d84aa 0x25ec33388d509de) (w 0xa422481fd12e6 0x20603d83bb076e 0x2d4057ca9d1815 0xbec01e881b0ca2)) (q (w 0xf6156825505aa 0x2b041ed80b10a0d 0x22c2fc8037007a 0x11c43f9890f12a2) (w 0x1ec25b808108da 0x25cc4bd866711aa 0x29d201bc1fd0052 0x292c1208503163e)))))))) (q (q (q (q (q (q (q (w 0x8541a18051081a 0x166405489c90f92 0xd04317817d036a 0xb3456081671682) (w 0xdc44f82f513aa 0x1ec236890f10fe 0x11c43f984b701ea 0x25cc4bd866711aa)) (q (w 0x2c1201bc02903fa 0x262c388806d06ce 0x1aac35783830ec6 0x2d408d8a750d5a) (w 0x140c4ae80b9113e 0x2b240778051081a 0x6d44d6881b0f92 0x1843d481bf02fa))) (q (q (w 0x259c479808b121e 0x11c43f9895113be 0x25cc4bd866711aa 0xa401b88bb03fa) (w 0x20f201bc1fd08da 0xe1c0c7803d8206 0x1b615688d512f6 0x8440258a4f125d)) (q (w 0x206c1c081af05f6 0xab425b81e3031e 0x159401ec03d0a1a 0x243c4bd806d12ba) (w 0x83444f84710fe6 0x12b2025c4b711aa 0x1442068a750a06 0x206c3e480ef016a)))) (q (q (q (w 0x6fc0be81b5135a 0x22ea036c8d50f52 0x83444f806d0096 0x243c23887f300c2) (w 0x23540fe84b70116 0xa44b9897b0cce 0xde0fe846d006e 0x35c44f803d1175)) (q (w 0x21fc4ae8951041a 0x11c42ab855d0fe6 0x23544b984b7121e 0x199c01b846d0a9a) (w 0x7f4014897312f6 0x302c32880f68053 0x2ad43de403781ea 0x288c552883103ca))) (q (q (w 0x147c1c387710e26 0xf64398c071276 0xe1c059864d089d 0x1bcc51186f10ede) (w 0x1865ab88c88097 0x251c2cf804b006d 0x24ec4498509070e 0x3d44398c07008a)) (q (w 0x22c4a089390052 0x22bc01e8946806f 0xa423b87e7006e 0x22c48189411272) (w 0xd2201bc08b00c2 0x1ef435481a5049e 0x78c35581871062 0x167c3e9880f055a))))) (q (q (q (q (w 0x3d410881cb1126 0x175c0f88947070e 0x45c45787e70baa 0x15bc19b84770c4a) (w 0x240c01488c90132 0x22c4a080370a22 0xde014847316ae 0xdc045855d1281)) (q (w 0x25042ab8116807b 0xdc014808b007a 0xdc2398902806f 0x21da01bc0290116) (w 0xf643e886d0aae 0x234c46185571199 0xa42378036808b 0x249201bc1810053))) (q (q (w 0xa448b891f0cca 0x17443a4404b8002 0x247c32f892480db 0xa4040c92100f7) (w 0x199c492408b8002 0x11f43f14099918a 0x147c3b88a23154a 0x24640818925105a)) (q (w 0x448f8c071236 0xdc48f80990052 0xa447f804b0116 0x199448f408b8002) (w 0xa4000807a8133 0x20b41c3818e8163 0x301c081891b124a 0x199c48f40b38002)))) (q (q (q (w 0xab405988c5124a 0x223c23e88ab0fc6 0x2c4490847b066e 0x23fc045804b006e) (w 0x248201bc0290002 0x4058808b88f2 0xa602580370052 0x8604682270041)) (q (w 0xde40f81831081 0x2062025c1cf16d5 0xfb2046c8090ac2 0x179c2ec8ae10676) (w 0xaec05a8c448163 0xe1c42985248167 0x1f4c146853c8173 0x1dac05c40d78ed6))) (q (q (w 0x36c58640d99316 0x3de4ac896681b7 0x188207cc4650331 0x3e407b410191be) (w 0x3e61b1810481ef 0x3de49680f712dd 0x472082ca0d086d 0xf5c0384117817a)) (q (w 0x4b63058c10824b 0xd601a8b0112f1 0x28416481550279 0xf0420e413d82de) (w 0xeec3c241558776 0x197c49b41658c5a 0x31120b5c00102cf 0x5ac498416f81da)))))) (q (q (q (q (q (w 0x197c420416b8002 0x17fc08041719076 0x5ee014891482f3 0x22520c0c5611261) (w 0x27ca0c1ca5105fa 0x191419d8ae1027a 0x61e3168c16827b 0x63e1548b750429)) (q (w 0x29422d83991832 0x61c00580a10276 0x12c41e081a7035e 0x10a4316861d13f6) (w 0x1922050c4e308c6 0x2bdc0aa40a585f2 0x138c258850708c6 0x18b409e40a18142))) (q (q (w 0x191209dc0670962 0x13fc24b40b18162 0x12c431680670162 0x148c0ed413b8276) (w 0x3f409ec20503fe 0x79c4f98abd0c82 0xbe419d833f15c2 0x18b425889d50276)) (q (w 0x6cc0da81a70142 0x16b412140fd80ce 0x2af409e80590106 0xcfc57081e713e6) (w 0x191432082f90676 0x12c44ea83c10c36 0x6d40d380a10c5a 0x16408840838366)))) (q (q (q (w 0xa8455e8265027a 0xcfc57081e713e6 0x191432082f90676 0x3f4041811193aa) (w 0x28431684b100ce 0x21c207ec1b3034e 0x2840d381b30222 0x446014862d0962)) (q (w 0x444041802910e1 0x6040bc40838142 0x15bc43841118bde 0x48c35683c71252) (w 0x1894322891505aa 0x444499846f0c2e 0x240405a8051126e 0x224440687bb0fca))) (q (q (w 0x18b405084b113aa 0x3f40d981b502fa 0x21c2041c0830052 0x20c05080fd8f52) (w 0x4463d4886e8107 0x3f2041c0290105 0x28404181af0002 0x20c0d782110222)) (q (w 0x27241a140838c5a 0xbd42a4832c8143 0x2bd43ac40fd84ba 0xa7c2ea861d0136) (w 0xd0c1288a4b0542 0x97417a81d30552 0x2bdc5b18b6b0056 0x4460b389308057))))) (q (q (q (q (w 0x556014813b9266 0x2020b3c45d08de 0x4243c5408188ca 0x5e612e85491136) (w 0xa40b380811229 0x5e630e81788103 0xa8c0538321027d 0x1874132842b0212)) (q (w 0x17fc43584388303 0x1ac08081878b8a 0x66609186ad1376 0x25ec4ae80df12e5) (w 0x1aac3b5819912a2 0xd8c56d40df8246 0x257448785090aa6 0xc2c44b419992a2))) (q (q (w 0xaec5288895111a 0x1ae06f819900d6 0x15d403582251895 0x141432485890b2e) (w 0x18742318ac70702 0x1ffc3d4817d08ca 0x1414058406b837e 0xcf44c2806b0bbe)) (q (w 0x23a4151878b0676 0x1ae3d484650c3a 0x2c619d89f315c1 0x2c406fc5050c89) (w 0x1ae3d4806b0bc2 0x286131829b0141 0x2ca06fc0df0f51 0x1dfc5718b4f0bfe)))) (q (q (q (w 0x61c5e341998022 0x243c1b18b04830f 0x61c4a887c912e6 0x1d8c388878d0306) (w 0x1ab435786b11376 0xefc02f81838236 0x7fc2a680430332 0x165c2cc82250372)) (q (w 0xa7428286490b12 0x18bc4e483430552 0x2bdc232808301be 0x6fc3ff87a902fa) (w 0x2844c2810f01ca 0x41c0df818108ca 0x1e5202fc06b0106 0x1ed43e680a18bfe))) (q (q (w 0x2234050891281bf 0x2860fd80df00a2 0x60c54f85f712a1 0x940a088f481bf) (w 0x4f2012c54d0f02 0x4dc451413d80ca 0x4dc15d8278826f 0x29f406f41838bda)) (q (w 0x61e1b18b6881bf 0x127c21783c90479 0xf9c53a80570716 0x25cc004840d160a) (w 0x25740c389510b2a 0x1f2448785fb01be 0x23cc44f89ad1036 0x1d8c388813d0306))))))) (q (q (q (q (q (q (w 0x1aac35786bd13ca 0x94050811b0d5a 0x21442c4846308b2 0xa8412985e50a0a) (w 0xcfc570822d03ce 0x17c16a82f90676 0x60403580e5021e 0x5f40bc80070ffe)) (q (w 0x6fc08387a915ee 0x10b4041833309e2 0x1874040800101ee 0x144080402588ca) (w 0x83c3f940578ac2 0x61a012c02508ca 0x2c142c4870f0ec6 0x1442fb83630c92))) (q (q (w 0x24c4494892b0a0a 0xcdc60389010a9a 0x1ea423c86170c4a 0x17e0008af70f76) (w 0x24c4000865f1265 0x449b87e500be 0x3f202fc0250102 0x2d8c025889b0136)) (q (w 0x2cc2a682008097 0x9e413a85c70382 0xaec08e86ad13ca 0x76c132825880d7) (w 0x24cc30b83370542 0x79c0728abd00d6 0xcec19f8ae10162 0x17c2fd82d505f2)))) (q (q (q (w 0x5f405b804b1122 0x6fc08387a9101a 0x421680250fca 0x443840258102) (w 0xa82025c0250102 0x9443f405f9496 0x30c2035c04b08ca 0x21b443a8b370bfe)) (q (w 0x17b403387fd1106 0x9404087d501c6 0x28625d849900d6 0x192421c85890d1d) (w 0xb54058c9bb0ec6 0xd8c31085810f12 0x220c43688750bfe 0x1f5407185ed10c6))) (q (q (w 0x2040338c5f01bf 0x9405088d100d6 0x20403380de81c7 0x9405088d100d6) (w 0x37c054884281bf 0x28407182fb035e 0x57408681428143 0x2415480e10836)) (q (w 0x12c2168083001e 0x20400080250056 0x188c2cb8595035e 0x37e17d86450c5e) (w 0x57c0ae802700e5 0xfd422d810d0286 0x37c2738507082a 0x16542cb85df0c5e))))) (q (q (q (q (w 0xbec31181af0c8a 0x9e025861d0106 0x2e143d78c390f61 0x18843c786b3188a) (w 0x152a039cb97041e 0x1ca06fc50d032e 0x178c22d80e5021a 0x9d41ae81c10062)) (q (w 0x1e3c3c486930e02 0x37c2bb8b970c42 0xb5417582f900ea 0xfdc1fa806901f6) (w 0x19c2838121082a 0x1ac2f684650c3a 0x9c62f842d000e 0x401280a10056))) (q (q (w 0x12c27383b70102 0x40453c886c80d3 0x220a039c1210faa 0x6d403980758bfe) (w 0x17b4033806902fa 0xac0138c5f00d6 0x20400080250142 0xd7434983bc80d3)) (q (w 0x153431085810f1e 0x192416a82f9005e 0x634039402f8bda 0xbc2ca8011081e) (w 0x1d462f85ed0faa 0xbe422b818e8023 0x1924428850705d6 0x2e5c5a785950832)))) (q (q (q (w 0x12c30e80830bfe 0x1e52039c1b500d6 0x64c16a863f17e6 0xaa4090835906b6) (w 0x165c006800f0012 0x1cc3ea802f0b2a 0x20c0348011036a 0x1ac025861d00ce)) (q (w 0x284015802718be 0x218c0408001004a 0x401280a10056 0xac43140118102) (w 0x20400080250142 0x1b2c16f81c6804f 0x174421087190f2a 0x10d421b836506be))) (q (q (w 0x18843c480d11376 0x21b443483e70bfe 0x17b413b87fd1106 0x1ac03380f70106) (w 0x317c25c84990a22 0x28401580110976 0x9c0408001004a 0x1ac01281210faa)) (q (w 0x4ea008c04b08c6 0x1ea4233886f0002 0x11c400881b308fa 0x160c48940118022) (w 0x9e1a988be804b 0x196c4bc402b9176 0xcc097402f8052 0x12e5cf811d0246)))))) (q (q (q (q (q (w 0x19e31782eb0271 0x10dc01980190145 0x1a608e8123086a 0x10ac1328109014d) (w 0x22b400088aa80d7 0x1d6603886e80e7 0x19bc041c0291245 0x6bc17b83448143)) (q (w 0x1d603a891a814f 0x20a068c659123d 0x20e492891f0cb2 0x49a057c255015d) (w 0x1f62788b5700fa 0xe9206fc0291121 0x116a070c3e9070a 0x2a1429f40e38732))) (q (q (w 0x24620c809081fb 0x173424c81ab0a35 0x41e0a682d5086a 0x197c3bf846516b9) (w 0x49e1dc83c5077e 0x1d3208bc189022d 0x19643a64127824e 0x49c5bc80290e7e)) (q (w 0x49e1e283b9077e 0x172c2e485bd1115 0x2e3c00481268273 0x107c07e89888013) (w 0x4ee251897c81fb 0x26ec3b188170865 0x19bc4be413d8bee 0x12430680d88287)))) (q (q (q (w 0x92417b40d9809e 0x57e337894682bb 0xa44be846f12ee 0x20520bcc45f126e) (w 0x60622f89370052 0x4ae43d8c1f0255 0x5e6492817912f5 0x60e3c582630429)) (q (w 0xaec4df80ed189d 0x2fc0bc418f816a 0x64e492845d128e 0x64c49b80291665) (w 0x317c59d417982f2 0x224a0c9c4990976 0x228406f81d908ca 0xe2c1d3401d803a))) (q (q (w 0x7600e88a281bf 0x1d4c1d5811909f9 0x185c5a441198e1e 0x26e40ae8af2832f) (w 0x13c024868282bb 0x68630c8b208333 0x8201dc03b1735 0x8612481a500fe)) (q (w 0xe9a03fc3b716e1 0x283451741a59712 0x1d5c34980c30357 0x532061c7531376) (w 0x26ec1b1858b0d1e 0xfc39141b98ec6 0x6ea01fc09b0046 0x1d520ddc2c7043e))))) (q (q (q (q (w 0x10a451641bf824e 0xaa44d18a5e838f 0x2ff433688d28397 0x3540df41d397ee) (w 0x43f240cb8196 0x48443f40d58fc6 0x248400089328243 0x69c17a82e883af)) (q (w 0x76e05a828083b3 0x49a052c5990149 0xa240ea828504c2 0x49610d8124824f) (w 0x7d200ac26b0029 0xc8c03341d585e2 0x72e19281ca80cf 0x2eea0d8c4bb0361))) (q (q (w 0x17dc0c341e18abe 0x7962fb86fc830f 0x4f2057c2ad015d 0x17bc059413d86c6) (w 0x35e30780d68167 0xea0f4c5ed0201 0x4540c9403b8c1e 0x2e630680b88327)) (q (w 0x22820f7c00110c1 0x20ea0f8c7f5017a 0x24620fac82b0ac2 0x9e20fec9290002) (w 0x80612a82ad0bea 0x1874005810901c5 0xb0415f82928017 0x235c0da867a81c7)))) (q (q (q (w 0xadc45e82d50f96 0x215452e827d17de 0x1d9c2e886930e26 0x14246298beb0ed2) (w 0x66406f4211817a 0x108c07087190146 0x1d2206fc5c50842 0x22f210dc41f1366)) (q (w 0x11f43fa80f505a2 0x1db405c421d926a 0x8441e381c50e6a 0x7c407a80f31652) (w 0x14241c388f70fea 0x5405685f70c1a 0xb5423e888112d6 0x2cac03b88d70182))) (q (q (w 0x254c488888112d6 0x542378922802b 0x15a42b7895f12ea 0x220410e854d0ae6) (w 0x3bc4b84015926a 0x5649a8015107e 0x1f5c45e81c114b9 0x2cac2b78337098e)) (q (w 0x17ec05e843906ba 0x1cd405686931376 0x25ac3a485570e7a 0x22041118911083e) (w 0x248c23e84790fea 0x11bc4ba8935002a 0x1de05e814c802b 0x2b0a00ac4650029))))))))) (q (q (q (q (q (q (q (q (w 0x25e205cc9bb0ec6 0x2512060c01503de 0x19944be41138226 0x3064ba80c1128a) (w 0x235a0f8c68112f9 0x251202ec05d1722 0x174440421188e2 0x44a02ec21109e2)) (q (w 0x248c060893508ce 0x11ac4bc411380ba 0x248c06089350226 0x108c11e405d80ba) (w 0x44e21a84370842 0x10d40a683d50145 0x3c4136421186c6 0x1440c28b66843b))) (q (q (w 0x7409b889e8447 0x4de17a8344803b 0x72113c9a30039 0x2f7c144422b85ea) (w 0x3d431a422d95fe 0x8ce15685fb1816 0x24c211ac32905ed 0x196c4a0423988d2)) (q (w 0x24d40608922847f 0x90e52289748483 0x582122c65b124d 0x11cc4bb891f0002) (w 0x8e448684791282 0x7bc48f4161921a 0x8e6231846d1262 0xa4c071822f0289)))) (q (q (q (w 0x8e44b940e3852a 0x25020a2c90d02c2 0x5160b08145037a 0x6fa031c0630399) (w 0x2182084c10f0212 0x7bc492410f8022 0x8be32b81cd926e 0x8e625184a71015)) (q (w 0x22b2124c0290221 0x544a242518052 0x1ab424c80b084af 0x2c62fb81231676) (w 0x20320e8c65903a1 0x1cda12cc80b0002 0x74412dc0150052 0x746603887d180e))) (q (q (w 0x2f3a131cc0710f9 0x50a131c263180e 0x98c43941438cca 0x24520e8cc0703a2) (w 0x11f449340838106 0x4e404e42638fca 0x2762ae858b0956 0x7209cc55d0fdd)) (q (w 0x3d45c94265850a 0x9c6338825684db 0x26007800d0011 0x364648465118d) (w 0x29c2007c3970f8d 0xab44c742758312 0x474371820084ef 0xa060bf827d855a))))) (q (q (q (q (w 0x5600a8479046d 0x24a211bc659103d 0x2402142c83309d2 0x11bc23288ff0002) (w 0x95a00ac479002a 0x2afc0c142878cb2 0xa36179801c8307 0x21f4441865904b5)) (q (w 0xa3e2a78b5a84b7 0xa4e1b581c510a9 0x7212dc25b1795 0x18140b742959662) (w 0x1814076822282df 0x17344258a6e8447 0x26ec3c786930b9e 0x1a214bc0bd0f12))) (q (q (w 0x96c5d44069817a 0x33e067801c84b7 0x7214cc2a70039 0x72400e426184c2) (w 0xa0e141801c8393 0x7214dc2f10039 0xa2400e40d381a6 0x336066801c8513)) (q (w 0x7212ec25d0039 0x73c00e425f84be 0xa8e17f801c839f 0x72152ca570039) (w 0x9ac13442a79456 0xaae558801c84d3 0x72158c2ed0039 0x2bfc00e42b38e66)))) (q (q (q (w 0xae6583801c856f 0x7215dcb3f0039 0x275400e42bd96c6 0xb06509801c857f) (w 0x2e0a003c26b000d 0x316c00e42c384d6 0xb261358b1c858f 0x317a085c10b0039)) (q (w 0x1d0c00e42cb84d6 0xb36166801c85a3 0x72169cafd0039 0xa4400e42dd8682) (w 0xb8623d801c8523 0x72099c1330039 0x83400e4147828e 0x56e0ad801c841b))) (q (q (w 0x64a0eac1d50039 0x72c00e419384d6 0x7660ec801c8397 0x72065c0cb0039) (w 0x36c00e4127824e 0x17602e801c81b7 0x7209bc1370039 0x18c00e422d845a)) (q (w 0x7609c801c80c7 0x5c21c85d114dd 0x1d449041398032 0x24cc01a897a80eb) (w 0x9ae12a8bfa806b 0x9fa172c05103b5 0x27ac59b42e98cb2 0x19142c48499030e)))))) (q (q (q (q (q (w 0x2dbc41742ed8c86 0x245424182ef8206 0x24c2178c27f022a 0x11e417842e985d2) (w 0x21c40d8880d08de 0x24c2174c2e9126a 0x249a178c27f0cca 0x21c2174c2f105d2)) (q (w 0x24dc0d8880d05de 0xbc6237891505df 0xba449484c710e1 0x22b4131846f05c2) (w 0x11e42788929066e 0x20b4000882e84c7 0x1d4000892a85d3 0xbd61cd801485e7))) (q (q (w 0x25e217bc2b90a51 0x92403a42f98cb2 0xbfe00080c085fb 0x472017c02f12f5) (w 0x26ec082430193ce 0x3e2082c5fb13ca 0x24ca07cc5570a12 0x199449b430388fa)) (q (w 0xc1e4988303124e 0xc1a184c76518a5 0x28c03b430b8222 0x200417188bc80ef) (w 0x67c13688ac861b 0x9b607a827c833f 0xa7a13ec0291265 0x3340df41cb8396)))) (q (q (q (w 0x26ec139813c819b 0x9ce31d8434827b 0x12c408983e70011 0x26fa089c4990972) (w 0x38a187c09f13ae 0x1e543c7817f0dea 0xad404f830f02de 0xc0a04fc25501da)) (q (w 0xd0a071c00102d6 0x540aa43038406 0x96a0aac39b08c6 0x119c1244247848e) (w 0x41c135420f841e 0x41e1b187cf0596 0x354124c4650fe5 0xc1a189c20f02ce))) (q (q (w 0xc4c233831b8052 0x12ec0b4420f841e 0x5fc0c2881b0f92 0x2b820b4ca7102fa) (w 0x40c12d40218042 0x25ec0b4883d0627 0x59c0eb892109ce 0x11941784169841e)) (q (w 0x78c49242f18002 0x964107816703c7 0xbc423281b1122a 0xc76107816902ce) (w 0xbc418e83131059 0x5a6107816702d2 0x1f0a18ec16700f6 0x13c4089852b05ca))))) (q (q (q (q (w 0x291c10e80fb017a 0x1e2416a86b31376 0x158461687950f1e 0x17bc30282ad04aa) (w 0x83c18e80bd02d2 0x15340d081408227 0x1f1c028818d0202 0x206420a83f707ea)) (q (w 0x29720d0c4e70a0e 0x21f40a0835d010a 0x1ab4080819313ca 0x1f1c02881db031a) (w 0x181415681551032 0xc7405e81690bde 0x845234085841e 0x44c0d08085082a))) (q (q (w 0xab41db81550362 0x83c05e85ef0c0a 0x5c40b4831d02d6 0x15c41d402182d2) (w 0x5f40da81a70f62 0x17bc30282ad0042 0x83c18e80bd02d2 0x2ddc5b680768043)) (q (w 0xd8c14b81c5027a 0x15e3c487631376 0x1de4aa865f129d 0x1e3c359821d00ae) (w 0x9546168795061e 0x2f42f78605055a 0xc741f3820f0042 0x55401088f902d2)))) (q (q (q (w 0x7ac029402182d2 0x14340bf8547011a 0x5045388619072a 0x158443e88f912ee) (w 0x5ac10781550a9a 0x14e0108169063a 0x5fc20a852b0a0d 0x88c0b787c302fa)) (q (w 0x139c0108053013e 0x13c418e816b017a 0x83c15683330c62 0x860b485ef0c0a) (w 0x55401081b11011 0x63452387b880a7 0x20ac12a879505aa 0x17bc3028909013e))) (q (q (w 0x18c4199820f017a 0x5540b4816711fe 0x4ba02bc0530042 0x3a43ef89931436) (w 0x40405980330272 0x1a4c4dd805300ae 0xc3c3c78789042e 0xa2c0ab8c2d0f2a)) (q (w 0x181415683e704aa 0x2f40b489090bde 0x59c0aa802111fe 0x40c0904053841e) (w 0x52c28340578c3e 0x29c425d81af030a 0x244c02b882b0586 0x23fc0b584e700a6))))))) (q (q (q (q (q (q (w 0x59c10781690042 0x92010c1550516 0x2404232890f02aa 0x2402012c1550002) (w 0x23fa029c02908ba 0x960aa8053004a 0x14e4fd8269038d 0x40c046818f03e9)) (q (w 0x165450f86230382 0x143430c80530012 0x55414588f90282 0x1fc412d854d0042) (w 0x15e012856108ce 0x156402b816b05f9 0xa44984057804a 0x942b0805708ba))) (q (q (w 0x206c5b7883c80af 0x1dfc2ca86230206 0x1864286897b00a6 0x25cc090855712ba) (w 0x119c14589210fe6 0x84012805708ba 0x15744a8405382aa 0x94232897300a6)) (q (w 0xbc448f405380ae 0x11bc0fe80d50aba 0x15c01280c708fa 0x78c12c402580a6) (w 0x6c400080d505d2 0xf4131846f0206 0x14c0aa81d108fa 0x14c13e80250a22)))) (q (q (q (w 0xb2c3f1402580ae 0xa5c28d403d973a 0x1d8c415883306c6 0x29c44bd40538f12) (w 0x5f44d680579242 0x21619984f108ca 0x2364fc80910b35 0x246322862d0011)) (q (w 0x10c101808d0b2a 0x188c17d811f068e 0x1f2440d86b1049e 0x6140bf825b0de6) (w 0x3b44bd8057025a 0x1394490883d017a 0x21415680210516 0x924189846502ce))) (q (q (w 0xbec13587ce8087 0x2a40a6405785aa 0x146c2e681af1042 0x16543f48363020e) (w 0x26ec25c86490b12 0x15c3f087890ec6 0x18843c786930fc6 0x94302815502ce)) (q (w 0x22042c5ef055e 0x15c042808d8316 0x1e3c34980210fc6 0x181415781670c42) (w 0x1da02bc0250bde 0x19242c4851b0b2a 0x262416a84350932 0x10e42e6878f0d26))))) (q (q (q (q (w 0x1e243b189bb017a 0x17bc30282af0c42 0x10d424c8091004a 0xb543c489bb0042) (w 0x15c05e86931312 0x181415786210f1e 0x1de02180250bde 0x262416a80210119)) (q (w 0x18843c7869300ae 0x942f78605055e 0x69c28340858086 0x255409682851066) (w 0x12e4324859507b6 0xb5437a8449010a 0x1e3c34980571312 0x17bc30282af0c42))) (q (q (w 0x1922042c043004a 0x592046c4b90a6e 0x13a404680090962 0x242404f4009834e) (w 0x1d8c28d805306c6 0xa5c28880bd0f12 0x17bc15786050c42 0x14c28c807680a7)) (q (w 0xb5404285110012 0xccc3188a5d1312 0x18843c786930042 0x17bc30282af02aa) (w 0x1ec0218057004a 0xbba004c1670086 0x59c00480d50002 0x260b3800902f6)))) (q (q (q (w 0x2423380e302f5 0x5ea004c00908e2 0x6cc07182d301a6 0x992010c00908ce) (w 0x58c41540258456 0xf2c20080a28087 0x10d40a68047009a 0x1c4c39781e1074a)) (q (w 0x1fa41b185210ece 0x17b43f087ed0f5a 0x7a40b78042808f 0x18142f68047056a) (w 0x3b41b18ae48087 0x20f448781fb12a2 0xe0402187f31036 0x26c102845b0a9a))) (q (q (w 0x19406e81c11496 0xa5414189c902b6 0x1784317858903aa 0x2a458b85d50bbe) (w 0xb7415f8649041a 0x6d40d385050a02 0x8ac166817d035e 0x2040048465085a)) (q (w 0x10e12d81550042 0x554023c2e104b5 0x10b4004816b03ae 0x2b92026c0430102) (w 0x6d40e087bb00a2 0x96c2f082cd0506 0x7f41b1855305da 0xba40cf8259009a)))))) (q (q (q (q (q (w 0x74449581d90362 0x3540b5890103ae 0x20421680010086 0x554004822b0042) (w 0x12a406f40098516 0x48c59b814d009e 0x1acc3b587130e5e 0x154c3b487610ece)) (q (w 0x10e05b83630a12 0xd8c2a983090e59 0x1f9a026c5f71746 0xb4412d40538346) (w 0x1962a9818680af 0x1de07480f10965 0x1ee45581ef1159 0x2061db83c10985))) (q (q (w 0x21600480111159 0x199c33288c7124e 0x96a046c9371262 0x195c02e4091840e) (w 0x27e0e4825a8137 0x250a059c56f04b5 0xc2c4a3846b0252 0x31e335805c816f)) (q (w 0x2da06ac1cf04b5 0x3a05bc30b08ce 0x11ac0de400f94ee 0x278a05bc0b70616) (w 0x37e1a5834504be 0x2da071c1ff04b5 0x40e02e81018052 0x57a083c23f12ed)))) (q (q (q (w 0x40e08181070cb2 0x2482089c449045d 0x44e2248113006a 0x40c0d980df04c9) (w 0x7bc01a40df8512 0x44a01ac0b70892 0x8ac02e80b708e2 0x96a081c47d01be)) (q (w 0x19644a341139392 0x37c115805d0206 0x37c115805d0cde 0x8ac083805c8243) (w 0x37e090810301be 0x2b601c89670159 0x172081c10b04b5 0x8404d41078cb2))) (q (q (w 0x2dc0f7810f1156 0x11240e680df01a6 0x8605b80df01a6 0x26e010847d12f5) (w 0x42e010847d12e5 0x2dc22481d7020d 0x42c04d802101a6 0x512010c47d01be)) (q (w 0x155401c409b8736 0x2dc23f80ac820f 0x153c23f8950815b 0x18c05b8107015a) (w 0x245a031c09b04b6 0x34c04d80630142 0x18e01080b701be 0x245c080865b00b9))))) (q (q (q (q (w 0x249406f80d30042 0xbfa050c0df01a6 0x8405b80a102be 0x2dc05082ff0cb2) (w 0x17cc11c8a16815b 0x33c054894105fe 0x8405080df01a6 0x2dc0568315070e)) (q (w 0xe2056c0ad12ee 0x14b405b890f0282 0xe605680a100c6 0xe405685591415) (w 0x1a8c05b80a105fe 0x2b405b80a105fe 0x18c037894280c7 0x8405080ad0072))) (q (q (w 0xa40634021816e 0xd401080b700ea 0xd44e680df01a6 0x16fc02e403581be) (w 0x187c22480d305e6 0x8406f803503a2 0x4ac12d4021816e 0x22fa01cc827006b)) (q (w 0x29143bb405d8cca 0x2552031c7770cde 0x11ac183406f813a 0x18e031861f05fe) (w 0xc6a03ac1f104ad 0x27603a861f08d6 0x2492050c063123d 0x18c04e80a10cb2)))) (q (q (q (w 0x2762b9825a80c7 0x24aa031c47700c5 0xa2c3078a4303a2 0x974197825a8143) (w 0x2de0f6825a815b 0x2582063c09f0549 0x25f44bb8955051e 0xb941e68410819f)) (q (w 0x8f431e8b29074a 0x135c26d86290cb2 0x3ac077897f1696 0x262c388879b01e6) (w 0x1cb43978adf0d66 0x2aac25587310e4e 0x22d40ab8801061a 0x3042f9841f070e))) (q (q (w 0x17a457840d3817a 0x86c12d8a530ade 0x13c4069803901de 0x17cc0e888b312da) (w 0x22ac0ca80bd0182 0x22cc3ec88ad00e6 0x119433b847908de 0xe627881d108fa)) (q (w 0x94445e866b1171 0x28201cc0391176 0xa404640738c22 0x19e13380668143) (w 0xbfa060caab05fd 0x6b40ae40d38cb2 0x2e215800a81bf 0x30a075c5fb04d5)))))))) (q (q (q (q (q (q (w 0x31414940c38bf6 0x3ce2fb81b8818b 0x8ca080c5790421 0x107c05d4107817a) (w 0xd8c17f85f30aa6 0x42e125825a8177 0x96a087c24f04b5 0x7e412d41218ae2)) (q (w 0x16e02d825a8253 0x96a02ac05504b5 0x79c12d405980b2 0x4e62a982ec8257) (w 0xf1a034c5fb00d1 0x2f41b1806504e6 0x32209ec7631376 0xecc245812f0742))) (q (q (w 0xcc00186b7026a 0x100c0384003812e 0xc264820b09fa 0x2f4451783d30146) (w 0x262434c86e90e5e 0xcc07f84b30d06 0x30c08286ad0246 0x2622001c097017a)) (q (w 0xc07f8153135e 0x41435681230066 0x1caa001c097017a 0x6400989c10ba2) (w 0x6aa009c5fb002e 0x54435f84910dca 0x1ab409180130006 0xe05e85fb020a)))) (q (q (q (w 0x8c402584d30ca9 0x12443728a210292 0x1aec35f86ed0f3a 0x1952009c317017a) (w 0xf4c03484c90b52 0x1bd44dd87a717a2 0x14448340178dde 0x24ac52384690f82)) (q (w 0x6f40e888cd106a 0xb5400b8a2103be 0x182c17182ff05b6 0xb5c16f86d9062e) (w 0x195200bc0bd0246 0x1bd43ce8a210462 0x123c03487310e4e 0x53c09a83b30762))) (q (q (w 0x182c05e8013002e 0xb7c36c83170d6a 0x21c27e401385ae 0x5e34d84c900e2) (w 0x5c1e7864b09f9 0x26ec3608753029e 0x172c16284370e62 0x2f42fd81230026)) (q (w 0x1952009c6b505be 0xda42e582310992 0x2f445178a211326 0x26ec376879d04f6) (w 0x4c35686ab13ca 0x1dc36c86c9062e 0x3c430582550fbe 0xb5c05e85fb01d2))))) (q (q (q (q (w 0x27a45cf401385be 0x5e12a82ad0156 0xab40c880130005 0x18c3f5400381da) (w 0x19449c401383a2 0x6604e80b31206 0x1892019c0291289 0x354160404b8166)) (q (w 0x1c6429819880d3 0xb5417d80eb103d 0x21e05f835680ef 0x25e00480111151) (w 0x231400480111155 0x240088026813b 0x192013c0870432 0x492043c70f0ec6))) (q (q (w 0x54c098801b0d1a 0x9c430401b82a2 0x8841128090804f 0x2dc02a80e28157) (w 0x2fe15180c6816f 0x38a061c36913ed 0x442063c29d0376 0x91c05340c983de)) (q (w 0x45a053c1af0692 0xadc01640e981da 0xa340658126805b 0x15402d81be8197) (w 0x16e0fb892480ab 0x1c62075c12b15c1 0x48c1d28199070a 0x39e356870f01ce)))) (q (q (q (w 0x27f4078c46516ad 0x46a078c0f112f6 0x3fe356870f034a 0x20ea082c07d1191) (w 0x17a088c8b904ea 0x1854025405f864a 0xa7c0758644822f 0x65c193810d0bc2)) (q (w 0x16240438b728237 0x37c32481238f8e 0x20644a7836305f6 0x1264332814512b6) (w 0x1854312854d03a2 0x67407d4125894a 0x199440c811105f6 0x45c04c84a5024a))) (q (q (w 0x3c422f81050932 0x29a400c41178346 0x19243de858917de 0x74449d82fb01be) (w 0x2cc49c83630a9a 0x2dc01881be824b 0x294112805506f2 0x4fc126821500d6)) (q (w 0x18bc4fc81b700be 0x191432480fb0bc2 0x1894059816508d2 0xc6003811b0c2a) (w 0x38c00c81c102b1 0x94c42880550b12 0x1ac1a482a1036e 0x4fc123812b064a)))))) (q (q (q (q (q (w 0xc416a82eb15c2 0x1f9c08d8125000e 0x250416481d11276 0x11a448189170bf6) (w 0x185431280b302ca 0x5f4538894c800f 0x62018c2fb01f6 0x3ec2c4817d0086)) (q (w 0x24ec472893d0c92 0x10e059893903a2 0xec54181010031 0x1bbc3b687650e5e) (w 0x26241e386e70dd2 0xc4407804305aa 0x22bc12a82ad018a 0x2cc49c8509000e))) (q (q (w 0x11a431289030a9a 0x245c16489410c0e 0x41408b87e71276 0x744078849908be) (w 0x128c48f40198c2a 0x117c426866512ea 0x21c5f740198032 0x19243e685890063)) (q (w 0x21ac4aa82fb01be 0x2584492805b1226 0x11a422f81d10932 0x185431280b30a9a) (w 0x6b410480b08077 0x3ec489886b02fa 0x22fc156805b05f6 0xec49280bd12aa)))) (q (q (q (w 0x1894234854d0166 0x126446c897708be 0xee3fb80f10c2a 0xec22f813b1249) (w 0x10400c89470032 0x2400888ba8033 0x235401dc3770023 0x10e4b9801901e2)) (q (w 0xaa202fc0d11249 0x10a035c9b90216 0x10200cc01908ca 0x64031801908ce) (w 0x283c00f8a5c8033 0x108c16f89e50dda 0x1ab43558311062e 0x47413b83011516))) (q (q (w 0x95405a81911672 0x7e2fd860f055a 0xc9c14f80eb0685 0xec0204043821a) (w 0xee4ff88d512e6 0x206400b8003003d 0x1fc44ad891f12c6 0xa2c0ab80930cca)) (q (w 0x9e416787bc8007 0x1cc4359869305ca 0x203c49c8b370bf6 0xc3f38903122e) (w 0x14a00bc255007a 0x5e0e88017055a 0x14403b8a470f99 0xd8c3988b3d0d26))))) (q (w 0x244c492881f166e 0x1fdc4aa89470426 0xa7a00bc28b002e 0x43419380430252) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,313097664865400375698960621111408570327093),(2,38386604889070060102393887),(3,344407132089163040354324069069755146567733),(4,139103321989175),(5,69521425950597087592112275),(6,1121501866774675520),(7,109960827248721),(8,1139547060267655288),(9,16710942744),(10,16711950408),(11,189339823255116683450948110448197338709709241826336821),(12,118205553811509),(13,212523987742980980700956184073507477238047535863595024),(14,1032498816446948111641043607604),(15,9335101958220663939231),(16,12953264180),(18,1139516820543406132),(19,121),(20,2072663),(21,16644489270),(22,574473397053909695616869638196),(23,136347495702615),(24,18777536198221792823011383904259219473),(25,123153624596567),(26,12953313437),(27,711654511488016417),(28,68009973429086182422528053),(29,2031736),(30,954848893110493205),(31,954846144130785364),(32,16644833400),(34,1035937878343753792),(35,1121522215525351476),(37,16712122597),(38,31133566511757490439618580),(42,9799082121),(43,125906699345972),(44,13490004103),(45,954848891366023261),(46,100063142223926),(47,14228103252),(48,15033958496),(49,2039961),(50,13134568225872584286281),(51,1139516821147476115),(52,125906363514932),(53,869299743725191325),(54,12618036865012607639574),(55,4624701388305581982458121143361565),(56,983027758150590121552694681609),(57,14362271799),(58,16913473660),(61,963886880704634934),(62,1572961),(63,123160269267102),(64,1008927826794635420),(65,14363033684),(66,1139534415145738326),(68,109959552311368),(69,1013426477880770644),(70,16980295766),(72,127555161325704),(73,125352849211489),(74,684608721716158485),(75,1139534414206214216),(76,116556756164692),(77,1646704),(78,1139534415010627648),(79,11611185204),(80,2072790),(81,32039670540121858879045636),(83,123708011692189),(85,130307698565256),(86,118209782014004),(87,287228385538451353318900047892),(88,344396994291511358907840389316977233133576),(89,16712016101),(92,126034354072502719557697556),(93,3800484190580992712726),(95,139100503253044),(96,1531271707766267929),(97,881448370989392170525762691149),(99,7047507517102942773384),(100,14362288213),(101,8449478066807713439796),(102,959348643239854132),(103,13135216814046437163076),(105,69826572378197),(106,15369281588),(107,1022571721747150195295640870967),(108,68623504908040331697814292930874253321),(109,1031441424602669108),(111,106115154288785),(112,7261914762440218286556985017573444),(113,96768164659336),(115,20890844431307649323956930648073133942990778014541640984895508),(116,693275741587137333050879500313),(121,1032479775865302696978226421780),(123,876630),(124,309519165776233371479642120221),(125,1139531664957341856),(126,26297272838395678129823769),(127,4638889876033857937949929208246959581264248840),(129,1107991623890296884),(131,19608263120859801332292529906728214553),(132,118209782145156),(133,12953460909),(135,12953460881),(136,450657931555730649128192352281),(137,12953534641),(140,69121965391603185937408012434232778777),(144,15638241481),(145,322611612216861190119716377227161049268249),(149,12282355879),(150,11437553313092724842521),(153,139098758209588),(155,1139516821348810804),(156,5132068656566829313473156024082457),(158,8458074320866134392080423404871705),(161,16912359521),(162,917576),(163,8560320698774203703348),(171,1491011),(176,16711024712),(179,16980386005),(187,702645112270397461),(188,1032276),(189,139102583947348),(192,136903492878401),(193,74356059205296692323942550),(205,702645113209921557),(212,8264843990133075779605),(222,2031713),(223,9798992004),(229,8449478081103512387636),(232,2040039),(233,16913465536),(235,1139547059529613432),(242,107598235323386772274618404),(247,8120885333),(248,16912449633),(249,16644833376),(256,93091900066591091609247764),(265,819738703521325109),(266,12483674284),(275,106115557081140),(276,16912474209),(277,139101174472756),(278,8560320691626505961524),(282,869299744127836317),(283,85770296500252),(285,8191178623676855869590),(287,123153826160752),(288,138552828133500),(289,16912351329),(290,1008923972799012950),(291,12953460911),(299,138555176222816),(300,1139528367697264668),(302,12282388532),(303,12550823988),(304,12013690932),(310,309511306171778702873188311060),(312,1135044002879111233),(318,139104865665144),(319,136905774579798),(320,2535449769885858562826891715330068),(321,103366039732276),(323,1135044003818774624),(324,103365100077108),(326,106115556941876),(328,74659729681894429093560372),(330,103366039478324),(332,1121500773102043188),(333,106115557072948),(339,1139511321575858228),(341,139100100599860),(344,139100905914420),(345,1107986125392363572),(347,124807187562548),(348,124805576818740),(349,1032498816114906718314271637556),(350,1139516820878950452),(351,1139548159443738676),(355,135802303840308),(364,869298093719552159),(366,1139531664957014068),(370,84627500849889521961213969),(371,1116998269227958385),(378,16711950537),(379,8560320682279046381620),(380,1135043454063018097),(383,8322211925),(384,2352908083755225069485065934913556),(385,7121289989249203282078),(387,117658012811350),(460,1035941177416278150),(538,1531274456545656852),(543,105561505800256),(551,1540282755446259734),(584,3449173),(585,126941712488478997090025498),(586,1008928926910234782),(713,307042983687519092713074475052),(717,130307430383788),(722,16644571256),(852,106115691282591),(856,3514649),(864,3547421),(877,1024065),(890,3547447),(904,3481929),(916,16912466017),(919,3514709),(931,794689),(932,12618036865013211799574),(945,3416421),(946,3481957),(949,3383655),(958,100063947661366),(965,9076667379610442629270),(968,136904298184776),(1003,1112516666678870180),(1062,138553498525792),(1068,2353014557480190524965911041089556),(1077,1026930674659663941),(1085,106114684543133),(1206,126456051982423),(1215,12618036868861838114889),(1221,3383639),(1245,3416405),(1264,1139531664621707438),(1266,3416373),(1328,99136086640987943144570948),(1343,2793753),(1345,108203214796074095909396553),(1367,7822122132367738052740),(1378,9150553435095270719608),(1389,2353026940507877404993407586697224),(1391,287233222348656069942127542292),(1394,17282012679044234912215606724978196488),(1409,16644022392),(1415,108203214782563847118823462),(1419,954848893111279751),(1435,102762421323924269040902169),(1451,1835073),(1452,767558489956262898957153460249),(1463,38386530966984125564821529),(1465,99135754568056224505602065),(1475,869298093987963025),(1489,12544240884268099248148),(1525,31133566480230643780583444),(1526,139102986592444),(1527,99136086640974748669124625),(1528,1135023667215736916),(1541,11437373172956055117849),(1563,138554371571901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722853 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7c45c805d115d 0x117c2328449002e 0x5e30a86250096 0x20c2001c1d10005) (w 0x1f9c48b880f16de 0x29fc07440038006 0x249440f8841166e 0x25544a382131226)) (q (w 0xe14580030fee 0x18ac21081310925 0x146c27e84050b26 0x1c443b2875301c2) (w 0x26ec24881c30ed6 0xd8c26a87270e5a 0x2cdc3038509009a 0x51440c883b0312))) (q (q (w 0x19943f8895b11de 0xf404c85fb0126 0x43c02a80e2803f 0x7940ee87bd0382) (w 0x1d940058b0f17de 0x20424a876b0e22 0x142400387270e5a 0x2cdc1b1859f0c0e)) (q (w 0x25044078939115e 0x1f9c48189171276 0x119422f81d1003e 0x18942a6804b0c62) (w 0x9bc07340078c2a 0x13f41c2801b0996 0x29845b9851b0186 0x1b0438887650ea6)))) (q (q (q (w 0xd8c398872d1376 0x142402685f90812 0x207c4208037166e 0x23ec4bb8913124a) (w 0x1fdc4b08955128e 0x5c00180f7000e 0x112402586250a9a 0xf4232861503a2)) (q (w 0x1f4006400388be 0xb62001c4490006 0x1e43d819d0216 0xa2c33281110fe1) (w 0x46402880b08017 0x62400787c71376 0xd8c06f8ba309aa 0x51445c80951076))) (q (q (w 0x24c00586650fe2 0x18942a680070132 0x117c30a82fb0096 0x1ef2005c00300fa) (w 0x4b45f788af01be 0x1cc439686f50e22 0x24e44188363086a 0xbec2ab804b000e)) (q (w 0x245c49d8941017a 0x2c3f388c91206 0x119422f861503a2 0x43c5c3400b8006) (w 0x2dcc007c7cd001b 0x21ac5d1872d0e22 0xbec2ab804b12aa 0x25dc4898925017a))))) (q (q (q (q (w 0x1fdc4b088d9128e 0x18540e880030016 0x645ab846508be 0x8a4001c03b08ca) (w 0xc01d8465109a 0x2c39489468017 0xe01d84650006 0x2522005c1430485)) (q (w 0x29a00bc5570aba 0xea00cc1af00d6 0xea001c00308d6 0x24ca001c00308d2) (w 0x29a00dc003005e 0xbe2003c007046a 0x25cc00d89430022 0x25cc33388d512f6))) (q (q (w 0x2d4140401b92f6 0x1b413c401f85c6 0x1ab435589e51316 0xcfc4f0402f823e) (w 0x4446a4037848e 0xc050401192f2 0x250414389468077 0x2e00d803b0016)) (q (w 0x7c201ec0630fed 0x196401e40438052 0x176237801a80a7 0x24a4035c27f0095) (w 0x17448a80f90cb2 0x23449a81d11256 0x24c4480801b0006 0xec12b405d8006)))) (q (q (q (w 0xee00d800b09e2 0xd2408786590f99 0x224172830102fa 0xc1407a82ad04aa) (w 0x1ba435885f5015e 0x1b617180b50402 0x1d2c21285a109c1 0x35c00f8659089e)) (q (w 0xe1c01780710e92 0xab44618045119a 0x262c2fa80af01ea 0xb8c05a82010dc2) (w 0x1df427881d100da 0x43c3e3401f82ae 0xc140be818d0692 0x22e446980af04da))) (q (q (w 0xec2fa82e3003e 0x2c02e80b50036 0xbe237809c803f 0x13c417f804584ae) (w 0x244c20f806e80db 0x11bc025808301a6 0x1b400d86170006 0x60a037c01b00ba)) (q (w 0x13140d383270476 0x394077897f1076 0x12ac3938adf1316 0x11bc48f841f0182) (w 0x1bc4ad814511a6 0x7c30b806d0bea 0x6c0e880b500ba 0x4017401f8016)))))) (q (q (q (q (q (w 0x13c40018257011a 0x14c00d40018036 0x6005801f0002 0x4017c0630fe1) (w 0x9c2000c01b003e 0x13c400d8003011a 0x14e338803a803f 0x17617f846f0105)) (q (w 0x19c400f801b0006 0x24c402e801a803f 0x2c36d801f0006 0x2c00d82f50002) (w 0x7e0b382588003 0x3f202ec2371039 0xe1c2fa88590c72 0xc00f805c80c7))) (q (q (w 0x600088190016 0x12a00fc08d1269 0x11bc005405d8c2e 0x17c01d406d8036) (w 0x4f4494405f80da 0x19645ac806b0dde 0x20bc12a8073055a 0x640038305115a)) (q (w 0x1f9448088c7014e 0x74400183071256 0x2c01d80010036 0x1574079406b80be) (w 0x22cc60581070dde 0x29c00c830512da 0x4c48388cd017a 0x4e0e888eb12ae)))) (q (q (q (w 0x29a031c0bd00c5 0x18c00188a50072 0x6c000800b0026 0x4e01d805f00d6) (w 0x17c03580d30079 0x6421f40398036 0xec00580390026 0x2c00d80150002)) (q (w 0x14c00d800b05ea 0x20ec15680048027 0x234c00c80071172 0x1b448f865d12ee) (w 0x4c01d80031262 0x4c4bb800b0002 0x9c00d8013005e 0x24d404288c68003))) (q (q (w 0x230c04b89028007 0x1e1238214800b 0x2b403480db0199 0x25e2005c00104ba) (w 0x6f2009c02708be 0x242d2401588be 0x117c45d80151286 0x2e00980270016)) (q (w 0x1d4013897904fa 0x4c00580a08027 0x8ac16386248017 0xadc29340138002) (w 0x660138972802b 0x6e0138b030015 0xae41b98c370a4d 0x4005863105ee))))) (q (q (q (q (w 0x11143eb804a8017 0x2cc06a822d0016 0x52005c0010036 0x354048821f0156) (w 0x97c04880070002 0xa34065828300b2 0x1e000812101aa 0x189200ac02d0511)) (q (w 0x26c023401b8522 0xb600081bd0016 0x56000800b0029 0x5201cc6790059) (w 0x5600080d50166 0x50a01dc2ff003d 0x406a80b30026 0xea009c00b118a))) (q (q (w 0x4c23480478cde 0x6c0de802d0072 0x6f400580d50166 0xaac35440138002) (w 0x40ce813710f6 0xb600082828037 0xa2201cc0010535 0x413040538002)) (q (w 0x17e000825c80b3 0x8aa031c00104bd 0x414c406b8002 0x1be00082a680db) (w 0xac2038c001044d 0x415940738002 0x1de00082b680eb 0xaf2041c0010575)))) (q (q (q (w 0x414a40858002 0x22600082be810f 0xa42046c00105b9 0x409940918002) (w 0x25600081468127 0x72a00ec0010039 0x406a40978002 0x8600080208133)) (q (w 0x27a012c0010049 0x402b409b8002 0x1a6000806880af 0x2b204ec001017d) (w 0x4081409f8002 0x28600989408003 0x25ca052c0910095 0x286050802708ca))) (q (q (w 0x12c04c80b30121 0x7bc4b981450736 0x284498800b123e 0x2324048c6670097) (w 0x4c3f380130042 0x48404a80dc8143 0x7ca003c00b000e 0xb402c8007002a)) (q (w 0x2324035807700a6 0x4c02580990122 0x4c4a280a1022a 0xb9a003c04b0cb2) (w 0x9c32c89790012 0x2600384650096 0x244200ac25712f1 0x22c47f4005800a))))))) (q (q (q (q (q (q (w 0x196401d40598016 0x1c025802700b2 0x11e405240078012 0x75c32c824080b3) (w 0x24025800b004e 0x1de05980a48013 0xe6c00580990012 0x9c4bd4007800e)) (q (w 0x251a045c0070013 0x2cc02c8013000e 0x1e00580990116 0x1c45784650055) (w 0x11e403b402b8026 0x1ec45d88af0132 0x1c009800b0056 0x4e01180c6800f))) (q (q (w 0x4ac03a82a1158a 0x17c013897900e6 0x187403480570132 0x1740258671000e) (w 0x2c0bd8023800e 0xccc025800b17e2 0xac011803a8057 0x8c338804a8047)) (q (w 0xa8400981088047 0x187402f812b00ea 0x1cc02e81d28027 0x26430e80010026) (w 0x6003805700d2 0x4ac071803f012d 0x2c4628071048e 0x1c03480570132)))) (q (q (q (w 0x34c4bd400b8046 0x402580c91266 0x6003805d0016 0x2abc049806f037d) (w 0x21404e80870f16 0x8402f861d013e 0x21c06e400780d6 0x840318067004a)) (q (w 0x9c020400b80d6 0x8e03e80608027 0x21340a1823f12e9 0x19240d68122804b) (w 0x843f8806b01f6 0xae000894f06c6 0x43c0d68055011d 0x13f403c87c707fe))) (q (q (w 0x1c3c3a9816d16e6 0xac24c80830d86 0x62426a80ed0632 0x1ac00d80931076) (w 0x7444ad80210fe2 0x40b0894f06c6 0x17840e0802c8037 0x1294015c139009a)) (q (w 0x22e400d881902ee 0x25044a7895b123e 0x840e881610fe2 0xe6200dc00100d6) (w 0x2c5c044845b0102 0xb402985e10bce 0x1aa40b981750136 0x2c08983430696))))) (q (q (q (q (w 0x185401081d1006a 0x2e22f806b08d2 0x6b42c480310f79 0x1f9c03580fb0c92) (w 0x449c83630042 0x2fbc00687bc8063 0xc424c801d0e1e 0xd8c01087e700d6)) (q (w 0x2cda006c0011272 0x1cbc54180a30952 0x1d9c3b68049009e 0x79405c8beb15ca) (w 0x4e42f0802d0382 0x3b4006880f0352 0x20c4284860706c6 0x143f38917115e))) (q (q (w 0x199449c893d1276 0x1c2a6801b0016 0x18c4035845f0c4a 0x74430a8469004a) (w 0x8c01083330026 0x91400f40058002 0x196c0218005800a 0x340198004801b)) (q (w 0x19640068940800b 0x44a74005800a 0x4e01c8302801b 0x25cc49884650009) (w 0xa400a401b804e 0x9c32e800509e2 0x11bc00240158036 0xc9c036401f8032)))) (q (q (q (w 0x3d407788b91076 0x51401780bb01ca 0x7c48f801511a6 0x6c00c81d112b6) (w 0x56333800d801a 0x4200cc6590019 0x119400a8005004e 0x6400280150006)) (q (w 0xbfc02280108007 0x9c001800509e2 0xe00680150cb2 0xc0c080058012) (w 0x251a004c003124a 0x24002803b08ca 0x25da004c0030e8e 0x1b6c004400d8006))) (q (q (w 0x2492004c00311b2 0x11c001800508e6 0xe6c2348161128e 0x5e2008c003000a) (w 0x1fc07f40158006 0x1942cd80510ec6 0x162405480130f9a 0x2345f68037035a)) (q (w 0x21ac2a980fb0c92 0x21040c4806b0c2a 0xec004897d0016 0x7444b089770cde) (w 0x44489801512aa 0x44a38005007a 0x2fbc007400b8006 0x2c24c801d0e1e)))))) (q (q (q (w 0x1ac4358553007a 0x544bb866f12fa 0x251c00281d112c2 0x244aa80111226) (w 0xaa005c0010006 0x8440f819b00b6 0x7444b08955007a 0x1ac00a842d000a)) (q (w 0x3e00080030012 0x25f400780070015 0x10b44bb866f0076 0x244a38913002a) (w 0x1e44003c0030022 0x12004c003000a 0x1d82005c003007a 0x33c56d80f501b2))) (q (w 0x162c28483870176 0x25544b0893710d6 0x2c2f982f511f6 0x119400a803b0c62) (w 0x240068017000e 0xc000800503a2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h20 h64 h81 h92 h108 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3945,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1037 u92 92),Z2018,(R u57 Z3001 57)⟩,⟨⟨Z346,(R Z4032 u20 20),Z346,Z346⟩,Z1331,(R u108 Z2270 108),Z3318⟩,⟨⟨Z541,Z4104,Z541,Z541⟩,Z1545,(R u108 Z2468 108),Z3620⟩,⟨Z779,Z1765,(R u101 (R u85 Z2736 85) 101),Z3840⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R u57 Z2070 57),(R Z3076 u44 44)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1389 u92 92),Z2340,Z3408⟩,⟨⟨(R Z590 u44 44),Z4121,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1580,Z2567,Z3675⟩,⟨Z809,Z1831,Z2812,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),(R u108 Z2154 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z477,Z4065,Z477,Z477⟩,(R u21 Z1452 21),Z2375,Z3458⟩,⟨⟨(R Z669 u69 69),(R Z4137 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1653 u92 92),Z2641,Z3742⟩,⟨Z883,(R u101 Z1895 101),(R u57 Z2917 57),Z3911⟩⟩,⟨⟨⟨Z186,(R Z4015 u127 127),Z186,Z186⟩,(R u121 Z1271 121),(R u108 Z2253 108),(R u64 Z3270 64)⟩,⟨⟨Z509,Z4083,Z509,Z509⟩,Z1518,Z2406,Z3563⟩,⟨⟨Z722,(R Z4153 u127 127),Z722,Z722⟩,Z1724,Z2664,Z3775⟩,⟨Z956,(R u101 Z1939 101),(R u121 Z2941 121),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),Z2028,(R u57 Z3011 57)⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2278 37),Z3323⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,Z1558,(R u57 Z2490 57),Z3641⟩,⟨Z784,Z1774,Z2753,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,Z1393,Z2347,Z3427⟩,⟨⟨(R u108 Z609 108),Z4125,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1587,(R Z2591 u122 122),Z3708⟩,⟨Z815,(R Z1843 u44 44),Z2826,Z3889⟩⟩,⟨⟨⟨Z150,Z3987,Z150,Z150⟩,Z1216,Z2170,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,(R u85 Z1481 85),Z2385,Z3488⟩,⟨⟨Z681,Z4141,Z681,Z681⟩,(R (R Z1657 u92 92) u128 128),Z2645,Z3752⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3915⟩⟩,⟨⟨⟨Z192,(R Z4020 u20 20),Z192,Z192⟩,(R Z1282 u81 81),(R u108 Z2257 108),(R u64 Z3274 64)⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,Z1529,Z2415,Z3569⟩,⟨⟨Z746,Z4157,Z746,Z746⟩,Z1729,Z2682,Z3783⟩,⟨Z968,(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3953,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1062 85),Z2035,(R u57 Z3015 57)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,Z1363,(R u37 Z2296 37),Z3331⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,Z1566,Z2541,Z3656⟩,⟨Z790,Z1788,Z2770,Z3866⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,(R u21 Z1142 21),Z2135,Z3158⟩,⟨⟨Z466,Z4057,Z466,Z466⟩,Z1400,Z2358,Z3437⟩,⟨⟨Z622,(R Z4129 u120 120),Z622,Z622⟩,(R Z1605 u127 127),Z2601,Z3715⟩,⟨Z820,(R u37 Z1875 37),(R u64 Z2861 64),Z3897⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,(R Z1231 u120 120),(R Z2193 u44 44),(R u64 Z3221 64)⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,(R u85 Z1490 85),Z2389,Z3500⟩,⟨⟨Z694,Z4145,Z694,Z694⟩,(R u37 (R u1 Z1677 1) 37),Z2649,Z3758⟩,⟨Z925,(R u37 Z1910 37),(R u57 Z2928 57),Z3919⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4024 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1302,(R u108 Z2262 108),(R u64 Z3279 64)⟩,⟨⟨Z520,(R Z4096 u120 120),Z520,Z520⟩,Z1537,Z2435,Z3577⟩,⟨⟨Z754,(R Z4161 u127 127),Z754,Z754⟩,Z1754,Z2689,Z3791⟩,⟨Z972,(R u37 Z1972 37),(R u57 Z2951 57),(R Z3936 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3957 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),Z2052,(R u121 Z3039 121)⟩,⟨⟨Z429,Z4044,Z429,Z429⟩,Z1367,Z2329,Z3372⟩,⟨⟨Z582,Z4116,Z582,Z582⟩,Z1572,Z2560,Z3665⟩,⟨Z796,Z1814,Z2799,Z3877⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R Z2141 u44 44),(R u64 Z3174 64)⟩,⟨⟨Z473,(R Z4061 u120 120),Z473,Z473⟩,Z1407,Z2369,Z3449⟩,⟨⟨Z656,Z4133,Z656,Z656⟩,Z1627,Z2616,Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2882,Z3906⟩⟩,⟨⟨⟨Z177,Z4006,Z177,Z177⟩,(R u57 Z1245 57),(R u108 Z2205 108),(R u64 Z3266 64)⟩,⟨⟨Z504,(R Z4078 u127 127),Z504,Z504⟩,Z1511,Z2395,Z3521⟩,⟨⟨Z710,Z4149,Z710,Z710⟩,(R u101 (R u65 Z1703 65) 101),Z2655,Z3765⟩,⟨(R Z932 u81 81),Z1931,(R u121 Z2937 121),Z3924⟩⟩,⟨⟨⟨Z300,(R Z4028 u20 20),Z300,Z300⟩,Z1311,(R u108 Z2266 108),(R u64 Z3284 64)⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,Z1541,Z2450,Z3609⟩,⟨⟨Z774,Z4165,Z774,Z774⟩,Z1759,(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z1022,(R u101 Z1995 101),(R u57 Z2955 57),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),Z2020,(R u57 Z3002 57)⟩,⟨⟨(R Z348 u69 69),(R (R Z4033 u20 20) u127 127),(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2271 108),Z3319⟩,⟨⟨Z544,Z4105,Z544,Z544⟩,Z1546,(R u108 Z2472 108),Z3632⟩,⟨Z781,Z1770,(R u101 (R u85 Z2742 85) 101),Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3963 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u57 Z2074 57),(R u108 Z3086 108)⟩,⟨⟨(R u65 Z446 65),(R Z4049 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1390 u92 92),Z2341,Z3410⟩,⟨⟨(R Z591 u44 44),Z4122,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1582,Z2580,Z3684⟩,⟨Z810,Z1834,Z2813,Z3883⟩⟩,⟨⟨⟨Z141,(R Z3981 u20 20),Z141,Z141⟩,Z1180,(R u108 Z2156 108),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,(R u21 Z1461 21),Z2377,Z3462⟩,⟨⟨(R Z670 u69 69),Z4138,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1654 u92 92) u128 128),Z2642,Z3745⟩,⟨Z901,(R u101 Z1896 101),(R u57 Z2918 57),Z3912⟩⟩,⟨⟨⟨Z187,(R Z4017 u20 20),Z187,Z187⟩,(R u121 Z1274 121),(R u108 Z2254 108),(R u64 Z3271 64)⟩,⟨⟨Z511,Z4084,Z511,Z511⟩,Z1519,Z2409,Z3564⟩,⟨⟨Z723,(R Z4154 u120 120),Z723,Z723⟩,Z1726,Z2675,Z3776⟩,⟨(R Z957 u20 20),(R u101 Z1940 101),(R u121 Z2942 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),Z2029,(R u57 Z3012 57)⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,Z1341,(R u37 Z2285 37),Z3325⟩,⟨⟨Z555,Z4109,Z555,Z555⟩,Z1559,Z2511,Z3645⟩,⟨Z786,Z1775,Z2764,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3969,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,Z1395,Z2348,Z3432⟩,⟨⟨(R Z612 u92 92),Z4126,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1591,(R Z2592 u122 122),Z3710⟩,⟨Z816,(R Z1844 u44 44),Z2851,Z3892⟩⟩,⟨⟨⟨Z152,Z3990,Z152,Z152⟩,Z1219,Z2188,(R u64 Z3214 64)⟩,⟨⟨Z491,Z4071,Z491,Z491⟩,(R u85 Z1484 85),Z2386,Z3491⟩,⟨⟨Z687,Z4142,Z687,Z687⟩,(R (R Z1658 u92 92) u128 128),Z2646,Z3753⟩,⟨Z922,(R u37 Z1907 37),(R u57 Z2924 57),Z3916⟩⟩,⟨⟨⟨Z193,(R Z4021 u20 20),Z193,Z193⟩,Z1288,(R u108 Z2259 108),(R u64 Z3275 64)⟩,⟨⟨Z516,Z4089,Z516,Z516⟩,Z1530,Z2417,Z3570⟩,⟨⟨Z747,Z4158,Z747,Z747⟩,Z1732,Z2683,Z3784⟩,⟨Z969,(R u37 Z1960 37),(R u57 Z2948 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3954,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1068 85),Z2042,(R u121 Z3027 121)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,Z1364,Z2299,Z3339⟩,⟨⟨Z564,(R Z4113 u127 127),Z564,Z564⟩,Z1569,Z2545,Z3658⟩,⟨Z792,Z1801,Z2777,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3973,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R Z2138 u44 44),Z3166⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,Z1401,Z2361,Z3439⟩,⟨⟨(R Z642 u5 5),Z4130,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1606,Z2604,Z3716⟩,⟨Z822,(R u37 Z1879 37),Z2862,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3999,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1235,(R Z2194 u44 44),Z3227⟩,⟨⟨Z501,(R Z4075 u120 120),Z501,Z501⟩,Z1496,Z2390,Z3501⟩,⟨⟨Z697,Z4146,Z697,Z697⟩,(R u37 (R u1 Z1678 1) 37),Z2650,Z3759⟩,⟨Z927,(R u37 Z1912 37),(R u57 Z2929 57),Z3920⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4025 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1305,(R u108 Z2263 108),(R u64 Z3280 64)⟩,⟨⟨Z521,Z4097,Z521,Z521⟩,Z1538,(R u64 Z2438 64),Z3578⟩,⟨⟨Z756,(R Z4162 u120 120),Z756,Z756⟩,Z1755,Z2693,Z3792⟩,⟨Z980,Z1983,(R u57 Z2952 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3958,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1086 21),Z2055,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z434 65),Z4045,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1379,Z2330,Z3375⟩,⟨⟨(R Z587 u44 44),Z4117,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1573,Z2562,Z3666⟩,⟨Z804,Z1818,(R Z2802 u120 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3977 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2142,Z3178⟩,⟨⟨Z474,Z4062,Z474,Z474⟩,Z1410,Z2371,Z3451⟩,⟨⟨Z663,Z4134,Z663,Z663⟩,Z1635,Z2618,Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R u57 Z2914 57),Z3908⟩⟩,⟨⟨⟨Z179,(R Z4009 u120 120),Z179,Z179⟩,(R u57 Z1251 57),Z2222,(R u64 Z3267 64)⟩,⟨⟨Z505,Z4079,Z505,Z505⟩,Z1512,Z2399,Z3522⟩,⟨⟨Z718,(R Z4150 u120 120),Z718,Z718⟩,(R u101 (R u65 Z1704 65) 101),Z2658,Z3767⟩,⟨(R Z934 u81 81),(R u101 Z1934 101),(R u121 Z2938 121),Z3925⟩⟩,⟨⟨⟨Z309,(R Z4029 u20 20),Z309,Z309⟩,Z1312,(R u108 Z2267 108),(R u64 Z3288 64)⟩,⟨⟨Z532,(R Z4101 u127 127),Z532,Z532⟩,Z1542,(R u64 Z2451 64),Z3610⟩,⟨⟨Z775,(R Z4166 u127 127),Z775,Z775⟩,Z1760,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z1028,(R u101 Z1996 101),(R u57 Z2956 57),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),Z2022,(R u57 Z3003 57)⟩,⟨⟨Z365,Z4034,Z365,Z365⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2273 108),Z3321⟩,⟨⟨Z546,Z4106,Z546,Z546⟩,Z1553,(R u108 Z2474 108),Z3635⟩,⟨Z782,Z1771,(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u57 Z2076 57),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4050,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1391 u92 92),Z2342,Z3412⟩,⟨⟨(R u108 Z598 108),(R Z4123 u127 127),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1584,(R Z2588 u122 122),Z3689⟩,⟨Z811,(R Z1839 u44 44),Z2823,Z3885⟩⟩,⟨⟨⟨Z146,Z3983,Z146,Z146⟩,Z1182,(R u108 Z2158 108),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z479,Z4068,Z479,Z479⟩,(R u21 Z1467 21),Z2382,Z3463⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,(R (R Z1655 u92 92) u128 128),Z2643,Z3746⟩,⟨Z903,(R u101 Z1898 101),(R u57 Z2921 57),Z3913⟩⟩,⟨⟨⟨Z189,(R Z4018 u20 20),Z189,Z189⟩,(R u121 Z1277 121),(R u108 Z2255 108),(R u64 Z3272 64)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1524,Z2412,Z3566⟩,⟨⟨Z724,(R Z4155 u120 120),Z724,Z724⟩,Z1727,Z2677,Z3780⟩,⟨(R Z959 u20 20),(R u101 Z1941 101),(R u121 Z2943 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2030,(R u57 Z3013 57)⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,Z1358,(R u37 Z2287 37),Z3327⟩,⟨⟨Z557,(R Z4110 u120 120),Z557,Z557⟩,Z1560,(R u121 Z2516 121),Z3652⟩,⟨Z788,Z1782,Z2765,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3970,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2117,(R u121 Z3137 121)⟩,⟨⟨Z463,Z4055,Z463,Z463⟩,Z1397,Z2353,Z3433⟩,⟨⟨Z619,Z4127,Z619,Z619⟩,Z1596,Z2594,Z3712⟩,⟨Z817,Z1867,(R (R Z2853 u120 120) u127 127),Z3895⟩⟩,⟨⟨⟨Z154,Z3993,Z154,Z154⟩,Z1222,(R Z2191 u44 44),(R u64 Z3219 64)⟩,⟨⟨Z495,Z4072,Z495,Z495⟩,(R u85 Z1487 85),Z2387,Z3495⟩,⟨⟨Z692,Z4143,Z692,Z692⟩,(R u37 (R u1 Z1666 1) 37),Z2647,Z3756⟩,⟨Z923,(R u37 Z1908 37),(R u57 Z2926 57),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z261,(R Z4022 u20 20),Z261,Z261⟩,Z1296,(R u108 Z2260 108),(R u64 Z3277 64)⟩,⟨⟨Z518,Z4092,Z518,Z518⟩,Z1533,(R Z2432 u127 127),Z3572⟩,⟨⟨Z749,Z4159,Z749,Z749⟩,Z1735,Z2687,Z3786⟩,⟨Z970,(R u37 Z1961 37),(R u57 Z2949 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2046,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1365,(R u101 Z2304 101),Z3341⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,Z1570,Z2551,Z3661⟩,⟨Z794,Z1808,Z2796,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3974,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),(R Z2139 u44 44),Z3168⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,Z1404,Z2365,Z3445⟩,⟨⟨(R Z644 u5 5),Z4131,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1609,Z2607,Z3718⟩,⟨Z823,(R u37 (R Z1888 u5 5) 37),(R u64 Z2867 64),Z3901⟩⟩,⟨⟨⟨Z173,Z4001,Z173,Z173⟩,(R u57 Z1239 57),(R Z2195 u44 44),Z3237⟩,⟨⟨Z502,Z4076,Z502,Z502⟩,Z1500,Z2392,Z3505⟩,⟨⟨Z700,(R Z4147 u127 127),Z700,Z700⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3763⟩,⟨Z929,(R u37 Z1913 37),(R u121 Z2935 121),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4026 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1309,(R u108 Z2264 108),(R u64 Z3281 64)⟩,⟨⟨Z522,Z4098,Z522,Z522⟩,Z1539,Z2439,Z3579⟩,⟨⟨Z760,(R Z4163 u120 120),Z760,Z760⟩,Z1756,(R Z2694 u120 120),Z3810⟩,⟨(R Z985 u81 81),(R u101 Z1985 101),(R u57 Z2953 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R Z2060 u120 120),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z437 65),(R Z4046 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1384,Z2335,Z3384⟩,⟨⟨(R Z588 u44 44),Z4119,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1574,Z2563,Z3668⟩,⟨Z806,Z1822,(R Z2803 u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R Z2143 u44 44),Z3183⟩,⟨⟨Z475,Z4063,Z475,Z475⟩,Z1413,Z2372,Z3452⟩,⟨⟨(R Z665 u69 69),Z4135,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1640,Z2619,Z3724⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),(R u57 Z2915 57),Z3909⟩⟩,⟨⟨⟨Z181,Z4011,Z181,Z181⟩,(R u121 Z1265 121),(R u108 Z2250 108),(R u64 Z3268 64)⟩,⟨⟨Z507,Z4081,Z507,Z507⟩,Z1513,Z2400,Z3524⟩,⟨⟨Z720,Z4151,Z720,Z720⟩,Z1712,Z2659,Z3773⟩,⟨Z936,(R u101 Z1936 101),(R u121 Z2939 121),Z3926⟩⟩,⟨⟨⟨(R Z321 u5 5),(R (R Z4030 u20 20) u120 120),(R Z321 u5 5),(R Z321 u5 5)⟩,Z1313,(R u108 Z2268 108),(R u64 Z3290 64)⟩,⟨⟨Z533,(R Z4102 u127 127),Z533,Z533⟩,Z1543,(R Z2457 u44 44),Z3613⟩,⟨⟨Z777,(R Z4167 u127 127),Z777,Z777⟩,Z1761,(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨Z1031,(R u101 Z1998 101),Z2999,(R Z3943 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),Z2027,(R u57 Z3010 57)⟩,⟨⟨Z366,Z4035,Z366,Z366⟩,(R (R Z1338 u92 92) u122 122),Z2276,Z3322⟩,⟨⟨Z550,Z4107,Z550,Z550⟩,Z1554,(R Z2485 u128 128),Z3637⟩,⟨Z783,Z1773,(R u101 (R u85 Z2746 85) 101),Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3965,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1110 85),(R u57 Z2080 57),Z3105⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,(R Z1392 u92 92),Z2345,Z3424⟩,⟨⟨(R u108 Z604 108),Z4124,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1585,(R Z2589 u122 122),Z3707⟩,⟨Z813,(R Z1842 u44 44),Z2824,Z3886⟩⟩,⟨⟨⟨Z148,Z3985,Z148,Z148⟩,Z1213,(R Z2168 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z480,Z4069,Z480,Z480⟩,(R u85 Z1475 85),Z2383,Z3467⟩,⟨⟨Z678,(R Z4140 u127 127),Z678,Z678⟩,(R Z1656 u128 128),Z2644,Z3749⟩,⟨(R Z906 u20 20),(R u101 Z1901 101),(R u57 Z2922 57),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z191,(R Z4019 u20 20),Z191,Z191⟩,(R u121 Z1280 121),(R u108 Z2256 108),(R u64 Z3273 64)⟩,⟨⟨Z513,Z4086,Z513,Z513⟩,Z1527,Z2413,Z3568⟩,⟨⟨Z734,Z4156,Z734,Z734⟩,Z1728,Z2681,Z3782⟩,⟨Z967,Z1958,(R u121 Z2944 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2031,(R u57 Z3014 57)⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,Z1362,(R u37 Z2291 37),Z3328⟩,⟨⟨Z558,Z4111,Z558,Z558⟩,Z1565,(R Z2537 u81 81),Z3653⟩,⟨Z789,Z1785,Z2766,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2122,(R u121 Z3138 121)⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,Z1398,Z2354,Z3436⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,(R Z1603 u127 127),Z2598,Z3713⟩,⟨Z819,(R u37 Z1873 37),(R (R Z2856 u120 120) u127 127),Z3896⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,Z1225,(R Z2192 u44 44),(R u64 Z3220 64)⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,(R u85 Z1488 85),Z2388,Z3496⟩,⟨⟨Z693,(R Z4144 u120 120),Z693,Z693⟩,(R u37 (R u1 Z1672 1) 37),Z2648,Z3757⟩,⟨Z924,(R u37 Z1909 37),(R u57 Z2927 57),Z3918⟩⟩,⟨⟨⟨Z262,(R Z4023 u20 20),Z262,Z262⟩,Z1299,(R u108 Z2261 108),(R u64 Z3278 64)⟩,⟨⟨Z519,(R Z4095 u120 120),Z519,Z519⟩,Z1536,(R Z2434 u127 127),Z3574⟩,⟨⟨Z751,(R Z4160 u127 127),Z751,Z751⟩,Z1752,Z2688,Z3789⟩,⟨Z971,(R u37 Z1969 37),(R u57 Z2950 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),Z2048,(R u121 Z3029 121)⟩,⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1366,Z2325,Z3359⟩,⟨⟨Z573,Z4115,Z573,Z573⟩,Z1571,Z2557,Z3663⟩,⟨Z795,Z1810,Z2797,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3975,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),(R Z2140 u44 44),(R u64 Z3172 64)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,Z1406,Z2367,Z3446⟩,⟨⟨Z647,(R Z4132 u127 127),Z647,Z647⟩,(R u64 Z1622 64),Z2615,Z3719⟩,⟨Z825,(R u101 Z1889 101),(R u64 Z2873 64),Z3905⟩⟩,⟨⟨⟨Z175,Z4003,Z175,Z175⟩,(R u57 Z1242 57),(R u108 Z2203 108),(R u64 Z3265 64)⟩,⟨⟨Z503,Z4077,Z503,Z503⟩,Z1506,Z2394,Z3519⟩,⟨⟨Z704,Z4148,Z704,Z704⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3764⟩,⟨(R Z930 u81 81),(R u37 Z1915 37),(R u121 Z2936 121),Z3923⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4027 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1310,(R u108 Z2265 108),(R u64 Z3282 64)⟩,⟨⟨Z528,Z4099,Z528,Z528⟩,Z1540,(R u64 Z2445 64),Z3602⟩,⟨⟨Z773,(R (R Z4164 u120 120) u127 127),Z773,Z773⟩,Z1758,(R Z2698 u120 120),Z3823⟩,⟨Z1016,(R u101 Z1987 101),(R u57 Z2954 57),(R Z3939 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3960 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u57 Z2067 57),Z3052⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1388 u92 92),Z2336,Z3401⟩,⟨⟨(R Z589 u44 44),(R Z4120 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1577,Z2565,Z3670⟩,⟨Z807,Z1828,Z2811,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3979,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),(R u108 Z2144 108),Z3193⟩,⟨⟨Z476,(R Z4064 u127 127),Z476,Z476⟩,(R u21 Z1449 21),Z2374,Z3454⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1646,Z2630,Z3737⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u57 Z2916 57),Z3910⟩⟩,⟨⟨⟨Z183,Z4013,Z183,Z183⟩,(R u121 Z1268 121),(R u108 Z2252 108),(R u64 Z3269 64)⟩,⟨⟨Z508,Z4082,Z508,Z508⟩,Z1517,Z2401,Z3525⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1723,Z2661,Z3774⟩,⟨Z954,(R u101 Z1937 101),(R u121 Z2940 121),Z3927⟩⟩,⟨⟨⟨Z334,(R Z4031 u20 20),Z334,Z334⟩,Z1314,(R u108 Z2269 108),Z3317⟩,⟨⟨Z538,Z4103,Z538,Z538⟩,Z1544,Z2465,Z3619⟩,⟨Z778,Z1763,(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨(R Z1036 u92 92),Z2011,(R u57 Z3000 57),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
