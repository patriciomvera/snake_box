import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2718164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 14362173526) (lf 125905424130181) (lf 125905424130181)) (lf 35738356260921) (lf 7584161893)) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 1794255) (lf 62129856946225)) (node (node (lf 30238650327059) (lf 126454307012636) (lf 30238650327059) (lf 30238650327059)) (lf 31339638579221) (lf 14094467220) (lf 17114783927)) (node (node (lf 103914654638229) (lf 17047027838) (lf 103914654638229) (lf 103914654638229)) (lf 35738221912093) (lf 17114587343) (lf 1157564759124345024))) (node (node (node (lf 873787397950718084) (lf 3227993) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 16108052592) (lf 127005875314855) (lf 127005875314855)) (lf 106115557105825) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 85771570872336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 14832738501) (lf 8892402629997261095088)) (node (node (lf 100615985488019) (lf 125354929586206) (lf 100615985488019) (lf 100615985488019)) (lf 31339772698647) (lf 598041) (lf 17114816699)) (node (node (lf 8191210140627843104918) (lf 13087719478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 1153043565163184288) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 1728707) (lf 139104396091597)) (node (node (lf 14161207443) (lf 139647641436176) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 14966972615) (lf 811059)) (node (node (lf 88520954912905) (lf 1335363) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 68725718605853) (lf 1153060609606779068)) (node (node (lf 106113677910169) (lf 12885778496) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211743) (lf 130307766132933) (lf 3227943))) (node (node (node (lf 13745036271621) (lf 3342703) (lf 13745036271621) (lf 13745036271621)) (lf 1532067) (lf 127007486173319) (lf 110620845065368920025317422)) (node (node (lf 86321931657349) (lf 15771828248) (lf 86321931657349) (lf 86321931657349)) (lf 1466419) (lf 16174948497) (lf 8389566565)) (node (node (lf 120409073901723) (lf 16912769148) (lf 120409073901723) (lf 120409073901723)) (lf 16845873339) (lf 14832738461) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (lf 140200686117047) (lf 131407277777063) (lf 3522869)))) (node (node (node (node (lf 286727) (lf 3227975) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 139652339056726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738222010417) (lf 13282160193960349040712)) (node (node (lf 9961593105864873598982) (lf 3416479) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719399) (lf 1053962173398220994) (lf 13577312605488242360368)) (node (node (lf 47832446984199) (lf 138548935098396) (lf 47832446984199) (lf 47832446984199)) (lf 93091568007182266614972436) (lf 6376054855) (lf 860217)) (node (node (lf 8117414157133615890572) (lf 13087703092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810925) (lf 122610245099679) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3244383) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298439) (lf 17047576702) (lf 127005875298439) (lf 127005875298439)) (lf 869299194305052832) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 11275468816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 15906480269) (lf 974965)) (node (node (lf 118208171532423) (lf 131951999451166) (lf 118208171532423) (lf 118208171532423)) (lf 93696104730989123407855638) (lf 8255152219) (lf 68727732019293)) (node (node (lf 18144022470673) (lf 126456051843126) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3277079))) (node (node (node (lf 79187223900077411688054791) (lf 3457383) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1044928033423917192) (lf 11953832472922519257092) (lf 139104127590573)) (node (node (lf 1220629) (lf 10939990040) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 16040714383) (lf 2023635)) (node (node (lf 84122707067016) (lf 14362001443) (lf 84122707067016) (lf 84122707067016)) (lf 3825655833) (lf 16980353243) (lf 69826438225983)) (node (node (lf 106113677893785) (lf 139650862661696) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 1044961022799544484) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 1035945575395639430) (lf 140203907735759)) (node (node (lf 10268876933) (lf 86871887822876) (lf 10268876933) (lf 10268876933)) (lf 3959873587) (lf 12470404365078690807826) (lf 1040503)) (node (node (lf 981886983818403986) (lf 12215189558) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 69825364451415) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 17046683715) (lf 1466531) (lf 1466531)) (lf 105015911309471) (lf 9076870068535266394278) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 131956697071716) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238511067168) (lf 132506789388457)) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (lf 3154436111) (lf 7315529805) (lf 132507192107185)) (node (node (lf 100615582834835) (lf 11275583518) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 1108007568553951430) (lf 8389615707)) (node (node (lf 52231030448159) (lf 126455917625396) (lf 52231030448159) (lf 52231030448159)) (lf 106115557187741) (lf 9371950412022486253726) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 1153027620096835744) (lf 68727060930605)) (node (node (lf 5570224147) (lf 13087408144) (lf 5570224147) (lf 5570224147)) (lf 35737416622097) (lf 7449747535) (lf 1007735)) (node (node (lf 7896026205551422750854) (lf 1376419) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 16846135515) (lf 14020088513050675216444)) (node (node (lf 35736342732825) (lf 138550679928886) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401632412) (lf 59930430972003) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3260777) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 1026932878448541828) (lf 9298240007368015970476)) (node (node (lf 29138736029701) (lf 105563317338136) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 62127843418185) (lf 2056371)) (node (node (lf 17044376608787) (lf 15435874339) (lf 17044376608787) (lf 17044376608787)) (lf 4362543129) (lf 139103053766813) (lf 14093884496544365527102)) (node (node (lf 106113677861009) (lf 14362894422) (lf 106113677861009) (lf 106113677861009)) (lf 69823216672799) (lf 61029942616103) (lf 3457327))) (node (node (node (lf 756683911430455428) (lf 3539315) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234853) (lf 5436416069) (lf 140203773452463)) (node (node (lf 12147990677) (lf 98966515908636) (lf 12147990677) (lf 12147990677)) (lf 12148170899) (lf 14698602707) (lf 8523800679)) (node (node (lf 51129237069837) (lf 1376328) (lf 51129237069837) (lf 51129237069837)) (lf 35738222026781) (lf 69825364353055) (lf 141304359002305)) (node (node (lf 55528894275589) (lf 15435874376) (lf 55528894275589) (lf 55528894275589)) (lf 140200551833775) (lf 9076870067985174806694) (lf 3211583)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 15772467302) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744829) (lf 893035)) (node (node (lf 927837190414786694) (lf 3473791) (lf 927837190414786694) (lf 927837190414786694)) (lf 91277957943850287122137102) (lf 100344827939109294114897932) (lf 141303419314353)) (node (node (lf 118208171548823) (lf 10603749406) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 1108007568553853078) (lf 17114833147)) (node (node (lf 86441664369572614550765582) (lf 138550545711156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557138605) (lf 17248788641) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 680003) (lf 110016824881924623630434348)) (node (node (lf 12013707411) (lf 126453501706256) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 14027448519) (lf 1007715)) (node (node (lf 84626873552489231146975240) (lf 12215148598) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1107986125593821334) (lf 14698569883) (lf 141304224522429)) (node (node (lf 88521357631633) (lf 12885491776) (lf 88521357631633) (lf 88521357631633)) (lf 35738356244535) (lf 107598678076773038304280644) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 56629748359175) (lf 69826572574799)) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 16174948559) (lf 1126035161941164210)) (node (node (lf 87421711769747) (lf 1925283) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665754) (lf 16980353229) (lf 140204578824415)) (node (node (lf 7084274890716363292816) (lf 15436636262) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3375413))) (node (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 1679555) (lf 9372026984762365821102)) (node (node (lf 30238247673875) (lf 13087506460) (lf 30238247673875) (lf 30238247673875)) (lf 6863008549520194945170) (lf 14161584277) (lf 7986798647)) (node (node (lf 85837127663781805736280084) (lf 1376363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 14967070879) (lf 17249050865)) (node (node (lf 95119098552453) (lf 16912449608) (lf 95119098552453) (lf 95119098552453)) (lf 9371810785588751548590) (lf 57731273498697) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 15772336214) (lf 125906229502117) (lf 125906229502117)) (lf 35738356260913) (lf 62129454227529)) (node (node (lf 17043571204103) (lf 3219847) (lf 17043571204103) (lf 17043571204103)) (lf 15906218125) (lf 1925327) (lf 62129856913457)) (node (node (lf 47832446984211) (lf 10469859356) (lf 47832446984211) (lf 47832446984211)) (lf 93089501971846011145191444) (lf 120960373522580) (lf 16577781975)) (node (node (lf 8117288054694580748428) (lf 100067638165556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311917) (lf 14966972575) (lf 3162371))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 127004935774343) (lf 16912449643) (lf 127004935774343) (lf 127004935774343)) (lf 141300197728433) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 15906480325) (lf 9445818464107209818288)) (node (node (lf 118208171532435) (lf 126454441230366) (lf 118208171532435) (lf 118208171532435)) (lf 34638307680295) (lf 189121771929624) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 12214403126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472861) (lf 140752388227232) (lf 3522835))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 1859779) (lf 139104396091565)) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 16040714439) (lf 111830139851395718072385586)) (node (node (lf 720660063086346376) (lf 1597603) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825655861) (lf 68725718491165) (lf 1139548160517701820)) (node (node (lf 10805829785) (lf 15772155968) (lf 10805829785) (lf 10805829785)) (lf 69823350956087) (lf 130307497435301) (lf 3309863))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 127008023044231) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 1080978823360118928) (lf 8389566517)) (node (node (lf 837756402579759250) (lf 17046683683) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325083) (lf 16980353181) (lf 9445881521099734106302)) (node (node (lf 811043) (lf 16107724912) (lf 811043) (lf 811043)) (lf 106115691307167) (lf 128108608413863) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 126459138850916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238779568176) (lf 132506789404901)) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 1679437) (lf 13577312604388730732592)) (node (node (lf 84023517438318590189256710) (lf 139648446742556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93091568025196665124454420) (lf 6376054807) (lf 1693418338862825528)) (node (node (lf 1302559) (lf 12080185396) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 140202699612319) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 138554572243056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1153027620231151792) (lf 68727060930661)) (node (node (lf 1204243) (lf 98965710602256) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 1695823) (lf 1007733)) (node (node (lf 118209782210711) (lf 138549069316126) (lf 118209782210711) (lf 118209782210711)) (lf 93696104703966975552176150) (lf 6376087635) (lf 68727329366109)) (node (node (lf 35736342749213) (lf 12214689846) (lf 35736342749213) (lf 35736342749213)) (lf 7084401006900703232156) (lf 15504023779) (lf 3293463))) (node (node (node (lf 9597689991) (lf 3539303) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957384) (lf 15369609413) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 11275534360) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 8781650092566125265038) (lf 2023603)) (node (node (lf 87971199107208) (lf 14362632278) (lf 87971199107208) (lf 87971199107208)) (lf 35737953542169) (lf 14832853149) (lf 14093884496544902529118)) (node (node (lf 10805813401) (lf 589891) (lf 10805813401) (lf 10805813401)) (lf 69823216705591) (lf 1062975421309026468) (lf 3260715))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (lf 4094042157) (lf 44535120453701) (lf 140203907735727)) (node (node (lf 12147957909) (lf 10469269532) (lf 12147957909) (lf 12147957909)) (lf 3691405331) (lf 1761491) (lf 974951)) (node (node (lf 981886983952621714) (lf 12886278208) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 69825364451359) (lf 9408965512754617893054)) (node (node (lf 1859747) (lf 17047249022) (lf 1859747) (lf 1859747)) (lf 140200551866551) (lf 8781695141208057757862) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 138553766936676) (lf 56628540137479) (lf 56628540137479)) (lf 11806208974138999439392) (lf 131957033582820)) (node (node (lf 113811198713999) (lf 3383707) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 6241755205) (lf 141303419347177)) (node (node (lf 118207768879251) (lf 98966650126366) (lf 118207768879251) (lf 118207768879251)) (lf 103366241173668) (lf 999917328870719638) (lf 8389615675)) (node (node (lf 52231030431771) (lf 12080472116) (lf 52231030431771) (lf 52231030431771)) (lf 139101174472891) (lf 14967087265) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 1597507) (lf 68726792429645)) (node (node (lf 82814444134824463330082835) (lf 9664266256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446959) (lf 6375989319) (lf 974947)) (node (node (lf 1253401) (lf 12080021539) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 14832853147) (lf 14020088513050138345532)) (node (node (lf 35736342732817) (lf 139650191573046) (lf 35736342732817) (lf 35736342732817)) (lf 9298010295745849426076) (lf 59930162520101) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 1630279) (lf 9298226494919463764140)) (node (node (lf 29139004465157) (lf 10201096216) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607913) (lf 44535388905489) (lf 1859795)) (node (node (lf 32437673631771) (lf 15436374118) (lf 32437673631771) (lf 32437673631771)) (lf 11511056563710617616408) (lf 1810637) (lf 14093884494345342271550)) (node (node (lf 10805780625) (lf 15301640259) (lf 10805780625) (lf 10805780625)) (lf 69823216607263) (lf 61029808365607) (lf 3178801))) (node (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 745551) (lf 131407143362735)) (node (node (lf 12147925125) (lf 100066027552796) (lf 12147925125) (lf 12147925125)) (lf 12550856883) (lf 14430134419) (lf 8523800663)) (node (node (lf 51131384569883) (lf 14362673238) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311931) (lf 12913148743045081579550) (lf 17249067249)) (node (node (lf 10773132750418740527108) (lf 876616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 140200551833759) (lf 1908841) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 131956831289446) (lf 96218610196615) (lf 96218610196615)) (lf 106115691323553) (lf 909419)) (node (node (lf 927837191354310790) (lf 3506559) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 14027432133) (lf 132506789224625)) (node (node (lf 100615582834823) (lf 13087522846) (lf 100615582834823) (lf 100615582834823)) (lf 103366241058964) (lf 9076798001593970114710) (lf 16980599003)) (node (node (lf 105014166282391) (lf 139650057355316) (lf 105014166282391) (lf 105014166282391)) (lf 106115557138589) (lf 140752388325584) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 811075) (lf 139104396091621)) (node (node (lf 14161191059) (lf 15771762704) (lf 14161191059) (lf 14161191059)) (lf 11215908654132681342992) (lf 14966989007) (lf 1007699)) (node (node (lf 88520954929301) (lf 12885426211) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220062870) (lf 16846119067) (lf 139104127525053)) (node (node (lf 106113677910173) (lf 117660629778496) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 107598678076773038304280612) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (lf 1433763) (lf 98530627489893313900199942) (lf 69826572574767)) (node (node (lf 10268876947) (lf 125354526933016) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320616) (lf 14027448465) (lf 1024117)) (node (node (lf 102815008792731) (lf 16107044899) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 14832738461) (lf 140204578824383)) (node (node (lf 1335331) (lf 1925187) (lf 1335331) (lf 1335331)) (lf 140200686117051) (lf 108203214782563847118569510) (lf 3391797))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 1794253) (lf 9372022478413690945710)) (node (node (lf 30238650343447) (lf 10469572636) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 14832672917) (lf 7986667575)) (node (node (lf 85837127663781805736230924) (lf 1925288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977645) (lf 14967038159) (lf 141304224686273)) (node (node (lf 125905692598437) (lf 17046683720) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751483038) (lf 7584161895) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 131955757547606) (lf 125905692565637) (lf 125905692565637)) (lf 35738356260897) (lf 7047258185)) (node (node (lf 25840603766799) (lf 3375485) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488437388) (lf 1794243) (lf 13577312605488510992464)) (node (node (lf 30238650327047) (lf 15771861020) (lf 30238650327047) (lf 30238650327047)) (lf 93091568025198314593337380) (lf 14765555860) (lf 16577781943)) (node (node (lf 8117414157133615939732) (lf 105565196386356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 17114587295) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3342685) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 16913358972) (lf 100617059360903) (lf 100617059360903)) (lf 141300197728417) (lf 1925347)) (node (node (lf 7674638256168252850316) (lf 9663963152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 13758931085) (lf 9445818464106941382832)) (node (node (lf 118209782145171) (lf 10604077086) (lf 118209782145171) (lf 118209782145171)) (lf 93694038668630720082395158) (lf 6376104027) (lf 9372081034554964132026)) (node (node (lf 8191210140077751713934) (lf 117659958689846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 103915996946589) (lf 140752254009504) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957412) (lf 1613893) (lf 132507057627309)) (node (node (lf 14161240211) (lf 86871619387416) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 13893165199) (lf 2056439)) (node (node (lf 720660063086346376) (lf 589859) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558553) (lf 1567303803656044572) (lf 1153060608667254972)) (node (node (lf 10805829777) (lf 131954281152576) (lf 10805829777) (lf 10805829777)) (lf 35738356146207) (lf 1062977070778040516) (lf 3162411))) (node (node (node (lf 92919001325703) (lf 3408241) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 963883583311200390) (lf 132507192058063)) (node (node (lf 10537345173) (lf 138548666662936) (lf 10537345173) (lf 10537345173)) (lf 3959857203) (lf 1728595) (lf 7852564533)) (node (node (lf 981871590655615122) (lf 17046986878) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845889723) (lf 139103053652125) (lf 9445881521099733975230)) (node (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (lf 140200686117039) (lf 131407143297191) (lf 3408183)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 15301697636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238779568160) (lf 128108608659625)) (node (node (lf 96216999387271) (lf 3473789) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 5436448837) (lf 141303419363565)) (node (node (lf 84023517546408279781031942) (lf 10603487262) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 93091568025198314593222676) (lf 135804653068487) (lf 2056315)) (node (node (lf 52229017165851) (lf 117659824472116) (lf 52229017165851) (lf 52229017165851)) (lf 68723570745373) (lf 140202699579599) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 139654083887216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1153027620231151776) (lf 62129722662957)) (node (node (lf 1543675923) (lf 100065222246416) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 5436465223) (lf 958563)) (node (node (lf 118209782145159) (lf 139648580960286) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730989123407757334) (lf 6376087579) (lf 14020088513050675347548)) (node (node (lf 35736342749209) (lf 15772074038) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 8634112179769926238370) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (lf 1044931881915941000) (lf 13758931077) (lf 9298240007368016167116)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 1712209) (lf 2056419)) (node (node (lf 87971199090824) (lf 15301640227) (lf 87971199090824) (lf 87971199090824)) (lf 4362543157) (lf 16980353243) (lf 14093884496544902529086)) (node (node (lf 10805813393) (lf 1597512) (lf 10805813393) (lf 10805813393)) (lf 69823216705567) (lf 1062977070777794724) (lf 3309867))) (node (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 4899528773) (lf 132507191861423)) (node (node (lf 99516339626117) (lf 10940022812) (lf 99516339626117) (lf 99516339626117)) (lf 12282405043) (lf 1794259) (lf 974935)) (node (node (lf 1286173) (lf 1376323) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 69825364418639) (lf 141304359002353)) (node (node (lf 1351717) (lf 14362001480) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 9076843046387410583718) (lf 3211577)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 139653278580836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691421873) (lf 128108541542568)) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (lf 4228243471) (lf 7315497029) (lf 141303419347121)) (node (node (lf 87421443301511) (lf 100066161770526) (lf 87421443301511) (lf 87421443301511)) (lf 103366241173652) (lf 1108007568553951382) (lf 8523833435)) (node (node (lf 86440483642843358226989070) (lf 15772057652) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 103916399665309) (lf 17248805025) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 565315) (lf 68726792429613)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 7449731143) (lf 974931)) (node (node (lf 18143619768341) (lf 12080930868) (lf 18143619768341) (lf 18143619768341)) (lf 1107989974220161190) (lf 16846151899) (lf 14020088509751603462204)) (node (node (lf 35736342700049) (lf 12885450816) (lf 35736342700049) (lf 35736342700049)) (lf 9298023808193998979228) (lf 59930430971941) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 56630151028807) (lf 1957999)) (node (node (lf 10182728842672787832836) (lf 13087473688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030800529) (lf 62127843385361) (lf 1859763)) (node (node (lf 50029859676187) (lf 1925155) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 2072797) (lf 141304358887615)) (node (node (lf 12953329817) (lf 15302418532) (lf 12953329817) (lf 12953329817)) (lf 96111964126363120197550110) (lf 108203214782563847118798918) (lf 3211569))) (node (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 12175328519692063703106) (lf 140203773255855)) (node (node (lf 6641530511650192507012) (lf 105563585773596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388627) (lf 14698569875) (lf 8523800631)) (node (node (lf 51129505521685) (lf 15302197348) (lf 51129505521685) (lf 51129505521685)) (lf 33539064504349) (lf 14967070935) (lf 141304358904001)) (node (node (lf 10773348923200854310916) (lf 1925192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551768223) (lf 62129454243941) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744817) (lf 876643)) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819243183) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 118207768879239) (lf 10603790366) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 712777) (lf 16980598971)) (node (node (lf 122608365609119) (lf 105565330604086) (lf 122608365609119) (lf 122608365609119)) (lf 139101174472885) (lf 122060556337312) (lf 3522823))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 1614019) (lf 132507057823949)) (node (node (lf 10403111059) (lf 131951059927056) (lf 10403111059) (lf 10403111059)) (lf 11216124826914795126800) (lf 16040730831) (lf 1007667)) (node (node (lf 84122774184073) (lf 12886237248) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 10805829789) (lf 125357211287616) (lf 10805829789) (lf 10805829789)) (lf 69823350956091) (lf 107598678058756990325784612) (lf 3162407))) (node (node (node (lf 13745036271623) (lf 3211631) (lf 13745036271623) (lf 13745036271623)) (lf 1532079) (lf 127008023109831) (lf 69826438291535)) (node (node (lf 10537312403) (lf 126454038577176) (lf 10537312403) (lf 10537312403)) (lf 8855234388183685070992) (lf 16174948557) (lf 958565)) (node (node (lf 120407194837147) (lf 16107462768) (lf 120407194837147) (lf 120407194837147)) (lf 12685107379) (lf 16980353181) (lf 140204310388927)) (node (node (lf 303139) (lf 1597547) (lf 303139) (lf 303139)) (lf 106115691372719) (lf 135805726957799) (lf 3424565))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 1925325) (lf 1974385)) (node (node (lf 30238247673863) (lf 117658213859356) (lf 30238247673863) (lf 30238247673863)) (lf 33538930286643) (lf 14765670596) (lf 17114783975)) (node (node (lf 88521223397525) (lf 16107503728) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 17114587351) (lf 17249050817)) (node (node (lf 99517145063557) (lf 125358687682646) (lf 99517145063557) (lf 99517145063557)) (lf 9371806279240076607646) (lf 62129454243913) (lf 3522881))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 138552827412566) (lf 125906229436549) (lf 125906229436549)) (lf 35738356228145) (lf 7584161865)) (node (node (lf 43432789811215) (lf 3391869) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 1925339) (lf 13577312605488510992432)) (node (node (lf 47832447049751) (lf 131951865233436) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025198314593337364) (lf 1761367) (lf 16577650871)) (node (node (lf 8117414157133615939724) (lf 12080144436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33538661785629) (lf 140202699612375) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 17046683755) (lf 127005875364007) (lf 127005875364007)) (lf 141300197630113) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 10939924496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 100615985488007) (lf 15771877406) (lf 100615985488007) (lf 100615985488007)) (lf 93696104730989123407855654) (lf 6241869907) (lf 2072701)) (node (node (lf 1318945) (lf 125356540198966) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 6913040483) (lf 3293461))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 55530505183301) (lf 139104127590605)) (node (node (lf 7748434236364146507923) (lf 10200834072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 16040845519) (lf 2023651)) (node (node (lf 87971199107220) (lf 1335368) (lf 87971199107220) (lf 87971199107220)) (lf 4362543159) (lf 1810651) (lf 2089087)) (node (node (lf 12953329823) (lf 138551351017536) (lf 12953329823) (lf 12953329823)) (lf 69823350956079) (lf 1062977070778040484) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3441009) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 1035941177349128326) (lf 132507192058031)) (node (node (lf 99516071190661) (lf 139648178307096) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 6107586579) (lf 2023543)) (node (node (lf 981886983952629915) (lf 12080971828) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550824091) (lf 1826911) (lf 9445881521099197104318)) (node (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (lf 140200686117023) (lf 9076870068535266394310) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 15772450916) (lf 1368103) (lf 1368103)) (lf 11806208975238779502624) (lf 132506789404841)) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 6241787981) (lf 132507192107217)) (node (node (lf 87421443301523) (lf 10940039198) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995749) (lf 122609976533143) (lf 8523849851)) (node (node (lf 52229017165847) (lf 125356405981236) (lf 52229017165847) (lf 52229017165847)) (lf 106115557187765) (lf 140202699579551) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153027620231053472) (lf 68727060930637)) (node (node (lf 5570207763) (lf 9664225296) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 6376005711) (lf 958515)) (node (node (lf 6715326495144419672198) (lf 1376291) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841239) (lf 14967087323) (lf 14020088513050675347516)) (node (node (lf 35736342749201) (lf 131953610063926) (lf 35736342749201) (lf 35736342749201)) (lf 9298023808194401697948) (lf 1876069) (lf 3293467))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (lf 368675) (lf 15369543813) (lf 8855504637150434525356)) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 62127843434569) (lf 2056403)) (node (node (lf 1269787) (lf 15302156388) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 14832853149) (lf 14093884496544902398014)) (node (node (lf 12953329821) (lf 14362001475) (lf 12953329821) (lf 12953329821)) (lf 69823216672815) (lf 1892455) (lf 3326251))) (node (node (node (lf 684626317392527492) (lf 3391859) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094009381) (lf 4899528713) (lf 140203773452495)) (node (node (lf 10537312389) (lf 11275567132) (lf 10537312389) (lf 10537312389)) (lf 12550840499) (lf 1728659) (lf 974903)) (node (node (lf 51129237069845) (lf 1597608) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026805) (lf 69825364418591) (lf 17249067261)) (node (node (lf 55528894341157) (lf 15301640264) (lf 55528894341157) (lf 55528894341157)) (lf 105015642808479) (lf 9076870068535266164902) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 15435915366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691421857) (lf 1925227)) (node (node (lf 783713206245908614) (lf 3441023) (lf 783713206245908614) (lf 783713206245908614)) (lf 7449600047) (lf 7315628109) (lf 132507057660081)) (node (node (lf 100615985504407) (lf 105563719991326) (lf 100615985504407) (lf 100615985504407)) (lf 99517749035156) (lf 1108003719927611542) (lf 8523833403)) (node (node (lf 86441664369572614550798358) (lf 131953475846196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 14832771233) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 581699) (lf 110016382146554406048989228)) (node (node (lf 10403094675) (lf 125353990062096) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 7449862223) (lf 974899)) (node (node (lf 2214797333) (lf 12214255651) (lf 2214797333) (lf 2214797333)) (lf 1107989974220161174) (lf 14967070875) (lf 139105067180253)) (node (node (lf 88521357631641) (lf 13087801408) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 59930162274341) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3260781) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 56630687899719) (lf 69826572574823)) (node (node (lf 86321931657363) (lf 10201137176) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 12396576851988690042896) (lf 1728691)) (node (node (lf 10404369013426366930962) (lf 1335403) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 1810589) (lf 141304358756543)) (node (node (lf 12953329809) (lf 15435874371) (lf 12953329809) (lf 12953329809)) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3326257))) (node (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 1695949) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 14832787653) (lf 7986798679)) (node (node (lf 51131384602653) (lf 15436415078) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860085) (lf 17114587355) (lf 17249067201)) (node (node (lf 99517413531813) (lf 16107044936) (lf 99517413531813) (lf 99517413531813)) (lf 7084410014100092207262) (lf 7047274597) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 139653412798566) (lf 100616656707719) (lf 100616656707719)) (lf 141300197744801) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 83572547584016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 118209782161559) (lf 117658348077086) (lf 118209782161559) (lf 118209782161559)) (lf 34638441930791) (lf 712729) (lf 17114816731)) (node (node (lf 8191075032088930599054) (lf 12214362166) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 140752388325536) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 1630403) (lf 132507057823917)) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 14027448463) (lf 811091)) (node (node (lf 88520954929289) (lf 1597475) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558581) (lf 1810525) (lf 1153060609606910140)) (node (node (lf 88521357598865) (lf 126456722931776) (lf 88521357598865) (lf 88521357598865)) (lf 35738356211759) (lf 107598678076773038304034852) (lf 3211559))) (node (node (node (lf 40133315338247) (lf 3285391) (lf 40133315338247) (lf 40133315338247)) (lf 1925295) (lf 118211393151111) (lf 69826438291503)) (node (node (lf 12147925139) (lf 10201423896) (lf 12147925139) (lf 12147925139)) (lf 8855301943827497320592) (lf 14027432081) (lf 958517)) (node (node (lf 102815008776339) (lf 16912449571) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 16980353229) (lf 140203773386943)) (node (node (lf 319523) (lf 1925315) (lf 319523) (lf 319523)) (lf 106115691372703) (lf 131407277777095) (lf 3473717))) (node (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 1695939) (lf 62129856946281)) (node (node (lf 47832447000599) (lf 125354795368476) (lf 47832447000599) (lf 47832447000599)) (lf 31339638579237) (lf 14765670548) (lf 17114783959)) (node (node (lf 103914654638235) (lf 16912810108) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 14967038111) (lf 17248952513)) (node (node (lf 125906229469349) (lf 126458199326806) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 7047274569) (lf 3547567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28c60d583c10819 0xcea519c34712d1 0xcda199c3330d96 0x7f418d433b85da) (w 0x1c3c3a740ed81da 0x28de37a83d1146b 0xf6e1ed83e504c9 0x28e635a86bb0e9d)) (q (w 0x20ea51dc7770b49 0x129403f483b9112 0x1bfc2c68510947b 0x1764360832a947f) (w 0x290e44987e29483 0x7d2522c889110d 0x343c187850f6e 0x1b2c36a85e8948f))) (q (q (w 0x292e32b874c9493 0x293636486cf0ec1 0x13fc31d803f08a1 0x13b438d873d09fa) (w 0x5f405b8162949f 0x6241af816a82fb 0x1af41944a518306 0x13fa52ac74f14a7)) (q (w 0x296639e8a578d9e 0x41c52dc2e30651 0x297e38c873c94bb 0x464530c6ff0a29) (w 0x2996449889094c7 0x1cc43a78a67910a 0x29a638786f30ade 0x29ae08781150041)))) (q (q (q (w 0x144e28986c90a31 0xc1a28cca4510c9 0x18ec4c74a6d819e 0x1cf2537c9971332) (w 0x70c0a54a718d8a 0xf641f1826494e7 0xf8e0e0814a87b3 0x21d253ac5a70ba9)) (q (w 0x1d0253bc8911126 0x13fa53cc7190ee2 0x22243fb4a7b81d6 0x29fe441880e94fb) (w 0x1d0242bc85f10ad 0x21b43614a818e32 0x1ddc2cf486d8f36 0xfd61fa82649507))) (q (q (w 0x1a223eec87b0fb9 0x70c48b4a858bf6 0x1f62543c14b03aa 0x2a2e1938a899486) (w 0xcda546c3f30665 0xc22547c70107e6 0x29f43ed4a918686 0x2a5638383369527)) (q (w 0x145254bc70f0e95 0x1c3c3a64a998afe 0x2a7638c873e9537 0x7dc0ff8a0f04c9) (w 0xf0c3a74a9f83ca 0x2a8e44987f49543 0x2212552c76f1501 0x290c3fa4aa79126))))) (q (q (q (q (w 0x2aae0fb82649553 0x992556c0eb11e1 0xa441934aaf858e 0xb4c2184291852a) (w 0x2ac60db819e852b 0x1042548c2e31521 0x1abc1814ab3876e 0x3ac4b34303861a)) (q (w 0x2ad6075898a861b 0x210c55bc89310c5 0x2aee07589829573 0x1eaa55ec63b0e89) (w 0x3ac4cd47918f22 0x1f3441688128f57 0xce255fc25308ea 0xbc418a4ac1843e))) (q (q (w 0xb4c2154ac381be 0x2b1e1ce8740958b 0x1d02564c1c10345 0x1e543e74acb86da) (w 0x2a2c54847cf84a6 0x222443b4a8b8686 0x13ac27f4acd8fb6 0xb8c3778a8a959f)) (q (w 0x2b4638083369517 0xcda569c21f0665 0xea43a04ad585ea 0x2b6638e826495af) (w 0x512531c58f14c5 0x3945564adb836e 0x2b762b184fe955b 0x1f6a56fc27504c9)))) (q (q (q (w 0x180446d4ae19112 0xfac1324ae391c6 0x2a8e551889095cb 0x7544c24ae78822) (w 0x2bae0ea89ba95d3 0x922576c5950e81 0x21e2577c1e503ce 0x2bce3fc8af190f6)) (q (w 0x2bde2088af58e16 0x23ea57cc1cb0289 0x15fc2894afb86fa 0x224e449884295fb) (w 0x2bfe36486d70671 0x166a580c71b0a79 0x1c0419c4b038ab2 0x2c1e1708338960b))) (q (q (w 0x2a923e6c7cd04a5 0x16142d14b098aaa 0x2adc4484b0b8386 0xd6c15083fc9123) (w 0x2c36448874c956f 0x19ea56bc55d15ad 0x12842444b0f8986 0x168c2d284c10a5e)) (q (w 0x2c4e169842e9623 0x246e487891b0041 0x2c5608c811d0226 0x252c4e88a6b123d) (w 0x1c1c19c4a6b962a 0x79c0f48939162b 0x46c0888020962f 0x103258cc9eb1366)))))) (q (q (q (q (q (w 0x1f744454b1b9552 0x2c7643d888a8fbb 0x1cc258fc7dd0e61 0x113c2804b218a7e) (w 0x2c961e183269647 0x1bd41e18b1b064d 0x29f653e88869637 0x3840a64b27881a)) (q (w 0x2cae39186d89653 0x2cb623a8a7f10b9 0x1c643b04b2f8cc2 0x225c43d87e69663) (w 0x2cce3a783270fcf 0x343e488730f11 0x172413e8650966b 0xe9c1324b378b8a))) (q (q (w 0x2aac18b4397872e 0x2ce617183049557 0xc5a59dc6b90b75 0xdb418a4b3d85da) (w 0x2d061718326967f 0x2d1637a8b43867e 0x68c0cf836307f1 0x1e4e3ca8792968f)) (q (w 0x9923cac2f1018d 0xc5c18a83e904f6 0x9925a4c2ed0676 0x1c3c3964b4b85e6) (w 0x2d161e18b44969b 0x1b62599c3c31665 0x1c3c3984b4f8e36 0x2d4e1eb842c96a3)))) (q (q (q (w 0x26ba5aac8850e61 0x10325abc9a70c56 0x2d6e1838b599526 0x1a7c25c86450911) (w 0x1a725aec43f0d4a 0x29725afc6a504f2 0x2d7c3294a5d8df6 0x1c841324b618d3a)) (q (w 0x2d9653e872e96c7 0x1eb25b3c6810e5d 0x1e2400647ad8f32 0xa6c21547898f16) (w 0x127c329478b8542 0x27da5b4c69f0d4a 0x2caa5b5c9ef0c56 0x12543964b6d89e2))) (q (q (w 0x89c5a5833696df 0xbb41894b7183ce 0x1fae3cc87ea96e7 0x2c925bac21d04c9) (w 0x1e643f04b77868a 0x1f8659a82528f33 0x94a59ac6290e59 0x1b0419347c98f92)) (q (w 0x25c411089a296f3 0x2df635c85b896f7 0x992408c81108e9 0xe541324b7f871e) (w 0x29f439a4395874a 0x1b441b08aaa874b 0x21ac4344a7d8c4e 0x162c0ae853c90d3))))) (q (q (q (q (w 0x9ec18a458b8e3e 0x2dde37a8b769557 0x171a061c0c305f1 0x3ec1964b818c92) (w 0x1af43a74b838dea 0x1e143c1800c970b 0x1e161e88b828f07 0x2e0e157836d0851)) (q (w 0x1d8a5b1c62716c5 0x1adc1924b878e32 0xa041d54325865a 0x32429f84fe865b) (w 0x2e2e22785c89713 0xcaa5c6c3f30ed5 0x14523cdc79b0fc6 0x6123f1c0f70ace))) (q (q (w 0x1e40524b8f82b2 0xc1c35e87309723 0x1e5e3cb87db110e 0x14123edc2e1066d) (w 0xbd436c4887889e 0x5640634b9389de 0xfb43b54b9581ba 0x2e5e35e830687db)) (q (w 0x612599c6f51665 0x69c0a6415d82ba 0x2e6e1e08b429733 0x1cb25cecb590609) (w 0x13ac28a4b9f8c56 0xda41b386d89743 0x18c41c4872e86d3 0x11d453f88269747)))) (q (q (q (w 0xeb61af83ac904f 0x103a1f6c72107d9 0xe2c47a4a7f8572 0x2dfe1cc8b7e974b) (w 0xed25d3c27b0761 0xc1a1d7c3af04ae 0x15fc2ce43b59512 0x16e422285049753)) (q (w 0x16725d5c6b90a7e 0x13ac2804bad8972 0x1ace35985b8975f 0x2ec62b783c90e9d) (w 0x2ece352849f0d3d 0xc4a586cb0d0d0d 0x9e439f86d104ea 0x2ede32b874a976b))) (q (q (w 0x5560a98155157d 0x1d2c5dcc8910d11 0x2ef643d88969777 0x2efe12a825707f5) (w 0x10b414f827705b9 0x2c7441e4bc1885e 0x14425e2c72f1787 0x73c1d94bc78af6)) (q (w 0x13cc28b4bc9885e 0x1a9a5e5c707024a 0x9922f0c6a30bc2 0x210a1c8c391073e) (w 0x175c397839f954e 0x2002421c5a70c56 0x1b8442148019106 0x16402d83389087))))))) (q (q (q (q (q (q (w 0x2f360f6831a954f 0x2afa5e7c4c30cf1 0x82a5e8c65d0cbe 0x16ac2f44bd38082) (w 0x1a1c43d886697ab 0xa841174bd7908e 0x2f5e5eb85d697b3 0x2f625edc04f0295)) (q (w 0x145c19c8337154e 0x18ac5eb4bd9823e 0xc5a5ebc5a70cae 0x2f76073814d0066) (w 0x10ba5efc56f146d 0xf741c84be1858a 0x2d4a5f1c42f0862 0xb3c16282650722))) (q (q (w 0x1ae42ea4b5397c6 0x20f643d883c97cb 0x2eea5decbbd108d 0xb3c1ec4bbb8e1e) (w 0x21225f3c42d0862 0x64c0bc484990d6 0x13642d141918322 0x2fa62bf85a28327)) (q (w 0x2f645f5c11f162d 0x13642bd85a297b3 0x15d42a5859e97db 0x2fc6042815497df) (w 0x54404180850fc1 0x6a40cb819902a6 0x1f86315872e82a7 0x47c28b85e30671)))) (q (q (q (w 0x20fe435883e97e7 0x2fd60a58031028d 0xc5c18a835b174d 0x2fde14d842e974f) (w 0xf5c1ee82cf04c9 0xcd25fcc42d0862 0x2c7443c4bfb844e 0x1a7a58ec73110f3)) (q (w 0x15543a04bfd8efe 0x992600c77d17ff 0xf8419a4c0387ae 0xcc18d4c058e02) (w 0x2940384c078062 0x18ec39f4c098102 0x2b7e14e8ade9817 0x1402606c0510bd9))) (q (q (w 0x1b5418b4c0f81d6 0x304e38185f09823 0x169260ac4eb181d 0x1e4c0064c17893e) (w 0x5ec03981548f27 0x144a039c1a902f2 0x1c0c2f641798afa 0x10b260cc5ab0c16)) (q (w 0x2dfa60dc36d076e 0x2fdc19a4c1d858a 0x8a419c4bf787ba 0x10bc1ee8b7e983f) (w 0x1bcc5d84c218862 0x30961ad83fa9847 0x2b92613c3c914d1 0x9741d84ae587e2))))) (q (q (q (q (w 0x30ae13b82d91853 0xcd2616c207062d 0xa8419c4c2f854a 0x994618c2ed0676) (w 0x1a8a619c6c50e3a 0x169c2eb4c358c52 0x2fee3828bfa986f 0x309261cc7050675)) (q (w 0x31a61dc33b1862 0x2aac18b4c3d8d92 0x30fe2be8a609557 0x310610783b70665) (w 0x2f32621c6570d0d 0x1ffc3fe4bcd86da 0x311644e840f0ffb 0x1a2a623c29b0665))) (q (q (w 0x2b9419d4c4989aa 0x115c2d385d89897 0x30c45a48c3a989b 0x312a61dc2ed062a) (w 0x1bdc6264c4b8e02 0x71c1ec842e989b 0x211e43d8846989f 0x13fa43dc31d17d5)) (q (w 0x159c2cf4c518aaa 0xe841c9826498a7 0x95412e83b298ab 0x315414f8b8698af) (w 0x316e368876298b3 0x10ba62ec5ab0bcd 0x1402623c3dd188e 0x3a40a68c5f806a)))) (q (q (q (w 0x9e42e34c618d92 0x1c3c6228bb098c7 0x1ed2632c6f30792 0x170439e47b58ffe) (w 0x2ec63878bb08b83 0x319e4d8838511e5 0x1da43b2866b16c5 0x28741c2890098d3)) (q (w 0x27e41c288fa98d7 0x18ec5e9831698db 0x141452c86d70c86 0x2f4e075855514f6) (w 0xc5c55585c30c9d 0x141452c86d70946 0x31be075855514f6 0x2b9e5d883c915cd))) (q (q (w 0x1554637862114b1 0x31a25e9cbd301d6 0x1bf433183ed07ea 0x308460e8bf887eb) (w 0xe641678430983b 0x1d9c36287689843 0xbb417881308ecf 0x31be2b78a348ed3)) (q (w 0x8b251ec03b1479 0x7a417c422d83ce 0x1c96313872485f3 0x19da33dc6230cf5) (w 0x10fc23346778c46 0x16b622185ac88cf 0x1142232c43f08c9 0x79c1154451887a)))))) (q (q (q (q (q (w 0x8c60f382308457 0x11a2117c1e7045d 0x188c33c4469887e 0x1936310864c8cf3) (w 0x1942327c6210c9d 0x188432946518c42 0x82e0f2820a8ca7 0x832104c1e50411)) (q (w 0x188c587420d83ca 0x30e1b380c2961f 0x2f3a56fc1e515bd 0x186431c4bcf8c46) (w 0x18de30c86368c73 0x85a10ac1df0429 0x10e4274421783be 0x116e21b845a89d3))) (q (q (w 0x11220f9c1dd03e5 0x186c3304449886a 0x16a630e85a88cc3 0x2a420fac1dd03e9) (w 0x259458c4a918dbe 0x31362fc8c4c9633 0x1d3a638c6f11495 0x1bd45504c738dd2)) (q (w 0x2a2e36f8a8a9543 0x2ec2592c6f51649 0xe9c5da4bb18de6 0x31be3798c6e976b) (w 0x2dc2588c43d1621 0x9645ae4b718e0a 0x2f5e2fa8bd696bb 0x2fca527c485149d)))) (q (q (q (w 0x108c62c4bf38e06 0x2b9e3798ae698b3 0x2d225e8c61b17a1 0x17d44214b499862) (w 0x2f6618e8bd89087 0x32523c1dd148d 0x1e1c006478f8f1e 0x363c6800c8f0f)) (q (w 0x2ca024c79d0091 0x1f1412940b38f46 0x1e763e382528f1b 0xa62129c7cb04a5) (w 0x1fbc1ac42998fa2 0x1e8e406847486b3 0x11d23e2c80f08e9 0x205423a47c79026))) (q (q (w 0x126640b849888eb 0x13a23e5c81b09d1 0x20d42d444e9903a 0x1fbe41b85a88fa3) (w 0x1b0a2d4c8330b51 0x21c4361480d90de 0x126644484988d87 0xa62406c8891019)) (q (w 0x20c43d9429990d6 0x1ec63ff87b08f67 0x1223d0c7ff0f41 0x1ffc05940498ffe) (w 0xd663ff83588167 0x1e323dec8810f79 0x22043d1478d9102 0x1e1e44187868f47))))) (q (q (q (q (w 0x1f123cec8830f39 0x220c2d447c59106 0x1ee643987b88b53 0x20223e0c8730f81) (w 0x21cc41047ff90e6 0x1f2e43987ca9013 0x21423e8c8730fa1 0x217c006480f90be)) (q (w 0x94e42f8252801b 0x1e9a3cfc82d0f3d 0x20b43d747a7905a 0x200e41688028f5f) (w 0x1e3a405c82d1015 0x20b43e3478f905a 0x1f5e3f987d68f8f 0x823f9c9df0041))) (q (q (w 0x1104010447f88fe 0x10f621e80208883 0x82409c93f0041 0x10cc010481593ba) (w 0x10fe21f80208867 0x82221c4430041 0x1214010447988f2 0x205e4b78020890b)) (q (w 0x8240dc9d50041 0x26dc010481d939a 0x20b64f380209043 0x82418c9eb0041) (w 0x2744010483393c6 0x20de4d08020906b 0x82428c9d90041 0x2624010485f91aa)))) (q (q (q (w 0x21be458802090d7 0x1222010c8f90041 0x250c244401f803e 0x5600a848890e3) (w 0x21c200dc01b0911 0x25643f9448992b2 0x16b60f585ac8fe7 0x204a061c1e90185)) (q (w 0x255c40a481383b6 0x10ce4a08432902b 0x1fba221c1eb0885 0x78c2d447ef83c6) (w 0x1f460f187d08b53 0x206a40bc931102d 0x251c40e481b929e 0x208649e882090e3))) (q (q (w 0x20c2416c9611059 0x2574419483192ca 0x20d64a588349067 0x214241bc939106d) (w 0x232442f485192a6 0x21ae49a886a90bf 0x82437c8a710dd 0x2dc4199402191da)) (q (w 0x22063788bd690e7 0x3162441c47b149d 0x1c1c5ec4889882a 0x6c00a8440914f) (w 0x13bc52686691163 0x46c088882091ab 0x1cd431485ca91db 0x1414280853f0da6)))))))) (q (q (q (q (q (q (q (w 0x24fe57a841291f3 0x190446a85811161 0x296427784ed0c42 0x2bda458c55509fe) (w 0xdfc48448d58792 0x44421e494386fa 0x41c194496f8236 0x1b843f049898782)) (q (w 0x268638285ec8fc3 0x1fac19449b78442 0xf445ef8343113a 0x2736376810705c6) (w 0x171c177863f0761 0x7fc608831b062e 0x137434e49d18c22 0x160400d49d58c7a))) (q (q (w 0xa043a049d98aee 0x1b3c4efc64f13bb 0x296427f85050946 0xa7416f49e38aaa) (w 0x1f840b9872c93cf 0x22543da8a45032e 0x15bc1e88bdf113a 0x8324f5c62b0e1e)) (q (w 0xd0c52e4a4f84ea 0xec418a4b7187a2 0x2f5e36887211556 0xb8c3858acd060d) (w 0xbc418b4bd98686 0x2b945684c5983fe 0x2bce579840c98eb 0x31de1a6837d127d)))) (q (q (q (w 0xf24579caf30e15 0x36c074881698f3 0xae43158c4898f7 0xd1c1a689829893) (w 0x183c331869e98fb 0x1d4269849898ff 0x12663198543088e 0x134e4cb86571321)) (q (w 0x32061e483c11365 0x28c257bc2b915ed 0xc5a57ac34715ea 0x32161768c8383fa) (w 0x321e4d38601135d 0x32264fd86051429 0x322e49086051239 0x3236300860713dd))) (q (q (w 0x323e4d386051345 0x324650986011455 0x324e1bf838511e1 0x325657f821f0881) (w 0x284a4efc9df0e79 0x166a64bc6db0dba 0x326e2c08c9989b2 0x29ec64ec4ef0879)) (q (w 0xf044d14c9f8a0a 0x1b7c4c74ca1923a 0x128c4ef4ca38dba 0x297c38c8ca589fa) (w 0x18144c74ca78aaa 0x18144fc4ca99316 0x1b844f54cab9426 0x1cd45d587e093d7))))) (q (q (q (q (w 0x18ac432883b148a 0x6625d5c6e11892 0x664043819717e2 0xb8c1da8a5c810f) (w 0x205a1dac3c1067e 0x21aa5f8c11b0222 0x17a2656c11b0222 0x16ac3318caf8442)) (q (w 0x10ba658c7010c22 0x31544448cb387ca 0xb0c1668c029113 0x10ba601c431085a) (w 0x31541618cb587ba 0x22242164cb79806 0x32e601e83129113 0x29142dd86b90e59))) (q (q (w 0x16f265dc6e11076 0x9e456c4cbd83da 0x1d9213cc7450e82 0x9f41054ad98e32) (w 0x1b441898315007a 0x99265fc7450e82 0x1e22660c2cd0586 0x1b3c28b4cc381f2)) (q (w 0xf4407d8a54998b 0x331e175832894ab 0x1bfc56c4cc981f2 0x333638e87409997) (w 0x13fa667c12b0a29 0x334e2b18cd181e2 0x208266ac0f309fd 0x335e00a801b003e)))) (q (q (q (w 0x145266cc6bd064d 0x6c4184cdb81ee 0x175266eca29002a 0x33862d38cdf8cae) (w 0x2532671c3cd0e9d 0x33960ee81e30b76 0x20c2661c0fd1985 0x3ec1944ce7825a)) (q (w 0x33ae31585b899d3 0x186430f872f1445 0x33be38787e099db 0x33c6252803b08a1) (w 0x33ce07881890a06 0xde467ac7130e61 0x33e637f876a99ef 0x1d3267dc7030a21))) (q (q (w 0x2a7267ec28b051a 0x4ac28b4cff8ee2 0x340e22f801a9a03 0xa2c1448cd919f9) (w 0x3416176831499b3 0x16ea683c76d1661 0x1db46654d098c3a 0x34361b98cf49a17)) (q (w 0x30da022c0450bb1 0x21f2687c28d0512 0x10c0224d11907e 0x344e33186a4808b) (w 0x2dca68ac5a70b71 0x125c2df4d17873a 0x1c5c6394d198926 0x13ac2814d1b877a)))))) (q (q (q (q (q (w 0x342630c8d089a3b 0x334268fc3bd0819 0x16cc4364cd189d6 0x2df439745b38e52) (w 0x3486020843c8e53 0x348e1b983bb0819 0x5400f801b1035 0x349e3758c369a4b)) (q (w 0x3482694c7070675 0x3dc2894d2183ca 0x34b6095833c9a57 0x335a697c5670a25) (w 0x1b5c28a4cd79386 0x34be2298d2e9a63 0x1042044c0890139 0x18742dc4d33878a))) (q (q (w 0x1c5c3a64d358c32 0x34e6424887c9a6f 0x18da540c76d1501 0x198242cc7c710b2) (w 0xdcc68f4d3b90c2 0x199c11385e89a3f 0x5400d88349a7b 0x1d4269fca03003e)) (q (w 0x2a8c3a8c7530d62 0x2ef43a847538822 0xca435e8aa09a83 0x31a26a1ca4314ca) (w 0x3412634c77507b6 0x1d3a6a2c39b01e2 0x2f0c2dc4d4794ca 0x1b84319848d0e5a)))) (q (q (q (w 0x3dc2298512891b 0x140425084509787 0x4406f8d4989fe 0x2c9e5938b509a97) (w 0x1c7439f4d4d8786 0x144402c812e9a9f 0x542284d518a2a 0x13fc28084a11aa7)) (q (w 0x1d8436685e69aab 0x2d965b2840c9aaf 0x3376514801f19b9 0x9926acc6f50e99) (w 0xc4a162c2cf058a 0x82167c1e903ca 0xca26adc0f101e6 0x350a6aec7f51486))) (q (q (w 0x37c21f4d438dea 0x18c41d284129abf 0x37c6ad43a58706 0x7a45a784889ab7) (w 0x350a6b0c443087e 0xa941154d438786 0x16b26b1c5ed0bce 0x37c28045ad8c4a)) (q (w 0x32e665c83149acb 0x2cc46b3c2a90ced 0x13cc2204ccb9996 0x2d863348b609ad3) (w 0x297a6b5c07b0311 0xc526b6c6410abe 0x1daa6b7c0f1072a 0xac46994d7187ee))))) (q (q (q (q (w 0x111c31985b89a67 0xf0419444478dc2 0x128c2284d7381f6 0x35de023845a9aeb) (w 0x1be41df8211064d 0x35ee109832a9af3 0x1f343e4878f1986 0x12c425685d49afb)) (q (w 0x12c610c8334895b 0x35f26bfc5870a21 0xdfc3974d7d8df2 0x177c26184669b03) (w 0x2d400a843e9b07 0x13f428085530a8e 0x143c2324d8580b2 0xc52287c0590982))) (q (q (w 0x42410b4d8781d6 0x29c01780809b13 0x38c18a4d8b814a 0x363e074814c9b1b) (w 0x51a6c8c80d1129 0x41c4f54d9381b6 0x18ac3878b0c93d7 0x36562aa8744961b)) (q (w 0x29ea6cbc701170d 0x1c1c4b98c270a7e 0x31ca6ccc3850d92 0x164c5764d9b8ace) (w 0x36763bc873c95db 0xbb417d830d0629 0x368628e89729b3f 0x25dc3828c31023e)))) (q (q (q (w 0x1fec43486890cae 0xae426a8607081e 0x1de44c0897d0792 0x70c48881a70ede) (w 0x7544b581d31152 0x25ec6cf839706da 0x103e4988bd31262 0x103c3fdc30d028d)) (q (w 0x2fc26cfc97105f6 0xbb42078d9f17ba 0x1554282440f92e2 0x368e31d873c9b3f) (w 0xf7c6238c550859 0x1c044444da5822e 0x14463d488987c2 0x13ac0a3814b0a2e))) (q (q (w 0x138a6d3c707023e 0x369c2c8847b1106 0x15542d2859f0976 0x31541628cb49b53) (w 0x36a26d5cbf90726 0x1df465b8da51112 0x259c1a6896b03aa 0x103e498897b081e)) (q (w 0x1df45e9834312cd 0x2f4e20789691262 0x103c5e98a3312d5 0x30b45f8833a881f) (w 0x26025e9c2ed174e 0x17826ccc7011b32 0x25f42cb85530ca6 0x1041178bab0a0a))))))) (q (q (q (q (q (q (w 0x25d4105811b0c0a 0x36645e9833b066a 0xc5c1d88c2b04ba 0xbb45558ba7062a) (w 0x28cc36d8967061a 0x70c4888971069a 0x25ac1c281d31152 0x25fc0e588ef03aa)) (q (w 0x10410545e1881e 0x2f4c2828aab062e 0x259c1768d99061a 0x16641a68a330db6) (w 0x2444477896b0bc2 0x25fc0e181cb03aa 0x1c1460f440f881e 0x28ce36b8c0e8bc3))) (q (q (w 0x25a25d5cbdd006a 0xc340748bf10686 0x2f4e207814d0296 0x2c825eec35f02d1) (w 0x1442334bf186da 0x307e28a85170af6 0x303254cc1191531 0x36844b84c0d809e)) (q (w 0x366628e89709857 0x1340898035102d 0xd0c4b387fb182a 0x103c6158da712d2) (w 0x13c0a4440f97a6 0x18a42dc47fb8672 0x369608f851497a7 0x3154215869119fd)))) (q (q (q (w 0xc2a335cb870cd6 0x8941994cff8192 0x1dc63b88888844b 0x532444c77b1b55) (w 0x2bfc28b4da780ce 0x13042334da9823e 0x36be28b85151b5b 0x5226d8c6570ea1)) (q (w 0x28d44bf4db381ee 0x30841ed842c9b6b 0x36e608e814a9b6f 0x36ee4b885ff12ed) (w 0x301e0738c070291 0x5326dec11d0291 0xc6a6dfc147009a 0xd4020814d084a))) (q (q (w 0x370660885c8884b 0x25f2105caab0415 0x171a6e1c9770bf6 0x25f26e2c63f0406) (w 0x16ac2e34dc78c0e 0x372e3798a349b93 0x145a617c2a9185d 0x19643a54dcd89d6)) (q (w 0x2ede3788bb69b9f 0x33ae2d386e119d5 0x13f2448c8910d09 0x30bc5b14dd189d6) (w 0x374e57287670eca 0x25c26eacd31066d 0x103c6ebc8cb0a42 0x5ce0b98196881f))))) (q (q (q (q (w 0x32da6eccbbd0e99 0x4b46e64cb783ae 0x169c2fa85ba9bb7 0x77c0f083269bbb) (w 0x37862d586d89bbf 0x378e27e803f09fd 0xc6c18a82f11a41 0x379e05b84329bcb)) (q (w 0x14cc29c8de309fe 0x2d9e5b3874c9bd3 0x13fc6f3c0e91bcd 0x37b629089ca9bd7) (w 0x16e26f7c0ef09fd 0x1de44414df19a22 0x37c43854df38a66 0x10d436e86011be3))) (q (q (w 0x181c4e544358876 0x1de427085a09beb 0xca466d89ce9bef 0x10d266dc3c11312) (w 0xe1457a4df98c56 0x5a41b383149bf7 0x37f60ff831a86cf 0x37fe37e86630ec1)) (q (w 0x2d52531c4eb14c5 0x10e4171837f10da 0x13ac6f54b558876 0x2eb62bd8bac9bd7) (w 0x59203ec07d14a1 0x272a528c1cb0386 0x380e4e78e018a3a 0x1ac4b64deb9bd6)))) (q (q (q (w 0x381e11985e89c0b 0x19a4704c5810ecd 0x59c00f83631c17 0x542194e0d82ca) (w 0x384626c8e0f803e 0x3832709c9db093a 0x1dcc58585530aae 0x9540404e0d93b6)) (q (w 0x7c0488b47014a 0xd9a048c011017a 0xabc2b3809117ba 0x1ff4532840b146a) (w 0x223c4428919115e 0x69c0d581b3130e 0xe145938b550e62 0x279447b86db0e1e))) (q (q (w 0x276c2aa85530aae 0xf0c37783470a7e 0x37ac7098e0d13d2 0x2464cf89b51bd2) (w 0x1b4c2e580330299 0x113c12b85010ca2 0x37a42198a5102d2 0x2d5628e89ce86cf)) (q (w 0x29145a889e9187e 0x272c303870b10ee 0x274c1b380c5017a 0x279447b83851bf2) (w 0x14fc2aa85530aae 0x1bbc4da83471bd6 0x24604889e1133e 0x31636d855513c9)))))) (q (q (q (q (q (w 0x37ac0628de70121 0xd9e0e081468123 0x2f45eec1d5028d 0x3816702814c9bd7) (w 0x38140e481c102c9 0x2446f38deb0866 0x1c0c28b40919bd2 0x37a643b870a9bcf)) (q (w 0x1d026f5c70f101a 0x13747084e058746 0x1dfc6fc89e09c1b 0x384e6f688d29c23) (w 0x158c3a140918122 0x1c2c355874c9c2b 0x224c42488751132 0x275c2fd86570baa))) (q (q (w 0x273c2bf85150e06 0x1bbc21d84370a3e 0x36cc1944e178692 0x36ce20687f51486) (w 0x1c6443686f513d1 0x386621d84390e1a 0x210270dc4db0b45 0x130428b4e1d8f32)) (q (w 0xd041944e1f8a2a 0x50a710c2e301f6 0x14020dfc1bf00da 0x532711c4ff0942) (w 0xb540544e25806a 0x203417189869c4f 0x38ae6ae840c9c53 0x1752716c37f1369)))) (q (q (q (w 0x276c7064e2f8caa 0x38c63878aa09c1b 0x31c4719cbbd0ba9 0x38d621d84370cae) (w 0x141271bc3d11c41 0x16428a4e398aa6 0x117c2894e3b8a22 0x59400d81291c7b)) (q (w 0x38fe00b855d0ab2 0xf040cb87b30fd1 0x1fa61a280fb1ae6 0x145a720c1290a35) (w 0x6f42cf4e4380ae 0x18ec32084509c8b 0x12ec26e801a9c8f 0x39262cf85a50a6e))) (q (q (w 0x359e3b08d670ec9 0xb8c371833f060d 0x3936032824a9c97 0x141436b87390629) (w 0xc1a39cc0eb181e 0x14ec0b44e4f86fa 0x39456e4e518e3a 0xc1a72ac4eb1ca7)) (q (w 0x1944b64e578716 0x14e429984fe9cb3 0x39760e3859e9cb7 0x340a72fc6cf0e81) (w 0x4a42d0851b093e 0x1c7429d816b0afe 0x1d0400b86c50d9e 0x15740e783a30e8a))))) (q (q (q (q (w 0x5920b5c77d13b6 0x3972681c5370afe 0xd7c3a04e5d8efa 0x39443be8e5d02c6) (w 0x38fa72ec0171a06 0x340c72e8e618a66 0x5ae00b89db02d6 0x397600b8d031cc1)) (q (w 0x2784323843513a5 0x117c3bc86290036 0xd7c28987410e86 0x39440b281690252) (w 0x276c72e80171a06 0x212c3f58d729ca3 0x195c71a85d50d7a 0x27a44f089d70bf6))) (q (q (w 0x38ec5528df30e06 0xd7c0b089190782 0x5c681843b086e 0x394429c89db1cba) (w 0x234c1a4816b136a 0x385c4f04e5d8dde 0x30fc4f48df30786 0x5ac4da8e510a72)) (q (w 0x4a437788d30692 0x58e00b8e5d02c6 0x195c3858d390ba9 0x1c0c36f89d70bf6) (w 0x13ac6698e3b130e 0x1dbc3bc89e913c2 0x273c377843b086e 0x1b3c71d4df38692)))) (q (q (q (w 0x5fc3a04e178d8a 0x385c6f9855d0b3e 0x38044e7816311a6 0x2a820b1c99f0122) (w 0x1fa43d986bd1136 0x3ec0d683c1032e 0x15fc2be891913d2 0x5ac4da81630ace)) (q (w 0x1bbc048814f11a6 0x53e70089cf133e 0x1d120b1c7791c91 0x3954681416b982e) (w 0x2ae4542417f802e 0x22bc32b82b90baa 0x137c4f089b513d2 0x58c3be876f099a))) (q (q (w 0x38fc00d859f0b3a 0x10ec4ed843714a2 0x275c2ff845f002e 0x47428989cb08c6) (w 0x31c4355870a82c7 0x65e37783470786 0x1ece3be81d50b3d 0x32436f837d17b1)) (q (w 0x394c72d898711ee 0x14cc3d989b514f6 0x275c2ff81630a72 0x5fc28984631396) (w 0x38044e7814f023a 0x53e4cf86ef0122 0x1c2c53d8e2910ed 0x275c38789cb0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x38ec530870313d2 0x1bbc21d8439023a 0x279470183470db6 0x58e29985370a72) (w 0x384a0bfc1b10819 0x4745aa416382c6 0x1fa617183068a73 0x39444dc55709fd)) (q (w 0x13ac2898d03115f 0x340c26e859c9573 0x38d4072855313c2 0x275c0a2801b0bfe) (w 0x2ae4231805108be 0x30fc4f4870f0786 0x276c28e89cf09d6 0x14e400b8a510dde))) (q (q (w 0x58c4e58ded11a6 0x267c048814f13ca 0x14746dc89ce829f 0x384c4e58e5903aa) (w 0x246048814f136a 0x1a9a0a7c1ad0819 0x6c706416385a6 0x29462758a7a8a73)) (q (w 0x31a55cc51d139e 0x44c06c82f109e6 0x384c55c89ca96ab 0x340e27784fe9573) (w 0x10ba6f6c01b1c1d 0x353a150c2450542 0x276c29c4d4f8c76 0x37b229cc49d09b2)))) (q (q (q (w 0x21d43854ded93b6 0x53403584509be7 0x273c0758c150aa6 0x272c290851d11a6) (w 0x24646fd89e49c1b 0x70c2aa89b511ee 0x148446981d50396 0x25b470689cb0c0a)) (q (w 0x3144cf86ef13a6 0x47471e496d9572 0x10cc706c57b1bf7 0x30545aa8ded089e) (w 0x234c4e785470aa6 0x25b44e585210a3a 0x19424b6c0911572 0x34e43854ab98506))) (q (q (w 0x383e2ba8b009a73 0x14f2709c3c30815 0x1d9a714c5770e3e 0x10fa71ac4bb097a) (w 0x28fc0898e3d9c76 0x14744e786ff187e 0x160427b844f1396 0x1c3c0f689e911f2)) (q (w 0x1e64522880d060a 0x33c43f887711a6 0x25045ec870b0192 0x1b7c171843b0872) (w 0xe2c2a985471bda 0x37e44e9855711ee 0x1bbc2aa89e50686 0x15ec67d44f79bea))))) (q (q (q (q (w 0x275c4e7845d09d6 0x37b44e585ff0a3a 0x37aa67dc5530a8e 0x1f926f5c43b0872) (w 0x3dc194870d101a 0x1bfc61f83b70ec2 0x10e4275857b0ece 0x2bd44da4df58876)) (q (w 0x234c58581d51232 0x16042d189cf0a3e 0x27a43b986691bea 0x13dc4f08cfb1bd6) (w 0x27946f688f70716 0x15542a385570aa6 0x1b7c1a182e30dde 0x14e427b89e099f7))) (q (q (w 0x10ca27bccfb0a8e 0x144c08e81131bc6 0x147446989cf09d6 0x12ec25c89cb0a42) (w 0x275c3818cda8a73 0x2bd43fa85ff1486 0x26d448c837d1462 0x72c0ea81c311ee)) (q (w 0x273c275857b0b3a 0x1bbc290851d11a6 0x14e436f834305c6 0x14e64c389cb09ee) (w 0x28da66dc11514e5 0x10ec21c870f1b22 0x38643a14cfb8dde 0x1c2c5ec887506da)))) (q (q (q (w 0x1b7c1a182e30dde 0x274c6f5c6051b23 0x13f406484a30896 0x33ec4f28c511396) (w 0x15d448c89e91bda 0x273c275857f0afa 0x1b7c17185671c02 0x25b429c898709ee)) (q (w 0x1b3c39e4cfb933e 0x126c24f8df589fa 0x37b42768b009bf3 0x147c70b89ce9603) (w 0x39406e88d3090a 0x1f64183838b11ee 0x13fc6f1886d0192 0x2504276853d0e1a))) (q (q (w 0x386636f843b0872 0x18147088e2d17b1 0x112c4e5859b13a6 0x13fc27e80c90936) (w 0x384636f83430dde 0x37b470884eb1c05 0x13dc29c8cfb1c32 0x25b44c382e30686)) (q (w 0x3846048899f0dde 0x1b4c6c885f30b89 0x191c28284fd0192 0x128c6f54d918896) (w 0x314427e89cb0192 0x274c70089cf09d6 0x279458084f71b22 0x24429c8cfb1c22)))))) (q (q (q (q (q (w 0x267c4b6898709ee 0x13de0ea85a28123 0xca229cc1c30b21 0x1354344496d8786) (w 0xa04328499f8572 0x2c062788e3a93a7 0xc1267dc0db0865 0x3a467d4d9186fe)) (q (w 0x37ae07b832899f7 0x29aa700c66d0d3d 0x3a45914e1187a2 0x19403584329647) (w 0x386623385108867 0x522716c4f10a29 0x154c27e4e3f81d2 0xce2728c4eb1c93))) (q (q (w 0x88460f4e5985ea 0x10cc17a84f30672 0x10ce048811f0e0e 0x92272dc37d0819) (w 0x46c3fd4e5d8442 0x14bc2608dec8ff7 0x394427e85170a2a 0x37b608f870709d6)) (q (w 0xcf255ec7791579 0x37b44e74e518e0e 0x37b604889cb0a3a 0x297a730c55509f9) (w 0x39962aa8e638ede 0xc5a733c2210671 0x29a44f24e6981d6 0x31444e7853f018a)))) (q (q (q (w 0x1b2438383c914f6 0x27a44da8c3b1232 0x51c62581d50386 0xc54020836d12de) (w 0x25040758e691556 0x2441768ded13b6 0xd401f8148818b 0x74c219807093cb)) (q (w 0x47c4f28149028e 0x10ce67d80911bda 0x275c37485ff18f1 0x30fc23189e91396) (w 0xd341be84f91bb6 0x72c48c89b511ee 0x52c53981a703aa 0x47c38389870dbe))) (q (q (w 0x36a247bcded0122 0x2466383804f00a2 0x10cc48c88f70291 0x380c0628091023e) (w 0x7fc06c8316818b 0x23de1c2893e8867 0x337a4ebc57d0ec1 0x2e3221bc43b086e)) (q (w 0x7fc59e49e98e02 0x11dc26c8b60967b 0x118c6b44b618ee6 0x2e3638185130a2a) (w 0xc4a67dc29f0cf1 0x2aba6b4c1ff05de 0xb041254aaf857e 0x1c1419a4ded843a))))) (q (q (q (q (w 0x39ae37e85e69c07 0x17a42f5870308c9 0x125c29284749cdb 0xf2c1e78abe9cdf) (w 0x82602082089ce3 0x17542ec82930429 0x39d62d589b69ce7 0x1aa635786a90651)) (q (w 0x5400d801f10bd 0x37c3ca46af91c2 0x13c4707479589de 0xd8c0b44e0f8a92) (w 0x17fc3038a1a9cef 0x365e5728d969cf3 0xa0473dc35b04c9 0x39ba73ec7410e7a))) (q (q (w 0xc1c397802b0f26 0x90a73fc3050e62 0x90a017c039005e 0x3a0601e80398062) (w 0x35fe37f84f11afd 0x67a56dc11515b5 0x47c2894e779cee 0x39d63068e749d07)) (q (w 0x19da742c2710e69 0xc12743c2ab0992 0x291457083891d0a 0x2fde3688bf69d0b) (w 0x36460ee81e11b21 0x24cc371837f16b2 0x1ac62c881296b3 0x1b8c6c84e8980ca)))) (q (q (q (w 0x3a2e0e1814c9b23 0x12c2746c0e71859 0x47c28b44b187ba 0x8dc5f988a69d1f) (w 0x47c19c8e6909d6 0x251211bc70705da 0x2fce4a488a78a3a 0x195c2eb4237846e)) (q (w 0x3a4e0798c829d23 0x2512560c12d1581 0x3a5e4638e958a42 0x147c4634237846e) (w 0xe140d58af29d33 0x3a760738c849d37 0x3a7e08d81111025 0x3a7a750c70717e5))) (q (q (w 0x39a274fc2ed1d26 0xf5c61d4ea385da 0x3a8c0fb8c4b04ca 0xcec618895503b6) (w 0x204a625cea11d3e 0x312c752c0d901ce 0x3a8474f8339043e 0x3a4c4094c4b85da)) (q (w 0xce410f80df1d3f 0xc41244ea185da 0x147c4a44ea783fa 0x3a9c409812d1d53) (w 0x312c46382370662 0x15c74f4ea7816a 0x3a8405a8ea7066a 0x1c1c7544ea185da))))))) (q (q (q (q (q (q (w 0x3a8662588c71d42 0x912625cc4b1d31 0x49414e881303fa 0x8dc10c8c31066a) (w 0x8de17687071582 0x1c1c56081251d3d 0x3a66625894905da 0x99274fc2ed1d25)) (q (w 0x13cc06383631556 0x3a6419d8e9f1026 0x25243838ac1046e 0xbb44aa81db1896) (w 0x6ac20642379d42 0x2f561138bd49897 0x29a11bc237125d 0x204a053c4e103a6))) (q (q (w 0x3a664ec801f002a 0x2942750c9190295 0x290c6f94ea78aaa 0x3a9c28e89489be7) (w 0x3aae36b83169d53 0x1cfa754cea91289 0x2512756c5590c9e 0x181c4a24eaf8c0a)) (q (w 0x7c4094eb192b6 0x3a5a759c0150036 0x7042164ea99d52 0x35066a085d69d6b) (w 0x3dc4b1845302f1 0x224c1958b250bb2 0x78c0f081df1486 0x3ade3f3874c82f3)))) (q (q (q (w 0x10ba75cc567176d 0x77c7484ebb83aa 0x1944094e9183c6 0x1c3c5994ebd80d6) (w 0x77c2b3857d12c6 0xd1c754895f03c2 0x229c4a48237126e 0x1c2c0bc88749667)) (q (w 0x3aa44af86db0dde 0x252411b8937068e 0x17fc4a24179914e 0x5e64a881791d7f) (w 0x70c08c8bf51719 0x25240bc81db1d83 0x3b0e5998e97114e 0x3a946b18c831025))) (q (q (w 0x47408986d70da6 0x5e438185130a22 0x2ccc74b88a71292 0x290c43a870b0be6) (w 0x3b0c48683c11bbe 0x3aa44af86db0dde 0x2cce11b8937068e 0x2744275855714f5)) (q (w 0x181c302895b129a 0x118c4a28ea5125e 0x290c43a870b1666 0x3b0c48683c11bbe) (w 0x229c4a48e9702f2 0x24dc37783ff068e 0x3aa44af86db046e 0x44c035881282f3))))) (q (q (q (q (w 0x7540a3814d1667 0x3a940bc893b1907 0x320a6efc92f08c6 0x24ec28b80eb023a) (w 0x1c0c6ef892f02f2 0x3a267528e889bbf 0x231a6efc4eb1bbd 0x377e6ef8ec38a42)) (q (w 0x34463858d1119c9 0x2fce5f98ddf1289 0x377e4a6862b19c9 0x3b162f584b91cd9) (w 0x303a6b4c38f1ad1 0xc5c40986d7089e 0x7fc10d8ea518b2 0x3a260328e889d8f))) (q (q (w 0x7fc7448ec70485 0x5e449d8d69155e 0x37f2744c95503b6 0x24ec7448b7f01d6) (w 0x3b0c4aa81db02f2 0x1122744c92f128a 0x12d422d88071002 0x16f42eb85d90c66)) (q (w 0x21d441d889319ca 0x140ef870b10ee 0x1bbc0f181dd0012 0x147c754895f0db6) (w 0x17dc11b89370692 0x2fcc4a88e89129a 0xf6c5f040058a42 0x266db8c2116fe)))) (q (q (q (w 0x52c0a6811d1d49 0x231c0bc893b03aa 0x8de4538949000a 0x8dc0328ea51905) (w 0x231c49788a71292 0x160bc893b000a 0x394185838b11d5 0x1b8c0ee81e10192)) (q (w 0x11920bcc0051266 0x50a11bc5e90986 0x204a400c11b00ca 0x50c19c806b05ea) (w 0x200638282211002 0x1449986e31bbd 0x15842a78eb297c3 0x18045f04bf392aa))) (q (q (w 0xd346c84be1929a 0x51a641c0051266 0x7e41264d9181ee 0x2abc409826500d6) (w 0xbd4179821f0432 0x25540ed8ad10666 0xa0c3274db787c2 0x1b3c2814ddf8952)) (q (w 0x155472f8c509d13 0x3a9625d85a49cbf 0x24ec00d81d50f66 0x23ac730837d0946) (w 0x36c367871b1026 0x36543a080e901ca 0x24cc4aa836d1cbe 0x103272fc555000a)))))) (q (q (q (q (q (w 0x255474c4ea98792 0x18044ad4e998aee 0x191c320894d19ca 0x365c56c84c71d32) (w 0x297c314828115ca 0x25540ed8701154a 0x155400289330dbe 0x3a406d881299cb)) (q (w 0x2f563828bd49d33 0x1ac09f8e591025 0x1c14110824b1c9a 0x2d6272cc2d30c1e) (w 0x8842334b59800a 0x1ac0a64ec38982 0x3ace4aa8eb29d8f 0x24cc36f8d391d21))) (q (q (w 0x34e62fd86eb000a 0x47c49b86ef0655 0x25240f081df01ee 0x33944b14ec9914e) (w 0x1c2c37786e9126e 0x21fc00289330dbe 0xc12672c6071082 0x1b7c0ee8ecb9cbe)) (q (w 0x1e640f080051266 0xf7433c4ecd99ca 0xce4199845d1492 0x47c38382211b52) (w 0x397c67f8c509d9f 0x3a44425879909d6 0x258c3748ecf12a2 0x24dc49d811f1b6e)))) (q (q (q (w 0x3b341a1834d125e 0x7844ad89450c0e 0x1b7c453894903ba 0x19ea67fc0051266) (w 0x397e34f86a7097a 0xf741eb82650c86 0x3152768c95503b6 0x3b4421583330432)) (q (w 0x36dc1698e591da3 0x24dc49d811f1b56 0x76c1a1834d125e 0x2524002893312aa) (w 0x36dc7684ed3914e 0x24bc4aa81db05a6 0x39644974db799fe 0x25540ed8dab1b6e))) (q (q (w 0x139454c4dab99fe 0x2f726dbc86d121a 0x1bfc3354e598192 0x70448683d112c6) (w 0x396454583b7085e 0x25540ed81df05a6 0x2524002893303ba 0x36ac49b8cff114e)) (q (w 0x3954475466b925e 0x784182837d1b57 0x1b7c453894903ba 0x2fa272cc0051266) (w 0x6ac452890d09c2 0xdf420681a70366 0x229c4a480051266 0x396457087f71b56))))) (q (q (q (q (w 0x19ac49d88a71292 0x1cf2452ccff1da6 0x161c75986410abe 0x229c4a487190b1a) (w 0xf242bf890c9cb3 0x229c4a48e5912c6 0x19ac49d88a519fe 0x24dc3838dd49cb3)) (q (w 0x396468589630786 0x19ac49d88a5076e 0x19ae67f88a71292 0x1b7c0ee8ae11d95) (w 0x1f940f080051266 0x33fc769866b1d92 0x1b7c688466b9d2e 0x1a9a452c0051266))) (q (q (w 0x251267fc64109ba 0x784184879919ca 0x1449986df03ba 0x9f475e824299cb) (w 0x31541328aaf0e7e 0xf741eb86d105ea 0x88408f83330672 0xd3449789371276)) (q (w 0x3a544638ce50686 0x14499895503b6 0x339645389490e06 0x231c08f81d51001) (w 0xd3c49789371276 0x229c4a48343069a 0x2512685c0051266 0x33940648d0b1d9a)))) (q (q (q (w 0x158c5674d0b92b6 0x342c46380cf11d6 0x229c4a48ce50192 0x33964ad80051266) (w 0x129c2c3858d1d65 0x19543a08a9d0ec2 0x224c18285d706da 0x77c43f88750f32)) (q (w 0x1b7c0f181dd03c2 0x19ac2f980051266 0x229c4a486ff0dd6 0x24cc36f870b0e32) (w 0x1bac33585f3000a 0x33944a88d3912c6 0x15640b54a9d92b6 0x311c7598c5502d7))) (q (q (w 0x76c2bd81d50aea 0x47c1a6893b12aa 0x24cc54e8343126e 0x252474a88c7000a) (w 0x13cc64a4955914e 0x76c0ea851517ea 0x229c4a4811f0e0e 0x47c4aa8ba099cb)) (q (w 0x2a741a189370e0e 0x229c4a48e95118e 0x2e824aac0051266 0x342e3838a9d823e) (w 0x34460e984e10b45 0x3246eac4eb18a1 0x7740f083091cb3 0xd3c36f88a71292)))))))) (q (q (q (q (q (q (q (w 0x3aca75ec0051266 0x166c6fc84d91106 0x24ba765c9550aaa 0x19ac37589510c1e) (w 0xd3463c4ecd92aa 0x69c0ea836d1276 0x190426e85a50e8a 0x258c759890d0ab2)) (q (w 0x15f42bd857f0aea 0x3b2c74a88c71d9a 0x257c33585f312aa 0x24cc36f88a71292) (w 0x3afc385466b800a 0x24cc1a686df0dd6 0x320c5708877000a 0x3abc31b49558cd6))) (q (q (w 0x125c29384e910ae 0x2d44385872f10da 0x2c0f086e90e1e 0x1b7c453824f03c6) (w 0x24cc1bf834d0cfa 0x2b8443b87d9000a 0x19ac6418799111e 0x30fc76488c68017)) (q (w 0x198c4a28a4d0a42 0x254400589630afa 0xd34453894912aa 0x1f6452180051266) (w 0x51a005c66b1906 0xe2c47581cf1d92 0x93e00289330cd6 0x215e2a985471d65)))) (q (q (q (w 0x16942ba84dd1d65 0x229c4a48bed0b3e 0x229c4a48bed10ae 0x215c0ea8e9690af) (w 0x1c2a005c00b1276 0x1449986df1d62 0x47c61f400b8016 0x1ba449b896310af)) (q (w 0x255645389490dde 0xc140bc824f1275 0x21fc3f587991906 0x7740f089550016) (w 0x19ac00289330dbe 0x3a5c453894909d6 0x36c48c84788017 0x15d40a3814b1d66))) (q (q (w 0x33940ea8bf50af6 0x24dc49d88c7023e 0xd0c1a6834f125e 0x1449981db0016) (w 0x257a005c8a71292 0x2a127c93b1906 0x2ef45db466b8efa 0x25442b385fb1d22)) (q (w 0x25244ad8ecf19ca 0x1c3c3748747114e 0x2c3bf866b12be 0x5e440049559d2e) (w 0x231c309811f03aa 0x21044528799069e 0x24cc4a68be10c56 0x17cc4538949000a))))) (q (q (q (q (w 0x2006005877f12b6 0x47c0ea8179028d 0xd3c42588c70f32 0x18344a88d391d22) (w 0x252400289331002 0x257c2f986e9114e 0x2c3bf895b0cd6 0x474599417992aa)) (q (w 0x229c4a48147029a 0x1f641e88db68cd7 0x1c0c0648a911516 0x231c4a881d50cd6) (w 0x256c74a870f1a72 0x77c3be877f12be 0x25240f181dd03c2 0x1ba400586df114e))) (q (q (w 0x24cc0bc89370686 0x36ac4af4179800a 0x78e1828c8306fa 0x78476487e515c2) (w 0x1b7c453894903ba 0x19ae0028933069a 0x7740f087d903c5 0xd3436f88a71292)) (q (w 0x5e449d80051266 0x1454761833883c7 0x204c2798bcb05ea 0x1c1c0a4891900d6) (w 0x78c5218b25126e 0x25240f081df0cd6 0x5e449d834d114e 0x13fa0f1c0051266)))) (q (q (q (w 0x145428b84c117e6 0x290c5bb89370e0e 0x13ac49d81e103be 0x257a400c8a71292) (w 0x204e3ec8c831d7a 0x6b45ac8add12bd 0x24dc095890d0792 0x204c521880116ee)) (q (w 0x231c06788eb09d6 0x7840ef80c903c6 0x24ec1a688a71292 0x2006002893302f2) (w 0x118c4a285ff12a1 0x145c74c88a71292 0x1ba457088770e16 0x19ac45389490e0e))) (q (q (w 0x24dc74a88c703c6 0xc243ec8a43164a 0x7840ee86df1002 0x5e449d834d03be) (w 0x23aa409c0051266 0x3841db81a71cb6 0x13cc64a833717ea 0x19ac0f188130dae)) (q (w 0x24dc3838e95118e 0x2b8452187f7164a 0xd3440083090fb2 0x7840ef81791276) (w 0x229c4a481dd03b6 0x5e600289330dbe 0x77645384eb1291 0x87c23c806b1c7d)))))) (q (q (q (q (q (w 0x2b441998eb305ea 0x29843ab85870b1a 0x77474a88c7023e 0x2c453894903b6) (w 0x93a0edc17912c6 0x2e005876f0eee 0x2c07b879b0fb1 0xd0c37784eb187e)) (q (w 0x5e44b181db126e 0x1449981e103be 0x1649788a71292 0x1f42005c0c511a5) (w 0x10ec3f740c58876 0x76e21d85a882f3 0x326a0eec4a91571 0x17dc69341df8ee6))) (q (q (w 0x78e24e8df883c3 0x2b02127c7071bb5 0x183c6f645a98e0e 0x10de37884368cd7) (w 0x220a3abc6191cdd 0x17d4670479b8a9a 0x1fbe37d89888fa3 0x2f5a301c6031891)) (q (w 0x1c1c6d448018e32 0x212e1a28d729027 0x2d82441c1af1a65 0x1dcc45848a58906) (w 0x22c63778bd8914f 0x327a463c76f194d 0x123c24648d381d6 0x23ae37a8cd8891b)))) (q (q (q (w 0x1092486c6ff1995 0x1dd4004403f807e 0xa8615f82a08013 0x32da0cbc5fb032d) (w 0x1b7c63b44258efa 0x24ce3748c78925f 0x235249bc6ef15e9 0x1b8439448d58dd2)) (q (w 0x16ce39585b28e53 0x374a1d2c2b70749 0x1b1c2f7472b8e02 0xbc421945eb8bd6) (w 0x17be37887d08867 0x22c23e8c4ef1a95 0x2c5c64a48b18dbe 0x24ee5e587070a2e))) (q (q (w 0x35024a2c1f71a2d 0x377c0c449498de2 0x25463b78b30929b 0x1d124aac5ad0db1) (w 0x38742de495b8946 0x175a4afc6e50612 0xa2e146828b16f2 0x1d124b1ca0f1a49)) (q (w 0x34424c4c643074e 0x87c1244a8b8afa 0x44c4184ab980ca 0x3cc6af4ac1823a) (w 0x2cce0738da695eb 0x2d6608980d9028d 0x82e075820b1cd1 0x26ca5b0c1d50299))))) (q (q (q (q (w 0x27da5bbc6e90dde 0x28466468a110c0a 0x2de637686ef1349 0x21ba5decb3b0fc1) (w 0x22ec00d8015003e 0x2f66752859e97af 0x2f8626e855b0b41 0x2fce14482930d11)) (q (w 0x102a624c52b09d1 0xf0c37a82e31aba 0xa9c13f8e7a98ef 0x6845588183030a) (w 0xc9c021810a854f 0x31643e843278652 0x16c2894ab181be 0x1442894c5980ae))) (q (q (w 0x29dc3854c79809a 0x1ba41a18a3714ef 0x15fc0918b8c9907 0x1d4264ac01d0022) (w 0x18b455f4bb99772 0x142de85bb092a 0x15a42b68abe892b 0x136c00a4c9b800a)) (q (w 0x140a94c9f89be 0x556002815482a7 0x2f42039c00500e5 0x143c14bd1800a) (w 0x36002800c8f07 0x1e4a3c3c0050f0d 0x143c44793800a 0x1e3e002878e8f13)))) (q (q (q (w 0x21a3e6c0050f99 0x143e74087800a 0x1f2600287c88f9f 0x1e723c6c0050f19) (w 0x14129479d800a 0x2afe0028abe84a7 0x35f2653c0051985 0x147384cb7800a)) (q (w 0x160028e7e9987 0x2e120a7c3c9029d 0x87c1254b858d6e 0x39544834ccb80ca) (w 0x1e3c3e1821699b3 0x33863c787cc8f87 0x7d2404c8091021 0x292419c4ce58f6e))) (q (q (w 0x88430685e89a4b 0x17d44a44d278b56 0x52a699c5a70cae 0x1f0410a4d3980da) (w 0x154435742158f92 0x3adc5a045518aca 0x3506108865f079e 0x13cc38381250a29)) (q (w 0x1286250895a9a97 0x256e12580330489 0x287a6aec6d10e79 0x16926afc6e90dd6) (w 0xa040c44d7383aa 0x79c5ba42838506 0x5126bec5eb16eb 0x15126d3c11d18f2))))))) (q (q (q (q (q (q (w 0x144a6d4c7a31046 0x291a6d5cb8d08ce 0x291e18283070056 0x19c6608077013d) (w 0x1d2c25786849b6f 0x21a443a8a650cb2 0x9741d54dd390fa 0x118c2f64ddb84aa)) (q (w 0x19826efc7030446 0x8645a54ded851a 0x28c25a5c33318ea 0x37e61e083291552) (w 0x140a70ec7051ccd 0x3fc1944e5b81e6 0x3fe17186fb0682 0x399e51082d312f5))) (q (q (w 0xb4c5104e6f8c02 0x39ee3828d269ce3 0x39fe4fa85210d5d 0x1cfe31086270e7d) (w 0x1cc4748c38b1209 0x225429f8557148a 0x16443878c6f0b3e 0xf841ef8a29124e)) (q (w 0x280c1db84870906 0x3a5e02884649d2b 0x3240728e911161 0xca447080f7028e) (w 0x1c2c43f87eb01fe 0x3a544d6834305c6 0x1b7c1db85070dda 0x2fc61f83fc81ff)))) (q (q (q (w 0x98c12f82f9192a 0x14845fa88e085f3 0x145c4fa84630fe6 0x1b6417c8b93065e) (w 0x3fc69f870309d6 0x121c241847d0c4e 0x289420d82fb0c4a 0x3fe20e84150e7e)) (q (w 0x27d410486071ce1 0x39bc50785c70b8a 0x188412c80ff0be6 0x32ba07fc2fb0c4a) (w 0x32454842098e0a 0xcbe637892685f3 0x28ca657c60b0bd1 0x3ac6df83151bca))) (q (q (w 0x188c11f8e069467 0x16c2f34e078c4a 0x18943118e6f8bd2 0x3a5629089f49ce3) (w 0x121c20d8a331cfd 0x265420a847d0906 0x118c72040ff81fe 0xc6c0fe897a9c83)) (q (w 0x47c19c4e9981ce 0x1fca757c2ed1d4b 0x36fc0a38315017e 0x106c20a8e9901d6) (w 0x52c032897a9d33 0x3ace6f983289d63 0x46c4d6834305c6 0x28840a585fb01ee))))) (q (q (q (q (w 0xedc4bd82d300ca 0x3fc50c86eb0836 0x3af674c89950dbe 0x32406b8e91060d) (w 0x1e6419480f7028e 0x2894385887f0fd6 0x1bac1a182e30e7e 0x1cfe50c85fb0dbe)) (q (w 0x26b46c9c1111b25 0xedc1698a210e7e 0x3fc20a841d0836 0x3af43f98e99132a) (w 0x52c05a814c81ff 0x3fe07f897a8e7f 0x3a46088811b0fe5 0x25ec74cc06b1b1d))) (q (q (w 0x399a07fc41b01fe 0x1c3c5254e678bf6 0x2c3632b8b0c9497 0x120c24380ff1cfd) (w 0x15ac5e840ff88fa 0x1c2a75ec74d146a 0x1fca58ec70f163a 0x3afe39f814b023a)) (q (w 0x2afa761c4eb1c31 0x36c3f94ec98c62 0x5340748ebe9d97 0x36c08981469d7f) (w 0x3b3e0748b609d9b 0x280c768c51d13e9 0x188c3b186ff1da7 0x3b5607f87770c4e)))) (q (q (q (w 0x52a74cce991d21 0x26b474c83330472 0x1cf276bc70b0686 0x3b6631086270aaa) (w 0x3b6e512877d144a 0x1b6276ec525157d 0x189431384eb0e0e 0x13dc4704edf85da)) (q (w 0x13545dd85670a42 0xabc73389f509c6 0x121c24182d117ae 0x3b6c32b86f108fa) (w 0x28a44bd82d31442 0x3b5c4ca4bbb9daa 0x2a144338a3315e2 0x195c37882af09aa))) (q (q (w 0xb445eb80ff13ea 0x288423e84870906 0x3b54514897b05a6 0xb465dd84270846) (w 0x288416885fd13e9 0x25ec76d86db05a6 0x121c241847d1cfe 0x109e0eb85a485a3)) (q (w 0x24122fec6fd0ec5 0x39fa433ca251c2a 0x2a16243848308fa 0x2b525ddc0c91161) (w 0x11925ebc7f31d22 0x39c3f94e678236 0x3640b44e7f81b2 0x13ac54c4ed581c6)))))) (q (q (q (q (q (w 0x119276dc7031daf 0x1a6c7624ee18906 0x19c2d1822b05ba 0x47c089843f00d6) (w 0x10840a681470a1e 0x256431182590846 0x3b84542862504be 0x39b2211c2d11432)) (q (w 0x47c11582dd0d32 0x51c216806b00ce 0x97c3118259029a 0x2a1407f86250906) (w 0x2a1207fc2d11432 0x44c21f450f83aa 0x2564211814701fe 0x3fe770850f150a))) (q (q (w 0x3afc01880db087d 0x2a144ac850f01fe 0x118c76940ff9dc2 0x3fe1688a1901fe) (w 0x8ec08f80570455 0x13ac2f885e70a2e 0x188c7688a030e06 0x2864542862504be)) (q (w 0x2f6a07fc0ff05a2 0x6ac46a422b80ae 0x28a436e89050477 0x16945458a0f0aae) (w 0x74c34c869b0c16 0x96416c82db081e 0x3fc4e182af04be 0x74c75f42d18be6)))) (q (q (q (w 0xb44120860f05be 0x280c2758a99124e 0x97c12c89f50a3a 0xb4674a88e101fe) (w 0xb66241850708c9 0x108e08980db0291 0x289464b860511ed 0x3a45c58c51141e)) (q (w 0x72c4828423087e 0x13ac75f89f5034e 0x1bbc1a382d91406 0x8e47038221135a) (w 0x3fc4e182af12b2 0x39c42f48e9511c2 0x189431182d10bce 0xb66578870a85a3))) (q (q (w 0x3b4a168c2d112f5 0x52a168c2d10e06 0x1545a3450f823e 0x6e40b4469b80b2) (w 0x16402a869b034a 0x98c1fc8487002e 0x6b446a41a584be 0x15fc51489270373)) (q (w 0x3fc4e182af0afa 0x283c54f85c68d37 0x1894310826304be 0x1894311820891ef) (w 0xdfc1be88668413 0x3982545c99510cf 0x13ac6f14a9f89d6 0x2bfc28a4bdb8aaa))))) (q (q (q (q (w 0x288416a88ba9c0f 0x12b46bc8abe9cdb 0x1ae438a849104e6 0x310c3448d370d7a) (w 0x185c2fd865718e2 0x286437582af13b6 0x29944498a4305a2 0x3fc4e183c3068e)) (q (w 0x28941bf8994895b 0x24144708e151b1a 0xb5445d81b3036a 0x10441b684ad1442) (w 0x189c1a383c31c26 0x3fc4e182af0c42 0x21a443f87fd0d96 0x45c1994e7190fa))) (q (q (w 0x189c1b688669d7f 0x163c3b548678c42 0x15f43b54ec59452 0x384a770c6230c4e) (w 0x3b144934ee3868e 0x189c1db83c10786 0x9cc2dd4ec58c46 0x1bfc5144ee584de)) (q (w 0x270c1578ec51c26 0x2d643f94ec581fe 0x114460a4ee780ca 0x3b44501847d00d6) (w 0x155c6684ee9950a 0x3ac6de87f299a3 0x9240fe8ed30846 0x16bc7748e9511c2)))) (q (q (q (w 0x47c1994dbd91ee 0x102c1db8ec5135a 0x3ba607f89c3055e 0x333a775c5ff13e9) (w 0x6b438389270d36 0x3ba476288e1135a 0x24fc43f87fd0816 0x13ac4338eeb0e16)) (q (w 0xb4450c86eb055e 0x36f44ca834d0dbe 0x1a6e76980ff1386 0x188c31386ff13ad) (w 0x333e095833293af 0x2c32549ca930815 0x38c1d84b0d8bea 0x98c12c8313062e))) (q (q (w 0x3b1671d8e189b7b 0x159c49383c918e5 0x13ac3838d0b1532 0x1a6e34d897a9dd3) (w 0x1c2a776c3851209 0x1ee43e44eef8dba 0xbb46de4ef183e6 0xd444d6899511c2)) (q (w 0x36f64e18347069a 0x2ccc3f980eb1b7d 0x1daa779c1d30866 0x3bd61db89270b0a) (w 0x102a77bc44f0b95 0x1b2c170884b1dea 0xc6c18b89ad06da 0xabc3118627167a)))))))))) (q (q (q (w 0x24fa77ac0ff1386 0x3c448283850362 0xabc77988e11dea 0x21fc3f587fd1386) (w 0x1bac07f8dbd0e16 0x289436d82d11432 0x1c0419a4ef38ede 0x22c418389ad05c2)) (q (w 0x1484470814d0192 0x24fc20581a7076e 0x1e64779899506fe 0x36f4385887f0ffa) (w 0x8fc36d89f50c26 0xb6c51286eb0482 0x96434c876f05be 0x3fc4e182af04be))) (q (q (w 0x1a6c2f982d11432 0xb6c4eb8ed285b7 0x249c66789ac85b7 0x1a661db83c90786) (w 0xb6c5148e7110e9 0x2bd40d282de999f 0x265450783170c22 0x1c2c36f86dd0a26)) (q (w 0x15fc5d086cb199e 0x97c4ac8259047e 0x2864378869b0be6 0xc7416d8a2905a2) (w 0x69607f89c3068e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2329623706497693643784698395311419545327031819479585800198),(4,77077913385024565716205728),(5,548888),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(23,792726454290980997),(28,6494015113553259962501),(31,9482513769128321556613),(34,108203214755541699262603271),(36,130868802688602808906743815),(57,3166850113202627131669033295454382120826470417),(62,4462669916623847844076646281920645),(67,3189150858733424164177580376726053472253952017),(68,370272078236985594391291418254612587675654),(72,1491011),(83,8892123361184792559752),(89,130869245464505973024653331),(97,100067639189659),(98,218259904036963),(118,846776247090651269),(127,15772164273),(167,96718751334932021088870425),(169,389300641935207681905832873525591345864708),(170,2150128559605231334346751075393563),(174,66499000599473590939918484),(177,77380144848956864553558185),(181,1153060606586618016),(185,5801001907481576369783034735730710),(188,224307217989731),(190,837758051981418645),(191,96716463925156082222342169),(200,703178657696796512912113115156),(201,1153054010657857696),(203,115466288296759797763022903),(210,581896804757841617221072371767),(220,314471832664470946167356907545),(223,6235715653377287422097),(237,216060880781411),(238,138554573168781),(239,140203907580111),(240,1612349146651205670),(241,140754468610253),(249,1315079681447600132),(250,1315106069726666756),(260,1058473471284535465),(261,8412530547011920011396),(262,1026919682631049348),(266,32038674285319895036256262),(267,1324114368627269638),(274,855784546259615879),(277,91819959591047),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981531652230),(283,609136625549358436973200851078),(285,314471832664470946167356907549),(295,118210789040263),(297,1806001728584532012),(316,633901773306272447823716139170),(321,8744747577974843482260),(325,59489240650537402473218025833338626086),(328,93696104703966975552249871),(330,9445818439364976648352),(332,128452426897000134244352014),(336,77379812613877415105822880),(339,318541185977412686956187226029941211709588),(354,8892384591956164354210),(359,12617949347),(360,15772475569),(364,1896080322094497848),(365,140203504574630),(380,1387190602537803812),(385,11363464596172608667668),(390,92369245610036),(402,11437260579666835849238),(403,421996328048354498179238603032272612556818),(406,8744621485983115149468),(407,115461086454550298175922238),(409,104465886920854),(413,1107989974220185750),(428,130870721258093759498174490),(435,869282149525799060),(436,1108009767241474203),(456,8633945525139679756445),(458,8633927506343123763357),(459,9335106447525834768546),(463,3121511),(466,309520072839492420532810653728),(470,9298023808193998979227),(471,1135012671898681500),(474,287228385649131817761157406740),(492,8633945526239057166495),(493,9408893426020367302818),(497,869282149525799048),(502,9408947493956987871391),(506,5192928280801277920932169986097311),(519,1376313),(529,118207768846472),(530,9335106449724992143505),(531,1153042464846127249),(537,1031423831812808851),(538,4353940567533753491512),(539,13208440776058102145091),(542,887298196832829572),(543,896305396087570564),(544,950348591616016516),(545,124804368744580),(547,107599010100150317097787465),(548,1459208065542299652),(552,125358017388676),(557,12027664488512367419398),(562,117661570228358),(563,126457663250566),(564,126458200121478),(570,15053020595190753755202),(572,923326993851793540),(575,932334193106534532),(578,986377388634980484),(580,119860593524899),(582,37783433336941040001228877),(586,32519705027659348935003224510071125509804759826468),(588,126035128835749417312296977),(592,1153060606586691772),(598,1022649702295895574554855579703),(600,9076667379610442653865),(617,8855473082259450224692),(628,1801489334743490578),(635,1153043564357755033),(647,968374535937269896),(649,122060220711062),(652,3121521),(668,76775017775288207390548121),(680,9335047910074916995096),(709,9408830389920510238877),(724,968374537145360519),(726,15436906723),(729,8376944686985294753913264056713253),(736,77380587633865579531305157),(752,1040432131183132807),(757,1071984270166769830),(759,13208440776058035019846),(766,9445881521099197178046),(769,111225787599526599590420497),(795,13429734148748914294828),(796,13429788193594314162220),(806,1135039063399366860),(807,1080994217999302828),(808,1135039063399170220),(809,1135037413527748780),(816,13503521126143398363182),(821,1085494515534733448),(827,1080995317645164718),(828,1144046262788145326),(829,1144045712428351662),(844,8670938079831362379839),(845,129208186970278),(852,11437508280944943357974),(855,981897982155882520),(857,107598788793268476805161028),(865,130568490055422470280331314),(914,1144052860663316666),(916,940942028867007175288410374204),(917,633902377769191259588846256290),(924,1157564205609951385),(927,87971199082632),(936,1720444884026638398),(937,314470018906806646048475709472),(939,15053034108739421585474),(947,1153061708313116862),(948,7896021713497137275014),(952,77078356106882334879662240),(961,1751936540138848260),(962,93696436745360301518741529),(963,1769950938648330244),(964,1787965337157812228),(965,1153027620096827559),(966,1751958533056086060),(967,1823994134176776196),(968,3318039),(969,1842008532686258180),(970,99516138307731),(971,1032479775975929095683020595220),(972,3547445),(973,140754468872411),(974,1769972931565568044),(975,3318031),(976,3547409),(977,14352044320389790793794),(979,3318037),(981,1143998427991883828),(982,3547417),(983,3318043),(984,3547421),(985,1139532766280949913),(986,3547423),(988,3252517),(990,3186983),(992,3252519),(993,30830043577577798159613956),(994,14499618272979467206722),(995,14942340130748496445506),(996,1783483730447679532),(997,1787978535861379090),(998,1819512527466643500),(999,1842030525603495980),(1000,15302303891),(1003,3350833),(1005,1107989974219931699),(1006,3121461),(1008,14020088513050473963580),(1009,1108003719926767639),(1011,3137847),(1012,93091568025198314727579668),(1013,3547447),(1015,93694961046367352297766943),(1017,129202415255684),(1021,9076622340863711936647),(1022,3547457),(1023,3252551),(1024,9408969986663605567636),(1025,3318085),(1028,12728730841903350251586),(1029,3318087),(1030,126035018231867610875183154),(1031,3285353),(1032,14610298737421724516418),(1033,968382783818088601),(1034,80273342496875),(1035,92368775725188),(1037,1026900988382969956),(1038,729663412976517192),(1040,864771401797632064),(1043,12950091770787864870978),(1046,1134987379439861884),(1048,1143994578694602878),(1049,1080944183911415920),(1050,963850593599782998),(1051,819735405523927094),(1053,3416421),(1054,3449189),(1055,3481957),(1057,2535603293493525574025291447631910),(1059,3449191),(1060,3481959),(1061,93696104744499372198453273),(1064,1035908187637710950),(1067,1148536116573823129),(1068,2271899778577775274351287710793772),(1071,684627416702812184),(1075,129196978839605),(1076,3481969),(1077,810728206269186100),(1078,124826092412252981700476978),(1079,657604719426961424),(1080,80273342496840),(1081,8634116662475879710870),(1084,3121529),(1085,118209782243481),(1088,38388006967746293204910118),(1089,11806208971939372064785),(1091,125908846542981),(1092,76473450475217251263070368),(1096,14130714927699797540944),(1097,3383655),(1101,14094147732),(1106,9408974517204690960591),(1107,1148557009374953620),(1111,14094147737),(1112,468407350286786580),(1123,1148557009308385490),(1129,8117382633035467374724),(1130,314471832664470946167356915743),(1141,115463853326510728799461423),(1142,7084373967159050666048),(1147,1058473467928977508),(1148,940903648091924295048869347388),(1158,633902378470248625024578281678),(1164,968374535467376775),(1165,711649014467035166),(1175,35667148894162008299274269),(1177,314471832664470948366917042207),(1179,35062685984358542472372253),(1181,64987068539191157731655734),(1183,292188911957334103418732937248),(1185,1134992872366907445),(1186,9334921796642577686697),(1188,314470019275912684102266372134),(1190,594282856124500891624589729940),(1192,1148557009711120606),(1194,9224480048822248685746),(1197,1044931881915957381),(1199,2109620692288900960889202582781972),(1201,1026940575633997924),(1206,767561212105432901075004178454),(1207,7268841412844082880644),(1220,9445872508950931742893),(1231,111225344864159680946511889),(1232,8560329705973257527462),(1243,8560329705973257527465),(1254,4686035992508094652447),(1256,623994626029937016361509421204),(1257,1135039063399170237),(1258,9445818464106941554893),(1259,140754603040983),(1260,1148546562806874247),(1262,9445872513899875238061),(1263,77380587633869427754893516),(1265,1153060608935755924),(1266,108312164221061),(1267,8855301951524280041616),(1268,9408965508355497320607),(1269,2576175538829464527169595507990557),(1288,16107995241),(1304,96716463916146683877253149),(1305,103366241026201),(1306,14093884498194169839678),(1307,14093884498192558907423),(1308,1720444882952806462),(1309,1148538865218756768),(1310,108313439240333),(1311,1148536116574019782),(1312,59489240650537402473281076778280206358),(1313,3383607),(1314,3416445),(1315,419247151880939454853340902423288399151110),(1316,1071984270166614182),(1317,115457101809206640602046526),(1318,1153061708313116883),(1319,1026919682966593668),(1320,120960708944025),(1321,93696289450634738238152726),(1322,7748648029807043665453314189025305),(1323,16846127252),(1324,1153060608667254932),(1325,93696104730989123407880214),(1326,93694961032856553415680031),(1327,1153061709319864540),(1328,1148539965200285846),(1329,140202162249881),(1330,3383679),(1331,3137917),(1332,314474553190408551085338230815),(1333,689133764974657566),(1334,762606125262424593148619759641),(1335,8744567407048492089396),(1336,1153060609405583580),(1337,87421443293320),(1338,108203214782563847118823494),(1339,1724943536254419000),(1340,1148557007965921468),(1341,120960373399705),(1342,75867068865325044331724948),(1343,96718234826099057001496593),(1344,1148557009375428796),(1345,1148539965535690912),(1346,1925272),(1347,689133215487098910),(1348,2548021),(1349,75566571647566392932704317),(1350,1148518521434792086),(1351,1148518522240098454),(1352,1387138925356941332),(1353,11400380605617169432624),(1354,968378385771675798),(1355,14093884498194169970782),(1356,1108003719927292057),(1357,14093884498194169970750),(1358,1108007568553730201),(1359,16980304068),(1360,14093884496543291547703),(1361,3137857),(1362,140204712886460),(1363,1107994922022486151),(1364,2629943),(1365,99517749108884),(1366,84122639171612),(1367,8633945523490613698722),(1368,12148088979),(1369,11806776430440827191328),(1370,84122639335476),(1371,9371806280889343991966),(1372,8560113501852780404871),(1373,819739254820618292),(1374,1139543212245614780),(1375,262470492037476332793191841836),(1376,9371914347487110922366),(1377,12617949331),(1378,9445818439365111021737),(1379,9445872513898734166197),(1380,67102504287595721726804110),(1381,1153060609606778941),(1382,3088693),(1383,14765711508),(1384,1148522370866495638),(1385,855784545856962695),(1386,1107989974219931795),(1387,1153060609606459549),(1388,9445881522749001416894),(1389,5866771764703707332743),(1390,139102315061396),(1391,1053947328648847525),(1392,3416373),(1393,1080989265095893016),(1394,9408893424920318804130),(1395,314474552120375780576875249695),(1396,810736453880905780),(1397,963858841211682880),(1398,1139548159645024417),(1399,127554691555464),(1400,3449209),(1401,292188911957334104518513066016),(1402,896315842521899142),(1403,2393611569476002937898222418657297),(1404,707149264204234888),(1405,702601128650973237),(1406,118210788843670),(1407,116010759012502),(1408,1108007568822427783),(1409,1153060607727632589),(1410,1148518522240155798),(1411,1107986124788383795),(1412,17114833084),(1413,1153061706299334809),(1414,314474553264290111771061502000),(1415,1144045712428294318),(1416,9445786922414660690080),(1417,9445818439365110866080),(1418,968374537145335958),(1419,118208439959606),(1420,9371635123209427206198),(1421,314456417236916848212670988320),(1422,314474553264303623119095431224),(1423,11400650854583918886972),(1424,14020520860264573075516),(1425,125908175495301),(1426,93696436785893249061896230),(1427,2576175539735826751411898984890400),(1428,720662262310830213),(1429,9076816018191502762162),(1430,13540387581146570522690),(1431,2271904730338006202848682145497134),(1432,9445881522749001547998),(1433,815239503753126021),(1434,14020592917858611003484),(1435,623994323983129723818510745796),(1436,93091568025198314727579684),(1437,107598936367221066481573924),(1438,1031424932129874068),(1439,99517748903997),(1440,93696104730989123407880230),(1441,93696104744503220824875046),(1442,11437553318590417379366),(1443,5152281742740121736583994464714894),(1444,609137228241178122638452768916),(1445,631420149206578397316054794390),(1446,14020097521899197530204),(1447,9335160511064878760114),(1448,14020097521899197399100),(1449,633898146528692003996467200157),(1450,968373436022988947),(1451,8855464076159572877366),(1452,968373436425642131),(1453,2352920464969264934159934936055828),(1454,633898146676441616215547707565),(1455,9445818464106941382829),(1456,106113140949128),(1457,1148555905367113890),(1458,2535603292888877994092713793224736),(1459,520014597561169297226174272228399463759921),(1460,5192920853161189796119410466226348),(1461,1080989263283986504),(1462,9076816018191838306482),(1463,114852565098911131373248581),(1464,11437553330685045284895),(1465,103366375415972),(1466,8634116660276118233255),(1467,17047142519),(1468,14362787959),(1469,127004800778294),(1470,107598936367221066481573956),(1471,8633945525140149616802),(1472,9335097462319832473764),(1473,869299192425062449),(1474,1720444882952634419),(1475,9445881522749001547966),(1476,14093623317),(1477,1044961022799282309),(1478,8523395679379461947524),(1479,66497856775239681491239059),(1480,62870636653085369849487502),(1481,1126035161940942995),(1482,7748434239113395355795),(1483,93091826531819124884414484),(1484,84122572750881),(1485,93696104744499372399837215),(1486,2352920464969264934159934936088608),(1487,114852565098911132782731356),(1488,135254830145686),(1489,114852565098911132782338093),(1490,7084252354570109820981),(1491,76169411045732989051043988),(1492,990910129481449631),(1493,815239503753060485),(1494,990910129414660256),(1495,14430011540),(1496,14093884498192089227295),(1497,9445818464106941358256),(1498,1153060604975915181),(1499,14093884496544566927454),(1500,314470926191642825358326612016),(1501,671093523109830709),(1502,63145550647122476797166260155119534116),(1503,1144019871287582878),(1504,633897844481704544924962390160),(1505,122060219670551),(1506,13171538285660035973180),(1507,1108003719927685318),(1508,5192920838652308870625509032460460),(1509,118210789040275),(1510,99515734925349),(1511,1144046262788087982),(1512,314470321470415540720478142508),(1513,107603142224867673034735684),(1514,8781695141208258961583),(1515,74357608731798882516779140),(1516,140752254001312),(1517,16980304005),(1518,106113140965524),(1519,14093884498192089145375),(1520,9445818455309036028061),(1521,633896029395829624506663829661),(1522,108203399286036679835312198),(1523,633898146528692006745246269599),(1524,1153039716066787487),(1525,968374536138596406),(1526,1153054010188095648),(1527,1153041915559805085),(1528,14020520895449146540148),(1529,13577312602188096593959),(1530,87971199107205),(1531,77380513828852892863684768),(1532,633898146528692006746655572128),(1533,1040435979809603759),(1534,8892402629997260972208),(1535,140754468946108),(1536,139104999710908),(1537,633896029395852146353091379345),(1538,1148524020133937318),(1539,846776246016852101),(1540,283148828162243309353282970450178610348164),(1541,9445872513900143747260),(1542,9076843046387410083975),(1543,115461875736729),(1544,124806717800596),(1545,8781690634858913120422),(1546,118210654806169),(1547,1153051811500368032),(1548,8892371100950437871782),(1549,1153027618216861757),(1550,633898146528692003997742284960),(1551,9076834030390988685449),(1552,9445818439364506919072),(1553,14093884496542821785631),(1554,9371810785588952809630),(1555,314474553190408551085539557407),(1556,9298023808193663434908),(1557,1753256),(1558,1031423832416747653),(1559,1108016912255041711),(1560,1107986125795221654),(1561,626473528607483721824894992534),(1562,9445818464105330507885),(1563,108203214782563847118823462),(1564,1040435979809628310),(1565,5152341176556097516216211867877524),(1566,9113493297818653327507),(1567,140202162667670),(1568,100615380787239),(1569,111225861386506744800010288),(1570,14130498728526183006240),(1571,9445602261084432236694),(1572,1801492083522560018),(1573,96716463925156082222358557),(1574,13208332683068834390054),(1575,77379886400854259901153439),(1576,16980263060),(1577,140752253616223),(1578,9335106449725394895010),(1579,1135011022027219100),(1580,122060220457095),(1581,9445881518900173586611),(1582,9076870068535266418886),(1583,115458654150789),(1584,135800424702085),(1585,8560320698772593418404),(1586,314474552120375782775898505247),(1587,9297978754048064987190),(1588,631423777865834847792350462114),(1589,9298194926832661831741),(1590,1134992872836702269),(1591,14093884498192089202719),(1592,14093884496544566927422),(1593,1720444884831944766),(1594,77077654900915705845399702),(1595,314456417236916848212872396822),(1596,122060220211335),(1597,92369245610118),(1598,100067638255673),(1599,77380661380311127124476073),(1600,1144014365272825887),(1601,314474553190462598128687554591),(1602,824258248953725061),(1603,1080989267109158966),(1604,139653278580841),(1605,125354929627166),(1606,15301746793),(1607,125356540239926),(1608,1135039062794535017),(1609,810733703222796349),(1610,127008022716563),(1611,16913301621),(1612,1153054010657964239),(1613,2576128491667288936085707345477676),(1614,950367834143244420),(1615,1053962173599064197),(1616,819741998432395327),(1617,15302295669),(1618,633901773896658357116427010258),(1619,14647012062339038109700),(1620,125356406022196),(1621,138553766936681),(1622,6752319063033396625460),(1623,74357830308926942525276326),(1624,9408924972111030050985),(1625,9445881489758954578080),(1626,9445602261084499468448),(1627,28317776302989068642133190450579977017154502541316),(1628,103366241173637),(1629,126035128867289459990429732),(1630,107600485893721058859302980),(1631,77380587534779238151790760),(1632,8633945523490613641361),(1633,2576128490155799620174094440783916),(1634,1130538760830238870),(1635,93696104730989123407626259),(1636,93696104730989123407650835),(1637,8560113505701406646407),(1638,1153060607593251003),(1640,14429888669),(1641,139102315258013),(1642,120960373399685),(1643,981897982156210240),(1644,9335133483415370596380),(1645,87421443178631),(1646,1144034165945630846),(1647,886403455877045606638934573126),(1648,262463237744553761983627837444),(1649,115457101795695840444506143),(1650,1747451633954234372),(1651,76774722469722402436710526),(1652,767558489956262898957153460249),(1653,107599010140684363347304516),(1654,1711506404651393084),(1655,14020097521898996146236),(1656,15302434957),(1657,68916889231285583149793437),(1658,14020088509750529458235),(1659,14020088509750529450013),(1660,9408965508355497582782),(1661,1144046262788145329),(1662,14093884496544902029359),(1663,9445872508951737245872),(1664,9076766473646994022559),(1665,14765162643),(1666,103366375415956),(1667,9408979023553701462238),(1668,13134604256868827963428),(1669,122060220588185),(1670,14020088509750529499195),(1671,108203214755541699464142895),(1672,1153054010657415313),(1673,77380661380308928101482672),(1674,107598678076773038438522948),(1675,1139516820879220900),(1676,107598678058756989990314020),(1677,1720444882952659003),(1678,120960709066900),(1679,96718751605150747711701024),(1680,108312969494662),(1681,96718677547955176494858271),(1682,74357719601440899416244374),(1683,9076870067985376010409),(1684,968378385771700374),(1685,122060220710935),(1686,74356870862035935812698271),(1687,118207567093831),(1688,1108007568553697430),(1689,38387564200851427920691238),(1690,13134604256868827963460),(1691,14093884494345342009403),(1692,761196308224721041),(1693,15053047628335000698926),(1694,74357830281905344559374511),(1695,981902380337037398),(1696,314473646569880338961296433199),(1697,124826276771579287373799446),(1698,106115154485405),(1699,15237582629114894598206),(1700,125358419640452),(1701,122060220588179),(1702,2576175539735826751410799204818976),(1703,9445872508951535780027),(1704,609133602644441514852582883474),(1705,8634103167071704154309),(1706,8634103167071972606100),(1707,633902378211985201893505482950),(1708,14093884496544365264951),(1709,99515802632220),(1710,1153060608667254963),(1711,17047535735),(1712,5132058759699407531524040141357188),(1713,609136625549358428175966994566),(1714,115461875736723),(1715,633902378359595187678180262094),(1716,1031430430090764457),(1717,66498484090639526938181777),(1718,1153061709319905485),(1719,8633891475896837357725),(1720,42374213577183544972308164667814297758),(1721,1153042464846127257),(1722,130307430326404),(1723,12027664488512367419431),(1724,93695551342177711003418671),(1725,767558491468895913001336619015),(1726,589330189420618157237992784041),(1727,140202431144134),(1728,114852565098911132446892085),(1729,131407277514886),(1730,70729909007817702531940503),(1731,103366241173657),(1732,88859811269309688327757847),(1733,515044718053547161499015979150),(1734,846776247694631065),(1735,87971198992517),(1736,87971199090711),(1737,100616052613267),(1738,140754468831420),(1739,633902378470239620021729198242),(1740,1376343),(1741,1720497661725851710),(1742,1139548160853377244),(1743,16980148372),(1744,14362673225),(1745,9445872513900143747292),(1746,9076798001593969991833),(1747,8191322730618124664967),(1748,32039965719552235623956508),(1749,67103316016394208050987140),(1750,126458804101254),(1751,9076834030390988685446),(1752,14093884491596093440062),(1753,208277402032236240176464742830191432581152),(1754,115461713688884800104677438),(1755,38883833842328280688153713251624009861),(1756,968361891083649159),(1757,15436415081),(1759,87971199090823),(1760,8560320682280187363476),(1761,131956831748201),(1762,8892375604550803300525),(1763,131952670482505),(1764,1062977070912282788),(1765,14093884498192559169598),(1766,135254360244374),(1767,115457101795695841719861327),(1768,14765711556),(1769,933445177517486532621052477519),(1770,16980304020),(1771,1376408),(1772,13245334269154263154750),(1773,864795044384989340),(1774,107598678099293235598630948),(1775,8560329705974398263431),(1776,9224480049372071608498),(1777,14765670533),(1778,887312492832915590),(1779,1040449725517054102),(1780,1873562323957645368),(1781,93697322468302865973043250),(1782,13503521126143398363185),(1783,120960373203077),(1784,292188912105083718936683905080),(1785,1400684363083743288),(1786,1153060608667254980),(1787,9335137990867785351313),(1788,2393485283571957786742675004956694),(1789,999917328669024391),(1790,1031427680908943508),(1791,9445881521099398504670),(1792,77380144848956864486310063),(1793,1040435979809603750),(1794,9445872513898734166173),(1795,9076798001592157913238),(1796,1153061708312993982),(1797,1153061708514320574),(1798,118211392774279),(1799,139102919516314),(1800,46246984111514801790246967),(1801,96718751334932021089067056),(1802,1139548160517439645),(1803,138003609215111),(1804,74357424408490929508958342),(1805,1153043564290375825),(1806,1040432131183288470),(1807,1108003719927685270),(1808,93696104730988573517668377),(1809,14094540948),(1810,887297097791078533),(1811,72845455238512378637287560),(1812,1148538865957093530),(1813,2393485284176568275008928950255638),(1814,1108007568822427798),(1815,108207678930658481849253958),(1816,14093884498192558989367),(1817,115759001155155279460712518),(1818,1153061706366836926),(1819,93696437024583479422345241),(1820,13758922900),(1821,1108007568553951367),(1822,609133602644441524198700105860),(1823,84122706968709),(1824,74357461301979076927676551),(1825,9076766473646993891463),(1826,1153043565162782877),(1827,1139543212782297220),(1828,14094540996),(1829,93091900089111838659616788),(1830,8560081976655523029127),(1831,762606125446892033885715275796),(1832,7932955736241568268438),(1833,139102315061401),(1834,139102650605721),(1835,762608847411554062319732629524),(1836,16980303893),(1837,990907379897245829),(1838,8560329682331811217544),(1839,633902075796053850299794063534),(1840,16980263108),(1841,140204713017564),(1842,17114833132),(1843,7896134314484615553175),(1844,99517749035161),(1845,9408911461862038323398),(1846,1058443230553440272),(1847,9076870068535266394247),(1849,7261830582517546880698291272990726),(1850,1040457421293019305),(1851,4503234731599910820776388678795406),(1852,131956831232073),(1853,1071983720276615337),(1854,633901773896631326170330546338),(1855,1058445428503257222),(1856,792726454291046533),(1857,999917328065290393),(1858,1032479775975929093483795988525),(1859,131957436235919),(1860,138003474841748),(1861,87421443276936),(1862,1031423832416788613),(1863,9076766473646994022553),(1864,1058446528014901380),(1865,99517749076101),(1866,1925145),(1867,117661570228361),(1868,8670793966294769279127),(1869,2535593389368416137097924655177757),(1870,824258248953766021),(1871,100617462030469),(1872,7932924198398115102855),(1873,100617461989529),(1874,9076766458802244731033),(1875,139102650802329),(1876,96718751334932021088878623),(1877,116010624778388),(1878,633901773896658352168154661036),(1879,9076766458802446057625),(1880,1058433883631173767),(1881,292188911957320590420760477718),(1882,9445602264933595340953),(1883,11474446838078146199614),(1884,14094316844858177626215),(1885,1153027620231053465),(1886,4259615217133407037068699517697311712884391967),(1887,855784545655709849),(1888,8523395679379462021273),(1889,9076834034239615385734),(1890,9076834034239615418574),(1891,761196308224704645),(1892,20771479616327491572077834781940203566),(1893,1058430035071910020),(1894,118208238657683),(1895,106113140850821),(1896,1925207),(1897,1925334),(1898,8043618185184260858005),(1899,135254359924889),(1900,17181941995),(1901,127008022716569),(1902,2150170654704944627616125928456236),(1903,129207046168757),(1904,1148553160682037438),(1905,11806488200064943972400),(1906,107598678058756990325727277),(1907,581896804905415566511811141764),(1908,945857222338857084035024240705),(1909,15771443303),(1910,1058431682728173629),(1911,1693418338057494584),(1912,32038674276312695781498884),(1915,1062975421308764293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2718164,get4 s2718164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2718164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ea667c6cb0625 0x2f6c51241a5834a 0x39b26dec70b0db6 0x3b8c20884ad036a) (w 0x21d443e87fd10d2 0x1fcc4bd8dbd10fe 0x464091812911c2 0x1a6c2f982af034a)) (q (w 0xf0c1688a190de2 0x270c1a382db1452 0xb544bd41a581fe 0x12b40d78a211176) (w 0x1ff44348ee30822 0xabc43f887510fa 0xd1c16d8a290786 0x25ea256c0ff1386))) (q (q (w 0x29940cb8a210c22 0x24140d584110fea 0x265450784eb19a6 0x1b6c36f86dd144a) (w 0x17cc15784ad0e16 0xb4450c86f10d36 0xd1c16d8a290786 0x249a256c0ff1386)) (q (w 0x2a2a0d2c4ad034a 0x270c310862705da 0xfea256c36d01fe 0x12b419c83350256) (w 0x21fc3fe86990816 0x270c157826304be 0x1c1c16d8a2901fe 0x2652256c1a5135a)))) (q (q (q (w 0x1c2a313c6df1dbe 0x1bc434d85f3095a 0xb6c51482d11432 0xb6e0d289ad0c4e) (w 0xd444ca8eaf11c1 0x26b438382db069a 0x3b4c07f89c3034a 0x8ac08f8230834b)) (q (w 0x93c50142db8296 0x8b402d89f50a3a 0x694168825f045e 0x3a9c1d8831a845b) (w 0x2414497899501d6 0x280c16d81a70396 0x97c12c85ff0a3a 0x286437582af04c6))) (q (q (w 0x238407f89c305a2 0x8b411982391d2a 0xfda07fc9f5034a 0x97c2be8ee11a16) (w 0x69653186ff04c6 0x119a116c05b1c85 0x23dc4bd423380b6 0xb6e387872e85a3)) (q (w 0x2d12256c1ed0489 0x8242f489ad041e 0x16ea312c6250c46 0x2f2421544ad895a) (w 0x189e07f826304b2 0x51a34cc06d1175 0x24643f9469b81ca 0x119a470c14b17ea))))) (q (q (q (q (w 0x155c5d448f780aa 0x2ea63c688529517 0x13bc17a81211729 0x2f261de8d36972b) (w 0x334e38885250e59 0x36f638983770e5d 0x2afa721c77d1db1 0x1c3c5db4e6d84d6)) (q (w 0x1ba453b8a349ce3 0x1e743df4e958db6 0x1cb424786849d5f 0x21a443b8a450c5e) (w 0x3abc10b448f90fa 0x13fa769c65b1d5f 0xef43e64edf8192 0xf7c2174ee1878e))) (q (q (w 0x3bd622b89f49de7 0x286477a86570bb5 0x3be65f28c709deb 0x103277dc0eb028d) (w 0x1de476c4efd8366 0x3b447538a029db3 0x3bd277fca25150a 0xcec1998705041e)) (q (w 0x38c0b44ef58dd2 0x14c027819f0286 0x98c12f822f002e 0x3bea029ca85090e) (w 0x2ec449381170386 0x1b6c385887514ca 0x2a144e186e91dfe 0x2fd47738052845f)))) (q (q (q (w 0x70c2bf8ec114e6 0x47c19d833907f6 0xbb41178a030e0e 0x2a14131825f12b2) (w 0x19404c40538e8e 0x120c12f81bf0286 0x2d1c0d08ed5150a 0x98c1fc8a85090e)) (q (w 0x7f4121409984be 0xc943f9820f00d6 0x26407b810f022a 0x2f7c49381c312f6) (w 0x1fac3a38a8501fe 0x38c42b383c310fe 0x29944e18053135a 0x1ba436d870b10ea))) (q (q (w 0x2644bd41a19dfe 0x159c3a381190386 0x270c02989ad1c62 0x1b6c385887514ca) (w 0x6845018eff0dd2 0x2fd47734053950a 0x684501897b0296 0x3b1c4bd4099950a)) (q (w 0x4740898e7f0fe6 0x2a140d08a030132 0x72c7768ea88133 0x14c4938099034e) (w 0x21fc3fe8a851386 0x1ba477f86db0e16 0x3bd43bf8a2080a7 0x2a140ea80ff085e)))))) (q (q (q (q (q (w 0xedc1ef832e8133 0x1f847468a0e8343 0x1dfc1b68e911442 0x68421784290132) (w 0x2a140ea870f01fe 0x2d64470409985da 0x75404c8a03023e 0x326c6e74099950a)) (q (w 0x150431786311986 0x2884398872f120a 0x10a43bf836d0736 0xedc1e583cf085e) (w 0x1ba407f89db0c2e 0x2a140ea870f0db6 0x8be0758a84837f 0xcbe1178bdd1509))) (q (q (w 0x185c24a8bcd0fc1 0x2afa1fcc6db13b6 0x27d439784470c6a 0x28843bf843106da) (w 0xa4c6168a0f07f2 0x1fcc17086c105d2 0x43c08a8329064a 0x15a4117832f01ee)) (q (w 0x6fc74a874d096e 0x276c30b8bdf124e 0x21fc3f5870f01fe 0x26b454281d51076) (w 0x224c53280530132 0x1c2c43b8a4510ea 0x6fe77f86e90db6 0x159c2bf8a37124d)))) (q (q (q (w 0x2fd463c87f2865f 0x30521fcca850296 0xff43f9842f007e 0xcbc1fc8119023a) (w 0x26b40df8a0316b2 0x299402981d50132 0x21dc43a8a451126 0x97c77f86db0e16)) (q (w 0x1d1c54280ff04c6 0x3b2c0a3403f8dd2 0x2892029ca8517ea 0x3ac402940999db2) (w 0x14120dfca8500a7 0x155424ac0e91c4a 0x289454281bf1d22 0x22ec15c88d4837f))) (q (q (w 0x69c0e181d3124e 0xfc4ca86df150a 0xae434c814491c3 0x2a144588e130192) (w 0xf0c19480f70ffa 0x1b7c385887f0fd6 0x238443382e30dd2 0xfc4ca80991442)) (q (w 0x23840df89ad12f6 0x2664e180991442 0x2eea0dfced30ea1 0x36c542469986da) (w 0x2d1e01a850491c3 0x194470c8e10fe5 0x2f360a58bf5028e 0x249c08b81c300a5))))) (q (q (q (q (w 0x21d45328a851762 0x270c37486df0e16 0x14e01f8099132a 0x2a140298ee91405) (w 0x1c2c387887514ca 0x1ba401f89950dbe 0x36a2029c0991386 0x103425b852502ea)) (q (w 0xf0c71888b10e9a 0x2d4424b8053135a 0x264387837f0e5e 0x21d43fe8a4514ca) (w 0x270c385887f10ee 0x1b7c37489db0c2e 0x2382029c03f132a 0xccc5fa81470456))) (q (q (w 0x3bc4434099950a 0x283c04c8e910c2f 0x288439887e10a7e 0x10a43bf836d0766) (w 0x98c12c81a10c4e 0x291438781d501fe 0x1c2c43a8a6510ee 0x265436f8e43144a)) (q (w 0x26654286e9007e 0x2fd40a3891911c1 0x264501811f0296 0x1fca04cca8503aa) (w 0x36fc0a6810f00d6 0x22c4064897b06ce 0x27344938a8503aa 0xfc4ca8e43144a)))) (q (q (q (w 0x2b6a0d0c099135a 0xec51e87f300c6 0x14140c2818902b2 0x2a1412c855701ca) (w 0x6841b6838b120a 0x2a140ea89cd124e 0xfc4ca8e43144a 0x249a0d0c099135a)) (q (w 0x3dc08c832907a2 0x36aa12cc6e9150a 0x1dfc0a284e300ce 0x3242cf859d1b4e) (w 0x256439888b10a7e 0x75436f848308fa 0x1c0c5d0447d950a 0x51c06b83f88907))) (q (q (w 0x96423e838b120a 0xb8c0d08a03065e 0x29145328099135a 0x21fc43b88750fd6) (w 0x390c512870f0e16 0x265436f805303aa 0xfe3748a85007e 0x51c0a580651cfd)) (q (w 0x30f45eb4053950a 0x1ac1fd81670fe6 0x5240e181cb00ca 0x121c131825f00a6) (w 0x3a4204cc2ed150a 0x6861768a851d26 0x6843a3822f0131 0x103c4e18347135a))))))) (q (q (q (q (q (q (w 0x39fc76387f28133 0x280c0298b59023a 0x2a1404c81d51da2 0x3a645e64053881e) (w 0x7541a189ad081e 0x14c4ca834d1386 0x1a8a01fc03f150a 0x1ddc0d2405389c2)) (q (w 0x3b445018a8513ae 0xb4201fc03f1452 0xfc4fa85f30c0a 0x686775803e8133) (w 0x27d43038bfd1441 0x17cc07f86210c46 0x6bc75441a5807e 0x138449388bb10ce))) (q (q (w 0x1fd451086a11db6 0x18944fa8a430c0e 0x188c7688a030e06 0xd0c54280ff0c42) (w 0x68450c8209135a 0x265401f85f312f6 0x2660d289c30132 0x1dcc4fa86071441)) (q (w 0x28a47688a0313ae 0x175a01fc03f0132 0x195c5db80998d72 0x686084878881ff) (w 0x175a0d2c3b90f91 0x1ea2104c28f052e 0x1a6a006c327001a 0x12bc344422f8392)))) (q (q (q (w 0x1de456b4259896e 0x98e294886c84bf 0x32fa168c6350e5d 0x1d2a193c39d0efa) (w 0x1cba197c7430e1a 0xae434543f98e26 0x121e103881688fb 0xce43828701143d)) (q (w 0x14a61be8302895f 0x18861bd81ef0605 0xfe2168c38305a1 0x1df421843f986e6) (w 0xf8419b4623873a 0x189e01f8c328c4b 0x99234dc2290bd9 0xce41eb83dd03ce))) (q (q (w 0x2c123d4c03f066e 0x1c5c67147f385da 0x219e32d87508e2f 0x182c33185ab1cd5) (w 0x189638086249177 0x22aa470c7010679 0x315453c4905814e 0x249e01f88c911ca)) (q (w 0xcd24acc1c311d1 0x27224bdc1e903ce 0x21b24cac76f0efa 0x198c2fe49ad85ca) (w 0x16ac3318cae9387 0xf843b249d78dfa 0x1de44cb49db8e02 0x280e36685c493eb))))) (q (q (q (q (w 0x331a507c60b0b89 0x16ac5074a198206 0xf6e01f83da941f 0x2c42132c03f04c9) (w 0xfc1ec4a21807e 0x21ce01f887287b3 0x2da2512c03f1691 0xfc1ca4a29807e)) (q (w 0x29e601f8b36872b 0xe42542c03f16fd 0xfc5f14391807e 0x2c4601f8be695af) (w 0x30721fac03f07e9 0xfc56f4b37807e 0x2b9601f8ae495bf 0x313a5a4c03f17f1))) (q (q (w 0xfc62a4b69807e 0xe5e01f839696ff 0x31d25e6c03f1875 0xfc00a4bd7807e) (w 0x2f8e01f8c02802b 0x330213cc03f04f1 0xfc00d4be7807e 0x7e01f801e8037)) (q (w 0x35524ecc03f13b1 0xfc6344bf9807e 0x300e01f8d5297fb 0xb1260ec03f1add) (w 0xfc6c242c5807e 0x2601f80089867 0x1dc2444c03f1111 0xfc5a94771807e)))) (q (q (q (w 0x1cae01f872a96a7 0x39f2212c03f0849 0xfc6cb4c3b807e 0x2abe01f8aae987b) (w 0xa9a627c03f193d 0xfc6be42a7807e 0x31a601f8db698ab 0x2d2a5bac03f16e9)) (q (w 0xba4436403f807e 0x31d6087882c9697 0x2312389c7131695 0x2cda5a5c1d5038e) (w 0x544354b378efe 0x32be0938332993f 0x20da65fc3bf0f99 0x7c4164c05980a))) (q (q (w 0x20ae129882a9983 0x2ca661c2d31de5 0x18446e040b382a2 0x71c474415183fe) (w 0x6c64f4cc7839e 0xf6a671c01f193f 0x354e2168431058e 0x18440fd863f0b8d)) (q (w 0x35be03282309aab 0x4c00c81e71809 0xfa602c01d03d2 0x205a6bec11707e6) (w 0x3ab26c2c015003e 0x2abc13c8d690e3a 0x188c14a82bf176a 0xf5c5574295873a)))))) (q (q (q (q (q (w 0x32d2311c431085a 0x188c1c98b7f155e 0x25473b81a2976b 0xdfc39a4095822a) (w 0x35a635e8304996b 0x330600a801b1981 0xc1452382690815 0xdbc1bd87cc9b2f)) (q (w 0x37061c288ee9b6f 0xc5a6b4cd690e61 0x16f26e7c1e903ca 0x13847134e138b4e) (w 0x3a1c0d14e2583a6 0x1e403d864e9c4f 0x2562721c1890e86 0x1b40a649598396))) (q (q (w 0xd441a388ce9cef 0x39fe31585be9cfb 0x992569c11b15a5 0x1dc2743c2c10596) (w 0x56c1324771980a 0x7540e588f4980b 0xfbc1f482649d23 0x1d0c254807e87d3)) (q (w 0x1b440fb825f1c86 0x36346fe81890636 0x3b61d480e301da 0xfa12fc4c30ec1) (w 0x6c010403f95ca 0xa9a254c015003e 0x2c1449c415982b2 0x2aca153c1e903ce)))) (q (q (q (w 0xb9c0594ab3855e 0xdec0f783048167 0x363617a8e1c960b 0x9926c2c01b1b09) (w 0xbb470e4e4387ae 0x387436a89b69d33 0x3ac614782169d5b 0xa52765c0b510d5)) (q (w 0x345c4b042958efa 0x87c6574ed183ca 0x19408a8142995f 0x56608781589da7) (w 0x10c476ac2c707b1 0x2abc5b44eb59d6a 0x3ad476cc3a10726 0xf747214eb58efa))) (q (q (w 0x92c308820c9c87 0x196c3a64ee78486 0x56600e81589dd3 0x349a775c3e91d7d) (w 0x349e3828e75179e 0xc1275ac1c31d69 0x37b42054eed84e2 0x13642d04ded8e9a)) (q (w 0x2d4e3bf8b529de7 0x3bd63bf8779138d 0x1a1a77dccfd0815 0x183c7564eff8cb6) (w 0x184431d8a029d5b 0xafc1c84a039b46 0x51a311c62315ae 0x3c0608b8ad78386))))) (q (q (q (q (w 0x17a211bc2370bd9 0x1ea45e64f03979e 0x2a12782c2ed1556 0x92a258c2ed0962) (w 0x7ec5c04f079d2e 0x146628c87e09703 0x1692784c6670bd1 0x19b43514f0b89c2)) (q (w 0x3c363bc8da28cdb 0x171a5f2c65717c9 0xa52787c63b0c22 0x43c41b429583aa) (w 0x336e0328cda9e23 0x20c25becb7d173d 0x1944164f1380ca 0x14e42cd4f1580d6))) (q (q (w 0x11dc23d849f0b4a 0x17a229cc9df0e7a 0x22ca78bc74d0caa 0x33f477f4f19836a) (w 0x3c7635e874c9e37 0xc6c17781f704c9 0x18bc7644f1f862a 0x152c2ad801e9d93)) (q (w 0x3c8e15c88aa9e43 0x1aa2792c2930e99 0x73c3114f278fd6 0x19bc37e89508c47) (w 0x152c7908c9e9e53 0x15242ac8ce28a97 0x130c7438f06993f 0x387475682f31492)))) (q (q (q (w 0xf1c77d4ead8442 0x3bfe1598efe9df7 0x17ba63ac11518e9 0x19bc232445788ae) (w 0x7ec63182469e0f 0x1ff43cc8d9698c7 0x3cae3dd81f49e43 0x30da788c1151e21)) (q (w 0x2a9c21f4dd99bb2 0x3cbe14d82309e5b 0x18da798c24d0492 0x130c74b4ba99752) (w 0x3cd626e85a49e67 0x21c279bc1110671 0x391279cc1110236 0xe442184e458b0a))) (q (q (w 0x79c1224f3b8392 0x84c6704f3d83ca 0xc241bd81f499c3 0xac43a94f3f860e) (w 0xb8c19f896c8563 0x25b61dc8cbe8ea7 0x39ea65fc3c91b61 0x5dc0b94f418cde)) (q (w 0xbcc784826482e7 0x1c141f4833d0daa 0x794787895c9e87 0x10c476a842c9e1f) (w 0x9e276ac1c71db2 0x1542324279853a 0x1d8c2638ad89db3 0x15c2f64ad98e32)))))))) (q (q (q (q (q (q (q (w 0x92c09f8eac9e8b 0x92a756cf3d0442 0x17a2577caef155e 0x2dd457746718ce2) (w 0x70408b8c4695df 0x5ec03a80729e8f 0x1d614f8bd480e7 0x390a0bdcf030bd9)) (q (w 0x6c438429f928a 0xb124a2c01f002a 0xd6c7014d4f9a9e 0x1fa21aece8706ba) (w 0x2dd43384f038686 0x992338c6fd04ca 0x34f43a28f498c86 0x3d2e3a086cd0e3a))) (q (q (w 0x2e12692c7051a49 0x182c6e44f4d9546 0x19de33b8b869b93 0x2e1e39e8c1713bd) (w 0x36da60bc1170295 0x159439e4f4f8f1e 0x127c4ef45658c8e 0x19de56c86769ea3)) (q (w 0x1cf256cc35b0755 0x1c345654f519ea2 0x3d4e0e58c529597 0x27a27aac2b31b6d) (w 0x27a61f981171c4e 0xc1a713cf4d16b5 0x2a4e17183c31526 0x3a32230c4610bd9)))) (q (q (q (w 0x45c7884e8d85da 0x33fe3bc8cfe9e23 0x2d327a6c6e9152d 0x1bec50c4b4d8db6) (w 0x2a2e0de8a8a9433 0x1d4a712c06d1c49 0x7ac78747538dea 0x3c0e36f8f029e1f)) (q (w 0x310a69ec7051a79 0x1bc45864c438bf6 0x292e3788a4a961b 0x2e8a703c7071c0d) (w 0x1b745cf4ba38dc6 0x2c163728b04973f 0x2d4a73fc6e11cfd 0xc743b84b53839e))) (q (q (w 0x3b60e580ec8ee3 0x3602059c0cd0165 0x1b8c65a4d818dc6 0xb3e1678f1e996b) (w 0x3a12512cdcf1449 0xc7449d4e858dc6 0x31de19f8c769277 0x3502634c01318d1)) (q (w 0x15fc7604d418dea 0x25600b80949d83 0x2f32764c6191d91 0x1b7c6414bcd9b9e) (w 0xa2e108828a9907 0x2a4a07fc6f101fd 0x6a40434a93867e 0x163718004810f))))) (q (q (q (q (w 0x158c18a86d709fd 0x3b21d4c3a901e2 0x74463440ed8aba 0x256240809498d3) (w 0x3b520acc0d702b1 0x1be41454ed58efa 0x314e0d38c528517 0x3d2278fc4b90bcd)) (q (w 0x3d263a087450e3a 0x14e27abc56f197d 0xcf27acc71b0a92 0x1a1a7adc6c50da2) (w 0x389c2064f5d84e6 0x168626d85a09c4f 0x376c33b835b07ed 0xb3e1cb82ce9ebf))) (q (q (w 0x25d64b8860512e9 0xcda6e3cdc712e1 0x19c27b0c6c70daa 0x287a338ce8716ba) (w 0x23327b1ca150bee 0x3a7458c4f6586a2 0x17dc46e4b19863a 0x33341324e9d91b6)) (q (w 0x17dc4f84ccd872e 0x17fc5054f678c0a 0x31527b3cf6713de 0x974333866b1d2e) (w 0x31561548d268cd7 0x291a7b2c34d1ec9 0x1d4a128c25106de 0x17ec4f84f6981ee)))) (q (q (q (w 0x13bc56e4f6b93ee 0x199c3524add81ba 0x3dbe01e85049edb 0x277638c89dd14bd) (w 0x3dc60f481e70671 0x1f6e18383b70fb5 0x10427b9c22704c9 0x172a7aac40d1eaa)) (q (w 0x1a2a7bac6470896 0x10c27bbc27104d2 0x99213cc42d04f2 0x8045c54f79853a) (w 0x10fc4db4f7b8b56 0x315473d49b78886 0x1b5c6528d5c98ab 0x126c2284ca58da2))) (q (q (w 0x3dfe28e88d69efb 0xc1a7c0c3c91c4d 0x3745c74f8385ca 0xc0c1348412971f) (w 0xadc5494f8586f6 0x346c0df4a9386f6 0x1d4c5a281090a16 0x147c7bf41bf8786)) (q (w 0x1d4c6c48b449f0f 0x1b343868f169b13 0x12f42f84f178d8a 0x3e2e30386849f13) (w 0x10f26fbc1cd1bed 0x3e36244801b003e 0x140a7c7c44f0896 0x54601801f0882)))))) (q (q (q (q (q (w 0x9e27c8c4890036 0x3e4e1d1877d039e 0xeaa425c2e31095 0xd40504f9586be) (w 0x1f0a050c4510076 0x3b8c5a281090566 0x3e5e3f587fd0ea6 0x1f063e487c11b11)) (q (w 0x2c3c187a501a9 0x1e960888d8c8f07 0x1d0439e82f30659 0x1e3a196cf5b067a) (w 0x2efc1d54d89819a 0x1943a1877d14e6 0x315421e8d750a72 0xbcc6f18e531cc2))) (q (q (w 0x387457f83330da2 0x8842aa87051ee2 0x2efc4f343ab8f4a 0x841be8f0293cf) (w 0x23404f4d8d906e 0x9e63be8278811b 0x3c0c182802b1f2d 0x40c3cc82e30dbe)) (q (w 0x26da7adc7eb0ea6 0x1374244801b002a 0x15542d28bd90f36 0x26de3d2860f0ef2) (w 0x26dc7a5835d1d59 0x1de42aa860f0442 0x10f4730435d8e0a 0x5400f84890882)))) (q (q (q (w 0x2f643cd84dd0036 0x26de3bc85550b4a 0xd0c4ce893d06b9 0x103c4db81d5069a) (w 0x34ee3e78d3a9d5b 0x13f27a5c4511cc1 0x235a7b8c54d09da 0x1b5c19a446b88d6)) (q (w 0x7dc1894f978d92 0x95412b83fc9f33 0x190c13b86a29f37 0x26741be88f29f3b) (w 0x3e7625d8f9c9f3f 0xfde12a825707ed 0x6c22080f50a05 0x3e3c244801f002a))) (q (q (w 0x158c7024fa18c8e 0x280c38d8f8e9c0b 0x128c2824a039b46 0x297e38c8a5f13be) (w 0x13f27d1c1d5136d 0xb143364fa58d9e 0x2cc27d3c39316fe 0x19a43808c3d1f3a)) (q (w 0x3e762bb8dfe987b 0x9927a4cb7f1e91 0x1c745c08e871c02 0x3806308863b0d9a) (w 0x3c0a7d4c3e51c11 0x19047c84fab819e 0x27ea7c8c79b14b2 0x14743cd89451ada))))) (q (q (q (q (w 0x3ebe28e89fa9f5b 0x3eba7d8c51d1371 0x11427d9c55503be 0x3ac6cf86d71d26) (w 0x3d2a749c55514f6 0x280a7a5c5551bc6 0x75451d4fb59c02 0x15540758a5e9f6f)) (q (w 0x3eee2208e609f73 0x3e3c2448015003e 0x15543d9857713b2 0x3e524ecce650c8e) (w 0x13b47148a7b1ca6 0x13f2714c555154a 0x78c244801b087a 0x3d6436780e901b6))) (q (q (w 0x75429c89e30b4a 0x18c04645398aaa 0x7545ec4063890a 0x19d633a8fa8811b) (w 0x38d45268a7b15b1 0x2f642cd81cb097a 0x27647a84f598b02 0x276638c85551f6e)) (q (w 0x3e1a73cce791ed5 0x1b4418949d993b2 0x3dae1ce8ac703fe 0x1c9c33a851f124d) (w 0x90a493c555011a 0x8347af822305be 0x1b2422081d31bb6 0x39407480db0282)))) (q (q (q (w 0x2c2c52f88c70b4a 0x1c647a889dd154a 0xed449a42df8aaa 0xc7416f890f127a) (w 0x2c2c7dc8aa506da 0x297c06487191ea2 0xa9c16f4b0b8aaa 0x4ec5858ad915a2)) (q (w 0x297c2d28ca301ca 0x27745528fb9194a 0xa9e2aa87191ea2 0x14e216fc0b501e9) (w 0x365229cc555011a 0x1b441ce8f990c9e 0x3d2a4efc55513be 0x19ec3514ad18d9e))) (q (q (w 0x3d440f18ad09617 0x17047b84ad18aaa 0x3e846fa45c18e36 0x1102652c5551f1e) (w 0x159400d8df58912 0x398456e86170d9e 0x15962aa8f8f194a 0x60456c8ddb0ced)) (q (w 0x32962aa8aa513ba 0x3ca2444c1d51111 0x26246664f298b02 0x29413f8d8a9ebf) (w 0x3e561148e029b17 0x25b27d0cfa50e81 0x3e96209840d056e 0x3ea60bb81750605))))))) (q (q (q (q (q (q (w 0x25362b1894d1c29 0x28e43a582970cc1 0x19c438474b8d76 0x5dc0ba88b09473) (w 0x3ef6015878282ef 0x1f063a882930f81 0x4c20b1c77b02c5 0x40c0d040bd817a)) (q (w 0x6861dc879c8207 0x23ea7dfc0cd1161 0x2b127e0c98b0752 0xa7e1ce829f0ef6) (w 0x268a562c1ff1a2d 0x238a7e1c9af0c0e 0x26e27e2c8dd0bf6 0x23fa7e3c9bd0c0a))) (q (q (w 0x17fc4dc4fc98c0a 0x110c2e24fcb937e 0x7c7c780150036 0x1a7c3cd81e3097a) (w 0x18ec169877b02c6 0x3d7c1608f6c82c7 0x287c2ff89fa9edb 0x26442ff898a9f9b)) (q (w 0x3f462ff88d69f9f 0x18044de4fd391ba 0x14744c54fd5938a 0x3aa45658c229faf) (w 0x3d647148cd69597 0x399455289dd0c8e 0x14744f84fd98aaa 0x3f7607589e29fb7)))) (q (q (q (w 0x3d443648ca50b49 0x1dbc4638a5f1f72 0x162a52fc5550e32 0x3f64468458b89da) (w 0x3d463d588e6994b 0x3ee67c38fa31f61 0x75429c8ad11475 0x141c7d885550efa)) (q (w 0x26ba29ccf871f72 0x312a51dc9a308ae 0x40c6bd4c4b86fa 0xee44b687c90f1e) (w 0x24b422b891c8207 0x3ecc7d644579252 0x25b27d6c77912db 0x22724b6c7790786))) (q (q (w 0x21d4565870b1e4e 0x15bc0838d430fea 0x70c4b68fad123a 0x1bb43bc89b7034e) (w 0x25b628e83470aaa 0x1d4c2858db113ed 0x21fc43a87eb14ca 0xd1c37686df0e16)) (q (w 0x350a793c3c30a3a 0x36c26a1c56f020e 0x29944fb85ef0a12 0x1c2c7d9c8751126) (w 0x14741a386ed0dba 0x297c4fd89ef0786 0x147429c83ff12da 0x3ee6079885e92db))))) (q (q (q (q (w 0x234a4b6c96d1f0d 0xbb474f86c90ff6 0x19047494fd994f6 0x1c341a68d9d1316) (w 0x1ff45328c231596 0x1de42aa887f10ea 0x3f62565c9b7034e 0x1c2c1a6898b156a)) (q (w 0x251c4d186dd1596 0x24742aa86ed13de 0x36644db81c30a3a 0x25b47d68f870a72) (w 0x2c643648f049597 0x15544cd8f5114f6 0x36c7894b1992ca 0xffc52f8fae9847))) (q (q (w 0x297e7c38acb0a72 0x83c06d8c4d10e1 0x3afc5698bf5028e 0x115c51d81c3022e) (w 0x224c1db83c90e8e 0x2ad4780445790ea 0x1c2c1a689a3123a 0x1bb41e484571477)) (q (w 0x3eca22bc51d0dba 0x32f47344c4d8a3a 0x29ec39c86d7088a 0x1b742aa8c7d1fba) (w 0x3a7c79c8afe8e73 0x20ec39c898b14f6 0x3d5c6998895041e 0x3134385834d13ee)))) (q (q (q (w 0x1b742aa86ed0ade 0x28ea39cc51d0b4e 0x147422b8739189a 0x27ba22bc6ed0dba) (w 0x3e1c22b87398a3a 0x36644b68acb14be 0x278222bcf670a72 0x3ed4786496d886e)) (q (w 0x1de433e8f0f0aaa 0x329449389d893c3 0xa842e1873c924f 0x2dfc38d85c11ee2) (w 0x2343d982790b22 0x239c4b28ed503aa 0x26542aa89271392 0x367a2e0c9e10a0e))) (q (q (w 0x1dbc7ac8e291f1e 0x39943248555154a 0x3e3c2448fba8f67 0x38a406d80e90036) (w 0x2a943b787b31eb2 0x399432486470aaa 0x3ebc1ff8f870c93 0x17066cc84570b82)) (q (w 0x26e44a38eb51239 0x7545da47b38a3a 0x26e44d189470efa 0x2dc43d949278a3a) (w 0xd0c385887f0fd6 0x366449386df0dda 0x21c23d9c5c11f0e 0x36c0748a7300ca)))))) (q (q (q (q (q (w 0x3d5c48e8f01022e 0x147479389f71346 0x1c2c43a8a650b82 0x1b7c37687b3069a) (w 0x3e1c6cc845713c2 0x1ece4f08e788b83 0x262c4a382951371 0x3aac53d42958a3a)) (q (w 0x249e4c58ab503fe 0x15543d985c10a3a 0x147c7c38d9908ae 0x946172825088af) (w 0xa9a22bc4571fb5 0x1192153cfad0ede 0x17062f385e900b6 0x1fbc49b82e1167d))) (q (q (w 0x1bb4385887f0fd6 0xa9e3a382a68f67 0x2c142858d1b0f81 0xb8c3a98b450786) (w 0x27bc4f9898b13f6 0x3e1c2e782a70a3a 0x29941a383ff08ae 0x21fc43a87eb0f32)) (q (w 0x328c37683470e16 0x23ea285c5391b32 0xf240a68c4b0396 0x1ff448e806b01d2) (w 0xeac43f81171e72 0x27ec1ae834d0e16 0x14744a3898b1346 0x328c3768507054e)))) (q (q (q (w 0xffc6cc84571f0e 0x24721aec50b0a72 0xa52285c51d0ade 0x3e1c6cc835d05f6) (w 0x98412e8f5e852b 0x14e6367894c84bb 0x3d7c7b684d90cd5 0x36743208e931192)) (q (w 0x1de42aa89890c1e 0x29ec4648ccc8cd7 0x1b1436686cf1e12 0x9745ba860f0cd6) (w 0x9763bc85551312 0xd7422b85070a3e 0x1ecc496466b9b32 0x26cc36e81c3068e))) (q (q (w 0x2c6450a890b1b7e 0x367c6e7844d08f2 0x3b474982a70fa2 0xd7417d8f7f01d6) (w 0x1f0614a83ff1b32 0x1ecc6df81c31239 0x1b746cf844d08f2 0x251c7e080eb1d26)) (q (w 0x14747c387d113de 0x36641ae82fb068e 0x19545dc47b3852a 0xf242b782b909aa) (w 0x16448a88ad0be2 0x70c0e989a3135e 0x1946df87fb0292 0x1b4c2268479043a))))) (q (q (q (q (w 0x373c16786c90dae 0x29ec74987d11b3e 0xd7422b8f870aaa 0x1f0433582951b32) (w 0x3ac7c342958f66 0xa5628f835d052a 0x13642f384c10b35 0x3e4436486d30cca)) (q (w 0xb3e3bc855518a2 0xf2428e8afb1c4d 0x3ec41538c890ade 0x70c64582cf0192) (w 0x26dc75681a70396 0x3e1c6518ca91f46 0x28442f984570a0e 0x141c12e829512ea))) (q (q (w 0xa544ba8a1108ae 0x253c302894684bb 0x97628f825c852b 0x3bda153c0ad0f05) (w 0x1b457742cf840e 0x9e40f184e30726 0x1df40ea808d0b4a 0x88c23042798aaa)) (q (w 0x13bc27684411f1e 0x16ac6288d9f0d92 0x6fa1aec60d1ef6 0x2a4c781889d1512) (w 0x6fe1a686df1eb6 0x6fc4d18f390755 0x32407288fb06fa 0x26e432489fb06ba)))) (q (q (q (w 0x251c49389f704f2 0x4cc005851d13e6 0x15542e785071f0e 0x18345c08f7b13c2) (w 0x366422b825d0b56 0x3ac6e7835c837f 0x9746cc81bf1f0e 0x1e343e941bf88ae)) (q (w 0x1284327425d857a 0x1e741b7830484f3 0x85c3e187bf03e2 0xca40848b050dca) (w 0x1fac3cc8b431432 0x2d92084c33f05c6 0x14844f9421786fe 0xd7442b88de86bb))) (q (q (w 0x13ac61f43ab89d6 0x28041d589aa88af 0x8cc19943ab944e 0xd34625890288c3) (w 0x193e43c870a8c93 0x30b21aec35d11bd 0x13ac288466b81e6 0x264c6c089c08dcb)) (q (w 0x1f0648c88148f67 0x186c2eb85ff13e5 0x159c3a8461d8c3a 0x1f4e1998e07076e) (w 0x47c5fa87c10295 0x2d5460388148f83 0x1f023fdc35b06c6 0x7541fd481596b2))))))))) (q (q (q (q (q (q (q (q (w 0x8a43fd88151d82 0x225c423861d142e 0xce41db820f0e9a 0x255c1768c310676) (w 0x1d1c383861b0c3e 0x270230ec6e9023e 0x7540e587fd0c92 0x1f0449283b7113a)) (q (w 0x1e9476083330fa6 0x47c30d89570442 0x312c551874c8c93 0x72c49289030792) (w 0x1f4e30d861f0386 0x1f043fdc4f3183d 0x1f0608f87070296 0x7544e0834d0fa5))) (q (q (w 0x25e437486490f82 0xd744d5861d1326 0x31721aeca010756 0x4ac5d043ab8cca) (w 0x6b41e482168c3b 0x20442a08782842f 0xcf2324c00b0f12 0x1dfc6614783823e)) (q (w 0xf3c1088dd88f83 0x1bd471b47d38dea 0x2da41c782c4902b 0x243242bcc211622) (w 0x1e6c27148798ede 0x7142cd847b0902 0x233a3cdc5490b3e 0x24ca486c34f0686)))) (q (q (q (w 0x6fc4dd491986fa 0x14f41af817c924b 0x152438d84ed18a2 0x15242cf871b0e82) (w 0x7ac36c417d8f36 0xd244ce479b83d2 0xe843a2492786a2 0x15d40be46438c86)) (q (w 0x276a4bcc77d129f 0x14844f649898aee 0x25e44ecc8d9132b 0x25ca4edc1bf03aa) (w 0x25e43be894b176a 0x30024bcc1bf13b6 0xb743c583350d8a 0x80c721842b1a9e))) (q (q (w 0x345c176839d0efa 0x1e2e3938ed1084a 0xc9e3c58555064d 0xe8454f8d751b29) (w 0x1df438381250f52 0x6fc4b982f50022 0x2f6c07a8c508743 0x3e4c4b9878b89d6)) (q (w 0xc9c0df83a10aaa 0x12845ec84888743 0x1e2c2aa83a3039e 0x1df400e894b153e) (w 0x6fc19383a113b7 0x352c71e43a192f2 0x2f6c2b2857b0dca 0x25cc51dc70709d6))))) (q (q (q (q (w 0x276c1d0877d12f2 0xc9e0df8979064e 0x2b144ed8a3b13b1 0xc9c0df89790efa) (w 0x28ee0df89d88743 0xe7414f84a113bd 0xa7e3be87271da2 0x15ec20b84a1003d)) (q (w 0xbd40928d4b066e 0x276c3118bb50f16 0x28ec3838a9f053e 0x6fc4bc877d0742) (w 0x1bc125429f864e 0x130c351432792b6 0x256e3748a088743 0x61c0c2803700fd))) (q (q (w 0x17c40f38f72806f 0xf4c774407f8b56 0x277e43d894a830f 0x164251dc7071d1d) (w 0x2dfc7a38c47023e 0x2f642d284e302d6 0x1dc44bc877d0b3e 0xa7c212888903aa)) (q (w 0x10940df89de884b 0x17c214fc555053e 0x109638185110da6 0x164625c801b08cd) (w 0x12243b8c43d153d 0x137c627801b003e 0x26dc0f184e29113 0x167c5ec85751112)))) (q (q (q (w 0x7543be85551ae6 0x25e62bd8e1a9113 0x1cf44efc6c51989 0x297e007812e8e7b) (w 0x1cce39986ab0e69 0x10f22c5c54f0b15 0x3eaa549c12d024a 0x18ac5234aa58716)) (q (w 0xdcc64d4ab58c62 0x15f41fd4ac58706 0x9040a58e07033a 0x21ec199829d155e) (w 0x47c383833905e6 0xbcc56f8ab9033b 0x47c19987070672 0x6740358e5c9597))) (q (q (w 0x21ec2608467087e 0xbcc1998adf05ea 0x2b2c08f87070672 0x2b2e3af8678833b) (w 0xa741798aaf07f5 0x266214ec3330672 0x3d9449f8c931286 0x6e61a881b895df)) (q (w 0x2474459810f1471 0x28e60a681471b7e 0x275a54ac3df1529 0x392202dc8bb00b6) (w 0x2bee4a289d79f1e 0x1b3c3868d9b0a29 0x1b5c7114b118d8a 0x81c6088b8a9633)))))) (q (q (q (q (q (w 0x1b2c36b8510967f 0x10fc220851096b3 0x20f4359870a96eb 0x37a2359c6dd15e2) (w 0x1ca4397883b0d62 0x1ace359888b0dba 0x290c57886a90e15 0xc525c0c7f50ff2)) (q (w 0xbec1b68385155a 0x2ee66a387f4976b 0x89c43982a91a49 0x7e41214c0184aa) (w 0x73c1c8842c980f 0x1f060e387c09843 0xbb42588f991c85 0x161c6714c479a52))) (q (q (w 0x6fc4c64c4d8b1a 0x32961698f3c98bb 0x304e0f581e71825 0x20da65eca63121d) (w 0x7a47344beb97d6 0xdfc2054cc383ca 0x333631d8dc8998b 0x3c5c68dc4eb0f35)) (q (w 0xf0c385887514ca 0xa5443d8837068e 0x1ba4666881b0dba 0x96c0f28965179e) (w 0x20d438185e90bda 0x740098961037e 0x34a60f381eb0032 0x34a4699c7191a35)))) (q (q (q (w 0x25840df88350e06 0x34a600e80190026 0xf0c1e08cbd1061 0x1e0e1db8783106e) (w 0x6400981e9003a 0x2faa65ec1e70e06 0x64009801d068e 0x14c429a859a97d7)) (q (w 0x198c392868d0d1e 0x181c419879b1b92 0x254c13081e5052a 0x7400c801310e2) (w 0x29dc3a642958e4e 0x1a3636d870f0dd2 0x303c71185471f19 0xb8c49a80eb14f6))) (q (q (w 0x342c07b88370652 0x4c00e857d1742 0x20da6a3c4eb0032 0x15f46a38d0b0dde) (w 0x64009887f0fd6 0x2a726a3cbeb003a 0x1c2c37788370afa 0xa5434688311a8e)) (q (w 0x195465e8beb09d6 0x1c0c2f685e908ba 0x6400981eb03ce 0x254c69486db003a) (w 0x79c00c8236852b 0x14744a5423783d6 0x21c44108295153b 0xa5600e80190026))))) (q (q (q (q (w 0xe1449a8aad0631 0x7940f4836d06fe 0x34a654e8870997b 0x351e00e80190026) (w 0x15ac6a7c4971b51 0x29ac5a8872f1462 0x14543fe8a45106e 0x12dc43f88771a16)) (q (w 0x1a3474a870b0ace 0x250436d8cbd0e1e 0x13ac5f5850712ae 0x1ba400c801d0026) (w 0x20dc08f8b109283 0xdf443a88b114ca 0x32436e886b0e16 0x157c711881b14a2))) (q (q (w 0x346c6b080211eea 0x1ba44a089611caa 0x13ac5f581eb03ca 0x250600c801d0026) (w 0x20dc4abc57d1a15 0x324075886b1162 0x7438f84891c46 0x346e27580190026)) (q (w 0x346c2be8d0b1ae1 0x298c6998961197a 0x98412d89411062 0x6400e80131042) (w 0x20840f381e90f06 0x1e0e00c8013003a 0x1e0a413c8270ae5 0x351c3818c1308ba)))) (q (q (q (w 0x1e0e14a85f312a6 0x29ac4b283c90d19 0x13ac37285170afa 0x177432a85f30026) (w 0x19e24a0cbeb0a0e 0x145c263813b136e 0x13ac3728c511a66 0x20844a0896104b6)) (q (w 0x646c1801d0026 0x254c14a87830bba 0x4c00e8871153a 0x14fc399425b8032) (w 0x7942e342958a0a 0x6cc15e45dd83d6 0x1e0e28e8870857b 0x250600c8013003a))) (q (q (w 0x47c6858dad0a2d 0xa5254ec4eb0e0e 0x251a14ac4450b6e 0x1bfc3cd45b78bfe) (w 0x2d4439888310e1a 0x3c0c06484ff0a7e 0x7400984eb197a 0x31423cdc6df0032)) (q (w 0x258472a8d8d0192 0x13ac54e88370f36 0x291400c801d0026 0x1c2c43f88770f32) (w 0x1bac2e786df0b6e 0x208441a8beb04b6 0x96e00c8013003a 0x96c2dbccc31269))))))) (q (q (q (q (q (q (w 0x1e6e32e882684b7 0x96a5f5c4b3157d 0x67a12dc8c91282 0x119c24084c502d2) (w 0x98400c801d0a1a 0x67e26281a282d3 0x3240728e570041 0x98600c8013003a)) (q (w 0x740df88891069 0x96c46480190026 0x2e8454581688a1b 0x144c00c84670972) (w 0x243c53581c10afe 0x173c12d88c90026 0x9846c841698a0e 0x21fc3f587990652))) (q (q (w 0xf444a385ff0e16 0x96c464816903aa 0xd0c36f82e30df2 0x119a0b4c50d12c2) (w 0x6437282618972 0x7543bb857d0b46 0x20c437f825b1192 0x64009801d02d2)) (q (w 0x34a20b4cd470b9e 0x740b4883710f6 0x5a646480190026 0x2322286cb9f1035) (w 0x7940b489351cd2 0x3844194416983d2 0x1ddc2be85a2921f 0x7a46ad8316997b)))) (q (q (q (w 0xaea661c1e50032 0x34da15dc79d0faa 0xd0c52d47d58796 0x175c6bb85d494b7) (w 0x34ce2ab85049a37 0x4bc13081c717d1 0x167a6a3c5150a22 0x14643434d5b893a)) (q (w 0x18ac2fa86570e1e 0x9e613c8fa08a33 0x4c6b0c52110e1 0x96c6b8c019003a) (w 0x360e6b0825a9aef 0x39a46c6cd6110bd 0x7400981e503d2 0x151c2cf41e98032))) (q (q (w 0x3b0a6cdc5751b33 0x1aca6d6c4810aea 0x6d42094dd98c56 0x159c51b41b58572) (w 0x384630389469c0f 0x1c3c1e18b671dc5 0x151c2444b678db6 0x12e47c444898aa6)) (q (w 0x1d9a0f5c1eb03ce 0x119c6a384c307c2 0x351e3bb857d0dfe 0x254c2cf81eb0911) (w 0x23240b481d5197a 0x15f46bb87771ae2 0x4c4a088350dfe 0x3aca0f5c019003a))))) (q (q (q (q (w 0x20dc171834307a2 0x1b7c5d08d0b01ee 0x13ac54c891b0dd2 0x159c641891a9ae3) (w 0x20dc2758d711532 0x254c4b0870310f6 0x21ac46481691112 0x250441a8e1103d2)) (q (w 0x7400981eb12ca 0x740098d610032 0x740098d830032 0x46457e41e98032) (w 0x1dc60f4877083d7 0x21424a0c57d16e9 0x195c3464afd8e06 0x360e1a38d718bf6))) (q (q (w 0x1bfc41b88511062 0x10fc28887070e06 0x1dc441681e90882 0x1b6c2fd82d89c23) (w 0x20dc4288897068e 0x1b9c3838703146a 0x534036881685b3 0x1fac3a9886b01c6)) (q (w 0x47c41b8e31113a 0x21bc16c851701ee 0x6ac0d786af0952 0x15fc418891b035a) (w 0x20b470885670afa 0x11fc21f84850ee2 0x69c0f4844108f2 0x20dc1e188308953)))) (q (q (q (w 0x246a708c7070dfe 0xf0c1e488371a02 0x7a4220843f1062 0x38444a084a91c22) (w 0x2502254c1e90952 0x21aa4a0c6ff03d2 0x395460a802106fa 0xb8c1bf8e2a9a03)) (q (w 0x181c74a882c9c37 0x10f41a38871153e 0x20dc4a0883103d2 0x110421f8517023e) (w 0x11fc23c8d610d5e 0x389e2b381e9090a 0x22743fe8d010819 0x20b41a38db11a03))) (q (q (w 0x1c0c16c883710a2 0x10f42b38e270e0e 0x1abc4a088310952 0x121423f84791ac2) (w 0x34ac19442d983d2 0x31c443f86bd0fd6 0x1a344168d01032e 0x10fc21e85fb0cae)) (q (w 0x11e46b086af0952 0xb640f4848508fe 0xd1c4a088310dd2 0x1c1c381883710a2) (w 0xb660f482d916ea 0x38441e48a6b0a2d 0x20c46b086af05b2 0x11fc21f84851282)))))) (q (q (q (q (q (w 0x141c0f4844108f2 0x29ac1e8883685b3 0x246a254c507023e 0x1c1c41b83d103d6) (w 0x7a4220843f0a2e 0x148442f44a98952 0x2072254c4a91a03 0xa9433c481d83d2)) (q (w 0x21c2695c5ed0bce 0x2b7c21844a98952 0x1c0c5ba4e11885a 0x28d4525856710a2) (w 0x7a4398888514ca 0x1b6c38786e90952 0x38a629f84fc9c4f 0xdb41ce882d1c4e))) (q (q (w 0xb6466b8441087a 0x7a423c848508fe 0x180453c896285b3 0x38a253cc67d0be6) (w 0x389e0f48441087a 0x291466781ff0a19 0x292c3468895081e 0x1c0c53c88510cae)) (q (w 0x10f424284430a22 0x110423c847f087e 0x1c3c16c84a903d2 0x3a5216cce27105a) (w 0x172c0ff8a79081e 0x1cb45cf862912c6 0x159c51a8895148a 0x12142218e2705b2)))) (q (q (q (w 0x7a423c847f087a 0x1b6c38786e90952 0x214216cc771105a 0x19f42f985fb1a56) (w 0x7a423f843f0886 0x14363a385fb15fa 0x1a34396ce611059 0x10f438188510cae)) (q (w 0x143425481e90882 0x159c74a872c8ee3 0x12a42868441087a 0x10fc3b8851103d2) (w 0x20da254c1e90882 0xd0c357850d9476 0x12a416c886b069e 0x11e423f843f090a))) (q (q (w 0x20c216cc1e90882 0x13f216cc2d91282 0x303c35744a98aae 0x3c6c55f472d8a3e) (w 0x150c2a08379071a 0x34fc28e881c8ee3 0x121423f847905b2 0x70c04a481d83d2)) (q (w 0x15ec71d40958b06 0x25062ba8e3a90a3 0x2b9a4b1c1d51505 0x19c47354a3b835e) (w 0x183c366871f0e42 0x19c63b98dff0cc6 0x117436c853b003d 0xbb46164a798b56))))) (q (q (q (q (w 0x1e5427783689507 0x2bf63b7817c95cf 0x1f3c764838d0e5d 0x1dfc2708426985b) (w 0x44c5918442884f 0x1b4c36385151c76 0x374c3b887e08d8f 0x2914315870f169a)) (q (w 0x21a443a8a6510ee 0x46c41a477190fa 0x19441a4b238222 0x7fc18881490fa2) (w 0x7f45918d8703fa 0xbb41a888d9081e 0xd1c4d2834d131a 0xbb41a888d91cd2))) (q (q (w 0xd1c4d2834d131a 0x19403588349a57 0x1dcc2ab8e449c4f 0x26cc171895e9c53) (w 0x2b845228d689c6f 0x15042a18abe9ad3 0xeaa71ec379071a 0x1047b743ab88ba)) (q (w 0x395e31e85c49c8b 0x3976371837f1739 0x308e0a58c23028d 0xc0a735c6bd0fc1) (w 0x21dc1bf8d691712 0x14a26b4c87f0f32 0x394c628890b0192 0x21fc3cc8d69145e)))) (q (q (q (w 0x35a629088e68a53 0x3f342d58ddf1301 0x3a9c4cd4e8f8be6 0x3a4e36d86df145e) (w 0x15d47c78e4919b9 0x20c2724c4eb0af6 0x3a3e74789810402 0x39243858d0b16ed)) (q (w 0x3ab629088e71d26 0x239c0898e491741 0x3f3474787030a42 0x3ab44fd4e8f93f6) (w 0x35a44fd4e8f9d1e 0x3ab67248d0a9ad3 0x168c2a385530b21 0x21dc7474eb38b3e))) (q (q (w 0x26cc1a18a9115c2 0x3246b487ab1d5a 0x2b7c60447ab83da 0x57c0ff8203028a) (w 0x24b44cd81c30346 0xe1474789370a52 0x242c74981ed068e 0x16446288a2f0aae)) (q (w 0x3f3468589b31c46 0x31c2628965171a 0x151c7c7845f1062 0x1454365851309fe) (w 0x14040208ac11c92 0x2722063c4eb0f56 0x10456080c717ba 0x31e3d584eb0a02)))))))) (q (q (q (q (q (q (q (w 0x145c29784c11f1d 0x57e38184eb171a 0x117e26184c70a25 0x35a2260c52113f5) (w 0x49467340c7818e 0x1eae7a28d628a53 0x2f762b0854f0029 0x2f1e381845d178d)) (q (w 0x39142a985470029 0x13ac2a384fe9813 0x1042758d4899cf 0x39265608d689ac7) (w 0x13047a88b0712bd 0x145c22985d9041e 0x358c06484eb0e0e 0x16f441c88931abe))) (q (q (w 0x11140f68a1f0b4e 0x16f60638a150dba 0x31c6b184c11ea1 0x16f42d38e368bb3) (w 0x111450a81ed143e 0x17640638d630192 0x20c406d88e68b7b 0x1c0c28b84630982)) (q (w 0x3d8c2de495f89d6 0x31c6b1804112be 0x184c24d86a28b7b 0x3934228814b083e) (w 0x20c40288ad3043e 0x9f449d80db161e 0x239c4e4825504ea 0xd3c1a6820d1366)))) (q (q (q (w 0x17644af82fb0686 0x31c4c08d630082 0x9d60208e490b7a 0x9f6297855319b9) (w 0x242c06e85a91061 0xc241c589b305c2 0x16f606483031522 0x88c28b804d0495)) (q (w 0x1766381860f08c6 0xf42de85211ea1 0x21fc3cc89fb03da 0x1b744c08c890e16) (w 0x13ac28080c7142a 0x154c79a40c784ea 0x31c54f8a2e8b7b 0x387c13e40c784ea))) (q (q (w 0x13f401e85290a2a 0x1b9c5bb84eb0a02 0x266a063c275018e 0xd241a188e7182a) (w 0x30240ea8c2284fb 0x266c70f834d1392 0x1c1c2758c15023e 0x311a373c27d1366)) (q (w 0x27244cd81fd0a52 0x1b9c4738351069e 0x31c13e89b30e0e 0x31e4b2898104ea) (w 0xc0a13ac5ab1341 0x359213ec0cf0716 0x3ebc504452989de 0x6dc0ac40c7818e))))) (q (q (q (q (w 0x60c1d6818882b3 0xe140d984128307 0x1b9e2ba8e2c875b 0x1e644468e6b0615) (w 0x1b8c6ee8841107e 0x8b4798430b8c56 0x39448548418492 0x257e2a784fe911b)) (q (w 0xdf44858e53145d 0x394699496586fe 0x9ac1348302960f 0xf405c843e961f) (w 0x6c40678b5a807b 0x1d32611c2e3067e 0x29943248e31096e 0x1fd401580cd0086))) (q (q (w 0x39745ad8e2b0a86 0xcfc58d8d4d081a 0x308c37a870f05c6 0x19261c286e30786) (w 0x2c6e1e0833f14b9 0x53427f80351939 0x72c2ab8b071b7e 0x311e3b98d129847)) (q (w 0x14bc25d849d19c5 0x32762258e388977 0x2a6266ec54719c5 0x156c03e4d338dae) (w 0xaac04d407d88f6 0x358e0e98d8e8557 0xff2593c3c9164d 0x299c5cf4d6586b6)))) (q (q (q (w 0x1d8a716c70f146e 0x1944b34bc19782 0x38e60728c229c6f 0x21aa724c1d31e15) (w 0x2612729c11d0226 0x48c5ba4e5d8382 0x3d2735cb8d0252 0xb7c6a44e8f801e)) (q (w 0x327c79a8ce29d27 0x338a756c94f17da 0x167a75ac4d909ba 0x152e5f68be10a96) (w 0x3ad25f0c57f037a 0x3afe2cf85a50aea 0x337230ec7070c39 0x337675f8bed0b7a))) (q (q (w 0x18b462182691bb9 0x118c127462d8dba 0x38d671a85a29d7f 0x32ce0e48cb31e75) (w 0x259a761c6671451 0x14ec3924ed185a6 0x337276ac3690db2 0x6bc46a4cdd95d2)) (q (w 0x3c2e7eb898c9def 0x23c477b891317c2 0x1c2c43f87fd075a 0x262a789c6db0dd2) (w 0x3c9e4668f178a42 0x26342be854b0396 0x15f4338454b9fae 0x1bac3768991131a)))))) (q (q (q (q (q (w 0x324c36d8935127e 0x59279ac8f10366 0x444395836b0a6e 0xfc1798d7d07d6) (w 0x1c8479a8c7d1eca 0x311451a4165926a 0x45c11c8a7286d7 0x342a395c9351dd6)) (q (w 0x31941b5898d0ace 0x31f439589130792 0x266c3748f1315de 0xebc64981b302ca) (w 0x1b6c39382af11e2 0xb2c49a8e87130a 0x8e4556814882cb 0x3d94383811f053a))) (q (q (w 0x266c5f08f1318fa 0x5b47eb854b131a 0xabc49a896702ca 0x338a0b2ced1130a) (w 0x14d436c423993ae 0x2e605a80b90a2a 0x14c40af80bf0db1 0x13ac05c84ff0a02)) (q (w 0xeaa05cc5ab0e06 0x18f450740bf8e06 0x338c14ecf8f02bf 0x3dec43580b9017e) (w 0x16ac4b389971bbe 0x24d44c58fcf0c0e 0x3b2a1d5cca90be6 0x1b9c4a084ff1bc6)))) (q (q (q (w 0x13ac5e382390a8e 0x4405c43af8e06 0x118c72985168173 0x14d6381886b01ea) (w 0x119a2a5cc4d14c1 0x108a395cd7f1602 0x275e2e386a1047a 0x31f4507cae9028d)) (q (w 0x2d344458af10e16 0x275c3148a6f0db6 0x21ac06d84ff0a7e 0xeac22f8dfb0972) (w 0xebc4c886eb0b5e 0x112c2a5899b0cfa 0x1b1c685896709d6 0x117e2278e530a26))) (q (q (w 0xb5434a81651155 0x16bc53785c3048e 0x1b6c4cc41658cfa 0xd7c48987430476) (w 0x13ec556853d02c2 0x3a1c4c2814918fa 0x58649a82af05a6 0x2ab445583851df9)) (q (w 0x1540b08ce7014e 0x144c27580651c2e 0x266c4cc8e950ace 0x38c42b38dab0756) (w 0x3e3c49a831d0786 0x299443f87fd0e4e 0xeac36d870b10ea 0x266c1d789910dd6))))) (q (q (q (q (w 0x112c2278e530a96 0x332a0b0c96709d6 0x24ec54e822d033a 0x67627587071a16) (w 0x260c0b089e11331 0x113c4b38e53033a 0x31647264161875e 0x28dc489435f9b56)) (q (w 0x29941af85670b12 0x266436d870b10ea 0x5844c282d302c6 0x264437583ab126a) (w 0x13ac225854b1336 0x394c0ce89831f1e 0x5861d7844f12ce 0x2614169857506bd))) (q (q (w 0x24d40ce816118fa 0x113c7298967075e 0x1940b241619f1e 0x5842ba8dab18b2) (w 0x394c1d589351f1e 0x117a0b0c967089e 0xaaa0b0c1610af6 0x1c1c6d241638992)) (q (w 0x22ec02d846482cb 0x1b6c649893680b7 0x144c6308e52833b 0x1474466898d0dca) (w 0x338c25c898b0a42 0x165c24e84bb0a8e 0x12e45268a3e8557 0xf0c6ac435f897a)))) (q (q (q (w 0x32b40e98d3888bf 0x12ee2078c7d1eca 0x3c9a264c2b91ded 0x3be227dcc5d1caa) (w 0x152e32b889314ca 0x1c2c0cb86ad1c65 0x114c1e1854b10ea 0x594289898318fa)) (q (w 0x266c3c586571ca6 0x15d47078879016e 0x173c33e84ed0902 0x13ec62e86eb0bf6) (w 0x13b41558de309fe 0x1b6c3748b1c816f 0x26142f9893689f7 0xdb47d3869d11e2))) (q (q (w 0x302c155855d193e 0x1d4438686551e1a 0x1ba449a83d10e9e 0x8ea2c4c9990c76) (w 0x17cc30882af081e 0x157434e86a311e2 0x1c3432a8f0d0556 0x26141e48c730ea2)) (q (w 0x18ec2c48983053e 0x70c75645899332 0x35ea2e1c99918ba 0x114c2ea4695808a) (w 0x139435f85110d3b 0x1b1e529845e8d7f 0x341a023c0470429 0x21e6334858d0dfe))))))) (q (q (q (q (q (w 0x8ca05fc60b017d 0x47c19c873d1c3a 0xdb4499840f18fa 0x19043a28a711aba) (w 0x244c4c28ce3034e 0x222464f894f1d5a 0x262c30289f50b86 0x1c9c6518c5d131e)) (q (w 0x3ad42cd45c38cfa 0x317464f857d15fa 0x170e2e1899b0eda 0x167a040c27f0101) (w 0x3c2a155c5a30556 0x2ba245dc0651b72 0x2ff245dc8bb07fe 0x118c6f3493b8dfe))) (q (q (w 0xbd40928338931f 0x1dfc02949d78e0e 0x674507405385ae 0x13fc4cc855711e2) (w 0xb5e43580db18a2 0x244a507c0e918bd 0x21ac16b80db15ae 0x260c1d584eb141e)) (q (w 0x283c72942d79a16 0x2d1a16bc4eb05ae 0x36c6a44a4d81d2 0x338c2a98a4d10d6) (w 0xb5c2bd85750472 0x23c211cce3709d6 0x14b40ab42d7833a 0x1e3c0418199032a)))) (q (q (q (w 0x2bcc1c187cd0f5e 0x358c45581af1106 0xba417582d702da 0x21fc3f587b50652) (w 0x31f41e08b810e16 0x1bbc0118993130e 0x5320abc6db1306 0xeac0ab80e915d2)) (q (w 0x394c08f81191226 0x26620abc23901ee 0x55e729815717b6 0x3e3a0ccc4eb187e) (w 0x13ac64f84fd0aea 0xbae36d89991946 0x5864b3861102c1 0x1ba41d585d509a6))) (q (q (w 0x328c1d789910d5a 0x26647868ca28a5b 0x2b2448947af8db6 0x1d344c283b707a2) (w 0x1ebc4cb84d3032e 0x224c42488751132 0x260c22980550a5a 0x1c6c1758d0b0a26)) (q (w 0x13f406d8f8f10d6 0x13ac64f8de309fe 0x6644cd86e902ae 0x264436d89990d56) (w 0x3972175cca3075e 0x244c0d1887d032e 0x22643a683b707a2 0x114c26285d51092))))) (w 0x265c269857b0a26 0x296c9910dd2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,284377893859581741964303672503540174671538277199265798),(4,9408924951217087725728),(5,548888),(6,28317910084321058956377862563986749229162681122820),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(23,792726454290980997),(27,544755279439118145865691381904),(28,6494015113553259962501),(30,7342610376390283010182),(31,9408663730893022838934),(34,108203214755541699262603271),(35,32039153918684608174850087),(36,130868802688602808906743815),(41,1085498367919267985),(45,9408924972111030304974),(49,36391186522030295863961056291794813060),(57,3166850113202627106908418604445470220431294481),(58,8560329707621518287023),(62,61963351925008394980835461),(63,609138438938101360918879723692),(64,918838238302544004),(67,389300641935232441916208542080267184160785),(68,370272078236985594391291418254612587675654),(70,1153042464779018393),(72,1491011),(74,932332544510337159),(76,108203399286036679835312166),(80,68916446482411162749247630),(83,8892123361184792559752),(89,130869245478019521155612691),(91,626463856278576052919111000116),(92,8523427206779433664659),(94,7896026205551691227270),(95,1085494519158989007),(97,100067639189659),(98,218259904036963),(99,17047003262),(118,1139510222869733529),(127,945894393560867997995703713830),(129,1900382778440220122319243805644870331383765364067153362948),(132,4828271966373406593117130012688183737151037486),(167,96718751334932021088870425),(168,8892362075606959333524),(169,389300641935207681905832873525591345864708),(170,2150128559605231334346751075393563),(171,968372886200049716),(172,8191345248066774179987),(174,66499000599473590939918484),(175,1085494519158907076),(176,72846230208949400611528756),(177,131402243891334),(178,999917328870596761),(180,10939588632),(181,1153060606586618016),(185,708130115659372115451963482134),(187,3837341632337058996253),(188,224307217989731),(189,628947897750361596845895303334),(190,140754468716763),(191,96716463925156082222342169),(193,5111711971772587458231506138464396),(195,115457101795695841719476255),(200,703178657696796512912113115156),(201,1153054010657857696),(203,115466288296759797763022903),(204,1148536114560311348),(206,445705566861856298027951841309),(207,67103020836979225140650134),(208,118780872779649556926545964),(210,119687567144360528807575596),(218,96718234826097957221376017),(220,38387674885799675508809753),(223,2072663),(237,216060880781411),(238,138554573168781),(239,140203907580111),(240,1612349146651205670),(241,140754468610253),(244,1335409),(245,118210788843673),(249,1315079681447600132),(250,1315106069726666756),(260,108203214755541699262930991),(261,8412530547011920011396),(262,1026919682631049348),(266,32038674285319895036256262),(267,21104030036378428360342026496738844697),(274,855784546259615879),(277,91819959591047),(278,1108003719927357575),(279,106113409425558),(280,1035927981531652230),(281,126457663250599),(283,1108013067185864867),(284,968372886199935028),(285,314471832664470946167356907549),(295,118210789040263),(296,51177630844841242232007918813289005062),(297,1806001728584532012),(300,13577312602189103489072),(301,12886237208),(302,33853833920188962826453008),(303,77380661420849020725223623),(304,126457864577158),(305,1022574140041488767624826994738),(306,102266259734690),(314,8560329707622524969126),(316,633901773527709959895014408364),(318,93091900048575592447320089),(321,8744747577974843482260),(325,886458763716739079472035536943),(328,93696104703966975552249871),(330,114853413662641073013882917),(332,128452426897000134244352014),(334,8892371100950639263949),(335,16980123831),(336,77379812613877415105822880),(339,1033125767164584837124),(341,1153043562478436404),(344,2576138394884560044429112944885777),(349,32038895664264827462058000),(350,752701396206757848011262664733),(354,1085473625552068770),(359,1062975421308903557),(360,114852565098911131977130029),(363,445705566861856298027952013343),(364,968354193227153521),(365,14020097521899197530172),(367,6641530511650326749316),(373,7933027792184660631604),(380,1387190602537803812),(385,11363464596172608667668),(389,309519165776233357734404456468),(390,92369245610036),(402,11437260579666835849238),(403,70124191552762044587573382),(406,348491185552425198702022601028300457607318),(407,7748506937589557275769059312255070),(409,104465886920854),(413,1107989974220185750),(428,130870721258093759498174490),(430,7181353014),(431,9445881505704490705103),(435,869282149525799060),(436,1108009767241474203),(437,2576175540340363448195508410384416),(456,869298643609600157),(458,851279847053607069),(459,1139514621721690274),(463,3121511),(464,77380144848943670346965168),(466,309520072839492420532810653728),(468,16980025501),(469,118209580441652),(470,96718677547953526690521105),(471,1040457422433845300),(474,287228385649131817761157406740),(492,869299742987010207),(493,1148524020670759074),(497,869282149525799048),(500,860288145685758111),(502,9408947493956987871391),(506,633902378027486230457500319903),(507,864796144030818462),(508,14020088509751603241019),(519,1376313),(529,118207768846472),(530,8781690632659889864870),(531,132505916678289),(537,1031423831812808851),(538,4353940567533753491512),(539,13208440776058102145091),(542,887298196832829572),(543,896305396087570564),(544,950348591616016516),(545,124804368744580),(547,107599010100150317097787465),(548,1459208065542299652),(552,125358017388676),(555,17114521750),(557,12027664488512367419398),(559,14093884496544365289527),(560,8486430124843791212694),(562,117661570228358),(563,126457663250566),(564,126458200121478),(565,684591678346534936),(570,15053020595190753755202),(572,923326993851793540),(574,111225344855152482161532945),(575,932334193106534532),(577,127008492937366),(578,986377388634980484),(579,8449424029661579591814),(580,14832746659),(582,37783433336941040001228877),(583,933444573054567718107344601165),(586,120957017727109),(588,126035128835749417312296977),(592,1153060606586691772),(596,14094467229),(598,59155351767262780600931854200850915426),(599,6752310062980900307046),(600,74356059200793093166407842),(605,6641480961053537280052),(608,17046683673),(612,314471832996687984827935481873),(617,8855473082259450224692),(628,1801489334743490578),(635,1153043564357755033),(637,4686036001856426573880),(645,86869942198359),(646,532377692803843070443608113206),(647,968374535937269896),(649,122060220711062),(652,38388006967746293205008432),(660,13154820243),(662,21925089438338607772327146023785408969693953712180),(666,4685768996135675641728054066184244),(668,626470203840244957347201654932),(677,1022576860198437436877838008382),(680,9335047910074916995096),(690,77380587539281739475484824),(708,519993996839686834904362512482029021855775),(709,140202430685341),(712,1035947775090065607),(720,9445732885816738578577),(724,968374537145360519),(726,15436906723),(729,8376944686985294753913264056713253),(731,10939998260),(734,140753663271072),(736,74357719601440902302318798),(737,76473450448202800123027508),(748,72846303995932842007011463),(750,129757943210147),(752,1040432131183132807),(757,1071984270166769830),(759,13208440776058035019846),(766,9445881521099197178046),(769,111225787599526599590420497),(779,125908846616709),(782,122060220588191),(784,93091014645394101443600404),(785,9445602261084029599901),(786,1148524020133937302),(787,76473819180408546650243222),(790,111234310058345647269781549),(795,13429734148748914294828),(796,13429788193594314162220),(801,9445872508950931841197),(804,314474552821352054828417941533),(806,1135039063399366860),(807,1715936336999678008),(808,1135039063399170220),(809,1135037413527748780),(816,13503521126143398363182),(821,125906229543045),(822,77380144848943670346776751),(824,9408924972110560174242),(826,1153061706232504495),(827,633902378470275652120437309614),(828,1144046262788145326),(829,1144045712428351662),(838,4686036005155766779960),(842,59489240650537402473407177567846678535),(844,851262250169065525),(845,74357498236005667501957255),(846,108206203191135883687157858),(852,11437508280944943357974),(855,981897982155882520),(857,37782916828106974120345656),(863,7261711771709942038917216782311507),(865,130568490055422470280331314),(867,63476924660179302297729896441815949334),(882,135254830145734),(883,135254628819094),(905,1022576255735541137062188507191),(907,14093884494344268242975),(914,1144052860663316666),(916,940942028867007175288410374204),(917,77078097834466849771413710),(918,65894205729361934612340823),(921,1711436585126035516),(924,15301640279),(926,77380587570808036982833302),(927,87971199082632),(933,7748786679091443709134187568717902),(936,1720444884026638398),(937,11437553318590417379350),(939,15053034108739421585474),(947,1153061708313116862),(948,7896021713497137275014),(952,62642445476904501575201048702302568477),(961,80273342496855),(962,93696436745360301518741529),(963,1769950938648330244),(964,1787965337157812228),(965,9335020874183434502290),(966,1751958533056086060),(967,1823994134176776196),(968,3318039),(969,1842008532686258180),(970,99516138307731),(971,1032479775975929095683020595220),(972,3547445),(973,21103746043025966491407435462085197854),(974,1769972931565568044),(975,3318031),(976,3547409),(977,14352044320389790793794),(978,1040432130579177619),(979,3318037),(980,9076667379610442629270),(981,609136625549358428175966994583),(982,3547417),(983,9224457525323331706932),(984,3547421),(985,114855037223830736656498795),(986,3547423),(988,3252517),(990,3186983),(992,1085473625350676639),(993,30830043577577798159613956),(994,14499618272979467206722),(995,14942340130748496445506),(996,1783483730447679532),(997,1787978535861379090),(998,1819512527466643500),(999,1842030525603495980),(1000,15302303891),(1001,314473646274736963223181254703),(1002,14093884494345341984823),(1003,3350833),(1005,51180267763613152794333976917988253716),(1006,3121461),(1008,14020088513050473963580),(1009,1108003719926767639),(1011,3137847),(1012,93091568025198314727579668),(1013,3547447),(1015,93694961046367352297766943),(1017,1148518522441482390),(1021,9076834030386962129033),(1022,3547457),(1023,3252551),(1024,9408969986663605567636),(1025,3318085),(1028,12728730841903350251586),(1029,3318087),(1030,126035018231867610875183154),(1031,3285353),(1032,14610298737421724516418),(1033,968382783818088601),(1034,11437553313092724842521),(1035,92368775725188),(1037,1026900988382969956),(1038,80273342496881),(1040,864771401797632064),(1043,262472003637517751443241058334),(1045,1580821747216007212),(1046,1134987379439861884),(1048,1143994578694602878),(1049,1080944183911415920),(1050,963850593599782998),(1051,819735405523927094),(1053,3416421),(1054,3449189),(1055,3481957),(1056,4990047236197707014387438311473288),(1057,2535603293493525574025291447631910),(1059,3449191),(1060,3481959),(1061,93696104744499372399779865),(1064,1108003719927685255),(1067,77380144655274039942840479),(1068,2271899778577775274351287710793772),(1071,684627416702812184),(1075,14093884491595489198127),(1076,3481969),(1077,810728206269186100),(1078,124826092412252981700476978),(1079,657604719426961424),(1080,80273342496840),(1081,1040435979809554582),(1084,1148557009375387855),(1085,118209782243481),(1088,38388006967746293204910118),(1089,11806208971939372064785),(1091,125908846542981),(1092,139102650900633),(1094,1143998427991883804),(1096,14130714927699797540944),(1097,3383655),(1101,14094147732),(1106,9408974517204690960591),(1107,1148557009374953620),(1111,14094147737),(1112,468407350286786580),(1117,7121253953303814922292),(1123,1148557009308385490),(1129,8117382633035467374724),(1130,314471832664470946167356915743),(1136,9408695262138332397718),(1141,115463853326510728799461423),(1142,7084373967159050666048),(1147,126457663250575),(1148,940903648091924295048869347388),(1154,596741507091378993577442312208),(1158,100065759141941),(1159,421975559530353785920175964640258478718998),(1164,2576153253187345991005736632836125),(1165,711649014467035166),(1170,139102583783488),(1171,105565330546713),(1175,35667148894162008299274269),(1177,314471832664470948366917042207),(1179,35062685984358542472372253),(1181,77077913330993465621053602),(1183,292188911957334103418732937248),(1184,1108005919286509703),(1185,1134992872366907445),(1186,119860593524808),(1188,314470019275912684102266372134),(1190,626473226597592412882832957588),(1191,140754468692183),(1192,1148557009711120606),(1194,9224480048822248685746),(1195,140202162446489),(1196,88520953937948),(1197,139652338999382),(1199,120410617389204),(1201,1148539965535690905),(1202,76774537867159927188332597),(1206,13208949690512576405571),(1207,7268841412844082880644),(1210,15302197353),(1212,1153039715999678609),(1213,135252682399907),(1220,9445881521097921798327),(1223,1040449725516660871),(1226,14362001433),(1231,111225344864159680946511889),(1232,8560329705973257527462),(1238,1022575349041176426090307477557),(1243,16980517024),(1249,9445881521099398504638),(1254,4686035992508094652447),(1256,623994626029937016361509421204),(1257,1135039063399170237),(1258,9445818464106941554893),(1259,118209782268051),(1260,14362542166),(1261,76472601740335127733665878),(1262,1153061709319733421),(1263,138003139313814),(1264,139104396026025),(1265,1153060608935755924),(1266,108312164221061),(1267,76775644847480476873769104),(1268,5172633491494854327295388845072537),(1269,2576175538829464527169595507990557),(1274,1157564204535644212),(1281,77380587593330983257620649),(1287,115458989695109),(1288,16107995241),(1292,11437373172956122243091),(1296,1153035867172413600),(1298,9076622342513382047892),(1300,633901471333153050184327233708),(1304,96716463916146683877253149),(1305,103366241026201),(1306,14093884498194169839678),(1307,14093884498192558907423),(1308,5903647235698736742416),(1309,314474552120375780576875241489),(1310,108313439240333),(1311,1148536116574019782),(1312,59489240650537402473281076778280206358),(1313,3383607),(1314,3416445),(1315,419247151880939454853340902423288399151110),(1316,1071984270166614182),(1317,14093884498193834369086),(1319,1026919682966593668),(1320,120960708944025),(1322,7748648029807043665453314189025305),(1323,16846127252),(1324,1153060608667254932),(1325,11437512784544503603222),(1326,93694961032856553415680031),(1327,6715326495144419672197),(1329,140202162249881),(1330,3383679),(1331,3137917),(1332,314474553190408551085338230815),(1333,689133764974657566),(1334,762606125262424593148619759641),(1337,87421443293320),(1338,108203214782563847118823494),(1339,1724943536254419000),(1340,40878446674046132131719805835955888275),(1341,120960373399705),(1342,75867068865325044331724948),(1343,96718234826099057001496593),(1344,1148557009375428796),(1345,1031424932129702021),(1346,869298644079460514),(1347,689133215487098910),(1348,2548021),(1349,118211459932317),(1350,1148518521434792086),(1351,1148518522240098454),(1352,1387138925356941332),(1353,7932987261437885997188),(1354,7932969247040450322582),(1355,14093884498194169970782),(1356,1108003719927292057),(1357,14093884498194169970750),(1358,1035946124077375622),(1359,16980304068),(1360,14093884496543291547703),(1361,3137857),(1362,11363757329598631878681),(1363,1107994922022486151),(1364,2629943),(1365,99517749108884),(1366,84122639171612),(1367,869296994543542434),(1368,12148088979),(1369,11806776492014082392096),(1370,3434484921033274554085603151252732843571429382),(1371,9371806280889343991966),(1372,8560113501852780404871),(1373,819739254820618292),(1374,1139543212245614780),(1375,262470492037476332793191841836),(1376,9371914347487110922366),(1377,12617949331),(1378,21104029996757999467943174895263260718),(1379,9445872513898734166197),(1381,8855513638300898812078),(1382,3088693),(1383,14765711508),(1384,1153060608935755985),(1385,855784545856987271),(1386,1107989974219931795),(1387,87421443293332),(1388,7084410015749225414812),(1389,5866771764703707332743),(1390,16979828883),(1391,105015844151461),(1392,3416373),(1393,1080989265095893016),(1394,1148522920622260386),(1395,9076816000597370257555),(1396,810736453880905780),(1397,963858841211682880),(1398,1139548159645024417),(1400,3449209),(1401,292188911957334104518513066016),(1402,896315842521899142),(1403,2393611569476002937898222418657297),(1404,707149264204234888),(1405,1031444175529820232),(1406,140204712902875),(1407,116010759012502),(1408,1108007568822427783),(1409,1153060607727632589),(1410,93091014645394101443641389),(1411,13154623641),(1412,17114833084),(1413,5192925804921273132636621099106478),(1414,38388006967746293205024816),(1415,11363446580124563382292),(1416,14094442994028134785086),(1417,9445818439365110866080),(1418,968374537145335958),(1419,118208439959606),(1420,13758783636),(1421,11437373174605322559519),(1423,11400650854583918886972),(1424,14020520860264573075516),(1425,7896030706402270937174),(1426,93696436785893249061896230),(1427,2576175539735826751410799204630559),(1428,720662262310830213),(1429,9076816018191502762162),(1430,13540387581146570522690),(1431,2271904730338006202848682145497134),(1432,9445881522749001547998),(1433,815239503753126021),(1434,14020592917858611003484),(1435,8892199938873548357792),(1436,93091568025198314727579684),(1437,107598936367221066481573924),(1438,1031424932129874068),(1439,1044961019779252357),(1440,93696104730989123407880230),(1441,93696104744503220824875046),(1442,11437553318590417379366),(1444,77380144655277889642840224),(1445,106113676853272),(1446,1711437685778645084),(1447,9335160511064878760114),(1448,14020097521899197399100),(1449,1085473625350619293),(1450,968373436022988947),(1451,8855464076159572877366),(1452,122060220711091),(1453,2352920464969264934159934936055828),(1454,633898146676441616215547707565),(1455,9445818464106941382829),(1456,106113140949128),(1457,1148555905367113890),(1458,2535603292888877994092713793224736),(1459,63478344906699133715551532805798723639),(1460,9445602257235940229279),(1461,1080989263283986504),(1462,9076816018191838306482),(1463,114852565098911131373248581),(1464,11437553330685045284895),(1465,103366375415972),(1466,74357129229031411410845828),(1467,17047142519),(1468,14362787959),(1469,127004800778294),(1470,63145550647122476797166260155119796292),(1471,1139516821281816738),(1473,869299192425062449),(1474,1720444882952634419),(1475,77380587633869427754893472),(1476,14093623317),(1477,1044961022799282309),(1478,8523395679379461947524),(1479,8117414157133750182035),(1480,62870636653085369849487502),(1481,1126035161940942995),(1482,100615985537171),(1483,93091826531819124884414484),(1484,84122572750881),(1485,93696104744499372399837215),(1486,2352920464969264934159934936088608),(1487,14020088513050473963612),(1488,135254830145686),(1489,14020088513050473570349),(1490,7084252354570109820981),(1491,76169411045732989051043988),(1492,277331515939669825596911108140),(1493,815239503753060485),(1494,990910129414660256),(1495,14430011540),(1496,14093884498192089227295),(1497,9445818464106941358256),(1498,6678523079537558298685),(1499,14093884496544566927454),(1500,11843381719552337100862),(1501,671093523109830709),(1502,63145550647122476797166260155119534116),(1503,1144019871287582878),(1504,42540468498610616544782824195403022480),(1505,122060219670551),(1506,13171538285660035973180),(1507,127008023134415),(1508,14093884494345342033979),(1509,118210789040275),(1510,76775866208404963610247316),(1511,1144046262788087982),(1512,314470321470415540720478142508),(1513,107603142224867673034735684),(1514,8781695141208258961583),(1515,9408663734191759048854),(1516,140752254001312),(1517,16980304005),(1518,121509860581509),(1519,14093884498192089145375),(1521,77378373745326065200660625),(1522,886403456061535570322036416582),(1523,869296994543485073),(1524,1153039716066787487),(1525,2150170653798176453410861072367660),(1526,1153054010188095648),(1527,1153041915559805085),(1528,14020520895449146540148),(1529,13577312602188096593959),(1530,87971199107205),(1531,77380513828852892863684768),(1532,1026940575902449812),(1533,1040435979809603759),(1535,140754468946108),(1536,1044962119425319062),(1537,1026940575633998021),(1538,6420241645857945133211),(1539,6494033129601170997381),(1540,13825777797),(1542,9076843046387410083975),(1543,115461875736729),(1544,124806717800596),(1545,1071983719337214115),(1546,118210654806169),(1547,824246703410585736),(1548,8892371100950437871782),(1549,1153027618216861757),(1550,815249400767201437),(1551,9076834030390988685449),(1552,9445602264932655841437),(1553,89070979195028),(1554,9371810785588952809630),(1555,314474553190408551085539557407),(1556,9298023808193663434908),(1557,1753256),(1558,37363872916020383205422857533858124810202204454941),(1559,1108016912255041711),(1560,1107986125795221654),(1561,7748560361895811629207),(1562,9445818464105330507885),(1563,108203214782563847118823462),(1564,1040435979809628310),(1565,77380587633858430155210914),(1566,633902378470253115977607078050),(1567,140202162667670),(1568,100615380787239),(1569,13577375657532561612848),(1571,9408924972660920287408),(1572,1801492083522560018),(1573,96716463925153882997776413),(1575,119860794368133),(1576,16980263060),(1577,140752253083681),(1578,76775645023141754001875113),(1579,1135011022027219100),(1580,122060220457095),(1581,9445881518900173586611),(1585,70126147164342885991891080),(1587,9297978754048064987190),(1588,58337533764408135539343493),(1589,9298194926832661831741),(1590,1134992872836702269),(1591,14093884498192089202719),(1592,14093884496544566927422),(1593,1720444884831944766),(1594,9297875169613139968124),(1595,38385793119740276307787798),(1596,122060220211335),(1597,92369245610118),(1598,100067638255673),(1599,77380661380311127124476073),(1600,1144014365272825887),(1601,38388006927208945669283871),(1602,824258248953725061),(1603,1080989267109158966),(1604,139653278580841),(1605,125354929627166),(1606,15301746793),(1607,125356540239926),(1608,1135039062794535017),(1609,810733703222796349),(1610,127008022716563),(1611,16913301621),(1612,1153054010657964239),(1613,2576128491667288936085707345477676),(1614,15369609364),(1615,1139532215585505332),(1616,819741998432395327),(1617,15302295669),(1618,1085495066498506915),(1619,14647012062339038109700),(1621,138553766936681),(1623,855784545857036423),(1624,9408924972111030050985),(1625,77380661164105355031191705),(1626,14020088505352482988085),(1627,28317776302989068642133190450579977017154502541316),(1628,103366241173637),(1629,126035128867289459990429732),(1630,1148536116439687328),(1631,115457101755155197461012511),(1632,1135026966690889852),(1633,12148039708),(1634,96718677547956825762471984),(1635,106113676853276),(1636,93696104730989123407650835),(1637,8560113505701406646407),(1638,1139543212379906212),(1639,135802303979684),(1640,14429888669),(1641,14020088509751603486811),(1642,120960373399685),(1643,981897982156210240),(1644,9335133483415370596380),(1645,92919404109959),(1646,77380144754352681384411188),(1647,886403455877045606638934573126),(1648,17614360195764928077432756408097587204),(1650,1747451633954234372),(1651,14698602644),(1652,767558489956262898957153460249),(1653,107599010140684363347304516),(1654,1711506404651393084),(1655,14020097521898996146236),(1656,15302434957),(1657,68916889231285583149793437),(1658,14020088509750529458235),(1659,14020088509750529450013),(1660,9408965508355497582782),(1661,1144046262788145329),(1662,14093884496544902029359),(1663,1139543212446818480),(1664,684627416702812233),(1665,14765162643),(1666,103366375415956),(1668,13134604256868827963428),(1669,122060220588185),(1670,14020088509750529499195),(1671,108203214755541699464142895),(1672,1153054010657415313),(1673,77380661380308928101482672),(1674,107598678076773038438522948),(1675,1139516820879220900),(1676,107598678058756989990314020),(1677,59489565169092874325779411905010057288),(1678,120960709066900),(1679,96718751605150747711701024),(1680,108312969494662),(1681,96718677547955176494858271),(1682,8781695141205171814550),(1683,76775645023141753464930473),(1684,963859940253941892),(1685,117653516066873),(1686,74356870862035935812698271),(1687,118207567093831),(1688,1108007568553697430),(1689,1108003717846917273),(1690,13134604256868827963460),(1691,14093884494345342009403),(1693,277332120402588641210264829996),(1694,8892375605650314944687),(1695,981902380337037398),(1696,38387896242220013063675951),(1697,124826276740054089982205983),(1698,106115154485405),(1699,5172583966336758566152717747765382),(1700,125358419640452),(1701,122060220588179),(1702,2576175539735826751410799204818976),(1703,32947139713126520039424028),(1704,609133602644441514852582883474),(1705,77380661164111952570761376),(1706,1085493419445690537),(1707,633902378211985201893505482950),(1709,1153043564424962208),(1711,17047535735),(1712,80273342496793),(1714,9371806280889344049310),(1715,633902378359595187678180262094),(1716,17046896766),(1717,66498484090639526938181777),(1718,1153061709319905485),(1719,69519950026403262925840521),(1720,4686036006804967112760),(1721,1153042464846127257),(1722,130307430326404),(1723,1573027),(1724,93695551342177711003418671),(1728,14020088513050138124341),(1729,38388006967746290789105719),(1730,119860593524904),(1731,103366241173657),(1732,122406174444905658178387972),(1733,515044718533180521813973803150),(1734,83572682702980),(1735,87971198992517),(1736,87971199090711),(1737,100616052613267),(1738,140754468831420),(1739,29233467219286267020100236437038176639956897906694),(1740,140752388317344),(1741,140752186957984),(1742,1139548160853377244),(1743,16980148372),(1744,14362673225),(1745,9445872513900143747292),(1747,8191322730618124664967),(1748,32039965719552235623956508),(1749,67103316016394208050987140),(1750,1108011966868938886),(1751,9076834030390988685446),(1752,14093884491596093440062),(1753,208277402032236240176464742830191432581152),(1754,115461713688884800104677438),(1755,14905446628856040955950),(1756,968361891083649159),(1757,15436415081),(1758,14020088509751603191861),(1759,87971199090823),(1760,756690507694350397),(1761,131956831748201),(1762,8892375604550803300525),(1763,16107503721),(1764,1085497268072390820),(1765,14093884498192559169598),(1766,135254360244374),(1767,12148039828),(1768,14765711556),(1769,933445177517486532621052477519),(1770,16980304020),(1771,1376408),(1772,37783101295547711215861816),(1773,864795044384989340),(1774,107598678099293235598630948),(1776,9224480049372071608498),(1777,14765670533),(1778,887312492832915590),(1780,1873562323957645368),(1781,93697322468302865973043250),(1782,34897433063229171904128354538608574977789959569464),(1783,120960373203077),(1784,292188912105083718936683905080),(1785,1400684363083743288),(1786,65894242622850078675615876),(1787,9335137990867785326737),(1788,2393485283571957786742675004956694),(1789,999917328669024391),(1790,1031427680908943508),(1791,9445881521099398504670),(1792,633901773933556344464017268898),(1793,1040435979809603750),(1794,1153060609606557853),(1795,14094316844858378477599),(1796,1153061708312993982),(1797,1153061708514320574),(1798,118211392774279),(1799,139102919516314),(1800,9445602263833949544608),(1801,107598678058758090038738980),(1802,1139548160517439645),(1803,138003609215111),(1804,74357424408490929508958342),(1805,2535593373953062369972965936988182),(1806,1040432131183288470),(1807,1108003719927685270),(1808,93696104730988573517668377),(1809,14094540948),(1810,1085460429197680780),(1811,7895967656007152246870),(1812,140203907080349),(1813,2393485284176568275008928950255638),(1814,314474553079768622890031177759),(1815,108207678930658481849253958),(1816,14093884498192558989367),(1818,9445881505703953678496),(1820,10872922265),(1821,1108007568553951367),(1822,309517049787010571166800003101),(1823,84122706968709),(1824,74357461301979076927676551),(1825,869299743725289634),(1826,14765301893),(1827,1139543212782297220),(1828,1153054010523197585),(1829,93091900089111838659616788),(1831,762606125446892033885715275796),(1832,7932955736241568268438),(1834,139102650605721),(1835,8892375604550803497156),(1836,16980303893),(1837,990907379897245829),(1839,633902075796053850299794063534),(1840,16980263108),(1841,140204713017564),(1842,17114833132),(1843,7896134314484615553175),(1844,99517749035161),(1845,74357461301979073706451076),(1846,2150158270771006118243477641109550),(1847,9076870068535266394247),(1848,14093884498193834369118),(1849,7261830582517546880698291272990726),(1850,1040457421293019305),(1851,761196308224704657),(1852,16108011625),(1853,1071983720276615337),(1854,100065759207481),(1855,107599010140684363212816420),(1856,792726454291046533),(1857,999917328065290393),(1858,126035128795205474451865645),(1859,1085469776657326242),(1860,138003474841748),(1861,87421443276936),(1862,1031424932129742981),(1863,6641530511650192507015),(1864,88520954216476),(1865,68916520161278526005371012),(1866,4686036001856560807992),(1867,117661570228361),(1868,1040432131384615062),(1869,2535593389368416137097924655177757),(1870,1035953268822188056),(1871,100617462030469),(1872,7932924198398115102855),(1873,100617461989529),(1874,9076766458802244731033),(1875,139102650802329),(1876,96718751334932021088878623),(1877,116010624778388),(1879,32040297616812779986280454),(1880,1324114369768120326),(1881,1153047963343839392),(1882,1085487370990944308),(1883,11474446838078146199614),(1884,14094316844858177626215),(1885,1153027620231053465),(1886,4259615217133407037068699517697311712884391967),(1887,127008022913159),(1888,1040449722295509145),(1889,5192920853160968421677524556570796),(1890,9076834034239615418574),(1891,761196308224704645),(1892,309519165997544756919495245870),(1894,118208238657683),(1895,106113140850821),(1897,6235720160275651002503),(1898,76776087812551869449257115),(1899,135254359924889),(1900,117661570228367),(1901,127008022716569),(1902,2150170654704944627616125928456236),(1903,14765670421),(1904,14905541226988472623148),(1905,11806488200064943972400),(1906,107598678058756990325727277),(1907,596741507091464576815783280772),(1908,115457101795695841719599151),(1910,762606127070223528420134240301),(1911,1693418338057494584),(1912,32038674276312695781498884),(1913,9445818455310043046048),(1914,141303418421312),(1917,7748672788607977055102741042888751),(1919,111225861386506744799698991),(1920,100615985504404),(1921,1387141674270367764),(1922,76775866167871466177216660),(1923,9408915964910768808070),(1924,74357830281905344559308966),(1927,1139536611148849264),(1928,716156463525953590),(1930,9297920205609078169724),(1931,12080021529),(1932,648557933122297881),(1933,7748791630851748451635522859499567),(1934,14093884494345342009395),(1935,74357719601440902302277839),(1936,4828269243116819972885765104556769432370823174),(1937,6641476447008549404721),(1938,115457101795695838296924199),(1940,140204712976591),(1941,1819509227992162308),(1942,74356280534697629862477956),(1943,1035927981732978822),(1944,70126183859670450447646854),(1945,131406002446473),(1947,9076622340864584392851),(1948,824242854582845512),(1951,51181200588555842052587914225921458180),(1952,9408879935013768323241),(1953,4888635188480499354405059534512278),(1956,77380587593326033643094178),(1957,139103523455180),(1958,1720444885033402462),(1959,2150098845719558045365482201071620),(1960,1143996227424518168),(1961,1153042461423247455),(1962,8194885795656482901275589967519776),(1966,111225344864159680141066285),(1967,77380587593326032837787810),(1968,124807321936022),(1971,15436906601),(1972,11437661439067005837365),(1973,77380587539282838114705577),(1979,13577312602188096577573),(1980,860289795288826018),(1981,1044962122512277637),(1982,125358352932996),(1983,10201260056),(1984,21103847425351937720198863931708792852),(1985,93091568025199964062130196),(1986,792374714829082662683344633876),(1987,1245271),(1989,13577312605488510795849),(1990,981897982156251268),(1991,125908712800453),(1994,1040435979809603719),(1995,116011228913830),(1996,846776247694762153),(1997,1144019320927789214),(1998,9445881521099398504667),(1999,7084369465202650300469),(2001,139104395731097),(2002,8194885795656482901274490455908384),(2004,93090719456954875036049437),(2007,17046683735),(2008,12885614656),(2011,1148538865218756761),(2012,6678405983749633261592),(2014,1365185175439622160390),(2015,3837193013549355737107),(2017,131953610006582),(2018,1080990364607520792),(2019,125357211328576),(2020,1026906483994468380),(2021,126456722956352),(2022,139653412798569),(2024,83569930985496),(2025,126454038601752),(2026,1080989267780247616),(2029,15435874391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2718164 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c4cc85550f5d 0x1c1c4c1852d0d8a 0xebc17584eb1c3e 0x266c35586ad1946) (w 0xbae0ab83ab0332 0x36720b0c16109f9 0x155454f85891aea 0x266438689f517b6)) (q (w 0x21d45328a350e9e 0xf4433e82eb0dd2 0xebe4c181991336 0x261407488bb10d5) (w 0x31f4211814912ce 0x2612296c1570472 0x15fc489458987c6 0x14b43858567075e))) (q (q (w 0x6644cd86e905d6 0xabc48243af8756 0xe14579840b0366 0x1ebe385887f0ffa) (w 0x1ebc4788aad15b5 0x70c0a2405580aa 0x324c6a647af81b6 0x51429f81a7036e)) (q (w 0x1ebc43580e91bc6 0x1561e186e900aa 0x21ac6fd89e10b85 0x266462880e901b6) (w 0x8e42c4896700aa 0x266c175852d1306 0xebc28983ab0332 0x337202ac15709d6)))) (q (q (q (w 0x2be2296c9850efe 0x27d45ff458981ca 0xb5c49b899906da 0x244c296858911e2) (w 0xebc28a86c500aa 0x55c11c84eb1306 0x15633e82eb0756 0x13ac64f81610b85)) (q (w 0x8e4574814a82c3 0xaa41fd43af82ae 0x2a9c56986a305e6 0x1654397843f0c52) (w 0x5240a58a4501d2 0x103c44a82af0846 0x6ac4998a3506d6 0x3ad44788c930792))) (q (q (w 0x2a642ba85891226 0x266438783af07fe 0x145c70f856702c2 0x24d402a87071a16) (w 0xeac0ab823909d6 0xbac0cc899b0dd2 0x74c791836a80ab 0x260c685814b0ace)) (q (w 0x23c416b8c930356 0xeac0ab82390b12 0xf2402a89970dd2 0xaaa0b0c1991336) (w 0x584489857f0386 0x1540cc83ff0f02 0x16420b0c3af0e4e 0x16744c8849b016e))))) (q (q (q (q (w 0x2a642bf81c30e06 0x2a7c2aa84eb03d6 0x1c2c25d88aa816f 0x8e64318875133e) (w 0x29942a58d2f197d 0x264426983c90472 0x36c05b85351226 0x262c1d78bdb18a2)) (q (w 0x265c0b089991caa 0x266c37482eb00aa 0xeac0ab84eb0332 0x2de13785be80ab) (w 0x3a3a0abc77f0b79 0x310407f4017802e 0x1b6c16d40ff9b62 0x66638f8d6682c3))) (q (q (w 0x8e61f383e1025d 0x35b2155c44f1a39 0xaa459842d78eda 0xb6e38c87651876) (w 0xb6a175c1cd0b39 0x2914394436b8eda 0xaa433c43ab9076 0x44070807c875f)) (q (w 0x2a8c206407d8396 0x1ae434a8ab481c3 0x291444987310e6a 0x21d406687eb0f32) (w 0x1c2c458887f10ee 0xb8c37786db0bf6 0x3de21f3c38b0686 0x256a211c35b04ee)))) (q (q (q (w 0x9c22444bb8dda 0xf141dd878c804f 0xf1627a8b2a8777 0x2f54269c2a90679) (w 0x341227ac705044e 0x30461c452d86b6 0x30e205dc0bb0a5a 0xd841b28d05016a)) (q (w 0x16ac38280bb0db2 0xa045b940bb85da 0x89c13282030b8e 0x30605d801d0b56) (w 0x30417680b50671 0xa0418c40b58e0a 0x992296c2030b8e 0x17a405a852d185e))) (q (q (w 0x1c1400e80bb0182 0x6a05ac2ed0b56 0x1b642768f8f1cae 0x119402c833d06ca) (w 0x371413282ed0bca 0x1c1411b85ab1a7a 0x2e2c21e40bb8cca 0x39d440b40c18b92)) (q (w 0x17b411480c1040e 0x8dc2d580b50176 0x81c06040bb8e0a 0x17a42f38229087e) (w 0x1c1411b80b50b56 0x165640e88328a6b 0x17222dfc0c1040e 0x1b64101852d09f2)))))) (q (q (q (q (q (w 0xcf45e7875b15ca 0x8a44d0805909ea 0x2d417685ab0b7e 0x2ec29a8705046e) (w 0x7fc24340bb8a6a 0x3062d580b50182 0x17a43488245102d 0x79c0f4895d0bba)) (q (w 0x2d4060801303ca 0x1a6a05ac7050b56 0x2d4060c70508c6 0x257205ac5ab0176) (w 0x2b9439240bb83d2 0x11ec1b2864b0c8e 0xd962788b4e846f 0xbb47468f371e59))) (q (q (w 0x164090843e890f 0x81c10183e9067a 0x121c7c3433d85da 0x182c05d85e30e0a) (w 0x2d43068973016a 0x14c42538014890f 0x59a27ac2ab059e 0x140c2e58561067a)) (q (w 0x29e429d844b046e 0x4943ca8ae71ca2 0x2bd436c84f5087e 0x121c231845d09d6) (w 0xbb42d587050bc6 0x8de05a860b0176 0xb64419433d9796 0x1cdc25389d285b3)))) (q (q (q (w 0xaac10382cf0632 0x131c3ac83ae840f 0x8a428d85f11ca2 0x81a18cc705025a) (w 0xcf416c420781e6 0x13ac36c8319040e 0x182c17685ab0e0a 0x134a103c237016a)) (q (w 0x1c14132807f044e 0x2d430580bb05da 0x3e1c4ca407f846e 0x1fa16cc8cb046f) (w 0x37c1768ae71556 0xb6203fc5ab0e0a 0x1834103807f0222 0x157c3a1407f816a))) (q (q (w 0x2d430682d88633 0x6b44744207840e 0x81c08d85e085b3 0x3cc541420785da) (w 0x2d430582070b2a 0x4b42f0407f80fe 0x2aac5eb8bcc816b 0x2914590420785da)) (q (w 0xebe7c785c4867b 0x1e7421c843b1359 0x9b4330885d0f8a 0x14941468683092e) (w 0x2d446c08ced096e 0x31cc3a6840b0e16 0x29943fb8877111e 0x1ba43ec8ae10f32))))) (q (q (q (q (w 0xd3438786db0e4e 0x1494597443986fe 0x1d341468681096e 0x1ff4374840b18e6) (w 0x33b443a8a6510fe 0x1c3c6c084970e4e 0x291436d837f16a2 0x3a423f443b90ee)) (q (w 0x154c6c2448781b6 0xdfc35944d38a8e 0x13e61798ade89eb 0x25e228dc0df1f71) (w 0x125c596452d83ae 0x1b6c27d872f1bda 0x1cc4292870f0dd2 0x291443f87fd0e1e))) (q (q (w 0x1c2c43a8a6510ee 0x3a5425b86db0dd2 0x12244b145318d1a 0x198c609845d0afa) (w 0x7442f816912a6 0x7a44ae80190026 0x4cc11c8c3e8913 0x6400e84eb0912)) (q (w 0x7400980191a52 0x4d4206423987b6 0xca4758832a826b 0x387423385168913) (w 0x1daa29ac5a90e0e 0x14ee38686b91c5e 0x1cba2dfc51d1319 0x9b61c1840b04da)))) (q (q (q (w 0x3dea0f4c1e91e1d 0x1ddc33a45c38c1a 0x178665280ba8bbb 0x2c8a2f1c2a91595) (w 0x15fc30e45e5823e 0x17c62bb8afc8bcf 0x8da01ec1e50079 0x3ac28d42378266)) (q (w 0x95e12b8c688a37 0x3b4a30ec3991f31 0x15746fb464b8382 0x19d60798b3e8cc3) (w 0x262233cc1d51979 0x1b8c6de46818e3e 0x1a460958a948d07 0x1f52278c4f11281))) (q (q (w 0x16341af469b8dea 0x1b663838d2c86bf 0x38020e0c1c1182d 0x1dec7a441e983d2) (w 0x1cd63b68c3c8e4b 0x3a8239bc7031cd5 0x186c69d47598236 0x1db66e78f048eb7)) (q (w 0x152a3cac77f10ad 0x373c103454b8de2 0x1d2e35a874a840f 0x1afa34ac6f90d29) (w 0xd3421d46b58d6a 0x85e37182168877 0x2d9a35fc6010ee1 0x6a403947718dd2))))))) (q (q (q (q (q (q (w 0x11a66a3846880e7 0x40a084c6fb0211 0x3b8c4dd41038dee 0x287237bca09134a) (w 0x284a3d7c9f90bfe 0x26a23eaca1d0bee 0x60a40bc9a30bfe 0x60a0eec1dd0506)) (q (w 0x18643d94283947a 0x1dcc38f8f9c8f67 0x8e46bb8ae49067 0x2d8c14d85e890af) (w 0x132a14dc6fd0d9a 0x17fc48044cb89b2 0x181c515485d91f6 0x542ca486b93f2))) (q (q (w 0x5841388b389157 0x21fc3cc86db0712 0x2d3245dc877148a 0x1b6c7648c2d0a8a) (w 0x1e8c41184750e1e 0x284416989748f47 0x23c612a8c289047 0x143621f84410a19)) (q (w 0x241638885250e61 0xb8c1a086e3060d 0x244e72183348683 0x29b249ac70f173d) (w 0x38ea4a0c6e30716 0x25124adc6ff0afa 0x36524aec5470aa6 0x38422f49678ef2)))) (q (q (q (w 0x340a4bcc1b10786 0x356c5f4498381ba 0x14844f849858afe 0x27fc72a88dd130f) (w 0x12d47a64989837e 0xa5c2ed44b58966 0x306c1834297851e 0x36622edc2e30652)) (q (w 0xd7c2d145798af2 0x26460e98e76931b 0x2eba4c9c6d1151d 0x224c5204995889e) (w 0x265e43f88750fd6 0x40a4cccab11e29 0x2fdc16e41039af2 0x10bc21682771782))) (q (q (w 0x14744fc42dd87c2 0x26861b68af29337 0x344a4d6cbab18e9 0x151c53d49f58eea) (w 0x266c5034a3d89da 0x29362a98a4194a2 0x70c74589ad028d 0x1f5449949ad81d6)) (q (w 0x65c51589d1192e 0x1fd43fc8a6515e2 0x271c1a38a1d1d52 0x1bfc12f8a3e8fab) (w 0x23c453e87d5145e 0x2f1c4b081d50b32 0x24244c888bf0352 0x281c2bd81651362))))) (q (q (q (q (w 0x5320d4c36d1336 0x37ec6f281a91332 0x281c60a84eb0af6 0x26b4495897f1336) (w 0x29346608a410aae 0x3aaa0d4c0eb147a 0x97e0758a0f0066 0xbb407380d91e59)) (q (w 0x1fe60d3893e8fab 0x30fa478c2ed1629 0x37c24c8c11309e6 0x266636e85f70b4e) (w 0x27fa4d6c3d119d1 0x2abc60349d180fe 0x582520c3d71c86 0x291441d86351dca))) (q (q (w 0xeb615c83ac949b 0x3a0a226c44d0a09 0x298622e8a538af6 0x16fa536c53f09f5) (w 0x262c78b88cd00aa 0x16fe1df878c80ab 0x8c23bac7751625 0x155c17548cd809e)) (q (w 0xf040d78af685d7 0x12040cc498b8dde 0x4640cf84668333 0x131447b419f9b4e) (w 0x23de5d588d2898b 0x27465bc86eb13a1 0x1520c9c5810325 0x160477940098012)))) (q (q (q (w 0x29c61c58f0294df 0x15253cc57712c5 0x3a247024a7d950a 0x2a1625985d49507) (w 0x2bca0bec57702f9 0xe7402a4a8f9a56 0x2a562498b6e873b 0x2a8e2bb85811a7d)) (q (w 0x168c2a384d91a7d 0x6a553c5bd0b3e 0x3712278c4f110a2 0x1d92428c5ab0c16) (w 0x2c0a3b2c6fd0e3e 0x1b241034aad8ef2 0x2ae45278cca956b 0x2ae608c8146949f))) (q (q (w 0x35450c83bf0349 0x7d43dd87b90f4e 0x162c62740d58056 0xd8413241a59516) (w 0x5762a7815c86c3 0x12dc55f8ee910b1 0x27b22a7ca350e9a 0x2f7456747a7837e)) (q (w 0x27244ab89ba8f77 0x1bbc37486ed133a 0x181c290870b11a2 0x2b264c7859490b3) (w 0x154c17a89bf1bc6 0x335c29a89c901fe 0x387c22b86e70ace 0x19f4383811f1a16)))))) (q (q (q (q (q (w 0x184c79840ff89d6 0x11fc690806b089e 0x335c2bd8bc71bf6 0x28f46078ab10aa6) (w 0x26741a1805514a2 0x103c27580ff1597 0x14744dd852111a2 0x211443b889510b2)) (q (w 0x19f44e386db127a 0x2b2a07fc9b90c0e 0x2b2e20784eb127a 0x112c2318613149d) (w 0xbd427e8de308f2 0x335c29a855305da 0x47c28b86e71c3e 0x24f42078acb0e0e))) (q (q (w 0x2f945db4a4f89d6 0x2f6c06d85949597 0x25aa569c4eb18a2 0x3a42264adb8f4a) (w 0x26fc4c78adb08f2 0x21d44498a651596 0x29ec02a86df10b2 0x272466b86e90aa6)) (q (w 0x1b9c70f856708a6 0x47c685851708ae 0x13ac303893d0e0e 0x234428e89bb149e) (w 0x113256dc67d0a42 0x1eec5d24adf8aa6 0x11144de862b0e52 0x151c02a85050556)))) (q (q (q (w 0x271c56f8cd7147a 0x291441d80e917b6 0x1b9a3ddc4eb178e 0x335c27884850226) (w 0x3a440c44ae7927a 0x1ca41b6838b11ea 0x26f422284a50c56 0x31444e38c9d0a0a)) (q (w 0x29ec02a8a451076 0x4744c747298aa6 0x1ca406d847915d3 0x1c0c5e387bb15ce) (w 0x385a3ddc4eb127a 0x128c3a1832f0ace 0x21d4730865714ca 0x256c42c89c71392))) (q (q (w 0x11e436f836d0716 0x36c02a88b111ea 0x1ca453d80c901ca 0x293c275893d0aa6) (w 0x2b6c4ce86ef0cfa 0x14744dd87bb137e 0xcbe303852111a2 0x3e2c14584d50575)) (q (w 0x224c43486291886 0x155432b87430fd6 0x1b1443f887510fa 0xe1c1ba89c71392) (w 0x256c278885906da 0x165436f88b10716 0x39406d805511ea 0x13ac4e080c901d6))))) (q (q (q (q (w 0x2b6c4ce867d149e 0x14744dd87bb137e 0xcbc303852111a2 0x335c2b38dfa8577) (w 0x256c4e48ce71ce2 0x1b162758c51138e 0x144c48b81c31d65 0x335c525857b07a2)) (q (w 0x264467389c90f02 0x299436285950226 0x271c36d885910ea 0x13ac19782bb18a2) (w 0x2b6c4ce867d149e 0x14744dd87bb137e 0xaee303852111a2 0x245c0f581c3033d))) (q (q (w 0x39c41db83d10ace 0x1520cfc9bf1496 0xf9c3b0832f9002 0x21021f3c53f0b32) (w 0xf9c1558e450c26 0x1ac0a681cb1d22 0x1b9466b84c312d6 0x272437f857d1b5a)) (q (w 0x216443a8a65033e 0x2f6c56f89c70db6 0x26fc15d800f01d2 0x26d456d899d0f76) (w 0x26ec52784eb0c0e 0x19f429088d10a3a 0x3a9c36f8054833f 0x67c43b80ff10b2)))) (q (q (q (w 0x147446889bb149e 0x2eaa07fc67d0a42 0x43c2ca413f827e 0x3bc06e8594833f) (w 0xaee154867a81bb 0xa6217cc1ed05f1 0xa4432f82110516 0x23ac14c428b879e)) (q (w 0xf3c148865f0422 0x73c2ab859e8423 0x20543f38a368523 0xcac1478ce08533) (w 0xb8c1a186ef14b6 0xd9c325819e87cf 0x28aa0cfc31b03fa 0x4942ca464b837e))) (q (q (w 0x34c434846c5825a 0x1ca632781608d23 0x2d323ddc4a70ca5 0xe2c461464f8c9e) (w 0x1b7c1c587288fcf 0x1bb437589fe9003 0x13c02683329083 0xb143228b0a809f)) (q (w 0x11dc1eb8e4307ba 0x75428f88d690b3 0x3e1c4f6493d93da 0x21c40328970936b) (w 0x2fd40a5814701b6 0x3924459808701ee 0x227429f85430f6a 0x27ec2b78a3514d2)))))))) (q (q (q (q (q (q (q (w 0xf7c1f08267123a 0x27cc4e583b71c86 0x1bb414f89f90db6 0x2d241b68b5311f6) (w 0x25c2527c77f128e 0x24f44da8a4f1626 0x24f64fb877f13da 0x2fb42de8d9b1289)) (q (w 0x352c6f18870949f 0x13c44ae89450aea 0x2002534c4eb0e0e 0x1542f98629069e) (w 0xb4c74f86a50d46 0x130c37589fb12e2 0x1b944f8887108d2 0x13642bd8bc71a96))) (q (q (w 0xa7c4fc84f114d2 0x75446b84eb0e0e 0x1dfc52781cf11f6 0xd3c61a880094d3) (w 0x12c462b80550cf6 0x11dc42c8f670856 0xc9a42cc2d30dd2 0x21642ec860f0442)) (q (w 0x27ec4b8870705a6 0x154c57d859b0afa 0x29a423b847b09ba 0x73c0eb88d711f6) (w 0x24f42758a4f03aa 0x27e44a389f70efe 0x351402a4327853e 0x1766138830288f7)))) (q (q (q (w 0x2afa42cc38902c2 0x239249ec3cd07a6 0x6fc4fe49478352 0x1e743f883d4949f) (w 0x118c3d5898e87ab 0x1fc602c81a28f57 0x36021e2c3c5003d 0x15dc3b24a698d7a)) (q (w 0x85e387821695b7 0xc1a573c3830f9d 0xf745fd4a6994d2 0x2b263628ac895df) (w 0x2b2440e822915fd 0x20ec5228bbc8453 0x17f240ec62b0dc2 0x3e022fec6630d9a))) (q (q (w 0x2f746f14af9835a 0x199422e85ea95fb 0x194e14086528bd7 0x2df2581cbc717f1) (w 0x18ac370883b148a 0x545ee844c9617 0x2c561448108889b 0x16522c7c58f0e6d)) (q (w 0x19bc7044b1d823a 0x155456885a48cdf 0x2c7658e8b8c95a3 0x2e32590c4d30b3d) (w 0x257a58ecb1d0226 0xa5440e495f89da 0xa56522862b0756 0x360218ac31500a9))))) (q (q (q (q (w 0x352240ec6e11676 0x546fa4b238da6 0x2cb66e0897e9657 0x33540798e451d55) (w 0x2cb6596896a965f 0x2cc64dd838511f9 0x22ae00f801b1155 0x24d259dc715104d)) (q (w 0x24d638787e11c7a 0x3b22595c01b1655 0xdbc5ad4b3f8cb2 0x2d3e0e38984968f) (w 0x207217bc2f70789 0x1f7c3cc883f111e 0xf161bf86e3060a 0xd023efc3c11c35))) (q (q (w 0xe2c371872f0fba 0x20fe2bb88aa903b 0x20fa40ec0cf1039 0x75c2d2859f09be) (w 0xe24776872e907f 0x299c6774b678dc6 0x25e25bece7116df 0x5d41834979868a)) (q (w 0xb8c19f864916a2 0x5fa0bac3850dc6 0x155c4c1417f868a 0xb8c1e18b5a868b) (w 0x16fe1dc85be9307 0x1525adcdc30d19 0x28cc02a439b8736 0x2e062fa8cea9467)))) (q (q (q (w 0xd9a5c6cf8f1ba1 0x1c3459a43678232 0x15259ac7610d46 0x16042694bab9972) (w 0x1ddc5dec5a30b4a 0xd7c5904bc19302 0x2f044b88da10afa 0x375a590c9810eee)) (q (w 0x167a590cb2103aa 0x13642698d850aee 0x232a2bbc5bd177a 0x31ec0a34bbd8a42) (w 0x38845448aa49783 0x25dc32b8b5a9513 0x2d6e4be8b21081e 0x2f2e6dd80bf12e9))) (q (q (w 0x2e4404f805104c1 0x1b1a04fc4c500f2 0x21fc43a87eb14ca 0x25ca363c6f50786) (w 0x25fc02a88cb1d4e 0x1b6c36f85210a3a 0x103c4b88dbb0e16 0x31ec27f4bcd8dea)) (q (w 0x25d42d587ab8f56 0x15436f870b0be6 0x1c0c275840f14f6 0x16ac26987aa979f) (w 0x36ec4ba8703178e 0x36d23d5c4eb0be6 0x145463d856718a2 0x299419480f7131e)))))) (q (q (q (q (q (w 0x21fc43a82e30fd6 0x29ec5e783d100aa 0x2f1c54c84d31222 0x13ac18e840f0e06) (w 0x2cb449b4bcf8dde 0x23bc4bf86db12d6 0x2d6c3bf8bec965b 0x2cb459081d507a2)) (q (w 0x70c55c4b5b92fe 0x2b3c2ab8b5b1222 0x13ac628831d0f56 0x2ae426984fe9573) (w 0x2b3e2758c7b1573 0x2f3255cc4eb1571 0xe2c1838ae110ee 0xb8c4ad88ef1302))) (q (q (w 0xc3463d80e50dc6 0x13ac2078ab90192 0x2ae66688054861b 0x1fa2078c0f100a9) (w 0x137455647e98dc6 0x1e5e3718796955b 0x1caa071c0e300a9 0x152240c4810b0e)) (q (w 0x19044b342f185e2 0x1cae0748ade8b0f 0x2d6e32d8cfd0d11 0x190a5e6c1bf1445) (w 0x9c462146438ef6 0x6c40678f8484e3 0x19e43bb835e97bb 0x7de0fb805497c3)))) (q (q (q (w 0x152189c31300a9 0xcec02a4317862e 0xe3e1c780548677 0x1521ccc39900a9) (w 0xc6c02a40eb81d6 0x3d617d80f48637 0x15206cc0d900a9 0x39c02a40df81be)) (q (w 0x3ce079805481cf 0x1520fec1fd00a9 0xbec1d942ed85da 0xc3e18780548767) (w 0x152177c2ef00a9 0x80c02a41ff83fe 0x83617d820c8407 0x152188c31100a9))) (q (q (w 0x29ec02a43a7874e 0x2dce5b9805494f7 0x152512ca2500a9 0xbec0614395872a) (w 0x2f9660780548187 0x1525fbcc1500a9 0x2e9c02a4aab9556 0xe5e1cb8054974f)) (q (w 0x1525fdcc3100a9 0xbec62b4bfd9822 0x234e469805497ff 0x1523b4c76900a9) (w 0x33cc02a4c079a2e 0x303e68280549817 0x1523e8c7d100a9 0x37f402a4c11983a))))) (q (q (q (q (w 0x30566f280549827 0x152563cac700a9 0x3a9c02a4b5596aa 0x306e7348054982f) (w 0x15259ecb3d00a9 0x10cc02a4a5194a2 0x2cce59980548867 0x152558cab100a9)) (q (w 0x2bd402a420b8416 0x307674f805495eb 0x152614ce5b00a9 0xbec6ed4c2d999e) (w 0x189e3138054985f 0x1523f9c7f300a9 0x12c402a476d8eda 0x30c674c80548963))) (q (q (w 0x3b9a0a8c15100a9 0x2cdc02a4c3585f6 0x3b60768054966f 0x1521d4c3a900a9) (w 0x3dac02a4c399b0e 0xcb617d832c9877 0x15256cc2fb15b1 0xbec2b2461d8c3a)) (q (w 0xb3e16780548acb 0x15261ecf5f00a9 0x19d402a4bb5976a 0x1e563ca80548ceb) (w 0x276a61fccc300a9 0xbec16f49db85f6 0x1e2e17d878a85bf 0x1520c1c2fb0305)))) (q (q (q (w 0x14a402a472d8e5a 0x2b0e56180548a53 0x1eca620c2fb1d25 0x81c02a47b385f6) (w 0xa0e17d8282840f 0x5a28dc51b00a9 0x19ac02a401785f6 0x1fe03f80548cd7)) (q (w 0x6720eec2fb03b9 0x28f402a419d85f6 0x23c6478805485f7 0x1520d4c1a900a9) (w 0x321402a4a3d9d56 0x1f563ea80549887 0x15212fc25f00a9 0x67c02a4c459d46))) (q (q (w 0x27464e88054833f 0x1524a3c94700a9 0x4fc02a4ab5956a 0x23de47b8054827f) (w 0x152428c85100a9 0x41c3ef4055965e 0x1f1e3e38f2a8fbf 0x2cbe2d386571a35)) (q (w 0x24f62b8856b1279 0x1d3451a84b7104d 0x48441a4c4d8e1e 0x36c7134121824e) (w 0x21c07b814b028e 0x22d40b08731092e 0x225471287b5148a 0x28d4133827f113a))))))) (q (q (q (q (q (q (w 0x2c4c48f83b71c86 0x1b6c4e78a010f82 0xdb42b38b5311fa 0x1c3c25d894b1692) (w 0x1dfc5538aa31412 0xa7c50381d502ae 0xc9c29088d912e6 0x1a6c65b47c1940a)) (q (w 0xf843bb8e34954f 0x39447e4b138b02 0x27f471386bf16c2 0x273c5008e7b0f4a) (w 0x1954374829f140e 0x25cc3e0865713fe 0x281c36d86e90e16 0x33f473647a5853e))) (q (q (w 0x374c3438cd306ae 0x21a443b8a450e52 0x299454b868d10fa 0x1ba4385848f10ea) (w 0x1e8a343c70f0db6 0x2d2641383cd07a6 0x2fd406d804b1069 0x45c0e08f010346)) (q (w 0x15ac2b88b488383 0x159c0e0891f1693 0x1a3454b848f076e 0x21d45228a650f4a) (w 0x1c3c374870b10ee 0xffc57589cf1402 0xa7c50386db0f82 0x179401f82dc8383)))) (q (q (q (w 0x22ac2a9872b107e 0x10b4217868104ee 0x1c041f087771626 0x371c20781c0807f) (w 0xfc50480e91d8e 0xffc57587c10cfa 0x389c4b9403f9296 0x17940a3814b01b6)) (q (w 0xfe1ff8aeb007e 0x13b417d8bbb09fd 0x13bc6df88348383 0x2bac28284ff089e) (w 0x18bc3e342dd87fe 0x3a1439887330e22 0xb7429f8555140e 0x16bc64e88ab0956))) (q (q (w 0x32433e89cf1402 0xc140158877148a 0x2de4385887f0f32 0x22c417183430dbe) (w 0x2b4216ec03f134a 0x27f414a8a070efa 0x32433e83ff15d6 0xd0c38588771162)) (q (w 0xfc5bc86df134a 0x362a16ec8d905ba 0x3e3c26d80930586 0x10cc294855300e2) (w 0x4fc41a88f70fa2 0x2d840a38dbf1846 0xb740758a3314fa 0x23641ff8aeb1296))))) (q (q (q (q (w 0x1c42a381c080e3 0x1c646c803f134a 0x1df40b58bd91155 0x5ae36f89188127) (w 0x236c4718ae31bb1 0x195c2848a748383 0x14cc0b342c396fa 0x140c25385ca82cf)) (q (w 0xb7622586d7061e 0x2b9a04cc6b10131 0x3a4443430f86e6 0x2b845228a68894f) (w 0x18ac34344ab8dc6 0x96c286885e8a13 0x14ce1a489a68a53 0xe2c385879710ed))) (q (q (w 0x1c3c75e4681819e 0x1e1e3c3881e8e67 0x1e6a3cbca771b61 0x13ec3468e950a82) (w 0x1e6c2a184fa8f37 0xb4778479b870a 0x291465d8b0b19ee 0x107c3b547a58c56)) (q (w 0xd0c195441f8ec2 0x391c54f432b85c6 0x26c23e0c96717b6 0x1f1e4958a070bce) (w 0xa7c48b85e71249 0x2f642508f8c903f 0x71c5bf877d129e 0x267454f855517b6)))) (q (q (q (w 0x207c4d289151272 0x27e428e881f8f8e 0x1a4240fc81f037e 0x1a462bf812b0e0e) (w 0xf1c1e983cf103d 0x1b9c7c7481f850e 0x20fe2758a9f1c3e 0x1222443c5211371)) (q (w 0x2d6418b40f981f2 0x24660e98b3291ef 0x263249cc6cb062d 0x1ba477449678afa) (w 0x61e3748186931b 0x29a61268d6f0489 0x15f433c849d12c5 0x258e19f8982893b))) (q (q (w 0x944790837b1d5d 0xdf471542518f32 0x125c31b498385c6 0xdfc37187311b02) (w 0x10cc7138b608c6f 0x29de4dd897301d6 0x292a573c60700e1 0x2aa45cd4b0b96de)) (q (w 0x14fc6294aa99462 0x2cce2778d489627 0x296a2dfc5bf19c9 0x2d4e43f87eb1b22) (w 0x252c4b987771aa5 0x389c2f9824c96b3 0x2dbe06480db1162 0x181c5348c7f1409)))))) (q (q (q (q (q (w 0x2d4c3854a698be6 0x25cc5b789ed14d2 0xa0413d86df0686 0xdb453e8419082a) (w 0xedc11c83e516b2 0xf96377831d1296 0x1056099836d00e1 0x281420a87770859)) (q (w 0x105650483e50eea 0x1054534c60713d9 0x28241f28775140a 0x39453888fc87cb) (w 0xf944b944158192 0x10cc713814c87cb 0x19423bac97301d6 0x30a40a882810e76))) (q (q (w 0xb7451e844f059e 0x5460ff8bfd062e 0x389c0a88a6b0291 0x3ac4b98c130866) (w 0xf041708db282a3 0x269418b836d1c4e 0x2cf40ff8c130866 0x29dc69580eb13a2)) (q (w 0x25cc0a88775034e 0xb3e178831482a3 0x243a16ec0e30299 0xfc4dd443381ee) (w 0x26943a383e48eeb 0x27644dd877515d6 0x1e560e387948eeb 0x1cba487c5571285)))) (q (q (q (w 0x127c32849738d7a 0x13bc2768b2a893f 0x2746572876289db 0x29de5f685bd1b09) (w 0x25d45e5829d1b09 0x305c0d4429d9b76 0x25a24bac6df0db6 0x4ec08f88a7165a)) (q (w 0x2c843b9857708ae 0x29da2bbc9311302 0x342c0ea877f0aea 0x28dc1e4896912d6) (w 0x25aa53bc40f1d2a 0x26dc44481a702d6 0xc32590c40f182e 0x159c0b28969179e))) (q (q (w 0x2994590897f14ee 0x15dc374870b10ea 0x25d4275840f11de 0xc3627588ae82cb) (w 0x31e4539416582ca 0x4644b48703159e 0x15de2f38a990afe 0x59627581651222)) (q (w 0x36e22bbc4eb0aed 0x1252457cacf18f2 0x22bc5e38b1d09a6 0x25da24ac4eb1262) (w 0x26041e88bcf1b62 0x299424a85670afa 0x103c377870b10ea 0x25f42bb891112ea))))) (q (q (q (q (w 0x3afc5e0449582ca 0x224c5328acb12ee 0x114c374870b10ea 0x159c2be8dcd1302) (w 0x25a46858707023e 0x25f44ba840f092a 0x255c4c0449582ca 0xae44c5823b12d2)) (q (w 0x75447788a912d6 0x25f424a81cb03a6 0x24444ba840f02ca 0x47c37341658aee) (w 0x371c3d5829d0e06 0x25c45de81651b76 0xa763b98e0a82cb 0x30aa24ac4ed09fd))) (q (q (w 0x15846b5416582ca 0x158636f8e4e89a7 0x15de1e081071305 0x3865d883c901c1) (w 0x219a3d5c36f1f05 0x9a459c4867878e 0x2d6c5f980989153 0x299444986570de2)) (q (w 0x22be43e886910ea 0x11d62b5857108e9 0x1e7435c88071a35 0x23be3788d370e9a) (w 0x1bc467e82890131 0x2d040218a5a9223 0x1aec75c86b48087 0x2f4c3a146b58cae)))) (q (q (q (w 0x2da35dc70d0d72 0x3e6c21540b784e6 0x1d0e0088a5e84e7 0x8da15fc2bf02c9) (w 0xb7c28949318af6 0x12e411b8bdb12af 0x73c04689310b36 0x24c63be855517b2)) (q (w 0x24c427f84eb046d 0x160c2d049318aaa 0x13fc25c89568b43 0x2f6c27582910b36) (w 0x24c40df88d90af6 0x2363be8555011a 0x208e508882319fd 0x13ac4a78afb128a))) (q (q (w 0x17cc3be81bf13da 0x30c1b24931811a 0x278450243659c1e 0x300a4abc1bf149e) (w 0x2a7c4a785651046 0x181c0b289571112 0x17cc046877d0c0a 0x6409748239262)) (q (w 0x199c39e8b7f003a 0x33fc35186150bbe 0x13745a785a50842 0x15643be86410e8a) (w 0xe8c00f80f4825f 0x1f046cd8c5102ae 0x3e8c3be8bdb09d6 0x1a8c1528c3482af))))))))) (q (q (q (q (q (q (q (q (w 0x3df46ba826500de 0x5c4ed8f4b025e 0x109c1c983a30842 0x55c628894f0aca) (w 0x2a7c5ed84eb0f82 0x6fc3218fa313b2 0x2343be831d0aaa 0x12841b688b0825f)) (q (w 0x31444a780c91156 0x2343be8a9f09d6 0x6fc4ec812f1046 0x1d0438d809282af) (w 0x155409781d50efa 0x36c031409382ae 0x22ac2768be718a2 0x129c0f184e30102))) (q (q (w 0xe8c5bf8ad10b4a 0x7542aa80930726 0x23409780bb02ae 0x12f478f40638efa) (w 0x190455e8f4a8103 0x2b1c367839d1b2a 0x2363be80630aaa 0x365461d861d04f1)) (q (w 0x155456386d1073a 0x594046877d00c6 0x2360fe831a80c7 0x24e61c86d714f5) (w 0x682097c1c3136d 0x122452d87bf077e 0x1bbc1718007015a 0x26dc29c41a18686)))) (q (q (q (w 0x72c2ae80e509fe 0x249446c837d11fa 0x78e1b682370a3a 0x24c13ccf8711b1) (w 0x18c2aa823703c6 0x24cc504409386da 0x4bc45381a7123e 0x78e695894b136e)) (q (w 0x22d407b81d3028d 0x1bdc50482b90ea6 0x78c4f18a050ede 0x1ff418e88b10192) (w 0x1b74385887f0fd6 0x26ec69586ef13fa 0x336c48f41e380c6 0x15447e88d31462))) (q (q (w 0x21fc3fe81e301da 0x1b7430288d90e16 0x155437785211a56 0x24c4a589bb13fa) (w 0x24e0b2851d00c6 0x3914282896f1569 0x3b662280eb14f6 0x15da0f1c657133d)) (q (w 0xa9619f86fb0356 0x1c6433b8c2f0e81 0x29947928b408727 0xe761e786f51486) (w 0xbb42d4851b040d 0x39f4207834d0e0e 0x307442f43a391a2 0xe8e1d18278879f))))) (q (q (q (q (w 0xf3e2d48125079d 0xbb42078f871a56 0xe8c4688e7d069a 0x33bc5338bb08747) (w 0x109e0788c0e8843 0x592244c60511ad 0xf3c61844a1967a 0xbb47e988cb079f)) (q (w 0xf3e17683ce897b 0x224c532809918e1 0xa7c47240998cae 0x30dc42488991496) (w 0x59229cc6570de2 0xc45d7455d83f6 0x2c646f180f48063 0x188c29a82ed05ea))) (q (q (w 0x1abc74a8553081e 0x1b9c5d08e1f0ace 0x14d627587071192 0x230c0348153113d) (w 0x22743118a410f6a 0x2c74a8a35081e 0xf7c46283b711be 0x1ba44648e4304ce)) (q (w 0xa7c47283e111ce 0xb941ac41538046 0x197c2238abf02aa 0x20f446e874d0b4e) (w 0x22144458bc714ca 0x151c39886af111e 0xe2c56f85050a7e 0x290460e8e81006a)))) (q (q (q (w 0xedc46f800b155e 0x99c1ef88c507ae 0x1b8438788c91c86 0x23941f088e70dd2) (w 0x235c30284eb053e 0xa44461816511b6 0x54c2b385710ad6 0x494096833110be)) (q (w 0x235c302853501ee 0x236c1ef88c5076e 0xa7c47283e111ce 0x556176861c82a7) (w 0x103c0aa86230fcd 0xc9c30087e11d2a 0x15bc44a8a450a3a 0xedc0a988d918de))) (q (q (w 0xf7c46288c91c86 0xf8447388db0e1e 0x236a0a9c29f11ca 0x12b420741558912) (w 0x2254343820f1076 0x292c31586570a72 0x169c3bf88e30c26 0x237c00588dd1d3a)) (q (w 0x54c1db841d0dc2 0x239c14f88e511b6 0x1934142448987c2 0x7e4740802f15be) (w 0x13ac11089d71592 0x2364244877f02ca 0x54c20c841d1efe 0xbe14f88c91c86)))))) (q (q (q (q (q (w 0x16ac0a9cd5502c9 0x54c69388ca83f3 0x13ac76241538b56 0x1a8c46c84d90e0e) (w 0x3a5432a85670ade 0x184472f42858d1a 0xc9c2ff8285081e 0x19f43bf82c50c7e)) (q (w 0xa1646e88e71192 0x2eba162cde30d89 0xcc4362844f1d02 0x307c11982428833) (w 0x13ac20c85171c3e 0x7ec7c388d90e0e 0x195c346840f155e 0x237414288e31f8a))) (q (q (w 0xa7c472802f02a6 0x232472183df118a 0x239c1db83dd07ae 0x18440b2402f87c2) (w 0xdfc21388c282a7 0x1b6c398836d070a 0x7ee387802f11a2 0x8ce7c38ab911b1)) (q (w 0x23441c2837f1186 0x1f5c15e8da8850b 0x1ca420584970eae 0x7ec292828515e6) (w 0x1a3432f826d0cba 0x21fc43b87fd148a 0x2c7e88e950e16 0xe8c36d83b711be)))) (q (q (q (w 0x1ba4387802f11a2 0x23641e7816483f7 0x2c385843b1f0e 0x1ba446883a30db6) (w 0x12f446c428591ba 0x372446d42bd9f0e 0xf3e0f686290b6a 0x23740b28e7b02a9)) (q (w 0xedc01782850caa 0xd6c0c243d783f6 0xaa435783fb0a6e 0x1ec17586a1098e) (w 0x2efc44f818309c2 0x69c468818b035e 0x60e2f3827880f7 0x324461807b118a))) (q (q (w 0xf3c29f83031f52 0x36045a882af0c52 0x1ff4522840b081a 0xf5c3a6889d112a) (w 0x17cc15e837f0872 0x238c0fd88dd050a 0xe8c36d8727076e 0x1c3c3a3802f11a2)) (q (w 0x3154465407b8dd2 0x230a0fdcae31f8a 0x236446d89351572 0x23745228f8700fe) (w 0x195c32d88770876 0x3a54346870b096e 0x1ba403d867d03f6 0xedc46f800b0e8e))))) (q (q (q (q (w 0xbc46883a30db6 0x3c41ca8c0e80f7 0x1ac45b2407f9192 0xe140d581fb95e6) (w 0x1b6c0fd42858db6 0x1b1401c850483f7 0xf1446c81ed08ae 0x230c2ab86b70dda)) (q (w 0x6bc44f82c9050a 0xedc1d1837f03f6 0xbc46883f3118a 0x232403d88e715ca) (w 0x1f3c41285448073 0x7ee15987110926 0x33146c08cb507f2 0x21fc43b87fd148a))) (q (q (w 0x111411080390e16 0x1fc1bf81c102ca 0x99c1f886db11be 0x230c33e88c915ca) (w 0x231446d862b050a 0xe8c03d88e707e6 0xe61db802f11a2 0x170c2f186c51741)) (q (w 0x1c040b28e7b1e82 0xa1633e807b11ce 0xe2154cb890e61 0x3a5c6314285850a) (w 0x8843068e751e82 0xe42d5828502ca 0x232403d88e715ca 0x36040fd8cb48073)))) (q (q (q (w 0x1ff446f807f198a 0x18ac1fc816d10fe 0x1c2c43b8a4511b6 0x2e0446886db0746) (w 0x1c2c43b883b11b6 0x1fe36d83a30dd6 0x80c07883950635 0x93c29441fb9192)) (q (w 0x27c51f834515fa 0xabc15c81a7113e 0x7ec1bf8cc515e6 0xc741db807f09d6) (w 0x239c572826707e2 0x21fc3fe88c900f6 0xe446e86eb0e16 0xbc46886db0746))) (q (q (w 0x230a03fcf8711b2 0x2374375807f1d36 0xe8c36d83b70072 0xfcc462802f11a2) (w 0x235a01cc07b11ce 0xe601c807f8c0e 0x3f4c0aa8cb102c9 0xe4471807b11ce)) (q (w 0x7ee36d8e9a813f 0x29bc2c0853f1669 0x2a4025809b02c6 0x13843b980791722) (w 0x69c0d782af113e 0x21fc3fe8af30816 0x1b6c3858877148a 0x1e646281fb1186))))))) (q (q (q (q (q (q (w 0x230c1f888c91821 0x7ec03c837f05da 0xe8c1db88dd0dd6 0xfc4380802f11a2) (w 0xfcc46288c915ca 0xe4471807b11ce 0x8840b24203813e 0x3a1c0fb82448443)) (q (w 0xfac11081650c1e 0x232403d88e715ca 0x93e101803911c6 0xa162be867102c9) (w 0xdfc03c86ed11b2 0x238c04f8203049e 0xfcc1f88ae50072 0xe8c03d88e70e02))) (q (q (w 0xbc46883b71192 0x1ee1e1843a80f3 0x158204fc5250ae5 0x80e1a482e3019e) (w 0x93e2f48f070bd9 0x27b2036c06d02c9 0x7a450142bd8126 0xa7c4d241e99b46)) (q (w 0x22443a642c980c6 0xf3e26a847c878b 0x34fa1ebce7b02c9 0x5f454082d70e6a) (w 0x5f63bc85551296 0x5921eec2bd1349 0x1de42aa83dd03d2 0xfe64f0816483d3)))) (q (q (q (w 0x23f21fdc60f02c9 0x69c0e58a0902d6 0x26dc0be80ed123e 0xffc4a58555025e) (w 0x26944fe86051a56 0x5f64f683f90126 0x29aa207c3e51349 0x3ac0a3814d027e)) (q (w 0x4c4558820a8833 0x36fc12f818b0ed2 0x3ac5b08419028e 0xffc0a88aeb007e) (w 0xe3c0b38b548417 0x16dc60a843d0736 0x3ac1b38bf714a2 0x3ac0ea8dbe82cf))) (q (q (w 0x59c5078b60871f 0x82c07584eb071e 0x82e1e88e9482cf 0x5920fec1fd02c9) (w 0x2340b2424d849a 0x24ec3b28198811b 0x7dc0b241998dfe 0xe3e032816483ef)) (q (w 0x592111c22302c9 0x82c48541ff83fe 0x254a20cc8e911e6 0xbc418b416982d2) (w 0x3f2447d441d81b2 0x1960328594884f 0x2fea167c0d9059d 0x90c0b2447d823e))))) (q (q (q (q (w 0x87610e81648487 0xc52046c0e70119 0xbb461c44898da2 0x51c3b483148927) (w 0x7540b385071b7e 0x30e20cfc165033e 0x7543bf8e1105de 0x1920cfc31b033e)) (q (w 0x1dfc5b08ab104be 0x2ac4098406582ca 0x79411e8b690263 0x29f211ec3990a0e) (w 0x4c2150c5e10542 0xf62098c1670a0e 0x90421781310b6e 0x5340a3823d0542))) (q (q (w 0x7541cc81671b7e 0x1960cf816500ca 0x2d82098c4b102c9 0x44408d8595027e) (w 0x1940ea85b7166e 0x19607581d5028e 0x95c05484bf0135 0x19c0e88255059a)) (q (w 0x156c26e8d728137 0x291415487e882cf 0x14320cfc6e315c2 0x5920e8c83710f6) (w 0x7540a5423d8492 0x1e645484241823a 0x95e14487c28493 0xa863f58b151685)))) (q (q (q (w 0xaa63b18ab31765 0x1d6a166c3571a6d 0x2e1422f8357896e 0xfe44fe43d98d7a) (w 0x12b63038605140a 0x2cea258c81f1dd1 0xac15344918922 0xcd410c8394854f)) (q (w 0x31321cac2ed12f6 0x25bc58344bd94ca 0x4fc088811b0042 0x6c40d588c4827f) (w 0x12fc16c88c2897f 0x6cc03388a285b3 0x228225fc8e91236 0x6ac0d7802100ce))) (q (q (w 0x36fc0a68111097e 0x19e07581a7028e 0x19e03380eb1e01 0x69c03380e3028d) (w 0xffc099825b027e 0x38c0a6806702da 0x592033c1a700ce 0x19c119413f8b52)) (q (w 0xbb409f4233835a 0x2ae428f891e827f 0x8ce1198067118a 0xfbc69081270449) (w 0x30445ca85031272 0xbb42ab80f1187e 0x49e11986c902da 0xc541f7839502c9)))))) (q (q (q (q (q (w 0xbb40788c3f1822 0x49e093823302da 0x592112cc4302c9 0x148447d421f843e) (w 0xb640c181270362 0x592033c067024e 0x6fc47e4127995e 0x8ce0fb8b728307)) (q (w 0x3e6a16cc1bf1349 0x151c0ea8a790af2 0x28843478dc8872b 0x7543818c190bd2) (w 0x232412d81690efe 0x348422185951ac2 0x16540a9843d03ce 0x1dfc6b98d0083cf))) (q (q (w 0x96a1f7c5530b2a 0x21c421e83ef0a42 0x79e0f38f7d08a2 0x79c1f7c7831069) (w 0x91e123816483cf 0x178221ec1530b29 0x5940b4825b0c1e 0x12fe2b18a8282d3)) (q (w 0x2a7a0b4c13302d1 0x20d2263c82d03ce 0x131e41684c7037e 0x48226ac57d1545) (w 0x187c3d941218256 0x145e3778a5a8a07 0x1132294c0651569 0x1bfc240444d81de)))) (q (q (q (w 0xcae377832a8903 0x22ea29ac1c50b41 0x1b8416845378686 0x14e6176891285a3) (w 0x2c722a2c6eb1331 0xd342b0455b8176 0x10e37780428ac3 0x2ea22b2c70113a1)) (q (w 0x3c04d456f8c32 0x15de1bf8bb48137 0x29322d0c65f0fa5 0x1be44cb45a98dba) (w 0x170e374864e8b6f 0x1ca22f0c6e91001 0x5b40ce45e38dd2 0x183e3778a88833b))) (q (q (w 0x24420b5c1ab02d5 0x196c59f428d851a 0x12ae1bf84aa8c23 0x93a076c06501d9) (w 0xf6c0cc424f8dfa 0xf6e37486be8333 0x14ea30ac4ed0e59 0x1b14114453b8d62)) (q (w 0x18763878efa8453 0x1f7a311c6f11595 0x1bd452a46438df6 0xcfe19f8aa88c9b) (w 0x1e5a327c6ab0d75 0xd2c57c46678dd2 0xa2e378828a8697 0xb0a108c6f90421))))) (q (q (q (q (w 0x17d459742c38de2 0x2aac1b084888ce3 0xb1c0b243618da2 0xb2e1658164858f) (w 0x592169c2d302c9 0xb540b244898c1a 0xb06160816485ab 0x59211fc23f02c9)) (q (w 0x1a40b2406b80d6 0x86610c816480d3 0x59210dc21b02c9 0x8d40b242018402) (w 0x9161228164846b 0x1cca0b2c24b02c9 0x1b843d2424b8de2 0x153e30c854e8c1b))) (q (q (w 0x144233bc1ff0b91 0x1a3e28386ff09aa 0x17b2350c2d302c9 0x1f745a646b18442) (w 0x14fc41881ed1522 0x1a3c2e486290192 0x14341d78baf09fa 0x11e4220843f098e)) (q (w 0x19dc6c6847f090a 0x10f622181e7087a 0xff43ae875f16e9 0x2ffc329835b0d3e) (w 0x1dfc0ea842f0862 0x840ce882105a6 0x16540f38bf7160e 0x181423c84c70e4e)))) (q (q (q (w 0x246c21e881b10e2 0x143418e843f03d6 0x10f638080c687fb 0x24fa347c1530b91) (w 0x11041a38be506fe 0xabc169825b1042 0x4cc0f38595098e 0x50412644418dde)) (q (w 0x14741fe88348283 0x1c0462d833487fb 0x1ade1ad83b28d3f 0x7543bf8431085e) (w 0x7941fe46bb960e 0x16540a9868f10e2 0x20d20f2c44303ce 0x24fc22086ed0a1a))) (q (q (w 0x2084437834d0366 0x1b6c15782d305aa 0xe2c0f2881b0c0a 0x5a44388b070042) (w 0xff626381e70b2a 0x14340f5819d1235 0x20d2220c43f098e 0x206c30284410a3a)) (q (w 0x21c4583802103ca 0x862ca816903ce 0x3e6c26a86ff0dc9 0x20d428681eb063a) (w 0x1dfc35d842f0a3a 0xff4010882103aa 0x5a421f847910e2 0x131c39381e70b2a)))))))) (q (q (q (q (q (q (q (w 0x121423f86148043 0x2fdc12d883508f2 0x4cc0f3802100ca 0x7960a986768043) (w 0x3d212dc7050d61 0x840f38baf0952 0x8641c840f589d6 0xf7c58b83330852)) (q (w 0x1b921c8c31d0256 0x13ac37f857d08d2 0x3d607a83ee87fb 0x9721f7c2d3085d) (w 0x846c6425d99fa 0xba414983d88853 0x117c1688329064a 0x1eba192c70f0786))) (q (q (w 0xce21ecccab04ea 0x91a21fc26505e6 0x3c2421f82cb0aba 0x16ac02c8051087f) (w 0x32ac3d783d90e0a 0x11064b0886b043e 0x10fa221c52111c9 0x10fe4b087050b56)) (q (w 0x10fe21f811f0885 0xcc234c9d70851 0x11a603584688067 0x130c232843f0886) (w 0xf6438285ab0bd2 0x27e44358cab0f5e 0x10fe34b849e87b3 0x14f2221c7071d49)))) (q (q (q (w 0x11041ec44798e46 0x197453a43d98442 0xb2c16082648883 0x127e1bf8e4a890b) (w 0xca2254c21f0d3d 0x1732263c3c30dea 0x2812286c63d0896 0x1b4c2e2863d14d2)) (q (w 0x37442f9844b09fa 0x21ca2e2c5530896 0x96c721846500b2 0x1dfc0a986a688cb) (w 0x173626e863d05a6 0x2a6054804b0149 0x185650385e31411 0x18f61a1806504f1))) (q (q (w 0x2472347c9cd1335 0x1a7e34786978a3a 0x27b4502838b15cd 0x1ac63be877f140e) (w 0x194358869f1f5d 0x1ddc11b877d04f2 0x1dfc05d8e388d63 0x1ddc11b82791216)) (q (w 0x16bc06246bb8d62 0xec272845110da 0x62427f87c9094a 0x171a01dc36d06ee) (w 0xea062c5ab0912 0x195c32d88750a6e 0x394346870b00e2 0xf443038b070aae))))) (q (q (q (q (w 0x247c50288fd0e1e 0x1a7c5008a0713da 0x1b7c17186b10d76 0x18f413c81d500ca) (w 0x8dc5bc877d0efe 0x139628e89a2894b 0x82252c4a5134a 0x51c0a580db009e)) (q (w 0x1ac767463d9e72 0x52c08d84288d3f 0xe3c21446b18e7e 0x1ac402784288d77) (w 0x2f547998164809f 0x17cc508827500ea 0x6fc4724227844e 0x89c2d5817a8d7f))) (q (q (w 0x89e38285f31422 0x7543588d930d75 0x1b264dc86bb8d3e 0xd347c3851d1346) (w 0x75431e46f78686 0x31bc4dc83b70d3e 0x18f60df89f91762 0x225c57882270e15)) (q (w 0x1a3c4d182210c7a 0x1bdc28e891d037e 0x19f437487470dbe 0x89e7ed8f870a0e) (w 0x2bc4385834d0d91 0x6fc4fc8e71112e 0x17ec37486df0a3a 0x89e1138f870a16)))) (q (q (q (w 0x14740df868f1345 0xb12113c2270d2e 0x912162c3331f2e 0x884162450b8402) (w 0x47c0358e3e858b 0x151c2a986ae8c7b 0x13ac1628bc70d1f 0x8a431e88e50072)) (q (w 0xe633e822113ae 0x1a7c5748ecd03a1 0xe446784eb03aa 0x14841a6834301fe) (w 0x8a62a388aa8073 0xb1628b80f717e9 0x123c1e8835d1691 0x291432b8d711ce2))) (q (q (w 0x1c2c43a8a6510ee 0x144a31ec70f0dd2 0x159c35c869d8d3a 0x145c333874d01ee) (w 0x224c43f87eb07a2 0x1b7c385887514ca 0x902364c6570dd2 0x1bde54e8241871e)) (q (w 0x4b610f812d0665 0x13ac6e68e1f08c1 0x1a3c6f144618e0e 0xfe01f89a48df3) (w 0x1bee1a683431376 0x145c07b838f0b11 0x1c6e036814a8e23 0x233a07fc0ff1371)))))) (q (q (q (q (q (w 0x36c2144723853e 0x1cb66f184ff0e53 0x1cce06582e70611 0x612340c34f0d01) (w 0x10a239ac36d0396 0x10a239ec11b0222 0x145a39fc115021e 0x1b4c2e347458782)) (q (w 0x23e20eec4ff03ba 0x3aa102c44f040a 0xa543f080c9172e 0x7f46224757948a) (w 0x32414a88768ebb 0x1d7e1a188b11dde 0x2e2a116c22d0461 0x1d9624485ab0402))) (q (q (w 0xbf617f82fd0615 0xbfe27f8bf10629 0x1fac5328f1d19d1 0xc2e1e8887f10ea) (w 0x1c2c3558eb70d51 0xd241e880fb0616 0x299435a886c81f7 0x1a12185c6f11126)) (q (w 0x20e44318b8108e2 0x2a1a238c62b0bf2 0x13140d145f9871e 0xbcc24246ab8a26) (w 0x152a35ac44302ca 0x1da65328db11a5e 0x26823bec44f17ed 0x29941924783834e)))) (q (q (q (w 0x21dc43a87eb148a 0x7fc18b432590fe 0x1ac66c786b08f2f 0x37323d2c4eb1b5d) (w 0xd401847af80a2 0x1ebe02687ae8063 0x1e5a234c22108d1 0x8f23cbc7d105e2)) (q (w 0x5923d9c24d1e5e 0x13e6199833909f2 0xbcc199821904c9 0x365a3e1cbd715ca) (w 0x102c50c8d790542 0x1bb41df82e30086 0x1e643f587fd069a 0x8841fd81648543))) (q (q (w 0x26e03b809a877f 0x3e0a312c2f50c49 0x44431247d386ee 0x88424482748c4b) (w 0x13e627c823c8faf 0x1f7e1e3865f1535 0x29d454b820917d5 0x1bc42d38bd10e9a)) (q (w 0x7bc2dd42098e1e 0x18d45e286e30c6a 0xe822ddc6e30712 0x7b412143a18972) (w 0x9ee13d820c8973 0xd7e334835f0d49 0x1b441cc81f70625 0x19a42c6841f1276))))) (q (q (q (q (w 0x3c22004c0090dfe 0x10a210ec3fb043a 0x163600a801b003e 0x15662ac85498a92) (w 0x25a352c57b1931 0x37ec0f584250546 0x15ec22e84cb1a22 0xa8e14f89a2812f)) (q (w 0x156416d442580c6 0x132e24286a285b7 0x1a9a368c3a10a21 0x1f9e0a9863f0596) (w 0x1bfc2be895b1c31 0x182e30589d48fd3 0x198c6238b5f0535 0x138c04d81988537))) (q (q (w 0x1274760855b1156 0x15f405d8be10cf2 0x1bc2ae82428137 0x17741b0841e8177) (w 0x256c2618af51d66 0x1bfc27586e50fd2 0x130c3f441998afa 0xd8627586e50ece)) (q (w 0x1894027441f8afa 0x13e1f081d50d3e 0x8a2218c1d50861 0x8a657a84ff1c46) (w 0x18963378adb1155 0x5400f801b01e9 0x12745f08481002b 0xe540c980148037)))) (q (q (q (w 0x3aec2de835b0766 0x7540b48cb30862 0x1ba00ac2d300ca 0x13642c6401f8436) (w 0xfec16989f51766 0x1a8a037c6631066 0x16320b4c4dd0c8a 0x151c2c6435b8b7a)) (q (w 0x13dc2de859f09b2 0x2fb42c6439583aa 0x71c4c285790903 0x2fb46cd835a893b) (w 0x15e42c1858c8c8b 0x2fbc0b3858c8b07 0x3aea0b3c1d517da 0x10c435d8245156e))) (q (q (w 0x16f42c183fb05a6 0x171a1cac1d5072a 0x1ac07a45838aba 0x19e617a866f871e) (w 0x200608880d9040d 0xe8a40dc78f1ea9 0xe9c1194821869e 0xe9e1a883a28467)) (q (w 0xc740488cc91035 0xd8637f83609037 0x208e0fa87b910a9 0x98a281c5031445) (w 0x1ac21442638a4e 0x27a408b89928a4f 0x6f445148258b0a 0x70c41241cd839a))))))) (q (q (q (q (q (w 0x208e4118636904b 0x7400980190851 0x660d98af28027 0x116408282130b6d) (w 0x1c8e39188e4803b 0xb72416c1c91651 0x108c12142dd8396 0x1bbc4d443318662)) (q (w 0xafc61044238dd6 0x1e22418c1cf085e 0x2afc40883751f7e 0x47c23484f8906b) (w 0x12242d580c10442 0x16fc0218a46906f 0x19bc24283be8b7f 0x3494701811107d6))) (q (q (w 0x198c1fd82211492 0x13541658168877f 0x17a436687610aca 0xfec33186fd0442) (w 0x43c33745658ee6 0x1bc04d410f829a 0x1fc471409b8eee 0x1b3637e8d5680ff)) (q (w 0xb6e2be876f05b5 0x13e241cc78f1f49 0x9d4127805100b2 0x88437e85ab0912) (w 0x1b342428b5c80a3 0x1bf42c283ed07ea 0x1dcc41983fb0cc6 0x9d648c855a849f)))) (q (q (q (w 0x398a1f6c1ab125d 0x2f1c2c643f58c8e 0x2db2366c6cf0e3e 0x19446746cf85de) (w 0x47c19d4855933a 0x21b603288da90d7 0x26f2437c37719e9 0x182c2c6486d90da)) (q (w 0x182e33187731066 0x21c61a683431339 0x128c781836d0631 0x157c71184fd0192) (w 0x98e17082628633 0xb5c43c854906d5 0x1d1449542d78dfe 0x48c214436b9362))) (q (q (w 0x844ca89a68a93 0x233c3ab8991090e 0x4c275895b135e 0x33e4386819e890f) (w 0xdfc2438517076e 0x130c22b80f709d6 0xd3436f86ff0dca 0x2394531836a890f)) (q (w 0x254422b80f7090e 0x121e37f86e50986 0x662112c2250d89 0x22da0ccc0130eee) (w 0xbac0778617052a 0x71405042eb8aae 0x48c2ca844f116e 0x13143f884668143))))) (q (q (q (q (w 0x1fac3cc8486838b 0xd34385887f10ee 0x3fc4e244878dbe 0x4dc10988388abf) (w 0x127c2db80d10196 0x268c3fe879906fe 0x27dc4f889f313f2 0x121c385852110fe)) (q (w 0x114c28a80f7069a 0x130c4a886df1cf2 0x13ac2888e3b08ce 0x121e21180910dfe) (w 0x2d8c620841b0175 0x14b41488011045a 0x17741b0876112ce 0x157c3bb801b07fa))) (q (q (w 0x119c2618515090e 0x1bfc27585111c76 0xcf46f140118026 0x33e4385870d10ee) (w 0x237403c837f0dd6 0x342c36f84eb11ca 0x1f840fa827c8037 0xbac29d87b711f6)) (q (w 0x1e6452288930776 0x21d415b82b9076e 0x24fc579887f10ee 0x1bac1bf81ad0e16) (w 0x27dc4f889f9123a 0x157c410801b0a42 0x4ac1ae83fd0046 0xc746858d4b0d8a)))) (w 0x141c36f89510022 0x98473c84530a2a 0x144471d84670986 0x8c6ff09d6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,284377893859581741964303672503540174671538277199265798),(4,77077913299463870182866996),(5,548888),(6,28317910084321058956377862563986749229162681122820),(8,9408920467961177366581),(9,163),(10,77380661429853469254533273),(11,702645114753835061),(12,2393611566754480984215659036778513),(14,933438225492844780379464523783),(15,6457112610508662448260),(16,84122438516868),(19,1459208065542299657),(23,869299743725125656),(24,14429528197),(25,7932924201697455186054),(27,544755279439118145865691381904),(28,76170849999819739010375733),(29,169909394450195031169730728657500720390949696107524479524557668396),(30,896314743211597958),(31,963876433397727286),(33,11437260579666835972103),(34,108203214755541699262603271),(35,32039153918684608174850087),(36,130868802688602808906743815),(39,140200686051481),(40,1148544913942167735),(41,1085498367919267985),(42,14765039668),(45,9408924972111030304974),(49,16980123703),(50,12953264180),(51,100609676443681),(52,9731907717),(53,10268778629),(54,10268844169),(55,1153061708514517185),(56,64684652301559051003068440),(57,386578382959305066761281567924922548912145),(58,8560329707621518287023),(60,860288144343277592),(61,933445177628094913627862523957),(62,923324795566891141),(63,131951596740632),(64,9076843046387410673871),(67,389300641935232441916208542080267184160785),(68,370272078236985594391291418254612587675654),(70,103364361756724),(72,1491011),(73,1139536064412196919),(74,932332544510337159),(75,77380144857963514522362009),(76,124826276857169123924754470),(77,1148544913002471577),(79,12913148744694349021214),(80,326706799465733981179963157039974171050000),(83,8892123361184792559752),(84,7674638256168252833927),(89,130869245478019521155612691),(90,1040449723704950919),(91,107598678058756988312461357),(92,8523427206779433664659),(94,7896026205551691227270),(95,1085494519158989007),(96,8560329705974398378119),(97,100067571884085),(98,129757876101284),(99,17047003262),(106,3456759802112935742742643007632586147346186261),(108,84122639949876),(110,131951932645510),(111,10000425012),(112,314474552120375782776435376159),(113,86321931657268),(115,84122639835188),(117,10268876852),(118,990892534208340020),(120,10537312308),(121,10000310324),(122,80273342496821),(124,51513548157273642612160143722333495302),(125,38387748699819009057742873),(127,12885827648),(129,28317776302992558027903688022739890441053253287940),(132,589386673847065438610858665177499052711982),(135,5903674260050582601781),(144,824246153117728854),(147,104465886863495),(150,118210252169351),(151,139104395452569),(152,9076667382909312974900),(154,792301272474878625565158596629),(159,118209782014004),(160,8560081973906408415381),(167,96718751334932021088870425),(168,1031441972680376372),(169,16175145189),(170,125354526973976),(171,1139516818797813813),(172,8191345248066774179987),(174,8080520668986331078804),(175,1085494519158907076),(176,1711437685778645052),(177,131402243891334),(178,127555161342088),(179,9445818451459939999897),(180,9445818464105129181357),(181,38387231988296573545340957),(185,708130115659372115451963482134),(186,7708078258839841491549495354630173),(187,3837341632337058996253),(188,224307217989731),(189,628947897750361596845895303334),(190,9335137986465241940033),(191,96716463925156082155233305),(193,139102583488540),(195,14093884496544566468639),(200,703178657696796512912113115156),(201,1153061708514320544),(203,115466288296759797763022903),(204,1148544363246657588),(206,37782769078488709202173981),(207,1032505465981772407868576161845),(208,6287809451250353056671672226193427),(210,9408807838933467668613),(212,138548733771828),(218,96718234826097957221376017),(220,38387674885799675508809753),(223,2072663),(224,594280133237073751563085217816),(226,69521425910060841983803551),(230,88521222373392),(232,7932789082711437377590),(237,216060880781411),(238,343044507402265589730453328231916297682997),(239,140203907580111),(240,1612349146651205670),(241,911162256478245238451405856785),(242,1085493419445878836),(243,108311694327940),(244,1139543211238670422),(245,118210788843673),(249,1315079681447600132),(250,1315106069726666756),(251,11611185204),(252,132506655170733),(253,309520676970239235681419517981),(254,11074052148),(255,15369281588),(256,15369281669),(257,11363487113620989648921),(258,940903647243302001817854836796),(259,9076662876008936013876),(260,34897343597550057887119129673395410492580658888748),(261,38388006927208945736409119),(262,1026915284114505781),(264,8620969961438410917737639629439023),(266,32038674285319895036256262),(267,314474552895139031673011953689),(268,12282355879),(269,11745419399),(270,1108018014988288175),(271,12282290311),(272,15503646887),(273,15503515783),(274,8855405529915918024756),(275,711638567696916533),(276,72543297737239644012068916),(277,91819959591047),(279,106113409425558),(280,1035927981531652230),(281,139100503253044),(282,11208532105),(283,1753113),(284,140200686117036),(285,314471832664470946167356907549),(286,127554490237064),(287,15637815461),(288,118210453250183),(289,96768164659336),(290,127555161342116),(291,1044931881714614408),(292,1950088878778253332),(293,63473212974265539158703144723340951583),(294,127555161325704),(295,1148550411634098335),(296,2654369087968549681109046117004307200334358409932783632390),(297,1806001728584532012),(299,30830043591088597041725444),(300,13577312602189103489072),(301,1044962122311188663),(302,63473212966842433723160133025906655248),(303,84121834528820),(304,126457864577158),(305,124828195341077384589451355),(306,102266259734690),(310,7708107968796210795440332832440365),(312,111225861386503992262369317),(313,633902074024950218950148726942),(314,72544072572557129340297268),(316,14362542104),(317,1026924629963341877),(321,41875144485144063628145144922815725621),(322,1148550411634532514),(325,70622499146272974635121726990330511407),(326,115465624213968196416708655),(330,126035977494082992298827836),(331,108203214755541697383882799),(332,38388006882151508784439321),(333,633902378396466153429482995874),(334,140203907473598),(335,16980123831),(336,71946818293842180115027956176467173423),(337,139101173514294),(338,3210026233041367851037),(339,1365185175439756402694),(340,3568467723282840320816753676370588392608956448),(341,1031445275376517253),(344,2576138394884560044429112944885777),(349,1144045712428351679),(350,1139536064412303415),(351,12953460911),(352,16174686383),(353,7261417112660377793911753280249916),(354,93697654667361212768378933),(355,12953460909),(356,139102583791702),(357,16174686381),(358,14093884494345342001211),(359,103364361871412),(360,14020088513049668362285),(361,16174817457),(362,16174686353),(363,9408979020803647135906),(364,139102583701558),(365,9408979023551956369570),(366,86321931550772),(367,5756068781163868618805),(374,12282388532),(375,12550823988),(376,12013690932),(379,9076816011044274528403),(380,1387199404939075637),(381,14698094644),(382,309519165776233356085137137684),(383,940897905030126268668122660916),(385,11363464596172608667668),(389,562187348275293266236191923118097965006898),(390,14429692057),(391,15089999660526313381934),(392,103914923008052),(393,103366039732276),(394,103366039601204),(395,97867541938228),(396,93096623288843112806801461),(397,103365100077108),(402,513166913346801676601667948582424908587030),(403,106115153920072),(405,1396146124611698710),(406,348491185552425198702022601020603205074997),(407,9408969986661927780404),(408,57733181580107307937882248),(409,104465886920854),(413,1107989974219931700),(415,292173496529775498564542390301),(416,93091900066591091609247764),(418,1286291),(421,2576153250165031459983562138394644),(427,33854018585813373099032620),(428,130870721258093759498174490),(429,1153054010389414048),(430,7181353014),(431,77380661380308927027732656),(434,76473634906643487138431029),(435,968380033428299924),(436,1108009767241474203),(437,767598993398897971820948267030),(455,10268778631),(456,64986884071754269598146717),(457,348491518001465399547181101263222794846261),(458,77380624486820228376068249),(459,1139514621251829812),(460,106115557072948),(461,106115556941876),(462,124826276897675129070723119),(463,3121511),(464,9445818463005751959728),(465,105563317280792),(466,309520072839492420532810653728),(467,105563317346361),(468,16979828788),(469,126035128867289459990233148),(470,96718677764131257143500817),(471,8707908163813708087502),(473,9298010295745312423989),(474,287228385649131817761157406740),(477,14352044306644888551455),(479,77077913371508268000813109),(482,2576168112700828914875934930763838),(487,111225344855152481691770897),(490,262462633466165444101101944862),(491,130857387729079),(492,9298203975269038915689),(493,933445177628144475216412164125),(494,1139536064413089878),(497,869282149525799048),(498,64684652513255174208929847),(499,421967749342159459622661977496996930535428),(500,860288145685758111),(502,35667148894162008299266077),(503,1153054008711561376),(506,1148557008570122445),(507,864796144030818462),(508,16980517093),(509,16175145191),(519,64684652612338216114045014),(522,762635747376518423623556849717),(524,5152182697260149988038649223512092),(526,90170222338100),(527,9445881518899636920510),(528,314474553079768619039928582175),(529,15436529783),(530,16980123720),(531,125354795409436),(532,9798992004),(536,1153027620096835737),(537,51510688419232639882833980058625302578),(538,4353940567533753491512),(539,13208440776058102145091),(540,93394205601230858849075253),(541,933445177628094913627862581301),(542,135801968304254),(543,1135037412252459180),(544,886403455877005073692398051398),(545,968374537145335961),(547,107599010100150317097787465),(548,1459208065542299652),(550,119860593139845),(552,125358017388676),(555,17114521750),(557,12027664488512367419398),(559,14093884496544365289527),(560,1035946124547383446),(562,4706091024657542326580500145471650),(563,126457663250566),(564,8523364136589280223366),(565,684591678346534936),(568,124523971615292470328074313),(570,123315119551120690450546719),(572,8191345281055680061594),(573,106115154288692),(574,9076766458802043297844),(575,932334193106534532),(576,9445818453110684221600),(577,127008492937366),(578,132503634845858),(580,15638257893),(582,37783433336941040001228877),(583,933444573054567718107344601165),(584,21103989439369757241511498303222071326),(585,103366375186484),(586,120960105152660),(588,126035128835749417312296977),(590,1153054010187980959),(591,11363757335096324431892),(592,125906363514932),(594,1157542764931891358),(595,125908846583941),(596,9445881514498905792647),(597,126035128867268016493469716),(598,1139528360516042825),(599,6752310062980900307046),(600,115457101804705240333557807),(602,1720444885033148487),(604,96768164429861),(605,17047404663),(606,562167574183416813526562373224940314279966),(607,9445872484210107981972),(608,17046683673),(610,15436669071),(611,93696436785893249061896214),(612,314471832996687984827935481873),(613,77380144857966262831497378),(617,7564011834922329342097),(618,140202699489366),(626,12214526006),(628,1801489334743490578),(630,14161658060),(632,1108003719927660679),(634,309517654655852331994207158325),(635,1153043564357755033),(636,9076843019995104592008),(637,4686036001856426573880),(641,1711506409751666741),(644,2576175538829796654158257865637944),(645,1044961019443855493),(646,1085495068914720932),(647,968374535937269896),(649,122060220711062),(651,1396149973036736534),(652,38388006967746293205008432),(653,81922609283096),(659,84122438541446),(660,7785350241959946649652),(664,172884213855163229083058753705734876659768),(665,1026920777309954073),(666,1153042464778739857),(667,13909417057452846129197),(668,74356059173765447081541684),(674,486445391383396408),(676,968361341193601156),(677,124826276857169123924820030),(679,34894767858756870447681648983888226573354873077804),(680,9335047910074916995096),(684,16980353230),(685,8855477608954727702660),(686,15369347237),(687,16107700288),(688,11363487112521276694548),(690,9408924972107942871126),(695,33853944789819433645621292),(699,801724854700613693),(700,140752186507423),(705,1062977070778040493),(707,139104395829436),(708,86321931665544),(709,140202430685341),(710,14631420108),(711,9408879927314166833284),(712,1035947775090065607),(714,131951194325124),(720,38387896246749454301323311),(724,126035202730826948493983789),(726,15436906723),(729,8376944686985294753913264056713253),(733,37783433336941040000999469),(734,140753663271072),(735,15569100425076503877217663875471644715260183927296890071302148),(736,74357719601440902302318798),(737,38388006981259841067778104),(738,125907839557718),(742,132506520756417),(748,93091309770781282659573780),(749,3457034776187503949472316077987676168581726228),(752,38388006945228841804013597),(753,38388006981259841067515960),(754,824242854582845526),(755,14429905055),(757,8892375605649576943782),(759,13208440776058035019846),(760,17114833115),(764,689133215419990046),(766,9445881516150925058238),(769,111225787599526599590420497),(773,1148550411634647246),(774,567611759503734256304188192348828246310941),(775,37781219506949420338094105),(776,314474553079813667132507963450),(778,5152356025789135599794852580524088),(779,125908846616709),(782,7748672788608087735567183300198447),(784,93091014645394101443600404),(785,945894393560867997995703713862),(786,9445881515601169055934),(787,76473819180403598176731188),(790,111234310058345647269781549),(795,7708216907519667890909367100678188),(796,13429788193594314162220),(798,21104030021522241047149952915779026975),(801,309511306356250648310832168991),(802,140753663352992),(804,314474552821352054828417941533),(805,131949717749847),(806,945879886450947027661186392089),(807,881489780646695517812570234948),(808,1135039063399170220),(809,1135037413527748797),(816,1139543211775336593),(819,314471832996688005721206800440),(821,125906027847732),(822,77380144848943670346776751),(823,84122438541365),(824,59489565191378213216596881087583076424),(826,127558717841460),(827,1044961022799544372),(828,824257148368265269),(829,1144045712428351662),(832,309520677413136750328389279769),(833,1711436585125765173),(835,2576175538829796663166556833333304),(838,4686036005155766779960),(839,121509860540440),(840,118210453495967),(842,7261870192367526728186649626689543),(843,10603913246),(844,851262250169065525),(845,1720444884026351671),(846,7261652348470038079608838326902882),(847,12953264261),(848,1085495066498482312),(850,1153054010523705551),(852,11437508280944943357974),(853,69521425950588288814538902),(855,981897982155882520),(856,100616052613256),(857,37782916828106974120345656),(858,596757224566015142690764824712),(859,9298019304593834606645),(861,12953510041),(863,83571205922840),(865,130568490055422470280331314),(866,1080982120351064196),(867,113945944467105218839371798),(868,4361032535711079418520640812392479),(870,1148555909192671436),(871,9076816018191838306356),(872,5192905997880644530527274253541552),(876,7932955736241568268447),(882,135254830145734),(883,135254628819094),(891,1035946124748710041),(892,945869181647101976),(893,963854438668640309),(904,93697543986897870022697013),(905,1022576255735541137062188507191),(907,14093884494344268242975),(909,87971199107217),(913,869278299288158232),(914,9335137989766461898914),(916,84122639843460),(917,13758570629),(918,120960373170310),(921,93091568007182265675358227),(922,8117274542246364086333),(923,8523395679379462021252),(924,15301640279),(926,100615582834820),(927,87421443301508),(929,819742003801809029),(933,945896811412502722554310058062),(936,1720444884026638398),(937,11437553318590417379350),(940,968374535937269895),(941,33854018585804027250196524),(942,100615582687284),(943,309520677302456290834404270133),(946,15504023685),(947,1153061708313116862),(948,1022603457747123634779745738814),(950,9372053975568166846516),(952,7748821399743546596133909719121975),(954,140202094542912),(958,1031442522436575284),(961,467989998468067308867347267640),(962,93696436745360301518741529),(963,1553778156534546436),(964,1787965337157812228),(965,9335020860989026484277),(966,1751958533056086060),(967,1823994134176776196),(968,3318039),(969,1842008532686258180),(970,1085473623941308468),(971,9933316148),(972,3547445),(973,1416267478904535608509807320489457853118267421),(974,1769972931565568044),(975,3318031),(976,3547409),(977,517250301749840556949004035212400900128814),(978,1108011966599970950),(979,16980295752),(980,9076667379610442629270),(981,93091568047717962198982676),(982,3547417),(983,135254359744647),(984,3547421),(985,8560325178182092259462),(986,3547423),(988,3252517),(989,1135037413527888044),(990,3186983),(992,139104395911356),(993,1148518521837469846),(994,14499618272979467206722),(995,1134975281590091806),(996,1783483730447679532),(997,1787978535861379090),(998,1819512527466643500),(999,1842030525603495980),(1000,15302025268),(1001,93091900318794869966807060),(1002,74356280534688833165500468),(1003,127008962560183),(1005,51180267763613152794333976917988253716),(1006,3121461),(1007,115457101809206639930646575),(1009,1108003719926767639),(1011,1153054011127627949),(1012,1148544363246797006),(1013,3547447),(1015,93694961046367352297766943),(1017,1148518521434718260),(1020,398652360241684115278189232176),(1021,9076834030386962129033),(1022,3547457),(1023,3252551),(1024,9076662876009137332276),(1025,3318085),(1028,12728730841903350251586),(1029,3318087),(1030,126035018231867610875183154),(1031,3285353),(1032,14610298737421724516418),(1033,968382783818088601),(1034,11437553313092724842521),(1035,126456051867702),(1037,239480746170416212319276403217827048128061807769206788),(1038,37783433354930146722947097),(1039,69827310379055),(1040,105563317280821),(1041,63140865403075183619957403319705837572),(1042,9408920467958559662233),(1043,262472003637517751443241058334),(1045,1580821747216007212),(1046,869281050014056581),(1048,1153027620230938781),(1049,140203907670235),(1050,9683608108582169031626076238069427693309361438724),(1051,9076838541687533265049),(1053,3416421),(1054,3449189),(1055,1139545961024643222),(1056,15436791927),(1057,2535603293493525574025291447631910),(1059,3449191),(1060,3481959),(1061,93696104744499372399779865),(1064,1085494519158644788),(1066,819690320177823768),(1067,140200551833772),(1068,940927521831035310835316924436),(1070,126454307037212),(1071,684627416702812184),(1075,14093884491595489222703),(1076,3481969),(1077,9076766462650870865972),(1078,1026875694917255192),(1079,14020088509750529450037),(1080,105565330546741),(1088,38388006967746293204910118),(1089,11806208971939372064785),(1091,12885426201),(1092,139102650900633),(1094,1143998427991883804),(1097,3383655),(1101,14094147732),(1106,9408974517204690960591),(1108,762606125262424594248332877869),(1109,131956026753228),(1111,113945944480637461352546351),(1112,468407350286786580),(1123,1148557009308385490),(1126,1035927981531652233),(1130,314471832664470946167356915743),(1136,9408695262138332397718),(1141,115463853326510728799461423),(1142,7084373967159050666048),(1143,34897343597547565584627032955580259486736526458924),(1144,968374536339898420),(1147,8191322751509583790132),(1154,14020088509750731038780),(1158,100065759141941),(1159,1135028606494810165),(1170,139102583783488),(1171,105565330546713),(1175,35667148894162008299274269),(1177,314471832664470948366917042207),(1179,35062685984358542472372253),(1180,135800693096500),(1182,314468810017930061362114166815),(1183,292188911957334103418732937248),(1184,93091900048575593386844185),(1185,1134992872366907445),(1186,119860593524808),(1187,138546787024920),(1188,314470019275912684102266372134),(1190,626473226597592412882832957588),(1191,140754468692183),(1192,1148557009711120606),(1194,9224480048822248685746),(1196,88520953937948),(1197,140202162667655),(1198,14832746568),(1199,14698127508),(1201,314471831225602389870454767636),(1202,76774537867159927188332597),(1206,13208949690512576405571),(1207,7268841412844082880644),(1209,14020088509751603200051),(1212,314473646274561299195126587417),(1218,1153039715865460895),(1219,15435874329),(1220,139103657238630),(1222,14093884496544566591535),(1223,1040449725516660871),(1224,140202162200723),(1226,125908510998661),(1229,16912449623),(1238,767561212105392368128266330137),(1242,14362542152),(1249,9445881521099398504638),(1254,4686035992508094652447),(1257,1135039063399170237),(1259,118209782268051),(1262,1153061709319733421),(1263,138003139313814),(1265,1153060608935755924),(1266,108312164221061),(1267,76775644847480476873769104),(1269,2576175538829464527169595507990557),(1288,16107995241),(1298,9076622330418150146100),(1300,633901471333153050184327233708),(1304,96716463916146683877253149),(1305,103364831682612),(1306,14093884498194169839678),(1307,14093884498192558907423),(1308,5903647235698736742416),(1309,314474552120375780576875241489),(1310,116009483796532),(1313,3383607),(1314,3416445),(1315,419247151880939454853340902423288399151110),(1316,1071984270166614182),(1317,14093884498193834369086),(1319,139103523487844),(1320,120960708714548),(1321,968387732627185817),(1323,16846127252),(1324,1153060608667254932),(1326,93694961032856553415680031),(1328,1040449725315604633),(1330,3383679),(1332,117655328333910),(1334,8154032906458754416696),(1336,11363757329598631878676),(1338,108203214782563847118823494),(1340,1148538865956954265),(1341,120960373170228),(1342,869298643609600052),(1343,96718234826099057001496593),(1346,886400735498763035597200941135),(1347,689133215487098910),(1349,118211459932317),(1350,1148518521434792086),(1351,4340727844093414899406471864746016),(1352,1387138925356941332),(1353,7932987261437885997188),(1354,14020088513050675093573),(1356,1108003719927292057),(1357,14093884498194169970750),(1358,1035946124077375622),(1359,16980304068),(1360,14093884496543291547703),(1362,11363757329598631878681),(1363,2341885167584851268079531367558193035520387233285576736772),(1366,139104395968717),(1372,14429691956),(1373,819739254820618292),(1375,262470492037476332793191841836),(1376,9371914347487110922366),(1377,12617670708),(1378,21104029996757999467943174895263260718),(1380,72544072541029185182908548),(1382,3088693),(1385,1139542661549727878),(1386,1107989974219931795),(1387,87421443293332),(1388,7084410015748688412725),(1390,16979828883),(1391,13758529669),(1392,3416373),(1394,1148522920622260386),(1396,1040449725516685447),(1397,963858841211682880),(1398,1139548159645024417),(1399,1040437629077045423),(1401,292188911957334104518513066016),(1402,896305396288897076),(1403,2393611569476002937898222418657297),(1407,116010759012502),(1408,1108007568822427783),(1409,8523422702630050873492),(1410,93091014645394101443641389),(1411,13154623641),(1412,17114833084),(1413,38388006967746293205024828),(1414,38388006967746293205024816),(1415,11363446580124563382292),(1416,14094442994028134785086),(1417,140743864459297),(1421,11437373174605322559519),(1423,11400650854583918886972),(1425,125359560491140),(1426,93696436785893249061896230),(1427,2576175539735826751410799204630559),(1428,720662262310830213),(1432,7896071240446439505981),(1433,125354258882692),(1436,93091568025198314727579684),(1437,2576170584953465835903058050564126),(1440,93696104730989123407880230),(1442,11437553318590417379366),(1443,2352920464969228040671787516952596),(1445,106113676853272),(1448,14020097521899197399100),(1450,968358592548855860),(1451,8855464076159572877366),(1456,106113140949128),(1458,2535603292888877994092713793224736),(1459,940927521757234823741596647469),(1461,1080989263283986504),(1464,11437553330685045284895),(1465,103366375276596),(1467,17047142519),(1468,14362787959),(1469,127004800778294),(1472,13134644792563942072388),(1473,869299192425062449),(1474,1720444882952634419),(1475,77380587633869427754893472),(1478,1031445275578392782),(1479,8117414157133750182035),(1481,1126035161940942995),(1484,84122572750881),(1485,93696104744499372399837215),(1486,2352920464969264934159934936088608),(1487,14020088513050473963612),(1489,14020088513050473570349),(1490,7084252354570109820981),(1491,76169411045731338307141684),(1493,103366039478324),(1494,990910129414660256),(1496,14093884498192089227295),(1499,14093884496544566927454),(1500,11843381719552337100862),(1503,1144019871287582878),(1505,122060219670551),(1507,127008023134415),(1508,14093884494345342033979),(1510,8322375767),(1512,314470321470415540720478142508),(1516,140752254001312),(1517,16980304005),(1518,792374714829082662683344609305),(1519,14093884498192089145375),(1521,77378373745326065200660625),(1522,115461875507252),(1524,1153039716066787487),(1529,13577312602188096593959),(1531,118210654576692),(1532,1026940575902449812),(1533,1107986125392363572),(1535,1135011021691519029),(1536,1044962119425319062),(1538,6420241645857945133211),(1539,1139516820879081524),(1540,13825777797),(1541,68916889231285581740482612),(1542,9076843046387410083975),(1544,801736402056486964),(1547,139102650572852),(1549,97867541979188),(1554,9371810785588952809630),(1555,314474553190408551085539557407),(1558,135802303840308),(1561,7748560361895811629207),(1566,77380587593326032367927348),(1568,68916520053189935857958965),(1570,100616321048628),(1572,1801492083522560018),(1573,96716463925153882997776413),(1574,519972560685220444057103921903401056059422),(1576,16980263060),(1580,122060220457095),(1587,9297978754048064987190),(1589,9298194926832661831741),(1590,1134992872836702269),(1594,9297875169613139968124),(1595,38385793119740276307787798),(1596,122060220211335),(1600,1144014365272825887),(1601,38388006927208945669283871),(1603,1080989267109158966),(1604,139653278580841),(1605,125354929627166),(1606,15301746793),(1607,125356540239926),(1608,1135039062794535017),(1610,127008022716563),(1611,16913301621),(1613,2576128491667288936085707345477676),(1614,15369609364),(1616,819741998432395327),(1619,14647012062339038109700),(1621,138553766936681),(1635,106113676853276),(1638,1139543212379906212),(1644,9335133483415370596380),(1647,886403455877045606638934573126),(1654,1711506404651393084),(1655,14020097521898996146236),(1656,15302434957),(1661,1144046262788145329),(1662,14093884496544902029359),(1663,1139543212446818480),(1668,13134604256868827963428),(1669,122060220588185),(1670,14020088509750529499195),(1671,108203214755541699464142895),(1674,107598678076773038438522948),(1676,107598678058756989990314020),(1677,59489565169092874325779411905010057288),(1678,120960709066900),(1679,96718751605150747711701024),(1680,108312969494662),(1681,96718677547955176494858271),(1685,117653516066873),(1689,1108003717846917273),(1690,13134604256868827963460),(1691,14093884494345342009403),(1696,38387896242220013063675951),(1697,124826276740054089982205983),(1700,125358419640452),(1702,2576175539735826751410799204818976),(1703,32947139713126520039424028),(1704,609133602644441514852582883474),(1711,17047535735),(1714,9371806280889344049310),(1716,17046896766),(1720,4686036006804967112760),(1722,130307430326404),(1728,14020088513050138124341),(1729,38388006967746290789105719),(1732,122406174444905658178387972),(1739,29233467219286267020100236437038176639956897906694),(1742,1139548160853377244),(1743,16980148372),(1747,8191322730618124664967),(1748,32039965719552235623956508),(1749,67103316016394208050987140),(1750,1108011966868938886),(1752,14093884491596093440062),(1755,14905446628856040955950),(1759,87971199090823),(1765,14093884498192559169598),(1768,14765711556),(1769,933445177517486532621052477519),(1770,16980304020),(1774,107598678099293235598630948),(1776,9224480049372071608498),(1777,14765670533),(1780,1873562323957645368),(1781,93697322468302865973043250),(1783,120960373203077),(1785,1400684363083743288),(1788,2393485283571957786742675004956694),(1791,9445881521099398504670),(1793,1040435979809603750),(1795,14094316844858378477599),(1798,118211392774279),(1801,107598678058758090038738980),(1802,1139548160517439645),(1807,1108003719927685270),(1809,14094540948),(1812,140203907080349),(1814,314474553079768622890031177759),(1816,14093884498192558989367),(1820,10872922265),(1821,1108007568553951367),(1824,74357461301979076927676551),(1825,869299743725289634),(1832,7932955736241568268438),(1834,139102650605721),(1836,16980303893),(1840,16980263108),(1842,17114833132),(1843,7896134314484615553175),(1847,9076870068535266394247),(1848,14093884498193834369118),(1849,7261830582517546880698291272990726),(1852,16108011625),(1855,107599010140684363212816420),(1857,999917328065290393),(1858,126035128795205474451865645),(1864,88520954216476),(1866,4686036001856560807992),(1867,117661570228361),(1876,96718751334932021088878623),(1879,32040297616812779986280454),(1885,1153027620231053465),(1887,127008022913159),(1889,5192920853160968421677524556570796),(1894,118208238657683),(1898,76776087812551869449257115),(1899,135254359924889),(1900,117661570228367),(1901,127008022716569),(1902,2150170654704944627616125928456236),(1903,14765670421),(1904,14905541226988472623148),(1905,11806488200064943972400),(1911,1693418338057494584),(1914,141303418421312),(1919,111225861386506744799698991),(1920,100615985504404),(1921,1387141674270367764),(1928,716156463525953590),(1932,648557933122297881),(1933,7748791630851748451635522859499567),(1940,140204712976591),(1948,824242854582845512),(1951,51181200588555842052587914225921458180),(1953,4888635188480499354405059534512278),(1957,139103523455180),(1958,1720444885033402462),(1959,2150098845719558045365482201071620),(1960,1143996227424518168),(1961,1153042461423247455),(1966,111225344864159680141066285),(1968,124807321936022),(1971,15436906601),(1972,11437661439067005837365),(1979,13577312602188096577573),(1982,125358352932996),(1983,10201260056),(1987,1245271),(1991,125908712800453),(1994,1040435979809603719),(1995,116011228913830),(1999,7084369465202650300469),(2007,17046683735),(2008,12885614656),(2011,1148538865218756761),(2014,1365185175439622160390),(2017,131953610006582),(2019,125357211328576),(2021,126456722956352),(2022,139653412798569),(2024,83569930985496),(2026,1080989267780247616),(2029,15435874391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2718164 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97c3be86130f65 0x6e4c880211a42 0x231422781230b29 0x1b6c1c289370382) (w 0x11144a388cf1186 0x21dc30680a08177 0x1c2c15c82b31942 0x1b6c49f8af3074a)) (q (w 0x31b447d89f90362 0x2ec29089f713e6 0x66455c855f074e 0x108c29f89510036) (w 0x2bd411284ff0a02 0x98423b84c30022 0x145473c8467098a 0x1bfc27585111c76))) (q (q (w 0xbe42e440118026 0x6e2448f8f1a3a 0x1c7c29e80c31bc1 0x16ac27586ff0036) (w 0x269c1a684f48037 0x2864d8899d16ae 0x83c3b585df0479 0x1fac28b832b076e)) (q (w 0x1bbc1a1870b10fe 0x151c28284450142 0x1d9460486cd1156 0x156c337872b01d2) (w 0x1b7c04d899115a6 0x2f1c37f86e512b6 0x115c07b801109d6 0x4c37f82da8137)))) (q (q (q (w 0x268c29088ce8143 0x1d7c46d40bb8136 0x2344347837f0036 0x2f1c05088e511c6) (w 0x21fc3cc801109d6 0x243405d86ef0e16 0x11320ccc6df0136 0xdac484858f0b16)) (q (w 0x6943a141c18026 0x167424d8f7d09c6 0x115c2ab801b0a0a 0x1e6400884eb178e) (w 0x2ec377870b10fe 0x6e36f809b121a 0x163c3af876511fd 0x4c37788e9120e))) (q (q (w 0x6f40da8928834b 0x3240d2801b039a 0x212c0e0849f06fe 0x3dc0cc88870406) (w 0x13ac5e380a108ae 0x1e643f587fd0022 0x2ec377870b10fe 0x6e36f809b121a)) (q (w 0x154c619849b0b35 0xedc00d87770c4a 0x1c2c43f87eb0a2e 0x26c48680bb0dde) (w 0x2f1c37f86e50dbe 0x115c07b801109d6 0x2e407a401b8026 0x28442e287651156))))) (q (q (q (q (w 0x141c4ad8bc70036 0x6e009801109d6 0x1be4290895d1bc5 0x13ac22b8bc70d8a) (w 0x6e00d8d0b0022 0x256c3728bc70451 0x6c00984eb0dfe 0x250c49b40118022)) (q (w 0x26c44e3892b1212 0x14844fc401b8dbe 0x286653832a8137 0x208a05cc63f0b05) (w 0x1d0c62040bb948a 0x1eec14083f70862 0x12141af83a102a6 0x66c3b085570e42))) (q (q (w 0x1fa420f866903be 0x1b9422b82d709d6 0x4c3b986450dfe 0x66e00982848333) (w 0x310403b80690145 0x342c24287e703b2 0xfac57283f307c2 0x107c32284570332)) (q (w 0x256c13084c50ee6 0x77c2ab86ff0dca 0x4c275819b0fd2 0x2457a832e80d3) (w 0x77c3b0855700d2 0x1b940cd87e90cd2 0x1bfc008877312b6 0x1c2a004c01309d6)))) (q (q (q (w 0x3a401040119422 0x1a649383a28043 0x1de3628ad501e9 0x28e27580eb1c45) (w 0x22074c37f1749 0x7d439940098afa 0x6661ef812c81eb 0x88435a89d70cdd)) (q (w 0x54c106419b87f6 0x1e240568f3e834b 0x186c22f835c836b 0x4ac46241c18c3e) (w 0x77e1728b46839b 0x732106c2211519 0x11408641cd823e 0x66e009819a808b))) (q (q (w 0x5e16f80170f49 0xfa413282f3066d 0x223447342258026 0x290c7b487688453) (w 0x804123422d8786 0x986323858c84bf 0x163213ecbb90819 0x1912142c4db09be)) (q (w 0x37543e087790302 0xa465328a9a8303 0x163215bcbbf15b1 0x1de4556894f0d4a) (w 0xb6e0e9871a85af 0xb7e37886570789 0xaae06e82ab0851 0x1c0c72087650851)))))) (q (q (q (q (q (w 0x6ec1c842eb89d6 0xbe63818e408377 0xcae2ba857b1719 0x11742148cfb0a15) (w 0x96c06089d70bd2 0x122438385ab0442 0xcf622a857284b7 0x1ca21afc1cf0c89)) (q (w 0x13ac27f8de30482 0x44c33743618a7e 0x1ca21b5c14d028e 0x19121c8c2410d3e) (w 0x1dfc0b343a18efe 0xb1c15f822482cf 0x6ee38381bb0256 0x8963718b1f0681))) (q (q (w 0xde0098c05006d 0xd061bb83890f91 0xf0c3a980fd1035 0xbf418540fd8dea) (w 0x996009826485fb 0xe5a1d2c01314f9 0x4c5f143978026 0xf86009896e878b)) (q (w 0x30421f5c01308fd 0x4c61943f38026 0xff60098daa87ef 0x390a20dc0130c4d) (w 0x4c1f4441f8026 0x11360098f4287d3 0x30f222ac0130e49 0x4c54944578026)))) (q (q (q (w 0x11fe009873688bb 0x1f52243c0130a71 0x4c3ca449b8026 0x136e0098e38898b) (w 0xefa076c01301d9 0x4c23243bf8026 0x137e009883088cb 0x1212198c0130661)) (q (w 0x4c14d44858026 0x132e00984ca8537 0x1592098c0130261 0x4c3e144e38026) (w 0x4e009824e89eb 0x54c10080310499 0x2940b180528063 0x107c13f82810152))) (q (q (w 0x75c1e2842f07be 0xb5a029c77f09c2 0x19ba052c5550656 0xf8c1b380a981b6) (w 0xf412141638232 0x19bc4f384630292 0x29d42368e12807b 0x93e0ea83a08403)) (q (w 0xb8c06680d30019 0x25e3328096801b 0x52c0a380d70cdd 0x414080878881af) (w 0x66409587a4820b 0x6665e480468257 0x217a13fc0ef1329 0x154c2c64367932a))))) (q (q (q (q (w 0x387a1d0c57b0656 0x16421e2c3eb023a 0x70c0f58be9130a 0xf8e1d08d0a87bf) (w 0xfae12288cd0499 0x107e4d485e71245 0x1192061c0c31da9 0x5ec2f482550ce6)) (q (w 0x16ac24487050442 0x25043ee8cee84ab 0x353c397442f8716 0x1132231c70f16a2) (w 0x197c158444d8442 0x1e243c787c91dc2 0x50a02ec05d00c2 0x19e427c40618cde))) (q (q (w 0x1c141fd82210672 0x8606d80208287 0x54c12f408b8116 0x17e4010814681b7) (w 0x172c11f83ae84bf 0x8e211fc4fd0da6 0x3e3c11f4239858e 0x3edc53c8bd9087e)) (q (w 0x51a11fc2c703aa 0xb5403680a70116 0xd14337408b8386 0x2a435842b18b12) (w 0x19ba21fc1c31e02 0x83441244658222 0x6ac070420d822e 0x13f60d9864888db)))) (q (q (q (w 0x9342e382c70ca1 0x74c03686b08a03 0x6dc08780d68a0b 0x3ef459c410f81ca) (w 0x10a2285c2e3060e 0x3abc05045119666 0x28618e80910f92 0xc1a28ac0431d5d)) (q (w 0x3d7209ac6df026a 0x96c12a452d84d6 0x60e0c1890884ab 0x23a212dc2c91375) (w 0x209a164c8f30bce 0xf547a68cfd04b2 0x18bc2a08c4d0c22 0x33c2f086810fa6))) (q (q (w 0x1c3c374834f0dbe 0xf340c683588a73 0x21fc1bb82e50e2e 0x1c3c374887514ca) (w 0x134459d8db0831b 0x22bc40f84b1099e 0x1bac43a8a650c0e 0x2c3c1388302899f)) (q (w 0x152c38a833c84e3 0x195c53283c308be 0x175402385d6867b 0x134610c8334808f) (w 0x9c212dc25b140d 0x96a138c6570a5a 0x6fc517452d9baa 0x216414b83d48a77))))))) (q (q (q (q (q (q (w 0xa5e36f87d31ae2 0x14f636f8973060d 0x13ac5ed8add1591 0x155c6f18ac88aa7) (w 0x23922b2c9d709d6 0x11fa2bec72300c6 0x15fc2ab84eb1bde 0x163e275819e8b07)) (q (w 0x2a7c5ed845d107d 0x12c402345918e0e 0x195c37586bd0d82 0x10a413f88c28963) (w 0x67c09481230716 0x239c38784eb0d56 0x381c71d427f8012 0x13fc2c180dd118a))) (q (q (w 0x244738a711186 0x13ac5e3868f0e06 0x21d4532887f0f32 0x2f1c3478edf0afa) (w 0x1fc36f870b09d6 0x37600488e70dd2 0x20fc588831908a1 0x239407b8e6117b6)) (q (w 0x234403d83c3098e 0x13ac00582e301ba 0x1e643f588dd0e06 0x1c2c43a8a6510fe) (w 0x239c374807f0dbe 0x378c03b40dd8012 0x233c27588d1005e 0x10ec2a988e480ef)))) (q (q (q (w 0x1dc0b583c91186 0x233c2f38ebf118a 0x2c36f870b01ba 0x2447386e900fe) (w 0x23745e3868f0e06 0xa7c01c407789d6 0x237403b8821121a 0x148428e88d911c6)) (q (w 0x18ac13f88da80ef 0x15f45258687076e 0x2314468857f038e 0x237c00586c9045a) (w 0x299443b86570b9e 0x1ba436f870b10ea 0x1da206ec00911ce 0x39845ed83c908ba))) (q (q (w 0x18f42be88e511a2 0x37446785e7118a 0x2c36f870b10ea 0x2447386e909d6) (w 0x64452540dd91b2 0x1ec44498a650c46 0xe2c398888f110a 0x3bc29f84531186)) (q (w 0xe844ca8de30dca 0x239c38784eb0dbe 0xbf423840ef8012 0x1b7c07788db0b4e) (w 0x239c2be870f0cae 0x1b1434888c50012 0xbc0968dad08c2 0x37448687071042))))) (q (q (q (q (w 0x1dc2e7807f11c6 0x3be290851d11b2 0x236c2d3830b08e1 0x3bc0648301132a) (w 0x1c1c38784610d8a 0x2084486857d005e 0x1dc2e7865701ba 0x147446c800911ce)) (q (w 0x1484471807f0dbe 0x3763ba8a0880ef 0x3be4d280091365 0xcc06086d50169) (w 0xfec16986a1048a 0xadc19640338442 0x1f042aa8bdb1882 0x1dc3bc85910302))) (q (q (w 0x27fa05ac5e709d6 0x1212060ca1f0012 0x3df46ce86a70e3a 0x15545ed80a51aea) (w 0x17cc2568779153e 0x15fc64a82ea8323 0xade1ec89b084ff 0xbae5178009140d)) (q (w 0x1f2c62484730e95 0x1dfc663864485fb 0x353c4374301910e 0x24b2196c6df0d06) (w 0x26ea1ecc91f0012 0x17f2238c9c90012 0x155416b4473876e 0x24142b8832c895b)))) (q (q (q (w 0x165636f83770e2e 0x1f1a1afc77f06bd 0x4d2164c2c90302 0xf0c26380431e9e) (w 0x3441a782e30516 0x2451341358196 0xb644d8459b9402 0xe242ec853c85b3)) (q (w 0xd7c53888c28713 0x1c2c43f87990afa 0x2447386e90dbe 0x2344019890d119e) (w 0x1dc29088dd11b2 0xcac23c858c8a7b 0x1a3c2e682650186 0x8740c884eb03f2))) (q (q (w 0x14f40aa80bf0b56 0x234401987030012 0x1dc29088dd11b2 0x21fc13782488187) (w 0x64636f870b1162 0x9260f68ccd11c9 0x6bc2c380371189 0xb54208889f034e)) (q (w 0xa1c47585510596 0x230c75785eb048a 0xdb41b7820f03da 0x2a442b088e50086) (w 0x1ec1e188b1168a 0xfec46f800b05c6 0x1fac3fe807711ba 0x21d4532887f0f32)))))) (q (q (q (q (q (w 0x239c37486df0e16 0xde1a685210012 0x9be1a686df0f55 0xf2417081cd1ca1) (w 0xdfc21d8079060e 0x24473800b0dbe 0xa1e43f8799069a 0x88414380b511c9)) (q (w 0x1b7c3858037119e 0x239c37488dd0e06 0xd341ff85210012 0x3e3c1b48478806f) (w 0x2d66e8832b04ca 0x874275868f03f2 0xdc0aa80bf0b56 0x237446c870300ee))) (q (q (w 0x236a01bc0c30a42 0x188418188590492 0x21fc43b8799148a 0xdec1a6852100ee) (w 0x1a3c10e80b48493 0x55427580bf0b56 0xdc13382490e16 0x1dc36f80c3069a)) (q (w 0x239c37488dd0e06 0xde29088d90012 0x8741d7854d08a9 0xfec05f85ab0c76) (w 0x10c41a40b58e06 0x1cc424b89050ae2 0x34c2f0820b07a2 0x230c5a5839d0716)))) (q (q (q (w 0x1dfc1af86450e1e 0x21d43f58a450afa 0x1b7c385887f10ee 0x239c37488df0016) (w 0x243446780370012 0x237446c88d10066 0x13fa061c0770a42 0x55405f84eb0d1e)) (q (w 0x237403b80c30493 0x148401b80c911b2 0x230c22284be8187 0x7bc59c8387016e) (w 0x23943bd80b511b6 0x21dc29b87991076 0x1ba436f870b10fe 0x1484467800911ce))) (q (q (w 0x92403b8033121a 0x237403b88d10186 0xdc064852111b2 0x14846ea88d8816b) (w 0x312205bc0370192 0x19542d98f4d015e 0x1b641708a49060a 0x94c46282210ade)) (q (w 0xf241de88cf092e 0x360430e84fb076e 0x1c3c1bf843b00f6 0x2c33e80b711ca) (w 0x1dc46e83fb11be 0x21fc3cc87fd006e 0x21d45328877148a 0x239c37486df0e16))))) (q (q (q (q (w 0xd3429088d90012 0x22a477140af816a 0x2de1bd834d0dbe 0xfec46281cd0899) (w 0x159c33088e48187 0x227c1828b850876 0x102c46181af04d2 0x30c1e4816b1266)) (q (w 0x99c1bd80b7119e 0x1ff43cc8a65015e 0x1b7c385887f10ea 0x1ba446e800b00ee) (w 0x148446c800911ce 0x32412480b5069a 0x237403b88d9006e 0x234201bc51d0a42))) (q (q (w 0x11d2057c5210afa 0x125c00e820b0f26 0x178406688c50e62 0x12741c58a7101a6) (w 0x29141af877f1186 0x1c2c43f88770f32 0x2c03b86df0686 0xdc37585ff11be)) (q (w 0x239c057870f11a2 0x2d629088d90012 0x150423a8bd11e99 0x1b7c0b087310c66) (w 0x822061c38b0e1e 0x224c41e84e7088e 0x223c442888b0166 0x34e2d385ff0186)))) (q (q (q (w 0x211c2738bd1008d 0x225444b80b30932 0x1bac2ff80d3113a 0x1ca059c7cf0b4e) (w 0x111c19a8bd104c6 0x20f410780470882 0x222c3d880491126 0x11642d3888f110a)) (q (w 0x1102024c05f0106 0x150444b8abf108e 0x58439880c30c66 0x2cc3c784590092) (w 0x17fc36f87cd0f9e 0x1261c5870f0dd6 0x343c0b8846f0139 0x211c0ca873114ea))) (q (q (w 0x225c3da87a1148a 0x21454d889d112a 0x17fc36f865f07a6 0x17e1c5870f0dd6) (w 0x1634329857b0da1 0x1241aa826480e7 0x2b7c33d80c902d2 0x236c02f807308ee)) (q (w 0x69c5ff80230062 0xfbc215889f0852 0x231407b81251186 0xd7c6d6877f00a6) (w 0x4b4095846109d6 0x2d4467802f0e0e 0x234416980af0e4e 0x173c46f800b00ee)))))))) (q (q (q (q (q (q (q (w 0x236400488e7006e 0x2c4418c40498a42 0x13ac1e180a51e96 0x29943cc807700a7) (w 0x239c3a980f710ea 0x1fac29088d90012 0x1b7c1a6870b10fe 0x12401b85ff0dd6)) (q (w 0x6045ed801680bf 0x5e2e780771baa 0x1c1c29088e5006e 0x2364472805f119e) (w 0x10c153405f8a42 0x1d4c0ba849f1672 0xdfc1a686df0786 0x5ac2ca824a80e7))) (q (q (w 0x2c2f388c50792 0x125c43a8a6511be 0x1c3c6c0837f09f6 0x21dc522800911ce) (w 0x1bac36f834d0e16 0x291402f8073119e 0x21fc43b87eb0f32 0x1b7c024834d0e16)) (q (w 0xdc37585ff11be 0x148446c800911ce 0xd0c29b870a8093 0xbd43d4405f8dbe) (w 0x16ea041c707024a 0xc446d40858b4e 0x4b40418429010a 0x1c3c02f88cf005e)))) (q (q (q (w 0x1dc46882d3015e 0x239c01b86eb0bfe 0x99c29088d90012 0x1c1c00b40318092) (w 0x1243cc80b7119e 0xd34385887f0ffa 0xdc2ff86eb0dbe 0x236400488e70062)) (q (w 0x73419b40178a42 0x1e413682e10792 0x5c472870f16ce 0x291405b88cf0e0e) (w 0x21fc43b87fd0f32 0x124018834d0e16 0x1b7c46c800911ce 0xdc37585ff0a42))) (q (q (w 0x262448040178a3a 0xdd41834031943a 0x2d1201bc6df05ca 0x268a024c3c30a2a) (w 0x27f203bc8fb0aa6 0x2632041ca150012 0x6e434482590922 0x3bfc32d8867078e)) (q (w 0xa8a042c2b30dbe 0x5c44389f902ae 0x1e2c64a891c813b 0x5b411b80af802e) (w 0x1de03b82368167 0x2ce33e80170166 0x2cc0b5867d00ed 0x124059c34f002e))))) (q (q (q (q (w 0x21fc3cc87eb04de 0xd3c36f86e90e16 0x4dc07e80768093 0x21402480d1019e) (w 0x1ff43f58a6510d2 0x1c2c43f887510fa 0xd3c00b86df0dd2 0x2411b40498cfa)) (q (w 0x27e402484c100ef 0x12600b809d13e2 0xce4dc80331345 0x21650280091459) (w 0x6041b6814f015d 0x5c4fb834f0f82 0x1c2c43f87fd046e 0x2be1a786df0dd2))) (q (q (w 0x21400484e303d1 0x27c44fc80af0982 0x12600b8049013a 0x21d4532845f0139) (w 0xd742cd86ef0e16 0x1b7c024861f0c36 0xd947c74049869e 0x2d654f87030b56)) (q (w 0x33fc2bf82d503b1 0x1de425681810c8a 0x13ac2f98a111e96 0x30c2c880b48187) (w 0xffc05ac4eb178e 0x12404e89f113f2 0x5c4f680171396 0x3240c840498a3e)))) (q (q (q (w 0xd3c0318dd5016a 0x5c00489fb0dd2 0x2d405980ae81a7 0x34c4d1809d053e) (w 0x1244f8800913f6 0x12600b89f9002e 0x12602480171369 0x4e204ec4251371)) (q (w 0x1e443a4805d008a 0xa34770825d008e 0x1af436082e70962 0x5ac01b892f081a) (w 0x6c41018bdd0ac2 0x1eb43fe80cf06fa 0x704449887f0f32 0x1b7c385887514ca))) (q (q (w 0x2a1201bc6eb069e 0x117c47787510d72 0x1d02022c3c30382 0x155402ec9f70ef2) (w 0xdb402286571622 0x4d4781828b01ee 0xb8c1e18753016e 0x1e643f587fd10fa)) (q (w 0x141c0e0889310fe 0x1b7c385887514ca 0x11604e86eb069e 0x11c739865d08b5) (w 0x264588805c815f 0x4e407b810d0792 0xc24183802506da 0x299443f87990f5a)))))) (q (q (q (q (q (w 0xd3c36f870b10ea 0x400185070dd6 0x1f3440580ae804b 0x27da02ec79d0f7e) (w 0x101404c80af8592 0x1b041838025035a 0x224c000821500ba 0x9bc3e687910aaa)) (q (w 0x141c0e0887f0f32 0x1b7c385887514ca 0x9604e86eb069e 0xc0c4fb836d0f81) (w 0x9479f81f50962 0x704449878d0f6e 0x9bc43a8a650a0e 0x1c2c43f8799013a))) (q (q (w 0x96375834f0dbe 0x2c3c13881b9015d 0x21a443f8799004a 0xd3c36f870b10fa) (w 0x141c01b80450dd6 0x1512012ce59013a 0x163424584490c72 0x27dc3bc894f0d4a)) (q (w 0x216c32b80010aaa 0x1f3c023805d1006 0x1e6413786210f9a 0x141c0e0889310fe) (w 0x1b7c385887514ca 0x169c04e86eb069e 0x12402280251cb2 0x1ffc4144025802e)))) (q (q (q (w 0x17542598d1b0ae6 0x1d440dc86b90e2a 0x197c14683c70e9a 0x1c2c43a8a651126) (w 0x94375834f0dbe 0x12400b809d0a0e 0x9428f89ec804b 0x2940614025802e)) (q (w 0x5c04e83ff13ee 0xde02480250bf6 0x11647d818113ed 0x147c02ec3f91409) (w 0x17dc2fd8037149e 0x5c4e58049004a 0xde00489fa804b 0x1e9a024cad90725))) (q (q (w 0x9600b8025006e 0x96012801713f1 0x26e448e81bb1345 0xdc4f640af93da) (w 0x242c00488fc8167 0x21fc3cc8388816b 0x14e2069c877148a 0xcc4f840fd954a)) (q (w 0x1c050403393da 0x1b0c3e580a18006 0x1a6c3e787c902f2 0x15045218a65073a) (w 0x1f643cc86310cfe 0x207421788b1044a 0xd3c36f838b154a 0x436171870f0dd2))))) (q (q (q (q (w 0x27b448e827f13dd 0x23ec2c1891c8257 0x5c08689f113da 0x107c4ff410d804a) (w 0x28d4417809e826b 0xddc53283d50f9e 0x178c43a80d30cb6 0x3bbc2e186871ba6)) (q (w 0x4d4095862b0c02 0x272c1a786df021a 0x5c059870f0dd2 0x1c07c409f804a) (w 0x76c3de86c309d2 0x1824427884d101e 0x218405082fc81f3 0x1f3c3e482530d86))) (q (q (w 0xf2c07c86350b62 0x290c532839d189a 0x1f643cc84970a82 0x2a9440e88b1044a) (w 0x272c1a786df0716 0x286171870f0dd2 0x3e600b830113d9 0x27dc07c80a10065)) (q (w 0x5c0598025013e 0x23ec275889a813f 0x33c00b80a193da 0x1aaa04fc09f0192) (w 0x155c5c782ab0252 0x23ec48e8b6b198e 0x3e61b689ed1372 0x1e6433e85cf1e06)))) (q (q (q (w 0x159c6b883b710fe 0x1a1c532870f176e 0x21d444984370cae 0x17ec37586df0e16) (w 0x209c07c8904821b 0x159c0868297096a 0x3f4343848f076e 0x195c6b88bb7086e)) (q (w 0x34c33e85cf0e1e 0x21dc522887f0f32 0x21a443a8a651126 0x1b7c2fd870b10fa) (w 0x34e05986eb069e 0x3e64dc835f11f5 0x1272057c0af11f5 0x3f64dc891d0efe))) (q (q (w 0x34c086c9f713da 0xb8c6a08aa681a7 0x299443f87eb069e 0x10dc5d180af10ea) (w 0x33c068870f0cae 0x5c01280d30196 0x21d44498877148a 0xd3c36f85fb0e16)) (q (w 0x2cc086809f0dd6 0xc9c4d1409f802e 0x18cc68a40af9372 0x147c04f40cb952a) (w 0x3d204fc01713e6 0x1ee440687cb0006 0x18043e787c902f2 0x2e8c3858187065a))))))) (q (q (q (q (q (q (w 0x2b845228875113a 0x290c3f5856b0ae2 0x205414c860f0fca 0xd3c36f82e307a2) (w 0x23ea068c70f0dd2 0x32345b585e10aca 0x26e45bd89a304aa 0x19f43a389ed13e2)) (q (w 0x18ac30085e081a7 0xd3c06880d281eb 0x5c4e5809f004a 0x183c07c89ec81a3) (w 0x3444fb803307a2 0xce04f8025002e 0x2e8c4b6893d176d 0x123c522889314ca))) (q (q (w 0x35c4385887710ea 0x1b7c33e86570bf6 0x3e2068c70f0dd2 0x27b405783d10c1e) (w 0x5c01980d113ee 0xce04f8025069e 0x130204fc0170165 0xcc04f40d18012)) (q (w 0xce28f801713e6 0x27ec48e801313ed 0x324050409f93e2 0x28600b851f019e) (w 0x15c452289cb08c5 0xd2c3fb86190ad6 0xd3c36f814f042e 0x138478c40cf86fe)))) (q (q (q (w 0x167c4d1878112c6 0x6f42bf85e70aae 0x27b448e88fb1516 0xffc39386df019e) (w 0x153a067c74706fe 0x291418188590b6a 0x77c2b58a6515c2 0x2c9c3fa87f7092e)) (q (w 0x85c1e4834b02d6 0xdfc1a786df029e 0x34e0d8870f0dd2 0x27b448e85e71345) (w 0x33c0d8896301a6 0xdfc00b86df1396 0x94019851f0142 0x235c00b851f0166))) (q (q (w 0x3242554017802e 0x961bf862b052a 0x18ac0b0839f0585 0x27b430289fc8067) (w 0x5c508819b0143 0x399c0a140cf9ece 0x1f5c41b84c3140a 0x34e00b870507ae)) (q (w 0x47c38386e707c5 0x5c06780d313fe 0x1c1441b89ec819f 0x181c6468e79002e) (w 0x96a067c0cf0cfa 0x29a07cca0702fa 0x257427f40a785aa 0x13ac5748021178e))))) (q (q (q (q (w 0x26f2086c0a1002e 0xe2c1bf842702ce 0x291a095ca11002e 0x1e64522804316ce) (w 0x28d444e88950fd6 0x2ac08983fd0ace 0x2c36f866f00d6 0xd0c17180170266)) (q (w 0x109a09ac70f0dde 0x5142c481a70c92 0x9a405d4137802e 0x3dc3a98c770fca) (w 0x127c182802b026e 0xd0c17186df0872 0x26f205dca0d0e1e 0x4ac09a80bb16c2))) (q (q (w 0xf44655810d0c0a 0x2a640108c8b1baa 0x323c2758ae9178e 0x246448703019e) (w 0x2ee7b380a1002e 0x2d1402181a104a1 0x1ff43f5839d016e 0x18a40b0888f110a)) (q (w 0xc1418381ed018a 0x1b7c1e1837f0872 0x16bc00b81330016 0x10c2086c70f05c6) (w 0x1dfc26d8ebb0d6e 0x37fa095c01705a6 0x135426c81358536 0x282402d87730b8a)))) (q (q (q (w 0x7e409589bb021a 0x269407c8a010be6 0x5c37d8a0500ba 0xbda09bc0cf0176) (w 0x2ba40108429193a 0x1d940fc84eb04ca 0x1c0c2d5821d017e 0x3aec6b284308273)) (q (w 0x53e76d82d30efe 0x4640e18c9500c1 0x4e400b4061802e 0x55e2ba83a08273) (w 0x4e40b0c7650ab6 0x4dc05d8139802e 0x10c0d08d96826f 0xc1c3fb87e5016e))) (q (q (w 0xf0c1bf8439033e 0x5c099800b0dbe 0x5a6387834305c6 0x5a40b8c24f137d) (w 0x5c50b85af09d6 0x5a40528a1c82d3 0x3044ff8a1b1352 0x2ee06780bb026e)) (q (w 0x20b421440cf94d2 0x35c089811d0cde 0x32340b080ce826f 0x33e00b80bb0cfa) (w 0x33c05d867d1cf1 0x14c41e4891e8177 0x138c0a18a09022e 0x280400b81330016)))))) (q (q (q (q (q (w 0x33e1bf8a0513fe 0x16342e0872b1645 0x20cc37e8663114a 0x1c2c064807b1412) (w 0x33c4d28b791162 0x4cc00586df06fe 0x1c9c4ff83fb002e 0x9ec1ca40cf940a)) (q (w 0xb4c3bf869f0862 0x33c3ba89bb022f 0x1bec4ff8a0501f2 0x2452067c0bb002e) (w 0x1ec21d8c811dae 0x1c0c00481330016 0x6a0b4c0170336 0x2a640108dd51136))) (q (q (w 0x1c0c00b84eb15d2 0x342b0417587fe 0x5c099800b02d6 0xf0c02182e30f32) (w 0xd34385887f0fd6 0x5a40ba41798dbe 0x2ddc36f834d0e16 0x5a600480170336)) (q (w 0x2e6c02182570815 0x7c4030892d1902 0x127c59c80c90342 0x4cc00586df06fe) (w 0x2c140048b77002e 0x1fe2030c34d05c6 0x33fc2d2836d055e 0x16342ac84dd0b0e)))) (q (q (q (w 0xbac3bc894f012e 0x166c04180ef00c2 0x1ff43f5879902d2 0x1b7c1a6870b10fe) (w 0x66c5bb83fb0176 0x10c20b4c009002e 0xb4c3bf814f17fe 0x5c0cd800902ce)) (q (w 0x28dc3f18516829f 0x5c54c891707a2 0x21d43f58a6509d6 0x21c44ce870b10fe) (w 0x1c0c36f8727029e 0x5c004819b16ee 0x26c4444899c82cf 0x846ea801a82fb))) (q (q (w 0x2ba454c81cb03aa 0x1c0c00b84eb0c8a 0x6e00b819b1dea 0x1c9c0b3814f08e1) (w 0x6e05d81690036 0x10ec1e48edb1251 0x53e00b81330016 0x1634625807d120d)) (q (w 0x1b9c49483b71592 0x3b6c57f833313ae 0x5c5308221023e 0x336203ec34d0e06) (w 0x28ac03e89af02f2 0x1c2c43f87fd029e 0x1ba400b86df069a 0x11a4287407d810a))))) (q (q (q (q (w 0x1fac162414f8eb2 0x1c2c2b3887f0ab6 0x26bc1a183d11906 0x28ac76d8929029e) (w 0x1f44e2888903aa 0x1b7c00d80850dd2 0x6e06780170176 0xf2419b8d331245)) (q (w 0x1f6383811f076e 0x10ec018837d0031 0x47c16d88b900fa 0x1c2c00b81330016) (w 0x246af86df069a 0x1cc0bc80308033 0x1e6452280191352 0x1c2c43f88770fd6))) (q (q (w 0x5c09986df069a 0x357c0608a170176 0x286c0b880198012 0x33c00b801b0063) (w 0x3d426d88fc8037 0x10fc48f407d802e 0x2ca2067c01702d6 0x5c06b85e500d6)) (q (w 0x33c47e80d78396 0x1bec4fe807d04b6 0x1f450383dd002e 0x1f64fe80170df6) (w 0x141447e83ad1169 0x1c2c2228b79160e 0xdfc3fb88770d66 0x5c36f862b004a)))) (q (q (q (w 0x4ec47080ee819f 0x2e1c4588ad90446 0xa0406480e50042 0x278c2aa86d706da) (w 0x1dbc38c88c71612 0xffc0678a071cca 0x28244fe86fb0cfa 0x103a0b3c01700fa)) (q (w 0x59c4dd8aeb009e 0x5c4ff807d1412 0x248203ec01b0176 0x10ec67783c91db6) (w 0x5c099800b06fe 0xcca0b3c877148a 0xb6c2218813007a 0x88408f8edb13ae))) (q (q (w 0x5d401ec0170012 0xd3400c870b02ce 0x19f405d86df07fe 0x59e374807d0036) (w 0x5c01e81d5029d 0x269c1b08b9e807b 0x19f401e8017133a 0x1c2c43b8a450e1e)) (q (w 0x23d20a7c6e90dbe 0x153a0b4c9bd01ea 0x18bc1e8854106b2 0x1784490873102de) (w 0x2c07a838b14e2 0x21fc3cc80170266 0x1c3c5d1887514ca 0x1b7c3858877148a))))))))) (q (q (q (q (q (q (q (q (w 0x4120b7c2e30dd2 0x156c1a085170046 0x23a42b38cef07a2 0x5bc481841911fe) (w 0x24099800b1db6 0x1fac33e803d002e 0xe7443b8a4510fe 0x1b7c38588750e1e)) (q (w 0x4dc07f416f8dd2 0x5c0a7816f0396 0x13ac5748ad2829f 0x3dc1c8814682df) (w 0x3b6c49583d10a2e 0x5f407f888903aa 0x1c2c43f87eb029e 0x59c37480bb0dbe))) (q (q (w 0x19f403e803d002e 0x222401c414f8036 0x53c1a188711346 0x5c00d867d007a) (w 0x4dc480403980fa 0x222450e81d501ea 0x1aec4d4414f802e 0x26fc0a7834302e3)) (q (w 0x5c0b380391416 0xbaa01cc07d0036 0x5c2cd806102de 0x21fc3cc87eb0ffa) (w 0x1b7c07783430e16 0x19f4060803d16ee 0x2b040a3403d8012 0x1860ea83910d3e)))) (q (q (q (w 0xe4041803d08e2 0x2400d80bb002e 0x7e4095401b80fa 0x160409a40399376) (w 0x16c3b9803d89b2 0x1c2c01c807b1412 0x122406989a516f2 0x27fc502805d01f2)) (q (w 0x4cc00586df0df6 0xe600d80bb002e 0x4e401c8031002d 0x3002018c01b0072) (w 0x1f5c0bd86731cce 0x5c382822107ae 0xac201cc5ab0912 0x5e426388fd01ee))) (q (q (w 0x1ba4385887f0fd6 0x2ec00b86fb0dbe 0x1d1c01c89a505c6 0x6c018867d13fe) (w 0x23f41c580708073 0x4cc4dd825b09b6 0x6842df405b802e 0xac062865104ce)) (q (w 0x32464e8b3903da 0x1b7c393837f1162 0x5c2d781330016 0x17c4130405d85c6) (w 0x1745038e651e52 0x1c2c43f87eb0f32 0x282402889a516f2 0x1bec4ff805b0072))))) (q (q (q (q (w 0x2ec00b86df1402 0xe6018867d0036 0x6a02dc137002d 0xe4018867d02c2) (w 0x5c400b405d802e 0x1c2c2c7887680e3 0x24041c580710686 0x75450e805b0e1e)) (q (w 0x17400c89bf1112 0xe405d86df0dd2 0x5840604019802e 0xc433e80390032) (w 0x50a00cc01b002e 0x38200dc01707c2 0x322c010866f1732 0x50c21f811b0222))) (q (q (w 0x5c1a6837f191e 0xc61fd81bf056e 0x50c7cb811b0e59 0x14fc27280170442) (w 0xdfc21d84fb076e 0xc438581330016 0xd3437686df002e 0x640df899b0032)) (q (w 0x24a40d780e08063 0x141421f837f117a 0x6fc01889af1456 0xc61a680170032) (w 0x64018851d015d 0x223c15081088063 0x27bc4f985b51b02 0x10e43858b390a3a)))) (q (q (q (w 0x1b7c387807b06fe 0x6437681330016 0x266c1e18343002e 0x6201cc019037e) (w 0x45c00b405d9f62 0x1d1c01c805d00e3 0x1ec00840318062 0xd0c099800b0dbe)) (q (w 0x14744fb4011802e 0xc600c80310073 0x22dc49082b91475 0x321c3008505087e) (w 0x1761a680170cfa 0x2d5c1e4843f1241 0x1c2c2f1843b0c56 0x2c36f837f00ba))) (q (q (w 0x5c00c86ed0266 0x24aa02ec34d0cfa 0x141421f88bf0992 0x1b7c02e8c911362) (w 0x5c00c81bf0cfa 0x1bb4008405d869a 0x70c2d140118032 0x219c49584cd0ace)) (q (w 0x350c4348b4517e6 0x21f43f5810914ca 0x2f34385887f10ea 0xf0c0088c911426) (w 0xffc1a6878100ba 0x1bb4099800b0dbe 0x640df867d0e8e 0x10fc48b4011802e)))))) (q (q (q (q (q (w 0x97a02ec0170d76 0x24540ea869f1e22 0x17600b805d133a 0x17602e818b044d) (w 0x39443a839d0075 0x1d7c3878557160e 0x271c0b4805f0e16 0x1b7c7ea89bd1382)) (q (w 0x70c1a182e30cfa 0x147447d403b802e 0x1ce41a180f500bf 0x1ec63a825e80f7) (w 0x70c01d869f021e 0x5c00c81bf0dda 0xee00c82270022 0x27345b88c911be5))) (q (q (w 0x4402e83430076 0x6437686df037e 0x3222008c0310cfa 0xc66478017077e) (w 0x31c088866f0479 0x5c11083bf0286 0x69c154403b87f6 0x163426e85bd0536)) (q (w 0x1dcc37e8663114a 0x1ff401d89b31066 0xfec018870b10fe 0x12e2018c34d0dbe) (w 0xb8417a83050cde 0xabc1db8799066a 0x1c2c49f8af310fe 0x24a445e81af1422)))) (q (q (q (w 0xdfc110820d0a0a 0x28b451589af0dfa 0xd3400b86df0062 0x1760098c888063) (w 0x1dcc45281a706b5 0x322c64486431066 0xd340df805d1956 0x147404f405d87f6)) (q (w 0xb8c43f87eb0fde 0x1b7c018805d0e16 0x440df834d0dda 0xc600c80390032) (w 0x269c64380251bd1 0x1bb428386df05b2 0x247202ec67d069a 0x228c49589210c06))) (q (q (w 0x21dc012873880f7 0xd3437686df0e16 0xfb426d8182804b 0x1ec01288bf0572) (w 0x2844385887d10d2 0x141c36f8505087e 0xd3400b81bf0dda 0x1d7c39c40258cfa)) (q (w 0x1ee00c86ed06fe 0x32407289431161 0x1ec4cd407d802e 0xc4012805d191a) (w 0x52012c019037e 0x26744d980158eee 0x28b2018c0170076 0xee4e289af009e))))) (q (q (q (q (w 0xc401d86bb01fd 0x640088025037e 0xc600c84e5002e 0x5c7e380151911) (w 0x13e03889c88077 0x245c2e0847314b9 0x1bf43318013114a 0x1fac027877300de)) (q (w 0xfec01d870b10fe 0x6fc37685070dbe 0x1cd2009c343063a 0x43c1178dbf017a) (w 0xe2c48582290aae 0x14ec4e4875f03aa 0x141c0998a15145a 0x5c508831d0dda))) (q (q (w 0x39467881888077 0x3a47488557160e 0x271c3af836d0716 0x10b2027c017137a) (w 0x1ddc0ea84310472 0x1ce414a899a80bb 0x1741b688b10192 0x21dc01d8039009e)) (q (w 0xd0c0098a110e16 0x440df80250062 0x6400b86ed0dbe 0x57c27683f68023) (w 0x1f5c0a1801b0cca 0x4e00b876507ae 0xd34086851d13e5 0x4c272801b9336)))) (q (q (q (w 0x4e0088019037e 0x130c74b807502c9 0x8841eb87d702f6 0x962d584890e0a) (w 0x70c2bc8bd9075d 0x178c113853f0c52 0x3f0c4d7837f09f6 0x5c28386df05b2)) (q (w 0x1d1c0df8781069a 0x4c012801b07fe 0x6fc2d584890a0e 0x4e3a380190022) (w 0x6fc0fc812b1f61 0x6e00980190022 0x97a018c0390031 0x89c0c581c30e7e))) (q (q (w 0x1d94009801b0062 0x4e00b80190022 0x6e3b9803d0c15 0x92018c4891f5e) (w 0xc4272802580a2 0x6428380110026 0x3b643aa81a28077 0x39bc4ae85ed0b3e)) (q (w 0x39401080950446 0x51c2c286fd0386 0x6201ec1c313f6 0x1cfc01e404f8a3a) (w 0x2ce40f681dc807b 0x69c0648ae10aae 0x190c1da87e511f6 0xf448e8b1b054a))))))) (q (q (q (q (q (q (w 0x141c36f837f009e 0x1d940df85ab0912 0x4c018834d07fe 0xec00c80170022) (w 0xc600c81bf1336 0x7e400d812b1391 0x2a40a5401b8912 0x17b201dc017028e)) (q (w 0x157a01ec22300b2 0x23d2027c01703aa 0x5c06480e514e2 0x16600d855e80a3) (w 0xf411e86fd018d 0xf6010813d0446 0x1bf42c0808109ed 0x13fc2a3858d1f5e))) (q (q (w 0x32745b0866f09de 0xec39f84a5007a 0x6c012804f00b2 0x6fc3b280130062) (w 0x122400c80170a0e 0x647ed80110b56 0xc1a009c5cf0023 0x4cc36f8305054e)) (q (w 0x3dc241401b802e 0xc6300875e804b 0x35201ec1c900b5 0xc47bb8a47019a) (w 0x167c266877313ee 0x4cc00586df0b3a 0x127c1bf82e30686 0x24742c280170386)))) (q (q (q (w 0x36243e640319636 0x14fc2ab8d0d11f6 0x27cc15087eb0062 0x291400b81330016) (w 0xac43e886910ee 0x1c2c43f87991672 0xdfc45886df0686 0x10a027c1bf13f2)) (q (w 0x2c02780070206 0x27cc17180170266 0x1e6459c802b0fd6 0x1b7c1a1870b10fe) (w 0x6fc4fc837f1162 0x1ae434a8030800f 0x1c7428b670a7e 0x291444988691672))) (q (q (w 0x21d443e87eb0f32 0x1b7c385887f10ee 0xdfc4f982e30686 0x2512003c1bf13f2) (w 0x70c2bc85bd0326 0x64c7c740318ee6 0x69c0648b0712be 0xa9432183b511f6)) (q (w 0x39e43b98031123a 0x27e41bf80071ece 0x4428e89b913f6 0x4c42086df002e) (w 0x27ba003c1bf0686 0x7bc29f89fb047e 0xac1f38e850a3a 0x33b459c83550156))))) (q (q (q (q (w 0xb1c1b683b30cde 0x137c75d842d16c2 0x145c2ed83b70192 0x21dc3f58799148a) (w 0x4cc00586df10fe 0x3dc0df82e30686 0xc600b81d50076 0x5c73c80151f99)) (q (w 0xc44cd40158026 0x1cfc25280150e16 0x440ea869f0076 0x1b7c00b81bf000e) (w 0xd0c18e80131082 0x20c102873e800f 0x19bc06782830b12 0x16740ac8085050a))) (q (q (w 0x2c1c2ab8e290b16 0x1b7c3858877148a 0xdfc39380131082 0x161400b81c31376) (w 0x6c19440159412 0xb8c0ce83c1003a 0x1c2c43f87990fd6 0xdfc1a186df0bfe)) (q (w 0x167c0e988b4803b 0xfd431484d5079e 0x1554049876f1cca 0x282407c8a07010a) (w 0x2b5c00b4031802e 0x9a40bb8412809f 0x145c1dc83e71d0a 0x23f4066804f01ee)))) (q (q (q (w 0x2ce448f802b002a 0x10541bf849f003a 0x4cc00589bb0062 0x21dc50082e3002e) (w 0x21fc3cc87eb0ffa 0x17fc385887d10d2 0x1b7c00380c10166 0x5600988410686)) (q (w 0x541ff8aeb07c9 0xea003c017000e 0x5600b86b108ca 0x1d8c254802114ad) (w 0x169c31b40318e02 0x11e32a80470d72 0xa74429895d0062 0xad44fb83bb0ee6))) (q (q (w 0x103420983b70572 0x24740d388831a46 0x141421f80151166 0x140c28e89a313f6) (w 0x21d43fe8a451126 0x1b7c385887f10ee 0x5c1bf834d037e 0x13d47b080b8809f)) (q (w 0xa744ae84a71e72 0x165c26c849480b3 0xb2c3f3850d0282 0x5402c88570aba) (w 0x205c2ff8fcd0ee6 0x13c2f98f671cf2 0x210400b8fb10022 0x6fc4cd80070026)))))) (q (q (q (q (q (w 0x1aec00384e4809f 0xc2027c017009e 0x214c02387670b26 0xad404283bb0ee6) (w 0x2a3c49f83b70572 0x247c0d388831a46 0x141421f8015116a 0x26945008a0906fe)) (q (w 0x21fc3fe8017000e 0x21d44498877148a 0x30405985ff0e16 0x21041a686df009e) (w 0x277402440318026 0x15543b78b0909b6 0x4c0188a0701f2 0x1c4d28a090e02))) (q (q (w 0xc602789bb002e 0xc400b8007007d 0x5dc6d44007809e 0x186424b856d0ad2) (w 0x178c27d8e9515e6 0x5c099800b0dbe 0x512018c3c306fe 0xd1430b866f0e7e)) (q (w 0x5c0e180e50aae 0x23c11880da808f 0x29c16a873f022a 0x13f4459806d0116) (w 0x27cc48e804711f6 0xc47b38e790bfe 0x21c40098017139a 0x210427280111f62)))) (q (q (q (w 0x6fc4cd80070026 0x13944e686968023 0x75434f803b0e7e 0x266c00b8011000e) (w 0x38434b4011837e 0x69c21f8fb1069a 0x5c00a81cb01d2 0x4435d8011000e)) (q (w 0x460df899b002e 0x21d424b85250979 0x1c2c2f184fb1d2a 0x2c36f85ff003a) (w 0xd3450080170266 0xc64f683c306fe 0x5448f81a71d51 0x1c2c43f87fd087e))) (q (q (w 0xd3436f89ed0bfe 0x27fc01889a506fe 0x440098841000e 0x10cc01d4015802e) (w 0x21fc3f58aeb0d3e 0x1b7c4f685ff0e16 0x4c4ff80071082 0x5c00880151376)) (q (w 0x26ec01f82e30686 0x560088017002a 0x38542428693048d 0x2034386894d0e82) (w 0x56c2d785a703da 0x61433781b51522 0x2e3c00180ad0162 0x1b7c48f810b036e))))) (q (q (q (q (w 0x27fc42081330016 0x1e6443b82e30026 0xd0c1e180430ea6 0x1fac0038b45041e) (w 0x158c00b80e510fe 0x1ee40088015140e 0x2b7438881e68007 0xc0828023160e)) (q (w 0xdbc6db87c90f22 0x10c0c1801b06da 0xf0c0bc80b70ea6 0x5c099800b1376) (w 0x1ff400a8a071402 0x21fc3f582110f32 0x1c171887514ca 0x27b42ff870b10fa))) (q (q (w 0xd0c36f801113fe 0x281c03180131082 0x22d2001c011002a 0x3e42828a0503c6) (w 0xd34385887d10d2 0xb6400388410dbe 0x17fc00b80150006 0x4c00889ff13da)) (q (w 0xe00a801104b6 0x11d40c6826d0f9d 0x2c36f83c91266 0xd3438780170266) (w 0x291443f87fd06fe 0x34285400790ee 0x19bc1db80ab0086 0x70c2bf81450d56)))) (q (q (q (w 0xbac00e83d90232 0x3c0c06480371baa 0x287c077847112ca 0x1fac28381330016) (w 0x1b7c385887f0f32 0x4c0048d5f10e2 0x3600184eb002e 0x13fc0cf855701d1)) (q (w 0x1e6443b870f00a2 0x241a008c4eb10fe 0x1e6400b8e5500a6 0x1d4c07b887514ca) (w 0x13fa00ac87f0fd6 0x6c00a807d121e 0x5e43a9822d0086 0x1fac43a82e30786))) (q (q (w 0x1b7c385887f0f32 0x13ac00980091abe 0x5600185070032 0x4bc2298cdf135d) (w 0x5ac360891503d6 0x3244798f9f060e 0x544d88dd51caa 0x224c43f8799002e)) (q (w 0x21c436f870b10ea 0x3400980091abe 0x5600185070032 0x125c1e480071d29) (w 0x360436f837f0e62 0x1e43b8a450e1e 0xedc2c4879b11e5 0x2eb423381c518f2)))))))) (q (q (q (w 0x7ac08c81c30afe 0x1cc429f8007122a 0x1c3c03987df06fe 0x4cc00581c1002a) (w 0x291443f87990fd6 0x1c2c43a8a6510ee 0x246af88710dbe 0x6400680170026)) (q (w 0x1f02003c0030a0e 0x444e38dd50d32 0x34003899d0abe 0x357c43886df0e16) (w 0x1e00980030012 0x27e2006c94f07bd 0x642fd85ff008a 0x4600380030a0e))) (q (q (w 0x258c01587870a45 0x6ac5ce82130202 0x441be833f1bf2 0x5c099800b0dbe) (w 0x21c400980091abe 0x642ff83c305c6 0x4600380030a0e 0x39e448e87790019)) (w 0x642ff801113f2 0xc2838013002e 0xd800e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1753141),(2,284377893859581741964303672503540174671538277199265798),(3,105565330931765),(4,2089175),(5,548888),(6,58035154528370357422186549),(9,1892405),(11,1245237),(12,6845808693),(15,6457112610508662448260),(16,10268876934),(18,127008492937239),(19,1459208065542299657),(23,869299743725125656),(25,314474553079782138637319856188),(28,16107044951),(29,10738647093),(30,968380033294082101),(33,11437260579666835972103),(35,125904752975925),(42,14765039668),(47,10469695516),(48,1144032515805356158),(49,16980123703),(50,12953264180),(51,100609676443681),(52,105565331324985),(53,10268778629),(59,2088985),(60,860288144343277592),(63,131951596740632),(65,125352782102614),(66,131949851967574),(67,389300641935232441916208542080267184160785),(68,370272078236985594391291418254612587675654),(69,1085454931639582865),(70,103364361756724),(72,1491011),(73,1139536064412196919),(75,9445818460257509826713),(76,124826276857169123924754470),(77,16912449561),(78,16979132480),(80,125358687723606),(81,118211258556468),(82,139104396026071),(87,61577483518006),(89,8456421448),(90,85770363387932),(95,1085494519158989007),(97,9335079440222459723881),(98,129757876101284),(101,7708197100479039342841568797958221),(104,14429437977),(107,824245053739941941),(108,84122639949876),(110,117656200593472),(111,10000425012),(113,86321931657268),(115,84122639835188),(117,10268876852),(118,120958561230900),(119,100064014549046),(120,10537312308),(121,10000310324),(124,1085485168209133654),(125,38387748699819009057742873),(126,1085485712528637982),(127,12885827648),(144,824246153117728854),(147,104465886863495),(150,118210252169351),(152,1107991623890296884),(159,118209782014004),(168,1031441972680376372),(169,16175145189),(170,125354526973976),(171,15369756887),(174,8080520668986331078804),(177,968380033428299829),(178,127555161342088),(181,38387231988296573545340957),(185,708130115659372115451963482134),(190,7932919690948250173494),(191,96716463925156082155233305),(203,115466288296759797763022903),(204,519972560543223769790212591988882803097639),(210,8892380076810255237173),(212,138548733771828),(223,2072663),(230,968374535332282392),(232,7932789082711437377590),(240,1612349146651205670),(242,1085493419445878836),(244,1139543211238670422),(249,1315079681447600132),(251,11611185204),(253,309520676970239235681419517981),(254,11074052148),(255,15369281588),(256,59490173641382797485986987500238348324),(259,9076662876008936013876),(260,34897343597550057887119129673395410492580658888748),(261,38388006927208945736409119),(268,12282355879),(269,11745419399),(270,1108018014988288175),(271,12282290311),(272,15503646887),(273,15503515783),(277,91819959591047),(281,139100503253044),(282,11208532105),(283,1753113),(285,314471832664470946167356907549),(288,118210453250183),(289,96768164659336),(290,127555161342116),(293,63473212974265539158703144723340951583),(294,127555161325704),(295,132505581133977),(301,117656066375744),(306,12483674284),(313,633902074024950218950148726942),(314,72544072572557129340297268),(316,14362542104),(318,2576168112700127735913859015704608),(325,70622499146272974635121726990330511407),(328,15237582630764162170942),(335,16980123831),(349,1144045712428351679),(350,1139536064412303415),(351,12953460911),(352,16174686383),(358,14093884494345342001211),(359,103364361871412),(360,14020088513049668362285),(361,16174817457),(363,1139543211775852759),(364,117659959001142),(365,10268885137),(366,86321931550772),(367,314473646385435442613838282814),(373,138546921832534),(374,12282388532),(375,12550823988),(376,12013690932),(380,8523395679382683246727),(381,14698094644),(383,940897905030126268668122660916),(389,562187348275293266236191923118097965006898),(390,14429692057),(391,15089999660526313381934),(392,103914923008052),(393,103366039732276),(394,103366039601204),(395,97867541938228),(397,103365100077108),(402,513166913346801676601667948582424908587030),(403,106115153920072),(405,125909048459479),(407,9408969986661927780404),(408,7047507517102942773384),(409,104465886920854),(413,1107989974219931700),(414,4605580299914049595469388185341031837398917150),(415,292173496529775498564542390301),(416,14610384314609596538926),(427,33854018585813373099032620),(430,7181353014),(435,69218935957517732378886168),(437,968361891083747381),(455,10268778631),(459,139100905914420),(460,106115557072948),(461,106115556941876),(465,105563317280792),(466,106115557081140),(467,105563317346361),(468,16979828788),(469,126035128867289459990233148),(482,74356870952121120821756036),(492,86869875015710),(493,933445177628144475216412164125),(497,1031444175865176217),(500,105015642783903),(501,8560325178182897877156),(505,97868213100596),(509,16175145191),(524,5152182697260149988038649223512092),(525,9335183005420361007156),(526,90170222338100),(528,314474553079768619039928582175),(529,15436529783),(531,125354795409436),(532,9798992004),(538,4353940567533753491512),(542,135801968304254),(545,968374537145335961),(548,1459208065542299652),(552,125358017388676),(555,9445872508950931685428),(558,968382234062151812),(561,63140905975323240306303680113348673564),(565,684591678346534936),(566,314474552120375782776435367965),(568,105561572687936),(570,123315119551120690450546719),(573,106115154288692),(574,9076766458802043297844),(575,1040453574142976132),(576,9445818453110684221600),(578,16174760113),(579,9076667379610039926836),(580,15638257893),(582,37783433336941040001228877),(585,103366375186484),(589,9076694401206528942132),(592,125906363514932),(599,6752310062980900307046),(605,17047404663),(608,17046683673),(610,132504104460340),(613,9445818464107209818298),(615,513166913326506885784271520872336630079518),(616,1107989974220161199),(617,7564011834922329342097),(621,1286297),(626,12214526006),(632,1108003719927660679),(636,9076843019995104592008),(637,4686036001856426573880),(638,314474552821352054828417916945),(640,5111761501465225093726588936421512),(644,2576175538829796654158257865637944),(646,1085495068914720932),(647,968374535937269896),(648,125354258776196),(649,122060220711062),(652,38388006967746293205008432),(653,81922609283096),(659,84122438541446),(660,7785350241959946649652),(662,1139492077907394624),(664,172884213855163229083058753705734876659768),(665,1026920777309954073),(666,1153042464778739857),(676,968361341193601156),(677,124826276857169123924820030),(684,16980353230),(685,8855477608954727702660),(687,16107700288),(699,801724854700613693),(702,106113073643544),(707,139104395829436),(710,14631420108),(720,38387896246749454301323311),(724,126035202730826948493983789),(726,15436906723),(737,38388006981259841067778104),(753,38388006981259841067515960),(754,824242854582845526),(755,14429905055),(759,13208440776058035019846),(769,111225787599526599590420497),(778,5152356025789135599794852580524088),(790,111234310058345647269781549),(798,21104030021522241047149952915779026975),(802,140753663352992),(805,131949717749847),(806,945879886450947027661186392089),(807,881489780646695517812570234948),(809,1135037413527748797),(819,314471832996688005721206800440),(821,125906027847732),(822,77380144848943670346776751),(823,84122438541365),(824,59489565191378213216596881087583076424),(826,127558717841460),(827,1044961022799544372),(835,2576175538829796663166556833333304),(838,4686036005155766779960),(839,121509860540440),(846,7261652348470038079608838326902882),(847,12953264261),(850,1153054010523705551),(852,11437508280944943357974),(853,69521425950588288814538902),(855,981897982155882520),(863,83571205922840),(867,113945944467105218839371798),(871,9076816018191838306356),(883,135254628819094),(891,1035946124748710041),(905,1022576255735541137062188507191),(924,15301640279),(926,100615582834820),(927,87421443301508),(929,819742003801809029),(941,33854018585804027250196524),(942,100615582687284),(946,15504023685),(948,1022603457747123634779745738814),(950,9372053975568166846516),(952,7748821399743546596133909719121975),(958,1031442522436575284),(961,467989998468067308867347267640),(962,93696436745360301518741529),(966,1751958533056086060),(971,9933316148),(972,3547445),(973,1416267478904535608509807320489457853118267421),(974,1769972931565568044),(975,3318031),(976,3547409),(977,517250301749840556949004035212400900128814),(978,1108011966599970950),(979,16980295752),(983,135254359744647),(986,3547423),(989,1135037413527888044),(992,139104395911356),(994,14499618272979467206722),(997,1787978535861379090),(998,1819512527466643500),(999,1842030525603495980),(1000,15302025268),(1005,51180267763613152794333976917988253716),(1013,3547447),(1015,93694961046367352297766943),(1017,1148518521434718260),(1021,9076834030386962129033),(1022,3547457),(1024,9076662876009137332276),(1028,12728730841903350251586),(1030,126035018231867610875183154),(1032,14610298737421724516418),(1035,126456051867702),(1043,262472003637517751443241058334),(1045,1580821747216007212),(1053,3416421),(1057,2535603293493525574025291447631910),(1059,3449191),(1060,3481959),(1064,1085494519158644788),(1066,819690320177823768),(1067,140200551833772),(1070,126454307037212),(1071,684627416702812184),(1076,3481969),(1077,9076766462650870865972),(1078,1026875694917255192),(1080,105565330546741),(1088,38388006967746293204910118),(1091,12885426201),(1097,3383655),(1130,314471832664470946167356915743),(1142,7084373967159050666048),(1144,968374536339898420),(1147,8191322751509583790132),(1154,14020088509750731038780),(1170,139102583783488),(1177,314471832664470948366917042207),(1179,35062685984358542472372253),(1180,135800693096500),(1187,138546787024920),(1188,314470019275912684102266372134),(1191,140754468692183),(1194,9224480048822248685746),(1196,88520953937948),(1198,14832746568),(1212,314473646274561299195126587417),(1218,1153039715865460895),(1219,15435874329),(1223,1040449725516660871),(1226,125908510998661),(1238,767561212105392368128266330137),(1249,9445881521099398504638),(1257,1135039063399170237),(1259,118209782268051),(1263,138003139313814),(1266,108312164221061),(1269,2576175538829464527169595507990557),(1288,16107995241),(1298,9076622330418150146100),(1300,633901471333153050184327233708),(1304,96716463916146683877253149),(1305,103364831682612),(1306,14093884498194169839678),(1307,14093884498192558907423),(1308,5903647235698736742416),(1310,116009483796532),(1313,3383607),(1314,3416445),(1317,14093884498193834369086),(1319,139103523487844),(1320,120960708714548),(1321,968387732627185817),(1324,1153060608667254932),(1330,3383679),(1334,8154032906458754416696),(1336,11363757329598631878676),(1341,120960373170228),(1343,96718234826099057001496593),(1347,689133215487098910),(1354,14020088513050675093573),(1357,14093884498194169970750),(1358,1035946124077375622),(1359,16980304068),(1360,14093884496543291547703),(1372,14429691956),(1373,819739254820618292),(1375,262470492037476332793191841836),(1377,12617670708),(1378,21104029996757999467943174895263260718),(1382,3088693),(1398,1139548159645024417),(1399,1040437629077045423),(1401,292188911957334104518513066016),(1403,2393611569476002937898222418657297),(1408,1108007568822427783),(1409,8523422702630050873492),(1412,17114833084),(1413,38388006967746293205024828),(1414,38388006967746293205024816),(1416,14094442994028134785086),(1417,140743864459297),(1426,93696436785893249061896230),(1432,7896071240446439505981),(1440,93696104730989123407880230),(1445,106113676853272),(1450,968358592548855860),(1451,8855464076159572877366),(1458,2535603292888877994092713793224736),(1465,103366375276596),(1468,14362787959),(1472,13134644792563942072388),(1473,869299192425062449),(1481,1126035161940942995),(1491,76169411045731338307141684),(1493,103366039478324),(1496,14093884498192089227295),(1503,1144019871287582878),(1505,122060219670551),(1507,127008023134415),(1508,14093884494345342033979),(1517,16980304005),(1519,14093884498192089145375),(1522,115461875507252),(1531,118210654576692),(1532,1026940575902449812),(1533,1107986125392363572),(1539,1139516820879081524),(1541,68916889231285581740482612),(1542,9076843046387410083975),(1547,139102650572852),(1549,97867541979188),(1554,9371810785588952809630),(1555,314474553190408551085539557407),(1558,135802303840308),(1570,100616321048628),(1573,96716463925153882997776413),(1574,519972560685220444057103921903401056059422),(1576,16980263060),(1580,122060220457095),(1587,9297978754048064987190),(1589,9298194926832661831741),(1590,1134992872836702269),(1596,122060220211335),(1601,38388006927208945669283871),(1603,1080989267109158966),(1605,125354929627166),(1606,15301746793),(1607,125356540239926),(1611,16913301621),(1613,2576128491667288936085707345477676),(1614,15369609364),(1616,819741998432395327),(1635,106113676853276),(1655,14020097521898996146236),(1662,14093884496544902029359),(1663,1139543212446818480),(1668,13134604256868827963428),(1676,107598678058756989990314020),(1679,96718751605150747711701024),(1685,117653516066873),(1690,13134604256868827963460),(1691,14093884494345342009403),(1697,124826276740054089982205983),(1700,125358419640452),(1702,2576175539735826751410799204818976),(1704,609133602644441514852582883474),(1711,17047535735),(1716,17046896766),(1720,4686036006804967112760),(1722,130307430326404),(1729,38388006967746290789105719),(1742,1139548160853377244),(1743,16980148372),(1747,8191322730618124664967),(1765,14093884498192559169598),(1768,14765711556),(1769,933445177517486532621052477519),(1770,16980304020),(1774,107598678099293235598630948),(1777,14765670533),(1781,93697322468302865973043250),(1788,2393485283571957786742675004956694),(1793,1040435979809603750),(1798,118211392774279),(1807,1108003719927685270),(1814,314474553079768622890031177759),(1816,14093884498192558989367),(1821,1108007568553951367),(1834,139102650605721),(1840,16980263108),(1848,14093884498193834369118),(1852,16108011625),(1855,107599010140684363212816420),(1857,999917328065290393),(1866,4686036001856560807992),(1876,96718751334932021088878623),(1879,32040297616812779986280454),(1889,5192920853160968421677524556570796),(1894,118208238657683),(1902,2150170654704944627616125928456236),(1911,1693418338057494584),(1914,141303418421312),(1920,100615985504404),(1933,7748791630851748451635522859499567),(1960,1143996227424518168),(1961,1153042461423247455),(1971,15436906601),(1982,125358352932996),(1983,10201260056),(1987,1245271),(1991,125908712800453),(1994,1040435979809603719),(2007,17046683735),(2008,12885614656),(2019,125357211328576),(2021,126456722956352),(2022,139653412798569),(2024,83569930985496),(2026,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2718164 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x340098817000d 0x340098fca801b 0xc3442e400d800e 0x4600b80030026) (w 0xcfc3fa85d10521 0x246af80111896 0x641e1837f0026 0x2472008c0030a0e)) (q (w 0x22c4594015808e 0x46400a885d09fa 0x3d9c73c89f3123a 0x5c00c85ff0022) (w 0x21c400185070026 0x4c40b800d000e 0x1c0098fcb000e 0x2400980071f9a))) (q (q (w 0xf400b40078006 0x75401d400d8006 0xf4419480f7002e 0x1c2c43f87eb05c6) (w 0x246af83430dbe 0x24aa008c0030026 0x9040b180210a5a 0x5c1ff80030a0e)) (q (w 0x1f2c1a040118022 0x174c080880d000a 0x10c2b8856b0c36 0x320c3468b410652) (w 0x5c099800b07a2 0x21dc52287990a0e 0xb8c43a88930516 0x1c2c43e887f0fd6)))) (q (q (q (w 0x357c38783430dbe 0x1600980030012 0x5c001816311d1 0x3241b5400d801a) (w 0x754001800d14e2 0x1e640088005002e 0x357c36f870b10fe 0x641a180130012)) (q (w 0x27da002c0030a0e 0x142ff85fb049e 0x5c00185070032 0xc004801700c2) (w 0x44c0e84005800e 0x754120869f0076 0x5c0018005000e 0x1e1a6816a800b))) (q (q (w 0x90c27c8bbf0349 0x1428380d6801b 0x4b2008c003002e 0x24007821f001a) (w 0x5c002811f0e0e 0xbcc242400d8006 0x5c10f800d0886 0x5c54e80050006)) (q (w 0x3600280030026 0x1c1c00987fb0cdd 0xc00b8005023e 0x540c5800c802b) (w 0x228415c8906801b 0x1b7c1a6800711aa 0x143c0d3800d0abe 0x1408f82db002a))))) (q (q (q (q (w 0x1e0088003002e 0x69c06487db15e5 0x357c36f850f0292 0x47c38380130012) (w 0xd340018017000a 0xdf43858acd001b 0x143c5438959069a 0x246af86df002a)) (q (w 0x5c002811f0026 0x32003c0070006 0x1400b82f50cde 0xd34385887f0f32) (w 0xc0048d5f0dbe 0x2302006c37d0026 0xedc57981b305b6 0x2d41be800d066e))) (q (q (w 0x1c238834d0022 0x246af85070dbe 0x1408f87070026 0x3d9a003c003002e) (w 0x1c1c00986e707c6 0xc00b8005023e 0x1bdc00b4007800e 0x1c00280030026)) (q (w 0x574269858c8007 0x1e5c49c83c4800b 0x1df427580eb03fe 0x47c3b640078006) (w 0x28f42aa8a7a801b 0x6a400180eb03fe 0xc36740118006 0x8740f28f8f04ca)))) (q (q (q (w 0x1c0c2d58851017e 0x26c47240138006 0x10a200bc011002b 0x274c2808ac3181a) (w 0x3143b286770946 0x7fc38185ab0912 0x29446c40198006 0x3dc3b4401b837e)) (q (w 0x195c1e188750d8e 0x1aa45e185d4803b 0x227444b87eb108e 0x7438581970d5a) (w 0x13c438188dd0cae 0x2344225832b0786 0x18c73085550a36 0x239c37484eb1baa))) (q (q (w 0x238c0df88d90012 0x5c00d807f0006 0x146c250401b8022 0x236400d88cf027e) (w 0xc00b81bf0022 0x8605280168037 0x225c09488470d39 0x1c2c0cb891d0d5a)) (q (w 0x39e432b801d01f6 0x10a4278870313e2 0x155406f844b0656 0x3144730809d17b6) (w 0x6fc05986ef09d6 0x8400189f7002e 0x8600d85210036 0x128433580df0851)))))) (q (q (q (q (q (w 0x8e00182ed027e 0x8c015c5211345 0x1e9c00d80210063 0x6e00d8521002e) (w 0x6c008857d0745 0x841a480308043 0x301c16c40218036 0x34ac1a4892503fe)) (q (w 0x6fc00d802111b2 0x460018011002e 0x2c0200bc0f31329 0x10742c684290a5e) (w 0x1c528877d1272 0x54446c400781d6 0x7fc003401b8006 0x7ec3cd40078006))) (q (q (w 0x23747e88ab91186 0x54c286800711be 0x6c0ff80110026 0x28c00340218006) (w 0x29943b840078006 0x21d41c287fd148a 0x1c2c461887f10ee 0x84471807f1572)) (q (w 0xc7404888d10786 0x6c00386db0dea 0x7a010c0030022 0x9141f5824d03ae) (w 0xb4c3bf86450cea 0x1c0ff801302a6 0x146c1b3401f8006 0x15fc35581290246)))) (q (q (q (w 0x18f41db88c51696 0x1fc00c88dd1ae2 0x1b6c010801f11c6 0x44393801b000e) (w 0x86001831d0122 0xe3c12180570291 0xec422782770852 0x136c20e8be505de)) (q (w 0x3ac18d8a3d062e 0xc0ff80110e4e 0xde0108f7f0063 0x8401b80651efd) (w 0x19401840218006 0x13c442f40318006 0xc5c4ca8c9d05e2 0xde00184eb1272))) (q (q (w 0x30b412182bf0749 0xc71d8c7918b2 0xdc28d81570077 0x9e400181ff09d6) (w 0xc74010803100d2 0x239c00482788043 0x1e12010c0310042 0x17443fa88271486)) (q (w 0x9f432e85410a86 0x25e46a68af302fe 0x27c447d8c6d0362 0x4c55c870f0786) (w 0x1c9c4f680b313e6 0x4436d831d0122 0x26e2009c0030dde 0x27dc00989ed003e))))) (q (q (q (q (w 0xc00b4013863a 0x842908012802f 0x2bca009c0210a3e 0x6c45b289790cfe) (w 0x1b6c39383c318da 0x7e47d870f0dde 0x15fc355803b0a91 0x35c448e83b7038e)) (q (w 0x6473c89f10c7a 0x2ae400b801f1372 0x1c9c4f680b309d6 0x1b6c0ff831d0122) (w 0x1484001867d0022 0x4601080130a3e 0x148411b8ab911f5 0x2ae44f640138006))) (q (q (w 0x8200bc00311f6 0x233a008c0110692 0x235a003c023000e 0xc0ff89a3188a) (w 0x1e003801b0a3a 0x3bc53d8c6714d9 0xc39388cf10aa 0x1c1c075800c8033)) (q (w 0x44003400d8006 0x46008802b000f 0x1c0088023046d 0x236403289ba800f) (w 0xc18940118006 0x7e00183168037 0xe62010c0030629 0xc18d40238006)))) (q (q (q (w 0xde00180f08063 0x37a01ec00301b1 0xc073403f8006 0x11600180f28087) (w 0xd4a023c00303e5 0xc17640498006 0x14600182ee809f 0x2aea029c0030621)) (q (w 0xc5b940598006 0x1760018a2480b7 0x2fda030c0030749 0xc5d340698006) (w 0x1be001839680db 0xcba038c00317f5 0xc19d40738006 0x1ee0018c0a80eb))) (q (q (w 0xfca03ec0030fa1 0xc5d5407f8006 0x22e0018b548103 0x2942047c0031835) (w 0xc61640958006 0x27e0018a328137 0x1fca052c0030835 0xc3b640a78006)) (q (w 0x2ae0018f508153 0x2ae2056c00308ad 0xc56140b78006 0x2ee00182068173) (w 0x121a05ec0030a35 0xc47840bf8006 0x316001849a8183 0x251a063c0031889))))))) (q (q (q (q (q (q (w 0xc29440c98006 0x33e001847a819b 0x305a069c0030751 0xc17d40d58006) (w 0x36600180ea81af 0x15206dc00301c5 0xc1cd40558006 0x38600184c481bf)) (q (w 0x24e2071c00311ed 0xc03240e58006 0x39e00182ce80cb 0x19a074c00303f9) (w 0xc07640678006 0x3b600181f681d7 0x124a078c00308f9 0xc04640f38006))) (q (q (w 0x3d600182dc811b 0x8ca080c0031001 0xc17f41038006 0x426001813e820b) (w 0x1d72085c0030261 0xc436410d8006 0x4460018854821f 0x28a089c00304e9)) (q (w 0xc43540a38006 0xdcc1c183568007 0x4562988e950d1a 0x8208bc6f51359) (w 0xf0c6c1412381be 0x27604e89f88253 0x262095c1b314fd 0x299432b854b0332)))) (q (q (q (w 0x4b61e68d368133 0x1a408c89e51a91 0x46600384eb01b2 0x4be05c80810851) (w 0x4c601f80450851 0x4d602280e9003d 0x86410f806f025d 0x13c08183e90666)) (q (w 0xfc09280ba826f 0x13c08481350852 0x179409b403f8e0e 0x3aa408680c9123e) (w 0x2364079836d19de 0x291443f87fd00ce 0x12ec6958eef10ee 0x1c4fe86010e8e))) (q (q (w 0x4e623a8aa0826f 0xc41b180ed04c9 0x234214803d0116 0xc60748030807b) (w 0x22e05c80bd0852 0x1c1c084810b025d 0x114018412f809e 0xdc09140318852)) (q (w 0xc605c80308247 0x17419c821f0261 0x17602781350242 0x380a054c11f0151) (w 0x2404027822100da 0x1bc01840b991e6 0x284a09ec219043e 0x27ba09fc007149e))))) (q (q (q (q (w 0x236a0a0c0070a42 0x27f4003814101aa 0x294c2ac4143800e 0x3c405480ad018a) (w 0x51638387790e8e 0x50e00381431425 0x4fe0a18507027d 0x46447f81fb1241)) (q (w 0x173c7b38007016e 0xd1c09f83c30dea 0x1c08789fd11b6 0x36406b8b028287) (w 0x282c0a7c00709d6 0x1c4fe88db0286 0x5462b3864c8287 0x320a1c1410285))) (q (q (w 0x50c4d388db0e8e 0x50e0a0800713fa 0x51c0a6806b0e7d 0x11b449081c300d7) (w 0x43c26d88ff070a 0x50c00388db01b2 0x309c4904147827e 0x3c041c281538a7e)) (q (w 0x136c4d388ff01d6 0x236c06c8147068e 0x50c09f86db021e 0x4fe0a1851f000e) (w 0x1e0a0a1c51d064d 0x1f0432280d50186 0x1c1ff877903d2 0x281406a88e28187)))) (q (q (q (w 0x56636e80c302af 0x32e2fb86dd0195 0x15ac23a830f08c5 0x1a3430d8e9503f6) (w 0x1ba43858877148a 0x247c05b88e882b7 0x8601b802082bb 0x8447e81191185)) (q (w 0x14ac1b6880d05c2 0x1e6c626815d120a 0x291453280cb02b6 0x21d430d865d1076) (w 0x1c2c3468e9510ee 0x2c2d385f70b42 0x1c3c1e186dd0dd2 0x2dc26d88d88043))) (q (q (w 0x230c0aa81fa82b7 0x53c47e415d800e 0x2024291415f9202 0x150c2a086190ae2) (w 0x35345b2827d0c0a 0x57c1c281ab03f6 0x1b74374800b02ba 0x56c010870f0786)) (q (w 0x57e0af88c282c3 0x58e08c814f1245 0x58c50080a10a61 0x5542984163800e) (w 0x57c1c2800b11be 0x564064802102b6 0x4fc374831d0786 0x57c1c28163000e)))))) (q (q (q (q (q (w 0x2c010815b02c2 0xc741e181590192 0x2362010c13f0dd2 0x117403840f981f2) (w 0x2f6c54f88cf0e0e 0x1de405680f901aa 0x2b6064855502ae 0x664d284eb0031)) (q (w 0x24cc06c8f01123d 0xfc03388d91662 0x3e60ad83ff0032 0x2820abc007191d) (w 0xffc07c8157007e 0x6207cc0070dba 0x57200cc9a5016e 0x179c00688c50792))) (q (q (w 0x55e3748747016e 0x4fc01080f90159 0x163470684288043 0x253c2c3808d01ce) (w 0x253c24040ad8ef2 0x25c2c640f98ef2 0x1bc1608cff1ece 0x17cc3bc80ad129e)) (q (w 0x7340384097800e 0x369c766852680e3 0x36e06d81cb01ea 0x45407ac0cb157d) (w 0x3a5467e84b70ad6 0x20ec1e488d50d1a 0x1ff468f887514ca 0x21dc52282d110fe)))) (q (q (q (w 0x1c3c37486dd0e16 0xba41254115827e 0x63c19283290196 0x20ec43f87eb022a) (w 0x1c3c43b8a4505a2 0x21d45328e310786 0x1ba409f86dd0e16 0x1cec26c866c822b)) (q (w 0x56603787790ab2 0x38e071813b0a25 0x1de40e1898501f1 0x19043868d9c81f3) (w 0x1a942b3858d0e9e 0xb04532815905ae 0x2b4385806f10ea 0xf444a786e9012e))) (q (q (w 0x51407c817d122e 0x19436e80c91dea 0xb846f58e1e812f 0x35c0828bf90d96) (w 0x1fac52284eb01b2 0xf44385887f10ee 0x1ba408c89171f8e 0x25c38780650dba)) (q (w 0x2714008813f000e 0x267204bc02100ca 0x1d1c0328097001a 0x1f2a04bc0210022) (w 0xba438983290162 0x32c2d482091022 0x15ac2b8870f0b4e 0x21fc3f583d11d2a))))) (q (q (q (q (w 0x224c43b8a451076 0x1b74385887514ca 0x8c13940ad8dd2 0xfec05688dc8047) (w 0x2c34686551452 0xf442be872711be 0xb4c0708023118a 0x1c3a3877f063a)) (q (w 0x3542056c00702aa 0x2c600384eb00fa 0x150c07cc0b71185 0x4ee36e86330b86) (w 0x234447180ad027d 0x412056c0970042 0x21dc52284eb017a 0x181403a80570e16))) (q (q (w 0xc9c3838079066a 0x1c3c0568111009e 0x1b7404b88d10afa 0x84008813f0dd2) (w 0x4cc06180148043 0x4fc36e86e90042 0x4a00ac31d0786 0x1a3430d81150f36)) (q (w 0x841e1831d0122 0xc940128c6a8027 0x159c05b80130a62 0x1c2c3468e950c36) (w 0xf0c09f86dd0dd2 0x4e393831d0122 0x159c27f8e3b0261 0x1c0c5e3827d12ba)))) (q (q (q (w 0x5c7b38c6d0362 0x4c30284eb016e 0xf0c00a87270e1e 0x1c3748021027e) (w 0x29411089548027 0x10a4279812513ae 0x1c1c08481030102 0xaa00ac007009e)) (q (w 0x8400983ff007e 0x96290809c8027 0x1d6a02bc0130042 0x1b0417485a901ea) (w 0x186c2b8856b0526 0x3ec1058785022e 0x21fc3f5831d0122 0x1c2c43b8a451076))) (q (q (w 0x1c3c374813f0dba 0x20605b88f480eb 0x4c03a852101f9 0x10a202bc0570042) (w 0x3d9c381807d0f5e 0x83c122816501d2 0x2a6c44e87eb0f0a 0x1c2f986e907a2)) (q (w 0x28a432a809d1916 0x18c07082d30046 0xc743a388870efe 0x15c30280070be6) (w 0x15e0098021027e 0x2ba03ac03f1339 0x4c01080978a42 0x8dc010401380ae)))))))) (q (q (q (q (q (q (q (w 0x14844fb40138026 0x2fe2009c0130042 0x2f1c0988de30a8e 0x13ac2bf82f908fe) (w 0x4bc4d74021800e 0x27618683a280af 0x2961ff80d50745 0x1442cc84c30995)) (q (w 0x4d40a680e30ca6 0x10426c857b011a 0x28c5fc8d49006a 0xd606b809500d2) (w 0xe8c1a3805909d6 0x106052800707fe 0xc0788c250079 0xe8c001c1090e0e))) (q (q (w 0xf63a383ff0082 0x32403180d511a1 0x13ac06c80348083 0x1a8a01ac0070e4e) (w 0x1a947be8d750576 0x14600387471ba2 0x225c41d88470401 0x19540f6874d112a)) (q (w 0x164c2cb86a30076 0x1b742e780510f76 0x1dfc32284eb05a6 0x592028c007001e) (w 0x1c0c1fd82230f5e 0x22c215805111ba 0x235c1d182d30efe 0x2524190808680a3)))) (q (q (q (w 0x122c32a87b50b52 0x1abc156889d112a 0x15ec2ba804b146e 0x86c01d82430ace) (w 0x2c6a4842900a6 0x1f427583d111be 0xee00385a700c2 0x3a402280e50f49)) (q (w 0x173c01d800f0e86 0xfec761400f918a 0x18420b800f11ba 0x19140eb889f00a2) (w 0x23141e8870f0e4e 0xe8c3bf82d30046 0xd446180070e8e 0xa007c1110082))) (q (q (w 0x42c215400380ca 0xe8c017877f05a6 0x1ba400787070006 0x4fc05b8747007a) (w 0xd241a88096801f 0x3e009800f0026 0xe9c1d1834900e9 0x3c00980e10232)) (q (w 0x34ac11b8010801f 0x4c3848013001e 0x27141a389ae801f 0x1d1c03281190006) (w 0xe0078a050026 0xd441a480571389 0x2814009800311c6 0x147451c4003801e))))) (q (q (q (q (w 0xe1457981a70366 0x6fc474892b01b2 0x1c2c43a83c31a86 0xc379813f0dba) (w 0x24545d882d8801f 0xdb427d40138a0e 0x3ac07980c90a7e 0x29940078013037e)) (q (w 0x4fc36e870b10ea 0x1aa007c0030de6 0x3c011c1c301b2 0x3e0018f7f09b6) (w 0x43408288ed0199 0x245c5ef8111009e 0x32406c80230e1e 0xd62838065124a))) (q (q (w 0x23145ef81430221 0xd435f88d101c2 0x21d45228a65001e 0x1b74379870b10ee) (w 0x322a007c003027e 0x11b4213403b800e 0x1fac3f782e10aee 0x32401d8bb1113a)) (q (w 0xf600384db037e 0x32405c838508d9 0xffc0df80d90076 0xee011803d09b6) (w 0x3f1a01ec00702a9 0x17dc01e80650076 0x1c001813f001e 0x296402a8d74801f)))) (q (q (q (w 0x3643bc85551b3e 0x147c007403b800e 0x1b5c03d400f8006 0x23140328916807b) (w 0x230c03288f4808b 0x237c03289c08097 0x14e1a384e480a3 0x33202bc00f0006)) (q (w 0x3646a485110236 0x13c09a83ff0746 0x3c001851f000e 0x1947d8400f80ae) (w 0x3e001800f1f0e 0x37c2ab803d0245 0x3c01c403d800e 0x3e446c40038006))) (q (q (w 0x3540498016801f 0x39544794017800e 0x3240078017134a 0x5e00382bc801f) (w 0x52c45c8aed0ab5 0x4741c782db1622 0x2994073808d0852 0x2bdc499887506da)) (q (w 0xc33e86dd1dde 0x35400b40398792 0x193c245813880af 0x2f6c54f844508a2) (w 0x29943e780070aaa 0xe041b882b31076 0x8ec43b887506da 0x180436e8eef1266)))))) (q (q (q (q (q (w 0x5c02b88db11be 0x1c0d5800b0006 0xe04159809880af 0x24cc01c823b10ea) (w 0x323c46786dd1dde 0x15c1ae89a7134a 0x6ac1e486e90006 0x3e064800f000e)) (q (w 0x32448f80d51189 0x46400b4039801e 0x2f24415833c80af 0x195c333862d099e) (w 0x299443b883b0786 0x1c2c43e886910ea 0x16600186010dba 0x235c02c802111b9))) (q (q (w 0x5c02b88db11be 0x3c06486e90016 0x233a007c0070072 0xe400789a50232) (w 0x13ec5898af2801f 0x14fc7a940399d2a 0x18542e18e951662 0x2342ad8c6a80af)) (q (w 0xdb4001867d01b6 0x323401c8e950ace 0x1c9c0018129192e 0x1c9c3c080070786) (w 0x1d1c1ff80030cfa 0x1b7431580568073 0xf0c01c89fd0142 0x3c39387810dd2)))) (q (q (q (w 0x1d1c1ff80030cfa 0x323c00c4039800e 0x3b7200cc007001e 0x196c32c83730706) (w 0x1a1c2f1813b1d2a 0x1b7431586010b86 0xe446c88db11be 0xc00780190786)) (q (w 0x8aa005c0070016 0x10a474189df15da 0x3040378043018a 0x47c07880a90202) (w 0xa007c7470e0e 0xffc0078019826e 0x3aa403840398016 0x19c00a836d00de))) (q (q (w 0x1c2c43f87fd0e0e 0x236c36e86010dd2 0x2c001803911b2 0x640054015800e) (w 0x2c00a80c902ae 0x5606a80c88017 0x28d445685670225 0x1ff453289a90256)) (q (w 0xf2444788851616 0x23cc633891519de 0x464001867d134e 0x541a380070e4e) (w 0x1ba400583ff013a 0x661ff83a6802b 0x1d1c00c800d0029 0x2c2a005c00b1a56))))) (q (q (q (q (w 0x360018b0d0812 0xc290801d13e1 0x54448e40158016 0x4cc01085210162) (w 0x21fc3f580150e06 0x1804777887514ca 0xc374800b0282 0xfa00ac00b0056)) (q (w 0x2a00ac01507fe 0x146200ac015046e 0x1004001800d080e 0xd4400a400d801a) (w 0x3c468400b8016 0x3240208111053e 0x3e005825b004a 0x563c687b7008d))) (q (q (w 0x66001865703c1 0x195c4de89c10a11 0x7600380030bf6 0x96032814111b5) (w 0x2c0078091003a 0xc8c185401d800e 0xdb40f689ab0136 0x33bc00c8ddd0d0e)) (q (w 0x224c00e862b0b4e 0x21dc43a883b148a 0x195c6b885fb0e16 0x1ba404880030e1e) (w 0x20200ec00f0db6 0x27047ea870b07b6 0xc005867d137a 0x3c36d86e90122)))) (q (q (q (w 0x1c0128039800e 0x1441ed80f8804b 0x1ba4300870b00ca 0x1062020c0030db6) (w 0x1f40108d510ace 0x1d1c1ed80b709d6 0x1044c3870300ca 0x1ba4300870b0016)) (q (w 0xe401280030db6 0x1c0078091003a 0x34d42228dd0803b 0x18ac2e1853f003a) (w 0x180438588771076 0x3c36d86e9004a 0xc7403a401d8006 0x7600e800b025e))) (q (q (w 0xf6c47e81cf0079 0x273c37486010e16 0x1b8400589bb1402 0x3c001801d13fa) (w 0xb400a401d800e 0xc00580fe804b 0x1c299810e805b 0x22045a58b828073)) (q (w 0xedc18f83d11086 0x10600186570e1e 0x211c5c0846b0bdd 0x292c44a88971076) (w 0x741a4804105be 0xb403286e90e1e 0xc2fd800f0c56 0xae01581108083))))))) (q (q (q (q (q (q (w 0x2c00e80390082 0xeac07b81728083 0x227444a898f0f6a 0x38b451b84450852) (w 0x159c1e88dd100aa 0x2f1c6a880450d1e 0x13ac03e80210096 0xc315800b02b6)) (q (w 0x23740038703001e 0x10401680650692 0x2c00e80390c02 0x3e005802b0006) (w 0x377478d82cd0049 0x20ec43188991702 0x2114449884904d6 0x195c42180191102))) (q (q (w 0x18ac36d86e90e1e 0x4bc00740198006 0x32c3d1400f805a 0x1c3c4e7883b148a) (w 0x1ba432b812d051e 0x48448f856b0ae2 0x83c52583b70666 0x27f43008a010032)) (q (w 0xd244d2804f026a 0x96c7388011003a 0x1c001800b001e 0x201c24687c48043) (w 0x211443286710d0a 0x247c2b8856b0042 0x39c41db83330242 0x4d4387862b1496)))) (q (q (q (w 0xd244d28521009e 0x195c00886e9139e 0x280400c820f0b4e 0x96c4fe80030c02) (w 0x1c00e800b001e 0x7b41b6801a8043 0x20ec5228ddd19de 0x18ac3708021112a)) (q (w 0x13c12d800313fa 0x4400e8349134a 0x86003800f0016 0x18405f80ed00b5) (w 0x27fc57782210e0a 0xd244d2804f0042 0x3c4dd8011003a 0x6fc064400b8016))) (q (q (w 0x3e005851f0016 0x1b040008eaf1649 0x2a5468c85b9002a 0x326c3f5883b148a) (w 0x21fc43b861b0cb6 0x1a3474a83730706 0x18042e185e30e16 0x1c3c00586f30c56)) (q (w 0x3c00181290db6 0x147c0a340118786 0x460058011002b 0x180c45685350009) (w 0xdc00981bd1346 0xdb46338a6510d2 0x178c43a887d0a7e 0x321c5ab870b0b86))))) (q (q (q (q (w 0x1bcc0488011134e 0xffc3c086db0016 0x3c39380030cfa 0x2a002c0070e8e) (w 0xa40444011802a 0x135c22480270002 0x372c201868b0a3a 0x2b1440288190f3e)) (q (w 0x342468c830f0f9a 0xe0c1b986db1cfe 0x18ac3878f1b1762 0x180400586f3001e) (w 0x7b402d40018006 0x20ec53288690002 0x21f46e9836d0f42 0x178c43f887710ea))) (q (q (w 0x18042e184350e16 0x1bcc00180110c56 0x3c36d870f0016 0xf2000c00500ce) (w 0x2f7c46888c3198e 0x144088803507b6 0x24400786db0016 0x299443b8a450006)) (q (w 0x147c005400590ea 0x180438580050027 0x2c37980030022 0x16000800f0db6) (w 0xf6c46880cf1185 0x140008051006a 0x21dc522862b086a 0x1804385887514ca)))) (q (q (q (w 0x2c37980030022 0x2c28f800f0db6 0x245463384208003 0xc4d3802309b6) (w 0xd1c00787270016 0x1c00083ff074e 0x15dc0a980ea800b 0x3c36d800b0046)) (q (w 0x13c00083ff074e 0x380a008c007000a 0x108449180158442 0x8c26d857700da) (w 0x1c9c005800301b2 0x1402783ff074e 0x40078011001a 0x23d40d389ea800b))) (q (q (w 0x8c26d809f122e 0x3c005800311a2 0x19446b400d800a 0x44428e800d0023) (w 0xdb400280390016 0x8c7c3400d8002 0x22145328bdf008a 0x4c088800d19de)) (q (w 0x401c800f0016 0x522006c003000a 0x23c0368333046a 0x234406c84db11da) (w 0x2c32009c04f026a 0x23741e980190512 0x1e740938f95008a 0xdb41bc838d0062)))))) (q (q (q (q (q (w 0xc09f8601009e 0xc7402487ed00a2 0x33c0258065005e 0x3c39380010026) (w 0x2372000c005001a 0xbc0008033002a 0x1c9c005801300ca 0x340278005001e)) (q (w 0x147c001813f0c02 0x1ce404140018016 0x239a001c001000e 0x30a002c8d90012) (w 0xf6404283470782 0x173c21180ef0dba 0x192a005c0010006 0x32400586bf0076))) (q (q (w 0x28240558dd48017 0x2d449b836d1612 0x17d407786dd07b2 0x6fc00080d30006) (w 0x12005c0c90016 0x3601180058002 0x2c00680230d7d 0x5c00080d08017)) (q (w 0x147c00082eb01de 0xf040fd400b8016 0x8c26d83d9016a 0x3bc006c001068e) (w 0x173c21185f7000a 0x3e00080030016 0x400785210165 0x147426d88d6801f)))) (q (q (q (w 0x8c48e4013801e 0x31b447d8a31002b 0x1ff4393851d11ae 0x662fb8eef10fe) (w 0x6200ac01511ad 0x3c376800b0026 0x147465040198006 0x23cc011891503f6)) (q (w 0x2c00c88cf0026 0x3c00185f70dda 0x3c28f800f00a6 0x28242f280a68007) (w 0x13c01f813d026a 0x6fc06480050002 0x1cc5c9400b8192 0x1fc05e800f8852))) (q (q (w 0x1c0419a8219043e 0x13c09a807911ce 0x10f405d40138002 0x4c06c80c70e7a) (w 0x2c000804f026a 0xc2e785ad07fe 0x215c19a400b800e 0x2824081813d0e02)) (q (w 0x147c000804f05d6 0xc1ff803f0016 0x13c1f884d08027 0x4c400740198e02) (w 0xedc19a821f001f 0x6403f80b503f6 0x17dc380805d07b2 0x173c2d680831412))))) (q (q (q (q (w 0x4d41ff803f0dd6 0x760038001009e 0x72007c701001d 0xd4400180130a3e) (w 0xcc402d40038016 0xcd4026885701da 0x1fc007821f0672 0x64380804f026a)) (q (w 0x287c0a780048017 0x13040008a090006 0x47d740058002 0x5c4d24005800a) (w 0x32007c0050012 0x23640078a070142 0x140048b79134a 0x136c02f400d800e))) (q (q (w 0x3e0068f87001a 0xb843b9806d1385 0x7ec0838df91422 0xe144f88ca1002a) (w 0x1cc1a381bf0192 0x8c0b683ff01b2 0xc7c3851d000e 0x34007800916f2)) (q (w 0x3600684e5000a 0x3600680770009 0x42d6800b143d 0x1340984007800e) (w 0x3b400d801f0662 0x12bc701800510ae 0xc1ff80070442 0xe000800d009e)))) (q (w 0xc4e480651ad1 0xc4dc40058002 0x1c11b8010800f 0x37428e80050012) (w 0x400280030012 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h60 h64 h92 h100 h106 h112 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2718164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z4127,Z925,Z925⟩,Z1607,(R u60 Z2658 60)⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1895 101),Z2863⟩,⟨⟨Z524,Z3954,Z524,Z524⟩,Z1291,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3038 121)⟩,⟨⟨Z709,(R Z4033 u20 20),Z709,Z709⟩,Z1514,(R u112 Z2416 112),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3727,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z971,Z4155,Z971,Z971⟩,Z1646,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z3896,Z401,Z401⟩,(R u85 Z1166 85),(R u101 Z1936 101),Z2908⟩,⟨⟨Z550,Z3973,Z550,Z550⟩,Z1349,(R u60 (R u44 Z2243 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z773,Z4052,Z773,Z773⟩,Z1541,(R u112 Z2485 112),Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,(R u101 (R u65 Z1703 65) 101),Z2793⟩,⟨⟨(R u65 Z447 65),Z3917,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨Z602,Z3991,Z602,Z602⟩,Z1397,Z2339,(R Z3207 u122 122)⟩,⟨⟨Z809,Z4073,Z809,Z809⟩,Z1559,Z2579,Z3501⟩⟩,⟨⟨⟨Z152,Z3825,Z152,Z152⟩,(R u85 Z1069 85),Z1810,Z2829⟩,⟨⟨Z496,Z3935,Z496,Z496⟩,Z1235,(R u112 Z2057 112),(R u57 Z2951 57)⟩,⟨⟨Z660,Z4014,Z660,Z660⟩,(R u85 Z1482 85),(R u106 Z2373 106),Z3258⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4095,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1586,Z2627,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,Z4132,Z930,Z930⟩,Z1617,(R Z2670 u20 20)⟩,⟨⟨(R Z326 u5 5),Z3875,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64)⟩,⟨⟨Z532,Z3959,Z532,Z532⟩,Z1312,(R u44 Z2175 44),(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z723,Z4037,Z723,Z723⟩,Z1518,Z2421,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z4161,Z982,Z982⟩,(R Z1653 u92 92),Z2753⟩,⟨⟨Z405,(R Z3900 u20 20),Z405,Z405⟩,(R u85 Z1170 85),(R u101 Z1941 101),(R u57 Z2914 57)⟩,⟨⟨Z556,Z3977,Z556,Z556⟩,Z1364,(R u37 Z2284 37),Z3166⟩,⟨⟨Z779,Z4058,Z779,Z779⟩,Z1545,Z2511,Z3427⟩⟩,⟨⟨⟨Z113,Z3789,Z113,Z113⟩,(R Z1039 u92 92),(R Z1734 u42 42),Z2797⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,Z1220,(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3997,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u60 Z1404 60),(R u112 Z2358 112),Z3231⟩,⟨⟨Z815,Z4078,Z815,Z815⟩,Z1563,(R Z2591 u122 122),Z3521⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,(R u21 Z1077 21),(R Z1815 u100 100),Z2840⟩,⟨⟨(R u106 Z500 106),Z3940,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u57 Z1248 57),(R Z2086 u42 42),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z669 u69 69),(R Z4018 u20 20),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),Z2394,Z3262⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4101,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1591,Z2642,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4144,Z954,Z954⟩,(R Z1631 u64 64),Z2686⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,(R u21 Z1141 21),(R u37 Z1908 37),Z2889⟩,⟨⟨Z541,(R Z3963 u20 20),Z541,Z541⟩,Z1331,(R Z2217 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z734,Z4043,Z734,Z734⟩,Z1529,Z2434,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,Z988,(R Z1658 u92 92),Z2768⟩,⟨⟨(R u1 Z421 1),Z3905,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1190,(R u37 Z1961 37),(R u57 Z2919 57)⟩,⟨⟨Z564,(R Z3982 u20 20),Z564,Z564⟩,Z1384,(R u101 Z2310 101),(R Z3181 u64 64)⟩,⟨⟨Z789,Z4063,Z789,Z789⟩,Z1550,Z2542,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R Z1761 u100 100),Z2803⟩,⟨⟨Z473,Z3925,Z473,Z473⟩,Z1225,Z2023,(R u121 Z2941 121)⟩,⟨⟨Z619,Z4003,Z619,Z619⟩,(R u60 Z1413 60),Z2365,(R Z3235 u64 64)⟩,⟨⟨Z820,Z4084,Z820,Z820⟩,Z1572,Z2601,Z3540⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3841,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1083 21),(R u44 Z1829 44),Z2850⟩,⟨⟨(R u106 Z504 106),Z3944,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R u57 Z3010 57)⟩,⟨⟨Z680,(R (R Z4022 u20 20) u100 100),Z680,Z680⟩,Z1503,Z2402,Z3294⟩,⟨⟨Z903,(R Z4107 u100 100),Z903,Z903⟩,Z1597,Z2646,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,Z4149,Z967,Z967⟩,Z1636,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3884,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1154,Z1931,Z2903⟩,⟨⟨Z545,Z3967,Z545,Z545⟩,(R Z1339 u122 122),(R Z2221 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z749,Z4048,Z749,Z749⟩,Z1537,(R u112 Z2477 112),Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,(R u37 (R u1 Z1677 1) 37),Z2777⟩,⟨⟨(R u65 Z440 65),Z3911,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z586,Z3986,Z586,Z586⟩,(R Z1391 u92 92),(R u101 Z2320 101),Z3200⟩,⟨⟨Z805,(R Z4067 u100 100),Z805,Z805⟩,Z1554,Z2562,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),Z1775,Z2814⟩,⟨⟨Z488,Z3930,Z488,Z488⟩,Z1229,(R u112 Z2045 112),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z645,Z4008,Z645,Z645⟩,Z1470,(R u112 Z2369 112),Z3251⟩,⟨⟨Z824,Z4090,Z824,Z824⟩,Z1582,Z2618,Z3563⟩⟩,⟨⟨⟨Z287,Z3860,Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1890 101),Z2856⟩,⟨⟨Z515,Z3948,Z515,Z515⟩,Z1282,(R u106 Z2152 106),(R u57 Z3014 57)⟩,⟨⟨Z694,(R Z4028 u20 20),Z694,Z694⟩,Z1510,(R u112 Z2412 112),(R u112 Z3304 112)⟩,⟨⟨Z921,(R Z4112 u100 100),Z921,Z921⟩,Z1601,Z2650,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,Z4128,Z927,Z927⟩,Z1608,Z2659⟩,⟨⟨Z305,Z3868,Z305,Z305⟩,(R u85 Z1112 85),(R u101 Z1896 101),Z2866⟩,⟨⟨Z528,Z3955,Z528,Z528⟩,Z1309,(R (R u106 Z2168 106) u122 122),(R u121 Z3039 121)⟩,⟨⟨Z719,Z4034,Z719,Z719⟩,Z1515,(R u112 Z2417 112),Z3317⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨Z972,Z4158,Z972,Z972⟩,Z1647,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z3897,Z402,Z402⟩,(R u85 Z1167 85),(R u101 Z1937 101),Z2909⟩,⟨⟨Z551,Z3974,Z551,Z551⟩,Z1352,(R (R u44 (R Z2245 u42 42) 44) u48 48),(R u121 Z3150 121)⟩,⟨⟨Z775,(R Z4053 u100 100),Z775,Z775⟩,Z1542,(R u112 (R Z2486 u108 108) 112),Z3410⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u101 (R u65 Z1704 65) 101),Z2794⟩,⟨⟨(R u65 Z449 65),Z3918,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,(R u101 Z1996 101),(R u57 Z2929 57)⟩,⟨⟨(R Z612 u92 92),Z3992,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u60 Z1398 60),Z2349,(R Z3209 u122 122)⟩,⟨⟨(R u112 Z810 112),Z4074,(R u112 Z810 112),(R u112 Z810 112)⟩,Z1560,Z2586,Z3505⟩⟩,⟨⟨⟨Z172,Z3826,Z172,Z172⟩,(R u85 Z1073 85),Z1811,Z2837⟩,⟨⟨Z497,Z3936,Z497,Z497⟩,(R u57 Z1239 57),(R Z2060 u100 100),(R u57 Z2953 57)⟩,⟨⟨(R Z665 u69 69),Z4015,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1487 85),(R u106 Z2374 106),Z3259⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4096,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1587,Z2630,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z4141,Z932,Z932⟩,(R Z1628 u64 64),Z2674⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,(R u21 Z1131 21),Z1905,(R Z2885 u64 64)⟩,⟨⟨Z534,Z3960,Z534,Z534⟩,Z1313,(R u44 Z2177 44),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z724,(R Z4038 u100 100),Z724,Z724⟩,Z1519,Z2424,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,Z4163,Z983,Z983⟩,(R Z1654 u92 92),Z2764⟩,⟨⟨Z406,Z3901,Z406,Z406⟩,(R u85 Z1171 85),Z1958,(R u57 Z2915 57)⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,Z1365,(R u37 Z2287 37),Z3175⟩,⟨⟨Z780,Z4059,Z780,Z780⟩,Z1547,(R u121 Z2516 121),Z3428⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3792,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1040 u92 92),(R u106 Z1755 106),Z2798⟩,⟨⟨Z462,(R Z3922 u20 20),Z462,Z462⟩,Z1221,Z2009,(R u121 Z2938 121)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3998,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1406,(R u112 Z2359 112),(R Z3232 u64 64)⟩,⟨⟨(R u112 Z816 112),(R Z4079 u100 100),(R u112 Z816 112),(R u112 Z816 112)⟩,Z1566,(R Z2592 u122 122),Z3522⟩⟩,⟨⟨⟨Z181,Z3830,Z181,Z181⟩,(R u21 Z1078 21),Z1819,Z2841⟩,⟨⟨(R u106 Z501 106),Z3941,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u57 Z1251 57),(R u121 (R u106 Z2093 106) 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z670 u69 69),(R Z4019 u20 20),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1496,Z2398,Z3263⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4102,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1592,Z2643,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z4146,Z956,Z956⟩,(R Z1632 u64 64),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z336,Z3881,Z336,Z336⟩,(R u21 Z1142 21),(R u37 Z1910 37),Z2896⟩,⟨⟨Z542,Z3964,Z542,Z542⟩,(R (R Z1336 u92 92) u122 122),(R Z2218 u108 108),(R u57 Z3112 57)⟩,⟨⟨Z740,Z4044,Z740,Z740⟩,Z1530,(R u112 Z2465 112),Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,Z1659,Z2770⟩,⟨⟨Z429,(R Z3906 u100 100),Z429,Z429⟩,Z1191,(R u37 Z1969 37),(R u57 Z2920 57)⟩,⟨⟨Z565,Z3983,Z565,Z565⟩,(R Z1388 u92 92),(R u101 Z2311 101),(R Z3182 u64 64)⟩,⟨⟨Z791,Z4064,Z791,Z791⟩,Z1551,Z2548,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1765,Z2804⟩,⟨⟨Z476,Z3926,Z476,Z476⟩,Z1226,Z2024,(R u121 Z2942 121)⟩,⟨⟨Z621,Z4004,Z621,Z621⟩,(R Z1415 u20 20),(R u112 (R u106 Z2366 106) 112),(R Z3236 u64 64)⟩,⟨⟨(R u112 Z821 112),Z4087,(R u112 Z821 112),(R u112 Z821 112)⟩,Z1573,Z2607,Z3545⟩⟩,⟨⟨⟨Z261,Z3854,Z261,Z261⟩,(R u21 Z1085 21),(R u37 Z1879 37),Z2851⟩,⟨⟨(R u106 Z505 106),Z3945,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u121 Z1274 121),(R u121 Z2106 121),(R u57 Z3011 57)⟩,⟨⟨Z681,(R Z4024 u20 20),Z681,Z681⟩,Z1504,(R Z2404 u48 48),(R u112 Z3298 112)⟩,⟨⟨(R Z904 u20 20),(R Z4108 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1598,Z2647,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,Z4150,Z968,Z968⟩,Z1640,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3885,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1932 101),Z2904⟩,⟨⟨Z546,Z3968,Z546,Z546⟩,(R (R Z1340 u92 92) u122 122),Z2222,(R u121 Z3137 121)⟩,⟨⟨Z756,Z4049,Z756,Z756⟩,Z1538,(R u112 (R Z2482 u108 108) 112),Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R u37 (R u1 Z1678 1) 37),Z2790⟩,⟨⟨(R u65 Z441 65),Z3913,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1203 u20 20),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z592,Z3987,Z592,Z592⟩,(R Z1392 u92 92),(R u101 Z2322 101),Z3204⟩,⟨⟨Z806,Z4069,Z806,Z806⟩,Z1556,Z2563,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1065 85),Z1787,Z2815⟩,⟨⟨(R u106 Z489 106),Z3932,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1230,(R u112 Z2046 112),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z647,Z4009,Z647,Z647⟩,(R u85 Z1475 85),(R u112 Z2370 112),Z3252⟩,⟨⟨Z830,Z4092,Z830,Z830⟩,Z1583,Z2619,Z3564⟩⟩,⟨⟨⟨Z288,Z3861,Z288,Z288⟩,(R u85 Z1107 85),(R u101 Z1891 101),Z2858⟩,⟨⟨Z518,(R Z3949 u100 100),Z518,Z518⟩,Z1288,(R u106 Z2161 106),(R u57 Z3015 57)⟩,⟨⟨Z697,(R Z4029 u20 20),Z697,Z697⟩,Z1511,(R u112 Z2413 112),Z3305⟩,⟨⟨Z922,(R Z4113 u100 100),Z922,Z922⟩,Z1603,(R u60 Z2652 60),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z4129,Z928,Z928⟩,Z1609,(R u60 Z2661 60)⟩,⟨⟨Z308,Z3873,Z308,Z308⟩,Z1128,(R u101 Z1898 101),(R Z2880 u64 64)⟩,⟨⟨Z529,Z3956,Z529,Z529⟩,Z1310,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z720,Z4035,Z720,Z720⟩,Z1516,(R u112 Z2418 112),Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,Z4159,Z979,Z979⟩,Z1648,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z403,Z3898,Z403,Z403⟩,(R u85 Z1168 85),(R u101 Z1938 101),Z2910⟩,⟨⟨Z554,Z3975,Z554,Z554⟩,Z1362,(R u37 Z2278 37),Z3155⟩,⟨⟨Z776,Z4055,Z776,Z776⟩,Z1543,(R u112 (R Z2487 u108 108) 112),Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u92 92),Z1712,Z2795⟩,⟨⟨(R u65 Z450 65),Z3919,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨⟨(R Z613 u108 108),(R Z3993 u100 100),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1400,(R (R Z2351 u42 42) u48 48),(R Z3210 u122 122)⟩,⟨⟨(R u112 Z812 112),Z4075,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1561,(R Z2588 u122 122),Z3517⟩⟩,⟨⟨⟨Z175,Z3827,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R Z1813 u100 100),Z2838⟩,⟨⟨(R u106 Z498 106),Z3938,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u57 Z1242 57),Z2064,(R u57 Z2955 57)⟩,⟨⟨(R Z666 u69 69),Z4016,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1488 85),Z2375,Z3260⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4099,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1588,Z2639,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z4142,Z934,Z934⟩,(R Z1629 u64 64),Z2677⟩,⟨⟨Z332,Z3877,Z332,Z332⟩,(R u21 Z1133 21),(R u37 Z1906 37),Z2887⟩,⟨⟨Z538,Z3961,Z538,Z538⟩,Z1314,Z2213,Z3105⟩,⟨⟨Z728,Z4040,Z728,Z728⟩,Z1520,Z2425,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,Z4164,Z984,Z984⟩,(R Z1655 u92 92),Z2766⟩,⟨⟨(R u1 Z408 1),Z3902,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,(R u37 Z1959 37),(R u57 Z2916 57)⟩,⟨⟨Z558,Z3980,Z558,Z558⟩,Z1366,(R u37 Z2291 37),(R Z3179 u64 64)⟩,⟨⟨Z783,Z4060,Z783,Z783⟩,Z1548,Z2537,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u92 92),(R u106 Z1756 106),Z2800⟩,⟨⟨Z465,Z3923,Z465,Z465⟩,Z1222,Z2011,(R u121 Z2939 121)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4001,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u60 Z1407 60),(R u106 Z2361 106),(R Z3233 u64 64)⟩,⟨⟨(R u112 Z818 112),(R Z4080 u100 100),(R u112 Z818 112),(R u112 Z818 112)⟩,Z1569,(R Z2593 u122 122),Z3524⟩⟩,⟨⟨⟨Z184,Z3833,Z184,Z184⟩,(R u21 Z1080 21),(R u44 Z1820 44),Z2842⟩,⟨⟨Z502,Z3942,Z502,Z502⟩,(R u121 Z1265 121),(R u121 (R u106 Z2096 106) 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z671,(R Z4020 u20 20),Z671,Z671⟩,Z1500,Z2399,Z3292⟩,⟨⟨Z883,(R Z4104 u100 100),Z883,Z883⟩,Z1595,Z2644,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4147,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1634,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,(R u21 Z1143 21),(R u37 Z1911 37),Z2900⟩,⟨⟨Z543,Z3965,Z543,Z543⟩,(R (R Z1337 u92 92) u122 122),(R Z2219 u108 108),(R u57 Z3117 57)⟩,⟨⟨Z745,Z4045,Z745,Z745⟩,Z1532,(R u112 Z2471 112),Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,(R u37 (R u1 Z1666 1) 37),Z2771⟩,⟨⟨(R u65 Z434 65),Z3908,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u37 Z1970 37),(R u57 Z2921 57)⟩,⟨⟨Z566,Z3984,Z566,Z566⟩,(R Z1389 u92 92),(R u101 Z2316 101),(R Z3184 u64 64)⟩,⟨⟨Z794,Z4065,Z794,Z794⟩,Z1552,Z2554,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),Z1771,Z2806⟩,⟨⟨(R Z481 u42 42),Z3927,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1227,Z2030,(R u121 Z2943 121)⟩,⟨⟨Z622,Z4006,Z622,Z622⟩,Z1447,(R u112 (R u106 Z2367 106) 112),Z3246⟩,⟨⟨(R u112 Z822 112),Z4088,(R u112 Z822 112),(R u112 Z822 112)⟩,Z1574,Z2615,Z3546⟩⟩,⟨⟨⟨Z262,Z3858,Z262,Z262⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),Z2852⟩,⟨⟨Z506,Z3946,Z506,Z506⟩,(R u121 Z1277 121),(R u121 Z2109 121),(R u57 Z3012 57)⟩,⟨⟨Z684,(R Z4026 u20 20),Z684,Z684⟩,Z1506,(R u112 Z2409 112),Z3299⟩,⟨⟨(R Z906 u20 20),(R Z4109 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1599,Z2648,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z4152,Z969,Z969⟩,Z1641,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z374,Z3886,Z374,Z374⟩,(R u85 Z1157 85),(R u101 Z1933 101),Z2906⟩,⟨⟨Z547,(R Z3969 u100 100),Z547,Z547⟩,Z1341,(R u60 (R u44 Z2231 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z760,Z4050,Z760,Z760⟩,Z1539,(R u112 (R Z2483 u108 108) 112),Z3349⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u101 (R u65 Z1692 65) 101),Z2791⟩,⟨⟨(R u65 Z443 65),Z3914,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1205 u20 20),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z593,Z3988,Z593,Z593⟩,Z1393,Z2325,(R Z3205 u122 122)⟩,⟨⟨(R u112 Z807 112),Z4071,(R u112 Z807 112),(R u112 Z807 112)⟩,Z1557,Z2565,Z3498⟩⟩,⟨⟨⟨Z146,Z3820,Z146,Z146⟩,(R u85 Z1066 85),Z1808,Z2823⟩,⟨⟨(R u106 Z492 106),Z3933,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1231,(R u112 Z2051 112),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z648,Z4010,Z648,Z648⟩,(R u85 Z1478 85),(R u112 Z2371 112),Z3255⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4093,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1584,Z2625,Z3566⟩⟩,⟨⟨⟨Z291,Z3862,Z291,Z291⟩,(R u85 Z1109 85),(R u101 Z1892 101),Z2859⟩,⟨⟨Z520,Z3951,Z520,Z520⟩,Z1289,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3036 121)⟩,⟨⟨Z698,(R Z4030 u20 20),Z698,Z698⟩,Z1512,(R u112 Z2414 112),(R u112 Z3306 112)⟩,⟨⟨Z923,Z4125,Z923,Z923⟩,Z1605,Z2653,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4131,Z929,Z929⟩,Z1611,(R u60 Z2664 60)⟩,⟨⟨Z309,Z3874,Z309,Z309⟩,Z1129,(R u101 Z1901 101),(R Z2881 u64 64)⟩,⟨⟨Z531,Z3957,Z531,Z531⟩,Z1311,Z2170,(R u121 Z3041 121)⟩,⟨⟨Z721,Z4036,Z721,Z721⟩,Z1517,Z2420,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z4160,Z980,Z980⟩,Z1652,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,Z3899,Z404,Z404⟩,(R u85 Z1169 85),(R u101 Z1939 101),Z2911⟩,⟨⟨Z555,Z3976,Z555,Z555⟩,Z1363,(R u37 Z2281 37),Z3158⟩,⟨⟨Z777,Z4057,Z777,Z777⟩,Z1544,(R u57 Z2490 57),Z3418⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z1724,Z2796⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,Z1219,(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z3994 u100 100),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u60 Z1401 60),(R u112 (R u106 Z2356 106) 112),Z3211⟩,⟨⟨(R u112 Z813 112),Z4077,(R u112 Z813 112),(R u112 Z813 112)⟩,Z1562,(R Z2589 u122 122),Z3519⟩⟩,⟨⟨⟨Z178,Z3828,Z178,Z178⟩,Z1076,(R Z1814 u100 100),Z2839⟩,⟨⟨Z499,Z3939,Z499,Z499⟩,(R u57 Z1245 57),(R u57 Z2083 57),Z2999⟩,⟨⟨(R Z668 u69 69),(R Z4017 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1490 85),Z2382,Z3261⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4100,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1589,Z2641,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4143,Z936,Z936⟩,(R Z1630 u64 64),Z2680⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,(R u21 Z1140 21),(R u37 Z1907 37),Z2888⟩,⟨⟨Z539,Z3962,Z539,Z539⟩,Z1319,Z2214,(R u57 Z3106 57)⟩,⟨⟨Z731,Z4042,Z731,Z731⟩,Z1527,Z2427,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,Z4167,Z985,Z985⟩,(R Z1657 u92 92),Z2767⟩,⟨⟨(R u1 Z415 1),Z3904,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1182,(R u37 Z1960 37),(R u57 Z2918 57)⟩,⟨⟨Z559,(R Z3981 u20 20),Z559,Z559⟩,Z1379,(R u101 Z2304 101),(R Z3180 u64 64)⟩,⟨⟨Z785,Z4061,Z785,Z785⟩,Z1549,Z2541,Z3447⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1045 21),(R u106 Z1758 106),Z2802⟩,⟨⟨Z471,Z3924,Z471,Z471⟩,Z1223,Z2017,(R u121 Z2940 121)⟩,⟨⟨Z618,Z4002,Z618,Z618⟩,(R u60 Z1410 60),(R u106 Z2362 106),(R Z3234 u64 64)⟩,⟨⟨(R u112 Z819 112),Z4083,(R u112 Z819 112),(R u112 Z819 112)⟩,Z1571,Z2594,Z3525⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3835,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1081 21),(R u44 Z1827 44),Z2849⟩,⟨⟨(R u106 Z503 106),(R Z3943 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2100 106) 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z678,(R Z4021 u20 20),Z678,Z678⟩,Z1501,Z2401,(R u112 Z3293 112)⟩,⟨⟨Z901,(R Z4106 u100 100),Z901,Z901⟩,Z1596,Z2645,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4148,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1635,Z2700⟩,⟨⟨(R Z347 u69 69),Z3883,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1913 37),Z2901⟩,⟨⟨Z544,Z3966,Z544,Z544⟩,(R (R Z1338 u92 92) u122 122),(R Z2220 u108 108),(R u57 Z3118 57)⟩,⟨⟨Z747,Z4046,Z747,Z747⟩,Z1533,(R u112 Z2476 112),Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1019,(R u37 (R u1 Z1672 1) 37),Z2776⟩,⟨⟨(R u65 Z437 65),Z3910,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,(R u37 Z1972 37),(R u57 Z2922 57)⟩,⟨⟨(R u44 Z578 44),Z3985,(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1390 u92 92),(R u101 Z2317 101),Z3192⟩,⟨⟨Z804,Z4066,Z804,Z804⟩,Z1553,Z2560,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),Z1773,Z2811⟩,⟨⟨Z486,(R Z3928 u100 100),Z486,Z486⟩,Z1228,(R Z2033 u48 48),(R u121 Z2944 121)⟩,⟨⟨(R Z643 u5 5),Z4007,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),(R u112 (R u106 Z2368 106) 112),Z3247⟩,⟨⟨(R u112 Z823 112),Z4089,(R u112 Z823 112),(R u112 Z823 112)⟩,Z1580,Z2616,Z3551⟩⟩,⟨⟨⟨Z285,Z3859,Z285,Z285⟩,(R u85 Z1104 85),(R u101 Z1889 101),Z2855⟩,⟨⟨Z512,Z3947,Z512,Z512⟩,(R u121 Z1280 121),(R u106 Z2148 106),(R u57 Z3013 57)⟩,⟨⟨Z687,(R Z4027 u20 20),Z687,Z687⟩,Z1507,(R u112 Z2411 112),(R u112 Z3300 112)⟩,⟨⟨Z920,(R Z4110 u100 100),Z920,Z920⟩,Z1600,(R u60 Z2649 60),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z4153,Z970,Z970⟩,Z1642,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z3895,Z400,Z400⟩,(R u85 Z1159 85),(R u101 Z1934 101),Z2907⟩,⟨⟨Z548,Z3971,Z548,Z548⟩,Z1346,(R u60 (R u44 Z2233 44) 60),(R u121 Z3143 121)⟩,⟨⟨Z772,Z4051,Z772,Z772⟩,Z1540,(R u112 (R Z2484 u108 108) 112),Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R u101 (R u65 Z1698 65) 101),Z2792⟩,⟨⟨(R u65 Z446 65),Z3916,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨Z596,Z3990,Z596,Z596⟩,Z1395,Z2329,(R Z3206 u122 122)⟩,⟨⟨Z808,Z4072,Z808,Z808⟩,Z1558,Z2567,Z3500⟩⟩,⟨⟨⟨Z148,Z3823,Z148,Z148⟩,(R u85 Z1068 85),Z1809,Z2824⟩,⟨⟨(R u106 Z495 106),Z3934,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1232,(R u112 Z2052 112),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z656,Z4013,Z656,Z656⟩,(R u85 Z1481 85),(R u106 Z2372 106),Z3257⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4094,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1585,Z2626,Z3568⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3864,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1894 101),Z2860⟩,⟨⟨Z522,Z3953,Z522,Z522⟩,Z1290,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3037 121)⟩,⟨⟨Z700,(R Z4032 u20 20),Z700,Z700⟩,Z1513,(R u112 Z2415 112),(R u112 Z3310 112)⟩,⟨⟨Z924,Z4126,Z924,Z924⟩,Z1606,(R u60 Z2655 60),Z3620⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
