import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2534192 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454307012636) (lf 155653) (lf 155653)) (lf 1925293) (lf 14832771277) (lf 9445818463007429755056)) (node (node (lf 96216999387271) (lf 105565196386356) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 9076798001593970114710) (lf 139105067180253)) (node (node (lf 10805747849) (lf 138552827412566) (lf 10805747849) (lf 10805747849)) (lf 68723839311917) (lf 1008928926708973726) (lf 3211559)) (node (lf 303139) (lf 17248559295) (lf 1080992019110232232) (lf 3178861))) (node (node (node (lf 1089541) (lf 126454441230366) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 62128917192781) (lf 2056419)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 9224371956933029675162) (lf 141304358756543)) (node (node (lf 51129505521685) (lf 16913358972) (lf 51129505521685) (lf 51129505521685)) (lf 9298023808194401697964) (lf 1153045214564843680) (lf 3375413)) (node (lf 11611185285) (lf 112713432342661) (lf 16175177933) (lf 3375481))) (node (node (node (lf 10134560903) (lf 13422362659) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122137102) (lf 1080978823225868432) (lf 8523800663)) (node (node (lf 1220741) (lf 131954281152576) (lf 1220741) (lf 1220741)) (lf 11437512780695877238806) (lf 139103322218701) (lf 141304224555201)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 127005875364007) (lf 127008023044231) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 11342520455) (lf 17046986878) (lf 11342520455) (lf 11342520455)) (lf 62125695672361) (lf 120960373522580) (lf 8523833435)) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (lf 12819341499) (lf 69825364451359) (lf 3416479)) (node (lf 123705863954589) (lf 105015642808479) (lf 7047274569) (lf 3490135)) (node (lf 11879653543) (lf 1044949476249747592) (lf 62129722499121) (lf 123154966773776)))) (node (node (node (node (lf 286739) (lf 139648446742556) (lf 286739) (lf 286739)) (lf 1532067) (lf 15906480325) (lf 1007735)) (node (node (lf 82209907429036952849055752) (lf 117659824472116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497320616) (lf 189122443133000) (lf 1153060609606779068)) (node (node (lf 17044376608787) (lf 15772418144) (lf 17044376608787) (lf 17044376608787)) (lf 68723570810909) (lf 6510338141) (lf 3424553)) (node (lf 1351843) (lf 17248559265) (lf 876643) (lf 3244399))) (node (node (node (lf 11074084997) (lf 139648580960286) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 101553310987325458780586000) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 15772074038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363716799950764785700) (lf 68725987057741) (lf 9445881521099733975230)) (node (node (lf 103914386186389) (lf 139654083887216) (lf 103914386186389) (lf 103914386186389)) (lf 1564735) (lf 1892579) (lf 3522869)) (node (lf 30239724216359) (lf 1679557) (lf 132507057627309) (lf 3473785))) (node (node (node (lf 13355835527) (lf 15033172003) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 12470404365078690807826) (lf 7986667575)) (node (node (lf 12147925125) (lf 13423370312) (lf 12147925125) (lf 12147925125)) (lf 12953510069) (lf 14832738461) (lf 1157563658807279808)) (node (lf 1318945) (lf 69823216607263) (lf 131407277777095) (lf 3522881)) (node (lf 8486285992611741450374) (lf 1646665) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 110510650499205) (lf 11274838056) (lf 110510650499205) (lf 110510650499205)) (lf 62125695639569) (lf 6376054807) (lf 16980598971)) (node (node (lf 14429642887) (lf 123158724870216) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 105784551419033653416149022) (lf 3383707)) (node (lf 106113677910161) (lf 9371810785588751548590) (lf 7584161833) (lf 3277149)) (node (lf 15637749925) (lf 1794253) (lf 13577312604388730732592) (lf 86871887822876)))) (node (node (node (node (lf 1335429) (lf 98966650126366) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 15906480269) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 14967087323) (lf 69827243663455)) (node (node (lf 120407194837147) (lf 15435915366) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3195179)) (node (lf 1351717) (lf 680003) (lf 1925347) (lf 3408241))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 132506252353741) (lf 958517)) (node (node (lf 1243008891726479364) (lf 12885450816) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11363716799950764670996) (lf 15101305051) (lf 141304359002353)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 127558517031076) (lf 3473719)) (node (lf 56627600613383) (lf 1630279) (lf 9298240007368015970476) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1925155) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 14698602707) (lf 16577781975)) (node (node (lf 47832446984211) (lf 15033983072) (lf 47832446984211) (lf 47832446984211)) (lf 1581237) (lf 1826911) (lf 3227907)) (node (lf 53328528793617) (lf 106115691405471) (lf 9076870068535266394278) (lf 3244363)) (node (lf 57727112241189) (lf 110514274869385) (lf 1080995317913796782) (lf 10939924496))) (node (node (node (lf 11342585993) (lf 123156577386536) (lf 11342585993) (lf 11342585993)) (lf 97318524493969) (lf 103367511432038389123694614) (lf 9372081034554964132026)) (node (node (lf 100615985488007) (lf 131954818023496) (lf 100615985488007) (lf 100615985488007)) (lf 68723839311931) (lf 123710025195679) (lf 3490067)) (node (lf 12953329821) (lf 35738356260913) (lf 15638257833) (lf 3514795)) (node (lf 368675) (lf 128657491853506) (lf 141303419347121) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 7449747535) (lf 2056439)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 16846151899) (lf 14093884496544902398014)) (node (node (lf 981886983952629915) (lf 139653412798566) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472861) (lf 1153045214564942032) (lf 3326251)) (node (lf 11611218085) (lf 1728707) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 123709085524113) (lf 974951)) (node (node (lf 10537312403) (lf 123158187999296) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 14832853149) (lf 141304358904001)) (node (lf 122608365609119) (lf 69823350956079) (lf 61029942616103) (lf 3522875)) (node (lf 127005338443943) (lf 56630687948871) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 16107462768) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 14832672917) (lf 2056315)) (node (node (lf 10256777031044682629126) (lf 1925315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228358203) (lf 69825498701903) (lf 3318163)) (node (lf 53330676293661) (lf 140200686117039) (lf 1908841) (lf 3211601)) (node (lf 10920940888539839889416) (lf 1044949476249747652) (lf 62129856946281) (lf 9664225296))) (node (node (node (lf 112709673787525) (lf 131952670539816) (lf 112709673787525) (lf 112709673787525)) (lf 97318390276241) (lf 999917328870719638) (lf 14020088513050675216444)) (node (node (lf 10805764245) (lf 126458199326806) (lf 10805764245) (lf 10805764245)) (lf 35738221977645) (lf 140202699612375) (lf 3293463)) (node (lf 15100813457) (lf 1441187619047604256) (lf 16175145161) (lf 3408231)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 9445818464107210014896) (lf 13087506460))))) (node (node (node (node (node (lf 286725) (lf 15771861020) (lf 286725) (lf 286725)) (lf 1433763) (lf 15906513101) (lf 1007733)) (node (node (lf 96217938927759) (lf 12080144436) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 794711) (lf 141304224653533)) (node (node (lf 1319061) (lf 139652339056726) (lf 1319061) (lf 1319061)) (lf 68723839311901) (lf 1144037465621479582) (lf 3309863)) (node (lf 319523) (lf 12953559217) (lf 1925227) (lf 3260781))) (node (node (node (lf 1409359877) (lf 15771877406) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 53331750395921) (lf 2056403)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 1810525) (lf 140203773386943)) (node (node (lf 51131384602653) (lf 17046683755) (lf 51131384602653) (lf 51131384602653)) (lf 9298023808194401697948) (lf 1153045214430625952) (lf 3391797)) (node (lf 12148056197) (lf 1646789) (lf 16175177901) (lf 3408249))) (node (node (node (lf 11208302727) (lf 13423108168) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 1080987069898653840) (lf 8523800631)) (node (node (lf 1482901) (lf 138551351017536) (lf 1482901) (lf 1482901)) (lf 11437512784544503480342) (lf 123709890863261) (lf 141303419248833)) (node (lf 8191210140627843104910) (lf 34638307647519) (lf 108203214782563847118569510) (lf 3408193)) (node (lf 127005875298439) (lf 963880284776317062) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 13490004103) (lf 98967321215016) (lf 13490004103) (lf 13490004103)) (lf 62126769446957) (lf 14765555860) (lf 8523833403)) (node (node (lf 12282224791) (lf 17046683715) (lf 12282224791) (lf 12282224791)) (lf 12685107355) (lf 69825364418639) (lf 3449251)) (node (lf 10805829777) (lf 140200551833775) (lf 7047274537) (lf 3539287)) (node (lf 128104984289447) (lf 1044949476249731208) (lf 13577312605488510992464) (lf 15771762704)))) (node (node (node (node (lf 9518817198302440767492) (lf 10603487262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 13758931085) (lf 974899)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 1794139) (lf 1139548160517701820)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (lf 68723570745373) (lf 53332690051105) (lf 3457321)) (node (lf 1368227) (lf 9445602264933595480224) (lf 1007723) (lf 3285391))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 123709085556937) (lf 1728691)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 11363716799950764785684) (lf 68725987057693) (lf 9445881521099197104318)) (node (node (lf 103914654638229) (lf 139654889193596) (lf 103914654638229) (lf 103914654638229)) (lf 35738356244535) (lf 15906414757) (lf 3359031)) (node (lf 56628003282983) (lf 13758931077) (lf 16980484301) (lf 3506553))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 1761491) (lf 17114783975)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 1499317) (lf 16980353181) (lf 3162371)) (node (lf 35736342749213) (lf 96111964126363120197550110) (lf 131407277777063) (lf 3547567)) (node (lf 8486322024707295297670) (lf 5436416071) (lf 140203907735727) (lf 85771570872336))) (node (node (node (lf 11342520453) (lf 13087604776) (lf 11342520453) (lf 11342520453)) (lf 62126769446929) (lf 52232641470535) (lf 17114816731)) (node (node (lf 14429905047) (lf 126457259802696) (lf 14429905047) (lf 14429905047)) (lf 9224227824150620029082) (lf 105785658228184424664121374) (lf 3178761)) (node (lf 123705863954577) (lf 9371810785588751548574) (lf 7047028777) (lf 3211615)) (node (lf 15637815465) (lf 1925325) (lf 141303419363565) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 100066161770526) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 16846135515) (lf 69826975227999)) (node (node (lf 120407194820755) (lf 15772467302) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138605) (lf 141302345490653) (lf 3244331)) (node (lf 29140078370853) (lf 811075) (lf 2056427) (lf 3441009))) (node (node (node (lf 11074183301) (lf 12214255651) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 123709085556881) (lf 8389566517)) (node (node (lf 10537312403) (lf 13087801408) (lf 10537312403) (lf 10537312403)) (lf 12685058213) (lf 139103322218715) (lf 141304359002337)) (node (lf 8117414157133615890572) (lf 35738356211743) (lf 129757540286628) (lf 3506487)) (node (lf 56628540203047) (lf 56630151028807) (lf 1957999) (lf 3375485))) (node (node (node (lf 1122313) (lf 1335403) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14430134419) (lf 16577781943)) (node (node (lf 30238650327047) (lf 15435874371) (lf 30238650327047) (lf 30238650327047)) (lf 1482921) (lf 69825498701915) (lf 3252619)) (node (lf 53330676293663) (lf 140200686117051) (lf 8781695141208057757862) (lf 3260747)) (node (lf 26940786663433) (lf 128107132035271) (lf 1144046262788374702) (lf 92368640737296))) (node (node (node (lf 13490069641) (lf 126455112319016) (lf 13490069641) (lf 13490069641)) (lf 132503030849705) (lf 135804653068487) (lf 2072701)) (node (node (lf 118208171532423) (lf 138551887888456) (lf 118208171532423) (lf 118208171532423)) (lf 33539064504349) (lf 140202833862871) (lf 3178773)) (node (lf 15100813469) (lf 35738356162593) (lf 132506789404873) (lf 3228003)) (node (lf 483373) (lf 1679437) (lf 141303419314353) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 109961766567966) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 6375989319) (lf 2023651)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 14967070875) (lf 14093884496544365527102)) (node (node (lf 981886983818403986) (lf 16107044971) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971869) (lf 1013431976714698912) (lf 3457327)) (node (lf 12148088997) (lf 1859779) (lf 13429734148749316948012) (lf 3391859))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 132505178546321) (lf 974935)) (node (node (lf 10537312389) (lf 126456722931776) (lf 10537312389) (lf 10537312389)) (lf 11437260579116744491030) (lf 15101305037) (lf 141304358772929)) (node (lf 122606218043535) (lf 69823350956063) (lf 61029808136231) (lf 3162431)) (node (lf 100616656707719) (lf 127008023060679) (lf 69826572574799) (lf 3539325))) (node (node (node (lf 9740205138888510980100) (lf 16912449571) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446959) (lf 14765670596) (lf 8523849851)) (node (node (lf 10671546515) (lf 16107044931) (lf 10671546515) (lf 10671546515)) (lf 4228341811) (lf 53332689936415) (lf 3326211)) (node (lf 53330676293649) (lf 140200686117023) (lf 7584161895) (lf 3277139)) (node (lf 10920940892388331929608) (lf 936859236700815496) (lf 62129856946225) (lf 13087408144))) (node (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 1108007568553951382) (lf 14020088513050138345532)) (node (node (lf 10134659209) (lf 14362173526) (lf 10134659209) (lf 10134659209)) (lf 35738221977629) (lf 122610245099679) (lf 3178789)) (node (lf 15101075617) (lf 1441187618913386528) (lf 16175145129) (lf 3424615)) (node (lf 1433773) (lf 5436448781) (lf 8892402629997261095088) (lf 109961632350236))))) (node (node (node (node (node (lf 155655) (lf 131951865233436) (lf 155655) (lf 155655)) (lf 1532079) (lf 14027432077) (lf 958563)) (node (node (lf 95667176464518) (lf 13087703092) (lf 95667176464518) (lf 95667176464518)) (lf 132504104607889) (lf 712777) (lf 1153060609606910172)) (node (node (lf 1220745) (lf 126458870415456) (lf 1220745) (lf 1220745)) (lf 33538661785629) (lf 1144036915530088606) (lf 3375401)) (node (lf 417827) (lf 12953460897) (lf 893035) (lf 3309933))) (node (node (node (lf 2483200005) (lf 131951999451166) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 62128917192777) (lf 2056371)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 68725987057755) (lf 9445881521099734106334)) (node (node (lf 51129237020685) (lf 17047576702) (lf 51129237020685) (lf 51129237020685)) (lf 9298023808194401632412) (lf 1859683) (lf 3424565)) (node (lf 6641602578041397330052) (lf 13490495621) (lf 139104396091597) (lf 3424633))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 1728595) (lf 7986798679)) (node (node (lf 10537312389) (lf 139650862661696) (lf 10537312389) (lf 10537312389)) (lf 12282290327) (lf 139103322218653) (lf 1157564759124345024)) (node (lf 8191210140627843072142) (lf 69823216672815) (lf 108203214782563297027211302) (lf 3440961)) (node (lf 6715398561535624495238) (lf 1035937878814244998) (lf 110621361578709332567638062) (lf 3473791))) (node (node (node (lf 110512261111943) (lf 100066832859176) (lf 110512261111943) (lf 110512261111943)) (lf 35737416572945) (lf 1761367) (lf 17114833147)) (node (node (lf 14429708439) (lf 17047249022) (lf 14429708439) (lf 14429708439)) (lf 12819325083) (lf 69825364418591) (lf 3514795)) (node (lf 12953329823) (lf 140200551833759) (lf 57731273269289) (lf 3211609)) (node (lf 11342766217) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 10940039198) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 15906611405) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 87421711769747) (lf 138553498501216) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187765) (lf 6510338129) (lf 3522857)) (node (lf 1466531) (lf 1597507) (lf 1941739) (lf 3342703))) (node (node (node (lf 10000375941) (lf 11275624488) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 132505178579145) (lf 1126035161941164210)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 11363716796102272647188) (lf 68725718491165) (lf 9445881518900173848766)) (node (lf 121506572181645) (lf 35738356244511) (lf 129757943185604) (lf 3408183)) (node (lf 30239321546759) (lf 13758931077) (lf 16980484269) (lf 3539321))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 1794259) (lf 17114783959)) (node (node (lf 30238650327059) (lf 14362894422) (lf 30238650327059) (lf 30238650327059)) (lf 1581239) (lf 139103053652125) (lf 3187075)) (node (lf 53328528793629) (lf 96114251527134608856825886) (lf 131407143297191) (lf 3162443)) (node (lf 1384489) (lf 4899528713) (lf 140203773452463) (lf 86871082516496))) (node (node (node (lf 13490004101) (lf 109962437656616) (lf 13490004101) (lf 13490004101)) (lf 91880723694654925561987088) (lf 52232641470487) (lf 17114816699)) (node (node (lf 118208171532435) (lf 13422649416) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 123710025195735) (lf 3326217)) (node (lf 123708011454623) (lf 9371810785588483047582) (lf 16175145191) (lf 3318163)) (node (lf 8560081976655523119240) (lf 1794243) (lf 132507192107217) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 5436465223) (lf 679987)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 14832853147) (lf 14093884496544902529118)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472885) (lf 123710025113761) (lf 3260715)) (node (lf 29139809902597) (lf 1614019) (lf 1941613) (lf 3457393))) (node (node (node (lf 13221666949) (lf 12215148598) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 132505178579089) (lf 2023543)) (node (node (lf 12147925139) (lf 109964048269376) (lf 12147925139) (lf 12147925139)) (lf 103915996881045) (lf 123709890977949) (lf 141304359002305)) (node (lf 1302559) (lf 69823350956087) (lf 129757942939812) (lf 3522871)) (node (lf 56628540137479) (lf 56630687899719) (lf 69826572574823) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 1925283) (lf 22541129293831) (lf 22541129293831)) (lf 35737416622121) (lf 14698569875) (lf 16577650871)) (node (node (lf 47832447049751) (lf 15436636262) (lf 47832447049751) (lf 47832447049751)) (lf 1581225) (lf 69825498701911) (lf 3260675)) (node (lf 35736342732817) (lf 140200686117047) (lf 9076843046387410583718) (lf 3293515)) (node (lf 10920688686960707141640) (lf 114912455614601) (lf 1144045712696983726) (lf 98965710602256))) (node (node (node (lf 110512261177481) (lf 11275165736) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783057) (lf 122609976533143) (lf 14020088513050675347548)) (node (node (lf 118209782210711) (lf 139651399532616) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 123710025162911) (lf 3293461)) (node (lf 123705863938193) (lf 1441187619047702576) (lf 132506789404841) (lf 3309923)) (node (lf 385059) (lf 5436448837) (lf 132506789224625) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 7449862223) (lf 2023635)) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 14698569883) (lf 14093884494345342271550)) (node (node (lf 981886983952621714) (lf 16108052592) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905906333) (lf 1153045214564941984) (lf 3178801)) (node (lf 11342749829) (lf 13758963909) (lf 13429788191944845393964) (lf 3473779))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 132506252353681) (lf 974903)) (node (node (lf 12147990677) (lf 12885778496) (lf 12147990677) (lf 12147990677)) (lf 11437512784544503578662) (lf 16980386013) (lf 141304224686305)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 108203214782563847118798918) (lf 3277119)) (node (lf 127005875314855) (lf 118210990497927) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 9731907719) (lf 16912769148) (lf 9731907719) (lf 9731907719)) (lf 35737416605737) (lf 14765670548) (lf 8389615707)) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (lf 8254906427) (lf 69825498701855) (lf 3350935)) (node (lf 10805829789) (lf 105015911309471) (lf 62129454243913) (lf 3359063)) (node (lf 10920940892388331913224) (lf 8560226109437932765320) (lf 62129856913457) (lf 109960827043856))) (node (node (node (lf 918828892453707908) (lf 139649252048936) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 1108003719927611542) (lf 114852565098911132447113276)) (node (node (lf 1237141) (lf 15772336214) (lf 1237141) (lf 1237141)) (lf 68723839311925) (lf 140202699612319) (lf 3227941)) (node (lf 123708011454609) (lf 12953575601) (lf 15638012073) (lf 3457383)) (node (lf 1417379) (lf 7315628109) (lf 9445818464107209818288) (lf 117658213859356))))) (node (node (node (node (node (lf 286727) (lf 138548935098396) (lf 286727) (lf 286727)) (lf 1925295) (lf 14832738501) (lf 958515)) (node (node (lf 95668115988614) (lf 109963242962996) (lf 95668115988614) (lf 95668115988614)) (lf 7084346957107568115856) (lf 794697) (lf 1153060609606910140)) (node (node (lf 87970997764232) (lf 15033262176) (lf 87970997764232) (lf 87970997764232)) (lf 68723570810925) (lf 1843297) (lf 3408169)) (node (lf 811043) (lf 17248559281) (lf 909419) (lf 3211631))) (node (node (node (lf 78582687194285503361908741) (lf 138549069316126) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906218149) (lf 62127843385361) (lf 1859795)) (node (node (lf 14161240211) (lf 12214689846) (lf 14161240211) (lf 14161240211)) (lf 11363464594523139899412) (lf 68725718605853) (lf 9445881521099734106302)) (node (node (lf 88521223397525) (lf 138554572243056) (lf 88521223397525) (lf 88521223397525)) (lf 9298023808193998979228) (lf 13060772241828601151522) (lf 3473717)) (node (lf 1368103) (lf 13490495621) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 11879702671) (lf 5839151123) (lf 7986798647)) (node (node (lf 12147990677) (lf 13422362691) (lf 12147990677) (lf 12147990677)) (lf 9076653868811560468630) (lf 16980353229) (lf 1157564759124213952)) (node (lf 8191210140077751713934) (lf 69823216672799) (lf 135805726957799) (lf 3473729)) (node (lf 8486322024707362447522) (lf 1035945575395639430) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 9731907717) (lf 105564391079976) (lf 9731907717) (lf 9731907717)) (lf 62126769446953) (lf 6376054855) (lf 16980599003)) (node (node (lf 12282159239) (lf 117661166649416) (lf 12282159239) (lf 12282159239)) (lf 12550824091) (lf 69825364353055) (lf 3547567)) (node (lf 15100813471) (lf 7084410014100092207262) (lf 7584161865) (lf 3178845)) (node (lf 11879653541) (lf 1679555) (lf 13577312605488242360368) (lf 139647641436176)))) (node (node (node (node (lf 1204357) (lf 92369580261406) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 14832738445) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 6241869907) (lf 2089087)) (node (node (lf 102815008792731) (lf 139653010145376) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 6510321697) (lf 3162411)) (node (lf 1859747) (lf 581699) (lf 1958123) (lf 3375473))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 114912724066449) (lf 1024117)) (node (node (lf 29139004465157) (lf 139650191573046) (lf 29139004465157) (lf 29139004465157)) (lf 93091568025196665124454420) (lf 12839366271999406604316) (lf 9408965512754617893054)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 129757943185572) (lf 3424567)) (node (lf 56628540153895) (lf 1613957) (lf 15906480301) (lf 3187075))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 1728659) (lf 17114783927)) (node (node (lf 47830836371475) (lf 15033172035) (lf 47830836371475) (lf 47830836371475)) (lf 1499305) (lf 9298167940976811278492) (lf 3195139)) (node (lf 35736342749201) (lf 96114251522628260181950494) (lf 9076870068535266394310) (lf 3195211)) (node (lf 26940786663461) (lf 114912455614661) (lf 1144046262788374758) (lf 9663963152))) (node (node (node (lf 110512261111941) (lf 117659019165736) (lf 110512261111941) (lf 110512261111941)) (lf 91882494582086001678942224) (lf 52232641372183) (lf 16846119099)) (node (node (lf 118209782145171) (lf 15772221512) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026805) (lf 140202833862875) (lf 3457297)) (node (lf 10805813393) (lf 1581121) (lf 15638257865) (lf 3490145)) (node (lf 385069) (lf 1925339) (lf 141303419363537) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 6376005711) (lf 111830139851395718072385586)) (node (node (lf 82814444134824463330082835) (lf 139650057355316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 14967070931) (lf 14093884496544902529086)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472877) (lf 141302345490593) (lf 3309867)) (node (lf 10773096719422698307588) (lf 1630403) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 13221798021) (lf 12885426211) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 132506252353737) (lf 1040503)) (node (node (lf 1220755) (lf 117660629778496) (lf 1220755) (lf 1220755)) (lf 846776247694688404) (lf 16980353243) (lf 141304358904033)) (node (lf 52229017165851) (lf 35738356146207) (lf 1892455) (lf 3391803)) (node (lf 88859811084653856798556166) (lf 56629748359175) (lf 62129856897103) (lf 3416479))) (node (node (node (lf 22541129293829) (lf 16107044899) (lf 22541129293829) (lf 22541129293829)) (lf 26941189333009) (lf 14832787605) (lf 206716105818216)) (node (node (lf 47832446984199) (lf 1925187) (lf 47832446984199) (lf 47832446984199)) (lf 105565331554472) (lf 53332690001951) (lf 3293443)) (node (lf 53328528777233) (lf 106115691307167) (lf 9076870067985174806694) (lf 3342667)) (node (lf 10920940892388331929636) (lf 128106595147913) (lf 1974385) (lf 105562780467216))) (node (node (node (lf 13490266249) (lf 15771959336) (lf 13490266249) (lf 13490266249)) (lf 132504104607919) (lf 1108007568553951430) (lf 14020088513050675347516)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860061) (lf 140202833862815) (lf 3277079)) (node (lf 123708011454621) (lf 1441187619047702560) (lf 128108608430249) (lf 3359079)) (node (lf 483363) (lf 6241787981) (lf 9445818464107210014928) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 123155906297886) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686285) (lf 1712209) (lf 2023603)) (node (node (lf 14161191059) (lf 109963377180726) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 16846119067) (lf 141304358887615)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 9445746397716005126304) (lf 3211569)) (node (lf 12148121765) (lf 13758963909) (lf 16980517101) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1597603) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 1080987069898653896) (lf 8523800679)) (node (node (lf 1286293) (lf 15772155968) (lf 1286293) (lf 1286293)) (lf 11437512784544503578646) (lf 15101304989) (lf 141304224686273)) (node (lf 8191075032088930599054) (lf 69823216705591) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 127004935774343) (lf 127007083520135) (lf 69826438291535) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 17046683683) (lf 110510650499207) (lf 110510650499207)) (lf 26941055115281) (lf 14094467220) (lf 8389615675)) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3391749)) (node (lf 88521357631633) (lf 140200551866551) (lf 62129454243881) (lf 3424599)) (node (lf 11342766245) (lf 1044945627757707400) (lf 62129722695729) (lf 117657408552976))) (node (node (node (lf 87420906365063) (lf 100067638165556) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607917) (lf 1108007568553853078) (lf 14020088509751603462204)) (node (node (lf 1237129) (lf 131955757547606) (lf 1237129) (lf 1237129)) (lf 35738221912093) (lf 140202699579551) (lf 3309861)) (node (lf 1335331) (lf 12953575585) (lf 132506789159081) (lf 3539303)) (node (lf 1532077) (lf 14027432133) (lf 9445818464106941382832) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b60a5833306ed 0x24be45b84831171 0x24c645084831145 0xd1c499c65b0d31) (w 0xd6410649358c86 0x1aec291435386a6 0x24e6205807a926f 0xb023aec7bf0eb9)) (q (w 0x1caa49dc5410c26 0x137449a493d8f7e 0x25063db87b4927f 0x7e41a281a90579) (w 0x1b4c37d8713032e 0x2c36586d10d9a 0x16d434b49438c86 0x187431186a4928b))) (q (q (w 0x25262cf8684928f 0x26c08a494b8cce 0xb8c08e4127824e 0xafa4a6c12f0266) (w 0x1f0c39986990c1e 0x1d7c3b086e30dca 0x1b9627883f08dc7 0x1a14399c62308b9)) (q (w 0x253e14782be8ebf 0x1994342495181aa 0x2556326847a92a7 0x1efc3de495781ca) (w 0x19e434c87b312b3 0x256e32d864109ca 0x257606d80e1003d 0x11e623c861d08fd)))) (q (q (q (w 0x32423fc3a508bd 0x19d44a087908193 0xa7408d47918bc6 0x167c44a495f853e) (w 0x186434249619126 0xb4c168886692c7 0xd441ab820c92cb 0x1ef43df87a086a3)) (q (w 0x199435a868886af 0x25a6061845c92cf 0x1d3a4b5c7b70e85 0x1e2c3c1496d8f62) (w 0x5ec0b2881e8f07 0x25c6332868892df 0x1e6637487990c2d 0x13dc4b9c6bb0a39))) (q (q (w 0x1e9c392497582da 0x112c27f89548e4b 0x25de4448811112e 0x195a4bcc55b0bcd) (w 0x24f4390497b8c0a 0x25fe1d183de92fb 0x14b24c0c59f0a59 0xb3c44c49838afa)) (q (w 0xb54432498590ce 0x26164c28987859a 0x15524c4c6e90e41 0x1dc43b7498b8776) (w 0x26364b587228edf 0x11ea4c7c3bb08f9 0xe7422d499189ea 0x265633286869327))))) (q (q (q (q (w 0x1a624cbc3bd08f1 0x1efc3a04999866a 0x25c635989709337 0x1fc24cec93d0e81) (w 0x8e415e499f8186 0xe742314239847a 0x26860ae813e847b 0xab24d1c4370a45)) (q (w 0x181c15349a5851e 0x30c43142a78562 0x1ddc3df878e8563 0x26a62cf868c934f) (w 0x218a36cc6d90df1 0x1be64b2888105aa 0x224a4b2c0c3112d 0x1db43aa49ab8186))) (q (q (w 0x26b60fc83e50e2e 0x1a224d7c3bd003d 0x5940a249b1862a 0x7e436e87189367) (w 0x1c8c3db87a28e33 0x26de225845c936b 0x255a4dcc32906f1 0x574083495789fe)) (q (w 0x267e05f899e9377 0x21fa4dec4cb08b9 0x21924dfc863059e 0x26fe4df82d30596) (w 0x27061ef83ff07c1 0x229a4e1c7b70e45 0x83243ac875059e 0x266c3de49c586be)))) (q (q (q (w 0xdea4e3c3791337 0x5ec44049c9931a 0xe5c4d749cb9116 0x23dc0bd88b6935f) (w 0x5cc0ae881e939b 0x27463d387a4939f 0x275632b89d38e8a 0x12f428e49d786f2)) (q (w 0x5cc08349d982ce 0x277627a847893b7 0x1a623bbc7bf0eed 0x199c25049df8cc2) (w 0x278e260851893c3 0x148a38bc71703f1 0x13dc29049e58946 0x125428e49e782ce))) (q (q (w 0x124420383f093d3 0x7a4f5c5210a46 0x37c40cc80d1032 0x20724f6c0e501d2) (w 0x27b442388cd12ba 0x27be4ce837692bb 0x1ee24f8c0330a61 0x1e9c3dc49f38e4a)) (q (w 0x27d64f986788f73 0x8f24fbc4ab0cf1 0xe8c22f49f98992 0x27f6039810693f7) (w 0xf0a4ffc14906f5 0xebc22f43c3872e 0xddc28786789403 0x1cac3df87410f66)))))) (q (q (q (q (q (w 0x196c19a8643057a 0x28161d4845a9407 0xaf2503c3350579 0x27be321833513de) (w 0xddc4b5c96b0f69 0x1c243d387449413 0x11c437387628e13 0x18cc50147638e6a)) (q (w 0xe8c2984a0385fa 0x19be337862c9417 0xc2425589f50551 0x131c50249f58c66) (w 0xf944b68786941b 0xcec1bc4a0f8b86 0x19943524a1182a6 0x1f0c3d3872e9427))) (q (q (w 0x285634c82bd0e5f 0x2c389879f0da1 0x14c411385b0942f 0x1ed433c4a198a5a) (w 0x1cac1604a1b8dc2 0xebc50c46e98dd2 0x287e14782a8943b 0x281a510c5950a59)) (q (w 0x16ac2964a078c86 0x289614782bc9447 0xc741064a278c86 0x66c29743118622) (w 0x4fc17283689453 0x1b7436d4a2b828a 0x1b7614e862c8db7 0x19d23b0c7710ec1)))) (q (q (q (w 0xcd45134a2d8cb6 0x28be19a8a14944f 0x19e2518c6670c59 0x1ecc33c4a338cb6) (w 0x28de5048678946b 0xaac51cc98d06ed 0x17e42d483f09477 0x8842fb45a9872e)) (q (w 0x19244a842218bfe 0x28f6336820c92a3 0x18cc1bd896b0ced 0x166433b496b85fa) (w 0x29062ed8676947f 0x1b4636986d10015 0x1d3436687810b35 0xa6444846d387ca))) (q (q (w 0x1c36373870c9487 0x83239ac6e70e69 0x1b9c3944a458372 0x1ca650b81f88dcf) (w 0xaf2389c71303f1 0x1d441f24a178c26 0xc36186820c8ea3 0x1b723cac7970f29)) (q (w 0x78410681c50cd2 0x62c2ff82210486 0x13f408884a0948f 0x2941514a498cd6) (w 0x292e2d6852e814b 0x2a526c60f0d31 0xdea365c6cd0d96 0x1e5c38546cd8e86))))) (q (q (q (q (w 0x293e1aa86a68e17 0xb0a51ec5931479 0x1a9a528c6490666 0x182c15d4a538cca) (w 0xa3c16042bb8586 0x2ac251845c8587 0x295e1d7853094ab 0x1aba52cc3471049)) (q (w 0x134423d4a5b86ca 0x183c33c4a5d8196 0x1c8c3da82ab14bf 0x103422d46e18dc2) (w 0x1ed61d784628e47 0x116a530c3a307c5 0x190c5174a638746 0x1cac3df8704945f))) (q (q (w 0x1efe038808e8e57 0xaa2532c3331449 0x112c23d4a679472 0xba4173862c94d3) (w 0x1664183867685d3 0xf944b6876a94d7 0x29b6171832092db 0xc32537c3090fe9)) (q (w 0xa0c3df430d8626 0xc8c0ff83268627 0xc9e4be82aa8647 0x1efe29884090a5d) (w 0x1a62538c44b08bd 0x17e2539c4e50676 0x1a5253ac5ff0806 0x10dc2fe4a778b6a)))) (q (q (q (w 0x29ee3d387c294f3 0x11da53ec5cd0419 0x11f253fc45109da 0x2a0632a80ef08a6) (w 0x152e2fe854b0c01 0xc3618a89210619 0x2a0e2df85c11359 0x1e4a542c5290aa1)) (q (w 0x139449a47938f4e 0x2a26306853c950f 0x1304545c42b0a45 0x1ef64c487bc951b) (w 0x14824c4ca7b0ef5 0x1b944084a7b89a2 0x1df2372c8851122 0x2a3e2a0877d8f2e))) (q (q (w 0x118a548c4f50a41 0x1ee43d24a938946 0x1a2254ac6790f73 0x43c1754a97897a) (w 0x15ac2b188ea821f 0x2a6e2ca85329533 0x248254ec59f0d0d 0x1142aa4a9f8d0e)) (q (w 0x2a8e061845e9543 0x155a552c64b0aa9 0x112c5514aa78ca2 0x2aae20185229553) (w 0x11e236dc6db0015 0x13cc23c4aad89da 0x15b43288554955f 0xe8c5514ab18a52))))))) (q (q (q (q (q (q (w 0x256e19d895a9567 0xf8a4e2c3631389 0x1e4c3d24ab58ab2 0x1e9627989548f27) (w 0x1d863e3876108e1 0x1f923e3c5b50bc9 0x1d223f2c26704ca 0x28f435347498e96)) (q (w 0x10dc2b983e0956f 0x27e04f862c9573 0x11723bdc7a70ef5 0xc3c10647a7897a) (w 0xac22f4abb862e 0x2afe32d8696957b 0x29ca55cc3bf1571 0xc0c3f94a738cb6))) (q (q (w 0xc0c4004ac1915a 0xca43544ac3922e 0x29cc19d89c6958b 0x118c25d8a18938f) (w 0x23c448a83a30a52 0x15642b585690ac6 0x15ac2b488f0958f 0x1a1431085329593)) (q (w 0x1aac30c86ac9597 0x1ab627289328d57 0x71a49cc0311271 0x63415141c78316) (w 0x19c62c986708547 0x173a2eac58f0ba9 0xe5c1e345cf8b1e 0x17462c785d0878f)))) (q (q (q (w 0x7121e2c3970789 0x62c0e541c58316 0x7260c581c88397 0x16c22e9c58f0ba5) (w 0x6240d245b18b1a 0x29617380a4834b 0x166a2cec5850b39 0x60c0db459b8b0a)) (q (w 0x11261c88448836f 0x170a2e2c5870b89 0x162429345c38b0e 0x65e0c081968a4f) (w 0x25124d2c6311349 0x18dc34c4acd8c7e 0x26663218998959f 0x29ca528c0d514a1))) (q (q (w 0x19043564a738c82 0x1b8e32186e28d5b 0x16a24f5c39513d5 0x190c50a45a98402) (w 0x271e32089c6942b 0xfc2541c5871505 0x6044a140198032 0x1b5e36b800a9287)) (q (w 0x2a367c6cf0015 0x1b7c013400b8daa 0x25e3788096804f 0x7e236ac70f03f1) (w 0x1c540fc46df8e22 0x90638d824083f3 0xb7a378c73705bd 0x1d341f242df8e72))))) (q (q (q (q (w 0x1c463a783e48e1f 0xf9238ac75307c9 0x1d5c1f2471b8eaa 0x11263ad844887cb) (w 0x149a39bc7730a4d 0x1e6c30b45278eea 0x185e3ce86168e73 0x1bc2013c7b7004d)) (q (w 0x1edc39c46f18f6e 0x1bbe3cb86ee8e73 0x25a120c7970481 0x1d2c16f40978ee2) (w 0x1cee3d7873a85bf 0x1c3a36ac7af0da9 0x1ec4367470f8f5e 0x1b7e3d886de8d9f))) (q (q (w 0x1bf2388c7b10e21 0x1e7c39b46fd8f3e 0x2e3c5800a8e6f 0x1c520fcc78b03f1) (w 0x1db437a47158f16 0x1b5e3b686d68deb 0x1bb238dc76d0e35 0x236400f46ed8e7e)) (q (w 0xe661cc801e8e7f 0x7a1cac395003d 0xe3400f474b9076 0xe5e1cb801e871b) (w 0x7a1cdc39b003d 0xfb400f43e787ce 0x1d36435801e87db 0x7a3a7c8c9003d)))) (q (q (q (w 0x238400f47539166 0x1d5e472801e8eab 0x7a3adc8dd003d 0x227400f476d919a) (w 0x1dce46a801e8ee3 0x7a3bac8d1003d 0x1f6c00f478b910a 0x7e3fc801e8f2f)) (q (w 0xfc200ec01d07e1 0x4c1f8479b907e 0xfc642a879a8027 0x29239fc8550e7d) (w 0x5fc3a540a5831a 0xe3641e838c8e97 0x149a1cdc18f0735 0x61c39b4527830e))) (q (q (w 0x1d36416874c8e6f 0x1d4a3a7c8430e9d 0x21743aa47539072 0x1d5e43087568eab) (w 0x1db23adc8590eb5 0x20d43b8476d908e 0x1dce42787728ee3 0x1e2a3bac84b0ee9)) (q (w 0x1f443cb478b9062 0x7e3f6801e8f2f 0x113c00c80130731 0x189c54d867e8f37) (w 0x1e76231845f0946 0x1e6a3cfc9d506f5 0x1d7c226858d0b4a 0x275a3cdc4bd08ba)))))) (q (q (q (q (q (w 0x18c55c47af8676 0xbec17e88068f63 0xa4c14887288f6f 0xa9c15581950527) (w 0x10dc2bc8a608fa3 0x10dc1d383e28fb7 0x35415f47f98af2 0x1cd415f48358666)) (q (w 0xd1c54387c91077 0x20fe31d80d5051e 0x21ae2d084310bed 0x1a22442c4ef0031) (w 0xd1c4a8489d8456 0x195c4da82aa9167 0x274c1bb48c9851e 0x234617d879e919b))) (q (q (w 0xcec466c8cd0cad 0x2dc060874c91ab 0x10dc2bf83e091b3 0x221c1da888c91bb) (w 0x15d42e385f891c3 0x224c2da888c91cb 0xcec19988ae94c3 0x275e13589d69537)) (q (w 0x1fc24eac9d51259 0xe5255cc2fd0606 0x2b462318969089e 0x2b4e40d8333113d) (w 0xccc147832712a1 0x168c0dc8a3c864f 0x171c47286a70aa2 0x2b562bd85290c96)))) (q (q (q (w 0xaa256bc1bd0aa1 0x6c439449c99392 0x199435447298356 0x9f413a820c95b3) (w 0x9f626989de84eb 0x17924efc26706f5 0x75a56dc5850b0e 0x2a256ec1830302)) (q (w 0x167256fc45301da 0xafa2cec71b0f0a 0x193456c4785852e 0x2b8e0c882b695c3) (w 0x1f2572c07f0729 0x6bc2a04ae78816 0xd1c26e869c95d3 0x132c063845c95d7))) (q (q (w 0x2bbe263899295db 0x4c00c801d0ea5 0x2bce30782bc95e3 0x1d5a57ac1ad0581) (w 0x2bde49280130032 0x14f257cc35b0715 0xd0434c4afb8b6a 0x16142c385e295fb)) (q (w 0x265e079899695ff 0x16142c58677123d 0x2c0e055845c9603 0x19e2582c58b0ce9) (w 0xbde17b8b078cbe 0x2c2611982350d2d 0x11f2585c6b51329 0x2bcc5844b0d81ea))))) (q (q (q (q (w 0x2be2579c2330462 0xeec23b4af98d72 0x1ac45704b0f8ca2 0x2c4e30985409623) (w 0x2c1258ac2330579 0x6040ec4b058b0a 0xbc45834b178306 0x2c6e0b48af89633)) (q (w 0x2c7601d803d0a81 0x1a222ffc5c70bfd 0x1a5258fc2b70c4a 0x2b3a590c58b0b0e) (w 0x1aaa591c32f0cc6 0xeec2a74b258b8e 0x2ca62e38573164f 0x1a12595c44b08c1))) (q (q (w 0xcbc1bb4b2d8b2a 0x2cc601b8394965f 0x263a599c02503b1 0x21741864b358896) (w 0x624598430d862a 0x2cde06584789663 0x11e259cc0f5058d 0x22fc5784b3b89a2)) (q (w 0x2cee1d88b3a95e3 0x198c34b4b3d8196 0x117c20384ce967f 0x2d0e3be87a89683) (w 0x1a9a5a2c01d072d 0xbc45974b4786a6 0x4c00c876c965f 0xd3a5a4c8fd003a)))) (q (q (q (w 0x1c240ed434f8e7a 0x3dc23e470986f2 0xf6a5a5c655077a 0x1d241bb4b4d873a) (w 0x2d463a28376969f 0x1a6e34e86090d35 0x256415f860f1331 0xd4c55b469d927a)) (q (w 0x2ade35c827f04ee 0x2c3a5a9c1690715 0xec423c4b0f8896 0xf825abc0cb16ab) (w 0x28ca5acc5730776 0x1a1a504c3351412 0xc0c51b4b5b8cd2 0x134c3a84a378956))) (q (q (w 0x7457b44d389b2 0x190c34b4af7924a 0x23d427f881a96bb 0x134e269869496bf) (w 0x2d125b0c3c108f9 0x191c5744b45877a 0x7400c875a96c7 0x24f415f4b65923a)) (q (w 0x190c34e4b678e82 0x32622580c88d3b 0xe8621783a107c5 0xe5c0c68a3107e1) (w 0xcd434e4a318736 0x153c12581c48d3b 0x1a41d04b698aaa 0x17c21d83e080d3)))))))) (q (q (q (q (q (q (q (w 0xf860d787088743 0x1c2620184010d15 0x284c5b5c24f0ba1 0x32c15d4b6d95c2) (w 0x114c1cc4b6f88f2 0x2dce32d869496e3 0x254a5bac21b0115 0x1aba5bbc5a5098e)) (q (w 0x6cc15e4b7986ce 0xb025bdc6470662 0x105429e4b7d836a 0x13e423b44158832) (w 0x2ca63268b288833 0xf125bfc2fd0ced 0x196c3c845498a92 0x93404247918b6a))) (q (q (w 0x13c45c0c141027e 0x2e1639c87c09707 0xdae1b5820506d9 0xb4207812d00f9) (w 0xb6046808f043e 0x4b606d80e10e99 0x1a1210fc4d1159d 0x2e1e2cf836d8d7a)) (q (w 0xd4a5c4c4bd08c5 0x171c55b4b8b8b46 0xb8c08d4b8d8c96 0x2e4602283c4971f) (w 0x2a824c8c0e51321 0x16843004aa18086 0x2e560148a569727 0x1f025cbc0eb08f5)))) (q (q (q (w 0xc24499865b1436 0x15340e44b998956 0x294a2a6c04f0496 0x1143a64b9b8d6a) (w 0x2e7e0318398973b 0x1a6a5d0c3c508f9 0x24cc43d4ba38b6a 0x21b42b08872974b)) (q (w 0x2ea630d8530974f 0x11825d5c56710f1 0x14a42974bad8a56 0x2ec63208932975f) (w 0x118a5d9c44b08f9 0x18fc53b4bb58746 0x2ede225845a94ef 0x2eca5dcc4bd0d19))) (q (q (w 0x10dc2904bbb81ee 0x60c0c282bc977b 0x2f0649e87a0977f 0x11725e1c5290c59) (w 0x14c25e2c45b006a 0x44440b4bc78ab2 0x1b8c2384bc98fee 0x26c1c64bcb89ca)) (q (w 0x2f3e5e2845d179b 0x1a5a5e8c495093a 0x13943b04a419482 0xe441c780d514e6) (w 0x3045e647618c92 0x2f4e1d188c6979b 0x2f560a781551791 0x232a5ebc487118d))))) (q (q (q (q (w 0x68c15b4bd98906 0xb9e1c6811b05ce 0x2f6e32585c70d49 0x28d24abc44b12ad) (w 0xe4414782fd0f32 0x2acc4414a358726 0x2f7622589fa9567 0x232c24388c7179a)) (q (w 0x2f3a5efc8cf0906 0x107c28d4bcf8896 0x5cc0b3811697c3 0x2f963288b2697c7) (w 0x3541c8838f1795 0x121411e88c69797 0x2fa6053845c97cf 0x41a5f5cbe30136))) (q (q (w 0x231a5f6c4630056 0x1dc16b4bef890a 0x2b440508bf1820e 0x118c41e83a5071a) (w 0x2f3c4658bef179a 0x2b465e88bdf17d6 0xe325e7c01d022d 0x10045f5c01d0026)) (q (w 0x12fc5e74bf391ae 0x235c35b89e70976 0x745c782e693cf 0x18bc32d8a351106) (w 0x12f425d84bf11be 0x238c31e84a311ae 0x2f7c5688bf313ce 0xb9e44d88b117a2)))) (q (q (q (w 0x14cc0ce81a305ad 0x7fc22f85b10c4e 0x2f441c6811b075e 0x7fe24288ca8347) (w 0x250451988e30f4a 0x231c2b386570f46 0x29c050845f0746 0x237c3fb83030346)) (q (w 0x128c25e84bb097e 0x18f44588bdf15a2 0x68e17388db1136 0xb9e31784bd11bd) (w 0x2b441738bcd0345 0x121c46741a397be 0x279e328847c85cf 0x19441dd852916d1))) (q (q (w 0x158c46388d3146b 0x2b4643485590ad6 0x1ce45c7c7a30cad 0x1e9446f88e30cb6) (w 0x28424388cf097a 0xebc1d1838d118e 0x18f41c9839108be 0x220c318828f179a)) (q (w 0x226c568844b05a2 0x692050c1a305aa 0x14b40368ad1844e 0x14a41d187db1416) (w 0x15a42b188db11a6 0x1e725e7c8690ab2 0xaa40c88bd18746 0x1eb43d186e71282)))))) (q (q (q (q (q (w 0x1fdc1848bcf0cae 0x231c25e84bf11be 0x18f42418485119e 0x220c318828f179a) (w 0x226c16880a11196 0x232a050c1a305aa 0x2f4c5e68485136e 0x263a0d1cbcd08c6)) (q (w 0xe3c574498f8ca2 0xc643444ae98726 0x28605081a2979b 0x1a1a0d1c4cb0d15) (w 0x2f7e2d68665062e 0x4a5f9c5291415 0x238a384c3e30e12 0x196433287990c86))) (q (q (w 0x27f25fac3930722 0x101c22f4bf782c6 0x2d0422e440788ba 0x2fe614180909683) (w 0x2fee323856515d1 0x2ff639c828f1105 0xde25b3cb6706ed 0x196c4cc4bff84ca)) (q (w 0x254432487629333 0x205c465833301aa 0xe441c784f709e6 0x2e144cc4c0189a2) (w 0x300447186430cb6 0xa3c1c9839109a2 0x19645624b858c66 0x26264c4853c958b)))) (q (q (q (w 0xe4c1c785b5159a 0x107c251851a9807 0x301e25d8462980b 0x302623b804d08f5) (w 0xde2605c4c10031 0x62606c33302a6 0x12c23e4c0f88a2 0x304e159852e9823)) (q (w 0x305620f84d10a31 0x148c24d84310031 0x3840a24c178a3a 0x1aa260cc01517c6) (w 0x14b25b5c6a516d6 0x18cc1554c1b8746 0x2ac3ce4c1d851e 0x307e15482ab0322))) (q (q (w 0xaaa610c0ab0555 0x112c5774c2385f6 0x19a424f811a984b 0x30a605f89bc984f) (w 0x126c00c4c2b8896 0x30b61de8c2508f2 0x30b21c4c389020d 0xc241554c2d81d2)) (q (w 0x1de42b18ae8985f 0x196c16a873910d2 0x1934469828f11c6 0x11f44c788830c5e) (w 0x30b422582d111be 0x235c24388c7077a 0x3a431e83930722 0x1ce41478ab295d3))))) (q (q (q (q (w 0x238c32d89990f82 0x237c268864d0c5e 0xef4616847908fa 0x18f41c9839111ae) (w 0x22c45eb844b01d2 0x2ace44d80a115d2 0x2ba624e849508b9 0x25a2559cab317b1)) (q (w 0x8ac08d831f093a 0x309c344868505c6 0x625ebc36f097a 0x30c24e8b890752) (w 0x235c318888312d2 0x28455988cf097a 0x30c61df83de985b 0x15642ad88d30746))) (q (q (w 0x30c44182fb1192 0x231c03181070156 0x59c0708c2d090a 0x236c19a8bcb102e) (w 0x2f5c35986bd11c6 0x226c31e80a1002a 0x2f5e55988cf0fee 0x45424d816d0a39)) (q (w 0x1b0434482e30236 0x233c25e8bd71162 0x28400a8c271566 0x14a40df8aa4822b) (w 0x102400c4aa5877e 0x2fba613c68517af 0x205c070810700c6 0x22c447183351796)))) (q (q (q (w 0x188c61386c10d66 0x2fc574845d1712 0x18f405088d702e6 0x233c08a84c51136) (w 0x188c34441159566 0x126c27a81169797 0x195c5a1853c984f 0x18643118c08985b)) (q (w 0x305e35e8c169867 0x309a555caab0d19 0x25e261ac0151856 0x16d4135853d134e) (w 0x236c45888e30fb2 0x1b04359841f0866 0x6428e851b182e 0x235c1c78be31816))) (q (q (w 0x234c2b080150726 0x11e41de88c70782 0x180c32b49a781d2 0x302e31e8335159a) (w 0x305e360817b0a39 0x2ac31882fb1191 0x30a457488830fee 0x125460b88b112d2)) (q (w 0x234c2b089a7093a 0x11e41de83c1118e 0x45446580e9186a 0x233c44d863d0142) (w 0x2ff43d141159566 0x231c2b0865712d2 0x238c1de88d30cb6 0x30244aa8aad0ca2))))))) (q (q (q (q (q (q (w 0x18f41c9839101d2 0x10dc5f749a78c5e 0x59c28e851b0d8a 0xdbc3478761102e) (w 0x2ff624a849b11be 0xdec19983031791 0x1f645ea826b06f2 0x146c35b843911b6)) (q (w 0x2f2624a849b0a3a 0x1fdc496899d1069 0x2f560b38173102e 0x270c15580ab13f5) (w 0xbf45ea8bc90e86 0x231c4b48883051e 0x18f45fe88e3090a 0x125424e88df0c5e))) (q (q (w 0x127446f89a71196 0x265a4d3c4950936 0x2f44414bc989ea 0x41c23c8b85184e) (w 0x18c00a80e9077a 0x22142ac89c097ab 0x1d843d088e30cae 0x38423888170eba)) (q (w 0x235c1c780cb009a 0x18c317863d0722 0x30c083475d89a2 0x18c5c288830eba) (w 0x1244e080188ebb 0x232417285591832 0x220c08b811b1572 0x235c05580c3017e)))) (q (q (q (w 0x1d74031862f0c7a 0x545f18bd51196 0x45c25f8bb485cb 0x18c172810701c2) (w 0x269c00a88df17c6 0x28455988cf022a 0x3a40ff42e59136 0x1d7614782aa83ff)) (q (w 0x1d8605f84bf08b9 0x2e162258479184e 0x236c61384310a35 0x158460180bf0976) (w 0x11446981070032 0x196c19a8b850782 0x232c22587a511c6 0x2f8c31e88d7090a))) (q (q (w 0xb9446381ff002a 0x233c44d80a1134e 0x7fe08a88df1566 0x196c30b877d17f5) (w 0x238c14788d310d2 0x1e9444183c105aa 0x3a422582d1170a 0xe4c1c884851196)) (q (w 0xb96317863d002a 0xb5430bcbcf0cad 0xc2415589c30f46 0x2fc44187f7051e) (w 0x18bc31e80ab0186 0x27a24d3c2e5118e 0x10ac44249e98936 0x45c25f89370a3a))))) (q (q (q (q (w 0x20fc47186bb13d2 0xb4446588171106 0x269c08380e901c2 0x18c0bd801511ae) (w 0x7fc45882e5118e 0x2acc467811511be 0x232a050c89b0142 0x118c22583a317de)) (q (w 0x298a08ac0c312d2 0x112c4b441178896 0xb960618bb483ff 0x2d414d84530151) (w 0x113c22e40b581be 0x269e00c8bea8537 0x269a4f4c59f16b5 0x1e8432b49a791ae))) (q (q (w 0x12c425d89a69567 0x2e1603687f896b7 0x16c208acb5b0229 0x2d0c32b4bcf845a) (w 0x2f8e22789fa97ab 0x269a4d8c6c11361 0xcd41ba4beb89da 0x13bc33584a097f7)) (q (w 0x3543b188b297fb 0x1d8e31e8391071e 0x4f417d83811161 0xf6c2ac80491192) (w 0xe3403180e107c6 0x2fc05b85230fee 0x10ac1ce80ab0182 0x59c27889a717ce)))) (q (q (q (w 0x2d6c318863d0142 0x231c44d81151106 0x5ec5454381890a 0x13bc45889a70d76) (w 0x205c3b188e31802 0x2d6c24288c70702 0x134444d81151106 0xbb45fa868a8703)) (q (w 0x18f432b88c90f42 0x269a3b1c631051e 0x232c22584ed140a 0x1a121c0cb5b0702) (w 0xffc201845b0c46 0x269c22689e097cf 0xc2405f87f693c3 0x1e6405587210556))) (q (q (w 0x1134250865908ba 0x2fd631883930722 0x10ac0318ab51191 0xe643fb88c70612) (w 0x232c06080bf090a 0x118c225844f0156 0x2fd44d383a9140a 0x18c45ad8381107a)) (q (w 0x18f408a8883051e 0x14b2502c0a11136 0x2ac31387630ab2 0xea42d5846308b6) (w 0x281446f89e116b6 0x220c5ad80a10702 0x28fa050c89b022a 0x58428d41158602)))))) (q (q (q (q (q (w 0xa3c19a82be8703 0x27862288c088ec7 0x179a502c0b70719 0xbf41544a3f84ce) (w 0x2fd6229898e96b7 0xdda502c0c11409 0x131c4d34c0182b2 0x15641ef4c03896e)) (q (w 0xc2403183bd1192 0x1164441838d0fee 0x30c06080b7017e 0x18bc44d863d0156) (w 0x121c4638c0311be 0x28446784831196 0x226e1de838c88b3 0x232c225845913f5))) (q (q (w 0x233c2438483118e 0x30450044598142 0x30661e284769807 0x45a613c0a105cd) (w 0x2f6461388c708b2 0x2a2050c0a1119e 0x126c1c6829f016e 0x269c228847b1696)) (q (w 0x116605080eb0caa 0x7245ecc329058d 0x56c31881fb13ae 0xb3c4588883034a) (w 0x18e42ad82cd0596 0x14d41c688d3053e 0xeec46d87d9119e 0x10bc2158403077a)))) (q (q (q (w 0x3ac1f183df085a 0x116622c80a10caa 0x309e16381a703b5 0xe34229810513f5) (w 0x11ea082c45900c6 0x269c5f5845988a2 0x30d605086550856 0x236c132843b0fb1)) (q (w 0x205c2da81530f5e 0x14f427c84fb11c6 0x158c32b87a10eee 0x30de1c98639071e) (w 0x1f6446d815b13ad 0x11ea61cc069085a 0x28432a8451186e 0x189438488de986f))) (q (q (w 0x1e7c16382ed05fa 0x1f643f2832902b6 0x269c034842d1872 0x1ddc2a081a7186e) (w 0x18c42b186570f42 0xb3c458888310d2 0x235c1c782cd0596 0x234c31c86550726)) (q (w 0xf7c61a88cf0776 0x284075806d07c6 0x2fac1734069820a 0x1c260758a68820b) (w 0x4140508c358caa 0xb9a082c069118e 0xb9e225845b0976 0x41261bc6270a59))))) (q (q (q (q (w 0x1a603488c705ce 0x189c2988ad10a59 0x2b4621b83e2820b 0x73c467815911a1) (w 0x237c2b18541097a 0x1654294867d11a6 0x183c0c885350a62 0x25043bb82ab054e)) (q (w 0x1eb43d187a10dce 0x128c3188393071e 0x185c463467d85f6 0x19f42418485119e) (w 0x2fc22d80ab0fee 0x21a431d863108be 0x22c41658883059e 0x1a446580a1059a))) (q (q (w 0x118c20689a680d3 0x1134082852d0182 0xb2c16780690c4e 0x2dc5f140698142) (w 0x11ec24889a68c2f 0x195422582e708b6 0x226a173c0a101d6 0x11f446380b70182)) (q (w 0x195422582e708be 0x131c4b842e78142 0xbf40a988df119e 0xdd41bc881705da) (w 0xb1c4d3832906ca 0x284327862b089a 0x1f640aa88d08cfb 0x40c05f802d0fee)))) (q (q (q (w 0x12433e845f08b6 0x22c41eb83d3078e 0x69c3d68749059a 0x195c3d087770a82) (w 0x18ec16588830c62 0xe3c2ac80a11196 0x233a016c39311a6 0x269c46884b102b2)) (q (w 0x116c05f84010fee 0x18c1ed867d08be 0x18c432b87ad0e92 0x5244dc82c687a7) (w 0x30422f81070c56 0xb41e9838d00da 0x69c2da88e30c9e 0x1d243bb85410a7a))) (q (q (w 0x99c32b87ad0f42 0x15bc30b88db11a6 0x15641c9838f0af2 0x21a416688b100d2) (w 0xb2c4418631059e 0x28417388cb0c76 0xf4e1948374805b 0xb9c465802d17dd)) (q (w 0x99c0a5879e805b 0x12fc46d82fd0fee 0x2e24231857911be 0x120c24288cf118e) (w 0x38c46588170c76 0x18c401680fd01d6 0xb3c458888310d2 0x1a42ac82cd0596))))))))) (q (q (q (q (q (q (q (q (w 0x1af44d4402d8142 0xb9e32a82c680d3 0x19942cf86b10d09 0x205e25e845a8cfb) (w 0x12f444dc6b312a5 0x237e1d1802c91a7 0xea45f549a7918e 0x195422989b988f6)) (q (w 0x185c46384851196 0xb401580ff071a 0x99446840ff8142 0x238c3ec87f70c6e) (w 0x1e940a4817902e6 0x3ac2258a05020e 0x22c4242856b1196 0x18c41678869059a))) (q (q (w 0x3fc05082cb1106 0x112c4dc40ff934e 0x231c24288cb0caa 0x28407f80e711be) (w 0x121c5e940ff805a 0xb601680ff119e 0x1a9207fc65514d1 0xe3c57d438d89e6)) (q (w 0x8940d247d98726 0x22c63278a5a8fef 0x11e423d83c116e1 0x192c2a748df8ca2) (w 0x154c32883c291c7 0x12341f245538aa2 0x194459a49a787fa 0x1b7632986dc9373)))) (q (q (q (w 0x281619f83451359 0x88c52dc0370349 0xc6c3fa4b358a5a 0x56c0a987cc96e3) (w 0x2f8e215801897a7 0x2fae2b085671229 0x8ac5f7c2e10419 0x2d9261cc6890d0a)) (q (w 0x269a5b2c91d0026 0xaac33b80250db6 0xaaa4d3c2a90cf2 0x114420c42938526) (w 0x3844dd44198c9a 0x27de18489f69877 0x12ec4c94c3d8cb6 0x35c57a81969327))) (q (q (w 0x1c5c38986d70dfa 0x310610b867e987f 0xaa2128c2510ba1 0x25044e183071882) (w 0x6040c28b5a9883 0x18cc17e8a3916b7 0x18cc5ad4a39905e 0x19141da854096b7)) (q (w 0x2102621c1870306 0x3ac23e4c458af2 0x31262b6884c988f 0x2332625c5b50a7d) (w 0x195a626c3030296 0x14fa627c70b0f52 0x21025a1c6571686 0xdda628c45f0746))))) (q (q (q (q (w 0x10dc2fd4c538296 0x7060e08a8498ab 0x2102542c4f314d1 0x196c42f4c5797ba) (w 0x316e30b874a98b3 0x23a62ec0eb1371 0x317e21e808f82f2 0x74630c0130e95)) (q (w 0x1cac5034c63910a 0x15a41338adc8e57 0x210451a884c98cb 0x1564415856b0ac6) (w 0x319e25e81fe946b 0x3192634c93d1565 0x1acc42b885f0e56 0x1cae0c281830d7a))) (q (q (w 0x202c4ecc4f713b1 0x24f45038a5110be 0x31ae0c281830e0a 0x4c00c801d0e95) (w 0x148c207849118db 0x5e421e80910a42 0x14c12982650f9e 0x319458b8add10ae)) (q (w 0x31ae395885118d6 0x67c2e489e90419 0x167c29785f70566 0x210442684370a52) (w 0x15a42b5856310ae 0x20dc3958c6b0ab2 0x211416982d11056 0x20cc428817f18ce)))) (q (q (q (w 0xe8c554419f8596 0x121c42288410567 0x67c395c8490906 0x171c3258a52833f) (w 0x1e34376805a93d3 0x76456e85c504ca 0x310c29f85410772 0x1c00181830ac6)) (q (w 0x1c340fa81870302 0x1e3d087770f5a 0x32407480df0e95 0x121c42288411372) (w 0x60c50340c98906 0x114c3a545c5830a 0x2b762948b268ddb 0x2aba593c2d31055))) (q (q (w 0x1504065885f0762 0x24f43bb82c1140e 0x310e0c381850306 0x3182635c72f0d2d) (w 0x13ec6364c618032 0x60c6254c6f90a2 0x2e1462d4c4b830e 0x316e420884d0f62)) (q (w 0x195c2428563158e 0x216c317863d10a2 0x30c1658833033e 0xb4c41584831092) (w 0x1adc592884c958f 0x202c42b800709ee 0x2944632885f0652 0x1cd438685c5177e)))))) (q (q (q (q (q (w 0xb4c4158ac70f5a 0xb2c419863d0306 0x28ba003c4831092 0x1344279885f0cb6) (w 0x67c42d81850306 0x1c42282cb1066 0x195c62187a08b8b 0x67c42d862f0c7a)) (q (w 0x1c42282cb1066 0x28bc2b18b26945f 0x2122395c84d0e56 0x2642064c72b0192) (w 0x1cac3288a2f8896 0x2b1e0648007108a 0x3a431382d316d1 0x1cac328847908ee))) (q (q (w 0x3242e28007108a 0x24f43d086570ab2 0x2b1c4058333177e 0x67c42d862f0c7a) (w 0x25a2064c2cb1066 0x28d22e2c44b097e 0x195c06483c105a6 0xccc5df893d0f42)) (q (w 0x21143958ac71016 0xb2c419863d000e 0x1e0cf885b0c5e 0x762064c4871091) (w 0x6040c18053189e 0x1c1688836833f 0x1cae18487ea800f 0x61405580bf055e)))) (q (q (q (w 0x1c41786330302 0x28d64e18c51055f 0x18cc39c8445090a 0x6140c38007105e) (w 0x1c5ad882e958f 0x2d6e00c874a964f 0x2392621c3a308c1 0x2d6a5c5cad51716)) (q (w 0x180450585a1033a 0x113c226862710a2 0x10b46304b5b8ab2 0x214414086b916b6) (w 0x15525adc44f089a 0x6743a581bf077e 0x215c2ad884d1416 0x1874313844f16b6))) (q (q (w 0x2ac1564b5b8ab2 0x2c9c41b8b5b13f6 0x20bc3198181030a 0x2d6e32d885f000e) (w 0x14b42d186b9168d 0x192c2e383a30a52 0x158c2b4884d10ae 0x2d6c4158b27106e)) (q (w 0x217c32c885102fe 0x2e2a5a3c5590cb6 0x215c41b8b8d0d72 0x159c593884d1056) (w 0x21440bf85610ad6 0x196c42f8b471082 0xb0406a834c968f 0x1bcc419873b177e))))) (q (q (q (q (w 0x1eb439a80b1059a 0xab415483090cae 0x2400181850306 0x18cc0fb81f50302) (w 0x2d1c32d8007105e 0x270c5638b27106e 0x1d2c024897e8007 0x514083809b0182)) (q (w 0x59c27b80770282 0x12142ac88491082 0x217c16b86570906 0x20bc3198837144e) (w 0x2efc19487a3000e 0xb0406a880b0196 0x60c001872d1066 0x15a432b41f5830a))) (q (q (w 0x20bc319865683ef 0xa4083434d800e 0x14b42d181a50182 0x213429483a31416) (w 0x15642b585631082 0x20ac0fb8857069a 0x202c0fa82d502ca 0x20cc16080d50196)) (q (w 0x20bc31981850306 0xc3d1872d000e 0x158c62d884883eb 0x215c32b8483090a) (w 0xb34415883718ca 0x20bc31981f5059e 0xc3d18707000e 0x7d624188488007)))) (q (q (q (w 0x2864296840307c5 0x21341d1852900ee 0x159c2ad882b1082 0x214432b81f70ab2) (w 0x1c41786330ce6 0x1c1e3588a9c869b 0x212442083a31711 0x2e3a39dc483090a)) (q (w 0x2764424497f9386 0x216c513885f0906 0x202c003882f0006 0x6140c182c101aa) (w 0x2f9c2788c6c93b3 0x214425e85230a3a 0x20dc0b281f5158f 0xb0406a880b13b2))) (q (q (w 0xc42d81850306 0x216c36081f493b3 0x1dc0834b478006 0x217c35981f496b7) (w 0x27645a38837144e 0x20bc001885b0306 0x1cec42d49d9800e 0x2f2c3d3473b8006)) (q (w 0x2ac39d4b47897a 0x276439689c3134a 0x1cee003882f0302 0x199c3a58bd7102d) (w 0x1a2406080b70c46 0x21441768b471772 0xcec1bb49d9897a 0x13bc4288c62968f))))))) (q (q (q (q (q (q (w 0x8ac4e28ad90b56 0x5fc327897112a6 0x2b1a56cc4bd10a2 0x10e43e74ac782ce) (w 0x2d1c0a4814f0a46 0x12144208ac71016 0xb3441b8ad910be 0x276415489c30e86)) (q (w 0x6142418849097a 0x18c4001885b0302 0x1cec4198007105e 0x30405b874a958f) (w 0x15a46278c649717 0x2f2e003882f0c62 0x215c5e582cf1055 0x216c36086bd106e))) (q (q (w 0x2b1c39d88330006 0x194c0e0400383ea 0x43e14e810e8383 0x28e2001c63b0005) (w 0x214463641f5800e 0xe9c03683de853b 0x28e606f8bf48e77 0x2a844c789c1181d)) (q (w 0x1cec51c874b01d2 0x214432885290776 0x312a563c003108a 0x10643d0885f0eee) (w 0x18c4e080190cae 0xc4228851077a 0x18e4003882f0c62 0x2f2e563884d0ab6)))) (q (q (q (w 0x20bc3188bd51895 0x2f5e2ad8639000e 0x1c417863117a9 0x1cec376847c97ab) (w 0x60c5ea85410762 0x2f2c2ad8639030e 0x21345eb885f0c9a 0x1bb60018845158e)) (q (w 0x1cec39883b1151d 0x37c419874b0582 0x2f2c37680cb01d6 0x2b1c42686390ab6) (w 0x21140c381850306 0x18f416046ed8006 0x60c06580eb1066 0x1cc60018845030a))) (q (q (w 0x18dc4198ad910bd 0x20bc31886570c7a 0x1eb42438849000e 0x2764154473b8ace) (w 0x20bc318818113b3 0x1b9c0648185000e 0x1bb442080c98e76 0x2b1c42046ed90ae)) (q (w 0x18c4634473b8ad6 0x41a547c007105e 0xd1c4058165033e 0xca44f4885f033f) (w 0x20bc3188a8f177e 0xab2547c63d000e 0x2a3c055897f92fe 0x18c40c081850e76))))) (q (q (q (q (w 0x18f43768007105e 0x20aa547c2cd1066 0x25fa547ca8f05aa 0x20bc3188181030a) (w 0x2c2a4bfc63d000e 0x13e455d829d0b4a 0x5fc5298ae10b96 0x2b1e001884510a2)) (q (w 0x1c4178631033d 0x2b1a0cfc5630c7a 0xca40cf885f0c9a 0x25fc0558003108a) (w 0x31a4512419f8ac6 0x20ac2b1819f12ff 0x18f4547884d05aa 0x18c40c182cd1066))) (q (q (w 0x67e3768007105e 0xbec547cc2b0fd5 0x21140c081850552 0x1c41786310006) (w 0x1fac17d8c00958f 0x1c417844b1852 0x2a4256cc003108a 0x52c3e7880b087a)) (q (w 0xbec1bb814902aa 0xc4228007105e 0x1d0c56c8849151e 0xc4228ac71386) (w 0x2b1e376819f106e 0xa742d284c70d09 0xc422866509f2 0x94c0ac86cc95b3)))) (q (q (q (w 0xaa430087eb1386 0x1a141768401099a 0x18c40c081850d0e 0x13362d28007105e) (w 0x90c346821d050d 0x291c53a8401086a 0xb1c167804f0a9a 0x1884311862508fa)) (q (w 0x195442485a5099a 0x202c41984f518de 0x2b6442f833b066a 0x1bb4001884510a2) (w 0x67c41b8ac70652 0xcd407f8832843b 0xca410e8b1110be 0x21140cf8837158e))) (q (q (w 0x276207fc6ed0006 0x20bc31881811386 0x11fa0cfc185000e 0x212424388410896) (w 0x2ac0018845033e 0x61431889c3055a 0x1cb40c08007105e 0x3a406f87310e96)) (q (w 0x3fe001884501fe 0xdc441b81710715 0x67e19482ed04a6 0x3fc064856f1081) (w 0x13e414e40c990ae 0x1a244ca86a5081a 0xaa429f82ed0b66 0x1eb43d086e70eee)))))) (q (q (q (q (q (w 0x61c0c081850306 0x1564003882f0c62 0x2114326863901fe 0x18c432b86650006) (w 0x3fc2ac8007105e 0x21345eb885f0c72 0x2aaa064c8570192 0x30d4422421d8982)) (q (w 0x188c54e42438006 0x1cc4154847b05da 0x6143d687350dce 0x18c400188450302) (w 0x195c0648007105e 0x1564003882f0c62 0x2d542a0437181fe 0x1e8439a87770e62))) (q (q (w 0x194442686570f5a 0x90c419863d06e2 0xc42281870306 0x1564003882f0c62) (w 0x10f4290424381fe 0x112c3d3437182f2 0x3fc31c8c48886b 0x121c62244cd8192)) (q (w 0x153642d80c901fe 0x5ec17688d5106d 0x10c4291868d0292 0xa7440584c10b4a) (w 0x13cc27a84ed10be 0x90c266854d1092 0x216c07f85590192 0x20bc3188003108a)))) (q (q (q (w 0x94c2fc40c9800e 0x165434a837b0b66 0x19dc284850f0ab2 0x18dc32d8a330cae) (w 0x1c41782fd0c62 0x1e8c3a1872112b2 0x2c9c37387bb1386 0x2fc4fd40ff8192)) (q (w 0x2104266c44b0487 0x14260018845090e 0x121c42087311371 0x29d2287c003108a) (w 0xdec2ac85b304a6 0x54c31c85410a8a 0x213427c829d0762 0x143c534847d1016))) (q (q (w 0x193439889570896 0x61c0c180ff10be 0x20bc17e8003108a 0x1c843bb893d000e) (w 0x32459389c30e86 0x7d4562867881ff 0x2ef428c81490946 0xc422864d09e6)) (q (w 0x1c41782fd0c62 0x32459386e70f76 0x7d607f8849086e 0x28cc2a6c4a3022d) (w 0x158442081f510be 0xc42286390cae 0x1c41782fd0c62 0x1b9c3dd89c30f46))))) (q (q (q (q (w 0x166a0fac0c9164e 0xff424784490f06 0x196c51986770f32 0x61c00481850c6e) (w 0x175c318800303e2 0x1c84003882f05fa 0x32459386e70f76 0x251c39887a48013)) (q (w 0x2442f84f30b8e 0xc42281f5109a 0x3245938721127a 0x2efa004c0ff1092) (w 0x20ac41981d5033e 0x41c02982d5059a 0x5dc0c081830e62 0x20bc06483090fd6))) (q (q (w 0x14243f540ff800e 0x20bc0c0818513ea 0x1424395419f800e 0x15143bf86e70552) (w 0x60c398847d0762 0x21140c38181030a 0x1c41786310006 0x21142258a3483ab)) (q (w 0x2adc53a41f18006 0xa742a085b30ab2 0x11f427c83b103aa 0x5fc0c1864d12aa) (w 0x2441b818710a2 0x1de400188450896 0x143c42686390e62 0x32424381f10e5a)))) (q (q (q (w 0x5fe064819f18b2 0x61e25d84b10539 0x148c27684310539 0x61c00188450a3a) (w 0x21240bd817f1092 0x26004883702fe 0x213431c855b0cad 0x7c439687a30a1e)) (q (w 0x1c4178631090e 0x5fe064800910ae 0x324004834d10ad 0x217c07587a48013) (w 0x211431e86371066 0x3fc41b41878006 0x1b9c59382a9055e 0x243d687350e1a))) (q (q (w 0x18c40c08185030e 0x21240648007105e 0xc422844b02fe 0x20dc593885a8013) (w 0xc5ee88448193 0xbec547885a81ff 0x61439082a9164e 0x18c400188450302)) (q (w 0xb5441b8007105e 0x281c167883282ff 0x6140c1817f127a 0x3220bfc2d5106e) (w 0x32600486b30d76 0x210407f83bd1715 0xb04065848708fa 0x6140c18721127a)))))))) (q (q (q (q (q (q (q (w 0x18f40bf885f0c9a 0x211422582cf1066 0x2ac07f41878006 0x6143188181055a) (w 0x3fe0c38007105e 0x212407f84871081 0x32c374872081ff 0x112c07f87a50192)) (q (w 0x217c16788330c7a 0x21140c2818302fe 0x1cec42640ff8006 0x3fc41585590ac6) (w 0x1eb439a873082ff 0x1c41786310cae 0x11ec28b8106830f 0x2c5c0298003108a))) (q (q (w 0x1b9c15680ab0e1a 0x20ac00486570f5a 0x20bc0c2863101fe 0x5fc0c38181000e) (w 0x20dc3618856830f 0x20cc4268a0717ae 0x217c0c386550ca2 0x1eb439a86e70192)) (q (w 0x6140c1817f0cae 0x243188003108a 0x21142258007105e 0x1c2c63241838006) (w 0x32442b88370e4e 0x18dc42f86b70d76 0x3fc41580090306 0x121c62e88408193)))) (q (q (q (w 0x3244248003108a 0x18e4426863d1066 0x5bc17d87ea8193 0x1cc41c48107106e) (w 0xaa439a80590f9e 0x2ac3868b1700a6 0x195c3d686e7055a 0x3fc41580090192)) (q (w 0x1c41781850c62 0xab40558c570302 0x61432b87ad0dce 0x18c400188450302) (w 0x5fc0648007105e 0x1e1c985268007 0x2f3a004c3930e6d 0x1ad45ef40c98822))) (q (q (w 0x5fe35889e881ff 0x2f9a0c0c2851635 0x19545dd41838802 0x61e31f87d8830b) (w 0x2baa0cfc4b71295 0x192441a41d58c86 0x7d63198c3c83e3 0x232214ec6b70f35)) (q (w 0x16142ce42af8c7a 0x11260ac8a36869b 0x2db2247c64315e5 0x156c60545098c9a) (w 0x145e31888d08a1f 0x2752293c63711a9 0x18dc3d745458c7a 0xabe31882ae8b3b))))) (q (q (q (q (w 0x2eb22d2c6331731 0x1a243468b1f0c46 0x31c18d84cb0c03 0xc6e54c8ba6818f) (w 0x8cc366ca170a7d 0x37c3ab46e9846a 0x1dac27546ed81d2 0x57408d44eb8e22)) (q (w 0xb02393c145028e 0x240a395c0d1052e 0x20a226bc4dd09ae 0x135626b881d09aa) (w 0x135e31b863d115d 0x1cc631d863d1141 0x187426886a909a9 0x121c47344d58c46))) (q (q (w 0x1f340ab87e88e6f 0x5340a887ca82af 0x163c53e415182ae 0x1cda0abc64b0aae) (w 0xa3c50147378906 0x4c00e87968e77 0x1a2a3a5c7e30032 0x130c28f476b898a)) (q (w 0x8a45f7451f8862 0x26840978131049a 0xec06c424d8282 0x11e23bcc2bf057a) (w 0x11e23bfc04b009e 0x195a3c1c041008a 0x18dc49a835786ae 0x19441dd8a7e8f37)))) (q (q (q (w 0x198426f86948f5f 0x1b8e54d86e28f9f 0xc26f84e31359 0x1eec3a483748fb3) (w 0x4a3f5c11504c6 0x16b4342480b8866 0x20be31384609057 0x1f42419c0031505)) (q (w 0xc39447d18006 0x1b2e00186ca8e53 0x1b3a005c0030015 0xc36d46cf8006) (w 0x1b4600186d08db7 0x1c5a36bc0030dad 0xc38c47178006 0x1c4e00187128e33))) (q (q (w 0x1b7a36ac0030da9 0xc0fc46df8006 0x20d600189ac83f3 0xa4a41bc0031409) (w 0xc4d342938006 0xe0018c3e9083 0x2932280c4910a01 0x30ac40048458c16)) (q (w 0x21140a98a3a9093 0xcec26e86990c06 0x1b5c38181b6909b 0x34c11d85390e07) (w 0x137434e8a27012a 0x2f7444f4851927a 0x141c16788579262 0xb432b8851090e)))))) (q (q (q (q (q (w 0x137434c86030d36 0x1d0401281cd0156 0x21341bb874513a2 0xaa242dc1530676) (w 0x1a64301885b0e4a 0x2d4419d84dd108a 0x140a392c33b02a6 0x217e22e885b8922)) (q (w 0x232632a844b14d2 0x2144437886501d6 0x4d434786570906 0x214601680ab0a0e) (w 0x23464738bf311f1 0x141c46880eb1192 0x121c42b8559090e 0x158c0e88a250a0e))) (q (q (w 0x7460c886570906 0x214242bc56f15b9 0x1a6c09a868f03a2 0xcec26e86990c06) (w 0x27443a0893d0156 0x270c15480250e8a 0x54c39283770e86 0x137434c8603108a)) (q (w 0x1c5a0e8c84d0676 0xb3c45047258dae 0x1b443c4484d90de 0x18dc0e847898b86) (w 0x21465a787c883a3 0x7460a9833b03a2 0x2326113821b0bf5 0x1bfa375c6cb0dd5)))) (q (q (q (w 0x1dd2468c1970dae 0x242400e80130032 0xd146358a2491ab 0x24624a3c1b30b82) (w 0x148a4a5c6370c72 0x8ac099499582f6 0x62c522422b845a 0x29c24e811a845b)) (q (w 0x3a43c18106814f 0x1c3c3b384ae893b 0x237c1e284789343 0xaac01288d0934f) (w 0x105c2f148d18552 0x1e844ac85bb0d2a 0xc7a4d6c7a90f2a 0x15524eac1fb040a))) (q (q (w 0x276632881bf0782 0xccc15f899d1259 0xe94060846293d3 0x2474140887693eb) (w 0x16342c986869407 0x16342b78c1a940b 0x121c4774a178b22 0x28de3298ad6946b)) (q (w 0x153a522c56d0aa1 0x163c523c551009e 0x285c4774a4d8b22 0x139423d8b4894fb) (w 0x29fe1f783eb09a2 0x23ba541cc69057d 0x6bc5124a8f890a 0x156c2b18a029537))))) (q (q (q (q (w 0x251632d89449407 0x306a555c9d10cad 0x23bc55bc5910b1a 0xfac24388d4958b) (w 0xc543434ac787de 0x18bc31889211122 0x195a56bc58d0b26 0x28d254ac65b152a)) (q (w 0x313c0ee4ad98746 0x15e40c888ef00b2 0x1634129852d0a66 0xfbc142874b0b22) (w 0x22a23a5cad707d6 0xb3441189250f36 0x2d2426884f509e6 0xfbc1f584850a42))) (q (q (w 0xb4452d852e95bb 0x24244778add0bea 0x24843a58ad90746 0xe141c18ad7140a) (w 0x16442c68201070e 0xe16501863910ee 0x30623a5c3a30b01 0x107c53d4a038896)) (q (w 0x14ca56cc5e70d2a 0x16442c6852f0e96 0x6bc62781d68e97 0x164c353864f1152) (w 0x2b7631c855f0b1e 0x183c21086d109a5 0xaa42f381b1015a 0x25643ca81d7054e)))) (q (q (q (w 0x1e843d4870d0dce 0x8446a86570f5a 0x200c44881a5097a 0xc6418a868505da) (w 0xfac2c98201140a 0x235c2c6858307de 0x2b5c31c88770abe 0x179a210c5b50322)) (q (w 0x25643ca86950a1a 0x18e42af87a10f52 0x2b62269c65b0b6a 0x1e843d489590f2a) (w 0x247456b817d0cae 0x195a286c9210cb6 0x248428688d509a6 0x2b7449285b50842))) (q (q (w 0x18e456b874b0322 0xdf41f783eb04a6 0x81c100828b0a6e 0x21dc1c2891d0abe) (w 0x166441a428b870e 0x163425e8684870b 0xd1c15d44218b26 0x3ac41188a9035e)) (q (w 0x76a269c0cb01ca 0xc34502450d835e 0x14ba186c2071242 0x16442c681eb03ce) (w 0x15f4547428b8516 0x23bc2be8ab68e97 0x2b6624188fc95af 0x164c22586550c59))))))) (q (q (q (q (q (q (w 0x1a9a56ec2990b22 0x68c4014ae18c96 0x296c29641a39242 0x2ac1574a5b8a5e) (w 0x2bce3258b9a95d7 0x5402680490e4d 0x121c51789088e4f 0x28be1dd865111de)) (q (w 0x28bc50bca170785 0x2482585c28b1226 0x2ee44548925107e 0xe1c1c182cd15c2) (w 0xdf42c6858f0b26 0xb44448828b1226 0x2c4647e8b0b1046 0x23f458884831211))) (q (q (w 0x2c5e05b83969623 0x29fc3d680cb1075 0x18f41a3879b0cae 0x24842b58631051e) (w 0x281443b88a9124a 0xb54166889115c2 0x112c16883870706 0x208c1be858f0b26)) (q (w 0xeec47786511616 0xdf614589131622 0x23f21c1c7271045 0xdf41e083bf151e) (w 0x29f21bec28b1226 0x1c9e4898387890a 0x12c0e2483b8516 0x11f40f180eb14ff)))) (q (q (q (w 0x194422585570a9e 0x81c2c7883b11fa 0xdf414589130b22 0xa2e0a5859c83c7) (w 0x81c100856d0511 0x15421bec1eb03c6 0x16442c7837d03c2 0x24cc31783569077)) (q (w 0x1af431b833b1242 0x10f43d285f7124a 0x13442b584871212 0x3ac61a88ef1046) (w 0x163c22583bb145e 0x2c5c0834b0b8b1a 0xf8c0bc82c5074a 0x120c039843b1212))) (q (q (w 0x71458588fd0786 0x20ec43b82870512 0xdf42a88a4d0a9e 0x81c42a858f0402) (w 0xb160f188bf0b22 0xb14328838711f9 0x1340248a2a858b 0x51c0af811a86fb)) (q (w 0x54026804906fa 0x81c105836907de 0x16442c68a28828f 0x16442c78a3686d3) (w 0x256442282bc86fb 0xe1e3d687a10e6a 0x205a41dc76b1005 0x112c5e24a298896))))) (q (q (q (q (w 0x2dec41a4a37897a 0x19841fc8219082a 0x179c59f860f0c1a 0x156c2da8acd0f8e) (w 0x18e412988d70b06 0x1ddc49e82c51226 0x78c45f833512b2 0x248417e88908433)) (q (w 0xbec17e81a28cc3 0x68e2c6859305da 0x1aba526c07507c5 0x1aba585c92509fe) (w 0x2c462c7859309e6 0x208a237c46f0575 0xca419983351616 0x2492585c58f0b26))) (q (q (w 0x2c2c5fd8b178c9a 0x2c6e0f188bf04a6 0x2c2e5858335162d 0x2c5e47e84851589) (w 0xdd458d82cf1151 0x2c6e0f188bf04a6 0x2c6a58fc5611589 0x2c7c32b87ad0e92)) (q (w 0xb1448986390346 0x22fc1b488910c62 0xe3258bcb1703c6 0xe362c785930c9a) (w 0x281a4c6c98d06e9 0x1cd431f81af1626 0x2c4e3d087770f5a 0x1344411833b159d)))) (q (q (q (w 0x112c32a8c351322 0x14341e68b129637 0x121447e8b1b1152 0x1c3432d825311de) (w 0x195c3d089590f5a 0x17dc35e89210c5e 0x163c2c68287087a 0x242410382010512)) (q (w 0x244c31f88770ac6 0x78c45f8b17058a 0x290c17343cd956e 0xde440183290a2e) (w 0x22fc129814902be 0x28d20afc0f503c6 0x17da1e6c3cd156e 0x16342c7843d0d6e))) (q (q (w 0xa241e68925158e 0x81c1008b17050e 0x1bac02d43cd83c6 0xf361e68ac480b7) (w 0xa24243857911dd 0x78c1038201039a 0x15f443b46eb879a 0x1bae51a83cd0dd6)) (q (w 0x208c51ac4f70d5d 0x7ac1444a438652 0x78c10382010be6 0x1d2c1e64ab7879a) (w 0x242455b838d11fa 0x6bc15e4ac58dd6 0xadc165828d1152 0xc0c4488803017a)))))) (q (q (q (w 0xbb4502892105fa 0x78c45f825306ea 0x208a05ec2c51226 0x193c27b88a90666) (w 0x164c19486a70d56 0x12f44a44a058b1e 0x2c5e2bc8a8e958f 0x81c1008ac50512)) (q (w 0xe3447e83cd03c6 0x1bae3758909156e 0xf340a385790789 0xa1c15c86eb058a) (w 0x81c0f182010512 0x6bc1c3414788f2 0xa0c290887709a2 0x24743f185f30bea))) (q (w 0x8640a4814f1212 0x1e545fd83791422 0x1eb43d087a90e92 0x244c31f83cd04a6) (w 0x1bac4928335058a 0x10cc1e3117e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317910111547137614676465219986985602716404957188),(3,27112816739),(4,26643054691),(5,1805979735667294212),(9,128657491853445),(12,128657491853447),(14,128657491853459),(15,702641815212294172),(19,126033025614159698469126149),(22,67),(45,21763099804354644795244548),(52,1139543211977179324),(71,8301971678658546483336),(75,129660319644891343849947155),(79,9224480046619869487251),(80,1491011),(82,100067639189659),(83,116010960257179),(90,118209647952019),(94,6491138673372814693711770456408105),(99,140754468380829),(100,138554573168781),(127,140204712665261),(130,8560239617486827618436),(135,75564874335441879613825181),(138,114852565098911132782436397),(139,14765711561),(147,837758051981418645),(150,756692158707171368),(163,581898921780014522320584622135),(168,711654512695975969),(171,631419243840446821342454792354),(175,435600480092348619477466199321104616439912),(191,1148557009375518910),(192,9408924951217557463185),(193,140754468610253),(194,118210789040263),(195,13208440776058102145091),(203,1315075283132653572),(207,140754468872411),(209,129196978839605),(210,810742502202318980),(219,10847144907794660253702),(224,1071984270166646959),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981531652230),(232,4685909879624235917343),(234,14093884489946423025695),(241,15772164273),(248,11437373174605322534943),(250,14020097521897922011165),(251,1693418338862899241),(252,1806001728584532012),(255,14765711541),(268,1697986264013660191),(270,9445872500153832145056),(271,1720497661725851710),(272,9445818464106941382829),(277,8744747577974843482260),(278,8634116660276118233255),(284,11437512780695877312527),(286,120960038019220),(288,128452426897000134244352014),(289,14094508189),(294,38884422116383384638206448489983033492),(296,131957436235919),(314,8633945523490613641361),(318,14093884494344469831742),(325,38387674885799675508809757),(329,419247152002633912475140212974032112369668),(333,14765162643),(334,9408979020803848028308),(337,837769598330101906),(339,1387141674136010772),(343,468407350286786580),(344,92368976379944),(345,14430052533),(349,1396149973036613654),(353,11437512780696078565398),(354,15772475569),(367,130870721258093759498174490),(370,14765596853),(371,7932955736241568268438),(372,1108009767241474203),(379,14020088509750529450013),(390,1153050710176604284),(392,9335106447525364908189),(393,8892267485169968095374),(397,126457260343401),(401,1135012671898681500),(403,287228385649131817761157406740),(422,37480722203628425615786028),(423,120897230824728158263427102),(424,8633945526239057166495),(425,9408893426020367302818),(427,210564396515432),(436,129208187003049),(437,1144019871287656606),(438,9335178533710866424028),(440,1153054010859307153),(446,1058473471284535465),(448,8302034753246813479069),(449,581898921890794078051083804702),(450,20771479616327491572077834781940203566),(451,113945944503149959179591718),(452,1157531217173840008),(454,1153061708111814871),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(464,8892375589155761168519),(481,117661167575174),(482,126457260597382),(483,126458200121478),(486,15772483761),(489,1441256888481579056),(496,2109625634075198725154377962881032),(498,15053020595190753755202),(499,923326993851793540),(502,986377388634980484),(504,14631403683),(515,14094540948),(522,108203214755541699263078479),(524,140202431144134),(528,140754468823265),(538,139103322169492),(548,37783433390982034291671069),(556,1108007568822427798),(567,93695256293359970259755046),(572,122060220711062),(575,115462211010693),(583,14094708658021262041135),(590,999917325514866823),(614,14430052509),(617,93700421958205346065211433),(618,77379148612163800453095519),(619,17047142519),(629,2555846082366163931527589801771038),(640,1008928926910300318),(644,77380661434356521609445591),(646,89464348038150891925479432),(647,115466288296759797763022903),(651,35667148894162008299274269),(655,77380144799411770892746909),(659,38387674885799676314124319),(674,35062685984358542472372253),(676,1076488417469587590),(677,77380144848956314797605031),(678,14430052445),(681,71939646596776409286623366),(717,1639371844329504812),(718,38387674885799675508817951),(722,314474553264218049226603929629),(724,633898146676441616215547707565),(728,1135039063399170220),(737,13503521126143398363182),(738,123709488013469),(743,139654084813030),(744,131957436235950),(745,139654084812974),(746,139654017630382),(767,77380661380308928101482672),(768,9445872497403912167572),(779,1646739),(816,1135036310793756733),(823,9076816018191502762162),(824,1144052860663316666),(830,140204713058524),(845,1720444884026638398),(846,15237582613718174720022),(853,1153061708313116862),(854,14093884498192089202719),(869,1751936540138848260),(870,7261870196599025378302320429162534),(871,1769950938648330244),(872,1787965337157812228),(873,277331515939624790701357154348),(874,1751958533056086060),(875,1823994134176776196),(876,3318039),(877,1842008532686258180),(878,9224412492627606724791),(879,1769972931565568044),(880,126035128903311657187844116),(881,6957495422603290617428008413421590),(882,8302039248048467902494),(883,3547445),(884,7261870196598804012843447135625254),(885,17114685617),(886,1144032512986611838),(887,3481873),(888,126035017979635242799349786),(890,3318037),(892,4295393320),(894,3252517),(897,252559716987521837668862312452),(899,1148557009979580604),(900,135254830145719),(901,3481897),(902,3547433),(903,14352044320389790793794),(904,14499618272979467206722),(905,1783483730447679532),(906,14794766178158820032578),(907,1819512527466643500),(908,1842030525603495980),(909,14942340130748496445506),(913,130306222432452),(914,262463237744553761983627837444),(915,15771418711),(916,2150190453584585897409895756611588),(917,11437512798288398827539),(919,3137847),(920,14362787959),(921,16846127252),(922,3547447),(923,14362935393),(924,126035018231867610875183154),(925,38388006895667805359087654),(927,129202415255684),(932,3547457),(933,129208254013527),(934,756685010740740136),(935,900800198816596040),(936,14610298737421724516418),(937,864771401797632064),(938,1134987379439861884),(939,1143994578694602878),(941,1080944183911415920),(942,11363716799950899027988),(943,1153060608667254932),(944,15101214877),(945,93696437024588977114882070),(949,9335178530961348853917),(950,963850593599782998),(951,3514721),(952,819735405523927094),(953,1035908187637710950),(954,1008886589873487968),(955,3383655),(956,6288235307460345300722147330867218),(957,3449191),(958,3481959),(959,122060220457095),(961,122060220211335),(962,11437512784544503349267),(964,2271904729128194831414527776571396),(965,810728206269186100),(968,2576175539736601708340871393149008),(969,3088753),(970,3481969),(971,657604719426961424),(972,124826092412252981700476978),(973,38388006981257641373130783),(974,114855184725738376880095292),(975,35667591791666760671166496),(978,1148541614467727510),(979,139103322128532),(983,1040455223679312073),(984,1085494518890438791),(986,14765162629),(987,1134992872366907445),(988,3121529),(990,3137845),(991,127558517104804),(995,111225861386506744800010288),(999,14093884494345342246999),(1000,419247152002633912475140212974033521770502),(1004,2576128491667288936085707345477676),(1005,132506252288136),(1010,1080943079768596521),(1013,309521886338996882511407579181),(1019,810740302977540228),(1020,1085491218744410245),(1029,8634089656273022886021),(1035,139103322128580),(1036,711649014467035166),(1045,1153060609606779053),(1047,124809335308436),(1049,314470321470415540720478142508),(1050,262470492037476332793191841836),(1051,2576128490155799620174094440783916),(1053,76473782525640869852708892),(1055,4686035992508094652447),(1056,284377893859581743626061815833913518716677039432286214),(1058,1720444882952634419),(1060,1139537163991171100),(1062,117653515976744),(1064,1724914395572043808),(1067,1108016365720756425),(1069,1144037465621504158),(1071,9371954918370623864980),(1077,9445818464106941522125),(1082,7181090856),(1090,9408893443614701092999),(1101,1148557009039925468),(1102,9445872513899875238061),(1112,9408965508355497320607),(1113,11437553330685045284895),(1124,8892402627796626940069),(1126,35667591791666760805482528),(1128,51177630760659505729110241412768743430),(1129,140204713017569),(1130,123159933714528),(1132,92368977051688),(1134,8892344063958369771656),(1135,8523395679379461947524),(1136,8486403092793753395252),(1137,9408911461862038323398),(1138,77380661380311127124476073),(1174,11806208974138932191261),(1175,123159665180736),(1176,123159665098806),(1177,14093884498194169839678),(1178,14093884498192558907423),(1179,9408852908468268966048),(1180,108313439240333),(1181,7261870196598804012851693875413014),(1182,3383607),(1183,14093884498192760234015),(1184,3416445),(1185,3456788386828252150479121184780894575161032708),(1186,115457101809206640602046526),(1187,38387896309799845997486127),(1188,1153060609606951132),(1189,17047535735),(1190,544759509646406076895413289100),(1191,11437512784544503603222),(1192,11437373172956055117855),(1193,1153061709319864540),(1194,1148539965200285846),(1195,17114521759),(1196,3383679),(1197,314474553190408551085539557407),(1198,83021986971678),(1199,981885336094474395),(1200,1067452076055724084),(1201,1153060609405583580),(1202,139647976980532),(1203,1148557007965921468),(1204,14765670581),(1205,37783433354935644281241632),(1206,12950091770787864870978),(1207,106113677393950),(1208,1148557008301686972),(1209,9408852909568585900192),(1210,1148541614803132575),(1211,6641503475754548494366),(1212,13577312605488175251504),(1213,206716105719907),(1214,2548021),(1215,35667591791665111068221478),(1216,1139543212446990532),(1217,1062973770363863209),(1218,4295409704),(1219,12952453160),(1220,115759001155155279460712518),(1221,74357498236005668642955430),(1222,1391648023146627120),(1223,1040449725517078678),(1224,1108009217821393055),(1225,123709152665801),(1226,1153045214430625985),(1227,999917328266420359),(1228,14093884498192558989367),(1229,3137857),(1230,2629943),(1231,9999646748),(1232,262472305979671133941301526556),(1233,9445818456959310438560),(1234,1387138925356941332),(1235,67103315989372610286764164),(1236,1153060609002799292),(1237,131951395471412),(1238,933445177517486532621052477519),(1239,7933005284632488460420),(1240,9335178524913699397813),(1241,8191223667919399600270),(1242,3088693),(1243,14765711508),(1244,127008023060630),(1245,716158662482231432),(1246,139102315061396),(1247,3624304680),(1248,1044947826982305928),(1249,3416373),(1250,9408893424920318804130),(1251,38388006850631808615448607),(1252,287221736372624968617094840352),(1253,810736450055700532),(1254,963858837386477632),(1255,88521222914078),(1256,3449209),(1257,3088705),(1258,864795044384989340),(1259,292188912289551139880153907217),(1260,8560329705974398263431),(1261,1013396237888684168),(1262,1013428126947205270),(1263,11806425149670160670752),(1264,1108007568822427783),(1265,9445872500154973159629),(1266,1153045213624926301),(1267,1040449725517054102),(1268,292173496529775496914805170198),(1269,9445786931761113505952),(1270,118207634505758),(1271,38385793119740276106379296),(1272,1044959371518451845),(1273,3121461),(1274,14765596805),(1275,114852565098911131708596253),(1276,112713432014996),(1277,14094508180),(1278,905311496099233937),(1279,1441240395807162416),(1280,14094073989),(1281,9076834034239615336582),(1282,9445881512851986194495),(1283,11437553318590417354790),(1284,314474553190408538990576066592),(1285,127558517072036),(1286,16980263117),(1287,2271904730338006202848682145497134),(1289,9445881522749001547998),(1290,38387896201690914952200230),(1291,1058472920388001926),(1292,76171182126846889913057476),(1293,15385147574505182036028),(1294,76171182126846889913057413),(1295,11363716799950899028004),(1296,127558517031021),(1297,1139538264241840324),(1298,11437512784544503603238),(1299,11437553318590417379366),(1300,139103322169540),(1301,5152281742740121736583994464714894),(1302,14020097521899197530204),(1303,1058472920455110815),(1304,626472016564860073486402502788),(1305,14020097521899197399100),(1306,77078245480485829981225119),(1307,139103322169477),(1308,127008023060627),(1309,287221736446443471758726266900),(1310,1148555905367113890),(1311,111225344864159681416273961),(1312,520014597561169297226174272228399463759921),(1313,631424986976139924706102337566),(1314,9076883582632683389094),(1315,9076870068535266394247),(1316,9408830389920510238877),(1317,1139538264241578148),(1318,8560226109437798326417),(1319,77380661420849021798850743),(1320,11437373174605322436639),(1321,9445881522749001547966),(1322,14093623317),(1323,127558516768901),(1324,8855148793948214386743),(1325,8707908162161353261224),(1326,1108003719926767639),(1327,14020088509750529458227),(1328,8855473082259450224692),(1329,14765670601),(1330,93696104744499372399837215),(1331,287221736446443471758726299680),(1332,135254830145686),(1333,114852565098911132782338093),(1334,9298023808193998979227),(1335,7084252354570109820981),(1336,14430011540),(1337,14093884498192089227295),(1338,9445818464106941358256),(1339,14093884496544566927454),(1340,77380144857966263972470960),(1341,1153045213624926303),(1342,15772475464),(1343,819750800968704151),(1344,118210789040275),(1345,35667591791665111068196886),(1346,1148553160010948758),(1347,14093884498192089145375),(1348,108203399286036679835312198),(1349,9445746396615486808224),(1350,9445872500153832251552),(1351,15772221527),(1352,9445746393866908729503),(1353,13154549853),(1354,38388006990271438369030204),(1355,1153060609606820028),(1356,126457259827241),(1357,93696104915640006664953897),(1358,1153060609606951100),(1359,9445858995404277252220),(1360,9076843046387410083975),(1361,14094467253),(1362,9408884439712504553607),(1363,8781690634858913120422),(1364,14430011573),(1365,231455117443176),(1366,1013430327111630998),(1367,1148541614467629206),(1368,1085494518219325606),(1369,226507315118184),(1370,936859236566106217),(1372,810733703222796349),(1373,9335106449725394895010),(1374,115458654150789),(1375,14093884498194169970750),(1376,9297978754048064987190),(1377,9298194926832661831741),(1379,1153060609606951137),(1380,131954817966121),(1381,9445872506202152796324),(1382,14093884496544566927422),(1383,1720444884831944766),(1384,8892375602350102446216),(1385,7379517371482253041727),(1386,633902378027486212865582768290),(1387,15771967560),(1388,15772336225),(1389,1657386792460812336),(1390,129207046168757),(1391,7932901679850289528979),(1392,9445881521099197178046),(1393,846776247694557221),(1394,59545574077252983581696132),(1395,887303695062114436),(1396,14698111124),(1397,671093523109830709),(1398,139102315258013),(1399,139102315454665),(1400,119860459208768),(1401,9408979019154983493822),(1402,93696104699460626541625351),(1403,139652608131198),(1404,77077913200374231879385247),(1405,886403455877045606638934573126),(1406,115457101795695840444506143),(1407,1657386792460812368),(1408,1711506404651393084),(1409,14765670421),(1410,1711436585663029340),(1411,14020088509750529458235),(1412,14093884496544902029359),(1413,1058464114294644791),(1414,9076766473646994022559),(1415,127008492937417),(1416,9408947492307921985726),(1417,933445176853336168330711982121),(1418,93696104699460627078701094),(1419,132506923638871),(1420,14020088509750529499195),(1421,945857222707936097189965545537),(1422,108203214755541699262603271),(1423,129208186380391),(1424,1720444884563615838),(1425,1720444882952659003),(1426,9445881516150925017278),(1428,9408924972110828986569),(1429,120960709066900),(1430,1153060609606778989),(1431,11806488233050628382752),(1432,108312969494662),(1433,89464347758918367367462917),(1434,71335183664430754255143077),(1435,122060220710935),(1436,74356870862035935812698271),(1437,118207567093831),(1438,118203875909655),(1439,14093884494345342009403),(1440,9298167939327006572692),(1441,35667591818709801798221862),(1442,579421832775745762476176982148),(1443,11806488200064943783967),(1444,119861130395734),(1445,968389382095954055),(1446,936861435925414024),(1449,77378373754336014173986961),(1451,122060219670551),(1452,8892371093253386739848),(1453,905316444572663956),(1454,14093884496544365264951),(1455,8228216240753963761694),(1456,9076838533990616055943),(1457,108202698242201285109932073),(1458,131956026736752),(1459,292173496603584993957834391574),(1460,609136625549358428175966994566),(1461,77380661420849021933371614),(1463,93699942342885263777652774),(1464,9334917296341484306460),(1465,14093884498194169970782),(1466,52292129844532700460974216),(1467,1153061709319905485),(1468,42374213577183544972308164667814297758),(1469,11437445232199360462895),(1470,93696104915636158038458375),(1471,114852565098911132446892085),(1472,67101286662872519467466886),(1473,557139212270719285252192338054),(1474,132506252288133),(1475,1139548160853287132),(1476,139103322013844),(1478,77077913385045457242562722),(1479,228706338373736),(1480,126457260597385),(1481,9445818460806795862192),(1482,127558516547717),(1483,1108007568553951415),(1486,7342560826347343609896),(1487,7785431311700773118084),(1488,74357424376962982666748038),(1489,14093884491596093440062),(1490,945862358539344282457517572136),(1492,135805256892580),(1493,1080956276592681000),(1495,129757943226532),(1496,14093884498192559169598),(1497,135254360244374),(1498,14765596820),(1499,14765711556),(1500,1153060608667295932),(1502,9445818456959444656288),(1504,3088695),(1505,1126035162276708530),(1506,14765670533),(1507,124257968619625),(1508,1013428127148531847),(1510,9445872513898734166173),(1512,114855369193179113975611452),(1513,711647912471830561),(1516,9076622340864584368191),(1517,9445881521099398504670),(1518,14430052500),(1520,1013431976714305617),(1521,8634089656273023344775),(1522,8781695141208057897161),(1524,120956682141843),(1525,131956831232073),(1526,990879889019273349),(1528,60755606805113519463383188),(1531,905310946343420049),(1532,72845455238512378637287560),(1533,11806488200064943972400),(1534,9408852908469007302810),(1535,11806208975237504303121),(1536,11806353092076257116189),(1537,1720453),(1538,1013431972687224913),(1539,123708817047700),(1540,1108007568553951367),(1542,11806353092075787255839),(1544,9076766473646993891463),(1545,1062977070576410805),(1546,1153045214429700177),(1547,1139534415682830529),(1550,11363757332347545362452),(1551,940927524376686025993053708338),(1552,11363865449525263376434),(1553,93091568047714663261249556),(1554,139102650998985),(1555,49186425787276915460773513363131277320),(1556,16980263069),(1557,16980304029),(1558,35667591818709801798221894),(1559,93091900318791571029073940),(1560,8560329692229227577479),(1561,138003609215111),(1562,14899929271),(1563,129757943062724),(1564,633901773896631326170330546338),(1565,716158662347915399),(1568,126035128903311656718057517),(1569,120960373563540),(1571,1108003719927611575),(1574,309520677413136735485586300957),(1577,11806208975238779363357),(1578,72846562344937564032016560),(1583,8892344050210917433480),(1587,139103322169525),(1588,170981977915496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2534192,get4 s2534192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2534192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc48e857b10ed 0x24f44ac8a070a1e 0x200c0a583790e82 0x2484448844b15da) (w 0x195c303862f0c62 0xf342ac82530432 0xcd416289130c7e 0x78c45f86eb124a)) (q (w 0x285426881468433 0x156432b86070c06 0x1bac49283350c7e 0x6bc0f180e5117e) (w 0x86441181eb10ee 0x51e1628913079a 0x1c340eb81910179 0x51c3d687490e6a))) (q (q (w 0x21dc14481af0be6 0x81c100833503d6 0x18fc1e6855904a6 0x78c45f82c51226) (w 0x198205ec6eb124a 0x16342c982cb0d0e 0x17cc05e88a905da 0xf3410382010512)) (q (w 0x78c45f825306ea 0x2a7a0a3c7ad0e92 0x16342c982ed05fa 0x11f45c881068433) (w 0xaac05589fd0beb 0xa6444886310432 0x57c163828d0c56 0xca419d882301ea)))) (q (q (q (w 0xa1c14485f3028e 0xf342ac82070402 0x22fc16289130c7e 0x1954375892503c6) (w 0x1b9c3a480bd1152 0x51e1e681eb0f5a 0x57e3188add1121 0xf342ac81470cad)) (q (w 0x249416289130c7e 0x2f4454815f0dd6 0x68c19d8374817b 0xc7c34541479046) (w 0xa220f5c4bd017e 0xf3410382010e96 0x8660f180bd11fa 0x2c4c1c3873508dd))) (q (q (w 0x6bc19a863f0f5a 0xf3458b82188533 0xa2205ec0bd11fa 0x81c0f1820103c2) (w 0x15e41d04219817a 0x78c10082870432 0xb1410381c9009e 0x61447e41e3817a)) (q (w 0x13c0f188ef090a 0xb1410381c9038e 0x2f605e81e1017a 0x13cc5888c3506cd) (w 0x255c326820b040e 0x71c027818483c3 0x13c60841c78392 0x8661d183da83c7))))) (q (q (q (q (w 0x20d2143c04f0789 0x196c33b42c58b72 0x22a40d38a2686cf 0x16442c7837d0aa2) (w 0xda61b4887686fb 0x14fa1d0c191054d 0x1c43f143cd839e 0xf8619a83e088df)) (q (w 0x18fc4a2899b06e9 0x198602483c48be7 0x163c2c9864f149d 0x1bae0c885328d0f) (w 0xaa23a5c0330349 0x16fc34a4a118522 0x1b543c044d989b2 0x2a7e21c851a949f))) (q (q (w 0x2ade38981ad0da1 0xdd242bc65110ad 0xd9451a4ac584ce 0x19742468674946b) (w 0x197c17a867695db 0x2c4610988348cbf 0x193c2c785931469 0x2c5e32d8a76946b)) (q (w 0x24ca343c6bb0d0d 0x2c9e317863706ae 0x32c15f828d0c59 0x16442c9844b14d2) (w 0xbec41d4b4f8c7a 0x16442c685329077 0x2d5636f870096a3 0x178a5b6c3f70bd1)))) (q (q (q (w 0x25042cb867507ee 0xfde3d487950f46 0x16f45aacb55036d 0xce419787169717) (w 0x2e665448acc9723 0x1f8c5cdc15506ed 0x2484360830c974f 0xbb425e868a861b)) (q (w 0x2eb62c6859306ea 0x99c5ddc2d310ed 0x22fc4908749175a 0x143c3934bad861a) (w 0xcd45d687ad0f92 0xc3445f82cb1152 0x1c9e35e8420861b 0xc36490830d123a))) (q (q (w 0x24841868c6711f9 0x165c5b68674861b 0x160c1ba82f10fb2 0x1e543d6874911ae) (w 0x1e8c4a081150f52 0x256432d86970b7a 0x18dc31786570f42 0x19d4251851c85e3)) (q (w 0x175c36282f10bb6 0x1e8c4a086730d1e 0x256432d8697117e 0x18dc31786570f42) (w 0x15b42fd42f189a2 0x41c01f8085087a 0x1634103858f0186 0x59c1038a2b017a)))))) (q (q (q (q (q (w 0x6b40108788807f 0xaec39f82970352 0x32c06d80e1057e 0x235c14c8913007e) (w 0x13443d687350d1e 0x247432d8697083a 0x2a1c411816705e2 0x195c3d089591332)) (q (w 0x22a419a86370c5e 0x2eec18688bf0596 0x244c3288b4e807f 0x134419a8637128a) (w 0x2912042c8bf1332 0x244c32883c1038a 0x81c2c781cd1626 0x134423c83b10b22))) (q (q (w 0x21448e88bf1332 0xb2c454803f11fa 0x1eb439a87a112b2 0xc3431b862f0cae) (w 0xc043f540859776 0x1b443c687130b86 0x160c26981ad0db6 0xa5432d862f11ae)) (q (w 0x8ec31b82bf052e 0x8419a80cb0576 0x2eec07480df0e7e 0x10743d68735010a) (w 0x22a419a86971332 0x256432d88bf0596 0xc3431786570f42 0xfe01f88fd0c6e)))) (q (q (q (w 0x134427a89351045 0xfe168803e810b 0x76c029809f020d 0x16442c982c7034e) (w 0x1ca204fc29f04ce 0x7740ed81950326 0x41a0eec8d70b06 0x244c0ee8053016e)) (q (w 0x2244049809f0ca6 0x2d4204fc8bf04ce 0x2d4214ac033006a 0xa5408380290056) (w 0x1eb4386809f0e7e 0x1daa04fc2cf10ee 0x4f4083811b0252 0x70c2ab8049008a))) (q (q (w 0x82c2c785930ca6 0x542c8858d07de 0x164c10081ea8237 0x242401f858d0416) (w 0x109c47741299242 0x41c02e80630fc6 0x244c2da85e70252 0xcbc411809f0236)) (q (w 0x1ea43ca83290676 0x2484393891d04ce 0x224431b86310cae 0x21dc45f8909007e) (w 0xbb441d409f859e 0x99c04f83750237 0xb3c43b8727123a 0x1eb43a4858d0b26))))) (q (q (q (q (w 0x224431888bf0cae 0x248431b8909007e 0x4a63938920813f 0x21dc0718267028d) (w 0x1eb43a482cf013e 0xfc44886310cae 0x22fc094891d0c6e 0x9ac2ce409f9212)) (q (w 0x59c0bc88230fc6 0xfc44886310292 0x9ac2378106828f 0x1d241578bfb0156) (w 0x1cd419a82bf0196 0x18dc31886570f5a 0x16342c9811b051e 0x4a448e81471242))) (q (q (w 0xb5c484803f1122 0x24740a3809f1152 0x242401f88bf0252 0x46e5c5869a813f) (w 0x4ca094c2ed15d5 0x194c163407b80f6 0x76c0ee81a71226 0x1d241ba8329065e)) (q (w 0x18c432b87ad0e1a 0x2fdc54741478c6e 0x14c0a382650fc6 0x24c14f80b7020e) (w 0x59c07182fd0e7e 0x1e844ac8a731046 0xfc44886310cae 0x1f420a3c8770c6e)))) (q (q (q (w 0x235c2c182a70326 0x17403d41dd8c62 0x2ac09081071006 0xdec1ba833903ba) (w 0xe425183eb0402 0x2ac02e810680f7 0x2c2413287d10fc6 0x51c01c807b04ba)) (q (w 0x1b9c3a488d70b06 0xbf4519865b0f5a 0x59c07187a31282 0x1e844ac8a731046) (w 0xfc44886310cae 0x1ee16788770c6e 0x128c03d80c117d9 0x1e8c4a082fd1466))) (q (q (w 0x29cc411816701c6 0x18c432b87a112b2 0x22fc31b803f1122 0x82c04f86730642) (w 0x1ee484803f0402 0x256403d8b1b11f9 0x18c432b865b0f42 0x18dc484803f1122)) (q (w 0x268203dc09f117e 0xddc20e848d0242 0xcd44cc82af0d2e 0x28cc1fe807b1152) (w 0x27c32d82fd0cee 0x1e843a4894112b2 0x22fc32b87ad0f46 0x18c431b88d70b06))))))) (q (q (q (q (q (q (w 0x1ee484803f1122 0x1ed204fc6c10841 0xe8c54740c5818a 0xabc05584a308c6) (w 0x1e8c4a0865b0cf2 0x248431b86310cae 0x22a401f8891013e 0x17461d4147859a)) (q (w 0x43401889390e7e 0x2fc23181310266 0x200c0eec201097e 0x208c0a382ed0612) (w 0x27c490817b107e 0xb34454803f1122 0xafc1a38822828f 0x7ae31b80cb01ca))) (q (q (w 0xf542208067134d 0x146c24e86c3020e 0xabc25180ab0a3a 0x18c41f588550cf2) (w 0xe0a14ac47902f6 0x244c54d8329068e 0x2ec05988df0e7e 0x18dc1f7820b10aa)) (q (w 0xa5e14781eb08f2 0xbc61eb83d10a69 0xbc44d3802b0a65 0x16442c688550322) (w 0x194453442f188f2 0x7640d78913061b 0x1274083805305e2 0xa3c0f5870d052e)))) (q (q (q (w 0x18c432b87ad0e6a 0xa5e31b803f1122 0xa5c178c2d510ed 0x7ac14a83091006) (w 0xa3c0a388fd010a 0x25044ac82cd1152 0x1eb43d187a10e6a 0x27c490865b0cae)) (q (w 0x2244318807b02f6 0xfe31b8909007e 0x1f8c35b843d0a95 0x7241338265123a) (w 0x81c029804303b6 0x21dc0d380bd0b1a 0x216359842080f7 0x244c0ab83d70aa1))) (q (q (w 0x1cc3f182650a1a 0x82c42a858f0402 0x27e54780530b22 0x6bc1928ae303b1) (w 0x192c22e8913097e 0x1ec04f861d0c3e 0x30c105820100a6 0x18bc32b87ad0e1a)) (q (w 0x18ec45f80851242 0x1ee43b82cb1152 0x208c40183031259 0x41a04fc16702e6) (w 0x22a404f80c300f6 0x195c3d687490596 0x214490863b0c5e 0x13450b407b917e))))) (q (q (q (q (w 0x51e2c8858f0aae 0x6bc5288a430575 0x163c2c981471226 0x297a0a3c0cb08ca) (w 0x6bc40182c10606 0x117448984a3097e 0x29fc0a3861d0c96 0x81c43b807b0196)) (q (w 0x25043d687350186 0x248431786570f46 0x22a431d88bf010a 0x242401f89250596) (w 0x208a03dc2d105a6 0x51e194835b12a2 0x1f8c35b843d0bf9 0x163c1338265123a))) (q (q (w 0x4720abc0bd0b1a 0x144c05f813117d2 0x5240a586af1006 0xdd41bd8329140a) (w 0x82c2c7859302ae 0x1d2417e882307de 0x18ec31886570f5a 0x4741678876823b)) (q (w 0x28d404289210642 0x22fc10582010c9e 0x30142f4411d9122 0x4c610b8c410422) (w 0x18c415488d711a2 0x1e8c51282bf0076 0x27c3d487950e6a 0x195c3d686e70e92)))) (q (q (q (w 0x55e17e8631051e 0x55c19583310005 0x1e8c46b85830262 0x1d2404f87a90f2a) (w 0xabc37382a9004a 0x7c441184f705fa 0x248432b87ad0e6a 0xa3c31d8631010a)) (q (w 0x10f45028ba68263 0x4c448e86b70bfa 0x7340ee8803015a 0x27c0f8882305ae) (w 0xabc3d687490e6a 0x248419082fd0cae 0x474454828f010a 0x82c2c78201117e))) (q (q (w 0x249448480bd0b1a 0x2244318863b007e 0x354160408580f6 0x13dc4898823035e) (w 0x164c0a386ab15c2 0xa3c35d863b0b1e 0x23ba04fc6871152 0x7dc242891d14f2)) (q (w 0x163c04f893d0f42 0x18c431d80bd0b1a 0x224404282f10d76 0xfc492890900f6) (w 0xe3435d81e080f7 0xfc492807b11fa 0x15ac1b4403f9212 0x163c62a407b8ab2)))))) (q (q (q (q (q (w 0x156448480bd0b1a 0x15a41b44085807e 0x1ec4778085123a 0x23ba03dc03f0ab2) (w 0x15ac04fc91d18aa 0x2f42c6858f0ad2 0x47601f85591212 0x163c2ad8561013d)) (q (w 0x156448480bd0b1a 0x159c56b409f807e 0x4c601f811d10ee 0x4c448e8085151d) (w 0x4c608e82f0810b 0x1f8c0d1814f168d 0x17ec517843d1046 0x24f42b38741123a))) (q (q (w 0x2f941be854f11de 0x163c04288fd0ca2 0x242405e85910b1a 0x47443b809f1226) (w 0x1ec448803f0ab2 0x247203dc131117e 0x2f9435b88ef0ace 0x249404288fd071a)) (q (w 0x156404f891300f6 0x16442c78909007e 0x1ee1328516807f 0x29dc042c60d0a7d) (w 0x35c368409f8b6a 0x4761958712817b 0x4c611b823f0a7d 0x23f20a3c483007d)))) (q (q (q (w 0x11fa0abc14715ba 0xa7c155873f0156 0xb3c0e341db851a 0x1eb437381db058e) (w 0x244c5a586390cae 0x121c47789b90896 0x57c01f82070652 0x51c47e865501d6)) (q (w 0x27f20abc1571122 0x5643f18803017e 0xdd41bb82650292 0x18e432b87ad0e92) (w 0x121c47789b91226 0x3ac0af803f10ee 0x55c45f814711fa 0xacc4774157859e))) (q (q (w 0x51c47e803f090e 0x28940e782a882bf 0x1d2439a86e706ea 0xa3c32b87ad038f) (w 0x18f40af88910c62 0x22a40a388fd1616 0x1bda0abc8bf02ae 0x2b5a0edc7790016)) (q (w 0xfc0ab8877090e 0x23ba0eec2cd02af 0xabc055848717ba 0x77445482d11122) (w 0x51c47e8157007e 0x68c0af889082af 0xb440abc157117e 0x6941d18b5082bf))))) (q (q (q (q (w 0x23bc4fd82010182 0x112c0af803f090e 0x55c16a814711fa 0x55e0ad8bfe828f) (w 0x29f20adc049027d 0x156458f89130ad6 0x2b6401f415f828e 0x154c0ef852e807f)) (q (w 0x21dc01f89d917ca 0x156458f891302be 0x163c2c68591028e 0x107420b85e6807f) (w 0x57e18a8b70828f 0x68e34586590d29 0x17a20eec5e31235 0x10dc1ec41df84d6))) (q (q (w 0x9a421441e18ae6 0x8061338ada83d7 0x81e1dc81ab1069 0x1e62011c0231665) (w 0x1f32105c58b0b12 0x1c4a14ac16702f2 0xbe4153425784ae 0x198c57e42978326)) (q (w 0x10dc2bc83d88567 0xc862de869a85e3 0xda614781931285 0x238a028c07f00a1) (w 0xdf62b685c70a52 0xb1a003c0070f31 0x20e44e243838c9e 0xe0e1c1803f06aa)))) (q (q (q (w 0x14d212bc25f04ad 0x76212fc59f0af2 0x1c4c12b823100b6 0x284202dc02d0da2) (w 0x317c3ea425785ea 0x7ae0f585e2871b 0xb4394805b03ad 0xbb41d08aca80b7)) (q (w 0x1fa21d0c59f1352 0x1afc45c43d582ce 0xbc3fb43eb8d7a 0x243a1f7c533005f) (w 0x1acc45c44178d82 0x105c46244218d6a 0xc1415344178842 0xa443cc44298326))) (q (q (w 0x11fe2e38ae088df 0x192c29485c71489 0x144e0d7854289a7 0x25e08480cf012d) (w 0x33e44586bd1125 0x1e34885b5000d 0x14b2084c6210a59 0x3443c2454b8ada)) (q (w 0x16362d681a48b07 0x134a2c7c2670bd1 0x14a42a54591834e 0xd4e01f83528a97) (w 0x62106c03f0419 0xfc4f54019807e 0xd4601f83508b27 0xc422fdc03f1439)))))))) (q (q (q (q (q (q (q (w 0xfc50c4311807e 0x1a4601f89c48d0f 0x4a357c03f1575 0xfc13a4013807e) (w 0x7601f801c84eb 0x2e32393c03f1109 0xfc5a24729807e 0x1dae01f8c388e7f)) (q (w 0x202a3bcc03f17c5 0xfc1264785807e 0xfe01f822c849b 0x1e62116c0130f15) (w 0xcc438b40098012 0x20d419e84ea8f13 0x743b844eb906e 0x743aa478d8026))) (q (q (w 0x1f8e2158af68f33 0x4c00e80190ee5 0x1fde03a83da8fd7 0x242a401c57707b1) (w 0x2b42405c6bb0d72 0x8b2411c0770afe 0x20ee00e88378032 0x2156009801d0e99)) (q (w 0x1e6243bc60f0551 0xdd23ccc0130032 0x221615488d10422 0x224617782f90e2d) (w 0x19e2454c3030fdd 0x1dc46e487790ee 0x5e421e8bf8917f 0x946128814491af)))) (q (q (q (w 0x1ffa46ec5b30d55 0x1f2a1eac9cf07aa 0x1f323e5c15d02c6 0x1f2e3e587e902de) (w 0x1f36139827b0419 0x83237dc6fb032d 0xf7a1aec36106ba 0x6400f48ef8afa)) (q (w 0x1a3247ec013003a 0x43412649098446 0x23be03b88ee849b 0x1e3242ac01910a9) (w 0x9ac28b478d8032 0x6de11b81b69227 0x51248ec0990f15 0x36c12649218652))) (q (q (w 0x24962de8696849b 0xaa2126c01b0499 0x2c241ba4943842e 0x15ec2cf8108938b) (w 0x174c2a841099292 0x17262e48550939f 0x2a224f5c1131705 0x36c3b849fd8b6a)) (q (w 0xe162cb8384940b 0x130e25a84c30039 0x28463f883191101 0x1a5a0adc04d02b5) (w 0xe7c29a423b8476 0x130c41b4a178b42 0x130441d44b5896a 0xce44e244c38966))))) (q (q (q (q (w 0x119e2338a76906f 0x27163a486e71109 0x1d5a502c0e11409 0x166a50cc0e101b6) (w 0x164c4114a1d949e 0x10c42914a2b886e 0x28d614781f0945f 0x2a92392c1b50e49)) (q (w 0xbe40cb4a438afa 0x832156c2ab055a 0x1e22138c27904e2 0xc444b842798656) (w 0xcec5d14789898a 0xda60ca8368948b 0xd4a527c0490785 0x294635480ff81fe))) (q (q (w 0x1f4252fc2ed054d 0x29f63738a798852 0x203a53fc4911075 0x88c0d24a8f82da) (w 0x14b42c68530954b 0x12e02585548b1b 0x24a255dcac910d9 0x2bca56bc87d0ad2)) (q (w 0x3fe07f86af0b9a 0x218a56cc5cd0aa1 0x245256dc8930ad2 0x27a56ec8730ad2) (w 0x257a571c77712b2 0x2bce0a2813d09e2 0x7400980190e9d 0x83401f8ad895fb)))) (q (q (q (w 0xe7c511403f8c96 0x2b662d3820c9447 0x14ba087c10f0419 0x41a10dca5b0436) (w 0x15b45d74b0b81c6 0x294e2e88a529637 0x24404682470511 0x16b41ae810e8513)) (q (w 0x188452d410f8d16 0xce43e84b1f8d0a 0x2d161fc834c9667 0x292a170c2e1063d) (w 0x14ca484c5ad1212 0x17340e04a4b8446 0xb162db82c48383 0xd9407182511161))) (q (q (w 0x17360c982a884a3 0x41a458c98d054d 0x27c603683a713e2 0x25644e188450555) (w 0x2d3e1ba87410e86 0xd7445885ad0dd5 0x263415548b18652 0x2b9a4c6c28f066a)) (q (w 0x38c5024ae78062 0x285e2bc8a16940b 0x1caa320c6410f9d 0x18dc5b9472b8c92) (w 0x28b63178a2c8f9f 0x8022c1c6490b05 0x5e454f42018ad2 0x235e03888d6953f)))))) (q (q (q (q (q (w 0x1d723b1c6430ec5 0x18bc0fb475d8c62 0x1f1e2ad87c683ef 0x2512286c5630a19) (w 0x191c54d49458c7e 0x144e32385129537 0x1362535c63314d5 0x111c04b44d98c7e)) (q (w 0x111e3198b7e812f 0x310200ac01513d5 0x190c4a349eb8c66 0xe1e3218386928f) (w 0x2b8a1c2c5850709 0x161c1624ae38c7e 0x1e6e318879a858b 0x27a374c1b30dd1))) (q (q (w 0xae4371409f8c7e 0x1e34980068dc7 0xa103c38f040d 0x18cc42040038c92) (w 0x2ce059824c871f 0x1b8a126c6470dd1 0xc4408746938d1e 0x1a343348ad8821f)) (q (w 0x139452243118d12 0x186431282c68cd3 0x1b8e2bc89808c4b 0x502374c55f03ad) (w 0x19c08341118222 0x1c9c00e822c9083 0x158c482422d89de 0x158c43c498190e2)))) (q (q (q (w 0x15a44854ad98ab6 0x2eac55d4b5190e2 0x2cd458d4abb9592 0xefc1cb4b358a52) (w 0x1f342d4803e96db 0x224c2ad888c807f 0x7cc17788d08b53 0x1f36065876283e7)) (q (w 0x23c25b8c4ef16c9 0x156c4754b7f80ee 0x199c3424b8391e2 0x16340198b889717) (w 0x14a42b783a31416 0x167c59a8068971b 0x131c42a4ba78ada 0x113c4de4bab896e))) (q (q (w 0x17c02849bd8172 0x1460e183bf01e2 0x118a02fc0ff12cd 0x22744a940ff8066) (w 0x9dc1c5489d8cca 0x1af4358890e975b 0x2eee19c8924975f 0x282a5dfcb8d0ff5)) (q (w 0x14ca5e5c5290ade 0x17a25e7c5ab0752 0xd3a2f4c2170422 0x131c47e434f83f2) (w 0x295a5eac4cb096e 0x221a5ebc529033a 0x102422d4bdf94c6 0xbcc182871697c7))))) (q (q (q (q (w 0x2f9e14882aa97cb 0x2fa61d1843907c5 0xbe4153821106f5 0xbe4131898c97db) (w 0x11a4591811a84c7 0xcd43b18a2701ae 0x2636227845a8237 0xe52591c5670bc5)) (q (w 0xea41f88019003a 0x2fce2318bef875e 0xa5fac3a311d1 0xae4050828f0326) (w 0x2fde0558c428007 0x288a5fcc4c71075 0x12dc5fc4c058c4e 0xc7e171831e97f3))) (q (q (w 0x35c133825b0e05 0x1d243b18bfb144e 0x1bcc0584c0b8e6a 0x2892365c02d0d96) (w 0x163a379c3450352 0x1a142918595083e 0xa5c5998b4e8b1f 0x2bce03f8af29667)) (q (w 0xc40158b0b1299 0x99c13587d29617 0x1f4c3f288788fa7 0x1f4e0a481790a2e) (w 0x2e223f2c0ad0dad 0x2e262268b4f97de 0x3043ba4c0f8f4e 0xbec3ae4c11816e)))) (q (q (q (w 0x306e3b8801f1833 0x30664028c191155 0x209414a891307a9 0x22a14ac1670292) (w 0x9460540818102 0xa3c318875d0552 0x1cd43b180d10dce 0x35e06b8af49227)) (q (w 0xafc34c846d000d 0x1b5c19f8663167e 0xa3c06b895906d2 0xe641ca881688db) (w 0x4c00e8af587e2 0x10c4605c019167f 0x1af425e8523033e 0x2b405786d69873))) (q (q (w 0x30fe01c87d0987b 0xf7a5f2cc3d17c9 0x30dc4fd4c3d8ade 0x30de2cf83a30af2) (w 0x310625b844d08b5 0x20b2621c0b70eb5 0x15b459a4c4585aa 0x1fca624c59f166b)) (q (w 0x2f32625c89905f6 0x199c5f74bcd8996 0x228a084c9490212 0xaa41478c4f859a) (w 0x315624288e898a3 0x235262bc62308b5 0xe8262cc4b7098e 0x11821d0c4610156))))))) (q (q (q (q (q (q (w 0x2f6a62dc5330e96 0x121447a4c5d89de 0xc46357831098c3 0x3102631c4bd0211) (w 0x16ac46a848517ea 0x2fd64878c5912a6 0x2cfa632c17b126d 0x12f460b84ef0e4e)) (q (w 0xc7a393c8d30b56 0x11345fe89691852 0x20218fc4bd12e2 0x9d4040c3ed00ba) (w 0xc3c3578441016e 0x298c5e2845d15ce 0x31043448bcd1056 0x21645b28667089a))) (q (q (w 0x12f40bd85230306 0x2b9e5f58b829057 0x1a2422e82ed1841 0x2e0e1f88398967f) (w 0x4ac17089d514a5 0xb8625e8971113a 0xde24eac48318a9 0x113c5cf4a5384aa)) (q (w 0x2f364fa845d020e 0x118c07080db0729 0x2fc26589f5179a 0x294e19c8a5297d7) (w 0xad656582b508c1 0xe84230c3a313a9 0x260432b87ad0dce 0x18ec15286311892)))) (q (q (q (w 0xe864a486230906 0xe8444584610569 0x120c2cf89490c46 0x27540618c36856b) (w 0x120c62c82b48743 0xad462c89a8856b 0x57c50842b58906 0x29dc16e834a82bf)) (q (w 0x196459642dd9746 0x118662b86888697 0x1cf2508c1af15c5 0x8fc1a741f983f2) (w 0x1cf617289d4869f 0x1f1a565c48317e9 0x1e844ac8a770696 0x316a1a5c7a90f2a))) (q (q (w 0x188431185810746 0x1f1c2ca8685163e 0x6945e54b1f8a6e 0x313a596c9d513ea) (w 0x29c5fb4bfd9166 0xed40a182ab11d2 0x14fc2a184d10c26 0x5a462881cf15c6)) (q (w 0x2ff440f83510106 0x16d458f82690fc2 0x1cd41878b2d120a 0x1e843d487950eee) (w 0x18ec32b87ad0dce 0xc6418a888b0c62 0x2b2c18b884b0d5e 0xad45a8890b05da))))) (q (q (q (q (w 0x1b6a053c48310e2 0x75c05680af0362 0xf941a681930852 0x1f1c32085e707f2) (w 0x1eb4373870d0b6a 0x1ea43ca87a112b2 0x50e31d86310cae 0x29a0b4c56f13a9)) (q (w 0x50a053c48318b2 0x195c339834b09c6 0x242218ac63b0c62 0x24142948b2d02d2) (w 0x241c467888b062a 0x29c45c887104ce 0xad45a8890b1596 0x24120b4c73d0906))) (q (q (w 0x1ea43ca8b2d163e 0xc7444586310cae 0x18ec0b487ff018e 0x22e41338acb16a2) (w 0x21c415a890b014e 0x29e2418c590906 0x243c3328c590d11 0x207a063c483014e)) (q (w 0x139419487e116a6 0x29dc34b825304d2 0x2cb448285b5163e 0x1a3434485ad0cb2) (w 0x120c48588710c76 0x316406380a7056a 0x1e843d489590f2a 0x18ec15286310cae)))) (q (q (q (w 0x5a615a848316a2 0x222a18ac0c30c01 0x22e40b488b905a2 0x316459641698906) (w 0x16542d687c7120a 0x242c0b48267018e 0x1ea43ca82a510e2 0x2d4431d86310cae)) (q (w 0x1a32063c2b50906 0x120c05380c718b2 0x222c62c8314818f 0x29e24180a7018e) (w 0x246a063cb211245 0x9741bd41698402 0x8dc16e420185fe 0xad64ac8ae31746))) (q (q (w 0xe8c17289f50b19 0xbfe2b783e285bb 0x132c18ac0bf08c5 0xc7647a88090746) (w 0x145c5f682550fa1 0x2ac01c863105f6 0xb94231875b1126 0x185c1d1802d13ea)) (q (w 0x5745f542559236 0xd364128859100a 0x48e0918121055d 0x1b2a1dac0c11885) (w 0xd3447843f9804a 0x1dc2be83e2869b 0x34405e46018746 0x16142c381dc817b)))))) (q (q (q (q (q (w 0x77619586de81a3 0x14f239ec0bf1769 0x1d5a235c61108d6 0x15f4505461180fe) (w 0xe8c5b683de9597 0x2cb65eb80770c2e 0x2d464558567113d 0x2cb65e581891659)) (q (w 0xf1c00c8c0515dd 0xe8c03b8c4107be 0x2d4e2ac8ae715df 0x23d25b6c0130731) (w 0x221a5f5c9190ac2 0x297a5f6c88d0ac2 0x1884417868b0156 0x297e1c38656905f))) (q (q (w 0x195c1d086311115 0x228c1f58baf0532 0x241405388711302 0x22d214cc4830c76) (w 0x121444343a1890a 0x1d7c05582af175f 0x1af45dc82ed097a 0x167c1b6862314c6)) (q (w 0x121444f4bf7897a 0x298c18d8bf717fb 0x12f42cf836d0c46 0xdb431189690532) (w 0xa662cf8299097a 0xbec15380ab186d 0x64441784cb0ffe 0xe8c2bc825f0a5a)))) (q (q (q (w 0x1eb4373859f13aa 0x18ec44586310cae 0xb2c24180a707d6 0xa6614c84831302) (w 0x30e42cf81030ebd 0xa6614c86bd097a 0x219a1b6ca4b18b5 0x16545c5475f951e)) (q (w 0x60c3ca85e315fa 0x195c29187a9083e 0x221c2da863102f6 0x18ec24288f511e2) (w 0x20be39384bd1576 0x6ac331826103f1 0x2b8c53b834b056a 0x2bc20fcc7a112b2))) (q (q (w 0x234c44e85ab063e 0x20bc1d042b5897a 0x227624288ea905f 0x20be4ea8299105e) (w 0x275441786c10741 0x26c43118968905f 0xe8441789d5097a 0x163c17689fe905f)) (q (w 0x25c6133866512e2 0x1904271820f1689 0xd2c58f87c7147e 0x1e544b888f50b6a) (w 0x1e843d4874912b2 0x99c31886570f5a 0x121443688f1110e 0x2aec31d8673005a))))) (q (q (q (q (w 0x20bc4ea8299097a 0x30c5c4896892e3 0x27544b884bd1363 0x14b4313881692e3) (w 0x292e060810493ff 0x146c2788bef13fd 0x206c2ca841f02ce 0x1e5433487c7147e)) (q (w 0x12f43d087a912b2 0x14f2334c5b504ce 0x16d43bb895908ce 0x1a2a233c6050c06) (w 0x1e3c3e385951826 0x25a4311862708ce 0x19a432b8631110e 0x23d413384bd0c76))) (q (q (w 0x1acc242886d11e2 0xa642c08abb12e2 0x19a644e882f13aa 0x2a3442a83a31881) (w 0x2e8a417c6c102f6 0x2564163887d0652 0x13c43284d10d66 0x146c29187a1009a)) (q (w 0x1f4c32b83db055e 0x1fbc318806305f6 0x18ac1cc80ab0ef2 0x310418a88630c3a) (w 0xb945318bb50c2e 0x27d441788670746 0x21e44168ad90c76 0x120c43884bd0532)))) (q (q (q (w 0x183453b482f8cd2 0x50c2f384e3082a 0x1e543d089590eee 0x18ec31886570f52) (w 0x16ac00c41438b6a 0x96453c82ed0d16 0x241c46786730286 0x1eb437380390ffe)) (q (w 0x25c631d86310cae 0x29e4098c6130261 0x99c17d82ab06ea 0x1b9c3bb8971082e) (w 0x195c3d687a10e92 0x188c3ff80390c62 0xc543ba888b0156 0x27d41728bb514c6))) (q (q (w 0x120c48388cf0c76 0x31641d18c410c2e 0x29c4178ad90cd2 0x25c624182991216) (w 0x179a4ffc44d1491 0x1ea43ca834b182a 0x1b04415434b8b6a 0x1c9c15a482b9182)) (q (w 0x184c1e6834a856b 0x1b9c3bb82a70556 0x18c432b87ad0f42 0x119c3c743cd8b6a) (w 0x18ec1a587c70cae 0xfec1fa80268697 0x25c20a883500b6 0x74c307860d0cc6))))))))) (q (q (q (q (q (q (q (q (w 0x29dc0fc81b1039e 0x13440638a11013e 0x19042f1841f0a32 0x1c343bb89590f2a) (w 0x1e8c3d087ab0f52 0x16d4016863b0f5a 0x9e1a5825904c2 0x14f41d8810107b5)) (q (w 0x134453b87c30ef6 0x178c20f85190a46 0x180c30284670f1e 0xf340af80270cae) (w 0x16ac15a8af70b6a 0x118434282ed0b2a 0x310456c83c90c76 0x2ac53186230746))) (q (q (w 0x9e41584bd176a 0x9a4024808f0fad 0x1de40a183db04a6 0x1d4c44087f500c6) (w 0x22f44fa82e5062a 0x20ac01386c1082e 0x2b642418673005a 0x298c22783a31882)) (q (w 0x1e4c2c74027897a 0xa9431882e10cae 0x20ea02dc36f097a 0x31045da805b05ca) (w 0x1a142d583a30c3a 0x16e25e8a630c46 0x259418e87d30a45 0x99c1a5805b0fc6)))) (q (q (q (w 0x2b641e4863b16ca 0x9c1d18c41176a 0x16ac2ca8299105e 0x19a453186230d0a) (w 0x211202dc971097a 0x9541558b3306e6 0x1d24373895909a2 0x1f4c3d687a10a36)) (q (w 0x195c01c877905f6 0xc54318875b100a 0x246c4d5892913ea 0x2ac531844f0746) (w 0x1f42047c02d176a 0xe41ba82ab0262 0x27d418e875705f6 0x25e14b802d0792))) (q (q (w 0x14cc34582230e95 0x5a404b87c70b2a 0x1d2437387770f2a 0x195c3d687a10f52) (w 0xe8c56c82a50c62 0x1a2a04bc2670156 0x642d58bcf154a 0x31044fa82e50f16)) (q (w 0x113c31386230746 0x25c04fc4bd14c6 0x2ed456c863b011e 0x189c31183a31882) (w 0x9c25e8a63089e 0x23e07882c6804f 0x25c402d86b3004d 0x9e3348299105e))))) (q (q (q (q (w 0x1b0434285ab0fd5 0x298c31183a31882 0x120c0138905097a 0x22c4163405b8cd2) (w 0x1340278821114a 0xbec1ed814b055e 0x200403187790a2e 0x27d404f83150732)) (q (w 0x18741d18c41109e 0x298c22786270c56 0x99c25e8bb50156 0x21cc48a805b1176) (w 0x19a4013890515ba 0x9e241863b0532 0x2df202dc2fb18a5 0x9e438986d7017a))) (q (q (w 0x2ac60c40978656 0x2dfc1a68107023e 0xa5406584691746 0x1b9c4ac89510ec6) (w 0x195c3d687a10e6a 0xae4241863b0c62 0x4a05ec335090a 0x61c46d40c7885a)) (q (w 0x120c20b8bf48203 0x50e16a88c48263 0x120c20b8131056a 0x57e2be8aee8263) (w 0x5a6013846513aa 0x234c2d6831f169d 0x30400c8af4830f 0x16ac0c3831f016e)))) (q (q (q (w 0x31820c3c8d30b5a 0xdbc232818702be 0x4c60b480270262 0x57c24282d51169) (w 0x318a0d8c02708ca 0xb3c44f41d38d7a 0x57c24280bd03f3 0x74c0d8813108ca)) (q (w 0x23a205ec02702d2 0x2d4c2b081d315de 0xb4c44341318ab2 0x2f40af848502d3) (w 0x9c23284830262 0x4c614881f2817b 0x1194013815f1139 0x70c0474027817a))) (q (q (w 0x2f604a86ca811f 0xa3c0afc2cd113d 0x2bf4333844d167e 0x1b040bd85230306) (w 0x14c61341b1897a 0x7ce3d381070c56 0x30414b8c3f0e9d 0x38c0f980ab016e)) (q (w 0xce419d86531036 0xdd444f81490652 0xb429b891306f6 0x99c386874911da) (w 0x23d443688f1116a 0x1eb437381b1030e 0x18c455d863b0cae 0x9c25e8ba7110e)))))) (q (q (q (q (q (w 0x303a0f9c48513aa 0x7cc17d8bbf017e 0x1eb437381b1116a 0x221c55d86310cae) (w 0x12f4013863b174e 0x12f44d8848513aa 0x25f408d41b193aa 0x244c131875d0f92)) (q (w 0x1fec17d81f90c62 0x23d460780ab017e 0x23c416a88b5030e 0xb424288ed02d2) (w 0x27540e981cd0a6e 0x29a08dc1b1004e 0x2e34053c2dd0d06 0x2cb429483a30a5a))) (q (q (w 0x5a608d80270ade 0xe8c296809f014d 0x9c2b78b2d0a52 0x9e0b482a50236) (w 0x11da04fc0eb131d 0x15dc2aa40a789e6 0x1094068411b8776 0x112c50041699236)) (q (w 0x23b42438906830f 0x112c075809f0f4a 0x248c47d88a71222 0x158c3188c2c8363) (w 0x161c1658875111e 0x7ce31c88a70b12 0x7ca0fcc6310cad 0x3ac225847d0762)))) (q (q (q (w 0x6c445388fb0caa 0x7ce2798c348363 0x11da12ac7b90cad 0x111c45e42598896) (w 0x263c4764261911e 0x195c2b1856b1222 0x134459087c313a2 0x2d0a131c63708f6)) (q (w 0x9e62c485870ac6 0x223c318844b04c5 0x3ac32a82cb10ea 0x3d45344263914e) (w 0xa5e5f7845a852b 0x6c647d82630361 0x113429685a1099d 0xe8c4fd84630c4e))) (q (q (w 0xa662ea88c884c7 0x2ada15ac4db0a21 0x129c36542dd8352 0xb8601686d10ea2) (w 0x1172085c10b0de1 0x12c428d431d8962 0x292c22d431f89e2 0x26c572434b88c6)) (q (w 0x5040a2845d0882 0x2fbc278844d0a36 0xd2c1d783a90746 0xebc502434d82ce) (w 0xb1a1a6c34b069a 0x1f6c479437381d6 0x196c22343cd921a 0x153c02781c487eb))))) (q (q (q (q (w 0x186c34341c58aa2 0x1056359850887f7 0x298c1f4819f0881 0x14740b5844d0966) (w 0x149a20bc4b30a32 0x9c45b442585f6 0x1284171812688c3 0x12cc333844d0f4e)) (q (w 0x12cc28e86670d12 0x55403d4127882e 0x6340c7862c80f7 0x105e02782c685c7) (w 0x1a32233c4ed024d 0x240a18bc5a7062e 0xd2449244698c6e 0xe5439f81e089b7))) (q (q (w 0x740098b650fd6 0x18dc32b45098032 0x163e32a8c468b13 0xf122d3c1af12fd) (w 0xe5451445ad8032 0x6400e83f10bab 0x11022f1c4330f0a 0x13b42f18c390306)) (q (w 0x1b0425e89950a3a 0x193405345e382f6 0x119c5468c0a814f 0x178e360817b0bc6) (w 0x19a633d86030cfd 0x11e423e84970a05 0x19ee25c89fe892f 0x221a341c59911a1)))) (q (q (q (w 0x134a342c7d500e6 0x116a269c37d009e 0x1b2e5f7868d8976 0x11ea2e6c3070b99) (w 0x18643118659043e 0x1bc63158406843f 0x2a2252c4a507c9 0x114e229829f01de)) (q (w 0x1c9e1cb839908ed 0x1d3a3a5c4d1164d 0x7423a8c4870746 0xbf40e8477b85f6) (w 0x19e432e838483a3 0xdd217bc4ab05ee 0x1bac153465d85fa 0x2ed453180ab0c4e))) (q (q (w 0x19e433b84a30b2a 0x63c2aa46eb8746 0x211c32883bb0316 0x1e3e27c883a8f0b) (w 0x2a9a3c9c0271111 0x2c6a3dcc18f0316 0x112c17147d38b3e 0x6243e985d28faf)) (q (w 0x1db432885510406 0x6c008885d004e 0x1f8e0c5818f002e 0x1f8c3ebc6650fad) (w 0x2174013876d0ca2 0x1f8e00d80170022 0xccc3ab89571019 0xca41b98771066a))))))) (q (q (q (q (q (q (w 0x440c6801b1057 0x20be0c58651002e 0x124c24c85191095 0x19c42f585ed090e) (w 0x1d6c1718b1b0b8e 0x213c10481890ace 0x6c00b80110e9e 0xd5c34b45eb8ce6)) (q (w 0x21d6317865b0c6e 0x2a8c458c4b117dd 0xafc147883112d2 0x29a461a80cb0ee2) (w 0x5c008801b09e6 0x18f43b848c98896 0x212c27988c9186a 0x1d3c3d68735090e))) (q (q (w 0x232600d80170022 0x212c3b884f30e11 0x232432b84870c7a 0x112c2f588750eae) (w 0x19442a885b3105e 0x443a7818f0316 0x1f8c317801b002e 0x121442345eb909e)) (q (w 0x1d3c3a985eb0e13 0x17ae00d80170022 0xada3f1cab91465 0xbf41818831133e) (w 0x20be0c4818d05da 0x5c00887090e9d 0xff44d048c98036 0x19dc496893f09c2)))) (q (q (q (w 0x25643b8895d1466 0x30d423d87491282 0x10743d687a30f42 0x21d4593865709a2) (w 0x20f4317882f0cb6 0x44225846510a6 0x236e31b80170036 0x236c42e8bcf1461)) (q (w 0x44225818f0312 0x212a46dc0170036 0xabc224877103e6 0x30c05f878b003e) (w 0x19ac1f884070156 0x5c008801b0cb2 0x2de2489c62f0896 0x121c42584f3186a))) (q (q (w 0x1f5c42e882f1226 0x80c46d875712ae 0x6c00887530412 0x62c0c6882b002e) (w 0x5c008801b0ea6 0x13a64b684e89057 0x2324328882b0f71 0x5c008874f109e)) (q (w 0x1ee62f585590036 0x2574430833b10e9 0x112c12c847d09e6 0x156400884871096) (w 0x96623285470b66 0x11f407c8c390ba5 0x212c22587a70fae 0x96442e8203090e))))) (q (q (q (q (w 0x6c008874f0ea6 0x1ee42a380170a92 0x1d3c384884f0bd6 0x96600b80110036) (w 0x96442781891795 0xaac30786ea84b3 0x2ac061878b0a8f 0x2f4400b80110036)) (q (w 0x1eb43d186e71282 0x6242ac8657105e 0x217431782590c72 0x4400d8753004e) (w 0x12fc0994549802e 0x63c0c48a0a8bd7 0x62429745498a92 0x12143a746eb831e))) (q (q (w 0x4400d85490e13 0x3ac5d04549802e 0x1f5a3dcc44b0caa 0x282c42147d78c9a) (w 0x63c0c485590ac2 0x1a045818c1a9057 0x1964223885d1856 0x112c00b80110036)) (q (w 0x2b44e246818b2a 0x20f400f8c1b05f6 0x1dc414786e70c62 0x232600d80170022) (w 0x232461583f510b9 0x281c19a803b035e 0xb8c32688610ec6 0x1cd422585950d02)))) (q (q (q (w 0x1e8c4a087ad0dce 0x18c431c882b0cae 0x5c0088771051e 0x193417143f58036) (w 0x28cc33c87570cb2 0x1d74055845d0946 0x6c008844b105e 0x212a171c631002e)) (q (w 0x306c05587a7090e 0x1dc4171885d1856 0x44225874f0f72 0xf4a171c0170036) (w 0x99c32a837305f6 0x2fc42c83f5003e 0x2f742bc874d0a66 0xb8c5658a0b0746))) (q (q (w 0x1e8c3a486e71282 0x18c441586570f5a 0x63c0c58189031a 0x1db412c86390a6e) (w 0x5c008801b0ea6 0x12f425f832484b3 0x2a8c15b87511096 0x96441880c303fe)) (q (w 0x6240c681fd0896 0x4400d876d0412 0x2c4c32b418d802e 0xe1a104c5630c72) (w 0xcd410486571676 0x1c1a12cc1af0c72 0x16fc27442b78cca 0x6362a4818c85c7)))))) (q (q (q (q (q (w 0x282a192c4fb07e1 0xdce0c781890af2 0x144c2da875b078a 0x5c008801b0762) (w 0x1c8c29943d38a6e 0x11e427d832517de 0x62416a874d07a6 0x255c430844b031e)) (q (w 0x6c008818d1056 0x30bc00f4325802e 0x4400d80ab017e 0x2a6c3a643d3802e) (w 0x15262b18c4487eb 0xf4e1e98bdd1085 0x13741c381af1889 0xc921c3c18d068e))) (q (q (w 0x1ddc1c3880d12ba 0x1f5c43086570f42 0x1db42f1884b1056 0x5c008801b004e) (w 0xc963188647031a 0x195c3d686e707a5 0xa3c32384871056 0xe1e192885d0c62)) (q (w 0x1b9c318828f07a5 0xf241e243d38f5a 0x1a0627a8479002e 0x1a041e985490cad) (w 0x634008880d12ba 0x217431886470a6e 0xe1c4258465064a 0xb5439a83f487a7)))) (q (q (q (w 0x6c41586570f5a 0x191c0c680170022 0xf4c1a383f58c62 0x5c1e48a0287a7) (w 0xfc424986a48a93 0x15244218bbd0ba2 0x13cc28e85210802 0x634101817b0d76)) (q (w 0xe1c42542038c9a 0x6c1e987570406 0x80e29b80170022 0xe1e25884bb07e1) (w 0x12ec54543d38a3a 0xf4c27783f10a93 0x1b0c4d146818d76 0x2c5c1f8875b0976))) (q (q (w 0x4400d84d109e2 0x1c1e0c6817b002e 0x29ac1fb864109d5 0x1b0c42c85b5162e) (w 0x25044ac870707a6 0x251c32b87a30f42 0x20fc32d83f5101a 0x20ac0bd868110c2)) (q (w 0x120c242884b1086 0xc9442e8203108e 0x634429883d0c62 0xb343b843258c8e) (w 0x5c008801b064a 0xb444184325831a 0x211a192c18d064a 0x195a1fac2030906))))) (q (q (q (q (w 0x1a52275c6310c72 0x144c29f841b0c1a 0x25642df8639035e 0xc9427587a10eee) (w 0xb343b882d10f16 0x63416a874d0ac6 0x13ae00b801b0022 0x1db455783f51095)) (q (w 0x13ac3ab83b10772 0x1eb439a82c10196 0x6bc168878b051e 0x1dc416a874d0c72) (w 0x5c008818d059a 0x1d6a1dcc3250036 0xee42a185b706e6 0x18e419287a10eee))) (q (q (w 0xb543a68563035e 0x6c0c682cd0ee2 0x195c4218011002e 0xb543a685630c72) (w 0x634168878b0c62 0xc9600880170036 0x1e2c24282030ed9 0x634166877105a2)) (q (w 0xc9400d80170022 0x63c0c487be8407 0x6240fe852f0b62 0x2f2c42741fd831e) (w 0x210c192c1890406 0x12fc2314373890e 0xfd6200851c8773 0x14720fec55903f9)))) (q (q (q (w 0x16de27684eb8962 0x6322dfc4ed1405 0x194408d469585a2 0x15a44278843105a) (w 0x63c0c5855b0ace 0xcd45208bfa8237 0x7f2383c62f0cb6 0xe8c38441fd8bae)) (q (w 0x250433b85950a66 0x63c0c486570f46 0x18ec34a878b0c62 0x7f442e88610cb6) (w 0x5c00d8011004e 0x12145e588428e47 0x25e23a8c189109e 0x13443ec8b0917c2))) (q (q (w 0x1d442da8b1707ee 0x1e543f68177097e 0xc1c18482f512b2 0x195c39187a10f52) (w 0x20f4430865b03fa 0x18c41b9884b10a6 0x217431d86950f16 0x5c00d8011004e)) (q (w 0x1a0438441fd831a 0x1a061b9884b02f6 0x63400b801b0022 0x5ec1e941fd83fa) (w 0x13cc0c683d38d76 0x7f43b683731096 0x1c8e00b801b0022 0x1dc414783471505)))))))) (q (q (q (q (q (q (w 0x18c45348c350196 0x112c4c888190c6e 0x13443cd88188ea3 0x194422587511322) (w 0x4400b876d10c2 0x217416687710036 0x212c10185e3109e 0x46c34a878b06e6)) (q (w 0x4439181fd0eda 0x46e0c680170036 0x17520fec0e513b9 0x13cc39343738236) (w 0x1a5632887728bab 0x1c8e2ad85b510e9 0x194432687730eae 0x46c1cc839708ee))) (q (q (w 0x2aaa3a8c3730eaa 0x1dcc3e1862f0ab6 0x1d4e31a86511266 0x1d8c3cdcaa90f15) (w 0x1dc44cc87c90e6a 0x1d4c23e80cb01d6 0x1d4426884f30eae 0xe5c1ca83730eaa)) (q (w 0x11f21b9c11b0732 0x1d4608d8399072e 0x16d443a8c2b0ea9 0x19343b987570ab6) (w 0x23f44ae87510ca2 0xdcc46a815302b2 0x119408d83e707da 0x1dc419a875686e7)))) (q (q (q (w 0x20623dfc6550c9a 0xcd419d8771161a 0x46c1cc83970eae 0x12023ebc3730f7e) (w 0x54c40c895d09fe 0x175446a448188ca 0xdcc3df87d70902 0xe641f3839707da)) (q (w 0xbec3c543738236 0x12066158aa9003e 0xe5423e80fd08bd 0x193408d8399072e) (w 0xa3c17e8b6681fb 0x10e621c87f68bab 0x28a42b38b270ea9 0x1e5c3a684390e9e))) (q (q (w 0x1d041bc826b04ce 0x46c1cb83950d3a 0x1dc407e875706e6 0x32c07280eb0a06) (w 0x3f41cc839708fa 0xde6268811b07da 0x1f243a4848106ed 0x1dcc3aa8ba30873)) (q (w 0x13441bc86510ea6 0x3f43ab8373072a 0x2cdc15f43798236 0x1eb430787350903) (w 0x1d5421c850f159a 0xe542ad85b510ea 0xde408d8373072e 0x1dcc07e87570c6e))))) (q (q (q (q (w 0x1c9c32a86510ee2 0x11f21b9c11b06f2 0xdcc3df833b12ba 0xe641cb80fd0eae) (w 0x1dc21b9c4650236 0x1194075895d068e 0x195c318879a86f3 0x284416a874c8873)) (q (w 0x1dcc2ad84390f42 0x18d432a86510ee2 0xe641cb839508fa 0xf9c1f6837315e2) (w 0x11e426883790236 0xdce08d839706f2 0x174a1bcc8170ea9 0x153e2aa854f0496))) (q (q (w 0x2aa22afc55f1421 0x1dca3a9c11b072a 0x175c2ac855b0a9e 0x1a5408d83970736) (w 0x12022a7c68f0ab6 0x2e8c34b84d10c1e 0x1eb43d0873512b2 0x1dc43b985b50872)) (q (w 0xe5c1ca86550ca2 0x153c31b83730236 0x1dc407a87508903 0x16cc2ab81a7144a) (w 0x2e8c34d878b0ee6 0x140c39a89590ea6 0x10e451487ad0f42 0xe6c2688b270eaa)))) (q (q (q (w 0x1a3c1f68397072a 0xdcc2a784810c6e 0xe5c24084770236 0x1d5a1b9c11b0732) (w 0x151a07ec37301fa 0x2ac05f801f0612 0x2a4a00fc63313f6 0x250400f43738156)) (q (w 0x7dc3d687a30dce 0x3f45a483990c76 0xde408d83ed07ce 0x7e08d8399072a) (w 0x2d2400f848311a9 0xf9c1f68afd01fa 0xe54477401f8236 0x7c3a68afd072e))) (q (q (w 0x7e08d83ed07ce 0xe6400f8aa30f15 0x2d24242811b072a 0x46c1f683e701fa) (w 0x3f62768c08803f 0x271a1bcc17b12e5 0xfc4714439829e 0x15d4310866b0cda)) (q (w 0xfe35b8bdb0b8e 0xf72093c6b3024d 0x89c20181a50052 0x1f3a014c6870a5a) (w 0x1c5a0a3c1470b76 0x19da190cb910642 0xf7638c83850616 0xe6a240c0c108bd)))))) (q (q (q (q (q (w 0x11ec60480df1806 0x1db22a3c6270c36 0x21da06ec0dd01ce 0x1472073c9c31282) (w 0x25ec2a0454f897e 0x1c1438587770f52 0x19b60d782c28c37 0x1ba207fc03701fd)) (q (w 0x2dc308469584ce 0x18460b181070116 0x299a374c4fb08b1 0x2bda382c63305fa) (w 0x1972385c4bb0962 0x6743ab475184ce 0x12145c288f48ea7 0x240c31d81f71252))) (q (q (w 0x67422f887d0896 0x3fc25180e70f46 0x18c40c880370066 0xf7c2ac86568f2f) (w 0x263c03183bd1296 0x112c30b86ed0eae 0x1e6e5ee80330746 0x15ac29489d910f9)) (q (w 0x1efe47a855917d6 0x18d631a8b611295 0x18c44958c67112d 0x1a3457b47d78c5e) (w 0x1a3622584ed17de 0x15ac3df875310f9 0x30d426b475391ea 0x243c3eb868d0cae)))) (q (q (q (w 0x1a3453447bf890e 0x1944243890f01be 0x1d4e47a8beb0ea6 0x24ac62084c715ed) (w 0xe8c08b879b0c5e 0x23d23a9c7530f37 0x1d4e3a987bf0f36 0x26943ab8b4b115d)) (q (w 0x112c0c889650c2e 0x1b9c5ee80330156 0x243a3cdc7530f5a 0x1a3661a868d090e) (w 0x147425884bb0b59 0x270c3d187528f7f 0x259434688af134a 0x1e6c47a81910156))) (q (q (w 0x117c458845c8d1b 0x23d2346c68d0896 0x1a34487879b090e 0x237c2488bee8d1b) (w 0x12e0258b688ea7 0xa623cdc44b0639 0x12ec517429983f6 0x2ac15389648faf)) (q (w 0xb3c45747ed8322 0x24a413587e68fef 0x1d0c1bd87db17d2 0xb4c44b8a1f1386) (w 0x243c03b87f703d2 0x644242848311ea 0x9c49583030c5e 0x1e7a0f4c68d1206))))) (q (q (q (w 0x24a456b87f784ce 0x18c3ab480d90fa 0x20ae30b8b850fb6 0x120c487480d901a) (w 0x18bc181880d105f 0x318431d80271256 0x7a6346890303d2 0x2ca406c07318c1)) (q (w 0x12fc41740b382ba 0x3182429c903107b 0x240c429885d8e7a 0x7a440488538d1a) (w 0x69403f8b7483d3 0x2dc0618757005e 0x1c2c07f8a19020e 0x1f9c414890f101a))) (q (w 0x20240aa814b02b2 0x524346890310a6 0x180447a480d83d2 0x89403e8485080a) (w 0x3fc0f38a190c22 0x20a448780710e16 0x5540a581590fce 0x184642e82259012)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(3,8377635460247557398709697350615090),(4,1022658462838857901531946696754),(5,1805979735667294212),(9,14631403653),(10,68010157747890537482051728),(12,14631403655),(14,14631403667),(15,80273342496881),(17,10920940888539839766533),(19,2072663),(20,41875550220002216351079281962383638693),(22,67),(23,98967322140813),(31,77077913371531361771659426),(37,609136625549358428175966994583),(40,8523301086194899755143),(45,11806208975238309601309),(47,9408979015305954599074),(52,1139543211977179324),(61,35667148894162007829487633),(64,4442283510990026350577335271522436),(66,108203399286036679835312166),(71,74357461157846294518292615),(75,231980319633815932900298316118758548457986450704711684),(79,1040449725517078711),(80,1491011),(82,100067639189659),(83,1148541614467727558),(89,999920074226901139),(90,118209647952019),(94,126113435359428612),(98,14765236357),(99,1085487370991116421),(100,138554573168781),(103,9482765963555997745204),(104,1657456611449176144),(107,93696104843578564000686087),(110,963870935705747542),(115,126035128903311657187844132),(126,9076811514592211124359),(127,14765301893),(128,13208949690512576405571),(130,8560239617486827618436),(132,1153060609002799273),(133,1032478867289171909012273487901),(135,626473225859519980254772060317),(136,67103463518288104782012566),(138,114852565098911132782436397),(139,14765711561),(141,1335409),(142,119687567144360528807575596),(145,3837341632337058996253),(147,1148557008301703387),(148,851262250169065525),(150,756692158707171368),(152,6247269379963503064912011374772230),(161,139649319157824),(163,945897415875471082712038236208),(168,711654512695975969),(171,11806353092076256960529),(173,8191250673024489439367),(175,109964115378230),(180,13577884560991651110985),(191,1148557009375518910),(192,9408924951217557463185),(193,140754468610253),(194,118210789040263),(195,14429618309),(198,1573027),(203,1315075283132653572),(207,140754468872411),(209,7748506937589557275769059312255070),(210,810742502202318980),(216,7181353014),(219,10847144917140509089798),(224,1148545463831945391),(226,609138438975003871658447847592),(227,71946858883413538964472055771764768809),(228,1035923583082487942),(229,1035927981531652230),(232,4686035998006323879967),(233,139104395993257),(234,14093884489946423025695),(237,421969742839352174943318742096617521856516),(238,118780872779649556926545964),(239,111225344855152482161532945),(240,8892371098750475092164),(241,1108003719927357575),(244,1144005023517646880),(245,4103794474808353172282289425230900183874019369),(248,11437373174605322534943),(249,140202833797303),(250,14020097521897922011165),(251,1693422187287814185),(252,206716105719861),(254,123709488152735),(255,14765711541),(256,11806208965891655467037),(257,1335399),(259,17614360255194815450199064448174727207),(260,38387674881298825801556009),(261,15237542093418975084594),(262,102266259734690),(268,114362699792520),(269,8707908162161353302184),(270,9445872500153832145056),(271,14094442994028134785086),(272,9445818464106941382829),(274,628924623160980072872479825953),(277,8744747577974843482260),(278,9408852910117267865652),(284,11437512780695877312527),(285,115457101795695838296924199),(286,120960038019220),(288,128452426897000134244352014),(289,14094508189),(294,108210298305266000844955695),(296,631424986754742959874925396127),(298,209464884887656),(299,11363757363134139375652),(300,4361089485184569641051696134545449),(303,1139543210366369956),(304,114855037223830736656498795),(305,76171219011323438352793748),(312,837766848812695697),(314,869296994543485073),(316,4353954077783013793830),(318,14093884494344469831742),(323,126457260597415),(324,4868293345967529398097962876371080),(325,38387674885799675508809757),(329,419247152002633912475140212974032112369668),(330,1108007568553730207),(331,14765736146),(332,76775681921134051944931493),(333,14765162643),(334,9408979020803848028308),(337,837769598330101906),(339,1387141674136010772),(342,6247705149968904236928393518678020),(343,468407350286786580),(344,92368976379944),(345,14093884494344268242975),(346,106389051208812818512216095),(347,140204713058492),(349,1396149973036613654),(353,11437512780696078565398),(354,279808000370424893023302664236),(366,2150098843603716459575852614696964),(367,130870721258093759498174490),(368,2535563671855190644012429787316228),(369,172881887584468717800025651669693069017118),(370,14765596853),(371,7932955736241568268438),(372,1108009767241474203),(376,1085491218744918212),(379,517249969260299925194123394567616422330397),(383,1040445876622360712),(390,127008492937366),(392,77380587593326033643094178),(393,8892267485169968095374),(394,14765555869),(395,9445872508950931841197),(397,126457260343401),(398,123709756686484),(399,1013430326641557663),(400,8195039304452853096163089016373292),(401,1135012671898681500),(402,1646755),(403,287228385649131817761157406740),(421,1044956072983822504),(422,39881545949715038983725984192329408566),(423,311994441502403637526588129310),(424,869299742987010207),(425,1148524020670759074),(427,210564396515432),(430,860288145685758111),(435,14020097521899197530172),(436,421971238626495623837783361260723659489286),(437,1144019871287656606),(438,584376010969020972419532619944),(440,1153054010859307153),(441,13154099221),(444,1148541614937571521),(446,140203907670214),(448,8302034753246813479069),(449,77075773310498890396647488),(450,309519165997544756919495245870),(451,15101304995),(452,1157531217173840008),(454,596755107654527193536763691024),(455,34714098371530974360876913147404806476809793323014),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(464,109964048392256),(474,131951395651696),(476,123708212748436),(481,117661167575174),(482,126457260597382),(483,126458200121478),(486,9298244455434923278408),(489,1148541614937350307),(490,88517128732700),(494,37363872916020383205422857533858124810202204454941),(496,2576123542324171682469133957726216),(498,15053020595190753755202),(499,923326993851793540),(501,1157564208629153856),(502,986377388634980484),(503,8707881124070914588813),(504,14631403683),(506,9445746397715266904224),(507,933444573054567718107344601165),(508,166648580784930822),(509,9298271534214540787908),(515,14094540948),(522,77078356133924276428062935),(523,74356280566225577106915463),(524,140202431144134),(528,1157565308946088000),(530,314471832664470944517015724061),(532,11363433064927097757716),(538,139103322169492),(540,38388006850631808615440401),(547,14020088513050138124341),(548,37783433390982034291671069),(553,968374535534575763),(556,1108007568822427798),(560,139102583783488),(563,1153060607929049303),(564,139652338999382),(565,886400735498763035596999549011),(566,2531914614652310703109717544622806953771328973428498776068),(567,1022575349041176426090307477557),(572,122060220711062),(575,9445881521099398504638),(576,14094467205),(583,14094708658021262041135),(587,76775866352537745013063830),(590,999917325514866823),(594,1010196854899879905402200621122),(602,8302030240849214021684),(609,1139534415615393844),(614,14430052509),(617,140203907670151),(618,77379148612163800453095519),(619,17047142519),(620,14093884496543895789647),(621,115457101795695841719476255),(628,2150173131189928875084353894891550),(629,1153045214564933792),(640,1008928926910300318),(644,557138912068608917525509308518),(646,10920936392637465042952),(647,115466288296759797763022903),(649,108202919607636518030991401),(651,35667148894162008299274269),(655,77380144799411770892746909),(659,38387674885799676314124319),(674,35062685984358542472372253),(675,15235530967),(676,1153045213423935648),(677,132506990731460),(678,14430052445),(679,1153045214564450461),(681,71939646596776409286623366),(687,124826276857168573564903465),(705,1396163717401862163),(708,206716709797992),(710,76473118397796776538341508),(711,118211594469559),(712,140203907670055),(713,1153045213625229472),(717,1639371844329504812),(718,38387674885799675508817951),(722,314474553264218049226603929629),(723,292188911957505241304017575977),(724,1080990366486569012),(726,1035947774754488519),(728,1135039063399170220),(731,1153045214363574432),(735,74357424422003927749820550),(737,13503521126143398363182),(738,123709488013469),(740,74357830281905344559308966),(742,93091900318791571029205033),(743,139654084813030),(744,131957436235950),(745,139654084812974),(746,309520675531379683284700364822),(753,139103322169537),(756,13577312602188096577573),(757,8301881597870711406732),(761,314474553079777614144354091056),(762,609136020496080754006671147156),(765,9298240004618700030085),(767,77380661380308928101482672),(768,13960290473),(776,628940037112794644380780077089),(779,1646739),(781,10957897461721020809254),(786,1130507972356915350),(794,9371914378823125229687),(800,1720444884026613847),(814,11806479192865823432752),(815,14020088509751603191861),(816,126457260597391),(820,1711436585126035516),(822,93696104915636158239940630),(823,9076816018191502762162),(824,1144052860663316666),(829,140202430685341),(830,140204713058524),(832,77076142177812074378330199),(833,3434484921033274554085603151239220394750787590),(834,810723254305456144),(835,9298240004618700030148),(838,139652406485118),(840,1148522920622260386),(841,103670074928323276749135894),(842,89464680079549715785760804),(845,1720444884026638398),(846,15237582613718174720022),(853,1153061708313116862),(854,14093884498192089202719),(855,1139516821281816738),(869,123709689577677),(870,7261870196599025378302320429162534),(871,1769950938648330244),(872,1787965337157812228),(873,277331515939624790701357154348),(874,1751958533056086060),(875,1823994134176776196),(876,3318039),(877,1842008532686258180),(878,9224412492627606724791),(879,1769972931565568044),(880,126035128903311657187844116),(881,1139543212044132548),(882,8302039248048467902494),(883,3547445),(884,1108005919286091926),(885,15839592611),(886,1144032512986611838),(887,3481873),(888,13758783636),(889,93696437024583479422476329),(890,3318037),(892,4295393320),(893,1747420847360221188),(894,3252517),(897,252559716987521837668862312452),(898,37781330218939061262123040),(899,63478344906699133715551532805798723639),(900,900800198816596055),(902,3547433),(903,14352044320389790793794),(904,14499618272979467206722),(905,1783483730447679532),(906,14794766178158820032578),(907,1819512527466643500),(908,1842030525603495980),(909,14942340130748496445506),(913,572025879736934462),(914,17614360195764928077432756408097587204),(915,74357129229031411410845828),(916,9408924972108614082722),(917,1396163716931960851),(919,3137847),(920,14362787959),(921,16846127252),(922,3547447),(923,14362935393),(924,126035018231867610875183154),(925,38388006895667805359087654),(926,14765596829),(927,65894390187793823386845316),(932,3547457),(933,1004372544281444414),(934,756685010740740136),(935,900800198816596040),(936,96718677764131257546350633),(937,69823620512007647113953412),(938,1134987379439861884),(939,1143994578694602878),(941,1080944183911415920),(942,1387141674270367764),(943,8301791526421677801502),(944,15101214877),(945,11437553318590417379350),(949,77380587633858430155210914),(950,963850593599782998),(951,3514721),(952,819735405523927094),(953,1035908187637710950),(954,1008886589873487968),(955,3383655),(956,1013429776953188487),(957,4685909879623765975069),(958,3481959),(959,122060220457095),(961,122060220211335),(962,1044962120633180246),(964,9408979012004332454045),(965,810728206269186100),(966,119860459126838),(967,9408843898519966613556),(968,2576175539736601708340871393149008),(969,139102583685172),(970,3481969),(971,628941548122351094892046286901),(972,138553096503420),(973,123709756727444),(974,114855184725738376880095292),(975,35667591791666760671166496),(978,1148541614467727510),(979,139103322128532),(983,1040455223679312073),(984,1085494518890438791),(986,14765162629),(987,1134992872366907445),(988,1035946125218472070),(990,3137845),(991,77379738971042148947386528),(995,13577375657532561612848),(997,88512699531280),(998,11437661439067005837365),(999,1720444885033402462),(1000,419247152002633912475140212974033521770502),(1001,139104396042404),(1003,1153054010859167904),(1004,2576128491667288936085707345477676),(1005,132506252288136),(1009,940888837274727844113514463297),(1010,122406174444905658178387972),(1013,126458468597862),(1014,11364338354430145445948),(1019,292188912289551139880019763232),(1020,1085491218744410245),(1025,8523332621290513662121),(1029,1157565304919687264),(1030,1144006675402833985),(1035,139103322128580),(1036,711649014467035166),(1041,1085491218744901801),(1045,1144046811604394110),(1047,139653010145367),(1049,314470321470415540720478142508),(1050,262470492037476332793191841836),(1051,945882908765622199109221318703),(1053,119860459110452),(1054,1144035811924099159),(1055,4686035992508094652447),(1056,720658413684662405),(1058,1720444882952634419),(1060,1139537163991171100),(1062,117653515976744),(1064,1724914395572043808),(1066,119860459012136),(1067,130857387614409),(1069,1144037465621504158),(1071,9371954918370623864980),(1077,9445818464106941522125),(1082,572025879535616062),(1090,3568538478916091037698768639644746277009375238),(1096,14905446628856040955950),(1101,1148557009039925468),(1102,126457259802711),(1108,6198808639032118452264),(1113,11437553330685045284895),(1119,1085491218744918185),(1126,35667591791666760805482528),(1128,51177630760659505729110241412768743430),(1129,140204713017569),(1130,123159933714528),(1131,1085491216597000332),(1132,92368977051688),(1134,1153061707239112815),(1135,8523395679379461947524),(1136,8486403092793753395252),(1138,77380661380311127124476073),(1150,119860458913820),(1156,9445872504003532390573),(1166,6641507992001781465140),(1168,8191075032088662097983),(1170,115457101795695841719599151),(1174,11806208974138932191261),(1175,123159665180736),(1176,123159665098806),(1177,14093884498194169839678),(1178,14093884498192558907423),(1179,9408852908468268966048),(1180,108313439240333),(1181,7261870196598804012851693875413014),(1182,3383607),(1183,14093884498192760234015),(1184,3416445),(1185,93091568245876895357747245),(1186,14093884498193834369086),(1188,1153060609606951132),(1189,17047535735),(1190,544759509646406076895413289100),(1191,11437512784544503603222),(1192,11437373172956055117855),(1193,1153061709319864540),(1194,1148539965200285846),(1195,17114521759),(1196,3383679),(1197,314474553190408551085539557407),(1199,981885336094474395),(1200,1067452076055724084),(1201,1153060609405583580),(1203,1148557007965921468),(1204,14765670581),(1205,37783433354935644281241632),(1207,106113677393950),(1210,1148541614803132575),(1211,6641503475754548494366),(1216,1035951070872674400),(1217,1062973770363863209),(1218,4295409704),(1219,12952453160),(1220,115759001155155279460712518),(1221,74357498236005668642955430),(1222,14765555859),(1224,1108009217821393055),(1225,123709152665801),(1227,999917328266420359),(1228,14093884498192558989367),(1229,3137857),(1230,2629943),(1231,9999646748),(1232,262472305979671133941301526556),(1233,9445818456959310438560),(1234,1387138925356941332),(1235,67103315989372610286764164),(1236,1153060609002799292),(1238,933445177517486532621052477519),(1239,7933005284632488460420),(1241,8191223667919399600270),(1242,3088693),(1243,14765711508),(1244,127008023060630),(1245,716158662482231432),(1246,16979828883),(1247,3624304680),(1248,1044947826982305928),(1249,3416373),(1250,589388334651804284785403324724320158236678),(1252,287221736372624968617094840352),(1253,810736450055700532),(1254,963858837386477632),(1255,628947897750361596845895303334),(1256,3449209),(1257,3088705),(1258,15034024023),(1259,292188912289551139880153907217),(1260,8560329705974398263431),(1261,1013396237888684168),(1263,11806425149670160670752),(1264,1108007568822427783),(1265,9445872500154973159629),(1266,1153045213624926301),(1267,1040449725517054102),(1268,292173496529775496914805170198),(1269,15385147558008279416877),(1270,118207634505758),(1271,38385793119740276106379296),(1272,8560307174228674920581),(1273,3121461),(1274,14765596805),(1275,114852565098911131708596253),(1276,112713432014996),(1277,14094508180),(1278,886403456061535570322036416582),(1283,11437553318590417354790),(1284,314474553190408538990576066592),(1286,16980263117),(1287,2271904730338006202848682145497134),(1288,1022576860013929463193736241193),(1289,9445881522749001547998),(1290,38387896201690914952200230),(1291,132504910110884),(1293,15385147574505182036028),(1294,33853944816841031409844268),(1295,11363716799950899028004),(1296,127558517031021),(1297,1139538264241840329),(1298,11437512784544503603238),(1299,11437553318590417379366),(1300,139103322169540),(1301,9445818456958035108000),(1302,1711437685778645084),(1303,9445818456959310471328),(1305,14020097521899197399100),(1306,11437373174605322559519),(1307,139103322169477),(1308,127008023060627),(1309,287221736446443471758726266900),(1310,1148555905367113890),(1311,111225344864159681416273961),(1313,1148544912062750855),(1314,115457101755155197461012511),(1315,9076870068535266394247),(1318,8560226109437798326417),(1319,117661167575183),(1320,633902378470293669816944828578),(1321,11806488200064071442464),(1322,14093623317),(1323,127558516768901),(1324,8855148793948214386743),(1325,8707908162161353261224),(1326,1108003719926767639),(1327,314472437570278272528101597222),(1328,8855473082259450224692),(1329,14765670601),(1330,93696104744499372399837215),(1331,287221736446443471758726299680),(1332,135254830145686),(1333,14020088513050473570349),(1334,9298023808193998979227),(1335,7084252354570109820981),(1336,14430011540),(1337,14093884498192089227295),(1338,9445818464106941358256),(1339,14093884496544566927454),(1340,419247152002633912475140212972383449022470),(1341,1153045213624926303),(1342,589388335463103144206827516688267554750470),(1343,1004424226630172724),(1344,118210789040275),(1346,1148553160010948758),(1347,14093884498192089145375),(1348,108203399286036679835312198),(1352,9445746393866908729503),(1354,38388006990271438369030204),(1355,1153060609606820028),(1356,126457259827241),(1357,11437445230550093045801),(1358,1153060609606951100),(1359,1013431976714641553),(1360,9076843046387410083975),(1361,14094467253),(1362,851279296895164548),(1364,14430011573),(1366,1013430327111630998),(1368,1085494518219325606),(1369,226507315118184),(1370,936859236566106217),(1372,810733703222796349),(1373,131954818482281),(1374,115458654150789),(1375,14093884498194169970750),(1376,9297978754048064987190),(1377,9298194926832661831741),(1378,11806425149670295044137),(1379,1153060609606951137),(1380,131954817966121),(1383,1720444884831944766),(1384,8892375602350102446216),(1385,7379517371482253041727),(1386,633902378027486212865582768290),(1388,131952670482535),(1389,1080962877890568244),(1390,1080990365681262694),(1391,7932901679850289528979),(1392,9445881521099197178046),(1395,131956832010345),(1396,14698111124),(1397,671093523109830709),(1398,14020088509751603486811),(1399,9335097462868783210665),(1400,119860459208768),(1401,37388391492415612455351320516559511687),(1403,139652608131198),(1404,77077913200374231879385247),(1405,886403455877045606638934573126),(1406,119860459274312),(1407,1657386792460812368),(1408,1711506404651393084),(1410,1711436585663029340),(1411,14020088509750529458235),(1412,14093884496544902029359),(1413,4462669914206844764081977826623621),(1415,127008492937417),(1416,2150158270771006118243477641109550),(1417,933445176853336168330711982121),(1418,93696104699460627078701094),(1419,14093884498193834369118),(1420,14020088509750529499195),(1421,132506990731428),(1422,108203214755541699262603271),(1424,1720444884563615838),(1425,13577312605488510795849),(1426,9445881516150925017278),(1427,572025879132880958),(1428,9408924972110828986569),(1429,120960709066900),(1430,127558852616361),(1431,11806488233050628382752),(1432,108312969494662),(1434,8892393620046341374120),(1436,74356870862035935812698271),(1437,118207567093831),(1438,118203875909655),(1440,9298167939327006572692),(1443,11806488200064943783967),(1444,119861130395734),(1446,936861435925414024),(1448,1080973873946370102),(1450,262474118076930293647676858374),(1451,122060219670551),(1452,8892371093253386739848),(1453,905316444572663956),(1454,14093884496544365264951),(1455,8228216240753963761694),(1456,9076838533990616055943),(1457,108202698242201285109932073),(1458,131956026736752),(1459,292173496603584993957834391574),(1461,77380661420849021933371614),(1462,8043730787819798544518),(1463,93699942342885263777652774),(1464,9408920465212465315952),(1465,14093884498194169970782),(1467,1153061709319905485),(1469,11437445232199360462895),(1470,93696104915636158038458375),(1472,67101286662872519467466886),(1473,8043730787818724704388),(1474,132506252288133),(1475,1139548160853287132),(1479,228706338373736),(1480,14905541226988472623148),(1481,9445818460806795862192),(1482,127558516547717),(1483,1108007568553951415),(1484,63477898215840277688793395428265082942),(1485,11806208975238779346961),(1486,7342560826347343609896),(1487,7785431311700773118084),(1488,74357424376962982666748038),(1489,14093884491596093440062),(1490,945862358539344282457517572136),(1492,135805256892580),(1493,139103053348904),(1494,77380144655278989490118816),(1495,109963243085876),(1496,14093884498192559169598),(1497,135254360244374),(1498,14765596820),(1499,14765711556),(1500,1153060608667295932),(1501,115457101795695841719623727),(1502,9445818456959444656288),(1504,3088695),(1505,1126035162276708530),(1506,14765670533),(1507,124257968619625),(1508,1013428127148531847),(1509,15503794340),(1510,8117472705028484677780),(1513,711647912471830561),(1514,16980353052),(1515,127558852354181),(1516,9076622340864584368191),(1517,9445881521099398504670),(1518,14430052500),(1519,990907378822610996),(1520,1013431976714305617),(1521,130306893562061),(1522,262463237855265752723526688774),(1523,11363716799951167463444),(1524,1044958822098149512),(1525,1144040762612105321),(1526,1035937877538447412),(1527,1786053),(1528,60755606805113519463383188),(1529,14765736084),(1532,139103053447220),(1533,11806488200064943972400),(1534,109963377303606),(1535,11806208975237504303121),(1536,11806353092076257116189),(1537,1720453),(1539,123708817047700),(1540,1108007568553951367),(1542,11806353092075787255839),(1543,16980385940),(1544,123155302629472),(1550,11363757332347545362452),(1551,940927524376686025993053708338),(1553,93091568047714663261249556),(1554,139102650998985),(1556,16980263069),(1557,16980304029),(1560,8560329692229227577479),(1561,138003609215111),(1562,14899929271),(1564,139104395993248),(1565,716158662347915399),(1566,1040442028130336904),(1568,16980336836),(1573,7084369465202650300469),(1574,309520677413136735485586300957),(1575,123158255108150),(1580,139103255109728),(1582,77380661420846272550281435),(1583,8892344050210917433480),(1586,1148541614803255489),(1587,139103322169525),(1588,170981977915496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2534192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4be0978a6d0265 0x2034112883d0c21 0x4ce346890303d2 0x20bc48141438286) (w 0xb4444b41e98d1a 0x23d2112c133118a 0x7dc49484851056 0x1846013892b0c76)) (q (w 0x287c18485eb1011 0x22bc30887ad0dce 0x6440d28223059a 0x21f4013892b0c5e) (w 0xbe152802f02f6 0x12fc40483090f2d 0x9c495802f01fe 0x26d4308402f9206))) (q (q (w 0x2fc40483090fda 0x21f40f48225005e 0x24ac09988c50286 0xbe3468903004e) (w 0x3fe181815506f5 0x2fba099c4ed08b1 0xeec0f0414389f6 0x7a61d2848083c3)) (q (w 0x1172111c0bf1011 0x30a449542258972 0x120617e82fb1012 0x146a1dcc0bf0771) (w 0x2741cb45eb897e 0xbfc1e340338066 0x1a5a17fc00d00da 0x25641708999083a)))) (q (q (q (w 0x1d0401280ad0076 0x1c1451d8b67095a 0xa3c4f78a0906ee 0x18cc19a86430cb6) (w 0x53c5ff42e18606 0x17fe35b85fe8c23 0x1cfa346c4d1134d 0x100441d47058026)) (q (w 0x267c22e470b8922 0x1e5e25184ab0e7f 0x20ea3f3c3a9180d 0x203625d87ed8962) (w 0x10cc41d482b8a3a 0x10e61328438905f 0x20f607480df0f15 0x29a427d870508f9))) (q (q (w 0x214e07a844b184a 0x1c9a34ec69d0e81 0x3b646f80f301da 0x20f4079c0c1030d) (w 0x130c517883a830f 0x10c441d485d88ce 0x147c25a851c90c3 0x147e27a8161096b)) (q (w 0x147429184ed10c1 0x20bc13487d490ef 0x147420f84b10bce 0x298458b84d10a42) (w 0x1e543d089591126 0x18fc2b186570f52 0x1e4c44a862f111a 0x10dc5d7426988ca))))) (q (q (q (q (w 0x225453d87ce8bcf 0x17dc2d984650f26 0x18fc32b87a112b2 0x11943c988950c5e) (w 0x28b23e7c8630ac6 0x179c3e7859513ca 0x1e8c4a0817b04d2 0x18fc43185630cae)) (q (w 0x1e4c44a862f111a 0xdbc37c426988ca 0x9a4417c1cd0f9f 0x1ce416d820684d3) (w 0x14b4292853d0a7e 0x1f1a103c5950b32 0xf241d1820703d6 0x2ebc317865b0c7e))) (q (q (w 0x138c23587110eb2 0x25643ca8641162e 0x1e843d483f70eee 0x218c0fb88750f46) (w 0x224c53085a9105e 0x196c31782690d86 0x220c2328793112a 0x141c446863f111e)) (q (w 0xe14257867483d7 0x1da41a4834107ba 0x196c1f2871509d2 0x9a632a8294840f) (w 0x106c408851310fe 0x7f214ac4d109ce 0x9a443f85130762 0xa5410384e11022)))) (q (q (q (w 0x2224283888f1106 0x21d432d862f07ee 0x1ddc3d189410ac6 0x1e844ac8b1709a2) (w 0x7ac31f886303ee 0x81e4498a61111a 0x222410385e31129 0x1f5c3f6420783d6)) (q (w 0x1b0c0bd829590ee 0x7ac444820705b7 0x81e1e0818483d7 0x106e24884bb1075) (w 0xba4316849f0ce1 0x15e42168b9285d3 0x75c0c88a1688d7 0x29d2235c46b04a6))) (q (q (w 0xe8c5d7449f8ada 0x1fb41a546719112 0x222c4e587d70ce2 0xa041b788890906) (w 0x30242d08a7e8ce3 0x6943c58ba90a6a 0x117c1a580c1016e 0x272c14a46758896)) (q (w 0x221c24382959116 0x19c41b786750746 0x167213fc27f0502 0x1334443459d829e) (w 0x147c338c88b090e 0x222c1d183b88a3f 0x1c562428483110e 0x1674408851f1112)))))) (q (q (q (q (q (w 0x1eb43a480ff0fe2 0x147e31786370cae 0x1e7c3a186091435 0x1fc455c815501fe) (w 0x5cc25a47398c5e 0x1c54444867109e6 0x14a42ca821a896b 0x18e44a0888d0cee)) (q (w 0x3fc3cf87430c12 0x12d43f88ab902aa 0x94c0e6851f112e 0x86e13f88810c5e) (w 0x223444484f3007d 0x12ac31c863b1116 0x18bc41887390f3e 0xfe3f881551572))) (q (q (w 0xfc28fc51f112d 0x147a01fc88104a6 0x86c431803f096a 0xfe13f888104a6) (w 0x18b210dc6cb1075 0x26404e847b0932 0x1d4c051862c8133 0x26422e845f0926)) (q (w 0x26629486510896 0x2765f785a10a95 0x2f5c3c580991076 0x14a4431889313b2) (w 0x221c5f6856b0ace 0xf62051c5591062 0x9fe58783bb0e16 0x1bc032891d08f1)))) (q (q (q (w 0x1961ec83df0e16 0x185c25ac0c107d9 0xef4418842d1076 0xe8c5ee811700ca) (w 0x16a42b188630c02 0xe8c08b827f111a 0x86a032c5590146 0x2f1448e40a389da)) (q (w 0x12c409980fd08ba 0x9fe328844b0436 0xa8a28fc00f0131 0x61431685d3040a) (w 0xf0424c878f0aae 0x194422581e31812 0x300c3c5420587d2 0x112c418851f040a))) (q (q (w 0x20f423e42058a52 0xa8e328878b0782 0x15bc24cc487110d 0x2fbc22d840d0a5a) (w 0x14a422582051076 0x117a102c27f1116 0x2dc04c827f97de 0x2f5c3c580998896)) (q (w 0x15b4294883113b2 0x2d841f64557840a 0xebc5f7883d0132 0x266328844b1062) (w 0x15b42a585a30ce9 0x26610285570132 0x267c16d83031101 0x128c3cb845d1116))))) (q (q (q (q (w 0x16542258677145a 0x175c4b0865b0c5e 0x223431c806504aa 0x175c4b0862f0132) (w 0xb6e3c78954840b 0x10f42abc4871115 0x186c0ec80590faa 0x296c0d781910532)) (q (w 0x151c1d8887f0a5e 0x18e40328479186a 0x8144318099111a 0xebc41e82db112e) (w 0xe8c443844b0752 0x13b424c888a83b3 0x7665f783a303b2 0x81620c89e10789))) (q (q (w 0x1f5214cc2551459 0x7b414185f1007e 0xfe2eb89610a56 0x2e6a295c1d30aad) (w 0x317c4cf87d50606 0x79c2fc86c70f36 0x21d42d980610092 0x225459384d108f2)) (q (w 0x14bc4d38065112e 0x13443d685470e92 0x22543178b270cae 0x1be44df83350a56) (w 0x18e4032883105aa 0xe8c4438099111a 0x20f416d8897039a 0x76422583a9075e)))) (q (q (q (w 0x13b42ab41e797de 0x1dfc030803e8be3 0x2fbc0f385f1134e 0xe8c44380651062) (w 0xfe0ec83af107a 0x76644385671125 0xf0a0f3c655172d 0x1fb21bec37d09a6)) (q (w 0x14a434344d38802 0x133a2f8c5590746 0x17e62838401099a 0x186e3178ab90a89) (w 0xf3c22f80b70969 0x17e42258831077a 0x7a441e44b597f2 0x221c22584b508f2))) (q (q (w 0x1c2c24184871112 0x12d4269888a896b 0x134e5108a2c896b 0x1cfa2fcc33516b9) (w 0x14f430686790606 0x25043bb8b19058a 0x18bc32b87a30f42 0x166424588830c72)) (q (w 0x298c443855d0b2e 0x21d2162c44d096a 0x106444b85b51722 0x23841d988890e36) (w 0x221c2ae82c50762 0x220c2cc859714c6 0x113424584b5111e 0x1341e242c58a6e))))))) (q (q (q (q (q (q (w 0x1214444841905b6 0x1e4444b8537089a 0x156c162841f0c5e 0x12d453183e9110e) (w 0x12d453142c5889a 0xca41a6881085b7 0x277c2c083750296 0xae44df82cf04ce)) (q (w 0xd3618185d71062 0x2044070848512ed 0xd3443f892d0e0e 0x267c05b830307da) (w 0x113425a883108ba 0x25043d68749110e 0x195c3d089590f46 0x113416d83af0c5e))) (q (q (w 0x116c29b855b0c72 0x1fc216dc44d096a 0x222c21f84ab0e7a 0xfa425a82c505b6) (w 0x25645cc42c58bae 0x262216dc5b50eee 0x1e8432b850f0c0a 0x21fc1d8833505b6)) (q (w 0x16d441e81e708f2 0x11342768415112e 0x18e42ad85370bae 0x45c21f434d8f26) (w 0xfa425a8bc5069a 0xd363c985d7089a 0x2222162c2c5112a 0x18dc54a43b3975e)))) (q (q (q (w 0x1fdc4df44158c5e 0x223404f887e887f 0xbda04fc6390c7a 0x19a440885e1056a) (w 0x96c4a0876f12ae 0x1e7c3d187ab112e 0x112c04f8657082a 0x120c2438889110e)) (q (w 0x18bc44184ab02b2 0x6bc52f409f8606 0xad625a811684b7 0x1a6432c84c3170d) (w 0xbde44a8637068e 0x1fc42ac82530515 0x12d426285f70bfa 0x1a6c32c85b3170e))) (q (q (w 0xb34440833b159e 0x22542cf82f710fe 0xbde58e8b7c8517 0x45a245c4fb1075) (w 0x2942262c79317f2 0x14f22aec6b50c9a 0x92c2aa45818762 0x19441dd85290ade)) (q (w 0xf6a125c5cf0ba6 0x2cc41ef45cf80c6 0x17860368b9e8ba7 0x14622fbc0b70f15) (w 0x130c279812710c2 0x1f2261c6b10f26 0xf044f342298452 0x17f60328b268a33))))) (q (q (q (q (w 0xef403182b50431 0x1943a54219910e 0x225215ac4c5112a 0xf6a2fec4c50bfa) (w 0xe9425a84b10e0a 0x1c12316c83113ea 0x20f405b84790f36 0x264c418862d0f16)) (q (w 0x112c2fe84dd1116 0x222a2fec347056a 0x137444083d703d6 0x20f412d825908f2) (w 0x17f403b806d10c6 0x18bc15a8b0f111a 0x18dc03284c5112a 0x30455e41eb868e))) (q (q (w 0x11ec32883c484b3 0x2af212dc44b08f2 0x112c12d883d01f6 0x86a051c44b0146) (w 0x28c0748045155a 0xac53840a38896 0x1262015c83d01f6 0x185c3c540fb898a)) (q (w 0x221c10c806d056b 0x12ec38243d7890e 0x21fc4db879b1502 0x225c3c581eb016e) (w 0x28c3d2806300da 0x112c41883d71116 0x1e2c04d845e83d7 0x1cc03683d11702)))) (q (q (q (w 0x7f427a816700c6 0x7ac408844b0146 0x28c1eb888a8147 0x186c3f8402b8056) (w 0x1e2c24382188147 0x117c0f5c0c1016e 0x13e43d2888b17de 0x8660c3844b12aa)) (q (w 0x18bc07dc0fb1129 0x116c5f784ed1116 0x112c317889517f2 0x218c2bd803e87a3) (w 0x150429e81af14c2 0x2234302863700ca 0x2e1c2ab403f8132 0x18bc44a84c5110e))) (q (q (w 0xd1c4d9881087af 0x143c34b88810652 0x1f141eb889314c2 0xfc3bb877d0f42) (w 0x11e443f83b10092 0x1e2c33383d1186a 0x117422d80b717de 0x61c2258bf9178a)) (q (w 0x180c10c88970c6e 0x264446862f112a 0x256449980fa807f 0x18dc43f83470f42) (w 0xa2a1e8c219112e 0x22541e8888b019e 0x18dc3d089591266 0x225c1a385d7007e)))))) (q (q (q (q (q (w 0x41a145c87f0432 0x2664440816503d6 0x13d44458a0d112a 0x134414588110916) (w 0x21fc0c3802b0896 0xfc32b87a112b2 0x19410c88970c6e 0xaf4024892083d7)) (q (w 0x30405b86130f16 0x5940d781070a82 0xf461d888810df2 0xdd40aa82530719) (w 0x1124181888b119a 0xe3632b87ad0e92 0xe343f8899f1875 0x59c267438d8092))) (q (q (w 0x101c22e8ae9021a 0x187c05b80a9020e 0x57455c8a0887af 0x2f1408384a30292) (w 0xe341eb878b0182 0xcd431b86730cb6 0x13142958886871b 0x824431838d112a)) (q (w 0x1cd443f802b07a2 0x195c3d087770f5a 0x86444b8637007e 0x223423c83b100ca) (w 0x112c0f5847b0ca2 0x33c5634209830e 0xa521c6c88b0bae 0xa5644588810d86)))) (q (q (q (w 0x2a5a1e8c0bf13b5 0x151444a82ed019e 0xa541e887f10146 0x204414584dd1116) (w 0x7ac23d86190412 0xac225887f0cae 0x225c31b8065030e 0x33e2eb803f0432)) (q (w 0x20ec33384990719 0x7ae22584c5141a 0x1344032833b164d 0xa2e16688808413) (w 0x26ea104c209112d 0x105214ac7f1133e 0x204414a83030956 0xa2c032802b0412))) (q (q (w 0x30d40c381eb112a 0x82610c8897019e 0x1fc455c814b0a4d 0x222c4c883d11022) (w 0x7ac44a828b0412 0xac22580cf0caa 0x86444b8065030e 0x52c21f40cf807e)) (q (w 0xf443f880a31572 0x18dc03281870056 0x225c0678893007e 0x137459341eb8432) (w 0x19419d81eb1116 0x20aa0f5c219112e 0x27c44584f502ce 0x1b140f58811052a))))) (q (q (q (q (w 0x1940c3802b06de 0x19cc06788930432 0x284459d85128057 0x2644468a61013f) (w 0x33c44981870df2 0x195c3d0877710fe 0x18dc01f802b0516 0xae0328219112e)) (q (w 0x221c44085e30aad 0x7ae0158895098a 0x16b207dc02b01f5 0x146c44683ff069a) (w 0x264427a81670ca2 0x12f4262844b03fa 0x2cec52242099452 0xcec559895905b6))) (q (q (w 0x8241518811111a 0x222c51b87a7016e 0xac44a81eb01f6 0x18dc01f80cf1126) (w 0x61c2258219112e 0x1b0c3eb402b80ca 0x1963178366807f 0x2caa067c66b16d5)) (q (w 0x1ae459240fb875e 0x7ae3588b76830f 0x1aa43b5824f1425 0x5d428d42098cca) (w 0x28e41dd85d282eb 0x183417b86828433 0x25043bb86790cfe 0x1e8405687350dce)))) (q (q (q (w 0x195c15787ad0f46 0xa3c31e862f0ab6 0x183c2e6424f8612 0x1eb43738633022a) (w 0x104a08ac7a31282 0x18ec23442a387de 0xd9e22a866e869b 0x216200fc01f0eb5)) (q (w 0x131c345438d8236 0x23e329808e87af 0xfbe3f0814f103d 0x23ca1ffcbef0a59) (w 0x10141514413890a 0x101620784110816 0x1b7c1c8839308dd 0x8542e187870e22))) (q (q (w 0x123411a85dd07fa 0x28cc2238b01083a 0x2b3c34b83750cae 0x25643a187a30f76) (w 0x18dc39089c30dce 0xbf432d862f0ce6 0x10742468a0e8723 0x2b3c34b82350bb6)) (q (w 0x1eb43a4863706ea 0x19cc58087a112b2 0x28cc32d844707fa 0x1e8c4a0862f05fa) (w 0x2dc08980a8846b 0xe741ca8855089e 0x12ec42a4113874a 0x120c43843938962)))))))) (q (q (q (q (q (q (q (w 0x44a205c4630726 0x102c1d28395053e 0x30f2089c8d9101e 0x44c1df80630746) (w 0xdbc0c689b910de 0x102e13280fe8227 0xf7a207c167063d 0xe5c1ca801f0ae6)) (q (w 0xe7421683e28823 0x27c40ae8262887f 0x694060806d0ff2 0x14b420682270d0e) (w 0x15bc5e583a30696 0x38c33981cd0a52 0xb3c08942638596 0x44e071813504c6))) (q (q (w 0xd1c32b8bc10575 0xf4a131c63d0c5e 0x210c243884b09e6 0x63c101884f1652) (w 0x211a08dc11b10b2 0x4400b811b0d02 0x28f208dc3530036 0x63e2ff8bdb048a)) (q (w 0xb02122c64d1509 0x22220dbc2bf036e 0x85433b4353890a 0x285210ac30106ea) (w 0x2b72180c28f068e 0x12f462c437595b2 0x37607580dc87a7 0x49a134c4f504d1)))) (q (q (q (w 0x624019412789de 0x11562be8b2c8067 0x3f222fc6330cbd 0x195459c40fd88a2) (w 0xc4635f831088a3 0x173206bc64901ad 0x194407644698c66 0x11be31a834c81db)) (q (w 0x9e222ac45515dd 0xfc428442798c72 0x39e31980e687e3 0x2bca16dc63f05b5) (w 0x191c17b40f181e2 0xd601a8b0a85ef 0x25a245c6370e0d 0x190c23640978c8a))) (q (q (w 0x234123808688db 0x158445240878122 0x156c48b408d913e 0x324115812e8123) (w 0x4be49c812e8193 0x2ef2048c091124d 0x982115c6c302f6 0x19ac62e42478b0a)) (q (w 0x12444d142618d6e 0x2bf224cc17b0456 0x2002284c7eb0ac2 0x7a287c7fb0ac2) (w 0xb2c443452b8026 0xb2c431453d913e 0x14f629e856b10ca 0xc1c0328217143d))))) (q (q (q (q (w 0x25043d686e70c5e 0x12bc51645418f46 0x196c317838507ba 0xf76387876707ca) (w 0x28b4032830b1341 0x1ebc1cf83f08617 0x7862eb853703c2 0x12be31c85630f3d)) (q (w 0xe5c1cc858f0ee1 0x1945dd83848aaf 0x18ec32d84e309be 0x1e844ac87a31282) (w 0x170e34e8b468b1f 0x1dd22e6cb1503ad 0x262a2e9c0df01d2 0x176e32885290ade))) (q (q (w 0x177632684f31811 0x17f625884bb15f9 0xa6a2ffc6bd1771 0x5545ff40b98172) (w 0x13d41fa8a908537 0x30ac01388f887eb 0xb9e07b82e68c0b 0x42426384b70a11)) (q (w 0x1426573831b0d7e 0x1e842c78959162d 0x18bc2f98657065e 0x17ce013887a8b1f) (w 0x150e11b823f0a85 0x1482275c4f109d5 0x28ea316c51d0802 0x189c2974635851e)))) (q (q (q (w 0x164e2c98ad08c8b 0x1e8439a87771275 0x12c4531465f8f5a 0xd1c4134669889a) (w 0x195c4e981568cdf 0x2b542d1811a82af 0x46e14086b911ca 0x1b6a04bcb7b012d)) (q (w 0x120c4864281832a 0x287c5f289a48ce3 0xe8c01446758c62 0x25a2014c5291796) (w 0x1f9a33fc44d0962 0x243433f87990186 0x1a0424388f28d03 0x120c5ee89008d07))) (q (q (w 0x1a0634080c30d06 0x712341c4831201 0x18c15a41c58ada 0x2222036c88700da) (w 0x2fb234dc4830056 0x20aa34ec5370792 0x1ac635b87d7045a 0x1b1e44584f306a5)) (q (w 0x218c4468265095d 0xe741f188230ae6 0x1b1c317888700da 0x1e4c41d88951572) (w 0x524279851509de 0x5e43ea89cb02e6 0x8840c744af9116 0x171c13086ab10c2)))))) (q (q (q (q (q (w 0x1f6a0c7c6b71062 0x22345f6869d00da 0x222a036c559031e 0x9ac07f418f901a) (w 0x3fc54f87d481ff 0x18bc32b87ad0e92 0x14fa110c8870c76 0x118a0d5c5b90356)) (q (w 0x1bc1f1426b8756 0xcd4600406f874e 0x145601587928757 0x2cc0628aa10f15) (w 0x14a43f88295097e 0x128c21e851a852b 0xc0c20584150faa 0x1eb42b68749052a))) (q (q (w 0x14f441586570d8a 0xae4071811302ce 0x18bc0e686370ca6 0xdbc44b8515112a) (w 0x14f43428be8852b 0x2c9c3ea85590ad6 0x734272833b0872 0x18ac047878a8873)) (q (w 0x86c19480c1016e 0x1b942788b270fce 0x44c14a853d09a2 0x225c15c84391022) (w 0xa2c28a8895039a 0x86e445802b1112 0x86a14ac4a30829 0xae44df421b8d36)))) (q (q (q (w 0x10e210dc21b0873 0x21ac41d4439839a 0x13c62e382610d6e 0x14f61068a3d0db9) (w 0xd2c296840d0d0d 0x222a29fc7930746 0x14fc27885b98d36 0x14a421c821b0ade)) (q (w 0x26604c8889175e 0x20aa05dc0bb1081 0x128c3f1416182c2 0x13440b385eb0a36) (w 0x29cc408862f1762 0xac4448793112a 0x10e62f3851a8437 0x12142dc880d17bd))) (q (q (w 0x942278c02b1112 0x5240a5881109ee 0x2ae42c7879f112e 0x220c13387150fe2) (w 0x2224311888d0c72 0x112c3c988950c5e 0x2642d4889309e2 0x1f6a04cc2b9137e)) (q (w 0x26422788310bc2 0x112c4448baf09e2 0xd4a04cc5b909e2 0x26414543538056) (w 0xa2e19886d48133 0x16e2014c56f0051 0x130c44a44f18d62 0x5cc408806d0146))))) (q (q (q (q (w 0x21fc2788167095e 0x1b62dc85070132 0x139444a8ab90b85 0xac444879301aa) (w 0x5240b381731022 0x225c04c85b910fe 0x10e2257c88100da 0x2564444893309a2)) (q (w 0xddc25187410056 0xcd42dc863d1412 0x1b444b809910fe 0x41a21ccab90c5e) (w 0x20ec09d80790bee 0x16e4406831f0a36 0x235c038831300fe 0x55440887d5087a))) (q (q (w 0x1fc42dc84390296 0x1e4c35e885c8277 0x18540f843138b72 0x1a4c3e484710e6a) (w 0x134437280cb1332 0x17ac4fc8b5b0762 0x21fc31e8437117e 0x267c03688970132)) (q (w 0x47c2dc802b1112 0x2ebc18988950276 0x2204257802b1112 0x2e143d8878a8277) (w 0x158c443888d0c2e 0x21fc31e8657090a 0x18bc43185b90132 0x16e421b821a83e3)))) (q (q (q (w 0xecc04c887f066a 0x1e8c3d0894112b2 0x22243c9889503e2 0x1b444b813b0056) (w 0x2d5c15d406d9102 0xcd40d785631626 0x7c209dc7ad0e6a 0x1f0c44389d11456)) (q (w 0x22243728a87090a 0x26443f802b007e 0xc4c44a86c31056 0xdbc4e584f1112e) (w 0x1b62dc850700da 0x7c62dc822d06f1 0x2f0a10dc22d0b71 0x128444680a50c96))) (q (q (w 0x20ec33582c5089a 0x2640f8821b1102 0x29625a806d1126 0x2224052842b175d) (w 0x12fc0ba40a58b72 0x20ac20d893682eb 0x5f62dc86bb02fa 0x26443f83b90145)) (q (w 0x28e3c988950b72 0x28c2ac8a4d15b5 0x13dc10d8811073a 0x5f444083b300da) (w 0x2fa2051c5b9014a 0x16e42ac8adb00ea 0x63c110407580da 0x28c0ba87f100ea))))))) (q (q (q (q (q (q (w 0x5f444083b30792 0x22542dc88890a0e 0x29403688930f26 0xccc0a789d680eb) (w 0x13dc1c040a38c7a 0x1fc425f80a31022 0x195c3d6874901fe 0x16e404c887f0c7a)) (q (w 0x224c3c988950c5e 0x1d43ea80a500da 0x12ec4c6878a80eb 0x17c41d18a4300de) (w 0x156456d81d90b52 0x2942dc879300da 0x22040528c6480df 0x20342dc806f00ea))) (q (q (w 0x1be01588970b72 0xa203ac5151129 0x16e4215839d1006 0x28e03a867300da) (w 0x19cc16a8029175d 0xac444807500da 0x28c2f840299102 0x1b40ec80750ce6)) (q (w 0x138c2cc830a8147 0xac44487d90c82 0x16e42838883111e 0xd1419f865b07ee) (w 0x2dcc3d1894110ea 0x16a432b87a112b2 0x1b453088930c5e 0x26443f863d00de)))) (q (q (q (w 0xa603a8029014b 0x1b453085a910e9 0x21fc014833500ea 0x20420a7c06f0132) (w 0x122c5438ab902c2 0x1d244a089591112 0x1e8c3d0802b09a2 0x28c32b8b270f5a)) (q (w 0xdbc19a86c5029e 0x1d4339862f0052 0x16e404c887f0c7a 0x1b4449806f0d1e) (w 0x20344fa82b48053 0x22242428887077e 0xa601485b90056 0x221c26280a51129))) (q (q (w 0xf12014c02906a6 0x1c342e6402b893a 0xa2036c1a90e6a 0xc243ae406f85a2) (w 0x171c29481c480eb 0x13bc1bc40998c96 0x2d22052c4b10147 0x3f400c414f89de)) (q (w 0x192c33586a881fb 0x5d635e89e282c3 0x5f6083807105ad 0x2c42c183310239) (w 0x65c37f86fd0dea 0x9c47340b1804a 0x22dc0f988b8823b 0x18ec2438899118a))))) (q (q (q (q (w 0x159c32b863d0c6e 0x65e1658028831f 0x29da0d4c519003d 0x2dc00f41c593fa) (w 0x76622587a7146e 0x9aa0f8c0b70fcd 0x14640f883e70182 0x1ddc4ac81c51176)) (q (w 0xa4318818f0f42 0x2bc431b84bb12d2 0x4cc26883b1118a 0x3ac61a847d048a) (w 0x112c2b388390caa 0x121c45c8485116e 0x7ce25d826a83e3 0x7cc57884b101f5))) (q (q (w 0x37c09940fb8182 0x20e457880fd07da 0x88607485188437 0x86c3f380b707ce) (w 0x112c41c865101f6 0x68c2688c3281f7 0x16d44ac84090d16 0x230c46287a1102e)) (q (w 0xbb418485dd031e 0xabc3fa83e70c62 0x2ac05f80b70052 0x20e425d87e712d2) (w 0x7c444c863d0896 0x121445b80fb1176 0x86e2b384871172 0x1b54289871d04d9)))) (q (q (q (w 0x2c8c12684270796 0x1ddc3ca85950f8e 0x12f42da868b0e6a 0x18643d687a10f52) (w 0xc1417988c3118a 0x177407e818f05da 0x7c31882af0612 0x2fc05b80290fea)) (q (w 0x112c45e80ab0186 0x22ec0f888990bae 0x22e424288b701f6 0x3f610d8567090e) (w 0x86c07e879b15e1 0x121c45c8485116e 0x7f40b3802a81fb 0x2c5c1a384d1102a))) (q (q (w 0x2bc2015c8bb128a 0xac462864d0b7e 0x18bc0c787a112b2 0x30451b81f31186) (w 0x226407d80fd001a 0x22e424288b703e2 0xaba015c3c9090e 0x123c12040fb8612)) (q (w 0xd1411c85c10366 0x5de0bb854e81fb 0x2ac15782d515b1 0x3944dc891517ba) (w 0x16942668804831f 0x63c412834709ba 0x249c31e848311fe 0x6ce1da8bdc831f)))))) (q (q (q (q (q (w 0xef40d941f181d2 0x19340f8847d0367 0x120c47f41f18896 0x63c49481f10437) (w 0x2f7410d418f91e2 0xc2440288f1017e 0x1c920c7c927031e 0x18f44a782c1046e)) (q (w 0x31045b241f1851e 0x9c47f8c250746 0x193427c8458845b 0x23c4116818e846f) (w 0xf3c18f8b64831f 0x8b605f83b913f2 0xed415780631569 0x12ec1ce84630156))) (q (q (w 0xc243348b650856 0x20fc412822d100a 0x9c493817b1252 0x2d942588378845b) (w 0x8b4405854916e2 0x242c0bd81b311fe 0x118c03183b48367 0x10ac25d839d07b6)) (q (w 0x242c0d9866916ca 0x8f20c7c8f1031e 0x8b606181b38976 0x242a0c7c18f00dd) (w 0x8dc5a0421b8436 0x13c02183da8473 0x3dc077801e847b 0x63c16688aa81df)))) (q (q (q (w 0x63e12a806481ef 0x23e2120c6310612 0x1e12126c63b0c72 0x117c41a42558ae6) (w 0x85e10b82a684d7 0x9b61a083491069 0x214a15ac02711ed 0x12c28c42bb8caa)) (q (w 0x1340a2404b8782 0xb2e1b3801c858b 0x4a088c4fd0221 0x183c22342d1875a) (w 0x5862778160860b 0x6a2182c3050555 0x10dc2c940ef81de 0x2ec02e83988353))) (q (q (w 0x13b45f740bb820e 0xc4e17e8c1c8617 0x7a135ca6b04d5 0x7bc369435381d2) (w 0x2fc61d41ef941e 0x71e14781c686cf 0x12341fe841d03dd 0x1ffa0f7c9990d2e)) (q (w 0x7bc22343799856 0x1eec3e48a331602 0x284321865b038e 0x28631982fd0572) (w 0x237a0f7c35311bd 0x8920f7c1ef01be 0xcd40504225889a 0x132c3fe40a18ce6))))) (q (q (q (q (w 0x10ac3bc8b6c86a7 0xeb60098b828703 0xece43388a910f5 0xed600e80190a55) (w 0xeb21dfc72f0bf1 0x16ec1c243ad8032 0xf2e1778b548783 0xf3e25b84c70769)) (q (w 0x273a02fc38d00be 0x14dc0d38b55045e 0xa8615082ca8837 0x2f14250809b0729) (w 0xefc3b1409b88b6 0x10ac1da42cb8cb6 0x10e619985d4877f 0x18cc18389430ced))) (q (q (w 0x28cc09082aa88b3 0xc0c319828f05c2 0x2e625f80b888bf 0x11c614783351475) (w 0x298c1f1844f0701 0x1a52245c3a30cd2 0xcac145448f835e 0xef403183de8517)) (q (w 0x21bc1d18bdd11b2 0x21d2250c5590906 0xfc42a44af86ea 0xdbc407875f09d6) (w 0x56e0ad83c6896b 0x82422d84f917dd 0x21bc326844b1756 0x82641686b5004e)))) (q (q (q (w 0x236420083bd0b9d 0xe742258b4108b6 0x13e442a848710da 0x130e43e811f0a0e) (w 0x29c2262c8d917b9 0x19342258c0911b2 0xe94243886c8997 0x11ec60480df0e9a)) (q (w 0xe96265864d0896 0x82643e82090986 0x824261c48310dd 0x195c08b831a8413) (w 0x133605f8bf28997 0x2fc4fc44f18992 0x14ae243886d0a2b 0x1fbc1d284f910aa))) (q (q (w 0x1172104c87d0412 0x130a1d2c0bf0992 0xe4c29142098412 0x21f410488710d76) (w 0x21541c980a28a7f 0x824438887d0856 0x13cc1c9851c8147 0x10ac242886e8857)) (q (w 0x1aec29f80a310da 0x5ec43e820910e2 0x1472051c20910e2 0x1f5c1c9885509de) (w 0x8ac24c85048413 0x28c34784b5026a 0xe4c531422b8d86 0x21c2115c22b0896))))))))) (q (q (q (q (q (q (q (q (w 0x151c269442b8986 0x1f042ac89410746 0x21941a3893f164e 0x2eac43d885b03ce) (w 0x1a3c225854d022e 0x8ac43884dd026a 0x8ac43884c30146 0x2fc0968bcc8933)) (q (w 0x26a096c82d13ea 0x215433384fb132e 0x21bc2258c25136e 0x20b443d85f31756) (w 0x1e8c4a081f48137 0x18dc09684cb0fde 0x1f3c0b2862f0146 0x120c43780e51372))) (q (q (w 0x21c424c880f0136 0xb3443244b58456 0x1b9c5ee80ab00ea 0x1f3c05181f50f76) (w 0x203c04d848310de 0x26e11588710932 0x1fbc29584b910a9 0x8ac43884b50136)) (q (w 0x215422689fa8137 0x21ca0fac0bf13f2 0x3943e789b9049e 0x130c04d887910d2) (w 0x26140fa87ef0956 0xac45ee422b86de 0xb3443283470b4a 0x8ac40784dd0986)))) (q (q (q (w 0x28c31b81f50fde 0x8ae15c898683eb 0x28c43985b5095d 0x1045a6449990f2) (w 0x1ebc4dc877910aa 0xef440783470932 0x21c404d80a31792 0x1314115886503ea)) (q (w 0x23641c98bb48137 0x122a24cc1f510e2 0x2ac03a448b8ab2 0x1fbc08386f9095f) (w 0x2a1c407812d01c2 0x1eb43d086e712b2 0x18c1c9848b0cae 0xdbc416817b0932))) (q (q (w 0x21c431780a30c6e 0x21bc115886503ea 0x45c437409b8136 0x21ec5d5809b0be6) (w 0xe8c1a5409b8136 0x18bc2508656825b 0xe4c5d5887110f6 0x2e7417841f5822e)) (q (w 0xdd45688b850c2e 0x18bc43886570ab2 0x7d443785f30906 0x21ba0fac6430746) (w 0x21ec014887118ce 0x18bc3188487090a 0x7d4436831b0cae 0x236422e41f58c86))))) (q (q (q (q (w 0x1564294804b8096 0x25a401486310cae 0x12a178c6510896 0xc6c32885290726) (w 0x2e92025c44b0ab2 0x11ec46c84d10f4e 0x256415f80cb0a32 0x1eb43d0828f0e6a)) (q (w 0x25a417883470052 0x19444c88393101e 0xbc631e844b0572 0x18bc43383b30a89) (w 0x11721a5c7ef10f6 0x122e46c83b38726 0x112c1d944998896 0x270c3d181f48767))) (q (q (w 0x1fbc43e83090556 0x2fc319828f0bba 0xecc05582b111b2 0x171401441f58896) (w 0x5d621881748563 0x1b821d9c3a9176d 0xea423144318c66 0x12d605f84a18992)) (q (w 0x7ca102c4f90409 0x1afc18b41f38182 0x30e0618028862f 0xa2169c2d30051) (w 0xa9416b419b8336 0x69615281a485af 0xa2191c2a50645 0x2a8c01444c392d2)))) (q (q (q (w 0x132e5548028898b 0xa2164c2c90051 0x2d401442e585ca 0x134e6338028816b) (w 0xa2082c2a50209 0xa942c641ff83fe 0x14fe1528b348a57 0x2fc21b6c2a506d9)) (q (w 0xa945524547854a 0x91e15282468a9b 0x4ba202c2a50809 0xa94151412f854a) (w 0x32615280c88547 0xa22a7c2a50c35 0x1a0401445738cfe 0x5f6152817c8b1b))) (q (q (w 0x4b2014c22d0051 0x35421c412d854a 0xa9604c88f8845b 0x9b627384e104d9) (w 0x1a5c499841d09d1 0x25640a3441d8cb6 0x51e3d487950f42 0x36419e83430e2d)) (q (w 0x2e00586d70dee 0x2c4219ec0bf0449 0x179457682d91612 0x1e8c4a0818f135a) (w 0x2dcc43a87a90f2a 0x195c1fb87a112b2 0xb6632d862f0c6e 0x13a41a0834907b9)))))) (q (q (q (q (q (w 0x11721eec4e109ce 0x10e6226857315d6 0x175c2c7c7e70769 0xb3445082af0156) (w 0x12c421c459380de 0x10e616688a10b26 0x876360821d0769 0x212212c6310849)) (q (w 0x153429940858c12 0x116c23186270182 0x153606087b488c7 0x18cc4e189410609) (w 0xfc42eb83b4860b 0x195c21887a287e3 0x1d922d2c3090b27 0x12c400e45a98d9e))) (q (q (w 0x23022dcc1170976 0xd5c5d145bf81ee 0x12ec25883b48b87 0xc2426545c5822e) (w 0x195c3d189410cf2 0xf6457b85590cb6 0xe5c1ca862f014e 0x4c3cc88fd0c72)) (q (w 0x10dc1f88019070e 0x12ec25f85b90b8a 0x45c25184bd0962 0x129c17140a78896) (w 0x45e20a8875164e 0xc0c08b84ad0829 0xaf43098b62822f 0x1eb43d087350eee)))) (q (q (q (w 0x195c07387a285c7 0x1a921f8c62f0612 0x16e6326866b09f2 0x22b22e2c59f0bfd) (w 0x173601388c3059a 0x209c48082691159 0x9a423045cf921a 0x2262230c2cd102a)) (q (w 0x118445085dd8bc6 0x68c2b3835688c3 0xc4422d84091216 0x11ec1e988d509a2) (w 0x195435786370dd2 0x3d416486310896 0x228c42582bb11d2 0x118447b88b9103e))) (q (q (w 0xd1411f85cd0b9e 0x3d611783390692 0x68e514813317dd 0x8be1d8853b16dd) (w 0xb8a11fc63709b5 0x144a15dc1af0c8e 0xaec3bb832911ba 0x34c16042c98f42)) (q (w 0x15e429641ad835a 0x2d52171c39f0b42 0x1b9c09889c505f2 0xa3c17d8b668263) (w 0xbec1a9890086af 0xff42cd435385fa 0xbf43198679088e 0x118603788b6873f))))) (q (q (q (q (w 0x31e2bc80c707c5 0x299226dc62d1691 0x1bea29dc92d133a 0xa9447f428b8516) (w 0x166e43785690ac6 0x2ac05f80750ff9 0x11861b784608b9b 0x22822c8c59111f1)) (q (w 0x179614785cf859a 0x21bc54d85910579 0x127c5a442bd8c7a 0x61c39485c709fa) (w 0x61e1ad86b9108e 0x23dc5a4846b0e6d 0xf416484f709fa 0x8c04a81930016))) (q (q (w 0x23ec17682af0552 0x179415e86b91196 0x1b9c0d787350586 0x158c32b87ad0e1a) (w 0x61c47c86310c7a 0xf616a886f00de 0x2d2403a81110ff9 0x239c0058a17012a)) (q (w 0x16402b80550322 0x240428681d708d2 0x2be415b87df04a6 0xb0c065803d0302) (w 0x1cd438686e7057a 0x6bc2b186570f5a 0x23ec31e818711f2 0xb5443786311196)))) (q (q (q (w 0x59403785e506b6 0xb3445b403d8b9e 0x8c0c9800a80ab 0xa3c31882af0552) (w 0x11a402b800a8223 0xa14480850d0fbe 0xbb41c582b704a6 0xb0c0d680cd0222)) (q (w 0x1cd438686e71536 0x6bc2b186570f5a 0x18c435c88cb11f6 0x165429f4057851e) (w 0xbb43d189410cee 0x156453a8b488223 0x196433581110cae 0x5fc570838b1202))) (q (q (w 0x15c47c87290b8e 0x21bc31886b9108e 0x1cd454d82a480af 0xd642cd86570f5a) (w 0xb5443780570652 0xf440e806f0c62 0x26202bc7311142 0x19644fb411186b2)) (q (w 0x4440bf8ae11202 0x18c432b87a31282 0x11842e387310d72 0x15c0b887fd139a) (w 0x6540054111916e 0xd0c06686750326 0x1b9c54d82c3035a 0xa3c32b87ad0e6a))))))) (q (q (q (q (q (q (w 0x23e40d784610c62 0x207446588fb0222 0x5c43fe8731007a 0x228443788b700ae) (w 0x29d43358b48807b 0xd6413b85cb15c2 0x15642b1859b11f2 0x22dc35c886f007a)) (q (w 0x23fc45b805505aa 0x15e1c482d6807b 0x2432088c353116d 0x5c617e87b7097e) (w 0x5fe2478ac113bd 0x86c0bf8ac313bd 0x1d24386892f0856 0x64431786570f5a))) (q (q (w 0x1634299814900de 0x1324263840d020e 0xb9406180290e62 0x15643008627032e) (w 0x13422683ad0af2 0xf8c2b7844b078e 0xc942f083a307b6 0x135445140298c2e)) (q (w 0x1ddc4ac81c50a26 0x16d431886570f42 0xdfc28086ab005e 0x15c16b809b02ca) (w 0x115c083844b0e62 0x1fd431d83f0805f 0x15e16688b71186 0xbc40083f1122d)))) (q (q (q (w 0xf242df80570e62 0xbe0c884a30896 0x39c02bc6711201 0xb1c19483770e86) (w 0xbc1b787b705ae 0x6440d281fb0ba2 0x103408385330292 0x115c26484c70976)) (q (w 0x1564315861d0946 0x8f417f83b10af2 0x15bc22583c7009a 0x17841d183db07c6) (w 0x11341d68029064a 0xbe30086270c2e 0x5443d183051219 0x18c412688cd0cae))) (q (q (w 0x1414362862d0f6e 0xca41ae86910512 0xf1c02682c70206 0xdbc16b836f0156) (w 0x5fe307867681cf 0x18c415782ab115a 0x1fcc18488ac8303 0x1cac2a18002830f)) (q (w 0x6bc15d82f30007 0x1cd44808917100e 0x6543d087770f5a 0x6bc00182ba83af) (w 0x173417a83091002 0x26940ca820b03ae 0xb5c0c3809b051e 0x93431880ab088a))))) (q (q (q (q (w 0x1eb437387350896 0x2052001c7a10eee 0x231445b88c30d5a 0xe0c166832906ba) (w 0xc0c0409b858e 0x1b9c4a089590136 0x195c3d687a30f42 0x18c4055862b0c3a)) (q (w 0x16ac073844b049a 0xa8c18a85950b5e 0xa4202802f176a 0xeb41e3823d009a) (w 0x15642bc856f0762 0xe8c30083e307b6 0x1134313862b0c3a 0x185c19285e10896))) (q (q (w 0xa620084ce8007 0xc017c4010759 0x6aa04dc617089a 0x10a415587d10c26) (w 0x1eb43d086e70eee 0x1ffc48381f70612 0x18c443889051216 0x184c0d5829281cf)) (q (w 0xa9c1558193032a 0xc2424187fc8303 0x1ddc3d686e70302 0x60631886570f42) (w 0x61e18484ab0861 0x20043f781811009 0x1ea43ca80d1030e 0x107c07386570f46)))) (q (q (q (w 0xe402b824d0c62 0x2ac2ac85790ade 0x2ed409683150732 0xb41d1809b13ea) (w 0xc9400183810896 0xeb202bc617089a 0x189c1d189830806 0x26e0018617089a)) (q (w 0x189c0828a230025 0x100c23183d681a3 0x113431183ad079e 0xe8c02b80d10af2) (w 0x26c30b844d0006 0x15c01782e480af 0xe30b844d0006 0x23dc3fe81871201))) (q (q (w 0x120c073890c805f 0x1e8c01c83cf005e 0x15e318824d0cae 0x298c33484bb0769) (w 0xb402b409b8006 0x15bc61840578156 0xf3c248802881a3 0x3a41de847907b6)) (q (w 0xdd402b40e780c6 0x66403e405781ce 0xbac13881ed0116 0x33c081813f06d6) (w 0x18a416a86c90646 0x1a1c24884950926 0x13c024844307f6 0xf7c2008029009a)))))) (q (q (q (q (q (w 0x15f416784550c02 0x27ec262832500ae 0x26c073806301a2 0x298c0f48617003e) (w 0xa61d180030486 0xf8c1ec8063072d 0x15e081815a809f 0x207c45181550459)) (q (w 0xf343ff87e11172 0x1d0c496407d91ee 0x1ff40178111103a 0x1f4241892f1262) (w 0xf2416782d500ae 0x27ec0558243098a 0x1254248843b086e 0x13c2008019096e))) (q (q (w 0x298c192861703d2 0xf7c1de824d0006 0x18c06880290af2 0x158c5c740578746) (w 0x120c43788f9005e 0x1ffa017c24d0c62 0xbc4c083cd0b4a 0x12dc1de824d00ae)) (q (w 0x18c00c80d107be 0x27ec05582430792 0x10dc53184010946 0x185c0f48579009e) (w 0x13143188029064a 0x14aa017c3a30006 0xe6c1ef84cf00ee 0x10dc017839707da)))) (q (q (q (w 0xa42bc804f0802 0x13141218a6303d2 0xe8c19286170006 0xa625e82b48007) (w 0xbe227844d0759 0x188433582e311a9 0x1360268416809f 0x215202bc1250111)) (q (w 0x27442a407d8fae 0x134c2c640898636 0x2192045c6310c5e 0x3e4075829d0696) (w 0x28c35b8209048a 0x1f204dc82d10fa 0x30d40bd86c309da 0x24d419d886510ce))) (q (q (w 0x1094433407d964e 0x134c61c85e30292 0x219417881f4819f 0x21ec03e84d103ce) (w 0x195c3d08959019e 0x112c3f7809b0c6e 0x112c3b0407d8116 0x30a03ec07d0137)) (q (w 0x1efc24e86c305ae 0x13d40fe86510932 0x203c0b382691322 0x1f622580a700fa) (w 0x21ec26985e305ad 0x7fa067c2b903ea 0xbc41c980a305ae 0x122a051c2b9019e))))) (q (q (q (q (w 0x25640e28873040e 0x18dc32b87a10eee 0x13cc5d9887d0762 0x30d432a80eb09a2) (w 0x22c22580a310ca 0x4ca03ec07d10f2 0x12c044865101d6 0x29c03e831b1576)) (q (w 0x1f6001886c8097 0x12e025886f090a 0x1f2044c02f08b9 0x12e0258871090e) (w 0xd5a03ec6311845 0x2142045c33301aa 0x2f9a051ca730676 0x84450f40cf85de))) (q (q (w 0x138427383e481a3 0x289401d894e81cf 0x2a4187811881f3 0x44616a804a820b) (w 0x188c3338bef06d9 0x167c0348b870c42 0x1b040844069897a 0x872034c4bd00d2)) (q (w 0x5ec36086890cce 0x202084c4bd00d2 0xbc13a87a7016e 0x60c2208229076a) (w 0xc6435785230a9a 0x5ec25e8109061e 0xc3608069071a 0x16ac1da406980de)))) (q (q (q (w 0x4260b38c388103 0x253c380833103b9 0xa3c0028095036e 0x52c04541198c7a) (w 0x8ec512408b8c92 0xd14321893d12b2 0x4b652a8678824b 0x2b7a09fc62f1899)) (q (w 0xcd411a415b821a 0x60e1e185548303 0x77a0c3c19b0095 0xc39b419b884e) (w 0x6de03488f70357 0x75e29386310985 0x15ac0eb81091039 0x240c31182ed11ce))) (q (q (w 0x19f44a489a90006 0x12c35e84bd0292 0x30e403488b703a6 0x75e0cb88a083a7) (w 0x2a620eec347164d 0x121c40d41df9562 0x80c42741e7927e 0x7d6243889e83d3)) (q (w 0x7de2088255003d 0x27520fdc4870e9d 0x82628382038006 0x12a105c00311e9) (w 0xc479406180c2 0x25040968c1c8437 0x227a096c6331386 0x7d4451421d8006)))))))) (q (q (q (q (q (q (w 0x8ee24387fa8453 0x23aa07dc0fb1219 0x90e482823d890e 0x23541e98be312a5) (w 0x62122c2370842 0x7da129c4c7096e 0x23520fbc4651472 0x171c2dc856d14ea)) (q (w 0x95642587290d72 0xd641aa811b0131 0x13c1be40999096 0x192c04c86a704aa) (w 0x2352027c6b90b8e 0x3d4492409989f6 0x2f601280bc81eb 0x1fa208dc9590839))) (q (q (w 0xfba12ac15902a6 0x5543ff426997a6 0x9d601387fc84e3 0x9de48780a711e9) (w 0xaea142c0271141 0x15b40f442898762 0x17b42a981e88527 0xe540c5839b0dd6)) (q (w 0x7c149801f086e 0xe1c291418b872a 0x7c361839502f6 0x62e1ca818d0316) (w 0x7ea0f4c65517b1 0xe540c58775064a 0x7c37181fa8317 0x28a43ba818b0736)))) (q (q (q (w 0x1db20fdc7550316 0x7ee3aa81fb004e 0xefa14ec57f0095 0x13cc0a742a3886e) (w 0x26627a8098829f 0x91a152c6430de5 0x18f44a742478b16 0x95e3198256854f)) (q (w 0x1572102c64d0409 0xe340f742b58cca 0x31e1d380c683df 0x287207cc63d01f1) (w 0x77c56442b78b0a 0x3c60b580f083bf 0xa620b5c6470cbd 0x18dc12042998c6e))) (q (q (w 0x63e31b818e8483 0x109215ec11f0a9d 0x16f41e042c38296 0xb5617e83048593) (w 0xd20c1c64b0305 0xbc262400f801e 0xd632d8836805f 0x71205dc16f0175)) (q (w 0x192411641c58c7e 0xb9631b85c2845b 0x2a07ec64701f9 0x9ec025400b805a) (w 0xbae2bd804a84f7 0x12a178c5710095 0x15dc02542ff8aea 0xa0e141804a860b))))) (q (q (q (q (w 0x12a139c2730095 0x1dc025407180e2 0x1ae035804a80ef 0x12a167c2cf0095) (w 0x6fc02541b98372 0x6f60de804a837f 0x12a0ccc1990095 0x794025419d833a)) (q (w 0x6ee0dd804a83cb 0x12a169c2d30095 0x7340e4404b83da 0x6960e681a48393) (w 0x1d5a0e6c1cd05ad 0x1c9c065814f04c6 0xe641cb81fb08fa 0x1a320f6c46507ce))) (q (q (w 0x98e13181dd0196 0x7c2b685790f71 0x98c326875685af 0x1dd40fe881903da) (w 0x15641cb81fb090e 0x1dc40d785790e9e 0xbac2b6877305ae 0x61c29841ed803e)) (q (w 0x98e0c584ca830f 0x1194326814f08ed 0x14c411381a485af 0xe6c13182278a5a) (w 0x28b2131c1ed0316 0x1d5c0c889a513e6 0x14c42ca80ab0946 0xffc538845b05ae)))) (q (q (q (w 0x7ec24387750aae 0xfb41f38399072e 0x62c0f68263030e 0x1dc1ef41878736) (w 0x98c0c3874f03f7 0x61e1cb818b03da 0x14c20f6c0031169 0x12143b642d785d6)) (q (w 0xb5c3a78189030e 0xe6c0c5801f0006 0x98c1498226830f 0x61c1cd818b003e) (w 0xc384401f8eda 0xf9c017401f803e 0x62c00f806f031a 0xbe1a382a6803f))) (q (q (w 0x61e13d82730419 0x62619a8643057d 0x6362d083a90a69 0x98e480818f1205) (w 0x22139c83f0825 0xbd422e8713088a 0x9ee25383848013 0x22d2149c4850ff5)) (q (w 0xc3e19d82d7859a 0x227c2728ac9164e 0x175c01388f304e6 0x9c139889f059e) (w 0x1c0a139c4851036 0xe3c01082f505ba 0x289407c80cd03de 0x1cd43738941054e)))))) (q (q (q (q (q (w 0x1eb43d185410b7a 0x195c43a84d109ce 0x175c31b863103ba 0xa3c32d88ed118e) (w 0xb761a3872311d6 0x2bf42fd851f003d 0x13844a0826b07e6 0x69c51283010e5a)) (q (w 0x16ec2ec8551148e 0x175c1c685b30b7a 0x23cc32d88ed118e 0x14a42ac8651068e) (w 0x106c17a88d08603 0x289407c8459019a 0x1cd43738941054e 0xc0455f87c90f82))) (q (q (w 0xb742ac8ac90a52 0xd1c39188eb0ca2 0x18dc3478631051e 0x196c47688c70bae) (w 0x8ac45a42dd91e6 0x1942ef865d0457 0x8aa180c5d71592 0xc0218ac8f305fa)) (q (w 0xc0631b8abf1336 0xc04115c33b0455 0x2afa180c5d71592 0xc043d989590456) (w 0x14a42a885b3062a 0x18dc2ac8ac9037a 0x227c32a88f30bae 0xa4400341bd85ba)))) (q (q (q (w 0x11ec164871b088a 0x2c9c2dd84d109c2 0x165c075830f157e 0x195447688c7031e) (w 0x18c432b87a112b2 0xbf416b40078c6e 0x227c47981bd000e 0x139c1c2400785ba)) (q (w 0xd044ac8b1709c2 0x1c8c3d082d90692 0x2b9c47586570b6a 0x175c31b8631000e) (w 0x239c47988ed118e 0xa9c52e81dc800f 0x6f6451890d068e 0x3040f9831d0769))) (q (q (w 0x2dc2c7422b8896 0x8ac0f7801f09da 0x112c11081bd0457 0x1cd432884870bae) (w 0x1c2b386570f5a 0xb2631b863104e6 0xaa11ac33b0469 0x2f0a16bc33b059a)) (q (w 0xed40f9801f053e 0x1a6448686590266 0x30d426882d71266 0x175c225820701d6) (w 0x1e844ac8651090e 0x18dc31885670cae 0x7ce13980070592 0xfdc1a381b107b9))))) (q (q (w 0x25042da8723162e 0x195c3d089590f46 0x2002164c65b0c6e 0x139c1c783090ec2) (w 0xa9c07c81dd019a 0xb34452828f068e 0x244448282350056 0xb4243865b0592)) (q (w 0x25043d686e70e6a 0x18c42b386570f46 0x11e216bc44b0c6e 0x32c268860d0b02) (w 0xd1c15382e50d2e 0x25643bb87ad0e6a 0x18dc31886570f42 0x2d98b6a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,201),(3,623982230776794338771845160991),(4,309063387521382013534650809646006401307214425513902124),(5,2150148362716445149295238034014212),(7,66498963746530484617977989),(9,14631403653),(10,68010157747890537482051728),(12,14631403655),(14,14631403667),(15,9798992004),(17,10920940888539839766533),(19,2072663),(20,139103053725792),(21,105560700166208),(22,67),(23,11437553313092724842518),(25,896314743211597958),(26,945882908765635709908103430191),(30,1148535560240545856),(31,1085491219013312672),(37,8560081975006121230376),(38,9076694405056833142919),(39,9408924972110694588512),(40,8523301086194899755143),(42,117660025798720),(43,5517045693220848859899575601864712),(45,11806208975238309601309),(47,1148557009308410049),(48,9195020328),(50,1711437685778645052),(52,16980385985),(53,9195003944),(54,1072091741169988442425332670500),(55,1581108),(56,9731907624),(58,11363757329598631878676),(59,13490004008),(61,35667148894162007829487633),(62,11363487112521276694548),(64,139104328982746),(66,13208422760010325221414),(67,62870046289712769255145606),(68,14765621396),(69,3210026233041367851037),(70,1035937877672665142),(71,8523251546600273862791),(72,1135039062928752745),(75,3456759802611396243640586916833859183545827332),(76,1004420928095117408),(77,15101255837),(78,132506655080653),(79,562205957467291201811266284452632578154537),(80,314474553042879622396837797929),(81,38388006850631809420754975),(82,140202833830081),(83,15101255881),(88,51509734987504691061652396035407052821),(89,999920074226901139),(90,118207835955252),(92,15100780691),(93,63776814436899185663033489),(94,166648580919173126),(97,1220660),(98,14765236357),(99,1085487370453713029),(100,5111761502976050173704969630416949),(103,11363716802699946532884),(104,93091568025197764837515309),(107,11437373169107428777991),(110,100615448461398),(115,123315119551120690450546719),(118,8523395679379462021252),(119,72544072541029185182908548),(120,557130448407167381323044233351),(121,1761413),(122,945824577984145328812505956399),(123,131954348261448),(124,1396149973036736519),(125,623989483483085220918883229716),(126,1052364497245899770231578312751),(127,11806479219254303629329),(128,13208949690512576405571),(130,344401981046658782732799406614358105686163),(132,139104395993247),(133,1032478867289171909012273487901),(135,626473225859519980254772060317),(136,1581096),(137,8523301086194899591233),(138,113945870693639722681868329),(139,1416267478904535608512830372912762623734562845),(140,51509735024642892240254338878251638803),(141,4605276767710550536411412497807127082120495134),(142,139102583849032),(145,3837341632337058996253),(146,15237582629110666403887),(147,140204712927451),(148,851262250169065525),(150,126038264890353077132386357),(151,41875144485144063628145144922815725621),(152,324019664058660844095517334153770692080337137172627462),(153,1108009218089869462),(157,933473892936837304670130462761),(159,37783285762968656699187229),(161,122609976516767),(163,113945944534685604750417968),(167,1148541615004549206),(168,711654512695975969),(171,292188911957478221355990458385),(173,7932901679850490855571),(175,109964115378230),(176,9445881510652964200638),(180,13577884560991651110985),(181,113945095885355379520225302),(184,9298154361448183603253),(186,1139543211977195725),(187,1153045214564720797),(190,58035154677003444347346997),(191,14020088509751603200051),(192,933445177628094913627862523957),(193,631419546256495281921452195974),(194,118210789040263),(195,1085469776657268776),(196,11437553318590417354774),(197,108311694327940),(198,132506722082980),(199,4686036008454570442812),(203,1499188),(204,11611185192),(205,111225344855152481691770897),(206,11074052136),(207,140754468872411),(209,1139545960756207766),(210,774709854475821097),(212,77380144830938617283346568),(213,1753185),(214,93696104699460626541699079),(216,7181353014),(217,123708817088660),(219,139102583791702),(220,127005338427432),(221,100616522227752),(222,3456958551276407555424280693261961945988636703),(223,127004801294376),(224,1148545463831945391),(226,945894393560867997995703713862),(227,8782575547291691768124030245576745),(228,1035923583015108649),(229,1035927981531652230),(230,105565330513961),(232,4686035998006323879967),(233,1139543211977130070),(234,14093884489946423025695),(235,117653515976756),(236,1139542662221324422),(237,421969742839352174943318742096617521856516),(238,4686036001856560750623),(239,7933000780483373375529),(240,1085494518890553545),(241,1108003719927357575),(242,11208302632),(243,115459795182465138507391031),(244,7932924208294592167999),(245,140204713058509),(246,12885491776),(247,1080990919061856388),(248,421967749342159459622661977496996930535428),(249,5111739213405513006076080377208863),(250,109963377385526),(251,8523364146483743998084),(252,206716105719861),(253,1044945627757707304),(254,123709488152735),(255,14765711412),(256,11806208965891655467037),(257,1835095),(258,1148544363515273416),(259,127008022913159),(260,794711),(261,17046683720),(262,102266259734690),(266,940931148534693700615275003949),(267,11363685274753373151252),(268,70126220901794977823129734),(269,16912449608),(270,12214403126),(271,14094442994028134785086),(272,127008023134343),(273,139647976980508),(274,14698127508),(275,8560307171478016008233),(276,123158725574710),(277,1080990919263182982),(278,37782141889190203077427231),(279,767589927672524290240012599351),(282,933445177628094913627862507551),(283,140202431144086),(284,631425590627289396237514752148),(285,109961632555036),(286,126457259802721),(287,14093884496544566468639),(288,4686036004056255078429),(289,126458871218278),(290,631425892858744299894405333056),(291,1711473419906539573),(293,1144046262788219081),(294,15436791927),(295,2535581006038571652189612952322077),(296,631424986754742959874925396127),(297,16980353159),(298,711654509541597217),(299,1387177408666705956),(300,14093983877),(301,999917328199237766),(303,1139543210366369956),(304,1148550411634614491),(305,628949710179337841771832590396),(308,1008893187613794337),(309,4237311749177297981555786200275051154778791982),(310,314468810017930061362114166815),(312,8264843959344669401105),(313,7379409268051517562933),(314,139102583488540),(315,1144032511308595272),(316,522476387559612454),(317,2535581007851997329148947311476765),(318,14093884494344469831742),(319,14631452820),(320,123615100264526885496700934),(321,132503030603816),(322,139102583701558),(323,126457260597415),(324,113948600771251126374162473),(325,262462935697606831461552660484),(329,109961632473116),(330,995365345026703420),(331,14765736146),(332,4686036008454570442844),(333,11806208975237504278545),(334,132506789158952),(336,1108009766838821011),(337,123709689569481),(338,11437553313092724973609),(339,1396149973036736534),(342,6247705149968904236928393518678020),(343,468407350286786580),(344,123709487816756),(345,14093884494344268242975),(346,9408979010357816729762),(347,4132561606655657492524),(349,113945095885355379990126633),(350,37782769078488709202173981),(353,4685941404821157568541),(354,67102725648525156399825031),(356,21104030021522241047149958414679425055),(357,38388006954214600514904086),(359,1499176),(360,14631346309),(361,426024),(362,15385147566805177770004),(363,4665486561444783878763019896266783),(364,532352604456918874331065786399),(365,124826276857169123924820030),(367,130870721258093759498174490),(368,314474552821352054828417941533),(369,132506319429833),(370,38387674926353516323389502),(371,7932955736241568268423),(372,76776087812551869449257115),(373,16175145000),(376,15638257704),(379,886458763716739102561779728391),(383,132506789404712),(386,128108608430120),(389,123710025162949),(390,127008492937366),(392,9335137989766461898914),(393,11363757335096324431892),(395,1139543211641413805),(399,1013430326641557663),(400,8195039304452853096163089016373292),(403,287228385649131817761157406740),(414,1794205),(422,17047404663),(423,311994441502403637526588129310),(424,869299742987010207),(427,292173496603562474858977927190),(435,87421711614087),(436,421971238626495623837783361260723659489286),(440,1153054010859307153),(441,13154099221),(444,1139533865456238620),(446,1148550411634524360),(450,309519165997544756919495245870),(454,1966243),(456,93394205601230858849075253),(460,950348591616016516),(463,940944446718709459337173442604),(464,109964048392256),(466,14094540957),(469,96718751479049958212427805),(473,14765711565),(474,16107913420),(476,15101100189),(482,126457260597382),(485,17614339910880350967769306588158156806),(487,16980508893),(488,123705595445384),(489,16980353120),(490,88517128732700),(491,1139548160517578940),(496,2576123542324171682469133957726216),(498,15053020595190753755202),(501,1157564208629153856),(506,9445746393866707402911),(507,933444573054567718107344601165),(508,166648580784930822),(511,129757943185626),(515,14094540948),(517,11806479192864413949969),(519,123709756670111),(521,138551887888471),(522,572025879132864572),(524,140202431144134),(538,139103322169492),(540,68009973429043296234815548),(543,1085495067304075400),(547,14020088513050138124341),(548,37783433390982034291671069),(552,7932955736241568268447),(553,968374535534575763),(556,114859316620756203868667949),(559,7708078258839841491549495354630173),(563,1153060607929049303),(564,11363757328498919055401),(566,309071608233921923618160052616493259210473781279735812),(567,1144029764140458103),(568,314471831225602389870454767636),(572,122060220711062),(575,9445881521099398504638),(576,9371891814639795150901),(587,76775866352537745013063830),(590,999917325514866823),(592,13758603412),(594,1010196854899879905402200621122),(599,11363865454472730157085),(602,1679517),(609,14765670452),(613,14430011444),(614,14765736093),(619,17047142519),(620,14093884496543895789647),(621,77379554490088414885707862),(628,2150173131189928875084353894891550),(629,1153045214363123871),(632,14631411869),(644,1139537162985283689),(647,1035937875927834652),(649,108202919607636518030991401),(650,13758963869),(651,35667148894162008299274269),(652,1040449725516660871),(655,1040451924875559059),(659,38387674885799676314124319),(669,292173496529775498564542390301),(670,631419243840500862888850063522),(674,35062685984358542472372253),(675,60755606805102523676000309),(676,1153045213423935648),(677,132506990731460),(678,1802373),(683,7932829615108083712054),(687,124826276857168573564903465),(697,15101288500),(705,1396163717401862163),(708,206716709797992),(710,16912449588),(713,309520677413136750328859238420),(718,38387674885799675508809745),(723,292188911957505241304017575977),(724,1553778156534546436),(726,1035947774754488519),(728,1135039063399170220),(731,1153045214363574432),(738,139104395993276),(740,74357830281905344559308966),(742,93095183987895063867220021),(745,1008924524165496928),(746,309520675531379683284700364822),(749,127008023060646),(750,9335065929422905802806),(753,139103322169537),(756,13577312602188096577573),(762,609136020496080754006671147156),(764,14093884496544365289527),(766,123709890822216),(770,139103657238630),(776,11806208975237504294929),(786,1130507972356915350),(794,287221736446443472858439221268),(802,129757943062692),(816,126457260597391),(822,93696104915636158239940630),(823,9297870651718048931895),(826,6247244621162348395399592877989894),(829,140202430685341),(833,138552827412577),(870,7261870196599025378302320429162534),(872,1787965337157812228),(874,1751958533056086060),(876,3318039),(879,1769972931565568044),(883,3547445),(884,1108005919286091926),(886,1144032512986611838),(887,3481873),(888,13758783636),(894,3252517),(902,3547433),(905,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(909,14942340130748496445506),(913,572025879736934462),(919,3137847),(920,14362787959),(921,16846127252),(922,3547447),(923,14362935393),(925,38388006895667805359087654),(932,3547457),(936,96718677764131257546350633),(942,1387141674270367764),(945,11437553318590417379350),(950,963850593599782998),(951,3514721),(954,1008886589873487968),(955,3383655),(957,4685909879623765975069),(961,122060220211335),(964,9408979012004332454045),(966,119860459126838),(970,3481969),(974,114855184725738376880095292),(975,35667591791666760671166496),(987,1134992872366907445),(988,1035946125218472070),(990,3137845),(991,77379738971042148947386528),(997,88512699531280),(998,11437661439067005837365),(1001,139104396042404),(1003,1153054010859167904),(1010,122406174444905658178387972),(1011,15101173908),(1049,314470321470415540720478142508),(1055,4686035992508094652447),(1058,1720444882952634419),(1060,1139537163991171100),(1062,117653515976744),(1067,130857387614409),(1069,1144037465621504158),(1071,9371954918370623864980),(1077,9445818464106941522125),(1090,3568538478916091037698768639644746277009375238),(1096,14905446628856040955950),(1101,1148557009039925468),(1102,126457259802711),(1113,11437553330685045284895),(1126,35667591791666760805482528),(1128,51177630760659505729110241412768743430),(1129,140204713017569),(1130,123159933714528),(1135,8523395679379461947524),(1150,119860458913820),(1156,9445872504003532390573),(1178,14093884498192558907423),(1182,3383607),(1184,3416445),(1189,17047535735),(1190,544759509646406076895413289100),(1192,11437373172956055117855),(1193,1153061709319864540),(1195,17114521759),(1196,3383679),(1197,314474553190408551085539557407),(1199,981885336094474395),(1201,1153060609405583580),(1203,1148557007965921468),(1205,37783433354935644281241632),(1207,106113677393950),(1210,1148541614803132575),(1227,999917328266420359),(1232,262472305979671133941301526556),(1234,1387138925356941332),(1235,67103315989372610286764164),(1239,7933005284632488460420),(1243,14765711508),(1246,16979828883),(1248,1044947826982305928),(1249,3416373),(1252,287221736372624968617094840352),(1256,3449209),(1258,15034024023),(1263,11806425149670160670752),(1268,292173496529775496914805170198),(1269,15385147558008279416877),(1270,118207634505758),(1271,38385793119740276106379296),(1274,14765596805),(1283,11437553318590417354790),(1286,16980263117),(1295,11363716799950899028004),(1298,11437512784544503603238),(1299,11437553318590417379366),(1305,14020097521899197399100),(1306,11437373174605322559519),(1311,111225344864159681416273961),(1315,9076870068535266394247),(1319,117661167575183),(1321,11806488200064071442464),(1323,127558516768901),(1324,8855148793948214386743),(1330,93696104744499372399837215),(1331,287221736446443471758726299680),(1333,14020088513050473570349),(1335,7084252354570109820981),(1336,14430011540),(1338,9445818464106941358256),(1339,14093884496544566927454),(1340,419247152002633912475140212972383449022470),(1342,589388335463103144206827516688267554750470),(1348,108203399286036679835312198),(1356,126457259827241),(1357,11437445230550093045801),(1358,1153060609606951100),(1360,9076843046387410083975),(1375,14093884498194169970750),(1376,9297978754048064987190),(1377,9298194926832661831741),(1378,11806425149670295044137),(1380,131954817966121),(1383,1720444884831944766),(1385,7379517371482253041727),(1395,131956832010345),(1396,14698111124),(1405,886403455877045606638934573126),(1406,119860459274312),(1407,1657386792460812368),(1408,1711506404651393084),(1410,1711436585663029340),(1411,14020088509750529458235),(1420,14020088509750529499195),(1421,132506990731428),(1424,1720444884563615838),(1427,572025879132880958),(1431,11806488233050628382752),(1437,118207567093831),(1438,118203875909655),(1440,9298167939327006572692),(1444,119861130395734),(1448,1080973873946370102),(1452,8892371093253386739848),(1455,8228216240753963761694),(1457,108202698242201285109932073),(1482,127558516547717),(1485,11806208975238779346961),(1488,74357424376962982666748038),(1489,14093884491596093440062),(1494,77380144655278989490118816),(1497,135254360244374),(1499,14765711556),(1506,14765670533),(1507,124257968619625),(1514,16980353052),(1520,1013431976714305617),(1523,11363716799951167463444),(1525,1144040762612105321),(1527,1786053),(1533,11806488200064943972400),(1534,109963377303606),(1540,1108007568553951367),(1542,11806353092075787255839),(1543,16980385940),(1544,123155302629472),(1551,940927524376686025993053708338),(1554,139102650998985),(1556,16980263069),(1557,16980304029),(1562,14899929271),(1573,7084369465202650300469),(1575,123158255108150),(1583,8892344050210917433480),(1588,170981977915496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2534192 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ecc26883b10389 0x22b432a80eb186a 0x256416b891705b2 0x18c432b87a10eee) (w 0x7cc00385670c6e 0x12fc00441c584e6 0x22843fe828f0b9a 0x8fc21c82cd0612)) (q (w 0x25044ac88b714d6 0x1e8c3d082350dce 0x196c32b82c90f5a 0x71447d890111ee) (w 0x1c2438567005a 0x1e13986370c62 0x734065806107a1 0x1f7a004c2b9054e))) (q (q (w 0xb3c06e86110176 0xc43b680091142 0xee40b98225129a 0x1ff461489bd017e) (w 0xb0c19d87490e6a 0x1a432b802b0f5a 0x1cdc47b8567097a 0xe3431b863111ce)) (q (w 0xc600382730bae 0x2b9c16182e51001 0x2f1422e80b701de 0x30d461584d107a6) (w 0xcec2eb86310896 0xae01588b481df 0x2d441618c2b0fe5 0x762077c5d701de)))) (q (q (q (w 0x1ffc400844b0a32 0x1cd415380cb1856 0xb0c32b82d90f5a 0xcec2eb86370c62) (w 0x32c0d141c58056 0x30ac3fd82fb13d2 0x2b9c2b3865111d2 0xa3c2eb8637038a)) (q (w 0x1c018802b01de 0x68e2f18c4e81df 0x30440e2c3d308b9 0xb6448281d98442) (w 0x159c2f1844b0346 0x1c07785e311d2 0x2dc00f40ef8062 0xf3c5e2845d0347))) (q (q (w 0xb6447581f38442 0x57a11ac44b0bae 0x7cc284415f890e 0x1dec45a815f046a) (w 0x121c2258c2b0ff6 0xc400385d701de 0xc61258856800f 0x3be2eb855b120a)) (q (w 0x32c075802f1145 0x18c431b8c69005f 0x38406d801e82bf 0x12e0ce804a81b7) (w 0x158c0d7816b0cad 0x3ac48288a30c72 0x8dc1d883bb0196 0xcf446a41f38832))))) (q (q (q (q (w 0x8fe2ea82d2846b 0x2fc22584070469 0x8d600189d511ee 0x1912125c3330c69) (w 0x1512064c45d0192 0x15342e942738c62 0x916225824507a6 0x2fbc5b18525044d)) (q (w 0x30403a87210eee 0x9144868b410156 0x255c102881f04e6 0x1ffc4ea88f70896) (w 0x23da164c537046a 0xb2216bc64d13aa 0x2d02164c5650792 0x2ecc0748c11048a))) (q (q (w 0x1ffc13982c90762 0x15944ab881f0896 0xb5c4ea88f7040a 0x9161e48537046a) (w 0x24341738329027d 0x116c11384c70c52 0x2354006844b17de 0x1ee40f182cd1172)) (q (w 0x112c3ff82451146 0x18e42b28957103e 0xb5c4ea88f7040a 0x361e48537046a) (w 0x243445c83d312cd 0x78e176830905f6 0x2d041d785d3046d 0x22e4027805f14e2)))) (q (q (q (w 0x13e22582211822 0x17e45180eb0471 0x884608890d057a 0x207c3ff804f0896) (w 0x88460881c512ae 0x78c2b5800d120a 0xf244ea88f70896 0x23a2006c2350ffe)) (q (w 0x164a006c00d0006 0x116c25181c58c62 0x8145a080ab17de 0x156448286390006) (w 0x1ffc0f1844b001a 0x17a11cc90d046a 0x13c11082bd1822 0x8d43ff890d0472))) (q (q (w 0x207c225800d0ab2 0x112c0ec400d92ae 0x174c11b8bee809f 0x341e9845b178a) (w 0x80c47b400d8896 0x1e72006c00d00bf 0x15120d0c3af0342 0x3ac47488a30ad6)) (q (w 0x8dc31783030776 0x13c46a890d0832 0x812027c957103e 0x24345a0862f03e6) (w 0x101c02783d30896 0x30c3ff844b03fe 0x3402f806f1172 0x255c02f400d846a)))))) (q (q (q (q (q (w 0x1584139404f903e 0x30c11081e3120a 0xd5a0ecc44b1822 0x18f411a87ff0296) (w 0xebc26541e38666 0x81620388d483e7 0xb4c0f180cb046e 0x112c16788a303b2)) (q (w 0xc47489d511ee 0x8d43ff804f001a 0x22e40068110809f 0x67452b400d809e) (w 0x207a027c2f10a52 0x1bc006890f000e 0x3ec45140079172 0x2fc26387ff059a))) (q (q (w 0x2fbc203845b0156 0x112c03784fb0132 0x2a2434b40fb9172 0x1e84194877712b2) (w 0x198432b85b5028a 0x11ec1d88651120a 0x18dc037863108f2 0x112c2b3800d121e)) (q (w 0x39445c816511d2 0x159c00380fb000e 0xc4003c90b11d2 0x27c0884031801a) (w 0x16d416c881f01ca 0x1e843bb8031120a 0x18dc03786310cae 0x242c00380ef121e)))) (q (q (q (w 0x22e4627800d1172 0xc616688b8800f 0x212c2e9885f134d 0x27e608844b001a) (w 0x243a0ecc44b04b1 0x15ac03786310b12 0x22e4474800d0222 0xbe017881e83c7)) (q (w 0x1c1f5819f0409 0x11e2003cc110896 0xd1c065881f01f6 0xf140d78a9b0582) (w 0x344878637120a 0x1bc01888a3051e 0x23a445c81110ad6 0x8160f187ad0e6a))) (q (q (w 0x207c07280fb08f5 0x1c1028651037a 0x15ac0f187ad0e6a 0xc4006890f0222) (w 0x22e4474844b00de 0x11e43308144800f 0x2a6c19480fb037b 0x3a403780311146)) (q (w 0x1c11089050ac2 0x25bc40f88e90896 0x18c40888c691172 0x1bc006890f0c6e) (w 0x1c11089050ac2 0x3ee45c88e90896 0x112c604825312c5 0x4420f1c59f0a06))))) (q (q (q (q (w 0x158407d83470b4e 0x112c0038221120a 0x243c31b863111d2 0x1bc01888a3001a) (w 0x1e02f80031172 0x5bc19d86110fc1 0x3448787ff07aa 0x2fc3ff4031800e)) (q (w 0x15ac22e82c301f7 0xc61a88e910b6 0x3448781970896 0x5be167881f000e) (w 0xcc32b82d1178d 0x270c02487a30eea 0x257c03e847d027a 0xa34314862b053e))) (q (q (w 0x3448780070c6e 0x2ac31886550dd2 0x31c0fb4033823e 0x15ac48288e90386) (w 0x3042024c90b0ac6 0x241c4678a790072 0x1c17d80ab0c62 0x195c2b48048818f)) (q (w 0x114406389c30f46 0x18dc19483390066 0x1954374800d121e 0xb3c0818631000e) (w 0x8643e9890c8067 0x24141c888e900a2 0x242c2ac85630ad6 0xa6c56286570fc2)))) (q (q (q (w 0x18dc4e187430f46 0xbec318800d121e 0x134461a4049800e 0xcc024807d108a) (w 0x5bc167800d121e 0xce07d80ab000e 0x23a45ac842d11a9 0x158c2b5890b120a)) (q (w 0xcc20340498ad2 0x112c61a81970132 0x1240fc403382de 0x18dc1f482cf032e) (w 0x3ea024c00d121e 0xcec0ff845d00b6 0x12404c881f10b6 0x243c003844b186a))) (q (q (w 0x25643d08741001a 0xce02f80eb0066 0x24140278221013d 0x17c225856b0ac2) (w 0x28ca024c00311d2 0x117448684a302e2 0x1e8c05f8c291282 0x12416186570ffe)) (q (w 0x243c00386370c62 0x207c02f844b001a 0x4fc1e9890c8093 0x243c00386370062) (w 0x15ac02f81ff001a 0x2412018c00311d2 0x2b3c0d784d111be 0x195c3038603140e))))))) (q (q (q (q (q (q (w 0x1d1449e895913a2 0xb4c2b580310e82 0x30c2658107075e 0x18dc425881f0092) (w 0x243c01988a3066a 0x23a402f8007001a 0xf8448240318006 0x1f8446f826500b2)) (q (w 0xb4c0a481630132 0x132c0838407075e 0x243c003884b0186 0x112c01988a3001a) (w 0xc400188e900be 0xf5417d88cc80a3 0x1ffa04fc6310292 0x41c05580bf00fa))) (q (q (w 0x195c3d686e7013e 0x18dc0288631051e 0x243c01988a3066a 0xc409a8007001a) (w 0x1ba404e809880a3 0x2414328804f01da 0x15ac2b385611216 0xc474803100a2)) (q (w 0xb6a018c05f1096 0x1464ac8ba31676 0x34487815f03e5 0x17c072881f0ba6) (w 0x97c11f890c813f 0x24141348563033a 0xf8c48583bb0876 0x18dc1d380ef07be)))) (q (q (q (w 0x1c006890f066a 0x17c07285d30196 0x228c018809f0ab2 0x13c48240338066) (w 0xcc474856b0ac2 0x17c01885d3013e 0xce2258ba08063 0x27e02080451765)) (q (w 0x65c02484070131 0x31e608844b186a 0x1c063836f0399 0x2d45748bee81db) (w 0x3b426581d90eea 0x2e6a05acc110062 0x1eb43ff874905f6 0x15840548657021a))) (q (q (w 0x237c23d89050c3e 0x212c20380490132 0x228c19a86370896 0x1c006890f018e) (w 0x18c403887e10ba6 0xc4035877505a6 0xc4748c11016a 0xf8461482708093)) (q (w 0x1f845938265121a 0x18c030805d03be 0x1464482804300a6 0x1e0c26880410896) (w 0x1140c288a3066a 0x3448780490062 0x2a2003c05f000e 0x2212020c44f05d2))))) (q (q (q (q (w 0xa3c0e380f90b06 0x1cd43a4863b0662 0xbd45f340458dce 0x95c14083e48093) (w 0x2afa029c3850b2e 0x172202fc3390b82 0x254a031c2ff0372 0xad41e784f90102)) (q (w 0x1cd40d786cc8103 0x2a63d087770f5a 0x4c00c801d003d 0x6626084b30027) (w 0xd1c15d822f0151 0x69200ec7ad0e6a 0x21aa01bc909006e 0x5841da40a98ada))) (q (q (w 0x1f5c0528012816b 0x5c00f40a582f6 0x2a6a008c01b0022 0x22b44138017868e) (w 0x4a00dc92b122e 0x12c400940c78fae 0x3b60bd87d70a3a 0xfd4077c4eb0025)) (q (w 0x16dc06340fb82da 0x6642d18b1a818f 0x147425882a28207 0x13bc009410d8a42) (w 0x7a086c549021a 0x23b2035c06100d6 0x91c48f413d82d2 0x34c0da816a82bf)))) (q (q (q (w 0xadc16a4161876e 0x5ec0d441638092 0xf2a0b4c29d00ee 0x8c41bb80f90426) (w 0x29940a98333181a 0xa2c07c88d082d7 0x7ec1d381f682db 0x6fc1dd830500ee)) (q (w 0x27041da416f8bb6 0xeec18280770832 0x6960db88b6830b 0x7220d4c14b0a2d) (w 0x16ac44d41b78492 0x70e31c81c48373 0x1b9c147806d0ce9 0x18f431886570f5a))) (q (q (w 0x65401189a480db 0x19b40d780cd0016 0x6b4373870d1536 0x2e39a828f0c7a) (w 0x9443128047036d 0x65a011c0e3028a 0x1bc44c4047822a 0x6561478468822b)) (q (w 0x4a0dbc2f5160d 0x171c35b82610152 0x201417d85448153 0xf5a0e2c631104a) (w 0x2ac204875d05da 0x71e263840708b6 0xf120e4c4b70025 0x23020ecc661058a)))))) (q (q (q (q (q (w 0x1edc2a2402b8056 0x22b44618827100e 0x121c45a41df8c62 0x37c079801e83ef) (w 0x193423d8c0901bf 0x1ad404041f98896 0x7a040c01103d6 0x121c00641fb8182)) (q (w 0x14f2102c1f909e6 0x14a45f785310332 0x66600885590382 0x13e400985a107fd) (w 0x29d20e0c55903f2 0x1a8c350835f030e 0x15640e0862905ce 0x6ec0fc84f90026))) (q (q (w 0x30c20341878022 0x30ac3fa41bb8896 0x7060a9814d1186 0xbf417d83791219) (w 0x30ac28a88f28427 0x8be50688f28433 0x7e427c80130896 0xb3c0ef4231840a)) (q (w 0x13fc10c8231184a 0x8140fc84f90026 0x13e4278801283bf 0x12ac0e1421983f2) (w 0x11f41de87fb11d6 0x30400f822101d2 0x112c32680ab016e 0x13e413f41c3840a)))) (q (q (q (w 0xbf40e1844b03f2 0x22ec1278898846b 0x1fd40c282cf0956 0x81411a88b51182) (w 0x77e01681df0432 0x2420c2c1850461 0x4c0c28231184a 0x92a048c1f909f2)) (q (w 0xbf411484070156 0x4c45a8ae70332 0x77c04880030c62 0x7e427c84f30896) (w 0xc5af4091840a 0x8140fc868f0122 0xa7403b843e8123 0x23320ccc8f3030b))) (q (q (w 0xb3c1148ad30c7a 0x13fc27988b505fa 0x77e318820503f2 0x92c00f81870451) (w 0x101c0ce80ab016e 0x18c4279844b031a 0x156410288b505fa 0x13e4009818503be)) (q (w 0x1a3c0c28b5f03f2 0x8140fc84f90026 0x4c04881eb0332 0x44410281f909f2) (w 0x112c001822e8123 0x8140fc84f90026 0x6360e18406830f 0x112c56481998432))))) (q (q (q (q (w 0xbf40fc84f90026 0x6760c38205116a 0x13e4009844b0331 0x2a620ccc2fd03f2) (w 0x6740cc809d813a 0x7e427c8013116a 0x29ba0c3c187040a 0xc0c3419985fa)) (q (w 0x81410d41878122 0x13e400981870102 0xc240c6408183f2 0x4c22583a50ff6) (w 0xc10281f909f2 0xc04e40818102 0x4c040856901ee 0x24410281f909f2))) (q (q (w 0xe943fd4081830e 0x112c3478b5f029a 0x7e427c8013040a 0x41c03c81a28123) (w 0xf6c1de8475010e 0x14540a88073085e 0x4c27f8091073a 0x2040a481f909f2)) (q (w 0x7e427c80130376 0x360fc84f3001a 0x1ce36880950559 0x6039800101b1) (w 0x162c2c385f90361 0x28fc1a7875080e7 0xa340f4884480f3 0x21e178852e8103)))) (q (q (q (w 0x142048c0bf1001 0x14619a893d0f9a 0x4a04ac5ab0025 0xc2c5db40d98866) (w 0x1af409580c6829b 0x2afa095c4350b8a 0x119c009415192b2 0x31a0bac6bd02ea)) (q (w 0x12e400940c78d86 0x1ba400941878992 0x676008820c831b 0xe620d1c01106a1) (w 0x443c441bb8022 0x43e008810e8387 0x147a0efc0110621 0x442ab41e98022))) (q (q (w 0x2ee00880ba83d7 0x5d2008c011135d 0xa5a0bac4bd029a 0x7e622586e9079e) (w 0x11e41e7814308b5 0x31a102c0e50896 0x2bc0ed40c782f6 0x125a0edc28f015a)) (q (w 0x8361dd865101d6 0x34e06980cd0da1 0x5360a684bb0025 0x59c0fe83f50b59) (w 0x8a60a68c348433 0x21a117c2fb0755 0x19c0dd40878a52 0x68c5d6405d80ba)))))))) (q (q (q (q (q (q (q (w 0x7ea033c31703be 0x1fe03f80b7816e 0x432025c2eb0095 0x1fc0be410d8d76) (w 0x59c141807118be 0xf4405c806a80ff 0x5a636181688347 0x23a051c14b0145)) (q (w 0x554170408f81e2 0x6ee3f3801281e3 0x4a0efc00311e1 0x7ee05f82250942) (w 0x8c61dc822517dd 0x1f5c0774235817e 0xaac1fc8a1e846f 0x59c11b4239851e))) (q (q (w 0x8fe2438006846f 0x6da122c275100d 0x1b9c318804906e6 0x91e3d189410f5a) (w 0x247c2fc80691179 0x162c2c381b11246 0x92e03488b68493 0xacc1a0813705bd)) (q (w 0x25643d682f50522 0x4de32d86370f42 0x3d2125c24b1201 0x18c41558a790c1e) (w 0x18c40bf82aa81eb 0x74e0e9890082ff 0x22ba01ec03d1205 0x23e2127c8a1001a)))) (q (q (q (w 0x2402128c919001a 0x20a2129c92b001a 0x22da12bc81d001a 0x243a12cc8c5001a) (w 0x22b212fc8f7001a 0x85c0bf4265850a 0x18c4067417f860e 0x18c40688bfa819f)) (q (w 0x3e405e40d185f2 0x1d8c22f8313143e 0x85e17e8631066a 0x167c2a58019006d) (w 0x1af4294856d0fa6 0xde26381c88033 0x72648b86051001 0x243a134c24b11ed))) (q (q (w 0x94c134800d00d2 0x23fc006892884e3 0x4ae09588f084e7 0x96213ac02704d1) (w 0x4ac3fd427184e2 0x9de00682768257 0xa06473800d11e9 0xa16404800d0ff9)) (q (w 0x5fa145c4a90949 0x1e8c4a087ad0dce 0x3ee36180fa82ff 0x29ac080826d14ed) (w 0xfdc4a0877712b2 0x1c8c32b87a30f42 0x18c42eb85b50ab6 0x22ea080c65b0c6e))))) (q (q (q (q (w 0x58a0f0c56303c2 0x1b9c3d1863102fe 0x183c53541638f5a 0xdc4db417f88d2) (w 0x7543978a2484db 0x215c2ed85b3034e 0x144a0d3c3470c6e 0xa362af866d167a)) (q (w 0x8a2148c631183d 0x3ac32a82298266 0x74e0e98006852f 0x4c214dc28318bd) (w 0x34451380f90232 0x1ecc3a48735024a 0x21c2ca80650f76 0xe4415482ab0322))) (q (q (w 0xb4318833505fa 0x240a032c65b051e 0x22dc032812586fa 0x22840e988fb0222) (w 0x4c6167800311fe 0x2dc00f87e70541 0x40c225819d0442 0x19442948063009e)) (q (w 0x7bc276814c80c7 0x18e0318103809e 0x2212098c131000e 0x1cb406880f90232) (w 0xe4409682ab0e86 0xb4318833505fa 0x22ea0cec65b051e 0x112c0ce81ef818e)))) (q (q (q (w 0x5d448b419d9222 0x23e448a88a5033a 0xb3c098890504a2 0x67600188e68263) (w 0x23a214ec1310ace 0x175c14e816f0206 0x2b9a14ec1310ace 0xa7409885d70006)) (q (w 0x9840c280128263 0x1cc432b81811206 0x5a445b82cf1142 0x5a647c802d0c62) (w 0xb416181db00f9 0xcd407c828f0dce 0x18c432b87ad0e6a 0x9862ee88ac830b))) (q (q (w 0x229410b81850391 0x1cd43738941059e 0x18c432b87ad0f46 0x252c12889110262) (w 0x39401741c9801a 0xa7608888b6805f 0x195c14e81810249 0xb3c0b488a10e62)) (q (w 0x18c447c88ff03a6 0x7ba092c131005a 0x18c09289150392 0x32c0d14063824a) (w 0x1cd40c281890ffa 0x18c431b86570f5a 0xb3c450828f0262 0x83c08c816c824b)))))) (q (q (q (q (q (w 0x64401280870b62 0xabc05587e7143e 0xb4318867305fa 0x49c04a4087851e) (w 0x1b9c043890111a6 0x1cc432b87ad0e6a 0x49448182cf1142 0x18c447d88f9053a)) (q (w 0x21e03185d70262 0x21c03185d70205 0x72408888ba80c7 0x18e003808700c6) (w 0x5ec361803f01dd 0x21e0f28182807f 0x2ac05f87b7055d 0x3be242821c812b))) (q (q (w 0xc032848511d9 0x9c16780ef0826 0xe82081c00300c6 0x40c03180030222) (w 0x2a4242820a8207 0x18c16780ee8233 0x293c34f8144824b 0x291c2fe85550a3a)) (q (w 0x192c0b380b7037e 0x184043413189ee 0x59c47a8131020e 0x21e242806280c3) (w 0x322030c0db00c1 0x270c25f8a1f0322 0x1cb43fd81490156 0x28d4045822d064e)))) (q (q (q (w 0xbf404380611036 0x14a417884650c62 0xdbc0278003004e 0x18c00381030232) (w 0xc0138413024a 0x444462406180c6 0x1d43fa40878152 0xaa054c0ab017e)) (q (w 0x1840888003010e 0x2272030c0070206 0x18603180610006 0x2dc0f484070f19) (w 0x112c11082cf03d6 0x184001804f0e6e 0x120c030404f8a6e 0x5ac03040878a6e))) (q (q (w 0x121c14040c98c7a 0x14dc03080870207 0xaa405e82aa8233 0xdc22e40bd8c62) (w 0x19411088f3016e 0x121c39b88ed0896 0x464027853700c2 0x24f40ed404f8006)) (q (w 0x27bc23887410076 0xbec3bd822f06ae 0xa3c016863102b2 0x7da01dc3350c7a) (w 0x14dc03088b702de 0x13e0888087009e 0x2c2032c0e50319 0x23c42f488d1015a))))) (q (q (q (q (w 0x146c28e841f0d6e 0xbf4147802d0c62 0x206c27b81670626 0x1f9438b4087946a) (w 0x128c25f8b190ff6 0x23b40228735010e 0x1e543d18941005a 0x1b9c50f80250f52)) (q (w 0xabc31886570f5a 0x11601388f305fa 0x114002809701f1 0x1cd4476828f005a) (w 0x1eb43738a1f004a 0xbf415786310cae 0x21a002c02711e6 0x1164251860d05ee))) (q (q (w 0x1e5450f800513d6 0x1cd437389410eee 0x1eb43d187a10f52 0x23b414786310cae) (w 0x1601388f305fa 0x59c27587d715f9 0x2ac11840458d6e 0x206c04583270ff6)) (q (w 0xbf40028ae7008a 0x121445a88f511e6 0x18c439b8061000e 0x444013804f049a) (w 0xf440d080da800b 0x2cc06c806b025e 0xee425f867b0a36 0x18c432b87a31282)))) (q (q (q (w 0xbf4339804f049a 0x240c27b8167116e 0x58405e82be808b 0x1cd414782bd0666) (w 0x158432b87ad0dce 0x1f7a043c2fd0c62 0x53c0cd851d02f2 0x1acc46981b90b2a)) (q (w 0x74c48082730052 0x136a014c8f71206 0x3fc00a82730d6e 0x5f408387df00d6) (w 0x13dc0b388b70572 0x48c1bd40159206 0xcac0f889eb0422 0x2b400a80cb054e))) (q (q (w 0x207401280450ffa 0xbf41898087143e 0x1cdc47b80290b9a 0x23ec147802d116e) (w 0x1b9c39a87490f46 0x195c3d487950f5a 0x1412882810ac2 0x444027824d0c62)) (q (w 0x1adc11b40058006 0x1214167889e802b 0x144268003000a 0x137c09189a0800b) (w 0x23342c283fd09c6 0x18c40c78415164e 0xa619a82fd005a 0x31403580db020d))))))) (q (q (q (q (q (q (w 0x59c05f84bf0172 0x20c0e5804a808b 0xa6c14180db01c2 0x3c43ee807100fe) (w 0x23b440d80450ff6 0x20fc0148ae70ac2 0x2ff403083a1009e 0x13c1268483000e)) (q (w 0x4440138413000a 0x46a014c2cf0006 0x1e841fe848d0a16 0x195c0c78415164e) (w 0x18c42b08087119a 0xcd417e88fb005a 0x1447c884d033a 0xa74014804f049a))) (q (q (w 0x18c4000404b8052 0x1d8c373828f005a 0x1cd4002833501f2 0x637e80290f5a) (w 0xee44de80090315 0x34c010873711ee 0x224438986d90002 0x3e412280bd05de)) (q (w 0xcd40c280d10ec6 0x240447d802d116e 0x3f437387490096 0x1e844ac87ad0e6a) (w 0x195c3d48005051e 0xa447c88e70ac2 0x6027824d0c62 0x239c0008069047d)))) (q (q (q (w 0xc014804b1202 0x416782648003 0x85438c40018096 0xcec29380e7026e) (w 0xbf432d802d0c62 0x1e8c4a087ad0e92 0x34243820a800b 0x3e40ed82388013)) (q (w 0x6f403583290126 0x3940b384f5020e 0x10d4129808704ae 0x2412f8277014e) (w 0x964240875d0156 0x11940168919049e 0x195c3d686e70e6a 0x13c006894b0c62))) (q (q (w 0x56a004c0010896 0x151c2fa806b0c3e 0x209c403815d020e 0x11940c2844b012a) (w 0x1eb439a87630196 0x344a586310cae 0x86004804f0002 0x117409684bf0331)) (q (w 0x1b9c3d1865b0152 0x2012014c44b0f5a 0x1172025cc2b02ea 0x84c025809502e2) (w 0x1d8c02880f9017a 0x1e841478335030a 0x195c3d686e70e6a 0x13c006894b0c62))))) (q (q (q (q (w 0x423280630896 0x14624381ec8097 0x1b9c39a82170439 0x121c3d189410f5a) (w 0x1e844ac805100e6 0x344a586310cae 0x42328009009e 0x2dc27d899680c3)) (q (w 0x1fa43fd826d11fa 0x1b9c0108c2b038e 0x61403084870896 0x1d8c065821f08ca) (w 0x14419a87ad0e6a 0x195c3d089590012 0x13c006894b0c62 0x167c0e240218002))) (q (q (w 0x128c10d8c2b0d16 0x1c7c13784230a22 0x75407e88330dbe 0x32416c8c0d09ba) (w 0xbbc01081350382 0x32c05e821f05da 0x3443b180f904fa 0xb41478335030a)) (q (w 0x1b9c39a87490f52 0x121c3d5876f0f5a 0x1e844ac805100e6 0x344a586310cae) (w 0x42328009009e 0x86243821d00c2 0x4241d88afb1155 0xb0c309881303fa)))) (q (q (q (w 0x2ac3f98c4b0556 0x12c45684351856 0x1e843bb87ad0dce 0x344a586310cae) (w 0x11940318009009e 0x12e01080070002 0xff419d8005164d 0x111c31882fd0cf2)) (q (w 0x163d189410cb6 0xca41e881170fe5 0x13d41e281d90f06 0x204c0fe80e502ce) (w 0x12c10b805f000a 0x1b9c39a802d00e6 0x25643d189410f5a 0x252c31886570f42))) (q (q (w 0x18c004804f001a 0x8400380a708ca 0x4a42e240058002 0xac01488c3086a) (w 0x1c05380051132 0x18c432b80090042 0x13c000800d1296 0x2609588e8800b)) (q (w 0x23ca010c4670431 0x13c28780299856 0xae2b080030002 0xaa025c849122d) (w 0x12c00084650076 0x4232804f0076 0x1dc018402b800a 0xc00488f28063)))))) (q (q (q (q (q (w 0xac031855b0ac2 0x26002800108ca 0x11c401285a90911 0x52c53381b5019a) (w 0x2417d853b13d2 0x344a5802d0c62 0x158419a828f009e 0x4232802b00c6)) (q (w 0x29c0184009800a 0x1af401040258002 0x23cc57388e91036 0x18c2b08009004a) (w 0x4232804f0056 0xc0464009800a 0x2402780050043 0x22ec2b081ec8013))) (q (q (w 0x14004804f0057 0x2afc3de80bc8013 0xbf40da85390596 0x8f2018c335051e) (w 0x244072815d0a8e 0xec01888211002 0x252c232873b03a2 0x140278001001a)) (q (w 0x26c47440318012 0x158402780250a1e 0x12e000846500c6 0x14ec3a0853902a1) (w 0x344a5804b00b6 0x18c19a82fd009e 0x23a2025c00108ca 0x1f72022c81b008a)))) (q (q (q (w 0x11428780f100fe 0x23a4476881b01ca 0x1584025802515ce 0x1194027803100c6) (w 0x8400480050002 0x13c0158005009e 0xc5f54009800a 0x3402780050012)) (q (w 0x201a000c1110002 0x2002c7ff0bc6 0xbec53c4001859e 0xb4318807314a6) (w 0x1eb437387490002 0x2004c7a112b2 0x114c0084021839a 0x140c42d849b13ea))) (q (q (w 0x2411d4011986a 0xcf412a845d0156 0x34232850310b6 0x132004c0390896) (w 0x30d42fa86f10272 0x1ba400980331766 0x9632a80eb0896 0x1edc0a18bd508b5)) (q (w 0x9405582ab00fa 0x27c040800906ce 0x1b9c3188033050e 0x112c5d987a112b2) (w 0x30d4268865501d6 0x9fa004c7ad0006 0x2dc42f80258dd2 0x195c0068009040e))))) (q (q (q (q (w 0x112c61a86310c6e 0x144010865501d6 0x440814009800e 0x119407586551766) (w 0x2fc008c00d121e 0x1eb419b8a7c8057 0x11bc01c8657119a 0xb4318844b016e)) (q (w 0x6c4075800d0002 0xbec05584650572 0x54c008802b050a 0x34487846504ae) (w 0x1ba4225827e8023 0x2423282590022 0x46010865501d6 0x1e7c3d6823314f9))) (q (q (w 0x11bc01c8657119a 0xb4318844b016e 0x6c4075800d0002 0xbec05584650572) (w 0x4405f828502b2 0x11940048259121e 0x82004c021001a 0x2004c009052e)) (q (w 0xbcc085401180f6 0x1b406683690cc6 0xa3c1a381ad057e 0x1eb439a87a3005a) (w 0x431886370cae 0x14640018a988057 0xc607480010896 0x284014c0290ff5)))) (q (q (q (w 0x23a4140889f0076 0x15a42b584650006 0x29c01dc0010ac6 0x6405088f2808b) (w 0x2b2454c8281113e 0x15ac232803b008a 0x2400085630ad2 0x1dec0e880288033)) (q (w 0x23a2014c4650502 0x195440d80290452 0x4001856b01d6 0x4a014c0190012) (w 0x2b2401486e9013a 0x195400080090006 0x226200cc01901d6 0x231440a820d034e))) (q (q (w 0x22e42b188bb001a 0x22d42b488c103c2 0x6400080090ad6 0xa417180648053) (w 0x230445d85290ca2 0x15a42b18019116a 0x2600080090ad6 0x24144518017103d)) (q (w 0x200200bc00104be 0x1cd414640198056 0x195c3d087770f5a 0xa62da80010c62) (w 0x186430f81051539 0x3cc05b8033003e 0x433680cb03c6 0x178c3d68735001a))))))))) (q (q (q (q (q (q (q (w 0x1afc0cf844b1852 0x62019c0030012 0x30a401988211222 0x6c31886570896) (w 0x135c32b87ad0e6a 0xce0008631001a 0xca40de84f5047d 0x447989171536)) (q (w 0x3943d687350006 0x19a01dc00902ca 0x1afc0b2845d0252 0x24225803b006e) (w 0xcc31886570077 0x19d2019c00d09ae 0x6b400583430326 0x30ac142803b04ae))) (q (q (w 0x248c48c82531536 0x1cd4232802d0066 0x135c32b87ad0dce 0xa3c0008631001a) (w 0x256400181e68067 0xee31886570f42 0x119401d80c7002d 0x195c3d687350012)) (q (w 0xcc318800d09ae 0xa641f982b68077 0x1c6427d828b0026 0x9e4194833f037a) (w 0x18c40d78a9b09b2 0x1e844ac8003005a 0x415286e7032a 0x39432d87ad0e6a)))) (q (q (q (w 0x141c121800902ca 0x128c14c40458006 0x2fbc1f9845b056e 0xcfc0de84fb0132) (w 0xc3188a9b0652 0x415286e7032a 0x59407287ad0e6a 0x12e022844b0012)) (q (w 0x11402580fb1209 0xcc01d85d70012 0x18c400684d70cae 0x29c418482228077) (w 0x6f427d8bef0522 0x1eb43738003001a 0x240b287a31282 0x95c0658329008b))) (q (q (w 0x2464005866d1536 0xcc0ca803b1246 0x1eb4373873508ca 0x18c400684d70cae) (w 0x2962019c28f0002 0x1eb439a8a9b0052 0xee00086310cae 0x30ac01d80191041)) (q (w 0x6c2f18017027a 0x1cd4001800908ca 0x195c3d487950f5a 0x4318800d09ae) (w 0x131c1d940178066 0x249c0de84fb0026 0xc54d80290652 0x18c432b87ad0e6a))))) (q (q (q (q (w 0x240b280e50002 0x245c2f1823e8033 0x2400b801911d6 0xcc00684d70006) (w 0xfcc19e8012802f 0x1384066805304d6 0x6b440082a709ce 0x24540158347126a)) (q (w 0xb401d88211222 0x1e844ac87a31282 0x1cd41528033051e 0x135c32b87ad0dce) (w 0x196c0008631001a 0xa40254019802e 0x8fa00dc6310cae 0x4b418488010136))) (q (q (w 0xc47587a30896 0x5c32d80190036 0x18c400684d70cae 0x6542438270802f) (w 0x241b784650016 0x3447a89230dce 0x7e2005c0010006 0x94c10281bd08e6)) (q (w 0x240b2800308ca 0xca40058257008a 0x24643368a9b0196 0x11941478033002e) (w 0x135c32b87ad0e6a 0x2e0008631001a 0x241b78261047d 0x5e0058003113e)))) (q (q (q (w 0x66001800b03e9 0x2400c80c71145 0x22bc00b81011156 0x22944538813001a) (w 0x1c8c455401b8016 0x1efc0de86c30652 0x6445181fd09ea 0x229400688af0006)) (q (w 0x6c0b280e50016 0xc32005c0170012 0x112c11080b710be 0x37c00bc00b001a) (w 0x141c005844b0442 0x6e07280248033 0x88405b86510032 0x1bb200cc00b0896))) (q (q (w 0x1334002402581e6 0x4c41384bb0056 0x5c27685e30492 0x195c3d08959061a) (w 0x2c318800d09ae 0x1194004836f04e2 0x178c33740058032 0x14065802f054e)) (q (w 0x241b7846504e2 0x135c32b87ad0e6a 0x1600c8631001a 0x207c00bc1330299) (w 0x194418684d103ba 0x37c00280190016 0x16005844b0442 0x9432880170619)))))) (q (q (q (q (q (w 0x34232800504be 0x2dc00d80190016 0x2c328844b0442 0x360638008800b) (w 0x2c22582210455 0x1400c88a3001a 0x2fba002c009059a 0x7c113800983d2)) (q (w 0x14a42ac803101e6 0xc00080051532 0x20740138826800b 0x140d5400b800a) (w 0x5e0028682801b 0x1400b80270349 0x86a00bc02106de 0xdbc1348275090a))) (q (q (w 0x5e0108017000a 0x87400284851141 0x6e001881a8033 0xfc26881dd1039) (w 0x9600286c301da 0x10e418482310ff9 0x34003802511fe 0x195c3d686e70b9a)) (q (w 0x5da012c0050c62 0xc2414284a1029e 0x240c01e86bb0872 0x1eb437385cd004a) (w 0x1c1b786310cae 0x6a012c005001a 0x121407b8029807e 0x1cd4459800d000e)))) (q (q (q (w 0x9431886570f5a 0xc0fd87fa8057 0x2b4057846c805f 0xb4318807500da) (w 0xa3c06b86e70f42 0xc63d687350002 0xbe0188485005d 0x2bfc25184d117c1)) (q (w 0xac0178b051642 0x1e844ac87a31282 0x18c432b87a90f2a 0x94006800702f6) (w 0x1b0c052820a8057 0x1214012402f81ee 0x1439880170042 0xac0068007005e))) (q (q (w 0x1439880170042 0x1f9c25787fa805f 0x43447580b5096a 0x12140bd820b0d76) (w 0x254406a83290cda 0x943d686e70e6a 0x195c01785d70056 0x3400380010c62)) (q (w 0x5c00287310042 0x25d408685fc805f 0x12140bd801b0416 0x1c0158025005e) (w 0x143988021001a 0x22200bc019002e 0x91c05584a30752 0x1b9c3188049036e))))) (q (q (q (q (w 0x663d189410f5a 0x8600281d311fd 0x9600281ab000d 0x16740058361021d) (w 0x70a005c0170c62 0xb1c005890306c6 0x2ec1e887df0086 0x187431580dd003e)) (q (w 0x30a41128733001e 0x5cc05f83b90172 0x99c48084bd002e 0x8400080050496) (w 0x3d2005c0250a0e 0x303c05580b70072 0x1eb43d086e712b2 0xb431886370cae))) (q (q (w 0x8448088fb0002 0x2c3fe82fb0a0e 0x2e00280250496 0x240c09381b91691) (w 0x240401284bd0016 0x8d43fe400b800a 0x932007c005004a 0x86002834d06fa)) (q (w 0x2ac012c7e71691 0x12b440e8163081e 0xc2420a82c3006a 0x25643d687490016) (w 0x10f431886570f42 0xc01080110fbe 0x23fc0068007001e 0x5e43eb402b800a)))) (q (q (q (w 0x240c35b8371029e 0x8400887df0056 0x34003800f0006 0x19e2010c00511fe) (w 0x250437782ab00ae 0x1d1c30586091386 0x55421380590e86 0xc24318840b0022)) (q (w 0x4133800b001e 0x256406783208023 0x129c274871b0dce 0x16643d687a10242) (w 0x6a420a81470b2e 0x240c13186570f3e 0x23ec0168631069a 0x3c1848673000a))) (q (q (w 0xae00082670016 0x107c05b840f0049 0x640118079011e 0x1d243ca836509ee) (w 0x1eb43d48047103a 0xae431886570352 0x3c08f88fb002e 0x1f7c0bc82670bae)) (q (w 0x400188e70022 0x1a3c00280070016 0xbe00680210056 0x1174083844f00b9) (w 0xebc05584a301ba 0x250429982ab0cf2 0x1d0c0c885951386 0x18c41bd89c912d6))))))) (q (q (q (q (q (w 0x2dc57480248063 0xd9427b808f0282 0xc40a5881d01c6 0x182c304824d0a52) (w 0x1f7c0bc802b005e 0x99c00188e70022 0x400680070042 0xc2408f8017000a)) (q (w 0x1402a800b001e 0x3e101800b802e 0x2c0018293046a 0x8616681ec8023) (w 0x9600580270435 0x4841008b2f056d 0x105401a84ad02c6 0x25643d687490482))) (q (q (w 0x2c31d86570f42 0xae18480010c62 0x4c04281b311d5 0x2ac0e784ef0b66) (w 0xaa423f86a90d4e 0xe7c307865900fa 0xcdc12e86d50f02 0x4fc0d4832d0652)) (q (w 0x1b9c35b80150036 0x57c3d087770f5a 0x82c32780271282 0x3c16681ed0056) (w 0x1e8c00880250612 0x18c4005863b0cae 0x560ef80170002 0xd40a3832f04f5)))) (q (q (q (w 0x25640168241082a 0x1d243a883090f42 0x2c31d86570f5a 0xae00082670c62) (w 0x6403c85fd17c1 0x82c27b80230226 0x6a40a4801b0056 0x1d4413389df0652)) (q (w 0x1e543a480170572 0x5fc00785d70f52 0x2c0400a87ad0dce 0x250400880250612) (w 0x431d86570f46 0x84318800b004e 0x2e0058485002e 0x15ac00280030239))) (q (q (w 0x672007c0010016 0x4005856b000a 0x20fc01481ec8023 0x2a641be820b0142) (w 0x158c2b480031592 0x2c2b5800f0436 0x3400380110002 0x12d40444015800a)) (q (w 0x256c3fd84a3017e 0xbf400886310146 0x5410e82cd03da 0xdf4105800f0436) (w 0x140018a991592 0x46000800b0ad6 0x2e5400f829f0081 0x3c2ac81071542))))) (q (q (q (q (w 0x194c2948ac906fa 0x87407180031532 0x4400d8167002a 0x1c000800b0ad6) (w 0x13aa002c005001a 0x291c5f7831f0bde 0x1406080b7044e 0x194c008801b02ce)) (q (w 0xc5648a990a52 0x87400680070ab2 0x4005856b002a 0x7fa002c2d30003) (w 0x2e000858d006e 0x30c39b8c0f000d 0x400580030b1a 0x15ac0c387fa8017))) (q (q (w 0x3600081ff0006 0x1f2c24e89ed04b5 0x2c9c0ab84d109ba 0x196c3178449001a) (w 0x2c0f980030186 0x1cdc19a86430002 0xa22006c003000a 0x34028400f8652)) (q (w 0x24141588ac2801b 0x105432b84d10276 0x190c3398a99164e 0x46000862f066a) (w 0x112c1108009003d 0x2600081f30996 0xc0ff84a30022 0x6ea008c0010016)))) (q (q (q (w 0x4447b80158ae6 0x400680c3000a 0x59c00781bc8023 0x744f6881508f2) (w 0x15cc0a686571176 0x18bc2b581f30012 0x440f688b71172 0x14321800b001a)) (q (w 0x4a004c0010006 0x30c00a400d8ae6 0x41048007001f 0x26000806f0012) (w 0x32001c0030205 0xc12f87e70002 0x2424180010186 0x1c000800e8007))) (q (q (w 0x65c10e40038006 0x2b0414a40078002 0x19cc08a824f0986 0x112c15882970002) (w 0x1c11f856b0016 0x75a002c001000a 0x65a002c0050002 0xc00240018002)) (w 0x1400180ee800b 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h76 h92 h103 h106 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2534192 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3954,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1064 85),(R u101 Z1933 101),Z2911⟩,⟨⟨Z332,Z4035,Z332,Z332⟩,Z1226,Z2222,Z3192⟩,⟨⟨(R u76 Z602 76),Z4131,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1515,(R Z2430 u103 103),Z3500⟩,⟨(R u21 (R u1 Z836 1) 21),(R u92 Z1639 92),(R Z2698 u124 124),Z3810⟩⟩,⟨⟨⟨Z35,Z3974,Z35,Z35⟩,(R u85 Z1106 85),Z2025,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1280 121),Z2325,Z3247⟩,⟨⟨Z684,Z4159,Z684,Z684⟩,Z1548,(R Z2486 u108 108),Z3563⟩,⟨(R u114 Z928 114),Z1751,(R u114 Z2791 114),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3993,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1154,(R Z2060 u103 103),(R u57 Z3011 57)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4075,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R Z1365 u28 28),Z2369,Z3306⟩,⟨Z773,Z1569,Z2618,Z3614⟩,⟨Z980,Z1811,Z2824,Z3882⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4016,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1195,(R (R u106 Z2168 106) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z543 76),Z4100,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1475 85),Z2398,Z3331⟩,⟨Z807,Z1596,(R u60 Z2655 60),Z3722⟩,⟨(R u92 Z1020 92),(R Z1869 u108 108),Z2875,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1069 85),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨⟨Z379,Z4040,Z379,Z379⟩,Z1230,(R u44 (R (R Z2245 u12 12) u42 42) 44),(R Z3207 u122 122)⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,Z1519,(R u44 Z2436 44),Z3510⟩,⟨(R u85 (R u65 Z862 65) 85),(R u92 Z1651 92),(R u37 (R u21 Z2719 21) 37),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),Z2033,(R u121 Z2943 121)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,(R Z1310 u28 28),Z2343,Z3260⟩,⟨⟨Z703,Z4164,Z703,Z703⟩,Z1553,(R u121 (R u114 Z2516 114) 121),Z3570⟩,⟨Z941,(R u114 (R u106 Z1755 106) 114),Z2795,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3999,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R Z2086 u42 42),(R u57 Z3015 57)⟩,⟨⟨(R u106 Z505 106),Z4080,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1421 92),(R u106 Z2373 106),(R Z3316 u124 124)⟩,⟨Z777,Z1573,Z2626,Z3619⟩,⟨Z985,Z1818,Z2839,Z3886⟩⟩,⟨⟨⟨Z180,Z4020,Z180,Z180⟩,Z1201,(R u44 Z2177 44),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z547 76),Z4105,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1493 85),Z2404,Z3341⟩,⟨Z811,Z1601,(R u60 Z2665 60),Z3746⟩,⟨(R u92 Z1030 92),(R u101 Z1891 101),(R Z2885 u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3225⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,Z1536,(R Z2459 u64 64),Z3519⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),Z2051,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4065,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1314 u28 28),(R u106 Z2356 106),Z3292⟩,⟨Z720,Z1558,(R (R u114 Z2591 114) u122 122),Z3577⟩,⟨Z946,Z1765,Z2803,Z3868⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z528,Z4086,Z528,Z528⟩,(R u92 (R u76 Z1432 76) 92),Z2382,Z3321⟩,⟨Z786,Z1582,Z2642,Z3665⟩,⟨Z993,Z1848,(R Z2855 u103 103),Z3899⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4025,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1214,Z2196,Z3155⟩,⟨⟨Z555,Z4110,Z555,Z555⟩,Z1504,Z2412,Z3408⟩,⟨(R u76 Z815 76),Z1608,(R u114 Z2677 114),Z3763⟩,⟨(R u21 Z1045 21),(R (R u101 (R Z1904 u69 69) 101) u103 103),Z2900,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4050,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u101 Z2316 101),(R Z3234 u64 64)⟩,⟨⟨(R Z668 u69 69),Z4153,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1542,(R Z2482 u108 108),Z3525⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1703 65) 101),Z2768,Z3833⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u21 Z1141 21),Z2055,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u106 Z492 106),Z4070,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1341,(R u106 Z2362 106),Z3299⟩,⟨Z760,Z1562,Z2601,Z3596⟩,⟨Z969,Z1782,Z2813,Z3876⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,Z1189,(R u106 Z2161 106),Z3105⟩,⟨⟨(R Z534 u12 12),Z4094,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1449 21),Z2390,Z3326⟩,⟨Z793,Z1588,Z2647,Z3690⟩,⟨(R Z1013 u28 28),(R Z1865 u108 108),Z2860,Z3904⟩⟩,⟨⟨⟨Z286,Z4030,Z286,Z286⟩,Z1220,(R Z2218 u108 108),(R Z3181 u64 64)⟩,⟨⟨(R u76 Z592 76),Z4126,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1511,Z2420,Z3428⟩,⟨(R u76 Z821 76),(R (R Z1631 u28 28) u64 64),(R u114 Z2685 114),Z3786⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2907,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1065 85),(R u101 Z1934 101),(R u57 Z2915 57)⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,Z1227,(R u60 (R u44 Z2229 44) 60),Z3198⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4132,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1516,(R Z2432 u103 103),Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),(R u92 Z1643 92),Z2700,Z3814⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),Z2026,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2329,Z3257⟩,⟨⟨Z687,Z4160,Z687,Z687⟩,Z1549,(R Z2487 u108 108),Z3564⟩,⟨(R u114 Z929 114),(R u114 (R u106 Z1752 106) 114),(R u114 Z2792 114),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R Z2061 u103 103),(R u57 Z3012 57)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4077,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R Z1366 u28 28),Z2370,Z3310⟩,⟨Z774,Z1570,Z2619,Z3615⟩,⟨Z982,(R Z1813 u103 103),Z2829,Z3883⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4017,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1197,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z544 76),Z4101,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u85 Z1481 85),Z2399,Z3333⟩,⟨(R u76 Z808 76),Z1597,(R u60 Z2656 60),Z3724⟩,⟨Z1022,(R Z1870 u108 108),(R Z2880 u64 64),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,Z1231,Z2276,(R Z3209 u122 122)⟩,⟨⟨Z621,Z4137,Z621,Z621⟩,Z1520,Z2439,Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),Z1656,(R u37 (R u21 Z2720 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),Z2048,(R u121 Z2944 121)⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,(R Z1311 u28 28),Z2345,Z3261⟩,⟨⟨Z709,Z4167,Z709,Z709⟩,Z1554,(R u114 Z2586 114),Z3572⟩,⟨Z943,(R u106 Z1756 106),(R u114 Z2796 114),Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3036 121)⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,(R u92 (R u76 Z1423 76) 92),(R u106 Z2374 106),Z3317⟩,⟨Z780,Z1574,Z2627,Z3620⟩,⟨Z988,(R u44 Z1823 44),Z2841,Z3896⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4021,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1202,Z2181,(R u121 Z3143 121)⟩,⟨⟨(R u76 Z548 76),Z4107,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1496,Z2406,Z3351⟩,⟨Z812,Z1602,(R u60 Z2667 60),Z3752⟩,⟨(R u92 Z1033 92),(R u101 Z1892 101),Z2887,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),Z1957,(R u57 Z2927 57)⟩,⟨⟨Z406,Z4046,Z406,Z406⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3228⟩,⟨⟨Z657,Z4149,Z657,Z657⟩,Z1537,Z2464,Z3521⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3985,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),Z2052,(R u57 Z2953 57)⟩,⟨⟨(R u76 Z486 76),Z4066,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 Z1325 92),Z2358,Z3293⟩,⟨Z723,Z1559,(R (R u114 Z2592 114) u122 122),Z3578⟩,⟨Z954,Z1771,Z2806,Z3873⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z1182,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,(R u92 (R u76 Z1434 76) 92),Z2385,Z3322⟩,⟨Z787,Z1583,Z2643,Z3666⟩,⟨Z995,Z1850,(R Z2856 u103 103),Z3900⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4027,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1215,Z2213,Z3158⟩,⟨⟨Z556,Z4112,Z556,Z556⟩,Z1506,Z2414,Z3412⟩,⟨(R u76 Z816 76),Z1614,Z2679,Z3769⟩,⟨(R u21 Z1046 21),Z1905,Z2903,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u101 Z2317 101),(R Z3235 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4154,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1545,(R Z2483 u108 108),Z3540⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1704 65) 101),(R Z2776 u50 50),Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),Z2056,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u76 Z496 76),Z4072,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1362 u28 28),(R u106 Z2366 106),Z3300⟩,⟨Z768,Z1563,Z2613,Z3606⟩,⟨Z970,Z1799,Z2814,Z3879⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4013,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1191,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z539 76),Z4095,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u21 Z1458 21),Z2391,Z3327⟩,⟨Z797,Z1589,(R u60 Z2652 60),Z3703⟩,⟨(R Z1014 u28 28),(R Z1866 u108 108),Z2863,Z3905⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,(R Z2219 u108 108),(R Z3182 u64 64)⟩,⟨⟨(R u76 Z593 76),Z4127,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1512,Z2421,Z3488⟩,⟨(R u76 Z822 76),(R (R Z1632 u28 28) u64 64),(R u114 Z2686 114),Z3787⟩,⟨(R u85 Z1060 85),(R u37 Z1909 37),Z2908,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3957,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u101 Z1935 101),(R u57 Z2916 57)⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4037,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1228,(R u60 (R u44 Z2231 44) 60),(R Z3205 u122 122)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4134,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1517,(R Z2434 u103 103),Z3508⟩,⟨(R u21 (R u1 Z847 1) 21),(R u92 Z1649 92),(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3977,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2028,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4058,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2332,Z3258⟩,⟨⟨Z689,Z4161,Z689,Z689⟩,Z1550,Z2488,Z3566⟩,⟨Z930,(R u106 Z1753 106),Z2793,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3997,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),Z2064,(R u57 Z3013 57)⟩,⟨⟨(R u106 Z503 106),Z4078,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1375 92),Z2371,(R Z3312 u124 124)⟩,⟨Z775,Z1571,Z2620,Z3616⟩,⟨Z983,(R Z1814 u103 103),Z2830,Z3884⟩⟩,⟨⟨⟨Z177,Z4018,Z177,Z177⟩,Z1199,Z2170,(R u121 Z3132 121)⟩,⟨⟨(R u76 Z545 76),Z4102,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1487 85),Z2401,Z3337⟩,⟨(R u76 Z809 76),Z1598,Z2657,Z3726⟩,⟨(R u92 Z1023 92),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3962,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,Z1235,(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨⟨Z645,Z4139,Z645,Z645⟩,Z1527,(R u44 Z2440 44),Z3515⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,(R u101 (R u85 Z2736 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),Z2049,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,(R Z1312 u28 28),Z2349,Z3262⟩,⟨Z715,Z1556,(R (R u114 Z2588 114) u122 122),Z3574⟩,⟨Z944,(R u114 Z1757 114),(R u114 Z2797 114),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3037 121)⟩,⟨⟨Z524,Z4084,Z524,Z524⟩,(R u92 (R u76 Z1426 76) 92),Z2375,Z3318⟩,⟨Z781,Z1577,Z2639,Z3661⟩,⟨Z989,(R u44 Z1827 44),Z2850,Z3897⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4022,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1203,Z2183,(R u121 Z3144 121)⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,Z1500,Z2409,Z3359⟩,⟨Z813,Z1604,(R u114 Z2674 114),Z3756⟩,⟨Z1038,(R u101 Z1898 101),Z2888,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),(R u101 Z2311 101),(R Z3232 u64 64)⟩,⟨⟨(R Z665 u69 69),Z4150,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1539,Z2470,Z3522⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),Z2753,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2053,Z2999⟩,⟨⟨(R u76 Z488 76),Z4067,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1331,Z2359,Z3294⟩,⟨Z724,Z1560,(R (R u114 Z2593 114) u122 122),Z3579⟩,⟨Z956,Z1773,Z2811,Z3874⟩⟩,⟨⟨⟨Z147,Z4008,Z147,Z147⟩,Z1187,(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨Z531,Z4090,Z531,Z531⟩,(R u92 (R u76 Z1437 76) 92),Z2388,Z3323⟩,⟨Z791,Z1586,Z2644,Z3668⟩,⟨(R Z1010 u28 28),Z1851,(R Z2858 u103 103),Z3901⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,Z1216,Z2214,(R Z3179 u64 64)⟩,⟨⟨Z557,Z4113,Z557,Z557⟩,Z1507,Z2415,Z3418⟩,⟨Z818,(R (R Z1628 u28 28) u64 64),Z2680,Z3773⟩,⟨(R u21 Z1049 21),(R u37 Z1906 37),Z2904,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4052,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1274 121),(R u101 Z2320 101),(R Z3236 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4155,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1546,(R Z2484 u108 108),Z3545⟩,⟨(R u114 Z925 114),(R u106 Z1749 106),(R Z2778 u50 50),Z3839⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),Z2057,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u76 Z497 76),Z4073,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1363 u28 28),(R u106 Z2367 106),Z3304⟩,⟨Z771,Z1565,Z2615,Z3610⟩,⟨Z971,Z1800,Z2815,Z3880⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4014,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1193,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z541 76),Z4096,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1462 21),Z2392,Z3328⟩,⟨(R u76 Z804 76),Z1591,Z2653,Z3716⟩,⟨(R Z1015 u28 28),Z1867,Z2866,Z3906⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4033,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,(R Z2220 u108 108),Z3183⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4128,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1513,Z2424,Z3491⟩,⟨Z823,(R u92 Z1637 92),(R u114 Z2689 114),Z3789⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),Z2909,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3959,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u101 Z1936 101),(R u57 Z2918 57)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4038,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1229,(R u60 (R u44 Z2240 44) 60),(R Z3206 u122 122)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4135,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1518,Z2435,Z3509⟩,⟨(R u21 (R u1 Z849 1) 21),(R u92 Z1650 92),(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩,⟨⟨⟨Z61,Z3979,Z61,Z61⟩,(R u85 Z1109 85),Z2030,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1309 u28 28),Z2339,Z3259⟩,⟨⟨Z698,Z4163,Z698,Z698⟩,Z1552,(R Z2511 u50 50),Z3568⟩,⟨Z936,(R u114 Z1754 114),Z2794,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1158 85),(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨(R u106 Z504 106),Z4079,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1393,(R u106 Z2372 106),(R Z3313 u124 124)⟩,⟨Z776,Z1572,Z2625,Z3617⟩,⟨Z984,(R Z1817 u103 103),Z2837,Z3885⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4019,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1200,(R u44 Z2175 44),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z546 76),Z4104,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1490 85),Z2402,Z3339⟩,⟨(R u76 Z810 76),Z1600,(R u60 Z2664 60),Z3742⟩,⟨(R u92 Z1026 92),(R u101 Z1890 101),(R Z2884 u64 64),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R u57 Z1239 57),(R u37 Z2281 37),Z3211⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,Z1530,(R u44 Z2448 44),Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,Z2050,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z476,Z4064,Z476,Z476⟩,Z1313,(R Z2351 u42 42),Z3263⟩,⟨Z719,Z1557,(R (R u114 Z2589 114) u122 122),Z3575⟩,⟨Z945,(R u114 (R u106 Z1758 106) 114),(R u114 Z2798 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3038 121)⟩,⟨⟨Z525,Z4085,Z525,Z525⟩,(R u92 (R u76 Z1428 76) 92),Z2379,Z3319⟩,⟨Z785,Z1579,Z2641,Z3663⟩,⟨Z990,Z1845,(R Z2853 u103 103),Z3898⟩⟩,⟨⟨⟨Z183,Z4024,Z183,Z183⟩,Z1205,Z2188,(R u121 Z3150 121)⟩,⟨⟨Z554,Z4109,Z554,Z554⟩,Z1501,Z2411,Z3395⟩,⟨(R u76 Z814 76),Z1606,(R u114 Z2676 114),Z3762⟩,⟨(R u21 Z1044 21),(R u101 Z1901 101),Z2893,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u57 Z2929 57)⟩,⟨⟨Z429,Z4049,Z429,Z429⟩,(R u57 Z1251 57),(R u101 Z2313 101),(R Z3233 u64 64)⟩,⟨⟨(R Z666 u69 69),Z4152,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1541,Z2471,Z3524⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1698 65) 101),Z2767,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2054,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4069,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R Z1339 u122 122),(R u106 Z2361 106),Z3298⟩,⟨Z728,Z1561,Z2594,Z3591⟩,⟨Z959,Z1775,Z2812,Z3875⟩⟩,⟨⟨⟨Z153,Z4009,Z153,Z153⟩,Z1188,(R u106 Z2150 106),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R (R u92 Z1442 92) u124 124),Z2389,Z3325⟩,⟨Z792,Z1587,Z2646,Z3670⟩,⟨(R Z1011 u28 28),Z1854,Z2859,Z3903⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4029,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1217,(R Z2217 u108 108),(R Z3180 u64 64)⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,Z1510,Z2418,Z3427⟩,⟨Z819,(R (R Z1629 u28 28) u64 64),Z2683,Z3784⟩,⟨(R u21 Z1053 21),(R u37 Z1907 37),Z2906,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1105 85),Z2011,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4053,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3246⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1547,Z2485,Z3546⟩,⟨(R u114 Z927 114),(R u114 Z1750 114),(R u114 Z2790 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R Z2058 u103 103),(R u57 Z3010 57)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4074,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R Z1364 u28 28),(R u106 Z2368 106),Z3305⟩,⟨Z772,Z1566,Z2616,Z3613⟩,⟨Z972,Z1801,Z2823,Z3881⟩⟩,⟨⟨⟨Z174,Z4015,Z174,Z174⟩,Z1194,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z542 76),Z4099,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1470,Z2394,Z3330⟩,⟨Z805,Z1592,Z2654,Z3719⟩,⟨(R u92 Z1017 92),(R Z1868 u108 108),Z2872,Z3908⟩⟩,⟨⟨⟨Z331,Z4034,Z331,Z331⟩,Z1223,(R Z2221 u108 108),(R Z3184 u64 64)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4129,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1514,Z2427,Z3495⟩,⟨Z830,(R u92 Z1638 92),Z2692,Z3792⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),Z2910,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
