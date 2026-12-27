import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 6241787981) (lf 9445818464107210014928)) (node (node (lf 95118293082253) (lf 16107503728) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622097) (lf 1761367) (lf 141304358969537)) (node (node (lf 87421443301523) (lf 15772336214) (lf 87421443301523) (lf 87421443301523)) (lf 35738222026805) (lf 140202833862863) (lf 3359031)) (node (lf 86441664369572614550798350) (lf 35738356260913) (lf 132506789388457) (lf 3539313))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (lf 128104447385737) (lf 5436465223) (lf 1024117)) (node (node (lf 82209907429036952849072136) (lf 138550545711156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751733905) (lf 6376104027) (lf 9482770504547611443392)) (node (node (lf 1677910025) (lf 16644866148) (lf 1677910025) (lf 1677910025)) (lf 106115557187765) (lf 12986944728738600452128) (lf 3211591)) (node (lf 53328528793617) (lf 1153027620096835744) (lf 62129722662989) (lf 3359103))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 62128917192783) (lf 17249018089)) (node (node (lf 84672462880915) (lf 13087801408) (lf 84672462880915) (lf 84672462880915)) (lf 93091568025196665124454420) (lf 8389369885) (lf 3457297)) (node (node (lf 102815008792731) (lf 17047576702) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401697964) (lf 55531981545509) (lf 3490135)) (node (lf 123705863954577) (lf 12027664488512300269574) (lf 9298240007368015970476) (lf 123154966773776))) (node (node (node (lf 84122371432581) (lf 2031779) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 14027432081) (lf 140754468831452)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 11437260579116744491030) (lf 53332690001951) (lf 3522847)) (node (lf 88521223397525) (lf 106115691405471) (lf 13208364209916567371846) (lf 3539301)) (node (lf 417827) (lf 127556637982856) (lf 8855513644349823500462) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 15771861020) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 14027432133) (lf 9445818464106941382832)) (node (node (lf 918828892453707908) (lf 100067638165556) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446929) (lf 6376054807) (lf 141304224751841)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860061) (lf 122610245099679) (lf 3506487)) (node (lf 7010483411371519295630) (lf 11806208975238779568176) (lf 16712081641) (lf 3539315))) (node (node (node (lf 11074117765) (lf 126454441230366) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 7449862223) (lf 958517)) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320592) (lf 122060556427418) (lf 3227907)) (node (node (lf 720660063086346376) (lf 15772467302) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021045) (lf 123710025113761) (lf 3244363)) (node (lf 53328528777233) (lf 1614019) (lf 68726792429645) (lf 3473791))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 53331750395921) (lf 8389615675)) (node (node (lf 3556941843) (lf 126456722931776) (lf 3556941843) (lf 3556941843)) (lf 12617949348) (lf 123709890977949) (lf 3408153)) (node (node (lf 120409073885339) (lf 16913465468) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956091) (lf 107598678076771388835266596) (lf 3318163)) (node (lf 123705863938201) (lf 15503909063) (lf 62129856897103) (lf 85772107743256))) (node (node (node (lf 11342520453) (lf 17046986878) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 16175079633) (lf 1153060608667254972)) (node (node (lf 810733704834072708) (lf 16107044931) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953558581) (lf 69825364451359) (lf 3162411)) (node (lf 121508719763613) (lf 106115691307167) (lf 1071984270166769830) (lf 3457383)) (node (lf 1351717) (lf 745551) (lf 62129856946225) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 14832738501) (lf 1007715)) (node (node (lf 43432789811215) (lf 117659824472116) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 122609976533143) (lf 141304224555201)) (node (node (lf 118209782161559) (lf 15772418144) (lf 118209782161559) (lf 118209782161559)) (lf 35738221912093) (lf 9371954918371161129118) (lf 3350935)) (node (lf 8191210140627843072142) (lf 11806208974138999439392) (lf 9150666052579048063144) (lf 3219847))) (node (node (node (lf 13221798021) (lf 139648580960286) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 16040730831) (lf 2039991)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 68725718605853) (lf 3326211)) (node (node (lf 87971199107208) (lf 139653412798566) (lf 87971199107208) (lf 87971199107208)) (lf 139101174472885) (lf 141302345375905) (lf 3211601)) (node (lf 53330676293649) (lf 6778560517) (lf 110016824868412175078228012) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 15302156388) (lf 13745036271623) (lf 13745036271623)) (lf 11879686309) (lf 15101206735) (lf 14020088513050675347548)) (node (node (lf 3556974613) (lf 16644571200) (lf 3556974613) (lf 3556974613)) (lf 1499191) (lf 139103322218653) (lf 3326235)) (node (lf 981886983952629915) (lf 35738356146207) (lf 129757943210148) (lf 3490145)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 69826438291535) (lf 11275534360))) (node (node (node (lf 11342651529) (lf 1376323) (lf 11342651529) (lf 11342651529)) (lf 16040468655) (lf 8855446076609906966672) (lf 1720444884831944766)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 4228358203) (lf 69825364353055) (lf 3309867)) (node (lf 8117288054694580748428) (lf 140200551866527) (lf 197919610052708) (lf 3309933)) (node (lf 10773348923200854310916) (lf 1794253) (lf 13577312605488510992432) (lf 86871887822876)))) (node (node (node (node (lf 4630618117) (lf 98966650126366) (lf 4630618117) (lf 4630618117)) (lf 127005875314855) (lf 14832738445) (lf 811059)) (node (node (lf 96217938911367) (lf 12080472116) (lf 96217938911367) (lf 96217938911367)) (lf 97318390276241) (lf 712729) (lf 141303419248833)) (node (node (lf 118208171532423) (lf 139653010145376) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810909) (lf 6510338141) (lf 3473729)) (node (lf 35736342749213) (lf 141300197630113) (lf 1941739) (lf 3441021))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 13893165199) (lf 1892567)) (node (node (lf 82814444134824463330082835) (lf 16644489270) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93089501971846011145191444) (lf 68725987057741) (lf 3514795)) (node (node (lf 32437673631771) (lf 2031851) (lf 32437673631771) (lf 32437673631771)) (lf 103915996946589) (lf 1153045214564843680) (lf 3490133)) (node (lf 123705863954589) (lf 1026932878448541828) (lf 139104396091565) (lf 98965710602256))) (node (node (node (lf 9731907719) (lf 1925283) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 123709085573265) (lf 114852565098911132447113276)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835947558) (lf 1135030266232406172) (lf 3522845)) (node (lf 51129505521685) (lf 69823216672815) (lf 57731273482279) (lf 3391845)) (node (lf 8265006124671624773776) (lf 15638077577) (lf 140203907735759) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 15302197348) (lf 42333143965709) (lf 42333143965709)) (lf 12819226767) (lf 761925) (lf 1153061708313116862)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 123710025195679) (lf 3424565)) (node (lf 8117414157133615890572) (lf 9371810785588483047582) (lf 136904835915945) (lf 3408241)) (node (lf 125906229469349) (lf 1794243) (lf 141303419363565) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 7315497029) (lf 9445818464107210014896)) (node (node (lf 112710479126669) (lf 2031784) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 6376054867) (lf 141304358904033)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026781) (lf 123710025097375) (lf 3408183)) (node (lf 86441664369572614550765582) (lf 35738356228145) (lf 16712016101) (lf 3359091))) (node (node (node (lf 11074084997) (lf 117658348077086) (lf 11074084997) (lf 11074084997)) (lf 128104984289417) (lf 7449747535) (lf 8389566517)) (node (node (lf 82209907429036952849055752) (lf 139650057355316) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607913) (lf 14967087323) (lf 3162371)) (node (node (lf 84626873552489231146975240) (lf 138553766936676) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115557187741) (lf 141302345490653) (lf 3227975)) (node (lf 53330676293663) (lf 581699) (lf 62129722662957) (lf 3383707))) (node (node (node (lf 10134610055) (lf 1597475) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 53331750412305) (lf 17181909224)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 93091568025198314593222676) (lf 68725718491165) (lf 3424531)) (node (node (lf 120407194837147) (lf 16644964464) (lf 120407194837147) (lf 120407194837147)) (lf 9298010295745849426076) (lf 107598678076773038304280644) (lf 3277149)) (node (lf 123708011454623) (lf 14430101703) (lf 9298226494919463764140) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 16912449571) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 132506252353741) (lf 140754468831420)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 12819292327) (lf 69825498701903) (lf 3178789)) (node (lf 103914654638235) (lf 140200686117051) (lf 13208364209916567371814) (lf 3359079)) (node (lf 811043) (lf 127557309087880) (lf 9372026984762365821102) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 14832771277) (lf 9445818463007429755056)) (node (node (lf 1171471) (lf 105565196386356) (lf 1171471) (lf 1171471)) (lf 106114751783081) (lf 5839052823) (lf 141304224751809)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 35738221977645) (lf 140202699579599) (lf 3522871)) (node (lf 8191075032088930599054) (lf 11806208975238779568160) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 13221601413) (lf 131951999451166) (lf 13221601413) (lf 13221601413)) (lf 1044928033423917192) (lf 6375989263) (lf 2089209)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 1810525) (lf 3252619)) (node (node (lf 720660063086346376) (lf 131956831289446) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 141302345490593) (lf 3260747)) (node (lf 53330676293661) (lf 1630403) (lf 68726792429613) (lf 3506559))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 62127843418129) (lf 8523833435)) (node (node (lf 29139004497941) (lf 12885778496) (lf 29139004497941) (lf 29139004497941)) (lf 12617949332) (lf 139103053766813) (lf 3424537)) (node (node (lf 120407194820755) (lf 17047683198) (lf 120407194820755) (lf 120407194820755)) (lf 35738356211759) (lf 130307766132933) (lf 3375457)) (node (lf 123705863938193) (lf 14430036103) (lf 62129856897071) (lf 86871619387416))) (node (node (node (lf 92919001391241) (lf 12080971828) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 15101206673) (lf 2089087)) (node (node (lf 810733705035423876) (lf 16107724912) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339772813337) (lf 69825364418639) (lf 3195179)) (node (lf 121506572181645) (lf 140200686117039) (lf 1908841) (lf 3539303)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 62129856716849) (lf 16644243480)))) (node (node (node (node (lf 1597587) (lf 10603487262) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 15906480325) (lf 1007699)) (node (node (lf 87420906365063) (lf 123157382692916) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 14967038103) (lf 141303956250849)) (node (node (lf 100615985488019) (lf 131956428636256) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311917) (lf 9371954918370892693662) (lf 3375425)) (node (lf 1318945) (lf 141300197744817) (lf 893035) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 1376291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 14027448463) (lf 2089191)) (node (node (lf 1543675923) (lf 12214689846) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 6510321741) (lf 3350935)) (node (node (lf 87971199090824) (lf 16107044971) (lf 87971199090824) (lf 87971199090824)) (lf 106115557073053) (lf 1153045214564942032) (lf 3375445)) (node (lf 88521357631641) (lf 15369609413) (lf 139104396091621) (lf 86871082516496))) (node (node (node (lf 13745036271621) (lf 15435874339) (lf 13745036271621) (lf 13745036271621)) (lf 12685025453) (lf 16174948559) (lf 14020088513050675347516)) (node (node (lf 3557007381) (lf 138551351017536) (lf 3557007381) (lf 3557007381)) (lf 31339772796967) (lf 139103053652125) (lf 3391773)) (node (lf 981886983952621714) (lf 69823350956079) (lf 1062977070777794724) (lf 3514795)) (node (lf 123708011454617) (lf 13356277897) (lf 69826438291503) (lf 98966247473176))) (node (node (node (lf 6198790635083801870468) (lf 1597608) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 712787) (lf 1720444884026638398)) (node (node (lf 30238247673863) (lf 16913031292) (lf 30238247673863) (lf 30238247673863)) (lf 4094124083) (lf 105784551419033653416149022) (lf 3326251)) (node (lf 8117414157133615939732) (lf 105015642808479) (lf 128108608659625) (lf 3342701)) (node (lf 99517413531813) (lf 1695939) (lf 13577312605488510795824) (lf 10940022812)))) (node (node (node (node (lf 2483200005) (lf 100066161770526) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 15906480269) (lf 679987)) (node (node (lf 927837190414786694) (lf 15772057652) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833321) (lf 6510272537) (lf 9482770506747171700960)) (node (node (lf 6715326495144419672198) (lf 126459138850916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570745373) (lf 53332690051153) (lf 3506497)) (node (lf 53328528793629) (lf 1153027620231151792) (lf 1958123) (lf 3473789))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 14966972559) (lf 1892535)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337380) (lf 68725987057693) (lf 3547567)) (node (node (lf 50029859676187) (lf 16912449643) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971885) (lf 1153045214430625952) (lf 3539285)) (node (lf 88521357598865) (lf 1630279) (lf 139104127590605) (lf 100065222246416))) (node (node (node (lf 92919001325703) (lf 16107044899) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 132505178595473) (lf 14020088509751603462204)) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835947542) (lf 1826911) (lf 3359007)) (node (lf 51131384602653) (lf 69823216672799) (lf 61029942616103) (lf 3424613)) (node (lf 1335331) (lf 127557309087940) (lf 140203907735727) (lf 13087473688))) (node (node (node (lf 42334217805837) (lf 15436415078) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 761877) (lf 141304359002361)) (node (node (lf 30238650327047) (lf 125358687682646) (lf 30238650327047) (lf 30238650327047)) (lf 12819325083) (lf 123710025162959) (lf 3473717)) (node (lf 1302559) (lf 9371806279240076607646) (lf 15638257833) (lf 3441009)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 141303419347121) (lf 105563585773596))))) (node (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 5167947789) (lf 8892402629997261095088)) (node (node (lf 112710479093893) (lf 16912810108) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605713) (lf 5839151127) (lf 141304358772929)) (node (node (lf 118207768879251) (lf 16644751446) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311931) (lf 140202833862815) (lf 3424567)) (node (lf 88521357615255) (lf 35738222010417) (lf 136904835899561) (lf 3391859))) (node (node (node (lf 13221568645) (lf 123155906297886) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 6375989319) (lf 958565)) (node (node (lf 114910844690577) (lf 105565330604086) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 14832853147) (lf 3187075)) (node (node (lf 88520954929301) (lf 139653278580836) (lf 88520954929301) (lf 88520954929301)) (lf 139101174472891) (lf 123710025212065) (lf 3293511)) (node (lf 35736342732825) (lf 680003) (lf 68727060930637) (lf 3408255))) (node (node (node (lf 11208351879) (lf 1597603) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 62127843434513) (lf 8523849851)) (node (node (lf 1677893651) (lf 123158187999296) (lf 1677893651) (lf 1677893651)) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3277079)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 107598678076773038304280612) (lf 3293533)) (node (lf 88521223381137) (lf 15503843527) (lf 1957999) (lf 16644177936))) (node (node (node (lf 92919001325701) (lf 16912769148) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 123709085556881) (lf 140754468700348)) (node (node (lf 702645114753925252) (lf 1925187) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282290327) (lf 69825498701855) (lf 3227941)) (node (lf 86322065875085) (lf 106115691372719) (lf 13208364209366475784230) (lf 3408231)) (node (lf 1351843) (lf 127557309071496) (lf 9372022478413690945710) (lf 10201423896)))) (node (node (node (node (lf 1335431) (lf 16644276252) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 15906513101) (lf 1007733)) (node (node (lf 17043571204103) (lf 12080144436) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 52232641470535) (lf 141304224686305)) (node (node (lf 100615582834823) (lf 126458870415456) (lf 100615582834823) (lf 100615582834823)) (lf 35738221977629) (lf 122609976598687) (lf 3178813)) (node (lf 8191210140627843104918) (lf 11806208975238779502624) (lf 16175145129) (lf 3449251))) (node (node (node (lf 11074183301) (lf 16644292638) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957384) (lf 14027448519) (lf 2040039)) (node (node (lf 7674638256168252850316) (lf 123157516910646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 6510321755) (lf 3260675)) (node (node (lf 87971199107220) (lf 16644882534) (lf 87971199107220) (lf 87971199107220)) (lf 106115557138605) (lf 141302345474257) (lf 3293515)) (node (lf 35736342700049) (lf 1613893) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 62128917192721) (lf 8523833403)) (node (node (lf 1946361877) (lf 15772155968) (lf 1946361877) (lf 1946361877)) (lf 12148048020) (lf 139103322218701) (lf 3490073)) (node (node (lf 120409073901723) (lf 139654889193596) (lf 120409073901723) (lf 120409073901723)) (lf 35738356211743) (lf 130307766132901) (lf 3408225)) (node (lf 123708011454621) (lf 15503777927) (lf 69826572574799) (lf 10200834072))) (node (node (node (lf 10268844169) (lf 12215189558) (lf 10268844169) (lf 10268844169)) (lf 12819243183) (lf 16174948497) (lf 1720444884832075870)) (node (node (lf 1237015) (lf 2031683) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 52232641437727) (lf 3244331)) (node (lf 121508719730837) (lf 140200686117023) (lf 62129454243941) (lf 3309929)) (node (lf 55528894275589) (lf 1695949) (lf 62129722499121) (lf 138548666662936)))) (node (node (node (node (lf 873787397950718084) (lf 10940039198) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 13758931085) (lf 1007667)) (node (node (lf 96217938927759) (lf 125356405981236) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 122060220711062) (lf 141303956250817)) (node (node (lf 118208171532435) (lf 16644833376) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311901) (lf 9371950412022486253726) (lf 3408193)) (node (lf 18144022470681) (lf 141300197728433) (lf 909419) (lf 3391869))) (node (node (node (lf 1105927) (lf 1376419) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 14966972615) (lf 2089175)) (node (node (lf 1812111379) (lf 15772074038) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 8389402717) (lf 3416479)) (node (node (lf 1269787) (lf 16108052592) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 1013431976714698912) (lf 3391829)) (node (lf 88521357631633) (lf 13758931077) (lf 132507057823949) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 15436374118) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 14027448465) (lf 14020088513050675216444)) (node (node (lf 3556941829) (lf 139650862661696) (lf 3556941829) (lf 3556941829)) (lf 34638307680295) (lf 1135030266232520860) (lf 3440925)) (node (lf 1286173) (lf 69823350956063) (lf 127558718357668) (lf 3539297)) (node (lf 123708011454609) (lf 15638077639) (lf 69826438094895) (lf 100065759117336))) (node (node (node (lf 15944059559941) (lf 14362673238) (lf 15944059559941) (lf 15944059559941)) (lf 11745419407) (lf 679955) (lf 14093884496544365527102)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 4228341787) (lf 123710025195735) (lf 3375413)) (node (lf 8117414157133615939724) (lf 140200551768223) (lf 132506789404841) (lf 3285391)) (node (lf 125905692598437) (lf 1794255) (lf 13577312605488242360368) (lf 11275567132)))) (node (node (node (node (lf 4630814725) (lf 105563719991326) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 13651140117477859147826)) (node (node (lf 927837191354310790) (lf 131953475846196) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607917) (lf 794649) (lf 9482770506747171700928)) (node (node (lf 7896026205551422750854) (lf 15772450916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 95507501207548606221221916) (lf 6510321745) (lf 3522881)) (node (lf 35736342749209) (lf 1153027620231151776) (lf 1941613) (lf 3506557))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 16040714383) (lf 1761463)) (node (node (lf 10403094675) (lf 139650191573046) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593337364) (lf 8389369933) (lf 3383707)) (node (node (lf 10404369013426366930962) (lf 16913358972) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905971869) (lf 6913040483) (lf 3359063)) (node (lf 106113677910169) (lf 56630687948871) (lf 139104127590573) (lf 13087408144))) (node (node (node (lf 10268778631) (lf 16107462768) (lf 10268778631) (lf 10268778631)) (lf 15906218149) (lf 15101206733) (lf 141304224653501)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 11437233557518980268054) (lf 69825498701915) (lf 3440927)) (node (lf 85837127663781805736280084) (lf 69823216607263) (lf 57731273252903) (lf 3457381)) (node (lf 303139) (lf 114362498449544) (lf 132507191861423) (lf 117657945423896))) (node (node (node (lf 9887797121270329483268) (lf 1376363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452239) (lf 565269) (lf 141304359002337)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 104466222637210) (lf 140202833862871) (lf 3506485)) (node (lf 52231030431771) (lf 1581121) (lf 136905372803301) (lf 3457393)) (node (lf 99517413499013) (lf 1679437) (lf 132507057660081) (lf 10469531676))))) (node (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 7315628109) (lf 9445818464107209818288)) (node (node (lf 918828891648401540) (lf 17047027838) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446957) (lf 6376054855) (lf 141304224751857)) (node (node (lf 87421443301511) (lf 138552827412566) (lf 87421443301511) (lf 87421443301511)) (lf 68723570860085) (lf 140202699612375) (lf 3473719)) (node (lf 87421577519247) (lf 35737953509409) (lf 15638241449) (lf 3424627))) (node (node (node (lf 10000375941) (lf 125354929586206) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 7449731143) (lf 7852564533)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 14967070875) (lf 3195139)) (node (node (lf 84122774184073) (lf 15435915366) (lf 84122774184073) (lf 84122774184073)) (lf 103916399665309) (lf 141302345490641) (lf 3195211)) (node (lf 35736342732817) (lf 811075) (lf 68727060930605) (lf 3441023))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 62128917192781) (lf 8389615707)) (node (node (lf 29139004465171) (lf 125357211287616) (lf 29139004465171) (lf 29139004465171)) (lf 103366241058964) (lf 139103322218715) (lf 3375385)) (node (node (lf 120407060603027) (lf 139654083887216) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244535) (lf 107598678058756990325784612) (lf 3211615)) (node (lf 106113677893785) (lf 13893165191) (lf 69826572574823) (lf 139647641436176))) (node (node (node (lf 10268778629) (lf 17046683683) (lf 10268778629) (lf 10268778629)) (lf 7449485359) (lf 132505178579089) (lf 139104060407996)) (node (node (lf 810733705035423890) (lf 1597547) (lf 810733705035423890) (lf 810733705035423890)) (lf 104465886920854) (lf 69825364451415) (lf 3227943)) (node (lf 121506572230805) (lf 106115691372703) (lf 131407143297191) (lf 3424615)) (node (lf 1368227) (lf 647245) (lf 1974385) (lf 15771828248)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 10846928735012479320070) (lf 14027432077) (lf 958515)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 12617996332616565440534) (lf 141304224686273)) (node (node (lf 118207768879239) (lf 15033262176) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311925) (lf 9371954918371161194654) (lf 3277117)) (node (lf 8191210140627843104910) (lf 11806208975238511067168) (lf 16712016041) (lf 3187075))) (node (node (node (lf 13221666949) (lf 138549069316126) (lf 13221666949) (lf 13221666949)) (lf 1044931881915941000) (lf 14966989007) (lf 2040023)) (node (node (lf 7674638256168252850312) (lf 125356540198966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 8389369947) (lf 3293443)) (node (node (lf 84122707067016) (lf 138553901154406) (lf 84122707067016) (lf 84122707067016)) (lf 106115557138589) (lf 141302345474209) (lf 3342667)) (node (lf 53330676293657) (lf 6778626117) (lf 110016824881924623630434348) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 15301640227) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 12396644407632502292496) (lf 2072701)) (node (node (lf 1677893637) (lf 131954281152576) (lf 1677893637) (lf 1677893637)) (lf 103366241058964) (lf 123709890863261) (lf 3293467)) (node (lf 837756402579759250) (lf 69823350956087) (lf 129757943210180) (lf 3440993)) (node (lf 106113677861009) (lf 118211393151111) (lf 69826572574767) (lf 10939990040))) (node (node (node (lf 11342585993) (lf 12886278208) (lf 11342585993) (lf 11342585993)) (lf 11879702671) (lf 132506252353681) (lf 1720444884832075838)) (node (node (lf 30238247673875) (lf 2031811) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 69825364418591) (lf 3260715)) (node (lf 6936696433977169445004) (lf 105015911309471) (lf 197919610052710) (lf 3342697)) (node (lf 10773132750418740527108) (lf 1679555) (lf 13577312605488510992464) (lf 139648178307096)))) (node (node (node (node (lf 1089541) (lf 11275583518) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 15906611405) (lf 811091)) (node (node (lf 113810124972175) (lf 126455917625396) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766697) (lf 794711) (lf 141303956119745)) (node (node (lf 100615985488007) (lf 138553498501216) (lf 100615985488007) (lf 100615985488007)) (lf 68723570810925) (lf 1843297) (lf 3440961)) (node (lf 18144022470673) (lf 141300197728417) (lf 876643) (lf 3416479))) (node (node (node (lf 1543626759) (lf 12080021539) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 16040714439) (lf 2089143)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 31339638464533) (lf 6510321693) (lf 3449251)) (node (node (lf 17044376608787) (lf 2031723) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472861) (lf 1153045214564941984) (lf 3424597)) (node (lf 106113677910173) (lf 15369543813) (lf 139104396091597) (lf 11275468816))) (node (node (node (lf 92918464454791) (lf 1335403) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 132506252353743) (lf 14020088513050138345532)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 30239992635415) (lf 1135028616763637916) (lf 3490077)) (node (lf 51131384569883) (lf 69823216705591) (lf 1892455) (lf 3375461)) (node (lf 7084274890716363292816) (lf 14027382921) (lf 140203907735783) (lf 105563317338136))) (node (node (node (lf 24740957921293) (lf 15033761888) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 6241804357) (lf 17114718431)) (node (node (lf 30238650327059) (lf 17047249022) (lf 30238650327059) (lf 30238650327059)) (lf 12819341499) (lf 140202833862875) (lf 3391797)) (node (lf 8117414155484147122316) (lf 9371810785588751548574) (lf 16712016103) (lf 3375473)) (node (lf 99517145063557) (lf 1925327) (lf 13577312604388730732592) (lf 98966515908636)))) (node (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 1695823) (lf 8389566565)) (node (node (lf 1187857) (lf 16644472884) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 1794139) (lf 9482770506746634698944)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (lf 95509714816837451367415836) (lf 6510321697) (lf 3547567)) (node (lf 35736342749201) (lf 1153027620231053472) (lf 68727060930661) (lf 3539325))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 1712209) (lf 1144050660230742198)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 93091568007182266614972436) (lf 6241755165) (lf 3293453)) (node (node (lf 87421711769747) (lf 17046683755) (lf 87421711769747) (lf 87421711769747)) (lf 7084401006900703232156) (lf 1876069) (lf 3424599)) (node (lf 123705863954585) (lf 56630687883271) (lf 8855504637150434525356) (lf 117657408552976))) (node (node (node (lf 11342520455) (lf 2031651) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 16174948557) (lf 139104127525053)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835849238) (lf 69825498701911) (lf 3490079)) (node (lf 85837127663781805736230924) (lf 106115691405495) (lf 56631493189671) (lf 3506533)) (node (lf 319523) (lf 1044949476048404616) (lf 140203773452495) (lf 123155503644696))) (node (node (node (lf 86321394720901) (lf 1925288) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 12544308438262308438036) (lf 141304358969569)) (node (node (lf 84023517438318590189256710) (lf 14362173526) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548349) (lf 123710025162911) (lf 3522869)) (node (lf 86441664369572614550798358) (lf 35738356260921) (lf 16175145189) (lf 3482023)) (node (lf 125905692565637) (lf 5436448837) (lf 141303419117745) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253e0cc834d0715 0x38c0fe8339058d 0x2546322867083fb 0xdac121495386b6) (w 0x184c338436386c6 0x255e2bd83de92ab 0x1de43acc7970eb1 0x18a406882bc92b3)) (q (w 0x1e8c39e495b8556 0x257e3d1870092bb 0x1e524b0c4e512a5 0x1d363a689638f2e) (w 0x259620a841102ed 0x1a8c35286e303e1 0x171c33741f18002 0x58405e814e8d47))) (q (q (w 0x5e417c815282c3 0x185416d415382e2 0x1c24352c67102e3 0x1d0435b86b90f4e) (w 0xaac16d46b78e7e 0x1e8c3d046e381fa 0x19c44b4c79312cf 0x1914277896b8caa)) (q (w 0x404083801492db 0x13ec1e1849492df 0x25ce4b1877892e3 0xaf24bac5ef0ca2) (w 0x1a2446249778196 0x1a5c46949798d16 0x19824bdc979122e 0x6fc098497d92f2)))) (q (q (q (w 0xd841b4824292ff 0xda60de813086c3 0x1b4a4c0c53d0ac1 0x163c32146d38f2e) (w 0x22844c2c6891307 0x227c449898790d6 0x1cf43d187329313 0x20b40e188d08e67)) (q (w 0x1e3436a473d922a 0x1e5c38a498b8df2 0x263e3c88726931b 0x26460e981bd1049) (w 0x11a429949938262 0x1e843d1874a932b 0x1af43c1861c932f 0x163c33d86428d7b))) (q (q (w 0x19f419d86648cf7 0x1be63c686f88f07 0x20724c9c9931189 0x4c44c981d3037e) (w 0x245c33d89149327 0x1bd233dc91910ee 0x260c40b499992be 0x1e5c39a499b905a)) (q (w 0x57c4c582c08e6b 0x1d463a987509317 0x14824cec98d0ded 0x19b24cfc7ab0ea2) (w 0x1e3439b49a18c8a 0x57c23f86d50e6f 0x2696322866e9347 0x7cc0fc891d0485))))) (q (q (q (q (w 0xf2c24a49a783ca 0x26ae1a786709353 0x19924d6c7a30e25 0x11a41f149af8cfa) (w 0x26ce3d187929363 0x190a4dac95f0e25 0xa5c12149b78b12 0x26ee15183a09373)) (q (w 0xae24dec4690a75 0x242215cc2c30c1e 0x183e31582c38c5e 0x1d8c4dfc7a30eed) (w 0x270e4da838e9383 0x1cb235cc6b90dad 0x8cc1f586f10e92 0x27161e580148daf))) (q (q (w 0xe7a4e3c3310cc9 0x1bca4e4c1bd06da 0x11fa379c2330d66 0x12c115495592aa) (w 0x273610b82e69397 0x254a4e7c33d0cc9 0xf8a4cbc521132e 0x90a4e8c3e10812)) (q (w 0x1e5c37b49d384a2 0x2184477801493ab 0x275e2db866891df 0x84417349d989a6) (w 0x26b64d687a093b7 0x15b44ba49dd871e 0x277e322859f0b8e 0x222a39cc7530e71)))) (q (q (q (w 0x27124f0c89303a6 0xa8c11749c58756 0x7240e388c493c7 0x279e295866493cb) (w 0x27a60e481b31049 0x27ae0f281e70455 0x4aa4f6c4f51351 0x13fc24a49ef8392)) (q (w 0x27ce3d1876293e3 0x14ca4fac64b0ce1 0x1bc411949f7899a 0x6fc28285388de3) (w 0x26fe4df87a093f3 0x19ba252c4a50a6d 0x86c11649fb937e 0x13444e749fd8af6))) (q (q (w 0x27fe21b85e4939f 0x1802500c6990c11 0x10441fd4a038826 0x14e429d84350946) (w 0x51e0a384a8940b 0x281e0e380df0265 0x205640a88210029 0x2086085810f020a)) (q (w 0x212446c896f1045 0xa8c11648219042 0xcdc1d0496f8b1a 0x26d41c54a09838e) (w 0x283637c87989417 0x1952507c78d0f31 0x1a2c4614a11941a 0x284e18c830d120e)))))) (q (q (q (q (q (w 0xe4250ac06d0255 0x148250bc27f0326 0x1b409841a98352 0x286e4b486529433) (w 0x195250ec95f0f25 0x1c4c3c9838b0a3e 0xd3c16c87010f46 0xd3c16c451f8c8a)) (q (w 0xd3c50582d8943f 0x26364c687949417 0x3740994a218716 0x289620985c09447) (w 0x147e18786230a3d 0x289e32a86bb0f3d 0xc6425d8a110575 0x1e3439f4a298c46))) (q (q (w 0x28ae1aa838e8e7f 0x1e9c382c78d0e09 0x1bb43c586a8945b 0x9741174a2f8002) (w 0x90a518c5c104ae 0x1952519c3290676 0x12a251ac6b50f2a 0x153a51bc1430996)) (q (w 0xaac16c454f8b76 0x1ac251dc2e91473 0x17ec51246b18d66 0x1544117855504ae) (w 0x1d4c3a046b383f2 0x289606d82ca8e83 0x195251ec34f1475 0x26741c54a3f8c8a)))) (q (q (q (w 0x1802521c2bd1483 0x18042e1860904ae 0x291e4c68652948b 0x194a524c5a70ca5) (w 0xccc1b04a4b8bd2 0x29360db83a1073e 0x1aa635586a90001 0x180c304840d0b85)) (q (w 0x5060a0818c8c07 0x287a355c6bb0e15 0x1aec37f470b85da 0x1bfe51782328d77) (w 0xb62376c6ed0465 0x18442a14a1f8c32 0x1ca639483ea945f 0x90a527c3210485))) (q (q (w 0x196a19cc339064e 0x1dfc3be4a51931a 0x294e01682ca8efb 0xafa12cc2590595) (w 0x1c2a52ac62901a2 0x5e2385c34f1386 0x3c416f49c380fe 0x296630a867094af)) (q (w 0xe2a52bc35b14ad 0x1e343654a5b862a 0x29761a682de8d97 0x1c7252fc43f07c9) (w 0x1e543284a27944e 0x1952530c59f0d6a 0x299615e8a638c2a 0x1ad635a86f70f2a))))) (q (q (q (q (w 0x30214fc29f0159 0x1bf453246f7827e 0x28ea3cac6230f3a 0x290415d4a67869a) (w 0x29a62cf86509483 0x29ae2d383170ca5 0x1d1e1f5898f0e8d 0x4ca4c7c275014d)) (q (w 0xa241c64a6d80e2 0x293e1968a4e94df 0x29c633689bf0be1 0x1f4e3e984991121) (w 0x14d2539c9990579 0x104c2a84a7589fe 0x1e8c3ab4a778aaa 0x29b2380c70114f3))) (q (q (w 0xd543384a7b8366 0x27ec2f84a7d89de 0x198c2a682c893f7 0x13bc40d454d8c86) (w 0x2a0612b866294ff 0x1b5a541c5c70cd9 0x1e82542c1390276 0x26fc2fa47a194f2)) (q (w 0x1e9a543c66d14f3 0x283c3ad4a898f1a 0x294e52982c8941f 0xc8e19183330485) (w 0x158c32989b30ec5 0xcce30f853d0b3e 0x1d8e11c82050591 0x1b5a4d9c1cd0741)))) (q (q (q (w 0x1dea545c5d10ba6 0x158c3b385f10f1a 0x2a3601f81308ef7 0xcce32285c70665) (w 0x14f42e3859f0ef5 0x4cc01182cc8ef7 0x13bc4a94a8f81c2 0x19d430a82e09523)) (q (w 0x1e343bf87a70e0e 0x17c233ac7670ed2 0x18442b04a9392b2 0x133422e853a952b) (w 0x19d633a8562952f 0x1d9a3adc78d0eb5 0x19145434a899512 0xe8414e8360950f))) (q (q (w 0x1dfc3b44a99873a 0x2a6e27f85388ed3 0x2a7622b84fb0a71 0x2a7e27a84c90a6d) (w 0x2a12550c0671445 0x13044b64aa3811e 0x23c37f4aa58632 0x60c09c8137011a)) (q (w 0x194a046c19702fe 0x13bc4174aa78b3e 0x1d72554c907129a 0x84096475d8efe) (w 0x37c1634aab8262 0x2abe135839e955b 0x2ac60108023058d 0x274a559c5b30cc5))))))) (q (q (q (q (q (q (w 0x25cc2fb49d384da 0x106c0444ab58ca2 0x2ae61ad896c956f 0x2a12358c6b10001) (w 0x65c0ae815f00ee 0x2ad63228ab49577 0x23c542831b1575 0x1b740c1817f0122)) (q (w 0xe72047c1970daa 0x64236ec2ff068a 0xd544b64a85812a 0x2afe2608654957b) (w 0x19ca560c2010599 0x171c1c68ac3935a 0x2b1e29e8562958b 0x47212cc2590599))) (q (q (w 0x123a564c0050006 0x16fa3a0c7ab0e82 0x19942a6825d099a 0x2b122a6c2c90cc6) (w 0x2af2565c4ef06aa 0x2af618a84c10c42 0x1c72513ca270719 0x2b361c6871d8e3e)) (q (w 0xd541c64acf8f5a 0x70c1b0839e95a3 0x1d9e3c6876695a7 0x2b5619a83250485) (w 0x2b5e11a823b0685 0xe32552c6231549 0x1b8256cc59f14a2 0x191453e46e18e3e)))) (q (q (q (w 0x22ec18a87f894fb 0x24bc18a880695b7 0x20bc07e88ba95bb 0xcb414e83a095bf) (w 0x2b8e19882ca95c3 0x1792572c4ef12a1 0xeac1e845e58b36 0x17862cd85e087a3)) (q (w 0x87a1dcc3a90771 0x79c10e421f83ce 0x178e2cd85e2843b 0x17022dfc5990b7d) (w 0x16642e145c18b32 0x8160f282048b87 0x81a101c1e50405 0x166c4ff420783ca))) (q (q (w 0x274e0f289d293ff 0x16c2573c693136d 0x164c2d745b18b26 0x16b62c985ac8b5f) (w 0xf02107c1df041d 0x7740f743c18746 0x256e175895a83df 0x2a024fec05f13f9)) (q (w 0xea45024a818676 0x28c62cc8a30940b 0x1dea3b1c23f0ec5 0x15b4199477b8ada) (w 0x1c2e176870a8667 0x2a2a56cc61f15b1 0x7740f84a8b8b2a 0x1abe357800083e3))))) (q (q (q (q (w 0x2353c6a70001 0x1b0c05c40018d5a 0x1ab637482328173 0x8ca361c6eb0465) (w 0x1c9c1f542338dde 0x1bae39583ea8dd3 0xfaa377c72d07d5 0x1e1430e43eb8e5e)) (q (w 0x1cae3c3861c8e4f 0x1b6a30ec7890c39 0x1e5c39346db8f46 0x1b063bf86c08e4f) (w 0x1caa05cc78d0171 0x1d4c366472b8f1a 0x1b7e3a986de8d9b 0x1ab236cc71f0db1))) (q (q (w 0x1e4435346ad8f1e 0x1b0e3c886c28d4f 0x1b92374c7910dd1 0x1e2c37346e58f16) (w 0x1c7e3c587228dcf 0x8ca000c7750001 0x1dd437542338eea 0x1afe3a486be8dd7)) (q (w 0x1c92367c7490d9d 0x1d243a247238e92 0x1abe3a486ae8e4b 0x1b42377c7490ddd) (w 0xfcc00a46d18e22 0xea61d4801487e7 0x52388c8430029 0xeac00a472d91ce)))) (q (q (q (w 0xfbe1f780148757 0x521fcc3f90029 0x230400a472f90e6 0x1d2647980148e8b) (w 0x523a9c8f70029 0x236400a477591d6 0x1e1645480148eff 0x523c3c8e30029)) (q (w 0x237400a47898fb6 0x1e3644780148f17 0x523c7c7bd0029 0x4c1fd40158ffe) (w 0x1e4642283fa8027 0xfea004c00907f5 0x21643c8400f801e 0x76e0ed871087f7))) (q (q (w 0x1cba388c8570e59 0x21043a2472d906a 0x1d1643287488e5f 0x1dd23a4c8690ea5) (w 0x21243bf475390ba 0x1dfe41e87848eeb 0x1e223c2c8550f0d 0x21343c547878f9e)) (q (w 0x1e2e41c878c8f13 0x523c6c7b50f1d 0x161435940158fe6 0x434081872e8d67) (w 0xc34187880e8f1f 0xabc15686fe8f23 0x9640118204855f 0x4c47746ff859a)))))) (q (q (q (q (q (w 0x1e5e49c8009001e 0x1e8e08681030751 0x13041c886b50e29 0x1ed60698629061a) (w 0x1ef6086810311dd 0x1f6e1a680fd05b5 0xb6a3f9c61f154d 0x19923ffc7ad0d56)) (q (w 0x194241ec5bf04be 0x258c0bf87f302ae 0x2a443d687a50dc2 0x167c32284ef06b6) (w 0x8ac12882069083 0x210e10d857b13fa 0x2116234858d07c5 0x215644e85c7112d))) (q (q (w 0x215e1aa834d1179 0x4343d183ab07c1 0x7dc16647a38206 0xc3c18a87f690b3) (w 0x20f641e866090e7 0x268a447c4570a65 0x22a631283b100ea 0x60a420c61f1081)) (q (w 0x60c048817f1546 0xaac53986e29183 0x23761a682e911b3 0x238e08681030f15) (w 0xe7a473c36b073d 0x9e405348eb86ca 0xb416448f384da 0x9b412187638ec6)))) (q (q (q (w 0x2b8c1d0839d1502 0x105c12e85be91ef 0x2a8e33186650592 0xb2a47bc33111ed) (w 0x3bc35447638ec6 0x27d626e89f4954f 0x28da571c5a10bdd 0x4540604a378a12)) (q (w 0xb6a574c0db027e 0x3be0778aeb8566 0x1e5a576c63d1171 0x8cc38745078a0e) (w 0x171c5634233863e 0xd6c2728672863f 0x143428487968e1f 0x14f42e3856095df))) (q (q (w 0xeec1e4892d15e3 0x3c009872e95e7 0x2040534af58012 0x3cc55340a78126) (w 0x2a9e07882da81e7 0x5fa57bc1191351 0x1a9257cc7ad0dc2 0x1d543a586ab12ce)) (q (w 0x1d562cf85428d4b 0xc7257dc6450fe5 0x143424a431d8e1a 0x45408c88ee8a1b) (w 0x4662cb8544822b 0x79c2cd82771465 0x166e29e85428b2f 0x462386c331059d))))) (q (q (q (q (w 0xc41d441198b26 0x2bfe2dc820495fb 0x125257ec1e515f9 0x233457a4b0189b6) (w 0x2c061dd8b0095eb 0x19ba1a8c351071d 0x4c1d54b038c9a 0x1bbc3b885ac960b)) (q (w 0x2400787748b5b 0xe3a3b8c9010026 0x132c3cb4ac39586 0x2a243394b0789a6) (w 0x45457784949613 0xb6c30a89aa95df 0x19c2585c95f12ce 0x283c2a14b0d92ce))) (q (q (w 0x16a41ff8651141f 0xf241f14b0f8c3e 0x114c22f87969623 0x28865108a3e9627) (w 0x3c57e4b15869e 0x2c66355876a962f 0x291c1c54b1b85b2 0x138c26e86ee948f)) (q (w 0x2c7e51680ee963b 0x137627184dd0e51 0x48a590c7ad0ce5 0xa4c1214b238d96) (w 0x794164429d853a 0xf0c1e58b04964b 0x4c0078752960b 0x257c16d4b27926a)))) (q (q (q (w 0xed41f24b298e26 0xeb452f4b2b88c2 0x169c528839094bf 0xf2424a4a518626) (w 0x27441dc83e0965b 0x2c2e1a78b0a965f 0xf8a031c0631655 0xf6a595c05908da)) (q (w 0xf6a598c3e3004a 0x17645224b338772 0xa5404a80ac8bb3 0x13941aa8ac2852b) (w 0x2cde0788822966b 0x198c5298aff0591 0x10c621885e295ff 0xb6a1a8c28106a1))) (q (q (w 0xf0259cc0f1069a 0x82c16c43c18076 0x83416e434b8696 0x1bc437686af01e6) (w 0x108c210856081e7 0x2bc00f80ac9677 0x2b61428390803f 0x29720f7c24d03dd)) (q (w 0xc3c329428581e2 0x13641f884d494bb 0x162434a864289ab 0x2cf6573888089b3) (w 0x2a5c03680890161 0x1edc0e88a8f08d6 0xcec562827f0512 0x2cf42f3854d05fe)))))))) (q (q (q (q (q (q (q (w 0xd3c316887b10fe 0x1a244e7863110da 0x37c165433b9106 0xc5443587f5167f) (w 0x14ea5a0c2ff061e 0x1fd25a1c64307b2 0x1a2406b88850982 0x4c402e8b430e5a)) (q (w 0x2d0e2558aab025a 0x190c54b85831079 0x1304174888512f2 0x1fd409980e110d6) (w 0x1cb44368aa100ce 0x2d0c08081070212 0x2d0e57385170956 0x140c5a2c4510a71))) (q (q (w 0x171c3228974968f 0x2d2e31588869693 0x131c442859f1692 0x117400484f90a6e) (w 0x2d1c1e883dd087e 0x15dc2c1887b10f2 0x21bc34b86430ad6 0x38443582e90c52)) (q (w 0x21b40338133005e 0x41c084810b0e5a 0x2b9c440887f0202 0x9e404d4b439686) (w 0x13e45a4c18d0316 0x114422e8013169b 0x2d361fa8b4c969f 0x2d1c29a868909ad)))) (q (q (q (w 0x21ea5a8c0130a06 0xc345628b538c5a 0x2b9c4408289034e 0x2d5e39387a496ab) (w 0x21e432289510a7a 0x160c44282ab10f6 0x190c54b886d0aee 0x2d54437869706ce)) (q (w 0x1a5c1cf4367868a 0x9bc43682e910de 0xd9c0c486310136 0x141443a888708e6) (w 0xfb45a484db09fe 0x21ac3148b4d16a2 0x35c06c8b4f0fea 0x1b439687b7017a))) (q (q (w 0x2aac096813100ba 0x57a137c87f1686 0x1b640468abb00f6 0x2e203dc1970dc2) (w 0x2aec35886d5026e 0x11fc32583af07d6 0x83403d873b0c3a 0x34c23986751152)) (q (w 0x171c20f82ab06b6 0x221c28a886d01fa 0x18c443a84ab098e 0x16fc317897d0c56) (w 0x1fd456b8197152e 0x145c43e88711066 0xad440b8ae71102 0x21ec29e856b05fe))))) (q (q (q (q (w 0x160c43c86270aee 0x1ee13184db0c86 0x2362e3864514e1 0x2e6442859f1696) (w 0x1edc153807b066e 0x15ac1be8ae71102 0xe741cf825304fe 0x160c43c857710f6)) (q (w 0x4de26d86970c86 0x4dc1488ad50171 0x220441a887f09b6 0x9fc2b5839d15ce) (w 0x21e42bb887b073e 0x2e634b86430b06 0x2b5c263800901d1 0x4cc098816d0176))) (q (q (w 0x114422e83d9054e 0x2e429c853708d6 0xe74321839f04a6 0xad4573887f0d2e) (w 0x4de318886c8173 0x9bc05c886f05d2 0x1fcc1c2886e8173 0x1e9413f8963073e)) (q (w 0x167c3228ae5011a 0x66419d416d89de 0x273c47b87f510de 0x13bc1ad816d110a) (w 0x21d443c888710da 0x15ac2c1862b0c62 0x20d443f86430c5e 0x9bc40b8ae71102)))) (q (q (q (w 0x2e4435862d10f6 0x1b404580ae82db 0xe1c3db818308d6 0x1eb4370827f0512) (w 0x13bc318886d01fa 0xd54351862f10ea 0x21bc322862d10f6 0x220434488850d2e)) (q (w 0x5b433f888715ce 0x4ca045c26f102e 0x1edc06f833b80da 0x2b140cc819f0fea) (w 0x2d0443a84ef0116 0x221c43783550c5e 0x1a2433f8697110a 0x21ac316887b02da))) (q (q (w 0x205c57388810172 0x8ec1bc408b84de 0xdf4168862b06ee 0x5b62c188788173) (w 0x2e409b43678c86 0xdea05cc26f0116 0x193c56b83778c56 0x474098437985ee)) (q (w 0x11441ec800f0026 0x1ec41e8539098e 0x2a5c56a83350c5e 0x20d443f8379110a) (w 0x9fc31883a10b06 0x2b9c43786970c86 0x286c337437990d6 0x167c44385c70c8a)))))) (q (q (q (q (q (w 0x2824191888506d6 0x21fc435862706f2 0x160c43c8345106a 0x220413f83a105fe) (w 0x190c2bb887b15ce 0x21021bcc86f0d2e 0x221c0cb838781fa 0x22141b587f510ea)) (q (w 0xcc4527832f0c5e 0x21e441a887f06f2 0x18c443683a10b06 0x21bc34b864304fe) (w 0xde65738881102e 0x10ec13c80430139 0x2bc29c81310877 0xde43db846b00da))) (q (q (w 0xde6437869704fe 0x9c20c816b0111 0x10ec05480af04aa 0x14e429d81330262) (w 0xe820b5c46b00da 0x95611c82f7054e 0x5ac12a863106ed 0x27ea12acae70d2e)) (q (w 0x3a2153c59f0c8a 0x4cc09883779592 0x14e41ec84510026 0x21ac4be807b098e) (w 0x23dc50485bf0c5e 0x171c1538885152e 0x9b41b288870742 0x1edc12a823506d6)))) (q (q (q (w 0x21ec43c837902d6 0x190c2b585770b06 0xd1405c886f0d2e 0x2b9c440826f0116) (w 0x1ee28b883510fe 0x4c406c805d0e59 0x1cb2045ca8f025a 0x2a3c0458101020e)) (q (w 0x1ec441408b90d6 0x2e6317887480f7 0x1a242a6416b9596 0x5ac17f8315110a) (w 0xa2443d862b110e 0x21ac57388810c5a 0x21fc43682e91106 0x95629289e682d7))) (q (q (w 0x21bc0b586311105 0x74c40b87f50f6e 0x64c0df81c903a2 0x1a5c321407b80f6) (w 0x9be02e813082d7 0x283c32d436b820e 0xde6313830f0b3e 0xf663228a350f49)) (q (w 0x106625d831912a2 0x21d221dc0610265 0x17da292c877092e 0x125c05c454d889a) (w 0x21dc420c8830ceb 0x41c09848a980f6 0x19ca47bc0550376 0xd54272897d8b8e))))) (q (q (q (q (w 0x27ee33a887693cf 0x283e54781010e59 0x4ca50dcaff1545 0x1d5251ac12d007a) (w 0x17ba3aac53d0c3e 0x171c54189bf937e 0x2b5e24c887494e3 0x1f4457fc8830c5e)) (q (w 0x9ac10e48a99152 0x2d0e234860a9683 0x25aa0abc15702fd 0x18a432284c10632) (w 0x2d36544866e92d7 0x1f422bbc5770c85 0x15b42a24b4f8932 0x11a429c4b518a7a))) (q (q (w 0xe7417d89d296ab 0xd3c47a42fb8742 0x2d6e34b853696b3 0xd6c0bf4b5d83a6) (w 0x258427287ad0dc2 0x2d860328a2296bf 0x2d6c33f8b59117d 0xbb41c74b598a6e)) (q (w 0x21c25b1c34d16b7 0x126446b4b659306 0xe24525866e96cf 0x1af438a87a50f26) (w 0xaac174830f0e4e 0xd3c32283a7074a 0x2da624b88da9497 0x3f453e84ef0e81)))) (q (q (q (w 0x14d21d2c3a50746 0x2db60e58b6b88d6 0x1ff418a84c11441 0x54a3fec1930392) (w 0x34c15e4153810a 0x2dc60de812c96df 0x4ba5b9c3370cd1 0xbec1634b7580e2)) (q (w 0x2cce5988b3285f7 0x2dde5a184690b6e 0x19925bcc62f11ad 0x2df63448b7b89a2) (w 0x14e24e7c689139d 0x1aec3b04b7f88b2 0x2e060dd8a148ec3 0x2e0e35e86f50579))) (q (q (w 0xaac07882eb05b5 0x2e1e255847e970b 0x1f663ec862f16cd 0xe2a5b3c58f10e1) (w 0x30c0964b899652 0x2e3632289aa9717 0x15825c7c67f0c85 0xe8c2e386a31512)) (q (w 0x18b447043a3874e 0x23c432283a3074f 0x2e161ad8b849723 0x12524d4c10f1351) (w 0x68c1c743cf879e 0x16cc2a84b93869a 0x150c4ac85ee972b 0x292e3118a4a92b3))))))) (q (q (q (q (q (q (w 0x190a5cbc1b90a6d 0xba415e457d8afa 0x8b25ccc2ab0c46 0x114c1f24b9b80b6) (w 0xaac3934b9d8772 0x2e860d2838a973f 0x12925d1c4ff15ed 0x117429a44a5894e)) (q (w 0x11741d983dc894f 0x2e9e0ce838a974b 0x27b64b889ed001d 0xf3a2ebc5d70c01) (w 0x27b21e7c4fb021e 0x17408783cb174a 0x2e9613085c093db 0x15525d4c4c70951))) (q (q (w 0xbfc0b942018402 0x2eb628185349757 0x271a5d7c4f50951 0x1c41f14bb18d22) (w 0x2ed6083897e9767 0x23c440f834d0ff9 0x1a240df88bf11ea 0x14cc29a8b5d0cfe)) (q (w 0x18bc02e83d08ffb 0x18b45b383e507b6 0x1ff45dbc41116cf 0xe9446b47fd87da) (w 0x14d40df881f0c5e 0x22fc20888f511e2 0x5ac1f2867f0d12 0x1ec2c780711306)))) (q (q (q (w 0xe961f68bb680f7 0x1a243fe862111e1 0x1ee03d83a50a66 0x18bc3fec1bf0a29) (w 0x18ac1f883ed0a76 0x237c1d98b66903f 0x2e4431688e10ada 0xd3c34988e907da)) (q (w 0xe9440f8697117e 0x1a2431588f500f6 0x1ee1d2807b103e 0x23c44748a4b117d) (w 0x1a24349869711ea 0xc4c52443a58cfe 0x133c0dc8534903f 0x229c03d87d891af))) (q (q (w 0xd3c16d407b91da 0x29265b288ec8fb3 0xb2412fc25f0b81 0x21c446f81f90aa2) (w 0x23a41d1856b0ada 0xe9c1d1c8f10c8a 0x23d445f888d069e 0x1a243498697074a)) (q (w 0x229c03d8a490cfe 0x162c321407b91da 0x223245fc693074f 0x14c41d28b590746) (w 0x292434486930a5a 0x18ac47a807b114e 0xe8e476862d11c2 0x21c41d185271305))))) (q (q (q (q (w 0x1ec22e807b11da 0x1df42f9407b96d2 0xe963558b208747 0x1bfa03dc07b16f1) (w 0x1a1c4db48a780e2 0x238604180b091bf 0x824113446788ce 0x17421783dc91d3)) (q (w 0x4aa478c10f092a 0x1ec47648f580ba 0x71c06f817280f7 0x292610d822a936f) (w 0xf92590c1ab1485 0x8641154b5988d2 0x2d9e086826e96cb 0x2da603d863111d9))) (q (q (w 0x25fa5bcc1c90259 0x2ede0848b9180e2 0x96012802f025d 0xb325dcc3f10a21) (w 0x4c25ddc1f901b2 0x229c0974bbd80e2 0x2efe0fc82cc914f 0xf6c59884130771)) (q (w 0xfb422b85d89663 0x9c42f145d98d06 0x2f0e0fc82c89783 0xee24dcc28b1371) (w 0x12841f54bc5805e 0x68c3d94bc7880e 0x3543584bc98362 0x131c5d74bcb8192)))) (q (q (q (w 0x114422e800e975f 0x24d40048b26979b 0xabe15782bc964f 0x178613e843d0bc1) (w 0xd0611a823b0681 0x214a5e7c5851065 0x163c4194bd18c5a 0x2f562c7822c97a7)) (q (w 0x20ca5ebc0e11581 0x162442d4bd98af2 0x2f76070885897b7 0x8ba5efc63110bd) (w 0x3840ed4be180e2 0x8411541db81b2 0x171c5ed402183ee 0x15ac0f181df0ac6))) (q (q (w 0x1a245e9864297b7 0x3f44bf881297c7 0x76c0964be581da 0x2f94409805b037e) (w 0x2f7c41d80ed01fa 0x204e5f1885e83b7 0x2f9626685bf0cc5 0x211a5f3c1bd0739)) (q (w 0x217c5f4c62f092e 0x158a409c8131096 0x28b43374b099612 0x2fb62c5883297d7) (w 0x78c0f084730d79 0x1d5c5a88bd097df 0x77430f859f17de 0x2f3e5e7816a83bb)))))) (q (q (q (q (q (w 0x19145f7c62b10cd 0x2f3c42781dd17e3 0x18bc423881310c6 0x216c5f6816a83bb) (w 0x76c41941dd83ba 0x18ac433834f05c2 0x2f7c41d81e103be 0x77441f862f108e)) (q (w 0x3d417682dc83b7 0x7840ef81db0f9a 0x18bc4238bdf1076 0x2fba0edc1dd107e) (w 0x1f365ec885317b6 0x1a4c42d85c717a1 0x19141a7866f0c86 0x1eb43e6862b10ce))) (q (q (w 0x76c38386ab0ed2 0x2f7c41d81dd107e 0x1c9a0edc81310c6 0x78c0f0862108e6) (w 0x76c5f4884a83bb 0xc845e141db90be 0x20fc51e8bee83c3 0x77c24b884b02d6)) (q (w 0x217c5e981db106e 0x7745f8885e83b7 0x190a0edc1db0e06 0x163c0b541dd8d02) (w 0x76c5ef883a83bf 0xeec21f83da83b7 0x2f8c42541e3875a 0x76c431885f092e)))) (q (q (q (w 0x1f36344864283b7 0x14ea409c0710255 0x95c2df4833885e 0x2d0c50b853a906f) (w 0x76c31788469077 0xe9e34a83a683b7 0x25f241fc0650265 0x7244de48478f52)) (q (w 0x16dc231860a9097 0x214e5448a82909f 0x2e920edc1db10bd 0x10445e2485b8836) (w 0xa16176828490bf 0x2f1a431c32f136d 0x15b457848678b26 0x285e1768b38936f))) (q (q (w 0x17621a8c19f06a1 0xc42143f787ee 0x210e2008b0e8bb3 0x2942544c1a31669) (w 0x1a345bb4a51850e 0x39c00280ea95e3 0x143c1fa851281cf 0x143e02f85d881d7)) (q (w 0x2cba20cc6230831 0x1f12289c3e1005e 0x23ba2ecc88300de 0xfaa587c88300be) (w 0x2c5a59ac4ad0966 0x7b415f4b178026 0x2dde20986689673 0x151a5d2c46b0a75))))) (q (q (q (q (w 0x1d8631382bf0ec2 0x10c250fca1f0ac5 0x85c1154bc584e2 0x10342df4bc780b6) (w 0x2c00180e8979f 0x10ee070843a97a3 0x2f4e08280d90259 0x138627284e11211)) (q (w 0x138441184df1061 0x1386155851e89bf 0x199a28fc8330a6d 0x6b4056483389a2) (w 0xaac5948388815b 0xe407f4b29869e 0x125207fc2db05b2 0x12525ecc0470096))) (q (q (w 0x19ca5edc03d0082 0x168c36b4a7994f2 0x76c2a385450806 0x2f7e0e0818a8807) (w 0x2f8e23284590011 0x2fa641e85bd0cc1 0x2aea047c1db011d 0x76c5454abb83b6)) (q (w 0x60ed80009517 0x1ac2353c1db0d4d 0x76c35446b183b6 0x1abe0ed86ae8d53) (w 0x2302378c1db0de1 0x76c37948c183b6 0x1bb60ed86ec8de7 0x1b0a356c1db0d59)))) (q (q (q (w 0x76c36b46c383b6 0x8ce0ed82328daf 0xaba079c1db01e5 0x76c5e542af83b6) (w 0x2e9e1aa8ba683b7 0x16cc2dc8031040d 0x1634302822f07ca 0x1bcc59a85208b73)) (q (w 0x165414385eb0b9a 0x35c477426784ce 0x11b410b802d03b2 0x16342dc822d045e) (w 0x4bc09882671286 0x125c48280710222 0x9fc2e2851706fa 0x16c10b822c84cf))) (q (q (w 0x252413388b88b73 0x25440d1817b0fd6 0x19cc5b486710c9a 0x22c2133c4e506aa) (w 0x279c2f5c6310c5a 0x22ec34388b6966b 0x163c5e5c6430c62 0xe341338b35966a)) (q (w 0x1bf44ea87510e2a 0xd5427289510346 0x17ac2e38bca97db 0x13944a886730b1e) (w 0x290c17488a906aa 0x19c43068a590346 0x22da5e5c35509ca 0x18c445d4bef8c62))))))))) (q (q (q (q (q (q (q (q (w 0x2fce2bd892c97e3 0x16344a14bf5958a 0x8925facbf517ef 0x1f14496806b0432) (w 0x9fc5fb828913ce 0x2fb416081e917ea 0xbbc3f582b51152 0x290c1748bcb1172)) (q (w 0x139452c86710c1a 0x23ba5fbc3550346 0x7645fcc0d701ba 0x4445fdc12f0262) (w 0x1c45fec497120a 0x1fac5e3851702f6 0x8ba04fc09f03d2 0x250c3e2806b054a))) (q (q (w 0x18ec49685c7013e 0x2f2c3f588b917ee 0x22a45f682c103d2 0xdf452182e905de) (w 0x19cc52c81a3056a 0xd5427286710c1a 0x250c1528bfc813f 0x18ec117892d0b8e)) (q (w 0x1fac28b817b178e 0x2f1c1338bf4978f 0x19cc15a837d05a2 0xe2c38d875103d2) (w 0x13940d1809f056e 0x9fc5fa4bc786aa 0x28f4104822b044a 0x7a42728bc71172)))) (q (q (q (w 0xadc1c5871312be 0x1c40d18355013e 0x2f1e04f80d10fd6 0xbbc5d3899d0575) (w 0x5fc01b81809797 0x241201bc1db027a 0x4bc0888bed892e 0xba43f588b900e2)) (q (w 0x27c06186f90576 0x19c43068bc71796 0x1be61aa84e514b2 0xe341c582e904cd) (w 0x2f2c37c87170e9e 0x29640d182b5178e 0xd5427286710c1a 0x18bc48342679106))) (q (q (w 0x1a1c4c146f9892e 0x2e431789030e9f 0x2cc05a817e978f 0x2f1e2238bc6816b) (w 0x2f1c1f586d1006d 0x11ec06985210846 0x19342ca86f9092e 0x19cc4a889f50ce2)) (q (w 0x13940d186db016a 0x1c6c3a88b6906aa 0x68c15b838b0e26 0xde133809f06aa) (w 0x29041748b351151 0x254452c81a3006e 0xd5427286710c1a 0x344521403784ce))))) (q (q (q (q (w 0x163c5f0409f85de 0x99e24b88aa816b 0x18bc45542b78c5e 0xe2c17482b68847) (w 0xd5401b87ad0e3a 0x82411242b78346 0xade31882b68b2b 0x2fea368c3c317d9)) (q (w 0xf8422a8afd0206 0x1c428b86d107c6 0x3ac05e84a88da3 0x40c31e84ab025e) (w 0x10fc57e8b170a42 0x145c1f183e113a2 0x3ac31e83d081d7 0x8bc11682190da2))) (q (q (w 0x24e4335837d00e2 0x9fc45c87eb0b72 0x16e62f2860481d7 0x1d44272817b01d5) (w 0xba4454838d0f56 0x1c741c582ef056e 0x68c1aa80370f5a 0x250c2f68b5081d7)) (q (w 0x1d642bd858d125a 0x161c49086270f4a 0x250c104831e8da3 0x1c42c6892d044a) (w 0x7a418fc56b0af6 0x1d9c2c389210da2 0x151a368c27f0f4e 0xc7c29e81e908f2)))) (q (q (q (w 0x15ec490892d0c4e 0x15ac36885210b0e 0x22a415b87eb01d6 0xe341c5827f05de) (w 0x1c743ac87670ea2 0x1eb43d287a70f56 0x68c2728355006e 0x171c2b68b08806f)) (q (w 0x1b9c10740eb8a7a 0xc8c4d9420f8dda 0xd645f58a38856f 0x2dda18fc20b0ba6) (w 0x6c0f846d18822 0x154a0f8c2bb057a 0x34c53241ff83fe 0xaee4b189d50982))) (q (q (w 0x2dba373c9b5129d 0x4ca37cc629061a 0x21fa38dc1310176 0x191435149b38b1e) (w 0x2c262e382a694cb 0x19bc4a884e91515 0x169e2d386d6962f 0x26da59ac5830c85)) (q (w 0x125c4804b778776 0x2f2e0f48550978f 0xeaa023c0471519 0x71409580dd01ae) (w 0x24744d38550951b 0x8f62cc8241047a 0xf42120c10912fd 0x74415445998092)))))) (q (q (q (q (q (w 0xc0418586f2923b 0x5d40138172934f 0x2fae4ce838897c3 0x219a584c56d1611) (w 0x8342e881db83b6 0x26ac15e8653147e 0x27544b18a3b0cde 0x1c4c38a895f12ce)) (q (w 0xd3c17482ab0712 0x219e18786450c52 0x28ee24c862f1201 0x20225fac1af071d) (w 0x12bc328480981be 0x42c24a4bf78c8e 0x2ff602583d097f7 0x2f1a11ec23d10fd))) (q (q (w 0x2f1e488887f8c5e 0x190c34b84971221 0x2f1a480c62f1202 0x2d25e3c6430d12) (w 0x2cc0f84bff83d2 0xba415582bd05b6 0x28f440f87f3041a 0x1aac3228623061e)) (q (w 0x1e944b187ad0d76 0x8f2059c34f14ca 0x2024165423d8fe6 0x2cc44d82ff062a) (w 0x18b44948631116a 0x1a4c49a867f1282 0x2f1c49e887f1222 0x23943218901119a)))) (q (q (q (w 0x258c059889b047a 0x22d41a78a650f4a 0x239431686311252 0x1a4c49a8901119a) (w 0x244433f89410c8a 0x2f1c49e864310fe 0x20261048a3c847b 0x26cc11e8a3b0fcd)) (q (w 0x17c41c086a2847b 0x258c3bb87a90fe6 0x167c3b289f30ed2 0x1b5a3f3c6450b8e) (w 0xe2243fc5a30b42 0x150a44dca65135a 0x19b20f7c54703de 0x194a2e8c4e30ba2))) (q (q (w 0x24e2336c649060e 0x1914541423d847a 0x233614186d6916b 0x23961a983490de1) (w 0x2dca480ca950d45 0x158a488c69109a2 0x436249298c22 0x110c36b400181fe)) (q (w 0x35435440ff86a2 0x1b1618a8abe8887 0x1bae37587430989 0x194a1f4c3e90989) (w 0x192432944c58b56 0xc2c0f582b88e87 0x131618984c483d7 0x24d62d9857f0c15))))) (q (q (q (q (w 0xe823a1c3050e85 0x1eca49cc3310d22 0x17ba49ec1bf03a2 0x24e2210c421084e) (w 0x101c2d8494183a6 0x12f425787288b63 0xf9e1f383e88e53 0x18021f4c1bf0fe1)) (q (w 0x3e45754437886e 0xd8e11e836281f3 0x2812121c23d0485 0x8f41b049b3847a) (w 0x281611e8a4c86c3 0x180a359c23d0d65 0x8f419c4603847a 0x28ee11e8a4e8673))) (q (q (w 0x2912191c23d0645 0x8f454c4a45847a 0x274e11e89d2949b 0x2b52527c23d15a5) (w 0x8f45194a95847a 0x2611e80089467 0x4a007c23d001d 0x8f414e4013847a)) (q (w 0x2a6611e8b04853b 0xbea4f6c23d13d9 0x8f44dc42fb847a 0x2b4e11e8bcc9373) (w 0xada56ac23d17c5 0x70c3e5423d847a 0x200a15bc9910fbe 0x1e2a575c1c703a6)))) (q (q (q (w 0x45c1734b058012 0xc76356831c96e7 0x1984234845d0b7d 0x1ab633e87830a66) (w 0x2b1a5e3c57b07b5 0xcb41b14bcd8412 0xe725f1c39f0742 0xa2c14b8a3b06c6)) (q (w 0x16345ac4be397c6 0x217c2994c0180e2 0x300e2c6846916b2 0x2c16009800f1609) (w 0x301600480130e59 0x26e433281e117c9 0xcc449c89bb1502 0xe741af89b89273))) (q (q (w 0x26e4475435f8742 0xd7e1af8325152a 0xca1bac3750485 0xc3c32d48eb80fe) (w 0x15ce2b985549377 0x2a06180830b0de1 0x29b2603c3150fe9 0x1c44224c098392)) (q (w 0x30360f282cc9817 0xfa64f483e91005 0x27324f4c68517c5 0x3743c449cd821a) (w 0xa6c1214c0f81ae 0xdbc1214c11851e 0x300c5ba436f86e6 0xcf459f4c1380e2))))))) (q (q (q (q (q (q (w 0x30442ed8606982b 0x198c20583291466 0x1322edc5b70cc2 0x1e1a04cc2130132) (w 0x305e3e480db01c6 0xf841ee8587179d 0x16342384bcf80e2 0x1bc260cc3e107ba)) (q (w 0x30120f8c1f10602 0x306e54b8c05801e 0x2dca49cc6911271 0x26e41174b73842e) (w 0x7860fc81e10b0e 0x307602d81070251 0x2f9c1d0829706c1 0xc944dc8a4e97cf))) (q (q (w 0x2f9e3488be7066a 0x283a60fcb251271 0x19ba507c12d146a 0xdcc4ed4c218b9e) (w 0x28cc13682249847 0x2f9e0df8be6984b 0x5061b781410485 0x3022613c5cf0be1)) (q (w 0x6fc0964c2981be 0xb3441c4c2b8212 0x44c4774c2d83ca 0x3343f54c2f822e) (w 0x2d844714c31901a 0x216c0194b618392 0x15e444b40338aa6 0x216e1628c248af3)))) (q (q (q (w 0x250c2a287a112f9 0x199c332859d0d1a 0x1e44d147a18a7a 0x3924d1c4bf075e) (w 0x309605d8003021a 0x2a8a619c67f1305 0x24843d0852f1826 0xb245e1825503d2)) (q (w 0x23bc4e6821710b6 0x2ef45ba892d01b2 0x25245ee87bd0c76 0x21842778355157a) (w 0x20345db882d00e2 0x18dc4a5452f9852 0x1ef2297c52f0f43 0x23440e98131151e))) (q (q (w 0x1fac48a80710a5e 0x14be24c84970c62 0x1fdc0e48b610261 0x5ac451888b157a) (w 0x2edc2c78c331032 0x1f4c44980711312 0x120424b852f113e 0x2c3c05d82e68a5f)) (q (w 0x84113822b04da 0x8440fc8bbf0b0e 0x25244908bc31466 0x1894310863110c2) (w 0x84318889e8043 0x25cc3f940218a5e 0x40408388ee8a5f 0x2736264879692e7))))) (q (q (q (q (w 0x116622c84650f2d 0x1fac0df8a8f12e5 0x140c3cb4b619722 0x2d8608f8b60977f) (w 0x24b22eec5dd0c0d 0xa245664c1396a2 0x15e02b80a6959b 0x29e2d985810aa1)) (q (w 0x2b6219ec33d1559 0x159c3004aad8512 0x12411583d10826 0x11a42c683f70772) (w 0x250c3418c011816 0x2b240e887c5155a 0x193c0388b7514da 0x20b445c834d0a7e))) (q (q (w 0x302c2c689ca8acf 0x74402349cb80e2 0x2ab413f87c5044a 0x23bc4e5894315b2) (w 0x252c2b380d901c2 0xc541a68199157a 0x20b403888b90902 0x30a440684c116c2)) (q (w 0x12643f58497122a 0x298653089428acf 0x191454889cb0f4a 0x2ef438d894b023a) (w 0x159c46881d313d2 0x1c443088b90902 0x20342608b61105a 0x1fac24b89151852)))) (q (q (q (w 0x104c2eb45678932 0xfdc1dc804907a2 0x300460584690b1a 0x1f1455689430d06) (w 0x193c5ba8a6d03a2 0x1ccc24745d78a7e 0xeb41dd84db08fe 0x1a0c6008c0b1806)) (q (w 0x1cce061807108e6 0x1e644fe875b1825 0x167c56c865b04fe 0x36447787331286) (w 0x66455e894b0bae 0x3f42408315069a 0x14fc614880d0982 0x1e944b78a608baf))) (q (q (w 0x23bc3228a91008e 0x74c4f4871b1296 0x7a40fb85d711a2 0x1c443088b90ace) (w 0x20342608b61105a 0x1fac24b89151852 0x298c17045678932 0x1c4c38a895f12c6)) (q (w 0xc541a68199071a 0x8bc468820904fe 0x7e42c381e10456 0x218426085671242) (w 0x3f4614880d00e2 0x125c48a8b61105a 0x159e45c84990fd6 0x15ec13f8ac51259)))))) (q (q (q (q (q (w 0x28cc109822b044a 0x29222ebc86105fe 0x175c16447338af6 0x257424745d789de) (w 0x2f3c2a183bb0eae 0x198426d84130b3a 0x19f43c186ad107a 0x12ac23c85d71296)) (q (w 0x20340cc853f08e6 0x272c4a1882d1852 0x23bc399892d0a7a 0x2d8416680d901c2) (w 0x1fac0388497122a 0x6642eb47338932 0x60c0488aba8baf 0x136c4d186db0da6))) (q (q (w 0x19e43e287130e2a 0x9fc138828d071a 0x98c109822510b6 0x66443082ff1466) (w 0x252c33e82c90186 0x272c4a187330bae 0xb3406c80e111de 0x1c403d8473069a)) (q (w 0x20b407e8c29101a 0x1fac24b891516c2 0x159c4a488b90932 0x1cce0e989388baf) (w 0xee421a83f10a29 0x300460584690a66 0xeec24747838d1a 0x1c4c2bd895d165e)))) (q (q (q (w 0x216e562838d125a 0x30043c184cd0771 0x216c17f82ca8f07 0x29b40e887c50512) (w 0x30a4406819900e2 0x250c41684ef03ee 0x15ec1e685129273 0x364477863f1347)) (q (w 0x120433587831272 0x22e41a680fd00e2 0x20b4430873311a2 0xee231fc1f70a7e) (w 0x176e33e8c010bb6 0x151c2d0847d1575 0x12ac496853d16a2 0x136c27686ad0c66))) (q (q (w 0x98c29f8497122a 0x2cbc29e8bf289db 0x4ec09c83bb0806 0x60c0bf848f0122) (w 0x2574369875909da 0xe3438987150db6 0xbfc519828904c6 0x29b40e882cb0f8a)) (q (w 0x23440cc807108e6 0x20b4614880d0e66 0x14fc2ed894316c2 0x12643f58497122a) (w 0x2f944d7413b90c2 0x19f42ed813b058a 0x7cc0fb863f1296 0x11cc29f85d703d2))))) (q (q (q (q (w 0x23441a680fd00f6 0x21842b389490e66 0x24545b0882d1172 0x4ee24c87eb092e) (w 0x8bc1358a331785 0x13b62c3817f8456 0x252409d892103f2 0x12643f580710ace)) (q (w 0x13b209dc8610042 0x1fac276c1f900e2 0x18944a489210932 0x4ee430813b0c42) (w 0x2ed22b3c1010efd 0x28bc53445d780b6 0x37c19c82c68c7f 0x1ab61dc83e4858f))) (q (q (w 0x12c1e883ed1739 0x7dc1478b2f045a 0x2cfc166869f0672 0x27ac61480df140e) (w 0x12c10f46d380e2 0x8ac166826b0a26 0x18b4038858f016a 0xfb421686ac935f)) (q (w 0x1ff429946ad965e 0xfb41f8840d0a76 0x20a23fec83d0cc2 0x5fa4e5c7850bae) (w 0x272a0bfc1f913d6 0x24bc40388c9157a 0x2514260880a9397 0x27cc39c89b708fe)))) (q (q (q (w 0x14f42a387570ebe 0x1d7e31284731396 0x130418a834d1559 0x204446a88310f8e) (w 0x1d7c4a688bd128e 0x74429883e5075a 0x260c2c78ae71722 0x1d7e03881310326)) (q (w 0x130418a834f144d 0x246440188c50c8a 0x18943af8917115a 0x1d7e03881310326) (w 0x231c5c88abd104d 0x248c492890b100a 0x9fc06183990ebe 0x12411688a70262))) (q (q (w 0xeec1e8800b0096 0x7a40fb8b2f0d5a 0x18b435986d3135e 0x163c03889830c56) (w 0x2b2a369c4970902 0x297c2fa475f8512 0x1d643bb827f0a8e 0x12c3b289f3045a)) (q (w 0x1ab41dd83d1136e 0x189429e85c7165e 0x243448981e903ee 0x1a1c4d7890b1232) (w 0x18b44c1817f0d12 0x1b4c315858f00e2 0x4ec0108481092e 0x158c16a866e8a8f)))))))) (q (q (q (q (q (q (q (w 0x1d5c4f989670d7a 0x1a1e29e85c716a2 0x23a2369c2450be1 0x158c3b2c27f03d2) (w 0x1f9c1a782a70d0e 0x19142e3853d0b3e 0x1f8c3f487d70c4a 0x1f543f087ed0fde)) (q (w 0xac45ab8b02854f 0x2b4c29a464d8c9a 0x209e58c8ac68d0f 0x10c41f683b912ad) (w 0xf342b482711782 0x10c602f821b13fa 0x15a453c3390595 0xecc12f40578532))) (q (q (w 0xb2414cc5550aa2 0x23a60fc858f15ce 0x172e2e5820b0ac5 0xa9a2d3c5a50b4d) (w 0x26142c7869711d2 0x1f7c6198ae71306 0x151c24c84970c5a 0x4ee01084730276)) (q (w 0xa9e26484cf0025 0x724550871b0f15 0x13bc21f8a788a8f 0x8b440c83e304fe) (w 0x2ef402381070092 0x255e03881c90a8e 0x255c3fb8873157d 0x215453287a512c6)))) (q (q (q (w 0x19141a7862d112e 0x22740b588a31116 0x22fc2c78c330c42 0x125c3e988931312) (w 0x120409d889f1112 0x9a433740218042 0x255e24c87ea8277 0x29a4d7c4d1172d)) (q (w 0x2b2401240a783f2 0x273626789cc9397 0x16d62da83b30aa5 0x27a627b85010f2d) (w 0xf424fec283184d 0x10b61f083e5085a 0x34c53681c91021 0xedc2a94a278186))) (q (q (w 0x1e5a517c58703f6 0x2d942164a4988ba 0x1ef408681fb076e 0x23ba52fc0710b0e) (w 0x3740b381430d0e 0x155205ec0bd037e 0x159a0b3c1fb076e 0x4043a44567820e)) (q (w 0x2d345634687820e 0x298e135821e94c3 0x26ea59fc22f0456 0x18a426086f9141a) (w 0x10fc13f85f4969b 0x12f425786d696af 0x2bac1ad8aa4972f 0x302c4d98c00954b))))) (q (q (q (q (w 0x117c3054b9d88d2 0x2f0627b8796976b 0xe825f2c9d50df1 0x190a5f9c1c70646) (w 0x2f943814c038b0a 0x8b44af880897cb 0x309e22685f49827 0x30d60d88289071d)) (q (w 0x2b0a61bc097015d 0x13343cb4c398502 0x131c3cb4c3b898e 0x30f654b8537168e) (w 0x30fe15582e90fb1 0x2d92620ca971229 0x13e43cb4b658af6 0xa242a64c43968e))) (q (q (w 0x1fac0df8c3c8a9b 0xd544be4c3d922a 0x2b161448ac4988b 0x6fc61e8c411885) (w 0x199261ec9150fd6 0x56c0ab4337866e 0x59e2c3816682af 0x1cba621c6150d45)) (q (w 0x3012623c101020e 0xcc450d4c49898e 0x12945d44a1b8d16 0x18a45cf44a589f2) (w 0xcde2688336973f 0x23ba100c3b70401 0x10c607080d90862 0x2ea64f589b90459)))) (q (q (q (w 0x1f3c4f5c07113d5 0xedc0fd85729897 0x57c03c8aba8ae7 0xf161e285689577) (w 0x250a626c4510f2d 0x11a449a4c4f8ada 0x153e1d9854e926b 0x29624d1c05f1345)) (q (w 0x6944014a59935a 0x132e265866698a3 0x31265a38a971891 0x2d421b8c37106e9) (w 0x13e460243759526 0x6e44d78a970a3e 0x4240984a9389a2 0x1984206883c98a7))) (q (q (w 0x315615586f8907b 0x107262bc2831501 0xecc26984610106 0x2f0429b441d8b76) (w 0x1f142688ba489a7 0x64c0cc819f101a 0x3744e14ba5922a 0x2dee5bd89149387)) (q (w 0xaf252cca591485 0x2f06155834f17d6 0x16d22b3c1090acd 0x1a3442745b58afe) (w 0x2dae0e88b6a909f 0x2ce249ac68d1269 0xba42704b398c4e 0x1f9e2b687e689c3)))))) (q (q (q (q (q (w 0x2972535c62314d5 0x188c4dd4a5d8c46 0x29a630f8a689377 0x229a474c98511d1) (w 0xba459448a7981a 0xaee31182ba9653 0x169a5e7cc0b179d 0x164c43f45a78b26)) (q (w 0x21fe49a8af08b27 0x193204fc629013d 0x15b41ba464d86ae 0x24d61748bc086eb) (w 0x100a460c1971181 0xcc460f41198232 0x15e0da80568807 0xcda15dc3190575))) (q (q (w 0x125c43b43378d22 0x6fc62487fc95e3 0x120459a849710ee 0x22b25e0c8df0cd6) (w 0x15b40104beb8c62 0x30362b6890a9817 0x311260fc62b0fdd 0xeb45c34c4989de)) (q (w 0x2d1e5a38c1a970f 0x1ff260dc7cd15e1 0x6fc5a347fd898e 0x1b8c5168c48968f) (w 0xd3c5a3881718b3 0x18c4454886d1102 0x19ac344853f0ffa 0x16245a9886b0902)))) (q (q (q (w 0x2d2c5788b4f1836 0x316e59a87e09837 0xbfc1868b7d0fe9 0x64c2528b4698bb) (w 0x317446e8a43102e 0x18a4436834f0556 0x306c62d86311152 0x2d2c57886890932)) (q (w 0x20dc1d044a590d6 0xbfc53948378cc6 0x2a5c1ad88370dc6 0x21bc5a381d31336) (w 0xaac32185890ffa 0x19ac4548481026e 0x189429f8b4f1696 0x125c252897910ee))) (q (q (w 0x25e4321483790d6 0x129441b816d092e 0x31244d6894e82db 0x21ec44087f5102e) (w 0xbfc4438bc1026e 0x18ac46f8b351546 0x305431688a90d12 0x286c43744a595e2)) (q (w 0x2bc42528689166a 0x1f7a0b6c16d169e 0x125c24c84a5930a 0x303a4cdc16d106f) (w 0x6cc53d8bbd020e 0xd3c1748c589437 0x2026404822c94e7 0x24d437a827f1825))))) (q (q (q (q (w 0x286c401830d0df2 0xba41558a73104a 0x260c0388beb12f2 0x19ec48689130b1e) (w 0x2624314874f0c5a 0x193c24b816d1336 0x824cdc16d130a 0x2434489817f181a)) (q (w 0x26142c78071121e 0x18b43a784a5056a 0x125c0b6899b094b 0x13e45df416d8932) (w 0x21e0438174921f 0xf8c2b484330bc5 0xf3410d804d0132 0x2660b68882809b))) (q (q (w 0x5020bac24f0be1 0x24b20a0c36f150a 0x18cc496424f8862 0x218427689210ada) (w 0x176c4e58c00879b 0x4cc42f83dc8863 0xc345bd880c8867 0x147c26945db85fe)) (q (w 0x14062808b4489a7 0x19f462084d31876 0x29641c544d3922a 0x3ac13f85948bc7) (w 0xc345b2892d1596 0x2e94406802d0b2b 0x23445fc80e906aa 0xd7c5b381330e36)))) (q (q (q (w 0x13bc44f807110c2 0xd7e48a8b9d1286 0x30f441685db11b9 0x282414b85be8bb7) (w 0x2ef456480e91222 0x176c46881330e36 0x2e74620835f1172 0x26403889150902)) (q (w 0x227c314894b0fd6 0x125c61e882d0a7e 0x8aa1afc16d0932 0x1e0c018802505ca) (w 0x96038858d1802 0x2b2c018c63b1259 0x944a182e58512 0x234418688dd1172))) (q (q (w 0x7440e9880d0f8a 0x20b41af81930392 0x125c48a8481187a 0x252c24c87eb0132) (w 0x14fc0b6889f0c52 0xb40cc8594804b 0x1c6c5fc80e9101a 0x227c0388b670266)) (q (w 0x2edc416835509de 0x1f1418682e486bf 0x64c0e481d1101a 0x227c5db882d06be) (w 0x21462683e485cb 0x5cc4b9802b0286 0x216038881302f2 0x15ec04289a317f1))))))) (q (q (q (q (q (q (w 0x30fc24589b682e7 0x1eb43d386ab0ece 0x158458c8c3e82f3 0x5e44be84870912) (w 0xd3c29e85c70ada 0x2cbc564881282f3 0x1adc24783bb0a26 0x120441684ef01fa)) (q (w 0x22e44a5807108e6 0x2034268817286bf 0xee20b9c2ff061a 0xf9405884150056) (w 0x9fc14487c508d6 0x24541af8173126a 0x12643f58071092e 0xba44a5834f0c52))) (q (q (w 0x5b404c857b1172 0x290c186880c8057 0x24b401581930392 0xaac1a782e902f2) (w 0x250c46882e51172 0x14fc012868d0d22 0x125c48a84990fd6 0x227c314894b0132)) (q (w 0x297c5de402582da 0x25cc0268bf88057 0xfe2026c071010a 0x15a43cb821b028e) (w 0xf8c2e284510a4e 0x123c3d683bb0ce6 0x3f43ed86b70d56 0x153c026882d09de)))) (q (q (q (w 0x161c03888610ae6 0x120401588b9069e 0x136268868d1296 0x10045cf864b0dad) (w 0xf9c2f885f30ab2 0x1dcc13f847f0b62 0x7a41148725003a 0x8240f886af0de6)) (q (w 0x28f407c834b057e 0x1aac35d87350efa 0x11cc3d687a50f52 0xba41a782ab0c52) (w 0x16f404341478b8e 0x20cc5b580bd0b76 0xd40a3897d09b6 0x20b40428bf901ba))) (q (q (w 0x1344026892d14e6 0xc04185830d101a 0x24dc239864f05fe 0xaac2c3807111da) (w 0x250c174894b069e 0xac45c85db0d1a 0x248424087eb0132 0x126444f8629004a)) (q (w 0xd60b68497122a 0x2a34044825b0451 0x82407683b70766 0xf941f180b10126) (w 0x11ac0578a3d187e 0xa2437a87c512be 0x24d415e882d04fe 0x1a344a1803511ba))))) (q (q (q (q (w 0x1c443082e90bb6 0xaac2c386291296 0x94490802b1172 0x1fac24b89150132) (w 0x5b444f84810932 0x1c6c1bb8bbc806b 0x23445f383370266 0x2184240802b006a)) (q (w 0x2640388497122a 0x9449084990fd6 0x10dc1e8402b82da 0x161c42284690b66) (w 0x24b456289430d1a 0x297c5ba8bd10c76 0xd5418688dd1172 0x20343e288d109de))) (q (q (w 0x7240e881d3105a 0x24840158193037e 0x120444f8629004a 0x2640388497122a) (w 0x5b44a584990fd6 0x30044e58782804b 0x11cc49c82cc8057 0x20b445c80fd06aa)) (q (w 0x12042768b610056 0x1fac012873311a2 0x218424b89150932 0xd60b6894b0132) (w 0x250c01a856d049d 0x24545b084810056 0x1fac2768921092e 0x842b588610932)))) (q (q (q (w 0x5b449b8099056a 0x1e0c6274035804a 0xd45ee863b125a 0x13b45b080211242) (w 0x24dc2408025056a 0x245424c87eb10c2 0x9604c816d092e 0xc3446e86371171)) (q (w 0x30f4416889f0c52 0x23440e4880d0cfa 0x1fac01284d303a6 0x5b424b89150932) (w 0x1362768430806b 0x8402683cd1285 0x30f401a82b50c6e 0x245404c80250cfa))) (q (q (w 0x218424c84970fd6 0x96240816d126e 0x1f2201ac0cd0fe9 0x1f7a042c1ab035e) (w 0x2b22043c499092e 0x4cc0978205037e 0x18c437f82cd04b2 0x26401a87d08133)) (q (w 0x1ff428a4035939e 0x14dc28f89bd1526 0x1a2424084d10392 0x201a04cc4990fa2) (w 0x2622066c89701a6 0x193c04c87f501a6 0x18ac5788517004a 0x2bc40618481006a)))))) (q (q (q (q (q (w 0x1a2459a4035804a 0x2b0a01acaf1006a 0xd444140998b9e 0x174c1d2834a806b) (w 0x20dc01a4147869e 0x2fac53983e882db 0x244c33d890d14da 0x34c4c1868912f2)) (q (w 0x125c316874f1312 0x94061864f02da 0x1664597416d806a 0x125c25241738d5a) (w 0x5b601a816d0932 0x28cc60882110459 0x1bca0bcc2cb0652 0xaa0f8c2870506))) (q (q (w 0x2d840388179009a 0x216a015c0a710c2 0x252a026c47309de 0xb2c17f804d0c66) (w 0x1241e88289069a 0x1ab459789431172 0x15ac0fb802b0f7a 0x227c01084ed059a)) (q (w 0x1f14468882d01a6 0x74c0df80ed101a 0x2dd40c981c903a2 0x1fac48a807114da) (w 0x24dc4308499092e 0x94061803502da 0x11445d640258902 0xd60a684a88057)))) (q (q (q (w 0x1992026c0df114d 0x3b461f40a79466 0x5e603887e882db 0xc2c47280990de1) (w 0x7b415740998602 0x81631381eb0572 0x1bc204ccc570131 0x315c1c742118d7e)) (q (w 0x2a2127c8e50716 0x61e0a1818715aa 0x64628180970321 0x239212dc26d0485) (w 0x6e40c3426d850e 0x2a04102418780fe 0xc0c18886f0840b 0xe2c1368390855f))) (q (q (w 0x9b41188a8084db 0xd542f14231849e 0x9b615682bc849f 0x285a172c46b07c9) (w 0xa243db43038556 0xca604980a88623 0xe7c1d082731529 0xd7e038896e866f)) (q (w 0x8e611a823906f5 0xdde452830d0ff1 0x14ca1bdc3311785 0xa9411643a588a2) (w 0xf9e1498a94879b 0x1ac220ac1d31739 0x2c9441c443180a6 0x17241de8980886f))))) (q (q (q (q (w 0xd7e0f3835e8913 0x1aba245c1071031 0x115461b44a59672 0x5fe2c3817e88ab) (w 0x123630b848d0ac1 0x1061f2804107b5 0x259c4db848712f9 0x8ec053454f93e6)) (q (w 0x6c43d840a7847e 0x263c112423f8356 0x1fc0fb82c7051a 0x15ce03581c5000e) (w 0x6741aa830f148d 0x16c62ce8a5c8b2b 0x16f65b486a90e51 0x172648b86931289))) (q (q (w 0x1e7c33785e914b9 0x24d437a86bb12ce 0x191431182ab057a 0x185e0698a428bb7) (w 0x189e1ac820b14c1 0x130415e8a0d0cb1 0x196618c862301a6 0x293452783210539)) (q (w 0x9cc557467b95c2 0xbe40b1814e8d63 0x2fe3328185017e 0xf5441e820111dd) (w 0x2fa419f84691746 0x52c0a684950cca 0x6e41f88baf017e 0x14cc23485370386)))) (q (q (w 0x52e0128905098e 0x5362348b351079 0x131c299814b098e 0xbe40b0812e8297) (w 0x2fc24a83d70cca 0x14dc299814b175e 0x26644ad40bf898e 0x75c4e3889f170a)) (q (w 0x199445c82ff02c6 0x2ebc31a894b0c7a 0x5343f5882d120a 0x131c299853708d6) (w 0xa5c0250296 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456732573873856003056359062939966033562222596),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,7674638256168252850309),(16,761166618121920564),(18,2072663),(21,1013430876330262687),(24,16644497510),(25,5111761501465224958596606862622853),(26,999920078253678751),(27,4685909879624235917343),(32,127557309071495),(35,91819959591047),(38,99517480542361),(43,6383334645262242160775),(49,127557107327109),(61,1491011),(66,702645111263600673),(67,15033630807),(69,756692709000028212),(70,314474553079800153585719427120),(71,38365811920806453636391324482660539411576364630033),(76,67128589932964404224782481017440477216),(79,19647332235247982129446937),(83,1153060607593242805),(86,96716463916146683206115345),(89,314474553079777614694311190581),(90,1121493075581239449),(92,16711483478),(94,614086269753972466630901571733),(95,77380587521269540861960345),(102,1035926880811532309),(115,98966516727957),(117,38387564200851427920691238),(119,11437260579666835742739),(121,28317776302989068642133190450579977017154502541316),(124,11437373172956122243091),(127,29231214818158094310440266906184670021275999264785),(138,1117010915759415428),(140,3969690555134157295794631275832246199942234148),(155,16711483446),(157,14093884496541143916583),(160,4503148070054836992469201363058833),(163,314467903286622317148817997871),(165,9445872500154973249688),(166,9445872513349314117841),(169,4462669916623847844076646281920645),(171,708130115659372115451963482134),(179,15369314437),(181,136904768757953),(182,11437661439067005837365),(184,11437535302542707580950),(185,70126184066860771445899396),(186,111225344864159680141066285),(188,1080956828496298008),(191,1139536611954204808),(195,557121078272726585324201902213),(200,68009715161141307633746065),(212,106389051217826614903808017),(237,269899643983874462139260510214),(238,140204444549313),(239,136904298733737),(240,8449478080004202184840),(241,127548785221701),(245,93091014645394101443600404),(247,7221260810945623479514783197593604),(248,15089945617330784911409),(254,99517413433477),(255,8707908163811694452869),(257,810742502202318980),(258,549947482372259778042607226537179384807430),(259,1026919682631049348),(263,32038674285319895036256262),(264,1211526577771626540),(270,1035923583082487942),(271,1035927981531652230),(280,8194885799887981708993058002346016),(281,307041168527758110209454997532),(284,1144019320927789214),(286,77379554359460933263442077),(287,702640713217089569),(288,1013410532143865992),(289,102266259734690),(295,21103847425351937720198863931708792852),(298,1139534415749677217),(300,12148121748),(301,860289795288826018),(303,1135039063399170237),(307,117659958779958),(310,93091568025199964062130196),(311,87971199107207),(322,11437274089914821238809),(330,72845455265533977341075596),(332,9298240004618901233828),(334,1085473625552068770),(335,72845455256526777146785932),(339,1013431426018943123),(343,14905446628856040898589),(347,869283245211238424),(348,11363464596172608667668),(349,1878069767848763421),(353,139654687866966),(355,6678505071188846551193),(370,1044958821762605192),(381,77378373745324965554774164),(385,11437274089915827871769),(392,756683909819277361),(398,262462633392378466706752110620),(399,38387896242220013063675951),(401,869298643609600157),(404,62870046294216368882516103),(409,38388006967746293205008422),(411,77380587377129060528570528),(412,851279847053607069),(413,87971199090833),(414,1139510222534189209),(416,1135012671898681519),(421,93695551342177711003418671),(424,11806208971939372064785),(431,1085473624411103385),(432,869299742987010207),(433,1148524020670759074),(435,140754199838820),(436,869282149525799048),(437,87971601784967),(439,860288145685758111),(440,1148522919883980959),(442,287236245327382478658266857508),(443,7084369465202650300469),(444,2535581006341135292622127065735221),(445,1139536612759609513),(451,2576175538829464527169595507990557),(465,15680241429891399680048),(466,1153045214564942031),(467,136905372475561),(468,887298196832829572),(469,896305396087570564),(476,125358017388676),(480,1468220762757849127),(482,1071984270166843558),(486,8892375571561427640456),(487,1013428127551135879),(488,1035945575865442438),(492,14130777986341454708796),(499,9335137974922786513058),(500,725163659088871452),(501,15053020595190753755202),(503,923326993851793540),(505,932334193106534532),(507,77078319244940828349309135),(508,986377388634980484),(509,119860593524899),(513,9335065917328211648672),(522,9445818456957498237081),(524,38388006895683748747452445),(526,1139536613564719249),(528,13577312604388730724423),(529,136901412175926),(534,8560325195776425787526),(536,123615100138413450204356614),(537,68916926115772027462951048),(539,12617801780),(541,815239503753126021),(545,14647012061239258005510),(554,7637744768021773295752),(556,1117016417277452433),(563,72845344589573134576918664),(580,108203030288100962368938063),(581,6641517000300614287390),(582,108202919607636519708975187),(594,67298414518853128058190319615947718662),(595,1013431976714674336),(610,114852565098911131977130029),(613,1139540462795194525),(617,1148557009844699232),(618,138553499295900),(620,16712081601),(622,119688342092277903713206338),(623,1144031963700273247),(624,38388006895667805359087654),(630,9335083925128846000281),(640,1153061707440578720),(643,9408956492909435797708),(646,968387732626989206),(647,1040456870329131143),(649,1044960471164297352),(655,1153045214430617760),(658,15034138792),(663,13614260143428863828028),(675,68008718888338689780400180),(678,111225344855152483302383633),(679,124826276857168574034927678),(691,716156463525953590),(697,6678482549341814923397),(699,17181909223),(700,9187527986387922763828),(702,140754200436965),(713,279807395833728110513388732462),(714,21104030036378428360342026496738844697),(715,1139542110049312935),(716,1035945575865442455),(717,107598678076773038438522948),(723,309519165997544756919495245870),(726,2271899778577775274351287710793772),(727,13429788193594314162220),(728,14020592917858610585653),(730,132506520756388),(732,5152328797761643523430703074508974),(734,37782842991578435641458692),(735,1080994217999302828),(736,1135039063399170220),(737,1135037413527748780),(740,9482761497890326970464),(741,108203030288100962167349295),(744,14093884496543895789647),(747,1013402835562471559),(748,16644120592),(749,21104030014080092151882122247295901716),(750,77380144848943670346776751),(752,131957436235919),(753,21103847425351937794003856275733217300),(754,1144045712428351662),(757,16710942774),(769,633901471333153050184327233708),(775,16711139414),(779,2352920464969264934159934936055837),(782,15938536382617843548210),(787,314473646274736963223181254703),(799,63145550647122476797166260155119796292),(806,38387674912839417496821815),(812,37783433354930696478933021),(822,14020088509751603191861),(826,16711483489),(829,633898146196650609570183643295),(835,9371662145907978174590),(849,14093884496544566927422),(850,106692389477358200485765142),(851,1769950938648330244),(852,1787965337157812228),(853,3547447),(854,1044960471768170628),(855,1823994134176776196),(856,1153027619224346784),(857,77682782190775287533609096),(858,1032479775975929095683020595220),(860,3514653),(861,3547445),(862,15237560107816880586802),(864,3481873),(865,1769972931565568044),(866,14020088513050674995229),(869,3449113),(870,3514649),(871,3318043),(872,1153060606586691772),(873,111225344864161882049978405),(875,262470492037476332793191841836),(876,3547421),(877,3383583),(878,1153027618216861757),(879,3514655),(880,3547423),(881,93694961032856553415680031),(882,3252517),(883,93996380822013768234164253),(884,14499618272979467206722),(885,2515281263158786803703400460992540),(886,1783483730447679532),(887,14942340130748496445506),(888,1819512527466643500),(889,1842030525603495980),(891,716158662482231443),(892,11363487114170745634845),(895,1026920232118288521),(896,2924855),(898,3449143),(901,314456417052422382028715196441),(902,1139516820744863892),(903,14093884489946423025695),(904,80273342496875),(909,87971199082632),(910,3547457),(911,3252551),(913,3318087),(915,15385134060406556999730),(916,14610384314611744227394),(917,15532708012996233412658),(918,92368775725188),(919,864771401797632064),(922,3416405),(923,3449173),(924,3514709),(926,1116981224716894238),(927,3449175),(928,14130629346660748673046),(929,14020088509751603241019),(930,1134987379439861884),(931,12950091770787864870978),(932,1143994578694602878),(934,3121505),(935,139104932995241),(936,3514721),(937,1080944183911415920),(938,107599010140684363347304516),(940,3416421),(941,3449189),(942,3481957),(943,2576145825245690521095918101717009),(944,2109620692288900960889202582781972),(945,1026924081684324520),(946,1044928025571156005),(947,3449191),(948,3481959),(952,981902380337037398),(954,963850593599782998),(957,38388006967746293204910118),(958,3481969),(959,819735405523927094),(962,1035908187637710950),(963,684627416702812184),(964,1008886589873487968),(965,810728206269186100),(966,657604719426961424),(967,7084373967159050666048),(968,1134992872366907445),(970,129359674799147903906914324),(971,136354073264332),(976,16644497534),(977,70124449775646732236947588),(986,37781330191917463363649565),(990,1116993323170717828),(998,139104932921569),(1001,117659825012788),(1004,93696436785893249061896214),(1011,108505778346419773397311553),(1017,14020088513050473963580),(1023,14130485214428430483478),(1028,6288121434509217922971171281100853),(1034,711649014467035166),(1039,114852565098911132782436397),(1040,689133764974657566),(1043,11474370266987869544486),(1053,435603969843311442845647254387565252804664),(1055,761196308224704645),(1056,1376353),(1057,37783433336941040001228877),(1059,15643410993787695775806),(1061,9445818456959310078105),(1063,9335137996365679403184),(1065,13245334269153927553118),(1066,8855473082259450224692),(1067,1144014365272825887),(1068,99517144924293),(1073,8117436686676624883865),(1075,314474552710676099483480530992),(1081,810733703222796349),(1087,9335137996365679345840),(1095,9445818456959444811983),(1101,2576175538829538215070548713996336),(1108,1376313),(1114,14093884498193834369118),(1119,136905372737705),(1120,389300641935232441916208542080267184160785),(1126,18777495598732707710884520403124232236),(1131,8302034746649542385821),(1132,2352974934330993490893130210467860),(1134,287228385649131817761157406740),(1135,16980582641),(1136,62871706577752443885592712),(1137,6752319063033396625460),(1138,14905541226988472623148),(1139,9445881489758954578080),(1140,1121522216397611177),(1141,59243416400319521383055493),(1143,136349240836228),(1144,7933032305682778628231),(1145,7047444454062500708488),(1146,720660063086346375),(1147,87421443252359),(1152,7748766872050630666602952947974206),(1159,1117016417612955807),(1160,1139540463197888669),(1166,594279228018682811950224908441),(1172,13208422760010325221414),(1182,1013398437112299536),(1184,9335065917328211706009),(1191,96716463916146683877253149),(1192,1720444885033271358),(1193,14093884498192558907423),(1194,7748722306209327001313305380241428),(1195,16644243543),(1196,2353039321721917269672125079879748),(1197,1387141674270367769),(1198,3383639),(1199,3383607),(1200,14093884498192760234015),(1201,3416445),(1202,7564052382712138514580),(1203,3383679),(1204,3137917),(1205,4686035996356855111709),(1206,314474553190408551085338230815),(1207,1085473624411127944),(1208,123709488226454),(1209,1116980129031184516),(1210,2535603292889062664220725840937040),(1211,762606125262424593148619759641),(1213,1157562001754161216),(1214,14093884491596093440062),(1215,1013397337601654920),(1216,13208364209916567396422),(1217,17181909161),(1218,139104932864169),(1219,1121520014353989684),(1221,19275672069133640936976286897315938316),(1222,3121473),(1224,869283249036984350),(1225,5645379301272462032926),(1226,1153054010859307228),(1227,2576175533993503016825790451154975),(1228,2548021),(1230,2629941),(1231,14130642861308592652320),(1232,1720444885033402462),(1233,1040456869590769799),(1234,1720444885033402430),(1235,15089914069593136472110),(1236,122060220342407),(1237,14093884496543291547703),(1238,3137857),(1239,9445872500154972758173),(1240,1085495068646228104),(1241,9445746390018014355616),(1242,2629943),(1243,13208440776058035019846),(1244,869296994543542434),(1245,14020088505352482988085),(1246,1153054010859290784),(1247,14130714927699797540944),(1248,3023207),(1249,66497856775238581711151237),(1250,968383332164452484),(1251,1153060607593291957),(1252,9445881489758954447001),(1253,7896093772740442660997),(1254,1117016417478754461),(1256,127557107761288),(1257,105015844151461),(1258,3416373),(1259,9445872508950931939516),(1260,9445872508949925167261),(1261,855784546259771542),(1262,14130498728525914570784),(1263,314474553190503135476223541328),(1264,6641553030194527731764),(1265,8892375584755768656008),(1266,725165861937872960),(1267,115457101755155197662339103),(1268,1148554259522642124),(1269,127554691555481),(1270,1031448024155627655),(1271,8301741982433502462088),(1272,1013428126947205270),(1273,3383655),(1274,1720444883154198590),(1275,9445872500154973159629),(1276,9445881507353287975065),(1277,16711942312),(1278,111225861386506744799698991),(1279,1144045712428294318),(1280,72846562326919316090921136),(1281,77380144857964063808397509),(1282,9445602257235269116061),(1283,869294244422164616),(1284,9445872482559699689625),(1285,314456417236916848212670988320),(1286,3121461),(1287,6678478047391857713300),(1288,11400650854583918886972),(1289,77682671352606235182931997),(1290,720660063086346385),(1291,11437274089915626545177),(1292,87971199107217),(1294,3121463),(1295,7261870194180952373618037546737702),(1296,2576175539735826751411898984890400),(1297,720662262310830213),(1298,103366241001619),(1299,76775091341554580013359125),(1300,309521885637763895933809229853),(1301,96718751334929821528752159),(1302,3137847),(1303,129757741392005),(1304,76171182140357687318487176),(1305,1139514621721690274),(1306,87971199090823),(1307,1139531116677685405),(1308,11437260579666835972134),(1309,869298644079460514),(1310,11437553318590417379366),(1311,14020097521899197399100),(1312,2352920464969264934159934936088608),(1313,2352920464969264934159934936055828),(1314,633901471333153050184327495884),(1315,2535603292888877994092713793224736),(1316,1117016417277452494),(1317,38388006967726499579748405),(1320,309520072839492420532810653728),(1321,12617949317),(1322,11363446580124630417433),(1323,93696436745360301518741529),(1325,96718677547956825762299933),(1326,14020088513050138124341),(1329,1035927981732978822),(1330,14093884498193834369086),(1331,11437274089915827929119),(1332,14020088513050473963612),(1333,14020088513050473570349),(1334,92919471218836),(1335,96718234826099057001496593),(1336,314473646385435442613838397520),(1337,314470925933311831188131192863),(1338,8302025743298779676831),(1339,127558718431396),(1340,314470926191642825358326612016),(1342,14093884498192089227295),(1343,6715326481396765745206),(1344,14905446628856040955950),(1345,14093884496544566927454),(1347,314474553079809160784370073648),(1348,38387453493345594139607071),(1349,314470321470415540720478142508),(1350,492749102924242514252317917318),(1351,99516540985477),(1352,14093884498192089145375),(1354,1139516821281816738),(1355,1153060607928934560),(1356,8043748802220791185540),(1357,9445746393866908729503),(1358,9445818456958974943392),(1359,9445746396066401747101),(1360,87971467567237),(1361,9445872508401712857269),(1362,32070891245105323380960141256211996703),(1363,93694038668630720082337817),(1364,9372081014208897974367),(1365,87971199107205),(1366,2535581005434108737882547497992209),(1368,103366240837765),(1369,1153060609002873020),(1370,2576175539736601708340870654853168),(1371,1067447680156934276),(1372,314474553190408551085203972127),(1373,3166850113202627106908418604445470220431294481),(1374,4686035992508765560861),(1375,14020088513050674954269),(1376,125906229297285),(1377,314470018906806646048475709472),(1378,2576145825245948775514051426123793),(1379,13208364209916567396390),(1380,963870386419851397),(1381,2576145825245690521095919175467039),(1382,130870389230212331186946065),(1383,14130498728526183006240),(1384,96718751334932020552007711),(1385,123709689569415),(1387,14362673177),(1388,2535581005434108737882547498123296),(1389,9297978754048064987190),(1390,9298194926832661831741),(1391,9297978755151536250903),(1393,111225344864159682825683021),(1394,14093884498192089202719),(1395,16712081633),(1396,968373436358566035),(1397,869283249036984348),(1398,16644759606),(1399,9150553446643297149060),(1400,15033761879),(1401,886440029462144621684131168357),(1402,981897982156210240),(1403,122060220391559),(1404,115758115495227372037423126),(1405,14020097521898996146236),(1406,108312969494662),(1407,1376281),(1408,118207567093831),(1409,1720444884026376251),(1410,981897982156111924),(1411,1139547059999326365),(1412,38388006967746293205024816),(1413,124826276771579287373799446),(1414,1860056473280430142),(1415,136349240860804),(1416,1044962121573073032),(1417,136355616866513),(1418,2576175539735826751410799204818976),(1419,519972560685230346670207241320874834755615),(1420,2941239),(1421,13245041498890372005926),(1422,122408425186410819356295234),(1423,14130485214428430278675),(1424,19275773493563780040301307311226593300),(1425,127241508693904909555367944),(1427,1080983771162443888),(1428,38385793119740276307787798),(1429,1085495066833854599),(1430,127008492937366),(1431,1044960471164190852),(1432,1067480670338154694),(1433,1044960471835836614),(1434,17181909221),(1435,7895918079571503816727),(1436,93091014604860055328292869),(1437,13208337187768711651407),(1438,136904298528880),(1439,70126183859670450447646854),(1440,1035925232349929606),(1441,9445818463007429894320),(1442,1153045214564835488),(1444,549707643026093256057979797638),(1445,16711483518),(1446,37782916652441848634556445),(1447,11275534423),(1448,107598678099293235598630948),(1449,16711483494),(1450,1153054010859307168),(1451,13577744987886713684072),(1452,1085495068646211720),(1453,96716463925153332906426393),(1454,9187491980684071280793),(1455,314474552489265612859512143894),(1457,96716463893624286150385689),(1459,100616052613255),(1460,67),(1461,1013431976714248337),(1462,1013431976714281105),(1463,93091568025198314593337373),(1464,869282149525799060),(1465,855784545857036423),(1466,92919001432212),(1467,13208765042928458195045),(1468,1013396238090027156),(1470,1139547610023428253),(1471,9445746397715132317841),(1472,716156463458975889),(1473,2474741203356326116778611925467156),(1474,11437553313092724842521),(1475,12544781373949824614420),(1476,160950945671164983153298505750),(1477,87971199107093),(1478,14093884498192558989367),(1479,140204444549345),(1480,1013402835562471574),(1481,96717644530285399425548319),(1482,1139543212447015076),(1483,309517049787010571166598676524),(1484,93091900089111838659616788),(1485,8560081976655523029127),(1486,9445818456955887550617),(1487,15385134050509878386741),(1488,96716463925156082222342169),(1489,123709487833223),(1491,96718751334932021088870425),(1492,8560158547195238596744),(1493,8117288054694580748349),(1496,1139534415548391605),(1497,1044949476048183449),(1498,9445818463007429730480),(1500,9371954918370355814558),(1501,1031423831812808851),(1502,92919471218838),(1505,125906699329705),(1506,1144046262788169905),(1507,1040445876421034153),(1508,711647912471830561),(1509,129757943210021),(1510,13208620918393929523301),(1511,71637156738820437802557593),(1512,98966516703367),(1513,968373436425642131),(1514,1121493075581255816),(1515,125906229338245),(1516,122060220457095),(1517,122060220211335),(1519,68010268423848631332905102),(1520,8117414157133615939717),(1521,77380661164108104280064160),(1522,11474167578613002944541),(1525,136904230830134),(1526,16644751457),(1527,136905304703030),(1528,138555176222774),(1529,77378373691277921869865113),(1530,96717644530288698027540505),(1531,1711436585663037531),(1532,1116979029519540358),(1533,999917328065093785),(1534,1035945575865442471),(1535,1121493075581149221),(1537,140754200338601),(1538,119860593524904),(1539,756690507694350397),(1540,1013402835428253844),(1541,51081285320316933118812212),(1546,139100368904345),(1547,6678405983748827086872),(1548,554659404806723919120503537800),(1550,6235720160275651002503),(1551,136899399237656),(1552,14093884496544566591535),(1553,824254950418931862),(1554,824244503850426503),(1555,111225344864159682556985361),(1556,1013409433303359641),(1557,1013410532143866004),(1558,10939957300),(1559,1116993323573371012),(1560,136349912072213),(1561,140204444491945),(1562,96718234970215894479208465),(1564,2576138394884560044429112944885777),(1565,1139547060267884750),(1567,11437553318590417379350),(1569,14093884491596093177907),(1570,115457101755155197461012511),(1571,7084265880767993774144),(1572,115457101755155196991250463),(1573,127554691555352),(1576,8264843959344669401113),(1577,824246703410585736),(1578,11363487114170879877149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc0a680bf1209 0x2fe263814b004a 0x52e48288bf10e9 0xaac1748be5187d) (w 0x84403e414d9172 0x53e27a80be80fb 0x24120b0c0251121 0x9443a4163804a)) (q (w 0x75e0128848830b 0x166a100c4fb0749 0x18c448242118eb2 0xe9631e8025067f) (w 0xbfc54a82631575 0xf5e27d8b4487ab 0x1dc235bca97180a 0x13ec5bf46bf804a))) (q (q (w 0x1c414582248e4b 0x53c54b86b1180a 0x1ac634881d307ae 0x74c348814f0d6d) (w 0x3a45e789108d6f 0x1adc5368403052e 0xea454c8a950742 0x24007801307f6)) (q (w 0x74c1eb814f152e 0x282407446b78d22 0x1a4453684030516 0x274c1ce440383a6) (w 0x100c10189410662 0x1adc11a823b0d62 0xf5c0a780090026 0x80e0e98691152e)))) (q (q (q (w 0xfcc201c62f0f2d 0x1b52358c691029e 0x227c1ea8b850e0a 0x20b4618880d0f8a) (w 0x1ec3f588b9126e 0x134425583a50662 0xee42a586631296 0x2f6c31783dd07c6)) (q (w 0xf5c27d819303aa 0x2b4c007841f0402 0x80c54c86b11746 0x46a1eac691029e) (w 0xfec1eb89710386 0x80c1d283d5001a 0x220a1eac691029e 0x27544ad43fb8c5e))) (q (q (w 0x2e14368870305fe 0x22e4416889f07ba 0xfec2c7805f0fd6 0x70c22e8203074a) (w 0x2ec41e58691152e 0x19842dd8b31099a 0xf2c22e8691099a 0x104c1ee805f110e)) (q (w 0x117426683cb0cc2 0x92c46046b18d22 0x275436f8a5512b6 0xaac5c287030e12) (w 0xd6c386878b05d6 0x1e3400a81e501e2 0x1dfc3888749102a 0x39435883ef0f0e))))) (q (q (q (q (w 0x70c0ea81cd09b6 0x133454b845d0a66 0x1ec34883d507fa 0x24072c203074a) (w 0xc08d424b8026 0x195c306865a8237 0x138c2e6867287ab 0x226401088908caf)) (q (w 0x1ac603687b88cb7 0x2b8a35bc0251155 0x2c3438946d1888e 0x1b7e1c5860d0dab) (w 0x169a382c30f006d 0xe72323c6490c8e 0x16e2324c1cd0646 0x75a204c3ed0812))) (q (q (w 0x161439641d78c5e 0x1c3618783888b73 0x218441a858f13d5 0x1d1c27947118f9e) (w 0x129e26784a689e7 0xaac06480d50001 0x32606484428003 0x12545a484390315)) (q (w 0x110e2c7872c8873 0x110a399c58f1895 0x5ac00680070022 0x44399872c8887) (w 0x2d52399c00d000e 0x10da3a3c1d30d32 0x10da3bfc8390662 0x29da21bc2ff061e)))) (q (q (q (w 0x8dc2a885c103ca 0x2c0a11bc5b903ca 0x1274399435786ae 0x1c00888ef0b73) (w 0xf042b04733801a 0x110c42643c18ac6 0x70c54d44438e66 0x102e20585368ac3)) (q (w 0x18e442484990e21 0x191429785f08e67 0x14be2cf856d0b8e 0x9fc41a858f044d) (w 0x10dc31588690a5e 0x110c39781e703ca 0x1c00887330f0a 0x214221bc865001a))) (q (q (w 0x442f38437046e 0x23bc0eb800d000e 0xa240d6839083af 0x4400381d6846f) (w 0x11ac53a41d7801a 0x110e08589f0886f 0x1cce155830f1711 0x100a2d2c5a50ca1)) (q (w 0x75c1fc83f307de 0x31406786ae8807 0x1e0e38f83c0818b 0x1e1a3c6c62f11dd) (w 0x163c1f080710932 0xeac1d4872d0f2e 0xfcc1fc878d0ee2 0x2fa396c1d707de)))))) (q (q (q (q (q (w 0x3843ba40bf8cfa 0x37c4f7477181b2 0x16c03287748f1b 0x2c9c004872c8f9f) (w 0x117456980130fb7 0x147c29d84f70ffb 0xca2409c67f0a6e 0x258c1ea483380b2)) (q (w 0x130c36b48378e2a 0xc26184831b0962 0xc6e311830f1481 0xe4241ec02d107d) (w 0x15f21c8c315034e 0x183c4a5457d8d26 0x11745184845892e 0x21261db8a2f07ca))) (q (q (w 0xba40d280cb1485 0x10a4337484d8556 0xe44b385bd171a 0x2e24389801b018e) (w 0x2c541c5831b1486 0x191415582e91416 0x6e18a8623069e 0x31e1a682e90dc5)) (q (w 0x22217c42f08e1 0x2222238ca990786 0xd3c44d45bd8c62 0x14bc36e8b088dc7) (w 0x194c4b48a648dbb 0xe841cf82ff068a 0x187c2cf86dd04fe 0xf645c646dd8c8a)))) (q (q (q (w 0x22fc43543d990e6 0x2264010886a90a3 0x2244321885b8ad6 0x18bc0b0485f8c5e) (w 0x2196601886a82c3 0x196e435862f0cb5 0x13bc5de848b0a8d 0x226c247819310e6)) (q (w 0x9fc16982d7071e 0x8242ac822d0e4e 0x1cfc38e87a50c8a 0x1eb43d3886b00e2) (w 0x1a24450834f14ca 0x19fc45186971116 0x2062169c693113a 0xb5e07680fd12fe))) (q (q (w 0x17cc12182630b4d 0x3a4144814903ea 0x1ee424f84a90aa2 0x2c145188a6d0e36) (w 0x14c4296845108d6 0xf8c4e8843f0a4e 0xac42b283bb077a 0x223441c82e10c32)) (q (w 0xb5c3d4877d0b8e 0x1e9c3b3886b00e2 0xd3c53287ad0d56 0xb4a0a4c89d1142) (w 0x188423981490aba 0x18bc448865b02ce 0x228c349886b0b0a 0x228434b888b0cfe))))) (q (q (q (q (w 0x5262de88650d12 0x54e1f884cf02a5 0x5260a4862d112d 0x1ee401681d10265) (w 0x19413f8289045e 0xb5e428889c85a7 0x272245c0dd0255 0x7a41ba409d84fa)) (q (w 0x21ac03282d30456 0x15b43f38ac70412 0x1a4c44e88550b3e 0x187c5c788a30c86) (w 0x5ac4458149112a 0x228213ec62d112e 0xe4213ec27d02c2 0xd5451042d3906e))) (q (q (w 0x254c4b48a688abb 0x163c43545658c8a 0xc542ae427d84fa 0x2e3a32dc4c10c33) (w 0x13f444888a310b6 0x1a5c42f48379146 0x136c2de83d91116 0x52444a861f106e)) (q (w 0x26ac34b888a87b3 0x1e4c4b384db10be 0x1914428889d14d2 0x16f60a48895106e) (w 0x2de406b8b670f15 0x7242de888911c6 0x21aa1ecc27d07b2 0x4c406b878b00b6)))) (q (q (q (w 0x222447181c916f2 0x13043fb45bd84fa 0x16f61ec85bd1073 0x2e5a41cc83907b1) (w 0x1b742bc485b8b9a 0x52444a816b0d2e 0x1ee435888e08af3 0x17bc13f8289087e)) (q (w 0xc145cb85cd0be2 0x1df43f9881f13fa 0x254c3d287a912c6 0x13fc27a8819160a) (w 0x2234010889109f6 0x191430f84db1132 0x151a358c1c90b3e 0x15b444b80710a1e))) (q (q (w 0x21ac2bc888b0d62 0x22542de88390392 0xb5c1ec88370292 0x15ac2fb42d7930e) (w 0xf543cd877d0c86 0x22842cf88730982 0x1ee43fb828902c2 0x222c0e881c9087e)) (q (w 0x22545ae85370a66 0xf6644e82d70292 0xa2416989831151 0x7243dc87f710e6) (w 0x167c28b89e103a2 0x228a169c149112a 0x18941448ab50c56 0x15ac44e88950b3e))))))) (q (q (q (q (q (q (w 0x15e4435450f887e 0x143c445862b1146 0x14e432181490f72 0xb5c44e84ab05a6) (w 0xb4c29c846b07b2 0xb5c44e83d90956 0x1e2a0b0c1611142 0x21440b042d3820a)) (q (w 0xb4e08782d282c3 0x225c1ecc7e7136d 0xb4c24a86390776 0x1ee4439875e85a7) (w 0x64c0e881c91032 0x21aa287c13112fe 0x9fc5ea454780e2 0x22241a78b0910d6))) (q (q (w 0x8242a3850f11c6 0x21542b687e7158e 0x22841698891112e 0x227434b888b0d12) (w 0x225413e82d70d26 0x58433f88a30292 0xd3c07541498c5a 0x13743258a8282c3)) (q (w 0x9f6390871f0dd2 0x287a169c7830dd9 0x28aa16bc6ab0ece 0x15b42cd44dd833a) (w 0x151e24b88928a1f 0x15e60e388e717e5 0x19bc3d682d70f4d 0x9f613e83c085af)))) (q (q (q (w 0x63a2cdc9f312ce 0x2a5455945bd8286 0x2b3c4a845f78526 0x27621e809c8d63) (w 0x19ba21ec4e5132d 0x18bc44846e9869e 0x27cc4b389008ebf 0x11340d447838b8e)) (q (w 0x199c2fc86648353 0x17de34785f68bf3 0x2e02333c10b06d1 0x5c4374478b8216) (w 0xee01d820e82e3 0x1592107c3ed1771 0x8443bc47b989de 0x1fde4e085ee8423))) (q (q (w 0x17c240cc34f16b5 0x8462e3856d0422 0x72400280dd02a5 0x20de08788f482a7) (w 0x96a41cc9ad0715 0x20ca129c2f704a6 0x1ac1e6425b88c2 0xf36396875285ef)) (q (w 0x2f7a230c1d710b9 0xf323a9c14309f2 0x1f72419c0db01c6 0x67c4124851804a) (w 0x127447c48558f82 0x117c1f2485f8fba 0x7560ea872490cb 0x7942d9857f0aa1))))) (q (q (q (q (w 0x194a0ebc1d710ba 0x79618983890492 0x1182124c98d147d 0x13dc05f435f86be) (w 0xd961b289da817f 0x13b227bc2b50041 0x7144e141d783ae 0x6460e0819089db)) (q (w 0x1052329c1bd1839 0x188c33644158d32 0x10de0e084368cdb 0x2fda17bc58b05ed) (w 0x6f462947258c42 0x2ce52580b290bb 0xcda434c68f1565 0x6d40a041e783ce))) (q (q (w 0xcde34c867a8283 0x1faa204c4130811 0x188c2ca467b983e 0x212603488488b2b) (w 0x20cbc1971575 0xbe40c7400196d2 0x145c1f48534831f 0x1d1c25189bc85f3)) (q (w 0xc4c056486b83a6 0x21ce5018a44815b 0x4fe0a1813f0fb5 0xaf2444c68313f1) (w 0x222e15582eb0c46 0x20fa446c64514d1 0xc644bb483f81c2 0xbc416d48938c46)))) (q (q (q (w 0x20c12d42f185e6 0xd3c41c86e884b7 0x102c54d42f3834a 0x9447e440b89fe) (w 0x1e441748616912b 0x74c0e488d3101e 0x2cfa30bc2ab0326 0xbc016842d0222)) (q (w 0x2ec28980490e8a 0x17244c140bb824e 0x1fb2093c5170ada 0x2e4444247918932) (w 0x1fb407a8bf0912f 0x2b7a44bc907112e 0x225e48388970c62 0x1da435587a902e1))) (q (q (w 0x89a0b8c34f0ed6 0x4642f881e904fe 0xeec3a041198b26 0x20bc5548bb31892) (w 0x163c5de8b910a62 0x25ec24c87ed08e6 0x253445f8945112e 0x18b449785170c56)) (q (w 0x22144c18907110a 0x164e4c188848a63 0x20bc38d85d70e89 0x22843148a730c2e) (w 0xd3c2c788e91092 0x185c010474180e2 0x2ec093862514da 0x163c49d87411246)))))) (q (q (q (q (q (w 0x22ec3c8834f125e 0x1a4c4a6862d0c62 0x164c33f897b0b92 0x221428b89070a62) (w 0xaac1748a428177 0x2ee31780ba824f 0x14c60d682891031 0x10cc24884350b31)) (q (w 0x1b429c853b0262 0x15dc59a81d108d6 0x19e033848a8867 0x122e1ed84111665) (w 0x11c22bbc9b316b1 0x13242544593894e 0x2ec4a441438286 0x172424b89168b93))) (q (q (w 0x241c31789488b93 0x43c13746178b92 0x1d161e383e28e83 0x22223c8c4db1719) (w 0x106c2e147ed88d2 0xa241c8441b84c2 0x20be0e78a188723 0x2a8438d80490799)) (q (w 0x1c9436b48898262 0xac45c443ff87fe 0x12043e942b1860a 0x31437841498292) (w 0x1f4e2608b14818b 0x2ef20a4c1490ebd 0x13c591475f8366 0xf2c0368a8c912f)))) (q (q (q (w 0x151a44dc4951133 0x52631788910292 0x2ada040c081053d 0xfc10f426184c2) (w 0x5260a4889e853f 0x2222a3c0d90595 0xa4447980af081e 0x1d8c14e4089846a)) (q (w 0xa4615183310bee 0x52214ec4d91209 0xcc40a4440f9476 0x2ef40dd87be8bef) (w 0x23e40768c3509be 0x241c30a868905b6 0x1ea453286a312fa 0xd3c33587190e0e))) (q (q (w 0x8b45ab83e28ec7 0x158c4db82090776 0x163c3b187690efa 0x171c43a80711306) (w 0x27da2b1c53d0ada 0x64c09647638d1a 0x1f8424c88fa9123 0x10a42f485ac913b)) (q (w 0x2544337838914ba 0x1aec4b387150f3e 0x141a2d6c6f513aa 0x260c44045078a16) (w 0x125c481450b89b2 0x142c34b89130c5e 0x4041e6450b89b2 0x240a44fc36b0bd3))))) (q (q (q (q (w 0x172448348a18c5e 0xcc414883a09147 0xcc624c89028523 0x50a139c273043d) (w 0x28b44a9414389f2 0x1741e648a7970a 0xda245dc0670256 0xf321b4c05d020e)) (q (w 0x234e5478bd30e82 0xf6a471ca350799 0x4145ba48e7878e 0x1c40f048f581b2) (w 0x24462c388489203 0x170a491c50b1285 0x2ac40a4492f882e 0x14e4251853a926b))) (q (q (w 0xfc01e82e68947 0x14e601288f8807b 0x245a49cc61514b9 0x19142ca493b8176) (w 0x25065068a5c8b2b 0x22aa4a2c4991185 0xc4c379494d8932 0x184c4a082bc8de7)) (q (w 0x250618786230c36 0x1e7449cc9390579 0x188c39d87390d76 0x94400473b861e) (w 0x133c26480088f3b 0x25e65068a3e92ef 0x20ea2bbc4690aed 0x28fc52e84ab0b3a)))) (q (q (q (w 0x275435d87150f3e 0x20ee187864508d2 0x230a127c19d049d 0x125c48c4987892e) (w 0x1d644b1863e9313 0x246231fc59f0c3e 0xd1c1584845908a 0xd1e0b588f88563)) (q (w 0x2e224c6c1931711 0xd3c2ed498f869a 0x34c5098b20932f 0xe4000499b8c52) (w 0x1e7c3558c3f0003 0xd3c2708037147e 0x26ce18782e90c52 0xaac16d800105b1))) (q (q (w 0xb6608783cc8003 0x3c00984030d7d 0x1432201c4cd0012 0x2ac4471450d8216) (w 0x281c06f832f17a6 0xb2c0a446bf838e 0x18c12d83ee91c7 0x11742288af480c7)) (q (w 0x3d607a8b36937b 0x22124e0c31505e5 0x270446149c3980e 0x21ba4e0c6451002) (w 0xc5440049c39386 0x3c3ed49cf9186 0x133c15384c90fb7 0x1f6e00987da854f)))))))) (q (q (q (q (q (q (q (w 0xb6c4e9ca2d0dd1 0x276e1a7861b0c26 0x22324f0c79b0fe5 0xc2632287f30612) (w 0x21322d3c5cd0b4d 0xc04521484d861a 0x102e0e1840a93d7 0x274e32289d3187d)) (q (w 0x265a4f7c6931075 0x1e7c0f249f1861e 0x275435d85ad0e2a 0x1ec4ad84bd095e) (w 0xc3c31182eb05a2 0x2f2a0f2c34f0c8a 0x188c523831b0b3a 0xd34399431b861e))) (q (q (w 0x204c28082a68b5b 0x189c18445018cfe 0x19142e3856d0912 0x1e944b18abe9027) (w 0x188c3228a8313ef 0x22dc3fc8377117a 0x23a431881491162 0x2bea1bbc1df0c5a)) (q (w 0x27e645288af062a 0x27e24fec319157d 0x18c445e49f98c62 0x8da4fcc9f91407) (w 0x1bc3f187c305de 0x22d42f54a0780e2 0x27e43c989671406 0x136c05d837703be)))) (q (q (q (w 0x2bea4fccbef1866 0x282645a8a0392d2 0x1fe64fc86310ff1 0x2cc1a7896b100d) (w 0x27da4b5c1490c5a 0x23243fd88b50632 0x18b40a4862312d6 0x25ae05d864503be)) (q (w 0x258c3b38b3b0611 0x1e943d3862714e2 0x22d42b6853d0b3e 0x232c3fd88c70b8e) (w 0x1914168807b1192 0xbce17682f28613 0x2ecc5de86ad0b31 0x163c3168071151e))) (q (q (w 0x1f722ccc62f11d2 0x1f943f087c91026 0x27023f2c2d100f6 0x171c3f282ed0932) (w 0x1e9c3b387a512c6 0x246a3f2c6451356 0x16643f28add15f6 0xc244d587a512c6)) (q (w 0x23a431785270a56 0x18b4322896b1306 0x1fe405d81df09b6 0x18bc27b89088613) (w 0x267411b47e5927e 0x1bc3f787c71126 0x20c2409c31500e2 0x25ae38a84f9129e))))) (q (q (q (q (w 0x52415582e91699 0x24c42b6859f0fca 0x26760ef88d50c5a 0x1f1c14481a70f69) (w 0xaec4b549c188d6 0xf8c1d984350fb6 0xba440989c107ca 0x249447481490556)) (q (w 0x23544088315133a 0x77c2c78c330612 0xaf2184c7f90176 0xba400d8a3f02b2) (w 0x6e18a86230556 0x1fa20acc2ed1741 0x14ac0ac85270b32 0x258c00d81491306))) (q (q (w 0x1eb43d2871d0d76 0x202c1a78b8d062a 0xc2449988cf128e 0x136c61981df0ff2) (w 0x149c5d9401b8176 0x5e44c181c91112 0xcc20acc58f0fd2 0x6c0ac81798c5e)) (q (w 0x1264318842282b3 0x1c44448bb28613 0x166631887d4886b 0x260c293852b086a) (w 0xc2600d858f0612 0xffa3fccc290291 0x29c4287866d0842 0x1ec2cf89b70c4e)))) (q (q (q (w 0x1d9c3ac85c705a2 0x188c3d4877d0f4e 0x1e944b1864514d6 0x149c1f143ff916a) (w 0x260c03889e51112 0x77c2c785170fae 0xf9402f83d08843 0x26f43ed83b307b6)) (q (w 0x207427f850309f2 0x6c4638421170a 0x1eb4355858f0612 0x232461988d5116a) (w 0x136c05d81df0c5a 0x15b41ff43d182b2 0x56405d84db07a2 0x232c31688c90612))) (q (q (w 0xf4661981df11aa 0x2d4417f81e90591 0x231c30f859f1412 0x1d641e8814911d2) (w 0x232446a88b50f4a 0x2ec26d8c330c5a 0x2c221e8c1df02b2 0x167c0b08b510eca)) (q (w 0x1e943ac834f0c3e 0x15b43f283db916a 0x23f21ffc58f09b6 0x22741ff87e30932) (w 0x5243fc88e90c5e 0x1fba1ffcc330c5a 0xaac4ad82bd144e 0x20c427f89088843)))))) (q (q (q (q (q (w 0x140e1558a170932 0x260c0e485270869 0x266428145278b1e 0x19ec61982e90842) (w 0xf441ff830f0c46 0x149c05d81590612 0x3443f144218036 0x1084059834f0bb6)) (q (w 0xffc174830f0a4e 0x6c05d862d07a2 0x6e4c2830902b2 0x9c411a85c31685) (w 0x11a45998a4513fe 0x6e45f801a82b3 0x17c4391824511c9 0x1df41e08a6516a2))) (q (q (w 0x1e6c59d89670eb6 0x22344ba87930f32 0x167c2e387e70a7a 0x1ca211ac6450ada) (w 0x91621283c10e3e 0x9c634b81d30db9 0xf8421f83ad12b1 0x462184c0711766)) (q (w 0xf6c24684e70c9a 0x2b1c104861f0a7a 0x1f9c2b684890c4e 0x1ea43be87a50eb2) (w 0x46632285c70dd2 0x23a431787e10fba 0x2da42c780b30292 0x2ec2cc862d0fc6)))) (q (q (q (w 0xc221e8c58f0f9a 0x167c2b683d90776 0x22ba184c5c70a7a 0x67c56243ff8c62) (w 0x11ac1aa84ef0f76 0x3a42b384351036 0x163c5368bbd0e36 0xdda210c0710bce)) (q (w 0x10840e481bf14fe 0x18c4424862f1156 0x188c187830907fe 0x2ec2f3858f056a) (w 0x188418483fe86ef 0x163c1bb814911d2 0x1b1440243778176 0x23a44b186210612))) (q (q (w 0x1ba40a487f90f4a 0x30cc2e383770166 0xc2605d86450b1e 0x25fc0df8a8f113d) (w 0x201c47e8abd1052 0x18b40a487f90c5e 0x3024066437780e2 0x237447e40cd8186)) (q (w 0x1e8c31788291162 0x7245508bbd113e 0xad406680710b1e 0x18f421640cd8c5a) (w 0x3a461f802f1162 0x2ef438d8bd101da 0x1c42c7862d14da 0xa2456843ff856a))))) (q (q (q (q (w 0x7440df87c31052 0x1c7435583ff0326 0x201c2608a3f0f3e 0x18841bb830f019a) (w 0x1f3405d83d10612 0x179c2c78c4b0c5a 0x5740be881c819b 0x144a0bec193037e)) (q (w 0x3a448888c716ee 0x29940be8a6d0e36 0x1b644f98967116a 0xc6432a879f0f26) (w 0x179c3fd84c101a6 0x2614038862d1192 0x25ec0ef86210c8a 0xad428b858f0c86))) (q (q (w 0xc262ac82e082fb 0x1c9c355877d0bea 0x1eb43d287a904fe 0x2a441ad822d08e6) (w 0x207402388c30556 0xf34076862f114a 0x1c6c21f878f113e 0x72421a8aa1177a)) (q (w 0x23242e385e702fa 0x188432280710c5a 0x163c321897b03be 0x302c461417d8a2e) (w 0x524474862f118e 0x232c31688c902fa 0x77c06687d703be 0x5f645f88ce819b)))) (q (q (q (w 0x202c4158abd1141 0x2ec45f81c9037e 0x31c45b4377930a 0x1fe455086ab0f46) (w 0x2af453e880b0f5a 0x261405d80710b1e 0xddc3178903177a 0xb459f43d1917e)) (q (w 0x20ac08485d7113e 0xddc5368bbd07a2 0x163c31688bf00e2 0xddc45f87e886ef) (w 0x312c0ef80cd02fa 0x31c48440cd8b1e 0x23a4317895f0292 0x2ab41c689250e26))) (q (q (w 0x261405d88bd10ae 0x5f60ef88d50512 0xdde29e856d06f1 0xc54260863102f9) (w 0x6fc3e388111062 0x23540c981d10392 0x2ec45f894703be 0xbc216417d930a)) (q (w 0x67c1878126805f 0x11ac47487c70292 0x20c45d9851310ae 0x163c3a486870092) (w 0x2ec31081df11aa 0x1c438d8bbd130a 0x22f40be8a6d0186 0x49c001802e824f))))))) (q (q (q (q (q (q (w 0x5f4536862f0c62 0x18b406687ef00e2 0x1264017c58f1866 0xf92066cc330586) (w 0x7042358535170e 0x18a450388290f86 0x143c0f185ee824f 0x49c2e383d90ada)) (q (w 0x250439d87990eb6 0x3442cf87f3046e 0x2e9c3bc86450c52 0x2992093c30f0e2a) (w 0x5f61aa8ba7135a 0x78e05984990845 0x18b40f189971161 0x28420f1c30f01a2))) (q (q (w 0x24cc45b888b03ca 0x191431480d103c6 0x5e401741e3861e 0x1fcc4b1812682f3) (w 0x6c31681e302f2 0x334322802f0b1e 0x256c4a64127861e 0x49c349862f1076)) (q (w 0x163c05d830f0c62 0x49e314802f019a 0x14dc07a82ff1319 0x1e7426889af16fa) (w 0x1adc1a782ab109a 0x49c34486310c5e 0x18a401780cd0036 0xc6450888928037)))) (q (q (q (w 0x251207ac6290982 0x6c093c1df0c5e 0x302c467401b805e 0x232446588c71186) (w 0x46445984f682f3 0x91208cc07b0ada 0x171c1ec856d0fce 0x240c1ed853d046a)) (q (w 0x22ac47d88ff11fa 0x2ec31081790932 0x18c445f898500f6 0x6c0a488e90c5e) (w 0xbc0ef858f0c5a 0xd3c399401b819a 0xaac1a78a4282f3 0x1f6c569874483c7))) (q (q (w 0x22ac08c88b683cb 0x18bc31885eb115e 0xbb4177814911d2 0x261405d88bf0b1e) (w 0x46631788c28177 0x33400d80bb024d 0x99c456401b805e 0x2312066c14905d6)) (q (w 0x97c26c8127930e 0x154416483b30cba 0x33411ac1f90aaa 0x260c318858f0036) (w 0x1c43eb40cd8c5e 0x197412f86b309b2 0x15542a882c90766 0x9164c1858f03f2))))) (q (q (q (q (w 0x2a1a12fcaa51321 0x10fc35587270612 0xf8c3d687a504fe 0xd6c57284ef1736) (w 0x1e2441280470092 0x2ef438d889f01da 0xaac03885c704be 0x125c45687df121a)) (q (w 0x163c00d862d08e6 0x1a5428581670c62 0x52431186451306 0x1efc0d085208587) (w 0xf8c3a882a1087e 0x11c02487ab1736 0x20841e684df12c2 0x163c5de871b113e))) (q (q (w 0x1c44c186950cd6 0x1efc226843c8613 0x64c0de81cf1046 0xd1c45584b50612) (w 0x18c42c782c30fba 0x228c28581670c5e 0x33412281270d16 0x33600d89830c5e)) (q (w 0x1f7418481c71001 0xe645ff8a28824f 0x125c3ee8309024e 0x300c31782ab093a) (w 0x99c25a864502ce 0x2b92093c62f0c62 0x3b4412835b0ffe 0x21c12f8bbd113e)))) (q (q (q (w 0x49c45688f90556 0x18bc34581671146 0x18c400d84d91806 0x462066c149019a) (w 0x33408cc8c5092e 0x18bc11a40cd8036 0x163c00d80cd1306 0x1e4c223859a819b)) (q (w 0x167c2b68a6912ea 0x49e322853d0b8e 0x23e208cc01b0231 0x127424c82358c5e) (w 0x1fdc13e42458036 0x174409384b90a36 0x19142b6853d116a 0x18bc47d41278b3e))) (q (q (w 0x171c093425f892e 0x18b431788ff11fa 0x19443c9896716d2 0x125c322850b0b3e) (w 0x228a093c625096a 0x33412f81270c5e 0x49e08c89830d16 0x8ac13f82090ef5)) (q (w 0x97e038858f016a 0x9fc4f98bcd0459 0x7a45a883750eae 0x18842cf807104be) (w 0x242c3ef85c70ada 0x163c316890d12f6 0x142c4c18245024e 0x33600d80cd0232)))))) (q (q (q (q (q (w 0x46632b86d104f9 0x1bec4f989670efa 0x15b429e85c70dea 0x9164138a3c824f) (w 0x214406880ef0949 0xaac122820d0ac6 0x15b42e3807b05d2 0x18c435b834f004a)) (q (w 0x144c3568bfc848b 0x1bc1658a53045a 0xe2c13f87bf05fe 0x6bc1768bf50a62) (w 0x2ff4597425f869e 0x2d411681f70d5a 0x2d6038858f0c5a 0x16843b48b1d108d))) (q (q (w 0x7a41dd8375136e 0xbfc16582c90a26 0x6ac05a827f071a 0x21440388c150f3a) (w 0x18b4122814904be 0x171c03d853f0b1e 0xd3c01288ff0c4a 0x1aac38e86310d6e)) (q (w 0x58447b84de848b 0x82c3b882510552 0xabc16582c904c6 0x9fc0d5838d05fe) (w 0x214460a80b50f3a 0x19ac2c7862d04be 0x23fc2f3853f06fa 0x58631886b7069e)))) (q (q (q (w 0x8c42b181af10a1 0x9140b0814905d2 0x23fc31886b70e3a 0x1eb408c4161804a) (w 0x49c0b0876b0f02 0x18bc35b88ff069e 0x1a7c318807b004a 0x179c335801b1306)) (q (w 0x14f42e380cd06fa 0xe4444041198ada 0x22a423584690f6e 0x58612b81fe824f) (w 0x52201ac5090069 0x9c41b341ff865e 0x612118c4990fa2 0x21ea122c8850c5e))) (q (q (w 0x1364440862d0462 0x91431588870d2e 0x28e2118c62f10ea 0x15b43aa42458d56) (w 0x97e4b4888c84a3 0x1d82118c23113f5 0x5220f6c3b103da 0x8c4441426794a6)) (q (w 0x82c10680c484e3 0x9f61e1850c818b 0xaa61cf83e70739 0x1512157c3c311e1) (w 0x220a161c5a30da6 0x1f4a165c87b0c5a 0x21bc45487f51386 0x16244f743098c9e))))) (q (q (q (q (w 0x1c1415e888110ee 0x21ec437830f0166 0x22a4441862d0462 0xcbe15586210186) (w 0x21bc3fa81990611 0xcbc0a443098c42 0xc2457f87d101be 0x18ac441430984e2)) (q (w 0x1a742e38b52865f 0x1d8a1a3c8871102 0x188c35a436788c6 0x37e06f814886eb) (w 0x5220f9c1f30291 0xb340a442c98592 0x7f60fe8148859b 0x522190c3210291))) (q (q (w 0xb3c0a4432d865a 0x38e0718148859f 0x522074c2b501d1 0x3640a440db81b6) (w 0x386070814881b3 0xd0a0fbc1f70291 0xc9c0a44343856a 0x7e60fc8148864f)) (q (w 0x522103c2b5040d 0x1acc0a442c5858a 0xce619c814886f3 0x52212cc2590291) (w 0x2a3c0a443999466 0xf6e560814887a3 0x5221f3cae90291 0x2a8c0a443ff90b2)))) (q (q (q (w 0x108e37f81488843 0x522212c5970291 0x271c0a442fb85f6 0x10d65d88148885b) (w 0x5221a0c2b50681 0x2eec0a4444790c6 0x12e65e98148894b 0x2f4221dc43b0291)) (q (w 0xad407344e7856a 0xad65eb814881cf 0x5220f0c1e10291 0x28940a444f7982e) (w 0x14265e181488a07 0x522286cbe30291 0xb1c0a441d783ae 0xcf619e8148858f))) (q (q (w 0x5221bdc37b0291 0x29c0a4417f82fe 0x143e2b98148814f 0x52219bc3370291) (w 0x20cc0a445278f1a 0x156641f81488a7f 0x5222b1c8d30291 0x1dc40a442918522)) (q (w 0x13602681488acf 0x5222a3c5470291 0x24040a4457391ea 0x166635f81488b2f) (w 0x52205ac0b50291 0x3f42d64149941e 0x16861558b6e8b37 0x9c22d1c4e71469))))))))) (q (q (q (q (q (q (q (q (w 0x171c1e04415882a 0x10a427945ad8a7a 0x174606e88ea8853 0x1c2a0efc1df10e9) (w 0x26022edc20b0506 0x17ae50485c7090e 0x17be3f5801b0fa1 0x1ff22f8c63502c5)) (q (w 0xebc31f45f588a2 0x258c3928b970dae 0xc9c167463f8b3e 0x9ac13a80ae864f) (w 0x203213ac3390396 0xc6446c465d839a 0x14ea336c62101a6 0xf5c4e68a9f1492))) (q (q (w 0x1a1e18286f28cf7 0x1a2618a86210ca9 0x188c4ea89631271 0x1ab63228b168d2f) (w 0x11c2359c923119d 0x158235ac4c7099a 0x238a35fc4690d32 0x942e446c58bee)) (q (w 0x1b460e8843a8b93 0x147a369c62113f9 0xfd61f683f509ae 0x14ea0f1c2e903c5) (w 0xaa226bca9d1876 0xbc411942a98d1e 0x1c74355838b187e 0xc345c442f1869e)))) (q (q (q (w 0xbc43a451f8556 0x2992017c905023e 0x1da449446f39406 0x171c38382d70df7) (w 0xde237fc34f147a 0x1efa1bcc4a50f9e 0xc6c10481b105ee 0x23e417482ab09c2)) (q (w 0x162c322834f005e 0x193c4828379120a 0x26cc4bc82bc85ef 0x12d417482ab061e) (w 0x273c124838c857b 0xa3c3df804d0362 0x2d4461827f054a 0x1a7c17b88fb0c3e))) (q (q (w 0x230c1a7864f0cd6 0x12d401788f9120a 0x187c15e802f11f2 0x47c34f82f711f6) (w 0x193c461802f11f2 0x13648289830cd6 0x136026860f1209 0x23ea05ac74f1209)) (q (w 0x18ac484811903ae 0xbc47c862d11fa 0x75e05a8903120a 0x92641188210ebd) (w 0x1eb413f86ab1011 0x59c124870f1512 0x4644cd88fb1002 0x1c4307834f0b8e))))) (q (q (q (q (w 0x18b447e858f1306 0xba401788f9120a 0x2d448181d70556 0x13602689071186) (w 0x22aa05ac4090771 0x136482804d0c62 0x2414026868b1305 0x24141d3804c8233)) (q (w 0x1b7460188fa82cf 0x240c08c8907009a 0x183c31688fd02ce 0x20f459f4167920a) (w 0x40441081070f9e 0x18c4316817b177a 0x75e48281670c82 0x2002124cac91555))) (q (q (w 0x1f3c2b380d70832 0xaf6098812d00b6 0x1efc09a81a116bd 0xe4c1ca82a105fa) (w 0x1dd4023822d1752 0xaf407680710e36 0x208c26f835b0492 0x241c0b3864103ae)) (q (w 0x13401788f90232 0x18c4455862b0c1e 0x11344814167920a 0x68625d843d053a) (w 0x208c0d08119120d 0x73c0de88010f7e 0x22ac0b38193038e 0x241402686310c1e)))) (q (q (q (w 0x13643a802f11f2 0x1c1a08cc0df11c5 0x37c09941678df6 0x70e0e183368343) (w 0x239a0ebc40d0b81 0x10214ec00f08a6 0x2aa020c29d08be 0x267c62240ab84c2)) (q (w 0xa762fa853284c3 0xaf61a680fd0a3d 0xbde53e83551071 0x205c3db843715ad) (w 0x1c74454817d046e 0x28fc25a88770f5a 0x188445a87a512c6 0x37c19d831082fb))) (q (q (w 0x72443680b30dc6 0x22a40be87d10c62 0x13043fa84b510ee 0x22d43d28963147e) (w 0xc3c471417d8c42 0x21bc441817d05fe 0x2db427c81e485fb 0x1edc40b806300b2)) (q (w 0x179c41a85310612 0x19d443b8583026e 0xbf406d85e70a7e 0x4643e887ad0e3a) (w 0x5f417f89c3061e 0x22d443788830c9e 0x205c18884dc80b3 0x16445481b90396)))))) (q (q (q (q (q (w 0x270c18781190fa2 0x19d40be887705fe 0x1c74327886f1106 0x16613888b50f5a) (w 0x1724031c3fb10e9 0x15f443b405980b2 0x220c02c88810cea 0x4de260868880b3)) (q (w 0xb2c02c832f110d 0x6068800080b3 0x5f627484f107d5 0x1b0c30887210781) (w 0x5220f2cb030cde 0x220443680b301be 0x14dc3e886930c62 0x172426d81b90932))) (q (q (w 0x8c4437862d10f6 0x205c441867510ee 0x21d4197888709de 0x14d20a4c05907f6) (w 0x12643e881bf024e 0x130432a879f0e3a 0x205c0a487f51386 0xcbc44384ef0c8a)) (q (w 0x8c433a886f10ee 0x6142e486211106 0x16426d83fb10ea 0x49e55e85c880b3) (w 0x270c1878119169d 0x1e944b18a3f05fe 0x9402c84ab1506 0x21ec118886f0c42)))) (q (q (q (w 0x220c5a586450c5a 0x2cc04540598b92 0x1f440df863110da 0x16427788170932) (w 0x21bc316887b0b92 0x21dc4418b4b0462 0x21dc4418b3d1082 0xb2a02cc0631082)) (q (w 0x220402c88790ada 0x16241fb815880c7 0x2782045c62d0d26 0x1d5c3ae854f0702) (w 0x19142cf82510422 0x23403683108233 0xeec24383ad07ba 0x221c1ec811900c6))) (q (q (w 0x22c44085010b3e 0x21e43128c0508a2 0x21ec2e4818500b2 0x220c118886f0c5a) (w 0x21d424c87d10392 0x11e412f408b87f6 0x221c44081191342 0x136c33f8693068e)) (q (w 0x133c22e84a70a76 0x61402c88790c4a 0x21ec118886f0b92 0x1f440e488830c5a) (w 0x5261fd88750932 0xc4c18288cd0119 0x17ac2448487075e 0x221c3f383d90232))))) (q (q (q (q (w 0x220403185010b3e 0x21e4312887110fa 0x8c443785c900b2 0x724441862d10f6) (w 0xfec43a84990fa2 0x18e0a4808b093e 0x132403186931095 0x12643e881490116)) (q (w 0x18e1fd88751106 0xa0c14383050c7d 0x18c578408b8f4a 0x220a031c3fb10ea) (w 0x466240852515ce 0xf64443867f0865 0x1b423583dd0776 0x9443db87d1075a))) (q (q (w 0x1c743ad83910932 0x270c1ea879f0f32 0x8c443d886f0a4a 0x22042cf88830c5a) (w 0x942e484c10232 0x16443c88a90902 0x16605c80630fea 0x184c37c8a0d0da5)) (q (w 0x1e5439c847f0c36 0x16602c888280c7 0x13f433e80bf0539 0x2e6263840280db) (w 0x8c205fc4cd13ad 0x18d44a581198036 0x61601289088293 0x18ac0b142118292)))) (q (q (q (w 0xba0a4c1490422 0x17ba017c851004a 0x2602017c02f0406 0x2f1c02c42118ece) (w 0x8c6209845d0792 0x54212fc62f0b21 0x124c33280c1064a 0x394216811f01ce)) (q (w 0x2cc41ee825f00d2 0x104c205814f005e 0x73422e84cd0a66 0x5243358691152e) (w 0x39e2dd82310b6e 0x2a9c2b68b1915e5 0x1cf4490892d06b6 0x6c21a82eb0556))) (q (q (w 0x2a5c01781490a2e 0xdf42db86b30b76 0x39c1188691099a 0x53c12540e780b2) (w 0x8e41cd42318d22 0x163411185bf0497 0xee400583dd00e6 0x197c2b081d501ca)) (q (w 0xf0c59886910402 0x46a100c23108a2 0x2e144164005800a 0x13c09186c712be) (w 0x161c17580d107c6 0x152c1f1411b86f6 0x18bc08d807307ba 0x1407282010016))))))) (q (q (q (q (q (q (w 0x7542b080ed0326 0xf0c228897107ae 0x1a4416880e70462 0xbc08f81490cd6) (w 0xd6c4cc8aa6800b 0xaac175873d12b6 0x198c17f85f70c5e 0x1a441be851707ae)) (q (w 0x2e002802f0292 0x2c11884cd0cc1 0x5243358691000a 0x1408c8162800b) (w 0x2e1458058800b 0x2412017c4f50f2d 0x7dc167407383be 0xba40cc82bc81cb))) (q (q (w 0x46e42989b681cf 0x257c4b3813b1471 0x99c477413b86b2 0x218461183390a06) (w 0x38c1ff414996e6 0x58a0a4c149185e 0x18c43f541d58216 0x7d60fa805883bf)) (q (w 0x162100c58100b1 0x86402c42238a12 0x12d425b880e8433 0x1ae03580588463) (w 0x16400d804d10bd 0x99e4df866e84bf 0x602031c0d300c5 0x1eb20c0c4f10122)))) (q (q (q (w 0x2be433842718dc2 0xa762ba80588517 0xb3215ec58d00b1 0x7dc02c42cb81c2) (w 0x2462165c2cb05fb 0x8bc02c43098c6a 0xc460728058845f 0xf3434c8b9d00b1)) (q (w 0x162192c1d30972 0x18bc48a41f383e6 0xc9602682cb064a 0x16202dc05b00b1) (w 0x165c02c432f8b0a 0x1e944b1888d1216 0xf2c24a84db116a 0x2bac260810f001a))) (q (q (w 0x86e10d8058866f 0xcde19b86391219 0x1640f0858d165d 0x244c001800d00ba) (w 0x306219bc3cb066e 0xc0bf83b9055e 0x1640bfc05d0796 0x185c1e58495041e)) (q (w 0x6f4087866b066e 0x10341ee42af839e 0xabc18443378826 0x162157c04d064a) (w 0xabc3a041f983f2 0xe82157c325009a 0x9ba149c6990526 0xc9408782af03a6))))) (q (q (q (q (w 0x364166426f809a 0xa463478290855f 0x158a184c0d90d89 0x2cba148c77f0522) (w 0x278c0f081f7138a 0x15cc038858d06be 0x71c17d844683ef 0x1a6c11880df03fe)) (q (w 0x2dd2118c4ab0a2e 0x1252072c0e505b2 0xf344e2817f041e 0x3940e780e1024a) (w 0x118414880710cce 0x6a2072c3090bee 0x1f14272888d0e9a 0x248430b8231101a))) (q (q (w 0x16644a581cf105a 0x199c0f080e50d66 0xdf4317856300e2 0x13413784610a2e) (w 0x1f12072c04d03ee 0x43c47741258876 0x39402c417f820a 0x6a6112805881cb)) (q (w 0xc420fbc21500b1 0x18d4072420f81c2 0x85624b80e5809a 0x2452112c4971229) (w 0xfd428a4215842a 0x74c53680588463 0x9bc315821484df 0xe7c4dc80588523)))) (q (q (q (w 0x2ae441282b706c2 0x246445688030982 0x7fc17f80e5023e 0x179c2308321065a) (w 0x185c13782910c42 0x39424b88e30bee 0x20942608ab88523 0x125c48c88ad1006)) (q (w 0x142c10a42b78c42 0xada148c29104de 0x17dc30b81ff05fe 0x9bc47180e50cd6) (w 0x24643408914856f 0x125c148826f056e 0x15642f442b781ca 0x238c148839716e2))) (q (q (w 0x1a5402c82b70ca6 0x856148826f042a 0x227a137c9370041 0x8402c429187a2) (w 0x18c41ff87bc856f 0x30b4207805906ca 0x8c210ac21511c6 0x162118c74710d6)) (q (w 0x47c38886850a1a 0x15ac15b42d983a6 0x252c49f80e502d6 0x24cc15b42d985b2) (w 0x3940b5856b09b2 0x1a640e18230856f 0x120415b81631286 0x1c4410a80df01ca)))))) (q (q (q (q (q (w 0xb6433581d3023e 0x24840f080588463 0x1c44416805d0f72 0x8c439682d9023e) (w 0x185c26080e101b2 0x394240880d02c6 0x17645c821501be 0x1cb402e85d700b1)) (q (w 0x8c410a80e101b2 0x8c439681d316ce 0x17610a80e101b2 0x1720f0c98300b1) (w 0x142c112405d8232 0x24fa02ec0e500ba 0x9bc010862b019a 0x2492010c0e506fa))) (q (q (w 0x15b4490862b019a 0x1642cb837d0042 0x8602e811f0e22 0x23bc43085971345) (w 0x24b410a80d901c2 0x5aa02ec0590042 0x125c48d890d0b06 0xda445888290f72)) (q (w 0x18ac318850b1262 0x130407080d90f0a 0x39424088950c2e 0x17431680df100e) (w 0x782010c021042a 0x33402c405d8d02 0x6e00d8058819b 0x17624b805d1232)))) (q (q (q (w 0x17602e837d0199 0x17602e862f0099 0x162066c6450da5 0x8ac02c40e58b1e) (w 0x8564b7805882d7 0xe2a112c2bd07c1 0x2fe2115c30f05d2 0x143c40a42318e82)) (q (w 0x6643d9426f8fe2 0x49447742b7834e 0x1e240d58014824b 0x6ac0d187f085b3) (w 0x21462887de85f7 0x540cc8814810b 0x1eca184c0e101b2 0x1fc440a81a700c2))) (q (q (w 0x5403087b08623 0x40c1888199033e 0x64c0968a350266 0x18c415b880c802b) (w 0xc24612813100aa 0x2d9a00ac193002a 0x18c43cb40558326 0x3641f783f307f2)) (q (w 0x30ac08f871101c2 0x30aa00ac01500aa 0xdba02ac01501be 0x4b212cc03d04b2) (w 0x560c9801501be 0x64c416819f0249 0x5408681030c62 0x68c40a401580aa))))) (q (q (q (q (w 0x2f2442a40558f12 0x68c1ff8876824b 0x434081805501c2 0x205a02ac0150212) (w 0x15441281ab04de 0x4240868103024a 0x8c1664055802a 0x1540c980e10252)) (q (w 0x96437b87888047 0x47c38880df0252 0x69c5c087c08207 0x15401181031006) (w 0xb62084c0150326 0x42406c825991ee 0x40c40181a70f82 0x15400a8193104a))) (q (q (w 0x96411f41038046 0x5406f80d905f6 0x15408188910046 0x200c06f8a148047) (w 0x5ec0cc81a3024a 0x64c00a80550046 0x5942328328802b 0xfc0c88189001e)) (q (w 0x8e049814305c6 0x1561b7805700b1 0x1fc49a818702dd 0x40e318891480af) (w 0x5408181af03bd 0x254235801e8207 0x1fc21180a8803f 0x11640a480e307b6)))) (q (q (q (w 0x2543188143185e 0x38c02b407f86e6 0x15c3188c2e80af 0x2b9c43040578672) (w 0x1fc02b809588c2 0x20b40ce87ea80af 0x64c02b801b00ff 0x16202bc103002a)) (q (w 0x44c27b878707fe 0x1ebc0cf87cb022e 0x2a602b8155002a 0x4260d686310f89) (w 0x16202bc0570152 0x4240ef40a9842e 0x540ef4109802a 0x243c04183288227))) (q (q (w 0x2041b78141007a 0x20623788610126 0x50c14a80830f2d 0xb9c0c88149043a) (w 0x45e040846f0c76 0xce40fe850311dd 0x45c092c37306de 0x492040c8610102)) (q (w 0x7c477411790c2 0x52410e8b410dee 0x14fc08b863b05ce 0x9d4471401f8102) (w 0x154173803d0046 0x7c049875308b2 0x674318882d10c2 0x40c02b81090226)))))))) (q (q (q (q (q (q (q (w 0x6943f5401f8326 0x21400d8023901a 0x2fa00ac015003e 0x8a402c401f8d1a) (w 0x15e04a83a880ab 0x15c3c485b90751 0x162c02c405791de 0x21623485f48103)) (q (w 0x3152049c1b504b5 0x1842e8409585d2 0x2fe30f84c480c3 0x2d8a081c6290b41) (w 0x174c3134109833a 0x22613c80888227 0x5e205dc0bb1151 0x3540f6411785d2))) (q (q (w 0x49633685c881ab 0x169a0a0c2e90dfd 0xc3c34b41498b9e 0x5be177824e82cb) (w 0x18a0bcc56d0b59 0xa5c02c40638632 0x62614d8058830f 0x1620c8c2a100b1)) (q (w 0x161c02c41a58546 0x7b62bd805883bf 0x1620fec2a500b1 0xa3402c4217851e) (w 0x1be0378058843b 0x162038c07100b1 0x17c02c406580ca 0x84e109805880bf)))) (q (q (q (w 0x1620fdc1fb00b1 0x88402c406980d2 0x89e11380588443 0x89202cc22d00b1) (w 0x1c4402b83ab00e2 0x1e2202bc3cd023e 0x1e1c1e6849d15ce 0x2c4202bc8ef00ae)) (q (w 0x17f40eb422588d2 0x8a6100860483af 0x8b649b862d124d 0x18b43f1805d1191) (w 0x62410b8242847f 0x93e25a89ba8313 0x252c20e85071135 0x279c4a487c501da))) (q (q (w 0x259c1158c3505b6 0x1e043bb871d0d56 0xaac17481a310c2 0x32415f422b869a) (w 0x83402a86ed03d2 0x9fc14383010412 0x2e4c1c5834b14ce 0x18a438e86ab0d76)) (q (w 0xd3415582e90346 0x7ec1db806084b3 0x1074283889b02fe 0x93c4f389491296) (w 0x77c12c879f0f5a 0x23b449b886100e2 0x156c4af8a6680c3 0x153461a85f30e26))))) (q (q (q (q (w 0x1843e2844d0512 0x186174834d0456 0x4aa115c30f1731 0xedc019424f80e2) (w 0xaf41f1403383f6 0x13ec017425980e2 0x252c565882c805f 0x6a431b8c2f04fe)) (q (w 0x96e054803d05ce 0x1c6c098810d00ad 0x9be02d8056821b 0x9d6083810100ad) (w 0x23e213cc62b1229 0x11ec1bb428d810e 0x9fc02a428f88fa 0x4b403581d8852b))) (q (q (w 0x8d448a4297825e 0x47c043c087046b 0xa8603889928537 0xa6c3ef805d1229) (w 0x15fc432429b918a 0x2c043c142a38766 0x15a152c96712fa 0x40408382ab0596)) (q (w 0x2a4424188250c3a 0xd3c3d689510c8a 0x40613c89190536 0x4c40c98a5b07d1) (w 0x1eb411a8a910202 0xd3c4af86ab0e26 0x8d614d82791232 0x15a15bc3150fa5)))) (q (q (q (w 0x96417f80490a8e 0x188451f40498712 0x1c541f489630982 0x24641a7838b05ee) (w 0xb2e0c9829b04f2 0x14e216cc0ed0fb1 0xb8e48a89170c5e 0x193c2f3869f03c1)) (q (w 0xb9e14d837d04f2 0x1c6c02381fb00ad 0x9fc0c98059045e 0x191415588670636) (w 0x17ec2a842fb869e 0x236c17d81f9045e 0x9e448c862d121a 0x18c445686430536))) (q (q (w 0xb8c17389130102 0xc5440142fb922a 0x4bc09880df0596 0x122165c2e30536) (w 0x5ac13f85ff05fa 0xb7c38e820900b2 0x190c16580ed0202 0x8d431788f9069e)) (q (w 0x22b4316890d0a7a 0xa6c13c89190c62 0x20417d890b0c3e 0x245417182e71226) (w 0x4bc0618b828093 0xaac61f80ed090a 0x187c11a8049061e 0x23e417d890b0a7a)))))) (q (q (q (q (q (w 0x243431888ad0c5e 0x2464322829b0c5a 0x12648a82e304f2 0xa6c02482e917d5) (w 0x14e434f4049922a 0x179c072862f0c86 0x245414d837d04f2 0x4cc0b488e28203)) (q (w 0x5ca0b4c4d501be 0x4bc16681f905fa 0xeb42548040846b 0x26ac23f813509b6) (w 0x1b644b3873702ba 0x1e7c3c987990326 0x1304412865506d6 0x15c4018315024e))) (q (q (w 0x30c06c80df01c2 0x18842398169046a 0x20431788f90c5a 0x237c48b86450092) (w 0x245408089130536 0x24545f582791232 0x10648a862f051a 0x12610481e900a9)) (q (w 0x119a02ac9dd0cdd 0x1c4020408183fa 0x40603280568083 0x5aa020c041010d) (w 0x9b2043c22f14c6 0xabc02b4169860e 0x88602d80650442 0xfc12181f3045d)))) (q (q (q (w 0x6f411c403f8426 0x7ce19a83a10736 0x15a11ac2bd1769 0x26004800f0026) (w 0x223a007c4cd098e 0x85c2f2401389f6 0x8e615e82350c02 0x90e10785470e5d)) (q (w 0x9b610081f91729 0x15a01fc03f044d 0x1e0088007001a 0x22006c3190205) (w 0xf5c251853b082e 0x40e02d81008023 0x95e12b825d045d 0x8ba0f8c1f107d5))) (q (q (w 0xc9c10b803f0202 0xabc10080df058e 0x25c004403f83f2 0x4060e38a22812f) (w 0x170212ec289184d 0xf942a9845d04ae 0x43213cc3b703f6 0x4360e480711542)) (q (w 0x164a019c1df0065 0x2db40e583e30992 0xa36003846b00de 0x68214dc2090529) (w 0x13c11741a18392 0x1c40d042c784fe 0x6fc148897e8597 0x5ac02580868523))))) (q (q (q (q (w 0x644037822e8097 0xe7c0058648859b 0x27443ed42df839a 0x4cc12480e885c7) (w 0x11d435e40e98e36 0x843ea42498566 0x843f042b3914a 0x7ec11742e7918e)) (q (w 0x4f20fdc06903be 0x25c05740b7816e 0x2204bc1b508ce 0x7f4233809708b6) (w 0x6d615689ea827b 0x60a0fec49d0fd5 0x18d44a540b7816e 0x26fa156c62f0307))) (q (q (w 0x1bbc2ce86570b9a 0x78c17f80990cd2 0x12ac23d851d0a32 0x24dc25984ad0c52) (w 0x2fe217dc34f05d2 0x9f43c587970126 0x68c3e2882d146e 0x1fac35082fb0362)) (q (w 0x19ac24e862f1172 0x1ec28b837d055a 0x18bc4a140938c7a 0x2049c093055b) (w 0xd3c01b838b136a 0x1eb413282448003 0x138c2ea86731586 0xc7a122c34f05d2)))) (q (q (q (w 0x2a2c1a5820b02ce 0x4f20b3c2e90556 0x1f14416806b146e 0x4f60c981b10346) (w 0x1aec51e8049057d 0x1eb4132c27f0d56 0x2a0458e86731586 0x18e44968a8b02ce)) (q (w 0x24dc0f181b50616 0xd3c17482ab11da 0x4f423d8071057a 0x18bc314849d0fd6) (w 0x60c25684b30126 0x1faa049c62f1172 0x1f1209ec1af027a 0x9fc14085d9012e))) (q (q (w 0x24a04bca371626 0x12451e40938c7a 0x14f435587590a92 0x16bc3d687a504fe) (w 0x1dcc3398ac30ae2 0xc2c4d38a8b0ede 0x11e428c81e3036a 0x12cc256862908f6)) (q (w 0x179c47689370ad6 0x126038834f05d2 0xba4314800103c5 0x15bc02481fc8003) (w 0x179c49b89a70ede 0xe3a024c4810002 0x1394389882d012e 0x15bc1a5814712be))))))) (q (q (q (w 0x12412286ef0eda 0xaac174894b069e 0x12b432788b90c6a 0x179c47689370966) (w 0x12631e8093027a 0x99204bc6391259 0x17343d68ac308f6 0x2a0436b8b1d0cae)) (q (w 0xaac25984ad0c52 0xc04185834f05d2 0x1c6428d83a2827b 0xa0c2e7838f1586) (w 0x19a4038859d027a 0x424e82ff0fd6 0x24dc25582e9069e 0x252c3508aed11da))) (w 0x145c1be84810be2 0x1244a180930ad6 0x27b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,314466089602744992224726392864),(2,139103321989175),(3,163),(4,14631420108),(5,12953460911),(6,11363757330148522106909),(7,139103322218702),(8,9445800442560465469600),(9,9445818456959310553295),(10,100609676443681),(13,2040033),(15,1139543211977056444),(16,12953264180),(17,1116978479695929377),(18,2072663),(21,1013430876330262687),(23,1117016417613045964),(24,16644497510),(25,9298240002964197539973),(26,990912328974688415),(27,4685909879624235917343),(29,32039153918684608174850087),(30,104465886683271),(31,8892362056913650917428),(32,1835104),(35,91819959591047),(36,5132063720829071604726581476991029),(37,8560325187529149284488),(38,14362550358),(42,314473646274561300294705479712),(43,9798992004),(44,127555161342088),(45,10268778631),(46,16711688345),(47,1122439),(48,22655829106623151743419654751734171212068260585503),(49,309520072064621083045952659485),(50,10268778629),(51,720662262310944901),(52,1122437),(53,10268844169),(54,9408979020254092689623),(55,1187977),(56,1253513),(57,123709421002838),(61,1491011),(62,262466260059102798556430442500),(63,1116979579207557153),(64,8892253969423082332296),(66,15101280465),(67,8560325178182092259462),(68,477902587829124472164515381380),(69,521333357602486625273169182695410842968113),(70,314474553079800153585719427120),(71,38365811920806453636391324482660539411576364630033),(73,626462645433952772255698657333),(74,1387144423049437213),(75,16644759654),(76,67128589932964404224782481017440477216),(78,131402243891334),(79,19647332235247982129446937),(83,1153060607593242676),(84,12282290311),(85,586846449257846766231025156228),(86,96718677547953526489161745),(89,38388006967746290789048373),(90,5152328796552643907826530479620228),(91,389329884951174371177438968872876080586766),(92,1139534415615606897),(93,9187491928446865973273),(94,614086269753972466630901571733),(95,14020088513049668362285),(98,2150190453584585946951140925186069),(99,11437373174605322559519),(100,1787965339506745350),(102,1711437685778194461),(106,31435797993666801236852741),(108,84122639949876),(109,86321663205428),(111,86321931657268),(112,84122639835188),(113,86321663090740),(114,2040041),(115,3210026233041367851037),(116,529893348842604981384631091253),(117,38387564200851427920691238),(119,11437260579666835742739),(121,28317776302989068642133190450579977017154502541316),(122,37783433120741866386726937),(124,11437373172956122243091),(127,29231214818158094310440266906184670021275999264785),(128,869281050014056581),(129,10268852361),(132,11806208971389683359769),(134,123707340333209),(137,38387896246749454301323311),(138,1117010915759415428),(139,38388006751547119590703126),(140,16711950529),(141,38387896287281850947977286),(146,26296424225115143793795101),(147,572004985794191389),(155,1711436586065338397),(157,124826276897675129070723119),(158,5132063712968913684700762988781600),(159,72543150154257864512987270),(160,314470925970277376929588224038),(161,123709756268701),(163,314467903286622317148817997871),(164,314474553079813667132507963450),(165,132506252394582),(166,74960116002942729469534230),(167,1153060607929049303),(169,8301958157964865118341),(171,708130115659372115451963482134),(172,5192925808246003613036883784507596),(176,8560320682279919001733),(177,16980574422),(178,126035128867268016493469716),(180,93091900318794869966807060),(181,127554490237064),(182,11437661439067005837365),(183,2576153250165031459983562138394644),(184,108505778278839387553194006),(185,70126184066860771445899396),(186,111225344864159680141066285),(188,886463600268612827217258004558),(190,123315119551120690450546719),(191,1117010915356762244),(192,708140088780875086135868735505),(193,16644759678),(194,139654957023358),(195,12953460909),(196,132503634845858),(199,67102393602643073474748558),(200,12953460881),(203,386578382959305066761281567924922548912145),(208,1013396238089912372),(210,16174817457),(212,96768164659336),(218,287221736446438969808567664660),(225,8892344059557907259444),(234,1139547055838142615),(235,1135037412252459180),(237,269899643983874462139260510214),(238,140204444549313),(239,1908965),(240,2097401),(241,314471831225602389870454767636),(242,4259929638372505564529667108835480893705797676),(243,9445872482559699771552),(245,93091014645394101443600404),(246,1908967),(247,7221260810945623479514783197593604),(248,2292174755704676234238833057022001),(249,633902076238582025793431773337),(250,15369347237),(251,15503581351),(252,15369281588),(253,15369371781),(254,16644243553),(255,106115556941876),(256,16175145189),(257,1139534415212847257),(258,549947482372259778042607226537179384807430),(259,1026915284114505781),(263,103364361756724),(264,15532653963203970900038),(265,11745419399),(266,132504104517768),(267,16174686383),(268,15503646887),(269,15503515783),(270,11879702673),(271,1035927981531652230),(272,128103373414452),(273,15369470004),(274,8892375605650248097928),(275,127555161342116),(276,8892402629997059768496),(277,11363757335096324431892),(278,876646),(279,127555161325704),(280,9150553422451289825429),(281,307041168527758110209454997532),(282,1153054011597365424),(283,96718234826097957221376017),(284,633902075796053849198806286541),(286,77379554359460933263442077),(287,136896043286552),(288,1013410532143865992),(289,7084396485156046110772),(292,15237560107816880365587),(293,633902074024950218950148726942),(295,87971199107220),(296,13134644792563942072388),(297,105016045478050),(298,1139534415749677217),(299,130307698565256),(300,132505111412889),(301,2765551049626074235821320025662195062331113504),(302,111225344864159682557124625),(303,16711860310),(304,21103786600415720133422095515993243679),(307,314473646385444452012183388222),(310,139104396025908),(311,84122438541444),(312,3137823),(313,1035932929870848134),(314,87421443301508),(316,76171182117838041323208837),(318,118211392823449),(322,11437274089914821238809),(325,314473645684251962642765398038),(326,8560302682177610686609),(327,37783101291044111387107349),(328,8855450552718186315828),(329,8892344059559652221088),(330,1044926384022028337),(331,67706930159798051551756436),(332,9298240004618901233828),(333,1044925282630639655),(334,16175145191),(335,1035927981531652233),(336,689133212802744350),(337,132506520756360),(338,1022603457747123634779745738814),(339,1080987620459790493),(340,9335137974922853499040),(342,16107888752),(343,90170222338100),(344,37781330205429911982964758),(345,819690320177823768),(346,125904350126132),(347,314474553190286936852499005469),(348,11363464596172608667668),(349,1878069767848763421),(350,1974505),(353,7464808182514804135206361469042733),(354,103914923008052),(355,127554355077129),(356,12617809972),(357,123705595469876),(358,127556302176401),(359,103365100077108),(361,487302628465918862921509093492559708536876),(363,2576168110282645202702860428959782),(364,93697322508836911886819378),(367,9445746381771072880797),(369,8855482110354728206472),(370,1044958821762605192),(371,1026875694917255192),(376,4828284219529459777915237605325971874923118614),(377,314473646274561299195126587417),(379,314474552120375782776435376159),(380,68010268698597895616839708),(382,11074052148),(385,11437274089915827871769),(398,262462633392378466706752110620),(401,869298643609600157),(403,842263300809064500),(406,106115557072948),(407,16712016101),(408,131955757547545),(409,38388006967746293205008422),(411,130305886830728),(414,1139500876215558196),(415,14362796118),(416,1135012671898640437),(417,9298010295745312423989),(424,11806208971939372064785),(427,1720444884026351671),(432,869299742987010207),(433,1148524020670759074),(435,1139543211977195725),(437,87971601784967),(440,1148522919883980959),(442,126035128795207673676472340),(451,2576175538829464527169595507990557),(460,1139514621251829812),(466,2072759),(476,125358017388676),(482,1071984270166843558),(487,1013428127551135879),(488,87971198967860),(490,1711436585126035516),(492,38388006967746293205090369),(499,968361341596360756),(522,132506252222617),(524,38388006895683748747452445),(525,138554371768461),(528,9445872508401712857140),(530,1139542110049198132),(532,2251609938311388875172779078991902),(535,8855446084306689687696),(536,123615100138413450204356614),(539,1013430876867125393),(540,549710363109187388973622886534),(545,1013428126947205273),(554,7637744768021773295752),(568,981902929958592674),(581,1044960472708284614),(582,108202919607636519708975187),(595,1013431975707672733),(604,968361891083739188),(613,1139540462795194525),(617,1148557009844699232),(618,138553499295900),(619,633901773822875877823273894048),(622,96718751334929821528743961),(627,85771907293237),(630,8117414155484079988869),(633,2150173131189928875084353894891550),(645,16711688304),(649,1044960471164297352),(659,8301741982433502363700),(663,38388006967746293205008432),(664,96718751551107551914565649),(671,1080950232232017972),(675,103364361871412),(686,2576175539735826751410799204630559),(689,1080982118807576628),(690,314474553079768622890031177759),(699,77380144830938617149128840),(700,77380661164105355031191705),(702,136905372770529),(714,314474552895139031673011953689),(717,309511306356250648310832168991),(721,720661712555008053),(722,114852565098911132782657613),(728,14020592917858610585653),(730,132506520756388),(734,67103463518288104782012558),(737,1135037413527748780),(740,1015895),(741,108203030288100962167349295),(748,16644120592),(749,2576145825244878819315182056243225),(750,77380144848943670346776751),(752,131957436235919),(753,21103847425351937794003856275733217300),(764,1139543212916703420),(769,633901471333153050184327233708),(775,16711139414),(779,2064508),(780,2576175539735826751408598570754077),(803,37783470270965980770877486),(806,38387674912839417496821815),(812,37783433354930696478933021),(813,314474553190286936850955493405),(814,1117016415599337500),(819,968380033428299912),(829,9445849982156366151837),(835,15089999660526313381934),(849,14093884496544566927422),(850,106692389477358200485765142),(851,1769950938648330244),(852,1787965337157812228),(853,3547447),(854,63473212974265539158703144723340951583),(855,1823994134176776196),(856,314474552378630200908149293088),(857,16107044928),(858,9335065932723656384674),(859,139102583701558),(860,3514653),(861,3547445),(862,15237560107816880586802),(863,1085491219684401311),(864,3481873),(869,3449113),(870,3514649),(871,3318043),(872,1013394038529761332),(874,1445725307562344510),(875,262470492037476332793191841836),(876,3547421),(877,3383583),(879,314472134526990971649799946272),(880,3547423),(882,3252517),(883,93996380822013768234164253),(884,14093884496544365289527),(885,2515281263158786803703400460992540),(886,1783483730447679532),(888,1819512527466643500),(889,38388006967746293205024828),(896,2924855),(898,4686035998006323879967),(902,96718677547956825762471984),(903,14093884489946423025695),(909,87971199082632),(910,3547457),(913,3318087),(917,15532708012996233412658),(922,3416405),(923,3449173),(924,3514709),(927,3449175),(928,118208238657671),(929,14020088509751603241019),(940,3416421),(941,3449189),(947,3449191),(948,3481959),(958,3481969),(968,14094316844858378559543),(970,129359674799147903906914324),(971,136354073264332),(976,16644497534),(986,37781330191917463363649565),(988,314474553079768621790184005663),(1004,93696436785893249061896214),(1014,1148550411231420569),(1036,96718751334929271772938265),(1039,114852565098911132782436397),(1047,106113140965521),(1051,968361891083747463),(1057,37783433336941040001228877),(1058,17047486590),(1063,9335137996365679403184),(1069,21104030014093996422269793254708199468),(1070,869295344068010120),(1076,1139543212245393596),(1081,633901471333153050184327495877),(1087,9335137996365679345840),(1092,8855333459677899071624),(1093,93091900066591091609247764),(1094,14020097521898996146268),(1099,127244497174535090051661844),(1100,64987105338097116107686033),(1104,136905304703062),(1105,16913186940),(1107,38388006882151508784439321),(1114,14093884498193834369118),(1117,72541452842130601743122578),(1120,389300641935232441916208542080267184160785),(1131,8302034746649542385821),(1136,62871706577752443885592712),(1138,14905541226988472623148),(1143,136349240836228),(1145,7047444454062500708488),(1147,87421443252359),(1166,594279228018682811950224908441),(1172,13208422760010325221414),(1175,1135037413527888044),(1181,138555176222816),(1182,1013398437112299536),(1191,96716463916146683877253149),(1193,14093884498192558907423),(1194,7748722306209327001313305380241428),(1195,16644243543),(1198,3383639),(1199,3383607),(1201,3416445),(1202,7564052382712138514580),(1203,3383679),(1204,3137917),(1206,314474553190408551085338230815),(1208,123709488226454),(1209,1116980129031184516),(1211,1013431426018943109),(1214,14093884491596093440062),(1220,139653010145367),(1221,19275672069133640936976286897315938316),(1223,160950341060676716899420332054),(1225,5645379301272462032926),(1226,1153054010859307228),(1232,1720444885033402462),(1234,1720444885033402430),(1236,122060220342407),(1237,14093884496543291547703),(1240,1085495068646228104),(1245,14020088505352482988085),(1250,968383332164452484),(1252,9445881489758954447001),(1253,7896093772740442660997),(1254,1117016417478754461),(1256,127557107761288),(1257,38388006954214600514904086),(1258,3416373),(1260,9445872508949925167261),(1261,38387453430295199356477462),(1263,314474553190503135476223541328),(1267,115457101755155197662339103),(1268,1148554259522642124),(1270,1031448024155627655),(1272,314474553079606472410241867796),(1273,3383655),(1274,1720444883154198590),(1279,1144045712428294318),(1280,72846562326919316090921136),(1282,9445602257235269116061),(1284,38388006967746293205286972),(1285,314456417236916848212670988320),(1286,3121461),(1288,11400650854583918886972),(1290,720660063086346385),(1291,11437274089915626545177),(1292,87971199107217),(1294,3121463),(1307,1139531116677685405),(1311,14020097521899197399100),(1315,2535603292888877994092713793224736),(1320,309520072839492420532810653728),(1322,11363446580124630417433),(1323,93696436745360301518741529),(1330,14093884498193834369086),(1335,96718234826099057001496593),(1338,8302025743298779676831),(1340,314470926191642825358326612016),(1342,14093884498192089227295),(1345,14093884496544566927454),(1348,38387453493345594139607071),(1349,314470321470415540720478142508),(1352,14093884498192089145375),(1354,1139516821281816738),(1360,87971467567237),(1365,87971199107205),(1366,2535581005434108737882547497992209),(1372,314474553190408551085203972127),(1377,314470018906806646048475709472),(1378,2576145825245948775514051426123793),(1380,963870386419851397),(1382,130870389230212331186946065),(1388,2535581005434108737882547498123296),(1389,9297978754048064987190),(1390,9298194926832661831741),(1395,16712081633),(1398,16644759606),(1399,9150553446643297149060),(1401,886440029462144621684131168357),(1403,122060220391559),(1405,14020097521898996146236),(1406,108312969494662),(1411,1139547059999326365),(1412,38388006967746293205024816),(1413,124826276771579287373799446),(1415,136349240860804),(1417,136355616866513),(1418,2576175539735826751410799204818976),(1421,13245041498890372005926),(1423,14130485214428430278675),(1428,38385793119740276307787798),(1429,1085495066833854599),(1430,127008492937366),(1431,1044960471164190852),(1432,1067480670338154694),(1433,1044960471835836614),(1436,93091014604860055328292869),(1437,13208337187768711651407),(1441,9445818463007429894320),(1446,37782916652441848634556445),(1452,1085495068646211720),(1461,1013431976714248337),(1462,1013431976714281105),(1474,11437553313092724842521),(1477,87971199107093),(1478,14093884498192558989367),(1483,309517049787010571166598676524),(1487,15385134050509878386741),(1489,123709487833223),(1491,96718751334932021088870425),(1493,8117288054694580748349),(1506,1144046262788169905),(1516,122060220457095),(1520,8117414157133615939717),(1526,16644751457),(1532,1116979029519540358),(1533,999917328065093785),(1552,14093884496544566591535),(1560,136349912072213),(1564,2576138394884560044429112944885777),(1565,1139547060267884750),(1567,11437553318590417379350),(1569,14093884491596093177907),(1570,115457101755155197461012511),(1571,7084265880767993774144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226451b827d05c5 0x1f143f5882d03aa 0x6c40d781a30bb2 0x24c2b58049027a) (w 0x2032024c62f000e 0x1263178049096e 0x2522049c0f1131d 0x1263178049096a)) (q (w 0x4f641b806700ad 0x14d20b3c1c51429 0x5b415241af810a 0x1aba0b6c34f12be) (w 0x1eb410286ab01de 0x51c4be820d0dea 0xd3c0a0816d01aa 0x15b429e82ef0556))) (q (q (w 0x50620386ea81ab 0x15a0b6c6d50715 0x2a843a081b18e36 0x8160e481d580e2) (w 0x16dc19581890469 0x53c009879713b2 0x6ba11ac0070d1a 0x6be27f81b9146e)) (q (w 0x17643e281cb11c1 0x2b0c042827f0512 0x91626d84f5005e 0x1bac20084070be5) (w 0x1c6425084f10efa 0x1f1414484dd1586 0x2454255824516da 0xd540aa88ed126e)))) (q (q (q (w 0x9142e38096848b 0xbbc0d7882d00fe 0x8d44a1864f0fd6 0x18bc2558049122a) (w 0x9962348a74848b 0x12ac02489150372 0x2a2c04b42bf8c5e 0x27544d282b9049a)) (q (w 0x6d4389871512ce 0x1fc1aa8595174e 0xbbc47682bf105a 0xc3c3f580d10c52) (w 0x9144a484bd095e 0x6e433d424d8c5e 0x93434e8049122a 0x19ac1be862f048a))) (q (q (w 0x5244b389a48573 0x16545d381b50e26 0xae4416807f06aa 0xc3c257824d1286) (w 0xbbc47682451292 0x18bc3f580d10c52 0x2120a4c62f0306 0x21627f85350286)) (q (w 0x118c01742458392 0x93634684d70a6e 0x178a040c06b0101 0xba457642b99716) (w 0x2043e2819f0572 0x252c0a9835502fe 0x72426d84fd005e 0x76a040c30f105a))))) (q (q (q (q (w 0x291c0b6803909e2 0xba40f18a0b022e 0x67c31e88b90556 0x252c3e2864506aa) (w 0x14dc29a868308de 0x9344a4830f0102 0x20b40e488ed0c52 0x12448a8149048a)) (q (w 0x286201cc62f0956 0xbc0a9817f0392 0x12448a84ab048a 0x1baa040c62f0292) (w 0x259c4d5864b12a6 0xe3c56187130b9a 0xa2431e88b905d2 0xd5404087c5033e))) (q (q (w 0x13f4017894b07fa 0x554476893709b6 0x24540a48245105a 0xe44a184ab0092) (w 0x13c40a040818c5e 0x171c62285f30942 0x45c596892c822f 0x259c3be8c3f01da)) (q (w 0xe3c389871912be 0x2db43e2819f0512 0x19ac1aa869d0c9e 0x554476893706fa) (w 0xe44a18245105a 0x20429a843f0a6e 0x18f445c82e90956 0x52402489150392)))) (q (q (q (w 0xe631781830c5e 0xd5417786df02dd 0x45e260880c8103 0xd9c0a780130011) (w 0x78c57640138d1a 0x52618686290283 0x20343f580cb0046 0x54e2db86608197)) (q (w 0x44607681110299 0x4c3468153005d 0x54e0e88a18829b 0x13fc41681990291) (w 0x50618681408293 0x69c29a846b0f89 0x52431481410326 0xe440684ab01a6))) (q (q (w 0x60c024862f122a 0x171c13340398c5e 0x5a418b86d68093 0x50631182eb1116) (w 0x5a63f5849d1229 0xe9445c416f8c5e 0x45c4a441db800a 0x5bc01c88d103b6)) (q (w 0x12ac042882c822f 0x91601c88d1039a 0x27543d68c210281 0xd6c27887030d56) (w 0x50632288a7170a 0x23b449b824515da 0x12f425780d11286 0x23440ed89491296)))))) (q (q (q (q (q (w 0x5bc3f581170072 0x99e1758aec848b 0x1a1408b81cd0a6d 0x2344255824509fa) (w 0x1b5a08bc16f0072 0x173c42d424589e2 0x14ec260865c8573 0x76c4a484ab08d2)) (q (w 0xe446881170d32 0x5fa08bc62f02de 0x71c0ea416f80ca 0x234408b84b7101a) (w 0x40a15fc9150072 0x45c099812d020a 0x1304118880c85c7 0x80c4a481d305c6))) (q (q (w 0xe44688117057e 0x172c16940398c5e 0x188c508888a822f 0x25c40a187968463) (w 0xedc29683e48287 0x1a433d81df010a 0x13fc2538143022a 0x14f412480f2810b)) (q (w 0x1e4c355813b012e 0x214490888d0f3e 0x129c0a18115002e 0x188c476893709fe) (w 0x8c418b83071286 0x3d4406803901a2 0x19143f581690556 0x258c2d240179292)))) (q (q (q (w 0x2e1427487030282 0x73400b882d114e 0xe415580f5101a 0x250c31188ed126e) (w 0x252432287eb01a2 0x252c576816903b6 0x1a4019401791a2 0x18d413380168067)) (q (w 0x1c1b140178fd6 0x3ce0038360810b 0xc8a07ac0071409 0x1c54a413b800e) (w 0x50e00383988283 0x8f2133c00708e1 0x1c1b8423d800e 0x94e0038252857f))) (q (q (w 0x70a154c0070551 0x1c35a41c3800e 0xb8e00389c485a7 0xb7a01fc007007d) (w 0x1c2bc42df800e 0x1e003818885f7 0xbac4a586450cb1 0x1fac45c86350556)) (q (w 0x20342ce81db1292 0xaf45a18011039a 0x5c2348699034a 0x2d62008c16911a2) (w 0x15c034822f15fa 0x18f40084017857a 0x6260e6867a8023 0x7ac23f83af0dad))))) (q (q (q (q (w 0x259c4ea87351842 0x13a427886150c36 0x6d404f87130e2a 0xbbc1aa8ba70102) (w 0x42040c0d10c52 0x21fa04fc1830196 0x1a340a7884f04ce 0x7ae169848a8197)) (q (w 0xbd400c840500f9 0x1ae41c5815d02be 0x1e5414482830e2a 0x29443da80630576) (w 0xc3431489371286 0x7a416340199292 0x1c4c52a812309ba 0x1c244af89d50d9a))) (q (q (w 0xaac18180f10e06 0x1fac06882ef1172 0x1fc0ef863d00fb 0x1b44a581af105a) (w 0x440b4809f09a2 0x354278811684cf 0x24b43b485c70a7a 0xc0c2b581ed0e0e)) (q (w 0x6d424088b900fa 0x344177862906aa 0x23b43f580810616 0x18f40088039126e) (w 0x20b403f82671242 0x1344036894b035e 0x250c04f81690022 0x19ec31a869c80db)))) (q (q (q (w 0x1c5411b87c50396 0x1b44a4830f06ea 0xbbc1be80391286 0x1fac0b480d10022) (w 0x134411a406d813e 0x1b6036809f02d2 0xc3c322823115d9 0x18d44a5806d1292)) (q (w 0x1fac06880110072 0x171c3878aec8023 0x199c4168639125a 0x14843a5896700e2) (w 0x199c41684e50072 0x5fa036c01100e2 0x20bc0588133004e 0x11343e281cf0322))) (q (q (w 0x60a013c071087e 0x20b40cd802700da 0x250c40680710cce 0x9e00888d1122a) (w 0x136c2728bfb1059 0x6ac240800080db 0x40c1407d861a 0x2bb418681ab0902)) (q (w 0x64068915004e 0x199c532835b1059 0x3343c9807112ce 0x25c45c88d10022) (w 0x252431a894b0c7a 0x444a188d10406 0x30ec5b587c4804f 0x25244b881a70292))))))) (q (q (q (q (q (q (w 0x44059811103c6 0xc3406986291286 0x20340008183004e 0x110c4a7882c8103) (w 0x1c54040892d0792 0x44174809513aa 0x20340008027061a 0xb4044400195da)) (q (w 0xe8409481a90282 0x73c03581e70552 0xa44794027834a 0xe840bf81a90282) (w 0x1ac01381e70552 0x1ab2013c1a5039e 0x10e2014c3550272 0x20b427f81bf0b46))) (q (q (w 0x4d403b80790052 0x1b644b3815d02be 0xe451f879f0f26 0x69c008830d11da) (w 0x203406986230f8a 0xb661d814c8053 0x139c3788263043d 0x3dc09c812f0d5e)) (q (w 0x23040ae80ed01f6 0x1e403a86db0d72 0x262c37a86fd00ee 0x9ca03ac2ab0582) (w 0x21a41cd82070006 0x18a43e2807505fe 0x1a3c01381f301a6 0x22e41ad84191292)))) (q (q (q (w 0x16449b88ed0072 0xaf40d2822f03d2 0x1394406819b0002 0x1c4333882d1296) (w 0x234431a863d0022 0x1f44064027922a 0x9c31a8aed1296 0x2013c639122a)) (q (w 0x1d60138011082a 0x4444b8802d0001 0x6013880d0022 0x4408881530051) (w 0x44a48027101a 0x24b44a5807511a2 0xe72000c6390c6a 0x1394130402781e6))) (q (q (w 0x35c08140298346 0x402016c131025a 0xb4082817f0206 0x4400088d1038e) (w 0xb8c19b866080eb 0x19c583879701ae 0x42c13e8a370256 0x5e449040778366)) (q (w 0x17b4391876700c2 0x2a2404c87a70882 0x139401b89e70052 0x252403b882d0346) (w 0x18f445c82e90166 0x24dc01c848100e2 0x1a842e380010022 0x24544a5807506fa))))) (q (q (q (q (w 0xa649686351286 0x35c17189d115dd 0x6cc085812d00ce 0x132a030c0110002) (w 0x2cbc58980678b66 0x35c06e82e304b2 0x96203bc071057a 0x1aa203ec4530786)) (q (w 0x3fa040c0fb01ee 0x2c2c29087130892 0x13941a781a30d4a 0x19e03389208113) (w 0x1bf44b3873912a9 0x19c59c83b10dea 0x22407d80810192 0xaac49b88ed093e))) (q (q (w 0xbfc272834f05d2 0x252401b83010616 0x1812033c6290e0a 0x23bc0a280070bf2) (w 0x16dc4d483b512ca 0x2c4c3cb851107ca 0xe40b387c500ce 0xdc17f80771172)) (q (w 0x1c144a4807d160e 0x431e8061105a 0x252c15e801100e2 0x27d407f4067922a) (w 0x1c4c3d687c50892 0x2c2c17884ed0a42 0x19c076817f0d4a 0xc044a486ed160e)))) (q (q (q (w 0x1c140a382ff0616 0x252c1a784e5006e 0x55449b88ed0072 0x68c45c82e90556) (w 0x431e8061105a 0x1f448a82bd00e2 0xa403a86350022 0x440008205125a)) (q (w 0x61c01340018c72 0x191a008c0f5036e 0x28340064027883e 0x1bc172400d819a) (w 0x631780008053 0xde113829f045d 0x19141de84eb0235 0x18624c89048073))) (q (q (w 0x64402c40678002 0x1f140f682190bb2 0x19e03387ea80eb 0x30e203bc9571209) (w 0x1abc37688e50ba6 0x20602880530d52 0x3d4008800b0275 0x61c0c783428017)) (q (w 0x2724005839d0bc2 0x2e1b681bd0cf2 0x2fb2008c1ed1259 0x75c1f240898002) (w 0x77c0fd855302c2 0x7a41d685411242 0xa84160847f12e6 0x1aec35e873700e2)))))) (q (q (q (q (q (w 0x20b43cf87930f32 0xaac3228ab9019a 0xc6431180671172 0x34c000890508e6) (w 0x23440ed89490982 0x2a04ac089122a 0x2e34286330a0a 0x252c005807101d1)) (q (w 0x74c000880d012a 0x245446881db00ce 0x194080400b8112 0x23440e9802d12e6) (w 0x2c044891500ce 0xb7c0c38084805b 0x2f1402c408585f6 0x24b40f6856907c6))) (q (q (w 0x1cfc170848f0abe 0x1e943d386ab173e 0x2a441ad84ef0f5a 0x2524155894b0c8a) (w 0x20b407e847303b6 0x2fe402388891172 0xb448280710266 0x23440e980010016)) (q (w 0xb60338089122a 0x2c01686850109 0x19c4688089122a 0x22448a8067082a) (w 0x342e4400b91a2 0xba400089051296 0x3640688b90016 0x24843e281df0051)))) (q (q (q (w 0x642cf83ad034e 0x34c2608b4d00c6 0x3426989490c46 0x2034073882d037e) (w 0x22448a8067120a 0x250c45c82e90556 0x1c32006c0010016 0x37401940198512)) (q (w 0xce17489f0805b 0x11438681f50529 0x6340c58345057e 0xcc4a58505017a) (w 0x2fe411589d50e2a 0xb44b9824f0186 0x7244a182e903be 0x17240128089122a))) (q (q (w 0x2c006806700e2 0xb600089051172 0x2db41a280190f89 0x26ec05e84ab031a) (w 0x252c38a879f0a0a 0x8ac01981650d76 0x22e4174824f0186 0x22448a80670392)) (q (w 0x2bec50e87d88033 0x2f841a0809a8067 0x2db43cb813f0b7a 0x19c0e484a70056) (w 0x26ea015c089122a 0x1164b1816508f6 0x24b40f685df0789 0x1e7c35d822b051e))))) (q (q (q (q (w 0xac25582a71376 0xb7416d8209068a 0x252c28280450e06 0x3b44b981070066) (w 0xb4490859f0032 0xba41558089122a 0xc3c012837d1286 0x22e400680670b92)) (q (w 0x660058001120a 0xa9c4dd80270ca9 0x20c4f48b6d0956 0x9fc141894b0162) (w 0x1f143868a7d08d6 0x67c4b187130f5a 0x166c381895f0d56 0x6441680c7069a))) (q (q (w 0x1c431485c9061e 0x23b44a1800d0392 0x24540338001120a 0x22e400582e90112) (w 0x188c2608062801b 0x259c3c882f88033 0x8ac1e386f5139a 0x245403380c317f2)) (q (w 0x1812013c80d0112 0x9fc2e289630b62 0x1f6459489d30e06 0x64013824f01da) (w 0x1a344a4830f0c8a 0x6fc3f685771296 0x2c17482ab02f6 0xf941d682591172)))) (q (q (q (w 0x3415e807108d2 0x66044891500ce 0x252c0e486830aed 0x17240928a7d101a) (w 0x31c1a686ab0f5a 0xaf412c8019105a 0xba4006846900e2 0x448288b90016)) (q (w 0x2e044891500ce 0x109c496819700e9 0x259c24788b51342 0x1e4c1ae86d912ba) (w 0x334277896d0f3e 0x250c49b88ed1296 0x130406984730c52 0x448285c90632))) (q (q (w 0x2174416810d101a 0x24540e9813101da 0x19c00580710112 0x1e82006c00b0c6e) (w 0x1c4120882d024e 0x22448a810d101a 0x448280670016 0x9e2006c00d11a2)) (q (w 0x49c4a5401983be 0x4344068001120a 0x10544688241105a 0x245403380710016) (w 0x2c31b800d0112 0x360cc82f68017 0x2342013c5c51349 0x97a015c94903b6)))))))) (q (q (q (q (q (q (q (w 0x1fba000c00b0002 0xf82016c8d500ba 0x125c00040338096 0x1343ee40018082) (w 0x1366238992808b 0x6000801b0015 0x97a005c49b0081 0x1743e5401b8b92)) (q (w 0x125c0224059903a 0x18e24b804080bb 0x22033c24702e9 0x694500407589ea) (w 0xa8c27d80748107 0x1d615e806f051a 0x21614e80710449 0xf2044c6e70509))) (q (q (w 0x2a4113816b04a6 0x256000826c807b 0x1c023803503b1 0x5ac04380091656) (w 0x1c42da804b045e 0x8040fc807d0c72 0xd628b8001007e 0x1f602b8065010d)) (q (w 0xdf401f84d50069 0x2543f580010a2e 0x2942174035808a 0x84c0a182c88133) (w 0x26e000805b02d6 0x83c0b581f70285 0x26c02b807d00ca 0x262032c001055e)))) (q (q (q (w 0x12c5ec83e313a2 0x158c03e822f02d6 0xabc31c81df00e2 0xd428b800103f2) (w 0xf8a01ac7eb008a 0xf9c45d409985c6 0x408580df0366 0x1f7401088c28137)) (q (w 0x84468409f8002 0x125c00080350fd6 0x7e412b8550806b 0x7fc16440a58002) (w 0xd2058c00103f2 0x18bc02e4035893a 0xcb201ac49d006a 0x4167405d8002))) (q (q (w 0x2f600080d88167 0xb12061c00101c1 0x40a140c78002 0x33600083e68193) (w 0x8ca068c0010841 0x421240d38002 0x35e00083d081ab 0xb2206cc0010971)) (q (w 0x415a40dd8002 0x39e000831c81c3 0x29a074c0010679 0x429340a78002) (w 0x3d600081ee81e7 0x36a07bc0010ac5 0x406f40db8002 0x3ee00081fe81bf))))) (q (q (q (q (w 0x38a07ec0010a7d 0x40e140e38002 0x40600086d081ff 0x7e2081c001064d) (w 0x401041078002 0x43600085468043 0x52088c00105f9 0x415740158002)) (q (w 0xfe000803e8237 0x88a092c0010441 0x410741298002 0x4ce00082ca8257) (w 0x90a09cc0010341 0x4148413b8002 0x50600082e6827f 0x1f2000c0010565))) (q (q (w 0x41c08d81df13da 0x25448987e90287 0x185c2ab8035008a 0x26c402041458b92) (w 0x46c03e805b0096 0x8040838557006a 0x24405b8180828f 0x1bc45cb817d0d9e)) (q (w 0xc141a8819f0d0e 0x24625784bd0626 0x1faa05bc62f0fd5 0xd40a387df0afa) (w 0xcbc14c80dc828f 0x193c4a180dd820e 0x4b20a2c147028a 0x35c13a8057017a)))) (q (q (q (w 0xd4020414786d6 0xc540cc8b148293 0x25a0a6c6210982 0x6fc0a3415d8c5e) (w 0x2034093882d02bf 0x15f4319894b007e 0x514496815d008a 0x15f446881490afa)) (q (w 0x1faa01fc1490042 0x51401f87e30c5a 0x24ac3168942807f 0x252201fc145007e) (w 0x24204ac62f012a 0x2b41c586ad04e2 0x10c2048c4bd035a 0x295c0be8123041a))) (q (q (w 0x257c58586cb01de 0xac404887130e2e 0x14d40dc882d01e2 0xbb425584bd08f6) (w 0x6b40aa8937069e 0x36c5878098815b 0x9c114409981c6 0x291c389859d12ce)) (q (w 0x2cc00382ff0716 0x1f140d680990206 0x804083846900ea 0xbb431786210c8a) (w 0x52401f8095069e 0x203401182b6804f 0x47c310802700eb 0x254317803f05da)))))) (q (q (q (q (q (w 0x1d2013c62f0306 0x2b9c03040758c42 0x9e01f8149004e 0x20c01b8277044d) (w 0x2562348037834a 0x80446880970aae 0x5243178027020e 0x38e2be88d081b7)) (q (w 0x38c08382010129 0x2560a480270aae 0x38e464862d11a1 0x254071850b00c1) (w 0x9e01f802701b6 0xab204ac4d1035d 0xfc0138331004e 0xfe31788b8804f))) (q (q (w 0x22b445b857d1171 0x2da013c035004e 0x36e0a486390286 0x19a071c59d0aa1) (w 0x176c0f287070efa 0x18542788a170126 0x6741a786a312fa 0xbb42e380f102e2)) (q (w 0x257c16c82a480cf 0x115405c40ef869e 0x1f1413f84370382 0x8c29888190bb2) (w 0x47c00288d1012a 0xeb4618847e8173 0xa414680d3097e 0x4243e2828703e2)))) (q (q (q (w 0x257c39a87130a62 0x285c04985db0e06 0x183432584db09e2 0xd5c351897d0c2a) (w 0x6741a78937023e 0x171c17680f113b6 0xa64a4800511a2 0x42414285d90535)) (q (w 0x1eb438e86ab0a62 0x252400288d10052 0x111421580a08053 0x1e422580a28127) (w 0xa24090809309e6 0x25c400784370f8a 0x185432587d901da 0x259c36086a312fa))) (q (q (w 0x8c389871912be 0x20b404a80b9101a 0x23441a782ed0052 0x47c2408949000a) (w 0x14c43e24005926e 0x1eb433d871d0396 0xbb4351869d00ea 0x19ac2f3837d069e)) (q (w 0xa6322864f023e 0x45424a83d30aa9 0x20b45d1808700d2 0x299445a835b09b6) (w 0xd408381df000a 0x9c06d892d00f6 0x1942034c1490c5e 0x1a43d2896301c6))))) (q (q (q (q (w 0x2344058880d0982 0x1432286210052 0xd403d81df125a 0x5243178107004e) (w 0x2522002c63901b6 0x2c6c49440299276 0x4fa034c2d70c2a 0x1e63f5882d00e2)) (q (w 0x58a043c14d1019 0x2032049c8a30036 0x8409988d1024e 0x126448287eb00f2) (w 0x37204ac5e7120a 0x179c04a80930c9e 0x160028149004e 0x4b2049c9050306))) (q (q (w 0x37c0e4813902de 0x9ac48e8046812b 0x8bc052816b00ae 0x179c0ef80710032) (w 0x8401a8915004e 0x6608387eb0236 0x6201ac1a714dd 0x24c24c8093004a)) (q (w 0x18ac0c280dc8033 0x6401385e70c5e 0x6601f8005800a 0x1adc01385e701b9) (w 0x1600280191172 0x1200cc2010079 0x46c02b40278c7a 0x6401ec10701c2)))) (q (q (q (w 0x4a408387eb1286 0x660028631000a 0xcfa01fc49d0081 0x6401380050932) (w 0x96c12981a88033 0x38401e805b0152 0x6409482ff020e 0x1431d892d002a)) (q (w 0x24144ab8027120a 0x660028631004e 0x64468802100ed 0x160028631004e) (w 0x664f9896703c9 0x42c06680df0279 0x30c1718512804f 0xaf4038812f017a))) (q (q (w 0x18e403e403d800a 0x43c082817f0222 0x20b2023c03d057a 0x6ac0d1880d004e) (w 0x1406840278326 0xbfc358861680ef 0x444095828901d2 0x7140bf84e50f8a)) (q (w 0x7540978943105a 0x9c03880470136 0x1fac06f88b9069e 0x3ac4964027922a) (w 0x1940d481ed0412 0x19600280711242 0x31c088817f052d 0x1dc064821d00ca))))))) (q (q (q (q (q (q (w 0x5ec2b281d90c2e 0x1a844a189211172 0x1fac02380f70cd6 0x171c0084065800a) (w 0x11341718a79165e 0x1f1405e80c30512 0x20b408581bb025e 0x245445c834f00ca)) (q (w 0x11c07b894300e2 0x972008c0050fd6 0x24b43e287770b8e 0x2bcc1e481bb13e6) (w 0x44272806d105a 0x3dc4a189151242 0x4600287eb008e 0x44032c56d012d))) (q (q (w 0x1fac49080471286 0x2454013880d096e 0xa0402a4011800a 0xfc00840278dae) (w 0x46482863d11a2 0x15c01fc1110165 0x17c1098214808f 0x11e07e804680ab)) (q (w 0x852036c11100ad 0x7f203bc05f0436 0x4648a80110042 0x1dc02a80b507bd) (w 0x694001805f0796 0x2aa001c005057a 0xc3058111013a 0x1bc23682cd0c12)))) (q (q (q (w 0x97a02ac1a5057a 0x10424b80110c5e 0xaf40f589948023 0x17e002868d08d2) (w 0x1c27d800f014d 0x2482003c0cb00be 0x414036405f8c5e 0x1c401e83cb0096)) (q (w 0xf62348259057a 0x15c59983c312ed 0x6e406688d704ca 0x12e0028ba308d2) (w 0x247c4908ae70021 0xf3c02b406d800a 0x7c095810d0012 0x9ba004c68d029e))) (q (q (w 0x36400fc1311556 0xf2037c1bf0216 0x4cc405403d810a 0x197c22b85dc80ef) (w 0x3e064868d001e 0x444063817f025d 0x181c09280d50352 0xbc29485b7109e)) (q (w 0x85c007824d0026 0x250c34680090192 0x2600886170c5e 0x1bc04a80871059) (w 0x196a007c62f0022 0x20b445c880d002a 0x18bc008806f012a 0x1b4004861f001e))))) (q (q (q (q (w 0x20a004c045016e 0x92a007c469057a 0x18bc468401380ba 0x27c05b8021002b) (w 0x1a3400340098012 0x3ec149823c800f 0xbe0d28699039a 0x145c01482bd000d)) (q (w 0x97c48240078022 0x5da003c00700bb 0x291c14582ff026a 0x26542ce841b09b6) (w 0x5641f684cf0472 0x11a4322864f0cd6 0x1f600282bd0022 0x20e32885a90d59))) (q (q (w 0x1b24363896312ce 0x3d2042c61f0c8a 0x1abc1d682490eae 0x13c028805316b2) (w 0x14615e82d100f6 0x31407a870114ad 0x144091847d019e 0x1bc437686e5010a)) (q (w 0x1f14056855d0626 0xb4403d861f051a 0xaf41a78469126e 0x18e449681130a7a) (w 0xac4322801100ea 0x47c03f882d01e2 0xa2c09a8baa80a3 0x136c291852b02da)))) (q (q (q (w 0x1f402880538022 0x187c416807f01e2 0xaf42348099069e 0x4408f80750c72) (w 0x13fc02540518c8a 0x1d415e80510097 0x20a028c11f0022 0x23a041c9630f5a)) (q (w 0xf2426d892d0422 0x2cc44ca83fd0776 0x17143e2892f0b86 0x3c02a80131686) (w 0x193c33581a5057a 0x11a449b82d100f6 0x1a640c4880d0982 0x4435f882d06b6))) (q (q (w 0x20b4078800f800a 0x1a640c486bf1862 0x47c008805111a2 0x146003800900da) (w 0x12c42d582690489 0x224179816d0986 0x18bc0284087948e 0x1ab2028c62f15da)) (q (w 0x1c544b38963017e 0xa343e280910e26 0x264496807d00a6 0x187c32284690c72) (w 0xd6c0aa88ed126e 0x12f445c80f10562 0x1442b5806d0022 0x47c03f8007105a)))))) (q (q (q (q (q (w 0x2c7c04040898012 0xfc1dc4081971a 0x2a2c013403f800a 0x13c4274803f07fa) (w 0xac402783e50102 0x9e322835b01e2 0x295c38186ab0105 0x1f140138123018a)) (q (w 0x1f40428053051a 0x11a431c8099125a 0x4447689370c8a 0x20b407882b106b6) (w 0x1fc58a831305fe 0x15ac45c861f023e 0x144003808900da 0xbc468863d0012))) (q (q (w 0x15ac008804b0022 0xac4043402780a2 0x187c32283150c32 0xfe1ad80f1032a) (w 0x136c5ac8897011d 0x1f1429983fd0826 0x24bc2e18c310982 0x19ac2348b4300aa)) (q (w 0x23b449b864f023e 0x1a64406882d032a 0x4c00281a50022 0x3c42b5866b034a) (w 0xfc468869906b6 0x23b4406882d1172 0xfe31e8011126e 0x5b426184b10851)))) (q (q (q (w 0xc541a78b1505e6 0x47c00885170046 0x203447689370c8a 0x3fc468863d1172) (w 0x44013803f02f6 0x1b4003861f0012 0x440a5862f00a2 0x264508942800f)) (q (w 0x2543f54007800e 0x9e1768aec8047 0xbc46880110046 0xf43f5403f8022) (w 0x3a01ec63d0022 0x23440ed89491862 0x4445c82ed01e2 0x18f4416803f023e))) (q (q (w 0x3e003806d007a 0x1fac01fc02711a1 0x1c007806f01fe 0x4457389050022) (w 0x44017803e801f 0xe6c06380c0805f 0xdc11d827b02a2 0xfc41e489ff0922)) (q (w 0x24bc2e18b31132a 0x11a400180171686 0x19ac34c80130c06 0x76c0028011034a) (w 0x4445c82ed11a2 0xe31e802f0ad6 0xf400180ff007d 0x18bc0078011000e))))) (q (q (q (q (w 0xe00480110296 0x2032003c3150019 0x4441681270266 0xc3f5802111a2) (w 0x6fc0a387ea8013 0x1fac0088009001b 0x3e24c80028013 0x2600184990011)) (q (w 0x4e3e480210ff5 0x5e0088ae70011 0x8646880210fd5 0x1724008800700ed) (w 0x20aa003c003002e 0x443f4800702be 0x20aa003c00f002e 0x1c4405813f024e))) (q (q (w 0x4400b80030266 0xc05d87e88007 0x5c0048011000e 0x1faa001c0170d66) (w 0x2482003c0110266 0x18bc0224009800a 0x43c12a8494801f 0x434095805705c6)) (q (w 0x1df41618018802f 0x1c5438c84f10eb2 0x29bc56282630e26 0x3242e3856d0a7a) (w 0x5c49687c505fe 0x179c07b863903a2 0x1bc41689370006 0x1449080110c4a)))) (q (q (q (w 0x7c06b817e802f 0x66400b401981b2 0x22e4406882d069e 0x4403780230c2e) (w 0x1bcc31c88b0802f 0x22bc56d881b06aa 0x193c008806f0006 0x2b343cf401f800a)) (q (w 0x6640e88afb0f8a 0x20344168019062a 0x5c00f834f1242 0x44001802300de) (w 0x1143f5863d000a 0x29944b48136802f 0x22bc402891b069e 0x6600286450006))) (q (q (w 0xc58483850de5 0x1143178016803f 0x13c40ab847e802f 0xf7408b80c5075a) (w 0x193437082f10e6a 0x276c3d687a515e6 0x19c235828702e2 0x176408480f1174e)) (q (w 0x14c4416807f0f8a 0x24dc00b811f0172 0x4431285170052 0x1a410589210a7a) (w 0x14001834f0b8e 0x259c62180ee8047 0xd3c00180230e26 0x19445c807b012e))))))))) (q (q (q (q (q (q (w 0x8e00289210006 0x4403a81cb0cf5 0xc2f3864f0d3a 0x14c43e2866b06fa) (w 0xae2014c003023e 0x269440f888d0e86 0x1c4c38a896712c6 0xc2cf861f0c8a)) (q (w 0x22e41a78029005f 0x1ec0118921126e 0x18bc31e8005002e 0x18bc013402380ba) (w 0x5e00b802300ba 0xc00f83830a5d 0x11a00fc01f06fe 0x17a011c0fb019a))) (q (q (w 0x5c00a4027800a 0xb0c1ab8116802b 0x20b457b80228053 0x299445a835b09b6) (w 0x8e31780030bce 0x2bec23b864d01cd 0x258c3be82510586 0x8c3d287a90eb2)) (q (w 0x24dc30f84c1101a 0x15b4089853d0b8e 0x18bc3228003004e 0x1df459d80288047) (w 0x1e6c4f989670eb6 0x22344ef87930f32 0x18bc49b861f0046 0x9c2b6853d0b8e)))) (q (q (q (w 0x22e40ae8003002e 0xaa00ac0150c5e 0x8e00880170c5e 0x56011863d0029) (w 0x5c00a80731185 0x56c3dc40158022 0x5e00a8003070e 0x1514398801d0d4d)) (q (w 0x1d6422780f904a2 0x1e9414488430d56 0x1ba458480490f5a 0x19140088517069e) (w 0x171c01c859f0c3e 0xf641df853d003e 0x762b680150006 0x4200fc5c90029))) (q (q (w 0x49c03c40238266 0x179c0088007101a 0x1f82003c0150006 0x9e00280110266) (w 0x9c011801d0fc5 0x9e316801f0006 0x1ec01380230fa9 0x740014023800e)) (q (w 0x40447b81b0803b 0x1f0c3f1893d00d6 0xbc09380351052 0x74116880715ba) (w 0xc00a8011069e 0x76316801f0c9e 0xd4c1a482870075 0xf64379852f0666))))) (q (q (q (q (w 0x7445988b115b6 0x1c31680230032 0x1ec001801f0c9e 0x6624c8014800f) (w 0x12343954007800e 0x1e4c3cc82d513e6 0x2bec3798a090666 0x5424c8020803b)) (q (w 0x5c5044023800e 0x5e00a800309de 0x171c322801d0029 0x14f4001856d0c3e) (w 0x5c0268058803b 0x4ac02d81390026 0x4428b87d70276 0x8fc0a0801d05fe))) (q (q (w 0x4408c8005003e 0x126400040138032 0x1c00a80230026 0x23404580208003) (w 0x13bc24c8a091506 0x167c32288ed126e 0x15b400f80150072 0x1e00280031242)) (q (w 0x44003849900f1 0xc400a80030bce 0x600086310002 0xe00081831209) (w 0x18a003c949004a 0x463f580030266 0xee420886770a65 0xaf45ac89cb10e6)))) (q (q (q (w 0x14038868308d2 0x1c6c021811c8027 0x7442358153015e 0x2ab456c87c504fe) (w 0xd340cc80131286 0x22e44a5864f105a 0x130418a87eb00e2 0x125c020800d0002)) (q (w 0x1c0048011101a 0x12643f580030902 0x43d040038006 0x2b9c42240038006) (w 0xa003c0010006 0x3cc4c44009801e 0x18b4019400d8002 0x15141d681e901ca))) (q (q (w 0xf543cc875b0a86 0x3440884c1062a 0x1fbc312801b0b3e 0x24c44a3856d0a7a) (w 0x120449280030c5a 0x1400080070012 0x4fc5648172801b 0x9407281e10d3e)) (q (w 0xc316837d001a 0x1c00484810fde 0x1fbc0388001000a 0x16001862b0002) (w 0x1400084990c1d 0xe00186310006 0x18431a80011295 0x2352002c0030042)))))) (q (w 0x400180050c56 0xb40058908800f 0xc31780e503ba 0x4640008007000a) (w 0x5000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h42 h44 h60 h64 h92 h100 h106 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,(R u37 Z1907 37),Z2906⟩,⟨⟨Z287,(R Z4030 u20 20),Z287,Z287⟩,Z1190,Z2170,Z3297⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,Z1501,Z2416,Z3572⟩,⟨Z748,Z1608,Z2686,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1031,(R u37 Z1959 37),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,Z1225,(R u37 Z2278 37),Z3315⟩,⟨⟨(R u44 Z574 44),(R Z4145 u60 60),(R u44 Z574 44),(R u44 Z574 44)⟩,Z1527,(R Z2459 u64 64),Z3644⟩,⟨Z786,(R Z1658 u92 92),Z2765,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),Z2019,(R u123 Z3083 123)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4066,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1313,(R u42 Z2348 42),Z3395⟩,⟨⟨Z647,Z4161,Z647,Z647⟩,Z1548,Z2551,Z3722⟩,⟨Z812,(R Z1787 u36 36),Z2803,Z3909⟩⟩,⟨⟨⟨Z178,(R Z4012 u60 60),Z178,Z178⟩,(R u85 Z1112 85),(R u100 Z2050 100),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R Z1367 u59 59),Z2389,Z3467⟩,⟨Z698,Z1582,(R Z2615 u59 59),Z3783⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1868 100) u108 108),Z2855,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,(R u101 Z1932 101),Z2910⟩,⟨⟨(R Z298 u69 69),Z4034,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1202,(R u44 Z2177 44),Z3302⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,Z1510,Z2421,Z3578⟩,⟨Z771,(R Z1628 u64 64),(R u100 Z2690 100),Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,(R u37 Z1972 37),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z401,Z4052,Z401,Z401⟩,Z1232,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨(R Z612 u92 92),Z4149,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1533,Z2470,Z3665⟩,⟨Z792,(R u101 (R u65 Z1692 65) 101),Z2770,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),Z2026,(R u57 Z3112 57)⟩,⟨⟨(R u42 Z469 42),Z4072,(R u42 Z469 42),(R u42 Z469 42)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2359,Z3433⟩,⟨⟨Z654,(R Z4165 u60 60),Z654,Z654⟩,Z1557,Z2566,Z3756⟩,⟨Z816,(R u100 Z1799 100),Z2812,Z3918⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4016,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1142 21),(R u100 Z2054 100),(R Z3210 u122 122)⟩,⟨⟨(R Z510 u106 106),Z4095,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1395,Z2398,Z3517⟩,⟨Z713,Z1587,(R Z2643 u113 113),Z3789⟩,⟨Z883,(R u37 Z1879 37),Z2863,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z309,Z4040,Z309,Z309⟩,Z1216,Z2214,Z3306⟩,⟨⟨Z548,Z4136,Z548,Z548⟩,Z1514,Z2432,Z3613⟩,⟨Z775,(R Z1632 u64 64),Z2695,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,(R u57 Z1248 57),Z2339,Z3327⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4153,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1539,Z2481,Z3690⟩,⟨Z797,(R u42 Z1732 42),Z2778,Z3896⟩⟩,⟨⟨⟨Z146,Z4002,Z146,Z146⟩,(R u85 Z1103 85),(R u100 Z2042 100),(R Z3179 u64 64)⟩,⟨⟨(R u42 Z475 42),(R Z4076 u60 60),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1341,Z2371,Z3449⟩,⟨(R Z668 u69 69),Z1561,(R (R Z2589 u113 113) u122 122),Z3762⟩,⟨Z821,Z1817,Z2823,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4020 u20 20),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1159 85),Z2061,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,(R u21 Z1449 21),Z2402,Z3524⟩,⟨Z719,Z1595,(R (R (R Z2673 u20 20) u36 36) u60 60),Z3816⟩,⟨(R Z906 u20 20),(R u101 Z1891 101),(R Z2881 u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3964,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨Z343,Z4044,Z343,Z343⟩,Z1220,(R u44 (R u42 Z2227 42) 44),Z3310⟩,⟨⟨Z556,Z4140,Z556,Z556⟩,Z1519,(R u44 Z2436 44),Z3617⟩,⟨Z780,Z1652,(R u101 (R u85 Z2736 85) 101),Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z429,(R Z4062 u60 60),Z429,Z429⟩,Z1309,Z2343,Z3337⟩,⟨⟨Z621,(R Z4157 u60 60),Z621,Z621⟩,Z1543,(R Z2486 u108 108),Z3713⟩,⟨Z807,(R Z1763 u106 106),Z2794,Z3901⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4008,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1107 85),Z2046,Z3183⟩,⟨⟨Z488,Z4084,Z488,Z488⟩,(R Z1363 u59 59),(R Z2381 u106 106),Z3458⟩,⟨Z684,Z1571,Z2598,Z3776⟩,⟨Z827,(R u100 Z1863 100),Z2840,Z3926⟩⟩,⟨⟨⟨Z262,(R Z4026 u20 20),Z262,Z262⟩,(R u85 Z1169 85),(R u44 (R u42 Z2128 42) 44),(R Z3261 u125 125)⟩,⟨⟨Z528,Z4124,Z528,Z528⟩,(R u85 Z1481 85),Z2412,Z3566⟩,⟨Z723,Z1604,Z2682,Z3827⟩,⟨Z924,(R u101 Z1898 101),Z2887,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,(R u37 Z1911 37),Z2907⟩,⟨⟨Z288,(R (R Z4031 u20 20) u60 60),Z288,Z288⟩,Z1191,(R u44 Z2171 44),Z3298⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,Z1503,Z2417,Z3574⟩,⟨Z749,Z1611,(R u100 Z2687 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3971,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1034,(R u37 Z1961 37),(R u57 Z2953 57)⟩,⟨⟨Z379,Z4049,Z379,Z379⟩,Z1226,(R u101 Z2304 101),Z3317⟩,⟨⟨Z586,Z4146,Z586,Z586⟩,Z1529,Z2464,Z3645⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),Z2766,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3990,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2020,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,Z1314,Z2349,Z3405⟩,⟨⟨Z648,(R Z4162 u60 60),Z648,Z648⟩,Z1551,Z2562,Z3746⟩,⟨Z813,(R u100 Z1796 100),Z2804,Z3911⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4013,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1129,Z2051,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z502,Z4090,Z502,Z502⟩,(R u123 Z1385 123),Z2390,Z3488⟩,⟨Z700,Z1583,(R Z2616 u59 59),Z3784⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1869 100) u108 108),Z2856,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u101 Z1933 101),Z2911⟩,⟨⟨Z300,Z4035,Z300,Z300⟩,Z1213,(R u44 Z2179 44),Z3303⟩,⟨⟨Z545,Z4133,Z545,Z545⟩,Z1511,Z2425,Z3579⟩,⟨Z772,(R Z1629 u64 64),Z2691,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3977,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1039 u92 92),(R u37 Z1973 37),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,(R u57 Z1239 57),Z2329,Z3322⟩,⟨⟨(R Z613 u108 108),Z4150,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1536,Z2471,Z3666⟩,⟨Z793,(R u101 (R u65 Z1698 65) 101),Z2771,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),Z2027,(R u57 Z3117 57)⟩,⟨⟨Z471,Z4073,Z471,Z471⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2365,Z3434⟩,⟨⟨Z657,(R Z4166 u60 60),Z657,Z657⟩,Z1558,Z2579,Z3758⟩,⟨Z818,(R u100 Z1800 100),Z2813,Z3919⟩⟩,⟨⟨⟨Z184,(R Z4017 u20 20),Z184,Z184⟩,(R u85 Z1156 85),(R u100 Z2055 100),Z3211⟩,⟨⟨(R Z511 u106 106),Z4096,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1397,Z2399,Z3519⟩,⟨Z715,Z1588,Z2647,Z3792⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z2869,(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨Z331,Z4041,Z331,Z331⟩,Z1217,(R u123 Z2215 123),Z3307⟩,⟨⟨Z550,Z4137,Z550,Z550⟩,Z1515,Z2433,Z3614⟩,⟨Z777,Z1641,(R u37 (R u21 Z2710 21) 37),Z3873⟩⟩,⟨⟨⟨Z87,(R Z3981 u20 20),Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u1 Z408 1),Z4059,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),(R u42 Z2340 42),Z3328⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4154,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1540,(R Z2482 u108 108),Z3707⟩,⟨Z804,(R u100 Z1750 100),Z2790,Z3897⟩⟩,⟨⟨⟨Z152,Z4003,Z152,Z152⟩,(R u85 Z1104 85),(R u100 Z2043 100),(R Z3180 u64 64)⟩,⟨⟨(R u42 Z478 42),Z4077,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1343,Z2375,Z3452⟩,⟨(R Z670 u69 69),Z1562,(R Z2590 u113 113),Z3763⟩,⟨Z822,(R u100 Z1848 100),Z2824,Z3923⟩⟩,⟨⟨⟨Z188,(R Z4021 u20 20),Z188,Z188⟩,(R u85 Z1166 85),(R u57 (R u42 Z2067 42) 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,(R u21 Z1452 21),Z2404,Z3525⟩,⟨Z720,Z1596,Z2677,Z3817⟩,⟨Z920,(R u101 Z1894 101),(R Z2883 u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3965,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4045,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1221,(R u44 Z2230 44),Z3311⟩,⟨⟨Z559,Z4141,Z559,Z559⟩,Z1520,Z2437,Z3618⟩,⟨Z781,(R Z1654 u92 92),(R u101 (R u85 Z2742 85) 101),Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 Z1999 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u65 Z434 65),Z4063,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1310,Z2345,Z3339⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,Z1544,(R Z2487 u108 108),Z3715⟩,⟨Z808,Z1765,Z2796,Z3902⟩⟩,⟨⟨⟨Z175,Z4009,Z175,Z175⟩,(R u85 Z1108 85),Z2047,(R Z3184 u64 64)⟩,⟨⟨Z491,Z4085,Z491,Z491⟩,(R Z1364 u59 59),Z2382,Z3460⟩,⟨Z687,Z1572,Z2601,Z3778⟩,⟨Z830,(R (R u100 Z1865 100) u108 108),Z2841,Z3927⟩⟩,⟨⟨⟨Z267,(R Z4027 u20 20),Z267,Z267⟩,(R u85 Z1170 85),(R u44 (R u42 Z2130 42) 44),Z3291⟩,⟨⟨Z529,Z4125,Z529,Z529⟩,(R u85 Z1487 85),Z2413,Z3568⟩,⟨Z724,Z1605,(R u100 Z2683 100),Z3828⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),Z2900,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u37 Z1912 37),Z2908⟩,⟨⟨Z291,(R Z4032 u20 20),Z291,Z291⟩,Z1196,(R u44 Z2174 44),Z3300⟩,⟨⟨Z542,(R Z4130 u60 60),Z542,Z542⟩,Z1504,Z2418,Z3575⟩,⟨Z751,Z1617,Z2688,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u37 Z1969 37),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z399,Z4050,Z399,Z399⟩,Z1227,(R u101 Z2311 101),Z3318⟩,⟨⟨Z592,Z4147,Z592,Z592⟩,Z1530,Z2465,Z3649⟩,⟨Z789,(R u37 (R u1 Z1677 1) 37),Z2767,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),Z2021,(R u57 Z3106 57)⟩,⟨⟨(R u42 Z463 42),Z4070,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1331,Z2353,Z3427⟩,⟨⟨Z650,Z4163,Z650,Z650⟩,Z1553,Z2563,Z3747⟩,⟨Z814,(R u100 Z1797 100),Z2806,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z181,Z4014,Z181,Z181⟩,(R u21 Z1130 21),Z2052,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z507 u106 106),Z4092,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u123 Z1387 123),Z2392,Z3491⟩,⟨Z702,Z1584,(R Z2620 u59 59),Z3786⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1870 100) u108 108),Z2858,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u101 Z1934 101),(R u57 Z2915 57)⟩,⟨⟨Z305,Z4036,Z305,Z305⟩,Z1214,Z2181,Z3304⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,Z1512,Z2426,Z3598⟩,⟨Z773,(R Z1630 u64 64),(R u100 Z2692 100),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1040 u92 92),(R u101 Z1985 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z403,Z4056,Z403,Z403⟩,(R u57 Z1242 57),(R u42 Z2330 42),Z3323⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4151 u60 60),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1537,Z2475,Z3668⟩,⟨Z794,Z1712,Z2776,Z3886⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,(R u21 Z1083 21),Z2031,(R u57 Z3118 57)⟩,⟨⟨(R u42 Z472 42),Z4074,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2369,Z3437⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,Z1559,Z2580,Z3759⟩,⟨Z819,(R u100 Z1801 100),Z2814,Z3920⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4018 u20 20),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1157 85),(R u100 Z2056 100),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z512,(R Z4097 u60 60),Z512,Z512⟩,Z1400,Z2400,Z3521⟩,⟨Z716,Z1589,Z2648,Z3799⟩,⟨Z903,(R u101 Z1889 101),Z2875,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3962,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,Z1218,(R (R Z2218 u105 105) u108 108),Z3308⟩,⟨⟨Z551,(R Z4138 u60 60),Z551,Z551⟩,Z1516,Z2434,Z3615⟩,⟨Z778,Z1647,(R u37 (R u21 Z2716 21) 37),Z3874⟩⟩,⟨⟨⟨Z88,(R Z3982 u20 20),Z88,Z88⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u1 Z411 1),Z4060,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R u42 Z2341 42),Z3331⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,Z1541,(R Z2483 u108 108),Z3708⟩,⟨Z805,(R u100 Z1751 100),Z2791,Z3899⟩⟩,⟨⟨⟨Z172,Z4004,Z172,Z172⟩,(R u85 Z1105 85),(R u100 Z2044 100),(R Z3181 u64 64)⟩,⟨⟨(R u42 Z479 42),Z4078,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1352,(R Z2378 u106 106),Z3454⟩,⟨Z671,Z1563,(R (R Z2591 u113 113) u122 122),Z3764⟩,⟨Z823,(R u100 Z1850 100),Z2826,Z3924⟩⟩,⟨⟨⟨Z258,(R Z4024 u20 20),Z258,Z258⟩,(R u85 Z1167 85),(R u57 (R u42 Z2074 42) 57),(R Z3237 u59 59)⟩,⟨⟨Z522,Z4101,Z522,Z522⟩,(R u21 Z1461 21),Z2409,Z3563⟩,⟨Z721,Z1599,Z2680,Z3823⟩,⟨Z922,(R u101 Z1895 101),(R Z2884 u64 64),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3966,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,Z1957,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z352 u69 69),Z4046,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1223,(R u44 (R u42 Z2236 42) 44),Z3312⟩,⟨⟨Z564,Z4143,Z564,Z564⟩,Z1521,(R u44 Z2446 44),Z3619⟩,⟨Z783,(R Z1655 u92 92),Z2753,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u65 Z437 65),Z4064,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1311,(R u42 Z2346 42),Z3341⟩,⟨⟨(R Z643 u5 5),Z4159,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1545,(R u57 Z2490 57),Z3716⟩,⟨Z809,Z1782,Z2797,Z3905⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4010,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1109 85),(R u100 Z2048 100),Z3199⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R Z1365 u59 59),Z2385,Z3463⟩,⟨Z694,Z1573,Z2604,Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1866 100) u108 108),Z2842,Z3930⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4028 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1171 85),(R u44 (R u42 Z2132 42) 44),Z3293⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,(R (R Z1496 u89 89) u125 125),Z2414,Z3569⟩,⟨Z740,Z1606,Z2684,Z3829⟩,⟨Z926,Z1905,Z2901,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z934,(R u37 Z1913 37),Z2909⟩,⟨⟨(R Z296 u69 69),(R Z4033 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1197,(R u44 Z2175 44),Z3301⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,Z1507,Z2420,Z3577⟩,⟨Z761,Z1623,(R u100 Z2689 100),Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1037 u92 92),(R u37 Z1970 37),(R u57 Z2955 57)⟩,⟨⟨Z400,Z4051,Z400,Z400⟩,Z1231,(R u101 Z2317 101),Z3319⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,Z1532,Z2469,Z3663⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2768,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),Z2025,(R u57 Z3111 57)⟩,⟨⟨Z465,Z4071,Z465,Z465⟩,(R (R Z1335 u89 89) u92 92),Z2358,Z3432⟩,⟨⟨Z651,Z4164,Z651,Z651⟩,Z1554,Z2565,Z3752⟩,⟨Z815,(R u100 Z1798 100),Z2811,Z3917⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4015,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1133 21),Z2053,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z508 u106 106),Z4093,(R Z508 u106 106),(R Z508 u106 106)⟩,(R (R Z1388 u89 89) u92 92),Z2394,Z3501⟩,⟨Z704,Z1585,Z2639,Z3787⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),Z2859,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z957 u20 20),(R u101 Z1935 101),(R u57 Z2918 57)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,Z1215,(R Z2196 u59 59),Z3305⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,Z1513,Z2431,Z3602⟩,⟨Z774,(R Z1631 u64 64),(R u100 Z2693 100),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3979,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1041 u92 92),(R u101 Z1986 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z404,Z4057,Z404,Z404⟩,(R u57 Z1245 57),(R u42 Z2335 42),Z3325⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4152,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1538,Z2477,Z3670⟩,⟨Z796,(R u42 Z1729 42),Z2777,Z3895⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,(R u21 Z1085 21),(R Z2033 u36 36),Z3158⟩,⟨⟨(R u42 Z474 42),Z4075,(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R Z1339 u89 89) u122 122),Z2370,Z3447⟩,⟨(R Z665 u69 69),Z1560,(R (R Z2588 u113 113) u122 122),Z3760⟩,⟨Z820,Z1809,Z2815,Z3921⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4019 u20 20),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1158 85),Z2057,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z515,(R Z4098 u60 60),Z515,Z515⟩,Z1406,Z2401,Z3522⟩,⟨Z718,Z1591,(R (R (R Z2672 u20 20) u36 36) u60 60),Z3800⟩,⟨(R Z904 u20 20),(R u101 Z1890 101),(R Z2880 u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3963 u20 20),Z35,Z35⟩,Z970,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,Z1219,(R u44 (R u42 Z2224 42) 44),Z3309⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,Z1518,Z2435,Z3616⟩,⟨Z779,Z1648,(R u37 (R u21 Z2719 21) 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1061 85),(R u101 Z1996 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u1 Z417 1),Z4061,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1302,(R u42 Z2342 42),Z3333⟩,⟨⟨Z619,(R Z4156 u60 60),Z619,Z619⟩,Z1542,(R Z2484 u108 108),Z3710⟩,⟨Z806,(R u100 Z1754 100),Z2793,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z173,Z4007,Z173,Z173⟩,(R u85 Z1106 85),Z2045,(R Z3182 u64 64)⟩,⟨⟨Z486,Z4083,Z486,Z486⟩,Z1355,(R Z2380 u106 106),Z3456⟩,⟨Z681,Z1566,Z2594,Z3775⟩,⟨Z824,(R u100 Z1851 100),Z2837,Z3925⟩⟩,⟨⟨⟨Z261,(R Z4025 u20 20),Z261,Z261⟩,(R u85 Z1168 85),(R u42 Z2122 42),(R u123 Z3254 123)⟩,⟨⟨Z524,Z4102,Z524,Z524⟩,(R u85 Z1475 85),Z2411,Z3564⟩,⟨Z722,Z1602,(R u100 Z2681 100),Z3826⟩,⟨Z923,(R u101 Z1896 101),(R Z2885 u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3967,(R u65 Z62 65),(R u65 Z62 65)⟩,Z988,Z1958,(R u57 Z2951 57)⟩,⟨⟨Z353,(R Z4047 u60 60),Z353,Z353⟩,Z1224,Z2276,Z3314⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,Z1525,(R u44 Z2448 44),Z3620⟩,⟨Z785,(R Z1657 u92 92),Z2764,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),Z2011,(R u123 Z3050 123)⟩,⟨⟨(R u65 Z443 65),Z4065,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1312,(R u42 Z2347 42),Z3378⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,Z1547,Z2541,Z3719⟩,⟨Z810,Z1785,Z2802,Z3908⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4011 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),(R u100 Z2049 100),Z3204⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,(R Z1366 u59 59),Z2388,Z3465⟩,⟨Z697,Z1580,Z2610,Z3782⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1867 100),Z2849,Z3931⟩⟩,⟨⟨⟨Z284,(R Z4029 u20 20),Z284,Z284⟩,Z1182,(R u42 Z2142 42),Z3296⟩,⟨⟨Z534,Z4127,Z534,Z534⟩,Z1500,Z2415,Z3570⟩,⟨Z747,Z1607,(R u100 Z2685 100),Z3830⟩,⟨Z928,(R u37 Z1906 37),Z2905,Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
