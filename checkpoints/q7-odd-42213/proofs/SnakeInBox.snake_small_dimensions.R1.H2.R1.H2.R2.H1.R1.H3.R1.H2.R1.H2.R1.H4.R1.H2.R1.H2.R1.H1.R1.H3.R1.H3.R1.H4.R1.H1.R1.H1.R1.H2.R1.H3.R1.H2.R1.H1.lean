import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716973625493) (lf 69825364418639) (lf 3424567)) (node (lf 84672462880915) (lf 9298023808194401632412) (lf 66528037642343) (lf 3408241)) (node (lf 53330676293649) (lf 15503843527) (lf 13577312605488510992432) (lf 138549069316126)) (node (lf 1417261) (lf 14027432081) (lf 141304358904033) (lf 1417261))) (node (node (lf 13221601413) (lf 136901614297269) (lf 122609976598687) (lf 3342661)) (node (lf 47830836371463) (lf 69823216672799) (lf 136904835899561) (lf 3539321)) (node (lf 55528894341157) (lf 1794255) (lf 679987) (lf 123158187999296)) (node (lf 1433647) (lf 5839052823) (lf 3195139) (lf 1433647))) (node (node (lf 13355901063) (lf 1548349) (lf 1153045214564942032) (lf 3178841)) (node (lf 981871590655615122) (lf 35738356260913) (lf 13429788191944442740780) (lf 3539327)) (node (lf 56628540153895) (lf 1695823) (lf 1892535) (lf 131956831289446)) (node (lf 62125695688745) (lf 53332555816989) (lf 3359007) (lf 62125695688745))) (node (node (lf 43432789811215) (lf 106115557187741) (lf 129757943210148) (lf 3539301)) (node (lf 52229017165847) (lf 9445602263833815416992) (lf 13503521126143398363182) (lf 2080894)) (node (lf 10920940892388331913224) (lf 16040714383) (lf 14020088513050675216444) (lf 10920940892388331913224)) (node (lf 106114751766673) (lf 139103322218701) (lf 3244331) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 103366241058964) (lf 105784551419033653416149022) (lf 3211583)) (node (lf 1243008891726479364) (lf 69823350956091) (lf 62129454227497) (lf 3539313)) (node (lf 123705863954577) (lf 15503777927) (lf 141303419314353) (lf 131952670539816)) (node (lf 4094009381) (lf 132506252353681) (lf 141304224751841) (lf 4094009381))) (node (node (lf 1543577607) (lf 106115288703145) (lf 53332690051153) (lf 3342663)) (node (lf 100615985488019) (lf 106115691405495) (lf 16175145129) (lf 3391869)) (node (lf 99517413531813) (lf 7315529805) (lf 8121131061) (lf 138551351017536)) (node (lf 4228243495) (lf 14967038103) (lf 3293443) (lf 4228243495))) (node (node (lf 1188959098322862084) (lf 68723570860085) (lf 1153045214430625952) (lf 3391835)) (node (lf 51131384569883) (lf 1441187618913386528) (lf 139104127590573) (lf 1294366)) (node (lf 10847144907794660253702) (lf 6375989319) (lf 206716307144808) (lf 136355548954736)) (node (lf 35737416572945) (lf 68725987057693) (lf 3227941) (lf 35737416572945))) (node (node (lf 113811198828687) (lf 139100906021021) (lf 61029942616103) (lf 3457383)) (node (lf 88521357615255) (lf 1679557) (lf 140203907735759) (lf 117658213859356)) (node (lf 101716705222793) (lf 62127843434513) (lf 140754468831420) (lf 101716705222793)) (node (lf 3691421747) (lf 16980353181) (lf 3391789) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 1396149973036711974) (lf 123710025195679) (lf 3408193)) (node (lf 99516339626117) (lf 35738356146207) (lf 13282196226605860044840) (lf 3539315)) (node (lf 123708011454609) (lf 15638077637) (lf 9445818464106941382832) (lf 123157516910646)) (node (lf 11879686309) (lf 14832672917) (lf 141304224555201) (lf 11879686309))) (node (node (lf 4764917767) (lf 864792845495992488) (lf 6510321697) (lf 3293515)) (node (lf 819742003734659206) (lf 106115691372703) (lf 68727060930661) (lf 3506557)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 2089209) (lf 126458199326806)) (node (lf 7449600047) (lf 23086432342) (lf 3514795) (lf 7449600047))) (node (node (lf 11342520453) (lf 68723839311925) (lf 59930162274341) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 141300197728417) (lf 1957999) (lf 1572928)) (node (lf 100616656707719) (lf 100949364644900102929432590) (lf 8389615675) (lf 139654620758136)) (node (lf 91880723694654925561987088) (lf 139103322218715) (lf 3309863) (lf 91880723694654925561987088))) (node (node (lf 7674638256168252833928) (lf 106115557073053) (lf 13208364209916567371814) (lf 3309933)) (node (lf 1318945) (lf 15369609413) (lf 140203773255855) (lf 139648446742556)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 2089087) (lf 8560118009301034123400)) (node (lf 3691405331) (lf 69825498701915) (lf 3375413) (lf 3691405331)))) (node (node (node (lf 4630814725) (lf 11437260579116744491030) (lf 123710025097375) (lf 3547567)) (node (lf 810733704834072708) (lf 69823216705591) (lf 15638257833) (lf 3424633)) (node (lf 29140078370853) (lf 127557309087880) (lf 1007715) (lf 136351656640566)) (node (lf 11611185293) (lf 14765555860) (lf 141303419248833) (lf 11611185293))) (node (node (lf 13355786375) (lf 12819341499) (lf 141302345490641) (lf 3490125)) (node (lf 87421711769747) (lf 140200686117023) (lf 68727060930605) (lf 3408255)) (node (lf 1368103) (lf 14832738501) (lf 2089191) (lf 131956697071716)) (node (lf 16040583343) (lf 14967087323) (lf 3178773) (lf 16040583343))) (node (node (lf 42333143965709) (lf 68723570810925) (lf 107598678076773038304034852) (lf 3375461)) (node (lf 103914654638229) (lf 9445602264933595545776) (lf 69826572574799) (lf 1884262)) (node (lf 57727112241189) (lf 14966972615) (lf 2072701) (lf 57727112241189)) (node (lf 106114751783057) (lf 139103053766813) (lf 3457321) (lf 106114751783057))) (node (node (lf 5570207763) (lf 139100905971885) (lf 1908841) (lf 3244399)) (node (lf 35736342749201) (lf 56630687883271) (lf 1144045712428351662) (lf 125354929586206)) (node (lf 1433773) (lf 14027448465) (lf 1720444884026638398) (lf 1433773)) (node (lf 11363716799950764785684) (lf 69825498701855) (lf 3506485) (lf 11363716799950764785684))))) (node (node (node (node (lf 155655) (lf 103366442524836) (lf 52232641437727) (lf 3473719)) (node (lf 1220629) (lf 1564735) (lf 62129454243881) (lf 3441009)) (node (lf 88521357631633) (lf 13893165191) (lf 13577312605488242360368) (lf 139648580960286)) (node (lf 3288703013) (lf 16175079633) (lf 141304358904001) (lf 3288703013))) (node (node (lf 11074183301) (lf 106115288719529) (lf 9371950412022486253726) (lf 3162439)) (node (lf 47832447049751) (lf 69823216607263) (lf 15638241449) (lf 3187075)) (node (lf 55528894275589) (lf 14631420108) (lf 13651140117477859147826) (lf 125357211287616)) (node (lf 3288719399) (lf 52232641470535) (lf 3227907) (lf 3288719399))) (node (node (lf 13356032135) (lf 35738222026781) (lf 1013431976714698912) (lf 3211609)) (node (lf 1286173) (lf 1441187619047702576) (lf 139104396091621) (lf 1179664)) (node (lf 56628540203047) (lf 5436465223) (lf 1761463) (lf 136354877866086)) (node (lf 35737416622097) (lf 68725718605853) (lf 3522847) (lf 35737416622097))) (node (node (lf 87420906365063) (lf 139101174472891) (lf 127558718357668) (lf 3359079)) (node (lf 52231030448159) (lf 1613893) (lf 13503584176538181550126) (lf 86871887822876)) (node (lf 97318121824421) (lf 8781650092566125265038) (lf 14020088513050138345532) (lf 97318121824421)) (node (lf 132504104607917) (lf 139103322218653) (lf 3260715) (lf 132504104607917)))) (node (node (node (lf 9798992004) (lf 846777897163456660) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 99516339626131) (lf 35738356211759) (lf 66527500738601) (lf 3359091)) (node (lf 123708011454623) (lf 118211393151111) (lf 9445818464107210014928) (lf 125356405981236)) (node (lf 7315234853) (lf 6107619411) (lf 141304224751809) (lf 7315234853))) (node (node (lf 4764803079) (lf 136902151184565) (lf 53332690051105) (lf 3162443)) (node (lf 118208171532435) (lf 106115691405471) (lf 16712016041) (lf 3416479)) (node (lf 99517145063557) (lf 6241755205) (lf 8389566565) (lf 139650862661696)) (node (lf 3154436111) (lf 122060220711062) (lf 3326211) (lf 3154436111))) (node (node (lf 9731907719) (lf 68723570860061) (lf 6913040483) (lf 3490139)) (node (lf 51129505521685) (lf 106115691389105) (lf 1080994217999302828) (lf 1376296)) (node (lf 10847144912193109417990) (lf 7449731143) (lf 140754200363192) (lf 138554572243056)) (node (lf 62126769446953) (lf 68725718491165) (lf 3309861) (lf 62126769446953))) (node (node (lf 7674566190327676371080) (lf 106115557138605) (lf 56631493189671) (lf 3539303)) (node (lf 8191075032088930599054) (lf 15369609413) (lf 140203907735727) (lf 125354795368476)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 140754468700348) (lf 6789194545579406164104)) (node (lf 3959857203) (lf 139103053652125) (lf 3457327) (lf 3959857203)))) (node (node (node (lf 2483134469) (lf 1396149973036711958) (lf 123710025162959) (lf 3440961)) (node (lf 10537312389) (lf 69823350956079) (lf 13282196226605860028456) (lf 3252619)) (node (lf 864779649745649808) (lf 127557309087940) (lf 9445818463007429755056) (lf 125356540198966)) (node (lf 11879686285) (lf 1802436) (lf 141303956250849) (lf 11879686285))) (node (node (lf 4765048839) (lf 1116998273120780456) (lf 12986944728738600452128) (lf 3342667)) (node (lf 32437673631771) (lf 140200686117047) (lf 62129722662989) (lf 3539325)) (node (lf 810742502202318980) (lf 14027432133) (lf 2040039) (lf 138552827412566)) (node (lf 91277957943850287122137102) (lf 1794139) (lf 3547567) (lf 91277957943850287122137102))) (node (node (lf 11342585993) (lf 68723839311917) (lf 107598678076773038304280644) (lf 3375457)) (node (lf 85837127663781805736230924) (lf 106115288670369) (lf 69826572574823) (lf 1753174)) (node (lf 127004935774343) (lf 14027448519) (lf 8523833435) (lf 139654889193596)) (node (lf 91882494582086001678942224) (lf 123709890977949) (lf 3375401) (lf 91882494582086001678942224))) (node (node (lf 1204243) (lf 139101174472877) (lf 13208337187768711561254) (lf 3342701)) (node (lf 18144022470673) (lf 15369543813) (lf 1144046262788341934) (lf 92369580261406)) (node (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 1720444884832075870) (lf 8560118009301034107016)) (node (lf 1482805) (lf 69825498701911) (lf 3391797) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 855785096552431766) (lf 140202833862815) (lf 3178821)) (node (lf 1237015) (lf 69823216705567) (lf 136905372803301) (lf 3449251)) (node (lf 55528357437477) (lf 127557309071496) (lf 1007667) (lf 138550679928886)) (node (lf 15906218149) (lf 1761367) (lf 9482770506747171700928) (lf 15906218149))) (node (node (lf 10134610055) (lf 12685107355) (lf 141302345474257) (lf 3457359)) (node (lf 120407194837147) (lf 105015642808479) (lf 68726792429645) (lf 3441023)) (node (lf 30239724216359) (lf 15906480325) (lf 2089175) (lf 136354743648356)) (node (lf 16040452239) (lf 122060556427418) (lf 3277079) (lf 16040452239))) (node (node (lf 86321394720901) (lf 68723570810909) (lf 130307766132933) (lf 3391845)) (node (lf 8117414157133615890572) (lf 9445602264933595545760) (lf 69826572574767) (lf 1966192)) (node (lf 10920940892388331929636) (lf 16040714439) (lf 68726792364093) (lf 10920940892388331929636)) (node (lf 132504104607919) (lf 15101305037) (lf 3522857) (lf 132504104607919))) (node (node (lf 10134659219) (lf 139100905971869) (lf 62129454243941) (lf 3285391)) (node (lf 53330676293663) (lf 1468220762757849094) (lf 1974385) (lf 126454441230366)) (node (lf 1532077) (lf 132506252353743) (lf 1153061708313116862) (lf 1532077)) (node (lf 11363716796102272647188) (lf 69825364451415) (lf 3522869) (lf 11363716796102272647188))))) (node (node (node (node (lf 141838207991812) (lf 103366442524820) (lf 69825364418591) (lf 3522871)) (node (lf 29139004465171) (lf 35738356244535) (lf 66527500754985) (lf 3457393)) (node (lf 106113677910173) (lf 15503909063) (lf 13577312604388730732592) (lf 125355600674856)) (node (lf 4094042157) (lf 15101206673) (lf 141304358772929) (lf 4094042157))) (node (node (lf 13221666949) (lf 136902151184567) (lf 1843297) (lf 3211591)) (node (lf 47832446984199) (lf 96111964126363120197550110) (lf 16712081641) (lf 3219847)) (node (lf 10773132750418941878276) (lf 5436448837) (lf 8389599349) (lf 126456722931776)) (node (lf 4228259887) (lf 52232641372183) (lf 3252619) (lf 4228259887))) (node (node (lf 7305658333200028598407) (lf 68723839311931) (lf 1153045214564941984) (lf 3227993)) (node (lf 51129505521691) (lf 1441187619047702560) (lf 139104396091597) (lf 139647641436176)) (node (lf 56628540137479) (lf 6376005711) (lf 1144050660230742198) (lf 138553901154406)) (node (lf 62126769446957) (lf 68725987057741) (lf 3178789) (lf 62126769446957))) (node (node (lf 113809185431687) (lf 103916399665309) (lf 1062977070777794724) (lf 3408231)) (node (lf 86441664369572614550798358) (lf 178125984538628) (lf 132507192058063) (lf 100066027552796)) (node (lf 101716168335497) (lf 1712209) (lf 14020088509751603462204) (lf 101716168335497)) (node (lf 132504104607913) (lf 16980353229) (lf 3309867) (lf 132504104607913)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 123710025195735) (lf 3350935)) (node (lf 10537312403) (lf 35738356211743) (lf 66528037642281) (lf 3391859)) (node (lf 123705863938193) (lf 1035945575865442438) (lf 9445818464107210014896) (lf 105565330604086)) (node (lf 7315365933) (lf 5839151123) (lf 141304224686305) (lf 7315365933))) (node (node (lf 1543626759) (lf 136901614280873) (lf 6510338081) (lf 3195211)) (node (lf 100615985488007) (lf 140200686117051) (lf 9150666052579048063144) (lf 3441021)) (node (lf 125906229469349) (lf 7315497029) (lf 8389566517) (lf 123159664394326)) (node (lf 7449468967) (lf 8120967255) (lf 3350935) (lf 7449468967))) (node (node (lf 11342520455) (lf 35738221977645) (lf 1876069) (lf 3178845)) (node (lf 51131384602653) (lf 141300197744825) (lf 1135039063399170220) (lf 1474612)) (node (lf 100617059377319) (lf 7449862223) (lf 8523849851) (lf 139654083887216)) (node (lf 62125695639569) (lf 12839366271999406604316) (lf 3211559) (lf 62125695639569))) (node (node (lf 7674638247921714299016) (lf 106115557138589) (lf 61029808136231) (lf 3178857)) (node (lf 8191210140627843072142) (lf 1876165) (lf 132507191861423) (lf 126454307012636)) (node (lf 8560118009301034123428) (lf 53331750395921) (lf 139104060407996) (lf 8560118009301034123428)) (node (lf 3557187603) (lf 9298167940976811278492) (lf 3211569) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 1396146124410372118) (lf 123710025162911) (lf 3506497)) (node (lf 12147990677) (lf 69823350956063) (lf 15638257893) (lf 3375481)) (node (lf 1008894837821505680) (lf 114362498449544) (lf 1007733) (lf 126456051843126)) (node (lf 15906250925) (lf 1802388) (lf 141303956250817) (lf 15906250925))) (node (node (lf 10134560903) (lf 4228358203) (lf 141302345490653) (lf 3391821)) (node (lf 50029859676187) (lf 106115691307167) (lf 62129722662957) (lf 3359103)) (node (lf 1026915284316102788) (lf 14832771277) (lf 2040023) (lf 136354475212896)) (node (lf 11879702695) (lf 6376104027) (lf 3383707) (lf 11879702695))) (node (node (lf 756683911430455428) (lf 68723839311901) (lf 107598678076773038304280612) (lf 3490145)) (node (lf 88521223397525) (lf 141300197695649) (lf 62129856897103) (lf 1835104)) (node (lf 1384489) (lf 14966989007) (lf 8523833403) (lf 1384489)) (node (lf 106114751783081) (lf 16980353243) (lf 3408169) (lf 106114751783081))) (node (node (lf 1543675923) (lf 139101174472861) (lf 13208364209916567142438) (lf 3162479)) (node (lf 35736342749213) (lf 1630279) (lf 1080995317645164718) (lf 100066161770526)) (node (lf 385069) (lf 15101206735) (lf 1720444884832075838) (lf 385069)) (node (lf 11363464594523139899412) (lf 53332690001951) (lf 3424565) (lf 11363464594523139899412)))) (node (node (node (lf 11074084997) (lf 106115288719541) (lf 122610245099679) (lf 3227973)) (node (lf 47832446984211) (lf 34638307647519) (lf 16175145189) (lf 3473785)) (node (lf 29139809902597) (lf 181425459019852) (lf 811091) (lf 139650191573046)) (node (lf 12684992653) (lf 6376054855) (lf 3162371) (lf 12684992653))) (node (node (lf 11208351879) (lf 12819325083) (lf 123709890896033) (lf 3211601)) (node (lf 120407194820755) (lf 9371810785588751548590) (lf 68726792429613) (lf 3473791)) (node (lf 56628003282983) (lf 13758931085) (lf 2089143) (lf 138553766936676)) (node (lf 1450033) (lf 1810525) (lf 3162395) (lf 1450033))) (node (node (lf 112710479126669) (lf 68723570745373) (lf 130307766132901) (lf 3424613)) (node (lf 1302559) (lf 9445602264933595480224) (lf 69826438291535) (lf 2031736)) (node (lf 10920940888539839889416) (lf 13893165199) (lf 14020088513050675347548) (lf 10920940888539839889416)) (node (lf 106114751766697) (lf 16980386013) (lf 3162411) (lf 106114751766697))) (node (node (lf 10403094675) (lf 139100905906333) (lf 66527500755045) (lf 3342703)) (node (lf 35736342732817) (lf 1468229558850871302) (lf 62129856946225) (lf 131951999451166)) (node (lf 1532079) (lf 15101206733) (lf 141304359002337) (lf 1532079)) (node (lf 11363716799950764670996) (lf 52232909938719) (lf 3359031) (lf 11363716799950764670996))))) (node (node (node (node (lf 1106053) (lf 101167217803412) (lf 69825364353055) (lf 3391803)) (node (lf 29139004465157) (lf 35738356244511) (lf 66528037642341) (lf 3482023)) (node (lf 123705863954589) (lf 14430036103) (lf 141303419347153) (lf 126455112319016)) (node (lf 7315267629) (lf 16174948497) (lf 141304224751857) (lf 7315267629))) (node (node (lf 1105927) (lf 136901614297257) (lf 6510338141) (lf 3227975)) (node (lf 10256777031044682629126) (lf 96114251522628260181950494) (lf 136905372803241) (lf 3375485)) (node (lf 10773348923201055662084) (lf 6241787981) (lf 8121131109) (lf 136352327729216)) (node (lf 7449485359) (lf 12617996332616565440534) (lf 3260675) (lf 7449485359))) (node (node (lf 1122313) (lf 33539064504349) (lf 1153045214564843680) (lf 3277145)) (node (lf 51129237069845) (lf 1441187619047604256) (lf 139104396091565) (lf 1277980)) (node (lf 10846928735012546469894) (lf 7449747535) (lf 2039929) (lf 139653412798566)) (node (lf 62125695672337) (lf 53332555702301) (lf 3195173) (lf 62125695672337))) (node (node (lf 96217938911367) (lf 139100906021045) (lf 1892455) (lf 3424615)) (node (lf 86441664369572614550798350) (lf 1459221259950268420) (lf 132507192058031) (lf 105563585773596)) (node (lf 101716168319113) (lf 62128917192783) (lf 140754468831452) (lf 101716168319113)) (node (lf 132503030800529) (lf 14832738461) (lf 3326251) (lf 132503030800529)))) (node (node (node (lf 2483101701) (lf 34638307680295) (lf 140202833862875) (lf 3375425)) (node (lf 12147925139) (lf 69823350956087) (lf 13282196226605860044900) (lf 3424627)) (node (lf 123708011454621) (lf 14027382921) (lf 8892402629997261095088) (lf 117659958689846)) (node (lf 90673421238059478307602444) (lf 6107586579) (lf 141304224686273) (lf 90673421238059478307602444))) (node (node (lf 2617434119) (lf 136902151184553) (lf 6510321745) (lf 3244363)) (node (lf 118208171532423) (lf 106115691372719) (lf 1941613) (lf 3473789)) (node (lf 125906229502117) (lf 7315628109) (lf 7852564533) (lf 125358687682646)) (node (lf 4228243471) (lf 189124053827670) (lf 3416479) (lf 4228243471))) (node (node (lf 9731907717) (lf 35738221977629) (lf 59930430971941) (lf 3211615)) (node (lf 51131384569877) (lf 106115557171361) (lf 1135037413527748780) (lf 1490998)) (node (lf 96218610196615) (lf 7449731087) (lf 8389615707) (lf 138555109113976)) (node (lf 62126769446929) (lf 15101305051) (lf 3227943) (lf 62126769446929))) (node (node (lf 7674638256168252850312) (lf 139101174472885) (lf 13208364209916567371846) (lf 3260777)) (node (lf 8191210140077751713934) (lf 1613957) (lf 131407143362735) (lf 136349911810076)) (node (lf 8560081976655523119240) (lf 62127843418129) (lf 1153060608667254972) (lf 8560081976655523119240)) (node (lf 3959873587) (lf 1826911) (lf 3326257) (lf 3959873587)))) (node (node (node (lf 4630683653) (lf 1396149973036613654) (lf 140202833862863) (lf 3522881)) (node (lf 12147925125) (lf 34638576148511) (lf 16175145191) (lf 3408249)) (node (lf 1351717) (lf 127556637982856) (lf 958515) (lf 131953610063926)) (node (lf 12684992677) (lf 1605780) (lf 141303956119745) (lf 12684992677))) (node (node (lf 11208302727) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3440973)) (node (lf 10404369013426366930962) (lf 140200686117039) (lf 68727060930637) (lf 3383707)) (node (lf 1026919682631049348) (lf 15906513101) (lf 2039991) (lf 126459138850916)) (node (lf 16040468655) (lf 104576584825608357357961242) (lf 3178761) (lf 16040468655))) (node (node (lf 24740957921293) (lf 33538661785629) (lf 107598678058756990325784612) (lf 3514795)) (node (lf 103914654638235) (lf 7121298999747529801888) (lf 62129856897071) (lf 1867876)) (node (lf 26940786663461) (lf 16040730831) (lf 8255135803) (lf 26940786663461)) (node (lf 132503030849705) (lf 14832853149) (lf 3424553) (lf 132503030849705))) (node (node (lf 1812111379) (lf 103915996946589) (lf 1071984270166769830) (lf 3211631)) (node (lf 53328528793629) (lf 56630687948871) (lf 1144046262788145326) (lf 105563719991326)) (node (lf 163831125229612) (lf 16174948559) (lf 1720444884831944766) (lf 163831125229612)) (node (lf 11363716799950764785700) (lf 69825498701903) (lf 3473717) (lf 11363716799950764785700)))) (node (node (node (lf 11074117765) (lf 101717107974313) (lf 140202699612319) (lf 3293509)) (node (lf 30238650327047) (lf 69823216672815) (lf 16712016101) (lf 3506553)) (node (lf 55528894308389) (lf 1695949) (lf 811059) (lf 117660629778496)) (node (lf 15906349229) (lf 6376054807) (lf 3187075) (lf 15906349229))) (node (node (lf 11208417415) (lf 104466222637210) (lf 141302345375905) (lf 3359063)) (node (lf 837756402579759250) (lf 1581121) (lf 13429734148748914294828) (lf 3506559)) (node (lf 30239321546759) (lf 15906611405) (lf 1892567) (lf 139653278580836)) (node (lf 35737416622121) (lf 68725987057755) (lf 3490077) (lf 35737416622121))) (node (node (lf 918828892453707908) (lf 106115557187765) (lf 129757943210180) (lf 3457381)) (node (lf 34636831121431) (lf 9445602264933327044768) (lf 69826438291503) (lf 2064508)) (node (lf 10920940892388331929608) (lf 16040845519) (lf 14020088513050675347516) (lf 10920940892388331929608)) (node (lf 132503030833321) (lf 15101304989) (lf 3195179) (lf 132503030833321))) (node (node (lf 10403111059) (lf 7084401006900703232156) (lf 57731273498665) (lf 3375473)) (node (lf 53330676293661) (lf 14430101703) (lf 13577312605488510992464) (lf 136350046027806)) (node (lf 12483674284) (lf 16174948557) (lf 141304358969537) (lf 12483674284)) (node (lf 103916265447573) (lf 69825364451359) (lf 3408183) (lf 103916265447573))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d5607a828d0589 0x1d5e048812b0415 0xa843acc54d0aed 0xab415b817e8eb7) (w 0x196e355865a855b 0x1adc31f475d8d02 0x11cc28f82148c7f 0x1d8635b85fc8ebf)) (q (w 0x1aa23b1c3f90eb5 0x134c2ba47658d56 0x17c032806c8ecf 0x1f405f40658646) (w 0x146c109476981aa 0x1db620883228ed7 0x7a4109476f8832 0x1ad23b9c0a30ee3))) (q (q (w 0x1dde35387758d6e 0x1de610481670409 0x1dee20982ff0755 0x25c3bec2ef072d) (w 0x1e063b286808eff 0x5fa3c1c4ff0aba 0x11ba155c2ab056a 0x1adc34a42b58896)) (q (w 0x42c39347858d6a 0x18423c3c7350dfe 0x1a9431647898d56 0x1e361c184408f17) (w 0x194e35a86b70ca5 0x1a2e2da868b0a45 0x1e3e2be82790ad5 0x1122fac69b0be9)))) (q (q (q (w 0x1d842f84791860e 0x1e56255854a8f27 0x1b4a3cbc4a308bd 0x195c32a47998a7e) (w 0x1e6e3c485f28cab 0x1b2c368822f0db9 0x1b2c11486d08f3b 0x1e8617483928f3f)) (q (w 0x15da3d1c3070755 0x8b43ca47a5851e 0x1ea635b860e8f4f 0x1a9a3d5c57d0ad5) (w 0x1d8430747ad8d6e 0x1ec6252854a8f5f 0x6ae0d781ab0421 0x8420d7c2e90731))) (q (q (w 0xe0c22445fd8bfa 0x1ed60f481fa8f67 0x7d60fe851703e9 0x198c0fec6b70cfd) (w 0x16c62d885be8f6f 0xc742f286510c61 0x23c10245bf82ee 0x1eee047800a8f73)) (q (w 0x15aa3dec3070015 0x9042b547bf84de 0x5dc2d685e68f83 0x17cc35586968bcf) (w 0x1f1615c80ec8f87 0x15aa3e3c51f08ad 0x194c3ad427b84f6 0xfa41ca46538866))))) (q (q (q (q (w 0xc5c19983188f93 0x1f2e35585f28667 0xfae1f584c50add 0x1f3636d84870dad) (w 0x15ba3d4c7a90d69 0x1a6c34c47cf895e 0x15243e9c6130fa3 0x198a3ebc2c70fab)) (q (w 0x1f6e32c87d98d6e 0x5da3eec5530aed 0x7f435a45e58bca 0x5c23efc57503fb) (w 0x142a3f0c49902a6 0x106c3e247e38676 0x7940b847c58216 0x1ebc16247e58952))) (q (q (w 0x1f9e2fa86ac8f5f 0x15823f4c69b0d59 0x1fae0fa87e78fce 0x15823ddc0970f75) (w 0xf9c0d747ed8792 0x1fc607882c88fdf 0x1b3a3f9c7610d4d 0x842110c6cd0442)) (q (w 0x1ebc10847f5851e 0x1e2435447af851e 0x118a3fbc2c50f13 0x1f9c0fb47f985da) (w 0x1f9e296825b0792 0x19da077c0ef0d91 0x180233bc31d0f16 0x844300c6bb0d36)))) (q (q (q (w 0x1a4c2d147fb8aee 0x13323fec0050bc2 0x1ffe22f84630336 0x175a400c27902fd) (w 0x99c40045d78d36 0x20060f481f684cf 0xeea401c51908a9 0x842402c0bb07b2)) (q (w 0x9f40bf480783d2 0x8f415e426984d2 0x16aa075c0ed01d6 0x22c10240ed8b5a) (w 0x8f614788068117 0x158213ec1050d91 0x12c438b42bd8a9a 0x1fdc2b045ab8e26))) (q (q (w 0x20263cd82c48b5b 0x654285480b83f2 0x65628584cf0a22 0x157a406c7890abd) (w 0x13f42af480f8972 0xb7c13882aa9023 0x12409c10505c2 0x17f22d1c5a50b46)) (q (w 0xcdc26745a58b6a 0x15722dac50d0a22 0x16cc2ed45fd865a 0x18162d986048bb7) (w 0x16cc2fd48158422 0x17ee3fe81768b67 0x8422f0c5e102ed 0x146422947fd8a3e)))))) (q (q (q (q (q (w 0x18be317831c902f 0x5fa40cc25f02fd 0x1592132c27704ca 0x1a1c34242778f12) (w 0x107c05d83ba8d0b 0x65e0cb82048f13 0x1240dc51b0aed 0x17622cec59f0b3a)) (q (w 0xa3410b459f8d0e 0x20760f482148bb3 0x207e04183bd0729 0x1582179c2f308c5) (w 0x208e0fc88218a36 0x16be2d785f30d52 0x2022dec6a30b79 0x208a2f9c08d0172))) (q (q (w 0x17e629686b10bf2 0x1572354c80903ed 0x9642af48098962 0x1e2c32748238972) (w 0x9ac40c478b863a 0x15cc0fe85009033 0x1e4e3c981f8904b 0xc6a413c2e30731)) (q (w 0x1adc32c4829803a 0x101414a85769057 0x20be28f8454905b 0xcdc286483183f6) (w 0x1f7c28048338a22 0xb6c0ec88188fbf 0x117410141d985be 0xab222ec54b0ad2)))) (q (q (q (w 0x78616d82e103c2 0x16fa41ac4d30ae5 0x1ad2059c0b3016a 0x7f428146b59056) (w 0x20de34d86ba9057 0x157c41cc7e90cb9 0x984138817e9077 0x157c3d6866284c3)) (q (w 0x14ac22584b108e2 0x5ec09a820284e3 0x137426f85be8cc7 0x140434d86828f5b) (w 0x1a0e25884710cce 0x9c62a684d304e1 0x1a0e22584d30d05 0xe9a41ec4050eb5))) (q (q (w 0x1d74280483f8a42 0x210e0ed82de9083 0x1122422c51908dd 0xf861f0884786fa) (w 0x15a232ec69b0cb9 0x20dc3334849895e 0xb840f182aa906f 0x1a1c334484b85b6)) (q (w 0x2136258855e8cd3 0xe6232fc6870cbd 0x1fa434c484f877a 0x11d23f4c5610d33) (w 0x15aa428c573073a 0xaa40bf485387ba 0x215e261856890ab 0x144242cc6b90ae9))))) (q (q (q (q (w 0x1242dc49d0706 0x15c05940ed81da 0x2ce07980d101a6 0xb6a068c40d0755) (w 0x1ce242ec2410506 0x1ba42fc48d0916 0x4c4103486180c6 0x21961b2844690c7)) (q (w 0x11c2433c7a90af1 0x65c10348698896 0x21ae2698500832f 0x36a30bc6190c2d) (w 0x112c239401f803e 0x1b0c0e686da90db 0xe5c1768134839b 0x125c18c486f840e))) (q (q (w 0xaac16f48718706 0x1a6c33348738216 0x21d61ee83948ccf 0x98e139826302fd) (w 0x21c2139c6190b85 0x153441645c38612 0x1c6c12a86e48c33 0x1d1412a86ec905b)) (q (w 0x9ac0f182e08ddb 0x21e62c987b090ef 0x1f823dac5290f69 0x28c2ec47e1809a) (w 0x1a0e23d86828bb3 0x12138c47b04e1 0x168400245a98b52 0x162d380048b43)))) (q (q (q (w 0x5da2d3c5dd02ed 0x178c0bb45dd8bbe 0x63e2f4818e82ef 0x8da0d9c5eb0365) (w 0x18ac18e42378c0e 0x178e316831c8bbf 0xc722f4c6310639 0x18d4198431d8c66)) (q (w 0x181e31c83308bd7 0xd42198c6370661 0x19241db43518c76 0xede32583b68c57) (w 0x148a316c68d0a45 0x1a4429146318d1e 0x170635b85c08a47 0x8da0c7c6ab031d))) (q (q (w 0x1aac2f542378d56 0x18ae355862a8bd7 0x6ca316c6ab0c59 0x1a1c1a841b38d0e) (w 0x18c634d863086a3 0xeda303c6570c0d 0x1a8c31143b78cae 0x18ce35186748c47)) (q (w 0x177a2d3c6a30b4d 0x1a942e345df8d46 0x168635285a08b8f 0x178a2eec6a50bb9) (w 0x1a4c2e445e38d4a 0x173e34985ce8b93 0x189a30ec6930c39 0x1a4c32246278d26))))))) (q (q (q (q (q (q (w 0x18de33d866e8c6b 0x5da002c67b0009 0x194430f41778cf6 0x16a632885a88c3f) (w 0x17ba2f4c6510bd1 0x1c03245ef8c1a 0x183608f883080cb 0x116231cc7d50591)) (q (w 0x1f1c0fb463b823e 0xa543eb4645823e 0x7b40f585fa8c93 0x7d40fc811d0c97) (w 0x1274176831a8ca3 0x196c32246578706 0x7da322c52f0f96 0x1ab42d9865d105e))) (q (q (w 0x1224258855f0d66 0x84a337c52d023e 0x213233ac28d0146 0x1814109467b8a56) (w 0x7a4150883d0d82 0x105c19146878146 0x67c2b5468d881e 0x3242ae468f8996)) (q (w 0x9cc3b280e50cf6 0xa8441e86c10d72 0x326258854d080a 0x7e2139c2a10ee5) (w 0x1a460f485490f86 0x18e2349c7d30589 0x1a4c2a44639849e 0xe0c25483188d27)))) (q (q (q (w 0x100c1fe85e88d37 0x1a963ea87548d47 0x1c5a355c12b040d 0x1d0235bc713090e) (w 0x159a3e1c47d090e 0x149c39e468f8d1e 0xdec22047c78a4a 0x14a438547d3882e)) (q (w 0xcec347470b8a4e 0xf743eac5670726 0x32629580c88faf 0x1e4e0f487930ee5) (w 0x14642fb865f08a9 0x14bc244866f03ee 0x15aa417c4b1023e 0x146c417483187d2))) (q (q (w 0x8c101466f8cde 0x1572331c663105f 0x196c3b284550a32 0x66c265484d8a56) (w 0x15a42b58203067e 0x198e331820490f7 0xc723eec3f10fb9 0x21a21b3c36706d6)) (q (w 0x72c164487d8282 0x201620e880490ff 0x2e4040c0ab0101 0x22060f882128173) (w 0x220e24684890e75 0x17a442c21d0405 0x504239433d867a 0x22261818314910f))))) (q (q (q (q (w 0xfa4445c0950729 0x223e1f287a0911b 0x224622584d308dd 0x852449c51b0421) (w 0x13c0384895827e 0x12c430405b80b6 0x218614d857680e3 0x114a3d1c0af0f45)) (q (w 0x153433d48978962 0x226e2a885609133 0x15342b9489d8496 0x6940d38574913f) (w 0xb9407686209143 0x229610e82049147 0x11ca453c51f08e5 0x68c43440318062))) (q (q (w 0x197c34e41a3834e 0xc601780309153 0x114a455c32505c9 0x9bc10148ad8896) (w 0xcbc22c48af843a 0x15542bb48b18656 0x12bc2b348b38512 0x12f40c2855e916b)) (q (w 0x22e614482c4916f 0x4d245dc8170abd 0x540ae48bd898e 0xbd41f783aa917f) (w 0xb1a461c09b1183 0x15542ba48c58522 0xe5c19c83ec918f 0x2326334869c8673)))) (q (q (q (w 0x232e13c84c70ad1 0x12fe2f48671097d 0x22e2338c67d09c1 0x182c15348b9848a) (w 0x23c0cb886e854f 0x185c162460b8efe 0x233630982c490df 0x1e92467c8370af1)) (q (w 0x1d843ba82130a36 0x9b404a88a491a3 0x234e3ba8576914b 0x157446ac83908a5) (w 0x235e29584bb064a 0x11fc43e834b08e5 0xeaa46cc1410896 0xc6246dc09b05ea))) (q (q (w 0x1fdc15e4305860a 0x9542d647f7851e 0x203416245ad8792 0xfdc1f8862e901b) (w 0x16962d285d287e3 0x5fe0f181db02fd 0xc8a0f1c8cb0559 0x1d8410948cb85fe)) (q (w 0xc9422948dd8c1e 0xa341fc88d091bf 0x12e413b82c891c3 0xa3c468427784a6) (w 0x12c1c3831891a3 0x2396047839691c7 0x1402417c82f0409 0x1a1422a886902ae)))))) (q (q (q (q (q (w 0x23a61b2843291cf 0x159a475c4e90329 0x812262c4c507ca 0x80a132c09504ca) (w 0x15a62b4882f117a 0x231245ec35709ed 0xcc17d48c58386 0x23be0a2821491db)) (q (w 0x23c61a3834308dd 0x152a479c2510abd 0x23de25288f58b2a 0x111a47cc36d0865) (w 0x1ae247dc41906ea 0x153441248fd8c5a 0x28c064482589a6 0x23fe1ac830c8193))) (q (q (w 0x1f7e258854d0fbd 0xe62480c58d0acd 0x23542b2490387ba 0x235629782510962) (w 0x1c22482c4af08a5 0x15e2483c705090e 0xab416d490989a6 0x15a443d490b90ee)) (q (w 0x243641c85648ad3 0x225e225852b112d 0x20d40fec1fd09fd 0x6dc130490f89a6) (w 0x41415c82db0af6 0xbb41c949119026 0x24561c185129227 0x115248bc8370ae9)))) (q (q (q (w 0x110a48cc44b08f6 0x104c1ba844105aa 0x24761c184469237 0xe4a48fc7610d29) (w 0x20442ba492185de 0x248e275857a9023 0x249604982ef0731 0x22a62a488a908a5)) (q (w 0x249e08683850885 0x24a620983750885 0x13a4495c4170af5 0x24be12a82bc925b) (w 0x1522498c2ed072d 0x24d632d89338d2e 0x119249bc19b0265 0x16cc330493985da))) (q (q (w 0xce619c83949277 0x1e9246ec8dd0589 0x3c4432493d8a9a 0x24fe09882f290cb) (w 0x132a4a0c109088d 0xc2c1d549438676 0x1d7427f430b815e 0x41c222475d88a6)) (q (w 0x251e1ee8912928b 0x24f24a4c2ed08bd 0x14b40fc494b87e6 0x20c1cb494d83d2) (w 0x7e24a8c1f9129f 0x14542a449538106 0x24c24aac28f0ece 0x10543d149578106))))) (q (q (q (q (w 0x25660f481f8882b 0x15224adc2ed0731 0x1064221495d8d2a 0x25862c887be92bf) (w 0x1e824b1c28f0585 0x94c407496587b6 0x259e1478212901f 0x106c4a0496983d2)) (q (w 0x13360cf84cc9283 0x14424b5c1cb0a05 0x4e40b6496d86ee 0x25c6176831292df) (w 0x25ce17f8377093a 0xb124bac3010631 0xd5418a497781fe 0x118c49b845e92f3))) (q (q (w 0x25ee1c1831a926f 0x159a0d7c3db035d 0x110a4bec3dd0afa 0x87c102497f87de) (w 0x13e02783149303 0x160418f837b11d5 0x13de0db84f691d7 0xc6c1ad80390619)) (q (w 0xed418e49838626 0xa7c2df4985865e 0x6b40a349878532 0x84a4c4c46f08e6) (w 0xdf4191498b8a2e 0x192c0fc498d86ea 0x153412d87ec8c97 0x29444a81268fdb)))) (q (q (q (w 0x17942f085a90b92 0x6ec1b084f4931f 0xd0e1a182fc8377 0x1a4a1b0c0970d55) (w 0xd8227ac25501ea 0x233c2384361843e 0x15341f985728d57 0x264611588f6919f)) (q (w 0x21dc40c82ad1085 0x13a44b648439216 0x242e246854889d3 0x1f3a4b6c33708bd) (w 0x20c41347cf8482 0xd561aa8448904f 0x13e24c9c2950589 0xd5e286851306ae))) (q (q (w 0x244a1f5c27507d5 0x20dc41a4995877a 0xfae2c783ea932f 0x21b23e9c5810fa5) (w 0x11f4434486d88fa 0x224623d88909333 0x22da31dc52f0c75 0x3e446248b78a56)) (q (w 0x1fb629687ec918b 0x16b24cdc57d0fad 0xc9c46b45ad81fe 0x210e2c1884291af) (w 0x25520f1c58303c5 0x14a431c49558902 0x1836297860c8c73 0x9da45dc52b1175)))))))) (q (q (q (q (q (q (q (w 0x11fc43e4277838a 0x1a46294869090fb 0x2676242848b0e6d 0x112c08f852f08ad) (w 0x9ee1f4827a933f 0x8d403a80310bf5 0x56c0fd81f7034a 0x176c2d98807042a)) (q (w 0x26860a081e90c0a 0x26840ad818503ed 0x5040f485db0b66 0x6c42d2815a9343) (w 0x21f40a0847f0346 0xc403a85a88347 0x7ec22b8215002e 0x174c3e5865b0ec2))) (q (q (w 0x112c0f4852f0baa 0x16960a0847f023e 0x16cc4d0800d03f5 0xcb417249a183d2) (w 0x115c22a80111347 0x16940ae89a10cc2 0x11fc29785e50c3e 0x7a40d1844b0282)) (q (w 0xe3c29141a3823e 0x1874172438f8aae 0x155e19685238c5e 0x68c2ab838f1145) (w 0x115c22a832d030e 0x236429789a10cc2 0x11cc0ae802b02b6 0xae225814108fe)))) (q (q (q (w 0x11221c7c12303f5 0x24ec22b4473870a 0x11c22abc52f03f6 0x69c0d285a58ffa) (w 0x18760db88bc834b 0x9e626382790add 0xe0c1ef810f0891 0x193c205456f8b32)) (q (w 0x7c410a440b8bc6 0x200c33d41f1813a 0x1ff648689188c9f 0x18321aac3550889) (w 0xbc05348a38cb6 0xeaa053c2130422 0x152245ec0350072 0x20ac2bc47858f0a))) (q (q (w 0xcb425a85be9057 0x13a196c45708aa 0xfec2b9404f85de 0x10042df490d8aa6) (w 0x14cc38a493b87f6 0x3ec40549a58a6e 0xfe42bb85151036 0x17440a449a7852a)) (q (w 0x27c0d684690b52 0xfe4468823d00ea 0x11f438a409f8ec2 0x150c36944698e26) (w 0x27c4d5c6cf1353 0x15e436e8549075a 0x5541fc85770a2a 0x184c3e8860f002a))))) (q (q (q (q (w 0x3ec14a89a7058a 0x27c2fa81f6813f 0xfe440d85770a2a 0xa5407d88cd052a) (w 0x56440389aa813f 0x1cea0acc549075a 0x1b2c08f81591262 0xa541fc85770a2a)) (q (w 0x1f4430787610106 0x18443e581f70c26 0x206c07d809f058a 0xa541fc85770a2a) (w 0x14dc372409f934e 0x124c31b864682b3 0x18d431745f58762 0x1b3a466c36b0762))) (q (q (w 0x1dc07249ad8a6e 0x16f42dc407780ea 0x26b205bc089016e 0x124c4c440e591c2) (w 0x178427081210232 0x123c0af44938cf2 0x19b42e2848f824e 0x47c24884528b7b)) (q (w 0x69c0d685bd0923 0x124249817509be 0xd9c317832906da 0x186c2db83471156) (w 0xd3c07343678cda 0x10cc1e380c70c5e 0x16a407685d106ce 0x19d41d080a10b46)))) (q (q (q (w 0x14543ee85791036 0x2242bb85550a32 0xfe407d80770b72 0x19041d88015052a) (w 0x124424740ed8a8e 0x5d60ba84df034e 0x48408c85f50061 0x18dc0ba85e109c2)) (q (w 0x190c32386350b8e 0x177c19483250762 0x31c2198347119a 0xa401680e7016e) (w 0x18cc2ce80a1005e 0x146428a80e501da 0x1dc3ec80150a8e 0x1f742e0876101f6))) (q (q (w 0xfe42bb85550af2 0x196c2eb8655052a 0x183c30886130c2a 0x269c14a80fb058a) (w 0x206c07d86a9013e 0xa541fc85770a2a 0xa443786c08053 0x1aaa014c0fb052a)) (q (w 0xb622584d308f6 0x172a03bc59d0b6d 0x51a04fc1270b52 0x15e2050c5e10b9e) (w 0x147c23840b787e6 0x1b72063c7d9042a 0x232443e40e58a62 0x3b608f81fa81cf)))))) (q (q (q (q (q (w 0x760b8801d02d9 0x51e2ef864d0799 0x7dc0fc8015013d 0x15cc1a284fe813f) (w 0x1a1434a877509b2 0x5f413f41758d3a 0x69c270417d82f2 0xe6400d831484ff)) (q (w 0x504403432585de 0xd3e2a687668653 0x1eb21b3c4d30fbd 0xdb62ba875907fe) (w 0xec62a687e90a91 0x57a1e6c4b90b7d 0x6340d144338282 0x7a419481f70532))) (q (q (w 0x174c3ec87610f96 0x47c2ea865b08aa 0x56c247c47f0896 0x124e08884488923) (w 0x18b2270c54d0ab9 0x3d432445bd871a 0x9403e800a8b83 0x1dd440d8210804b)) (q (w 0x84635086950c0a 0x11521d2c3a5042d 0x222a0c4c189031a 0x1e6c161418d87be) (w 0xd9e23d83668b8f 0x50408f852f0921 0x229c3fa449188fe 0x1f6435086050282)))) (q (q (q (w 0x1dc02445cb8d2a 0x1746293854880ef 0x172609285c90bc1 0x152428b85150ff5) (w 0x17561f785d38422 0x172c10886050749 0xe960a0828f0d42 0x16fa2ebc5e70cf9)) (q (w 0x1f6c0d145df89ae 0x964124811f1232 0x68e29684b10cde 0x27a2fac54d0abd) (w 0xca40fc821300ea 0x203c33d814503d2 0x15342968251047a 0x1d9436085b30c0a))) (q (q (w 0x1d6147834f0d72 0x239a309c3bf0f59 0x1ab435787d90cba 0x1d9a30ac44b0d4e) (w 0x1af433d85010582 0x1f6433487650cfe 0x153426984b10cca 0x12d425985be8c5b)) (q (w 0x47c29781f68c67 0xfdc26e85728c6b 0x2a605485f287ef 0x57a2f9c289118d) (w 0x72c16146378352 0x153c1da855c8c87 0x1544124855e8c8f 0x19b60c285be8c9b))))) (q (q (q (q (w 0x1d6233cc54d1069 0xb0a33ec5250f0a 0x1f6e129879b838a 0x13fa2e6c5dd0b99) (w 0x1d9425b855d064e 0x1f7e34e86850d2e 0x136c0a4c5cd0291 0x1fa63e885488b9b)) (q (w 0x201e14982890bc9 0x15e2422c8450ecd 0x146423845cd8b9a 0x229e269883510df) (w 0x16762ce85b90111 0x23260d481b108e1 0x1605380050b75 0x47c22589a102b9))) (q (q (w 0xd341a28502814f 0x16ee25e855e868b 0x7d2466c5510abd 0x7d2470c11f049e) (w 0x16ea473c24d0242 0x55c43445bb84a6 0x125c1c1831282af 0x26860f785e49313)) (q (w 0x23324d3c40f0645 0x4f42df49af848a 0x3445f49b185ee 0x3400a8160917f) (w 0x21862aa88609367 0x1782022c0630089 0x15724dac2870522 0x163c39049b78a36)))) (q (q (q (w 0x50423a49b98b1a 0x27604e88809377 0xb12264c4c90265 0x1b3a067c0cf0196) (w 0x42c3644881843a 0x2b410d49bd8daa 0x26fe0e58504815b 0x102a4e0c28b0bc9)) (q (w 0x102e4c385bf052e 0x11524c3c26b0559 0x9442b249c38896 0x115e2258456938b) (w 0x11624e3c4a91229 0x42c37a44598962 0x18ae2a7862a9393 0x272e1c184a90a21))) (q (q (w 0x272a4e4c9c90e21 0x27360f284a91306 0x2152056c1510159 0x136c2ba4151855e) (w 0x15d413f82c290ab 0x273e45082c284ff 0x5b24e8c4db0a01 0x13e200ec01d026e)) (q (w 0xa642f049d386ee 0x1e063c0867a93ab 0x152a4ebc4190645 0x20224ecc4a70b26) (w 0x22844e84817902e 0x276e2c3854a93a3 0x25ba0c1c1830a01 0x231a4b7c1bd022e))))))) (q (q (q (q (q (q (w 0x23f62aa81ef11fa 0x118c23082eb0999 0x4b425588790406 0x135c0a1847085d7) (w 0xf3625b83cc88c3 0x20aa266c5890f29 0xd1c28049dd86ca 0x18144c543478a0a)) (q (w 0x25161f189449317 0xc324e7c293139d 0xd4e18b831b06a6 0x252a4efc91710d1) (w 0x140a4a5c2bd0eee 0x73c163450386e2 0xa144e041018202 0x270614a8908850b))) (q (q (w 0xaa4f0c2690ad5 0x198432c85db0fb2 0x7a4225811f08aa 0x8ac13785688cb3) (w 0x1f3c30645698b16 0x139423b460d83ea 0x278e27285108f9f 0x132622f84c908c5)) (q (w 0x1b5a42fc85f120d 0x1dd445349078916 0x16405949e58fb2 0x11c18a40b381a6) (w 0x88c0a6801c81a7 0x1ce42408736803b 0x88e18087ce829b 0x15aa3e7c37713c5)))) (q (q (q (w 0x11fc4e149e387b2 0x1ea63d4881a9387 0x279e14787af058a 0x1eb21ecc3d90ad9) (w 0x15de2bb85730512 0x24624f4c7750f49 0x106422048419082 0xd424f6c37513d7)) (q (w 0x14cc36c406180c2 0xca4300890886a3 0xcde19b868e93df 0x159a086c10d00dd) (w 0x13542ef4337866e 0x27c608c81f68bbf 0x7e23d4c7a91015 0x171e0f4828f0b8e))) (q (q (w 0x88a010c0210679 0x11fc4cf4223892e 0x138629284e0867b 0x256248ec5931239) (w 0x149448549598a52 0xe3e297838e9217 0x10ca435c48110d5 0x11ec3164433890a)) (q (w 0x208e29688228c5b 0x23ca22cc52b08b1 0x14b44e248f38a5a 0x20262958808933f) (w 0x692175c4cd05d5 0x11fc32c41a58286 0x196614c88fc899b 0xaa420c47b1081))))) (q (q (q (q (w 0x120c30a402b823e 0x67c3d884ca8c2b 0xcec2a5845b0ad6 0x16241ee85670726) (w 0xbae11682ea8677 0x133222dc52f091d 0xf44220448f8a5e 0x147c40a44cd8822)) (q (w 0x134c48486ab0d82 0xddc27685108d57 0x23f611386ce902b 0x27024e2c5310dc1) (w 0xf843b649f3880a 0xf8c083894506aa 0x1db64c1850a86ab 0x1dce3b9860113e5))) (q (q (w 0xae3ec859f0055 0x56a2cfc28f0ee5 0x175c27147738906 0x175e3d482c489c7) (w 0x34a3d4c0ff0d8d 0x11f4383494585ea 0x1b62382c99d0e0a 0x1b2a383c6cb090a)) (q (w 0x12143844907920e 0x104422247098902 0xdd44af499d87a2 0x1cfc23e874692bf) (w 0x1b5c23e86d893e7 0x99e133856a93eb 0x18320a6c7c30299 0x183608f87cb0cb6)))) (q (q (q (w 0x239c0fa81230c95 0x1f2c451464b8a5e 0x132401189028f87 0x132624a82ed0ff2) (w 0x14423e4c08d0f91 0x20c436348a389ce 0x239e24a87f89063 0x14a42a484c9120d)) (q (w 0x150436749038d9a 0x5de0bb82a6920f 0xa9e12382570bc9 0x1b520f5c1eb03f1) (w 0x14dc36e49f7875a 0x27ee046800a93f3 0x3b23c9c7c10f25 0x11cc36140ed8a5e))) (q (q (w 0x93c2eb80f101fa 0x1b241cf83550d8e 0x14a40f4867512d2 0xa3c1d686d507ba) (w 0x1f2c3e0895886ab 0x1b541ee83550bfe 0x7142e34355875a 0x22cc2e64473849a)) (q (w 0x45c47387cc8b9b 0x1f442ebc7b50a92 0x14a436086bb0b66 0x2941cf85cc9167) (w 0xe7e1478969047a 0x1d843e586950bad 0x11cc459839f0bfe 0x5541aa858d0db6)))))) (q (q (q (q (q (w 0x1b5429c86e108ce 0x3b21aac529075a 0x240c36b86a10b66 0x1b541aa86cb0992) (w 0x1b740f486d1075a 0xc8a1aac6cd120e 0x26f447d899d07c2 0x1644212839f8d92)) (q (w 0xf84150879287c3 0x16441ee85390dc2 0x1b3436e8529120e 0xd5636e89f706aa) (w 0x11ce120824f1061 0x27821aac53306a9 0xbc419144c987d2 0x47c08c898e85e3))) (q (q (w 0xf94191411983d2 0x21d436a43e587aa 0xd5404186dd075a 0xf1c2df43558a66) (w 0x12bc1b289be8b9b 0x1aa2b3c5670892 0x29444a45d780c6 0x183441386448bff)) (q (w 0x191441381f48c1b 0x19c62f386708c8b 0xa9c04280870b51 0xe3e043838e854f) (w 0x49a3c9c3d50725 0x93c37240138026 0x28c36446e58e1a 0x16cc45f80ec9063)))) (q (q (q (w 0x123c4e186610bb6 0x7a4297847f023e 0x4842fd40ed8282 0x8ac22e8568891f) (w 0xb8c31d456984de 0x1f041ee860c8bf7 0x1e32306c69707ba 0xf743e9463b881e)) (q (w 0x8744178134912b 0x2582417c26f115e 0x18ec19148af87ba 0xf7437084c5112a) (w 0x1b8429e86ce8c77 0x98e131856a912b 0x1512459c2b71255 0xe6c10689cb09ce))) (q (q (w 0x15c41ee826303ca 0x794254801c8a8b 0x1514367401d82f2 0x761ee8263003a) (w 0x1b84262c4c5134d 0x44a2a2c3dd0f1a 0x75c0f3856b04d2 0x1e344f6835f1396)) (q (w 0x22ca134c3dd0f66 0xdd422044f189e2 0x22fe03d80989167 0x1e521bec37d0881) (w 0xdec4f548fb845e 0x176c0a080a69207 0x1f3e24b87ce814f 0x21aa495c14113c9))))) (q (q (q (q (w 0x22d634e8685116a 0x256626a82f70569 0x16724b0c4d31219 0xde44ba4969802a) (w 0x14741d1846e92eb 0x14761aa86d88747 0x263e36c84810db5 0x228e13381d71145)) (q (w 0x1b2c36b860d0d99 0x18364dc870b0a92 0x27da385c3a50a91 0x1b424cec3ad0c1a) (w 0x1c144ce88af915e 0x279c31d499d93ee 0x1b2c36c81410b1a 0x3c42b582410d9e))) (q (q (w 0xf743c683ef0f66 0x26764fb858d133a 0x130c4fb83dd1201 0x1c143064901933a) (w 0x1db2306c9f7075a 0x1db626182ed093a 0x183413c882f0da1 0xe0c3b683dd1202)) (q (w 0x9e61cd89f70b1a 0xc8a306c7c11325 0x1b2448184cd899a 0x1a8430b860d0f83) (w 0x225436b85270a92 0x223c306c58d07ba 0x3c43b6870504f2 0xf742c683830f66)))) (q (q (q (w 0xe6c480820d13ee 0x159c12087f084f3 0x1b222b3c1cb0f56 0xa0c07a857b0836) (w 0x140416182c909a2 0x25f43d584af0482 0x9ec1ee86c70dc2 0x1a7434286a10c2e)) (q (w 0x17cc4d8427b8396 0x1eae45a86e08edb 0x1f5e3eb85910da1 0x185c34285670f55) (w 0x149c2a486a10d3a 0x1b5c1ee86db0396 0x1b2c4fb87d70e12 0x12cc3b6456784f2))) (q (q (w 0x2244434890d096a 0x1a1437084d310d6 0x1a5434e87d90eea 0x9e438485270a92) (w 0x1b2c0e589f70afa 0x1f5c2b386db0dae 0xc4a13cc27913ee 0x27da2b3c31b0072)) (q (w 0x1b6413c8709928e 0x284090832c84f3 0x242443082f90352 0x9cc4488869121a) (w 0x112c29384d3080a 0x1a5c32d86a10c0a 0x9ce34a87750fb2 0x2054262801d0dc1))))))))) (q (q (q (q (q (q (q (q (w 0x794254878d0f7e 0x151c4dc86d104c6 0x27dc1ee8279075a 0x9cc3ec8958803b) (w 0x149c0aa85490d2a 0x1b841f086db0dae 0x1efc36642739336 0x1b442c8827307c3)) (q (w 0x27dc1ee801d029a 0x9a42a2401d84f2 0x27b426642698b1a 0x1a3a139c88f0706) (w 0x1b242be841b06fa 0xf74147828d0dc2 0x13364c586c0898b 0x151620280a311a1))) (q (q (w 0xe76448839d1211 0x223c1c185450f81 0xf7415f858d04d2 0xe744cd86e08d1f) (w 0x1dd434786db098a 0x149c2a486950fb2 0x27dc00e82790dae 0x16341ee8272898b)) (q (w 0x79c264811284e7 0x15e426889cb03ae 0x1e341f787b3057e 0x1e1414a858d07ba) (w 0x1b5c29382730d92 0x7415f827904d2 0x14f437041e793ee 0x1a3e262889484d3)))) (q (q (q (w 0x28431981c510d5 0x2564434890d05f2 0x1f643ba86851122 0xa2426986950d3a) (w 0x1b6c0aa85490526 0x1dd41ce41c58a4e 0x7144ae839d8fb2 0x1a3c36b86db0a4e)) (q (w 0x7413c84c503ce 0xdfc191401d93ea 0x1c2400e41c586ee 0xaa411f401d8db2) (w 0x8fe1aa801c83cf 0x9e64fb858d0c75 0x1b6c370857d04f5 0x64c010427b8d96))) (q (q (w 0x1ae037806b062a 0x1be4fb88af047d 0x9e42a485450d29 0x9cc30685270d92) (w 0x223c1c1806f0dae 0x16341ee87b301e2 0x12c035419393ee 0x3f4361838500c6)) (q (w 0x241a031c6c701e2 0x1b2403182c7051e 0x2c36383090b82 0x21d40478097012a) (w 0x1524350827b0c2e 0x1b5c36d85270396 0x8fc00e81930d96 0x228a031c06f13ee))))) (q (q (q (q (w 0x1ae24c858d0706 0x13dc3f0820102dd 0xc6423b83751336 0x1ac1848153009a) (w 0x21d404780970016 0x18c035c49907ba 0x18e4fb801d047e 0x6d423b83090f75)) (q (w 0x99c27388750a22 0xf7442f858d0706 0x18c11f806b08f2 0x76384801d13ee) (w 0x18e12780ff0d51 0x1522035c09710c5 0x89447a406f8d32 0x64e25788f2812f))) (q (q (w 0x168c31783c30b39 0x15d427e88f2836b 0x17c42d987750d66 0x14b40f481f90b8e) (w 0xf3c221423f8a9a 0x122428042678822 0x50c4ef42738962 0x97c0bf4279853e)) (q (w 0x97e43b884b10e6 0x1fc11d80d7017d 0x244c19b407f81d2 0xf4422083d10706) (w 0x1b72074c40d01af 0x26a429b827b803a 0xf4620988b28553 0xf42262c65b1159)))) (q (q (q (w 0x1644074832307ba 0x145c4db40e9911e 0x158c28a856489cf 0x13f61eb878889ef) (w 0x27e25c84b1013d 0x196c333815708a9 0x134c41286b90d76 0x12c4295844b0cf2)) (q (w 0x145e12c89f082af 0x1fa21dfc3bf0639 0x24d445d45458a4e 0x15162a286ad0a4e) (w 0x13062f386730981 0xf322b1c8d30c1d 0xb6a2a8c5510a9e 0x11922c6c10f04c2))) (q (q (w 0x7e408b851b0326 0x24da0c9c25103ea 0x189c2f041f58936 0xb0a24dc2fb08cb) (w 0x1e142ba459d84a2 0x10222e0c5250a9a 0xef427b44098f16 0x114617184510732)) (q (w 0x16fa204c4dd0811 0xf6c42345c78692 0xf6c2cc87b28c1b 0x55e23f81568c5f) (w 0x11ba31dc299118d 0x17da339c47111da 0xae0f485f10056 0x1402347c59711f5)))))) (q (q (q (q (q (w 0x11ec269854d0f02 0xf3c22246998962 0x151625885448e13 0x1534147881112c5) (w 0xf3c489476d8a4a 0x1e2626985c08f03 0x127c3ff478b8902 0x1efe241892a8f57)) (q (w 0x181433486c1114d 0xef41c947c18c06 0x1f8604d83aa8faf 0x16fa3f4c083109d) (w 0xf0c125825d13a2 0xadc14047f18796 0x1ffa11cc23902f2 0xade189828192da))) (q (q (w 0xd161a284d9113d 0xe262cc83890925 0x13840ba87f10cf5 0x1a5c3b284b10a9a) (w 0x1a7434286950eea 0x136602585d68927 0x1f2c3b288210c69 0x18d628c85608baf)) (q (w 0x9741e183cb0b7d 0x66c1ab47f18496 0x20720c8c1790322 0x72c3b948118282) (w 0x14b412886a88ee7 0x16760e5859c8d53 0x1abc0fb851b0cf5 0x2464330865f0b66)))) (q (q (q (w 0xc8a330c52d0962 0xe5240ec3e707ae 0x12e427b4821879e 0xf7c4ad44b984ba) (w 0x860cc8020904b 0x20be12a80fd0591 0x64a31ac3bd0c69 0x1a8434b85b30eca)) (q (w 0x211e02183188327 0x110a425c3d70729 0x23c1ca484f87be 0x24f41a6857490bf) (w 0x2140178775036a 0x23741e5860f002a 0x1fdc16286a91016 0xa3c2a681e90f5e))) (q (q (w 0xfb200ac2550a5a 0x25c20dac31f0642 0xf3c191431f893e 0x1a6442e83668f5f) (w 0x157c3bb834e8d33 0xb8416f82410506 0x14ac2588699037a 0xbb43d546998a9a)) (q (w 0x245c43e47ab92ca 0x217608b88408fef 0x15343ad87771011 0x218e35a834e8eb7) (w 0xb2435c62d1121 0x154c41a402d851e 0x189431385e307e2 0x50444987f687e3))))) (q (q (q (q (w 0x154e43e866b0c0a 0x120c14781410d55 0x1fde2c387b08d57 0x262429c58910a5) (w 0x199c2d24007800e 0x76c27c45a58c0a 0x11ec45641db8a16 0x76e0ed851290e7)) (q (w 0x15d436085a50d75 0xfc61f886728b4b 0x1eba43bc7d90eea 0x1bc27047af92ca) (w 0x194e1fc865289c3 0x15d243ec2a10b81 0x1dd44224893851e 0xec2422c4d30fb2))) (q (q (w 0x1e1448443b18a4a 0xc601888ee912b 0x224a451c2f508dd 0xe144a0476b8ed6) (w 0x17e0ce805e914f 0x1a4a0cec4050eb5 0x163c13148af851e 0x22d6150867c84c7)) (q (w 0x13fa262c4c50d01 0x24c4fd47b78f6e 0x234e0d685e491a3 0xeea003c009000d) (w 0x202012c393004a 0x14942fa4081817a 0x196c3b288ba817b 0x11ec26285008beb)))) (q (q (q (w 0xc404f44c589a6 0x1f642b085650a32 0x21430285b30eca 0x1a4435086970d2a) (w 0x7a429284810a92 0xe0426c409f84b6 0x136600882e48703 0xa1e14882870b4d)) (q (w 0x2a179c2f30015 0x2212098c2f30262 0x4be0a88819025e 0x20ba0a8c2f108bd) (w 0xdfc18d42f18392 0x247c10b42f385d2 0x159629282a10a92 0x157c13f832f0ced))) (q (q (w 0xed42a685250762 0x1a8430b854d0ac2 0x1a543ba86970eca 0x19f41a685250a92) (w 0x61c2af427f8b82 0x1fea0c3c2530586 0x13c233bc1e90542 0xf6c1be44f18b0a)) (q (w 0x1936296864c86fb 0x215a097c2af025d 0x14b428b42af8b1e 0x97e2cc825e8a2f) (w 0x175a3fdc9c50db9 0x11fc05345d78a56 0x124e2438492814f 0x1cf2059c0f30165))))))) (q (q (q (q (q (q (w 0x652079c74508fa 0xdec1b147e38fc6 0x2f40c5880086f7 0x1a842d9852504b2) (w 0x20220c5c6970eca 0x1741c048578a9a 0x44006855680bb 0x116c400815d0056)) (q (w 0x47c22581e90282 0x460468394801b 0x1c74386886b0e25 0x6c423a402b8e36) (w 0x1044384415d8352 0x133c0bc84f88353 0x5a40ca89c706be 0xe0c299869b063e))) (q (q (w 0x1daa0d8c4a712ca 0x19ac33486050d7a 0x6f40b6431f851e 0x18cc1968501022e) (w 0xcb6269855282db 0xe060a084d30b49 0x1d7a22dc3df1249 0x1a8434a86050fb2)) (q (w 0x2ec1e983ba8aa7 0xf4e15087008177 0x22a22abc3030631 0x1c26293847d0896) (w 0x81c12081170ff9 0x2f23afc4b1040a 0x1d9432d84bd0312 0x1ff62c0878c8313)))) (q (q (q (w 0x22162f2861f1155 0x135e26b813d08e1 0x25da454c65511d1 0x42c3d948ab851e) (w 0x24ec2bb48bb8b32 0x172c46d821691d3 0x18141478141090a 0x41c42745cb8d42)) (q (w 0x15343f3484f8836 0x206640c86cc8fcf 0x27321a4c34908dd 0x15c0c7446f8706) (w 0x63e13786cc80af 0x8da137c32b0bf9 0x8de2aa81ef0532 0x221a2fec6950ba1))) (q (q (w 0x248400548db906e 0x126e24d888691db 0x221e36689910db5 0x1df2477c5370e2d) (w 0x165447d40938126 0x1fe401181f491eb 0x7d625282ed1262 0x143428981b913a5)) (q (w 0x90416e81b98596 0x124400684af037a 0x1b64370847f01da 0x1b2c2ca85330a62) (w 0x25c36788f711ea 0x1b5a04bc52f094a 0x23d444381f303ea 0x1b6c44380970db6))))) (q (q (q (q (w 0x24ec33b827c812f 0x96c12481a10d8e 0x12f425d800d06ae 0x1b5c076847f095e) (w 0x14cc36c814103ea 0x7cc2ca852d0a9a 0x27142b886cb094a 0x23dc16982250d9e)) (q (w 0x3b2006c09711ea 0x147415786d71092 0x7cc2ca800d0dbe 0x89436782cf0d96) (w 0x3604b88f511ee 0x3600685350da5 0x1b6c00689910d99 0xbb44b287fe801b))) (q (q (w 0x2ee20880ba812f 0x2a05cc08d0171 0x24e3d180b90126 0x137c0a181a50365) (w 0xe6205cc29f0356 0x3b61de855b0bf6 0x1b320d0c3030625 0x87436641a586c2)) (q (w 0x6ce0f685bc8357 0x10e02180370629 0x2f2020c0410629 0xcfc267406f80de) (w 0xbfc2098362817b 0x7d612d86c683db 0x896294825b00dd 0x112213ec3011311)))) (q (q (q (w 0x86a165c4470772 0x1c1201bc037006a 0x1b5a167c19509ca 0x16fc28584bd093a) (w 0x227c1e583c309a2 0x1a543b287750ac2 0x12bc151829b0d2e 0x1494037867d0a92)) (q (w 0x150438342d38a9a 0x3040f3817e867f 0x1b3410e860b05b2 0xb4c141824104b6) (w 0x1b1c202833f0cfa 0x109408589bd0dbe 0x15bc1c185990552 0x7d436640c18682))) (q (q (w 0x158412082db043a 0x152414186970eca 0x5fe2a685250cfa 0x79e23c8971059d) (w 0xd640f3817f0dbd 0x1ecc22383bd07de 0x166415486e10182 0x1b5a060c56f0706)) (q (w 0x1b6417182ed0e12 0x271c3e78983095e 0x3040f284a91396 0x14f41c185990646) (w 0x76c0bc84ce8183 0xaa40ca854109f2 0xc8429e83830b32 0x164303417f8f02)))))) (q (q (q (q (q (w 0xf2c13784bb11ae 0x6243ba889f0f5a 0x1a5c34a869f0eca 0x19f422585490536) (w 0x1b5c36186d90a9a 0x1b2436f86e10d8e 0xfbc0bf8479092e 0x1e3445d83890f8e)) (q (w 0x3041d983cf0f02 0x15bc2cc82a90a7a 0x5fe26885c08183 0x1b4a0edc3bd09c1) (w 0x25942a186db0182 0x79e45286cc8183 0x87614d82a30b7d 0xa6e36a83ad1351))) (q (q (w 0x6c00542a38182 0xb4e00e872c859f 0xa9219fc3c50c25 0xc8a152c5dd0c12) (w 0x146c4794357883a 0x1f0c04180ec86c3 0x3b608f865b109a 0xe2649280110015)) (q (w 0x7e2224c2530bcd 0xba4191436186c2 0x47c3e586448923 0x125c1de85d6892f) (w 0x196c3b2864e892f 0x9ca286c4b10a56 0x67c26742738396 0x196c3b28816833f)))) (q (q (q (w 0x2532289c4b10a56 0x20e442b455b84a2 0xa3c14584e28b2b 0x7844c381d88517) (w 0x17d4228850c83b3 0x23ca0f0c7650962 0x16fa228c52b1006 0x1fc442b45bd8786)) (q (w 0x1b322ebc54d0cf6 0x1acc2284095812a 0x7dc2fb85b30cbe 0x175a228c2510a5a) (w 0x134c23d895904f2 0x8b436645f58a9a 0x1d944ca85608bef 0x14b42a688350d72))) (q (q (w 0x1c5438b86e50e3a 0x14cc17585370d9a 0x95444c45fb8d1e 0x181e29b870d0e26) (w 0x181c304c5370e39 0x1b8433c89a48c0f 0x1a3c30386a70eea 0x14c41f786df0bf6)) (q (w 0x1ddc44c45fb91de 0x562305c6790c0f 0x1d436c41598bf6 0x1c8a2fdc6cd0a66) (w 0x1ae43b288990f56 0x1c94373867904b6 0x1a3c29986cd0bf6 0x23c42eb45fb8dbe))))) (q (q (q (q (w 0x9e448787650cce 0x112c25886b90d76 0x1c8c269867908f6 0x175e2a687250dce) (w 0x1b5c36385f50da5 0x1aec33386b90eca 0x1cda2fac54d0f4a 0x1d942fa86ed1132)) (q (w 0x14d42eb87a50d72 0x14cc2a685fb05d6 0x56436f868f07de 0x7e20acc5310dc2) (w 0x7a400a82bd0196 0x1b6a2ebc2550a5a 0x1eac389415982b2 0x1ae43b288990a6e))) (q (q (w 0x1c522fac6df0db6 0x14cc2fa88350a6e 0x1b7c2a686db07de 0xaa2fac5310c12) (w 0x269421c831905ea 0x1e9c175804d0a6e 0x2c15f85310956 0x56412087570116)) (q (w 0x17d412886cd045a 0x1c32015c6db0dbe 0xae015868f0a6e 0x21cc32681231109) (w 0x12c448c8279121e 0x208c296865b09a6 0x19e435c87650a9a 0xbae34786d08117)))) (q (q (q (w 0xd9a045c47b0115 0x12c4016891912de 0x1ae432d828f0a56 0x10d444544398cf2) (w 0x24f221ac6cd0f4e 0x209c43945f58c0e 0x1ab42d9865d03f2 0xe1408645fb8d66)) (q (w 0x73c0b786c5007a 0x177a086c04d037a 0x18262808505064e 0x1a042d9895303c1) (w 0x153c08686090d12 0x17ec47984f7135e 0x45c09083df0712 0x17d43a3847b0cc2))) (q (q (w 0x14b425585330962 0x1cfa086c25103d2 0xbac21a810d0f56 0xfbc36f86db0056) (w 0x20922fac1590a62 0xa3c11f87370106 0x94408685f500ea 0x14c429982eb086a)) (q (w 0x1b6c0ac86df07de 0x244c3ea402b8056 0x5662c483dd021b 0x106427c402b8056) (w 0x14c0b481131396 0x1c0be88ff0d36 0xe542b587b301b2 0x21e4299853507ba)))))))) (q (q (q (q (q (q (q (w 0x245206cc5930f4e 0x5f60db8179099e 0x14443f1816912f5 0x5f427c41698706) (w 0x2594026865702d2 0x14d40d888ff06b2 0x14c4299887901b2 0x13ec0068593094e)) (q (w 0x19640b6402b8056 0x112c21c83a307f6 0x9e443481390a56 0x196c316847b12b2) (w 0x224c35e86850d72 0x1b34116854d09a6 0x14d436786d300ea 0x1b6436b85370956))) (q (q (w 0x13ec2ac87ab0a66 0xdf4459832281b3 0x1b7c2c483dd01ae 0x1a3c368802b01b2) (w 0x1b7c00a86c681af 0x110436683dd07be 0xe0c3d380f111fa 0x1b6c2c9891d13b2)) (q (w 0x1a3c01580d70da2 0x112c23d88d48057 0x14c401586e081af 0x7a4147880a8057) (w 0xc8c4c6855681b3 0x14ac225875c82d3 0x1c4c2d5847b09a6 0x21da0b6c7170e2a)))) (q (q (q (w 0x20243c186a706d6 0x112c26984b108f6 0x1edc1f8417d8a9a 0xfdc0be83c50852) (w 0x153423d844b0cf2 0x21ca0bec4d30962 0xd9432d831b05c6 0x11ec33c890f0d72)) (q (w 0x1dca0d8c4b10a9a 0xfa4492422d8282 0xf540128394847f 0x9b613686cc85d7) (w 0x225a115c22b0d99 0x1ddc42b437d88f6 0x1c120bec52b02fa 0x1b321f8c9730a7e))) (q (q (w 0x2ac1d544198f3e 0x12d40c184548853 0x18143ba876a8307 0x10d614786a10d2a) (w 0x1b320c6c18d0d99 0x14b42d744398ebe 0x19e43bb87ec896b 0x4a609486cc899f)) (q (w 0x1b32101c2030d99 0x8143664207840e 0x9ae13586cc840b 0x1b32104c2090d99) (w 0x7cc04c420b8416 0x24604886cc8133 0x1b32047c08f0d99 0x80436641ff83fe))))) (q (q (q (q (w 0x8a611486cc8403 0x1b32095c12b0d99 0x87c36644f98ef2 0x4b609686cc843f) (w 0x4ca118c1f30461 0x7cc09b413383e6 0x155e3c786cc826f 0x1b3222ec45d0d99)) (q (w 0x22343664197832e 0x17d633186cc8b5f 0x1b322fdc87b0d99 0x99436646098efe) (w 0x184e3dd86cc84cb 0x1b32316c8430d99 0x222c36641e383c6 0x19364c086cc8c8b))) (q (q (w 0x1b32327c8810d99 0x15a43664659927e 0x14760f9851c8ad3 0xd5212fc25f0d99) (w 0x7cc45f435583e6 0x198e42f86cc8cc3 0x1b3233bc8e50d99 0x4bc36646898f72)) (q (w 0x4c609886cc825f 0x1b32003c1f3000d 0x764366406b80d6 0x7ce08b820883b3) (w 0x19ca347c5390e61 0x87235ec44b09a6 0xd1210ec40707fe 0x1a7434286950eea)))) (q (q (q (w 0x8d4450866c868b 0x1bc0ba85010c8e 0x1a7434286970eca 0x1a543ba889f0b82) (w 0x153429285490fbe 0x1b6c3e6854482eb 0xef400842358dae 0x14ac11284e10d8e)) (q (w 0x1b7c49886d70962 0x24c43e686db10ea 0x76c33140118dc2 0x12c429587cd0022) (w 0x1b8449886d70db6 0x1572008c8750dbe 0xef436584d30c2a 0x14cc1ca802b0db2))) (q (q (w 0x1b842a680110dba 0x1b5c36d84b10a56 0x4643a86df1262 0x13e025804f0015) (w 0xc4c18d80390261 0x91422440398cee 0x1f2c3b283608263 0x113c35441db8a5a)) (q (w 0x14ac14781e9101a 0x11f439282510a9a 0x1bac0468820844b 0x3cc1128723002a) (w 0xbac4f9859901e2 0x198c3fe878d0886 0x232c00583cf081a 0xc6423482e9060e)))))) (q (q (q (q (q (w 0x11e432b830512f6 0x244c36b40f38706 0xbae4b28322844b 0x215422984070c65) (w 0x146c28f81ef1036 0x181432d87750426 0x174435086970d2a 0x1cdc293814d0e82)) (q (w 0x2642fa43058542 0x3543b4807f0466 0x1a6c3c684430b32 0xeac04d83050706) (w 0x105445e83070df6 0x1d1c171802500fa 0x24841c983950776 0x1c5429a87430a76))) (q (q (w 0x244c1d9853f081a 0x3a43a2407f8a86 0x174421a85c10e4a 0x7b4150847909a2) (w 0x22f401d86fb0632 0xe5403d800b082a 0x26c19287370e2a 0x14fc17f87430e8e)) (q (w 0x14ec3bd83750826 0x3562a189130a6a 0x259406a807f0645 0x1dec012832280ff) (w 0x964b289210cc2 0x1054309841507de 0x17c010820281ab 0xec119850900da)))) (q (q (q (w 0x22f41d5869b11c6 0x862cc8383060e 0x110c2cc81130016 0x150c1c185350f1a) (w 0x182406a83ef12ca 0xeba02fc6630726 0xc7c35e86230c82 0xdf2036c4d308f6)) (q (w 0x1c9c074874f10c6 0x1bfc20382a100da 0x1cec38c87490ea2 0xeac04d839b084a) (w 0x1b61f7800b060e 0x178c3ec86250d79 0x1c242a484b30d2a 0xc7e20383ff060b))) (q (q (w 0x1d4c192c4b10e11 0xc7c192870086c3 0x134c43e432586c2 0xc9439f86f90e7a) (w 0xe6c07486db0f8e 0x2552192c467029a 0xa8421a8549099a 0x1be4391873909a6)) (q (w 0xdd6233814d0e7e 0x101c1ff83050db5 0x10d21d7c6e10a4e 0x1c0c37b86fd09a6) (w 0xc941ba85d1075e 0xc1c1d5809b0736 0x119c0a683ef0016 0xffc2938304864b))))) (q (q (q (q (w 0x1c4c38b86f5080e 0x1b40a683250e3a 0xb8c02f85350a76 0xe6c30483930cc6) (w 0x1fc23385431226 0x1c012405f81aa 0xc8a02fc3ef00be 0x1b6183877b01a2)) (q (w 0x110c2cc80210225 0x25942a183830f1a 0x44a010c3931242 0x166c2208445070a) (w 0xd840d886de81a3 0x1be445a873c81ab 0x3563e380d50e7e 0x35438e816d0e35))) (q (q (w 0x35636d8467029a 0x1d443a7852b0361 0xd9418880d50e76 0x19e206ac6db05c6) (w 0x1cec3a784590d6a 0x15e41e9871a82db 0x5b43e387850cf2 0x45c37084d302db)) (q (w 0xc6416a84790406 0x1b6c06a84410886 0x8ec4a1856d01a2 0x2fe17180bf02f6) (w 0x80c08b816d0dc1 0x3a436d891b05a2 0x5e40db80650226 0x7b423c84d109e6)))) (q (q (q (w 0x26340b483d11252 0x8405f83bb0646 0x1b41d480350076 0x264171800b060e) (w 0x14d429d89210726 0x1fc23385431226 0x92010c05f12ca 0x1ec3bd8323081a)) (q (w 0x264b280090cc6 0x24010841511d9 0x1dc43b085fc8013 0x1b3c36486e10542) (w 0x119c36e89f50dae 0x10544b2806d0136 0x240c685350a76 0x2c489854300fe))) (q (q (w 0xe54004808d124a 0x1dc43f985608013 0x1b84150825b0a9a 0x1b7c29486c90d8e) (w 0xdb2010c6dd0d9e 0x1b72012c1ef0a9a 0x7944e3405f8a6a 0xec436f40658b32)) (q (w 0x1a94395406d93ea 0x1b44f987030de2 0x13e4120819f00ca 0x8402f87c70d36) (w 0x14ec29f809b0156 0xef41ef88cb0a6a 0xc8c3bd807b1262 0xf741ed8543079e))))))) (q (q (q (q (q (q (w 0x159436440218012 0x1b2c36f81410dc2 0x26c055802107e2 0xc8c3bd805f0a76) (w 0x241ee83db079e 0x14fc36c85430d9e 0x12c40a684e08043 0x1d1c39b87410a56)) (q (w 0x1d32032c7450e86 0xdf203fc73f06c2 0x1c4c38b871b0b2a 0x8400840998e3a) (w 0xc8c29d877b00f6 0x4600483db079e 0x1af431d818308c9 0x1f643ba865d0d0a))) (q (q (w 0x9e435386ad0d5e 0x112c23d88570a56 0x152010c54d09a6 0x128c45e801b009e) (w 0xbb449882b7062a 0x1d443a780210e76 0xd041cd87190e92 0x22f416740218a76)) (q (w 0xbb4498804f862a 0x13e1c8804e8157 0x2fe39e887d0df1 0x34638484b10db5) (w 0x1d2c150831f1129 0x1f1c05f80d10e02 0x840a6809900fe 0xb8c055853b0736)))) (q (q (q (w 0x7b42688065072e 0xbbc00584150076 0x150c055804f072e 0x14ec3bd84130a7e) (w 0xc8c4c688cb0a6a 0xf6c1e783dd077a 0x5fa010c0110012 0x1bec07981ed0542)) (q (w 0x2c20a80350076 0x1c54027839705de 0xf743a287430e8e 0x14d41c180110012) (w 0x14fc3bd853b0042 0x1962a182ff0826 0xa842a480e70de5 0x1b8436f87c70b82))) (q (q (w 0x11e436e86d70d9e 0x2c401a869b0632 0xe0c008800907ba 0x844b9853b0a6a) (w 0x1942a182ff0ef6 0x13c3be800a806b 0xd420a804f85fe 0x841c180110012)) (q (w 0xec02740358826 0x2401a84d106f6 0x104c3bd83830022 0x243d7802105fe) (w 0x19f41e184088013 0xec2008c3b10b82 0x4612a80110796 0x15343ac81871275))))) (q (q (q (q (w 0x227400c85c88043 0x12c43b2884d0a26 0xee00e86de806b 0x13e0f4824f11b9) (w 0xe5c011819b0265 0xcb2011c46308be 0x3dc3294065851e 0x12740e2831a80ff)) (q (w 0x2ae303834e8133 0x180c2d2866910dd 0xa3c11e84d30163 0x50414785a4817f) (w 0x504058832881a3 0x356085825e8163 0x2222073c3c10b99 0x130c0a840e986f2))) (q (q (w 0xeb436940f387da 0x53636e81138daa 0x1fe428381670f2a 0xbb41c1849d0f2e) (w 0x6c02a86610756 0xddc07983b91262 0xc4c19a8383070e 0x3ce24e82ed062e)) (q (w 0x1b1c3f381e90d9d 0x14ec2a186e10dbe 0x117c08b84c30da6 0xeb424e82ed08c6) (w 0x59e1ee82d282a3 0x11ba0b6c1510da9 0x6c02a417b8b32 0x5ec22381111262)))) (q (q (q (w 0x195c1c182ed11fe 0x6c49840558b32 0x2cc14180ee8037 0x20bc07e81c3058a) (w 0x184438380530d86 0x17e425a85490b62 0x96c02a86d10326 0xd0413e835906ba)) (q (w 0xc8c36f86c70106 0x2c498807d00f6 0x195c3c083db0036 0x1274176816702da) (w 0x54429480f3077a 0x1ee00486d480ab 0x17c02ac15100aa 0x15602a86dc80fb))) (q (q (w 0x1274176802b0045 0x130c2c3850a8047 0xc3c1ad8023036a 0x1542998353061a) (w 0x127417680f300fa 0x8c00389308047 0x682003c2ed0726 0x24c2011c32306ee)) (q (w 0xf9c1eb802313f6 0xbb424e80071226 0x15400d809880ab 0xbb4003891307ae) (w 0x1c33b800a800f 0xdfc2b3401b85da 0xbb400d80238046 0x6e24e80070cb2)))))) (q (q (q (q (q (w 0x53418388bd062d 0x117c10085070f62 0xe4c1dc85670ff2 0x6c3c0800b1262) (w 0xbb400386770cb2 0x13b42874007893a 0x15616681b88037 0x3a203ec08d1261)) (q (w 0x6ac10d404b8096 0x184c4984099825e 0x3a62c0892c8167 0x282077c3f910c1) (w 0x189433940a18066 0x231c2ba85dd0a32 0x1464482856c81e7 0x39400e86d2825f))) (q (q (w 0xe7a0a6c6e10012 0x120c26980b10542 0x1b2c00685690db2 0x7436e85330056) (w 0x5342c884250da6 0x14544f440b18012 0x265c448414d8c1e 0x1b7c128887e82a3)) (q (w 0x263a0b3c6d10db6 0xa4c49d416d8a82 0xd3c33c87df0be6 0x203c34a877509a6) (w 0x5ee2a686970eca 0x5ec0bfc5410db1 0x1b8427d816d0a92 0xc8a0c1c5250da2)))) (q (q (q (w 0x820cfc1af04ce 0x1a8430b81bf0582 0x1a543ba86970eca 0x4c43104021848a) (w 0x5840ad84d9027a 0x1b2c22b826f0042 0x254104864d022e 0x153412082550d8e)) (q (w 0x1d9432d86a10bb6 0x257c0cf40218d2e 0x1b543638383012a 0x227c2bb833f0786) (w 0xb0c07882891276 0x273c30c86c90592 0x5861de854d0da2 0x40c02d80710015))) (q (q (w 0x4244bf405b8152 0xf241e186d50aee 0x15341c3805b0d8e 0x22e4474405b877a) (w 0x1c62a680fd0786 0x99400582bb0159 0x69403886c70152 0x1b0c0e486cb043e)) (q (w 0x12ec0b081bd00b6 0x84036806f139e 0x6243ba86190d92 0x1a8434b86950c2e) (w 0x1b5c4fa844b0a92 0x153429286d1000e 0x150436d86d90dbe 0x7437086df0306))))) (q (q (q (q (w 0x16e00389f48043 0x1d9a036c0211351 0x134c3ec877510de 0x304243867c80e3) (w 0xa0c00486d3080a 0x1b8436b82b10d92 0xa6c15486df0566 0x1b72056c5370dba)) (q (w 0x263c3c44109875a 0x14dc36e80070db6 0x1b7c05685410db2 0xacc37082830552) (w 0x1584128806c815b 0x15c405686d10a4a 0x119c02d406d8a9a 0xcfc0c686d480b7))) (q (q (w 0x95412882450d8e 0x238401041618da2 0x3f4067801103a6 0x10ac2f7814701ea) (w 0xb0c1978985097e 0xed40b0869300de 0x137c0c384dd00da 0x185c2d987650b82)) (q (w 0x19f42a486a10d2e 0x1b44292828300b6 0x1b6c2a68571015a 0x134c0bf401182fe) (w 0x4427d816d0b82 0x149427a40118506 0x46008826880db 0xd8a056c81f0ac1)))) (q (q (q (w 0xaa4387406980d2 0x7f42ba40cf8162 0x5860e28314828f 0x1b2a0b6c1730d95) (w 0x20dc4dd412d825a 0x5ce26984830cf2 0x25320bfc4010815 0x14b43e58765015a)) (q (w 0xac33786ca815b 0xf541c880228057 0x60e3f286ca8047 0x224c0c4c34d0ce1) (w 0x1b220cfc51b1036 0x1b8a0d0c6c701ea 0x1b5207dc0ff01f6 0x8436941a58f52))) (q (q (w 0x27e429e8543057e 0x6ae00e870e8043 0xc2a0d8c4a90d95 0x11ec4ac41b58842) (w 0x176081805c836f 0x16ea081c0070f55 0x120c26b41b98a56 0x70e26f8278837f)) (q (w 0x273a0e2c25103b5 0x145409741c98a9a 0x76e4378850825f 0x64a08cc11d0231) (w 0x11ec35e411d8a5a 0x7b629584388327 0x1b2a076c0ed092d 0x77436541fd894e)))))))))) (q (q (q (q (q (w 0x77e0ef86ca83bb 0x1b2a094c1290d95 0x79436541d583aa 0x80625086ca83cb) (w 0x1b2a10dc4ab0d95 0x1264365423b8946 0x89e11386ca847b 0x1b2a117c22f0d95)) (q (w 0x58c36542298452 0x75e0eb86ca82c7 0x1b2a029c0530d95 0x4ac365404d809a) (w 0x87e10f86ca8257 0x1b2a0a7c14f0d95 0x144365415382a6 0x5960b286ca80a3))) (q (q (w 0x1b2a12fc5f70d95 0x5c4365416b82d6 0x5be0b786ca82e3 0x4ca09ac1550269) (w 0x554119413382aa 0x9e60aa84ac8467 0xd20aac1550461 0x66c09940358a56)) (q (w 0x67a099c45f08c6 0x84c10b81ef035a 0x153414788930372 0x67e13a89e28337) (w 0xb9a0d6c22905b1 0x187c4cf84b70962 0x202c2d982850d66 0x9440f4855b04ee)))) (q (q (q (w 0x12c407641ef8a5a 0x146445183aa81db 0x22542ba809b07de 0x1a8430282a10ee2) (w 0x152434a87750fb2 0x1e6a118c4d30a52 0xaa4367424d849a 0x9f640e892484ef)) (q (w 0x149c12884971265 0x1a5c48542858916 0x11da076c48b01da 0x1a5a149c30902a6) (w 0x1a442e8808303c2 0xa0614080388537 0x2112158c2ed093e 0xace3ba89091182))) (q (q (w 0x18143b287750335 0x66e35086970d2a 0x9fa0b6c1df02d9 0x1ed20efc28f0eda) (w 0x7aa15bc019002e 0x138c3ef41eb8492 0x120c0a080be8577 0x227c46485c6817f)) (q (w 0x112c3d68575056a 0x48422a42b58a9a 0x20ec160c52d097a 0xb262968259097a) (w 0x1a8434a87d9014d 0x76608881d8814f 0x26320d4c1a913ad 0xb362238445079e))))) (w 0xbaa167c60d0d1a 0x3a6074857b081e 0x6540d4835f0845 0xb2e31784470596)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6287759921559154487902266057605124),(3,1974501),(4,1843415),(6,16711688304),(8,105015642398841),(9,10773348923201055662093),(10,38388006751547119590703133),(13,72846488539933675336630447),(14,16979533911),(15,66497856797758229383905413),(16,12281454644),(17,9335137996365410508935),(18,63473212974265539158685126476071010335),(20,4685909879624235917343),(21,75263933868855918030454837),(22,314470925933374897526504087590),(24,886458763716739102561779728391),(26,567611759503729303637004464576146232901661),(27,855785096552194183),(28,1044961021591584820),(29,8322490455),(32,936856484767137927),(33,114362363994247),(34,59847953106111429574983815),(37,113812608000135),(38,9195020328),(39,19647332212729982784610326),(40,9195003944),(41,9731907624),(42,628946386445513125417780240569),(43,1032474635974962230622274428945),(45,132499272179815),(46,923325345322639495),(47,1761400),(48,1052282282320960853229552525329),(49,287231407963689860433635999773),(50,38387564200851425974476841),(52,71939277558301698171461791),(53,125906430500916),(54,37783396443433098956496925),(55,38388007003782237519675452),(56,124826276857169123924754470),(58,38388006967746290789048373),(59,81073589989720068),(61,1761376),(62,15369216147),(63,314474552489432272435614572573),(64,986406526565646483),(69,314474553079777633937710833717),(71,10000425012),(72,86321663090740),(73,122060220391581),(74,10537312308),(75,1135039063063830753),(76,8449478081103512387636),(78,1396163717401862163),(79,2535600816101920712773796196843549),(80,21460573363691889757585447),(83,113945538607230190979817513),(84,100615985537171),(85,38388006967746293205024828),(86,15385147574501423636533),(88,139103321989175),(89,15369027636),(91,14093884489946423287870),(92,8620910540316525224013882622099503),(93,123709756268701),(94,1135037413527888044),(95,38387564200831634094071849),(96,1013416031312355440),(99,1022632168259496368033604354070),(100,2576175538829464527169595507990557),(103,1139534415145738326),(104,314473646274736963220765335593),(105,114362498449417),(106,8892344059559383654452),(107,309519165776233375327597371445),(108,314471831225602389870454767636),(114,2089080),(115,29319882571365127322697757),(116,9445881516151394803902),(117,5152281742740121736583994464714894),(118,4612231016111485132841),(119,1720444883153936415),(121,520010942184143745065625499635463871643692),(125,711654509541597217),(128,11806425167262682431505),(129,138555177083105),(132,16643792983),(134,140754468864220),(137,15034138745),(140,6287762396230307252567783200038930),(142,933476915768205935775851126804),(148,95118829191208),(149,90718635196456),(150,125905154768936),(151,881489780646695517812570234948),(152,1842040971433844782),(153,8560320682276898119721),(154,1026915284114505769),(155,1026915284114505781),(163,314473646385444452012183388222),(164,30829748429675369062522886),(166,11843381716801947181111),(167,96218475716648),(168,38387896287281850947977286),(169,127004801294376),(170,864792845494951977),(171,38388006967746293205286953),(172,139104932987105),(174,13208337187766832455727),(176,1085487370252877960),(177,97317987590184),(178,101716033871912),(179,96723363809152950832799776),(180,8560302679977849061511),(181,6789194543930004275240),(182,72846340749789059206938664),(183,8560081975006121230376),(184,8560118009300832550952),(185,314474553079777630087809523753),(186,38388007003780588386484328),(187,38083487868852574695555102),(189,7646782895129870252964139848360001),(190,314474553079777633937912463446),(191,21103441779643301547947994440788197420),(193,8892199939422297325608),(195,940931148534693700615275003949),(196,33854018585813373099032620),(197,113945944534689999508381741),(198,15100780596),(199,139101174472756),(200,77380624486820780614983845),(201,886463600268612827217258004558),(202,633901471333153050184327495884),(203,101166680801332),(205,7646782895129722629470302453030934),(206,314474553079768621790184005663),(207,1153060607526183069),(208,86871888109601),(209,37783101291044110716018729),(210,123155771826209),(212,9445746398264686805151),(213,1139528365683712054),(214,77378373754336014173110312),(215,15101173908),(216,16175145000),(217,126035018222850515277357075),(218,118211392823431),(219,13208377720165559361615),(220,14020088513049668362285),(221,131957436235919),(223,13208377720165357707305),(225,38387896246749454301323311),(226,15385147566805177770004),(228,115464222261430136812830767),(230,131951059410985),(234,106114751782952),(235,132503030849576),(236,77380661308229890432180276),(237,945894393560854487196821544998),(238,106114751766568),(239,520014601475679303397908796697490055725111),(240,126035977494082992298827836),(241,9408979020801700782132),(242,132504104607784),(243,106115154288692),(245,11363757363134139375636),(246,455606669324540664259250192436),(247,20771479574226346750102670991931113476),(248,1396163716931960851),(249,103364025548837),(250,85770296074293),(254,136905372803112),(255,103916265185332),(256,136904835899432),(257,103366442385460),(258,103366442254388),(259,101166076821556),(260,103365100077108),(261,846777896022474804),(264,13909417040410885677094),(269,16712015912),(270,4685900878472496381983),(271,101717106917416),(272,136901613240372),(273,132506654990502),(274,1802340),(275,136901614297128),(276,106115287646248),(277,136902151184436),(278,89464680079549716725309476),(279,136902151184424),(280,4361032538129263103672664084357151),(281,1116998273120780329),(282,8855464044823222714428),(283,15385156547615750807578),(284,9408974489714014150812),(285,15638241320),(286,15638257704),(287,16979828869),(294,11806425149670294986797),(303,136901613223976),(304,106115557081245),(305,1139543211641413806),(306,101166747983924),(307,1013430326641557663),(308,1499262),(309,106115557072948),(310,106115556941876),(311,14020088513050675093573),(312,38388006967746293205008422),(313,111225787599531549271793705),(315,2072630),(316,9150666052579048063017),(317,16980574295),(318,13825712261),(319,2576175541247722071355509870936124),(320,9298240004618901291060),(322,4612231009511999447081),(323,1751935993403244575),(325,274853519207739438184538759212),(329,1071984270166253608),(333,309521583996821001806285299765),(337,106115153993840),(338,19345137664825822487609374),(339,2250741493063529701382),(340,2072759),(341,106115691282591),(342,140200686117036),(343,1139543212245393596),(344,1135044011403026484),(345,1022603457747123634779745738814),(346,520010942184180883266804128604303265316908),(347,11363739322896838205445),(349,34438037446718363979876512228184744485480835694636),(350,14020097521899197399100),(352,107599010100150317097590829),(356,37783433336941040000999469),(357,348491351827671135010727060385184802676896),(358,140752589668512),(359,140754602959008),(376,11806479192864413949969),(377,132506722082952),(398,224306412503116),(408,126941195970631135958433804),(409,127557107761288),(411,9445872508401713119441),(412,1135030266030686356),(413,139104932864184),(414,13134545706772720951337),(415,314474553005990655443782287404),(417,1468229559052197894),(418,113945944534685604750417968),(419,13577312604388730724400),(420,108202919607636519910367311),(423,14093884498193834369086),(424,2039910),(425,8560325195776425787526),(426,139103723774005),(427,1004420928229703839),(435,38388006967746293205024816),(446,13134644792563942072388),(448,314473646385417427662821318697),(452,14765236358),(455,11363649242107862032389),(462,124826276857168574034927678),(465,108202919607636519708975187),(466,933445176853336177676560818217),(475,129661795582611912733114394),(479,15053106167432971141196),(486,37783101318059662709833774),(492,1139540462795194525),(496,1153060607593291828),(498,16980353230),(501,1139543210634780829),(507,14093884496543895789647),(524,101709120962600),(532,999917328065093779),(537,89464975227449398050234376),(538,13909417049207180025878),(552,309517654655852330344134361124),(557,15100780677),(558,77380587629359778128920628),(560,108203030288100962167349295),(569,1153060597190336565),(583,250081419315593285390900969476),(584,14631420101),(585,113945944534690003401089053),(587,126035128849273409461723177),(589,3991974965117418987556907012616739429971992582),(604,14020088508101261893661),(608,37480722248663321169739820),(610,314471832996706020120186093616),(612,140754468323485),(615,314474553079777631738687561757),(624,38388007003782237519675484),(627,1711436585126035507),(628,9445881516150992003248),(632,1148541613930717359),(635,1711436585126035516),(638,140202430685341),(641,111225344864159682556985361),(646,126035128889807458127020068),(651,11363757328498919055401),(654,139095066730549),(657,405366852517666820),(680,4612240023311276949550),(681,113945095885355379520225302),(683,9408979012007419551796),(689,1445725307562344510),(691,127557309071495),(695,132506252222621),(710,77379554359468630516023453),(718,96718677764131257546350633),(719,314470925933311831188131192863),(720,216055242866692),(721,218254266122244),(723,213858904293420),(724,222652312633348),(725,8855464076159572877366),(726,37783433390982034291671069),(727,16979828788),(729,3547445),(730,633901471333153050184327233708),(734,309513120224685489812387758109),(735,3320765255823988736044),(736,4686036011203483729982),(737,1085494518889906311),(741,7647018130938571280943393435738153),(743,3252519),(744,206716307046501),(745,38387859353256356462649382),(746,67402300461503032393654310),(747,940927521831035315783253532701),(748,11437373174605322436639),(749,3547433),(750,216057927548972),(751,34156250045217882449068076),(752,217707194990636),(754,222105241501740),(755,224854020571180),(756,222657145061452),(757,126034501605920164077404172),(761,1720444884026400827),(765,77380587588826831726772276),(767,11437373169107428777991),(768,3137847),(770,3547447),(772,1089588),(773,38388006967746293205286972),(774,140752589529248),(777,10000318516),(778,943345372953688209717109497897),(779,3547457),(780,14093884498192089227295),(782,1144046262788169905),(783,3318085),(787,3252551),(789,126035128804232467466305562),(790,9408924951217289035828),(792,15532708012996233412658),(794,14020520860264170283068),(795,89464347858003058472853512),(796,36573843258872980180303901),(799,3383639),(801,11806425149670295044137),(802,14765236276),(804,314473344264642967556124311583),(805,762601591975086493424551100422),(807,106115287662644),(808,6247269378149671555080555692457990),(810,3514721),(813,3416421),(814,3449189),(815,3481957),(817,14765154356),(819,3449191),(824,33854018585804027250196524),(825,886463599641382996314285588558),(826,11437373174605322534943),(827,13154541620),(828,14093884498193834369118),(829,14020088513050473963580),(830,4686036011203080994878),(833,38388006967746293204910118),(834,3481969),(835,4686035992508094652447),(836,103366442246196),(837,15237560107816880586802),(838,140202833862860),(839,140202094674006),(840,4464580473187998277652),(841,36574286156377732686512160),(844,5192774759006483017719016221106277),(849,1824010081726464031),(850,299616552193046385068060434461),(853,38387564200847577683779625),(859,8855464076159304409142),(900,544994935452770372),(901,2576165636215955361377998892097577),(938,11806208974138932191261),(940,1720444885033271358),(941,314474553079768622890031177759),(942,2353039321721917269672125079879748),(944,3383607),(945,14093884498192760234015),(946,3416445),(951,123710025072799),(954,3383679),(960,15369773275),(963,9150310206077084893214),(965,4686036011203685048382),(968,7932847631706153353351),(969,16980336836),(972,1892438),(974,101712879157288),(976,1802445),(977,122060220391559),(983,15101305038),(985,1153054010859290784),(986,11363739315200122454036),(990,118210855846020),(991,124826276857168573564903465),(992,93998668456996079970009126),(994,9408852893621573304462),(995,138553766912117),(996,16979828883),(998,131956697145449),(999,1153054011261837488),(1000,3449209),(1001,1148550411231920335),(1003,1605725),(1004,3383655),(1005,11806479219254303899693),(1006,1720444883154198590),(1007,933444573054567718107344601165),(1008,122060220710935),(1012,13154099221),(1013,309521886338902304169849552916),(1014,14020097521897922011165),(1015,13758603412),(1018,11437553318590417354790),(1019,139104932995256),(1020,15571132580),(1021,1032312),(1022,1148550411231936732),(1024,11363716799950899028004),(1026,1139531116677685405),(1027,1819524072808636460),(1028,14020088513050473963612),(1032,11437445226701668032534),(1033,9445602261634255151261),(1034,9445818460806728515759),(1036,106115557081140),(1037,1720444882952634419),(1038,14832746653),(1041,14020088513050473570349),(1044,1044949475913932933),(1045,314470926191642825358326612016),(1046,9297978754048064987190),(1048,86867257516055),(1049,9445818464106941358256),(1050,14093884496544566927454),(1054,14093884498192089145375),(1055,12617996332615759978518),(1056,287236245327382478658266857508),(1058,124826276857169123924820030),(1059,1044949473967538311),(1061,14698127508),(1063,1148541613997547677),(1065,139104932864188),(1066,14093884496544566591535),(1067,14020097521898996146268),(1068,1873567272162672702),(1069,9445818464106740195504),(1070,408555275982403930960687833136),(1074,1153045214563803169),(1075,1445725306757038142),(1077,38388006967746293205090369),(1078,13208413748962578186278),(1079,13208422760010325221414),(1080,1085494518890414216),(1082,16980385940),(1084,136905372737720),(1089,1117018059497611305),(1095,2072781),(1096,13208440776058035019846),(1097,14093884496544365289527),(1098,314473344264683521396938883134),(1100,14020097521898996146236),(1101,14020088509750529458235),(1102,14020088509750529450013),(1104,1720444884831576111),(1107,1153061707440185489),(1108,15828247720897538654240),(1109,96718751479049958212427805),(1110,107598678076773038438522948),(1111,314473344264642967556929806368),(1112,107598678058756989990314020),(1115,14020088513049668231213),(1116,11806488233050628382752),(1121,118203875909655),(1122,1441187618040832017),(1125,119861197504711),(1126,14020088509751603200059),(1127,14093884498193632993367),(1128,10537312390),(1129,1819515276245696551),(1131,37783433336941040001228877),(1132,13208332683068297371689),(1133,115758484614792717451845673),(1135,881448370804924729788667142221),(1139,15504023716),(1141,77078319244940828349309135),(1144,13208337187768711651407),(1145,14020088513050138124341),(1148,106389051217826614702506001),(1155,1892406),(1156,14093884491596093440062),(1157,1693422187489140777),(1159,314473646385435442613838397520),(1160,77380661294719091550183581),(1161,1876188),(1164,107598678099293235598630948),(1169,9445881516150320775343),(1171,1013431976714281105),(1175,114852638899398225093468189),(1180,129757943210148),(1181,38386900045993434027507756),(1182,14093884498192558989367),(1185,1080994217999245484),(1186,114362363207689),(1188,15839592677),(1189,2576175539736011340463570250334263),(1191,1605653),(1192,11364077118707749789746),(1195,1875989),(1199,1013430876330262687),(1200,14093884491596093415511),(1202,1843405),(1203,11437553318590417354774),(1204,166648580784930822),(1205,111225344864159681416273961),(1210,1044962121035686024),(1212,1004416529646256264),(1213,1085495068646211720),(1214,140204713017569),(1222,15101280465),(1223,131956831363177),(1227,13245334269153927553118),(1228,13208413752811003355174),(1232,1819484489450373164),(1233,178128199131140),(1236,1499222),(1237,704566),(1238,2039862),(1239,14020088509751603241019),(1241,10920940892388331790341),(1242,1783461190794838047),(1245,108202919607636518030991401),(1246,106113677393950),(1247,111225344855152482161532969),(1248,115457101755155197461012511),(1249,107598678076772488547999780),(1250,2039934),(1252,7121262956101197283358),(1258,14610393298168948572204),(1261,1139547611097530552),(1262,517497323985521333182413652016),(1267,38386863053417298511839264),(1271,314470925933343354736255344681),(1274,126459139006569),(1276,1499256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140a13bc2770dbd 0x4a40b642d1839e 0xb7c0ea858c82db 0x107c08a42d3821e) (w 0x144442d8323070e 0x13ac49185b51066 0x13a431688190472 0x9ac136818f0b06)) (q (w 0x3d607a8638822b 0x7e048801f0411 0x24636780210da1 0x140211cc34b12d5) (w 0xbdc23681b30aa2 0xe340a583a708d6 0xcc41f40038006 0xce04485a303f2))) (q (q (w 0x22600089b30ca1 0xe2e780030065 0xce1a1823905f9 0xe9c20182bb0d45) (w 0x4c42f286290066 0x148409d8141027e 0x28c33a85d90a36 0x1a5431f86a10c0a)) (q (w 0xce122869d0d0a 0x1b0a051c2491135 0x1b7a098c6c9114e 0x3dc37b413f911e) (w 0xc8a07dc0fb0dce 0x150c367414b8766 0x69e0d386708473 0x93c455814d01b1)))) (q (q (q (w 0x9ae2b182c4829b 0x243a117c22f0a95 0x134c0a342bb885e 0x6ee0dd857a828f) (w 0xaa605882a90e31 0xb1612482590bc1 0xbbc19082ff02c1 0x120b0c27d00a2)) (q (w 0x160f48085010e 0x4140ee82ab05b5 0x6d4005427d9026 0xb6612788aa85ab) (w 0xb6e40e87a10645 0xb7e19583270eb9 0x153417b840102a1 0xb7e19782de85cf))) (q (q (w 0x213a175c0190a45 0xb3c16542fd931a 0xb2e2cc8383000e 0x2a622d80a90015) (w 0x204c13e81d504c1 0x16a4469857883ab 0x21401785550eea 0x9ac30781230242)) (q (w 0x18c0a689e7009e 0x7a407f824f05b2 0xb3a017c52f051e 0x774156404f8b0a) (w 0xc6430e817080c7 0xff405a862a829b 0x1d3c154872684c3 0x3f607e801484fb))))) (q (q (q (q (w 0x7de0fb82a703f5 0x1b820fdc05f0da5 0x14743a242a787e6 0x1b4216cc6dd0a66) (w 0x86c3ce854b0b16 0x219c45542ff8dba 0x93c37084d3051e 0x14544cb42ff85fe)) (q (w 0x4641d081f71376 0xa6410a85ff03e2 0x27bc3e085f1053e 0x7a437084d30f7e) (w 0x1b7a08cc1410906 0xa9c16c811905fe 0x39436d86cf03f6 0xfcc267411993f2))) (q (q (w 0x1b6c29883510dc2 0x54367429f8dba 0xa7c08c40158dc2 0x86c117411983f6) (w 0x1b5408c86c683f7 0x10144e486988233 0x106c15c81ba845f 0x6ee04d88310f8a)) (q (w 0x56636e81590dbd 0x165c0fd429f8232 0x1b74153c6d103f7 0x68c08186d68573) (w 0xae41a885590d9e 0x4644fc86db0dba 0x1d43fd4103853e 0x1b7429986d90d9e)))) (q (q (q (w 0x14dc36d8103053e 0x14dc0aa40758dba 0x1e4c02583228207 0xfa42c5810c8097) (w 0x1b4436e80750dbe 0x259c30080b6821b 0x46626981e9051e 0xbb417a88910dad)) (q (w 0x4e402e804b008a 0x199c08087f50d86 0x1b0435d86170c0a 0x46436480b70136) (w 0x1b84269859f051e 0xe2402686cf03d2 0xd441f485310a6e 0x1b5436e80750da6))) (q (q (w 0x11636f810d00be 0x26b202ec3510db9 0x11402e86dd017e 0x1b6c36e89c5021a) (w 0x134005404582b2 0xc0c40e405180a2 0x144489831706a6 0x86c29982ed00fa)) (q (w 0x1b242bf891080bb 0x1b743ce86e10da2 0xb8c4a781ee80fb 0x10b422880d70246) (w 0x12c436781e9084e 0xd4403e86d708f6 0x1b541f783f507e6 0x11402e86d30a6e)))))) (q (q (q (q (q (w 0x1f636e805f00ea 0x14c4370808b0d9d 0x17429b83510dae 0x17c36e8075008a) (w 0xfcc4e2405d80fa 0x1f041d0881080fb 0x50429886e102e6 0x1f44d683510906)) (q (w 0x1b5402286d30dba 0x17636d805d00be 0x244c36b81a31359 0x1b740228351054e) (w 0x1f603a805d07be 0x1f4128802b0449 0x1741ef86dd008a 0x5ba015c6db00ea))) (q (q (w 0x5e40eb814f026e 0x1f2426480510016 0x1b7a022c007047e 0x200202ec7110676) (w 0x1d60f481f912d2 0x1b1a03ec0070dad 0x161c370802f008a 0xbe36e802b03fa)) (q (w 0x12942c381030a95 0xac27d800d0dbe 0x3436840458dba 0x36205bc4fb0117) (w 0x21d43d9808301e2 0x1b742c983dd08e6 0x2b442c40bf8056 0x654128854d09a2)))) (q (q (q (w 0xa3c4b280bf0dbe 0x1b8400383830a5e 0x164c0fe86d100fa 0xac27d800d0daa) (w 0x55443c40ad8dba 0x1b7401584fb001a 0x1b7405b802a817f 0x252c218826a816f)) (q (w 0xa3c36f854d04a2 0x1f44d6852f005e 0x2dc01586d507e6 0x17c36986dd0dc2) (w 0x1b3c21280ac805f 0xbc2c9854b044e 0xbe36e802b03fa 0xcf44e180171345))) (q (q (w 0xaf43f586ad0cba 0xa24403833f0c3e 0xb2435c88cf0eb2 0x47c225847f092e) (w 0x1f4296854d04a2 0x1b4c01583f3008a 0x1b6405b802f00be 0x5e37086dd0a66)) (q (w 0x1b5405f820d1359 0x5e01786dd002e 0xae18985670619 0x5e36e8531002d) (w 0xbe0e0863710a9 0x14a40f587e90145 0x1d9435085b3002e 0x33c38f40458d2e))))) (q (q (q (q (w 0x2c436f405f8e66 0x14ec38e40a384ee 0x6ac38d40ad8e1e 0x17e02f872c816f) (w 0x14a425988df09fd 0x1a1434b865b002e 0xdc40e840bf8d3a 0x177427f85010bda)) (q (w 0x14ec39740cf8982 0xb5419140d78e7e 0x201444781610f92 0x40627e82fc81b3) (w 0xd22081c01d00bd 0x224c07985790a32 0x137417d40f3851e 0x4f44378572821b))) (q (q (w 0x18340d4411989be 0x14ec374411f859a 0x8ec49c41238de2 0x4f61e283be826f) (w 0xc8a085c10b023d 0xf7c0d7895f0176 0x9bc25d88ac8177 0x208c10e883482ab)) (q (w 0x1a543ef87650eea 0x12043c585490d2e 0x153400b852909a6 0x5ce087804e82b3) (w 0x5e6015840f0921 0x1eba05dc1070175 0x6c400387fd11d6 0x12544148132820f)))) (q (q (q (w 0x146c411413391ce 0x27d42a441a38a2e 0x5c29480070a7e 0x1fb435687d10353) (w 0x6ae29d86e10d8e 0xc4345807900e9 0x1a4430285b30fb2 0x27d435086950896)) (q (w 0x1c29f81a90db2 0x150c36781e900fa 0x1b6c29481ab0186 0x5c29d86e10a9a) (w 0x52a03cc0090daa 0x143c15a837f06ee 0x157426884af0976 0xfdc313813d0ce6))) (q (q (w 0x1f643ba82c50bce 0x1a540e1844b0eca 0x1b3c36c89f50d2e 0x14a42a1853f0352) (w 0x14ec370854d0362 0x92412c80170da6 0x1f412886d103ca 0x2403c86d5000e)) (q (w 0x22ba03cc6db0da6 0x150c29f86cf13ea 0x14ec3708529000e 0x1b2406c81a5002e) (w 0x1b7c29d86e10052 0x1b6c03c80090daa 0x4844ea40298da6 0x200405c85a3000a))))))) (q (q (q (q (q (q (w 0x1f6404380850062 0x112c34886050b66 0x27d435086950d3a 0x1c29f81a90db2) (w 0x14ec370852900fa 0x3740f480170da6 0xa8c36786db0d8e 0x1600b80290da2)) (q (w 0x1f3c15584c700a9 0x4140ea832305ba 0x141f58275100a 0x7940d886d30a76) (w 0x1b7c01486d10b1e 0x123a002c6db00f2 0x50c0a2880101de 0x21c04285b30eea))) (q (q (w 0x1a4435086950422 0x14fc36c89f50a92 0x14a4363807d000e 0x14ec37082a107f2) (w 0x20541914055802e 0x163c1f4819f04c6 0x1b2402a808587d6 0x79415186cf000a)) (q (w 0x6c400b80290da2 0x1e400486d50dbe 0x21b2002c6d30db6 0x5bc09c8999021a) (w 0x18942d1807300a2 0x7dc2ee85e1022e 0x1f64018838f0172 0x1a7422586050b66)))) (q (q (q (w 0x1b644fa86a10d2a 0x1b84294853f0352 0x6c400b86d30a76 0x91c0f486d703ca) (w 0x90436d82af04ae 0x93c36882a30d9e 0x1e436f80050d8e 0x141c2394029802e)) (q (w 0xc641bb832307b2 0x5843e480510f7a 0x90436f81b1027e 0x1b440f2808480ab) (w 0x1b7c002802900aa 0x1b4c36d81b100f2 0xa629f898e800b 0x1fb435687d10a92))) (q (q (w 0x1b4c29d86e10a52 0x15600284fb002e 0x10840da84290015 0xf541f282ef1196) (w 0x1a42039c395072e 0x1b3c03980830052 0x15436f813f0a86 0x5c36980090daa)) (q (w 0x156363800509f6 0x13ec3698029002d 0xf940974029800a 0x64c172834107ee) (w 0x16cc1c7844b017e 0x1f6434b865b0d42 0x14a42a486950eea 0x17aa03cc4d3002e))))) (q (q (q (q (w 0xdac1e382b7095e 0x33c0938013026e 0x186c31280790dae 0x2e42d385dd0b8a) (w 0x45c29f86d909a6 0x16cc3ec86850f6a 0x1a5c34a869d0c0a 0x7a401485490d42)) (q (w 0x150c03986cf0106 0x14ec3708529027e 0x1b7c00280170da6 0x95c36880a30daa) (w 0x90412d8247049e 0x1b4a009c6c700aa 0x14fc36c40298012 0x1b644c7823080ab))) (q (q (w 0x13ec4d486cf0a7e 0x1b8400986c9000a 0x4e00b86d30a76 0x24c210841d05b5) (w 0x216369801300f3 0x28449388c50d85 0x2704422807107de 0x1dd414a85f3049a)) (q (w 0x1a541f186d10c2e 0x152436f80a30d42 0x263c26981590462 0x1b8429487990db2) (w 0x13ec00b86d30a76 0x2143648013000a 0x225415082388027 0xfe43cc86d9131e)))) (q (q (q (w 0x1b8429480130daa 0x13ec00b86d30a76 0x1604286c9000a 0x153425882bb02f9) (w 0x170c177800a8027 0x1c60d8805112f6 0x14c4ba82f30645 0x3f407886c304ce)) (q (w 0xe0c2b881b1002a 0xd5436f85410d9e 0x26f41654015800a 0x1b1c04680ba810b) (w 0x37404286d1002a 0xe6c03883550362 0x241a00ac6d5000a 0x1b7c00a86c90d0e))) (q (q (w 0x5c1d6800506aa 0x14e43704015800a 0x32c45c4015802a 0x14a41e182b503d6) (w 0x20c3254087802e 0x1b1c05480bb004e 0x23cc36484bb010e 0x186412881c9057a)) (q (w 0x16cc30b80c10da2 0x1dd43ec87650d42 0x1a5c32d82c10d2a 0x153422585290a92) (w 0x1d2043c0170076 0x21436882510bae 0x1b3c0f4883d0062 0x13ec2a681b3010e)))))) (q (q (q (q (q (w 0x1f4225803b003a 0x1d9435085b30c0a 0x1a543ba87d90d2e 0xe6c36a805b0a92) (w 0x5e2018c0170a52 0xc4370810711d6 0x1b541c1801d000e 0x6c4002839b002e)) (q (w 0x141d680150db2 0x8ec4a44015802e 0x5d425784b10dae 0x1b6401d86db09a6) (w 0x1400a8541131e 0x20c0e24031802e 0x16e12884b103c2 0x1b5c17689570239))) (q (q (w 0xec00a86db00b6 0x1429485490d2e 0xc41344075802e 0x1400e80968063) (w 0x2342041c23d002e 0x1b2426880bb0526 0x13c370883d02ea 0x1b443638775021e)) (q (w 0x152403a825b0d2a 0x1b5c3e684b10536 0x1b6c294823d0106 0x1400b803b002a) (w 0x5fa041c0310d9e 0x25840c580b90fbe 0x1e2c2a684d30cf2 0x181434e81e90076)))) (q (q (q (w 0x1a543ba87d90d42 0x21600b85290a92 0x27c14d83bd0449 0x13c08786c704b6) (w 0x1b8401d80750da2 0x1b6400b898f010a 0x1b5401886cf0106 0x1d600280150db6)) (q (w 0x96c36881730d8d 0x8ec36b829b00b6 0x1a5c04286e100ea 0x20c36c898f0a92) (w 0x1b5401d80310d9e 0x1b6c00b80050a52 0x5c00283ad002a 0x15bc0fa8496800b))) (q (q (w 0xa142a486d10d2e 0x14294807d0916 0x5c03d86d30076 0xbb409940158daa) (w 0x3b436b8781131a 0xec00280150db6 0x1b5400b807b0da6 0xbc4a2815c8063)) (q (w 0x5643c5817b054a 0x176c24685290a9a 0x68c34a87750fb2 0x1a842d986970eca) (w 0xbb40228781131a 0x1b6c48580ed0dae 0x14369803b002a 0x1b6436a801700f6))))) (q (q (q (q (w 0x18d4489402f8062 0x1f642948177037e 0x1a5c3b281a30d2a 0x1b5c17680450b66) (w 0xbc01886d901da 0x185c36882510b3a 0xec36d890b0d42 0x5c03d86d3000a)) (q (w 0x9c024405b802a 0xc1ef815f0712 0x68404485b70b72 0x3e41488287136a) (w 0x37407a80df01c6 0x72c2ce825100b6 0x7429486d102ce 0x18fc2ed8617091a))) (q (q (w 0x1b5434e86850d2a 0x16cc34b87650346 0x5436d890b0d42 0x1403d86d30076) (w 0xbdc0304003802e 0x1a8c1e685df06d2 0x15842af832f0786 0xc436c869d0a52)) (q (w 0x96c08886c3137a 0x1b84027810f0d8e 0x1142f28003005e 0x1b5407686d705da) (w 0x16cc34b87650346 0x5436d890b0d42 0x1403d86d30076 0x14a44a84045802e)))) (q (q (q (w 0x6fc0224049802e 0x96c024851b0a3e 0xc027810f0d8e 0x1a842d9802f0dc2) (w 0xbb448586950fb2 0x5436d80ed0dae 0x1ec369803b000a 0xc436c86d5002e)) (q (w 0x12408081f48007 0x2140f488310dc2 0xc436c80031022 0x1b5c30285b305da) (w 0x123448580ed0d42 0x1b4c01d80150db6 0x5c00286d500f6 0x1b3c05380548007))) (q (q (w 0x1b5c24585490a86 0x5c36980050a52 0xa00ac6db000e 0x5600b8015075a) (w 0x134c3df88c308e9 0x1e6436c81411022 0x18143ec89a90d9e 0x1b842a486a10d2a)) (q (w 0x123429486d30a76 0xeb40028017002a 0x1ca001c0170006 0x12541404005911e) (w 0xc5a00ac00305da 0x2cc11d8307009a 0xaca00bc00305da 0xa3c34a84350136)))))))) (q (q (q (q (q (q (q (w 0x5c369402f89a6 0x4b411d87f8802f 0xc2d740318006 0xa841fc882a808b) (w 0x1b64364837109a6 0x14fc0da81cd0d86 0x1b541f2804b091a 0x244c17680b30db6)) (q (w 0x1b8403e813f0012 0xc29d86df089a 0x121429f87408093 0x124018404b891a) (w 0x1b7c00e86d30472 0x12629a80318dba 0xc09682010ff1 0xfcc35589ac80b7))) (q (q (w 0x214a030c5330db2 0xc43a833b03fe 0x8ac2c5845c80e7 0x1b6c03086d1031e) (w 0x1b54369805b000e 0x12436f803100e6 0xc601889c50006 0x8ec3c0898d0071)) (q (w 0x1b5401cc00305da 0x5e00b86dd075a 0x56a024c4d301a1 0x69c338813b03e6) (w 0x9fc0c38241048a 0xe9430b85db0eca 0x17042a486a10d2e 0xc292828f0a9a)))) (q (q (q (w 0x18600a86d880b7 0xbd428f87e10429 0x1efc4dd847107de 0x1a84302814109a6) (w 0x15448586950fb2 0x1b4c00386db0096 0x134c0ed404b8062 0x1dd43ec848d0282)) (q (w 0x1b6c030890b0d2a 0x5c36e804b000e 0x190a00bc0310ab2 0x185c14687db0066) (w 0x14ec08940338d42 0x12e36e80170dc2 0x29403b40398072 0x1b1c17a82f10aa6))) (q (q (w 0x11c0078101062a 0xcc11684330d92 0x176c30b85250396 0x242c350860503e2) (w 0x1b8429d86d30282 0xbd40698432801f 0x6ec0888553039a 0x3c3688585009e)) (q (w 0x242c0a086a10bb6 0x1b6c36c898f131a 0x1f417680150f02 0x1b4c0188559089a) (w 0x268200ac6e10a76 0x11e10b82130276 0x11c14b829d0bcd 0x982023c31d0bd2))))) (q (q (q (q (w 0x12a030c38b0786 0x5c36e8039002a 0xc0478206802b 0xc2c281d8802f) (w 0x12e00a89aa8073 0x1b3a039c3cd137d 0x10404c4075802a 0x1ac0058043006e)) (q (w 0x19dc4c680910c9e 0x1b5400882ed0f02 0x1d40018031075a 0x4636e804b002a) (w 0x1b3c36c80490db5 0xc42ac82b0802b 0x1e00380030022 0x31a008c0030319))) (q (q (w 0xf2403f40318ec2 0x5042ea85ca806f 0xc62020c28f090a 0xc10140438f7a) (w 0x12e00182048093 0x822035c0030455 0xc10540758006 0x1ee001809480ef)) (q (w 0x7fa03ec003011d 0xc092407f8006 0x216001818e8107 0x155a043c0030831) (w 0xc11040898006 0x23e0018818811b 0x17ea049c003032d 0xc30440958006)))) (q (q (q (w 0x2660018264812f 0x191204dc00303c5 0xc1f0409f8006 0x28e00186628143) (w 0x184a052c0030d11 0xc0f640a78006 0x2ce00181e68153 0x35205cc00304d9)) (q (w 0xc01a40bf8006 0x31e001825e806b 0x4aa065c0030451 0xc01040cf8006) (w 0x34e001821e8043 0x6b206ac0030251 0xc08a40d98006 0x37e001816c81bb))) (q (q (w 0x7a048c0030121 0x13418c40038006 0x9141298188803f 0x38e13f867d0b82) (w 0x2fa076c0c710f1 0x2e402540ef8196 0x3d6147878a81e3 0x43c169806305c1)) (q (w 0x74a031c5850172 0x17a42f680e711f2 0x17942ee87dd09ba 0x1dd432a814301e6) (w 0x8440c282430fb2 0xfe435286950d3e 0xa3c29385d10c92 0x27d436482330d8e)))))) (q (q (q (q (q (w 0x3ec36786dd0dae 0x39e0038467008a 0x4e4052805102e1 0x10410882410362) (w 0x17441fc86a5037a 0x1b1c14785270c92 0x1b7436b89f50d92 0x11407d80e70d9e)) (q (w 0x154368800708ce 0x39e295892e8083 0xfe433e853f13e9 0x10436f40f3800e) (w 0x1b74364828f01e6 0x1b4c36d86cf0da2 0x1e8c00540418daa 0x6d41ab40f3812e))) (q (q (w 0x223c03e80a701e6 0x1e43634005800a 0x1436f854d0b5a 0x1c14786d70a4e) (w 0x1b4436986dd0d9e 0x1b4c2a186d50082 0x174401780548083 0x1c36b84fb0f9a)) (q (w 0x1b4c36e80410d9e 0xbe36985430da2 0x3c2020c1b10db5 0x3e606580f180f6) (w 0x2842b6858f0995 0xf92050c007010a 0x354050839112f2 0x1441d5804b0092)))) (q (q (q (w 0x32c04280a50f7a 0x32c0c140fb812e 0x77406a816a81fb 0xef405040d58196) (w 0x22a418a40a181aa 0x15b448483910d7e 0x1ef429f86d90096 0x1b241fc80a5012e)) (q (w 0x35426580a1000a 0x3ec01f80fd0db6 0x2c36482a101ee 0x4fc04b800500a2) (w 0x21405280f90d8e 0x1c36780cb0dbe 0x7942c780d88097 0x33c03b40a1810a))) (q (q (w 0x1de05280a70016 0x10a025c5430095 0x158412080a500a2 0xd9436d87650362) (w 0x1d8c01b875b0d72 0x25c1e4854d07f2 0x4c0208332806f 0x107436c89f50646)) (q (w 0x3cc29f81b507de 0x29403b80510f7a 0xce2009c007012e 0x2e053800b0102) (w 0x2bc0a780670f21 0x4c047800b009a 0x156407c86d70196 0x4e00380970096))))) (q (q (q (q (w 0x32c00980370d91 0x3e436386d70a4e 0x1c2a186cf0096 0x1b22009c6d5005e) (w 0x11436f876300f2 0x152434a87750d8e 0x1c36b85270916 0x174c0a08054805f)) (q (w 0x1b2201bc3f90542 0x1b5c2458037000a 0x46424d4005800e 0xfbc36c88d90896) (w 0x2c01387a30a7e 0x1a543ba87d9012e 0x12f4293848b0a92 0x15341e4855d113a))) (q (q (w 0xdc36480050dbe 0x1a5c3b2802f0186 0x1b5c24585270a92 0x1b540098239000e) (w 0x179a002c6dd0da6 0x12005c25d0496 0x1b62002c6d30a6a 0x1c36886d700ca)) (q (w 0x9e13d86de8027 0x424002402f800a 0x31c0fe89da806f 0x10601b86df0db6) (w 0x207405e83770035 0x26404f809303ae 0x1b1a00dc00700f6 0x39c36340438792)))) (q (q (q (w 0x1d94025c0070dae 0x141f9893d0d72 0x31c2ac801b0086 0xdc36d86d103fa) (w 0x26b401b401b8082 0x236c40d401b8036 0xa3c10b87f50742 0x7439440418282)) (q (w 0x1c36b40438e4e 0x1d40c8813480ab 0x5044f380970482 0x1b6c36c8587094a) (w 0x3fc00385330ae2 0x1161f980450d8e 0x1fdc03f80230ad5 0x29c36d8587094a))) (q (q (w 0x2343fb86da8047 0x1436f8023008a 0x11636880370036 0x1b64225847f0081) (w 0x1b0430280070dae 0xfcc4d68533127a 0x11401b801b000a 0x3401b401b8da2)) (q (w 0x6f44ee400d8036 0x14c17a81710632 0xb4433386c31122 0x242409c867f0d76) (w 0x86c269802d073a 0x31c29983f30db2 0xd4423d86d1051e 0x14006803700aa))))))) (q (q (q (q (q (q (w 0xdc299800d0026 0x25200dc037135a 0x13ec36f80850b16 0x34017800700d6) (w 0x7c03b402d8036 0x90417a83650436 0x182c23d8151121e 0x1b5c1a884b102ae)) (q (w 0x1ac003854d07e6 0x34002802d006e 0x1c2a002c6d50036 0x1ec05d400d890a) (w 0x11f429381548037 0xa60148004803f 0xffc071801f0b7d 0x170433e88a1069a))) (q (q (w 0x1dd432d82950c92 0x1a8430b88b90d2a 0x152434b87650372 0xb602a854d0a4e) (w 0x66c109801f0049 0x1a84302802d01c2 0x1a5c3b281b90cb6 0x1dd449e828f0a9a)) (q (w 0x15429385490d2a 0x9606086ce803f 0x12016c0a710e9 0x31411b402f8036) (w 0x1a4c13f82b5006f 0x1b1c02582550796 0x1f643ba8187005e 0x1b241fd86170eca)))) (q (q (q (w 0x19f435086970d2a 0x1542938549003e 0x21c06986cf051e 0x7e014803b0a9a) (w 0x88c180816510e1 0x27d403880a30f5e 0x7e0038005003e 0xe6c37a8619016d)) (q (w 0x186401786c88083 0x152434a87750076 0x1a4c01b893a805f 0xf2c34b828f127a) (w 0x1a8430b82550392 0xde2a486950eea 0x12c01b80210d9d 0x15340dc802f0d8e))) (q (q (w 0x152434b87650076 0xbe01480550a4e 0x3bc364883d0049 0x1dd4017803b0da2) (w 0x15429385490d2a 0x143a012c029000a 0x2f4272822302c6 0x28c00b80930f5e)) (q (w 0x15641c1807100fa 0x1c23c803b13ea 0xa4002801f004a 0x40c36f40178dba) (w 0xa200fc39b084a 0x100402d40258076 0x152434a8775127a 0xa402a85270916))))) (q (q (q (q (w 0x77a017c07b0d9e 0x1b3c363800d04aa 0x1d943508617005e 0x152434a87750d2e) (w 0xa402a85270916 0x3600b80250042 0x34014801f0009 0x8cc2cc810a805f)) (q (w 0xdc05f86d0806f 0x14367883d0d92 0x122c2a486950eea 0xa402a8527002e) (w 0x1b4200bc00d005e 0x3400b80050182 0x1d40cc8134801b 0x1c03d80db0006))) (q (q (w 0x3600686dc8007 0x21d200bc00501da 0x134406840238046 0x8c36f81950a9a) (w 0x23436c847f12ca 0x15443c8383094a 0x1400685930a66 0x3200bc007002e)) (q (w 0x15aa006c0170116 0xaa436f401780fe 0x1b6a00fc01f0086 0x1714041400d801a) (w 0xbe00c80238b4e 0x147c00081490fe9 0x9bc45884530046 0x24ec302865b0eca)))) (q (q (q (w 0x94c350869709b6 0x15242e0867d048a 0x12c424384e100de 0x3d4292854d0052) (w 0x1541478025001a 0x91443280728003 0x185c3428643058e 0xd1426d83ef07f6)) (q (w 0x170433e86a10d3a 0x4246890b0396 0x166c0148005051e 0x156400684fb057e) (w 0x62b88547004a 0x1dd403d80bb0081 0x15240378695105a 0x1400086b70b56))) (q (q (w 0x3427d85250052 0x8400380250ab2 0x1b2400d86c68003 0x143678493107a) (w 0x1dd400680250052 0x15424385490d2a 0x6e0128525001a 0x124c36880b30d8d)) (q (w 0x121c2a4801b0002 0x94292800d00aa 0x324066819c8003 0x1b7200dc029001a) (w 0xcec36e4023818e 0x8e00280010046 0x54c184814d0525 0x3427d8571047a)))))) (q (q (q (q (q (w 0x642d04025809a 0x2741be84550c7a 0x235c302865b06e6 0x51c36086b9039e) (w 0x1094147889306ce 0x12c4295854d000a 0xbe422584d305ce 0x1b3c014800d10d6)) (q (w 0x8e01186df00aa 0x8a01bc0010db9 0x3401b835108f6 0x44002402380aa) (w 0x14cc009808c8077 0x153400a4013801a 0x14cc009833b0dbe 0x1415f84fb006e))) (q (q (w 0x15400680230912 0x21d42c480168027 0x5600283dd0466 0x1b7c13e80c70675) (w 0x210200bc001000a 0x3426984c5005e 0x235c2de80348047 0xa0c1a781470d72)) (q (w 0x1e1c01181bd05ae 0x90400d824b04ba 0x1c9c0658005084a 0xa417384b10a56) (w 0x1cec23d81c30896 0x4c00b854d001a 0xbe00380010e32 0x83c3ec83a30c61)))) (q (q (q (w 0x182c13886a70d5a 0xbc020c8990156 0x34269847b0896 0x14ac38c854d0052) (w 0x4c00b80010e76 0x9403b402f800e 0x1bbc01787430482 0x4c39380cb01e2)) (q (w 0x29c1ca40438002 0xc042778068808b 0x1143b7843b0f5e 0x23c0538005035e) (w 0x1bfc08f802500ee 0x1a9c3ba883d0f0e 0xbc3a180431132 0x1421280f10dde))) (q (q (w 0x1c6439d8017001a 0x439380cb0052 0x182a012c0070026 0xa400684050036) (w 0x5a420880ea8037 0x259401f803d029e 0x15c410d804d02e2 0xbe0028025018e)) (q (w 0xbc02481bd10b9 0x12c429584d300ee 0x4c00b800d0e46 0xbe0038025018e) (w 0x134c2a680410051 0x112c006847b0a56 0x5c421f8846807b 0x31c10d804d0a96))))) (q (q (q (q (w 0x1dc01181bd005e 0xf4120824b04ba 0x1b9c0e1801b0dee 0x14ac258803b08f6) (w 0x3400b854d0e46 0x4c0128005018e 0x9400281fb000e 0x5c0fd8724802f)) (q (w 0x1401285330026 0x5c0fd870c802f 0x5e0128013000a 0x9f405880150675) (w 0x4c00080050dbe 0x43c0014015802e 0x24ea001c0b907be 0xa6442b88b705be))) (q (q (w 0x112c0e186150d06 0x134c0a081570702 0xd44244852b0962 0x153400b80290dae) (w 0x1c01b800d002a 0x1741178156802b 0x14cc03585970e2a 0x5438c870d0e26)) (q (w 0x142128013002e 0x1c0008029001a 0x16174802a8003 0x60008537006d) (w 0x14ec369400d8dc2 0x560138013801a 0xb8c3e9837d0db5 0xc8c1ef83990dc2)))) (q (q (q (w 0xeb442587ef0daa 0x196c00a800100f6 0x15423e85d10d2e 0x1b436340178026) (w 0xf2c291401b851a 0x19ec27b80190a9e 0x1b6c25881b71232 0x106c12a8107046a)) (q (w 0x6c37086c90d8e 0x1d9432d852b0ab2 0x174434a87d90d2e 0x1b54000800708fa) (w 0x4c00a8017075a 0x5636e86cf00aa 0x9a200bc01d0025 0x5600a801b8002))) (q (q (w 0x54011c5390db1 0x14c40064015801a 0xbac48c4015802a 0x96258837d036e) (w 0x36402680df0559 0x32c0d880dd00ee 0x4a014c1e50b06 0x282015c6dd075a)) (q (w 0x144179402f8136 0x103c21b83230146 0x41c0d882cf082e 0xa400a87210b02) (w 0x1b4c00e802b0db6 0x12014c00d0a76 0x6c41c1868d082e 0x1c9c0178009020e))))))))) (q (q (q (q (q (w 0x1cd429c800d002a 0xac00680290e92 0x1d9425c8034800b 0xbe00a86d08053) (w 0x32c00680630da9 0xde01586d4806b 0x13fa00fc01f00bd 0xf2c29188f109aa)) (q (w 0x118400c80290786 0x149422587091232 0x1f6434b865b0962 0x174434e86850d2a) (w 0x2b4091868f090e 0x1c000853b01ae 0x1641b783308033 0xa201dc4b70796))) (q (q (w 0x196c01284610796 0xb8c3eb403d8896 0x50c14e8218807f 0x181401f802909ce) (w 0x12c41be803d0cd6 0x8c03087650cb6 0x259434640299062 0xab428084d10af6)) (q (w 0x23342f28181038e 0x17a432f800b0d5e 0xf0c1e58025063a 0x12c424385250b0a) (w 0xb8c1c9400b836e 0xea01ec37d004b 0x12e444e85bf004a 0xf432f865d0d5e)))) (q (q (q (w 0xedc3584025836e 0x153c05a83fd1012 0xe44054403b8716 0x1dc0268303062a) (w 0x10f43d784f1011e 0x1184005803b004a 0x1b0c24385250896 0x8c02780cb0072)) (q (w 0x26f401486650d02 0x1614363804f0216 0x6402a84870a4a 0xd401b801f0d9e) (w 0x140158015005e 0xea002c00d0a76 0x1436e400b8786 0x56072800c800b))) (q (q (w 0x2714006853d0009 0x14c401b40058002 0x1d540984019801a 0x7e002825505e2) (w 0x85c268828301d1 0x1b6441881410062 0x7c36885390216 0x160436780110d8e)) (q (w 0x181430b8695004e 0x149c24585490d42 0x1b7400486d30dae 0x14f400380050a62) (w 0x2600c800d0db6 0x122424185330e6d 0x4600380051106 0x22419b89430acd))))) (q (q (q (w 0x15f41ee897d005a 0xd94007401f800e 0x12c41be89bf05c6 0x196c34286d70d9e) (w 0x1b7c48586970d3a 0x119c13c8011003e 0x4002854709f6 0x834048400f800e)) (q (w 0xafc004800d001e 0x46c145400f8032 0x1b1c12a850d0586 0x26bc1a386c90202) (w 0x1b3c25882730066 0x1d9400986850dae 0x1a8434b869d0c2e 0x1b7c0e580111216))) (q (q (w 0x400280170f8e 0x640048021000e 0x600a800d001e 0xe00280030da1) (w 0x11c08d825d00ad 0x1b0c1a3850506de 0x444418800b039a 0x13c2c2810b137a)) (q (w 0x13ec00186c70da2 0x109400e86df0962 0x1a1435086050d2e 0x1b4c01b85490d3a) (w 0x24008800d0a76 0x436b86dd0a4e 0x1b3a000c007000a 0x3429880010036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h100 h106 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1328,Z2399,Z3575⟩,⟨(R (R Z455 u89 89) u105 105),Z1550,Z2652,Z3827⟩,⟨Z797,(R u100 Z1797 100),(R Z2881 u64 64),Z3979⟩,⟨Z1076,(R u100 Z2050 100),Z3298,Z1076⟩⟩,⟨⟨(R u65 Z68 65),Z1424,Z2426,Z3641⟩,⟨Z530,Z1572,Z2688,Z3864⟩,⟨Z901,(R u101 Z1895 101),(R u57 Z2928 57),Z4070⟩,⟨Z1129,(R u44 Z2179 44),Z3319,Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R Z2482 u108 108),Z3725⟩,⟨(R Z666 u69 69),Z1608,(R Z2778 u53 53),Z3886⟩,⟨Z945,Z1958,(R u123 (R u121 Z3040 121) 123),Z4150⟩,⟨Z1189,Z2333,Z3460,Z1189⟩⟩,⟨⟨Z309,Z1529,(R (R Z2589 u113 113) u122 122),Z3783⟩,⟨Z731,Z1658,(R Z2829 u53 53),(R (R Z3939 u12 12) u76 76)⟩,⟨(R Z1015 u28 28),(R u101 Z2000 101),(R Z3181 u64 64),(R Z1015 u28 28)⟩,⟨Z1222,Z2369,Z3521,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1339 u89 89) u122 122),Z2404,Z3608⟩,⟨(R (R Z481 u12 12) u42 42),Z1557,Z2660,Z3832⟩,⟨Z812,(R u100 Z1801 100),Z2903,Z4030⟩,⟨(R u21 Z1081 21),Z2057,Z3302,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1431,Z2437,Z3651⟩,⟨Z550,Z1580,(R u100 Z2692 100),Z3874⟩,⟨Z920,(R u37 Z1908 37),(R u57 Z2950 57),Z4077⟩,⟨(R u21 Z1140 21),(R u123 Z2215 123),Z3325,(R u21 Z1140 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1507,(R Z2487 u108 108),Z3735⟩,⟨Z681,(R (R Z1632 u28 28) u64 64),Z2797,(R (R Z3919 u12 12) u76 76)⟩,⟨(R Z959 u17 17),(R u37 Z1969 37),(R (R (R Z3074 u28 28) u59 59) u64 64),Z4162⟩,⟨Z1199,Z2345,Z3491,Z1199⟩⟩,⟨⟨Z346,Z1536,Z2601,Z3789⟩,⟨Z751,(R u106 (R u100 Z1749 100) 106),Z2840,Z3951⟩,⟨Z1032,Z2021,(R (R Z3206 u122 122) u125 125),Z1032⟩,⟨(R u57 Z1239 57),(R u106 Z2374 106),Z3528,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1363 u28 28) u59 59),Z2412,Z3615⟩,⟨Z502,Z1561,(R Z2672 u36 36),Z3841⟩,⟨Z823,(R u100 Z1856 100),Z2910,Z4056⟩,⟨(R u85 Z1103 85),(R u106 Z2161 106),Z3306,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1441 u76 76),(R u44 Z2448 44),Z3668⟩,⟨(R Z559 u76 76),Z1585,Z2764,Z3878⟩,⟨Z929,Z1931,(R u123 (R u121 Z3026 121) 123),Z4126⟩,⟨(R u21 Z1144 21),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3337,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1513,Z2560,Z3756⟩,⟨Z694,Z1648,Z2806,(R (R Z3925 u12 12) u76 76)⟩,⟨Z970,Z1983,(R u57 Z3112 57),Z4166⟩,⟨Z1203,Z2358,Z3505,Z1203⟩⟩,⟨⟨Z405,Z1540,(R Z2616 u59 59),Z3816⟩,⟨Z777,(R u106 Z1755 106),Z2852,Z3960⟩,⟨Z1040,Z2031,Z3211,Z1040⟩,⟨(R u57 Z1251 57),Z2385,Z3563,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1367 u59 59),Z2417,Z3620⟩,⟨(R Z506 u76 76),Z1566,(R u100 Z2683 100),Z3860⟩,⟨Z894,(R (R u100 Z1869 100) u108 108),(R u57 Z2923 57),Z4062⟩,⟨(R u85 Z1108 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3310,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),Z2469,Z3677⟩,⟨Z645,Z1589,Z2768,Z3882⟩,⟨Z936,(R u101 Z1936 101),(R u123 (R u121 Z3036 121) 123),Z4144⟩,⟨(R u85 Z1170 85),(R u101 Z2304 101),Z3412,(R u85 Z1170 85)⟩⟩,⟨⟨Z262,Z1518,Z2567,Z3775⟩,⟨Z709,Z1654,Z2814,(R (R Z3933 u12 12) u76 76)⟩,⟨Z993,(R u101 Z1995 101),Z3158,Z993⟩,⟨Z1216,Z2365,Z3512,Z1216⟩⟩,⟨⟨(R u1 Z415 1),Z1544,Z2647,Z3821⟩,⟨Z785,Z1785,(R Z2858 u117 117),Z3973⟩,⟨(R u85 Z1060 85),(R u100 Z2044 100),(R (R Z3236 u59 59) u64 64),(R u85 Z1060 85)⟩,⟨(R Z1311 u28 28),Z2392,Z3569,(R Z1311 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1336 u89 89) u122 122),Z2400,Z3577⟩,⟨Z459,Z1553,Z2654,Z3828⟩,⟨Z805,(R u100 Z1798 100),(R Z2884 u64 64),Z3980⟩,⟨(R u21 Z1077 21),(R u100 Z2054 100),Z3299,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1425,Z2434,Z3642⟩,⟨Z531,Z1573,(R u100 Z2689 100),Z3866⟩,⟨Z903,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u57 Z2929 57) u59 59),Z4071⟩,⟨(R u21 Z1130 21),Z2181,Z3321,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1503,(R Z2483 u108 108),Z3726⟩,⟨Z671,(R (R Z1628 u28 28) u64 64),Z2790,(R (R Z3895 u12 12) u76 76)⟩,⟨Z954,(R u37 Z1959 37),(R u123 (R u121 Z3041 121) 123),Z4151⟩,⟨Z1190,Z2339,Z3467,Z1190⟩⟩,⟨⟨Z331,Z1530,(R (R Z2591 u113 113) u122 122),Z3784⟩,⟨Z734,Z1712,(R Z2832 u53 53),Z3940⟩,⟨Z1016,Z2009,(R Z3182 u64 64),Z1016⟩,⟨Z1223,Z2371,Z3522,Z1223⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1340 u122 122),Z2406,Z3610⟩,⟨Z491,Z1558,Z2662,Z3833⟩,⟨Z813,Z1809,Z2906,Z4042⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z3303,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1433,Z2439,Z3661⟩,⟨Z551,Z1582,(R u100 Z2693 100),Z3875⟩,⟨Z923,(R u37 Z1910 37),(R u57 Z2951 57),Z4078⟩,⟨(R u21 Z1141 21),(R (R Z2218 u105 105) u108 108),Z3327,(R u21 Z1141 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1510,(R u57 Z2490 57),Z3739⟩,⟨Z684,Z1637,(R Z2802 u117 117),(R (R Z3922 u12 12) u76 76)⟩,⟨(R Z962 u17 17),(R u37 Z1970 37),(R (R Z3104 u108 108) u122 122),Z4163⟩,⟨Z1200,Z2349,Z3495,Z1200⟩⟩,⟨⟨Z401,Z1537,Z2610,Z3792⟩,⟨Z772,(R u100 Z1750 100),Z2841,Z3953⟩,⟨Z1036,Z2025,(R (R Z3207 u122 122) u125 125),Z1036⟩,⟨(R u57 Z1242 57),Z2375,Z3540,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1364 u28 28) u59 59),Z2413,Z3616⟩,⟨(R u106 Z503 106),Z1562,(R Z2673 u36 36),Z3854⟩,⟨(R Z824 u76 76),(R (R u100 Z1865 100) u108 108),Z2911,Z4057⟩,⟨(R u85 Z1105 85),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3307,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1445 u76 76),(R Z2459 u64 64),Z3670⟩,⟨Z621,Z1586,Z2765,Z3879⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),(R u123 (R u121 Z3027 121) 123),Z4131⟩,⟨Z1154,Z2276,Z3339,Z1154⟩⟩,⟨⟨(R u100 Z186 100),Z1515,Z2562,Z3758⟩,⟨Z697,Z1649,Z2811,(R (R Z3930 u12 12) u76 76)⟩,⟨Z972,(R u101 Z1985 101),(R u57 Z3117 57),Z4167⟩,⟨Z1205,Z2359,Z3508,Z1205⟩⟩,⟨⟨Z406,Z1541,(R Z2618 u59 59),Z3817⟩,⟨Z779,(R u106 Z1758 106),(R Z2854 u117 117),Z3963⟩,⟨Z1041,(R Z2033 u36 36),(R (R Z3232 u59 59) u64 64),Z1041⟩,⟨Z1288,Z2388,Z3564,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1388 u89 89),Z2418,Z3632⟩,⟨Z512,Z1569,Z2684,Z3861⟩,⟨Z896,(R (R u100 Z1870 100) u108 108),(R u57 Z2925 57),Z4063⟩,⟨(R u85 Z1109 85),Z2170,Z3312,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1481 85),Z2475,Z3684⟩,⟨Z648,Z1596,Z2770,Z3883⟩,⟨Z941,(R u101 Z1937 101),(R u123 (R u121 Z3037 121) 123),Z4145⟩,⟨(R u85 Z1171 85),(R (R Z2325 u105 105) u125 125),Z3427,(R u85 Z1171 85)⟩⟩,⟨⟨Z284,Z1519,Z2579,Z3776⟩,⟨Z723,Z1655,Z2815,(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z1011 u28 28),(R u101 Z1996 101),Z3178,(R Z1011 u28 28)⟩,⟨Z1217,(R u106 Z2366 106),Z3515,Z1217⟩⟩,⟨⟨(R u65 Z434 65),Z1545,Z2648,Z3823⟩,⟨Z787,(R (R Z1787 u33 33) u36 36),Z2859,Z3974⟩,⟨(R u85 Z1062 85),Z2045,(R Z3261 u125 125),(R u85 Z1062 85)⟩,⟨(R Z1312 u28 28),Z2394,Z3570,(R Z1312 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1337 u89 89) u122 122),Z2401,Z3579⟩,⟨Z465,Z1554,Z2656,Z3829⟩,⟨Z806,(R u100 Z1799 100),(R Z2885 u64 64),Z4026⟩,⟨(R u21 Z1078 21),(R u100 Z2055 100),Z3300,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1427,Z2435,Z3644⟩,⟨Z532,Z1574,(R u100 Z2690 100),Z3868⟩,⟨(R Z904 u17 17),(R u37 Z1906 37),(R u57 Z2947 57),Z4072⟩,⟨(R u21 Z1131 21),Z2188,Z3322,(R u21 Z1131 21)⟩⟩,⟨⟨Z139,Z1504,(R Z2484 u108 108),Z3727⟩,⟨Z675,(R (R Z1629 u28 28) u64 64),Z2793,Z3917⟩,⟨Z956,(R u37 Z1960 37),(R u123 Z3050 123),Z4152⟩,⟨Z1197,Z2343,Z3488,Z1197⟩⟩,⟨⟨Z333,Z1532,(R Z2593 u122 122),Z3786⟩,⟨Z747,(R (R (R Z1734 u33 33) u36 36) u42 42),Z2838,Z3945⟩,⟨Z1023,Z2011,(R Z3184 u64 64),Z1023⟩,⟨Z1226,(R u106 Z2372 106),Z3524,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,Z2409,Z3613⟩,⟨(R u106 Z492 106),Z1559,Z2665,Z3835⟩,⟨Z818,(R Z1817 u97 97),Z2907,Z4050⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),Z3304,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1435,(R u44 Z2442 44),Z3663⟩,⟨Z555,Z1583,Z2695,Z3876⟩,⟨Z924,(R u37 Z1911 37),(R u57 Z2953 57),Z4124⟩,⟨(R u21 Z1142 21),(R u44 Z2229 44),Z3328,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1511,Z2541,Z3742⟩,⟨Z687,Z1639,(R Z2803 u117 117),(R (R Z3923 u12 12) u76 76)⟩,⟨Z967,(R u37 Z1972 37),(R u57 Z3106 57),Z4164⟩,⟨Z1201,(R Z2351 u42 42),Z3500,Z1201⟩⟩,⟨⟨Z402,Z1538,Z2613,Z3793⟩,⟨Z775,(R u106 (R u100 Z1752 100) 106),Z2842,Z3954⟩,⟨Z1037,Z2026,(R (R Z3209 u122 122) u125 125),Z1037⟩,⟨(R u57 Z1245 57),Z2379,Z3546,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1365 u28 28) u59 59),Z2415,Z3618⟩,⟨(R u106 Z504 106),Z1563,(R u100 Z2676 100),Z3858⟩,⟨(R Z825 u76 76),(R (R u100 Z1866 100) u108 108),(R u57 Z2915 57),Z4058⟩,⟨(R u85 Z1106 85),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3308,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),Z2464,Z3672⟩,⟨Z622,Z1587,Z2766,Z3880⟩,⟨(R Z932 u81 81),(R u101 Z1933 101),(R u123 (R u121 Z3028 121) 123),Z4138⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3341,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1516,Z2563,Z3762⟩,⟨Z698,Z1651,Z2812,(R (R Z3931 u12 12) u76 76)⟩,⟨Z989,(R u101 Z1986 101),(R u57 Z3118 57),Z989⟩,⟨Z1213,(R u106 Z2361 106),Z3509,Z1213⟩⟩,⟨⟨(R u1 Z408 1),Z1542,(R Z2619 u59 59),Z3818⟩,⟨Z780,Z1765,(R Z2855 u117 117),Z3965⟩,⟨(R u21 Z1044 21),(R u100 Z2042 100),(R (R Z3233 u59 59) u64 64),(R u21 Z1044 21)⟩,⟨(R Z1309 u28 28),Z2389,Z3566,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1421,Z2421,Z3635⟩,⟨Z528,Z1570,(R u100 Z2685 100),Z3862⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2926 57),Z4064⟩,⟨(R u85 Z1110 85),(R u44 Z2175 44),Z3317,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1487 85),Z2476,Z3690⟩,⟨Z657,Z1601,Z2771,Z3884⟩,⟨Z943,(R u101 Z1938 101),(R u123 (R u121 Z3038 121) 123),Z4146⟩,⟨Z1182,Z2329,Z3441,Z1182⟩⟩,⟨⟨Z288,Z1520,Z2580,Z3778⟩,⟨Z724,Z1656,Z2823,(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z1013 u28 28),(R u101 Z1997 101),(R Z3179 u64 64),(R Z1013 u28 28)⟩,⟨Z1219,(R u106 Z2367 106),Z3517,Z1219⟩⟩,⟨⟨(R u65 Z437 65),Z1546,Z2649,Z3825⟩,⟨Z791,(R (R Z1788 u33 33) u36 36),Z2863,Z3977⟩,⟨(R u85 Z1066 85),(R u100 Z2048 100),Z3293,(R u85 Z1066 85)⟩,⟨(R Z1314 u28 28),Z2395,Z3572,(R Z1314 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1338 u89 89) u122 122),Z2402,Z3591⟩,⟨Z476,Z1556,Z2658,Z3830⟩,⟨Z807,(R u100 Z1800 100),Z2899,Z4027⟩,⟨(R u21 Z1080 21),(R u100 Z2056 100),Z3301,(R u21 Z1080 21)⟩⟩,⟨⟨Z88,Z1429,(R u44 Z2436 44),Z3645⟩,⟨(R Z534 u12 12),Z1579,Z2691,Z3873⟩,⟨(R Z906 u17 17),(R u37 Z1907 37),(R u57 Z2948 57),Z4076⟩,⟨(R u21 Z1133 21),(R Z2196 u59 59),Z3323,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,Z1506,(R Z2486 u108 108),Z3729⟩,⟨Z678,(R (R Z1631 u28 28) u64 64),Z2794,(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z957 u17 17),(R u37 Z1961 37),Z3052,Z4153⟩,⟨Z1198,Z2344,Z3489,Z1198⟩⟩,⟨⟨Z343,Z1533,Z2594,Z3787⟩,⟨Z748,(R (R Z1735 u33 33) u36 36),Z2839,Z3946⟩,⟨Z1029,Z2019,(R (R Z3205 u122 122) u125 125),Z1029⟩,⟨Z1227,(R u106 Z2373 106),Z3525,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1352,Z2411,Z3614⟩,⟨(R u106 Z495 106),Z1560,(R Z2668 u36 36),Z3837⟩,⟨Z819,(R u100 Z1851 100),Z2908,Z4055⟩,⟨Z1102,(R u57 Z2083 57),Z3305,Z1102⟩⟩,⟨⟨(R u1 Z102 1),Z1438,(R u44 Z2446 44),Z3665⟩,⟨Z556,Z1584,Z2753,Z3877⟩,⟨Z927,(R u37 Z1913 37),(R u57 Z2955 57),Z4125⟩,⟨(R u21 Z1143 21),(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3331,(R u21 Z1143 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1512,Z2554,Z3752⟩,⟨Z690,Z1644,(R Z2804 u117 117),(R (R Z3924 u12 12) u76 76)⟩,⟨Z968,(R u37 Z1974 37),(R u57 Z3111 57),Z4165⟩,⟨Z1202,(R u106 Z2356 106),Z3501,Z1202⟩⟩,⟨⟨Z404,Z1539,(R Z2615 u59 59),Z3797⟩,⟨Z776,(R u106 (R u100 Z1753 100) 106),Z2851,Z3958⟩,⟨Z1038,Z2027,(R Z3210 u122 122),Z1038⟩,⟨(R u57 Z1248 57),Z2382,Z3551,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u59 59),Z2416,Z3619⟩,⟨(R u106 Z505 106),Z1565,(R u100 Z2679 100),Z3859⟩,⟨Z883,(R (R u100 Z1868 100) u108 108),(R u57 Z2918 57),Z4061⟩,⟨(R u85 Z1107 85),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3309,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1470,Z2465,Z3674⟩,⟨(R Z643 u5 5),Z1588,Z2767,Z3881⟩,⟨(R Z934 u81 81),(R u101 Z1934 101),(R u123 (R u121 Z3029 121) 123),Z4141⟩,⟨(R u85 Z1159 85),Z2299,Z3351,(R u85 Z1159 85)⟩⟩,⟨⟨Z261,Z1517,Z2565,Z3763⟩,⟨Z700,Z1653,Z2813,(R (R Z3932 u12 12) u76 76)⟩,⟨Z990,(R u101 Z1987 101),(R u57 Z3124 57),Z990⟩,⟨Z1215,(R u106 Z2362 106),Z3510,Z1215⟩⟩,⟨⟨(R u1 Z411 1),Z1543,(R Z2643 u113 113),Z3820⟩,⟨Z781,Z1782,(R Z2856 u117 117),Z3966⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2043 100),(R (R Z3234 u59 59) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1310 u28 28),Z2390,Z3568,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1422,Z2424,Z3639⟩,⟨Z529,Z1571,(R u100 Z2687 100),Z3863⟩,⟨Z898,(R u101 Z1889 101),(R u57 Z2927 57),Z4069⟩,⟨(R u85 Z1111 85),(R u44 Z2177 44),Z3318,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1496 u89 89) u125 125),Z2481,Z3716⟩,⟨(R Z665 u69 69),Z1606,(R Z2776 u53 53),Z3885⟩,⟨Z944,(R u101 Z1939 101),(R u123 (R u121 Z3039 121) 123),Z4147⟩,⟨Z1187,Z2332,Z3456,Z1187⟩⟩,⟨⟨(R Z298 u69 69),Z1527,(R (R Z2588 u113 113) u122 122),Z3780⟩,⟨Z730,Z1657,Z2824,(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z1014 u28 28),(R u101 Z1998 101),(R Z3180 u64 64),(R Z1014 u28 28)⟩,⟨Z1221,(R u106 Z2368 106),Z3519,Z1221⟩⟩,⟨⟨(R u65 Z443 65),Z1547,Z2651,Z3826⟩,⟨Z793,(R u100 Z1796 100),(R Z2880 u64 64),Z3978⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2049 100),Z3297,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1326,Z2398,Z3574,Z1326⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
