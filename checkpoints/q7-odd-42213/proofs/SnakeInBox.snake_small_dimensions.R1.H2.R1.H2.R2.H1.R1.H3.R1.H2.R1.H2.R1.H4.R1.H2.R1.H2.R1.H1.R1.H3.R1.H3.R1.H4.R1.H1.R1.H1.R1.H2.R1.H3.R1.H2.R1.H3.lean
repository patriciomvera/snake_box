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
private def s2716181 : Store4 := (node (node (node (node (node (lf 286725) (lf 62125695672361) (lf 69825364353055) (lf 3408241)) (node (lf 87420906365063) (lf 33538661785629) (lf 1958123) (lf 105563719991326)) (node (lf 8117414157133615939732) (lf 1679557) (lf 68726792364093) (lf 138550545711156)) (node (lf 8412490009117514285188) (lf 62128917192781) (lf 3375413) (lf 16913358972))) (node (node (lf 4630585349) (lf 132504104607913) (lf 123709890896033) (lf 3187075)) (node (lf 10403111059) (lf 139101174472861) (lf 62129856897071) (lf 442403)) (node (lf 18144022470673) (lf 127557309087940) (lf 1720444884832075870) (lf 123158187999296)) (node (lf 128104984289445) (lf 6107586579) (lf 3408193) (lf 128104984289445))) (node (node (lf 4764852231) (lf 103916265447573) (lf 129757943210180) (lf 10939924496)) (node (lf 810733704834072708) (lf 69823216607263) (lf 141303419363505) (lf 16107044899)) (node (lf 88521357631633) (lf 1053962173398220994) (lf 3252619) (lf 1925315)) (node (lf 1925295) (lf 14967087323) (lf 3260747) (lf 1925295))) (node (node (lf 9740061023700435124228) (lf 12886417576) (lf 62129454243881) (lf 105563585773596)) (node (lf 32437673631771) (lf 141300197728433) (lf 679987) (lf 15771959336)) (node (lf 417827) (lf 1695823) (lf 3490079) (lf 15033417824)) (node (lf 12684992653) (lf 139103053766813) (lf 3514795) (lf 12684992653)))) (node (node (node (lf 1204357) (lf 62125695639569) (lf 15101321423) (lf 3539313)) (node (lf 927837191354310790) (lf 95507501207548606221221916) (lf 62129722662957) (lf 125354929586206)) (node (lf 86441664369572614550798358) (lf 15369609413) (lf 14020088513050138345532) (lf 1597494)) (node (lf 30239321546759) (lf 16174948559) (lf 3506485) (lf 16107159664))) (node (node (lf 11074084997) (lf 8855301943827497320616) (lf 1153045214564941984) (lf 3416479)) (node (lf 3556941843) (lf 9298023808194401632412) (lf 69826438291503) (lf 1597475)) (node (lf 4362346527) (lf 127557309071496) (lf 14093884496544365527102) (lf 131954281152576)) (node (lf 8560118009301034123428) (lf 1802388) (lf 3195205) (lf 8560118009301034123428))) (node (node (lf 10134560903) (lf 103366442524820) (lf 1062977070777794724) (lf 123154966773776)) (node (lf 3691175943) (lf 105015844126878) (lf 9445818464107210014928) (lf 16912449571)) (node (lf 123705863954577) (lf 6241755205) (lf 3416479) (lf 1597560)) (node (lf 3288703013) (lf 1810525) (lf 3178833) (lf 3288703013))) (node (node (lf 11342520453) (lf 12685107355) (lf 66527500738601) (lf 125354795368476)) (node (lf 102815008792731) (lf 9445602264933595545760) (lf 8121131061) (lf 11275321384)) (node (lf 1351717) (lf 5436465167) (lf 3408169) (lf 15301804132)) (node (lf 7449485359) (lf 139103322218701) (lf 3391845) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 106114751783081) (lf 14966972575) (lf 3252619)) (node (lf 7674638256168252850312) (lf 139101174472891) (lf 68726792429613) (lf 131951999451166)) (node (lf 122606218076311) (lf 1695943) (lf 139104127525053) (lf 876598)) (node (lf 56628540137479) (lf 15101206733) (lf 3424567) (lf 56628540137479))) (node (node (lf 13221601413) (lf 3959873587) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 3556941829) (lf 35738356211743) (lf 1974385) (lf 15033720928)) (node (lf 2214830097) (lf 1679555) (lf 141303419248833) (lf 15033172035)) (node (lf 8560118009301034107016) (lf 1826967) (lf 3162439) (lf 8560118009301034107016))) (node (node (lf 11208417415) (lf 34638307581975) (lf 13208364209916567371814) (lf 138548129792016)) (node (lf 188437) (lf 1441187619047604256) (lf 9445818464106941382832) (lf 98967321215016)) (node (lf 123708011454621) (lf 14832771277) (lf 3178761) (lf 1597566)) (node (lf 7315234853) (lf 53332555702301) (lf 3211609) (lf 7315234853))) (node (node (lf 86321394720901) (lf 68723839311931) (lf 15638241449) (lf 10469965852)) (node (lf 981871590655615122) (lf 565315) (lf 206716307144808) (lf 13087703092)) (node (lf 55528894341157) (lf 7449731087) (lf 3162411) (lf 16107044966)) (node (lf 7449600047) (lf 16980353181) (lf 3539301) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 106114751766697) (lf 53332690051153) (lf 3449251)) (node (lf 1812111379) (lf 106115557138589) (lf 9298240007368015970476) (lf 11274616867)) (node (lf 8191210140627843072142) (lf 14027382921) (lf 139104060407996) (lf 16912449590)) (node (lf 10920940892388331929636) (lf 16175079633) (lf 3178813) (lf 10920940892388331929636))) (node (node (lf 1105927) (lf 11363716799950764785700) (lf 107598678076773038304280612) (lf 3473791)) (node (lf 12147925139) (lf 69823216705567) (lf 13577312605488510992432) (lf 1335398)) (node (lf 53330676293661) (lf 1794255) (lf 3162371) (lf 835651)) (node (lf 1532077) (lf 1794139) (lf 3342663) (lf 1532077))) (node (node (lf 1140924423) (lf 1396149973036613654) (lf 62129454243941) (lf 10940022812)) (node (lf 270345) (lf 141300197744825) (lf 958515) (lf 123156577386536)) (node (lf 1008911880453079196) (lf 13758931085) (lf 3490073) (lf 15772418144)) (node (lf 15906250925) (lf 15101305051) (lf 3244383) (lf 15906250925))) (node (node (lf 17043571204103) (lf 35738221977629) (lf 893035) (lf 10940039198)) (node (lf 85837127663781805736280084) (lf 1614019) (lf 8523833435) (lf 12080472116)) (node (lf 99517145063557) (lf 16040845519) (lf 3309867) (lf 16107044971)) (node (lf 16040468655) (lf 69825498701915) (lf 3457383) (lf 16040468655))))) (node (node (node (node (lf 286727) (lf 62126769446957) (lf 12913153249393756454942) (lf 3441009)) (node (lf 113809185431687) (lf 68723570810925) (lf 1941613) (lf 10603749406)) (node (lf 8117414157133615890572) (lf 15369609413) (lf 14020088513050675347548) (lf 12080627764)) (node (lf 8412526037914533249156) (lf 62128917192721) (lf 3391797) (lf 1925246))) (node (node (lf 2483200005) (lf 132503030800529) (lf 141302345474209) (lf 3219847)) (node (lf 84672462880915) (lf 139100905971885) (lf 69826572574799) (lf 1335350)) (node (lf 35736342749213) (lf 114362498449544) (lf 1720444884832075838) (lf 125357211287616)) (node (lf 101716168319113) (lf 1522266157645053970) (lf 3440961) (lf 101716168319113))) (node (node (lf 2617434119) (lf 101716973625493) (lf 129757943210148) (lf 9664118800)) (node (lf 1237015) (lf 106115691405471) (lf 141303419347153) (lf 16107462768)) (node (lf 106113677910173) (lf 5436448837) (lf 3293443) (lf 16107044931)) (node (lf 1532067) (lf 14832853147) (lf 3293515) (lf 1532067))) (node (node (lf 9731907719) (lf 4228358203) (lf 66527500754985) (lf 10469531676)) (node (lf 50029859676187) (lf 141300197728417) (lf 13651140117477859147826) (lf 131952670539816)) (node (lf 811043) (lf 5436465223) (lf 3522847) (lf 15301656676)) (node (lf 15906349229) (lf 15101305037) (lf 3539297) (lf 15906349229)))) (node (node (node (lf 1335429) (lf 62126769446929) (lf 15101321375) (lf 3359091)) (node (lf 44533509398543) (lf 95509714830349899919622172) (lf 68727060930637) (lf 10604036126)) (node (lf 86441664369572614550765582) (lf 15369543813) (lf 114852565098911132447113276) (lf 15033172022)) (node (lf 56628540153895) (lf 14027448465) (lf 3522869) (lf 16912449656))) (node (node (lf 13221568645) (lf 8855234388183685070992) (lf 1153045214564843680) (lf 3441021)) (node (lf 29139004465171) (lf 1564735) (lf 132507191861423) (lf 1335363)) (node (lf 6509830175) (lf 745551) (lf 141304224686305) (lf 12885884992)) (node (lf 8560081976655523119240) (lf 1605780) (lf 3227973) (lf 8560081976655523119240))) (node (node (lf 13355786375) (lf 101167217803412) (lf 61029942616103) (lf 15771762704)) (node (lf 10671546515) (lf 1581121) (lf 9445818464107210014896) (lf 16912769148)) (node (lf 123708011454623) (lf 7315497029) (lf 3514795) (lf 16912449603)) (node (lf 4094042157) (lf 68725987057755) (lf 3227987) (lf 4094042157))) (node (node (lf 11342585993) (lf 12819325083) (lf 66528037642281) (lf 10469818396)) (node (lf 120407194837147) (lf 9445602264933327044768) (lf 8389566565) (lf 12080037940)) (node (lf 55528357437477) (lf 6375989319) (lf 3424553) (lf 138553766936676)) (node (lf 4228243495) (lf 139103322218653) (lf 3424613) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 132503030849705) (lf 1008928926708908190) (lf 3375481)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 139104396091621) (lf 10604183582)) (node (lf 8191075032088930599054) (lf 13893165191) (lf 140754468831452) (lf 1925174)) (node (lf 1384489) (lf 16174948557) (lf 3473719) (lf 1384489))) (node (node (lf 11074183301) (lf 3691405331) (lf 1876069) (lf 3383707)) (node (lf 29139004465157) (lf 69823350956087) (lf 62129856946225) (lf 15301640227)) (node (lf 4362346525) (lf 1794253) (lf 141304157569216) (lf 15033983072)) (node (lf 10994736881380318609442) (lf 14899789974) (lf 3211591) (lf 10994736881380318609442))) (node (node (lf 13355901063) (lf 1396149973036711974) (lf 13208337187768711561254) (lf 9664708624)) (node (lf 270359) (lf 1441187618913386528) (lf 9445818463007429755056) (lf 11274731560)) (node (lf 123708011454609) (lf 15906513101) (lf 3326223) (lf 125359358771296)) (node (lf 7315365933) (lf 68725987057693) (lf 3391835) (lf 7315365933))) (node (node (lf 112710479126669) (lf 33539064504349) (lf 16175145129) (lf 138548935098396)) (node (lf 981886983818403986) (lf 581699) (lf 8523849851) (lf 123157382692916)) (node (lf 55528894275589) (lf 14966989007) (lf 3195179) (lf 983142)) (node (lf 7449468943) (lf 139103053652125) (lf 3359079) (lf 7449468943)))) (node (node (node (lf 1089541) (lf 106114751766673) (lf 6510338129) (lf 3473785)) (node (lf 5570207763) (lf 139101174472885) (lf 9298226494919463764140) (lf 11275624488)) (node (lf 8191210140077751713934) (lf 15638077637) (lf 1153060608667254972) (lf 1032246)) (node (lf 10920940888539839889416) (lf 15101206673) (lf 3277117) (lf 10920940888539839889416))) (node (node (lf 1006706695) (lf 11363716799950764785684) (lf 107598678058756990325784612) (lf 3506559)) (node (lf 10537312389) (lf 34638307647519) (lf 13577312605488242360368) (lf 1925155)) (node (lf 4362346513) (lf 1925327) (lf 3187075) (lf 1597542)) (node (lf 1925293) (lf 6376104027) (lf 3162443) (lf 1925293))) (node (node (lf 2751537159) (lf 11437260579116744491030) (lf 66527500755045) (lf 92369446043676)) (node (lf 1261025489326342152) (lf 141300197744817) (lf 1007715) (lf 125355600674856)) (node (lf 1335331) (lf 15906611405) (lf 3522841) (lf 131956428636256)) (node (lf 12684992677) (lf 139103322218715) (lf 3318163) (lf 12684992677))) (node (node (lf 25840603766799) (lf 68723839311925) (lf 909419) (lf 92369580261406)) (node (lf 88521223397525) (lf 1630403) (lf 8523833403) (lf 15772057652)) (node (lf 125906229469349) (lf 8781650092566125265038) (lf 3326251) (lf 16108052592)) (node (lf 1450033) (lf 69825498701903) (lf 3539303) (lf 1450033))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416572945) (lf 15101321435) (lf 3457393)) (node (lf 113810124972175) (lf 68723570810909) (lf 68727060930661) (lf 13087522846)) (node (lf 1302559) (lf 1876165) (lf 14020088513050675347516) (lf 12885426230)) (node (lf 8412526040113556504708) (lf 12396716465226540220432) (lf 3424565) (lf 16107110512))) (node (node (lf 4630683653) (lf 132504104607889) (lf 1153045214564942032) (lf 3375485)) (node (lf 1220629) (lf 139100905971869) (lf 69826572574767) (lf 12885426211)) (node (lf 53328528793629) (lf 127556637982856) (lf 1720444884831944766) (lf 12885737536)) (node (lf 128105521225897) (lf 14832672917) (lf 3522881) (lf 128105521225897))) (node (node (lf 4764917767) (lf 103915996881045) (lf 127558718357668) (lf 105562780467216)) (node (lf 3691175955) (lf 106115691307167) (lf 141303419314353) (lf 983075)) (node (lf 123705863954589) (lf 6241787981) (lf 3326211) (lf 16107724912)) (node (lf 1925307) (lf 14967070875) (lf 3342667) (lf 1925307))) (node (node (lf 11342520455) (lf 4094124083) (lf 66528037642341) (lf 13087506460)) (node (lf 10404369013426366930962) (lf 141300197695649) (lf 8389599349) (lf 11275272232)) (node (lf 1351843) (lf 6376005711) (lf 3178789) (lf 15772450916)) (node (lf 3288719399) (lf 16980386013) (lf 3342691) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 91882494582086001678942224) (lf 123710025097375) (lf 3391859)) (node (lf 7674566190327676371080) (lf 106115557187765) (lf 68727060930605) (lf 10604077086)) (node (lf 88521357615255) (lf 1630279) (lf 14020088509751603462204) (lf 15301640246)) (node (lf 56627600613383) (lf 132506252353743) (lf 3359031) (lf 1032312))) (node (node (lf 10000375941) (lf 8855301943827497320592) (lf 1153045214430625952) (lf 3473789)) (node (lf 1946329093) (lf 35738356244535) (lf 131957436268718) (lf 1597603)) (node (lf 35736342749201) (lf 12175328519692063703106) (lf 141304224686273) (lf 138551351017536)) (node (lf 8560118005452542083208) (lf 14765555860) (lf 3293509) (lf 8560118005452542083208))) (node (node (lf 10134610055) (lf 103366241058964) (lf 61029808365607) (lf 131951059927056)) (node (lf 10671546503) (lf 1441187619047702576) (lf 8892402629997261095088) (lf 1032227)) (node (lf 106113677893777) (lf 100344827939109294114897932) (lf 3547567) (lf 16913031292)) (node (lf 7315267629) (lf 68725718605853) (lf 3277139) (lf 7315267629))) (node (node (lf 756683911430455428) (lf 104466222637210) (lf 16175145189) (lf 15771861020)) (node (lf 120407194820755) (lf 9445602263833815416992) (lf 8389566517) (lf 105565196386356)) (node (lf 55528894308389) (lf 7449731143) (lf 3457321) (lf 15301853284)) (node (lf 3154436111) (lf 16980353229) (lf 3457381) (lf 3154436111)))) (node (node (node (lf 1335443) (lf 106114751783057) (lf 1843297) (lf 3408249)) (node (lf 1204243) (lf 139100906021021) (lf 139104127590605) (lf 138549069316126)) (node (lf 8191210140627843104918) (lf 1630343) (lf 140754468831420) (lf 16107044918)) (node (lf 26940786663433) (lf 14027432081) (lf 3506487) (lf 26940786663433))) (node (node (lf 13221666949) (lf 1482805) (lf 59930430971941) (lf 3408255)) (node (lf 99516339626131) (lf 69823350956063) (lf 62129856716849) (lf 15302156388)) (node (lf 6509830173) (lf 1925325) (lf 141304157438144) (lf 15301640259)) (node (lf 1433773) (lf 991329) (lf 3227975) (lf 1433773))) (node (node (lf 13356032135) (lf 1396149973036711958) (lf 13208364209916567142438) (lf 86871887822876)) (node (lf 188425) (lf 106115691421857) (lf 1007733) (lf 11274838056)) (node (lf 864779649745649808) (lf 14832738501) (lf 3375385) (lf 15033221216)) (node (lf 11879686309) (lf 68725718491165) (lf 3178845) (lf 11879686309))) (node (node (lf 918828892453707908) (lf 68723570860085) (lf 131957033566376) (lf 10470015004)) (node (lf 1286173) (lf 680003) (lf 8389615707) (lf 125356405981236)) (node (lf 88253503491431971867082756) (lf 14966972615) (lf 3244331) (lf 16912449638)) (node (lf 91277957943850287122137102) (lf 9298167940976811278492) (lf 3408231) (lf 91277957943850287122137102)))) (node (node (node (lf 1409359877) (lf 132504104607917) (lf 12986944728738600452128) (lf 3506553)) (node (lf 10134659219) (lf 106115557073053) (lf 1957999) (lf 12080021539)) (node (lf 1318945) (lf 14027366537) (lf 69827243532351) (lf 12885450816)) (node (lf 10920940892388331929608) (lf 16174948497) (lf 3350935) (lf 10920940892388331929608))) (node (node (lf 1543577607) (lf 11363716796102272647188) (lf 107598678076771388835266596) (lf 3539327)) (node (lf 12147990677) (lf 69823216672815) (lf 132507192107241) (lf 1335403)) (node (lf 6509830161) (lf 1794243) (lf 3195139) (lf 1925187)) (node (lf 1433763) (lf 6376087635) (lf 3195211) (lf 1433763))) (node (node (lf 2751537157) (lf 106115288703145) (lf 57731273498665) (lf 98966515908636)) (node (lf 1269787) (lf 141300197744801) (lf 1007667) (lf 11275124776)) (node (lf 303139) (lf 14832738445) (lf 3277083) (lf 15033368672)) (node (lf 11611185293) (lf 16980353243) (lf 3375457) (lf 11611185293))) (node (node (lf 43432789811215) (lf 68723839311917) (lf 876643) (lf 98966650126366)) (node (lf 103914654638235) (lf 1613893) (lf 8255135803) (lf 131953475846196)) (node (lf 125906229436549) (lf 1712209) (lf 3457327) (lf 983147)) (node (lf 26941189333009) (lf 69825498701855) (lf 3285391) (lf 26941189333009))))) (node (node (node (node (lf 1106053) (lf 62126769446953) (lf 123710025195679) (lf 3482023)) (node (lf 783713206245908614) (lf 68723570745373) (lf 62129722662989) (lf 123155906297886)) (node (lf 86440483642843358226989070) (lf 1613957) (lf 14020088513050675216444) (lf 548918)) (node (lf 30239724216359) (lf 15101206735) (lf 3473717) (lf 138554572243056))) (node (node (lf 10000343173) (lf 7084346957107568115856) (lf 1013431976714698912) (lf 3391869)) (node (lf 1946329107) (lf 139100905906333) (lf 69826438291535) (lf 12886237248)) (node (lf 2214846481) (lf 127557309087880) (lf 1720444884026638398) (lf 15772155968)) (node (lf 6789194545579406164104) (lf 1802436) (lf 3547567) (lf 6789194545579406164104))) (node (node (lf 4765048839) (lf 103366442524836) (lf 129757741613220) (lf 13087408144)) (node (lf 3691241495) (lf 105565935583406) (lf 132506789224625) (lf 1335416)) (node (lf 106113677910161) (lf 7315529805) (lf 3350935) (lf 983107)) (node (lf 1053944579064430754) (lf 122060556427418) (lf 3391821) (lf 1053944579064430754))) (node (node (lf 9731907717) (lf 8254906427) (lf 62129454227497) (lf 123155772080156)) (node (lf 87421711769747) (lf 7121298999747529801888) (lf 8121131109) (lf 138549740404776)) (node (lf 1368227) (lf 7449747535) (lf 3375401) (lf 131956697071716)) (node (lf 4228259887) (lf 15101304989) (lf 3375461) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 91882494649641645491191824) (lf 14967070879) (lf 3539315)) (node (lf 7674638247921714299016) (lf 106115557187741) (lf 68726792429645) (lf 15771877406)) (node (lf 88521357582479) (lf 1468216364241534982) (lf 141304224522429) (lf 835638)) (node (lf 56628540203047) (lf 123709085573265) (lf 3408183) (lf 16912466044))) (node (node (lf 11074117765) (lf 3691421747) (lf 6913040483) (lf 3539325)) (node (lf 3557007381) (lf 35738356211759) (lf 131407344681134) (lf 15033172003)) (node (lf 53330676293663) (lf 1695949) (lf 141304224555201) (lf 12885934144)) (node (lf 8560118009301034123400) (lf 14765555860) (lf 3342661) (lf 8560118009301034123400))) (node (node (lf 13355835527) (lf 846777897163456660) (lf 13208364209916567371846) (lf 9664659472)) (node (lf 86871553228934) (lf 1441187619047702560) (lf 9445818464107209818288) (lf 1335422)) (node (lf 123705863938193) (lf 14027432133) (lf 3383707) (lf 1032259)) (node (lf 4094009381) (lf 68725987057741) (lf 3178841) (lf 4094009381))) (node (node (lf 42333143932933) (lf 1548349) (lf 132506789388457) (lf 131951865233436)) (node (lf 837756402579759250) (lf 1597507) (lf 7852564533) (lf 12080144436)) (node (lf 55528088969221) (lf 5302181903) (lf 3522857) (lf 1925222)) (node (lf 4228243471) (lf 14832738461) (lf 3506533) (lf 4228243471)))) (node (node (node (lf 1597587) (lf 132504104607919) (lf 6510338141) (lf 3424633)) (node (lf 1543675923) (lf 106115557138605) (lf 8855504637150434525356) (lf 10604232734)) (node (lf 8191210140627843104910) (lf 13893165191) (lf 140754468700348) (lf 983094)) (node (lf 57727649128485) (lf 132506252353741) (lf 3522871) (lf 57727649128485))) (node (node (lf 13221798021) (lf 11363464594523139899412) (lf 107598678076773038304280644) (lf 3441023)) (node (lf 10537312403) (lf 69823216705591) (lf 13577312605488510992464) (lf 835619)) (node (lf 53328528777233) (lf 1695939) (lf 141303352131776) (lf 15302418532)) (node (lf 1417379) (lf 23086432352) (lf 3293511) (lf 1417379))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 1908841) (lf 10469269532)) (node (lf 270357) (lf 141300197744829) (lf 958563) (lf 13087604776)) (node (lf 1008894837821505680) (lf 15906480325) (lf 3408153) (lf 15033262176)) (node (lf 11879686285) (lf 12839366271999406604316) (lf 3211615) (lf 11879686285))) (node (node (lf 1171471) (lf 68723570860061) (lf 1925227) (lf 10603487262)) (node (lf 51131384569883) (lf 811075) (lf 8389615675) (lf 12080431156)) (node (lf 99517413531813) (lf 16040714439) (lf 3260715) (lf 1032294)) (node (lf 11879702695) (lf 1826911) (lf 3424615) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 106114751733905) (lf 123710025212065) (lf 3539321)) (node (lf 10403094675) (lf 139101174472877) (lf 69826572574823) (lf 12080930868)) (node (lf 2214846493) (lf 15637979273) (lf 69826438225983) (lf 13087801408)) (node (lf 10920940892388331913224) (lf 132506252353681) (lf 3375425) (lf 10920940892388331913224))) (node (node (lf 4764803079) (lf 11363716799950764670996) (lf 107598678076773038304034852) (lf 86871082516496)) (node (lf 12147925125) (lf 69823216672799) (lf 141303419363561) (lf 1925283)) (node (lf 6510092321) (lf 1925339) (lf 3227907) (lf 1597547)) (node (lf 1532079) (lf 104576584825608357357961242) (lf 3244363) (lf 1532079))) (node (node (lf 2751602697) (lf 12886417588) (lf 66528037642343) (lf 10469425180)) (node (lf 17044376608787) (lf 106115557171361) (lf 811059) (lf 11275165736)) (node (lf 319523) (lf 8707854109071898083468) (lf 3490077) (lf 138553498501216)) (node (lf 15906218149) (lf 14832853149) (lf 3490145) (lf 15906218149))) (node (node (lf 9961593105863934074886) (lf 68723839311901) (lf 1941739) (lf 10603642910)) (node (lf 121506572181645) (lf 1459208065340948484) (lf 2072701) (lf 12080578612)) (node (lf 6641602578041397330052) (lf 62128917192783) (lf 3178801) (lf 1925240)) (node (lf 62125695688745) (lf 69825364451359) (lf 3375473) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4609182b1059d 0xafc3c9c4f30a49 0x17a631485e88f2b 0x18cc2c647978c02) (w 0x1e6e1fe87948f33 0x148a3cec6290c4d 0x20c047479f893e 0x3ba041c34100ea)) (q (w 0x9523d0c0fb013e 0x1e9629287a389ba 0x18c23d3c22f04a9 0x1eae31287a98c66) (w 0x1eb612681a30491 0x1ebe20483110765 0x2fc3d8c3070755 0x140c3ce86008f67))) (q (q (w 0x2bc11d4601896e 0x1cb40a586948f6b 0xb140e347b78ebe 0x10bc22742c38586) (w 0x18c431986128f73 0x168631485a08f77 0x10923dec6230b79 0x18cc2ee47bf8732)) (q (w 0x182c27147c18c62 0x18642c2460b8a9e 0x1f0e22f84ba8b0b 0x177a3e2c7990b01) (w 0x16842c145df8bc2 0x1f2618083a68f8f 0x5dc0bd8765038d 0xc541d947cb82ca)))) (q (q (q (w 0x1f3e15985248f9b 0x1d4a3e8c6330b3d 0x1e642cf47d388b6 0x1f5e10c81c68fab) (w 0x7b60f781ed04a5 0x94a0f7c301075d 0xe6421647d98b1a 0x1f76117823c8fb7)) (q (w 0x8da3efc4830a31 0x17fa11bc23f09b2 0x1f862f9823f8c66 0x152c2af47e38976) (w 0x15e42ed85c28a97 0x9222afc1b3065a 0x2e400c45c38172 0x1f9e18a80188fcb))) (q (q (w 0x15ea3f4c29b0a2d 0x18522bdc1b30a8e 0x10ea3f5c5830c52 0x1f043ca47ed89be) (w 0xfc41d447c1883a 0xc941a783268fdf 0x1fc63148582869f 0x1d2636387490031)) (q (w 0xc041f780b7075d 0x1f463e886308fe7 0x6b23f3c2fb0fcd 0x185a3fac16502ce) (w 0x1fe62d187f78c32 0x1ff616887fb89e2 0xeca3ffc4050f99 0x18cc2f948018816))))) (q (q (q (q (w 0x200e27c85248be7 0x18c22bcc5790365 0x149c3e1823f847e 0xf0c2144805893e) (w 0x12be1bb84ae900f 0x160c12a85490b1d 0x202627487dd045e 0x1a1633c86850031)) (q (w 0x18aa405c7d5059d 0x141c11d85858b0a 0x13b405783d3050a 0x203e30c862a901b) (w 0x141a3f2c0bf0fc9 0xfbc0f7481187a6 0x4de09b841c9027 0x94a40ac3c90a0d))) (q (q (w 0x167c16748178566 0x16862d086269033 0x18642d1481b859e 0xc14222456b8ad6) (w 0x4bc15a82d08b47 0x164630c8590903b 0x1494129881f8c6e 0x15d4308853e9043)) (q (w 0x77c24c4823800a 0x6c2412c441088a 0x209e24c81d903be 0xa4e14982a3038d) (w 0x9fc2a486270a0d 0x20a611782388547 0x3ae07583e1078d 0x94a415c2b305a1)))) (q (q (q (w 0xa9c0e3482d845e 0x9ac1634295852a 0x1512153c1190226 0x13cc28345458a8e) (w 0x1c3424287148a8f 0x20c640d8506905f 0x8ec3e3c7c7059d 0x13440ec84c89067)) (q (w 0x14120ecc4c90936 0x12cc28245a18b42 0x156e2a6855a906b 0x12044c0890121) (w 0x1f6229fc5410a7e 0xd2c28145418a9e 0x15be2a6856e8a9f 0x94c2cbc54d0b2d))) (q (q (w 0x15362a6858a8fb3 0x6ca2c5c8230365 0x137c12945758aea 0x20de26d84369047) (w 0x71a2dfc5bf0659 0x181c3024839851a 0x20ee2f485688c0b 0x96241ec1db0491)) (q (w 0x4d4330483f818e 0x13742924841827e 0x14ec29c80049087 0x14ee15f883e8a73) (w 0x11122b6c6070ad9 0x39c08048458616 0x211e26e85068203 0x15242c186270476)))))) (q (q (q (q (q (w 0x163431985668a93 0x163604f81128b07 0x140a313c7c70471 0xa0c28247c7890a) (w 0x1ef42eb4849891a 0xa5c41c45d7865a 0xb443ea8258852f 0x20e620584268f7b)) (q (w 0x111622283570885 0x179a425c2fd075d 0x137c21c46338c66 0x85414b484d847a) (w 0x1482174c2eb05d2 0x38c2af42eb893e 0x18cc318484f81c2 0x148411f84ba8c63))) (q (q (w 0x214630c86368c67 0x71a429c80f0bd5 0x16a2147c28f053a 0x604123429d8c46) (w 0x12a42af45a98372 0xbec3f24855894e 0x14a426e825a8fcb 0x186430386370b26)) (q (w 0x10b212dc5f70bf2 0x96c22848578722 0x17ae30c85ea84b7 0x5ac28588530871) (w 0x17ba42cc4eb0922 0x21442fb45ef8bc2 0x18ce279863290a3 0x10aa2fcc6070bf1)))) (q (q (q (w 0xa1c42c485b8816 0xe34204842a90b3 0x217e03d884e90bb 0x37c03c807b0b15) (w 0x484084810b01c2 0x1ee242850480f3 0x185a2f6c6070bd9 0xf9428b4617901e)) (q (w 0x218617e843a901f 0x10b2431c4930a29 0x1514002486586a6 0x219e0c587728a8b) (w 0x1d9a434c4050765 0x242435c46b08d2 0x6fc15440818102 0xaa61be842a837f))) (q (q (w 0x1142436c7d10a4d 0x20f4125486f885e 0x21c624f84b8907b 0x114a2d2c5a70b49) (w 0x2141bd4873885e 0xeac182818090eb 0x17bc2ac48778496 0x17de30c85f68bdf)) (q (w 0x71a30cc3e50751 0x158a148c29f0522 0x9fc335429f8b4e 0x7740c045638eea) (w 0x12b2017c165005e 0x11fc24b44ad8902 0x126623f8498892f 0x60224dc47f0935))))) (q (q (q (q (w 0x5940bf418182ca 0x60e0b2818282ff 0x12ba0c2c1650309 0xbd41d144af8902) (w 0xc3e179830e8747 0xbfa0bac15d02e9 0x11f421842ff85e2 0x11f627487dc8863)) (q (w 0x16a22d3c47f104d 0x11ec42a45a98386 0x20e00980828fbb 0x122a1c5430009) (w 0x15c40d940058a7a 0x15c62b981b28a7b 0x7d20d9c5770365 0x16ec19641f58afa))) (q (q (w 0x15de2de832c8ae7 0xcb22bec5c10659 0x171c1a6432d8b8a 0x16ee2e583a2869b) (w 0xefa1d1c5cd0745 0x179421843bf8ba6 0x16f630684e28863 0xd32271c60f09c5)) (q (w 0x18a41df434d8c52 0x16f631485bc877f 0x15620fac60703e9 0x17842b045598bc2) (w 0x16c631085b08ac3 0x15ca29ec6210a79 0x188c00245738c42 0x15c63118570800b)))) (q (q (q (w 0x16aa2bbc6230aed 0x18442da45ab8c22 0x16ee30885ba8b6b 0x15f20d9c5fd0365) (w 0x176c2d6457d8bfa 0x16de2ed85b68b5b 0x154a2a1c5db0a85 0x1d0400c45538b3a)) (q (w 0xcde19b80188b3b 0x6217cc2f90031 0x1cfc00c45c18d52 0xbbe17780188b8b) (w 0x6217dc2fb0031 0xcf400c43318662 0x171e36b8018867b 0x622e5c7370031))) (q (q (w 0x1d3400c45cd8e3e 0x176e3a880188ba7 0x622f0c7450031 0x1cec00c45e58e12) (w 0x181e39980188bfb 0x62306c6f10031 0x199400c460f8c8e 0x5e00b83408033)) (q (w 0xd02308c6ad0681 0x4c1a0400d801a 0xd0635f86108027 0x17022cec6bf0b39) (w 0x1af42e2415b82b6 0xbbe35582ee8b83 0x171a218c1630861 0x1ad42e545c58d36))))))) (q (q (q (q (q (q (w 0x172e35385cc8b8f 0x176a2e6c6cb0ba5 0x1b0c2f045d38d9e 0x178635185e48bb7) (w 0x181a2f2c6b90bf9 0x1a7c30645fd8d62 0x1836320860e8c0f 0x20a00cc6590031)) (q (w 0x5b44264083800e 0x18463fd82d28c1f 0x8e2310c16d087d 0x1ff2311c16d0fda) (w 0xc141944629856a 0x188a320c39908da 0x188e27787f10bd2 0x3400980170e91))) (q (q (w 0x13ac03d46478efe 0x125c0f1851680f7 0x13c43f5823a8ccb 0x1fe416746a9845e) (w 0x1b5e15a86ad89e2 0x1bc61cc8473064d 0x1c2637e849f0ded 0x1c7e15a82b10e35)) (q (w 0x1e42399c20b0ff9 0x11943b847378ff6 0x1994289473b88b6 0x1394273876a8ccb) (w 0x139c27486f48e7f 0xe9c1ab86648e83 0x217c08547458a26 0x1f6085807d0212)))) (q (q (q (w 0x148a3a6c3f10a2d 0xcc1234751893a 0x136c28145a98b52 0x13ac2f4879d0872) (w 0x16a62d482488f23 0x85610d8215038d 0x11423f5c0c50a7d 0x1fb6217849f0316)) (q (w 0xcb23fcc3f91005 0x14823fec37f0702 0x121c25b480389f2 0x1ff41fc8802904f) (w 0x13ec2bd4803896a 0x1fe425a87fd0a46 0x21360c5886e896b 0x94c0b782310b15))) (q (q (w 0x5740cc48558336 0x103c075485f82be 0x18262ad860881d7 0x39c43cc0cb0145) (w 0x151205ac0b510f7 0x95243ec05d00b6 0x15ec2a28231018a 0x5bc0b58189030e)) (q (w 0x95243fc19f033a 0x21fa440c0c50466 0x1da243ec88110fa 0x125a233c46b08ce) (w 0xbc126487f86b6 0x220e1f880bd0206 0x1d2442c1d50301 0x62c229435986b2))))) (q (q (q (q (w 0xafc1fe8526910f 0x2e405f82ee9113 0x223618983229117 0x47409a88830ce1) (w 0x165c2b7887c911f 0x22461aa864690fb 0xfc4449c0bd0751 0x225e1f687c8912b)) (q (w 0x2266208840f0c8d 0x15e406d80a70a85 0x5bc0b5818904a2 0x15bc2ad819f033a) (w 0x137431c85208313 0x62c3f682570bf2 0x62406a8773093e 0x1b1423382bd056e))) (q (q (w 0x19c43b487470efa 0x6262cb878d112a 0x17dc128c7ed0ee5 0x21f43fe87f90c6e) (w 0x1df436284670312 0x106c3c687690e8e 0x6242fd82508313 0x6263c6876908ce)) (q (w 0x1dcc24f87e30fd9 0x223c3b484670312 0x113a0c4c78d0326 0x1c5a3f1c42f093e) (w 0x172a0c4c3b50312 0x1fe60068013002e 0x17cc3c682510e2d 0x1cac169859f04a3)))) (q (q (q (w 0xa9442083b50ed2 0x119c0c4826f0536 0x1ff626e82528313 0x1e0c00680130ba5) (w 0x1c403380929083 0x206031808080e3 0x1aca43ec38b0125 0x226e0ae81630872)) (q (w 0x15ea064c0c90fd5 0x12d640184b5056e 0x1f323f5c0c704a9 0x2e43a48803819a) (w 0x22761d383a9060e 0x220a44fc3fd0d25 0x1d22441c29b029a 0xc9c06680cb00ce))) (q (q (w 0x191c188838b0766 0x226444e847507ba 0xdc442748a1912e 0x18dc08581091112) (w 0xafc2ca85910ac2 0x1ea42aa437187fa 0x65426e80db0a4a 0x2941b8853b04aa)) (q (w 0x31c1e483d10752 0x4220cac3fd057e 0x12d4427863d053e 0xff415f837f0702) (w 0x165c3d487a486e3 0x10741bfc5e30bba 0xafc1fe819506e2 0x7fc4508693018e)))))) (q (q (q (q (q (w 0x1d1c3be86c50402 0x19c438b829b111e 0x1cac104864f1106 0x64c2588189040e) (w 0x6261da878d076a 0xa220cac485086d 0x2941d441ff8b32 0x9dc27b85068513)) (q (w 0x1c4040874886e3 0x20644f878c80e3 0xf241e988930ce1 0x140c279878c87a3) (w 0x12d63b484eb090a 0x36a2c8c4f30a41 0x944312459980ae 0xf442338769096a))) (q (q (w 0x6261da81890f16 0x94606580cd0e91 0x119e0f381e90a45 0x119a25ac49d099d) (w 0x178e0f381e50ffa 0x83e107853d0afd 0xe161c285730b91 0x16be17f85450b5d)) (q (w 0x16e22e4c2f1004a 0x137c22947a58a8a 0x79c0f282589107 0x1160228452911f) (w 0x7960f481e510dd 0x11244fc5ed0c35 0xd0c17f40438086 0x22862178436808b)))) (q (q (q (w 0x148214ec29d05fd 0x20dc28248a389b6 0x229e01b82f8914b 0x171a454c0230335) (w 0x22ae00680170026 0x67e0b7805d033d 0x229a456c0bf0b99 0x1c9c3fc48a782ca)) (q (w 0x22be27d85228ff3 0xfd2458c0c704ad 0x186a1aac3ab06aa 0x5c17d48b38bf2) (w 0x22de2da85be916b 0x67245cc14100e1 0x193a2b5c2d10ad6 0x7ec10284d3073a))) (q (q (w 0x2e441e88769177 0x33404048778f66 0x21dc3a483150766 0x1ecc36383f704c2) (w 0x1dcc22b884c8103 0xdf426788bb093a 0x140c20e81fb0906 0x1e742fb85df05a2)) (q (w 0x18d431b863b0b4a 0x13cc15987cf0c7a 0x20438b878d0a6a 0x105427f84eb07a2) (w 0x6243c287690326 0xb3a29ac3b50e56 0x21b416845df8b4a 0x22ee428852690db))))) (q (q (q (q (w 0x165403b85610215 0x564063853b0122 0x56639582b30d26 0x22f612888990765) (w 0xe74031886702b1 0x1cac0fd82050c9e 0x95426e87ce82b3 0x167c433c7990f52)) (q (w 0x1a4c063815905a2 0x21dc3a48315117a 0x225c38b82610566 0x1e3404087b3112a) (w 0x105439585350f16 0xed43c286c70326 0x20ec0cd40818312 0x566217818b0876))) (q (q (w 0x149229ac3ed0c8d 0x214c21b483b8f52 0x13ac24783430a06 0x22fe15b85788687) (w 0x28c1d583c31121 0xc4418a87490172 0x1ecc44e82510766 0x227615b82549123)) (q (w 0x1e341fe88910d25 0x114a460c3b507ee 0x10bc22e884d06da 0xaec2c548c38316) (w 0x22c412c82310466 0x73421c42bb818e 0xaec26c816b0332 0x165c2b785e91162)))) (q (q (q (w 0xeaa15dc5fb0bea 0xed43c645f58602 0x42c2a9807e918b 0x165418785610b72) (w 0x14ec46184530952 0x10bc0c582bb04b6 0x224434982bf0ee6 0x1d1c3be86c501aa)) (q (w 0xed446087170ed2 0x17c02d805d118a 0x154e22e877280ff 0x1fe1da876900fe) (w 0x231e061830d0765 0x10404c87a5061d 0x36c085810902de 0x15642b0819b08a6))) (q (q (w 0x1654253856d0bf2 0x62c29d825b0b26 0xafc0638773085e 0x1d1c36288910d26) (w 0x1da438b807f0aa6 0x1fe46288c1076a 0x2661c483930c8d 0x14ec2a9c81f0f35)) (q (w 0x24c1ae83a68f4b 0x51e44c81470602 0x16cc33880df0009 0x158418788950212) (w 0x165446184530f16 0xafc29d82bb0f4a 0x10bc0c581470d26 0x8941ce877308ba)))))))) (q (q (q (q (q (q (q (w 0x16c02f80d50c9e 0x1df4362805700ba 0x150c45f405d8e8e 0x66c0fe816f10aa) (w 0x3562cb856f033a 0x15e42db88c3061d 0x213422983710952 0x13ac0c585fb0c5e)) (q (w 0x13cc22e842f10b2 0x35406280da828f 0x18c32781470ab6 0x216401c83150646) (w 0x29405c86710e92 0xc041d383ab07de 0x1a4c20788990132 0x1b1427983d10f4a))) (q (q (w 0x11743d987470efa 0x162a062c18b085e 0x5ac05380e10082 0x36c084810b02de) (w 0x15642b0819b08a6 0x1654254856d0bf2 0x31c29d825b0b26 0x22643388693057e)) (q (w 0x3143c58897112a 0x1dcc22e842f0316 0x231403f871700ba 0x1df436280811182) (w 0xed43c287690e8e 0xe74038405d8312 0x1a4c32780b5044a 0x4ac09e86710e56)))) (q (q (q (w 0x17408e8135027e 0x1760c483b50f0a 0xacc038c81b0a8d 0x20600988a680ff) (w 0x29e1e9827f1061 0x16fa062c5a1059d 0x159a06ac3fb07f2 0x5c42041478a82)) (q (w 0x1ea43c9416b8f06 0x16542ac80da82df 0x87410b81c68313 0x8760b2824683fb) (w 0x6215dc0d50a41 0x22d21e8c0bd017e 0x176a2a0c311062a 0x16863bd80170026))) (q (q (w 0x1e962cf879904a9 0x219a1e8c0b907a1 0xe74193481b8566 0xac190439d80c6) (w 0x2e41d54831864e 0x215602483229083 0x9323dec2b10f79 0xac412a4867874a)) (q (w 0x11c1874891818e 0x22d61da872a808f 0xabe157818f04a5 0x32445fc19104ad) (w 0x23062bc85750a86 0xd8e1b38363089d 0x6020bac1d102e9 0xe1c2154367860a))))) (q (q (q (q (w 0x18d2465c40d1193 0x3fc03a48cd8b7a 0x2440eb802d06ba 0x124c289402d811a) (w 0x2056137881486bb 0x233e36d84650dc5 0xd9a468c49f0a4d 0x20f40c04367860e)) (q (w 0x13ac0ca483d8496 0x8fc25b4195885e 0xe9a11fc49f05d6 0xe6426948d3860a) (w 0x235e428852291ab 0x236621784590871 0x4c1c388550f5d 0xc541ec83a507c6))) (q (q (w 0x1094172842690ab 0x184a46dc409070e 0xc1c1d348dd8f32 0xa7c15f810891bf) (w 0x23863cd83fd0c7a 0x237c1d4809f05dd 0x20d429148e38786 0x27c01a80c0906b)) (q (w 0xc1c1d748e5874e 0x13cc3a748e78176 0x23ae1da873091d3 0x1efa44fc89f086d) (w 0x23b61e183c50a56 0x119444fc89f09e1 0x23be17b82f109ce 0x23c60a7839b084d)))) (q (q (q (w 0x23ba479c8d30e69 0x182c40c48f5890a 0x4743a784f30566 0x8bc17b82f5084e) (w 0xe1c213481984f6 0xf943a548f78812 0x5c00682ee91f3 0x23f618283aa91f7)) (q (w 0x13c247cc4e511f1 0x13cc2de88ff8c2a 0x240e2f488fe9203 0x221a482c2a10a35) (w 0x145a483c2f705e6 0x240c21d49098542 0x14c447a87429217 0x243e3d982ee921b))) (q (q (w 0x1ebc1d483e3002d 0x2841da87311223 0x222c471873d121e 0x244e1f288ea921f) (w 0x14bc47549158a2e 0x1ce248ac915122f 0x24543a5491988b6 0x2bc354826f050a)) (q (w 0xfc428c491589d2 0x2476474874a9237 0x17a421b84831236 0x18542de873505e2) (w 0xbc617a82f709e2 0x198c17882a11239 0x13c430a85bd122a 0x8bc17b82f51232)))))) (q (q (q (q (q (w 0x243c37784e90e0e 0x27c47e42f18e6a 0x244c28b826901e6 0x2ec1774913922e) (w 0x244c48ac8fd013e 0x1604474860a9227 0x198c05782850476 0xbc4489874b122a)) (q (w 0x243c377822f09d2 0x1c1c47182f705ea 0xf2447288fc85e3 0x8ec2c4854b01f2) (w 0x37411a822f015e 0x198c13f813309ca 0x152e44588fc81f3 0x1c7448a80f90dde))) (q (q (w 0x185447485bc81f3 0x1bbc117891909e2 0x1cd427282f705ea 0x3e638382f101f2) (w 0x2442178c74b0f66 0xbbc47580a10e7a 0x3e444588e305e2 0x135429140f98e96)) (q (w 0x17e4309863909e2 0x117c24f844f0be6 0xbc617b82f30e72 0x1cc22c4c17b0b45) (w 0x3e404f83b50c32 0x23961f288de91c7 0x23ac47180f905de 0x238e1c7842a81f3)))) (q (q (q (w 0x8f4474c54d0be1 0x8bc3f5490f887a 0xd561aa83a89223 0x2112489c7a5059d) (w 0xafc488417d82fa 0x165c2058683108b 0xbd411784ed09c6 0x1d1a48ac4f305ee)) (q (w 0xd5c24b40f981f2 0x245e18b83b286af 0x3c4009891d819a 0x247e00783eb07d2) (w 0x424490c5610b29 0x224606388910562 0x1e5e21b8797096d 0x1102491c3e511a5))) (q (q (w 0x13b411d4925860a 0xf0c1d44927845e 0x24ae1da87469253 0x2422496c14b0851) (w 0x3c2484c52f07d6 0x24b2497c3c50816 0x9a428b492d8a5e 0x24bc297892d01de)) (q (w 0xf0c48f492d801e 0x2424497892d123f 0x247a484c00f0e7a 0x1cd248fc00f125e) (w 0x4c3a1849511de 0x146418b852b0906 0x33413483b30a2e 0x3c49780f101e6))))) (q (q (q (q (w 0x1d0a18bc73d123e 0x1d3c47682b305e2 0xbc6484871d062e 0xc5e27888b3089d) (w 0x13a439c845f093e 0x1d3c3a188950dde 0x1cc417b82f30a56 0x10a407e851691db)) (q (w 0x1cc417888ed07d6 0x1c1c07c87471256 0x137431d87ce85e3 0xac408488910ac2) (w 0x1a0c3a780c70252 0x1c7417883f70816 0x1c1c07c80dd1212 0x95206ec92b0e62))) (q (q (w 0x146a178c1091242 0x1354278463b90ca 0x23f23e7c2b30f3e 0x3ec3314865814a) (w 0x1b5c1cc827f084e 0x4a447a845b0e86 0x200c46986830e6a 0xf0c3a787391252)) (q (w 0x1d1c3a584e5078a 0x9ec40589109123 0x4a41f388930dde 0x202e34180f10562) (w 0x202c477c40b1005 0x374448874b001e 0x1c1c07c892b0e62 0x2246117823a9017)))) (q (q (q (w 0x23ca1e2c3c5100d 0x201e1e183c5121a 0x202c38e800f01e2 0x3743a5892b0e62) (w 0x200a484c0f90e8e 0x44607c89090222 0x23d448687bf0e85 0x24bc1e188d30e6a)) (q (w 0x3c088814b01e2 0x3743a5880b0e3a 0x1d1c07c892b0e62 0x3c449788028223) (w 0x1cc400781110ffe 0x109a088c0f91256 0x4c3a789150722 0xf9c44988f70dde))) (q (q (w 0x201c3a581510e7a 0x202c38e811102a2 0x24ac39880dd0e96 0x37607c87070e8e) (w 0xac407cc129059d 0xf0e18283ae8223 0x17cc403c61309e1 0x1ce436a89071017)) (q (w 0x1ebc3ff80129213 0x1bc422b89088fff 0xc543ff8049064e 0xea41d3888b0602) (w 0x139c383873d0732 0x23ea3ffc8d30e6a 0x202a47dc73d0026 0x241c39c490991f2))))))) (q (q (q (q (q (q (w 0x1cd436a84691212 0xa8a483c7ff0e0e 0x1d3c30a871d09e6 0x198c42e84f10a62) (w 0xf9c1f1874b11f6 0x23e41e483e507b2 0x1d3a151c7351232 0x1d2c331827f00fe)) (q (w 0x198e1e483e507ce 0xa5c19083a50491 0x1c74255837704ba 0xf8c33181d911f6) (w 0x1aac23983e507b2 0x108408e88f90e7a 0x1ffc48382a30846 0x12c2a541d98e0e))) (q (q (w 0xe6432083050642 0xe9a0ecc1d908da 0x1cf4445829790aa 0xf1a151c30511fa) (w 0x1f8c39c4421880a 0x13c430985f30e9e 0x1cd423284e705e6 0x7660ec87430546)) (q (w 0x1cd2151c2b30599 0xc4419083051232 0x115c1f183d911f6 0xbdc17a890085e7) (w 0x1d2c179874f0847 0xbce274822f07ca 0xd441ec838711f5 0x23b43a542f385e6)))) (q (q (q (w 0x30439a845b0846 0xea446f88d3013a 0x10943d787390e9e 0xe1c274822f082a) (w 0x108e20486ef05e6 0xbd427988cd0f29 0x225c3a542f585ee 0x1a0c3a788fb05ea)) (q (w 0x8bc1fb840b080a 0x76421186ef09d2 0xf1c47d42f58e0e 0x1094486871c8a97) (w 0x23d43a183971032 0xf1c47d88f309d2 0x1bbc179842305ea 0x198e06e870703b2))) (q (q (w 0x198c3a588970a95 0xbcc06e842305ea 0x37638381d90dde 0x9520ecc3e30f91) (w 0x1d1a179c22f0566 0xf641e340dd81ba 0x108e13d823885eb 0x23aa2a5c3f1074d)) (q (w 0xc8206ec74701ba 0xc441c4846d060a 0x1a0e1b983228cc7 0xe9a383c3990651) (w 0xccc209471d87ca 0x1ce613d82ce8e6b 0x91a3a5c0670645 0x8443eb474f82f6))))) (q (q (q (q (w 0xadc15e855e8f93 0x1ffe1c588748faf 0x28a40cc4d904a9 0x2742c640a38172) (w 0x9ae13580f28b1b 0x21561c383910025 0x16863bd800d0b41 0x204627982851021)) (q (w 0x13b40ae81610845 0x21d605c815a8847 0x1adc445c49f08a1 0x58c0af846d0d82) (w 0x186c27848cd88ae 0x48c16748eb8ada 0x21d605f887491db 0x1aba479c3b50d89))) (q (q (w 0x160c40b48f5876a 0x11ac103885e8b07 0x57c40b86cc90bf 0x17e422848f982c2) (w 0x237427848fb8b26 0x1b342c1885e9203 0x5840af852b0d82 0x4c00b815a8b07)) (q (w 0x1f3c35b415b801a 0x165c31e87990c26 0x217e0af8161102e 0x115c23285890d65) (w 0x1b342c1869910be 0x14bc36286c10d4a 0x1ada2c1c6a10a56 0xf9446986b308b6)))) (q (q (q (w 0x1c7427388608b13 0xf942c488d30d66 0x57447c858f0bd2 0x1fa22c4c6a102c6) (w 0x1624352858307ca 0x160e36288f50d8a 0xe8a2c4c26f0a31 0x22ec22843a38afa)) (q (w 0x1a6640f85228afb 0x217e0b1815f1115 0x218635984851135 0x222e12e828d0e9d) (w 0xed43578305052d 0x23f436288750d76 0xc3c14e85b2852f 0x1144229848f06da))) (q (q (w 0x17a42f9889b0876 0x57c27886150c26 0x58c0ae80030002 0x116c2c186c909ca) (w 0x1b1435b82970d66 0x4211869c8003 0x1a7427688608007 0xa5e35984650002)) (q (w 0x110214ec46b09e1 0x294425442386a6 0x120c21e86b28b07 0x1aec0ad484b85fa) (w 0x13a4405885e82b7 0x1b1422f80010d3a 0x1fc422f88fe8d77 0x145c13782390d6e)))))) (q (q (q (q (q (w 0x5740b0835d0d82 0x434e86c509d2 0x23e4350435d87e2 0x8e435285810f32) (w 0x5740b0826f0542 0x434e86c509d2 0x29417e890e90bf 0xed43578619074e)) (q (w 0x1acc42f851b0906 0x5740b083f106ba 0x1a7436284e902c6 0x212c289435d8002) (w 0x58c1f283a711a6 0x13a411e85870bda 0x1abc0ae81610d8a 0xd7432b80af11e6))) (q (q (w 0x18ea0b1c0010d3a 0x29430c435d87d2 0x13a40ae8161047a 0xfa6000869d0d8a) (w 0x234a0b1c1630d91 0x1acc36685470792 0x9ec27484f108b6 0x1fc430a80010d3a)) (q (w 0x1b14001854d0c5e 0x56a28dc6b702c6 0x56a2a3c3e307b2 0x10a42168405072e) (w 0x1abc42e854710ba 0x22c4350415b91e6 0xa1411c85810f32 0x5440a586570cee)))) (q (q (q (w 0x57c47986af02b6 0x1b14274815d02c2 0x1a940b180010d3a 0x219414b415b8a36) (w 0x18542a685e9047a 0x13a40ae81610c3e 0x58c000869d0d8a 0x13c20b1c15b0d82)) (q (w 0x1a7427486b308ca 0x1b140ad86c10002 0x1b342f988cc82b7 0xe1c18885810642) (w 0x234c0528547047a 0x58c0ad88fd060a 0x1b14274815d02c2 0x23cc35780010d3a))) (q (q (w 0x1b0435d86b68003 0x447986af0a62 0x1e6440b86a08003 0x56e352816102be) (w 0x1b241da83e90d5d 0x56c36285810006 0x636680010d4a 0x21ca001c2f70861)) (q (w 0x11843f6415b88b6 0x57e22c87e282bb 0x21da0b0c4ef0c41 0x13b44084163802a) (w 0x29e09c80a6852f 0x1f3a09cc3450685 0x13bc30742f788be 0xe5e27588a48687))))) (q (q (q (q (w 0x21320acc45d02b1 0x13a435443e988ba 0x118c23487628863 0x1b94035864e8a37) (w 0x1b9403287488a8f 0x20600b80808bdb 0x98c04b80430b15 0x66411e823903ce)) (q (w 0x15bc2a6882d04ae 0x40c5822f0b2e 0x6640e582388b17 0x8bc2b7854d0b16) (w 0x51c0cc458b8316 0x62c22e81e503e2 0x25c2a1414787d2 0x10ec12b80250086))) (q (q (w 0x1fc42f48799047a 0x8bc27785690ace 0x11740b6842f01ba 0x8f2012c0010316) (w 0x8bc2a6858b003a 0xd2c17f409781ba 0x17c421d84390042 0x16b4012819b012e)) (q (w 0x62c22e84ef0af2 0x5b41178147085e 0x9600083e908f6 0x51e27e83a109c5) (w 0xd2c2df85ab05fd 0x7940a385ae83cb 0x10e41a581cd004a 0x13bc04b85f10876)))) (q (q (q (w 0xfa423d88c301ba 0x114c0cd803f0332 0x4217818b08ba 0xe001860a807f) (w 0x10b204bc1730479 0x23a421d41478736 0x94a0f2c4ef047a 0x11420f8c26304ca)) (q (w 0x7a40f382ff9046 0x7a63b288aa83cf 0xe641f381510859 0x240c46c442d8a62) (w 0x5c3064453890a 0x11ee3258013001a 0xd0a271c3eb0a31 0x1e9416643438bd2))) (q (q (w 0xeca27ec2b3045e 0xeca02ac05100aa 0x13c22c5c0490096 0xc1c3a545ab8f76) (w 0x1e600080788b5f 0x1f722dfc001109d 0x429c460f8002 0x1600080048a73)) (q (w 0x14fa2a2c0010a89 0x42a1453f8002 0x15e600085788a87 0x15ea03ec00100f9) (w 0x42ba457b8002 0x14f6000853c8aeb 0x6ca2b8c0010ae1 0x42af41b38002))))))))) (q (q (q (q (q (q (q (q (w 0x83e000820e8abf 0x3222e4c0010b91 0x446040c98002 0x600087d68c43) (w 0x1b9207cc2b501f1 0x4bc419463b876a 0xff429284d51086 0x116c3874657856a)) (q (w 0x1fbc33846778e1a 0x1e4c05783b50f16 0x195c05282b507fa 0x104e1e084128caf) (w 0x18f234ec5430af1 0x4bc15a86570bbe 0x77c0ea84cc825f 0x18429c85508bbf))) (q (q (w 0x3400985fc80c3 0xfa22a8c759002e 0x1a6441646579166 0x1a860c784a9057a) (w 0xc8a352c16d0479 0x17d446f802706a2 0x123c2af46a98602 0x14841b284b68d5f)) (q (w 0x181430987a90946 0x9c19143658c36 0x1ace18383af0947 0x1ade3bd82210dc1) (w 0x20b235dc47f0a29 0x118c35b46c18316 0x62c41f46b788be 0x1b26279879e8d8b)))) (q (q (q (w 0x2492366c3b50aa1 0xffc307474b88fe 0x1f3e29187930f4b 0x1e0437d829b0a29) (w 0x1f5e23f84e509d2 0x111a3eec46d0e95 0x6640b487e3860a 0x1b843bd846108fe)) (q (w 0x20460c587128fdb 0x1f740fd87ed0dc2 0x14bc36647ed8eca 0xcd427884e50f02) (w 0x1dfc411c33f0676 0x11843f6856d0c36 0x1b843b287dd0ef6 0x1f8e23f87e28fdb))) (q (q (w 0x13741c0853f0575 0x8e425d818d0156 0x1ea43028199046e 0x184c30d856f0a9a) (w 0x6c2a884f10c3e 0x19b437d817f07ca 0xa8414d851304de 0xcec19a81bb0d76)) (q (w 0x1cf423f8477067e 0x5a43eb86e108c2 0x106c25d401b893e 0x186c3d486050a42) (w 0x13cc24f84610c26 0x12ec1fb82a88157 0x186c3d486050a42 0x1f5c0a984f10c26))))) (q (q (q (q (w 0x1e04279877f0ef6 0x154405584f0831b 0x127c00d8781031a 0x1dfc3eb87e30f06) (w 0xcfc19d833503f6 0x11840e081bb0456 0x1b843b287dd0ef6 0x12342af401b8fda)) (q (w 0x6360c5819c8157 0x57a0cec0a90b91 0x1dec23a8327061a 0x17c32582250736) (w 0x6c21986e100ae 0x63438942258f06 0x202c112422b88ba 0x1b8400d84e708ba))) (q (q (w 0x894475822a844b 0x11740fd83b50eb2 0x6e00d84e70dc2 0x8e415b81d30049) (w 0x1e643f8822f0d82 0x17a421c85670be6 0x1174217816d0ad2 0x6e00d877e804b)) (q (w 0x1d62112c0250331 0x11c43a5422b87ca 0xe0c11542a98eca 0x13c430d86050f86) (w 0x11fc0fd87d70a26 0xcfc19d821f08f6 0x1adc3c0849f066a 0x1e0c00d82210ef6)))) (q (q (q (w 0x180c3fb88228457 0x14bc2a883830f86 0x11ec0fd86b70456 0xcd419f833b043e) (w 0x8843bd8783093e 0x87e3bf87810036 0xaa2115c74b0ec9 0x181443882bb890a)) (q (w 0x139435b84f10c36 0x8843bd87830efe 0x1dbc10f81fb0036 0x87e27985028037) (w 0xcd61e483e50f02 0xcee3c0891b0cd9 0xa9a20dc47f0a25 0x3ca153c053009e))) (q (q (w 0x13c153811b0282 0xb1c19f800f00a6 0xbea079c1c1038a 0x18a208dc035013e) (w 0x1f2c22141418252 0x11fc0e281c10eca 0x1ea44218252838b 0x94e30f86130b2e)) (q (w 0x11fc13d82790675 0xabc2af42a784de 0x13e41a381d306c6 0x12ec45784dd09b6) (w 0x117c24f879f10e2 0x1dbc0fd873d08ee 0xacc3d485f30f32 0x192a157c01b0e4e)))))) (q (q (q (q (q (w 0xabc3bd82230276 0xacc163c2a305a2 0x169400d872703f6 0xcee30d86050c3e) (w 0xcfe0e781d30871 0x1c9c0fd82a30f05 0xacc3c143478036 0x7ec16883638e26)) (q (w 0x187c2d2801b0e4e 0xf9c449447789e2 0x11dc099866d08f7 0x6c39383b50eb2) (w 0x714273876f08b6 0x11de22d822a838b 0x187c2d283470e25 0x1dbc153847709e2))) (q (q (w 0x1c9c0e286fb09d2 0xf9420d41c58036 0x7160e2877e854f 0x62c0b684ef0449) (w 0x220c40b422588ba 0x17cc30f85970316 0x15142dc43478c26 0x7c119836d061e)) (q (w 0x66412c8523007a 0xacc0c68817068e 0x15bc2cb84f30316 0x13c430987a90c3e) (w 0x1e04389846309ca 0x89c1cf84c90a56 0x6ec114848108fe 0x1b843bf87590382)))) (q (q (q (w 0x6c393876f038a 0x8aa00fc73d03f6 0xacc389403d89ce 0x169409f82d1044f) (w 0x7ec01e84f10c3e 0x1dbc0e286e108c6 0x7c00d87270efe 0xf61da8758803f)) (q (w 0x13c200fc01f0f05 0xed43bf41c589ce 0x127c239877a8467 0x7c3b781fb10da) (w 0x6c39387830566 0xfdc2058759027e 0x184a1b6c01b0e4e 0xcee3c1877f0676))) (q (q (w 0x11bc3f280f30459 0xecc37d87650496 0xcec27884e909ce 0x1afc0dd81a106da) (w 0x1dfc00f84570382 0x139c3b240f38036 0xc341a384f108da 0x1e0c3b7801f08ae)) (q (w 0x8a437087270efe 0xecc0e0801b0376 0x135441041a181e6 0xfdc12984f109b2) (w 0x3cc370818b0342 0xacc3b7801f08ae 0x6c393877f0f06 0x63406c82d081e7))))) (q (q (q (q (w 0x164c3cc856d0b3e 0x1e0206cc18b04b2 0xed4272875911ca 0x1814163418d89e2) (w 0x187c309861b0b4a 0x167406c86e1031a 0x3cc06180cb019a 0x1dbc00f845703f6)) (q (w 0x1c9c3bf87830566 0x62c12940d98036 0x88c21586e107ee 0x1dec32584c5098e) (w 0xabc08e812d0eb2 0x181415182d1103a 0x187c309861b0b4a 0xacc3b7801f03f6))) (q (q (w 0x6c393877f0f06 0x1dec23786e081e7 0x1ea440b82f70316 0x48c168859f0f32) (w 0x1bec3b288950cda 0x139427484e70f02 0x7ec07984f109b2 0xacc3b7801f08ae)) (q (w 0x6c393877f0f06 0x3640d2826081e7 0x6c00f80f30d1e 0x13cc282401b8e26) (w 0x1224243855e803f 0x5b4277823881b3 0x8cc1cc875881e7 0x20043474123899e)))) (q (q (q (w 0x5fa096c0c3018e 0x6ec22383ab0066 0x1204091417f88fe 0x6363bd801b08fe) (w 0x5d621d8175086d 0x6861fd84a70a41 0x1c9c0c685310079 0x20e20c6c77b0efe)) (q (w 0xe6401e41a587ce 0x11fc2408473099a 0x4b20ddc77f0036 0xacc1a38259061a) (w 0x187c2cb87130316 0x1e0c22b84f10ede 0x8cc3ac8399099a 0x11fc24081bb0dc2))) (q (q (w 0x13940c6877b0036 0x14ac01e412d8efe 0x4b43c0877f0ef6 0x6c23f84810246) (w 0xa94271403d8ef6 0x188c33686fb08fe 0x13c430886150266 0x9bc39384e7040e)) (q (w 0x146417e852f0eca 0xf9438e841b11a6 0x1dfc01e846b08fe 0x1dbc11386c88247) (w 0xa7430987a9025b 0x6363bf86e109ca 0x1f8c0b488110331 0x187c2b7846b0ede))))))) (q (q (q (q (q (q (w 0x1dfc37084e5053a 0x1214438876e8377 0x181423581bb0eca 0x1e04272829d0c36) (w 0x1b8401e87590246 0x91417341bb8efe 0xaac3f1817f0486 0x1d94291830511fa)) (q (w 0x13cc00d84850966 0x1b84104864b02a6 0xfdc175876e82ff 0xe6c0bf8335084e) (w 0x6ec104864b02a6 0x1e743d4818d0e4e 0xa7427986150c26 0x1d64091878109ca))) (q (q (w 0xed43bf803d0dc2 0x140a091c7830efe 0x14120bfc4f50776 0xa9a0c6c4f704ea) (w 0xd8c0ddc7270a5e 0x1fec16641c18f02 0x1d9413784e708ca 0x11fc1f288d30a32)) (q (w 0x7040dd803d0efe 0x1a3a0e0c7810eb2 0xb3c07c811d1072 0x1194278861f0b4a) (w 0x14643b2826f09ce 0xd8c1f288d30736 0xf423f820b0c96 0x157a111c77f0f06)))) (q (q (q (w 0x88c0dd41cb8396 0x6ee3c087590382 0x1e4a0e0c4f305d5 0x702111c4e50b56) (w 0x1dbc22f82278b56 0xf40dd84e50f06 0x73425b42298efe 0x1194115422d8976)) (q (w 0xed4114422b88ae 0x4fc39c42298efe 0x1dfc1da81ba8467 0x140c1a284b68377) (w 0x181430a879d0916 0x1b243b742398c36 0x6ec096803c84a7 0x9bc03d82a8825b))) (q (q (w 0xafc347814b05ce 0x13cc01e801b0556 0x97430a879d0376 0x1c9c38982530246) (w 0x13c430987a9025a 0x1dfc01e81bb09ca 0x121425b401b8eb2 0x6e00d8782825b)) (q (w 0x1d941e480a50785 0x139403d85070476 0xa763bf803d0376 0x48c28f82bb096d) (w 0xdf401e81bb0452 0xf9c0a8842704a6 0x9ec14287270cda 0x1814389822f053a))))) (q (q (q (q (w 0x186c2a6879d0f52 0x13c430f86150c26 0x139411483f709e6 0x1d643bf803d0376) (w 0x13c200dc01b0df6 0x6c3c141238fee 0xf4115877f076a 0xfac482401b8efe)) (q (w 0xc4081403d8a5e 0xbac26d84508207 0x4ec39941bb893e 0xa2c0d9859a8453) (w 0x94e00e88a88457 0xa2e295852d0e41 0x9540c5851d0005 0x62c22a400384ae))) (q (q (w 0x1bcc29586fc853b 0x71e00d81c6854f 0xb0a041c01b0105 0x6c14a42a98036) (w 0xabe00d8824852b 0xa42147c01b051d 0x6c14942918036 0xaee00d82e88527)) (q (w 0x852006c01b0019 0x6c00942158036 0x5e00d80168027 0x15020fec01b03f9) (w 0x6c3e442c38036 0xb3600d8854858f 0x181a00dc01b0101 0x14f40ff4081801a)))) (q (q (q (w 0x3400b85e083ff 0xba600b85cc85a3 0xe441c382cd001a 0xe441c3816a866b) (w 0x5c00985e48677 0x4c0404345801a 0x5c2e24081802e 0x10bc21c4363801a)) (q (w 0x3400982e886db 0xe7e0b2824a85d3 0x23521e1c42f0875 0x121421f43fb88e6) (w 0x5c00980188837 0x13d41df443f801a 0xd8e0098362877f 0x6c2168c01305a1))) (q (q (w 0x5ec4458471058e 0x11562528522858f 0x11be298852b0e59 0x191a23bc4a50971) (w 0x244327447f881a 0x7dc149874e8903 0x1f1a0d6c1ad0362 0x1fd40d641f7906e)) (q (w 0x119c23b41ad82f6 0x12ce0e484b888ef 0x1142263c4dd0a45 0x2aa250c4a1031e) (w 0x165c40c40ab8916 0x138e46b886e8917 0x13d60b281670351 0x234227bc1910d39)))))) (q (q (q (q (q (w 0x73c115451f856a 0xa5614a85168a43 0x8f229fc5f3007d 0x14fa2a0c23b0a42) (w 0x10e42f885e70ade 0x14fe117842f02da 0x1d4a2a2c86b119d 0x1dc22b3c75b08ca)) (q (w 0x6ea235c6dd08d6 0x95a0ddc5f30f52 0x135e26c84d711f6 0x13663b3845f0ec5) (w 0x13221b6c45d06d9 0xf8428c44c98956 0x144c1a986648ad3 0xe54039835e86a7))) (q (q (w 0x1ce24a830307e6 0x87a018c03106b1 0x5140d2421f89ca 0x6962748890828b) (w 0x212204bc4ef012d 0x974163430389da 0xd66275841a858f 0x2aa1afc4eb0f8d)) (q (w 0x11e406c40ab88f2 0x79e0c781e681b3 0xfa1cac45d0a7d 0x48403e403f82da) (w 0xa9405e824880fb 0x9627780248243 0x1f62152c4ef0729 0x23442be863d09be)))) (q (q (q (w 0x12ac2684395893e 0x15b401f441b8712 0x101c23f44958be6 0x11fe24e83e8880f) (w 0x146c36d845b0db9 0x117c23186e28957 0x1db422d87768a37 0x1bd422d86f68a7f)) (q (w 0x166e3e987548afb 0x167635a845b0d71 0x13622dcc0170d09 0x119435a44d98e76) (w 0x117c37b45c98d86 0x1fc41a145e78dfa 0xe3e1c784268687 0x14d2301c0b70fdd))) (q (q (w 0x2dc303453587ba 0x40605b81008c53 0x192e2cb863d0a49 0xbe2332c4ef0d49) (w 0xc241a08013002e 0xa843a643098616 0xaf40c3882c8cdb 0x1a3e17c871c830f)) (q (w 0x8de3118583046d 0xe9a04bc0b3012d 0x219c22340b387ba 0x6d40dc82c8888f) (w 0x153412986648593 0xa941b685f10ade 0x8bc277845d02da 0xbf40b042538316))))) (q (q (q (q (w 0xa961c4832682c3 0xdb61ee83ed0aa1 0x10922c1c0af0349 0x2740604623870e) (w 0x1a961c884248d3b 0x6ea35bc3010aa1 0x4cc33341bb8316 0x6b623881ac8d77)) (q (w 0x1afe03280690bb5 0xc82370c4710b45 0x23b2025c3290096 0x122c31e46fb84f2) (w 0xe241c9800c8917 0x1c4e296872a8dfb 0xc5a30bc61709e1 0x10341c7431788c6))) (q (q (w 0xaf40c784e2871f 0x9a407e80ee881b 0xd4a050c10d0142 0x10941ed839911a6) (w 0x70c07740fd87b6 0x4ec094863e821b 0x1a0409386448387 0x5408641278386)) (q (w 0x3f620280fc821b 0x23220e1c4090c45 0x102447143538812 0x138e1f281c287b7) (w 0x14bc07e868f0026 0x1ebc0a580ce8c47 0x188c008834106a6 0x188e44b852f01fa)))) (q (q (q (w 0x14bc07e8017001a 0x191429784e28c8b 0x142426a850c89c7 0x143614285828a13) (w 0x1c416787d51031 0xf9c13545838566 0x2135c429078a 0x7fe0ff83cd07aa)) (q (w 0x7fc10081cf0331 0x7fe1fb82228333 0x48a100c2b30ba5 0x240c1cb412389ce) (w 0x48e091862b09ce 0x167a1cbc381104d 0x9e409743c59076 0x4be13d812e8c8b))) (q (q (w 0xc3c393c5b50ae9 0x13cc2d585228e5b 0x175c201473989ca 0x59423685a28baf) (w 0x1cf61f188568e77 0x228a3a5c2bf0d91 0x62c14e845106d6 0x594222474d894e)) (q (w 0x5940db84430932 0x1a7c1e8824c8887 0x126615b88ae888b 0x543a7c3b50e91) (w 0x113a3acc0110016 0x161a023c451008e 0x11461178581092a 0x111224ac14b10b5)))))))) (q (q (q (q (q (q (q (w 0x44137827b04fe 0x248c35a444582ca 0x203a308c61109ce 0x1d64358861104de) (w 0x1d2422f80190266 0x1d9600880150016 0x9040d3831f0351 0xf940d4c71d0752)) (q (w 0x1a6c407816702ca 0x1ac43b281fb040e 0x1a9a120c6b90eb2 0x1d6435882410c46) (w 0x1ac2120c0150016 0x14623b2c7591246 0xf9438e876506ae 0x1d6435881b70962))) (q (q (w 0x59c0b281a88ecb 0x18440fd82070d36 0x9bc28785e508be 0x14bc2e581330eca) (w 0x1d243ac86b10482 0x2c00a80110032 0x115c22185c882cf 0xf2446986b48353)) (q (w 0x1d24272850700f6 0x90600880150016 0x110e20283d90851 0x9bc36784f30481) (w 0x139427886150f3a 0x12c40b381a90d96 0x4400a800b0e92 0x111c241821e8b93)))) (q (q (q (w 0x98c15e819911a6 0x1b243a682410d6a 0x1aac0b284f302ba 0x15bc16582350d7a) (w 0x17cc30a879d0c3e 0x139427886130f52 0x62c0b381a90d96 0x178412e85c50bca)) (q (w 0x17242588749043a 0x1b3c00a80110016 0xbf4242812282cb 0x1d2446983a70b8e) (w 0x48e00880150016 0x1b3c06185830bc1 0xf241ec83410f5e 0x2c00a81d90246))) (q (q (w 0x6a43ac86b10022 0x59c365827f0962 0x5942e587490266 0x2c00a80110032) (w 0x82c09d82d28033 0x1d2422f86b88247 0x59600880150016 0x643ac847b0d61)) (q (w 0xacc41a82a28033 0xd020b3c4e509e6 0x4b20ccc3e307b2 0x234c2f285c7093e) (w 0x19641f3814506fa 0x186c302854d0a1a 0x187c2cb88450cf2 0x181c27486cf09e2))))) (q (q (q (q (w 0x1ac43a481650032 0x4400a800b0eb2 0x4b431186ca825b 0x5400587590d62) (w 0x6a61ec88d2825b 0x54008812d0bc1 0x59c2f0412d8016 0x1e7430f85a504f6)) (q (w 0x13c430987a90c2a 0x13a436781650b96 0x1d2409680190c0e 0x59e00880150016) (w 0x1ac0a788f70111 0x183434d83eb0736 0x1ccc0fd82070cb2 0x4a40a082b50df6))) (q (q (w 0x1d6435881bd020a 0x172c278861f0b4a 0x181c27486cf02ca 0x2c3a4812d0032) (w 0x59c3658011002a 0x19641f588388113 0x9e41cd8149020b 0x1ac411482cf0c1a)) (q (w 0x13c430f85a50eb2 0x181c27481650b96 0x2c3a4812d0032 0x59c3658011002a) (w 0x17820dec0890cf2 0x4400580150402 0x4cc1cd81048403 0x8a40de860d023a)))) (q (q (q (w 0x1b2c04486790402 0x59409685cb02ce 0x1d2400c860709d2 0x2c00887590d62) (w 0xe6c41c4019802a 0x41600c868e8113 0x117c096c49f0e71 0x8bc13d891282cb)) (q (w 0x173438e855082cf 0x127c39c83b5037b 0xbe419e85e508be 0x1d2400c8331066e) (w 0x8062f085d30566 0xa7422084710b89 0xd7c1b5848303d2 0x1e742f985d70a06))) (q (q (w 0x13c430a86130472 0xe9c2e683c909ca 0x17041da85510e3a 0xcf419b82f905de) (w 0x6424f845f0662 0x171426f8002843b 0x11042db8471008e 0x12340f485790af6)) (q (w 0x17cc281835f0906 0x185430985970f3a 0x173427284f10c3e 0xfe41dd85510e3a) (w 0x30c10e832b077a 0x17041fb851d0766 0xcf419b82fb05f2 0xafc15b80190662)))))) (q (q (q (q (q (w 0x1d2422f85e1057a 0x1b32001c5e5093e 0x1ea40e085cd0c46 0x17943a482010ff2) (w 0xcc419b833d0006 0x13940de40038032 0x184a0dec4f1076a 0xcdc17c81bd0006)) (q (w 0x117c00c8331067a 0x11a001c7490bca 0x11840dd41bd8b6a 0x119415781e88377) (w 0x1792100c4b108ae 0xbe419e8201025a 0xc00c8331066e 0x1b3408285cd0e92))) (q (q (w 0xcf419b83310e92 0xe9a001c5d30032 0x11dc2af410587ce 0xf541e68277050e) (w 0xc8421182ae825b 0x2ac14385048403 0x4b403d421d8af6 0x1214279821f06ca)) (q (w 0x184c3d486150f3a 0x234203dc61b0c0a 0x34001412d8f52 0xb3400b82298b42) (w 0x211c07942418722 0x21f2079c7f10f3a 0x9ec313414d829a 0xcc1d5427789da)))) (q (q (q (w 0x174a14ec037050f 0x33a151c0cb019a 0xc8c151809d0092 0xb0c0b5833b0f5e) (w 0xb4e36781d907b2 0xb4c177c3b50ec1 0x23f418288d30066 0xcae38e82ee8067)) (q (w 0xeca019c0330f19 0xf1a1b5c37706f2 0xea4449809d01de 0xa8e151840507b2) (w 0x13402f808f0ca5 0x174c0ac833b0b16 0xea41d3809d05fa 0x5ac204871b0eda))) (q (q (w 0xb4e1d282d286ef 0x17c32981530125 0x9240ac826100ae 0xb4c1d5833b05fa) (w 0x76c0ec82a306ee 0x60438d81b903aa 0x1db427381690306 0xa743bb86e9005e)) (q (w 0x1740c1402f85de 0x756217890a8127 0xa7401980930dd1 0x174c20489168127) (w 0xf8c1ec80b902d6 0xa1c0c183a70756 0x10140ec801a83b7 0x2e42e987cd0812))))) (q (q (q (q (w 0x1d840ed80370306 0xcc3c6802f0126 0xf643d7801a806f 0x76c01b83a90bea) (w 0x1e3401780930ec2 0xf641d4401b8066 0x14fc0e2876c805f 0x10bc21d85e90c2a)) (q (w 0x139c0b487770a7e 0x1e3401982fd0eda 0x24e21781e4806f 0x60e190839905dd) (w 0x76e0da84af0bbd 0xc640ed88410309 0xa403285d30306 0x1c1c177402988e6))) (q (q (w 0x6c01b84730052 0x1e3a00dc78d0066 0xcac3c484e708a6 0x1db40b4801b0eee) (w 0x1e3401980370a7e 0xa60ee80308037 0xea2018c16d0125 0x2e41d4403387be)) (q (w 0x101404f83c6806f 0x2bc4194093805e 0xacc0c1c22f0266 0x3020c2c27f09da) (w 0xf641d488df0126 0xcbc19c83f48127 0xb0c188800c83b7 0xa1e1ec808083bb)))) (q (q (q (w 0xd7a14ec8d707d1 0xa8e27987950f56 0xa8a161c6310d91 0x13e417542a387fa) (w 0x16cc2da857701aa 0x6f60de857485a7 0x165c0c587fd0539 0x30214ec3e90bf6)) (q (w 0x17dc17f42ef800e 0x135c48042ff8b2e 0xf940e180808633 0x17743d482ea8657) (w 0xcee22c88a085d7 0xdde186815f0ded 0x148c31e82ff0c6d 0xb4e169804685ff))) (q (q (w 0x218a1bcc5f30f52 0xa1a10bc2170522 0x15f4469866303b2 0xa1e1da86f30bce) (w 0x87a148c3b50de5 0xff43e043918c2e 0xf3615f87388777 0x4da1f4c2b30a45)) (q (w 0x130c28c41378706 0x108e2d588d087d7 0x202021c043117d 0x3f2223c40f0822) (w 0x181a229c6f3054e 0xa1c37f44778196 0x85e2968216891b 0xa42227c30d089d))))))) (q (q (q (q (q (q (w 0xfa2257c6ff1246 0x1bac15983e98f46 0xecc06187990f52 0x12bc3a0848d100e) (w 0xdda26bc3f70dfe 0x1bd424684d71016 0xdde37f84af0e82 0xacc27887bb0a4d)) (q (w 0x1d0424683770dd6 0x12c438486ff095e 0x225c27143778e06 0x1bfc14883770dda) (w 0x1236197873486ef 0xcaa257c3b50dfd 0xddc1538453112e 0x1d2153c4af0de6))) (q (q (w 0x26c1d141e183c2 0xfbc060432b877a 0x111c18085f5074e 0xa1c11182bf0cfa) (w 0xecc1fb87030dfe 0x1c00782a70e02 0x1b421bbc6eb062a 0x1c2437885970d8a)) (q (w 0x13c439c86f30c3e 0xafc2728287095e 0x1c0438186ff0dee 0x1243758315054e) (w 0xa9e1bb80cd0cfa 0x88a1bbc2870445 0x1f8425b43a3857e 0x114e05d8628888f)))) (q (q (q (w 0x1bfa23bc0cd08ed 0x74c35744b78522 0x141c1b883ff0952 0x1e741bb87391142) (w 0x19f430a82bf0bd2 0xbf4183847709e2 0x1ebc37a83ab0dd6 0x2041b086f711fa)) (q (w 0xf241f383d90cba 0x139414386f90dde 0x186438084f30dfe 0x7bc0e9c3a9096e) (w 0x7bc1f1829083df 0x12da0e9c6ff03a6 0xa9c22941ef83b2 0x3c17742878cba))) (q (q (w 0xe9c08d83c68523 0x1a7401a84a28237 0x2040ee87af070e 0x12bc37981d30d3e) (w 0x24a01ac0f503de 0x12bc379803501ea 0x7a01ac1d3050e 0xd4381401f89ca)) (q (w 0x147c428815e806b 0x53c1f381468103 0x51e05c824c8127 0x53e00c873b0d85) (w 0x1b0a001c0030bb5 0xc2422040198032 0xf641f1836282bf 0xc041c9832883a7))))) (q (q (q (q (w 0xa1e0a983da83df 0x137426a8901102d 0x13c446e8258854f 0x191a177c4e5057e) (w 0x45a1bbc3d907c6 0x146c23540e981d2 0xdb61f2836c822f 0x6321edc3e30d49)) (q (w 0x524044418d89da 0xfe117803e8113 0x3ca018c45d0061 0x119403d40f389d6) (w 0x1dd422d876a80f7 0xe361c6837a8293 0xa0c00f81d11051 0x1e7430f854d09ca))) (q (q (w 0xf5c10f42838c2a 0x13cc27280ab043a 0x2ae2b985d5065a 0x10e20dfc1b5037d) (w 0x13cc1af41c98392 0x13b414287b4843b 0x9941318254843f 0x8400e81e484cb)) (q (w 0x94414819b08a2 0x5b4217822f0316 0x1ea43a884cc803b 0x3142cf84570906) (w 0x139427982cf0d5a 0xcb605b83a88043 0x17e42cb863907d1 0x20aa1ebc2b30bf6)))) (q (q (q (w 0xfa105c13b0416 0x163c3f886650162 0xfe2c985f90ada 0xf9c473445184ae) (w 0xc2e18583aa88a7 0x26c44082670b79 0x159429e85390462 0x228401181d102ea)) (q (w 0x8e2f4842f0786 0x15aa04dc2bf0d29 0x2e447e4175840a 0x1b9c231877483a3) (w 0x99e1898326840b 0x139c22d842f113d 0x124419f801e88cb 0x11219fc79d0bd2))) (q (q (w 0x244a022c5790b5a 0x1f6a138c2710462 0x11d2235c5310296 0x231c12c4475860a) (w 0xacc0c58463068e 0x7f21a3c61f0b2e 0x88414d82170b52 0x153414481a4842f)) (q (w 0xa6c01a41a58be2 0xd261a4854e8513 0xacc0c582a705fd 0x6a419a8322854f) (w 0xcd605c88ac85ff 0x1ebc0ec886905d1 0xcd41da875f062a 0xeac182883c88ef)))))) (q (q (q (q (w 0xd9c17f44a38f66 0x101417a43678302 0xb54077835305d2 0xd9c123828d05ae) (w 0xed43af81d90592 0x12402980bf0172 0x11dc19a80bd019a 0x1ecc2e642d58946)) (q (w 0xbd619a84a285af 0xc9c191853108e9 0x19440a9839b0576 0x156406d805700be) (w 0x2943ba86c50b2a 0x31c08f82bf0946 0xc5433986950f1e 0xed43af847b11de))) (q (q (w 0xb5437387190d96 0xed43af42bb85ea 0x1cf41a982e885ab 0xc6436242f58886) (w 0xafc063818b093e 0x14c43c787870eea 0xc6634a83b50ebe 0x81418c82f505a9)) (q (w 0x23f217ac6e70e32 0x9aa027c04f066a 0x46408982d903a2 0x13e20583b3009e) (w 0x3342e683350615 0xb5a027c04f0196 0x712089c0cb019a 0x62c0ad85f30c26)))) (q (q (q (w 0x44c1d9830d0eea 0xb54205804f0ed6 0x1c6410286e705ea 0xafc362404f8576) (w 0x165c3ba878f0227 0x46430f81c48233 0xb2c3b5805d0f6e 0x107c2c582fe8233)) (q (w 0xc140ec833503ba 0x1b2c47e81a911a6 0x814027811905aa 0x13e3c586e70e32) (w 0x163c3f880d7124d 0x8bc15982f31226 0xb14147411984f6 0x86c15480e882b7))) (q (q (w 0x237c2e540e9842a 0x85c17641d1806e 0x17c10742058536 0x2ec05b8002841f) (w 0x85e05d87b0842b 0x83a10dc18b08a1 0x11e40e6818703e2 0x9401f801d0336)) (w 0x5b422e8253044a 0xec18b045e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,131951194325124),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1966243),(13,1351806),(14,2576153255606599785452628997480489),(15,14020097521899533074492),(16,40047212550011432054132979680590397472),(17,2556434542301248728372048908394462233072836346617652224006),(20,108312969576589),(22,66800826099900788803485832),(23,15101288596),(24,31133566403653505653219348),(25,14698127508),(26,1474612),(27,14765432979),(30,1139540463197888669),(31,93997782959210404992401449),(33,886458763716739102561779728391),(34,32039522903107877290213380),(35,108210888628098510292271182),(37,127557309071495),(39,1135013221117526140),(42,14899536007),(46,125356473065513),(48,19948751844240868136501252),(56,314474553190408538990710325280),(57,1139536613564719249),(60,389300641935207681905832873525591345864708),(61,7646782895130054720405976321114141),(62,389300641935232441916208542080267184160785),(63,314474553190408538990576066592),(64,314470925933374897526839713823),(65,4422080338314117699579800034803847),(68,123709823377553),(73,140752589136017),(75,11363649242107862032389),(76,132505782591608),(77,9297870651718048931895),(80,103914654621847),(81,99516138307731),(83,37783433390982034291671069),(85,34712080154090341327987238397894703216697601900590),(89,16980336836),(90,99516473909395),(98,309521886338974364513270726688),(100,1787965339640979460),(106,119688342092277903713206338),(108,279807395833728110513388732462),(110,67),(116,4503172830366779974592985813885070),(117,139102919057565),(121,126035128835757662777286697),(124,1441221704109490207),(126,140754468741339),(128,8117414157133750182035),(129,66498188942734347585355909),(130,15101100189),(134,89620802142363),(136,1441187618913443871),(137,11437553339481138208799),(139,131952670613609),(140,4686035980413466746902),(141,67103500542402082072862854),(144,139100570427549),(145,1441214007528095761),(147,105563720646689),(150,15237582624166085640254),(151,4686035998006323879967),(155,106389641527148872808505361),(156,37783433336941040001228877),(160,38387859407305049750503455),(162,123709018071197),(163,103366241058963),(164,1135032458745421929),(166,62569032400989367489888392),(167,1876131),(172,287233222680611878381157646344),(173,7121303503895436451997),(174,108203546837467422882455593),(175,1062977070777974990),(176,107601666449312979251273769),(177,101167217836179),(178,4686036011203685048382),(179,37781330218940160975044630),(181,119860593524862),(183,1860056473481756734),(186,257511175503508768520681955336),(190,127558718234757),(191,14020088509751603486811),(192,1026915284316102788),(193,35061247124809994245414941),(194,4686035980413466746909),(196,1400637077774827528),(198,1711436585125765173),(202,107599010140684363347304516),(204,123709890871459),(206,342311508388257798),(207,10920940921525859852293),(208,14093884496543895789647),(210,13171966127071121825845),(212,15369773275),(214,9335083926778918805640),(217,1806001728584532012),(221,124826276857168573564903465),(222,59485184138906111196473273614839693356),(223,1135012671898640540),(224,14093884498193834369118),(225,140752589652175),(226,206716307046501),(227,102266259734690),(228,881448370804924729788666880045),(229,2150158270771006118243477641109550),(232,990897483285577792),(233,1013431426019033128),(234,36574286156398626024751140),(236,1843405),(237,1135030266232430748),(238,119860459266210),(240,918838238302544004),(242,257522057164172478927826354196),(243,108210298305266000844955695),(244,1026940575633997924),(246,1396146124410445839),(247,132506722082952),(250,128452426897000134244352014),(251,63145550647122476797166260155119796292),(254,1085473625552068770),(255,8227819882754733834302),(256,9298240004618901307588),(258,633901773564405265466955940000),(261,11806488226453558583313),(266,131951932645510),(267,1286277),(269,31133566345106710497402902),(270,14020097521898996146268),(271,1387177408264028189),(273,4686036011203080994878),(275,314474553374984092509960724574),(276,8855419053362740609158),(277,307041168638452088749129302044),(278,13577312605488242360365),(281,11806479210458210877493),(283,8458527442281703817503829112725540),(284,933444573054567718107344601165),(287,314473646385435442613838397520),(288,1080987620258488526),(296,87421308928120),(301,21103725755664602793293956060455157782),(306,1396149423549374486),(307,1044949476651892871),(312,37781330218942360132517910),(315,37781330218939061262123040),(321,113945944534689999508381741),(323,1153045213558087825),(324,139101174472756),(325,1157564208629153856),(328,98966516703367),(329,1139514621721690274),(330,9445872497402972487837),(331,14020097521897922011165),(334,38387453520386983515840553),(335,3547423),(337,314474553079768624539298619423),(338,1085495067438268552),(339,314473344043282059563471659049),(343,9298240004618901356740),(353,13171547294508356788286),(355,8449478080004202184840),(356,12819210398),(358,123709689569415),(360,119860593524790),(361,34897343597548064126260042776655155919173668405314),(372,1135026966690889852),(373,13023973340269412933726),(375,314474553374930017424165298198),(376,232751467765222564116929134614),(377,11437553318590417379350),(379,945899833727092297571810943031),(380,887298196832829572),(381,896305396087570564),(385,14020088513050473570349),(388,125908712800453),(391,179225630400518),(395,36574286183420223587663913),(405,32040039475003333070569493),(406,14765236371),(408,923326993851793540),(410,1135006621899997308),(411,932334193106534532),(413,107598678099293235598630980),(414,986377388634980484),(415,8458079279276121550873565743300653),(416,119860593524899),(417,126034501659974902867107860),(418,119860593524838),(419,933473889690183326099485155369),(420,14020088513050675093573),(422,126034501605920164077404172),(423,127557107761288),(425,140752589545632),(426,1135030266030686356),(427,1080994217999245484),(428,107599010140684363212816420),(430,9445872500153832145056),(431,14020088513050473963612),(433,981897982156013608),(434,113945944521174806136946767),(437,16040714390),(438,139103053660256),(440,14020088509750529450013),(443,123709890871416),(444,4605276765716546283459627806396654829693403202),(447,13023973324872827199510),(450,277330608654923736974124138512),(454,72846562295392469364818062),(455,8302025738897511932049),(456,38388007003782237519675484),(458,314470925970277392872976605222),(459,111225344864159682825822285),(462,1085495066833854599),(463,101167217795220),(465,38388007003775639509983263),(477,314474552489432272435614580767),(479,126035128804232467466305562),(481,107598678058758090038738980),(482,1445725307562344510),(486,38388007003778938715955231),(488,99515802632220),(491,13245334262553636167702),(493,140752589668557),(500,945879886451019090203496603670),(501,9482765997098351075516),(509,9445818463006959730857),(515,1013432525396369528),(518,314473646274736963223181254703),(521,1008928926910234782),(525,9445818460806728515759),(528,123709823869082),(529,314473344264683521396938883134),(534,132506252222621),(536,4464580473187998277652),(543,981897982155915292),(546,89618586804285),(547,13245271212161739063376),(551,13208765033582005379170),(553,15100780677),(554,14093884496544566591535),(562,544994935452770372),(563,1720444884831576111),(565,1085491220019945631),(567,1157557610485874752),(573,15100977309),(574,11363739315200122454036),(575,13208945173718607781929),(576,62870636594528677679530000),(581,1724942982874325014),(582,123160269267102),(586,1153045213625196703),(587,1080994217999302828),(588,1720444884026351671),(589,1135037413527748780),(592,108203030288100962167349295),(597,125355600846953),(598,16108085422),(601,111225344864161882049978405),(602,9445818463005818880111),(611,1720444884026376243),(612,77380144848956864553672879),(620,131956697145449),(634,1044936280432255139),(635,17614360195764928077432756408097587204),(638,38385793119740276307787798),(644,1711436585126035516),(646,11363757365882650009629),(656,307041168638452088749129244700),(666,139103053660280),(669,1396185707164516383),(670,1751958533056086060),(671,125352782274665),(672,419248481433552829839782970026420777222164),(673,1823994134176776196),(674,1080989266169765993),(675,75324599894032),(676,126035128903311657187844116),(677,16980148381),(678,3547445),(680,1008926177124515936),(681,11474446839726003904543),(684,3514649),(685,3547417),(687,262470492037476332793191841836),(688,3514655),(689,1134992874849968189),(691,8855464099249048592480),(692,1139540462795194525),(694,3481897),(696,1769972931565568044),(699,14499618272979467206722),(700,1819512527466643500),(705,314474552304843223513463783446),(706,3121461),(708,139104060407869),(709,14899290247),(710,8191075032088595030158),(712,1720444885033402462),(715,3547447),(716,1261083214357905428),(717,1026943868463816800),(718,125355265302633),(720,1080983771162443888),(721,15571132580),(722,3547457),(723,623994324093810174514053849224),(724,8412562077158187901096),(725,210564597842024),(727,114362498031749),(728,3187015),(731,3318087),(732,65894058146376852752597022),(733,218259098591250),(734,15385134060406556999730),(735,2150128559605231334346751075393563),(737,103366442524819),(738,756685010740740136),(739,1026900988382969956),(741,864771401797632064),(745,80273342496894),(747,262472306053458110236139733022),(752,80273342496822),(753,14094708658021262041135),(754,80273342496870),(756,3416421),(757,3449189),(758,657600871001948200),(759,2924825),(761,3383655),(762,1679508),(763,3449191),(764,3481959),(766,1008886589873487968),(768,2535603292889062664220725840937040),(769,16979828883),(770,3481969),(772,3023129),(773,15237560107816880586802),(774,657604719426961424),(775,314470321470415540720478142508),(779,209465086214248),(784,421967749342159459622661963987299036446724),(785,1139534413736067204),(792,3137893),(793,314474553079809160784370073648),(797,11275083816),(800,132506520920200),(802,4685909879623765975069),(803,119860593524856),(805,1400689311288639550),(811,13909340484167639949353),(817,16175112399),(818,11363649242107862130708),(822,140754468479133),(827,125352446599222),(833,1004416529646256264),(834,711649014467035166),(844,1400689311288770622),(846,810733704968315012),(848,4686022490505305563183),(852,13758939269),(854,36574286156377732686512160),(857,120960239321221),(859,1008926177124458592),(861,1008892084880941089),(863,1080956829100482672),(864,11437445230550093045801),(866,11437445230550092947487),(868,14093884498193834369086),(875,314473344264642967556929617951),(880,15369314468),(888,1085491218543353992),(894,132505782591621),(899,1085495068646211720),(905,1157564208629350464),(911,4362592287),(915,1472735356159115308),(918,32039412231650634287644678),(923,299616552193046385068060434461),(924,4686036011203483729982),(927,138553766912117),(930,1153060608935755996),(932,80273342496888),(933,115457101809203891151495199),(935,80273342496865),(968,126035128867289459990429732),(970,14093884498192558907423),(971,2353039321721917269672125079879748),(972,3383607),(973,14093884498192760234015),(974,3416445),(976,837758051981418645),(978,2576140873485828577022894038941727),(979,1396149973036736534),(980,3383679),(981,3137917),(982,846776247090577545),(983,15101190294),(984,1212549),(985,1482885),(988,13208364209916567396422),(990,19647073926779507122102294),(991,1153054010859307228),(994,2548021),(998,14899396743),(999,519972560685230346670207241320874834755615),(1000,3137857),(1007,139102986403949),(1010,896315842521899142),(1011,109412279795844),(1012,1153060607593291957),(1013,1396149973036711967),(1015,16979828884),(1016,3416373),(1017,13758603411),(1020,981897982156210240),(1023,8781650092015765151889),(1025,14899470471),(1026,314473344153958015459305963568),(1028,36572293687334791498874900),(1030,4612235510911798231069),(1033,13758603412),(1034,14020520895449146540148),(1036,1396180210076278806),(1037,15237582613718174720022),(1039,3137847),(1045,11806488200064608370720),(1047,1080989263283986486),(1048,127557309087877),(1049,287221736446443471758726266900),(1054,8412544059460069523588),(1056,13154820243),(1057,1720444882952634419),(1058,1396185707164639263),(1065,3121509),(1068,2535603289261842429467073706270749),(1070,1153054010859184288),(1076,123709756588182),(1084,87421510385811),(1085,87421711712403),(1087,1080994217999442092),(1088,170428463505427),(1090,1026918033095172228),(1091,108202698242201285109932073),(1092,14093884489946423025695),(1094,936862535100989575),(1095,1396146124343336982),(1097,14765432989),(1098,16980025501),(1099,2072781),(1100,122609238007928),(1102,11437553315291882471446),(1104,107598678076773038438522948),(1107,108312969494662),(1114,12885696576),(1115,12064648055249806393410),(1116,62870636590033325060661368),(1118,918843186306121848),(1121,13208332683068297371689),(1122,1032289),(1125,1153045213557817503),(1128,14093884491596093440062),(1129,1876188),(1132,107598678099293235598630948),(1133,1013430876330533049),(1135,1802373),(1136,314474552489265612859512143894),(1139,14765236357),(1143,15100797063),(1144,1013431976714281105),(1147,123709823770784),(1150,1876116),(1152,170982179242088),(1160,1396149973036736543),(1161,19647332235249081641074710),(1166,122059683520647),(1171,11363757332347545362452),(1172,14698111124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716181,get4 s2716181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96117803f0d81 0x211201fc0c901a9 0x8bc10d40c98aa6 0x61e142843081ab) (w 0x1a4408088ef0005 0x21140a8845307ce 0x9bc14285970cde 0x13a427884310c3e)) (q (w 0x16820cdc3b50eb6 0x3f41f288970386 0x227431041f18a5e 0x34430f82830b2e) (w 0x66c27880a90162 0x8bc27487430ef2 0x7c43c384f30d42 0xaba054c3b50eb6))) (q (q (w 0x115c26c830503b2 0xed43ad81f10152 0x21ea054c7890ee2 0x85c001419b816e) (w 0x7d20cdc8030336 0x7b4254818f03ce 0x178c0fa41e7857a 0xaf40f684a9031e)) (q (w 0xd4c1ae85a083db 0x2a43c241f581fa 0x211440f87948153 0x9940f58520841f) (w 0xeba10dc25704aa 0x5861e4850102c2 0x1e9c12b81eb09ed 0xdc43d241eb845e)))) (q (q (q (w 0x1e743d485230a4a 0x123c30a8613057e 0x119427886910922 0x1dc426c80cb09e6) (w 0x1cfc2d087af0f12 0xf241ec82fd0ece 0x23f40ec87870cde 0x11ec05c80371082)) (q (w 0x7d2112c74303e2 0xa0fac29b0a5e 0x2a401a82250f66 0x165c01142258f0a) (w 0x187c30a818f0316 0x136417e84f105de 0x29447e83ab0ece 0x31c27287430ef2))) (q (q (w 0x1bc1a640238ee2 0xf541a4848f0272 0xcfc2bc860f0a86 0x15c1ff82c70ece) (w 0x112c22682310dc6 0x36c3ca8523031e 0x14ec44082550d8a 0x165c2ad879d0f52)) (q (w 0x6430f86150c26 0x31c27287430ef2 0x1be27982bf023e 0x45c26c86bf058d) (w 0x1dc4011806f09e2 0xe400780350032 0x19bc3c4813989ca 0x23bc3c3869108f6))))) (q (q (q (q (w 0x2a4112803503ea 0xc4c19041f58f0a 0x13640c882ee844b 0x29447e87710046) (w 0x13642784023818e 0x2e447e85590c3a 0xe402c800301b6 0x1bc2784059823a)) (q (w 0x19bc47e877109b2 0x1e1c272805902a2 0x31c3d9878903e2 0x54c326814b0d22) (w 0x2e409c800280b3 0x7c43c3802300b2 0x19bc01a87b30f12 0x7d40a5869102a2))) (q (q (w 0x1d6a011c7850152 0x1c543c28023076a 0x7e30b801e8047 0x166188840906f5) (w 0xcda037c49d0e71 0xd2c0ce4139804e 0xd0c05281608297 0x54e0b685e90f22)) (q (w 0x5860b687f1046d 0x3ce0b083c901e5 0x126a02ec05d0069 0x5b40f2416183c6) (w 0x1e740fb419d845e 0x78e24284eb0bd2 0x8720f8c2ad04e1 0x28c01a41f590a6)))) (q (q (q (w 0x2340eb80748147 0x4c11440758122 0x2f401a408d802e 0x2f613c81828123) (w 0x60e1f083f30119 0x75e1ee83ed0119 0x7de42287c50cc9 0x18f4114c5971089)) (q (w 0xf1c04f82f8846f 0x249a129c3a711be 0xa1427685050b0a 0x5cc022426b815e) (w 0x103411f833b031a 0x17a424f848511b2 0x1e74279830309da 0x11622c81c10c6a))) (q (q (w 0x1b220c6c3e70659 0x3e615a80f90fa2 0x9c613584850e45 0xafc2cb863d0d91) (w 0xacc0b3428f908a 0x1ca4138866082cf 0x48c32142718e0a 0xacc41941238e2a)) (q (w 0xb34133429b845e 0x10bc3cb4267811a 0x20bc22c849f09d6 0xaa638a870f0e1a) (w 0xab606580cd0b95 0x1804312838106f1 0x127c242845906be 0xb4a157c4f3085e)))))) (q (q (q (q (q (w 0xabc1e78419088e 0x116421781c10342 0x68624f848509e6 0x17a419482fd0675) (w 0x70411f863506fa 0x8fe24284f308b2 0xd8a157c3f111cd 0x45c39c42bb880a)) (q (w 0xf7408d83a8858b 0xa6614c8034859b 0xb4e0e98309074d 0x8720cac4590329) (w 0x68627581a10f56 0x4da11bc2371111 0xe5c00042d586fe 0x74c46984aa85af))) (q (q (w 0x7fc37342d98dca 0x1ba415f889707b6 0x19ec37286d305b2 0x7fe2988399092a) (w 0x74c0ff82bb0f7d 0x1dc08341ff8a62 0x187c02c85bf053e 0x1274254848f0922)) (q (w 0x1cfc39c839109e2 0xf9436d86dd0dce 0xafc36f86d50cc6 0x1ba41cc84950cf6) (w 0x4741b086e50da6 0x1ebc06181c30792 0x7fc42e81510cb6 0x162c03640778a62)))) (q (q (q (w 0x1dc22b8831064e 0x7fc14384090622 0x12aa03bc5310732 0xed436c41078cc6) (w 0x1de372807703ff 0xd408088450cf5 0x165c32d803702a2 0x187c03d83c904de)) (q (w 0x12140e28391003e 0x1b7c36a86db0a8a 0x1b9427286e90dc6 0x210434e87ae80f7) (w 0xc1447e82d3031a 0x1dc2e2807b0352 0x1ee369863b0db2 0x196c08b80af030d))) (q (q (w 0x1ec3d98453006a 0x18ec36c86e500ee 0x1f14286407b8da6 0x127c16241179222) (w 0x1b8c37486e50dba 0x1ba4477867b057e 0x1b4c31d86d900ee 0x3f41b1407780f6)) (q (w 0x225c1f2852f0386 0x1b940ff80770dce 0x1ee06583b280ef 0x3f624484b30871) (w 0x184c2cb87a907d1 0xd20a8c2b30c3e 0x13b42a4418d88f6 0x5be0b7859e8577))))) (q (q (q (q (w 0x10fc174827f0ff1 0x6ac12181ae858b 0x5de0bb80348357 0xd20d7c2470069) (w 0x92401a42478496 0x92e14680348493 0xd2126c24d0069 0x8d4060424f849e)) (q (w 0x2e605c80348183 0xd205fc0bf0069 0x97401a42438486 0x5e60bc803484bb) (w 0xd2146c7ad0069 0x8d412f417b82f6 0x916122803484bf 0xd2149c2930069))) (q (q (w 0x2d401a42d3912a 0xb662d48034816b 0xd20b1c1630069 0xf4401a42ed8f66) (w 0xbfe449803485eb 0xd2181c7e90069 0xb1c01a43098fca 0xc2e1cf8034858f)) (q (w 0xd2090c1210069 0x6b401a417d82fa 0xc6611a869c835b 0xd201bc0370069) (w 0x210401a433b907a 0xd0e2e18034867f 0xd211ac2350521 0x74401a4205840a)))) (q (q (q (w 0x51e0a3803483a3 0xd2148c3350069 0x6ac01a404f809e 0x10bc24f8046806b) (w 0xf7c1f7808c808f 0xcd6279880c8357 0x5fc13184670395 0x1e7400f83650972)) (q (w 0x1ce430d86050c2a 0x8e430987a90b22 0x5fe27984e509e2 0x175c15c82c10155) (w 0x16e2055c3ff0802 0x1d220e5c013001a 0x902131c0630b5e 0x9bc1264241870e))) (q (q (w 0xeaa1a5c50b02d2 0xd3619f8749017e 0xd4e1be83830901 0xa4c28782130835) (w 0x1b1c2398327051a 0xb542a342138dca 0xe5c07188b685ab 0x17dc3028109008e)) (q (w 0x18f431b8639053e 0x115c3b988d1093e 0x84c3c282d5064e 0xf243a3877d00ba) (w 0x31c15f8769026a 0x1e4030421386c2 0x36c08582810076 0x199401dc0970476))))))) (q (q (q (q (q (q (w 0x37c3f885590ac2 0x2114178858f0b2a 0x84c11784ef015e 0x31c1fa81dd06e6) (w 0x1a4c2468413057e 0xfdc36387470efa 0x19c409a84150782 0x2262030c8fd0ed2)) (q (w 0x1e32030c0610bea 0x87c2a6862f052e 0x177204bc22f00f3 0x1e143c681370376) (w 0x174327846d0ee6 0xc8c19085ed04c6 0x2e41768749062a 0x225c1a8878b012e))) (q (q (w 0x4de1d283c907ee 0x1dcc2aa87990d89 0x15c06385ed01b6 0x2e40c488448377) (w 0x31c02b80270376 0x1a4c1b98323057e 0x226432381dd0f1a 0x1b1c05283a5026e)) (q (w 0x1e3209bc1350782 0x186338813700c2 0x9da0c4c531050d 0xacc11780c5086a) (w 0x1c9413d84f309d6 0x2dc01740c588b6 0x31439181850cd2 0x14fc298811d0292)))) (q (q (q (w 0xdc3df8427059a 0x77419e83d9080a 0x19dc2ce8301062a 0x115c3208707064e) (w 0x514344402f8732 0x2f408c80c70cd2 0x83a05ec4e50566 0x1254212868907ee)) (q (w 0x2f605e87230a62 0x3163b480370e1a 0x9fc344802f0dad 0x171c33488ef0b16) (w 0x1c3405e82ed031a 0x1da439f8427023a 0x1dac06285310e46 0x234c3b687bf0a56))) (q (q (w 0x7640f440bd8732 0x234c05e8409080a 0x1e1407c878c817b 0x1cac349877304f6) (w 0x100406c40c58f16 0x8c44218455086e 0x1ea412a84dd09be 0x185430985970bd2)) (q (w 0x13643b881c50c3e 0x36615f876309ce 0x28413080c105b1 0x109c29880fb0f42) (w 0x3641cc86f10f7e 0xc5434583b30186 0x94c04f88ef0b16 0xea41e3877705fa))))) (q (q (q (q (w 0x1ae43b988df074e 0x234c1dc84050e1e 0x188c3ba409f81ba 0x7140a887390e4a) (w 0x16415f8457093a 0x162c026868b064e 0xea404e85e511de 0x30c35987630e1e)) (q (w 0x102418887730eee 0x28646987af070e 0x764050809f0689 0x5408d8016813f) (w 0xc6406087af0766 0xfdc050c1d911be 0x9fc35640d991de 0x139c22d82910566))) (q (q (w 0x174c3a4852b03a2 0x178409887bf08d6 0xbd42e3860d0006 0x22406c82ed006e) (w 0xfdc04f88d311de 0xa4413f87368113 0xdc17a868503a2 0x78401481ae81b3)) (q (w 0x13413084c5011e 0x162c1d986f1073a 0xa62988399062a 0x1d24273845b01b1) (w 0x14ac0aa80290bc2 0x2f43df84270a62 0xfdc0ec809f0732 0xdc1d382ed0112)))) (q (q (q (w 0x16c42e783b6811f 0x127c22c83d7008e 0x1e2c1618194817b 0xafc05e872b0c46) (w 0x1e143c686930802 0x30c20a87690e2e 0xfdc00183150766 0x17cc2d98046817b)) (q (w 0x11e424386130aee 0xffc06cc46509e2 0x121423240f98802 0x1a520c2c78f0237) (w 0x46e0c280f90236 0x1a243b5849f0799 0x8c39f811b0eda 0xbda08dc4d90c46))) (q (q (w 0xafc0a884f10916 0x1a243918767093e 0x1e1a0ddc4d90eda 0x1ab4137827f0a32) (w 0x364394866f023e 0x139c20083ff057e 0x1ab20f0c4650906 0x61408f82b10b12)) (q (w 0x7843c486750e5e 0x786232848309ce 0x1a04348849f02a1 0x6ec0e281e10d2e) (w 0xecc06180dd0236 0x13641fb8003062a 0xffc27380d88237 0x1c3438a867f0802)))))) (q (q (q (q (q (w 0x2f426c811b0e36 0xe9c01b82fd011e 0x27c06e88d305da 0x8d405040898112) (w 0xd02044c3f70112 0xbe43d7810d0842 0x21a4009408f819e 0x55205ec3150f5e)) (q (w 0x1efc21385310052 0xe9c46f81d90732 0x10a41cd81548053 0x201206cc533084a) (w 0x13c15f803503f6 0xd60c2823f0d2a 0x1db434483a30ed5 0x1c6201ac73f006a))) (q (q (w 0x136401a871b0552 0x13ac11f40358046 0xd43b4878d0f16 0x8c17e837d0636) (w 0xd6431881c0806b 0x1c62086c7690f16 0x16ac0e085270136 0x127c04dc10d0e7e)) (q (w 0x115c0d781690036 0x1094213832705ca 0x146406c8023006a 0x3bc0dc826906ae) (w 0x26c00d403585fa 0x236c17181af02d2 0x20c0aa86230046 0x127425681b503f2)))) (q (q (q (w 0x70c47b805908ae 0xf1c046824104ce 0x1340288029006a 0xc5405e83b10092) (w 0xe9c06082fd011e 0x76404f88d311be 0x101405040298112 0xdc04e87af002e)) (q (w 0xa4201ac1d9001e 0x74429582b30446 0x174c22d846b0f7e 0x1d242e380030bc2) (w 0x27c46980a111be 0xa420588ef0112 0x6541154029806a 0x73c34686890d22))) (q (q (w 0x11f442282f304ca 0x186c117843103ce 0x17a430f854d0b2e 0x13c430985f30c2a) (w 0x48a01ac4e909b2 0xf428c870504de 0x11940ca84830e32 0x119201ec70d0e2a)) (q (w 0x1e240c280838fbe 0x10c401a826f0eda 0x18542d285e9007a 0x13a407a84f10c3e) (w 0x82c395403589b2 0x1e2c3cc86230b3e 0x1a4c327828f108a 0xd438b87850f1a))))) (q (q (q (q (w 0x23c405b88e7014a 0x76405e80c30762 0x6341d382fd11de 0xd6469809f0052) (w 0x12fc1e3838d0025 0x1efc213832701f6 0x12402680350732 0x76418a80bd0762)) (q (w 0x11cc27a40358052 0x1a140a0869b03f6 0x51412f85cb0062 0xe64216822f08b6) (w 0xbe43a485d309de 0xd42e380030bc2 0x27c46983a705fa 0x2dc0c688e7014a))) (q (q (w 0x7aa014c3a90052 0x9d430f84790b2e 0x13a421884f108ca 0x116c0f2817102e6) (w 0x2112018c22f085e 0x2bc33a86551202 0xc622d84e90062 0x1b9c2ac85990de1)) (q (w 0x47c06a80af0b2a 0x1a543c78673108a 0xafc08b40318062 0x1db434486690ed6) (w 0xaec30a40318062 0xd6057828509e2 0xc433b865f0e32 0x87a018c0dd09d2)))) (q (q (q (w 0x1e2c11788450f8a 0x1c5c338878d0d26 0xc3c44340318062 0x115c2d8805b007b) (w 0x1bc419385cf0dca 0x105406d8057076e 0x16542ac85930bf2 0x14a40f985be80b7)) (q (w 0x123c19582f10216 0x22615f84f30922 0x17a4275834b0879 0x2242de408f8f3a) (w 0x1f3a044c4eb09e6 0x16c044823109e6 0x16542cb85610c7a 0x1ebc061838706c2))) (q (q (w 0xafc08f842f0efa 0xefa02dc48f0922 0x63c2df855f07fe 0x95429d84e10462) (w 0x23c248848f00b6 0xbf4018836101ba 0x2540ee80c30756 0xf9c338877d0792)) (q (w 0x27447e8769085e 0xafc1f2878b09e6 0x1e343d780cb0d26 0xf8c1ec80170e2e) (w 0x174202dc0150052 0x36c1db80ad000a 0x64437286f100ae 0x163c2ab853b0d8a)))))))) (q (q (q (q (q (q (q (w 0x77404a841500b6 0x19c408f80c301ba 0x32c34982bf07ce 0x5c38b878d0f5e) (w 0x5401483e307b2 0x14c411083fa80b7 0x840a486ac8113 0xf32010c73f0566)) (q (w 0x1c8c237868108b6 0x1cba010c1270042 0x14fc34b86750e6e 0x16424e84c10042) (w 0x5540df842b010e 0xa3413781610112 0x1cfc00786f100d6 0xeac17e803100b6))) (q (q (w 0xe1c20480c30196 0xf241f3809503ba 0x5c3d7809d11fa 0xf941f1801507b2) (w 0x17c0ac400f8052 0x6c17786890c7e 0x10ac16f814702d2 0x14c40c4804f0316)) (q (w 0x58c083826100ee 0xeac17e8031001e 0xe1c20480c30196 0xf9c04a801503ba) (w 0x23f402d873f0792 0xf6400b87af013a 0x3e01483e507c6 0xbf40a3816903a9)))) (q (q (q (w 0xb7c044833a8043 0xb3a027c5310856 0x18bc38285a50e3e 0x9bc0b08507009e) (w 0x1c64279811f0042 0x1c3433b865f0cfe 0x16c39f800f0e36 0xf9c1f283c90062)) (q (w 0x30c1c380950012 0xeac17e88fd0196 0x27400a81dd0812 0xf8c1ec80170f5e) (w 0x13c392400f8052 0x1dd413781610b06 0x1dd42b1807e8063 0x1ce40ef84b480b7))) (q (q (w 0x9740838181110a 0x51c02d87250a62 0xafc08b80310492 0x1c3c34584eb023e) (w 0x19ac3b987770ec6 0xf941e4800f0eea 0x30c1c3800907ce 0x27420488fd0196)) (q (w 0xf8c1ec80170f5e 0x13641c840098052 0x1d8c3b884eb090a 0x3e3ba87730eee) (w 0x78c08c80a904e1 0x141c13782fd0042 0x13c430a879d09e6 0x1a243a587668043))))) (q (q (q (q (w 0x13c430987a90042 0xafc07c88d08043 0x843b586950f0e 0x184c3d482fd01ba) (w 0x1e22010c73f09e2 0x84018c76d030a 0x7d40ca402185fa 0x1c3438a871900b7)) (q (w 0x136401040778e36 0x1e2a010c2fd00ee 0x1da43c2878d00b6 0xbf4004800f0042) (w 0x27406588fd0756 0xf2400b87af0186 0xf9c1f183d907ca 0x3f439340098052))) (q (q (w 0x17ac30280470932 0x18ac31685f30f52 0x874275840d0c4a 0x13cc24f842f08b2) (w 0x9c131806c8043 0x80419184710b16 0x843b4830511fa 0x1c5c3c2878d0f16)) (q (w 0x4e2010c3610efa 0x23f402dc3230b16 0xe9402d4087860a 0x1dac1e6868880b7) (w 0x12140118728811f 0x8e278846502a2 0x1e1c15f80f90845 0x1cfc04780230d2a)))) (q (q (q (w 0x8426c80770062 0xbf400c808701ba 0x16424e800f0756 0xc1c00188ef009a) (w 0x30c043805b0756 0x9040ee87af0812 0xf941e48019011a 0x2401483e307b2)) (q (w 0x16415f806e801f 0x124026868b005e 0xeac18385e511de 0x1ddc38786b900b6) (w 0xa41f287750ee6 0x1ebc00783990012 0x19ea00cc3110812 0x1ce415f84f10cae))) (q (q (w 0x8e15f829c8043 0x23c01086950dce 0x1cb418b40218e7e 0x1ce442c82b90582) (w 0x1c64369842f09e6 0x1c44386865f0cfe 0x982010c73f0042 0xcec126802f809e)) (q (w 0x1db400d86e901aa 0x1b9200dc3990e36 0x1c5c3b486930046 0x115c25e801b0042) (w 0x16c378832700b2 0x1c01c8049009a 0xf941e480cf0022 0xe64004802907ce)))))) (q (q (q (q (q (w 0x30c007866306c2 0x6418884090f5e 0x93424d802e8037 0x171c06a81b70616) (w 0xe9445385c505f2 0xf9419186f1060e 0x1a9a010c39907c6 0x1a6c03682a70312)) (q (w 0x1ec419b40238016 0x1a9a017c31100b6 0x1ce401182b30112 0xc443d780c30042) (w 0x6dc24d86cb0032 0xbc2ce83e307ca 0xe64204801b11de 0x3c33180290012))) (q (q (w 0xbc35186cf0d8e 0x24014801b11de 0x66204800f0732 0x16941598445059d) (w 0x4c4298861f055a 0x183446584eb09e2 0x1b1c36786cb0b3a 0x2c35186b50cb2)) (q (w 0x33c01787ff021e 0x6424e838d009a 0x2401483e707ca 0xc4420487af0732) (w 0x72a00cc00f0cc6 0xb4424a818b0a76 0x1e7428382c50a62 0x13c430f86150b2e)))) (q (q (q (w 0x115c23984f303a6 0xbe4272832102d6 0x66400682e905f6 0x641bb83450026) (w 0xf9c004800f0732 0xf241f283d907c6 0x7340e440098052 0x16ec2ec8402801f)) (q (w 0x1ea43058525077a 0x8bc13c89128033 0x11c40bd84488037 0x8e09283ba8043) (w 0xa623686fd0651 0x10e423e814b0785 0xbe217845b09ce 0x57a018c38b1119))) (q (q (w 0x2cc024c3f50926 0x198c2368305112e 0x16601388fc809f 0x1104279848304d5) (w 0x24182870b0ec2 0x199c027875f08da 0x1c5a02dc3b50012 0x1e2c3ae8671012e)) (q (w 0x16c004804f0012 0x892027c305074e 0x17f202dc0130712 0xf9c47e80b70e9e) (w 0x234c1f783df00b6 0x1b6182846d009e 0xf7c03680590051 0xa6182804f11a6))))) (q (q (q (q (w 0x13e014809111f9 0xc841d383990091 0x53c17d8331066e 0xc14014833f08da) (w 0xe4c0254049809e 0x5f4182804900b6 0xc92024c46d0052 0xf04025c3150b16)) (q (w 0x5f4024833d074e 0xc140a78029067e 0x1324149402988da 0x1cc29940498a1e) (w 0xf9c049838f011a 0x19c432786930352 0x4cc09d81290eba 0x474014872b027e))) (q (q (w 0x1d741828104809f 0x19c01688fc80b3 0xa40d48241023a 0x1d744698377010a) (w 0x47c34981310c9e 0x23f2016c0590ce2 0x1d403180030b1a 0xddc2038085005a)) (q (w 0x1a4c32788d307c6 0x164338811f0262 0xa43ae81a90482 0x2dc47e402d823a) (w 0xc6031803080b3 0x3a41ba82630645 0x16e1c580851172 0x16402d81ab074d)))) (q (q (q (w 0x4740148305029e 0x1a4c09e864f009e 0xb409a86710256 0x1c5c147878c805b) (w 0x1e2c47e80910ee6 0x234c014878507e2 0xcbc45e404f8d26 0x2dc05d87490626)) (q (w 0x234a027c8fd009e 0x13e014804f0356 0x1e3429a83350f15 0x8bc09b83b30622) (w 0xc1419f809d0e2e 0x23f4469804f0ce2 0x162c030871680b7 0x234c013805b0006))) (q (q (w 0x13e027802911fa 0x13c02dc0090eb9 0xafc1fe8394809f 0x115c0c580678f1a) (w 0x33419287730d26 0xa43c2830500a6 0x53c16386e50e2e 0x2e40014053809e)) (q (w 0xe01488fd05da 0x1843e6405380a6 0x23f446980030122 0xd32029c71700a6) (w 0x90419183770626 0x13c18280290352 0x1d74037c8d300db 0x1ef4349405380a6))))))) (q (q (q (q (q (q (w 0x62c1d988030186 0x19c43b98717026e 0x23f40018091062a 0x1bc3ae802d040e) (w 0x14c39580290f0a 0xd6c2d3405391a6 0x1b942388021035a 0xa418288d300a6)) (q (w 0x5ec3704021809e 0x168c12188fc80a7 0x19c34940218042 0x1c5c030818b1006) (w 0x1dcc47e80030122 0x14c372802108ae 0xa43c2806d0eba 0x534327402191a6))) (q (q (w 0x18ca029c1fb0412 0x22f41be869307fa 0x3fc05d832300a6 0x118424f88fd0622) (w 0x1e1418286e50ee6 0x1e343c5805b009e 0x14e1f780290356 0x13c18283110649)) (q (w 0x66a030c0290356 0x11c402980c51132 0x8401483ef00c2 0x1534493871680a7) (w 0xa1414b80618c5e 0x1e340298671015e 0x234c3c5805b0042 0x12ec30480da80a7)))) (q (q (q (w 0x127c02f82090186 0x1dcc372864f0766 0x11c41be838b06e6 0x1e34192832308ae) (w 0x234c05285350622 0xa43c2830511fa 0xb6029804f005a 0x13e372800903fd)) (q (w 0x145a02dc1690785 0x157a02fc51510fe 0x6c40274067872e 0x1be296820480db) (w 0x1422039c02d0ed1 0x1d7a03ac28507a6 0x2160528077830e 0x21e1f683dd0025))) (q (q (w 0x2bc33381830751 0x137c3324089814a 0x199c17e80af0876 0x13bc0b687ef0756) (w 0x10bc461803c811b 0x96415f8760807b 0x23e2c7818b018e 0x24e208840f0aa1)) (q (w 0xc5444b82cd03b9 0x25e29a8516812b 0x1a1a04dc64b0f4d 0x1aea04fc13f0252) (w 0x4fc32440a1827e 0x123c1a484648153 0x242fe40ad89ca 0x13a05bc749076a))))) (q (q (q (q (w 0x104448e40bb88e6 0x24e2058092817b 0x122054c13b0151 0x116402340498a22) (w 0x3060a980f2808f 0x13a062c219009d 0x84402740cf82ee 0x366110804e81ab)) (q (w 0x13a06ec471009d 0x1ac02740e984ba 0x196032804e80d7 0x13a077c179009d) (w 0x68c027406980d2 0x13e0d3804e81e7 0x1ee207cc19304c1 0x211438b40fb894e))) (q (q (w 0x30207ec63d0b2e 0x1c4405540c1890a 0x5940e08239057e 0x1ea430a879d093e) (w 0x2ae27984f10c26 0xfdc26d844f0765 0x1e9c21185230186 0x17cc30f8597057e)) (q (w 0x13a427886130f52 0xacc01240ff893e 0x139c2588755003a 0x2343af40258ea6) (w 0x17a423e80a50182 0x13c430f86150a9a 0x11a427380250eb6 0x1d52012c75302da)))) (q (q (q (w 0x146417e848308ca 0x199c3af83f1074e 0xed4137827904f6 0x1a1c04983b2811b) (w 0x165c10d88450186 0x1d8438584f10c3e 0x225c3ab84e901ea 0x1a1a060c3b50ebe)) (q (w 0x1d841d988450126 0x225c1d488df0632 0x7b43938046820b 0xdb41b087610eaa) (w 0x165c2f987a9020a 0x13c430f86130c36 0x1c2c1da875709d2 0x1d7c060866704e6))) (q (q (w 0x10cc2b3875b02e2 0x1d52023c3b5011a 0x1d84046c17f093e 0xed424287570e62) (w 0x1a1c07f87548183 0x2dc05e87610e16 0x1d4c46980590356 0xed410b84b10182)) (q (w 0x159c182820080b3 0xed4258805908ae 0xa42cd405989fe 0x1aa42a840c1876a) (w 0x1c2c0428666820b 0x41405982170756 0x44a042c3b505da 0x187c34380bb0b2e)))))) (q (q (q (q (q (w 0x2dc27880cd0096 0xeac3b0870b013a 0x1d4c27383b30eaa 0xf2025c3b50052) (w 0x17cc05b85b70072 0x2164309833f0af2 0x13c403b82b7057a 0x1d84385822309e6)) (q (w 0x10bc3af84e70eae 0xfbc19086670176 0xf04052855106a2 0x1d4c1d383ab0792) (w 0x17f201cc3f70052 0xc8203bc2ed067e 0x2cc0ee85510712 0x188204ec6b1112e))) (q (q (w 0x1d5c3988019056e 0x22041d080008033 0x211405680fb0032 0x13cc35082830b7a) (w 0x1e741da87570e62 0x17cc021802f02e6 0x10bc2cb822f0c26 0x18542f4861f0a9a)) (q (w 0x1d52000c4e709e2 0x2f40ab401988be 0xc0c04383a50062 0xd0c05b81210492) (w 0x1ac403782ed0512 0x10e1d18686805f 0x2e417e805b048d 0x16e17685fd00ee)))) (q (q (q (w 0x1be1d488150491 0x134c267847f0175 0x132c23f806c810f 0xe9c043831b063a) (w 0x141c0fe84830792 0x9bc1258245003e 0x18543ce84f309ce 0x7e0e286130be6)) (q (w 0xe9c0ed80390095 0x5a41e182fd0097 0x1bc048801f035e 0x17a43ce805b062a) (w 0x1d7c27981c50c2a 0xbb43b086b1005e 0x1d4c273870b0b36 0x12a00fc75b0052))) (q (q (w 0xbe014859b05da 0x10e1fb80930085 0x1543438113009d 0xb8402188030b16) (w 0xc041e18169035e 0xc54048802f05fa 0x17a43ce805b00de 0x187c30a84f30b2e)) (q (w 0x7c14581c50ebe 0x1c84385859b0ec2 0x1d6c014875309ce 0x32c2fe401f8eba) (w 0xe2017c8030766 0xbc04984110602 0x14ec4438687061a 0x187c30985970be6))))) (q (q (q (q (w 0x10bc2cd8761038a 0xe60c580290ea6 0x15c4002800f033d 0x38406f803d0b66) (w 0x221c08581090082 0x12a42b685f90ac2 0x96c2c985950bd2 0x31c08f853b011e)) (q (w 0xfdc0498687057e 0x139c21787570e62 0x162c19140058316 0xe2445082fd00ee) (w 0x23c1b684830bd2 0xbc34383030a2a 0x225c3338005012a 0xe4169828b0512))) (q (q (w 0x166c273801f01d2 0x1d6c014870b0ea6 0xbb439087610d62 0x131c3f5400f8eba) (w 0x187c30985970f52 0x1a6440c401f857e 0x31c00f84f109aa 0x24a435b401f857e)) (q (w 0x1dc188830910f2 0x1ac4401802f0bfa 0x1394113403985da 0xfdc04988970ebe) (w 0x127c00f86870072 0x1c2c00fc45f0ec2 0x3e3aa875d001e 0x1d7c190830d0001)))) (q (q (q (w 0x1d4c44b83010726 0xa43b080250176 0x187c1148686807b 0x1d8402181c5005e) (w 0x22842f780da8083 0x120c05781310186 0x1344269866706d6 0x1043af828b0c06)) (q (w 0x19403585fd0c92 0xc9c41882fd00ae 0x15440ee83890642 0x2ec3a984ef0d62) (w 0xf43b0802501b2 0x1d54014859b0e16 0x12e00787210eba 0x120c13781a51141))) (q (q (w 0xdb417e85130a2e 0xce4277828b0166 0x104183808480ab 0x1543af8001061a) (w 0x1c2c01e804b0672 0x1d4c3ae87550b36 0x600787610052 0x66c2a6850d0ccd)) (q (w 0x13c402186870c3e 0x13a4398845f0156 0x1d8438587550eb6 0x24c04a403d8666) (w 0x211411e8687008e 0x8bc21885970a9a 0x159c0e2870b0c3e 0x22405983050ea6))))))))) (q (q (q (q (q (q (q (w 0x1ac4274803d0ebe 0x1d7419983390ec2 0x6aa01ec001001e 0xd2020c0590622) (w 0xf2402086670032 0x23200cc75b09da 0x234c3a98567090a 0x1d843ab87310032)) (q (w 0xd63ae80198eb6 0xc9402380dd0ea5 0x9c218823d0316 0x30c1d580af04ae) (w 0x66c1d983070cce 0x24c01785970a9a 0x3fc27886870c3e 0x1d54385845f045e))) (q (q (w 0x225c0ee875d09d2 0x1d6c01e80350ebe 0x3c3b086b10002 0x15440ee82a48003) (w 0x141a3400f8d62 0x163b08001038a 0x3c17e83dd0105 0x9bc00280bb013a)) (q (w 0x1d4c2cd84e70d5a 0xacc00f875b0052 0x405086670ec2 0x1c2c3aa875d112e) (w 0x9e469859a800b 0x9fc03886ad0792 0x284002875f09ca 0x1d7438582b30cce)))) (q (q (q (w 0x3a002c0010ec2 0x7143ad83470176 0x1d542cd801f0086 0xb4c47e875f0ea6) (w 0x1404880331026 0x43b0875d0e16 0x774049802e800b 0x1d7c0758897055e)) (q (w 0x34c04f80a10232 0x1400087610d62 0xfc401384f0801f 0x1e6400fc6670c26) (w 0xecc06187a70036 0x1d8415986b1012a 0x1d7400284e90002 0x206c00f4027801e))) (q (q (w 0x24c34380c70036 0xacc44b802707ee 0x1427480010ec2 0x1ab200dc00f0eba) (w 0x1d7c00c827b0182 0x1d74274800f0036 0x400287610566 0x3e407940058e16)) (q (w 0xdb2007c249049a 0x1b5c3af85670092 0x1ac4343809f00e2 0x139c00087610566) (w 0x6613783c90ea6 0x3c00c80930071 0xc7418080370172 0xc03b85fd063e))))) (q (q (q (q (w 0x1400082cb05da 0x34448940038eba 0x3e11782b30536 0x9e433386030ebd) (w 0x1ac054800f04f6 0xac18285fd004a 0x13a40008761000a 0x199a00cc75d0006)) (q (w 0x9ec13c875f0a96 0x65c035401b8002 0x2a440484fd0862 0x6c00780d301ae) (w 0x1400184e90032 0x43b082b30eba 0x2a40ba40038e16 0x18c0c584630c92))) (q (q (w 0x1d5438582b300ca 0x43b0875d0006 0x2da000c00500ae 0xe00b8013001a) (w 0x4405b400587ba 0x2005c0150016 0x130c04b400d876a 0x9bc04c83890ad2)) (q (w 0x1c5c277829b064e 0xcb405285ed0fce 0xea415780bb0ed2 0x3e005878d005a) (w 0x1d12008c13f0792 0xf240088537005a 0x22f2008c4150596 0x225c46f8899012a)))) (q (q (q (w 0x1e3432286930027 0x22f200ac00b0ce2 0x1164039401783ba 0xf2400a40198ee6) (w 0x5bc11940118022 0x54058803e802b 0x9ec159829b02ce 0x1e3438b813f09da)) (q (w 0x1e2c1e787470efa 0x103c00140118022 0x10bc17e819c802b 0x29438b83a708ba) (w 0x1dcc01683a90ed2 0x2008c0110792 0x46008801b8012 0x7e15a83c5059d))) (q (q (w 0x96008866d0e55 0x85405b81030759 0x1c44b8016804f 0x50c0758101004e) (w 0x1e00582a10792 0x12943f884fb0a81 0xafc11b858f0136 0x1c5c1178845018e)) (q (w 0x1a4c1fe83a9014a 0x1df439583c9000e 0x1c4c3c280f509fe 0x13bc008875d004a) (w 0x4a003c02d0ed2 0x3dc11d40138016 0xafc2c782f10fe2 0x2bc1178845018e)))))) (q (q (q (q (q (w 0x4c34983fd0e2e 0x1c33881350792 0x1d74016876909de 0x56c08a40078f1a) (w 0x1dca00bc0e70202 0x1da438b877d008a 0x1e143c5841700a6 0x50c0658016804b)) (q (w 0x1c01240178016 0x1f9c1d940258eba 0x5e00588e7002e 0x22643f985ed03dd) (w 0x239c05d8251002e 0x1a4c0648716802f 0x4439583c9002e 0x1d743c583d30ce2))) (q (q (w 0x1dcc00e8716804f 0x14c3b48011003b 0x13b401284b1004e 0x243c680070f16) (w 0x464698768800f 0x127c11b80130d25 0x1dcc3c2878d004b 0x42013c75d0e2e)) (q (w 0x1d1c3be80070342 0x1e2c3c287730f1a 0x19a008c75d004e 0x18142508499045a) (w 0x16042c385f30f52 0x6f2013c42f093e 0xb5c3d3402b8942 0x17ec2f985970bfe)))) (q (q (q (w 0x8ec14082730056 0x127c11780af004e 0x1072013c42f09de 0x9c1fc84f905d6) (w 0xc1c061832306fa 0x22f43b483b300d2 0x1a4c208802d03ba 0x1c3c6849f046e)) (q (w 0x1dcc09a87470efa 0x2c1b087850032 0xf740eb83ed0e2e 0x46008875d0ce2) (w 0x1da4242806100e9 0x1e2c14280af005a 0x1e143ae86710022 0x1e1401287728023))) (q (q (w 0x1c5c3ae878d07e2 0x6843b440118022 0x1d1c3be8007005a 0x443c587730f0a) (w 0x22f2008c78d0eba 0x254012c0991062 0x225c009889907ba 0x37c01d40278016)) (q (w 0xbc43f885590ac2 0xff415f858f0b2a 0x8bc0578135108a 0x1a4c3c680c709de) (w 0x2ec3a3877d004e 0x1e2a013c0290ed2 0x19c4117802700f2 0x9e3ae80110e2e))))) (q (q (q (q (w 0xfc404b841b0529 0xb2c389800b0176 0x4406c80270542 0xfbc1ef80028053) (w 0xf7c0ee8024805f 0x2c05d801707de 0x1e3200bc0270022 0x1d7400b86930192)) (q (w 0x5e38b80290f16 0x9613d84ed00fd 0x1e34013c29b0e2d 0xb43b484ef027e) (w 0x5c39582790eba 0xfc40074029815e 0x9ec03f8716801f 0x19c43c6800f0f16))) (q (q (w 0x4fc00380110052 0x1da427780170e56 0x1dca007c75d005a 0x19942c085f302ba) (w 0x460168769045e 0x19c4057878d0e2e 0x4200bc785001e 0x1fbc38b878d014a)) (q (w 0x6843b940118f0a 0x1d1c3be80070053 0x1e2c3c6802d0ed2 0x3c3ae80170022) (w 0x13bc00e40118f0a 0x3c00bc02d0ed2 0x76008878d0962 0x1e3400e8279004d)))) (q (q (q (w 0x13bc057875d026a 0x9e338802d0ed2 0x4a00bc0170f19 0x1c5c012878b07e2) (w 0x7dc38b4007800e 0xad41fe80fd1086 0x1da43c680070d26 0x1d7400e813f005a)) (q (w 0x5a009c027001e 0x4bc34940178962 0x1fbc3c6878b000e 0x4c0528017027e) (w 0x44007875d004e 0x3e00581c6800f 0x772008c00b066d 0x2c3f340138016))) (q (q (w 0x1e00480068017 0x5e005834f1179 0xa008c0bd0021 0x2da001c0b30062) (w 0x1200ec06900ca 0xed400d400587da 0x52003c007004b 0x1ec05b40158822)) (q (w 0xc1c0098411017a 0xea41d583dd000a 0x1c1694013912e 0x1c0128020804f) (w 0x7e1fe801e8043 0xbfc05a8011005d 0xf4c0114011800e 0x9600381ae8047))))))) (q (q (q (q (q (w 0x93a016c0070491 0x1c048402f800e 0xce00380b88063 0xa2201ac007017d) (w 0x1c1764039800e 0xf6003805c8077 0xc0a01fc00705fd 0x1c0514041800e)) (q (w 0xde00380368087 0x51a022c0070685 0x1c14c4047800e 0x12e00380e88093) (w 0x33a029c00701dd 0x1240164007800e 0x1561da878a8093 0x39404583cb0775))) (q (q (w 0x6cc2bf855d041a 0x2204447810b0a7a 0x167c2cb829f1056 0x7c440d863d04fa) (w 0x1e6c00f80a711c2 0xacc06384eb07fa 0x1c5c3be87690d26 0x8409f84f3001a)) (q (w 0xe241f58096803f 0xdc00585ed064e 0x17b201bc0bb0076 0xc4419380f3008e) (w 0x2ec01b85350712 0x167c088826f0076 0x1a4c06383fd1036 0x15400687170f0a)))) (q (q (q (w 0xa9429a4047803e 0x2ec01b800b0bda 0x9bc02280378076 0x206c02a859f0222) (w 0x1a4c06383fd003e 0x11c00687170f0a 0x445a8021007a 0xec40180b6803f)) (q (w 0x4601d8010808f 0x225c0198015008d 0x13ac05340138026 0x4c338878b09e6) (w 0x5601087690022 0x7c00687170566 0x11e006872a803f 0xaa00fc001003e))) (q (q (w 0xa7c132810b06de 0x2041eb863d0b2e 0x6424f842f11a2 0xacc3b4877d0ee6) (w 0x4fc41582030042 0xff440d859f0222 0x543498717018e 0x7c00687170566)) (q (w 0x122000c0470002 0x125a00ac04b0062 0xe402085190a5a 0x1a0c00240198042) (w 0x940038019074a 0x2c00e83b3005a 0xec0258039008a 0x314003804e800b))))) (q (q (q (q (w 0x55c17340078096 0xe94007800301aa 0x144003802d04da 0x7401d80b7000a) (w 0xe402283dd01e2 0x1c00c80130096 0xec05b800500a2 0x12c01c8045003a)) (q (w 0x1e029802e8007 0x1a005c0ed06a9 0x1e02280b7006a 0x1244247807d0709) (w 0x1e74085850306d2 0x18f431a80e3053e 0xafc3cd802311c2 0x13ac27983fd018e))) (q (q (w 0x5a007c3d3026a 0x10a00bc03b0bda 0x94400b80330016 0x54338800f0d26) (w 0x1df43a387850176 0x1c5c01d878b0ed2 0xa8a005c0210eba 0x4401f86930792)) (q (w 0xa2007c0210ed2 0x2c007867107a6 0x1da43be87470e2e 0x343ae80010f16) (w 0x343ae803d0042 0x4b42ee400b8042 0xf241a9841d0ee6 0x17c28c82dd05b6)))) (q (q (w 0x843c282ab0072 0x1941648037092e 0x140018045009a 0x225c01c804b000e) (w 0xff40138671026a 0x843ae80130d26 0x2c006875d007a 0x231400480210002)) (w 0x36 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h100 h106 h107 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2716181 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1195,Z2402,Z3827⟩,⟨Z331,Z1517,(R u101 (R u85 Z2742 85) 101),Z3966⟩,⟨Z720,(R u106 (R u100 Z1749 100) 106),Z3178,Z4048⟩,⟨Z932,Z2025,Z3563,Z4159⟩⟩,⟨⟨(R u1 Z39 1),Z1226,Z2476,Z3866⟩,⟨(R u65 Z443 65),Z1542,Z2813,(R Z3985 u91 91)⟩,⟨Z779,(R (R u100 Z1865 100) u108 108),(R (R Z3232 u59 59) u64 64),Z4070⟩,⟨Z1028,(R u57 Z2083 57),Z3615,Z1028⟩⟩,⟨⟨(R u1 Z101 1),Z1326,(R (R Z2588 u113 113) u122 122),Z3899⟩,⟨(R Z506 u76 76),Z1573,Z2894,Z4009⟩,⟨Z805,(R u101 (R Z1904 u69 69) 101),Z3322,Z4094⟩,⟨(R u85 Z1068 85),(R u101 Z2304 101),Z3666,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2654,Z3946⟩,⟨Z621,Z1647,(R u57 Z2928 57),Z4029⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,Z3465,(R Z4140 u127 127)⟩,⟨(R u85 Z1110 85),Z2365,Z3763,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1201,(R u107 Z2413 107),Z3832⟩,⟨(R Z352 u69 69),Z1521,Z2766,Z3973⟩,⟨Z747,(R u106 Z1755 106),(R Z3182 u64 64),(R Z4052 u91 91)⟩,⟨Z944,(R u100 Z2043 100),Z3569,(R Z4164 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),Z1230,(R Z2484 u108 108),Z3875⟩,⟨(R u12 Z462 12),Z1550,Z2824,Z3990⟩,⟨(R u12 Z783 12),(R (R u100 Z1870 100) u108 108),(R Z3237 u59 59),Z4075⟩,⟨Z1037,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3633,Z1037⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1337 u89 89) u122 122),(R Z2593 u122 122),Z3909⟩,⟨(R u12 Z520 12),(R (R Z1605 u91 91) u127 127),Z2906,Z4013⟩,⟨Z812,(R u37 Z1910 37),Z3331,(R Z4098 u124 124)⟩,⟨(R u21 Z1077 21),Z2329,Z3689,(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1481 85),Z2662,Z3953⟩,⟨Z647,Z1655,(R u57 Z2950 57),(R Z4033 u127 127)⟩,⟨Z883,(R u37 Z1962 37),Z3509,(R Z4145 u124 124)⟩,⟨(R u21 Z1133 21),Z2369,Z3776,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1213,(R u107 Z2426 107),Z3854⟩,⟨Z404,Z1530,Z2771,Z3977⟩,⟨Z763,(R u107 (R u100 Z1796 100) 107),Z3204,(R Z4059 u91 91)⟩,⟨Z956,(R u100 Z2048 100),Z3575,Z956⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1248 57),Z2511,Z3880⟩,⟨(R u12 Z473 12),Z1559,Z2859,Z4000⟩,⟨(R u12 Z788 12),(R u101 Z1890 101),Z3310,Z4085⟩,⟨Z1041,(R u123 (R u107 Z2215 107) 123),Z3642,Z1041⟩⟩,⟨⟨(R u65 Z128 65),Z1358,(R Z2616 u59 59),Z3916⟩,⟨(R u44 (R u12 Z569 12) 44),(R (R Z1631 u28 28) u64 64),Z2910,Z4017⟩,⟨Z819,(R u101 Z1933 101),Z3351,(R Z4102 u127 127)⟩,⟨(R u21 Z1083 21),Z2344,Z3726,(R u21 Z1083 21)⟩⟩,⟨⟨Z284,Z1504,(R u100 Z2689 100),(R Z3958 u124 124)⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3074 u28 28) u59 59) u64 64),Z4037⟩,⟨Z901,(R u37 Z1974 37),Z3517,(R Z4150 u115 115)⟩,⟨(R u21 Z1144 21),(R u106 Z2374 106),Z3783,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1219,Z2437,Z3861⟩,⟨(R u1 Z411 1),Z1538,Z2803,Z3981⟩,⟨Z775,(R u100 Z1851 100),(R (R Z3209 u122 122) u125 125),(R Z4063 u91 91)⟩,⟨(R Z1011 u28 28),(R u100 Z2054 100),Z3598,(R Z1011 u28 28)⟩⟩,⟨⟨Z88,(R Z1310 u28 28),Z2563,Z3884⟩,⟨(R u106 Z495 106),Z1569,(R Z2881 u64 64),(R Z4004 u115 115)⟩,⟨Z793,(R u101 Z1895 101),Z3317,(R Z4089 u115 115)⟩,⟨(R u85 Z1062 85),Z2276,Z3651,(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1366 u28 28) u59 59),Z2648,Z3942⟩,⟨(R u44 (R u12 Z583 12) 44),Z1639,(R u57 Z2918 57),Z4025⟩,⟨(R Z826 u76 76),(R u101 Z1938 101),Z3437,Z4136⟩,⟨(R u85 Z1106 85),(R u106 Z2356 106),Z3753,(R u85 Z1106 85)⟩⟩,⟨⟨Z305,Z1512,(R u37 (R u21 Z2710 21) 37),Z3962⟩,⟨Z694,(R u101 (R u65 Z1692 65) 101),(R u57 Z3117 57),Z4044⟩,⟨Z923,(R u101 Z1998 101),Z3524,Z4154⟩,⟨(R u85 Z1159 85),Z2385,Z3789,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1197,(R Z2404 u43 43),Z3828⟩,⟨Z333,Z1518,Z2753,Z3967⟩,⟨Z723,(R u100 Z1750 100),(R Z3179 u64 64),(R Z4049 u127 127)⟩,⟨Z933,Z2031,Z3564,(R Z4161 u127 127)⟩⟩,⟨⟨(R u1 Z43 1),Z1227,Z2477,Z3868⟩,⟨(R (R Z455 u89 89) u105 105),Z1544,Z2814,(R Z3986 u91 91)⟩,⟨Z780,(R (R u100 Z1866 100) u108 108),(R (R Z3233 u59 59) u64 64),Z4071⟩,⟨Z1029,(R (R Z2086 u42 42) u43 43),Z3616,Z1029⟩⟩,⟨⟨(R u1 Z102 1),Z1328,(R (R Z2589 u113 113) u122 122),(R Z3902 u91 91)⟩,⟨Z512,Z1582,Z2899,Z4010⟩,⟨Z806,(R u37 Z1906 37),Z3325,Z4095⟩,⟨(R u85 Z1069 85),(R u101 Z2311 101),Z3668,(R u85 Z1069 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1449 21),Z2656,Z3947⟩,⟨Z622,Z1648,(R (R u57 Z2929 57) u59 59),Z4030⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),Z3467,(R Z4141 u115 115)⟩,⟨(R u85 Z1111 85),(R u106 Z2366 106),Z3764,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1202,(R u107 Z2415 107),Z3833⟩,⟨Z363,Z1524,Z2767,(R Z3974 u115 115)⟩,⟨Z749,(R u106 Z1758 106),Z3183,(R Z4056 u91 91)⟩,⟨Z945,(R u100 Z2044 100),Z3570,(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z65 65),Z1231,(R Z2486 u108 108),Z3876⟩,⟨Z465,Z1553,Z2842,Z3991⟩,⟨(R u12 Z784 12),(R u37 Z1879 37),Z3304,(R Z4076 u124 124)⟩,⟨Z1038,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3635,Z1038⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1338 u89 89) u122 122),Z2601,Z3913⟩,⟨(R u107 Z551 107),Z1606,Z2907,Z4014⟩,⟨Z813,(R u37 Z1911 37),Z3337,Z4099⟩,⟨(R u21 Z1078 21),Z2332,Z3701,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1487 85),Z2665,(R Z3954 u115 115)⟩,⟨Z648,Z1657,(R u57 Z2951 57),(R Z4034 u91 91)⟩,⟨Z896,(R u37 Z1969 37),Z3510,Z4146⟩,⟨(R u21 Z1140 21),Z2371,Z3778,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1215,(R Z2432 u127 127),Z3858⟩,⟨Z405,Z1533,Z2790,(R Z3978 u124 124)⟩,⟨Z772,(R u100 Z1798 100),(R (R Z3205 u122 122) u125 125),(R Z4060 u91 91)⟩,⟨Z989,(R u100 Z2049 100),Z3577,Z989⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1251 57),Z2541,Z3881⟩,⟨Z476,Z1560,Z2863,Z4001⟩,⟨(R u12 Z789 12),(R u101 Z1891 101),(R (R Z3312 u124 124) u127 127),Z4086⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3644,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u28 28) u59 59),(R Z2618 u59 59),(R Z3917 u127 127)⟩,⟨(R u44 (R u12 Z572 12) 44),(R (R Z1632 u28 28) u64 64),Z2911,(R Z4018 u91 91)⟩,⟨Z823,(R u101 Z1934 101),Z3390,Z4133⟩,⟨(R u21 Z1085 21),Z2345,Z3735,(R u21 Z1085 21)⟩⟩,⟨⟨Z288,Z1506,(R u100 Z2692 100),Z3959⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),(R u57 Z3106 57),Z4041⟩,⟨Z903,(R u101 Z1986 101),Z3519,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u21 Z1145 21),Z2375,Z3784,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨Z35,Z1222,(R u44 Z2440 44),Z3862⟩,⟨(R u1 Z415 1),Z1539,Z2804,Z3982⟩,⟨Z776,(R u100 Z1856 100),(R Z3210 u122 122),(R (R Z4064 u91 91) u127 127)⟩,⟨(R Z1013 u28 28),(R u100 Z2055 100),Z3602,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1311 u28 28),Z2565,Z3885⟩,⟨(R u106 Z503 106),Z1570,(R Z2884 u64 64),Z4006⟩,⟨(R u12 Z794 12),(R u101 Z1896 101),Z3318,(R Z4090 u115 115)⟩,⟨(R u85 Z1064 85),(R u37 Z2278 37),Z3661,(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1367 u59 59),Z2649,Z3943⟩,⟨(R (R u12 Z586 12) u28 28),Z1641,(R u57 Z2923 57),Z4026⟩,⟨Z830,(R u101 Z1939 101),Z3439,Z4137⟩,⟨(R u85 Z1107 85),Z2358,Z3756,(R u85 Z1107 85)⟩⟩,⟨⟨Z308,Z1513,(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),(R u57 Z3118 57),Z4045⟩,⟨Z924,Z2009,Z3525,Z4155⟩,⟨Z1182,Z2390,Z3792,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1199,(R u107 Z2409 107),Z3829⟩,⟨Z335,Z1519,Z2764,Z3968⟩,⟨Z724,(R u106 (R u100 Z1752 100) 106),(R Z3180 u64 64),(R Z4050 u91 91)⟩,⟨Z934,(R Z2034 u36 36),Z3566,(R Z4162 u124 124)⟩⟩,⟨⟨(R u1 Z44 1),Z1228,(R Z2482 u108 108),Z3873⟩,⟨Z459,Z1545,Z2815,Z3987⟩,⟨Z781,(R (R u100 Z1868 100) u108 108),(R (R Z3234 u59 59) u64 64),(R Z4072 u115 115)⟩,⟨Z1033,(R u106 Z2161 106),Z3619,Z1033⟩⟩,⟨⟨(R u1 Z103 1),Z1331,(R (R Z2591 u113 113) u122 122),Z3903⟩,⟨(R u12 Z515 12),Z1587,Z2903,(R Z4011 u124 124)⟩,⟨Z807,(R u37 Z1907 37),Z3327,Z4096⟩,⟨(R u85 Z1073 85),(R u101 Z2317 101),Z3670,(R u85 Z1073 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1452 21),Z2658,Z3948⟩,⟨(R Z643 u5 5),Z1651,(R u57 Z2947 57),(R Z4031 u124 124)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),Z3488,Z4143⟩,⟨(R u21 Z1130 21),(R u106 Z2367 106),Z3774,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1205,Z2417,Z3835⟩,⟨Z401,Z1527,Z2768,Z3975⟩,⟨Z751,Z1765,(R Z3184 u64 64),(R Z4057 u91 91)⟩,⟨Z946,Z2045,Z3572,(R (R Z4166 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z66 65),Z1232,(R Z2487 u108 108),Z3877⟩,⟨(R u12 Z470 12),Z1554,(R (R Z2854 u115 115) u127 127),Z3992⟩,⟨Z785,(R u37 (R Z1888 u5 5) 37),Z3305,Z4077⟩,⟨Z1039,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3639,Z1039⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1339 u89 89) u122 122),Z2607,Z3914⟩,⟨(R u107 Z556 107),(R (R Z1628 u28 28) u64 64),Z2908,(R Z4015 u127 127)⟩,⟨Z817,Z1931,Z3339,Z4100⟩,⟨(R u21 Z1080 21),Z2339,Z3703,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z1496 u89 89) u125 125),(R u100 Z2685 100),Z3956⟩,⟨Z657,Z1658,(R u57 Z2953 57),Z4035⟩,⟨Z898,(R u37 Z1970 37),Z3512,(R Z4147 u127 127)⟩,⟨(R u21 Z1141 21),(R u106 Z2372 106),Z3780,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,Z2435,Z3859⟩,⟨Z406,Z1536,Z2796,Z3979⟩,⟨Z773,(R u107 (R u100 Z1800 100) 107),(R (R Z3206 u122 122) u125 125),(R Z4061 u91 91)⟩,⟨Z995,(R u100 Z2050 100),Z3578,Z995⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2554,Z3882⟩,⟨Z491,Z1563,Z2869,Z4002⟩,⟨(R u12 Z790 12),(R u101 Z1892 101),(R (R Z3313 u124 124) u127 127),Z4087⟩,⟨(R u85 Z1060 85),(R u44 (R u12 Z2242 12) 44),Z3645,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u28 28) u59 59),(R Z2619 u59 59),Z3940⟩,⟨(R u44 (R u12 Z574 12) 44),Z1635,(R u57 Z2915 57),Z4020⟩,⟨(R Z824 u76 76),(R u101 Z1936 101),Z3432,(R Z4134 u115 115)⟩,⟨(R u85 Z1103 85),Z2349,Z3742,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1507,(R (R Z2695 u115 115) u124 124),(R Z3960 u127 127)⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),(R u57 Z3111 57),Z4042⟩,⟨Z904,(R u101 Z1995 101),Z3521,(R Z4152 u115 115)⟩,⟨Z1154,Z2379,Z3786,Z1154⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1223,(R Z2459 u64 64),Z3863⟩,⟨(R u65 Z434 65),Z1540,Z2806,Z3983⟩,⟨Z777,(R u100 Z1857 100),Z3227,Z4065⟩,⟨(R Z1014 u28 28),(R u100 Z2056 100),Z3613,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1312 u28 28),Z2566,Z3886⟩,⟨(R u106 Z504 106),Z1571,Z2886,Z4007⟩,⟨(R u12 Z795 12),(R u101 Z1898 101),Z3319,Z4092⟩,⟨(R u85 Z1065 85),(R u37 Z2287 37),Z3663,(R u85 Z1065 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1431,Z2651,Z3944⟩,⟨Z618,Z1642,(R u57 Z2925 57),(R Z4027 u115 115)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),Z3446,(R Z4138 u124 124)⟩,⟨(R u85 Z1108 85),(R u106 Z2361 106),Z3758,(R u85 Z1108 85)⟩⟩,⟨⟨Z309,Z1515,(R u37 (R u21 Z2719 21) 37),Z3964⟩,⟨Z700,Z1712,(R u57 Z3124 57),Z4046⟩,⟨Z929,Z2011,Z3540,(R Z4156 u124 124)⟩,⟨Z1188,Z2392,Z3823,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1200,Z2412,Z3830⟩,⟨(R Z347 u69 69),Z1520,Z2765,Z3972⟩,⟨Z745,(R u106 (R u100 Z1753 100) 106),(R Z3181 u64 64),(R Z4051 u91 91)⟩,⟨Z941,(R u100 Z2042 100),Z3568,Z4163⟩⟩,⟨⟨(R u65 Z63 65),Z1229,(R Z2483 u108 108),Z3874⟩,⟨(R u12 Z460 12),Z1546,Z2823,Z3988⟩,⟨(R u12 Z782 12),(R (R u100 Z1869 100) u108 108),(R (R Z3236 u59 59) u64 64),Z4074⟩,⟨Z1036,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3620,Z1036⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1336 u89 89) u122 122),(R (R Z2592 u113 113) u122 122),Z3905⟩,⟨(R u12 Z518 12),(R (R Z1601 u91 91) u127 127),Z2904,(R Z4012 u124 124)⟩,⟨Z811,(R u37 Z1908 37),Z3328,(R Z4097 u124 124)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2325 u105 105) u125 125),Z3672,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1462 21),Z2660,Z3952⟩,⟨Z645,Z1653,(R u57 Z2948 57),Z4032⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3508,Z4144⟩,⟨(R u21 Z1131 21),(R u106 Z2368 106),Z3775,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1206,(R u107 Z2421 107),Z3841⟩,⟨Z402,Z1529,Z2770,Z3976⟩,⟨Z755,(R (R Z1787 u36 36) u43 43),Z3200,(R (R Z4058 u91 91) u115 115)⟩,⟨Z954,Z2046,Z3574,(R Z4167 u127 127)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),(R u57 Z2490 57),Z3879⟩,⟨(R u12 Z471 12),Z1558,(R (R Z2858 u115 115) u127 127),Z3999⟩,⟨Z787,(R u101 Z1889 101),Z3306,(R Z4078 u127 127)⟩,⟨Z1040,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3641,Z1040⟩⟩,⟨⟨(R u65 Z127 65),(R Z1340 u122 122),(R Z2615 u59 59),(R Z3915 u124 124)⟩,⟨(R (R Z559 u76 76) u91 91),(R (R Z1629 u28 28) u64 64),Z2909,(R Z4016 u127 127)⟩,⟨Z818,(R u101 Z1932 101),Z3341,(R Z4101 u127 127)⟩,⟨(R u21 Z1081 21),Z2343,Z3725,(R u21 Z1081 21)⟩⟩,⟨⟨Z265,Z1500,Z2686,Z3957⟩,⟨(R Z665 u69 69),Z1659,(R u57 Z2955 57),Z4036⟩,⟨Z899,(R u37 Z1971 37),Z3515,(R Z4149 u115 115)⟩,⟨(R u21 Z1143 21),(R u106 Z2373 106),Z3782,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1217,(R u44 Z2436 44),Z3860⟩,⟨(R u1 Z408 1),Z1537,Z2802,(R Z3980 u127 127)⟩,⟨Z774,(R u107 Z1809 107),(R (R Z3207 u122 122) u125 125),(R (R Z4062 u91 91) u124 124)⟩,⟨Z1002,Z2051,Z3579,Z1002⟩⟩,⟨⟨(R u65 Z71 65),(R Z1309 u28 28),Z2562,Z3883⟩,⟨(R u106 Z492 106),Z1566,(R Z2880 u64 64),(R Z4003 u115 115)⟩,⟨Z792,(R u101 Z1894 101),(R (R Z3315 u124 124) u127 127),Z4088⟩,⟨(R u85 Z1061 85),(R u44 (R (R (R Z2244 u36 36) u42 42) u43 43) 44),Z3649,(R u85 Z1061 85)⟩⟩,⟨⟨Z141,(R (R Z1365 u28 28) u59 59),Z2647,Z3941⟩,⟨(R u44 (R u12 Z578 12) 44),Z1636,(R u57 Z2916 57),Z4021⟩,⟨(R Z825 u76 76),(R u101 Z1937 101),Z3433,Z4135⟩,⟨(R u85 Z1105 85),(R Z2351 u42 42),Z3752,(R u85 Z1105 85)⟩⟩,⟨⟨Z300,Z1510,Z2700,Z3961⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),(R u57 Z3112 57),(R Z4043 u115 115)⟩,⟨Z920,(R u101 Z1996 101),Z3522,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u85 Z1156 85),Z2382,Z3787,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1225,Z2465,Z3864⟩,⟨(R u65 Z437 65),Z1541,Z2811,Z3984⟩,⟨(R u12 Z778 12),(R u100 Z1860 100),Z3231,Z4066⟩,⟨(R Z1015 u28 28),Z2057,Z3614,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1314 u28 28),Z2567,Z3897⟩,⟨(R u106 Z505 106),Z1572,Z2890,Z4008⟩,⟨(R u12 Z796 12),(R u101 Z1901 101),Z3321,Z4093⟩,⟨(R u85 Z1066 85),Z2299,Z3665,(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2652,(R Z3945 u91 91)⟩,⟨Z619,Z1644,(R u57 Z2927 57),Z4028⟩,⟨(R u21 (R u1 Z842 1) 21),Z1957,Z3456,Z4139⟩,⟨(R u85 Z1109 85),(R u106 Z2362 106),Z3762,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1516,(R u101 (R u85 Z2736 85) 101),(R Z3965 u91 91)⟩,⟨Z715,(R (R Z1734 u36 36) u42 42),Z3158,(R Z4047 u124 124)⟩,⟨Z930,Z2019,Z3545,(R Z4157 u124 124)⟩,⟨Z1189,Z2398,Z3826,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
