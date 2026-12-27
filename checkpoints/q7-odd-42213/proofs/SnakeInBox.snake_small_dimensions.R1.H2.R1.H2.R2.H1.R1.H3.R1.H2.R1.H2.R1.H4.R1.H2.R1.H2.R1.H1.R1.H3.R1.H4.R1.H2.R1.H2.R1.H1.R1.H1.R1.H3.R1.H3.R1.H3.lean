import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1882677 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228309023) (lf 7852564565) (lf 126458870415456)) (node (lf 116558702772373) (lf 14966989007) (lf 3350935) (lf 116558702772373)) (node (lf 55528894275589) (lf 6376087635) (lf 3244363) (lf 55528894275589)) (node (lf 93091568007182266614972436) (lf 108203214782563847118569510) (lf 98966247473176) (lf 93091568007182266614972436))) (node (node (lf 22541666164743) (lf 6778560517) (lf 16712130743) (lf 22541666164743)) (node (lf 84023517438318590189256710) (lf 6107603027) (lf 3490073) (lf 84023517438318590189256710)) (node (lf 89464347826477860678582280) (lf 139103053766869) (lf 3178845) (lf 89464347826477860678582280)) (node (lf 16510337207) (lf 15638257893) (lf 126454307012636) (lf 16510337207))) (node (node (lf 13691388045) (lf 14362984647) (lf 16913490138) (lf 13691388045)) (node (lf 118757524684936) (lf 990910679573217428) (lf 3506473) (lf 118757524684936)) (node (lf 7315365933) (lf 123710025195735) (lf 3408231) (lf 7315365933)) (node (lf 31339638497305) (lf 7449927759) (lf 2031736) (lf 31339638497305))) (node (node (lf 46731190509587) (lf 1679437) (lf 1024121) (lf 46731190509587)) (node (lf 18144022437905) (lf 9076798002144061472918) (lf 3408183) (lf 18144022437905)) (node (lf 12953460905) (lf 1876069) (lf 3473785) (lf 12953460905)) (node (lf 68723839311925) (lf 1007667) (lf 136351522422836) (lf 68723839311925)))) (node (node (node (lf 4630585349) (lf 1581121) (lf 991351) (lf 136354743648356)) (node (lf 30238247673875) (lf 16040845519) (lf 3383707) (lf 30238247673875)) (node (lf 30239321546759) (lf 53332555816989) (lf 3178833) (lf 30239321546759)) (node (lf 1482900) (lf 135255501365446) (lf 125354526933016) (lf 1482900))) (node (node (lf 22541666164741) (lf 14228750533) (lf 2039929) (lf 22541666164741)) (node (lf 118209782210711) (lf 14698586323) (lf 3211553) (lf 118209782210711)) (node (lf 15570698409) (lf 139103322218701) (lf 3514795) (lf 15570698409)) (node (lf 35737953558581) (lf 15638257833) (lf 105563719991326) (lf 35737953558581))) (node (node (lf 44531361898505) (lf 7047012361) (lf 68726792364093) (lf 44531361898505)) (node (lf 51131384569883) (lf 52232641372183) (lf 3260715) (lf 51131384569883)) (node (lf 7449485359) (lf 123710025097375) (lf 3244397) (lf 7449485359)) (node (lf 66524816023593) (lf 16040960209) (lf 105564391079976) (lf 66524816023593))) (node (node (lf 29138736029701) (lf 7315628109) (lf 991297) (lf 29138736029701)) (node (lf 35736342732817) (lf 136904298930391) (lf 3178813) (lf 35736342732817)) (node (lf 3557187603) (lf 107598678076773038304034852) (lf 3219847) (lf 3557187603)) (node (lf 95509714830349899919687708) (lf 111830139851395718072385586) (lf 125356540198966) (lf 95509714830349899919687708)))) (node (node (node (lf 1006706695) (lf 106115624304816) (lf 974951) (lf 1006706695)) (node (lf 47830836387863) (lf 5436448785) (lf 3522833) (lf 47830836387863)) (node (lf 10846928735012546469894) (lf 68725987057749) (lf 3473749) (lf 10846928735012546469894)) (node (lf 30239992635415) (lf 57731273498665) (lf 86871887822876) (lf 30239992635415))) (node (node (lf 1677860873) (lf 5839118407) (lf 16712122584) (lf 1677860873)) (node (lf 10330428900450345598996) (lf 51132995510293) (lf 3326245) (lf 10330428900450345598996)) (node (lf 385069) (lf 1826911) (lf 3309923) (lf 385069)) (node (lf 35737953558569) (lf 136904835899561) (lf 1474612) (lf 35737953558569))) (node (node (lf 97316511015049) (lf 1477237857751433224) (lf 139104999932092) (lf 97316511015049)) (node (lf 86441664234464075638292494) (lf 12618104419007622332438) (lf 3178801) (lf 86441664234464075638292494)) (node (lf 7449600047) (lf 12986944728738600452128) (lf 3482023) (lf 7449600047)) (node (lf 8254890043) (lf 130857723101360) (lf 126455112319016) (lf 8254890043))) (node (node (lf 46732801187861) (lf 15906480325) (lf 3162371) (lf 46732801187861)) (node (lf 87046201075363972919820304) (lf 123709622493337) (lf 3350935) (lf 87046201075363972919820304)) (node (lf 1482805) (lf 15839568068) (lf 3408255) (lf 1482805)) (node (lf 139101174472861) (lf 16779231442) (lf 117660629778496) (lf 139101174472861)))) (node (node (node (lf 4764917767) (lf 5704884293) (lf 7986798647) (lf 4764917767)) (node (lf 47832446984211) (lf 15101206733) (lf 3277079) (lf 47832446984211)) (node (lf 22542605918217) (lf 68725718556701) (lf 3408215) (lf 22542605918217)) (node (lf 93696104703966975552176150) (lf 8121032805) (lf 100066027552796) (lf 93696104703966975552176150))) (node (node (lf 92919001391241) (lf 6912794631) (lf 1024123) (lf 92919001391241)) (node (lf 119307280490633) (lf 12544308434414017740820) (lf 3326247) (lf 119307280490633)) (node (lf 3288703013) (lf 6376087639) (lf 3457381) (lf 3288703013)) (node (lf 66524279136281) (lf 16980484325) (lf 1753174) (lf 66524279136281))) (node (node (lf 82814444134824463330082835) (lf 1695949) (lf 778303) (lf 82814444134824463330082835)) (node (lf 999886538786652302) (lf 9076798002144061571270) (lf 3473717) (lf 999886538786652302)) (node (lf 35737416605737) (lf 123709958062288) (lf 3506547) (lf 35737416605737)) (node (lf 33539064504349) (lf 958515) (lf 117659824472116) (lf 33539064504349))) (node (node (lf 117108525703317) (lf 6376005711) (lf 3252619) (lf 117108525703317)) (node (lf 29139809902597) (lf 1117012018962530456) (lf 3408201) (lf 29139809902597)) (node (lf 33538661720085) (lf 56631493189671) (lf 126453501706256) (lf 33538661720085)) (node (lf 1564735) (lf 8121131061) (lf 138551351017536) (lf 1564735))))) (node (node (node (node (lf 141838207991812) (lf 4228243487) (lf 7852564533) (lf 136354475212896)) (node (lf 116560313417877) (lf 14966972615) (lf 3482023) (lf 116560313417877)) (node (lf 10773348923201055662084) (lf 14967087323) (lf 3260747) (lf 10773348923201055662084)) (node (lf 93091568025198314593222676) (lf 1108016365787996358) (lf 100065759117336) (lf 93091568025198314593222676))) (node (node (lf 1677795335) (lf 55531042086981) (lf 16577781975) (lf 1677795335)) (node (lf 100615985504407) (lf 5704933395) (lf 3522841) (lf 100615985504407)) (node (lf 89464347826477860678565896) (lf 123709890928845) (lf 3277149) (lf 89464347826477860678565896)) (node (lf 135252682399894) (lf 136904835916005) (lf 138548935098396) (lf 135252682399894))) (node (node (lf 113260302041231) (lf 15436726471) (lf 2072701) (lf 113260302041231)) (node (lf 10404369013426366930962) (lf 972894631594852500) (lf 3522857) (lf 10404369013426366930962)) (node (lf 90673421238059478307602444) (lf 123710025195679) (lf 3457383) (lf 90673421238059478307602444)) (node (lf 66524279119913) (lf 1648378493358686254) (lf 2064508) (lf 66524279119913))) (node (node (lf 46732801122323) (lf 6241787981) (lf 1024097) (lf 46732801122323)) (node (lf 18143888220177) (lf 123709622509781) (lf 3473719) (lf 18143888220177)) (node (lf 12953460881) (lf 107598678076773038304280644) (lf 3506553) (lf 12953460881)) (node (lf 33538661785629) (lf 811091) (lf 138550545711156) (lf 33538661785629)))) (node (node (node (lf 2483200005) (lf 35738356260897) (lf 8121147495) (lf 138553766936676)) (node (lf 47830433718291) (lf 1712209) (lf 3178761) (lf 47830433718291)) (node (lf 56628540153895) (lf 68725718605909) (lf 3342673) (lf 56628540153895)) (node (lf 12617949332) (lf 1908841) (lf 126454038577176) (lf 12617949332))) (node (node (lf 1677795333) (lf 15302492357) (lf 13872496543863466164280) (lf 1677795333)) (node (lf 117658348617879) (lf 14698602707) (lf 3326241) (lf 117658348617879)) (node (lf 127555161366664) (lf 139103322218653) (lf 3539297) (lf 127555161366664)) (node (lf 31339772813353) (lf 136904835915945) (lf 125354929586206) (lf 31339772813353))) (node (node (lf 44532435656713) (lf 1477237857751449668) (lf 139104127525053) (lf 44532435656713)) (node (lf 103914386186389) (lf 12618104422856248672326) (lf 3309867) (lf 103914386186389)) (node (lf 4228243495) (lf 122609976598687) (lf 3342701) (lf 4228243495)) (node (lf 66524279021593) (lf 15906709713) (lf 117659019165736) (lf 66524279021593))) (node (node (lf 46730922074117) (lf 6241755149) (lf 794689) (lf 46730922074117)) (node (lf 35736342700049) (lf 123709622509721) (lf 3244349) (lf 35736342700049)) (node (lf 3959873587) (lf 130307766132933) (lf 3416479) (lf 3959873587)) (node (lf 95509714830349899919622172) (lf 2056439) (lf 126456051843126) (lf 95509714830349899919622172)))) (node (node (node (lf 1543577607) (lf 12953567408) (lf 974935) (lf 1543577607)) (node (lf 30238247673863) (lf 6510223377) (lf 3490067) (lf 30238247673863)) (node (lf 10847144907794660253702) (lf 53332555767837) (lf 3490133) (lf 10847144907794660253702)) (node (lf 93694038668630720082395158) (lf 8121032807) (lf 1277980) (lf 93694038668630720082395158))) (node (node (lf 2751602697) (lf 6912860231) (lf 136905708339416) (lf 2751602697)) (node (lf 10330428896601853558792) (lf 12544308438262509879364) (lf 3211559) (lf 10330428896601853558792)) (node (lf 483373) (lf 53332690034775) (lf 3342691) (lf 483373)) (node (lf 35737953558553) (lf 16712016041) (lf 1490998) (lf 35737953558553))) (node (node (lf 1543675923) (lf 647245) (lf 139104060407996) (lf 1543675923)) (node (lf 86441664369572614550765582) (lf 12618104422856248573974) (lf 3309875) (lf 86441664369572614550765582)) (node (lf 1450033) (lf 1013431976714764496) (lf 3359091) (lf 1450033)) (node (lf 4228341787) (lf 129757943038128) (lf 100067638165556) (lf 4228341787))) (node (node (lf 46732801122309) (lf 15906480269) (lf 3187075) (lf 46732801122309)) (node (lf 87046201075363972785569808) (lf 136903762026649) (lf 3522881) (lf 87046201075363972785569808)) (node (lf 31339638579221) (lf 129757943210180) (lf 3473791) (lf 31339638579221)) (node (lf 139100905971869) (lf 8389599349) (lf 123158187999296) (lf 139100905971869)))) (node (node (node (lf 4765048839) (lf 6778626117) (lf 7986667575) (lf 4765048839)) (node (lf 47832447049751) (lf 14027432081) (lf 3375385) (lf 47832447049751)) (node (lf 26940786663433) (lf 105181121531399715726917660) (lf 3473751) (lf 26940786663433)) (node (lf 93696104730989123407757334) (lf 66527500738601) (lf 105563585773596) (lf 93696104730989123407757334))) (node (node (lf 10201727113) (lf 56630687948871) (lf 1007707) (lf 10201727113)) (node (lf 84122707067016) (lf 12544308438262509764628) (lf 3375401) (lf 84122707067016)) (node (lf 4094042157) (lf 6376054863) (lf 3506533) (lf 4094042157)) (node (lf 35737953542185) (lf 16980484301) (lf 1835104) (lf 35737953542185))) (node (node (lf 1220629) (lf 1794253) (lf 8255168575) (lf 1220629)) (node (lf 999903581552459926) (lf 8191327264458147414166) (lf 3506485) (lf 999903581552459926)) (node (lf 35737416572945) (lf 123709823844560) (lf 3252619) (lf 35737416572945)) (node (lf 68723570860085) (lf 974931) (lf 123157382692916) (lf 68723570860085))) (node (node (lf 117110136316053) (lf 6375989319) (lf 3260675) (lf 117110136316053)) (node (lf 55528894308389) (lf 6376104027) (lf 3457353) (lf 55528894308389)) (node (lf 93089501971846011145191444) (lf 108203214782563847118798918) (lf 85772107743256) (lf 93089501971846011145191444)) (node (lf 4362592311) (lf 8389566565) (lf 125358687682646) (lf 4362592311))))) (node (node (node (node (lf 1409359877) (lf 106115691372703) (lf 7852433461) (lf 138553498501216)) (node (lf 1237015) (lf 16040714439) (lf 3514795) (lf 1237015)) (node (lf 10773348927599370608644) (lf 1810525) (lf 3293515) (lf 10773348927599370608644)) (node (lf 1540277) (lf 135255904026855) (lf 105563317338136) (lf 1540277))) (node (node (lf 2751537159) (lf 55531042021381) (lf 16577781943) (lf 2751537159)) (node (lf 118208171548823) (lf 5839151123) (lf 3162395) (lf 118208171548823)) (node (lf 128104984289417) (lf 139103322218709) (lf 3342685) (lf 128104984289417)) (node (lf 16510279830) (lf 128108608659625) (lf 1294366) (lf 16510279830))) (node (node (lf 13825605775) (lf 5436399685) (lf 68727732019293) (lf 13825605775)) (node (lf 14631010459) (lf 990909030104334484) (lf 3162411) (lf 14631010459)) (node (lf 3288719399) (lf 123710025162959) (lf 3506535) (lf 3288719399)) (node (lf 66524279119897) (lf 16040911055) (lf 98967321215016) (lf 66524279119897))) (node (node (lf 29139004497941) (lf 7315529805) (lf 1024065) (lf 29139004497941)) (node (lf 35736342732825) (lf 136903762043093) (lf 3506487) (lf 35736342732825)) (node (lf 3691421747) (lf 107598678076773038304280612) (lf 3539321) (lf 3691421747)) (node (lf 68723570810925) (lf 811059) (lf 105565330604086) (lf 68723570810925)))) (node (node (node (lf 4630683653) (lf 96716463925156082222497824) (lf 8121147479) (lf 138553901154406)) (node (lf 17044108140551) (lf 6510223439) (lf 3211529) (lf 17044108140551)) (node (lf 56628540203047) (lf 51133398294557) (lf 3375445) (lf 56628540203047)) (node (lf 1499191) (lf 66527500755045) (lf 136349643374616) (lf 1499191))) (node (node (lf 2751537157) (lf 15302557893) (lf 136905708339416) (lf 2751537157)) (node (lf 1253401) (lf 1744981) (lf 3178789) (lf 1253401)) (node (lf 15570641032) (lf 139103053717709) (lf 3162467) (lf 15570641032)) (node (lf 31339772813337) (lf 16712016101) (lf 138549069316126) (lf 31339772813337))) (node (node (lf 44533509529617) (lf 1477237857080344584) (lf 139105000063196) (lf 44533509529617)) (node (lf 121506572230805) (lf 12617996332616565440534) (lf 3326251) (lf 121506572230805)) (node (lf 3154436111) (lf 1843297) (lf 3285391) (lf 3154436111)) (node (lf 4228358203) (lf 15906513073) (lf 123156577386536) (lf 4228358203))) (node (node (lf 46732801155093) (lf 14027432133) (lf 8389599329) (lf 46732801155093)) (node (lf 53328528744465) (lf 136903762043033) (lf 3277117) (lf 53328528744465)) (node (lf 3691405331) (lf 15839592677) (lf 3359103) (lf 3691405331)) (node (lf 106115557138589) (lf 2023635) (lf 138550679928886) (lf 106115557138589)))) (node (node (node (lf 4764803079) (lf 12953551024) (lf 974903) (lf 4764803079)) (node (lf 47830433718279) (lf 12396644407632502292496) (lf 3178773) (lf 47830433718279)) (node (lf 10847144912193109417990) (lf 68725718556749) (lf 3539285) (lf 10847144912193109417990)) (node (lf 93696104730989123407855654) (lf 66527500754985) (lf 92369446043676) (lf 93696104730989123407855654))) (node (node (lf 2751668233) (lf 6912925767) (lf 16712007896) (lf 2751668233)) (node (lf 10330428900450345598984) (lf 12544200348022960848916) (lf 3227943) (lf 10330428900450345598984)) (node (lf 483375) (lf 53332690001999) (lf 3375461) (lf 483375)) (node (lf 31339772715033) (lf 1941613) (lf 1572928) (lf 31339772715033))) (node (node (lf 3422724115) (lf 745551) (lf 909407) (lf 3422724115)) (node (lf 122608365592731) (lf 103367511432038389123694614) (lf 3375413) (lf 122608365592731)) (node (lf 35737416622121) (lf 123709958095064) (lf 3391859) (lf 35737416622121)) (node (lf 1548349) (lf 974965) (lf 105565196386356) (lf 1548349))) (node (node (lf 83417800140907063963435012) (lf 1695823) (lf 3195139) (lf 83417800140907063963435012)) (node (lf 29140078370853) (lf 136904298930329) (lf 3547567) (lf 29140078370853)) (node (lf 29140480991253) (lf 1892455) (lf 3506559) (lf 29140480991253)) (node (lf 138551351550108) (lf 8121131109) (lf 125357211287616) (lf 138551351550108)))) (node (node (node (lf 1122313) (lf 6778691653) (lf 16712130791) (lf 1122313)) (node (lf 47832446984199) (lf 15101206673) (lf 3408153) (lf 47832446984199)) (node (lf 89464347826477860678582308) (lf 123709890978005) (lf 3490135) (lf 89464347826477860678582308)) (node (lf 93696104730988573316399126) (lf 7047258153) (lf 123155772080156) (lf 93696104730988573316399126))) (node (node (lf 11275468937) (lf 56630687883271) (lf 1007675) (lf 11275468937)) (node (lf 972861642219094152) (lf 121510599237781) (lf 3408169) (lf 972861642219094152)) (node (lf 7315267629) (lf 6376054815) (lf 3539301) (lf 7315267629)) (node (lf 35737953542169) (lf 139104127590605) (lf 1867876) (lf 35737953542169))) (node (node (lf 29138736029715) (lf 1794255) (lf 7449862207) (lf 29138736029715)) (node (lf 999903581552427150) (lf 9076798002144061571222) (lf 3522869) (lf 999903581552427150)) (node (lf 11215908654132681342992) (lf 6913040483) (lf 3375481) (lf 11215908654132681342992)) (node (lf 35738221977645) (lf 974899) (lf 125356405981236) (lf 35738221977645))) (node (node (lf 117110136348821) (lf 7449731143) (lf 3293443) (lf 117110136348821)) (node (lf 55528088969221) (lf 8255152219) (lf 3490121) (lf 55528088969221)) (node (lf 93091568025198314593337380) (lf 108203214782563847118798886) (lf 1245208) (lf 93091568025198314593337380)) (node (lf 4228341815) (lf 8389566549) (lf 136353804124246) (lf 4228341815))))) (node (node (node (node (lf 2483101701) (lf 12886466718) (lf 2023543) (lf 126459138850916)) (node (lf 17044108140563) (lf 13893165199) (lf 3547567) (lf 17044108140563)) (node (lf 30239724216359) (lf 53332555817045) (lf 3342667) (lf 30239724216359)) (node (lf 12617949332) (lf 130857454854342) (lf 123155503644696) (lf 12617949332))) (node (node (lf 22541129293829) (lf 125908377247941) (lf 16577650871) (lf 22541129293829)) (node (lf 118209782161559) (lf 14430150867) (lf 3522847) (lf 118209782161559)) (node (lf 11812544648) (lf 123709890928797) (lf 3318163) (lf 11812544648)) (node (lf 135252682399894) (lf 16712016103) (lf 98966650126366) (lf 135252682399894))) (node (node (lf 1187857) (lf 4765294601) (lf 8389501021) (lf 1187857)) (node (lf 1286173) (lf 1761367) (lf 3244331) (lf 1286173)) (node (lf 4228259887) (lf 123710025162911) (lf 3539303) (lf 4228259887)) (node (lf 35737953443865) (lf 16040902862) (lf 100066832859176) (lf 35737953443865))) (node (node (lf 46731190542357) (lf 6241755205) (lf 991329) (lf 46731190542357)) (node (lf 53328528777241) (lf 119311441764505) (lf 3522871) (lf 53328528777241)) (node (lf 3959857203) (lf 107598678058756990325784612) (lf 3187075) (lf 3959857203)) (node (lf 68723570810909) (lf 679987) (lf 123157516910646) (lf 68723570810909)))) (node (node (node (lf 4630814725) (lf 12953567420) (lf 8121147447) (lf 4630814725)) (node (lf 30238650343447) (lf 6510223437) (lf 3178765) (lf 30238650343447)) (node (lf 56628540137479) (lf 53332555767885) (lf 3391829) (lf 56628540137479)) (node (lf 31339772796951) (lf 7047274597) (lf 138548666662936) (lf 31339772796951))) (node (node (lf 22541666230281) (lf 1630279) (lf 16712122600) (lf 22541666230281)) (node (lf 18143619768341) (lf 51132995624981) (lf 3309861) (lf 18143619768341)) (node (lf 127555161366664) (lf 139103053717661) (lf 3228003) (lf 127555161366664)) (node (lf 66524279136309) (lf 15638241449) (lf 1376296) (lf 66524279136309))) (node (node (lf 82209907429028706310520840) (lf 1477237857751449608) (lf 139105000063164) (lf 82209907429028706310520840)) (node (lf 990895282651824268) (lf 12618104422856248672278) (lf 3457325) (lf 990895282651824268)) (node (lf 7449468967) (lf 6510321697) (lf 3342703) (lf 7449468967)) (node (lf 4094124083) (lf 130857723298000) (lf 125355600674856) (lf 4094124083))) (node (node (lf 46731190509573) (lf 14832738501) (lf 8389402689) (lf 46731190509573)) (node (lf 53330676293657) (lf 136904298930389) (lf 3326269) (lf 53330676293657)) (node (lf 11289668611578937106450) (lf 15571132612) (lf 3383707) (lf 11289668611578937106450)) (node (lf 139101174472885) (lf 2056403) (lf 116561118134336) (lf 139101174472885)))) (node (node (node (lf 2617434119) (lf 1613893) (lf 7986798679) (lf 2617434119)) (node (lf 47832447000599) (lf 15101206735) (lf 3211543) (lf 47832447000599)) (node (lf 1384489) (lf 51132995575837) (lf 3359063) (lf 1384489)) (node (lf 93696104730989123407855638) (lf 7047274537) (lf 98966515908636) (lf 93696104730989123407855638))) (node (node (lf 79790579942186610048679940) (lf 5839052807) (lf 2056315) (lf 79790579942186610048679940)) (node (lf 10330428900450345582600) (lf 12544308438262509879316) (lf 3309863) (lf 10330428900450345582600)) (node (lf 163831125229612) (lf 6510338135) (lf 3391845) (lf 163831125229612)) (node (lf 66524279136297) (lf 1639378441399271468) (lf 1736788) (lf 66524279136297))) (node (node (lf 3422740499) (lf 181425459019852) (lf 909375) (lf 3422740499)) (node (lf 855771350710796430) (lf 135804653068487) (lf 3391797) (lf 855771350710796430)) (node (lf 26941189333009) (lf 123709958095056) (lf 3473779) (lf 26941189333009)) (node (lf 35738222026805) (lf 958547) (lf 116560312827956) (lf 35738222026805))) (node (node (lf 99516339658901) (lf 5436465223) (lf 3227907) (lf 99516339658901)) (node (lf 55528357437477) (lf 1008925627905638552) (lf 3375433) (lf 55528357437477)) (node (lf 31339638464533) (lf 61029808365607) (lf 1179664) (lf 31339638464533)) (node (lf 138551150149788) (lf 8121131093) (lf 126456722931776) (lf 138551150149788)))) (node (node (node (lf 1140924423) (lf 5704818693) (lf 16712130775) (lf 1140924423)) (node (lf 84022336846697872777953286) (lf 5839167571) (lf 3473689) (lf 84022336846697872777953286)) (node (lf 89464347826474012186542088) (lf 139103322218715) (lf 3539287) (lf 89464347826474012186542088)) (node (lf 12752183446) (lf 8121032745) (lf 125354795368476) (lf 12752183446))) (node (node (lf 9887797121271134789636) (lf 127008023109831) (lf 16980599003) (lf 9887797121271134789636)) (node (lf 118757524684948) (lf 990910679573217476) (lf 3457321) (lf 118757524684948)) (node (lf 4094009381) (lf 6375989279) (lf 3359079) (lf 4094009381)) (node (lf 66524816023605) (lf 1957999) (lf 1884262) (lf 66524816023605))) (node (node (lf 46730922074131) (lf 14631420108) (lf 14093861976347205419070) (lf 46730922074131)) (node (lf 18144022470681) (lf 9076770979996205891734) (lf 3359031) (lf 18144022470681)) (node (lf 106114751733905) (lf 194620404039779) (lf 3408249) (lf 106114751733905)) (node (lf 35738221977629) (lf 1007715) (lf 126455917625396) (lf 35738221977629))) (node (node (lf 98966516727957) (lf 14027448519) (lf 3326211) (lf 98966516727957)) (node (lf 55528894341157) (lf 6241869851) (lf 3162443) (lf 55528894341157)) (node (lf 93091568025198314593337364) (lf 108203214755541699262988326) (lf 92369177608216) (lf 93091568025198314593337364)) (node (lf 4228309039) (lf 8389566517) (lf 125359358771296) (lf 4228309039))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3a307c2350595 0x15ac29b4611853e 0xb4c1ed82cc8a6f 0x1014036817e859b) (w 0x7b40c342d382ca 0x184e2b7851687b7 0xf940cc461589ee 0x12142a184e506fe)) (q (w 0xb3428d851d0906 0x106c11a83970216 0x12162b784de8907 0x4dc0ff81070329) (w 0x11e425684c70206 0xc238847708e6 0x25c0584617882a 0xafc1dc822a8c33))) (q (q (w 0x186e154843f089a 0xb3c30ec6130935 0xd241a1825e8c3f 0xf741f382ce8687) (w 0x188e14f82b68c43 0xb822b6c56f0ad9 0x117a16dc2db07da 0xee42ee42e187be)) (q (w 0xd741bd46258bc6 0x145c2b7850c8c4f 0xb86170837a8c53 0xb2c315c6290571) (w 0xfa2316c29f07ee 0x146a2a9c4890aa6 0x1352317c5430aa2 0xf8c1b34631890a)))) (q (q (q (w 0x18d62b5850e8c67 0x18b231bc1af0301 0x125c04f462d881a 0x125e0b08214813f) (w 0x18da31cc4df0329 0xf640bd463782ca 0xee4229417b8306 0x132c29385048307)) (q (w 0x10c231dc13704ae 0x1084218463d883e 0xad41eb82ba8c7f 0xc140ea8450856b) (w 0x4dc24084cc8577 0x135c2b5855e899b 0x190e15382c08c83 0x1142322c3e506cd))) (q (q (w 0x15ac26b464783e6 0x144c29484da8c93 0x193615c81810c97 0x193e20281650352) (w 0x194629c85510a21 0x61a329c3670572 0x14a4289465583e6 0x195e202864c8a27)) (q (w 0x157a32cc3b508a5 0x15bc29f465b8c6a 0x19761f382b88a7f 0x17ca265c4cb026d) (w 0xcac323465f88d2 0xc0c137825e8c8f 0xa0e1ac835b0506 0x1142181c1610425))))) (q (q (q (q (w 0x2942d2466187d6 0x109c0d240a58b72 0x852332c5b30cc7 0x1074216466783e2) (w 0x19ae0fd81948cd3 0x11da336c3370595 0xc263866f8ab6 0xc33785008ce3)) (q (w 0x1074217466f84ae 0x19d60b2817c8ce7 0x13e233bc4130cd9 0xdb233cc50f0ad6) (w 0x5940ca43bd877a 0x19f620a81a90cf7 0xd8a23fc48108fd 0x14a428e448187c6))) (q (q (w 0x19f2340c4e50cff 0x1c415b467d83f6 0x17d2341c4050626 0x106c1654685843a) (w 0xb942164687853e 0x1a2e34081988d13 0x128a27ec52909f9 0x87415944a3890e)) (q (w 0x165e03385968d1b 0x11de23c84770005 0x19b223cc4890c71 0xa7c20982b70c52) (w 0x6041f382b68c73 0x1a3e14583ce8cdb 0x17a2348c21d0bb9 0x121c2614693843a)))) (q (q (q (w 0x139e24384e68987 0x1b40d681650301 0x121e24384dc8d2b 0x4da26ec671026d) (w 0xd412644c7898e 0x140628082568ce3 0x135e26b856b0939 0x6cc2e94697816e)) (q (w 0x6b42ea4699837a 0x60234cc6990bca 0x175234dc40500da 0x154427d469d88d6) (w 0x165e036859689f7 0x127233cc6790571 0x11c4001469f8c6a 0x184c26a447188e6))) (q (q (w 0x12fe2a884be88e7 0x187416846a1893e 0xa7c20d80970c32 0x1a9634582d08d47) (w 0x64a34dc4870d35 0x47a0c9c19b07ba 0x6620cdc0fb073a 0x1292244c48909be)) (q (w 0xcdc2e544a58ace 0x1014189863889bf 0x106c35245cb80e2 0x67434082d08c73) (w 0x18c40bf46818836 0x1a9613f83528c63 0x1a9e03380e50d45 0x14d2354c2a70585)))))) (q (q (q (q (q (w 0xf941b246ab8ade 0x1a8405b46ad8302 0x10c417480aa8d5f 0x1a12358c421040a) (w 0x15bc27b824d075a 0xa7c11a82d10a2e 0xbbc2f885ef082e 0x1084217843105d2)) (q (w 0xf8c1bd456f810a 0xd42b745ef85a2 0x68435885f7072e 0x15be0568421034a) (w 0x18f22f8c3ad085d 0x15bc2d946b385d2 0x15be0e585c1036a 0x10c2358c6b10341))) (q (q (w 0xe9c21746b585de 0x1ac40d246b7883a 0x15bc35b85c08d63 0x1acc2ec456f8396) (w 0x1ae620082b88bb3 0x1ac235dc5f50d0a 0x15ac2a046b18842 0x1afe1f1837e8d7b)) (q (w 0xb42360c6150499 0x105c11a86230c52 0xbd421846c3853e 0x6741f382d48d8b) (w 0x10d20cec4e30a36 0x15141bf42d585ea 0x147628e83e50a52 0x10d42a2c2f50af9)))) (q (q (q (w 0xb4428e86808d8f 0xcf40ce451d882e 0x6120cec2010136 0x107c2dc468183de) (w 0x19441b146c9846a 0xafc14c822a8ca3 0x16ca365c3ed06b6 0xeb42f446cd8842)) (q (w 0x1b4634085b08d9f 0x170a369c5510a85 0xc6436146d58da2 0x143e35e850e8daf) (w 0x16f415b835d06fe 0xeb414f83fd0632 0x1dc03d85930b6e 0xe2c2dc818900b6))) (q (q (w 0x1af6085841f080e 0x1b6614f86910571 0x97c1a1829706b1 0xd0e3658323063a) (w 0xa7c1f4818f05a1 0x6742d383430bae 0x150c2a8851b0aae 0x17741ae83fb06fe)) (q (w 0x1af42ec8439075a 0x1b3408581ab0daa 0x1b1c1c584070d92 0x16d42b7857d05ea) (w 0x29e0538664831f 0x67614b834506b1 0x15f417a818f0861 0x1ec0c4418f8ade))))) (q (q (q (q (w 0x63e0c785be8687 0x10c21fdc0850349 0x155e17a8543883a 0x10ca29cc5510a71) (w 0x63a219c41d0746 0x1afc168418f8aae 0x175e309855c8adf 0x113a2ecc65b056d)) (q (w 0x1aac28b46bd8772 0x8d410e82d106ce 0x18a4308451786ba 0x11fc00146238c46) (w 0xe84211838888ff 0x1afe01982508d57 0x754363c1f9041d 0x1b2e23085f88d93))) (q (q (w 0xdc21bec35d06f9 0x19e412646cd8772 0x13ce27a84f28cf3 0x1b5611a835d06fd) (w 0x1b52225c44b07a1 0x19c36b46d5882e 0x29e0c680a68daf 0x7bc36dc4610b85)) (q (w 0xbd431f46dd830a 0x1b8636e85c10dbf 0x16cc0db818f0b81 0x16ca0c7c5b50dc2) (w 0x72c0da85c10d62 0x63e2da818f0afa 0x17042be86df0b65 0x7240e381b10d63)))) (q (q (q (w 0xc94160418f831e 0x1b8623085e28393 0x93a371c33106a9 0x8140cf46158c2a) (w 0x129e27a84a68dcb 0x1782373c36b0899 0x16322f0c5810396 0x16362f081c30382)) (q (w 0x70c0e081ab0d61 0x182a0c7c18f0b62 0x107c34445e1843a 0x1ac6210842e8d13) (w 0xb4a1edc07707b5 0xfe431b42d3835a 0x1a5620286948c6f 0x183a36ac38f0da9))) (q (q (w 0x105433546e9882e 0xb8620882e0882b 0xa28bc4170a2d 0x11d4001447d88fa) (w 0xe23d800288eb 0x4da02cc49300b1 0x132409b447b898a 0x50e2678142826f)) (q (w 0x95a0b7c4d302dd 0x140c12b449389fe 0x13262828256898b 0xd7a12bc50704ad) (w 0x14cc1af44cf8a5e 0x13fe298835e89a7 0xfa21afc52d06bd 0x15641f445038aaa))))))) (q (q (q (q (q (q (w 0x140e2b5850287d3 0x12820a1c5510285 0x14a402c44a18a52 0x124627a849080b3) (w 0x124a23dc56708f5 0x159c1af44938ace 0x11d62b4847486bf 0x133a25ac55b0969)) (q (w 0x153400144cf8ab6 0x4de2a681368007 0x11f2262c54d0989 0x149c264447d8a4e) (w 0x12c627884b08993 0x13ba25cc4f10971 0x13c425544ef89e2 0x96e12d861a8957))) (q (q (w 0x1ab2278c38f0a2d 0x3ec1b444f581f6 0x3ec322817c8a0b 0x141e20186490a6e) (w 0x65a28bc4250711 0x19040bf452789ce 0xa9411b84768a53 0x1842296c2cf059a)) (q (w 0xfe42ee452f881a 0x85c162453187ea 0xa8c150866e8a67 0x2dc34f82b48547) (w 0x5fa2a6c31300ce 0x154632486350cba 0x155620f82e50861 0xdf22acc08908ed)))) (q (q (q (w 0xc24c455b8216 0x12660b681968007 0x109c05482050345 0x159e18286588153) (w 0x21e02f80870161 0x2d22b4c1090331 0x1562046c021011a 0x11ec26845598126)) (q (w 0x124c284415d82ba 0x142609e83b689a3 0xdfa2b5c3e506fd 0x5141be461b8032) (w 0x1ac05b437d8292 0x14e42b040298052 0x102c1ae842b06ca 0x7b42d1464587ea))) (q (q (w 0x7bc0c3465d83de 0x186e00b861a8cd7 0x2d4356c4a30ac9 0xd741b146eb8856) (w 0x99c13483688ddb 0x1bc632e818a8ddf 0x1132379c2a70589 0xd412746f5876a)) (q (w 0x2e005811e8def 0x1a8605b86a10245 0x30a37cc4fd0ac5 0x30e06880d303a6) (w 0x34e0aa81590995 0x156a0aac2a10565 0x42c08f41598832 0x156e23385c083a7))))) (q (q (q (q (w 0xb04161826f0455 0x21c01484768583 0x11ac2da4029811a 0x23623585e4810f) (w 0xae237dc4e70a8d 0x11e425d46fd8c6a 0xf1411f838288f3 0xe0e2aa85b6847f)) (q (w 0x1976231865d0309 0x16f401a821d0a9a 0xe0e2ad80870706 0x16d22a6c53706c5) (w 0x58c10a46ff81de 0x1976073865c8e03 0x1c0e2c981ed0309 0x16e41c1865d0dfd))) (q (q (w 0x1976138822a8707 0x11f42ac810f0331 0x156620c84cb098e 0x1bfe20f82ed0861) (w 0x1132382c04501b1 0xeb42e747078772 0xf2e1e5835a8e13 0x84a385c29d0079)) (q (w 0xe4c2e8405180a2 0x1a36200868c8e1b 0x10ba387c53f0da9 0x11fa1d1c41d0746) (w 0x14b4388c08b012a 0xdea296c50104ae 0xdfa389c2cd0c5e 0x104c31147158c5e)))) (q (q (q (w 0x1c6610e86528e2f 0x1c6e200835d071e 0x17ba321c2e30c85 0x18fa2f7c6130a7e) (w 0xc94229471d85de 0x1c8632882b88e3f 0x1742391c05b0311 0x120415c47258d6e)) (q (w 0x1ca610e82b48e4f 0xc0617d8301056d 0x1572395c09705a1 0x7ec0cb472d890a) (w 0x1cc617b84308e5f 0xe2c2174733855a 0x1cde325817e8e6b 0x5fa352c3450d49))) (q (q (w 0x7c4229473980e2 0x1cf60b086668e77 0x10aa39fc1f108a1 0x149c28f47418abe) (w 0x1d0e243853c8a4f 0xb723a2c2f5017d 0x5fa3a3c41f05ca 0x10c23a4c55309aa)) (q (w 0x107c217474b85e6 0x107c174842c8e9b 0x1d461dc836c8e9f 0x1d4e1dc83bb0455) (w 0x5fa0f3c1e702fd 0x7bc24b475582ca 0x6dc1cd842a8eaf 0xfdc2154759881e)))))) (q (q (q (q (q (w 0x21400e80bc8eb7 0x1cde39b82b88ebb 0x10ba3afc3b30869 0x1a7c05947618766) (w 0xb6612182d88ec7 0x1bd23b2c4210be1 0x140a1b1c363060a 0xc9415f476782ea)) (q (w 0x1dae31081988ed3 0xe141c384230481 0x8d408c824c8edb 0x7cc2cd476f8daa) (w 0xdfc0a7811083e7 0xf540cb411186f6 0x1cc23f43d587b2 0xfe421543d980c6))) (q (q (w 0x18840cb459b838a 0x121404b841b0c43 0x28c02147718c26 0xe9428b4043833e) (w 0x66400d82d0833f 0x15942ae84e70c26 0x1ab421543a5813a 0xa7c27845178162)) (q (w 0x1dce204842a89e3 0x2da356c6ad016d 0x1cb40cc4775805e 0xf5e1eb82ce8e5b) (w 0x1db23bbc2710451 0x90213fc38704fe 0x10d2120c385050a 0x6bc215428585e6)))) (q (q (q (w 0x19660ea86588edb 0xb123bcc32b08a1 0xa041ad477b87de 0x10ec281428186aa) (w 0x159e0ea85668efb 0x5f2333c1530ccd 0x7c435e477f83aa 0x1e0e14e83588f03)) (q (w 0x8523c2c29906b5 0xa9c3a3478783aa 0x1ee03d85b68e8f 0x1d6a1c2c41d0709) (w 0xfd43ac4789881a 0x96e190825a87eb 0x1912282c4030a09 0x106c395438d871a))) (q (q (w 0x154620285508c8b 0xe922f7c4170bdd 0x100c27a43a58836 0x1cae20d876a89eb) (w 0x13c20acc39102b1 0xeb43a844f18802 0xc1c18782568eb3 0x3ec2018366861f)) (q (w 0x1f432a476b86ba 0x1c361cf870c8f17 0x14123c6c7670571 0x14dc283868d0ace) (w 0x70c215855f0c6a 0x15442af478f8732 0x14a23c8c59b038a 0x14a61fc859b038a))))) (q (q (q (q (w 0x734029861b09b9 0x4740c0817d028e 0x130c243867b0332 0x42c20c816509ce) (w 0x47409d817c828f 0x5942618487028e 0x11e408e41478216 0x10641c8837d02a2)) (q (w 0x11f20a8c1590216 0x664006861b00a6 0x14dc242818106ce 0x100c25e84bb0c92) (w 0x3ec20c835d02ca 0x6020acc10b0722 0x5942438147000a 0x14f41238366828f))) (q (q (w 0x56408f8147828e 0xe441bf84030996 0x5441ae84190216 0x51a0a8c0fb02ca) (w 0xe441bf811f0806 0x51e1ae84190216 0x6020acc4d30aa5 0x192c0bd437d8202)) (q (w 0x113c18281d5056e 0xee41b94479889a 0x143e28786d486e7 0x14e4325c76f06cd) (w 0x1434288853f09f6 0x10041ae829f0d1a 0x1e5613884528f27 0x1cae24286130e55)))) (q (q (q (w 0x8d4059861d0c89 0xc3a3cbc097006a 0x101434682b907b2 0xa9404582d08f33) (w 0x1ac23cdc417046a 0x1d0c1b3479d8766 0xd523a1c4030302 0x187430842f985f2)) (q (w 0x25c361461d8162 0xd7411a837a8d87 0x1e7e04b80b286f7 0x1e8620b823505a1) (w 0x106c36a86fb0331 0x2640b681988f47 0x11c424a80748f4b 0x1a1c13c824e80eb))) (q (q (w 0x4e408244958462 0x14bc2eb87888273 0x1e9e23385ba8baf 0x25c04c809d00e9) (w 0x1da617187688f53 0x2823d5c53709e9 0x2860cb8195002e 0x18ee19c833b0c75)) (q (w 0x160a3d6c28b07a5 0x12dc08947af8f3a 0xe409347b188fa 0x1c661ae87188073) (w 0x187620d80970c39 0x1ece14682310495 0x602137c26f0f29 0x103c3b6479581f6)))))))) (q (q (q (q (q (q (q (w 0x16362c685ae8edb 0xb2a3dac2eb06b5 0x1ede204833b0462 0x8d411b83d909a5) (w 0x27e23a809e8f73 0xcce19a83330a01 0x1ce620281df0e71 0x6923ddc2190cdd)) (q (w 0x25c0cb4425884a 0x1ef60b2841b035a 0x157c24386350cd9 0x19b607d87730aca) (w 0x19ea3d1c10b0f45 0x128c05947bf8216 0xb623e1c5650f83 0x48216cc41f054e))) (q (q (w 0x5423e2c1b70216 0x1efc0be81fd0282 0x1214324841102ca 0x14dc1b284bb0a7e) (w 0xe441ae80fb097a 0x1f1e10e879282a3 0x4723e4c0350165 0x25c16647cb82a2)) (q (w 0x1f3e0c785ae8f9b 0x1d418683170a01 0x46420a47d188ee 0xeae1d586728fa7) (w 0xad23b4c2a70ed1 0x1dc0fa417982f2 0x1f2a03bc1850312 0xe4408580fb0806)))) (q (q (q (w 0x8f404e856e8f97 0x14fc2b581948adf 0xe5c3c9456b89ce 0x1a9e11a86a68fab) (w 0x1f5e088847d096d 0x5f23ecc079017d 0x10aa3edc0fb0806 0xcdc3e647dd8ac6)) (q (w 0x22604480b08f9b 0x154237cc6f9049d 0xd4a2a8c06d043a 0x5521a9c34705c6) (w 0x134414a41558616 0x3f4112836689a3 0x1f7e19d825681fb 0x9423c8c06d0f21))) (q (q (w 0xcac39d47e1806a 0xf4614e83d08fc7 0x18ca001c0030141 0x3dc26540a1843a) (w 0x1f9600d81208c67 0x131626285230635 0x1f92291c2550635 0x1c4423f82d10042)) (q (w 0x1f9e11182b28fcb 0x18d41fb821d0571 0x1fa63c4829f0abe 0x17b42fc86e50b59) (w 0x7ce0f781f28fd7 0x1fa23f6c43b0aa5 0x51408a47ef8396 0x62a3f8c11f0246))))) (q (q (q (q (w 0x118418d41f383e6 0x1fd600d811e8fe7 0x8604a802105a2 0x16c365c1f30d95) (w 0x1fde23487ef00ce 0x19c02d84610de1 0x1bc62d787f70fde 0x5ba3f7c32b05f1)) (q (w 0x1fc42a981050266 0x14b425984af05fa 0x11f426980350462 0x22c04b871108ea) (w 0x99c30982cb012a 0x8d414f821f0267 0xadc0b885650986 0x1574309840d0596))) (q (q (w 0x157c31a829f0572 0x72c2eb83f70f12 0x1fde11a87f082df 0x41409081310229) (w 0x1b2a082c7f10272 0x5bc02d806708d2 0x7bc10a41158de2 0x24007812302a6)) (q (w 0x184c206860e82df 0x183e3c4829f0aba 0x5bc09946cb8396 0x159426181710d96) (w 0xae42ae840d0bae 0x18d414f83f7056e 0x5be0e587890abe 0x184c16582350265)))) (q (q (q (w 0x1b2e23087ea8267 0x25c042816f0412 0x5be0e585d70122 0x5bc02d866b0d95) (w 0x25c04881150412 0x72c37885d7010a 0x1bdc13c8256822b 0x87c0b7c2c90e22)) (q (w 0x13f415c830104ce 0xa7c1fb82b70ac6 0x72c3c4855f0c6a 0x159425187c9022a) (w 0x16d2365c1cb0f12 0x7cc3f546f788d2 0x16c37b84610412 0x24404b808500ce))) (q (q (w 0x4e401047eb8d96 0x8625887e508fe 0x11f425984af0209 0x86412b44b188ea) (w 0x98c29287f28fcb 0x13f415882fb0fc2 0x17c01080670ac6 0x130c2ae861300d6)) (q (w 0x5c40e587890aca 0x95a3f9c40d053e 0x1fcc15982190672 0xb4413d855f0c6a) (w 0x1ac02f83f70042 0x1594261855d0c26 0xa7c0b881cb0f12 0x4e40904021881a)))))) (q (q (q (q (q (w 0xcdc0104139823e 0x1bc408a86cb0fd6 0xb4412380b28043 0x16ba08ac29f0572) (w 0x53c09040218042 0x14b6186852c8397 0x4de0f5813709d9 0x5060bd8141076d)) (q (w 0x55c090814d009d 0xbf42a981670996 0x14b418d803f01e2 0x8c427f87f101ea) (w 0x91c05b8235048a 0x130c25187e90266 0x24404b85650922 0x1c44292847d0412))) (q (q (w 0x123c23a84b30952 0x1034165808b08e2 0x175c04a855d0c26 0xfdc15b82b904ce) (w 0x1e242af8635053e 0x58c020403f88c2 0x7c410880cf04e6 0x176c2f1832b0fc6)) (q (w 0x11842d385d3040a 0xfc02d806d0b2e 0xfe2eb8091012e 0x106035821f0571) (w 0xa7c1fb86f7007e 0x16343c4855f0c6a 0xfe21480ad0042 0xc04309816f0229)))) (q (q (q (w 0xa7c15b82b904ce 0x157c31a856309fa 0x1e242ae85650946 0x842c683f7081a) (w 0x13e01f8429015a 0x1b82067c3390fbd 0xb1c15684290fde 0x176c2cb8331015a)) (q (w 0xfc010804f00da 0x18d414f8040807f 0x16343c483f70abe 0xfc21480ad0042) (w 0xfe2d7802188ce 0x412020c6810bc1 0x124c28084ad096a 0x154c0c88138809f))) (q (q (w 0x12b425c810481e3 0x13a082c35f09a6 0x15c082855305fa 0xbf4078404f8962) (w 0x19ba02bc4d3095e 0x13a078c21f0462 0x10341fb821f0462 0x1594261855d053e)) (q (w 0x91c00c82670f12 0x157430982cb0c1e 0x175c14f840d0f12 0x11fc23e8056809f) (w 0x91c14f821f01e2 0x99c00c8099046a 0x159426183f7009e 0x1e242ae86130596))))) (q (q (q (q (w 0xae42eb829f081a 0xfdc2af8635056e 0x13e3f4829f0f12 0x1e9a02bc1d10aa5) (w 0x19ba027c04f031e 0x1be037830d062e 0x1a12005c0050015 0xf0c22f410586c2)) (q (w 0x13a099c2550876 0x5ea027c1710e46 0x4ca0a6c0f50276 0x185c078813503fa) (w 0x3ec07a854f046a 0x59404c863708fe 0x15b42b2848709ce 0x157430982cb0032))) (q (q (w 0xae413385d7081a 0x18d414f83f7056e 0x1fb20abc7890abe 0x87410c80f10f72) (w 0xf0a0b7c063053e 0x65422f810b04fa 0x4d40fe816b087a 0x64602785b0826b)) (q (w 0x50607d814109e9 0x55e31b80f902ad 0x72a0e8c03f0af9 0x131c101845f0292) (w 0xbf407a855302ce 0x8d407887f109a6 0x121c2618141048e 0x99c2b685370aca)))) (q (q (q (w 0x18d41fb82b70572 0x11fc2a584770abe 0xb2c00c84750966 0x10343c4855d0c26) (w 0x6404f85d7053e 0x1e242ae86130596 0x5262eb829f081a 0x7540e5c1830b79)) (q (w 0x6040bf80fb0407 0x1594243814902d2 0xfdc15b83050886 0x1e242af8635053e) (w 0x894101817a8293 0x1594243814901f2 0xfdc15b83050572 0x1e242af8635053e))) (q (q (w 0x1e242b2848702ae 0x48c284838c8293 0x88c05d801d0fe2 0x152c3c485650986) (w 0x14142b3850682af 0xfdc07d81570566 0x157c29b8635053e 0x5ba0abc4430f12)) (q (w 0x692101c40d07ee 0x7c42cc870707d6 0xc140e5c5bd0396 0x5d410182458566) (w 0x1c42af863507ee 0x1cc23a84b302ae 0x6402d83d900c6 0x1e242ae86130596))))))) (q (q (q (q (q (q (w 0x175c042829f081a 0x130c12387f68407 0x1cc23a84b30aca 0x184c165801900c6) (w 0xa7c20687890aba 0x55c10182450bae 0x157c31a808507ee 0x12cc1ec807100b6)) (q (w 0xb2c00c807308ea 0x10343c4855d0c26 0x52403185d7053e 0xfdc10e878e82af) (w 0x9160b2816e8407 0x91e0b280f50c2d 0x134c2a9843708a1 0x7ac09d811d0216))) (q (q (w 0x4d4123817d03aa 0x80c12282b3060a 0x153c275815702ca 0x1cc03183d908ee) (w 0xfdc0e8814900e2 0x121c26184e7007e 0x15b42af86350aca 0x157430982cb0032)) (q (w 0x175c14f840d0f12 0x64437b82090886 0x47607d82468033 0x176a00cc0190db5) (w 0x13c00c818f0386 0x8c4249401988ce 0x13e133831b0a42 0x8c411a84c909fd)))) (q (q (q (w 0x16640f885e4826b 0xc5418585008277 0x17fc195859e8293 0x646129852282af) (w 0x74603980f90c6d 0x3c2122c1ef0d79 0x1fd2078c219046e 0x4c08f4015802a)) (q (w 0x5600a82d1002e 0x91e12b86ef0fcd 0x372129c6cd0b79 0x28c14e82970086) (w 0x18142d68357040a 0x94c2fc858f0bda 0xadc15c8305042e 0x9ce0f881828087))) (q (q (w 0x9f62d485ab0b22 0x4ec2da80a30395 0x16720c1c5bd0306 0x72e2ff85f304e6) (w 0x72c0c187ef0af5 0x1b340ab418384fa 0x1c416382ad0306 0x60c18282b3042e)) (q (w 0x1c414f82c7055a 0x72e05186e48307 0x9ce2c785ed0b5a 0x10c0c1827d8bf2) (w 0xcc414f8337067a 0x50423b85488087 0x604377822502d2 0x50607d82b70572))))) (q (q (q (q (w 0xf6419c833b048d 0x10c07d80150282 0x10341fb842908d2 0x130c00c803f053e) (w 0x14dc31a8565090e 0x1e242ae86130abe 0x26423840438386 0xc6c027852105a2)) (q (w 0x26402c414184ce 0x158c0ec80c9023a 0x5fc1d281d109ce 0xa7c1fb82b702ca) (w 0x121c31b855f0c6a 0x1660e187890aca 0xc0402c83370281 0x157c31a82b70572))) (q (q (w 0x159424381d10c26 0xe941fb840d0aba 0x70c14f878902ca 0x1efc22e838080b3) (w 0xcec3f240c98216 0x60e1ec81418672 0x65c085845b02b1 0xb2412541598332)) (q (w 0xbec18d826302b2 0x18d427381830566 0x15742b184fd0abe 0x149403883f7081a) (w 0x159400c805907b2 0xa7c3c48165074a 0x6419b80430386 0x1bbc17d831a80b3)))) (q (q (q (w 0xacc11180ce8307 0x1c407d829f0306 0x1f9a067c3d90a4a 0x33c19a8333061e) (w 0x18dc03183d908ee 0x7441d2805901f6 0xa7c1fb804302ca 0x18d42b284870032)) (q (w 0x70c3c4855f0a6e 0x94126404388c2 0x42c1c04059846e 0x60e17c8586819f) (w 0x18142f986810bb5 0x91e19b801883a3 0x1b3217cc18f0b76 0x4c12742fd842e))) (q (q (w 0x4e13d827905a2 0x9409c801705a1 0x4c26484af046e 0xfac0d140018002) (w 0x175422682050146 0x16042e986250b4e 0x1a0417e85f48027 0xadc182833d0026)) (q (w 0xfdc2af86350572 0xcf413e829f0f12 0xfc00c804308d2 0x184037401385f2) (w 0x169c0e585d4804b 0x11a40c485810ba6 0x6401f833d00b6 0x154a009c0130086)))))) (q (q (q (q (q (w 0x65c09a803f88b6 0x11fc04c816d05a2 0x410f833b04ae 0x159426184e7081a) (w 0x158c27e855d0c26 0xadc15c82670602 0x157c31a829f07ee 0x126209ac1b70f12)) (q (w 0x5b401f81a38132 0x3c004811e807f 0x942004c7a508fe 0x864264400f800a) (w 0xa7c078803f09fe 0xce42b284e70aba 0x10340db87890676 0x98c007416d87ee))) (q (q (w 0x1bc26287a9001f 0xb4404e80530886 0x13f42ae8613081a 0xce402181350ac6) (w 0x18d415980190676 0x4c0db87890abe 0xfdc14f81170886 0x1314007807484cf)) (q (w 0x13f4007c059004a 0xacc19d83390ac6 0x6dc3c4855f0c6a 0x4c09a83f7053e) (w 0x8400c80430886 0x4640a14075822e 0x13340f482510236 0x9ac134826309de)))) (q (q (q (w 0x13140ac810703fa 0x18402a87a50346 0x15842ae840d00ea 0x158c27e856509ce) (w 0xce4021813508d2 0x157c31a82b30676 0x110c00981b70f12 0x99c16483f7053e)) (q (w 0x1eea02ac1170032 0xb4404e800d00a6 0x103414f805502da 0x6dc3c4855d0c26) (w 0x110c0218013026a 0x45c00c833b0672 0x15bc004814080ab 0x139c2ae86130a7e))) (q (q (w 0x6402a810b081a 0x6dc3c485650986 0x2608b84430026 0x24159800b0fa1) (w 0x15408587a50ade 0xfdc14f81350676 0x840218019081a 0x18d42b284c309ce)) (q (w 0x157429f86130abe 0x110c00981b70f12 0x45c00c8337022e 0x1560b580568013) (w 0x27a02bc117048d 0x1184009405380a6 0x133c01f4075822e 0x412b850108fe))))) (q (q (q (q (w 0xfdc14f83390676 0x45c00c8043081a 0x184c2b284c309ce 0x1e242b184fd0aba) (w 0x8640068075036e 0x1314030800e8003 0x158c27e80210086 0x157c31a82b305f6)) (q (w 0x641fb829f0f12 0x1c0c2f1400d822e 0x11842fc800d062e 0x15c00481170086) (w 0x157c31a80010566 0xa7c03a81b70f12 0x45c00c833b07ee 0x2ec04287a08003))) (q (q (w 0x11c42568139003a 0x14fc3d2800b0ade 0x157427384c30c26 0x6dc08587890aca) (w 0x423080130b1e 0x10c206829f00b6 0x600481170042 0x423081350025)) (q (w 0x11a408b80430032 0x742004c21d0003 0x45c021818f00ae 0x24159400b88c2) (w 0x2c3c4855f0c6a 0x18ea004c3f7053e 0x64c07b800b83fe 0xe94084801502d6)))) (q (q (q (w 0x1a04139400d813a 0x174c0e585a68027 0xae2009c0130b02 0x1e242af86350e46) (w 0x4c2ea85f30f9e 0xa7c19b833d043a 0x64021802107ee 0x4e2308001022e)) (q (w 0x9200ac0250571 0x10415c800d801a 0x163c1ed85a3062e 0xd8420683f7053e) (w 0x139c0db800908c2 0x157c31a85650986 0x4c1fa855d0c26 0x8400c833b0002))) (q (q (w 0x1bba01fc681022e 0x943d284c50232 0x16412886d9001e 0x176c1ab828b0d22) (w 0x10c20683f7007e 0x11841b083310042 0x6dc00482fb060a 0x14dc31a856509ce)) (q (w 0xfd42b184fd0abe 0xcec02b80010026 0x2007c1170032 0x1312010c00f020a) (w 0xbec230840d001a 0x130c27381b70012 0x15c2ae86130aca 0xae408b80190676))))))))) (q (q (q (q (q (q (q (q (w 0x157c31a829f0042 0xfdc000801307ea 0x3418b81f2801b 0x17e401082b900b6) (w 0x157c31a800f0baa 0xa7c004801307ea 0x408b804307ee 0x18ca000c46908c2)) (q (w 0x7b424b400988fa 0x1b42ec859a801b 0x5940d783a4801f 0x9ec13c824a8027) (w 0x8600983d88033 0x160a01fc6290f41 0x82020c5d300da 0x186c0884021853e))) (q (q (w 0x15e1d783728087 0xd9a030c23705a1 0x1c42c0407586ba 0x18204fc5970af6) (w 0x2ac0d24061813a 0x24406f85168157 0x3a07bc40d038a 0x1cc029400f87ee)) (q (w 0x25c0dc85d680a7 0x8c40788014820b 0x5618683f7053e 0xd9207fc0ff02f9) (w 0x1a042e14111876a 0x16c436e85b48237 0x44e0a78112826b 0x87c15c80050499)))) (q (q (q (w 0x50610f87ba8273 0x17e02f806b08fd 0x13f42af86350271 0x134c3be41398ac6) (w 0x4d623481348287 0x28c0a7c4250b7d 0xe0400b805282d7 0x18d429f85ef0572)) (q (w 0xa2c12584f909ee 0x16ec0b58357046a 0xa7c05684550b4a 0xcc409a840d07ee) (w 0x5e182833d066e 0x5ae156806d0305 0x18d42af859b0305 0xb1c156816b0572))) (q (q (w 0x10341fb8429053e 0xc1419b8331026a 0x5ac00b85b282d7 0x53e11a814e802f) (w 0x169405186e50b69 0x6fc007857d067a 0x18d42af81350f12 0xfdc14f80170566)) (q (w 0x2ea007c5b3081a 0x196c2cd401780b6 0x1062c180410572 0x2ea0b5c29706ad) (w 0x16f20b6c251003a 0x85c0c1c5c300ae 0x3c0c7c21d08c2 0x15e02b85c2801f))))) (q (q (q (q (w 0x60e10b821d0305 0x3e000800f0b5d 0x53c0c9c6c10595 0x28c0dbc0bb003a) (w 0x7e418186f6837f 0xda41db81310266 0x153c21d850309a6 0x8d41ec84c50a96)) (q (w 0xfdc14f82370462 0x175c0b9817700e2 0x15d428c8537026a 0x4c620686110cfe) (w 0xbfc025804901a1 0x1494246831b006e 0x1c403183d908ea 0x3cc061404980e6))) (q (q (w 0x148429284a50956 0x12ac079404b8636 0xbfc14a80d10a16 0x7c008804b04aa) (w 0x4c4126824b0092 0x1c403184690002 0x13ec28f84a7026a 0x4620686110a36)) (q (w 0x67c21b87070c19 0x16f411782350a06 0x98c377824b0f72 0x11841fb829f0022) (w 0x175c0b98177060a 0x13ec28c8537026a 0x3c20686110a36 0x6fc2d280ad010a)))) (q (q (q (w 0xa7c206800f00b6 0x8d40c94011869a 0x16c00881b6803f 0x46007840d053e) (w 0x14bc024c085029d 0xae4316850d0c26 0x3c1fb829f0022 0x15f2008c5b30f4e)) (q (w 0x8d42c5404b80da 0x14bc2cd8085084a 0x143431a86130abe 0xa7c02582b90c5a) (w 0x3c09a840d07ee 0xa7c00880410022 0x4d40b8840d07ee 0x1cf42f64011831e))) (q (q (w 0x12416540418bca 0xa7c28686130a5e 0xaca007c00f081a 0x11841fb800f0306) (w 0x16bc2d9829f0022 0x11fc0a1400f8002 0x4610f821d0282 0x92c23f826304ad)) (q (w 0x158c27e81410272 0xa7c19d83390026 0x11640cb82c90346 0x139c2068165035e) (w 0xfdc007876d0aca 0x5041594049826a 0xcec22c81a30092 0x4c0d7840d0672)))))) (q (q (q (q (q (w 0x139c2af8635053e 0x4d41fb876d0aca 0x44c22f4049801e 0x75407f404b8cf6) (w 0x7fc0fe820f098e 0x140c02584d303f2 0x94413184c50876 0x12cc37b8017003a)) (q (w 0x84158847708ea 0x594000840d00e6 0x158c27e856d090e 0x8d43db808508c2) (w 0x1a1c2af8635002a 0xa7c009855d0c26 0x6bc02485d70132 0x1db42b284e708ce))) (q (q (w 0x15f4007813507ee 0x1edc11a80110572 0xa7c0098165081a 0x1a1c082855f0c6a) (w 0xfdc3b6855d0c26 0x6bc02485d70132 0xada000c00f026a 0x1a1c00082b302de)) (q (w 0x157431a86130092 0x5943b680130abe 0xfdc14f8135001e 0x6242d84001881a) (w 0x1e8431786d4801f 0x5612083888027 0x1b62010c4f90499 0xae2024c5dd0a1e)))) (q (q (q (w 0x74126404b8ec6 0x1862068c4fb0187 0x3ce14f82b90d3e 0xd6a07fc7150c89) (w 0x88c2624105853a 0x4c61a4816a8227 0xfe14f803f0d19 0x18d4250867f0229)) (q (w 0xdb2099c4e109ca 0x1a8a09ac3b9075e 0x143e84139846a 0x1a1c126868d0032) (w 0x14ec30984fd0a26 0xd9c04c809d0a6a 0xd7411a871909e2 0x1610e8401053e))) (q (q (w 0x1c8200cc3bd0451 0xefc34741438802 0x53e11a837b0496 0x3ca0b5c7c10a3d) (w 0x3ce03381b301ca 0xdbc0b9c77706d9 0x8f4087851c82ef 0x63e32882b28307)) (q (w 0xc3a0c9c2f50ebd 0x18d427d868d0f66 0x1c28c851b08fe 0xa7c00286e9003e) (w 0xd8c15940058836 0x15d4170419f8802 0xb2c28d867f0da6 0x6de11d833b0782))))) (q (q (q (q (w 0x6fe3ce81930bcd 0x42e041cb8f5e 0x16cc0f4c79d03a3 0x46e08d85b483e7) (w 0x16ca111c3b102ed 0x111c2a6423b8f3a 0x53c1da818e8483 0x143429f821d06ba)) (q (w 0xa7c346851109f6 0x11940c98604831f 0x1784061812c848f 0x1e8428d84fb046a) (w 0xecc0bb8255853e 0x11942c7860d012e 0x5de12383ab055a 0x16ea120c2410a31))) (q (q (w 0x7443af824785ea 0x146401286fc84cf 0x6dc0c787a10306 0x106c14f858b0af6) (w 0x146a012c21d0802 0x8d43d0812d01a2 0xa7c01280f30b42 0x9610e840103f6)) (q (w 0x1bc18286f50285 0x15ec0db835d031e 0x25c04c809d0b16 0x106c14f821d004a) (w 0xecc1d5840103f6 0xab416382f70c8e 0x963b083eb0ebe 0x181c2cf81b30d4d)))) (q (q (q (w 0xbdc32380250b12 0x1d7c1d582c7055a 0x99c09a876107d6 0x960f981d102ee) (w 0x1672037c0e50271 0xf6c2ff818f0632 0x18142f9822307fa 0xeac15682f50c02)) (q (w 0x15ea068c3b3086a 0x163c2c28319001a 0x1914120825481e7 0xd740c780f3012e) (w 0x100410e85bf046a 0x167a079c41b053e 0xff400680970dae 0x182c2fa85890c0e))) (q (q (w 0xeac156822301e6 0x9420d80d10766 0x16d2006c1f303a2 0x9400680d18eae) (w 0x963ab85f6801b 0x178404c809d0009 0x2b411182550c16 0x183419b81f3055a)) (q (w 0x3423183b30756 0xecc21a82f703a2 0xd340e882c7055a 0x11ac0684005801a) (w 0x162d8800d000a 0x1e32006c46b0bb5 0x1e8427885190c6a 0xd7410e8405053e))))))) (q (q (q (q (q (q (w 0xae40ba836681e7 0x101431a85370a06 0x5d6080864e8273 0x4520bbc2370cdd) (w 0x136c30984a10a26 0x60e169811589aa 0x135c0584237812e 0x87431586e88483)) (q (w 0x7400f4255853e 0x9a618782b284cf 0x1cda135c4e70f79 0x11641354273880a) (w 0x9ee232858484f3 0x7943de800b0c21 0x9cc273861303b6 0x1aec34285150a1a))) (q (q (w 0x5940368413053e 0x85c133400b812e 0x7fc1b7863b025a 0x1ef42fb81db03ca) (w 0x45409983ab05a6 0xecc202829f0016 0x14036841303a2 0x9e4311400b812e)) (q (w 0x2c18a82b70a2a 0xa7c23285e5012e 0x1a640368413080a 0x64c13d800502e2) (w 0x60a005c1e903a2 0x25c20d806d080a 0x60e09987bc825b 0x1e742f6809703f6)))) (q (q (q (w 0x1b40de84050826 0x140e881930b1e 0x1ac2005c00b0bf2 0x101411b41e98762) (w 0x118c2f9423780da 0x53a133c00b08ca 0xec4217414f8766 0x2c235860484f3)) (q (w 0x162a005c2670bf2 0x15f2133c6010326 0xeac133427b8dbe 0x16c00e867884cf) (w 0x9f617a87450182 0x4a214bc3b50f59 0xb861d982b182c2 0x1622005c1d10016))) (q (q (w 0x162217cc5ff0326 0x65a17dc5ff05aa 0x6b4099812d0d92 0x1ef217ec165012e) (w 0x8dc09981d50d8e 0x185c003824c846f 0x7740eb84e709f6 0xae413985150a22)) (q (w 0x6a40b284050c9e 0x75e18380f0800f 0x1ce415c8113056d 0x44e20286490c6a) (w 0xae415b804f05a1 0x192431a867f0e72 0xa7c0cb84e109ca 0x5d2027c165080a))))) (q (q (q (q (w 0x149c3084175844a 0x43c11e863883bb 0x5940d4872e844b 0xce40fd804e847b) (w 0xb4a027c1a90836 0x774105851f090e 0x6f4036861d0c22 0x82e04b81650836)) (q (w 0x13a09bc13f026d 0x64c2c142d1812e 0xbd430042ff8bce 0x15f4180c3ab086a) (w 0x19fc3d082668607 0x104c14f823d09ca 0x99e036879d05fe 0x15f402d8247017d))) (q (q (w 0xcdc1338247810a 0x99e0e8800500da 0xc362f586df0c01 0x99c0fd824703b9) (w 0xbfc0d4841302ca 0x1403681d10f3a 0xecc35885ea848f 0x91e235824684cf)) (q (w 0x9341258291006d 0x11fc27c848b04ae 0x1c0ba811308e2 0x1e0d481650282) (w 0x13c04e80990592 0x45c14f833b0672 0x91c0058443000a 0x44e1d98300806f)))) (q (q (q (w 0x140c22f83770cf9 0x19fc21d84e70aea 0x1a1c003851f0a32 0x2640898235036e) (w 0x7ec01b81dd013a 0x2b40df81650352 0x142028117053e 0x104c00581d10886)) (q (w 0xdc17f4007848e 0x1a4a01bc1d10f3a 0x18d415c82170d9a 0xb440f94175880a) (w 0x91c2218005006e 0x11fc269400b8016 0x9cc3a4821f043a 0x1c2be4037880a))) (q (q (w 0x1c105823a800f 0x11ac0e880050016 0x18d429b819e800f 0x1e840798519086e) (w 0xd7410e8417053e 0x4e421b819e8017 0x10a079c6350a6e 0x25423e8541096e)) (q (w 0x2c08080f30116 0xa7c38c821d06ba 0x8d420b806d080a 0x13e406180ba8087) (w 0x87400580f3010a 0x30e11a829f06ba 0x13e42a083b5029d 0xd7410e80f28203)))))) (q (q (q (q (q (w 0x7a4020859881e7 0x172c28c80f30b7a 0x110c14f82350dd2 0xeac1338413066e) (w 0x167a020c0050396 0x4d409cc5f50e7a 0x172c33b851901e6 0x14020841b053e)) (q (w 0x53e1d585bf046a 0x87407981010285 0x40620d829f06ba 0xab42de80830185) (w 0x16ea0cfc41b02e2 0x140cf83b105aa 0x6a60c985f2833f 0x1040a7819f0af9))) (q (q (w 0x10439e81a88083 0x1802020c57d029e 0x53c1d580410326 0x101411b40418afa) (w 0x6b404b841b00da 0x198413c414f800a 0x4b42fa830503aa 0x10140a781010d86)) (q (w 0x1402081ad00da 0x16f2080c3ab0b7e 0x45c02185b303d2 0x10602080050202) (w 0x10602083ab0b7d 0x472021c53f028d 0x1a2c167410181f2 0x4b61f58780823b)))) (q (q (q (w 0x17c20a7c09d0449 0x4b62ca85cf025a 0x6ac06784570f7d 0x139c07986d3025a) (w 0x19dc28f85190a36 0x8d4209829f0b96 0x874042827c825b 0x8d4202829f0016)) (q (w 0x15fc2e682d50e12 0x14fc06482ca833f 0x6ac20984850c26 0x10c42a285ba8193) (w 0x754182845107d6 0x6a6202817f056e 0x742ce86670241 0x1c402d80170e8a))) (q (q (w 0x135428681a90afa 0x18e404280c90976 0x4b40cf810b0356 0x594020829f046a) (w 0x15fc2ab85cc802f 0x10742df412d8ba2 0x19320d4c6c5033f 0x6de20280fb043a)) (q (w 0x6fe30083a30bfd 0x6a42c483a30b15 0x59414f81b7037e 0x1de2096c12d0356) (w 0x10742d081a983e2 0x18020dfc6c507d6 0x1c40df81cb8d6e 0x74635b858a837f))))) (q (q (q (q (w 0x19da096c12d037e 0x135421d861301e2 0xa7c0bf8273006e 0xae201bc413080a) (w 0x144c33b82b703ae 0xa7c26a84db0c26 0x139c02a8100837f 0x75e0d585150a1a)) (q (w 0x3c41f4867f0595 0xae40f58307087a 0x13a40eb8683056e 0x3e423f847109a6) (w 0xdc0df8181027e 0x104c2028099013a 0x5940d581b7066e 0x4dc0c04037853e))) (q (q (w 0x7fc28f848702fe 0x774308831303fa 0x104c20280370c46 0xde0d5833702ca) (w 0x19dc24a816f04d1 0x136c30984fb0a26 0x101414f84d509b2 0x6fe1ec81650826)) (q (w 0x5bc12b828f04a1 0x13ec33b84950876 0x143428886130aa6 0x5942098405053e) (w 0xe8c2cf416f87b2 0x41c1e141d78b42 0x15c421d819508be 0xacc008814109c2)))) (q (q (q (w 0xb2a008c54f061e 0x44118828d0c2a 0x740b7820f03f2 0x104c202829f0176) (w 0x16c0d5833702ca 0x2741ec808500c6 0x162c21985888023 0x75c0f8801105ee)) (q (w 0xd3416382ad09a6 0x4604e83d900e2 0x184c27e84950f31 0x12f425d84c10c6a) (w 0x75410a81530246 0x2ec00e81bf02fa 0x6ac0b28405053e 0x5be10e80fb00b6))) (q (q (w 0x65617b85430b15 0x21404e816f0021 0xab4163834d032a 0x83c080877e8023) (w 0x147c08484e7090e 0x184408e81f903fa 0xdc031801103ba 0x4b419b87250356)) (q (w 0x10140208443053e 0x16d400b81650826 0x101407d87188023 0x19cc21085ea802f) (w 0xe9c2df4037885e 0x1afa080c011006e 0xeb4303412d8526 0x3cc28c416f874e)))))))) (q (q (q (q (q (q (q (w 0x17a20cac29f0dd2 0xfac210813b0d7a 0x75e1d685bc837f 0x7a60df81dd885e) (w 0x442098337032a 0x1de20cac0710202 0x10842f385990276 0x1b142dd413b87d6)) (q (w 0x15f403881950276 0x172c0f4413b8022 0x101419b823504aa 0x65609d81010022) (w 0x179c00b86cf05a9 0x17fa0f4c29f0b8e 0x17342178017075a 0x6540f486df0842))) (q (q (w 0xa7c2be81010276 0x10a008c0110082 0xd9429e85350986 0x177a00bc35d01f6) (w 0x192a021c3a70316 0x146c29b84fb0da6 0x19dc200835d0a32 0x17142ed85dd0d22)) (q (w 0x624080c235053e 0x17c4362842f0086 0x4041d385de8087 0x62e0f785f10277) (w 0x10e21786c50086 0x6562ee86910f25 0x18920f4c0850e89 0x177c182819506c2)))) (q (q (q (w 0x61c22784510b8a 0x10c20e83eb0886 0x4040f48012830f 0xdb2080c29f0bba) (w 0x6561d683610c4a 0x177c2e9810b0202 0x10840c381ef0b8a 0x110c2be8043083a)) (q (w 0x17c40c2813a8087 0x10bc362818b085e 0x17143c985de8203 0x1af40c285dd0d22) (w 0x10741f58451060a 0x1004024413b8202 0x174c08581950bba 0x4ec0f785c50bbe))) (q (q (w 0x15f4080841d0842 0x104221804300b6 0x1c5a008c5b50022 0xcdc04b861d069e) (w 0x10e0d6806d080a 0x16ba024c0ed0ee9 0xb1c39941018382 0x4ee1a68011015a)) (q (w 0x194a0c3c0970905 0x60a0c5c1b707ca 0x60e0368405012e 0x594036829f036d) (w 0x128c08c80b2832b 0x45408e851f0d2a 0xa7c04b81650c22 0x184208ec06d080a))))) (q (q (q (q (w 0x56424d41b782d6 0x3d408c84cd0166 0x7f40ff81990d2a 0x5940c18133022a) (w 0x1014209829f012e 0x8740c5411580da 0x472099c40501f6 0x146208ac413022a)) (q (w 0x104c14f82cb02ea 0x1e8208ec23500da 0x45408e415982d6 0xcec19c8140823b) (w 0x2540458679023a 0x25611a803502b2 0x104c048833d036d 0xa7c09981dc8123))) (q (q (w 0x4762d7810100da 0x174c08580970025 0xa7c33580138bbe 0x18943f1414180b6) (w 0x1a040b5c4430b2e 0x1e5c2e941418282 0x50434081758bbe 0xb1c15687310d6e)) (q (w 0x16bc08e80ad053e 0x1f3c0da85e68283 0x5060a085af0307 0x6820c5c05b001d) (w 0x1a042d381dd840a 0x1f3c0c580350122 0x4740a087310b5e 0x10416382ad0276)))) (q (q (q (w 0x6fa048c011015a 0x171c09982350b96 0x1b408080430bd6 0x10740088041053e) (w 0x174a08ec0910842 0x1a0419b85df030e 0x174a09dc421083a 0x4409d81b50d02)) (q (w 0x16bc08e80910842 0x65408a411d8082 0xaec15b413b8202 0x14ec243851302f6) (w 0x11e41da83650a7a 0x17ac2f480fb06ba 0x1b4202829f0276 0xa7c04a413b8202))) (q (q (w 0x4542f5806d080a 0x10741f5813b06c2 0x4408080910842 0x25602085af0082) (w 0xa7c34080130bb9 0x5d2009c421083a 0x16ec122829f02d6 0x10741f5801306c2)) (q (w 0x47404880110842 0x440208183012a 0x16bc08e80910842 0x196427a40118082) (w 0x442da401382f6 0x10610e81428023 0x1912048c7350021 0x67a04ac0b30492)))))) (q (q (q (q (q (w 0x4760488011071e 0x10741c587510c0d 0xe2c3a885ce8277 0x3442e585dc8283) (w 0x5043a88139046a 0x441c5813b072e 0xbea068c11d0122 0xe2c08e80d10ea2)) (q (w 0x1a042ef40d18022 0x108420e85eb0086 0x184c0d680948087 0x145428685df0946) (w 0x8742e882b9004a 0x6a42d08067073a 0x17ac04b80430c02 0x10741f58011053e))) (q (q (w 0x100406880910842 0x4ea012c011071e 0x101417e4043872e 0x1d442f4409580da) (w 0xe2c2108407012a 0x4404880d1004a 0x173c12285c4812b 0x1d5c2ee40d187d6)) (q (w 0x441c580d10ea2 0x440128043012a 0xe2c3a840258122 0x441c785f50087) (w 0x244012841d0bee 0xee41d0836c8023 0x4600885c0804b 0x16f2048c1c30b5d)))) (q (q (q (w 0xe2c2d7839b0ea2 0x1c3401285ce812b 0x12fc369814681a3 0x208ec0fb09c6) (w 0xac42d741398726 0x50626b817a8277 0x110c2de801900ad 0xe641c5839f01a2)) (q (w 0x44000c2ad0002 0x660d787548023 0x4202bc3bb07a5 0xf1412f40d188d6) (w 0x50e1dd843f070a 0x1efa0a3c46b0bfd 0x162c0fd816b823a 0x16820bac1bb0b06))) (q (q (w 0x167a0bdc6010ef2 0x162a0c1c5a10f8e 0xcf40294187861a 0x13e428c80590596) (w 0x61c11a800b01e6 0x87403686b1074e 0x6ec14f839d0266 0x16f4209818d0022)) (q (w 0xcc131829480a7 0x1e4c126824b0322 0x5ac0e540f3846a 0x6ec20985e703f6) (w 0x19cc0ba416b8022 0x5ec182818e8323 0x19a421683eb08a2 0x104c202819105ea))))) (q (q (q (q (w 0xe74099806d00e2 0x5ac14f80110376 0xc14195818282f7 0x60c1e584528307) (w 0x5ec1d3817505ea 0x1b4029841302d6 0x6ec1ce813300e2 0x2a0b5c29f0022)) (q (w 0x34c2f581230eba 0x121c0be816702ca 0x11341da85050a7a 0x19a4216818307d6) (w 0x3ec202819105ea 0x12f4038806d00b6 0x164039806308fa 0x4cc10e850709f2))) (q (q (w 0xa7c00881bb073a 0x1c2c05e400b8826 0x17ac11e808506b6 0x60c17a80f30826) (w 0x16ec00583a702ea 0xf6428585250826 0x141c27084f900b2 0x1b4038816b03aa)) (q (w 0xe74099821d00b6 0x440dd8443053e 0x1b8a005c0d100a6 0x19fc39c82cb02ae) (w 0x1efc06484e509aa 0xe2c0b78059846a 0x59420d81bb053e 0x1c600885ff03f6)))) (q (q (q (w 0x19a4303839700b1 0x7ec2c482f500e2 0x17fc20d8165022a 0x6ec029800b0bd2) (w 0x16c40688011053e 0x2e2e085af0eb2 0x16da029c0f502f9 0x28c2d9405980f2)) (q (w 0x28e1c8876a80e3 0x1db205ec41b0f49 0x106c0d140c987f2 0x661fc801881a7) (w 0xdea079c40306f9 0xe543e240f5882e 0x4ce17282d8822b 0x1f2a0abc4190f7d))) (q (q (w 0x1064067416b8356 0x3f620080fc819f 0x50a030c41b00c1 0x6ac0a84143874e) (w 0x4760d5811c82a3 0x194a0b7c4170e25 0x19407b41758802 0x5e1c8801681ef)) (q (w 0x8aa0bdc38f0edd 0xafc138843506d6 0xc9422682ef07da 0x3d20bec6b507d6) (w 0x6ac0ab40f5871e 0x63e10e87d482af 0x5a0a8c40302a1 0xd43cf40178806))))))) (q (q (q (q (q (w 0x65610e86b88323 0x19e428681190e1d 0x67e20081950e36 0x68e14f850f0329) (w 0x18020d4c46b0b0d 0x1adc2df41bb88d6 0x6fc1fd8158837f 0x19e20acc29f0842)) (q (w 0x70e2f486930802 0x17ac11a83970eb2 0x71c14f81590d6e 0xae20acc0350022) (w 0x34c1ea864501e2 0xce431a84850c26 0x6440db849d0936 0xd40ac81fb012e))) (q (q (w 0x104c008829f038e 0x1c6c08c81a281e3 0x8740cf4119853e 0xe2c0dd8235028e) (w 0x1d64008829f0d62 0x46400f41598d6e 0x1a4c2f58337073a 0x1adc0ac85e70bd2)) (q (w 0x7e209829f0eb2 0x100408c82350cf1 0x1adc2c48187043a 0x1ac41c5829f0eb2) (w 0x7c1a680f10dbe 0x1b3c08c81c282b3 0x8d41c5829f0eb2 0xbd420e84350bd6)))) (q (q (q (w 0x7c0ac85830d8a 0x68c0a3411981e2 0x1d6435b81bb0216 0x220acc1190022) (w 0x105407e8175020e 0x261f083df087a 0x1041b483e50fa5 0xb423f825704ca)) (q (w 0xe7410e86790496 0x13ec28a84e70802 0xb60ca85110a72 0x162c2c4810b0345) (w 0x3f637485be8083 0x3d42bc80e90305 0xcc422a878306aa 0x4414f820d01fa))) (q (q (w 0xa74225810481d3 0x1ba422f8579077e 0x8d42bc40f58826 0xce419d8783005a) (w 0x54c0ad80f50662 0x34c030800901d2 0x184c29f856d0a72 0x143428884f309ce)) (q (w 0xa7c10e81950a2a 0x16f40ea801103f6 0xbd40c284350716 0x4640ac86b70082) (w 0x7a004c75901e2 0x4400481b10f9e 0x82a004c00b0b5e 0x7e04b846b009e))))) (q (q (w 0x184c3228249000d 0x10040ca804b0a1a 0x6cc04b829f043a 0x3ac01880b6805b) (w 0xde1c780368063 0x17a2020c011000e 0x10602086b10eb2 0x1772025c38b000d)) (q (w 0x10400f802d0eb2 0x7e008804b0886 0xde008804b006d 0x44a020c759028d) (w 0x7c0d4838f08d6 0x13e00880070022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139096341798997),(1,3456776133339891872641972057149234950594150404),(2,761165517469425716),(3,761165517469425729),(4,76473745325844716591947796),(5,9334863241596990316629),(6,123157382438964),(7,1212468),(8,139094060081216),(9,484613270905248446009908226648235730829332),(10,135255501365462),(11,32644797613768524266119209),(12,11363739317949035880468),(15,626472922152262452472006778900),(16,1873554624288948232),(18,16980435173),(20,983009019136163678964026695705),(22,418454261865520112834172887060),(24,10330469446041131450385),(27,626472921746145860170961035318),(28,96768365895825),(31,3800484193329906098198),(32,1139547609955598401),(33,16980418665),(36,84628386293598462681448465),(37,1049431627749040193),(39,5132066191569924224085191763337236),(40,869299191419101321),(41,762606125262424593148619890729),(42,1022574140041488761575499587639),(43,1139538263033880752),(44,86321931657300),(47,1842018978516606982),(55,2089303616435029705606669183164436),(56,87421443301430),(58,107598678058758090038738980),(59,138551351484569),(61,99516071190612),(67,1572961),(68,84626873656075871068520467),(70,105565330874422),(72,92367097372725),(74,139099496194153),(79,810733705034899477),(80,107598678058756989453492260),(81,13134545706772720951337),(82,84122773667870),(83,14429905049),(84,118210453495967),(85,1108003168359530648),(94,11437373169657520111635),(97,42039938941833241963695648765989527605),(100,1693419987324559413),(103,108202919607636518030991401),(104,139094731186261),(121,93091014604860055328292869),(123,299616552193145460409961259033),(127,19608222563471558884526942178773352473),(128,92362802372633),(130,123709823844497),(136,107603142224867673034735652),(138,89464975227449398050234376),(141,12147720256),(142,11474338740137988890665),(150,12101532540045590077457),(152,123709823770783),(153,9187514498681872752846),(154,16980418729),(155,37479061866046405432614940),(156,66527366406229),(157,15570837544),(160,10367340416192292880404),(161,1139548711146070247),(163,125359358771265),(164,1783494178157273166),(166,93089354384380423227908116),(167,31133049957871486172020743),(168,10957829906074121445417),(170,12544348983853698424900),(171,11437445230550093045801),(174,2361444477154332344336),(181,3800484172986658979881),(182,99137562587707462394708036),(183,272378244514564324466885181462),(185,127558718488773),(186,257522057164249056065618214932),(187,27204041026120539034501124),(188,102762089250996398223433765),(189,886464203846024866999950450725),(190,139104932864213),(197,426005),(199,3800484193329906098217),(201,136904298537113),(202,1531279404348096532),(205,89464237146016167200342024),(206,123709555400911),(221,126458870415425),(223,2039910),(228,9335065929974743187604),(229,136904230879328),(232,136899399041048),(233,732891939128536614101445804040),(235,16712015972),(238,135252883726495),(243,762608847411554062319732629524),(257,626434234238332273324057862185),(273,136904567324841),(287,1108013067185873103),(288,11400340056725499592724),(297,16980148324),(299,224306412503116),(301,139102919524565),(309,15975272215088604815385),(311,139101979844796),(317,136904298651672),(319,130857454854353),(320,123709823844559),(321,1013428677374435525),(322,136904768659609),(331,127555160875089),(337,3136320334185749331972),(344,15570837673),(346,1531274456545656852),(352,1026939476592181396),(358,1540282755446259734),(361,11363577188362450542617),(362,136904768757913),(365,999917878962077846),(368,16711688361),(380,9187505462337841397784),(385,9187523476736485097496),(417,14295670937),(425,8302025743299115614367),(449,68915449876284992429301785),(469,16711999657),(488,1071986468787191953),(491,12618104435501102194710),(509,16510279703),(569,2810165),(571,218254266122244),(573,213858904293420),(575,224851335888900),(576,107598678076773038304157764),(578,3383607),(579,3547445),(580,124825944559043676800860182),(592,3514649),(593,3547417),(607,3481897),(609,3547433),(611,217707194990636),(616,3542180230654153293840),(619,2531609),(622,2140029502323630850052),(623,963862685744357416),(627,3547447),(637,3481929),(638,3514697),(642,107598382910851808959569961),(643,1032473428561865710277509947433),(651,2454463750953809414853244248834068),(660,299617156655933670535884644372),(664,125356406153333),(665,990909030103941189),(667,3416421),(668,3481957),(671,3383655),(673,16711999704),(680,126034243319966938226401305),(682,16711868629),(684,421967249968927848407219898209318868238340),(685,2031713),(692,767558489734897463723628347399),(693,71952842199210164903807937833893027878),(715,810733700538114069),(717,13872496543862660440089),(759,124825649627337670324174870),(760,16712122597),(777,3383639),(783,10367601645863683375126),(784,6937351642940008279125071646613526),(787,108203214782563847118823494),(789,12654988898856275050516),(792,93998262389909286474366996),(794,3416405),(795,11363739315200122454036),(796,215426352397754669868924583958),(798,16711876823),(799,16711876791),(800,3088693),(801,1013430876867567764),(802,12617964804669589348377),(803,1139548159779184797),(804,3416373),(806,2352969988615760595349256127414292),(810,139100368904340),(811,210474592166826171374978236436),(814,15906668741),(815,123158188204128),(817,14429905046),(818,14429634614),(822,20106926453282933114327372554335232020),(824,12101532525202183102489),(826,93091568025198314727579684),(827,1540284404713799750),(829,93696104730989123407880230),(832,16980123829),(836,136904768676053),(840,1026919676791791668),(843,11400340056725499576328),(845,130869356172006858332340249),(846,105565196656692),(848,2109509262572796317218077564633096),(850,8302025743849005637831),(852,972895731307806868),(853,127008962699462),(854,13909097250749998596104),(855,10957618198956470337544),(856,16712007863),(857,16711950551),(858,136905708282069),(859,2040039),(870,16980418756),(872,16980123700),(873,3481959),(874,1612345298226176038),(877,2064505),(883,9335178529312350109893),(885,2454463750953809414853244248834056),(886,107598678076773038438522948),(889,990910129817288852),(891,1572985),(892,1697914239492603912),(893,2941239),(895,16711868569),(896,12953550993),(897,12953493532),(898,8191282197671789641872),(902,126455112474729),(910,136904298897591),(911,1139540463198052540),(913,1482773),(915,7221379653189542463486212480466964),(916,1531279404817883156),(917,124825059254940277282226198),(918,113945612182512014228504598),(925,1139540462862344349),(927,1139548159443738781),(928,15348236069760230293560),(929,2109620692288900960889202582781972),(930,1121520012542263444),(931,1121518367436087446),(933,136905708183705),(934,16712007895),(935,136904768757975),(936,16980443365),(937,16980484293),(940,16980582629),(941,13872496543862660702264),(943,16711876777),(944,16712122537),(946,16711983287),(947,8458066897759923964227587458506773),(948,1139534415213011140),(952,124825059254943575884357657),(953,1693419988130267192),(957,1130524467044843668),(961,123709958062225),(962,123709823844557),(963,12953452605),(965,139102516584605),(968,299617156656046268773577433113),(970,762606126775057607192803090452),(973,1540287703248216083),(974,16711606441),(976,1540287703248683030),(977,255046176679719306660401192982),(979,1835129),(981,8458527408431780868292013197697044),(984,30829305680793252013326340),(986,1013430876867526809),(990,11437373172956055117849),(993,13909097246901506572296),(996,10330428905398147923988),(998,12618009843414642122777),(999,15100870713),(1003,487303957653347351237809649368680003321860),(1004,972894628037730454),(1005,93091014622876103306788905),(1006,15790957927529259532344),(1008,12101532530699741241369),(1009,1139540463197888669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1882677,get4 s1882677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1882677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x443ac846b05f1 0x13e004801f009e 0x44025838f0605 0x1622030c34d003e) (w 0xb5400380610eb2 0x24025801f009e 0x3440e5401f8022 0x51c0088007071e)) (q (w 0x13e00882ad0446 0xdc1c7802d0b15 0x1e00880070022 0x181c2cf81b300dd) (w 0x191c00385e90b12 0x1ac416a83ab07d6 0x7c111804f085e 0xab400880090096))) (q (q (w 0x15ac28640078b82 0x1bec1bf40098a2a 0xb6244849a803f 0x18e201bc46b0b75) (w 0x25c20d80ff07ca 0x16c0c4800a8097 0x19c2c9400b800e 0x1c8c003404f8afa)) (q (w 0x19e03685b080c3 0x30a037c57d000e 0x104003805b071e 0xeac0dd80110826) (w 0x34008800b00de 0x2c03781930022 0x600085c100c2 0x1e1cf83990b9d)))) (q (q (q (w 0x3ec32485370025 0x3630f80b08017 0x5a404582410301 0xa94045800c8023) (w 0x4e32487aa801b 0x16da020c32f0e75 0x1142030c593065e 0x9b4115406f8286)) (q (w 0x2ae0ee80aa8117 0xb3c0ff82a50f61 0x106c30987710e56 0x100c3ca40c3812e) (w 0x34e113825e81a3 0x944127821b02ed 0x30c00d87cc81d3 0xcdc04b86130e56))) (q (q (w 0x7c403780408037 0x41c33d406f865e 0x2742b440c383fe 0x96c14c825e813b) (w 0xbc4192835b0502 0x141c02d853281d7 0xaa415f40f18016 0xb405840f58642)) (q (w 0xb604b81650216 0xe54085872d0b35 0x5fa07ec1af02ca 0x126c324861307ae) (w 0x39c03280b1093a 0x3fe0b28097035a 0x884118830901d1 0xa4c096824f06a2))))) (q (q (q (q (w 0xb2074c39d0066 0x1882016c06501ce 0x15942ae84e70c26 0xb12083c40d0856) (w 0x3fc2bf41138cba 0x6ac2d740ff8b2a 0x4e009849c8233 0x16bc2de816b0b7d)) (q (w 0x4740ab412d82a6 0x7e42d785bd0b7e 0x1d642d9812d0426 0x4b617985430c7e) (w 0x39c05a84d701a1 0x19da0a1c03500ca 0x192430980d107ce 0xd405b849d0936))) (q (q (w 0x51e03280e7046a 0x181a0acc1010af9 0x156400d415b8d6e 0x1cac3b880f30296) (w 0x127424d8649090a 0x76404b800d0162 0x3fc03280e703c6 0x137c2ca85cf0afe)) (q (w 0x4640b2841b058e 0x5740138476801b 0x30c09e81fd098e 0x19ec08f80bd013a) (w 0x5ac1c8811d002e 0x59420d810b02a2 0x8242c481d101f6 0x66408e859e8037)))) (q (q (q (w 0x59420d810b005a 0x50c2d04027812e 0x25c01386b70c0e 0x4640b2800d0036) (w 0x16f400b85be801b 0x1bc39d83b50b5e 0x3608c800d065e 0x16f42d781470b25)) (q (w 0x5140ae40178afa 0x53408f80e902ce 0x12fc27d852b01a2 0x127424f84a30c92) (w 0xe7401a80b70d42 0x39c0328011066e 0x74410480fb0806 0x6e35b85a08023))) (q (q (w 0x5c00d801102b5 0x2aa008c1590b5e 0x7c422885b307d6 0xb1c0068011065e) (w 0x156c2d88759025a 0x4623585f4801b 0x21a00bc46b0bed 0x50405b400d801a)) (q (w 0x1cfa00dc1df00ca 0xbcc3af4027865e 0x147c22b826a805b 0xe3c11a87cd02de) (w 0x161404b833706ba 0xb84046801108d6 0x156c006802d0f3a 0x5a008c00d026a)))))) (q (q (q (q (q (w 0x3417080110d6e 0x34170869d0ab6 0xf8c00f400d8ab6 0x12c1f386390332) (w 0x11ac34085b48023 0x85c282400d801a 0x5e1f783b5058a 0xfbc1f281110899)) (q (w 0x14dc19280f10fb6 0x5c228401f81f6 0x16c00f81d50e3e 0x5e29b83250016) (w 0x16ea00fc3ef057d 0x121c00b404b801a 0x16f421585650abe 0x104c29887cf012a))) (q (q (w 0x12c2d885af0b82 0x1be37c842a802f 0x164c2be80f70b49 0x17042d883f90262) (w 0xdb41c5837101a6 0xc94075844d087e 0x5c1dc80410b76 0x197c301408d801a)) (q (w 0x1612006c08d001a 0x85c126803501d6 0x10ac2b184fd0d9a 0x17242fb83f9046a) (w 0x1f3c38684690baa 0x5c20985c1004a 0x1b52006c08d001a 0x80408340178216)))) (q (q (q (w 0x32046c09b067a 0x362e086f70d02 0x7c429480650b25 0x1ef40fc821103aa) (w 0x166c2b284e702ca 0x1fc089409d881a 0xfac1f68027089a 0x2c607583250156)) (q (w 0x2c42d983990139 0x15f42de81610b62 0x3434082c701d6 0x170204ec5c10096) (w 0x3409a809d0dee 0x8d404b8010801b 0x18c43de40118216 0x71c07d801a813b))) (q (q (w 0x1b9c07a401b81ca 0x5f402540b1887e 0x3600085b7001a 0x42025c0010b6d) (w 0x1142008c3970836 0x6142d8401f803e 0xe601c8576817b 0xdc2061c2350ce1)) (q (w 0x1e6c3eb40d3842e 0x117416640e5846a 0xe642de40e98bde 0x184c29f80e481e3) (w 0x3ce0e3838281cb 0x8743a183e702e9 0x10aa07bc0fb073a 0xd2c12140ff8d5a))))) (q (q (q (q (w 0x44616e810785be 0x3e607c821f0c99 0x145a089c31f06a9 0x342dc411d811e) (w 0x1a4439385dc823f 0x109c21f83f0825b 0x4c600685b90556 0x722025c04b0b71)) (q (w 0x4d615382e300fe 0x7c4137828104bd 0xb8c3b48135064a 0x48a09ac5b90b6e) (w 0x3ec01a819b028a 0x3434081348247 0x87437641318262 0x743e1859a827b))) (q (q (w 0x71409481270716 0x1b4042840902c2 0x46c2d886650b82 0x4c40c682090886) (w 0x42dc857d0d66 0x42dc411b8262 0x17020a1c1310283 0x51e0a181458d66)) (q (w 0x18d40a6c55f0ee5 0x5461fb8597056a 0xfdc0a8866d0d21 0x15f42de86810b2e) (w 0x1f3c182832b0b5e 0x46c0a380070262 0x1024005874082a3 0x5662bf85890b02)))) (q (q (q (w 0x27c2af800b0b61 0x4c400381510d02 0x1dcc08d87cf028e 0x51c00383f70f9e) (w 0x56e2de811b0262 0x114c15c83b50901 0x157c0ea86350a6e 0x102410e842b0f22)) (q (w 0x1c1fb85c50b9e 0x27c0ac815b02bb 0x1c09883f70f9e 0x46c0a88681028e) (w 0x14dc005812c82b7 0x5742de814d0c6a 0x4c41fb87cf02b2 0x5443408147000e))) (q (q (w 0x56c3f183b50236 0x1c033857c800f 0x1e42003c1310d02 0x7541b6838b01a6) (w 0x10242be83b908a6 0x16c40988007028e 0x128c3e440078d02 0x214204842b0aca)) (q (w 0xd407f406787ee 0x1f3c2d7840901a7 0x1c195809f07ee 0x4c40a3811b0d02) (w 0x4b610285a481ff 0x3fc09680df0b25 0x1f3c2d78067034e 0x27c0a38143084e))))))) (q (q (q (q (q (q (w 0x46c34080070656 0x46c04a857d0262 0x29c2dc4007828e 0x1ed2003c007001a) (w 0x44a033c3290532 0x19c12f40958682 0xbac0ce82eb012a 0x14e0f2805280cf)) (q (w 0x16d204ac07d0c85 0xba43af409f88ca 0x2760b2809c81ff 0x652089c161024d) (w 0x12a08dc0f707c6 0x170a025c17d0d66 0xec42de412788ca 0x55c37d8016825b))) (q (q (w 0x16bc0c98036802f 0x81a00bc1fb002e 0x10840d081a500e2 0x403d40378b66) (w 0x1bfc2dc818900ee 0x16d400b803680e3 0x1c42d886ff0b72 0x10741d38014802f)) (q (w 0x170437f80170b7e 0xdb41dc8126802b 0x16d400a85bd075a 0x170a00ac57d0b82) (w 0x3436d4017801a 0x5637b8014806f 0x59403180730005 0xa4c0b6857c8007)))) (q (q (q (w 0xb6c143824280c7 0x1c6175834701ba 0x83c065805101ad 0x5405f80830182) (w 0x1460b882ad0afa 0x35c06d834b0089 0x114065820e808b 0xbb405f808300a2)) (q (w 0x1c42dd84670b82 0x16940b8837503f2 0x15f405285b9002a 0x83c00a4045855a) (w 0x1be1c9806e80e3 0xa4c037863d0b81 0x8bc12186a50b76 0x32c03880d505b6))) (q (q (w 0xab40418375019a 0x1c62be80c1003a 0x362039c63d0b71 0x1de16d8705050e) (w 0x1dc03dc3470f4d 0x106403880730b82 0x2942d285b9080a 0x1c60b885770afa)) (q (w 0x5403880b90225 0x15423d40718afa 0x87408182a3095a 0x18c09f821f0432) (w 0x13f41bc80190302 0x15742b1806f090e 0xe4c21582930aca 0xbac00e85c10b76))))) (q (q (q (q (w 0x1c405f80bb05da 0x10140b284190aee 0x16e42d7810d021e 0xe200cc57d014a) (w 0xc00c804702be 0x55c33d85af021e 0x106400a857d008a 0x6637f85c08007)) (q (w 0x5201cc57d035e 0x10ac00c404582c2 0x15f402281290716 0x11637f857c8033) (w 0x1702023c3950855 0x642d78047008a 0xe400184850aba 0xe2dc8419080a))) (q (q (w 0xa9c20f81070e8d 0x31406c401985ce 0xb5c121825d050e 0xe403d82da8073) (w 0xb9c15387d90222 0x15f41ba80190b82 0x16e405280030b6e 0x164a001c5a50afa)) (q (w 0x1f6402d801983ce 0x16ea01cc57d017e 0x59401c82f108da 0x121c00685c30afa) (w 0x10641c9842b0aca 0x16c02c80188073 0x11e23180168033 0x49424281570b5d)))) (q (q (q (w 0x83c10a84d503f2 0xb542e181f70032 0x30402385bb0096 0x170417987d9017e) (w 0x15f40b281710072 0xa1200cc2ad002a 0x100c2e085bd075a 0x170201cc57d07f2)) (q (w 0x640d7811905c2 0x5200cc039002a 0x1704023c3b30562 0x16ba02ac1af0232) (w 0xeb41d985bd0f46 0x8d4074405982ca 0x15742738613032e 0x1642e0842b0aca))) (q (q (w 0x15401c81650832 0xe2c0018019010a 0x664085813a80c7 0xe4c215856509ce) (w 0x1702037c419002a 0x154031806f050a 0x59401c8019010a 0x18e200cc0030afa)) (q (w 0x42c14f8165046a 0x15623185ba8073 0x42e1857d05aa 0x1440fc800880c7) (w 0x3e423b8149056e 0xbd4060805b007a 0x42e184190e8a 0x42c14f8165029e)))))) (q (q (q (q (q (w 0x214031838b0132 0x16dc20285af0072 0x8d42be85a50032 0x42e180550006) (w 0x46400180190b6e 0x16dc09c85c1008e 0xe2001c0030032 0x26c02385af0232)) (q (w 0x2402285b88013 0x16414240098006 0x46402285b90136 0x242db802d0afa) (w 0x16e2004c0030afa 0xfe40d78393011a 0x170c03387a68033 0xc00c857d08c2))) (q (q (w 0x170a001c0090b82 0x342db803f0622 0x16ec2f8874b0b7a 0x21405385b904f6) (w 0x16cc2be8421034a 0x2401b85c08013 0xc2d980a70b72 0x63c0eb40038afa)) (q (w 0xe2c2dc80050b5e 0x1c0c18c82d50dfe 0x17042e183430b6e 0xc2d886d10db6) (w 0x170a00cc57d002a 0x54016c6d108c6 0xe00c85bb0006 0x170c00686ff0b71)))) (q (q (q (w 0x119c2e0857d08c6 0x48401985768033 0x1f3c0a981630216 0x7e40c982130b5e) (w 0x1b4c261857308be 0x15f416a838b0a8e 0xc1e08411002a 0x16ec02585c30872)) (q (w 0x4b42d740338032 0xe61c580cf0c4e 0xcfc2dc80a505b5 0xe201ec3310676) (w 0x104411982d50066 0x9d4121803d0782 0x642dd82f506ea 0xe004857d0006))) (q (q (w 0x16e4004c0670db5 0x16ec00185c1006e 0x1102001c57d0032 0x107c09983f104ba) (w 0x1b408d4019854e 0x13c32a85b08067 0xde056805b00da 0x137201cc4730c89)) (q (w 0x4240ed806900ba 0x66c33a80d100a6 0x3ec26184870246 0xf60b280350806) (w 0xfc400c83410881 0x7d200cc41f054e 0x16c405e818900fa 0x11e1938094808b))))) (q (q (q (q (w 0x12e191831d04bd 0x114c1b883290451 0x14617282c2809f 0xb4a029c327057d) (w 0xaca01cc29f0072 0x100431a85370142 0x8c20b80e480b3 0xa9c028405d8056)) (q (w 0x18e01a81d280a3 0xc2034c3230f09 0xa6c02b406f80be 0x1c61e383ce80af) (w 0xaca039c423047d 0xf42035c06b0546 0x11842e0407782c6 0xad203ec5c300f7))) (q (q (w 0x6d4008406b80d6 0x14e17780528023 0x4f2041c3210161 0x704019408d8802) (w 0x2561cb80c28067 0x27204cc41901f9 0xe5c031409b835a 0x16610e805880c7)) (q (w 0x13a01ec1c10079 0xd402e404f8e3e 0x27600086da80bb 0x2dc05a809300bd) (w 0x11fc02f80888127 0x8e049802b0046 0xae0e781cd032d 0x1e8202fc3ad0e9d)))) (q (q (q (w 0x652044c29f0c56 0xc9c1aa4093853e 0x14541f2869a8143 0x1b407d803301ee) (w 0x195c1f281748067 0xc2c18a84d0814b 0x45c08080328163 0xa60708028816b)) (q (w 0x16c2013c77b004d 0x52c09b40b983de 0xae0cc81970056 0xe1a05dc00d0bf5) (w 0x1a5c06840bf8512 0x30e07985b08183 0x3ec07b83e30149 0xafa052c21d073a))) (q (q (w 0x302062c2a705ca 0x2bc0cc40c1806a 0x12ec324848501a2 0x6b40b2819b097a) (w 0x7b42d840af806a 0x3361a185b08197 0x16c2067c40f0239 0x5c403f4047808e)) (q (w 0x3461c185b080ff 0x4d206ac78b0b61 0x1d4c3b440d782e2 0x42e140d98e3e) (w 0x2640c580b28003 0x170204cc2db010a 0x342fe40b3813a 0x376154825e81b7)))))))) (q (q (q (q (q (q (q (w 0x16631a817900b1 0x34a070c4490569 0x85c12940e581be 0x190431b40e9843a) (w 0x139c01540f38192 0x33c294856501be 0x23c0dc80c901e6 0x19c08f402b82ca)) (q (w 0x23e0a2811e80cf 0xe4c2df802501e1 0xe3c0df85c0804b 0x1d3c30440c9804a) (w 0x326012838b0192 0x94064805f0b81 0x32417080da8193 0xe7405d4025804a))) (q (q (w 0x32402180250b5e 0x110c01585a4804b 0xfe420780250412 0xad2015c06d011e) (w 0x852021c30501d2 0x10c2298357079a 0x1b40ea802b068e 0x18d42b2848705a6)) (q (w 0x103c0d7842b0abe 0x15f4047802507f2 0x9603385b70282 0x3640e481f100fd) (w 0x16e407582a705c6 0x963688025001a 0x18a015c38f0119 0x16ba021c0350d5e)))) (q (q (q (w 0x242e04063825e 0x262dc85bb0d66 0x22001c0030b7d 0x16da004c0b3005a) (w 0xa004c009019a 0x24016c6b7015a 0xabc02c85068013 0x80c10e80a50abe)) (q (w 0x16bc1cd80910eb6 0xd041a2825e80b3 0x17c00c822c80cf 0xd4c2d240198d6e) (w 0xb042c9805b01ca 0xa9c1718323008e 0x16f4116822b007a 0x13f43f0828b0aca))) (q (q (w 0x103c1f9842b0ac6 0x642e0839f042e 0x19c04c403d8886 0x1f3c2d782e3044e) (w 0x13440268022808f 0x8a40aa826104ae 0x16fc08a80470b6e 0x9dc117803d0d56)) (q (w 0x18d427e87e1049a 0x157c2b184a30986 0xfcc1cf842b0aca 0xd400c85c1081e) (w 0x1f3c1a682170b5e 0x1adc03d40238886 0xf62d780110b7e 0x1e0c08282890095))))) (q (q (q (q (w 0xf42dc404780ee 0x13612c8070807b 0x1c63a8805f00f9 0x1bac2d980850cc5) (w 0x1f3c1c583f30046 0xc1d785af006a 0x1c41d085bf0816 0x2e203bc05f0b82)) (q (w 0x170c027808301ae 0x15dc2c980e300ee 0xdac16380470142 0x1c41d08003015a) (w 0x89c03382e3055a 0x11e02f85c10dee 0x554058806f04ad 0xa84268404f80d6))) (q (q (w 0x170c01b80310572 0x942d94031809e 0x2a42d24007800e 0x2c40a485b30052) (w 0x16d400385c30046 0x9dc11c806b0062 0x18d427e87e1049a 0x15942af85630946)) (q (w 0x8a41fb875b04c2 0xd420580470b6e 0x16bc3e780030b7e 0x1c41c583af0742) (w 0xd3410b805f0b82 0x110c00c807a8047 0x18f423485c08033 0x642e180070b6a)))) (q (q (q (w 0x66011822d05c6 0xf1c01e83b3079d 0x1ec00c86b70006 0x9c413682590b66) (w 0x642dc800d0b86 0x118438e85c08047 0x16e400685c30046 0x1d942e040238032)) (q (w 0x9601e85b308c2 0xc056803b0256 0xdb41e483cd04fe 0x8ac00385c30032) (w 0x1ea014c29d0046 0x8ac0148031875a 0xa600385c30046 0x6400380250b85))) (q (q (w 0x1c2e180310562 0xa0c05f804a804b 0xc178835b06b2 0x170c01880250afa) (w 0x8c1158029000e 0x642dc8017013e 0x17041d68172802f 0x16e400b85b7013a)) (q (w 0x5e00b822d0032 0x15542e040198f4e 0x8e2dc822d0032 0xc00a83a90561) (w 0x3423685c2804b 0x15f401685c10053 0xc601180170b76 0x108405180ab0089)))))) (q (q (q (q (q (w 0x4427c85b30a6e 0x85c35b85bf012a 0x8c163822d0b7a 0x1702018c031015a) (w 0x342e1803108da 0xc601180170b76 0x8c00b80290b75 0x22c32e804c8047)) (q (w 0xc42d783b30456 0x8e01185c10d6e 0x1d442e1801700a9 0x5e01183ad0046) (w 0x5e00b80190b81 0x31402d80d30b81 0xd400d80610de6 0x34420180ef055a))) (q (q (w 0x16d40e387690b76 0x1b342de8015058e 0xe442088019802e 0x5c36685bd0b5e) (w 0x3c420480188037 0x6c2df86b70b82 0x16bc00b86cd023e 0x16ec37b81448033)) (q (w 0x1b342de80330186 0x542da81c7002e 0x642db80010b72 0x16ea00ac5c30b5e) (w 0x1bdc2e080ff010e 0x562e1811f002a 0x16ec00cc2e10ab5 0x6e2e18015000e)))) (q (q (q (w 0x12841ee87dd0b81 0x1fc05b80c100a2 0x5c201810100ca 0x16bc01a80ad018e) (w 0x16f400685b90da2 0x16ec07380170d9a 0x8e1c5800d800e 0x16cc354805b01e5)) (q (w 0x170408f80a705ce 0x15f4066802d01f6 0x1b342de838b0046 0x97a011c5af002e) (w 0x47c173807301ea 0xe00b857d0006 0xc006c39d0019 0x1b342de802300ae))) (q (q (w 0xa60b185af002e 0xa42c981f10e01 0x4c02440298b6e 0x16c03c857d0202) (w 0x3540208027076a 0xe2c011859300c2 0x16ec00b86cd0b7a 0x15dc2d785b7000e)) (q (w 0xe7400540138052 0x16c15e80b7093a 0x8e19780268017 0x5c366800d0b79) (w 0x2c00f400d8b5e 0x7c406a80230202 0xbc006859300c2 0x1b342de857d01da))))) (q (q (q (q (w 0x16dc00385bb002e 0xb9c15f400b8b5e 0xc196811f054e 0x15dc009800b015a) (w 0x5c2db801b0052 0x162001c0150b86 0xb401285c10812 0x1b342de80ad0012)) (q (w 0x2d43684009802e 0x2c00c85ae8017 0x16f400180090afa 0x1c2dd80170d9a) (w 0x16ba001c5c3002a 0x6d402140078ec2 0x2e23080028013 0xfc01584450ecd))) (q (q (w 0x16bc002835d082e 0x146c36984fb02f6 0x146429b80750112 0xff41c7829f0f42) (w 0x16ba000c21d0002 0x5842d740058766 0x4e1d785ae801b 0xeb400ac00b0b81)) (q (w 0x6e23180028033 0x64005874d0b81 0x4e009836e8033 0x7e005802d0b81) (w 0x8e00f80b50af9 0x54012c3ad06dd 0x8e00b80230b7a 0x87401580e10aa1)))) (q (q (q (w 0x9e29b863500da 0x15f40de813b0b69 0x17040118005003e 0xa5c12840298016) (w 0x18c29c801d0056 0x9c39484f90a22 0x16d4006838f043a 0x1b4001846f0622)) (q (w 0x16fc002801f0afa 0x1d3c2dd401d8d6e 0x642de8029003a 0x2c2e08023000a) (w 0x16dc0028688803b 0x2bc0044023803a 0x18fc2d984190216 0x8c01285bd01f6))) (q (q (w 0xb9402885bf00b6 0x7c2be80170d6e 0x2600a801d0b6e 0xa0406e805300f5) (w 0xc00b832700d2 0x10b40088004803b 0x1c742df83ed0b66 0x15f400b86b70586)) (q (w 0x7403f8015003e 0x7600485b9003e 0x5600e82ef0029 0x5400ec01b0b75) (w 0x16cc3c38038802b 0x16e400682350d62 0x15f400a85b70012 0x1adc2df8005003e))))))) (q (q (q (q (w 0xffc0fd809a801b 0x78400485b900da 0x7c2be80150b6e 0x17401040238006) (w 0x87401382350a1a 0x16f41c7809306ba 0x8c2d984210be2 0x16fc00685b5037a)) (q (w 0x16dc03680030d6e 0x15f400485b9002a 0x2d42de4003803e 0x2c2e08003004a) (w 0x15f400b80150b6e 0xfec0004003803e 0x16cc21085f10b7a 0x16fc00f857d0022))) (q (q (w 0x25c00040098d6e 0x4c35885bd0b66 0x15f400b8009000a 0x635b85bf003e) (w 0xbbc00880050869 0x7c2be801b0b76 0x42db86b70b7e 0x108435a801c800b)) (q (w 0x42db80050b66 0x107c00340018b82 0x162e080010b72 0x1e00080190b71) (w 0x3c05e80cb0101 0x1acc2dd80c30b6a 0xc00f857d0b72 0x170400380050002)))) (w 0x42dc85c10aaa 0x16 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h36 h44 h63 h64 h80 h81 h92 h120 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1882677 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z1572 63),(R u57 Z2954 57),Z4134⟩,⟨(R (R Z507 u66 66) u73 73),(R u101 Z1986 101),Z3328,(R (R Z507 u66 66) u73 73)⟩,⟨Z903,(R u37 Z2287 37),Z3665,Z903⟩,⟨Z1312,Z2619,Z3923,Z1312⟩⟩,⟨⟨Z149,(R u36 Z1728 36),(R u121 Z3029 121),Z149⟩,⟨Z534,(R u57 Z2070 57),Z3437,Z534⟩,⟨Z1014,Z2361,Z3742,Z1014⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R u120 Z2674 120),Z3954,(R (R (R Z1389 u83 83) u89 89) u92 92)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z3155 u93 93) u117 117) u127 127),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R (R Z616 u80 80) u92 92),(R Z2166 u122 122),Z3514,(R (R Z616 u80 80) u92 92)⟩,⟨(R u21 Z1085 21),Z2409,Z3786,(R u21 Z1085 21)⟩,⟨Z1408,(R u63 Z2823 63),(R u81 Z4012 81),Z1408⟩⟩,⟨⟨Z466,Z1905,(R u64 (R u63 Z3265 63) 64),Z466⟩,⟨Z782,Z2221,Z3574,Z782⟩,⟨(R u120 Z1226 120),Z2541,Z3862,(R u120 Z1226 120)⟩,⟨Z1513,(R u57 Z2925 57),Z4047,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1606,(R u63 (R u57 Z3000 57) 63),Z4145⟩,⟨Z515,(R u101 Z1998 101),Z3341,Z515⟩,⟨Z944,Z2333,Z3689,Z944⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R Z2644 u83 83) u113 113),Z3932,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z155,(R (R (R Z1760 u66 66) u97 97) u100 100),Z3052,Z155⟩,⟨Z557,(R u121 Z2096 121),Z3470,Z557⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2369,Z3763,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1395,(R u120 Z2680 120),Z3966,Z1395⟩⟩,⟨⟨Z360,(R u36 Z1828 36),Z3178,Z360⟩,⟨Z681,Z2188,Z3522,Z681⟩,⟨(R u21 Z1133 21),Z2417,Z3813,(R u21 Z1133 21)⟩,⟨Z1412,(R u120 Z2888 120),Z4019,Z1412⟩⟩,⟨⟨Z473,(R u37 Z1913 37),(R u64 (R u63 Z3271 63) 64),Z473⟩,⟨Z791,Z2255,Z3598,Z791⟩,⟨(R u57 Z1245 57),Z2567,Z3868,(R u57 Z1245 57)⟩,⟨Z1523,(R u57 Z2929 57),Z4057,Z1523⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1656 u80 80) u128 128),(R u63 (R u57 Z3010 57) 63),(R u1 Z89 1)⟩,⟨Z519,(R u36 Z2024 36),Z3399,Z519⟩,⟨(R Z957 u17 17),Z2341,Z3712,(R Z957 u17 17)⟩,⟨Z1355,Z2651,Z3940,Z1355⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z1770 36),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u36 Z159 36)⟩,⟨(R Z588 u44 44),Z2135,Z3496,(R Z588 u44 44)⟩,⟨(R u21 Z1044 21),Z2382,Z3773,(R u21 Z1044 21)⟩,⟨Z1399,Z2688,(R u81 Z3984 81),Z1399⟩⟩,⟨⟨Z385,(R (R u36 Z1844 36) u44 44),(R (R Z3207 u122 122) u128 128),Z385⟩,⟨Z746,(R Z2194 u44 44),Z3545,Z746⟩,⟨(R u21 Z1144 21),(R Z2457 u44 44),Z3830,(R u21 Z1144 21)⟩,⟨(R u21 Z1456 21),(R (R u120 Z2909 120) u128 128),Z4027,(R u21 Z1456 21)⟩⟩,⟨⟨Z478,(R u101 Z1937 101),Z3317,Z478⟩,⟨Z801,Z2262,Z3613,Z801⟩,⟨Z1288,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3882,Z1288⟩,⟨Z1542,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z4069,Z1542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u36 Z1723 36),(R u57 Z3014 57),(R u1 Z103 1)⟩,⟨Z528,(R u120 Z2051 120),Z3427,Z528⟩,⟨Z992,Z2348,Z3718,Z992⟩,⟨Z1365,(R u36 Z2661 36),Z3945,Z1365⟩⟩,⟨⟨Z184,(R u36 Z1775 36),(R u63 (R u57 Z3106 57) 63),Z184⟩,⟨Z606,(R Z2141 u44 44),Z3506,Z606⟩,⟨(R u21 Z1077 21),(R u63 Z2394 63),Z3780,(R u21 Z1077 21)⟩,⟨Z1404,(R u120 Z2790 120),(R u81 Z3998 81),Z1404⟩⟩,⟨⟨Z429,(R u101 Z1889 101),(R u64 (R u63 Z3221 63) 64),Z429⟩,⟨(R Z772 u80 80),Z2217,Z3568,(R Z772 u80 80)⟩,⟨Z1193,(R (R Z2486 u80 80) u128 128),Z3840,Z1193⟩,⟨Z1506,(R u57 Z2918 57),Z4040,Z1506⟩⟩,⟨⟨Z498,(R u37 Z1960 37),Z3322,Z498⟩,⟨Z897,(R Z2273 u100 100),Z3653,Z897⟩,⟨Z1305,Z2610,Z3911,Z1305⟩,⟨Z1553,(R u57 Z2950 57),Z4077,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u63 Z1573 63),(R u57 Z2955 57),Z4138⟩,⟨(R (R Z510 u66 66) u73 73),(R u101 Z1995 101),Z3335,(R (R Z510 u66 66) u73 73)⟩,⟨(R Z906 u17 17),(R u101 Z2304 101),Z3666,(R Z906 u17 17)⟩,⟨Z1314,(R Z2641 u113 113),Z3924,Z1314⟩⟩,⟨⟨(R u36 Z150 36),Z1729,(R u121 Z3039 121),(R u36 Z150 36)⟩,⟨Z544,(R u57 Z2074 57),Z3439,Z544⟩,⟨Z1015,Z2366,Z3746,Z1015⟩,⟨(R (R Z1390 u89 89) u92 92),Z2675,Z3959,(R (R Z1390 u89 89) u92 92)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z1814 u67 67) u97 97) u100 100),Z3158,(R (R Z348 u67 67) u69 69)⟩,⟨(R Z643 u5 5),(R Z2167 u122 122),Z3515,(R Z643 u5 5)⟩,⟨Z1102,Z2412,Z3789,Z1102⟩,⟨Z1409,(R (R Z2829 u53 53) u56 56),(R u81 Z4014 81),Z1409⟩⟩,⟨⟨Z469,(R u37 Z1907 37),(R u64 (R u63 Z3267 63) 64),Z469⟩,⟨Z788,Z2250,Z3577,Z788⟩,⟨(R u120 Z1228 120),Z2562,Z3863,(R u120 Z1228 120)⟩,⟨Z1517,(R u57 Z2926 57),Z4048,Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1609,(R u57 Z3001 57),Z4146⟩,⟨Z516,Z2011,Z3351,Z516⟩,⟨Z945,Z2335,Z3696,Z945⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z2647,Z3933,(R (R (R Z1340 u82 82) u92 92) u122 122)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z3076 u44 44),(R u36 Z156 36)⟩,⟨(R (R Z560 u67 67) u73 73),(R u121 Z2102 121),Z3475,(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1038 u82 82) u83 83),Z2371,Z3764,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1396,Z2682,Z3973,Z1396⟩⟩,⟨⟨Z371,(R (R u36 Z1839 36) u44 44),Z3204,Z371⟩,⟨Z703,(R Z2191 u44 44),Z3524,Z703⟩,⟨(R u21 Z1140 21),Z2426,Z3817,(R u21 Z1140 21)⟩,⟨Z1414,(R u120 Z2897 120),Z4024,Z1414⟩⟩,⟨⟨Z474,(R u37 Z1914 37),(R u64 (R u63 Z3274 63) 64),Z474⟩,⟨Z794,Z2256,Z3601,Z794⟩,⟨(R u57 Z1248 57),Z2579,Z3875,(R u57 Z1248 57)⟩,⟨Z1524,(R u121 Z2935 121),Z4058,Z1524⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z1657 u80 80) u92 92) u128 128),(R u63 (R u57 Z3011 57) 63),(R u1 Z90 1)⟩,⟨Z520,(R u36 Z2029 36),Z3408,Z520⟩,⟨(R Z959 u17 17),Z2342,Z3713,(R Z959 u17 17)⟩,⟨Z1362,(R u36 Z2655 36),(R u81 Z3942 81),Z1362⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1771 36),(R (R Z3102 u92 92) u122 122),(R u36 Z160 36)⟩,⟨(R Z589 u44 44),(R Z2138 u44 44),Z3500,(R Z589 u44 44)⟩,⟨(R u21 Z1046 21),Z2383,Z3774,(R u21 Z1046 21)⟩,⟨Z1400,(R u120 Z2691 120),(R u81 Z3986 81),Z1400⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1873 37),(R (R Z3210 u122 122) u128 128),(R u1 Z408 1)⟩,⟨Z749,(R Z2195 u44 44),Z3560,Z749⟩,⟨Z1182,(R Z2483 u80 80),Z3833,Z1182⟩,⟨(R u21 Z1461 21),(R (R u120 Z2911 120) u128 128),Z4034,(R u21 Z1461 21)⟩⟩,⟨⟨Z479,(R u101 Z1941 101),Z3318,Z479⟩,⟨Z803,Z2265,Z3619,Z803⟩,⟨Z1291,(R (R Z2593 u82 82) u122 122),Z3884,Z1291⟩,⟨Z1545,(R u57 Z2947 57),Z4070,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u36 Z1724 36),(R u57 Z3015 57),(R u1 Z104 1)⟩,⟨Z531,(R u120 Z2053 120),Z3432,Z531⟩,⟨Z995,Z2353,Z3721,Z995⟩,⟨Z1366,Z2662,Z3946,Z1366⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1782,(R u63 (R u57 Z3117 57) 63),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R Z612 u80 80) u92 92),(R Z2143 u44 44),Z3508,(R (R Z612 u80 80) u92 92)⟩,⟨(R u21 Z1078 21),(R u63 Z2399 63),Z3782,(R u21 Z1078 21)⟩,⟨Z1405,(R u120 Z2793 120),(R u81 Z4000 81),Z1405⟩⟩,⟨⟨Z459,(R u101 Z1891 101),(R u63 Z3227 63),Z459⟩,⟨(R Z773 u80 80),Z2218,Z3569,(R Z773 u80 80)⟩,⟨Z1199,(R (R Z2487 u80 80) u128 128),Z3854,Z1199⟩,⟨Z1507,(R u57 Z2921 57),Z4041,Z1507⟩⟩,⟨⟨Z501,(R u37 Z1969 37),Z3323,Z501⟩,⟨Z898,(R u37 Z2278 37),Z3656,Z898⟩,⟨Z1309,Z2615,Z3918,Z1309⟩,⟨(R u63 Z1560 63),(R u57 Z2951 57),Z4125,(R u63 Z1560 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1585,(R u57 Z2956 57),Z4139⟩,⟨Z512,(R u101 Z1996 101),Z3337,Z512⟩,⟨(R Z908 u17 17),Z2329,Z3668,(R Z908 u17 17)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R Z2642 u83 83) u113 113),Z3925,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u36 Z151 36),Z1732,(R u121 Z3040 121),(R u36 Z151 36)⟩,⟨Z545,(R u57 Z2080 57),Z3441,Z545⟩,⟨Z1034,Z2367,Z3749,Z1034⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2677,(R u81 Z3962 81),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R u36 Z1819 36),Z3166,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R Z2168 u122 122),Z3517,(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R u21 Z1130 21),Z2413,Z3791,(R u21 Z1130 21)⟩,⟨Z1410,(R u120 Z2838 120),Z4017,Z1410⟩⟩,⟨⟨Z471,(R u37 Z1908 37),(R u64 (R u63 Z3268 63) 64),Z471⟩,⟨Z789,Z2252,Z3578,Z789⟩,⟨(R u57 Z1239 57),Z2563,Z3864,(R u57 Z1239 57)⟩,⟨Z1518,(R u57 Z2927 57),Z4050,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1627,(R u57 Z3002 57),Z4152⟩,⟨Z517,(R u36 Z2016 36),Z3352,Z517⟩,⟨Z954,Z2336,Z3707,Z954⟩,⟨Z1341,Z2649,Z3937,Z1341⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R Z3099 u122 122) u128 128),(R u36 Z157 36)⟩,⟨Z565,Z2117,Z3488,Z565⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2372,Z3765,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1397,(R u120 Z2684 120),Z3979,Z1397⟩⟩,⟨⟨Z373,(R (R u36 Z1842 36) u44 44),(R (R Z3205 u122 122) u128 128),Z373⟩,⟨Z704,(R Z2192 u44 44),Z3525,Z704⟩,⟨(R u21 Z1141 21),Z2435,Z3823,(R u21 Z1141 21)⟩,⟨(R u21 Z1449 21),(R u120 Z2901 120),Z4025,(R u21 Z1449 21)⟩⟩,⟨⟨Z475,(R u101 Z1932 101),(R u64 Z3276 64),Z475⟩,⟨Z795,Z2259,Z3602,Z795⟩,⟨(R u57 Z1251 57),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3880,(R u57 Z1251 57)⟩,⟨Z1538,(R u121 Z2937 121),Z4063,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u63 (R u57 Z3012 57) 63),(R u1 Z92 1)⟩,⟨Z521,(R Z2035 u56 56),Z3412,Z521⟩,⟨(R Z962 u17 17),Z2346,Z3715,(R Z962 u17 17)⟩,⟨Z1363,Z2656,Z3943,Z1363⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1773 36),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u36 Z161 36)⟩,⟨(R Z590 u44 44),(R Z2139 u44 44),Z3501,(R Z590 u44 44)⟩,⟨(R u21 Z1050 21),Z2387,Z3775,(R u21 Z1050 21)⟩,⟨Z1402,Z2753,(R u81 Z3988 81),Z1402⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1879 37),(R u64 (R u63 Z3219 63) 64),(R u1 Z414 1)⟩,⟨Z766,Z2196,Z3563,Z766⟩,⟨Z1187,(R (R Z2484 u80 80) u128 128),Z3835,Z1187⟩,⟨Z1500,(R u57 Z2914 57),Z4035,Z1500⟩⟩,⟨⟨Z480,Z1958,Z3319,Z480⟩,⟨Z894,Z2268,Z3620,Z894⟩,⟨Z1296,Z2594,Z3885,Z1296⟩,⟨(R (R Z1550 u86 86) u93 93),(R u57 Z2948 57),Z4071,(R (R Z1550 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R u36 Z1726 36),(R u121 Z3027 121),Z141⟩,⟨Z532,(R u120 Z2057 120),Z3433,Z532⟩,⟨Z1011,Z2356,Z3722,Z1011⟩,⟨Z1367,(R u36 Z2663 36),Z3952,Z1367⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1785,(R u63 (R u57 Z3118 57) 63),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z613 u80 80),Z2156,Z3509,(R Z613 u80 80)⟩,⟨(R u21 Z1080 21),(R u63 Z2401 63),Z3783,(R u21 Z1080 21)⟩,⟨Z1406,Z2796,(R u81 Z4002 81),Z1406⟩⟩,⟨⟨Z462,(R u101 Z1895 101),(R u63 Z3231 63),Z462⟩,⟨(R Z775 u80 80),Z2219,Z3570,(R Z775 u80 80)⟩,⟨(R Z1206 u56 56),(R u57 Z2490 57),Z3858,(R Z1206 u56 56)⟩,⟨Z1511,(R u57 Z2922 57),Z4042,Z1511⟩⟩,⟨⟨Z504,(R u37 Z1970 37),Z3325,Z504⟩,⟨Z899,(R u37 Z2284 37),Z3658,Z899⟩,⟨Z1310,Z2616,(R u81 Z3921 81),Z1310⟩,⟨(R u63 Z1566 63),(R u57 Z2952 57),Z4130,(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z1603 u87 87) u93 93) u127 127),Z2999,Z4141⟩,⟨Z513,(R u101 Z1997 101),Z3339,Z513⟩,⟨Z941,Z2330,Z3670,Z941⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2643 u83 83) u113 113),Z3931,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z153,Z1755,(R u121 Z3041 121),Z153⟩,⟨Z548,(R u121 Z2093 121),Z3467,Z548⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2368,Z3756,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R (R Z1393 u83 83) u89 89),(R u120 Z2678 120),Z3964,(R (R Z1393 u83 83) u89 89)⟩⟩,⟨⟨Z353,(R u36 Z1822 36),(R u64 Z3172 64),Z353⟩,⟨Z671,Z2170,Z3521,Z671⟩,⟨(R u21 Z1131 21),Z2415,Z3792,(R u21 Z1131 21)⟩,⟨Z1411,(R (R (R Z2858 u87 87) u117 117) u127 127),Z4018,Z1411⟩⟩,⟨⟨Z472,(R u37 Z1910 37),(R u64 (R u63 Z3270 63) 64),Z472⟩,⟨Z790,Z2253,Z3579,Z790⟩,⟨(R u57 Z1242 57),Z2565,Z3866,(R u57 Z1242 57)⟩,⟨Z1519,(R u57 Z2928 57),Z4056,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1655 u80 80) u92 92) u128 128),(R u57 Z3003 57),(R u1 Z45 1)⟩,⟨Z518,(R u36 Z2022 36),Z3372,Z518⟩,⟨Z956,Z2340,Z3708,Z956⟩,⟨Z1344,(R u36 Z2650 36),Z3938,Z1344⟩⟩,⟨⟨Z158,Z1765,(R (R (R Z3100 u92 92) u122 122) u128 128),Z158⟩,⟨Z566,Z2124,Z3495,Z566⟩,⟨(R (R Z1041 u82 82) u92 92),Z2374,Z3769,(R (R Z1041 u82 82) u92 92)⟩,⟨Z1398,(R u120 Z2686 120),(R u81 Z3982 81),Z1398⟩⟩,⟨⟨Z376,(R (R u36 Z1843 36) u44 44),(R (R Z3206 u122 122) u128 128),Z376⟩,⟨(R Z723 u80 80),(R Z2193 u44 44),Z3531,(R Z723 u80 80)⟩,⟨(R u21 Z1142 21),(R u64 Z2451 64),Z3825,(R u21 Z1142 21)⟩,⟨(R u21 Z1452 21),(R (R u120 Z2906 120) u128 128),Z4026,(R u21 Z1452 21)⟩⟩,⟨⟨Z477,(R u101 Z1936 101),(R u64 Z3280 64),Z477⟩,⟨Z796,Z2261,Z3604,Z796⟩,⟨(R Z1256 u17 17),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3881,(R Z1256 u17 17)⟩,⟨Z1539,(R u121 Z2940 121),Z4068,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1712,(R u57 Z3013 57),(R u1 Z102 1)⟩,⟨Z522,(R u120 Z2045 120),Z3424,Z522⟩,⟨Z989,Z2347,Z3716,Z989⟩,⟨Z1364,(R u36 Z2657 36),Z3944,Z1364⟩⟩,⟨⟨Z162,(R u36 Z1774 36),Z3105,Z162⟩,⟨(R Z591 u44 44),(R Z2140 u44 44),Z3505,(R Z591 u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u63 Z2388 63),Z3776,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1403,(R (R Z2777 u53 53) u56 56),(R u81 Z3996 81),Z1403⟩⟩,⟨⟨(R u1 Z420 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u64 (R u63 Z3220 63) 64),(R u1 Z420 1)⟩,⟨(R Z771 u80 80),Z2213,Z3564,(R Z771 u80 80)⟩,⟨Z1188,(R (R Z2485 u80 80) u128 128),Z3839,Z1188⟩,⟨Z1501,(R u57 Z2917 57),Z4039,Z1501⟩⟩,⟨⟨Z497,(R u37 Z1959 37),Z3321,Z497⟩,⟨Z896,(R Z2271 u100 100),Z3652,Z896⟩,⟨Z1302,Z2607,(R u81 Z3899 81),Z1302⟩,⟨(R (R Z1551 u86 86) u93 93),(R u57 Z2949 57),Z4072,(R (R Z1551 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R u36 Z1727 36),(R u121 Z3028 121),(R u36 Z148 36)⟩,⟨Z533,(R u57 Z2067 57),Z3436,Z533⟩,⟨Z1013,Z2358,Z3724,Z1013⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R u36 Z2667 36),Z3953,(R (R (R Z1388 u83 83) u89 89) u92 92)⟩⟩,⟨⟨(R Z272 u5 5),Z1808,(R u121 Z3137 121),(R Z272 u5 5)⟩,⟨(R (R Z614 u80 80) u92 92),(R Z2164 u122 122),Z3512,(R (R Z614 u80 80) u92 92)⟩,⟨(R u21 Z1081 21),(R u63 Z2402 63),Z3784,(R u21 Z1081 21)⟩,⟨Z1407,Z2806,(R u81 Z4004 81),Z1407⟩⟩,⟨⟨Z463,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 Z3237 63),Z463⟩,⟨Z778,Z2220,Z3572,Z778⟩,⟨Z1225,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3859,Z1225⟩,⟨Z1512,(R u57 Z2923 57),Z4043,Z1512⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u101 Z1985 101),Z3327,(R (R Z506 u66 66) u73 73)⟩,⟨Z901,(R u37 Z2285 37),Z3661,Z901⟩,⟨Z1311,Z2618,Z3922,Z1311⟩,⟨(R u63 Z1571 63),(R u57 Z2953 57),Z4133,(R u63 Z1571 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
