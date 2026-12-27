import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 136354743648356) (lf 125905692565637) (lf 125905692565637)) (lf 15503843527) (lf 15638257893)) (node (node (lf 11342585993) (lf 3375485) (lf 11342585993) (lf 11342585993)) (lf 3288702989) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 2080563219) (lf 10604077086) (lf 2080563219) (lf 2080563219)) (lf 3691405331) (lf 991319) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 12214362166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 123710025097375) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 17047576702) (lf 127005338443943) (lf 127005338443943)) (lf 127557309087940) (lf 1925227)) (node (node (lf 918828892453707908) (lf 9663963152) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 14027448465) (lf 141303419117745)) (node (node (lf 118209782210711) (lf 14228414548) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578646) (lf 68725718605909) (lf 115457101795695841518534718)) (node (node (lf 122606218043535) (lf 14362894422) (lf 122606218043535) (lf 122606218043535)) (lf 96114251522628260181950494) (lf 141302345490641) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 1794243) (lf 110016824881924623630434348)) (node (node (lf 7674566190327676371080) (lf 138548129792016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 50029859676187) (lf 16912769148) (lf 50029859676187) (lf 50029859676187)) (lf 101717040857256) (lf 139103053766813) (lf 141304224686305)) (node (node (lf 6509830173) (lf 17047249022) (lf 6509830173) (lf 6509830173)) (lf 1441185969645944864) (lf 13134568226422340206628) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 14832738501) (lf 69826572574767)) (node (node (lf 3557007381) (lf 131951865233436) (lf 3557007381) (lf 3557007381)) (lf 91882494582086001678942224) (lf 1761367) (lf 8523800663)) (node (node (lf 51131384602653) (lf 138549740404776) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504349) (lf 53332689936415) (lf 3514795)) (node (node (lf 1368227) (lf 131955757547606) (lf 1368227) (lf 1368227)) (lf 11953868503918561476612) (lf 127558852591782) (lf 3178821)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 15772467302) (lf 1368103) (lf 1368103)) (lf 15503777927) (lf 132506789404841)) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (lf 7315234853) (lf 16040714439) (lf 62129722695729)) (node (node (lf 5838725143) (lf 138549069316126) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125476) (lf 991329) (lf 1711436586065559612)) (node (node (lf 34636696870935) (lf 123157516910646) (lf 34636696870935) (lf 34636696870935)) (lf 8523341883) (lf 140202699612319) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (lf 127557309071496) (lf 1007723)) (node (node (lf 113809185431687) (lf 100065222246416) (lf 113809185431687) (lf 113809185431687)) (lf 4228243495) (lf 15101206733) (lf 9445818464107209818288)) (node (node (lf 963870385950048390) (lf 15033720928) (lf 963870385950048390) (lf 963870385950048390)) (lf 105015777091735) (lf 68725987057741) (lf 140754603065566)) (node (node (lf 8191210140627843104918) (lf 15302418532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015642808479) (lf 141302345474209) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3506535) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331913224) (lf 5436448837) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 92369446043676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 6241820755) (lf 2039989)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 139103322218701) (lf 1157564759124345056)) (node (node (lf 794657) (lf 126458065109076) (lf 794657) (lf 794657)) (lf 175926021586976) (lf 1062977070777794724) (lf 3506487))) (node (node (node (lf 1140924423) (lf 3424627) (lf 1140924423) (lf 1140924423)) (lf 1433773) (lf 14832738445) (lf 110621361574202983892762670)) (node (node (lf 5704687637) (lf 10603487262) (lf 5704687637) (lf 5704687637)) (lf 97318390276241) (lf 103367511432038389123694614) (lf 7986667575)) (node (node (lf 103914654638235) (lf 13087703092) (lf 103914654638235) (lf 103914654638235)) (lf 4094074909) (lf 69825364418639) (lf 3293449)) (node (node (lf 29139809902597) (lf 125359358771296) (lf 29139809902597) (lf 29139809902597)) (lf 15369674949) (lf 62129454243941) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 139653412798566) (lf 56628540153895) (lf 56628540153895)) (lf 8486466157489704943750) (lf 16175145189)) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 8781650092566125265038) (lf 13577312605488242360368)) (node (node (lf 30238650327059) (lf 12080021539) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136010772) (lf 6241869907) (lf 2089087)) (node (node (lf 88521357615255) (lf 15772074038) (lf 88521357615255) (lf 88521357615255)) (lf 4228243487) (lf 140202699514015) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 68727060930661)) (node (node (lf 927837191354310790) (lf 117657408552976) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449600047) (lf 123709085556881) (lf 974947)) (node (node (lf 2214780937) (lf 15436374118) (lf 2214780937) (lf 2214780937)) (lf 104465954168982) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 2214846493) (lf 1925315) (lf 2214846493) (lf 2214846493)) (lf 860289795624386718) (lf 9445746397716005126304) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (lf 101716168335497) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 7583703087) (lf 6241820741) (lf 1876181)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665754) (lf 139103053652125) (lf 3227907)) (node (node (lf 123705863938193) (lf 136353669906516) (lf 123705863938193) (lf 123705863938193)) (lf 581699) (lf 108203214755541699262988326) (lf 3277119))) (node (node (node (lf 2751602697) (lf 3375481) (lf 2751602697) (lf 2751602697)) (lf 1433763) (lf 5436465223) (lf 140203907735759)) (node (node (lf 117108525670547) (lf 100066161770526) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 14430027926) (lf 16712016057)) (node (node (lf 121506572230797) (lf 125356405981236) (lf 121506572230797) (lf 121506572230797)) (lf 33538661785629) (lf 105784551419033653416149022) (lf 3293463)) (node (node (lf 55528894275589) (lf 131956428636256) (lf 55528894275589) (lf 55528894275589)) (lf 8412670172895966150788) (lf 62129454243881) (lf 3293511)))) (node (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 16644923512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027382921) (lf 136905372803241)) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 118208171532435) (lf 1597475) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 14967070875) (lf 14093884496544902529086)) (node (node (lf 105014032031895) (lf 139650191573046) (lf 105014032031895) (lf 105014032031895)) (lf 69823216705567) (lf 53332690051153) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 1925325) (lf 68727060930605)) (node (node (lf 82208726765350394861289480) (lf 9664552976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819243183) (lf 16174948497) (lf 1007667)) (node (node (lf 270345) (lf 16107462768) (lf 270345) (lf 270345)) (lf 101717107974313) (lf 123709890978005) (lf 141304358969585)) (node (node (lf 2214846481) (lf 16644595832) (lf 2214846481) (lf 2214846481)) (lf 1144019320927797406) (lf 59930430971941) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (lf 6789194545579406164104) (lf 14027432133) (lf 69826572574823)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (lf 7583703085) (lf 12544200348022960848916) (lf 8121147495)) (node (node (lf 981871590655615122) (lf 11275165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 1826911) (lf 3326211)) (node (node (lf 319523) (lf 125358687682646) (lf 319523) (lf 319523)) (lf 1630403) (lf 128108608413863) (lf 3473729))) (node (node (node (lf 11342520455) (lf 3473785) (lf 11342520455) (lf 11342520455)) (lf 1053944579064430754) (lf 7449731143) (lf 140203773255855)) (node (node (lf 810733704834072708) (lf 117658348077086) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691421747) (lf 8120885333) (lf 8389615675)) (node (node (lf 121506572181645) (lf 131953475846196) (lf 121506572181645) (lf 121506572181645)) (lf 95509714816837451367415836) (lf 123710025162959) (lf 3490073)) (node (node (lf 95119098552453) (lf 126459138850916) (lf 95119098552453) (lf 95119098552453)) (lf 56630151012359) (lf 66527500738601) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13893165191) (lf 128108608659625)) (node (node (lf 756683911430455428) (lf 3391869) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315267629) (lf 14966989007) (lf 1974385)) (node (node (lf 3691175955) (lf 15771877406) (lf 3691175955) (lf 3691175955)) (lf 92484965266054652776169490) (lf 8120967253) (lf 68726792364093)) (node (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1564735) (lf 140202833862815) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 136355548954736) (lf 100616656707719) (lf 100616656707719)) (lf 114362498449544) (lf 893035)) (node (node (lf 43432789811215) (lf 10939924496) (lf 43432789811215) (lf 43432789811215)) (lf 4228259887) (lf 132506252353743) (lf 9445818464107210014928)) (node (node (lf 118209782145159) (lf 14362001443) (lf 118209782145159) (lf 118209782145159)) (lf 11437512780695877238806) (lf 68725718605853) (lf 141304358887647)) (node (node (lf 122608365592719) (lf 15033172035) (lf 122608365592719) (lf 122608365592719)) (lf 105015911309471) (lf 141302345490593) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 1925339) (lf 139104396091621)) (node (node (lf 7674638247921714299016) (lf 139647641436176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 6107586579) (lf 2072825)) (node (node (lf 10404368998033204142098) (lf 17046683683) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858475188) (lf 123709890928845) (lf 141303956250849)) (node (node (lf 2214830097) (lf 117661971955796) (lf 2214830097) (lf 2214830097)) (lf 175926021685296) (lf 13134550210374361710628) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034107016) (lf 15906480325) (lf 69826438291535)) (node (node (lf 5704491029) (lf 136349911810076) (lf 5704491029) (lf 5704491029)) (lf 97318524493969) (lf 6376054867) (lf 8523800631)) (node (node (lf 85837127663781805736280084) (lf 139649252048936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 69825498701855) (lf 3547567)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 14295867589) (lf 1071984270166769830) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 131956831289446) (lf 30239724216359) (lf 30239724216359)) (lf 127008023109831) (lf 16712016103)) (node (node (lf 9887797121270329483268) (lf 3506557) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 13893165199) (lf 13577312605488510992464)) (node (node (lf 3691175943) (lf 139648580960286) (lf 3691175943) (lf 3691175943)) (lf 1387141674136125460) (lf 1549304248956272724) (lf 14020088513050138345532)) (node (node (lf 86441664369572614550798358) (lf 125356540198966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228309039) (lf 140202699579599) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298439) (lf 139654620758136) (lf 127005875298439) (lf 127005875298439)) (lf 647245) (lf 1941739)) (node (node (lf 96217938927759) (lf 9664225296) (lf 96217938927759) (lf 96217938927759)) (lf 3154436111) (lf 16174948557) (lf 9445818464106941382832)) (node (node (lf 963870386419851398) (lf 15301640227) (lf 963870386419851398) (lf 963870386419851398)) (lf 101717107859607) (lf 68725987057693) (lf 140754603065534)) (node (node (lf 8191210140627843104910) (lf 15435874371) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200551833775) (lf 1153045214564942032) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3539303) (lf 4764803079) (lf 4764803079)) (lf 101716705222823) (lf 6241787981) (lf 132507057627309)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 5704933445) (lf 2072805)) (node (node (lf 102815008792731) (lf 11274838056) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 123709890863261) (lf 1157563659344281824)) (node (node (lf 88521357631633) (lf 14227955796) (lf 88521357631633) (lf 88521357631633)) (lf 175925887369248) (lf 1892455) (lf 3522871))) (node (node (node (lf 2751537159) (lf 3506547) (lf 2751537159) (lf 2751537159)) (lf 1417379) (lf 15906480269) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 122609976533143) (lf 2039929)) (node (node (lf 121506840682651) (lf 116560312827956) (lf 121506840682651) (lf 121506840682651)) (lf 8389107765) (lf 52232641437727) (lf 3293453)) (node (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (lf 14295801989) (lf 66527500755045) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 56627600613383) (lf 16107044971) (lf 56627600613383) (lf 56627600613383)) (lf 14027382981) (lf 132506789388457)) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (lf 12685025453) (lf 1712209) (lf 13577312604388730732592)) (node (node (lf 47832447049751) (lf 12080930868) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447589) (lf 6241869851) (lf 69827243532351)) (node (node (lf 105014166282395) (lf 131953610063926) (lf 105014166282395) (lf 105014166282395)) (lf 8523341871) (lf 9371954918371161129118) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 1695949) (lf 62129722662989)) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (lf 7449468943) (lf 132505178579089) (lf 974899)) (node (node (lf 270359) (lf 1335403) (lf 270359) (lf 270359)) (lf 101167352037526) (lf 68725718491165) (lf 141304359002361)) (node (node (lf 2214846493) (lf 16107044931) (lf 2214846493) (lf 2214846493)) (lf 1144019321196298414) (lf 1153045214564843680) (lf 3227955))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (lf 128105521160359) (lf 5167947789) (lf 9298240007368015970476)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 62125695688721) (lf 6241820693) (lf 1876149)) (node (node (lf 102815008776339) (lf 123156577386536) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 9298167940976811344028) (lf 3252619)) (node (node (lf 88521290514576) (lf 138552693194836) (lf 88521290514576) (lf 88521290514576)) (lf 680003) (lf 108203214782563847118569510) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532079) (lf 6376005711) (lf 140203907735727)) (node (node (lf 99516339626117) (lf 10603749406) (lf 99516339626117) (lf 99516339626117)) (lf 1080961229026328744) (lf 122060220711062) (lf 140754200363192)) (node (node (lf 121506840682645) (lf 126455917625396) (lf 121506840682645) (lf 121506840682645)) (lf 68723570810925) (lf 123710025195735) (lf 3375385)) (node (node (lf 88253503491431971867082756) (lf 136354475212896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630279) (lf 66527500754985) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 16912449643) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15637995657) (lf 16175145129)) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 12396644407632502292496) (lf 141303419347177)) (node (node (lf 118209782145171) (lf 1335363) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 122060556427418) (lf 14093884496544902398014)) (node (node (lf 122606218076311) (lf 14227767363) (lf 122606218076311) (lf 122606218076311)) (lf 69823216672815) (lf 6510321697) (lf 3424553))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (lf 57727649128487) (lf 1695939) (lf 68726792429645)) (node (node (lf 114908697043081) (lf 15771762704) (lf 114908697043081) (lf 114908697043081)) (lf 11879702671) (lf 132506252353681) (lf 811091)) (node (node (lf 1261025489326342152) (lf 16643981347) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614297269) (lf 139103322218715) (lf 141304358969569)) (node (node (lf 6509830175) (lf 16912449603) (lf 6509830175) (lf 6509830175)) (lf 4228358193) (lf 57731139018789) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3408241) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123428) (lf 14832771277) (lf 62129856897103)) (node (node (lf 3556941843) (lf 126454307012636) (lf 3556941843) (lf 3556941843)) (lf 3288670225) (lf 14832803989) (lf 8121147479)) (node (node (lf 981886983952621714) (lf 15771959336) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 69825498701915) (lf 3350935)) (node (node (lf 417827) (lf 126458199326806) (lf 417827) (lf 417827)) (lf 1613893) (lf 131407143297191) (lf 3506497))) (node (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 5302181903) (lf 9372026984762366017742)) (node (node (lf 954862087519248530) (lf 123155906297886) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 712789) (lf 8523833435)) (node (node (lf 121508719730829) (lf 136351522422836) (lf 121508719730829) (lf 121508719730829)) (lf 103916399665309) (lf 140202833862871) (lf 3522841)) (node (node (lf 99517145063557) (lf 15301697636) (lf 99517145063557) (lf 99517145063557)) (lf 56630687883271) (lf 66528037642281) (lf 3260747))))) (node (node (node (node (node (lf 286739) (lf 3227987) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 139653278580836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15503909063) (lf 136905372803303)) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (lf 4094009381) (lf 16040730831) (lf 62129856946281)) (node (node (lf 2080563207) (lf 131951999451166) (lf 2080563207) (lf 2080563207)) (lf 1482805) (lf 794709) (lf 1711436586065690716)) (node (node (lf 8117414157133615890572) (lf 116560447045686) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228341815) (lf 140202699612375) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3293535) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 138554572243056) (lf 127005875314855) (lf 127005875314855)) (lf 127556637982856) (lf 909419)) (node (node (lf 9961593105863934074886) (lf 92368640737296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719375) (lf 123709085573265) (lf 9445818464107210014896)) (node (node (lf 819742003734659206) (lf 14362632278) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437512784544503480342) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 7010483411371519295630) (lf 15033983072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200551866551) (lf 141302345474257) (lf 3244331))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 132507057823949)) (node (node (lf 7674638256168252850316) (lf 86871887822876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 102157552558725185994768402) (lf 2040037)) (node (node (lf 10404369013426366930962) (lf 17046986878) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136351858475176) (lf 139103322218709) (lf 1157564759124410608)) (node (node (lf 6509830173) (lf 123159530176596) (lf 6509830173) (lf 6509830173)) (lf 175926021685280) (lf 13134568224772871192612) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 13758931085) (lf 69826438291503)) (node (node (lf 3556941829) (lf 138548935098396) (lf 3556941829) (lf 3556941829)) (lf 132503030849705) (lf 6376054807) (lf 7986798679)) (node (node (lf 85837127663781805736230924) (lf 100067638165556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860061) (lf 69825364451415) (lf 3383707)) (node (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (lf 15369609413) (lf 130857387475110) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 136354877866086) (lf 56628003282983) (lf 56628003282983)) (lf 118211393151111) (lf 136904835915945)) (node (node (lf 9887797121271134789636) (lf 3539325) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234829) (lf 16040845519) (lf 13577312605488510992432)) (node (node (lf 5838659591) (lf 11274616867) (lf 5838659591) (lf 5838659591)) (lf 1387137825643986964) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 86441664369572614550798350) (lf 126456051843126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4228309023) (lf 122609976598687) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 139654889193596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 745549) (lf 1958123)) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (lf 7449468967) (lf 14027432081) (lf 9445818463007429755056)) (node (node (lf 2214780949) (lf 15302156388) (lf 2214780949) (lf 2214780949)) (lf 105015642742935) (lf 68725718556749) (lf 140754602934462)) (node (node (lf 8191210140627843072142) (lf 15436636262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200551833759) (lf 1013431976714698912) (lf 3522861))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (lf 97318121824393) (lf 7315529805) (lf 139104127590605)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (lf 3288719401) (lf 51132995625029) (lf 2072789)) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (lf 4094124083) (lf 139103322218653) (lf 3162371)) (node (node (lf 123705863954589) (lf 15772319828) (lf 123705863954589) (lf 123705863954589)) (lf 1597507) (lf 108203214782563847118798918) (lf 3359035))) (node (node (node (lf 1140924421) (lf 3539315) (lf 1140924421) (lf 1140924421)) (lf 1532077) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 46732801122309) (lf 92369580261406) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833297) (lf 14899929286) (lf 206716307161192)) (node (node (lf 86322065875085) (lf 117659824472116) (lf 86322065875085) (lf 86322065875085)) (lf 8389107757) (lf 69825364418591) (lf 3293455)) (node (node (lf 55528088969221) (lf 15033262176) (lf 55528088969221) (lf 55528088969221)) (lf 15369543813) (lf 57731273498665) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 16108052592) (lf 56628540203047) (lf 56628540203047)) (lf 13356277897) (lf 15638241449)) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 62128917192783) (lf 141303419363561)) (node (node (lf 84023517546408279781031942) (lf 12214255651) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12685090997) (lf 14967087323) (lf 69826438225983)) (node (node (lf 105014166282391) (lf 136351656640566) (lf 105014166282391) (lf 105014166282391)) (lf 8523341855) (lf 9371950412022486253726) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1679555) (lf 62129722662957)) (node (node (lf 44533509398543) (lf 125353990062096) (lf 44533509398543) (lf 44533509398543)) (lf 91277957943850287122137102) (lf 16175079633) (lf 1007715)) (node (node (lf 270357) (lf 1925283) (lf 270357) (lf 270357)) (lf 855785096552431766) (lf 105180088500219139439820828) (lf 141304359002353)) (node (node (lf 2214846481) (lf 16107724912) (lf 2214846481) (lf 2214846481)) (lf 1144019321196298398) (lf 1153045214430625952) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 101716705222793) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 5704818709) (lf 1745077)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 12685107355) (lf 9298154428528259072156) (lf 3293443)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (lf 811075) (lf 108203214782563297027211302) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 7449747535) (lf 140203773452495)) (node (node (lf 117108525670533) (lf 13087522846) (lf 117108525670533) (lf 117108525670533)) (lf 8855234388183685070992) (lf 122060220711062) (lf 8523849851)) (node (node (lf 103914654638221) (lf 12080472116) (lf 103914654638221) (lf 103914654638221)) (lf 68723570810909) (lf 140202833862875) (lf 3408153)) (node (node (lf 88255274378863047984037892) (lf 138553498501216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56630687948871) (lf 66528037642341) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3244381) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 16913358972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15638077637) (lf 16712016041)) (node (node (lf 112711552966797) (lf 85771570872336) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 15101206735) (lf 141303419314353)) (node (node (lf 100615985488007) (lf 1597603) (lf 100615985488007) (lf 100615985488007)) (lf 11437260579116744491030) (lf 1810525) (lf 14093884496544365527102)) (node (node (lf 105014032031887) (lf 14228676692) (lf 105014032031887) (lf 105014032031887)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 1794255) (lf 68726792429613)) (node (node (lf 97317584773257) (lf 131951059927056) (lf 97317584773257) (lf 97317584773257)) (lf 16040468655) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 1269787) (lf 16644333688) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 123709890977949) (lf 141304358904033)) (node (node (lf 2214830097) (lf 16913031292) (lf 2214830097) (lf 2214830097)) (lf 4228358177) (lf 59930162274341) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (lf 8560081976655523119240) (lf 15906513101) (lf 62129856897071)) (node (node (lf 5704425491) (lf 10469859356) (lf 5704425491) (lf 5704425491)) (lf 7583703081) (lf 14295802005) (lf 8121147447)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 69825498701911) (lf 3416479)) (node (node (lf 811043) (lf 14362173526) (lf 811043) (lf 811043)) (lf 55531042086981) (lf 130857454854342) (lf 3522881))) (node (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (lf 3288703013) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 954862087519248516) (lf 125354929586206) (lf 954862087519248516) (lf 954862087519248516)) (lf 3557187603) (lf 8120967255) (lf 8523833403)) (node (node (lf 6936696433977169445004) (lf 138550545711156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 123710025162911) (lf 3244315)) (node (node (lf 125905424130181) (lf 15772450916) (lf 125905424130181) (lf 125905424130181)) (lf 12027664488512300269574) (lf 132506789404901) (lf 3293515))))) (node (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 15435915366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430036103) (lf 16175145191)) (node (node (lf 15944059559941) (lf 3441021) (lf 15944059559941) (lf 15944059559941)) (lf 3020201997) (lf 14966972615) (lf 62129856946225)) (node (node (lf 3691241495) (lf 136350046027806) (lf 3691241495) (lf 3691241495)) (lf 33538661720085) (lf 991317) (lf 1711436586065690684)) (node (node (lf 1302559) (lf 117659958689846) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 122610245099679) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 139654083887216) (lf 127004935774343) (lf 127004935774343)) (lf 127557309087880) (lf 876643)) (node (node (lf 87420906365063) (lf 98965710602256) (lf 87420906365063) (lf 87420906365063)) (lf 7449485359) (lf 132505178595473) (lf 8892402629997261095088)) (node (node (lf 963857191810515078) (lf 15033172003) (lf 963857191810515078) (lf 963857191810515078)) (lf 105015777091751) (lf 53332555767837) (lf 141304358756543)) (node (node (lf 8191075032088930599054) (lf 15301640259) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200551866527) (lf 123709890896033) (lf 3260715))) (node (node (node (lf 1543577607) (lf 3457383) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 1679437) (lf 132507057823917)) (node (node (lf 7674638256168252850312) (lf 10940022812) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 1744981) (lf 2040021)) (node (node (lf 10404369013426501148690) (lf 98967321215016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136351858458792) (lf 123709890928797) (lf 1157564759124410592)) (node (node (lf 270353) (lf 125358553464916) (lf 270353) (lf 270353)) (lf 1441185969645944864) (lf 13134568226422339960868) (lf 3473719))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 5704425477) (lf 139648446742556) (lf 5704425477) (lf 5704425477)) (lf 132503030849681) (lf 52232641372183) (lf 7986798647)) (node (node (lf 88521223397525) (lf 12080144436) (lf 88521223397525) (lf 88521223397525)) (lf 4094074925) (lf 69825364451359) (lf 3227913)) (node (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (lf 13758931077) (lf 1908841) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 30239321546759) (lf 138553901154406) (lf 30239321546759) (lf 30239321546759)) (lf 127008023044231) (lf 15638257833)) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307602444) (lf 16040714383) (lf 13577312605488510795824)) (node (node (lf 5838921751) (lf 11275624488) (lf 5838921751) (lf 5838921751)) (lf 11363464594523139899412) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 86441664369572614550765582) (lf 12214689846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8523341879) (lf 140202699579551) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (lf 8486322024707362447522) (lf 745551) (lf 1941613)) (node (node (lf 113811198713999) (lf 116557896908816) (lf 113811198713999) (lf 113811198713999)) (lf 4228243471) (lf 132506252353741) (lf 1007735)) (node (node (lf 188437) (lf 15435874339) (lf 188437) (lf 188437)) (lf 104465954168998) (lf 51132995575837) (lf 1153061708313116862)) (node (node (lf 1318945) (lf 1925187) (lf 1318945) (lf 1318945)) (lf 140200551768223) (lf 1153045214564941984) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (lf 128104984289447) (lf 6241755205) (lf 9298240007368016167084)) (node (node (lf 1812127763) (lf 10469531676) (lf 1812127763) (lf 1812127763)) (lf 3288719377) (lf 51132995624981) (lf 2072757)) (node (node (lf 102814874558611) (lf 116559507521576) (lf 102814874558611) (lf 102814874558611)) (lf 4228341787) (lf 121510330736797) (lf 3187075)) (node (node (lf 123705863954577) (lf 131955623329876) (lf 123705863954577) (lf 123705863954577)) (lf 565315) (lf 108203214782563847118798886) (lf 3277117))) (node (node (node (lf 2751537157) (lf 3252619) (lf 2751537157) (lf 2751537157)) (lf 1925293) (lf 1695823) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 98966650126366) (lf 99516339626131) (lf 99516339626131)) (lf 132503030800529) (lf 14899929238) (lf 17249018041)) (node (node (lf 103914386186381) (lf 123157382692916) (lf 103914386186381) (lf 103914386186381)) (lf 8389107741) (lf 69825364353055) (lf 3522833)) (node (node (lf 55528894341157) (lf 15772418144) (lf 55528894341157) (lf 55528894341157)) (lf 117111747289221) (lf 66528037642343) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 56628540137479) (lf 16643981419) (lf 56628540137479) (lf 56628540137479)) (lf 15638077639) (lf 16712081641)) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 62127843434513) (lf 141303419363537)) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 14832853147) (lf 14093884496544902529118)) (node (node (lf 87421577519247) (lf 138550679928886) (lf 87421577519247) (lf 87421577519247)) (lf 69823216705591) (lf 1843297) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 1794253) (lf 68727060930637)) (node (node (lf 26939175837705) (lf 126453501706256) (lf 26939175837705) (lf 26939175837705)) (lf 11879702695) (lf 15101206673) (lf 1007699)) (node (node (lf 172041) (lf 16107044899) (lf 172041) (lf 172041)) (lf 104465886920854) (lf 105181121531399715726917660) (lf 141304359002337)) (node (node (lf 270367) (lf 16643981379) (lf 270367) (lf 270367)) (lf 1144019321196232862) (lf 6913040483) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 128105521225897) (lf 7315496973) (lf 1957999)) (node (node (lf 84672462880915) (lf 123155772080156) (lf 84672462880915) (lf 84672462880915)) (lf 3288702993) (lf 51132995510293) (lf 8523817079)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325083) (lf 9298167940976408625308) (lf 3318163)) (node (node (lf 303139) (lf 123159664394326) (lf 303139) (lf 303139)) (lf 1614019) (lf 131407277777095) (lf 3440961))) (node (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (lf 1925307) (lf 6375989319) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 116558836432926) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026328720) (lf 6510272597) (lf 8389615707)) (node (node (lf 103914386137229) (lf 15772057652) (lf 103914386137229) (lf 103914386137229)) (lf 68723570745373) (lf 123710025195679) (lf 3424537)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 47834057990151) (lf 62129454227497) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 17046683755) (lf 100617059377319) (lf 100617059377319)) (lf 14027366537) (lf 9150666052579048063144)) (node (node (lf 918828892453732493) (lf 86871082516496) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433647) (lf 16174948559) (lf 132506789224625)) (node (node (lf 118208171532423) (lf 14227767331) (lf 118208171532423) (lf 118208171532423)) (lf 11437512784544503578662) (lf 68725987057755) (lf 14093884494345342271550)) (node (node (lf 105014031999119) (lf 14362001475) (lf 105014031999119) (lf 105014031999119)) (lf 69823216607263) (lf 141302345490653) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3539301) (lf 13221666949) (lf 13221666949)) (lf 57727649128485) (lf 1925327) (lf 110016382146554406048989228)) (node (node (lf 6493974569610265067656) (lf 136349106503696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 6107603027) (lf 679987)) (node (node (lf 32437673631771) (lf 16912449571) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 121510733455517) (lf 141304224751841)) (node (node (lf 270365) (lf 17046683715) (lf 270365) (lf 270365)) (lf 4228259873) (lf 13134568226422340206660) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (lf 8560118005452542083208) (lf 14027432077) (lf 69826572574799)) (node (node (lf 46732801122323) (lf 15771861020) (lf 46732801122323) (lf 46732801122323)) (lf 7583703057) (lf 120960574849172) (lf 8523800679)) (node (node (lf 51131384569883) (lf 136350717116456) (lf 51131384569883) (lf 51131384569883)) (lf 8389107771) (lf 69825498701903) (lf 3449251)) (node (node (lf 1351843) (lf 15772336214) (lf 1351843) (lf 1351843)) (lf 55531042021381) (lf 130857454854310) (lf 3547567))) (node (node (node (lf 11342520453) (lf 3219847) (lf 11342520453) (lf 11342520453)) (lf 4094042157) (lf 7449731087) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 126454441230366) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 794711) (lf 8255135803)) (node (node (lf 8117414157133615939732) (lf 139650057355316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103915996946589) (lf 140202833862863) (lf 3293467)) (node (node (lf 99517413499013) (lf 131956697071716) (lf 99517413499013) (lf 99517413499013)) (lf 14430101703) (lf 136904835916005) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28be0d9838d0789 0x28c64e184fd1389 0x28c428184f913ad 0x7fc1bf83168a07) (w 0x7ec18b4a3181e6 0x1bd438d4a3381e6 0x28de371839d146b 0x16040d680610921)) (q (w 0x9cc15c82bd02b6 0x20de44288369473 0x3a41854a3b90b6 0x13b251fc2f9147b) (w 0x22444074a418b16 0x291644887c09487 0x22144414a478ee6 0x119423081829493))) (q (q (w 0x293632c87189497 0x59e0b380d302ad 0x293e38d86b90641 0x1d7c3b088950f92) (w 0x11123afc813102a 0xc82409c57f0aea 0x294e0898a5185f2 0x220452ac891111d)) (q (w 0x2966384871b14af 0x296e37a86e10ada 0x29760a480ef02f9 0x297e2bc83ff09e5) (w 0x29860df80e30275 0x1c14531ca4910b5 0x3841854a658d16 0x1afc534c36914cf)))) (q (q (q (w 0xafc193823294d7 0x29be361897c94db 0x273c4e98643138d 0x1b243678a2894e3) (w 0x29d62db85cc94e7 0x29de447889110e1 0x1e063dc88770f01 0x1fda53cc8850fa9)) (q (w 0x21943604a7b90fe 0x21dc3dc48658eca 0x29f62f786908f73 0x1caa53fca450f69) (w 0x18743794a818cd6 0x2a161d683309507 0x1782403c885100d 0x10142f04a87844a))) (q (q (w 0x20be418882e9513 0x13c2545ca790f6d 0x21dc4044a8d880a 0x2a3e2be84ee9013) (w 0x163c548c40709e5 0x2a561c7871a9527 0x2a4254bc33f1505 0x89c0324a998af6)) (q (w 0x2a7644887d29537 0x220254fc5eb13d1 0x29143e94aa19122 0x2a961e4831f1547) (w 0x2a9e3eb87b90621 0x185c3794aa98782 0xabc155831e9557 0xabe1f184de8557))))) (q (q (q (q (w 0xc32556c7c1063d 0x224442c4aaf85f2 0x29ba559c8411563 0x190c3874a6f8d92) (w 0x1d5e3ab8770956b 0x27423b0c7610f05 0x1e0e36187718d9a 0x2ade38786cd14e1)) (q (w 0x2ae636786cd12d5 0x10c43d488270ff9 0x88c1994abb84ce 0x2afe203801c957b) (w 0x1eaa560c1f7062d 0x21ca3d5c2670eb6 0x170a561c7b7110a 0x1b845154ac58d7a))) (q (q (w 0x2b261c183c8958f 0x2b2e2128459084d 0x72566c8850f6d 0x17524dcc93d1372) (w 0x192438745d58dbe 0x1ef2568c551159f 0x13c2569c80b1062 0x3c426f4ad5880e)) (q (w 0x9e256bc3e30a9e 0x2a744474ad9874a 0xf2a56ec3c915b7 0x20c44054adf9516) (w 0x2afe1ec8abe9017 0x1f5c570c87710e9 0xf24572c6ed15c7 0x2ba6448884095cf)))) (q (q (q (w 0x1a8a575c6fb0e35 0x15242d54aed8c86 0x1ea63d4826695df 0x1c64447cab1111d) (w 0x183c11382609563 0x1184200844495e3 0x2bce3078429084e 0x1a8a57ac4890d01)) (q (w 0x11842224af788c6 0x16cc2da84870a2a 0x5460a8851a95f3 0x2bee36f8adb1499) (w 0x1edc190875d0f85 0x1b7455782f915fb 0x23ac47a801c95ff 0x2c06295816491eb))) (q (q (w 0x2c0e0f08333122d 0x221a582caa30789 0x2c1e18587b98f72 0x1c22584c877110d) (w 0x2c361888b0b8f72 0x7ac16e8adf0621 0x2c4636389c2961f 0xaba589c505080a)) (q (w 0x2a2c1854b158a9e 0xb2c0d783ca962f 0xf142cd87089633 0x1f0444887d31102) (w 0x1bd41c786e3063e 0x2c6e1c7831e8b37 0x220a58ec7d30789 0x2c7e1e28a7994f2)))))) (q (q (q (q (q (w 0x2c863db88850f31 0xb742fb83090486 0x21dc3eb4b2383d6 0x1d8c40b4b258f36) (w 0x166a593c7cb09d2 0x13fc589459b86d6 0x2ca611a83409627 0x2cae2188a7b10a5)) (q (w 0xe541e44b2d8cce 0x21dc3e24b2f8376 0x1c6c18f87c5912a 0x2cce43787509663) (w 0x1e6a59ac0090f4a 0x2ccc3fc479b90ee 0x1c22599c4310012 0xc2259bc75d1106))) (q (q (w 0x21bc3fc4b3985f2 0x2cf635a85c09677 0x2a923b2c7651559 0x146a552c6e3071e) (w 0x2c6a2a0c14d0a82 0xe3c1e44aad8dc6 0x2d0635e831e967f 0x1b8c5a1c2f9063d)) (q (w 0xdf41c08278968b 0x2d1e0f585c28703 0x6b40d383570765 0x1d663ad87589693) (w 0x10a23adc8311029 0x7ac121481580fa 0x1c125a6c5f71697 0xe3c5a24b4f8dea)))) (q (q (q (w 0x2d464408708968b 0x264a5a9c36b147d 0x27825aac98b0c62 0x2c7c3844b578c62) (w 0x2d6e54583c496b3 0xa5c3514b5d8616 0x1ba45294b5f8d56 0x1a8c5af865494a7)) (q (w 0xadc125822c96c3 0x2d9653c870696c7 0x1c1a5b3c36b0796 0x2dae1b58b698c72) (w 0x60a5b6c6870e0d 0x1d8c3bd4b6f81b2 0x2dc605880c68ef7 0x221a5b9c0e31195))) (q (q (w 0x1d440044b759012 0x117432a47518ea6 0x6a23a9c6a50d56 0x18bc3534b778296) (w 0x2dee228870496f3 0x1f2a3cfc7630f3d 0x1d8c3df47cb8ec6 0x1efe59a82668ec7)) (q (w 0x16fa3d2c7a504cd 0x1fe42184b358d6a 0xdfc1bd82788ff3 0x2dfe53c870c96fb) (w 0x20b442fc86110bd 0x2e060a6851a905b 0xb745a64b838b12 0x2e16074830c969b))))) (q (q (q (q (w 0xcc25b9c0e916e5 0x41c1924b878676 0x1ae438d4b898dc6 0x2258dcb1b1717) (w 0x2e223a6c74f0e9a 0x7ac501474f873a 0xf2a5c4c6c514de 0x21843ce4b8d8faa)) (q (w 0x75c0ed8b848f3b 0x2e462c48730971f 0xc923bbc8770eed 0x2d8a5c9c6e9071a) (w 0x1acc18e4b6383c2 0x2a74407431d864a 0x203e17c8322864b 0x2a7637a838f16b1))) (q (q (w 0x1cc25cac36b0e0d 0x1bbc1984b97875a 0x2e6e5828b429733 0x1c225cec14902fd) (w 0x2e861858b9f8d72 0x1d763ae87b71106 0x3123dbc2cb16f1 0x52406b488385da)) (q (w 0x2e825d2c0f11747 0x1e5a5d3c88b0f7a 0x2eae3e08ba99122 0x69a5d6c14d02fd) (w 0x2d6c18440d381a6 0x2ec61ca871a975f 0x28d25d9c6310e09 0x29ec4104bb5872a)))) (q (q (q (w 0xb6c1e548218862 0x1c5c447868c94f7 0x8b415f872a976f 0x25b25dcc06303c2) (w 0xc2a5ddc96b09f6 0xdac5c98bbd94fe 0x261447b82f9021e 0x2a8c18e4b9389f6)) (q (w 0x41c16f8bbf8792 0x278447c89871162 0x13ec4e94b939726 0x2eec5c98bc193ca) (w 0x7406180d701b2 0x16d41f38465035e 0x204c2548af30852 0x9b413b83570ea6))) (q (q (w 0xec405886c30d8a 0x8242ba85830256 0x1b1c395838303c2 0x8841288729090e) (w 0x17645b18bb90d92 0x4ae03183d90bb6 0x275c3a9c4fb1389 0x2c4c363812b1027)) (q (w 0x2bce58387068257 0x1caa095c4050255 0x1bcc2ed812b064e 0x13ec4ea412b8bb2) (w 0x10144f386c7064f 0x16b2095c12b0bb3 0x1b145024b078afa 0x2e4e36389d496c7))))))) (q (q (q (q (q (q (w 0x137a5dcc4fb13cd 0x1b1c4e24bc387b6 0xdbc0df83ca978b 0x2f263638812978f) (w 0x176439d8b13080a 0x1ac42df412b8256 0x1f0444888348bb3 0x2ec62b68bb08f83)) (q (w 0xc345e5c6bd0b81 0x1aac22e86a4979b 0x2ac6558868c88bb 0x2f3e00c8015024d) (w 0x108a5e8c6590e2d 0x21dc44a4bd3896e 0x17fe2ff85e097ab 0x20e25ebc0950309))) (q (q (w 0x2f6e3838bd99612 0x13b25eec57909d9 0x46c2784bdf8ae6 0x2f8e08d89b897c3) (w 0x21025f2c5830e59 0x18c42e787071542 0x21fc3f14aa18b6e 0x18403183328fc7)) (q (w 0x2fa62aa85aa97cf 0x2aea5f5c4890cfd 0x21725f6c6630cca 0x173c422868d10ee) (w 0x1bd432c8aa097df 0x19643188bee97e3 0x28ec3464bf38b6e 0x2fde35a85cc97eb)))) (q (q (q (w 0x15245fcc4a90b69 0x13645ba870a97f7 0x20e643b883896eb 0x58a5fec6171429) (w 0x2f544224bff8282 0x211e430884697ab 0x16ca600c57d0b65 0x16d2601c4a30af2)) (q (w 0x14f42d74c058a96 0x2ea44204c078ae6 0x2ea630b89ce9083 0x1ca2604c6310e0d) (w 0x2b4c26c4c0b8cae 0x20ee430883a95a7 0x1d0c606c6050de5 0xe0c07f8330981f))) (q (q (w 0x21d658488749823 0x170a584c14b06b1 0xc5a609c5b707b6 0x272260ac0310066) (w 0x178260bc9cf0cb2 0x12d43554c1980b2 0x1d640044c1b8c22 0x30762bd84f28eb3)) (q (w 0x307e2fd85f913fd 0x31a610c22b0665 0x2ac0d64c23896e 0x309e05380c6984b) (w 0x296a614c6e11761 0xeac56c4a5b872a 0x30ae298870895b3 0xcba616c4930b65))))) (q (q (q (q (w 0x16dc2e74c2f8586 0x30ce20484269863 0x13a261ac57b09dd 0x1a3261bc8990eb6) (w 0x195c3984c398cb2 0xb6c45e4c3b8706 0x1f7c3ee4c3d85ba 0x30fe1c1832e8fbb)) (q (w 0x1742620cad90661 0x1bd43844c438b6e 0x311e0568490988b 0x312625a8607084d) (w 0x2f4a422c8771089 0x2dfc1e34c4b87e6 0x1f7c3c443c78c62 0x175e2eb87288f13))) (q (q (w 0x2b1a626c6f50e31 0x10246244ac78db6 0x2ec637a8bb09893 0x313e507836f11b5) (w 0xc84628c3830e59 0x2cec3f24c538d72 0x1f741e44b3b8862 0x9e41d3872c98ab)) (q (w 0xe414c820498af 0x784117403983be 0x8be3168680840b 0x104214cc62d0cf5) (w 0x18b433e441187b2 0xfc61eb83f08cf7 0x8ca116c1e10459 0x784118423383c2)))) (q (q (q (w 0x19f6316867e8463 0x194a328c62b0ca1 0x18ac32746538c56 0x195631586548c9f) (w 0x81a101c1df0405 0x784536420783be 0x1a063168af48cff 0x2faa536c6c31711)) (q (w 0x1d0c5554af58c5a 0x190631186409557 0x86231fc6230c7d 0x76410e421983b2) (w 0x86e0ec821a843b 0x1312181c1db0605 0xf441fe44c587a6 0x7ce0eb81f287fb))) (q (q (w 0x19a21f0c3cf07c1 0x189433346698c4a 0x7d60eb81f48ccf 0x2bc2549c11f1525) (w 0x1b7c5264af180f2 0x2fae36b871a9713 0x2ec254ac6e31529 0x1b8c3af4bb18dc2)) (q (w 0x2be61eb8af88ebf 0x2fca55bc701156d 0x17a45f84bf38bd2 0x2cc63718b3097e3) (w 0x314a5f6c62517d9 0xaec51c4c538d5e 0x2a862f48aa09473 0x99a004c7550011)))))) (q (q (q (q (q (w 0x1e8c13347558f42 0x99e3d382668f43 0xad2147c7ad051d 0x1ecc18142b58f5e) (w 0xd463e683508607 0x10c23d1c7f50861 0x1fec21847a78fee 0x1ebe3fe84308f5b)) (q (w 0x1312218c7ff0861 0x219c36044c5900a 0x1f3643486c08f67 0x1b023fac86d0d81) (w 0x22441a846c190d6 0x1ece44287b286a3 0x1f3215ac8610569 0x20c43bc47cd90ee))) (q (q (w 0x1e1e41887868ef3 0x1dba3c2c7df0f09 0x1f7c147476f8fbe 0x1f7e43e87ea851f) (w 0x1e8a3aac87d0ea9 0x21fc3d047a390fa 0x1e9e43f87a68f43 0x1e323b3c86f0ecd)) (q (w 0x21bc3c9478d90de 0x1f9643787e48f27 0xc0a3f5c86f0fdd 0x21bc262430390de) (w 0x99e42a8266898b 0x1da23d6c8550f59 0x209c3b54769904e 0x1db6413876c8ed7)))) (q (q (q (w 0x1f9a3bfc8270efd 0x209c3f847e7904e 0x1fc641388188fdf 0x223fbc8271049) (w 0x209c3d74009904e 0x1fee4d8801c8f5f 0x7221dc43b0039 0x246400e43d787ae)) (q (w 0xf361e6801c8ffb 0x721ecc3d90039 0x110400e4435886a 0x1ffe4a6801c8883) (w 0x72402c9a90039 0x26f400e4819933a 0x209e4e0801c904b 0x72418c9b50039))) (q (q (w 0x260c00e48559342 0x219e4d6801c90c3 0x72434c9a50039 0x22b400e486b92d2) (w 0x76468801c90db 0x111200dc01b0889 0x44222486f923a 0x5e00b84448023)) (q (w 0x1fea222c93510dd 0x7543fe47fb926a 0xf3648d83cc83ab 0x20123fec90f0ffd) (w 0x248440c47ff925a 0x20664a08824900b 0x20c2412c945104d 0x249442a48279272))))) (q (q (q (q (w 0x215648b88609063 0x21a2430c93110cd 0x244c43548679252 0x21ae451886c90d3) (w 0x2fca00ec8c70039 0x1b7c5f8486d8dbe 0x21de0098a3890df 0xf2a43ec1eb1799)) (q (w 0x7ac2e3487f95ca 0x7ac5628308910b 0x228e1ca8ae69123 0x22b61b4836b11c9) (w 0x234617e82fb0f7d 0x2466188830b03d2 0x224656688371121 0x4400b801b1371))) (q (q (w 0x20dc2e0491d9432 0x12d41f68428929b 0x1d743ea49698c22 0xda429883cb1307) (w 0x2f2c184499d81d6 0x223444387631072 0x7ac2fb86310e0e 0xe3408983209343)) (q (w 0x191425786a2934b 0x15d42bf80169353 0x97c1488206935b 0xa46113860f15e2) (w 0xc2a4d8c39d14a5 0x26d617c86ed1586 0x21fa4decae30789 0x26f437649c186d2)))) (q (q (q (w 0x109a51cc395137b 0x2aea561c4b50c36 0x170c311828308a2 0x19644b94ac58b82) (w 0xe344cc4ae392f2 0xb7c5734af1872a 0x2f365728a2e95cf 0x2fc64bc85f512e1)) (q (w 0x2fce50285f5144d 0x31664c585f51325 0x316e4e385f5139d 0x31762f585f51415) (w 0x317e1b5836f1195 0x294a630c4a30b55 0x318e1c682f9177a 0x1702632c2250bbd))) (q (q (w 0xc2435a87bb1076 0x18c40f585f71342 0x31a656f830898cf 0x26864d086b918cd) (w 0x2a52633c6570e31 0x1f841f04c6b8dfa 0x16fc3d181ed18db 0x149429484950b82)) (q (w 0x1c3434986b50dee 0x20dc524885f1812 0x17dc1e587d50fb2 0x612637c2dd0c62) (w 0x1c1201cc3170072 0x20dc52485c10d6a 0x130425f8b3298e3 0x83410987be9667)))))))) (q (q (q (q (q (q (q (w 0x31d6104824298e7 0x2baa63bc1030ea1 0x12642184aeb8ab6 0x3bc4024c79892a) (w 0x31f61088c3098f7 0x31fe1ce8107149d 0x2742640c2dd0795 0x18943464c838a12)) (q (w 0x75c1214c858c46 0x161c2a04c8783b2 0x322608c80d68a83 0xc82645c0ef0292) (w 0x2802646c1030602 0x1cb2647c5fb0bee 0x161448e4c918b1e 0xde413387ce9927))) (q (q (w 0x1f3e2828c8286f3 0x13ba64ac4650141 0x8442e84c978242 0x326e1ff8a409933) (w 0x32762c685871239 0xffc64fc58d09d9 0x196436f85cc9943 0xfcc2028a0d0b6e)) (q (w 0x4400b88249947 0x1f40644ca59442 0x1dc6134ca7811e 0x16dc32c85cc984f) (w 0x29c04a80be9953 0x32b61cc871a9957 0x75c0ee85c11255 0x31de0858c76995f)))) (q (q (q (w 0x2a42658c1070641 0x1e240c54a91823e 0x293a65ac89b1967 0x20a43e58a4f94aa) (w 0x18c42df4cb79066 0xf544d389bb1973 0x1c1c50d4cbb879e 0x302265ec6230c52)) (q (w 0x274c4e38cbf8dea 0x330e08f8ad49983 0xd94662c6f90e11 0x329c61389b8998f) (w 0x46408f89b8984f 0x2f8e0918be29993 0x142428286d513a1 0xa8c15387189997))) (q (q (w 0x333e09084f0999b 0x188c3d1884d0c81 0x334e20284ec99a3 0x1fa266ac2830c81) (w 0xf3c01583e10eb2 0x1cd639a872899af 0x174266cc3ad0e59 0xa8418e4cdb8d7a)) (q (w 0xd7c6624cdd8546 0x112459a8704998b 0x13c2e84cdf8c76 0xa9c1508c30809f) (w 0x338e41d887899c3 0xf82027c04d009d 0x181c5444ce58892 0x1aaa673ca271422))))) (q (q (q (q (w 0x16dc2df4ce98cd6 0x33543d5885099d7 0x189438b4ced8c46 0xa940c74cef8c52) (w 0x1b544e942a58546 0x33ce20285dc99e3 0x33de3358cf58c0e 0xf12621c6d91885)) (q (w 0x2cd43834cf98712 0x33f602083d699f7 0x33fe1af83870789 0x1ffa680c0290489) (w 0x340e008801b002e 0x1cb4398866b0e95 0x7b403782488e97 0x341e36c8c309a0b))) (q (q (w 0x178a678c6cf19e1 0x77c67e4d098cd6 0x33f6090833683bf 0x342e1f9855909e5) (w 0x1c62686c3910791 0x19c43944d0f8dfa 0x2b425380c49a23 0x345608f87fe9a27)) (q (w 0xf6268bc209066d 0x213c31f4d198036 0x215c3334d1b8f5e 0x33e61af8cf89a3b) (w 0x347e16682d50f51 0x6c00880171061 0x2c40614d2193be 0x309e0e58c269a47)))) (q (q (q (w 0x91a1d0c7d10741 0x2c961e487d1964a 0x13ba692c66b0bb9 0x101c2764d2797c6) (w 0x34ae09184f09a53 0xf8c2114d2d880e 0x161402a891d0956 0x101c64d84ed09e2)) (q (w 0x34c63ee83c49a5f 0x1c7638f86af0e39 0x1c7238fc3c915b6 0x29145274d3397aa) (w 0x34d63738c7c949f 0x16fa69bca550e35 0x11e42e84d3997b2 0x1b9c2db85ed18fa))) (q (q (w 0xfcc2794c7d8422 0x10142134d3b81fe 0x311269fc6071a7b 0xebc3964b1f963e) (w 0x14ac1b78b589a83 0x2d965b283c496b3 0x350e2af855b0f5d 0x1fe26a2c7c51919)) (q (w 0x178a6a3c55f0ab6 0x1e5a6a4c66d0802 0x6c65247658eca 0x1b8c38c4ca59442) (w 0x27542c788f69a97 0x2c6e52a8b1a9a9b 0x1c726a7c6e3148a 0x195c38e4d519136)))))) (q (q (q (q (q (w 0x355652a8a349aa7 0x355e4df858f11e5 0x1f246acc7790275 0x35760908a849ab7) (w 0x265a6afc7330e59 0x101c68c4d618a4a 0x1b9c64c4d1987fe 0x358e17380c49933)) (q (w 0x26126b2c50513a9 0x14144e94d678a0a 0x6c00b88269ad3 0x14144e74d6b942a) (w 0x1f4c52283209adb 0x293e3718a4e9adf 0x20b6349882d0b39 0x10a265bc6e3196d))) (q (q (w 0x27226b8c4ad07ce 0x1bdc3824d738a0a 0x18e45bf83ca9aeb 0x29e41e54b7f86da) (w 0x35e603b84269aef 0x10926bdc4a1084d 0x293a6becacb07e2 0x35fe3b98a4f871e)) (q (w 0x360625c807d084d 0x17842ee82c30459 0x35c603e8d709b07 0x361603b84b9084d) (w 0x361e21380350841 0x2efa6c4c3f10841 0x8445924d8b8422 0x363e163867a9b1b)))) (q (q (q (w 0x108a6c8c72d0e52 0x364e03e83e7095a 0xf226c5c1071b15 0x332a57dc6f515f6) (w 0x8dc3464ccb8d92 0x365642f85c11862 0x365e203812309e5 0x1c5a6ccc3f10845)) (q (w 0x19c45b04d9b8dea 0xb9c05580c49b3b 0x19cc1d7872a9b3f 0x158c1ca871e9b43) (w 0x36961f984269b47 0xf22686c2cf1a19 0xe341904da799c2 0x1441fe4da9820e))) (q (q (w 0xe2c10a831e9b57 0x85c1914dad8dce 0x1e940048c771b5f 0x11c42e64db18f52) (w 0xbc0624db388ea 0xb5c1e5402f818e 0x10141128d0885af 0x16142764d098c36)) (q (w 0x36de14481f29b6b 0x36e6083838d0639 0x177a6d8c6e71b61 0x1c446ddc5dd0256) (w 0x155c21b85529b7b 0x155e24e85b28aa7 0x1ecc4494dbf8b02 0x196437a8bb69b83))))) (q (q (q (q (w 0x19ec3954bb78dbe 0x37165248c089b87 0xed61da82730771 0xdc23481790141) (w 0xee606080c7052a 0x2ac26e3c4870821 0x33ea558c6310dea 0x1aec5ba4dc98c62)) (q (w 0x202c26c46bb8d6a 0x1c2c2df86b7107a 0x15c60c46bb8d76 0x2dd61b58dc8907b) (w 0xdac3188d390e19 0x25542fa895c9833 0x1bd459b88929a73 0xb0c2ed8230966f))) (q (q (w 0x106c27845db80c6 0x372632c871c8837 0x30ba6e5cb130bb9 0x8ac2ff4c2f858e) (w 0x373602f82308bff 0x32e25e8c6df17a1 0x223c3454cb98b6e 0x1cb2447c65917a2)) (q (w 0x78c6384dcf95b2 0x374e15b82309ba3 0x62a6eac4b50d59 0xdd452c415f82be) (w 0x1c6252cc6f50a62 0x17a42e04dd797aa 0x12d42d94dd98b6e 0x377652288709bb7)))) (q (q (q (w 0xc2a6efc1870249 0x357c4dd4de185f2 0x58c1c7852b137e 0x1ef452287610642) (w 0x3840df8de10f6a 0x5340cc88cf06d2 0x3fc09e8ddf11e6 0x26ac37384ef01aa)) (q (w 0xbe428c84ed080a 0xe3c4df4d5f9302 0x1b9c522873b0642 0x268c4d587b50b5e) (w 0x145c6af84051bc2 0x3fc276898105f2 0xda4070851909de 0x4940c8814d119e))) (q (q (w 0x26826afc51909de 0x3546af4ddf86d6 0x259a6afc51909de 0x357e6af8de38d92) (w 0x13a26f2c38d0791 0x379e2b6875f8ebe 0xf0c5b6cb6d0e31 0x21943ea88931102)) (q (w 0xf4c17c836b0f66 0x37a61c786f507aa 0x44c5d8856d186d 0x30de37483d307a2) (w 0x13ec6f5c6c71335 0x1cba6afcd5f133e 0x12d42d54ded8ce6 0x3d41f584de9bdf))))))) (q (q (q (q (q (q (w 0x338e67185be9be3 0x1bb26f9c7411bdd 0xf3c2fa8ce399c6 0x12dc2d64df587aa) (w 0x16c26fcc1d11bef 0x141c4cd4dfb8976 0x26ec6ffc6cd1bfb 0x26da700cd5f136e)) (q (w 0x18c46fa4e039bfa 0xe3c4328b1c9beb 0x6bc39e89bf0dea 0xf541e985ad0b56) (w 0x12d458ec36b05f2 0x269c6fa89b31c0b 0x26dc36e8e030da2 0x38044c085170a32))) (q (q (w 0x1b546fe4e019abe 0x26dc70089671c07 0x14244d14e019abe 0x357c4db8e011c0f) (w 0x19d420085dc9abf 0x382633587289c03 0x2d4240bccb3102d 0xf4c17c836b10ca)) (q (w 0x12742d64b5187aa 0xf446f34cb38af2 0x13a26f3c11307a6 0x205e1e983d1102e) (w 0x382e338857f0e5d 0xf3600d80110799 0xfb42114e0d8946 0x3846075830a9c1f)))) (q (q (q (w 0x1ecc709c8730dd9 0x12bc7064e158dea 0x385e2c1872e9c1b 0x2a3406a819b0249) (w 0x66e2f589ab19a6 0x19246c4cd871b11 0x266a70ccdd5096a 0x96a70dc5070da2)) (q (w 0x1cc410486990d2a 0x3fc0cc832318a6 0x78c4df8d5709de 0xc2437a894b11e6) (w 0x1d8c3d988911b52 0x1bb443d88730f96 0xd0c17c836b0336 0xf541e783d312ce))) (q (q (w 0x26cc280899f0dd6 0x1b7470d89a71bea 0x66e4dd8e031302 0x66a34ac501133d) (w 0x182c4d5419b9bfe 0x37fe20285e29aaf 0x26da70dc5051335 0x387e0cd8e1d8d86)) (q (w 0x20fa710c4a50b65 0xffc2784e238ec6 0x389e28289a29c4b 0x58a714c5811c41) (w 0xc2a3c0c30b0f02 0x32c2715c8650f6a 0x147426c4e2d85f2 0x3ac569830a9c5f))))) (q (q (q (q (w 0x1e02569c3cf07a6 0x1e0617c837501c2 0x205a718c4ff133d 0x1b1c4db4e33871a) (w 0x386e4d18e1b0336 0x26ca71acd6f0789 0xb6c1e44e379976 0x10143058aca9c73)) (q (w 0x38f632b85cc9c77 0x2a52706c9af1c19 0x383458e4e3f8dea 0x37a45a889b30a3a) (w 0x2c9a706c6f50dc6 0xe340898a530dd2 0x160c2bd88f3133e 0x294e2ac83d307a2))) (q (q (w 0x1b8c37a8dc11c7d 0xf4c2ac8a53137e 0x1732529c2f907aa 0xf4432c8b8917aa) (w 0xdac6044e4187aa 0x1b2452989669c87 0x2aac41b8e369c8b 0x44c37484e91022)) (q (w 0x160c2bd88f3133e 0x38de1e983d10ab2 0x147446787811bc5 0x16cc2d581af02d6) (w 0x20fa3c0c743027a 0x15b440b4e478fba 0x6bc6164817873a 0xf4408784e8985b)))) (q (q (q (w 0xe747164e4987a6 0x267c2be88f31c97 0x1fd43ad87cb1c92 0xf541e982f90d82) (w 0x378c2ac86f50dc6 0x66c36489b68d83 0x1d6c70689668eb7 0x26dc6af89810d82)) (q (w 0x386c70f89bb0336 0x1cb40cc81248d83 0x1d6e61a857b01aa 0x266c3ad84fb133d) (w 0x1b044df873b0d8e 0x66e0cd89b71c36 0xf445748c0b0b99 0x73c2d946c187aa))) (q (q (w 0x302e2bd8d288eb7 0x66c4dd8e451a51 0x14146f54d5f9302 0x357e3618d5f1346) (w 0x1f226f5c5f11c81 0xe340c58e0d8f0e 0x26ea70dc1071b52 0x17c2784e1f8d86)) (q (w 0x103c722c5e11c83 0x1ba40d78e329c93 0x357c7184e338226 0x26cc6f48de29c63) (w 0x20f46be4e4d9376 0x182c20486c70d8a 0x7342d74e4f8016 0x393e727819a9ca3)))))) (q (q (q (q (q (w 0x394e17c838f0641 0x16aa72ac659137d 0x12bc00b4e578ab2 0x16bc2da85190906) (w 0x9cc1ab8dc29cb3 0x1464241815b0b2a 0x4c2d785b51cb2 0x4f42ac8e3286af)) (q (w 0x205c4df4dc391e6 0x16ac24e84b51b22 0x26bc1ab81af1b86 0x44c4d186e9027a) (w 0x26fa1abc99f11e6 0x12742d989ad186e 0x152c0b589bb002e 0xd5c28b81590a9a))) (q (q (w 0x23cc4d18013135e 0x30dc4dd4159933e 0x56439d873f137e 0x5664d1899f11e6) (w 0x1cfc3a18e4d137d 0x15643af416b8e76 0x26cc25a810f0f02 0xf4454b894b1bd6)) (q (w 0xe3c37a86e907a6 0x26cc28e8e0486af 0x259c5298de916a2 0xd5e37a86e906ae) (w 0x1d7e42587cb1559 0x268c0b583571c3d 0x267c3748e4f1356 0x36421abc9811abe)))) (q (q (q (w 0x12d46c847819b7e 0x2f940c98dbf0b66 0x5ac1ab89bf0b06 0x1ba40cd89a302b2) (w 0x393c4c08d5f133e 0xda418541599c62 0x56428489b682d7 0x56428089b68327)) (q (w 0xd5c694899e86af 0x226454a419b8336 0x62c70d87870d72 0x26fc08381b7071a) (w 0x15642be857b11e6 0x26dc36e813d0336 0x64c4d1898102b2 0xc820acc357133e))) (q (q (w 0x1eca0c9c18b1c1a 0x6fc1e2419b85f2 0x1e1e5828e2c86af 0x16b23d9c57d1521) (w 0x6dc1e248178952 0x137a4d6c38d1133 0x21c43764b5187d2 0x295471f4c3795d2)) (q (w 0x36fe2bd85aa9abf 0xf364d780170799 0x167c2808cd3133d 0x17ac4d5866d16c2) (w 0x194e14e86529b87 0x16b26f5c35b02fd 0x15cc28d4e058b02 0x15cc2bc83cc9c1b))))) (q (q (q (q (w 0x38b61c783c29c37 0xc2a718c5750a35 0x1b444d34e33959a 0x15144dd8df51c9b) (w 0xffc34a4e4f8dba 0xfa46e189a69cb3 0x15144d78e590842 0x179c2a18539079a)) (q (w 0xf541e98e149b87 0x1a542bc87289c2b 0x38544df873d0ce2 0xf3472789b31b86) (w 0x151429c85431376 0x2b4a34ac2f90dba 0x370e4678ad386ea 0x14742a4854b1376))) (q (q (w 0x1a5634a8dfc9c9f 0x14ec72cc49d0799 0x14f41e64e5b88b6 0x147456988cf093a) (w 0x233e72d89bb08b6 0x233c4cd85391cb1 0x1a5617c869508b6 0x267c467c3ff09d9)) (q (w 0x2c9c4d84ad38a02 0x26fc4cf81138226 0x16042bf857911e6 0xf4c1e88ad30ab2) (w 0x28da4d8c9670dba 0xf541e986f51b82 0x1b344dd4ad38dba 0x23cc4df8ad3164f)))) (q (q (q (w 0x14044cf857d0af6 0x380c4b382f90ab2 0x12bc58e4ad39302 0x393436e8df51366) (w 0x26c4569851b079a 0x260470189670d2a 0x37fa34acb2702b2 0x1a546fe49b18c1e)) (q (w 0x2b4e3718de88d2b 0x1d0c4df89bb1366 0x387258ec73b0e7e 0x393c4cd4b278d2a) (w 0x294c2d54de98a86 0x2c7459389bb1bd2 0x260434a89b705f2 0x2da61b68b68964f))) (q (q (w 0x37a62a581cd0b59 0x1a544db8b271bc5 0x26fc71b86c0964f 0x2ba41e886e71952) (w 0x1b143788d57134e 0x1a544db89810d86 0x294c3604df58bce 0x1b9c2f48ca9137e)) (q (w 0x370a360cae907a2 0x38c4529c51d0a7a 0x370e6de8675079a 0x26fc37186f510c9) (w 0xbe436089ab1b86 0x259c4cd89bb134e 0x1b2436386c30d8a 0x26041ea83d31bea))))))))) (q (q (q (q (q (q (q (q (w 0x2c9c34a89b702b2 0x370c56989be8d83 0x259c4cd89bb05f2 0x260436486c70d86) (w 0x370e34a89b702b2 0x1b1465d85e9134d 0x370c4d58df58d86 0x20d45938695136e)) (q (w 0x160c3ad4dc38d82 0x1b0441a8df48eb7 0x370c6ab8695136e 0x23ca360c695136e) (w 0x15642bb8721073a 0x1f3444a8a530b56 0xf344df86e30dea 0xbe432b866d0cd6))) (q (q (w 0x259c4cd89bb16c2 0x1b2436386c30d8a 0xf541e989af0c0a 0x26fc08988f287ab) (w 0xf442ba85770227 0x44a390c55907a6 0x1c841e685810afe 0x267c2ac83d307a2)) (q (w 0x44e3738de31c36 0xc2c361836b1375 0x3a426c880d0ec6 0xf3c1e986c71336) (w 0xbe428e8695136e 0x16ac364898112ce 0x26cc1ea89ab0226 0x1a544db8b270d82)))) (q (q (q (w 0x2c746f141139302 0x1a544db89810226 0x266c17c8a528227 0x1b24363851b12ce) (w 0x26dc0ac89811cb2 0x26dc70f81130d2a 0xe746f341598d2a 0x15d42bb89bf11e6)) (q (w 0x120c4cf83cd0dd2 0x44c4c081591c36 0x389c089c1130952 0x1c320acc6c71336) (w 0xdac18443cd86d6 0xf5657485d087a7 0x360a34ac7cb1aa1 0x1b0630584051c8a))) (q (q (w 0x12cc390c0970191 0x1f36104825a8967 0x5644db81131c0d 0x56620084268227) (w 0x10a24c0c383066d 0x1d0455a4a53896a 0x2c7610485d0956b 0x1ca2593c38318a9)) (q (w 0x15fc6884c558af6 0x8763c9821c9a23 0xf126a8c3ad066d 0x1f42114d5786d6) (w 0x361c23183f09b87 0x128c6ce4de38842 0x20126cec73d0866 0x273400b80110036))))) (q (q (q (q (w 0x37d61d38b089bcf 0xbb4173827916fa 0x103c0538a9a9bfb 0x122402c84109537) (w 0x10c2701c4210852 0x862703c4550a1e 0x386e2e685d1055a 0x311a70ec33d1505)) (q (w 0x3b43ac4c478942 0x34406940df81be 0x383629d8e0c81a7 0x387e24e84a9002d) (w 0x35aa713cad90e55 0x9626b5ca150022 0xc2a718c03d0062 0x180c54348d191a2))) (q (q (w 0x3916144870c9c6f 0x3936164848f0cf5 0x2b341b98e450611 0x76c1e94e459492) (w 0xdac5ad83d383ae 0x214c3334b5b9222 0x393e09088e890a7 0x247a72cc5071275)) (q (w 0x396e3648e590daa 0x26f255ec1231579 0x24ea72ec36f0366 0x141c48f4e5f8a12) (w 0x398e0d983c49cc3 0xfcc2028c43125d 0x15ec3964e6583b2 0x1b3448f4e678706)))) (q (q (q (w 0xd12735c5071cd3 0x7645564e6d846a 0x1d454d4e6f83b6 0x34ce69985ce9537) (w 0x1e62738c55917a1 0x18c4657494d929a 0xf4c4884caf9256 0x17d46574e739cb6)) (q (w 0x10242f04caf9256 0x1b1c49d4227844e 0x1bb273ac91f0a02 0x19ac6de4e778bf6) (w 0x39e63b18e729b7b 0x1bd443288811811 0x1cec3a18943126e 0x24441b581dd03b6))) (q (q (w 0x13ec73a4e7b9cb6 0xfcc24984209ceb 0x2e3c4884e7d87b6 0x3645e14e7f9cb6) (w 0x3a06366893e9787 0xf12741c4830b69 0x18146de4e85872a 0x39e673c888c9b7b)) (q (w 0x249a5adce5b16b5 0xe0c396857b0a0a 0x247c73a892316b6 0x3a1e361893f0d8e) (w 0xca41c1831d1229 0x30d4379872d01fe 0x39d449181d90af6 0x249c0e48e869d13)))))) (q (q (q (q (q (w 0xf4c3da8a451d12 0x1b0c49f8e5b1222 0x16d2743c6170e72 0x12d458ccdd51632) (w 0x1474292862f124e 0x1f544468c450e0e 0x247c1e98acd0ec6 0x396c488836b0d8e)) (q (w 0x3a1c4a186f50c2e 0x1c221e9c6c3127e 0x1d0c49385251cf2 0x3a1c4a186f507a6) (w 0x1b0c48f893f06d6 0xf4e72d89110d8e 0x2f8421283ed03a9 0x24bc20286c10bfe))) (q (q (w 0x24ac2f385f100ce 0xb745a68c870482 0x24440eb81d9046a 0x24dc73a89231cb6) (w 0x7563dd879d07a6 0x249c4a18e7b1d11 0x149426686af0dea 0xdac38685c50e0e)) (q (w 0x1b0c495893f0c62 0x24dc0ee81d70d8a 0x2444363891f07a6 0x20ec3da8a451cb6) (w 0x18743b1888d0f76 0x247a0eac1d5121a 0x7560ea86c71cfe 0x228447484bb1801)))) (q (q (q (w 0xf140d781c30366 0x248c72d891106d2 0x39ac49d41d79cea 0x2e3c734424183aa) (w 0x1ab21e9ce5b1222 0x397a266c649095e 0x90449f45c583aa 0x6bc6288b5a8483)) (q (w 0x39d4491857b1bb6 0x17fe2e289270482 0x219426486d1123d 0x17fc4a186f5188a) (w 0x1b6437685eb1256 0x24441b581dd03b6 0x2b3443987b51cb6 0x24ec7398763111a))) (q (q (w 0x2a32450c24103aa 0x14d40eb83951c9e 0x132428884c5103a 0x1c1c432891508aa) (w 0x1b5c37a8e6f188a 0x248c0ee800503b6 0x396c488836b1cea 0x2b343ea87b5148a)) (q (w 0x24ec7398763111a 0x1714493824103aa 0x250a002c8a1125e 0x32ba002c0050bfe) (w 0x24ec43988370da2 0x1449b824103aa 0x7762bd84ec83af 0x2ba436b8e651286))))) (q (q (q (q (w 0x32bc2fa88350dda 0x24dc73a89231256 0x75449d8241000a 0x233a002c5c5124e) (w 0x1b4400242418af2 0x75449d8e6103ae 0x75e0ea8e58800b 0x28d42be839511d1)) (q (w 0x1564366893f0e8e 0x1c440028a5509de 0x24ec36b81d7123e 0x131673a892303aa) (w 0x1ed473983d3127d 0x6dc5ad8e8087a7 0x245409088e9072a 0xf4c52284c5155a))) (q (q (w 0x76c0ec81d7123e 0x32ba0ecce751246 0x39cc36887bb1076 0x1cdc39e893f126e) (w 0x75c48f8509124e 0x250c00281d51276 0x12dc653400583b2 0x11ac32941d583a2)) (q (w 0x7662f58c4283af 0x2a6a0edc5eb1a0d 0x188c70343d3823e 0x13262f48ca8898b) (w 0x3432288c6e91349 0x10fc6ce45c58372 0x194e21e88768bff 0x26d2148c00b0521)))) (q (q (q (w 0xe3c6a7481d8dba 0x22860e28b5890ef 0x3852474c1bb1b45 0x1b5c51c490d8dae) (w 0x245636e8bcc9223 0x2dfa451c6d71145 0x1d0470c491f85b2 0x3ec00680fc9247)) (q (w 0x3f62f68d3481f7 0xa42264c6df0991 0x112c66f429180f2 0x109401f8d7c924f) (w 0x17cc2fc89f89257 0x257c04088be925f 0x257c03c89b8926f 0x24fe06884f09277))) (q (q (w 0x2d1a4a1c6df1a65 0x13c3df49a58b6e 0xc24151834b019a 0x2d0c1918243061a) (w 0xbe43e5879f0ec6 0x1efe00282110dce 0x1efc121827f0611 0x84417c879f0ec6)) (q (w 0xac43b282428f7f 0x84437385ed19c2 0x334004476581fa 0x170c191802b009e) (w 0x2b3441b8a45061a 0x44c17c87990f2e 0x7ac37385b70632 0xae00282110bda))))))) (q (q (q (q (q (q (w 0x1d8c3df80210619 0x1efe18c811305f2 0xf8437b84c10fe9 0x11443438cd50012) (w 0x170c2e08ac5004a 0x90c02587bf107e 0x1f9c426802b048a 0xc6408987a90eaa)) (q (w 0x8442f685d118fa 0xbe43b285b70dce 0x1407e862503d6 0x1bfc26187f48057) (w 0xf8459987f48987 0x1fe466887e50df2 0x31b23b2c00508a2 0x130c3fa874d097e))) (q (q (w 0xa0c01587650dfe 0x170c2e084510d0e 0xc6408987bf107e 0x90c07e862518fa) (w 0x17b42e882450096 0x142db86e70422 0x130e0f8830c897f 0x1bfe109806b0489)) (q (w 0x37ea3a6c7370e51 0x12dc2da47658e7a 0xc3471185c28f7f 0xd2c1a6831e8fcb) (w 0x21365a085ce8feb 0x28324dac2a70546 0x340a51cc6db0dca 0x12410c4a9b93fa)))) (q (q (q (w 0x2b1631985be8093 0x2cce36d86dd130d 0x278a33bc6770e61 0x2cce59989950dd2) (w 0x166a5a0cb3d1811 0x3a0c2d7459b85f2 0x12bc2a585b0968f 0x21f641b887c96b3)) (q (w 0xb5a5adc36d0e11 0x35bc1e142d7838e 0x2dfe1c786e305f2 0x13ca05ac0b50b39) (w 0x1bb25c7c05f00c6 0x1b5c51b8a7794ee 0x310e08c84ee979b 0x10145ef4c7d8afa))) (q (q (w 0x32a61f58dc2990f 0x32be37d85650e2d 0x334644687dd0785 0x4251ec2fb1479) (w 0x336266ac4b1094a 0x145f64cd98e6e 0x2466002891897db 0x1d62639c00518e5)) (q (w 0x143a84759800a 0x2600280088ea3 0x1eaa3d4c0050f51 0x143d247ab800a) (w 0x1d5600287548f4b 0x99a3d0c0050f41 0x1455d4267800a 0x337e0028d1e9577))))) (q (q (q (q (w 0x335a1bcc00506f1 0x146764cd7800a 0x31de0028c7699c3 0x2342676c0051b61) (w 0x1406f48d1800a 0x37e1ca8898800b 0x253a44cc121151d 0x341e2828d038d8e)) (q (w 0x257c28386cd129d 0x1b1c4af4d0d8d86 0x14144a785091a3f 0x2e2e3598b8a9a67) (w 0x158c5c581bb16b9 0x1e5410d4d35872a 0x1dc451447958012 0x158c51a80e90a12))) (q (q (w 0x27626a7cd35072a 0x18046794d6f8da2 0x368e36389d29b3b 0x370e0748db18d86) (w 0x370a6fdc0090f51 0x34d41ca8563146a 0x3a45ae4d359a9e 0x257c0f58bae9a9f)) (q (w 0x89430185de9b87 0x370c11289b08c07 0x28344ca8d9d1402 0x18346e549b193c6) (w 0x381e36389c89b87 0x26c46e18e158a0a 0x1b8436f86d70dc6 0x2e2c38e86571a6a)))) (q (q (q (w 0x370e1ca81bb0ac6 0x255c0f586c513f1 0x27640f589509c33 0x38643058dca9c9f) (w 0x1b8c4d88dc3175e 0x34d437086df0dae 0xe5438e8b8b0cae 0x1a9a4d8c1bb0ac6)) (q (w 0x34c444d4d35845e 0x6ec1ca89b11a63 0x19642f489429363 0x243c749438b6e) (w 0x1e4c10c4dc383ea 0x5c4334e198f4a 0x39664f7801b0022 0x396e32484ab0d45))) (q (q (w 0x173a72fc7590861 0x46c2774e618d7a 0x39a60f5830c9ccb 0x2842735c63b1575) (w 0x234a737c6d70db2 0x39d60748e7381c2 0x39e63d1881b0a69 0xc2418580291b85)) (q (w 0x80610085c89b87 0x197c38b84730d15 0x21e442f887114aa 0x199e15386669cf7) (w 0x2b3429880eb1741 0x2b643984ba19492 0x27e14e809e9cff 0x3842740caa3145d)))))) (q (q (q (q (q (w 0xc42114e8386d2 0x3a261f584df1d0f 0xbe4374810f0641 0x3a361088b429d17) (w 0x3a3e10881070639 0x2ac2526c6f51499 0x159c5f64e918cb2 0x3a5638c8a351d27)) (q (w 0x91a74bc6391575 0x36c66b4e998422 0x3a760f583109d37 0xaa74fc5071399) (w 0x3a3418483970516 0x291456686df05f2 0x20dc2e0879715d2 0x17b42db81eb0f32))) (q (q (w 0xcbc6e683309d43 0x3a8675082429b9b 0x1fea751c4f713bd 0x8b425b811b1952) (w 0x183c303805f05ea 0x2a342028cf30bca 0x141c69089ef139a 0x18b413785010a12)) (q (w 0x110c21f843904ea 0x10e63668a1c85eb 0x2862221c9a112ed 0x37143e142f585ea) (w 0x1bd44bb8b4306d6 0x28744fe86c9142a 0x264460786e3071e 0x27bc09586c30d8a)))) (q (q (q (w 0x1774104824b044a 0x18b430685df1b96 0x12ec351412b85ea 0x18146e589ef0e86) (w 0xbd409582f105e6 0x18ac13a862d04de 0xf240dd89028257 0x32a60db88a285eb)) (q (w 0x15ec2be8a211206 0xdac50e4dc58596 0x31963168c649d4b 0x21ec43887cb1635) (w 0x3a9e0db83c89637 0xbbc45d4ea9872a 0x36b455d4eab942a 0x1bec226828b1b66))) (q (q (w 0x1a4468786b90d6a 0x17bc32c8b891872 0x1b6416589af0c42 0x2ba4522812b1412) (w 0x10e261cc38f14aa 0x163c398443986d6 0x1cc2757ca211d5b 0x3ace3168eb18af6)) (q (w 0xe341c78eaf1205 0x1702757c62d0706 0x273275ac2850516 0x277a75bc5070daa) (w 0x1b444fe4eb98a02 0x325a75ec5eb1d77 0x6dc4f789031b8a 0xf0c75789910a12))))) (q (q (q (q (w 0x1bb443f887b0fba 0x1b6416584391d7a 0x3adc4bb812b1412 0x315221cce9f1d72) (w 0xcf41d84c558c5a 0x1cac39486f30b06 0x9dc13a862d0e76 0x1b1c28289cc9b8b)) (q (w 0x28646e289ef1d3f 0x14144f74ebd8872 0x3b0609083349d7f 0x3b0e1ae83670f55) (w 0x3a42762ca8b0785 0x142624e918bd2 0x1c1c62282170cc6 0x2d0c38c8a950616))) (q (q (w 0x291452a8acd1492 0xbe41e187d30faa 0xdac37a86df071e 0x10e43648a18800b) (w 0x3b1e3618a1c898b 0x282436f82cb1d22 0x286475e8a210256 0x3a941854ec98872)) (q (w 0xbe4190812f0d86 0x3a960958a090dbe 0x1d0c765cebf1399 0x264419e86f30d8e) (w 0x1f545228acd1d4a 0x22ec0e383c90fa6 0xb2c7648a1505de 0x10e450c8ebd1442)))) (q (q (q (w 0xcba262c4c512ee 0xe0c1c78991067a 0x3b2636289fc9d4b 0x3af45108ea5098a) (w 0x3a82262c4391432 0x3a862f6821103d6 0x3a84752c6c912ed 0x282416586c513fa)) (q (w 0x31ca750c95b0256 0x3a8a75ec2fb05fa 0xccc4e683b70242 0x1d0c36389ef1b9a) (w 0xbcc09582770de6 0x3a8e13a826f098a 0x1a8c36384bb1d95 0x3a844c88ea30dde))) (q (q (w 0xbcc178862b0c5a 0x1c4413a826f098a 0x3a8e1b583109d43 0x1b7c1088cdb1559) (w 0x21c4574887b0f96 0xff43ac87f299b7 0x8c18084e708f2 0x90c18e8719008e)) (q (w 0x38fc74c8aad19b6 0x1f2c37a8211071e 0x21c452a887b0f3e 0x11e36f85f30dda) (w 0x36045f08d8507ad 0xedc19b44e78842 0x9d408d8e650afa 0x6bc06047f384ee)))))))) (q (q (q (q (q (q (q (w 0x9d448180b11146 0xec44c82cb087e 0xbcc17884bb082a 0x26442f9827504de) (w 0x28244ad8a19008e 0x1fec4d782cb0256 0x1fcc3fd8815080e 0x1c4449a84e7080e)) (q (w 0x1d0450e80471322 0x18ac17884bb0d46 0x9d413782f30c5a 0x256c7508a1913de) (w 0xb2c0958a09098a 0x13e44e64047935e 0x28640238eb8887f 0x13f44ef40479d42))) (q (q (w 0x11c7508a1909cf 0x1fce0e483c889fb 0xe0c1c78cfd1321 0x2cbc48181c90792) (w 0x13f4376887b0fba 0x256c2f986df0596 0x28640958a09098a 0xbd2023c0471d42)) (q (w 0xbd61658383075a 0x18b425d873d0d45 0x3abc3f944fd8c56 0x27ba40ac4e70596) (w 0x288427e89358a12 0x131417882f3008e 0x1a8a27ec27504de 0x13f450c87390972)))) (q (q (q (w 0xbc417980471442 0x9d4316826f098a 0x20544c840478c56 0x21ec3ee872b05ea) (w 0x2ff450c86d90dda 0x9bc11a82f30d06 0x4ac50482750c5a 0x139a262c0470bce)) (q (w 0xec431687290b1e 0x1f7413a827705ea 0x1b642f386ed10f6 0x1cac023812b1412) (w 0x187450c42f58c5a 0x11c262895b05ea 0x13162848a1885eb 0x9bc13a82f30c3a))) (q (q (w 0xbd602382f50d3a 0x139e37b85210e09 0x1f8c3d384fd99ca 0x11246d9849b1006) (w 0x17042df8693005a 0x20dc5248ae910be 0x1884439887110f2 0x28242db82cb135e)) (q (w 0x27f437686310256 0x282436c85e70c2a 0x188650e80b30256 0xbca3f1c5830e61) (w 0x286450a82f70c42 0x9bc39d869d0e6e 0xbd44f7804704ea 0x18861d68be485ef))))) (q (q (q (q (w 0x3ae240ac3830e55 0xbd44f782f718aa 0xbcc3418bfc85eb 0xbd450c861d05ef) (w 0xbd6023827504de 0x11c13a826f05ed 0x264217bc0470c3a 0xe541c789031d82)) (q (w 0x186c50a49af8706 0x2824165871f0cb2 0x28841c780470256 0x15f44f781c905ea) (w 0x1bb2556c4ef0ab2 0x11c2f383f319b6 0x28840958a090dbe 0x256c17b8a1905ea))) (q (q (w 0x1bb262acaad09e6 0x84462a85591636 0x11c2f38aad12b6 0xe3c0958a090dbe) (w 0xbdc50c82f51442 0x3a6409c83c8955b 0x1f1c522879d0fa6 0x3aaa09cc211063a)) (q (w 0x38b41e48c39038e 0x21c443c87dd10be 0x4e44ad86ed10f6 0x179c1658aad01fe) (w 0x4ac50486df008e 0x286417a8a21071e 0x84458d413985ee 0xbbc2d9895b0ab2)))) (q (q (q (w 0x285445d869d0d3e 0x30e40d781b913de 0x217c71683c9165e 0x21ec43888790fba) (w 0x282436f80470596 0xbd4510838f0256 0x179c37682f71432 0x4ac50486df008e)) (q (w 0xbdc50c82f51442 0x2ab409c8902955b 0x30040e489ee8273 0x9bc179869f0d3a) (w 0xf240d7804704ea 0x1a7e43d87dd0596 0xf2434f81b71205 0x1a7e43d87dd0596))) (q (q (w 0xe0c1ca8cfd1205 0x264417a8a210d3e 0x4841db469f8272 0x1a7c12b8333065e) (w 0xbd4023827704ea 0x179c37681391322 0x4ac50486df008e 0xbdc50c82f51442)) (q (w 0xbdc2808a18808f 0x8c2023c04713be 0x34aa09cc057049a 0x816118820500c6) (w 0x215a12bc0631c81 0x197455d42778f56 0x10e43798a1885eb 0x93e023824b049e)))))) (q (q (q (q (q (w 0xbde21c86c51431 0x1d0c510886d1429 0x273428289ef0e76 0x27f436186c7143a) (w 0x2824165824f05ee 0x286402382090256 0x2ff450c40478872 0x9bc17986830872)) (q (w 0x3afa095c04704ea 0x18ac31686a30976 0x11c13a82f305e2 0x3afa095c12b04de) (w 0x10e450c812b0e86 0x9d4137804705e6 0x11c36389cc808f 0x30c2023c4391432))) (q (q (w 0x2872095cb4b1082 0x1a9450a86c31bbe 0x25dc315862d008e 0x3b2419e895b0d92) (w 0x9be5828e8a849f 0x223417bc6f50e0d 0x28fc6e287631442 0x26844ad8e9f13de)) (q (w 0x27f44e6836b0c62 0x1b2436286c712ee 0x285412789911d8e 0x18ac31680470d4a) (w 0x1c9c277424f8de6 0x370a34fc3310873 0x3a341858321019a 0x2da4604821705f2)))) (q (q (q (w 0x1f2c37a836b168a 0x224c524889b0ec6 0x2d12066c38f149a 0x31942ef89910412) (w 0x1f3443746a58c5a 0x1a941888a0903c6 0x256c44687cb0ec6 0x18c44d086f50e0e)) (q (w 0x1d0c39d8a151442 0xdac28280e913de 0x1b1c4bb89fd139a 0x93c02386c90d8a) (w 0x93c37786c3143a 0x2ba441c8d94849f 0x16dc44088871112 0x1a341dd8b888d4b))) (q (q (w 0x292442c88971812 0x18c44218ae9108e 0x256a3e6c6f50cb2 0x3a92420c24f0c3a) (w 0x2ff4127485786d6 0x21b62ac882c849f 0x2ab631a86331575 0x287436488570885)) (q (w 0x93c36286c313fa 0x7ac184424f9082 0x21061c78d8c8887 0x3022066c6df0199) (w 0x2b6c1e1485799a2 0x33b2582c6df149a 0x36dc2df4b1b81b6 0xbfc18f4b2f8b86))))) (q (q (q (q (w 0x157c33187169697 0x30e62a38b0697fb 0x92262acc730ba1 0x24d2632c1e705aa) (w 0x186c3538d81896a 0x2864023862b0c5a 0x93c2624d8d849e 0xdac4d783c4898b)) (q (w 0x81436a8977068e 0xc42102c24f04ea 0x9d61b581eb01d2 0x25da4d7c1171749) (w 0x27343fd82751916 0x6dc4818c390f66 0x11c0df88df194e 0x9d60e388bb035e))) (q (q (w 0x1fee0f683df0b85 0x27344ef82750409 0x1f743b185070a02 0x1b5c37689fd10f6) (w 0x28842f386110c0e 0x27bc25a873d0d4e 0x18b46c6895b098a 0x286450a80470c56)) (q (w 0x360450c4205849e 0x81413ac6a9049e 0x2854023862b0c5a 0x28543a08934840b) (w 0x81450e824f1432 0x11c315862d04ea 0x1c424d4047942a 0x1e941078750840b)))) (q (q (q (w 0x131616e869284eb 0x1f8a21fc43f13bd 0x141c50c462b875a 0x143c38247e3849e) (w 0xd8c38348bb8dee 0x1b344e648df8df2 0x28741278a190a0e 0x256e19c8330926b)) (q (w 0x18aa4efc27f1575 0x1bd45e8462b8c5a 0x1b5c53b8a34942b 0x17bc6798a08943b) (w 0x93c50c862d0bce 0x28260e48d568c5b 0x27f4368862d087d 0x1e843c8443f8bea))) (q (q (w 0x27f622586928c5b 0x1a2a5d2c3830789 0x292431b87050896 0x329e43c885f10e6) (w 0x36061278eb91431 0x36361278eb71431 0x3aea10dc62d0435 0x365602389351812)) (q (w 0x29243f189cd06d6 0x1b5c37a86ed10e6 0x25dc1278a19126a 0x36544e647e39b1a) (w 0x2b8437685070d5e 0x28643ea87d71492 0x25dc49a836b049e 0x4d440e49cd9b1a))))))) (q (q (q (q (q (q (w 0x6dc481862b1322 0xe0c1b589cd078a 0x25dc3f18a211d66 0x24d44f78d811b1a) (w 0x1ea2315c24f1432 0x18aa3f1c3930712 0x10fc1278a190a12 0x11e1278a19008e)) (q (w 0x173a127cbf71711 0x19645e8843f8d6a 0xf0c11b8b428c57 0xaa415885ce9207) (w 0x81e103825c926b 0x25de3d781e70f51 0x11ce23e84730d21 0x33624c8c1c715cd))) (q (q (w 0x1cdc39649cd8b06 0x174160823093df 0x7346a883ad035a 0x239c6a888c49433) (w 0x160c50c4a21919a 0x1eb440f85369433 0x1eb60e785b48a6f 0x1cba40fc5830ec9)) (q (w 0x1c1a66cc3ad0e7a 0x1be43834d818c7a 0x7ac1b483109b1b 0xd9c0f783109b2b) (w 0x36061b68d809b6f 0x10826e1c2371861 0x10826e2c607096a 0x18443564e418c0e)))) (q (q (q (w 0x354c2f14e998c86 0x3a7e1af8d8c9aa7 0x178210ec21d0f49 0x846804ea18456) (w 0x11c423c868a8043 0x7941b383109a03 0x32b637e8cac9d4b 0x1c6c23c86fb0861)) (q (w 0xa0c1244eab8e3a 0x3ace330871c9d5f 0x1fe2692c5fd1a49 0x172275bc52d0a42) (w 0x1e92321c6430c22 0x1c1275cc3870722 0x1741184ebb8d72 0x6b4247873080bb))) (q (q (w 0x3b0622886929d7f 0x143c29b845513f9 0x3b0421849fd88e6 0x31cc2e74ec198f2) (w 0x31ce35e82fd05f6 0xc42763c1e1065d 0x174a1b8c1e506e2 0x11c13c4ec98422)) (q (w 0x2be60238af884f3 0x2df21c0c0470701 0x11c5b04b7d808e 0x2b660238ad896c3) (w 0x310262bc04718ad 0x11c0084c41808e 0x5e02380168023 0x346200dc0470035))))) (q (q (q (q (w 0x11c6e74d19808e 0x389e0238e269b9f 0x387a6fec0471bf9 0x11c66a4e1f808e) (w 0x11e0238e7e99ab 0x39fe37c82ff10c9 0xcd2765c01110d1 0xe2c3d44ecd823a)) (q (w 0x4400d88549d9f 0x3b4e00d88189da3 0x3b56254849d1949 0x4400d801710c1) (w 0x3b6604084229daf 0x3b2e00d80171d95 0x3b6e008801b0ff9 0x17026f6c3af1bd9))) (q (q (w 0xebc13c4edd8b6e 0x3b8607489649dbf 0x10a771c04f1c35 0x1ae41844ee5811e) (w 0x4400b8ed29dcf 0xd741b387a89da7 0x3bae1b788c89dd3 0x170a776c1c71139)) (q (w 0x3a44bc4eef8b6e 0x3bce1d786769de3 0x375277ac6570e5d 0x2f3c1994ef78c36) (w 0x2df45604bcf83c2 0x9e2560c3ab15b2 0x9e277cc2e505d6 0x144277dc3a90746)))) (q (q (q (w 0x1224394451185f2 0x29d277ec411090e 0x5c00e4eff8cae 0x2b22780c0110036) (w 0x186c3554ac98596 0x5c76d4f03896a 0x3b4600b8ed09db7 0x2a1a782c2df1381)) (q (w 0xcba783c8610c1e 0x88c7664f09844a 0x45c08e88669d9b 0x3c3633087189e17) (w 0x2bd671b8af50c05 0x199e38c86670785 0x2dde77d8b7704f1 0x1a3271bcccd0785))) (q (q (w 0xa140fa4f0f8cc2 0x26e2142c30d0616 0x238a788c11d022e 0x75c0214f1381c6) (w 0x235a78ac5c903af 0xfcc5434f1781c6 0x3c6e39d8a829e33 0x302278ece4d0355)) (q (w 0x14f448e4a6394c6 0x37d66fa82789e3f 0x16d25d1c0ef1745 0x3c8e3a08f218976) (w 0x32aa792c5811239 0x19645fb4cab80ea 0xf1e16f83c697ef 0x24ae30784091255)))))) (q (q (q (q (q (w 0x3c9e30c87430de5 0x10a259acb351765 0x35f4219848107e2 0x3cae3ee88629e53) (w 0x3c3a718c2331c61 0x37046874f2d999a 0x1c6237ec6fd05fe 0x29546e0c3210d72)) (q (w 0xba46554f2f8f96 0x197410a85ce9957 0x3a5e31b8e969e63 0x6a799c73f1505) (w 0x1a3279ac53d0a96 0x1cc279bc69308ea 0x15347284f398cf2 0x35066a08c569e77))) (q (q (w 0x1d3277ccef91ba9 0x152c78f4f3d8cea 0x19141f285c89e3f 0x15d42bf891c9e7f) (w 0x38de1c98e369e83 0x1cc27a1c2d11e1d 0x17227a2c1ad1c9a 0x3d1e30a81fd07da)) (q (w 0x24727a4c1491371 0x75c7a34f4b8952 0x30c20ebc1fd07da 0x2f9c1ec4dd79bae) (w 0x97c15b823297cf 0x1ee41e64f4784c6 0x2aea7a6c5311d06 0x3ae27a7c52d0a42)))) (q (q (q (w 0xea419b4eb98ea2 0x3d4e25586ac9ea3 0x26327aacde31ba9 0x39427abc6e50dd2) (w 0x160c3c04e518b06 0xfd472f4781839a 0x160c6ed4e5f87f6 0x85c6fd4f59839a)) (q (w 0x3d6e05680c69bf7 0xb8e17482e304f1 0x1c7a7aec5bd0d19 0x152448e4f5f859e) (w 0xb443464f618a76 0x3b3e1c28ece9ec7 0x57a7b2c3951b91 0x3bec19b415f82c2))) (q (q (w 0x3d9e35c8b8882c3 0x9227b4cae9097d 0x1e7c7b44f6b8596 0x7ac2e0883f106a) (w 0x24627b4c2f90b6e 0x19b4355437186e2 0x254c2fc89e89edb 0x307e60f8d389edf)) (q (w 0x34e64f885f513d1 0x1e7442387fb097d 0x16dc3e187c7106e 0x18aa7b8c2f903d6) (w 0x2802315cae914aa 0x19c2114f738d96 0x3a6625a8e989eeb 0x3dde4ff85ef13f1))))) (q (q (q (q (w 0x24aa7b6c49f1ed9 0x3dc4746492b80f2 0x3b727b8c38f0bda 0x2b6c5c54edd8bda) (w 0xbf417d8c549ef3 0x1c5c1c48bec98ab 0xe9c76f4f7b8e36 0x2e960d78ba4874f)) (q (w 0x376276fcefb0359 0xaec1794bf597ea 0x3ba215dc0c90182 0x2eac5a14f7d8012) (w 0x2eae1c5820b169a 0x23c27bfc62f0d1d 0x8a47a84f8195e2 0x3a0e17c8e829ea3))) (q (q (w 0x3ba251dca3b0989 0x196c17a4f8385a2 0x12b404b846c85eb 0x154632683e50aa2) (w 0x2c3a326c1e50611 0x3de45ae4b0f837e 0x3e1628c815a9ef3 0xbe41c78ec50615)) (q (w 0x325601d8c949f0f 0x27a09cc2b70271 0x184479f409f88d6 0x35263038d489e7f) (w 0x2692688c7371a21 0x1b8465749a58bda 0x13363a084cc995f 0x207a7c4c6d71b35)))) (q (q (q (w 0x73461c481f839e 0x394e3718e529873 0x3a627c5c7431bb5 0xa0c6704e998e82) (w 0x3a4636f8e9099c3 0x29323e6c5e90f99 0x1b9c7464a4d8dbe 0x3b263738ec89d1b)) (q (w 0x37d25fec6df17f9 0x1d0c7ac4df596fa 0x3cc63738f309eb3 0x2b020ebc07f03ad) (w 0x188c74b4ac18672 0x2ab63118aac9d2f 0x18aa72fc3d11cbd 0x189417a462b8dbe))) (q (q (w 0x248e74c892285eb 0x4aa4dac2151369 0x17b47b4412b8bda 0xe5e1cb86fc9d33) (w 0x2fd237ecf590f01 0x7ac25f47818bd2 0x1a962f886a4897f 0x3b021e8c3d11d55)) (q (w 0x32144fe4bf5879e 0x3aae36f8f7a93fb 0x2e82655c1cb1955 0x1b9c4da4ba186ea) (w 0xe5e3718396936b 0xf4237ec73b0df9 0x32145fa43d199de 0xf561ea87b497eb)))))))))) (q (q (q (q (q (q (w 0x1a8a642c3db1c5d 0x3b741ed862f1c06 0x38be53f8e8c99df 0x3b06574879d097d) (w 0x1a32792c5771e49 0x30945bb428b8516 0x12740084c259df6 0x9dc3344f698952)) (q (w 0x19a60a681a884ef 0x8b27bdc1e90619 0x181c6a48f6d056e 0x3db62bf8556845b) (w 0x3ce27bccf790789 0x232279cc591075e 0x7342d840e381c6 0x3dd61f98f749f1b))) (q (q (w 0x36b27c7c5b71419 0x1a561c786650d2a 0x24bc4aa85eb12ad 0x3e462bb85ae925f) (w 0x2842702c49d1c09 0x25ca7c9ca050bd6 0x27aa7cac9710bd6 0x17ac4984a9f953e)) (q (w 0x6c47a4f97925a 0x251433585de9f33 0x31747bb4f9b83c2 0x2bd61638af498bb) (w 0x33827bbc0ff1ca5 0x7c44684ce186ba 0x21f27cecdb70622 0x13ec3c1487d959a)))) (q (q (q (w 0x3e863b587a89f3f 0xcca01ec03d09bd 0x12dc3d64fa383c2 0xf147c183c88f5b) (w 0x3c327d2c7e31f07 0x33540604fa78726 0x3e7a0cbc14d032e 0x2b40d64fa98a02)) (q (w 0x170a7d6c5811f57 0x99c1d04faf87c2 0xe8615c827884cf 0x2612272c4e50275) (w 0xb643f14fb18d8e 0x15142a688d29f67 0x3ede1ec8a869f6b 0x65a301caf50c05))) (q (q (w 0x3e720cbc08f039a 0xef47ce4af59dd2 0x3ecc1e543bd8726 0x9947744fb3878a) (w 0x3de27d2cfa51f66 0xbec1854fb3872a 0x3eee25b84289f73 0x2e727dec0f110d1)) (q (w 0x3c44dc4b9d81e2 0x3f062528de69f7f 0xd9c188827d0795 0xe340db826e9f87) (w 0x3f1e363896a9f8b 0x6a7e4c4ff13e5 0xbe46d44fcb82a2 0xcdc39285de9f9b))))) (q (q (q (q (w 0xec01a80c09f9f 0xe6c1058b428077 0xb7416f88a49fa3 0x3f5605380c09fa7) (w 0x3f5e22c8485002d 0xc427ecc1eb0b81 0x34725e1c8911786 0x2c841884d1d8f56)) (q (w 0x3b142214b218492 0xae574802a9d8b 0x335e18882fd19ad 0xec6134826d0761) (w 0x1e7c3b180211cd1 0x7ac74c8edd107e 0x8610882f90bda 0xc42442c3db1109))) (q (q (w 0x15d47044e239c46 0x3f6e64a80c29d33 0x3e27eec49f084d 0x12a42d54fdf81a2) (w 0x2ef65de8e8a9fc3 0xf8279ec57f1e79 0x2d7c56c4fe388a2 0x3f9e16683c89fcb)) (q (w 0x3b727f4c06d0eb1 0x2b41dc4feb8c5e 0x3b7411b81da9fdb 0x3f9e1c98fe69fdf) (w 0x3daa173c2e704f1 0x6fc46b4f6b80ce 0xf1416c8ece9fe3 0x335c4484ff38796)))) (q (q (q (w 0x29d266bc1eb0886 0x1ab21fac65b07ea 0x12840ac4ff58596 0x12862508f5a82b3) (w 0x24d27adc10f1ca5 0x1642104ff78d7a 0x47419b4ff98852 0x398e1b48e629ff7)) (q (w 0x3ff624f84ab0021 0xcba7fdc22b1ff5 0x28127ffc2250672 0x3762010ca110042) (w 0x1ec251dc5ed1476 0x2522800c2e10eaa 0x2e324a4c963071e 0x3f644fd4b8d9122))) (q (q (w 0x101430785e09fb3 0x40161b58b64a007 0x1bcc803c3290e59 0x15ec66950098af6) (w 0x403628489ed2017 0x1414807c6c71395 0x403450b900b13da 0x403650f89dd140e)) (q (w 0x403e282900f142d 0x21d437650118a12 0x27ec2f58b9510eb 0x1b344ba8a1b0da2) (w 0x1b6428389cb0daa 0x30d2809c6290c46 0x285c39d857b200e 0x185c33d5013a026)))))) (q (q (q (q (q (w 0x1cb439483ab0912 0x15ec39d86f309da 0x17ac61b8a74a02b 0x7741f986d113f6) (w 0x285c36c85071396 0x40444f69013202a 0x287c4c789dd0c4a 0x2e52806d00d0b96)) (q (w 0x25d2808c6230c52 0x141c50b501386d6 0x406628389caa02f 0x404a80dc66d0bb9) (w 0x6dc5b250138d92 0x18a43119013072a 0x226448050139436 0x405e80b901da026))) (q (q (w 0x281c2f586d113f5 0x22545708cd30dda 0x1b5c31286290e32 0x13bc0908901072a) (w 0x407450b90171396 0x405e4c789dd201a 0x405c80cc6cd2031 0x407e3618a16a03b)) (q (w 0x407a80bd017203a 0xe548025019a032 0x40764ba9005836e 0x272a809d0192025) (w 0x285c80e85070daa 0x188c80c8a1b2026 0x405c2be89010c52 0xcc2480c9dd201a)))) (q (q (q (w 0x14244f6500d8242 0x24044f6900f1202 0x403e30585dc9203 0x1672809cc790b39) (w 0x82c13a50178ac2 0x27d43a18a2484eb 0x40763438b94a033 0x1d8c52a888d0e32)) (q (w 0xbe41858f870f6a 0x16b27c3c6e30dea 0x22a80fc5770a72 0x7bc17a445788ae) (w 0x18c42fb868ca043 0xe6c10a8dd6a047 0x1b8c7254dd78dc6 0x171e2fb85c69c97))) (q (q (w 0x55a812c7371b21 0x64406a835502d2 0xa6c0b3804286ab 0x10641ec826d053a) (w 0x13b469486510826 0x6441aa870f0d96 0x10dc70684ef01aa 0x16ac25a893d0b5e)) (q (w 0x1e0c27d89e30a76 0xa6e795868e82cf 0x13ba0b3c6c302cd 0x14044e18e0d0322) (w 0x194629d85af02ce 0x19440b3c50702cd 0x74c2d746518d9a 0x37a706c5ab096e))))) (q (w 0x29fc51f4f2b8fba 0x40a61b48910a04f 0x234c4e186db1e09 0x6bc1aa816909de) (w 0x2ae44e788af0b5e 0x12d43658c5b0a36 0x16ac25b86cd0f06 0xb4c1670a76)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,314474552710761668426156384304),(4,1823994134176776196),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,628943061603883831368224251945),(21,1022569606016082725675769102377),(23,7674638256168252850309),(28,4624934140076169162931527503552660),(29,7674732831760427630725),(30,990909029164556421),(35,9408911456361258516642),(36,10846928735012546469897),(39,108203214755541699262603271),(46,1035923583082487951),(79,130302598054029),(90,871539107576435612249766371343),(102,38388006967746290856157237),(105,8191075032088595030158),(111,175930383761439),(113,756690505009790997),(125,116560313417877),(126,13208364209366676987945),(137,1491011),(149,292187098531873319065309487142),(156,126455716831369),(168,999920078253432979),(172,1044962121035686024),(175,708130115659372115451963482134),(176,6752283041383941660822),(179,9445872500154973249621),(180,9445872500154973249725),(181,1387137825643929620),(201,2393557084698662332589892580884502),(203,557121078272726585324201902213),(205,126035018231857714196570165),(234,1013406683718885509),(235,9298240002965606924421),(236,13208413748962578186278),(237,13208413752811003355174),(238,140202833797318),(239,108312969494662),(249,10773132750418941878276),(250,10773348923201055662084),(256,8707908163811694452869),(257,810742502202318980),(258,101553310987325458780332041),(259,4706083583113257583045430704406660),(268,10846928735012546469894),(269,262474118076930293647676858374),(270,262474118076966323544475885574),(275,127558852354183),(278,77380144826425120776323206),(279,1144045712428351662),(280,1035923583082487942),(281,1035927981531652230),(288,15101255887),(295,63477898215840277688793395428265082942),(299,14429773959),(307,311992928758686608703401328670),(311,3210012724991399206944),(314,2150098843603716459575852614696964),(315,311994441502579288907440308268),(316,102266259734690),(322,762659319474213650280250245124),(325,111225344864159680141066285),(327,130870204740245898366582796),(328,8523422683936004055175),(332,1144046262788341966),(333,11843318662559812943920),(338,86441664311034065799340054),(341,11437512780695877312527),(343,120960574922900),(346,128452426897000134244352014),(349,594274089346039146732810502280),(363,175925887344657),(369,837766848812695697),(371,8892168410377017901201),(378,279808000370424893023302664236),(379,1711437685778645052),(385,14646976032994075500562),(398,1396149973036613654),(402,2810177),(403,139652204838999),(424,124826092160020613624643610),(427,175926021685277),(440,51177427936563469212387985891740778502),(444,307041168527758110209454997532),(448,1139514621251829917),(459,4685968444562810036279),(464,860289795288826018),(467,1148522919883980959),(472,105015575683230),(474,139650796011678),(476,66800826099900788803485832),(478,51177853966212741009640274432440303622),(483,309519165702405850142901272593),(486,1711436585126035509),(488,1010274529158647972564272996414),(489,8523364128893101547655),(490,93393873465262491872837670),(491,887298196832829572),(492,896305396087570564),(496,1459212463857246212),(504,1026937276964839556),(506,886400735609443500039659511887),(510,1468220762757849094),(520,1035945575865442438),(525,128107534270601),(536,15053020595190753755202),(538,923326993851793540),(540,1157565306396729494),(541,932334193106534532),(543,108203399286036679835312166),(544,986377388634980484),(545,11363649245956354228265),(546,119860593524899),(555,9887945740058032709636),(558,9445818464106941358256),(569,13577312602189103489072),(592,7637744768021773295752),(601,72845344589573134576918664),(607,7261835529744121302002566739337220),(609,11363649242107861958661),(610,13577312604388730732585),(612,13208440776058035019846),(614,9335137996365679403184),(626,10330604571072852557832),(627,1711436585126027349),(638,940932357460450251106844975108),(641,123159665344633),(648,1396163716932083743),(667,2515281263158786803703400460992540),(672,1139531116677685405),(680,1139536613564719249),(681,1135030266232471708),(683,1153045214564835488),(717,4686035998005652791334),(738,175925014814737),(739,107598567396306944564469796),(746,108203546823956623799140390),(747,9445881511752878506183),(748,13134617768217465888836),(749,131404995559591),(767,77078319244940828349309135),(769,76775645023141754001875113),(784,1153061707440382111),(789,124826276857169123925016614),(790,1328620168083259436),(799,13429734148748914294828),(800,13429788193594314162220),(801,1139543212245418148),(806,11363464594523139973161),(807,1135039063399366828),(808,9445872500154973249695),(809,557135889458790364289495687303),(810,1135037413527748780),(819,520012275326686678888326205888518318178364),(820,67103463518288104782012566),(827,1148544913472209071),(829,1080995317645164718),(830,1144046262788145326),(831,1035932930072174726),(832,1144045712428294318),(842,4685936917164583174191),(847,9482774990001538523286),(850,943345977416598017031696850985),(861,63140865368410444705342629295335899156),(864,1121523315238158504),(894,9408961000358024568989),(895,10920940922624901677063),(910,1720444884026638398),(911,4685968442362444513312),(912,62871706577752443885592712),(922,1148557009375576286),(933,77078319276465475716628670),(934,1148557009174143198),(935,1396185707164516383),(936,1787965337157812228),(937,123159530176599),(938,1751958533056086060),(939,3318039),(940,1842008532686258180),(941,9445881507353287975057),(942,15385147558008749203476),(943,1616862088905768998),(944,3514653),(945,3547445),(946,77077913344508114605703313),(947,3252489),(948,3318025),(949,3318029),(950,3318031),(951,3547409),(952,139104864895060),(955,3449113),(956,3514649),(957,3547417),(959,3318043),(960,34156213174254881670037540),(961,16979525716),(962,3547421),(963,35665599345142918407258143),(964,3547423),(966,3252517),(969,3252519),(970,252559716987521837668862312452),(973,3449129),(974,3481897),(975,3547433),(976,1769972931565568044),(977,14352044320389790793794),(978,1783483730447679532),(979,14499618272979467206722),(980,1819512527466643500),(981,1842030525603495980),(982,1153045214430224529),(983,14942340130748496445506),(985,123709487833223),(987,8892402627796626415665),(988,3121461),(991,1153045214430232721),(992,2924855),(994,3137847),(997,3547447),(998,13245334270803194994789),(999,16644735073),(1000,11843278096073809510408),(1006,3547457),(1007,3187015),(1009,1819524075560099884),(1010,257522057164172478927826354196),(1011,3318085),(1013,3252551),(1015,3318087),(1016,3318105),(1017,175928370511920),(1018,11437512783995016241190),(1019,3318111),(1020,14610298737421724516418),(1021,107598235323386772274356229),(1022,756685010740740136),(1023,1026900988382969956),(1026,954843394345042004),(1027,3416405),(1028,3449173),(1029,3514709),(1031,11437512780696078565398),(1033,123159665344608),(1034,140754603065407),(1035,1013431976714674336),(1036,1134987379439861884),(1038,4464580473187998277652),(1039,9408924968811890991249),(1040,12950091770787864870978),(1042,1143994578694602878),(1043,1080944183911415920),(1046,2292179711696774801765023678332960),(1047,3514721),(1048,963850593599782998),(1051,3416421),(1052,3449189),(1053,3481957),(1054,127558852092039),(1056,314468205850073573737623715848),(1058,3449191),(1059,3481959),(1062,7261870196599025378302320429162534),(1065,14462751817976295047214),(1066,819735405523927094),(1067,37783433377473434231472176),(1071,3481969),(1072,1035908187637710950),(1074,15237560108916392214578),(1075,1008886589873487968),(1076,810728206269186100),(1077,657604719426961424),(1078,4523257148708035489744430301577248),(1079,38388006967746293205008422),(1082,209465086230632),(1083,1860056471401062438),(1086,126034501659974902867107860),(1087,4464643547772372779040),(1089,72845455256526777146785932),(1090,107601666449312979251273769),(1095,314473646385435442613838397520),(1096,126034354072493372836585513),(1100,123709488029855),(1104,563017030140674077),(1105,4686017987454964072479),(1110,138548934582325),(1117,1711436585126060123),(1127,14899929295),(1128,51177427936563469212387987540404125700),(1135,1711436585125765173),(1140,572017632325533727),(1146,711649014467035166),(1152,7181353014),(1153,6491138631658490816576476275875877),(1158,4686036011203080773682),(1160,4686017987455769378847),(1162,4464580473187998097437),(1164,51177427936563469212387987541813526534),(1166,1117012568181407864),(1167,563012082002665504),(1169,76473450466227646140825776),(1171,114861087508177387602452557),(1173,8523422699328428482695),(1175,1035953269896061033),(1178,108203214755541699262930991),(1179,1116968032187777040),(1181,9150242661430939549736),(1183,118210788761747),(1185,38387564200851427920691238),(1188,1144014372185038888),(1190,10957852425724613115940),(1197,855784546662424726),(1204,1085493419378278533),(1211,17614319690372888063741565640026431525),(1216,100616455241791),(1217,11843372695856515293204),(1224,4464643552723128008721),(1230,4612068853535994019869),(1232,4612194980714644938793),(1234,13134545706772720951337),(1236,77380144857964065217847501),(1238,175925887426591),(1239,959367336615452819),(1240,572010483016966175),(1242,108210298305266000844955695),(1244,1116972980930379896),(1246,4464643547772507095072),(1248,36574359943347429515198493),(1254,1148557008301383839),(1263,2150158270771006118243477641109550),(1271,1148557008301703358),(1278,61147003104702867452716371966354128924),(1284,1441220606745362485),(1290,14093884498193834369118),(1292,631418941572030865646854316182),(1294,4686036011203080994878),(1296,50176177573767325092659228),(1303,1441184869798633501),(1304,828761848849604741),(1305,6936804533563372576901),(1306,14093884498194169839678),(1307,14093884498192558907423),(1308,136354877857879),(1309,34156139364759487774007332),(1310,1387155418501308469),(1311,1387155418501275701),(1312,140202162643142),(1313,3383639),(1314,3383607),(1315,2547993),(1316,3416445),(1317,7564052382712138514580),(1318,14093884498193834369086),(1319,1860056471401062422),(1320,11437512784544503603222),(1321,1085495068646211720),(1322,3383679),(1323,3137917),(1324,314474553264204533479919493149),(1325,4686035995259021262879),(1326,56826191963905616159858828),(1327,123709488226454),(1328,1261054626854256648),(1329,13614260143428863828028),(1330,309521886228302930912586989648),(1331,1387141674136125469),(1332,169328347856925),(1333,169330361147421),(1334,136897519493157),(1335,16711122996),(1336,8744711522236567945300),(1337,12147720312),(1338,108203214782563847118823494),(1339,210564597858408),(1340,3121473),(1341,1441184868859117585),(1342,111225640025578959729721392),(1343,2548021),(1344,1153061708514517182),(1345,140754199969961),(1346,1148519072331456662),(1347,1044962120432017577),(1348,127558852731046),(1349,2629941),(1350,15503909014),(1351,123709487833238),(1352,122060220391559),(1353,140202162249863),(1354,1720444884831944759),(1355,140754199945385),(1356,1148541614467235975),(1357,1026940575633997924),(1358,4686035995257209282592),(1359,8486529217774857560160),(1360,2535603293493525574025291447631910),(1361,2629943),(1362,4685720720192743718944),(1363,1445688469291827220),(1364,18740564052032768300023828),(1365,136905372737720),(1366,279807395833728110513388732462),(1367,1387138925356941332),(1368,2576175540341064627155385100779568),(1369,3023207),(1370,9335137994716412084412),(1371,77380587498732843845845076),(1373,262470492037476332793191841836),(1374,968375087236718727),(1375,968383332164452484),(1376,631407152995754114171500994708),(1377,1085491218543353992),(1378,107598567378292548068548676),(1379,139654620700759),(1380,175934679687200),(1381,127557107761288),(1382,3416373),(1383,9445872508950931939516),(1384,9445872508949925167261),(1385,4686036006802551136309),(1386,14429634695),(1387,117111746961555),(1388,1148522920622260386),(1389,3137857),(1390,210560637861920),(1391,169878573416480),(1392,3449209),(1393,8855473082259450224692),(1394,176479737397352),(1395,36574359983907864647565329),(1396,3383655),(1397,14093884494344469831742),(1398,77380587593335931865440464),(1399,9445872500154973159629),(1400,139650191056927),(1401,37783433354932895502188564),(1402,8194856082979735404881305390972934),(1403,77380144857964063808397509),(1404,9445746390018014355616),(1405,38388006967746290587664416),(1406,11400619296397084475414),(1407,36572293687334791498874900),(1408,703187724824897537175839735820),(1409,101166009729078),(1410,38388006967746290587762736),(1411,8302025743298779676831),(1412,855787295844065437),(1413,1391681012522254396),(1414,37783433282875301464145940),(1415,34155880916661280966942740),(1416,136903559659604),(1417,136904701436001),(1418,117111746961556),(1419,1445688469291941908),(1420,6491004971315137190306890821271612),(1421,3456759802610970293228846919682433648594952196),(1422,108205022599511867673821254),(1423,4686035995257343541280),(1424,257509664014224383754369138696),(1425,34155880916661281571020838),(1426,31434358922440823179313160),(1427,238057085599776),(1428,101717040857129),(1429,13540387581146570522690),(1430,2271904730338006202848682145497134),(1431,7221260807318735326679160785797124),(1432,38387896201690914952200230),(1433,136353804632183),(1434,7708197100478707265419444872773700),(1435,1724948484660625468),(1436,1387141674270367780),(1437,11990861078954968186946),(1438,13134635782615975370788),(1439,1441221703438303264),(1440,7708197100478707265419444872511524),(1441,11437512784544503603238),(1442,1396185707164639270),(1443,1153045214430617760),(1444,628940642055360348704992313486),(1445,11437512784544772055078),(1446,10920981453922841731110),(1447,1711437685778645084),(1448,125908847075476),(1449,1387177410411552821),(1450,8855464076159572877366),(1451,8855400994427634491478),(1452,77380144799411770892746909),(1453,1711436586065559597),(1454,2287666510258040471572),(1455,9445818464106941382829),(1456,633901471333153050184327495884),(1457,139654687866980),(1458,4612235516959716245536),(1459,4612235516959112167456),(1460,1711436586065731629),(1461,14020088513050473570349),(1462,63478344428853673977804474937690783793),(1463,8117414155484147056661),(1464,4219251282054889275498432847478918),(1465,98966516178965),(1466,940942028867029693286547226677),(1467,4503148070659668846165739286274198),(1468,8892402627796626964589),(1469,14020088513049064480837),(1470,851279847053607069),(1471,4685743240939995267094),(1472,999920078253449373),(1473,1148538865956675741),(1474,1387155418031472676),(1475,1121500773102297238),(1476,14093884496544566927422),(1477,1720444882952634419),(1478,257522056057331805708100116512),(1479,122060220457095),(1480,1148548761561579679),(1481,139654687866964),(1482,1711436586065690677),(1483,1148548761762848927),(1484,1157562006184059030),(1485,35665599345142918407307296),(1486,66498779238544706425299091),(1487,1711436584052031539),(1488,1878069769794920477),(1489,815238954265788563),(1490,175934679556156),(1491,15790975927630359339028),(1492,1121524414547886164),(1493,35667481097686021503836201),(1494,66499000599473590939918484),(1495,2287666510258040504352),(1496,1720444885033213983),(1497,14020088513050473963612),(1498,14093884498194169839647),(1499,314474553079800153585719427120),(1500,139652339056725),(1501,117661972725812),(1502,26296424243129542303432724),(1503,2287643989510319243286),(1504,138552828133500),(1505,69292256807204661012440982612533911588),(1506,136904230830164),(1507,175930249445405),(1508,136904231796832),(1509,13134568226422339821604),(1510,38388007003775639509983263),(1511,963871487609299102),(1512,14093884496544566927454),(1513,1013418780964036744),(1514,3137895),(1515,66497856833787026402869393),(1516,3121509),(1517,1607853794636169276),(1518,123709488226502),(1519,123709756727494),(1520,118210789040275),(1521,9150553435095270719608),(1522,1153061707440439455),(1523,7342632904284024488068),(1524,5192920848324896149781944565596316),(1525,14093884496545103724606),(1526,314470321470415540720478142508),(1527,2393604140929220610521119093817382),(1528,8855464075059792781364),(1529,9372026978707803414633),(1530,8276134276314787336632057165553712),(1531,886403456061535570322036416582),(1532,1153045214430601376),(1533,1153060607928934560),(1534,14093884496543895789647),(1535,703177750965524787600768081940),(1536,9445746393866908729503),(1537,9445818456958974943392),(1538,9445746390018416705693),(1539,9445746396066401747101),(1540,14020088513050473963580),(1541,140202833797255),(1542,1153058409979633848),(1543,1121528813870391480),(1544,101167351193623),(1545,13134969046789310423076),(1546,846777897163235461),(1547,8855473099851636269140),(1548,309519165813126866775161995317),(1549,9445818464106740195504),(1550,1148541614467629206),(1551,1080989266169765993),(1552,1040432681274491015),(1553,8301827554674377605256),(1554,4503148070054836992469201363058833),(1555,614081130122138649675026276472),(1556,1720444884831887391),(1557,14020088513048594579485),(1558,1153045214563803169),(1559,131403989049519),(1560,108203214782563847118823462),(1561,1044962121102721159),(1562,140202833797270),(1563,197370458325096),(1564,8302003224201131188381),(1565,140202631618623),(1566,131951059410985),(1567,101167352037439),(1568,9408668240540165488790),(1569,122060220391571),(1570,1711437685778513980),(1571,8781650092015765151889),(1572,1085494518889906311),(1573,1013417678029783111),(1574,14093884498194169970750),(1575,1135033560404377661),(1576,140754602934335),(1577,93701196901639459355156502),(1578,32702415023542671729326757736682542253991788879876),(1579,77380661294708645384437919),(1580,8855464076159304409142),(1581,8855464092651978825812),(1582,1080990369707925609),(1583,98966516506685),(1584,9445818456959444811983),(1585,3210003715043230998548),(1586,10920940921525658525704),(1587,14094388902452215595070),(1588,2213848007116409045024),(1589,1720444882952609847),(1590,1747442840008957956),(1591,2535581006945598197911547837489184),(1592,126035128867289459990429732),(1593,3991994022093203360272889059534160422334963716),(1594,10921224649951651635236),(1595,1787965339640979460),(1596,123314603042287727034376258),(1597,64079746868077093224218708),(1598,123709487833235),(1599,115463853326544816277217311),(1600,1441214007192395808),(1601,136353669718100),(1602,12544781373947744239636),(1603,127008694296791),(1604,968361341395042451),(1605,968373436358566035),(1606,1396180759832092691),(1607,1117018059497611305),(1608,1153061706769350815),(1609,77078171589914098054824056),(1610,108313439338637),(1611,122060220588191),(1612,108202698242201285109932073),(1613,17114521807),(1614,9150589481488032718968),(1615,118211393142943),(1616,14430101663),(1617,7261716721353888740840251425882213),(1618,1144034165945630846),(1619,113945870734198511432958029),(1620,572023680109248543),(1621,6383334645262242160775),(1622,14093884494344268242975),(1623,1720444884026613847),(1624,11437512784544503578655),(1625,1013430876867518624),(1626,115758115495227372037423126),(1627,13023973324872827199510),(1628,107599010140684363347304516),(1629,13135216812939207835715),(1630,208924121587772),(1631,14020097521898996146236),(1632,940910600596194861120471334972),(1633,14429708423),(1634,208915598639163),(1635,1711436584052023325),(1636,9150553421901131186296),(1637,1482849),(1638,14093884496544902029359),(1639,118210789040287),(1640,209461126332464),(1641,15503966423),(1642,1013429776952729733),(1643,69292256519968721237301196279978991622),(1644,77077913403056559163367583),(1645,113945944440104512735600681),(1646,1396146124343336982),(1647,1819512527466668073),(1648,307042983687456032970898808878),(1649,36574359961389869128499268),(1650,1459212464192790532),(1651,9371914354632258617446),(1652,77380661380308928101482672),(1653,13134568226422474448964),(1654,421967749342159459622661963987299036446724),(1655,3969881134529877421745685483828732001161388068),(1656,12147720276),(1657,130857454854359),(1658,132507124949207),(1659,140203907670231),(1660,1441221708136013856),(1661,940942028867007175288410374204),(1662,968378385771577503),(1663,1441220604194979871),(1664,13577312604388730724423),(1665,136900472635432),(1666,10920940921525859852293),(1667,136900472741928),(1668,9408924972110090526889),(1669,118207567093831),(1670,16979918888),(1671,14093884494345342009403),(1672,1148557009375469775),(1673,72845418376549429549342860),(1674,68916704534140921744228452),(1675,104465886789671),(1676,8043748802220791185540),(1677,2271899778577775274351287710793772),(1678,277332120402588641210264829996),(1679,117109263630376),(1680,981902380337037398),(1681,4219251282054889266484086431613062),(1682,1148550411634647238),(1683,9150584977886995841144),(1684,14899929223),(1685,118210789040263),(1686,14429905031),(1687,77078171670978891816689784),(1688,210560637960224),(1689,11275083816),(1690,5152328797761643523430703074508974),(1691,15237582629114894598206),(1692,8855464099249048592480),(1693,122060219670551),(1694,1044962121573073032),(1695,1085494518219407496),(1696,9445881505701604638879),(1697,122408425186410819356295234),(1698,1724943532630138899),(1699,119688342092277903713206338),(1700,132506654990502),(1701,14093884496544365264951),(1702,8228216247351033626654),(1703,3136225748696426758176),(1704,1148518521434792086),(1705,945856316234855744563084771390),(1706,15237582630764162039870),(1707,1441220604396478496),(1708,1932061833804546056),(1709,1400637077774827528),(1710,1148536114828992671),(1711,1860056473481756727),(1712,9297978721614351212598),(1713,72845455265533976401526924),(1714,139652204839009),(1715,116560447152182),(1716,138552693194849),(1717,1080983771162443888),(1718,131955623329889),(1719,117662039179350),(1720,127557107327109),(1721,126458065109089),(1722,1711436585126035547),(1723,209460992016416),(1724,1044949476047986823),(1725,1044948926292172936),(1726,8560316187477793636484),(1727,1265581320588156950),(1728,1711436586065633325),(1729,8560329690579020873862),(1730,1085495066833854599),(1731,127557309087877),(1732,8560316187478465282246),(1733,31132127499066211769253919),(1734,1711436585125773371),(1735,1080995317645164735),(1736,9445881515601102094542),(1737,112713230590085),(1738,11363649242107258052628),(1739,122060220588167),(1740,68916594074382001775902852),(1741,14093884498194169970782),(1742,130857387729111),(1743,72845455265533977341075596),(1744,1153061708514058399),(1745,138555176222804),(1746,127557308579911),(1747,7261894955399589720474234757963808),(1748,1396180759362289695),(1749,1468220762757849127),(1750,1396172513025081391),(1751,93696104915636158038458375),(1752,16711123028),(1753,108203214755541699263078479),(1754,140202431144134),(1755,1387164214124453908),(1756,170427993604127),(1757,1121527164670107774),(1758,140204444623079),(1759,9445881507354093740240),(1760,945879886451055143739527192598),(1761,7261394825205866787613916289900581),(1762,1085494518890414276),(1763,1035950524204638342),(1764,14093884491596093440062),(1765,1121527164670107745),(1766,8486358059002946240680),(1767,9445881505702342918306),(1768,126036604683378749644513372),(1769,1035925232349929606),(1770,9445818463007429894320),(1771,314473646274736963223181254703),(1772,13134590746619634556964),(1773,1153054010859307168),(1774,3088695),(1775,563012082606710825),(1776,1387141674270367764),(1777,8744801651410431770822),(1778,1441182120549810207),(1779,981901280825409620),(1780,8302034746649542385821),(1781,8117288054694580748349),(1782,9445881516150320652447),(1783,1153054010859307228),(1784,120960574529669),(1785,1139543211977195740),(1786,77075699505508196780597405),(1787,1013431976714305681),(1788,1013431976714281105),(1789,17614360195764928077432756408097587204),(1790,631422264494694302494345109649),(1791,1071984270166909094),(1792,140203303690447),(1793,8818588628804915822788),(1794,1013430876330262687),(1795,136904633532500),(1796,1153061708514517214),(1797,9445881516150522241214),(1798,9445746397716004716700),(1799,1031438677165801605),(1800,11363577188362316300317),(1801,228706539716712),(1802,136904633532513),(1803,9445881514501254660255),(1804,262460819745340580137078677510),(1805,59488916131983744046680402108340305926),(1806,140754199961769),(1807,123709689569415),(1808,9445746397715132317841),(1809,1607818055877165076),(1810,14430101654),(1811,9445881514498435940514),(1812,9445746389465640984721),(1813,302093036513242585241462652948),(1814,1441221703773904944),(1815,11400551742402673942569),(1816,4665409825786960047547857780129925),(1817,1878034033519509524),(1818,35665599345142918205931542),(1819,115464222261428491102158895),(1820,1441185968370745361),(1821,1121523315238346888),(1822,108207678930658481849253958),(1823,1720444885033271351),(1824,1085494517749563588),(1825,14020088513050473963573),(1826,15385147558008279416877),(1827,2924865),(1828,127558852731015),(1829,1396185707164639263),(1830,131957436235919),(1831,8412679160296561352741),(1832,9445881507354093281437),(1833,1396185707164639254),(1834,1143976435209003075),(1835,1153045214430625887),(1836,1008926177124515936),(1837,9445872508952140120269),(1838,37783396506504934216425501),(1839,262474421489161483201370275844),(1840,108203214782563847118413862),(1841,1441185969176043549),(1842,122060220588179),(1843,1153061707440644159),(1844,11363649242107862130708),(1845,20771398479259925572409333558976823340),(1846,136351858475049),(1847,139653412757623),(1848,14094316844858177626215),(1849,954848888547090453),(1850,116558701961237),(1851,1693419988264558633),(1852,2150173130585465956269840052797468),(1853,933445177517486532621052477519),(1854,127548785221701),(1855,124826203092707527279206455),(1856,1400652473152299037),(1857,1387155418165714973),(1858,1441221703773716511),(1859,936857587298771077),(1860,990909029970133125),(1861,1396163717401862197),(1862,11437445230550093045801),(1863,11437445230550092947487),(1864,38388006967746293205024816),(1865,2576140873485828577022894038941727),(1866,4259615217133407037068699517697311712884391967),(1867,309519165997544756919495245870),(1868,9445881516150925041883),(1869,3099395315891592929286),(1870,11363649245956354154516),(1871,208915598770235),(1872,1044962120432017543),(1873,1387177408263913492),(1874,1387137825308483604),(1875,175926021586975),(1876,175930383663135),(1877,7748194942240954539450896461873196),(1878,1148548761293144223),(1879,89464532510089730620424200),(1880,1148548761964437694),(1881,14093884491595489198127),(1882,13134550210374361653293),(1883,119688268305299409180672066),(1884,262463237929012188374643032068),(1885,1711436585126035507),(1886,2150190453584401461496005454520324),(1887,77077212287150924137488534),(1888,8621046651157975999391358970568708),(1889,1842030525804879918),(1890,30527664611779644701933609),(1891,104465954168995),(1892,108202919607636518030991401),(1893,981897982156111924),(1894,7010591510957722427527),(1895,1819512527802261548),(1896,981897982156128310),(1897,1135026966690889852),(1898,1144038015041675390),(1899,1035947774888738918),(1900,936857587298934929),(1901,981897982156013608),(1902,13134568225872583925796),(1903,549700692145365843807275499662),(1904,819754093932625941),(1905,59488916131983744046680402108340305943),(1906,59243416400319521383055493),(1907,1387176309222187044),(1908,1819512527668027438),(1909,756690507694317608),(1910,85771570913308),(1911,13134550211474074664996),(1912,1080962874132307989),(1913,1148544913472086175),(1914,1153061707239112815),(1915,9445818463006959730857),(1916,633898146602654643768127725730),(1917,860288145685758111),(1918,9445881510102470025350),(1919,108207678930658481849278534),(1920,981897982155915292),(1921,9445818464106471358633),(1923,59848580340443732211957862),(1924,1040435979876753577),(1925,8264965591174996852832),(1926,115457101795695841719599151),(1927,111225861386506744799559727),(1928,9150409306713055330424),(1929,1116978477548609557),(1930,5111761501465224958596606862622853),(1931,1008892084881104917),(1932,1044962119425269831),(1933,1148554809278136489),(1934,594283460661206683532781674650),(1935,9150598491985956544632),(1936,9445818456959310102673),(1937,9335137992517052792977),(1938,9150598493085333971064),(1939,1121528813467402409),(1940,8560316187478397616260),(1941,238052790730783),(1942,7748791630851748451635522859499567),(1943,1072180900298019008480486547478),(1944,108203030288100962167349295),(1945,1139547610023395497),(1946,1013431426018943123),(1947,13577312604388730724400),(1948,140201625510047),(1949,9445872500154972758173),(1950,1148557008704381135),(1951,132506520756388),(1952,9408956494009484279928),(1953,13577375657532561621039),(1954,631421964071222995437049077910),(1955,574473698252265855907775185030),(1956,74959267587872811111186552),(1957,9150598490336890830968),(1958,4612172453919945277469),(1959,2535563671855448907461402672087084),(1960,1040432130981879958),(1961,9445818463007429730480),(1962,5192893615759873448195579746762928),(1963,126456051982423),(1964,9408961006405338521757),(1965,1396185709312139317),(1966,911158025127196121707256872997),(1967,38387453479833145385943057),(1968,9335169517714511872120),(1969,13577312605488510992431),(1970,14093884491596093440031),(1971,14093884491596093177907),(1972,123709689569413),(1973,10921269704093625294884),(1974,1153061707440578720),(1975,8412724196295184293984),(1976,314472437090649410864499040297),(1977,139104864895076),(1978,114362363207689),(1979,1396198906136027189),(1980,38386863039906499495460884),(1981,11363433067675876753413),(1982,262463237855265752722788368388),(1983,13577871053491706396720),(1984,1144014371513950262),(1985,122113314206249756928679968),(1986,1004404982089474194),(1987,314474553079592963810383011860),(1988,14093884498194371297374),(1989,1121528813467713696),(1990,77379554490089513994674333),(1991,1117019159478968419),(1992,9445746396616425996447),(1993,9371981942711529709673),(1994,8486529193585601749044),(1995,1035953269560516713),(1996,65894058146376852752597022),(1997,1085495069048594558),(1998,6247244631740855176926266120110086),(1999,16979525719),(2000,1211526577771626540),(2001,101167352012950),(2002,122113314269304002955354144),(2003,14093884496544902553647),(2004,2072663),(2005,67103020796430335752716433),(2006,68009715161141307633746065),(2007,7221340035481249591025552033349636),(2008,136901412159542),(2009,38386863030895450540728340),(2010,1139534415614607388),(2011,574474000446768720772995268740),(2012,1387141674538803220),(2013,1044958821762605192),(2014,64381941429492603098791988),(2015,74961259836229473207877752),(2016,68010121088617062100770900),(2017,11807303344999421444116),(2018,391846156621488159),(2019,136901277941812),(2020,136354475212887),(2021,8191345273908451582099),(2022,1396180759362314271),(2023,77682892794679635771441302),(2024,93696437024583479422476329),(2025,92368641335345),(2026,62870046294216368882516103),(2027,1076480171736342663),(2028,881482220727887451853708238889),(2029,515042602433362833698198765704),(2030,1085495067438268552),(2031,810733704968315012),(2032,1153045214564942029),(2033,1459226208289464324),(2034,5192928280801425499380663983726754),(2035,1441221702901375008),(2036,15089733899766565249030),(2037,13135149190224514719780),(2038,547232369144430752099806093448),(2039,7261984087989334016012984156299305),(2040,123155772080161),(2041,122113314206249756794478624),(2042,9445818463007429754929),(2043,108203214755541696914022447),(2044,127557309071495),(2045,1040435979809448071),(2046,132505782591621),(2047,1040435979809628329),(2048,277330607474187983474303238160),(2049,127008022798502),(2050,4686036011753104908319),(2051,9445881505702477226135),(2052,633902378322638640888633811095),(2053,140203236532439),(2054,968378385838825631),(2055,136905171460294),(2056,208915598762037),(2057,67797767473017683897890858555283095584),(2058,77078208514932941027475639),(2059,106389051208812818512216095),(2060,9482761497890326970464),(2061,1085495069048955078),(2062,114852565098909483380678705),(2063,8302021238599640678559),(2064,18777597042974118830673182014409449509),(2065,111225787599531549271654441),(2066,77078356133924276428062926),(2067,1400666217383387189),(2068,38387859353233814460817437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27544318b270e59 0x18bc16f88a30d26 0x1e0c62d81690e1e 0x22bc47b89cf0d96) (w 0x59c25a84b70d9a 0x16ac0d784930ca2 0x1d620b3c53b0b5e 0x5a62188101020a)) (q (w 0xeca045cfa10115 0x6dc44f4355858e 0x3e7c4f14651838e 0x2c9e27d88049573) (w 0x33aa782c5011249 0x10fc38c4f9f906e 0x155e2bc85569f43 0x3b5c1eb8d191b89))) (q (q (w 0x5c00d80111ad6 0x348427d8de6a057 0x38862bc8e20a05b 0x492817c57302cd) (w 0x2a3427690318afa 0x40d60058124a067 0xf5a81bc53f1705 0x27ba81cc1230236)) (q (w 0x370c2e049ef8af6 0x224c44a8837108a 0x16dc50a8659176e 0xdcc3264dc38c62) (w 0x40ee02585d08c9b 0x13b281ec11b01ad 0x1bd442b503f87b2 0x17643764857871e)))) (q (q (q (w 0x384a2eccae11072 0x33ec38388370d5e 0x26122ecc5d9110e 0x410e4c3904189f6) (w 0x26c269bcd370fa5 0x377c4e9504586d2 0x41261b589b0a08f 0xf0a825c9d511ee)) (q (w 0x344093504d86d6 0x29ee0e38a7aa09f 0x116621984591a69 0x17825dec2f91779) (w 0x249469ac40503c2 0x414e280896ca0a3 0x2ce282ac53d0889 0x38be0f5838f1c5e))) (q (q (w 0x415282bc4b11bd1 0x29dc38c50558a96 0x39e253bc6f50dae 0x20842b84e7988aa) (w 0x1d362bd874c9043 0x16f426f851d0e19 0xb7467045bd87b6 0x4166331882099c3)) (q (w 0x2aea40bc54b102d 0x150c5fc505b88ee 0x370e2f68dc297f3 0xe5442a8cfd11d5) (w 0x540078019071e 0x201282ec38303c2 0x6482fc5050d8e 0x26e2830c015001e))))) (q (q (q (q (w 0x6483090638a12 0x23a2830c015001e 0x36ac2e648e98cb2 0x1fa41f04dab8b9e) (w 0x35d628f8d748fd3 0xbe43da8ec10f75 0x41962a384de9d83 0x248269ac60b1a69)) (q (w 0x34d449286c709f6 0x1bd4531868c924b 0x298e31885e90cb2 0x386452a83831a1d) (w 0x144440833d1d8e 0x302442a82a105b2 0x3344378a6314ea 0x1f3432c86df0dea))) (q (q (w 0x21842f489331236 0x377c487836b124a 0x24ce00a800f0032 0x23ac29886fd118d) (w 0x29144468da9079a 0xdac51f87b50ec6 0x3c00c88610dce 0x2f3a37ec2f9002a)) (q (w 0x215419e90150c42 0x1cec36389210dfa 0x377c4878933128a 0x24a431886c910d2) (w 0x644a0892520c2 0x4ea37ec015001e 0x7a475e492581fe 0x1bf4362892c9267)))) (q (q (q (w 0x141c49046fd8d86 0x5437e89b9179f 0x16ba69ac00f0032 0x14044dc50678a72) (w 0x5400c800f0dfa 0x40ce2029032a0d3 0x41ae1ed86310bb1 0x1bf44dc86d5179d)) (q (w 0x2f3e00a8019001e 0xf2a836c1211aa1 0x243a837c2df038e 0x17bc2fd89312006) (w 0x3c37e89b903c2 0x38b2838c0150032 0x2db637a838f16da 0x41ce2a185390889))) (q (q (w 0x173422786f72041 0x2e5446f85d90b82 0x20dc5248ae9079a 0x21cc43886310b6e) (w 0x1b6436886ed0ffe 0x246c1b58cd310c2 0xfcc8388bcf10d2 0x4184494857b09da)) (q (w 0x20c469a86cd1282 0x3c37e89b920d2 0x23d248dc0150032 0x34d62ac857d179a) (w 0xd1c3018a4d10c1 0x484581833720ba 0x2db449688eb10aa 0x1bd41b58c0901be)))))) (q (q (q (q (q (w 0x292443d87dd03c2 0x1bb44388a5510e6 0x1b5c834883120e2 0x21a448d8683128a) (w 0x3c37e89b9179e 0x2dc2301c0150032 0x12dc04081d11966 0x231c435890f0a9a)) (q (w 0x398c57382cb05ba 0x61c0db8ca9072a 0x1f74830892904e2 0x20c483886ed10f6) (w 0x246c4a286d720d2 0x1bf44dc8bcf10d2 0x250400a8019001e 0x15345834b038c06))) (q (q (w 0x12dc0e788c7918e 0x26441e2886b06d2 0x21ec3ee90611252 0x41a441890710dda) (w 0x21a448d89450dae 0x3c37e89b9179e 0x180c4a080150032 0x231a5b6cb0311d6)) (q (w 0x21ac0d781bf096e 0x23ac82e899116da 0x1b5c30189411606 0x20c4838891b128a) (w 0x24a437e89b920d2 0x64007801520c2 0x1bf625b8b068c07 0x2182463c1211849)))) (q (q (q (w 0x40fa2f2c2090bca 0x196453b491b8af6 0x180c81f4b038bde 0x15f40db88f496db) (w 0x72472c4b6d96da 0x10d421d844116da 0x14843844b6d8c06 0x3fcc1b68ece96e3)) (q (w 0x246e301891a979f 0x1092659c5091cb1 0x246c65950218102 0x180c22084350876) (w 0xbe41b58e34a0c3 0x246c82f8e58a0d3 0x110421d9061123a 0x40fa48dc603086a))) (q (q (w 0x18dc382505f8b1e 0x3c1e78387fc8c6f 0x403a830c5050f05 0x2bec38f88610cae) (w 0x41c630183d905ba 0x21a27dbc60d1f6d 0x1b1436487ff1c86 0x21847b288931492)) (q (w 0x1bd483887fd1f6e 0x13b42ac86c31032 0x180c1ec88f5072a 0x333c48d882516da) (w 0x1792721c60307b2 0x1c7c43b8dc90cae 0x1f4c52a860307b2 0x40fa2f2c38f0792))))) (q (q (q (q (w 0xb742f288778ab2 0x246c4128b6d0c06 0x21da7dbce4310aa 0x187481048778c06) (w 0x21dc2f282df10d6 0x390c42a8fb70ffa 0x2db430183d907ae 0x39622f2c91b104a)) (q (w 0x142427684f12062 0x10d421d83d90882 0xc642f289b90c06 0x2db625b8ed890ef) (w 0x28742fd85ef1e0d 0x1b3447a8819072a 0x13c440285590242 0x21dc42a850709da))) (q (q (w 0x180c1ec85e51372 0x222f2c91b104a 0x19f243bc0dd01ce 0x246e2f085dd0586) (w 0x5f2721c7eb1b55 0x17948164ed9812a 0xdcc0f78ee69e0f 0x14046904ee796d6)) (q (w 0x110421a843b0bca 0x2c9c36389b90c06 0x10ec22085e51a42 0x2aea7dbc603086a) (w 0x148c1b283771e5a 0x15e46944f2d8a66 0x40c62b98d28a043 0x59a838c4fb13a1)))) (q (q (q (w 0x197c7c450758e6e 0xddc383507788e6 0x302283cc7ab1d2e 0x1bd45a78e7b1e5a) (w 0x29544398a490c62 0x3cb643c885f10e2 0x369e2db89351b4d 0x3eda728c73b1ca1)) (q (w 0x6c83dcd6b0022 0x15d470fc4a91c3e 0x1cec2d78b470b6a 0x41f603b8fd4968f) (w 0x41fe3868a791901 0x3622840c36f037e 0x110a841c60b0802 0x2e7e5668a49173e))) (q (q (w 0x406a842c5331575 0x844407501b8816 0xf6020803c901f 0x2eba843c58709dd) (w 0xb74826508986d6 0x5560aa851aa117 0xc24846c6b91811 0x20fc41d87631112)) (q (w 0x2092847c6311bb2 0x13b2848c119023e 0x42849c5dd091a 0x2f7284ac54f0a7e) (w 0x15cc2774bdd8816 0x42662db87e4a12f 0x5f284dc2252005 0xc4284ec0d101aa))))))) (q (q (q (q (q (q (w 0x56a84fc0e106ea 0xd8c13a45178a2e 0x2ce432680db01ca 0x1f2c3b18323155e) (w 0x151c5a84aaf85f2 0xdbc0e183caa143 0x42660f59098a147 0x429625187430b55)) (q (w 0x1d8c444908d061d 0x18c46ec883f1076 0x14b417a8bee861f 0x1c3446f86af0dee) (w 0x17a42db86311812 0x42a62028dc4a14f 0x16b2855cffd1b0d 0x9f418850ad8a8e))) (q (q (w 0x1b0c7b950af84fe 0x6fc0708b5ca163 0xdbc1c790b385f2 0x38e60dc8e38a16b) (w 0x13b2674c73d19d1 0x15ec39d90150bae 0x30d2378c6f10baf 0x1cec37890b7a012)) (q (w 0x42e63258f528de3 0x3a2426f893f01f1 0x25b285dc3e30a86 0xffc00850bd89fe) (w 0x12148414d199a32 0x42fe807891b0866 0x1454241845b1d95 0x2c161c78b048907)))) (q (q (q (w 0x430625884a51d95 0x2c7a164c2c90161 0x43164bf90c3872a 0x38d2863c36f2185) (w 0x18c462f8b650d72 0x432e32f8f4ea193 0x2f42866c7cd0991 0x1fac3d38d470df6)) (q (w 0x345c2e750cf8fda 0x390e72187a49a2f 0x343c346820d1559 0x2ba452a885f1862) (w 0x1f4c3ec85670ade 0x6dc1ca83c90e3e 0x1f4a868c2dd0dbe 0x46481f50d3949e))) (q (q (w 0x3e286ac4ef023e 0x211442650d78016 0x4841a0484d8f96 0x128c2578ecaa1b3) (w 0x436e0e885b48947 0x16bc2da85732181 0x38842a58ecaa183 0x43060e890c10a7a)) (q (w 0x128a86ec5312101 0x128e2d785b50ae6 0x13b41ff84051b21 0x438639d90df8af6) (w 0x246a871c2411d95 0x1a0c202860b0482 0x439e64b8964a1cb 0x25ca874c5e919d5))))) (q (q (q (q (w 0x43ae1f984050992 0x3412876c2ff04e9 0x2eea0f6c1ed129a 0x14147e3494d8d8e) (w 0x226c42688949f8f 0x36aa426c6e30e32 0x2ba452a90cfa19e 0x43c61f18ecaa1df)) (q (w 0x43ce5ee90a9190e 0x3e5687986d11f29 0x25bc7ca86d117e1 0x21d45a74bf18a12) (w 0xb2624782c89f2b 0x137a879c50712d5 0x14244b7441f883e 0x43de24e8ecaa1eb))) (q (q (w 0x245287cc45b0a72 0x43e44b750fb98be 0x1cc287ed0f30a12 0x43ac4b84f1d9e3a) (w 0x3e2c3628ae912f2 0x13b462f87091102 0x147424e8ecb0a7a 0x1bd42d3845b0906)) (q (w 0x43ae87e897b14de 0x43ae87590f91775 0x25e44b883c7114d 0x14747c586c5096e) (w 0xe0c5378c5f0b4e 0x120c875897f0e5a 0x14f446581bf0b4a 0x2eea1e3d0fd12f6)))) (q (q (q (w 0x43dc270896f0a72 0x2902241c96f08b6 0xf1c76545a58902 0x25fc241896d0b4a) (w 0x3f1c22d896f21d6 0x352a1e3d0fd12f6 0x3a5c4294483871e 0x33143828b5b0f42)) (q (w 0x1c7436f847f0566 0x292452a818f146a 0x20cc41588290f12 0x1bd42b183950b3a) (w 0x11fe363897a8567 0x158e363850912f5 0x2954127459d92d6 0x3112127c65915d2))) (q (q (w 0x36ba2d3c6d710ea 0xb0c2f04829809e 0xa6433e84050c02 0x25ec36690f29057) (w 0x1d6a419c70114de 0x15ec8124853896e 0xf9c04d846c9a97 0x32b66568bec9b5f)) (q (w 0x25ca812c50712f5 0x162c39a50eb99e6 0x17f480d47358ce2 0x231e0e588c6a037) (w 0xf1e2d983c70b5d 0xcca207c40f09e1 0x2fc450e50f38236 0x142c05a80a4a1ef)))))) (q (q (q (q (q (w 0x1fc40a2842f0a26 0xa943d4876d0efe 0x63c0c5836f06da 0xf141e48cf9191a) (w 0x226c3e987cb0f12 0x6dc71f8a4f196e 0x25d4371839d21ee 0x131c419897d09c2)) (q (w 0x3fc6968965008a 0x156456a811f11de 0x158c4b740a59a52 0x2944bf81dd016b) (w 0x3e7c42d40a5880e 0x10be559868a854b 0x29d2285c83312f9 0x144e36f87cd0bd2))) (q (q (w 0x3b2a3b6c0f51f79 0x25bc2bc87f18a86 0x43c2559c5150ac6 0x2acc26f85730af2) (w 0x54e0a98c889567 0x1b1c4bd8ab321e9 0x2d429c90e29567 0x146c06a844095ab)) (q (w 0x34a4644cd1907d6 0x2b5426f84ed09de 0xabc559cab31226 0x32de2a190f495ab) (w 0x1b1c4bd8ab315aa 0x1b1c65b897a9567 0x32de10481d895ab 0xcdc1048c3703b1)))) (q (q (q (w 0x43dc1c1839d12ca 0x13bc2ac857d11de 0x42ec4be897307e6 0x2fc44198a8d0952) (w 0x2d436889710dae 0x7660ae86c712f6 0x232c61bc0a50ed9 0x76655981d91f3f)) (q (w 0x25cc7decbed14e9 0x148c1b2837707e6 0x2d3c38390bb1a7e 0x3cb45248ae912f2) (w 0x18bc376887310e2 0x25f437a84a908da 0x1b3401f80370062 0x25c461b88cb1fbe))) (q (q (w 0x2fc44ba89670da2 0x111c363897b0dae 0x43d455981d915aa 0x2e020ecc6c712f6) (w 0x4c86b43658a7e 0x15cc2bc8eca86ef 0x3f7c01f8e8695ab 0x3b2c68c8a5f093a)) (q (w 0x158c4b78ab31226 0x439a01fc15d03b2 0x24444de88ef071e 0x2fc42d681af06de) (w 0x14e40ec8ad50dae 0x25f42b1896f007e 0xfe363897b1066 0x12d44bc8f2d0dd9))))) (q (q (q (q (w 0x259c419897d007e 0x25c436b8bf112ea 0x25ec2b1896f0da2 0xfe5598f9f0d8e) (w 0x32220ecc0a70189 0x13b43b684df07c6 0x29648984ef014a 0xfc4bf857b0169)) (q (w 0x158e0e885ac816b 0x292162c2c50161 0x3bfa3b6c51d016a 0xe0c438873115d2) (w 0x317c36c89bd0dda 0x1b444be897312e2 0x13b41f9883319a6 0x2fc43b688cb037e))) (q (q (w 0x25fc05a86c712f6 0x30ec4de40b5807e 0x2944b88c5f14ea 0x2ba401f897f0da2) (w 0x20cc4be86ed10e2 0x2fc466989730db2 0x1fc629c87f08edb 0x29446581bf0ed9)) (q (w 0xfcc284896f0fe2 0xfc4bf8c9b09da 0x11a42d640a588fe 0x292467d445f88be) (w 0xb1c33e4469906e 0x17a4152868c8cfb 0x2a323b6c659054b 0x13223f8c3eb2072)))) (q (q (q (w 0x2002419cf6517aa 0xb7c24d83fd0fbe 0x223c5db805108e2 0x17a43e685cf0a26) (w 0x1bd42db86df0cb2 0x11543d744718c62 0x1c1c38485690fc6 0x22346578d9b0e32)) (q (w 0x1b843da876314aa 0xa4c1d0449b8dea 0x1ae4326429386a6 0x292443d876316d2) (w 0x12b483e43a190e6 0x193607088d48a27 0x11b2012c02507c1 0x3ae2049c3ef0126))) (q (q (w 0x1d423efc101020a 0x1d52080c101020a 0x1efa082c391070e 0x3a823dfc1d10a8e) (w 0x19f42ef48018812 0x2e061b788d29567 0x2ede4e1850513ad 0x20145eac4fb1061)) (q (w 0x30de28389c297e3 0x24e2413cfb7104d 0x6dc46246038c06 0x3bc07988269273) (w 0x322627d89509877 0x13ec4f14caf929e 0x2cb2743c9d119f7 0xa9c343847d0a1e)))))))) (q (q (q (q (q (q (q (w 0x1b5c1e18beb0e32 0x21c452a887b0fba 0x2e5422a8701197a 0x29241b58c450dea) (w 0xb6c8514beb90e6 0x209c30384249d43 0x10a275cc3d907ae 0x3e7e1f18eff8956)) (q (w 0xe743768ddd0639 0x11545954ddd8dba 0x1b5c2d387070cce 0x1bd4384850f0dea) (w 0x21cc524887b0fba 0x1b5c376887114aa 0x199e53b8a1d08fa 0x244e1b586d51225))) (q (q (w 0xf123b2c1d10ec9 0x38f4398412d825a 0xa0c3834b2b8d6a 0x2472141c36d0786) (w 0x6aa71ec5390a86 0x3e6c30150bb8296 0xa3614684569f37 0x3eb222bc57520e9)) (q (w 0x150c7f04fad839e 0x1bf60e786fc9fc3 0xfd2066cad30199 0x102c84943f58dca) (w 0x2b4e3128d1c8817 0x309225fc2f9097d 0x1b745724c258396 0x3476222902a95cb)))) (q (q (q (w 0x420a22cc46308b1 0x17b484c502b8866 0x93e36f824ea0eb 0x20a27b8c6e71ee1) (w 0x17d479648298dce 0x335e5668cd69e5b 0x10a2159c1bb0565 0x17ac47e508387ca)) (q (w 0x17ac501509391fe 0x12d46745099941e 0x435e074897c99d3 0x3a62871c67b0e61) (w 0x15dc7c64e998e7a 0xdb416b4f8d8a7a 0x2bde57b8b60a1cf 0x43c60a6814920f5))) (q (q (w 0x3a5c83c8535169d 0x1e8c40d84310dea 0x321c1f28d1c8a6b 0x1a0c2e590a92036) (w 0x27242f9894e9037 0x1b642f9887e969f 0x27a44d289eaa037 0x3a168698e84a0f3)) (q (w 0x276487bc4fb138d 0x2ec456d80dea1f3 0x3c863a18f209763 0x27604e864b08d9) (w 0x9b4139867b008d 0x43fe37a8bb2a1fb 0xc82533c37514cd 0x2a221a6c34d0696))))) (q (q (q (q (w 0x25c28951018c02 0x440e1c7884c8a27 0x18bc52a8c670d4d 0x26f45b287d30bce) (w 0x120a633c6f5078a 0x34c60df838f1a62 0x3e226b1c4bb1ac5 0x18da23cc47708f2)) (q (w 0xa4c0d54637889e 0x34e069814902fa 0x2422149c57720cd 0x3d6c72589e50afa) (w 0x368e27d8da29eb7 0x294c23183591df1 0x406455586170682 0x38ec5078f65144a))) (q (q (w 0x3a41ad813b00ce 0x4f436389d3147e 0x64c56687791136 0x1f243e581b7020e) (w 0x24241da8ed30f86 0x15f42b985791eb6 0x1c4418c89410ab2 0xbe4182838f0dc6)) (q (w 0x3cd409243598b2e 0x3e2c25a81cd0b56 0x283c2648a252032 0x90450183f3080a) (w 0x1b1427684ef1a52 0x211c51f88ad0b2e 0x394c3e187c7159a 0x1b1c27789d301fe)))) (q (q (q (w 0x28fa1dac31906b2 0x1f0c79a8acd115a 0x6542d58321024a 0x283c7c584b50dce) (w 0x10141c18d8f01fe 0x30d4694824113a6 0x1b1c27687290e5a 0xed4516873b0af6)) (q (w 0x1ef21dac2f90632 0x16942d94d599ab2 0x363e21e85548b4b 0x175a77cc73b216d) (w 0x15ec39d8ef9200e 0x265c1da8a6e8baf 0x175e2bd84ef0bae 0x265a7adc405141d))) (q (q (w 0x3e264b0833d076a 0x3e9467586330f5d 0x15bc2b387d3106a 0xe542f48833049e) (w 0x13b42d08d869067 0x17940db883307e6 0x2af4090811b1212 0x26ec50d83b5132e)) (q (w 0x28b43628a0314de 0x187437990190bae 0x1f4c75448338b2e 0xfcc460824f05be) (w 0x1fc2148425096e 0x46c48485e5072a 0xed44cb8abd0242 0x40642f4883307b6)))))) (q (q (q (q (q (w 0x175c5168f890de6 0x1b145018a6f0b2e 0x27922f2c9610c3a 0x17962f288339b46) (w 0x3c2439d87431565 0x2ace70e833d044a 0x265a55ec4fb13c9 0x20cc12083b51566)) (q (w 0x1794507861d14de 0x2ace54685e592c2 0x8241c189432031 0xcf419983310de6) (w 0x250c1ac89969287 0x28b42ac8ab3141e 0x29bc2cb85d709de 0x258430e86c51406))) (q (q (w 0x37021acc8330bca 0x212c42387cb112e 0xb2c12d45e5871e 0x250e17c8b5c84b7) (w 0x2ace0e382df167d 0x37da6d1c5471bf1 0x319413a4dc18a8e 0x9d616e85f71a0a)) (q (w 0x3c2621084611b11 0x274c53783b51579 0x39425f43b58d8e 0x1e743e18acd1cd2) (w 0xc8c25fc7c7108e 0x419e056803a9f13 0x2af285bc73b0c41 0x265c36389d30242)))) (q (q (q (w 0x2be45295105876a 0x12d46c381cf00fa 0x44145478abca20f 0x2602547c6c713a6) (w 0x20644f28aa90236 0x16427d85db0596 0x294c45686a31baa 0x2be42a584671ae2)) (q (w 0x145478484871da6 0x12d411a8f211f16 0x1b2486b897d0d8a 0x406453686c713a6) (w 0x24240db83590b2e 0x185c1da8997151e 0x3b747ad45db944a 0xb2c6ea862f1bc6))) (q (q (w 0x175c51683950782 0x20ec3ea84fb13ca 0x22b46ca87bb159a 0x435c4be84b511ca) (w 0x280c36389d30d92 0x165c80c8a6d0d8a 0x2a3c48481b706b2 0x176a790ca250c2e)) (q (w 0x31522edcf2103a2 0x20dc5748e690ff6 0x9243cc8797159a 0x283c2db85ed0dbe) (w 0x26ec50d83f3080a 0x2f846c388189437 0xe5455483671436 0x12d42eb8d2d145a))))) (q (q (q (q (w 0x274c36490d712fa 0x29b43628a030d8e 0x1c45478909036e 0xd642ed88c105b6) (w 0x289430b83b5132e 0x176e36389d3157a 0x24224bec73b10a5 0x1b1450190d11132)) (q (w 0x265c4dd85f10cb2 0x176c2eb8a2d076a 0x176a1dac83306b2 0x283a2ebc5d721ca) (w 0xed641985d7076a 0x34622ebc5471be1 0x14f428d45db902e 0x1f744814833829a))) (q (q (w 0xf7c76049038f96 0x286e0a68f1c9377 0x1cb2536c2db1649 0x141c4e94a8f8b12) (w 0x17ac2db8ce2957b 0x32c61ce8cb098ab 0x19522cec5050b39 0xbda14ec29d08d6)) (q (w 0x292441b863d1d6a 0x338e39e8dee88d7 0x3632760c2df2145 0x33461af838919a2) (w 0x25ec3058c750bbd 0x408c35886570dda 0x20e442f89730b82 0x2224531879f15c2)))) (q (q (q (w 0x79c1b6888d110e 0x1bd431885f716d2 0x31d680590f48d63 0x1702636c7a318d9) (w 0x1ad437b82b112ee 0x1f746c68c090786 0xb74811847510f6 0x21e442f84c5124e)) (q (w 0x21cc41b8a490c62 0x31d48294d8d8bee 0x7342da4c7592e6 0x25bc50e839511de) (w 0x249c55d851f1176 0x1314787851d0926 0x292442f88cb21fe 0x21e47968e7b106e))) (q (q (w 0x1b5c6688e7710e6 0x25fc3a286f50d62 0x259c4ba86eb18ea 0x18c438085f70d06) (w 0x42f263ac2dd0a16 0x11fa05ac96b016a 0x35e223fc96b18ea 0x43848724d798812)) (q (w 0x1a0c5dd850512de 0x31d44bd847f098e 0x1124436447f92e6 0x21b632b82f50e52) (w 0x99c1fe85611059 0x1fcc27f87ef18f2 0x8343ee87a90f56 0x408c2e788630426))))))) (q (q (q (q (q (q (w 0x17dc5d986af10da 0xdb41af82dd0b6e 0x18c46ba81c918de 0x142c29280b48ac3) (w 0x1abc4368a74816b 0x35d405a8bb30ac2 0xb7423f86310bee 0x31bc1b6835f12fe)) (q (w 0x142c4ba89670392 0x1f9c2828ce4816b 0x131481182b10f52 0x1e7c42f87f31a0a) (w 0x2d444688890fba 0x724637835f06da 0x18c42fb896712ea 0x339205ac2dd0a16))) (q (q (w 0xd7c3d487e709f6 0x160c47745618796 0x20b60d781b7078e 0x1ea455d87e709f9) (w 0x13f674f84498892 0x15862b087d51492 0x21b632e820d0b9d 0x4ec06c90651775)) (q (w 0x229c62585d098eb 0x31d403380710472 0xd7c13387a50202 0x1f743bd83cb0792) (w 0x15843498a3b10c6 0x142c318896712ea 0x1b9443683f505ba 0x17dc23f85b712da)))) (q (q (q (w 0x17047238c808ac3 0x20b42b081e706da 0x25fc05a896f0de2 0x16dc16e81ed0632) (w 0x17dc285863108fe 0x11dc31b87ae90db 0x370c35287e31176 0x13245718e910dbe)) (q (w 0x259c4ba86f50d62 0x11fc2e586310d06 0x2cea31bc2dd0a16 0x14cc4b683e107ea) (w 0x1bc484085310a46 0x2d4436896f1196 0x259c4ba863712fe 0x16dc16e81ed0632))) (q (q (w 0x17dc285863108fe 0x196c32e84fc816b 0x3764262902303ce 0x2ba441b8a4910b2) (w 0xb7431885f71086 0x8d405a834089fb 0x16dc16e81ed09fa 0x142c23f85f70c62)) (q (w 0x25ba05ac97512ce 0x2d439d859d8b3a 0x25d427e863712fe 0x16dc16e81ed12ce) (w 0x17dc285863108fe 0x18c46ba8c78816b 0x20b440a83c88d4b 0x1a94358c96f0e76))))) (q (q (q (q (w 0x25fc4b389750f56 0xaea352c2dd0a16 0x2144538067035e 0xa3c16b8c651902) (w 0x1a9413d81e706da 0x222426284931d3e 0x19743ee879f10b6 0x20fc41b883b0cae)) (q (w 0x2d467582a50eda 0x11fc31885f70d06 0x2d616e850b046a 0x1264637836d05e9) (w 0x18c474f81c91aea 0x216c44484c50d62 0x20ec32b897f0fba 0xa943b6883f106e))) (q (q (w 0xb7405a83db19d6 0x18c42fb896712ea 0x8d41a3847f0a16 0x1db43e68636816b) (w 0xb7423f850b0c62 0xdb422484c4851f 0x3634524885f06be 0x39dc62a887310f2)) (q (w 0x196c31885f70db2 0x15ec5dd42bb8cba 0x25ec39d86c70e52 0x259c4ba86570576) (w 0x11fc2db82dd03da 0xa3c4bf85f70c62 0x20b42b042bb8a16 0x2d42e5873b202a)))) (q (q (q (w 0x79c1ed828f12fe 0x13f407e89650f02 0x18c42db81ed054a 0x11fc4ba89670bee) (w 0x218c3ee8bc71196 0xb7428582bb2046 0x25ec36c8e76816b 0x408c42e8ae1016a)) (q (w 0xb74285847f0576 0x2d636289710b3a 0x79e1af82ff1c69 0x137a0f6c4e11299) (w 0x2d44a3428f87de 0x160c39d872c816b 0xfbe6178dcc8577 0xb9a23fc2551ded))) (q (q (w 0x73460242e785da 0x7b4120896c89fb 0x2b542d5853d1d96 0x142e0f6896d0e86) (w 0x436480490c511dd 0x29bc55586170682 0x25b456a83c7035e 0x3bda2b0c74303da)) (q (w 0xec40e9865505de 0x2a744bf872d032a 0x3c9c362833d12ca 0x142c62f84ef0ac2) (w 0xf1c2d581af0a3a 0x25b4537870115aa 0x294a285c74303da 0x11fe230846708fe)))))) (q (q (q (q (q (w 0x18bc3bf84e70289 0x33741b78dd50f52 0x32340c58d810596 0x1e2452483c9078a) (w 0x226c44987dd0f96 0x1b8c71f810703ce 0x25fc47786f5072a 0x6bc2ac857b0afa)) (q (w 0x25d423f84a30b56 0x1864285874314de 0x1b144b886c712d6 0x25b4793833d12ca) (w 0x430462f418b83da 0x29bc71c83c5114e 0x128e0db81ed12da 0x1c6c32b86df21d5))) (q (q (w 0x128c3e98a550e3a 0x15642be88ef072a 0x29bc37a81ed12da 0x21a46b881d28947) (w 0x13bc732854b21b2 0x25fc25183c70b56 0x185c1a086f11a5a 0x142c0c589471556)) (q (w 0x12d43a181ed12da 0xb7c86088a68317 0x1b8c4b98afb2192 0xe34083897f21ca) (w 0x38744b8896521c2 0x25b453781b70d8a 0x128e0c5897903da 0x2594870885712fd)))) (q (q (q (w 0x317c3628e1d12e2 0x229c16f8a6f039a 0x25b42be83c7039e 0x25e425188ef03da) (w 0x62c4bc80b50316 0xf1e43b87a8816b 0x11c2251c5311539 0x13b47658559088e)) (q (w 0x25c486683f317be 0x29bc2cb82410d8a 0x25e4872897312fe 0x1cec0f6896d0316) (w 0x1fc21440b5816a 0x3f1c4b7418b87da 0x18ec5f640b5816a 0xb546bb8d8083db))) (q (q (w 0x254441450b86da 0x18de05a90248ac3 0x18dc4b5803f20a5 0x13ba01fc0b512f6) (w 0x1976090865b8b1e 0x14044b6857b0149 0x18dc4b580b512f6 0xfe2ce803f12fe)) (q (w 0x91a052c0970189 0x34ec18e40b5840a 0xe3c10885f319b6 0x42b2102c87b0f96) (w 0x2b9a2cec583039a 0x18de36e838d0372 0x3462352c43d1b21 0x1bc624586b1888a))))) (q (q (q (q (w 0x37823b6c74115d9 0x11dc2e6481586ea 0x20a40888008905b 0x1e3c3aa82ff0642) (w 0x9f401681f30f16 0x20dc57485c10b7e 0x21ec43988710f96 0x113c5bd41118b6e)) (q (w 0x15d42bf8d208b7f 0x20a60818cec8f1f 0x215e8189021002d 0x367a293c52713a5) (w 0x2ac0e581ab02de 0x21763358cd890b3 0x3782434c74115dd 0x38d43e18acd026a))) (q (q (w 0xbe436e838f1ca6 0x35c3ff486d86d6 0x2a6a441c1a5014e 0x25c05681a106ca) (w 0x15dc2c08a9a8343 0x47c08c87fe86cb 0x13fc465c9d9114f 0x6840d5836513d2)) (q (w 0x23c04b81cb1106 0x2a6a0bbc16f02ee 0x27620d0c58d0b0e 0x27a4441c1a109fe) (w 0x37044f448ef86ca 0x23bc0d388cb09fe 0xe9c1a983b30156 0x24b40b781771df6)))) (q (q (q (w 0x23c04b80950396 0x2ee05d849082df 0x103415f82c700ca 0x53408f8017035a) (w 0x72c5ce817f0ffe 0x684055816f011e 0x229c0d34177812e 0x72c0d0817702e2)) (q (w 0x5de055808f012e 0x151c1a9c4ff13d1 0x129432980c68767 0x5c02a8353081b) (w 0x2ac1d98b9d0ffe 0x25c047816f0396 0x16405d4653829a 0x19424080c68177))) (q (q (w 0xafc16382b90176 0x53400b8653035a 0xecc5ce817f0ffe 0x5bc04780970396) (w 0xb1e0bb89d90156 0xd4a1d9c53f1759 0x5dc4ec82c706ca 0x54c68a4177812e)) (q (w 0x52c0d384ff13b2 0x5fc2a389e91106 0x24b40bb82790296 0x2a6c056808f012a) (w 0x25c0e5816f0766 0x13fc6d189e882a7 0x72c0d3811f13b2 0x3c43ff80a702da))))))))) (q (q (q (q (q (q (q (q (w 0x25c477808f02a6 0x5be27b89e882a7 0x27640a989c706ca 0x2c220bbc0970342) (w 0x9e43ff815102f6 0x2b405580a71536 0x23c04b8095125a 0x10340b7417b82ee)) (q (w 0x1ffc08f805513b2 0x5340a482791536 0x5ec0d590bb035a 0x25c04a81cb125a) (w 0x5dc0a989c7011e 0x47c27b89d882df 0x1204252806513d2 0xafc15c80bb018e))) (q (q (w 0xe9c77d827906aa 0x13ec4ec4065925a 0x2d2408fc11f0177 0xe9c77d806504e6) (w 0x47c0d34065925a 0x72c0328a9b029a 0x5dc0a989c7012e 0x2ea032c09502de)) (q (w 0x1ffc0a481a70232 0x54c4e381cb00ca 0x146a032c177011e 0x2a6c3ff80d702f2) (w 0x67c05680a7033a 0x23c0bb816f00ca 0x3c3468d4065812e 0x28d438c847d1576)))) (q (q (q (w 0x11f43438d1a8177 0x28d438c83c3172a 0x1d8c52a87d5111a 0x2ce208fc7b5159a) (w 0x1ffa0a9c7631206 0x31406980c100fa 0x2a6c0568065094a 0x7342a583650a7a)) (q (w 0x194252907d125a 0x14f42a58a9b039a 0x34e2c58c9280cb 0x108c6cb807d207d) (w 0x5be20284b717c2 0x209a0bbc7f10849 0x2fdc5e84179881e 0x6862a1828e82f7))) (q (q (w 0x41d20d3c30121d9 0xae617c8e691376 0xb1e07a80f1104d 0x3a321a9c2111f11) (w 0x351a1aac2f9097e 0x164529436598ee 0xece25a8af91b8e 0xd4a206c1b50275)) (q (w 0x20721a9c2f90dce 0x1ecc413448186ea 0x20ce2bb88328ca7 0x209c6f88ca12129) (w 0xad2441ca911886 0xaac3328215136a 0x54455f42ab8736 0x7ac55741518b0a))))) (q (q (q (q (w 0x1f1451b42b58dba 0x221426f439b9c96 0x37ea381c51d0e06 0x1b7452883230552) (w 0x1614277488585f2 0xabe2a182ae914f 0x3b92465c4030841 0x15c21148ef80fa)) (q (w 0x187c214490380c6 0x6847448031080a 0x6861f584a90a86 0x24b6091811b104d) (w 0xbda4a3c57b1b9d 0x119c32a487590ea 0x181c2028d86929b 0xffc2bc849092cb))) (q (q (w 0x259e28389d48923 0x21d24b5c50711a5 0x2dcc739496d86ea 0x1b644ed496f807e) (w 0x140461b49718db6 0x16cc28a85b492e7 0x25e63088dd492eb 0x25ee02b80550669)) (q (w 0x46c81c83d90841 0xf5c210497f8246 0x425c68c80170036 0x34624dac24112fe) (w 0x26ee08d8be1212e 0x414251dc5731bdd 0xa241884a6f8c0e 0xbde1b982f7155f)))) (q (q (q (w 0x2b56292852b11a5 0x276a571c0e91391 0x14044eb4ae78a02 0x2bbe28089d895db) (w 0x262257dc51d1be1 0xa6c1e54b098a0a 0x2cee1ae8a3c8537 0x19a25a4c32b09e1)) (q (w 0x1cfc81746698b12 0x270c86e88d496f7 0x38ca5cec9e112a2 0x2eb65b387d50d72) (w 0x273a5ddc4fb129d 0x1ae45ca4bf789f6 0x30de5d888f6980b 0x275a625c3b513e9))) (q (q (w 0x1bd48024c6f89f6 0x270c61b89d498eb 0x19f439286f2986f 0xcbc54385df0912) (w 0x1c96112833d0c1a 0x2a1e3928fb11612 0x109c21486ef15f1 0x22a40e78081096e)) (q (w 0x223447887dd20de 0x183437a8cbf200a 0x264c362898b0c62 0x265c19f803f06d6) (w 0x2be63928a870d86 0x4384584c6c72085 0x1c945438af91332 0x31e627d898695f3)))))) (q (q (q (q (q (w 0x3c6c4c290bf080a 0x1b143068af90d8e 0x1c0a306c725150e 0x20dc638887d01b2) (w 0x1b0c4cb470383d6 0x21f625885b48e4b 0x2a1e30686c1130d 0x2a1a57cc3050681)) (q (w 0x2a1e363898509f6 0x1eaa649cddf007d 0x1adc5794cd986da 0xc2a579c36b0d7e) (w 0x1d8c4458c05980a 0x20361b5880d1016 0x336e20290e1217d 0x131c30584fb12a2))) (q (q (w 0x33766ef8d031bbe 0x35e46c38be11f6d 0x276430584b7080a 0x339636389c709f6) (w 0x3fc27d8a8d13b1 0x41bc3eb87770276 0x340e4e381c700e2 0xdac6818ce51169)) (q (w 0x255436389c701d2 0x2a1c30686c519ba 0x3396364803e99bb 0x377c46c4cdd99ba) (w 0x34562be8f3a9a07 0x346e46984fb11a9 0x3374690c6c30769 0x2fdc66d89e099bb)))) (q (q (q (w 0x2b345e14cdb8c16 0x14745cf4bc383d6 0x1b1c66d4d3b9786 0x5e266dc6c519ba) (w 0x1b1c6b64179925a 0x351e66d8cdd93e2 0x377c6bac6c313c9 0x42fa6bbc4ff13b2)) (q (w 0x271a6c6c60b080a 0x370e2828dc1a08e 0x18343628d070d8e 0x1b0c19d803f1a8e) (w 0x1c8c6c64a87950e 0x10146e584ed0de6 0x332c01f4d8d8c16 0x36363638d8c9997))) (q (q (w 0x3b12543c6c5150e 0x373617d835d0712 0x1b146a38a871aed 0x373e2498d869aef) (w 0x254436384f7129d 0x3394543860d1aee 0x20dc5248b4089ef 0x1b246494a878c62)) (q (w 0x324e4a98b4193d2 0x324c6bbc6c313e9 0x336c362860d1a8e 0x145c0be44f789ee) (w 0x324e6ef89e88c1b 0x2c3e1b480e1161d 0x361425c8d8710cd 0x2b343ea8a7b1166))))) (q (q (q (q (w 0x312c5f0836b0622 0x181407486c3080a 0x262427b8bc503d6 0x29ea66dc6c513d2) (w 0x1d4a6a3c0e9154e 0x336c40947538d8e 0x2e5432b87b699b7 0x1f54446849b178e)) (q (w 0x6fc56687630a16 0x1bd41b580e11b2a 0x336e3638cda8f6f 0x254c4c4909b1791) (w 0x13da66dcce519b6 0x13f40084d85981e 0x35244b281271066 0x2c0068743096a))) (q (q (w 0x152c29e80109c67 0xcac71984f69c8f 0x13ec7274d859b0a 0x1eda719c2351a8e) (w 0x22c444e88ab1172 0xfc1b58e33116a 0x266c3db88d2913b 0x22744e189c71396)) (q (w 0x12d44b28127220e 0x1b14364803f1b0a 0x13dc30287430d8e 0x1bca3dbc00b001a) (w 0x1d0c3db86c91652 0x1ede69084f70c0a 0x178420286c7195d 0x1edc302833d0656)))) (q (q (q (w 0x1ede27b8c0f09ee 0x343db90330251 0x36f44cc41298016 0x22ae09484f70f6f) (w 0x172c1958ce71771 0x1b1c6de89d50d06 0x4a445588b9981e 0x22e427b412989ee)) (q (w 0x37ba3dbc4f70f6e 0x2c7c7bc851d0ab2 0xdac4788af1036e 0x3b841da88550232) (w 0x1b243618e49007e 0x1edc38881291612 0x18143a186c7130a 0x23e2455ccdb09ee))) (q (q (w 0x30dc58f839509f6 0x1c4408b8f3518be 0x73c44e48b98a3a 0x49c3fe880520aa) (w 0x16ac0d788b907b2 0xcf43a186c91f16 0x4ea093c061096a 0x2e545b9888d0ef6)) (q (w 0x375462f862f186e 0x19c04180bd03a2 0x25d41f881af0852 0x2fc408b8595086e) (w 0x1c4407f84b5024e 0xcf43a186c9007e 0x19b420286f500c2 0x1b0c2f085df076a))))))) (q (q (q (q (q (q (w 0x1edc09486c70d8a 0x18619584f70c0a 0x303a093c36b1761 0x336c27b88ab00c2) (w 0x13dc6078cda80c3 0x14743178b188253 0x1f544468c45172a 0x1bd425a8acd0ec6)) (q (w 0x20cc6f3459586d6 0x3a44b78c3709fa 0x393a336c03f06d6 0x19b418881eb1776) (w 0x12d401f836b0b2a 0x181436384b52056 0x36f436183b50d8a 0x1b1487c84f70e86))) (q (q (w 0x2ee44ea466d8d8e 0x1b1c6de866d0f6f 0xcf427b8cdb0d92 0x6dc7d941298252) (w 0x18454681288cdb 0x1845468c788253 0x1863638129130a 0x3b42094cb7d0309)) (q (w 0xaca3fec49f0956 0x2a34478849301fe 0x143421b85871b12 0x1494202898f0226) (w 0x46442a42b3930a 0x40ac2c984f100aa 0xacc3fe8d3f12ca 0x1842cb86050d8a)))) (q (q (q (w 0x261c6de8999080a 0x101427686c709ee 0x1c9403084ff130e 0x1c9660684f68567) (w 0x14143fec4ff1385 0x22ae03086c7113b 0xacc0308b131691 0x13dc30287251512)) (q (w 0x3cc63d47259156 0x29bc4bf48ab91a6 0x22742708a8d12ca 0x18143638dcb0d2e) (w 0x13dc39282b300c2 0xace16e902280c3 0x4ea27bc54d21b5 0x71c3bc890b020e))) (q (q (w 0x209446187bd18fa 0x1e40408a3f01d2 0x361c213836b00ce 0x321c3618ed5145a) (w 0x1b2401f850513ee 0x2ee4202860b00c2 0x2ee403083190d82 0x292459a46059726)) (q (w 0xa3a392c631106e 0x3782147c011212a 0xe140f3489d86d6 0x50c37c835083cf) (w 0x178c7eb84268287 0xe3471a4351884a 0x25fe1c78f869173 0x3fc38e87c51ca5))))) (q (q (q (q (w 0xe3c27684f10ab2 0x2a2652a8482931f 0x2c2672980ff09e9 0x2c4e1c7838b04ed) (w 0x44c19081a70639 0x3b1431f41a78632 0x2cb44278265059a 0x143c22a847d0f5e)) (q (w 0x3c1a132ce3f0e32 0x151400880170036 0x9945ca42cd8a92 0x223444d8c45197a) (w 0x44c37186f502a6 0x9961b582f90632 0x18c423485bd150d 0xe3c13245bd9492))) (q (q (w 0x18fe41e8c3284cb 0x992427cb3d1729 0x3f9c56942658e02 0x12644bb4b1999f2) (w 0x2ab435a86930b82 0x217c5758a9518d6 0x198432f8a55106e 0x1f4c3ea87d90c4a)) (q (w 0xc6408983c90e3e 0x25de1c786e305ba 0x6aa54ac4ad0851 0x3b620d5c0ab075e) (w 0x5240d58df516fa 0x2546fa43af81de 0xf62575c1ab02fa 0x10d2594ce471e6a)))) (q (q (q (w 0x3da46c34b2d9b5e 0x19f633e85e2966b 0x20f6204883d0849 0xd4259eceeb12c1) (w 0x4ea1a8c05500be 0xa540504b499afe 0x41ea050c0c70182 0x18d45e54295802e)) (q (w 0x42044694bcb8472 0x271c6f386310a96 0x14f414a4bf18a3a 0xa52606c54b1e6a) (w 0x74443e42958036 0x301c710829490fb 0x158a607c1d110fa 0x1bec41045638962))) (q (q (w 0x1f163e284829867 0x1b8c35f86b70642 0x197c74b4c37871e 0x31ae1b490b28cbf) (w 0x1e5263dc35d16b9 0x2ebc08180e503d6 0x44c1c78e3516ba 0x1e5637182f90632)) (q (w 0x2712637c50518dd 0x36223fecc6f0ffa 0x1a5e305900f0d2e 0x20f2637c4050ff9) (w 0x12f241ec00b07e2 0x94404086f30d2e 0x403c6c484850bc2 0x1b14363883d1b06)))))) (q (q (q (q (q (w 0x12f630580610632 0x2a3427685870249 0x3400887fd0d2f 0x362424284bd1afa) (w 0x20f40308319201e 0x12f630586c50d8e 0x12f241ecdc1139d 0x181225ec6c718de)) (q (w 0x1b1c6b447238e46 0x32f63618c4b18df 0x36f42c981190869 0x363427681e100fe) (w 0x400c54684051c76 0xc1436382910ffa 0x10dc21986c519ca 0x94471d4291897a))) (q (q (w 0x1b1c3fe8437a006 0x394a148c291097a 0x2a522c9c6f50f8a 0x3b9c55d47c58102) (w 0x1bdc24b8acd1492 0x41bc5b3829b0faa 0x36f44f8863105be 0xc6408985930c0a)) (q (w 0x33941b589ed00c2 0x195c6dd4497838e 0x79c1c58497071e 0x1f1445981c71c6a) (w 0xbe440983e306d6 0x12f4223860b19ca 0x1ba436289e9197a 0x18414889d7021e)))) (q (q (q (w 0x13b44c787228523 0x10dc67986f30cae 0x33940308291080a 0x1ff2148c4bd0c16) (w 0x18418c86c70d82 0x1d0c78142918522 0x195c16589cf129e 0x2ef42c98b7f01d2)) (q (w 0x9941c7836b021e 0x18467286c3076a 0x1d0c2ca438b8b96 0xe2c4e189e1147e) (w 0x33941b5860b00c2 0xe2e3618291076a 0x273c21bc4fb13c1 0xe2c3028dbd092f))) (q (q (w 0xe3c15d86048717 0x164a15dc0610706 0x25f430286f5203a 0x29243e988af209a) (w 0x9bc3e18a45038e 0x13ec47b82bb1d16 0xdac030810f1f8a 0x1b0c14883b519ca)) (q (w 0x25f47c3860484df 0x41bc47c88b10576 0x28fc56687d5135a 0xe2c13789c301d2) (w 0xed40308ce506d6 0x9be36386c30522 0x7741288f271235 0x35f436085e10816))))) (q (q (q (q (w 0x1b146438b350d8e 0x18418c826f080a 0x213a030c2910c16 0x1eec3b1883b111a) (w 0x25fa137c36b0612 0x2234141429186d6 0x2b343b1811f0faa 0x44c51f852d0a42)) (q (w 0x1bd4371836b0632 0x2b6c504411f871e 0xa0e37a838f0906 0x1e5215dc38d20d1) (w 0xe3c71a82ad0216 0x7241b582830b36 0x3782141c6e305f2 0x9721c5c7070f72))) (q (q (w 0x378c20a8efd00c6 0xb2c7818dd51c06 0x1f4c18483c103c6 0xe343e18a45159a) (w 0x138417c81b70a22 0xe0c5de4309896a 0x23dc7ac8be512de 0x1b0c1da836b0612)) (q (w 0xfc36380610d8a 0xc2627d873b0d92 0x136484b83db1c05 0x1c2c1d886b7032a) (w 0xb2c6ea862f129a 0x11fc1c183c10aaa 0x1cb439481af0a3a 0x1b1c0308f8b0b56)))) (q (q (q (w 0xfc1b58701067a 0x12d439d86c50d92 0x23e43738da88817 0x12f62bd858313b6) (w 0x11fc29e80171651 0x16ac2058f0920aa 0x1b1c36284b50bfe 0x223425e87010e76)) (q (w 0x1d8c522880b0faa 0x28fc3da87bd159a 0xc2417c806106d6 0x102e364803f01d2) (w 0xe0c07f8afd1bc1 0x2ca43968c3512de 0x13b42038def0bfe 0x2484373857b0d8a))) (q (q (w 0x102c1b589c91386 0xbe418486c3076a 0x1b2401f86c700c2 0xbbc10343098e76) (w 0x74c1d8800d0102 0x2ca40ca81250cfe 0x101c61a8def0e5a 0x31e42bd84ed1bb6)) (q (w 0x245c36286c30bfe 0x1b1c0308309130a 0x3c9c19e873b0d92 0x36b44148c52832b) (w 0x1be43da8a45097a 0xe2c51f81ef03e2 0xdac2f4863104de 0x270c4ec89e101d2)))))))) (q (q (q (q (q (q (w 0x81e17c89dd13b6 0x2a0c19e811309f6 0x1b1c0ca86c521c2 0x1cec364803f00c2) (w 0x41a2184c6c3076a 0x2f944578383038e 0x43c7e288f712fa 0x81c7ab836b0612)) (q (w 0x438408986c3076a 0x1b2401f81950d8a 0x2a0c19e80610d8e 0x3db460642078e76) (w 0x410a184c73b168e 0x2a0c870833d040e 0x187439d86c7032a 0x10cc2428be8832b))) (q (q (w 0x81e3528d910e52 0x330219fc33f007d 0x1b1c01f83751856 0x2752205c6f50d92) (w 0x1b1c01f83cd0a62 0x102c50286c90c62 0x20483788c28817 0x12f687483db0852)) (q (w 0x38741b786310b42 0x1845088999140a 0x41bc45b45118c3a 0x29ac26c45938102) (w 0x3ac2c9842907b6 0x168401f89c90a62 0x313c70e86c90d8e 0x20e42888a15131a)))) (q (q (q (w 0x1f743b18a551012 0x102c4468881110e 0x15641da86c50c3a 0x2cd2205c061032a) (w 0x4842bb88271b8e 0x2e644828117023a 0x273c52c8383072a 0x387436486c7007e)) (q (w 0x282c4c98a270dbe 0x15640ca80610816 0x32fa205c3b50c3a 0x166e50a851194ae) (w 0x236447386c918be 0x1b1420588e111b6 0xed42ac819500c2 0x317c85988da8817))) (q (q (w 0xfc03080cd071e 0x181620586c9076a 0x230c5338a8b20dd 0x242a305c36f0102) (w 0x19fe3ea8577145e 0xfc17c8f4d1725 0x2752360c6310d92 0x1b4416f81c3133a)) (q (w 0x19fa0e1c4b71186 0x121c4ea82951742 0x10a421383e907ca 0xfc17c860b0386) (w 0xdbc3608a050d92 0x18740ca860511ce 0xd5a0e1c40b076a 0x38fc1b7889b0fba))))) (q (q (q (q (w 0x70c51388e1071e 0xed42ac81950816 0x102e1b58ce48387 0x19b4482857d086d) (w 0xfc4e7836b01d2 0x65451386c90d8e 0x2762302c3b50ab2 0x1b14305c8fd0afa)) (q (w 0x1b1c3628cc08cff 0x37c65f867f09f6 0x226c44987dd1492 0x104233fc3b50c0a) (w 0x3b5c45b84270a26 0x16042bb906f0b26 0x223447f87dd0afa 0x27e43188cbf200a))) (q (q (w 0x18433f8bd10d8a 0x187430281c30ab2 0x1bd454185a30b42 0x12f233fcce5076a) (w 0x223444387dd1072 0x1441508e18897b 0x29d4618868d0d83 0x1ed43dd8ae910be)) (q (w 0x1abc296830b05ea 0x139c74f870d0d72 0xc3c0f784bd1812 0xfc2f4863101d2) (w 0x1b1c3648a0513aa 0x28444df8a1f0d8a 0x18454185a10cfe 0xed40ca8605046a)))) (q (q (q (w 0x420c76845a18c3a 0x16042bb84b70102 0x32fc47888a91316 0x1f7452480df20de) (w 0x266450a889b1126 0x18742d0833d131a 0x654302855900c2 0x102e1da840b076a)) (q (w 0x237c68081f10891 0x37646eb888f21d2 0xc6408986310992 0x225442288370cb2) (w 0x1bd45b5889710be 0x17a450a88931492 0x13262888e3e8893 0x11a418584d70e19))) (q (q (w 0x29d226bcacd1492 0x14b47a782f51a02 0x18c43868e9f09ce 0x1d8c51f45a18bd2) (w 0x216c6d685a1111a 0x44c26b87c31086 0x287c31882f90632 0x423c0f785e90dce)) (q (w 0x19fe1b580611422 0x13261b584c91726 0x13ec485857d13cd 0x28fc53f82f91b52) (w 0x1840ca8a110dce 0x33942648b628e17 0x15641da86050816 0x42844e44723832a)))))) (q (q (q (q (q (w 0x3e1c4fc80d901d2 0x132439180cd071e 0x6540308ce506d6 0x18140e183b50ab2) (w 0x2d9a0e1c6c30816 0x95460d440b8dea 0x121c2468d891586 0xeca243c4b50866)) (q (w 0x11fc78484451a32 0x121c25a85b512ea 0x9a432a8dd48767 0x36245b08681057a) (w 0xe3c7c04445896a 0x2752246c6f516ca 0xdac24689990e16 0x65436183b51c3a))) (q (q (w 0xecc0d78a97007e 0x18643a18aab0d8a 0x380c2be80610386 0xaf46ea862f08c6) (w 0x1b0c36284450d02 0x186403081950e86 0x294a1d9c1c3096a 0x12d43558af704aa)) (q (w 0xaf41d98f548993 0x121c36284c9045e 0x2aac3a1861900c2 0x6540e186c3096a) (w 0x9f43f141c38d8e 0x29346ec868d0fde 0x295441c885f1b56 0x220444388891b66)))) (q (q (q (w 0x16dc36f90ff14ca 0x17a431886590f9a 0x11dc41042bd8dea 0x16dc2f48c188767) (w 0xdac56f8a3e890f 0x1b245bd803f076a 0x1b1c4ea84fb13ce 0x3b5446181c705be)) (q (w 0x294c2148a27096e 0x2f7a264c1950c3a 0x242a302ced50826 0x62c52290911b52) (w 0x19fc51f8a050f6a 0x2dec84b83b506d6 0x18450886e70c3a 0x289c364803f05f2))) (q (q (w 0x1cfc33f83b48cab 0xf942308a050b56 0xfc5138655194a 0x111232ac6050d92) (w 0x1b1423fcdef08fe 0x19543a18f270d86 0x184302842707fe 0x27545dc89d50c3a)) (q (w 0x1b1c26481950386 0x4ec5238da88993 0x424407482f91216 0x1b24277803f01fe) (w 0x2ee40308a110dce 0x71c03f80670386 0x65426480811186 0x135a264c1951726))))) (q (q (w 0x135e3188a49211a 0x97c1658209214d 0x12dc0408263097a 0x135c3ea906f1186) (w 0x3a418781e303de 0x27542f4863106d6 0x28141ac803f144e 0x1b247938f330d8e)) (w 0x13244cc833d0d8a 0x8d40308a11137e 0x96a25ec61d032a 0x96e4378a630412))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,314474552710761668426156384304),(4,1823994134176776196),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,628943061603883831368224251945),(18,1459212463857246217),(21,1022569606016082725675769102377),(23,7674638256168252850309),(28,4624934140076169162931527503552660),(29,7674732831760427630725),(30,120960574595205),(31,1474612),(35,9408911456361258516642),(36,10846928735012546469897),(39,108203214755541699262603271),(46,1035923583082487951),(48,2040039),(50,68917073748249971617046628),(69,262466260059102798556430442500),(73,71334740884036637108084869),(78,72845898136035275568423069),(79,130302598054029),(80,515044717463179285298995593348),(82,62871706577752443885592718),(90,55833579673729692936159095693911597094),(93,285857938298936282707408083334315654616395251412582444),(102,4686036006804967055413),(105,9408956492909435781240),(111,175930383761439),(113,756690505009790997),(125,116560313417877),(126,13208364209366676987945),(128,1787965338030366724),(130,1751958533391613983),(136,2311091583574999515288790829909822036766771186368503939103),(137,1491011),(143,314474552821509701708244508725),(147,572025877991694367),(148,544748327599101491687795622028),(149,292187098531873319065309487142),(150,1441185969645740053),(156,126455716831369),(161,562193327975765808330108961174509393772562),(168,631415919036265032420110344324),(169,130870573684141169553350697),(170,999920078253449363),(172,1044962121035686024),(175,708130115659372115451963482134),(176,6752283041383941660822),(179,1153060607929073883),(180,262470492037476332791379714052),(181,1387137825643929620),(183,571996308418521760305819959441),(187,574474001627558519667703431304),(188,8855477605104289464452),(189,7748766872050815147554488925798470),(197,1044961021591363717),(201,2393557084698662332589892580884502),(202,140204444491945),(203,557121078272726585324201902213),(205,126035018231857714196570165),(208,5030631861841544968928933786747013),(211,6287839163020111044943508718927876),(213,77077212143019243320066193),(225,136904298979497),(234,1013406683718885509),(235,9298240002965606924421),(236,62870636594538024132509831),(237,13208413752811003355174),(238,140202833797318),(239,108312969494662),(243,4612217475622701891606),(246,21104030009141631691574042389962506284),(249,10773132750418941878276),(250,10773348923201055662084),(256,8707908163811694452869),(257,810742502202318980),(258,933473892936837314568285249577),(259,5192928284126045281299337727082652),(268,10846928735012546469894),(269,262474118076930293647676858374),(270,262474118076966323544475885574),(275,127558852354183),(278,77380144826425120776323206),(279,1144045712428351662),(280,1035923583082487942),(281,1035927981531652230),(288,15101255887),(295,124826276857169123924820030),(299,14429773959),(301,38551344259602936144667150559400992828),(306,38388006963242140734758953),(307,311992928758686608703401328670),(311,37782916828106973113630756),(314,402913099930017104501769106902332083421192),(315,311994441502579288907440308268),(316,102266259734690),(321,38388006918205597523828789),(322,762659319474213650280250245124),(325,111225344864159680141066285),(326,1207024624592855044),(327,8043739796118229385349),(328,4686036006801745813524),(329,9445746396066267529375),(330,131956026753228),(332,1144046262788341966),(333,34156213174242234534854688),(334,138554371768461),(338,34156213174254881670201392),(341,70622499146272975151635090492348579887),(343,123709353992340),(345,13577366650333441073193),(346,71947000872672557847542935447664926742),(348,31133566480215799031472148),(349,37783285542285675875000342),(350,314474553079791145836574638166),(354,927846537203146886),(355,1080981019094589574),(356,131402243891334),(358,9335065932723857768561),(363,175925887344657),(369,837766848812695697),(371,1085469776657268881),(378,279808000370424893023302664236),(379,114859316629765052390809620),(385,14646976032994075500562),(388,9408961005855582716061),(391,309519165776233357734404456468),(398,1396149973036613654),(402,2810177),(403,139652204838999),(415,136901614182452),(422,11437512783995016241174),(424,8560329701575210754183),(425,3800484172986658922518),(426,3800484176835083935785),(427,175926021685277),(428,1135044010395533352),(434,2576128492272046993798201084141572),(440,51177427936563469212387985891740778502),(443,98966516703367),(444,307041168527758110209454997532),(448,1139514621251829917),(453,37783433354932895636430868),(459,4685968444562810036279),(461,4686035996356385349663),(464,13909408043656387338281),(467,1148522919883980959),(471,5172564149018489470253818430251153),(472,105015575683230),(473,2150173131189928875083254047719454),(474,138555177050236),(476,66800826099900788803485832),(478,51177853966212741009640274432440303622),(483,262468980437398880948345544710),(486,1711436585126035509),(488,1010274529158647972564272996414),(489,8523364128893101547655),(490,93393873465262491872837670),(491,887298196832829572),(492,896305396087570564),(496,1459212463857246212),(503,8818579599613415055528),(504,1026937276964839556),(506,108203030288100962368938063),(510,1468220762757849094),(517,4686036004052832485408),(518,10330316304961767612424),(519,127008022642823),(520,1035945575865442438),(525,128107534270601),(527,990909030036832393),(535,13245271212161739063376),(536,15053020595190753755202),(538,923326993851793540),(539,131955757547605),(540,1157565306396729494),(541,932334193106534532),(543,108203399286036679835312166),(544,986377388634980484),(545,11363649245956354228265),(546,42540448221151261597998151962686292172),(548,2576175538829649066693219569819701),(555,140204712927451),(556,628946386297930151885222052014),(558,9445818464106941358256),(559,1013431975707672717),(564,126035128867289459990233148),(565,126035202730826948493983789),(568,2576175538829538377218829278953548),(569,13577312602189103489072),(572,14093884498194371043399),(575,2854841154172281938008480652315252954131538089),(576,37783396443427600794361876),(577,1720444884832075831),(579,37783101291044113199169589),(582,628928551911508798447823585312),(584,8781663607213365256334),(587,131955758366832),(589,6267579042081335271672296522612780),(592,7637744768021773295752),(593,38388006841621861051400221),(601,72845344589573134576918664),(606,136904298537086),(607,93997782959210404992401449),(609,11363649242107861958661),(610,13577312604388730732585),(614,9335137996365679403184),(619,1032479775865302696978226315317),(626,10330604571072852557832),(627,1711436585126027349),(635,9445872500154033217681),(638,9445746390018416697501),(641,123159665344633),(645,4612235513110284541984),(648,14130777986341253455932),(649,7563885733583007129735),(651,995397782834733202),(659,9298113844446847803421),(666,34712080154089011957989825642064308485680303390766),(667,2515281263158786803703400460992540),(672,1139531116677685405),(680,1139536613564719249),(681,1135030266232471708),(683,1153045214095073440),(688,72845455256526777952116878),(689,8302034753246612136081),(713,96722551832627901526491196),(714,765124324423195948499975774261),(717,38388006967746293205286972),(718,9408852904619977990301),(720,284383377088762633861674729958201415991383219646087212),(722,77380661308245835431665824),(723,4686036011203080978492),(734,1032506373524700886170258415676),(735,1711436586065436741),(738,175925014814737),(739,107598567396306944564469796),(746,108203546823956623799140390),(747,123709353599109),(748,37783396461468940560269372),(749,557140121105158535093331165341),(754,13245334266954702577686),(767,77078319244940828349309135),(769,1966243),(773,8412728730129971986462),(774,4482878044082744748514611005898892),(784,1153061707440382111),(789,124826276857169123925016614),(790,1328620168083259436),(795,4464621029773900242961),(799,127558852673671),(800,13429788193594314162220),(801,1139543212245418148),(806,963856087936049173),(807,1135039063399366828),(808,10604380193),(809,8855450583504914628740),(813,140202162249878),(814,140202162446495),(815,2576175538829833561149505236582446),(819,21104030033901339282340340698035241020),(820,77077101530108795473338518),(822,4685896366076104794132),(827,1148544913472209071),(829,1080995317645164718),(830,628946084066479752377378791590),(832,1144045712428294318),(842,4685936917164583174191),(843,69823546725031903373705350),(847,9482774990001538523286),(850,9445881515601102094555),(856,981902930092851399),(861,63140865368410444705342629295335899156),(864,262464748901864311817639362599),(888,981902929958592655),(894,1013430876867125393),(895,10920940922624901677063),(897,8458292204962398966890084463714345),(910,1720444884026638398),(911,4685968442362444513312),(912,62871706577752443885592712),(914,126035128889807458127282244),(922,1148557009375387855),(933,77078319276465475716628670),(934,1148557009174143191),(935,1396185707164516383),(936,1787965337157812228),(937,136904230830167),(938,1751958533056086060),(939,3318039),(940,1842008532686258180),(941,9445881507353287975057),(942,15385147558008749203476),(943,1616862088905768998),(944,3514653),(945,3547445),(946,77077913344508114605678737),(947,3252489),(948,3318025),(949,3318029),(950,76473450493253093336817872),(951,3547409),(952,139104864895060),(955,3449113),(956,3514649),(957,3547417),(959,3318043),(960,34156213174254881670037540),(961,16979525716),(962,3547421),(963,35665599345142918407258143),(964,3547423),(966,3252517),(967,9408852910117939150934),(969,3252519),(973,3449129),(974,3481897),(975,3547433),(976,1769972931565568044),(977,14352044320389790793794),(978,1783483730447679532),(979,14499618272979467206722),(980,1819512527466643500),(981,1842030525603495980),(982,1153045214430224529),(983,14942340130748496445506),(985,123709487833223),(987,139652339761278),(988,3121461),(991,1153045213960446097),(992,2924855),(997,3547447),(998,13245334270803194994789),(999,16644735073),(1000,11843278096073809510408),(1006,3547457),(1007,32038969473756370651242500),(1009,1819524075560099884),(1010,257522057164172478927826354196),(1011,3318085),(1012,1837514832556367876),(1013,3252551),(1015,3318087),(1016,8523364153084907806882),(1017,175928370511920),(1018,11437512783995016241190),(1019,3318111),(1020,14610298737421724516418),(1021,107598235323386772274356229),(1023,1026900988382969956),(1024,127558852468871),(1026,954843394345042004),(1027,3416405),(1028,3449173),(1029,3514709),(1030,1535796199658266644),(1031,93696104915636158239940630),(1034,11363757329598631878676),(1035,1013431975707672733),(1036,1134987379439861884),(1037,1085494519159070935),(1038,4464580473187998277652),(1039,9408924968811890991249),(1040,2150173131189928875084353894891550),(1042,1143994578694602878),(1043,131951194325124),(1045,9372026984762030350542),(1046,886400735498763035597200941135),(1047,3514721),(1048,963850593599782998),(1049,123709756268701),(1051,3416421),(1052,3449189),(1053,3481957),(1054,76171182099814287501860905),(1056,314468205850073573737623715848),(1058,3449191),(1059,3481959),(1062,314473646274736963220564008998),(1065,1153061707440185489),(1066,819735405523927094),(1067,123709488201863),(1068,4888610422728648514998616997470353),(1070,77077913371531361771774111),(1071,3481969),(1072,1035908187637710950),(1074,15237560108916392214578),(1075,1008886589873487968),(1076,9335137992517187403981),(1077,657604719426961424),(1078,4686036011199792324630),(1079,38388006967746293205008422),(1082,38388007003783337031303228),(1083,1824004582758588422),(1086,9445746396615486447761),(1087,4464643547772372779040),(1089,8855437072709656502429),(1090,3456780220052196516919280683034774613589639172),(1096,126034354072493372836585513),(1100,123709488029855),(1102,1387177408398270484),(1104,563017030140674077),(1105,4686017987454964072479),(1107,140202431144086),(1109,7822234720708013490204),(1110,138548934582325),(1116,35665525535645875243835414),(1117,1711436585126060123),(1123,549710363957796167558068674705),(1125,1044949476652384391),(1127,14899929295),(1128,51177427936563469212387987540404125700),(1135,1711436585125765173),(1140,4685981958111477760031),(1143,7231862353554629075077),(1146,711649014467035166),(1152,7181353014),(1153,114362363994247),(1158,4686036011203080773682),(1160,4686017987455769378847),(1161,117108928127037),(1162,4464580473187998097437),(1164,51177427936563469212387987541813526534),(1165,9372026980913873797318),(1166,1117012568181407864),(1167,563012082002665504),(1169,76473450466227646140825776),(1170,1261090910939283464),(1171,114861087508177387602452557),(1173,8523422699328428482695),(1174,1080982120351064196),(1175,1035953269896061033),(1177,2150190453584401461496005454520357),(1178,108203214755541699262930991),(1179,1116968032187777040),(1180,86871887847452),(1181,9150242661430939549736),(1183,118210788761747),(1185,2287666511357753425940),(1187,77380661308241984993198242),(1188,1144014372185038888),(1190,1135037413527888044),(1197,855784546662424726),(1202,1085494518219407493),(1203,139652204839033),(1204,1085493419378278533),(1205,116558702518300),(1206,314474553374993096960435986461),(1208,126458199482487),(1209,14363033721),(1210,1153045214363517088),(1211,2576145825548438628967520579952672),(1212,9445818463007228567728),(1213,855785096552194183),(1216,100616455241791),(1217,11843372695856515293204),(1224,4464643552723128008721),(1230,4612068853535994019869),(1232,4612194980714644938793),(1234,13134545706772720951337),(1236,77380144857964065217847501),(1238,175925887426591),(1239,959367336615452819),(1240,572010483016966175),(1242,574472188238806583024339402884),(1244,1116972980930379896),(1245,8302003219251651166355),(1246,4464643547772507095072),(1248,36574359943347429515198493),(1254,1148557008301383839),(1263,2150158270771006118243477641109550),(1271,1148557008301646014),(1278,61147003104702867452716371966354128924),(1284,1441220606745362485),(1290,14093884498193834369118),(1292,631418941572030865646854316182),(1293,5172608729671458909241187981582493),(1294,4686036011203080994878),(1296,50176177573767325092659228),(1304,828761848849604741),(1305,6936804533563372576901),(1306,14093884498194169839678),(1307,14093884498192558907423),(1308,136354877857879),(1309,9445818456959310586071),(1310,1387155418501308469),(1311,1387155418501275701),(1312,140202162643142),(1313,3383639),(1314,3383607),(1316,3416445),(1317,7564052382712138514580),(1318,14093884498193834369086),(1319,1860056471401062422),(1320,11437512784544503603222),(1321,1085495068646211720),(1322,3383679),(1323,3137917),(1324,314474553264204533479919493149),(1325,4686035995259021262879),(1326,56826191963905616159858828),(1327,123709488226454),(1328,1261054626854256648),(1329,38388006967746293205008432),(1330,309521886228302930912586989648),(1331,1387177408264028189),(1332,169328347856925),(1333,169330361147421),(1334,31434358890913976117501960),(1335,132506654629974),(1336,8744711522236567945300),(1337,12147720312),(1338,108203214782563847118823494),(1339,4686036011203483729982),(1340,3121473),(1341,175925887311889),(1342,111225640025578959729721392),(1343,2548021),(1344,1153061708514517182),(1346,1148519072331456662),(1347,126035128889807458127020068),(1348,1860056473280561207),(1350,15503909014),(1351,1153061707037786271),(1352,122060220391559),(1353,140202162249863),(1356,1148541614467235975),(1357,1026940575633997924),(1358,4686035995257209282592),(1359,8486529217774857560160),(1360,2535603293493525574025291447631910),(1361,2629943),(1362,4685720720192743718944),(1363,1445688469291827220),(1364,18740564052032768300023828),(1365,136905372737720),(1366,279807395833728110513388732462),(1367,11363685274753373151252),(1368,2576175540341064627155385100779568),(1369,1441221707330674705),(1370,9335137994716412084412),(1371,77380587498732843845845076),(1372,139104865665144),(1373,262470492037476332793191841836),(1374,138552693194873),(1375,968383332164452484),(1376,631407152995754114171500994708),(1378,107598567378292548068548676),(1379,139654620700759),(1380,175934679687200),(1381,127557107761288),(1382,3416373),(1383,9445872508950931939516),(1384,9445872508949925167261),(1385,33854018585804027250196524),(1386,954848891298914397),(1387,117111746961555),(1388,1148522920622260386),(1389,3137857),(1390,210560637861920),(1392,3449209),(1393,1035944469373296661),(1394,176479737282615),(1395,126458199482470),(1396,3383655),(1397,347124904149781452896249896242654462771345),(1398,123159664599136),(1399,125358687854692),(1400,139650191056927),(1401,563009332619681812),(1402,8194856082979735404881305390972934),(1403,633901471333153050184327495877),(1404,101717040758837),(1405,117108525539421),(1407,36572293687334791498874900),(1408,703187724824897537175839735820),(1409,4686036011203685048382),(1410,38388006967746290453504048),(1411,8302025743298779676831),(1412,93699942342885268139728949),(1413,1391681012522254396),(1414,37783433282875301464145940),(1415,508962286787174429),(1416,136903559659604),(1417,274854729019061315146927759404),(1418,117111746961556),(1419,1445688469291941908),(1420,53171696006935162518226996463218794528),(1421,3456759802610970293228846919682433648594952196),(1422,108205022599511867673821254),(1423,4686035995257343541280),(1424,257509664014224383754369138696),(1425,34155880916661281571020838),(1426,31434358922440823179313160),(1427,954843394345042007),(1428,68010231742054406217244806),(1429,7261734054629726861080875672330310),(1430,584374197137547156014759035014),(1431,7221260807318735326679160785797124),(1432,38387896201690914952200230),(1433,136353804632183),(1434,1044958823239434373),(1435,1724948484660625468),(1436,1387141674270367780),(1437,169330495414325),(1438,1134999475543580712),(1439,1441221703438303264),(1440,75264044995183321272811561),(1441,11437512784544503603238),(1442,1396185707164639270),(1443,9408961005855583207584),(1444,38386863008365906860605448),(1445,11437512784544772055078),(1446,10920981453922841731110),(1447,8486457129394494054484),(1448,125908847075476),(1449,1387177410411552821),(1450,8855464076159572877366),(1451,8855400994427634491478),(1452,77380144799411770892746909),(1453,1711436586065559597),(1454,2287666510258040471572),(1455,9445818464106941382829),(1457,139654687866980),(1458,4612235516959716245536),(1459,4612235516959112167456),(1460,1711436586065731629),(1461,14020088513050473570349),(1462,1013418780964233361),(1463,8117414155484147056661),(1464,14020088513048997437500),(1465,98966516178965),(1466,940942028867029693286547226677),(1467,4503148070659668846165739286274198),(1468,8892402627796626964589),(1469,1139547610023682263),(1470,851279847053607069),(1471,4685743240939995267094),(1472,954848891298807869),(1473,1148538865956675741),(1474,1387155418031472676),(1475,1121500773102297238),(1476,14093884496544566927422),(1477,1720444882952634419),(1478,257522056057331805708100116512),(1479,122060220457095),(1480,1148548761561579679),(1481,139654687866964),(1482,1711436586065690677),(1483,1148548761762848927),(1484,1157562006184059030),(1485,35665599345142918407307296),(1486,594275904210508092372970995798),(1487,126035128835757662777286697),(1488,1878069769794920477),(1489,815238954265788563),(1490,175934679556156),(1491,15790975927630359339028),(1492,1121524414547886164),(1493,35667481097686021503836201),(1494,794795288137844058686132322324),(1495,2287666510258040504352),(1496,572025877991751711),(1497,14020088513050473963612),(1498,14093884498194169839647),(1499,123159665344598),(1501,116559507546152),(1502,3210012724991399206932),(1503,2287643989510319243286),(1504,138552828133500),(1505,1032508491542867359161358131241),(1506,136904230830164),(1507,175930249445405),(1508,136904231796832),(1509,7220817624784670948858919290986505),(1510,38388007003775639509983263),(1511,1000352270420351415916094218272),(1512,14093884496544566927454),(1513,1013418780964036744),(1514,963850593599782997),(1515,66497856833787026402869393),(1516,3121509),(1517,1607853794636169276),(1518,127008694264015),(1519,123709756727494),(1520,118210789040275),(1521,9150553435095270719608),(1522,1153061707440439455),(1523,7342632904284024488068),(1525,933445177628180501812059029557),(1526,314470321470415540720478142508),(1527,2393604140929220610521119093817382),(1528,37887561969266315647258265648112500777),(1529,9372026978707803414633),(1530,8276134276314787336632057165553712),(1531,131955623329879),(1532,1153045213960839328),(1533,1153060607928934560),(1534,14093884496543895789647),(1535,703177750965524787600768081940),(1536,9445746393866908729503),(1537,9445818456958974943392),(1538,114859316620748507757060116),(1539,9445746396066401747101),(1540,14020088513050473963580),(1541,140202833797255),(1542,1080987620459790493),(1543,77380107905922524633079953),(1544,101167351193623),(1545,13134969046789310423076),(1546,846777897163235461),(1547,8855473099851636269140),(1548,309519165813126866775161995317),(1550,1148541614467629206),(1551,1080989266169765993),(1552,1040432681274491015),(1553,8301827554674377605256),(1554,549700692145365843257385468049),(1555,614081130122138649675026276472),(1556,1720444884831887391),(1558,1153045214563803169),(1559,131403989049519),(1560,108203214782563847118823462),(1561,21103989431939094691250178431488901150),(1562,140202833797270),(1563,572017631386066966),(1564,8302003224201131188381),(1565,1080963426908545158),(1566,131951059410985),(1567,101167352037439),(1568,9408668240540165488790),(1569,122060220391571),(1570,1711437685778513980),(1571,8781650092015765151889),(1572,1085494518889906311),(1573,138555176222816),(1574,14093884498194169970750),(1576,140754602934335),(1578,4464643549974282149956),(1579,77380661294708645384437919),(1580,8855464076159304409142),(1581,8855464092651978825812),(1582,1080990369707925609),(1584,9445818456959444811983),(1585,3210003715043230998548),(1586,10920940921525658525704),(1587,40047212550011432054133008817648533536),(1588,2213848007116409045024),(1589,34088551882781),(1590,262470492258846274375257702404),(1591,138555176222817),(1592,126035128867289459990429732),(1593,3991994022093203360272889059534160422334963716),(1594,572025879400980511),(1595,1787965339640979460),(1597,2287662006658413101076),(1598,123709487833235),(1599,115463853326544816277217311),(1600,1441214007192395808),(1601,136353669718100),(1602,12544781373947744239636),(1603,127008694296791),(1604,117659019157544),(1605,968373436358566035),(1606,1396180759832092691),(1607,1117018059497611305),(1608,1153061706769350815),(1609,68917036422390967108542505),(1610,108313439338637),(1611,122060220588191),(1612,108202698242201285109932073),(1613,17114521807),(1614,9150589481488032718968),(1615,118211393142943),(1616,14430101663),(1617,7261716721353888740840251425882213),(1618,1144034165945630846),(1619,113945870734198511432958029),(1620,572023680109248543),(1621,6383334645262242160775),(1622,519972560543226244764445460867938014035999),(1623,117661972627496),(1624,11437553347727475490847),(1625,1008926177124515961),(1626,115758115495227372037423126),(1627,13208620924441176350790),(1628,107599010140684363347304516),(1629,13135216812939207835715),(1630,2039932),(1631,14020097521898996146236),(1633,14429708423),(1634,208915598639163),(1635,1711436584052023325),(1636,9150553421901131186296),(1637,794676),(1638,14093884496544902029359),(1639,118210789040287),(1640,572025879401029680),(1641,15503966423),(1642,1013429776952729733),(1643,8458022326779394266463513256206342),(1644,15089999660526044921902),(1646,136905305620592),(1647,1819512527466668073),(1648,307042075775538654741461844009),(1649,1148550411231936732),(1650,2039860),(1652,9408924972660920426672),(1653,13134568226422474448964),(1654,421967749342159459622661963987299036446724),(1655,3969881134529877421745685483828732001161388068),(1656,12147720276),(1657,130857454854359),(1658,132507124949207),(1659,140203907670231),(1660,1441221708136013856),(1661,136353804124245),(1662,968378385771577503),(1663,1441220604194979871),(1665,68914527665196939723743260),(1666,10920940921525859852293),(1667,136900472741928),(1668,9408924972110090526889),(1669,118207567093831),(1670,16979918888),(1671,14093884494345342009403),(1672,1148557009375469775),(1673,72845418376549429549342860),(1674,9445872500154502996125),(1675,7261573110636117258354211385303138),(1676,981902929958592674),(1677,117661972529180),(1678,68010121102126211715170406),(1679,117109263630376),(1680,16711950460),(1681,4219251282054889266484086431613062),(1682,1148550411634647238),(1683,9150584977886995841144),(1684,14899929223),(1685,118210789040263),(1686,14429905031),(1687,77078171670978891816689784),(1688,4686022494353931821085),(1689,11275083816),(1690,306291186820306705427460282050743223779383),(1691,11843381719552337100862),(1692,8855464099249048592480),(1693,1032506372676056076587421311017),(1694,1044962121573073032),(1695,1085494518219407496),(1696,9445881505701604638879),(1697,122408425186410819356295234),(1698,1724943532630138899),(1699,3136216737648075898897),(1700,132506654990502),(1701,77078356133924276428005582),(1702,8228216247351033626654),(1703,3136225748696426758176),(1704,1148518521434792086),(1705,945856316234855744563084771390),(1706,15237582630764162039870),(1707,1441220604396478496),(1708,1391629878520086536),(1709,1400637077774827528),(1710,1148536114828992671),(1711,1860056473481756727),(1712,9297978721614351212598),(1713,72846082454832482526281868),(1714,139652204839009),(1715,116560447152182),(1716,138552693194849),(1717,1080983771162443888),(1718,131955623329889),(1719,117662039179350),(1720,127557107327109),(1721,126458065109089),(1722,136903559970902),(1723,136904231059552),(1724,1044962121102794887),(1725,1044948926292172936),(1726,8560316187477793636484),(1728,1711436586065633325),(1731,127557309087877),(1732,8560316187478465282246),(1733,31132127499066211769253919),(1735,9298154425229388644508),(1736,9445881515601102094542),(1737,112713230590085),(1738,11363649242107258052628),(1739,122060220588167),(1740,68916594074382001775902852),(1741,14093884498194169970782),(1742,130857387729111),(1743,72845455265533977341075596),(1744,1153061708514058399),(1745,1013431976244519057),(1746,127557308579911),(1747,886461786547801479550077362208),(1748,1396180759362289695),(1749,7261909810680282510471119617310798),(1750,1396172513025081391),(1751,8707854109071897763973),(1752,16711123028),(1753,108203214755541699263078479),(1754,140202431144134),(1755,1387164214124453908),(1756,170427993604127),(1759,9445881507354093740240),(1760,76170739305844498609119273),(1761,76170739305844499481534505),(1762,1085494518890414276),(1763,1035950524204638342),(1764,14093884491596093440062),(1766,4685927890723740713001),(1767,127556637466705),(1768,126036604683378749644513372),(1769,1035925232349929606),(1770,9445818463007429894320),(1771,314473646274736963223181254703),(1772,13134590746619634556964),(1773,1153054010859307168),(1774,38387859353234914375098390),(1775,563012082606710825),(1776,1387141674270367764),(1777,8744801651410431770822),(1778,1441182120549810207),(1779,981901280825409620),(1780,8302034746649542385821),(1781,8117288054694580748349),(1782,9445881516150320652447),(1783,1153054010859307228),(1784,120960574529669),(1785,1139543211977195740),(1786,77075699505508196780597405),(1787,1013431976714305681),(1788,1013431976714281105),(1789,17614360195764928077432756408097587204),(1790,631422264494694302494345109649),(1791,1071984270166909094),(1792,140203303690447),(1793,8818588628804915822788),(1794,1013430876330262687),(1795,136904633532500),(1796,1153061708514517214),(1797,9445881516150522241214),(1798,9445746397716004716700),(1799,1031438677165801605),(1800,11363577188362316300317),(1801,228706539716712),(1802,136904633532513),(1803,9445881514501254660255),(1804,262460819745340580137078677510),(1805,59488916131983744046680402108340305926),(1806,140754199961769),(1807,1080987620258488526),(1809,1607818055877165076),(1810,14430101654),(1811,9445881514498435940514),(1812,9445746389465640984721),(1813,302093036513242585241462652948),(1814,1441221703773904944),(1815,38387195256940211869229097),(1816,4665409825786960047547857780129925),(1818,35665599345142918205931542),(1819,115464222261428491102158895),(1820,1441185968370737169),(1822,9150598491986426708088),(1823,1720444885033271351),(1824,1085494517749563588),(1825,3991994022093203360272890240274414771796033580),(1826,15385147558008279416877),(1827,1013431426018943109),(1829,1396185707164639263),(1830,131957436235919),(1832,9408960997608909955229),(1833,1396185707164639254),(1834,1143976435209003075),(1835,1153045214430625887),(1836,1008926177124515936),(1837,9445872508952140120269),(1838,37783396506504934216425501),(1839,262474421489161483201370275844),(1840,108203214782563847118413862),(1841,1441185969176043549),(1842,122060220588179),(1843,1153061707440644159),(1844,11363649242107862130708),(1845,20771398479259925572409333558976823340),(1846,136351858475049),(1847,139653412757623),(1848,14094316844858177626215),(1850,116558701961237),(1851,1693419988264558633),(1852,2211045119104011747347490360803356),(1853,933445177517486532621052477519),(1854,127548785221701),(1855,124826203092707527279206455),(1856,1400652473152299037),(1857,1387155418165714973),(1858,38386863030896550052356118),(1859,136353804877944),(1860,990909029970133125),(1863,11437445230550092947487),(1865,2576140873485828577022894038941727),(1866,4259615217133407037068699517697311712884391967),(1867,309519165997544756919495245870),(1868,1148550411634614491),(1869,3099395315891592929286),(1870,11363649245956354154516),(1871,208915598770235),(1872,1441220602986995729),(1873,1387177408263913492),(1874,1387137825308483604),(1875,175926021586975),(1876,175930383663135),(1877,7748194942240954539450896461873196),(1878,1148548761293144223),(1879,89464532510089730620424200),(1880,1148548761964437694),(1881,14093884491595489198127),(1882,13134550210374361653293),(1883,119688268305299409180672066),(1884,8523125425466923597956),(1885,1711436585126035507),(1886,2150190453584401461496005454520324),(1887,77077212287150924137488534),(1888,1441220607818833937),(1889,1842030525804879918),(1890,30527664611779644701933609),(1891,104465954168995),(1892,108202919607636518030991401),(1894,7010591510957722427527),(1895,1819512527802261548),(1897,1135026966690889852),(1901,981897982156013608),(1902,13134568225872583925796),(1903,549700692145365843807275499662),(1905,59488916131983744046680402108340305943),(1906,59243416400319521383055493),(1907,114859316620751259287593005),(1908,1819512527668027438),(1910,85771570913308),(1911,13134550211474074664996),(1912,1080962874132307989),(1913,1148544913472086175),(1914,1153061707239112815),(1916,9408961001457536655543),(1917,860288145685758111),(1918,9445881510102470025350),(1919,1085495067304034440),(1920,981897982155915292),(1922,14362632313),(1924,8560316192426536075462),(1925,8264965591174996852832),(1926,115457101795695841719599151),(1928,9150409306713055330424),(1929,1116978477548609557),(1930,5111761501465224958596606862622853),(1931,1008892084881104917),(1932,1044962119425269831),(1935,9150598491985956544632),(1937,9335137992517052792977),(1938,9150598493085333971064),(1939,1121528813467402409),(1940,8560316187478397616260),(1941,238052790730783),(1942,62642445476905408454064726708182335517),(1943,1072180900298019008480486547478),(1944,108203030288100962167349295),(1945,1139547610023395497),(1947,13577312604388730724400),(1948,140201625510047),(1950,1148557008704381135),(1951,132506520756388),(1952,9408956494009484279928),(1953,13577375657532561621039),(1954,631421964071222995437049077910),(1955,574473698252265855907775185030),(1956,74959267587872811111186552),(1957,9150598490336890830968),(1958,4612172453919945277469),(1959,2535563671855448907461402672087084),(1960,1040432130981879958),(1961,9445818463007429730480),(1963,126456051982423),(1964,9408961006405338521757),(1966,911158025127196121707256872997),(1967,38387453479833145385943057),(1968,9335169517714511872120),(1969,13577312605488510992431),(1970,14093884491596093440031),(1971,14093884491596093177907),(1973,10921269704093625294884),(1975,8412724196295184293984),(1976,38387195256953955764576297),(1977,139104864895076),(1978,114362363207689),(1979,1396198906136027189),(1980,38386863039906499495460884),(1981,11363433067675876753413),(1982,262463237855265752722788368388),(1983,13577871053491706396720),(1985,122113314206249756928679968),(1986,1004404982089474194),(1987,314474553079592963810383011860),(1989,1121528813467713696),(1990,9445746396065931976861),(1991,1117019159478968419),(1992,9445746396616425996447),(1993,9371981942711529709673),(1994,38388007003783337031303260),(1995,1035953269560516713),(1996,65894058146376852752597022),(1997,127558852305022),(1998,6247244631740855176926266120110086),(1999,1085495067840979080),(2000,7748766872050815134043690043424806),(2001,101167352012950),(2002,122113314269304002955354144),(2003,14093884496544902553647),(2004,2072663),(2005,67103020796430335752716433),(2006,8301967182756440096913),(2007,7221340035481249591025552033349636),(2008,136901412159542),(2010,1139534415614607388),(2012,1387141674538803220),(2013,1044958821762605192),(2014,3992006273587599942546798654649728043707744300),(2015,74961259836229473207877752),(2016,68010121088617062100770900),(2017,11807303344999421444116),(2018,391846156621488159),(2020,136354475212887),(2021,8191345273908451582099),(2022,1396180759362314271),(2023,77682892794679635771441302),(2024,93696437024583479422476329),(2025,92368641335345),(2026,62870046294216368882516103),(2028,881482220727887451853708238889),(2029,515042602433362833698198765704),(2030,1085495067438268552),(2031,810733704968315012),(2032,1153045214564884685),(2033,1459226208289464324),(2034,5192928280801425499380663983726754),(2035,1441221702901375008),(2036,15089733899766565249030),(2037,13135149190224514719780),(2038,547232369144430752099806093448),(2039,7261984087989334016012984156299305),(2040,123155772080161),(2041,122113314206249756794478624),(2042,9445818463007429754929),(2043,108203214755541696914022447),(2044,127557309071495),(2045,1040435979809448071),(2046,132505782591621),(2047,1040435979809628329),(2048,277330607474187983474303238160),(2050,4686036011753104908319),(2051,9445881505702477226135),(2053,140203236532439),(2054,968378385838825631),(2056,208915598762037),(2057,67797767473017683897890858555283095584),(2059,106389051208812818512216095),(2061,4464575969587901046816),(2063,8302021238599640678559),(2067,1400666217383387189),(2068,38387859353233814460817437),(2070,981902380739707084),(2071,1153060607929049303),(2074,819742003734659205),(2075,1148538315798208669),(2076,7932987261437885997188),(2077,886400735277397600360252645383),(2078,968374535534575763),(2079,8191322731717166416004),(2080,116560447070262),(2082,572010482547023901),(2084,572025878662783007),(2085,76774611676653672555249717),(2086,1441220604396478512),(2087,963857191810539654),(2090,1013431426018992285),(2091,8302034744997187920017),(2092,172881887584468717800025651669693069017118),(2093,2150170653798176453410861072367660),(2094,118208439771199),(2095,77076953830054865602134148),(2096,16979525729),(2097,1116972980930379873),(2099,62871780459304331032797317),(2100,37783285573811974187515926),(2101,59544208847036598541131836),(2102,1148536114761744543),(2103,175929444237329),(2104,136353669906519),(2105,1013431426489106595),(2107,7748791630851859145610763730280496),(2108,881482829618542753614930550825),(2111,37783101313557161385992224),(2114,20771337599841348607198328976205774877),(2115,120410952949910),(2116,4611965270744698748960),(2117,11806479219254102499369),(2119,37783101291044111051563044),(2121,8486529181490973843486),(2122,995412629462950021),(2123,123709756727446),(2124,9298194966416557285481),(2126,6936696433976968110220),(2127,1387177408263913501),(2130,9187564039927511089359),(2132,1085494518890553540),(2133,1085495068176466053),(2134,8302034749398522790045),(2135,1387137825576951828),(2136,16979525732),(2138,572025875844210717),(2139,1148554809278128287),(2140,9445818460806594298029),(2141,67102393593621030745907342),(2145,4686035995257209094175),(2147,4686035995255330037789),(2149,172884213875458018691234231915361341915180),(2150,4686036006804967432262),(2151,2341921085449179524859513423507037690847414707777910177858),(2152,2576145827361938065879353392439327),(2153,1445725305682976790),(2154,999917325649174660),(2158,4612194984564613259293),(2159,1153061708447359191),(2160,1148554810285105367),(2161,77077876473537964384174254),(2163,175930249420817),(2164,13134590746619634556996),(2167,309054892208587514135781786254548807814840141776257090),(2168,72543150154257864512987270),(2169,968375087236694163),(2171,125358553464919),(2173,445705566861932880662093881373),(2174,631421964071223004234954236066),(2175,14020097521898996146268),(2176,127008962699430),(2177,38387896273771601955577894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13262d68c850851 0x23fc45b81cf096e 0x39f434545938b26 0x196486685e921d2) (w 0x203444388390b26 0x18c4604906f15e6 0x37c42d86f501d2 0x13222c9c36b0faa)) (q (w 0x132625b8081039e 0x1a41e28c110275 0x3e7426488bd038e 0x264c446833d0ec6) (w 0xe2c579880d0e0e 0x26cc1b580e90c3a 0x48421b44c99426 0xe3c5aa833d0662))) (q (q (w 0x241436283c50706 0x419c794443781be 0x12dc0408d6b0852 0x238445e88171066) (w 0x10dc0d781bf038e 0x241436f8e370992 0x1dd436286f51416 0xdac3ea80df1126)) (q (w 0x10de030861d0b26 0x1843a1847f1e4d 0x3cac425447f8c3a 0xfcc09085cd120a) (w 0x13ec4f084ed09de 0x282c290852d17da 0x16e435986bd1366 0x32fc62287071326)))) (q (q (q (w 0xc4451e830b1b6e 0x10dc5668a49147e 0xdac37a80e900c2 0x37c56d8a4c886f) (w 0x381414a44c9872a 0x14740e68833102e 0x29245d08c4511b2 0x1946c7459386d6)) (q (w 0x16b4090841108c2 0xcc47668429084e 0xe0c25b8081039e 0x224c8378719116a) (w 0x132447e85930faa 0x33432c898b067a 0x10dc4fc89ff0dbe 0x187403086c508fe))) (q (q (w 0x6541da836b0dea 0x19636184bd0386 0x14c41ba8b0b14cd 0x1960328ce4886f) (w 0xdac84781e304b5 0x96e30e8f33076a 0x273a2c9c38f20d1 0x1b144c2847f019a)) (q (w 0xed403089c91c3a 0x96c4e3447f8d86 0x3344c2833d0d8a 0xed423f8743139e) (w 0x2724364803f0d86 0x70c0ca806100ca 0x6fc7764065897a 0xbe41c78b5c832b))))) (q (q (q (q (w 0x19636380648387 0x2994440849921dd 0x196431885e91766 0x96e37a85b70dbe) (w 0x14a42cc842f219d 0x1b7c50a8bfd04b6 0x18c437a85e90b6e 0xf6c874425b8cb2)) (q (w 0x18d40f78780885f 0x6dc476447f85b2 0x12f62a5887c8933 0x3b6a100c2970401) (w 0x16d42d784a90ae6 0xb9c01745998aae 0x1842ba86a48c0b 0x326c2bd8d908cab))) (q (q (w 0x1a2e2f48cb88cff 0x96e12d8a5721fd 0x1c2e1ef81f10fc9 0x1c8e2778df11259) (w 0x3eaa3cac5911d7d 0x85c1e345918b22 0x181c6ff43c7842a 0x1f9607084808f8b)) (q (w 0x2de23fecc871669 0x1844af480d8cae 0x181c674481392ae 0x213e28489529053) (w 0xe3c43d8f2f10e1 0x14044a8488f8dc6 0x22a6283894e912f 0x257a36ac6d5007d)))) (q (q (q (w 0x245e01f85070d92 0x32224b7c0f7007d 0x1b244a783411df2 0xd0655586c70c2e) (w 0x21a2364c5792149 0x163c6a0497d895e 0x1f542f484d692ff 0x284e6aa87d2931f)) (q (w 0x2aea517cb87007d 0x369c44482d91d3e 0x1f54421883b0796 0x17a431885bd19d6) (w 0x18c42058ce4948f 0x43c252bc6c512aa 0x6a40d69057014e 0x3dc0944a659f5a))) (q (q (w 0x71435c8b5c81ef 0x2a3a094c3691142 0x3847e141c5875a 0x2d646f348a1837e) (w 0x1bac3a28c0e9507 0x3f02545c71111a6 0x15f44b94a958962 0x2a5427b873f13a2)) (q (w 0x73c7da8df70aee 0xdbc76944f782ba 0xdfc01f4a959e02 0x7fe0ff803e86ff) (w 0xfa0fbc1f7007d 0xcec01f4a319462 0xc5e18b803e8677 0xfa52eca5d007d)))))) (q (q (q (q (q (w 0xc1407c4a339466 0x3ce079803e81f3 0xfa077c0ef007d 0x1b4c01f46cf8d9e) (w 0xc5618a803e8da7 0xfa0fdc1fb007d 0xdec01f43398672 0xd1e182834686f7)) (q (w 0x80a1a1c3050685 0xc4c01f4203860a 0x29ce539803e8627 0xfa54bcb7d007d) (w 0x322c01f4ac3982a 0x2b7e678803e95b7 0xfa01cc039007d 0xc1407d4afd9bfa))) (q (q (w 0x256e4ad803e81f7 0xfa5b0c30516e5 0xc147784b739bea 0x2df65d1803e96f3) (w 0xfa560cac1007d 0xc147ef4b879ffe 0x2ece61d803e9747 0x43ea1bbc30506ed)) (q (w 0x22ac01f4305860a 0xebe1d7803e9157 0xfa575caeb007d 0x168c277403f81ee) (w 0x274403089c881ef 0x30d480383449773 0x2fa639e857b046a 0x38420cfc19f0589)))) (q (q (q (w 0x11f441042c585f2 0x1bd438c8a3517fb 0x21c452a90769813 0xc42607c87910be) (w 0x45c4184c1183ca 0x153c14a4c15823a 0xac3cb4c1b8a7e 0x30ae0728f7a8057)) (q (w 0x30ee10a82d11549 0x277a627c5f51add 0x1a3445d834b199a 0x21cc52488751cf6) (w 0x366c53b887910be 0x1bb4653887114aa 0x14d2346c6f50dae 0x15bc4108399073e))) (q (q (w 0x183c0ac43998ace 0x447cc439f8102 0x14e40aa4535802e 0x352c1948a5e82ab) (w 0x1cdc33f48bb93de 0x1cdc86f8e8693bf 0x314e6908a290d9a 0x2140b280e10da9)) (q (w 0x32044af4c5f8182 0x2834217842298f3 0x288c62f839f0916 0x22fa217c8e31402) (w 0x20e463c842f1d82 0x223444387dd0f0a 0x16b428e8e3d0e1a 0xdbc5118a010c62))))) (q (q (q (q (w 0x3b02217c8e3037e 0x238c1b785bd0faa 0x3ae40aa891c8917 0x28341f584010812) (w 0x179c2f48429084e 0x3d0445f81d30916 0x8947e74155855e 0x146c7e280d5132a)) (q (w 0x24744dc86d50b56 0x35e44af83eb1c7a 0x179c647842902b2 0x402c4f182af1e82) (w 0x3544c08e6282b3 0x146c1f589b90daa 0x24742148d79044a 0xe7c30789951c7a))) (q (q (w 0x16f43ea8c79135a 0x28041578f4102b2 0x42120acc1bf06de 0xfd467f81ef126a) (w 0xc3c7318c191472 0x349c36a89e301c2 0x137c28683db07d6 0x285c1578e3d123a)) (q (w 0x210c2db81bf136e 0x16f43ea89ad132a 0xe7e1b78a0d0bd2 0x14cc29186af148d) (w 0x20ec444870d0e0e 0x6fc1b7863121d2 0x100c1ff8efc87eb 0xf6c26f84230b52)))) (q (q (q (w 0x28341cf846f07ea 0x5540e7890702b2 0x26dc50b8603085e 0x28041578f411446) (w 0x55662988e30da2 0x31e464785bd0fa9 0x28040598081126e 0x1ae453386d48167)) (q (w 0x1f545668a490e0e 0x18c405988bf1d82 0x238c0df836f1402 0x177432b829a8167) (w 0x107420985e9141a 0x22fc26f82df0916 0x124c24e84b71c7a 0xdbc0df80b302aa))) (q (q (w 0x1b44500863111c6 0x1102059cc531446 0x380448e8fcb044e 0x16f487485e7141a) (w 0x41bc4af87d5106e 0xf6c6f886311342 0x37e445f86d509be 0x5561578f410a8e)) (q (w 0x2cc0aa836b0da9 0x288c3688a010c06 0x260c64040b398a6 0x56636380b282ab) (w 0x39d4681837502a9 0xa6e24e8e1e844f 0x1cec0308701040d 0x125c1138cae840f))))))) (q (q (q (q (q (q (w 0xe7e0df8d02844f 0x12641cf81b71209 0x340c2988dc0873f 0x89c6578701092e) (w 0x160c2bd839f044f 0x81e0328ce5040e 0x1cec030867f044d 0x18c45ce422780ca)) (q (w 0x273a1cfc9d913c2 0x33921fac94f17e2 0x89e6298159044e 0x15ec1fa84fb073d) (w 0x6bc5a385b30afe 0x1946298159044e 0x89e39d86550536 0x3a941858933048d))) (q (q (w 0x1e6c2f880711a8e 0x27ec4fc88b5159a 0x377c3ea87d7134e 0xe7e074836b1902) (w 0x7ac2f680711641 0xe7c4ff8a0b117a 0xfd6074836b187a 0x2554452898f20dd)) (q (w 0xdac1fa895712ba 0xfd441e894e87eb 0x37409d43f58e02 0x1e6c3bb8e9f04ea) (w 0x2efc3ea87d71492 0x1c41c681070792 0x7441fa8ce481bb 0x1941138309035e)))) (q (q (q (w 0x89e629815900c2 0x73445f80dd120d 0xb744db8a1703a2 0x18c44af90dd11c6) (w 0x131423a827681bb 0x217c74f8c650566 0x1f5c3ec8a490f36 0x1dd213ac6310faa)) (q (w 0x4ec28e81e318e2 0xc6c43b8039062e 0x31e41e48bcf06b6 0x844105820f04ea) (w 0xb7464789b7142e 0x257c86e88e31bbe 0x82e50080dd0c62 0xe418b851d1ba1))) (q (q (w 0x41fc26884688073 0x323c01c835b04eb 0x257c86e88e31bbe 0xc5a13bca010c62) (w 0x31e4121835b03c6 0x257c16e87d50f32 0x257c6ef8c8f04ee 0xd6c54342439402)) (q (w 0x2c4a13bc6310072 0x13141af836d08ea 0x216c63c83c90566 0x82c11c82770faa) (w 0xd1406e82430422 0x323c50b8711132a 0x43744718ddf05ba 0x376500863112be))))) (q (q (q (q (w 0x195c27d8eb113c5 0x216c1e482b30706 0x28044af82dd0faa 0x5641138a2313a2) (w 0x249c55d420b98a6 0xacc26282b108ea 0xf7439242398c62 0x29242738f4f1576)) (q (w 0x123c60642438c62 0x2540c280c1172e 0x19c03888bf096e 0x91c0e6858316e6) (w 0xa7c1c882a9120e 0x288c4af82dd0c06 0x1c405180b884ef 0x278c2bd8df9117e))) (q (q (w 0x10ac27d8f1f011a 0x1ea4121876b08de 0x1dbc682827704ce 0x1c4411c88630f3e) (w 0xb7464789b7142e 0x257c86e88e31bbe 0x3a7c41b80dd0632 0x27441058a4909ce)) (q (w 0x288c500863102b2 0x314c113836d06b6 0xab440180b4811b 0x11d449382430f4e) (w 0x1e6c42f82b3098a 0x2341e487d70fb2 0x26dc50b859706da 0x20dc4af82dd191e)))) (q (q (q (w 0x82c52484e71d3e 0x2804318815913a2 0x9d462982271446 0x18c40ac89d10416) (w 0x257c6478c531402 0x2dca046c2271446 0x1c3205aca9717ae 0x2924318846909a2)) (q (w 0x23c7888c248173 0x37605a818504d2 0x2b4060807d1e21 0x37460681710b22) (w 0x2bac01c8345075a 0x323c30180b906b6 0x257c86e88e31bbe 0x314c5118a010c62))) (q (q (w 0x160c0d7815913a2 0x22fc25b81b7120e 0xe6113808d038e 0x26e4047807d0181) (w 0x2e60568c470806 0x53448e85131659 0x2d413481ab0c9e 0xacc32b80b91e3e)) (q (w 0xebc25b803910b6 0x71c48388bf0b06 0x238c04681af036e 0x180c4af8ddf21ba) (w 0x18c4380815913a2 0x314c1138a231402 0x35402f88268073 0xce44ad832f1466)))))) (q (q (q (q (q (w 0x41ba02fc6031582 0xdac0e382df175a 0xc2c3dc85a0811b 0x423c0f786b90d5e) (w 0x17a426b885b1086 0x12481d40b986d6 0x1e9402787930276 0xc2c51e8f9d0d66)) (q (w 0xe2c5ca888d0ec6 0x18c41e582d10172 0x423c0f785b701d2 0x135c42187750faa) (w 0x194a060c36b0bd2 0x2a8c6dc40dd95b6 0xa6c64386a482e3 0x82e2bd85b31bb6))) (q (q (w 0x3c7c6038f4b0b69 0x1abc21f42758aae 0xa7e3668a2884ef 0x288c4af82dd178e) (w 0xd161af8cd88563 0x6ae57581ab152d 0x338c4dc80d10165 0x2ce2bd8c351816)) (q (w 0xebe1b981ef211d 0x13c21fac4ff13c5 0x101c211840380aa 0x104e6f88fbe8813) (w 0x10766758bd90d75 0x3012217c38d18d5 0x3c6221fcacd1492 0x278c08484e90c1e)))) (q (q (q (w 0x3692234c5590af6 0x13a43078937096e 0x11d645f856b0212 0x11a423a8cd313c5) (w 0xb646408c791576 0xa8c4088af320de 0x10fc3ea83c5178e 0x18a435781bf01c2)) (q (w 0x26dc29986f90dee 0x14ac4f986f51456 0x299c3b1888d0e1a 0x10bc4ca86b906d2) (w 0x11d639e8a8088d3 0xf141c184691446 0x6fc070843f0faa 0x2234386852b13e6))) (q (q (w 0xda435c8a670ec6 0x3dd2234c6f51456 0x42409d84e907c6 0x15ec7a089e3095e) (w 0x1abc39e872d0ab2 0x371c1f18b6c8917 0x1042247c57b1e82 0x325401b84230166)) (q (w 0x393433d80c304d2 0x24dc1bb848f0e62 0x2aec2378159096e 0x41bc16c8c81117e) (w 0x11a42458a230562 0x20443ba8af302ba 0x2f1c15182cb0706 0x38421f87d5078a))))) (q (q (q (q (w 0x1be437b8629037e 0x28ac4db85330a3a 0x1c3429589f30dea 0xda45338763111a) (w 0x2ce35c8f4d13a2 0x22fc0e78df713e5 0x2f9439e8a2320de 0x10fc3ea83c50706)) (q (w 0x160c28e81bf01c2 0x1bd451580b3120e 0x2234386852b13e6 0xda435c8a670ec6) (w 0x338c62789e08167 0x14044b988f90b06 0x17bc80588b68563 0x1b4462e4469a0de))) (q (q (w 0x1bf4234446fa016 0x1cf423789cf11ee 0x1f54158857b0e5a 0x334c3688f928563) (w 0x242c4f389d50afa 0x2a7a158c5010562 0x23ec368858f0e96 0xac44eb89f7138a)) (q (w 0x2a7a158c5010e02 0x1b4469c8f6f1a12 0x275c4fb89c51312 0x253c0eb882688d3) (w 0x26146408d971cca 0x11bc4e780fb18b6 0x1cb439e857b0e02 0x27820ebc3830af6)))) (q (q (q (w 0x17ac2fa89db1052 0x75c4b986d113b2 0x1fc46e241d78a02 0x1b447c98bf3080a) (w 0x2bc44f389d5128a 0xac4217846903ae 0x57405986ed0a02 0x6fc1e2838310e6)) (q (w 0x10fc3ea8bc70596 0x3d3437a86af01c2 0x2234386852b0a3a 0xda435c8a670ec6) (w 0x236461c88fc8167 0xe3c635886d020e 0xac62bd8ce283af 0x1b5473281d71315))) (q (q (w 0x1b52217c6c71402 0x1b1c500898b03ae 0x28146f787411406 0x75e25a86d10562) (w 0x244463382ef125d 0x1b542eb836b03a6 0x34b447e87ff072a 0x280c21781d71132)) (q (w 0x28047378741035e 0x1b1c6698def0b5a 0xac43688a05096a 0x3641b5866c83af) (w 0x1b341578a030daa 0x15e42b9860b1536 0x138450281d70ab2 0xcca0ebc2b10da2)))))))) (q (q (q (q (q (q (q (w 0x1a9c2758255049a 0x186c32b84290842 0x14d4476871707c6 0xe543178d3b14aa) (w 0x287443a887310e2 0x1bd42ac836b0dda 0x3c421a424d8dae 0x9a4691442f9be2)) (q (w 0x3a245ef829a88d3 0x28ac33689068917 0x11c41268904891f 0x165c305909311fe) (w 0x1564120889909c2 0x9362ac866d0ae6 0xe0c5748cb7066d 0x6cc37689bd10e2))) (q (q (w 0x28144858a111f26 0x242224cce6f11ce 0x123c24c824d0cda 0x2b5c36380d9115a) (w 0x111c25486cd055e 0x15642bd83f3080a 0x39945f0811b1376 0x226436880190daa)) (q (w 0x9a414b8d228933 0xac42d6864f03a6 0x42648148a2d0af6 0x2394202846d0366) (w 0x10bc7448031006e 0x1b444a088191212 0x12641208d2d1132 0x1b5415786cd0952)))) (q (q (q (w 0x11a432741b387c6 0xc401b809305c6 0x209c0d081d321fa 0xac439185ad0c06) (w 0x2264368857b2016 0x12a424c82411a5a 0x24e36382af0d9a 0x18bc376843f10e5)) (q (w 0x10142368f931cde 0x1b444128e89006e 0xf8c36a836b01b2 0x16ac34d874485c7) (w 0xdc126842908da 0x1b3422386d10062 0x1b541b580d90d8e 0x24c0d982e307c6))) (q (q (w 0x34b424c84a9055e 0x3e5c0db8910849b 0x1b44126843511ea 0xb8c36a836b1132) (w 0x12a415780930366 0x5e20d9cd2d0932 0x12642028dc51d12 0x40120bcc3e30952)) (q (w 0x1bd401b846d0c5e 0x28ac51489071372 0x1b5404981790366 0x1b341f182af0d8e) (w 0x126469688990952 0x1a7487e87448127 0x16b421481d30186 0x1d142d741798b56))))) (q (q (q (q (w 0x12d425b90fd03a6 0x55c13980b102f2 0x15cc28d8031006e 0xfac366801109be) (w 0x226400786c70bae 0x24c24c82411a5a 0x1564489903e82f3 0xe542f58a1d1222)) (q (w 0x1b3440c41b3836e 0x1b1c4dc81b3049b 0x218441382b1104a 0x1b440bc87ff11ea) (w 0x5e624c8d2d1132 0x6ce68e86830529 0x24c0bc85cb190e 0x6bc2c940938482))) (q (q (w 0x12d415885ad1422 0x15cc3638a0d0dba 0x5e60498c87131a 0xf340f8844f07c1) (w 0x1f9c318826f16ea 0x3b9c46f82a90f52 0x20dc5248a510646 0x21ec43987cb0ec6)) (q (w 0x317450586310dda 0x3fc17c8a0f02f2 0x131c27786d50d9a 0x1b7436889f9140e) (w 0x26342b986c7141a 0x22720bcc093190e 0x23fa137c7c3159a 0x3fc277857d1c96)))) (q (q (q (w 0x24c4c6826f1ca6 0x36436a86cd141e 0x120446d426f855e 0x302c158846f085e) (w 0x1b5406c826f1422 0x263436682af141e 0x6ca137c9310126 0x28320bcc24102f2)) (q (w 0x9be0bc86c704de 0x3442118055104d 0x42a454684050916 0x12a41f182af04de) (w 0xd0c718417982f2 0x11b43278269052e 0x34441380370342 0x5e42e580930da2))) (q (q (w 0x1b5436382af0d9a 0x68625483e30812 0x2664516881511cd 0x1d8c5748a5502f6) (w 0x1b64376887b10e2 0x28ac224899482f7 0x9be50b8a011452 0x172c1378c5d02f5)) (q (w 0x24142f58bcc82f7 0x289c4c98a23144a 0x15f41f9817b13fe 0x30d427784f10ab2) (w 0x1b44301842f0342 0x1b1c36681790126 0x102415780d90daa 0x23120bdc4a907c6)))))) (q (q (q (q (q (w 0x6865e6881d06ea 0x50409f88471f79 0x2bfc0c987c703de 0xe7472581070362) (w 0x1b640d0890911ca 0x239a0c9c2f90bd6 0x64c516890b060a 0x6c481441938bd6)) (q (w 0x266446688f10343 0x64e2f581130326 0x21544128d351031 0x1b340498df101e2) (w 0x12a41f18409055e 0x5ec0eb85eb0562 0x3a245d1426f82f2 0x1a6c236427389e2))) (q (q (w 0x2e8c01880370852 0x15f47f084ef006f 0x24c13983f30326 0x36436a86cd088e) (w 0xf8c0bd81d70562 0x64e0bc82af0952 0x3c4137812509dd 0x102404981931872)) (q (w 0x64e15784a907c6 0xbe45338d5f0f69 0x28ac4ca841311c6 0x1b3404981931452) (w 0x5ec15886d50d8e 0xabc25483e30812 0x49461c80368327 0x15647f084ef01a2)))) (q (q (q (w 0x1b54204817b0326 0x24c25483e3055e 0x64428d8010806f 0xdc12084ef1746) (w 0x22fc318808c82f7 0x64e5008a291446 0x174c4aa82111315 0xd0c32b8f4714ea)) (q (w 0x2ba43a285cb1722 0x1b6462e86ed10e2 0x105c28d81990326 0x1ac42784193896a) (w 0x215c0928199a12e 0xdc04981258482 0x297c84b801a83af 0x16ba137c03701a2))) (q (q (w 0x4401885ad0326 0x1b340bd86c7007a 0x13b41f986d501f2 0x1bf42be824109de) (w 0x1b4413781d70f66 0xdc0bc85cb0126 0x12d461c403d81b2 0x3c442b8125104e)) (q (w 0xdc049803d1be2 0x3f2c2b9801a807b 0x12d461c812481f3 0xdc12080f90126) (w 0x137c1f580f9104e 0xdc01e88570482 0x742f587e481f3 0x1ffc42a89b91032))))) (q (q (q (q (w 0x1b1c0bc80930da2 0x1b5426f83eb0d9a 0x3e401b803d10ae 0x13bc06a851a803b) (w 0x90400e801b0ae6 0x1d74439401d806e 0x3841ba80378dda 0x24e37a8e94807b)) (q (w 0x150c29c82410035 0x90414a40f9803a 0x49600e85430a72 0x21cc5248a950e11) (w 0x32942f386f50dda 0xf641eb81dd0842 0x41cc0088ed30db2 0x90471e81b3002e))) (q (q (w 0x3e409284b50d8e 0x151429c85430a8e 0x4200ec01d0a3a 0x25a40198f3f212e) (w 0x14ec2a48d1881f3 0x234c5c08356824b 0x1bb4102894e82f3 0x361c4e485e70c36)) (q (w 0x484402898512ca 0x176c36b84f30232 0x274439e853d13aa 0x7347c58c010b5a) (w 0x1ecc25a857d1242 0x275439e875a82f7 0x1bb416d8205115e 0x27444e486dd2036)))) (q (q (q (w 0x15f42f386170c0e 0x5ec5c0894f096a 0x6ce36289c68327 0x406c57489d101fa) (w 0x195c75082db0fa6 0x1d6c4e48b5f115e 0x1cf46f68cf718ae 0x234c25a857d1242)) (q (w 0x64c0bd8b81129e 0x14cc287882081fb 0x295451a847d153a 0x1bd40bc8d310fa6) (w 0x3f44ea86e3071e 0x165c4cd89cb1702 0x234c0df84e1030e 0xb6c42040fd82f6))) (q (q (w 0x27544e48b4f00e2 0x73c39a822d115e 0x21a42d989d11bce 0x274c3a086c302ce) (w 0x12d42be81bf01fa 0x253c0bd88d30f66 0x1bf445740fd8632 0x64e2d38ea10a3a)) (q (w 0x15f407e8c971309 0x2874291905881fb 0x20120ebc5a714ee 0x12d43d9818b1886) (w 0x17bc5a789c7139e 0x172c2be85e70bd6 0x75c29985a68317 0x5ec60b41d786de))))))) (q (q (q (q (q (q (w 0x266c0eb88d30b96 0x61c27085971396 0x62e0c5838f14ee 0x32620ebc1cd16b1) (w 0x1f2c574831f0d7a 0x25ca102c87b10e2 0x8b65dc89c919a6 0x1cf47c685831505)) (q (w 0xc6c19b898484df 0x9ce1c1820901fe 0x190423c81dd13a9 0x36cc1f08a7d18aa) (w 0x1f3c6d589c50856 0x217c52a85011386 0x1fbc3f383f310f2 0x272c3d588510f52))) (q (q (w 0x20dc75a83bb0696 0x1f746d385b710e6 0x21ec4388ae914ea 0x77637585eb0dda) (w 0x30743d981191009 0x271414bc9d511ee 0x25cc3e7888f1bca 0x77400f8d050432)) (q (w 0xd2c3d2879304e6 0x1e7c37589cb0776 0x29d41f981db00a2 0x2ba443d87dd1b4e) (w 0x21cc41b8eb510e2 0x7762db85eb0dda 0x11ec1e8818f052d 0x36ac4e2842b08ee)))) (q (q (q (w 0x7c4b985010f9e 0x21ec3c485b70dd6 0x2ba453a83f314aa 0x8662f586ed10e2) (w 0x36ac11b842b1f5d 0x2464685011c32 0x1eac3f387ef0432 0x1f2c4cd89cb0f52)) (q (w 0x369c53a81db00a2 0x20dc75a887115d2 0x7741e485b710e6 0x17ac376887b0fba) (w 0xd741af8ade8433 0x353427a42198432 0xd7c36789d284e7 0x14242b8429786ba))) (q (q (w 0x120c38e86fb08ee 0x43c08389c304e6 0x1ea43fb80ff07e6 0x29d40ee8219052e) (w 0x21ec3ee8da714aa 0x20dc75a887115d2 0x16dc2f586ed10e6 0x2fa44e242739396)) (q (w 0x23dc08489c31996 0xdac4ea8d510666 0x170c228864114ee 0xb7411b8fef139e) (w 0x214413989851c32 0x86407f82970f56 0x272c75a81dd0792 0x21cc41b85b70dd6))))) (q (q (q (q (w 0x29d40ed80510412 0x2ba443d87dd1b4e 0x76e2f586ed10e2 0x18ec50e8e9314ed) (w 0x1b4c4e385eb0c7a 0x62c47b838f1336 0x228c332811083bb 0x272c2f586ed03b6)) (q (w 0x4460db86dd1336 0x123408886d3138d 0x27140c588f7036e 0xc6411a86eb0f9e) (w 0x7741c789730e22 0x1b7408381e712e6 0x44628489c5036e 0x1014495893f1009))) (q (q (w 0x4444e489651036 0x14244e284b512e6 0x77606a8a4a83b7 0x3a14546835b1702) (w 0x1e411688050ab2 0x101469e90a91b12 0x76c4e489651036 0x6dc4b9861b0222)) (q (w 0x14244e284b5020e 0x84458c411191ee 0x29dc6ee8ae50ade 0x1bd42fc850b143a) (w 0x8446ee41db871e 0x271c40d89c9169e 0x2714088894f03b6 0x23dc0db81070a12)))) (q (q (q (w 0x2712088c9730d06 0x62e0c581db8a12 0x3f44e2421992e6 0x253c10c82651996) (w 0x271207ec9730d06 0x1f740bc897302f6 0xe3c28486ed10f6 0xec772417b8dba)) (q (w 0x2b425281fb00f6 0xf4c60688051156 0x273c4c888af1516 0x5740e68adb02f6) (w 0x2fac4e287dd02f2 0x266c376850910f6 0xe3c4b987010dba 0x327c415403b9392))) (q (q (w 0x1c4462d84051b3a 0x201408c8a8c82f3 0xec2f38d7d00f2 0x5ee4e48973080a) (w 0x5e40bd881b03b5 0x5ee4b989c90076 0x1fc21386971ff9 0x183c0bc800d0016)) (q (w 0x101418c803b02f6 0x2a2a01dc9c912e6 0x22bc7ca89c50a3a 0x3cb44c886311996) (w 0x17e44e786ed1b82 0x272c01d894f01fa 0x25cc38086dd1336 0x37e201dc9c7071e)))))) (q (q (q (q (q (w 0x3e542ac8b810a3a 0x18c450e89bd115e 0x4444e78c5b0c6e 0x41c28482bb138a) (w 0x271c01d88f7036e 0x23da01dc38f0dba 0x27143a7881b02f2 0x120c44d87cf0f96)) (q (w 0x3674104865714ee 0x1bac4e4803b2202 0xee1c789730dea 0x273c60b85ef14ed) (w 0xaec08840fd8b96 0x1b7447b81b7020e 0x62c1c7803b01fa 0x265a01dc9730076))) (q (q (w 0x27d448489e51132 0x4462bd85a481fb 0x8120bcc6d71e19 0x3b220bdc2110dce) (w 0x5ec57483831dea 0x18340c2417b90e2 0x7960f28eae8317 0x8166018f610b69)) (q (w 0xf14729834d06f1 0xe3c37187dd0f96 0x30c410483328433 0x8b636f86590f9a) (w 0x9da11bc5111499 0x99642686b90ebe 0x211c13b4273871e 0x2d1432c87c7109a)))) (q (q (q (w 0x8448814297871e 0xaee22c83f08553 0x1d72171c36b1735 0x4ea182c3750a56) (w 0x127c46541898312 0x12ac7fc431b802e 0xdac0aa431b8636 0xd2e0e785ac863f)) (q (w 0x382a1a6c01d112d 0xd3442743578e7a 0x126c4468b6a869b 0x347a1bcc6f50ec6) (w 0xa6c2d5434d869a 0xf46362895e8777 0x7444768fd31d51 0x33f44a443d3839a))) (q (q (w 0x1c7410488ed0706 0x1c4432c862b1eca 0x14470c440992a2 0xd761ae8fb880a3) (w 0x254a20bcd3312a5 0x141c1e8442b8a0a 0x22a21e8c34d129e 0x141c4af4449869a)) (q (w 0x1126224895e88b3 0x612234c3931d65 0x2ce2237c08f01e6 0x15bc218427d84fa) (w 0x1fb46d544798ace 0x343c38c87a10d6a 0xa8413b447b8dbe 0x295a150c6df199a))))) (q (q (q (q (w 0x257445282df038e 0x2eea240cf8b1bf2 0x12364a8848b869a 0x1365a1804d14a1) (w 0x1114336854b1cad 0x185c3a180e906d6 0x141c4af806119ca 0x12d41a6894f07a2)) (q (w 0x34344b08d3312a6 0x3e2c22c449992c6 0x1264476857d039a 0x34cc4a9834d129e) (w 0x126e68c8a408933 0x16ac2a5853d1db6 0x12d424c857b0e7a 0x12664878d3312a6))) (q (q (w 0x1bac18481730071 0x34646698f090c3e 0xd34487854b0a7a 0x12762bd849907a2) (w 0x16ac27ac73b08b1 0x15ec1a6894f093a 0x321c27a86a4893b 0x253c2bd849d0536)) (q (w 0x253c2158499069a 0x18422c442b869a 0x17a4409449d92ae 0x25741e88955183e) (w 0x253c5ca891689eb 0xf444aa8631069a 0x258c37a849912ba 0x156424045118856)))) (q (q (q (w 0x257c0308957142a 0x1f7452a83d30a0e 0x253c288888d1102 0x254c24c895d069a) (w 0x10ac4b189611a66 0x147415e849c8903 0x25544ac89610902 0x13841a6894f07a2)) (q (w 0x10ac4b1849912ba 0x156452a84088903 0xa6c1e985ab0fa6 0x1cfc5bd89570b32) (w 0x258c4ae84e100c2 0x153424c84f50856 0x116469989530902 0xf4e246834d129e))) (q (q (w 0x1cec0b986550775 0x258a204c2270612 0x256429882bd040e 0xd344a783d112aa) (w 0x255c24583d31192 0x2582103c95d00c2 0x81e20b82070d86 0xf4c1a680e3129d)) (q (w 0x1afc35b843681c7 0x105e5d3880b09b2 0x81c683834112a5 0x16ec0278a608683) (w 0x1bd471b83111f3a 0xd044b186df0b2a 0x224c1ed8a5300ce 0x105c3ea87751086))))))))) (q (q (q (q (q (q (q (q (w 0x33943a185311742 0x254c0718961167a 0x81c68386170d86 0x256403089570b6e) (w 0x253c1e889551296 0x11241e988c9069a 0x1cdc22b83ba81c7 0x14ec16642078af6)) (q (w 0xd062a48ace859b 0x24721a6c00d2069 0x1d643f443bb8ae6 0x1ec03a89b887a3) (w 0xb2c16e80bf01c6 0x295413b8b8880eb 0x38a13bc65915d2 0x176c27943d39cee))) (q (q (w 0x10de2bd8df88857 0x29a2224c6f716e1 0x35844c2445985f2 0x2b5429388e48903) (w 0x123613b87968917 0x105a24cc87d0529 0x28c0c640eb81d6 0x1e2444d418d8ade)) (q (w 0x127665a871a882f 0x1b0c4f186d112e5 0x14467fe842289eb 0x2802131c26301c5) (w 0x14ac38645278da2 0x97c071456b86ea 0x1cac564845c84bf 0x168633787c48b33)))) (q (q (q (w 0x16962c685871cb1 0xf2c1c482d50f55 0x16a67f38ec3078a 0x6b40d480a71e91) (w 0x16f623e8ad28b77 0x275a226c44d1865 0x6dc0e488f90c42 0x2ccc03089da8b87)) (q (w 0x2a5a2e9c3190dce 0xce4763832f043e 0x9a405382308c1b 0xeb42c788c7035a) (w 0x29625880a48c43 0xdfc04a909d0315 0x2ac02e418b84da 0x160c1d681ad12b6))) (q (q (w 0xc640ca88c51442 0x6fc0db8711035e 0x91c0338c2280bb 0x241443d82dd0f3e) (w 0x656397873d0dda 0x15d42bf80a50a69 0x241c2f986d9032a 0xeac16082c3145e)) (q (w 0x38c10482311ba6 0x23da052ca1911fe 0x14d427c854b007e 0x15ec2ba857f0b86) (w 0x2541d581af0e4e 0x19440db88eb15b2 0x6143b28bb2832b 0x13e452f88f8835b))))) (q (q (q (q (w 0x152c2a3853511ee 0x2540ca81ad0a7a 0xcec56c890706fe 0x6bc0528333066e) (w 0x17450c88eb0ca2 0x1dc1dc40a5836e 0x5c0be84a50152 0x4c29e854b0a2e)) (q (w 0x23e2054c09506fe 0x1cec48384f91a52 0x3e140ad87650d4a 0x2a401f818111ee) (w 0xe941d5837f012a 0x4c50c88eb15b2 0x23e42bd8b8e8153 0x241c36a88f709f2))) (q (q (w 0x2940548337145e 0x6dc0d78a190ca2 0x3bc47a40a580ba 0x310456082231462) (w 0x256c5428fa30666 0x6dc02e80a50672 0x29657689f280bb 0x3544517895b0c42)) (q (w 0x24a445988fb075a 0x71c0d7805d11ae 0x1760df81b70392 0x8c4055807d017d) (w 0x3c2c047811d1ba6 0xcbc19d80a48153 0x2a609083ad0152 0x2a419c860d1465)))) (q (q (q (w 0x22cc47d8f0b075a 0x1cf45f240a991ae 0xce43068a33104e 0xcec61340bf875a) (w 0x9bc1f78afd09f2 0x12ec70b90550a8e 0x20c439e8357103e 0x2fc1d6886b104e)) (q (w 0x75c547801082b7 0x6b62c1873d06ae 0x151c369861f1e11 0x12142448099030a) (w 0x3ce43988b73152e 0x160c0d680f3001e 0x13e445741d7835e 0x1f4137c8b1117e))) (q (q (w 0xa6c85683e70086 0x391c04d81850626 0x2fc19d81d70022 0x56c0d68a1b01e6) (w 0x160c090811d022e 0x6dc0df805d0152 0xeb40d781c70392 0x56c1f78b9682b7)) (q (w 0xeb408e8117017e 0x6fc02e80a90b06 0x6bc0e381c9036e 0x13e46728906817f) (w 0x56e47c86d511ee 0x12420d6c6d511ed 0xba057c0af0cf2 0x1cc402f82c905e6)))))) (q (q (q (q (q (w 0xd5c0578a9702fa 0x10dc29e8e4719aa 0x3cc047818b15b2 0x15ec08d812311ea) (w 0x2fc32888eb02b6 0x6dc0df805d0152 0x17e0d781c70392 0x346a054c4fb11a5)) (q (w 0x17c46281210daa 0x1760db81bf00ba 0x17e1598657172d 0x1b6c1e9887910be) (w 0x236447288d511c2 0x217436981bf11c6 0x38c03089cd0b06 0x2be02e83ad170e))) (q (q (w 0x271a02fc05f01c5 0x21e442f805f0bae 0x1b4c27c86db07a6 0x17e1d68583170e) (w 0xe205acef30169 0x2ecc5c386d300be 0xeb47fd858310ba 0x151c779803e8073)) (q (w 0x22f427c808f139e 0x180c2c180611446 0xe62c1885d0072 0x2f0446085470169) (w 0x2ecc01c86030b06 0x160c42e83ad1ff6 0x1f40cb4039939a 0x71c01c88b10356)))) (q (q (q (w 0x180c41380af1766 0x3fec090811710ba 0x1740d78583075a 0x241c28088f88073) (w 0xe402e8061036e 0x17e0df8938807f 0x11bc72386750e61 0x2bc33b8a96815f)) (q (w 0x1944079818b15b2 0x17c0db88eb11ea 0xfc2bd811b0246 0xe602e81af0072) (w 0xfe0e481b711f5 0x72405240af8242 0x17401c80af00c2 0x2960e48ff08073))) (q (q (w 0x238c05ac50111a9 0x30d40df805d00c2 0x391a05fc039014a 0x209c04c81850f2a) (w 0x2ddc54b8bb30292 0x160c0f0885d0352 0xeb47fd8f511aa2 0x13e480588f88133)) (q (w 0x184483854711ee 0x11bc0a788f482b7 0x5fc0c2809504f2 0x8a45d98a9702b6) (w 0x23e20adc8eb0456 0x3427c83f102de 0x152c2a3851711ee 0x241c475817d030a))))) (q (q (q (q (w 0x23e20b7c6d300c2 0x25bc47b84f91532 0x2a5c04a816f1766 0xe941d58ad9032a) (w 0x23ac328815b066e 0xe404c8061120e 0x56e02e81b7035e 0x23e427c87bf11ed)) (q (w 0x241c0ad873d19ee 0x26403081b70ca2 0x2fc0d7805d0072 0x7fc23088ee8133) (w 0x297443380f308de 0x22cc2c880951cb2 0x2dcc54b81c70392 0x3d446a8866903c2))) (q (q (w 0x26401f83ad1ff6 0x17401c81af017e 0x6dc28381ac8073 0x305427c88aa80bb) (w 0x13e44184099823a 0x65c0be40bf9156 0x3f52047c08f1586 0x1b544b9405780ae)) (q (w 0x28c45f384f282b7 0x2b6c7d183311df6 0x1740ad81210afa 0x56e0e488b280bb) (w 0x7240b7c5071389 0x27ca02ec05d0daa 0x1740e4817d99ca 0x2ac25b802e8317)))) (q (q (q (w 0x3c445558826805f 0x45c08e82b7005e 0x23a017c3a9065e 0x10ec816408f81e6) (w 0x2a5c0478441086a 0x45c08e81210daa 0x180c555893c811f 0x241a017c02f011e)) (q (w 0xbc672808f836e 0xbe02e81af0316 0x45e0e38ce5117d 0x45a017c05d005e) (w 0x25c7ea411780ba 0x3bec612897b1e4a 0x12ec49e80a70ac2 0x28c45be89b8832b))) (q (q (w 0x65419881979df6 0x24f40cb4195927a 0x2ac453941978662 0x280403a80e30bda) (w 0x3bec36980951956 0x1b7c32c83310706 0x4c61080a7141a 0x28ac0ca8a23032e)) (q (w 0x6dc6728907127a 0x1740c5802f022e 0x238a009c039035e 0x176672802f837e) (w 0x17c0df88990169 0x4c02e8013014a 0x17644c80a48027 0x17e31d85bf18a9))))))) (q (q (q (q (q (q (w 0xbc0df805d0169 0x11ba02ec0130676 0x1d62dd8c2506fe 0x2a5c23780571371) (w 0x1d479280971b3e 0x12ec19b8fad1e3e 0x67478f818080af 0x25417685611a26)) (q (w 0x12ec1d48efb152e 0x11bc788805680eb 0x25c792405780ea 0x2a5c42c80ab1ac6) (w 0x42ec30240ab8976 0x3c947d680ad1e22 0x2d625d854b1e3e 0x45e0a480ef02fd))) (q (q (w 0x1d405580b500ae 0x29c0d24057917e 0x5fc4b780bf0132 0x1d608b846f02ba) (w 0x25bc05f816d03b1 0x3eb400b409982ba 0x1b5440240a7823a 0x25c053883109f2)) (q (w 0x52c1738099030a 0x11bc25d8075029a 0x2640c04075822e 0x3bec04a82ed030a) (w 0x12ec237811700ea 0x1d42a3897280eb 0x1740e38057062a 0x22640d780130676)))) (q (q (q (w 0x1d428088b080eb 0x4c19d81af00ae 0x15e44c81c700ba 0x226402b8f051279) (w 0x126202bc0130676 0x6bc7148c0d1f22 0x15c01c874500ba 0x1d6009833b0d9e)) (q (w 0x9bc14a896f055d 0x30342d7857d0aee 0x26636988b4812b 0x1d1402e81af0129) (w 0x1d401c80570d9e 0x176009833b038e 0x30b426286310131 0x21e442f805d0b02))) (q (q (w 0x23042fd86d70dda 0x1d445f88bd1186 0xe436780570e8a 0x4c19c80e30676) (w 0x1b340b74039838e 0x27ca02ec9f500af 0x4c19d80390a0e 0x1b544e240758392)) (q (w 0x72401c8075012b 0x1d636689f48073 0x34642d28c471cb1 0x2662a089290aa2) (w 0x4c19d8507011d 0xe40db81ad0072 0x259c00e89f68027 0x1d041a040398a12))))) (q (q (q (q (w 0x16142c58294814f 0x2d628488668157 0x2fe00e85071009 0x20c208bc50910ce) (w 0x15ec117411d8a02 0x1b0c30b8af70b56 0x118405f893d0e86 0x29bc13883f10866)) (q (w 0x12d400e83d709c2 0x141c4dc4149904e 0x5240a6c6c50297 0x36fa0a4c01d100a) (w 0x1b1c49e416d8e7a 0xf5c0a488310a02 0x13e4362893c82ff 0x524418817f100a))) (q (q (w 0x2f4213418187ae 0x1ab420885b505e2 0x10cc230846300ca 0x6041f884b50c2e) (w 0x13e449e80610e86 0x524418817f100a 0xf5c138826b104e 0x194282886680cb)) (q (w 0x19405a40bd900a 0x24f436380bc80cb 0x418a032c3d700ca 0x38a05ac8670d8e) (w 0x1b0c0a540bd8c36 0x52612688051032 0x67a0bfc6e90ba5 0x12d414d405b80b6)))) (q (q (q (w 0x61636183588303 0x19520c5c57b0f1d 0x48460a41958e76 0x6762be85a4832f) (w 0x3f420adc1c702b5 0x72c289419f8dc6 0x3d607a828e834b 0x158a0d4d0551651)) (q (w 0x162c66941ab8a96 0x75e36c8c54835b 0x1320ecc73d128d 0x6dc6f2404d8dba) (w 0x7fe00e892283c3 0x1792114c6651bad 0xf3c636422b8dc6 0x9be36b8f94849b))) (q (q (w 0x21d2138c6d712d9 0x3b4385428f8dae 0xa6e15382a081db 0x10fa150c6610cbd) (w 0xdac7c342a786d6 0xb0636b8f2c856f 0x286a173c6af1655 0x1bd471b42f18b12)) (q (w 0xc4e3718c7e85e7 0xaaa113c6eb044d 0x17a411642ab8dbe 0x3ae1ba80ea845b) (w 0x319a18ac65921a1 0x1c0c69d433b8dae 0xd6630c80e28683 0x38a174c2e901c5)))))) (q (q (q (q (q (w 0x7e407142eb85d6 0x7de0fb80e283f3 0x38a1bfc61d01c5 0x185407143a58c26) (w 0xf3e30480e28773 0x38a1e9c60f01c5 0xbbc071433d867a 0x95612a80e285df)) (q (w 0x38a172c2e501c5 0x204071424b8496 0x1ee03d80e28103 0x38a03cc07901c5) (w 0xce407141fb83f6 0x94e12980e28673 0x38a10fc21f01c5 0x89407142218442))) (q (q (w 0x7f60fe80e2844b 0x38a03fc07f01c5 0x88c071425184a2 0xcfe19f80e28447) (w 0x38a12cc25901c5 0x974071426184c2 0x8c611a823081c7 0x187a101c2350405)) (q (w 0x8d4041425d846a 0xd1e11a83468107 0x24a11ac23515f1 0x188c05d40938dbe) (w 0xf5e0c084208177 0x32ca1f7c2250bc1 0x10d421d844107ae 0x1941ec8827017a)))) (q (q (q (w 0x21cc1b58d3a886b 0x165441244378dda 0x141443387431df2 0x52c41381490c2e) (w 0x7ac15c88551d46 0x1ffa21dc0e90292 0x52a21dc43b029a 0x52e21d886100c2)) (q (w 0x19ac7cd83d90bb9 0x2aaa21dc825104e 0x2d4c4338855067a 0x10fe41381490a0a) (w 0x2094135894d02d9 0x9542ca83d91baa 0x2aac25a8a530842 0x1414433843f0e86))) (q (q (w 0x53428389b906b2 0x1c0403288270296 0x7440240658292 0xf64667414b80ca) (w 0x2a7482e88f510aa 0x5260a48b1f2186 0x2d20a6c6c71371 0x19603288050296)) (q (w 0x2d641383cf0875 0x19441885010299 0x52e0328831164e 0x40020a6c9b919ca) (w 0x2fc0a64255999a 0x45e08b814c817f 0x45c08e426b97aa 0x14044f24117829a))))) (q (q (q (q (w 0xf6625a8d3c823b 0x244174807b0191 0x28c479c8b7280f7 0x238c7898bfe8877) (w 0xbac1728278887f 0x110624a901684f3 0x3c52230cb171fe5 0x4ea237c1fd07da)) (q (w 0xdac2474489809e 0x15e41dd44919452 0xe3c37183208777 0x164c0d78dda892b) (w 0x38fc2ac84ef01fe 0x1d0c3718ce5030a 0x270c2be88f6830b 0x32402980c48933))) (q (q (w 0x316078811680a7 0xe621a0c6310681 0x2854653839d1202 0x21cc52486591606) (w 0x1b5c376887114aa 0x156427743998dea 0x129654689eb17a2 0xb041378afb11ad)) (q (w 0x34e44f486ed0c62 0x262432b892d1b3a 0x334c2ac8a371b36 0x27b44d186d70d06) (w 0x27ac2f783988963 0x129436689f50962 0xe6626389a309c2 0xe661cc8c2913ad)))) (q (q (q (w 0x121431f8d87022d 0x10146ce86011056 0x5be1cc816e894b 0x141c75e8e9b1cd1) (w 0x108c03381e5048a 0x41e476e83db08a2 0x1e7c3b188370dfe 0x27b44d1887b10e6)) (q (w 0x27a40f58a9f13d6 0x361c54f80bd0dda 0x48c08b801f12ca 0xf420f2c6d717c2) (w 0x137a1ccc5f91a0a 0xc32062cd2d018a 0x1d21e8c0db05fa 0x67447d44b186d6))) (q (q (w 0x18c413789f68977 0x42544f48d391936 0x1a0c6f886d10a3a 0x334c0b784ba84df) (w 0x196443889eb14aa 0x1b5c37a868d0dda 0x268c2198c9b13ee 0xf4c48d416f93da)) (q (w 0x196443989eb0682 0x1c4436b868d0dda 0x1a0c31889ed1346 0x1a2c3f080248683) (w 0x6d44f587550276 0x1a4c45983d305a6 0x1dec15a883710be 0x21cc43c8493095a)))))))) (q (q (q (q (q (w 0xd8c2118acb10f6 0x207402a86ed06e6 0x23ec06c842f0dba 0x111c1f18b151312) (w 0xa5407f892d0b1e 0x27dc6da84f109da 0x18c40b78c1b0682 0x1a0c4f689291346)) (q (w 0x271428089d704de 0x27a20b7c5090a0e 0x27140b781b58da2 0x34e20b7c5090a0e) (w 0x1a0c0b7826f8da2 0x5be2848507138a 0x219c28a80d109bd 0x127c03c807f1cb2))) (q (q (w 0xad621084250956 0x27dc64d8db51cb1 0x262447d839b05a7 0xfac1f19039033a) (w 0x334c2028559056a 0x179c2fc8a9f151a 0x27a428089d71252 0x142428389c50da2)) (q (w 0x23ec5e682d28683 0xf8c81c819d1312 0x1014546892907d6 0x137a169ccd30ab2) (w 0x20c72c80310a2a 0x12ac24f84b900aa 0xb4c2108425056a 0x181c5468cd3080a)))) (q (q (q (w 0x109469d80bc85a7 0x235c018887306ea 0x37c426f89f50dda 0x1b444f485150d9a) (w 0x356484f40318daa 0x3840de81eb01fe 0x1fc45989f50836 0x1b346c388d700ce)) (q (w 0x3ff407a85111b26 0x1b5436889e91cb2 0x3d401884ec81eb 0x141c4e2850113ae) (w 0xc628489eb0db2 0x262447d810706a5 0x384a07acd2d1986 0x3c446b83751786))) (q (q (w 0x136c36a80f510ce 0x27d416989eb0db2 0x1b444f4850113ae 0x6f62848507138a) (w 0xbec0f782ad0c59 0x427c2e88a751dc6 0x1d8c574813b14ce 0x1bb443d88710ef6)) (q (w 0x12ac0d8842900ce 0x229c2c78d1911f6 0x137c06c89ed1252 0xb4c4f585b70db2) (w 0x1b5436689f50682 0x1b444f4850113ae 0x142446b8507138a 0x2ba458e42ad87e6))))) (q (q (q (q (w 0x1bb41c18871066e 0xfcc15689f7143a 0x344732893f0ab2 0x1b6426f8867018a) (w 0xd0416989eb0b6e 0x275c36a86cd13ea 0x271436889e90a02 0x31628489890a0e)) (q (w 0x299c53a82fb17d9 0xfcc3b18ae90a1a 0x27ac43d88711ffa 0x18ec31e8429084a) (w 0x9c403f82d30dda 0x268c36a80c50682 0x34b405e86d113d2 0x275c28389c51312))) (q (q (w 0x34636b85010a12 0x147436a83410079 0x142428389c501a2 0x137481e40d18dae) (w 0x219c2788d190a32 0xfac1f1903909de 0x27da156cd2d1252 0xab436689f501a2)) (q (w 0x271428089d71312 0x55a068c5090a0e 0x195c28d804704da 0xfcc7fe8a750b0a) (w 0x3403f80310852 0x21c428e8ae9018a 0x27ac36c86ed007a 0x197436a834105a6)))) (q (q (q (w 0x27a449489891a5a 0x326c0ae80bd0da2 0x14044eb8507138a 0x2a7c3f240c58a12) (w 0x141c4e284050daa 0x55e284850113ae 0x55c27882b509d9 0x1b4428089d7018a)) (q (w 0x142405e8507138a 0xdd41a0881c818b 0x31406886d501c2 0x3162848507138a) (w 0x396458a854f085d 0x326c49490371526 0x9b684a8df082af 0x39644f880bd1595))) (q (q (w 0x2afc03c8db502de 0x326c136892910ce 0x14244e2850113ae 0x6f44f842b58a0e) (w 0x2afc4f485f902de 0x2c5456b86d1056a 0x326c36a826d1252 0x141c4e2850113ae)) (w 0x1bd8e02 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,314474552710761668426156384304),(4,1823994134176776196),(8,119860593524869),(9,12281348129),(11,119860593524871),(13,119860593524883),(14,15101255893),(16,628943061603883831368224251945),(18,1459212463857246217),(21,735367516901874501899172282409),(23,136349911810081),(24,4888630234605570695895830561235048),(27,309521584181288437595578474516),(28,139652406165625),(29,7821991513133123534903),(30,37783396506504936229871645),(31,15033679905),(35,9408911456361258516642),(36,10846928735012546469897),(38,11437526295343385714695),(39,108203214755541699262603271),(40,262464748901864310168371920935),(41,7674638256168252833927),(43,139103254290528),(45,113262516691087),(46,123153624801376),(47,940872213290302520503185481805),(48,2040039),(50,968354193227153461),(58,123159597514848),(60,9195020328),(61,7674624745369370665000),(63,9195003944),(64,9731907624),(65,648593671881523241),(69,262466260059102798556430442500),(70,4612194984562465603601),(71,136350046027809),(73,63473212974265539158703144723340951583),(74,123151745450036),(76,5132038958401840740913390285889632),(78,72845898136035275568423069),(79,130302598054029),(80,515044717463179285298995593348),(82,15033663521),(83,1139543211977056444),(84,116558702239772),(85,1148549861341847756),(87,1008924526313136161),(89,9150148078140572213277),(90,8523053361275547402280),(92,170161622633079184447766938495600271147028),(93,34894767858756870447681648983888226573354873077804),(94,16175145000),(95,1013428123457339524),(96,20771479608898945047860731481235456032),(98,72846045655900684217024541),(102,4686036006804967055413),(104,76775681885045321206399005),(105,9408956492909435781240),(110,72543851180072261376835636),(111,175930383761439),(113,8560081975006121230376),(117,4612100396326914007069),(118,31435797993682744155455493),(119,86321663205428),(121,86321663090740),(122,554662122343739475667926294569),(123,1157548813722067094),(124,72846230253995294234689669),(125,116558702747701),(126,9297717512285737893918),(128,1787965338030366724),(130,1751958533391613983),(136,9445881507353758130336),(137,1491011),(139,9798992004),(142,138552827412601),(143,314474552821509701708244508725),(146,9335065932723656384674),(147,572025877991694367),(148,4612122901679660310548),(149,292187098531873319065309487142),(150,1441185969645740053),(156,126455716831369),(161,562193327975765808330108961174509393772562),(164,532358347629451408901635801120),(165,80273342496821),(166,80273342496888),(168,631415919036265032420110344324),(169,130870573684141169553350697),(170,309519165370220336678976094228),(171,77077286110168660311253088),(172,9408920465211793768568),(173,15033565217),(175,708130115659372115451963482134),(176,6752283041383941660822),(179,1153060607929073883),(180,262470492037476332791379714052),(181,1387137825643929620),(182,9408924968811891450064),(183,67707151516206291860987957),(184,176475307556895),(187,574474001627558519667703431304),(188,115457101795697490987040815),(189,7647102322954005687761189808300073),(190,123153356161076),(191,14362271799),(192,15101280465),(194,945861454538645612339241869352),(196,84627131806909561951125512),(197,1148541615004549206),(198,708140088780875086135868735505),(201,29232541873130956378290099805755974053187679494173),(202,1148554810285105371),(203,824246153117728854),(204,1013428127484444822),(205,126035018231857714196570165),(206,1004420928095117408),(207,11437553313092724973609),(208,4686017987455299608605),(210,923325345322639495),(211,6287839163020111044943508718927876),(212,8302030241950000717958),(213,1013431975707648145),(214,140203236450511),(217,136903425556564),(218,123159597318240),(222,77077286065101875429974112),(225,4685743240939995136020),(226,1153061707037728927),(234,1013406683718885509),(235,544994935452770372),(236,77077913344504263832076450),(237,123159530381396),(238,61964717119177838510112915),(239,108312969494662),(240,175925551824927),(242,2687550171164317099519067122921414531677421621),(243,4612217475622701891606),(246,21104030009141631691574042389962506284),(249,10773132750418941878276),(250,10773348923201055662084),(251,95118829191208),(252,95118829854760),(253,90718635196456),(254,125905155432488),(255,76473450466227646342152368),(256,8560320682279919001733),(257,774709854475821097),(258,5192923331156999191128259740041336),(259,9408979020254092689623),(261,1153061707440644256),(268,71947041444919403689405532169012740118),(269,262474118076930293647676858374),(270,262474118076966323544475885574),(271,100617059360808),(272,127005338427432),(273,100616522227752),(274,127005875298344),(275,9408961005855784575124),(276,38387896246749454301323311),(277,1616862092596797462),(278,455617248347862558440222941285),(279,1144045712428351662),(280,1035923583015108649),(281,1035927981531652230),(282,101717039816745),(283,38388006967746293205024828),(284,284383377066461887832234627631502689495619736590188585),(288,15101255887),(289,4649875533854591027643909413584288548213080108),(293,101716705206312),(294,32039855012066195602448388),(295,124826276857169123924820030),(296,101716033871912),(297,128105521143848),(298,519972560624373217060127809748227319988240),(299,14429773959),(300,6789194543930004275240),(301,21104030014092485154350856367713730626),(302,9150666052579048063017),(303,8560118003803140194344),(304,8560118009300832550952),(305,8560118009300698333224),(306,38387453524891682654838822),(307,311992928758686608703401328670),(309,80273342496853),(310,117111814070405),(311,8855446078803225157728),(312,38388007003777839204311069),(313,4685968447862754172966),(314,77380403053824951515848824),(315,124826276857169123924754470),(316,1085469776657268776),(318,11363464595622852960301),(321,38388006918205597523828789),(322,762659319474213650280250245124),(325,111225344864159680141066285),(326,1207024624592855044),(327,4686036011203349512252),(328,4686036006801745813524),(329,9445746396066267529375),(330,131956026753228),(331,38387564205356124442370086),(332,1144046262788341966),(333,115465624213968196416708655),(334,138554371768461),(335,136353737048184),(336,314474553079813667132507963450),(338,34156213174254881670201392),(339,1878069771338424340),(340,38387896273771601955577897),(341,8620910540316525224013882622099503),(342,8265109736052974084192),(343,123709353992340),(344,1148550411231920343),(345,13577366650333441073193),(347,38388006967723750129573908),(348,31133566480215799031472148),(349,42207877501359258892982503228466118788),(350,314474553079791145836574638166),(352,7646782895130054720405976321114141),(354,11363577188362450542621),(355,1080981019094589574),(356,131402243891334),(358,1139534415615606897),(361,4888632710485981375564668073738336),(363,175925887344657),(369,37783285573811974187565088),(370,132503030849576),(371,886442145340542829720847048774),(372,97318390079528),(373,132503030833192),(375,132503030603816),(376,631421964071209484638166966429),(377,115464222261430140369600559),(378,279808000370424893023302664236),(379,114859316629765052390809620),(385,14646976032994075500562),(386,15385147560757058314260),(388,9408961005855582716061),(391,309519165776233357734404456468),(393,14094708658023879335967),(394,314470925970277396721535623199),(395,846777896022474804),(397,1085495068176449671),(398,1396149973036613654),(399,37783101241478125596180500),(402,2810177),(403,139652204838999),(412,101717106917416),(413,4888575750733817389420529544822816),(414,136901614297128),(415,136901613223976),(416,8892339518572132638773),(417,136351858475061),(418,1842040974185308206),(419,136351857418281),(421,8302034753246813479057),(422,100066162565253),(424,8560329701575210754183),(425,3800484172986658922518),(426,3800484176835083935785),(427,1148550411231813822),(428,136905372803112),(430,169328750534676),(434,2576128492272046993798201084141572),(440,51177427936563469212387985891740778502),(443,85771907293237),(444,51344007512731205387563696612996251701),(445,103916399468596),(447,16712015912),(448,1139514621251829917),(453,37783433354932895636430868),(459,4685968444562810036279),(460,402914429056558754460768382609948410003462),(463,38219929624770478342240585055975317536),(464,13909408043656387338281),(466,132506789388328),(467,1148522919883980959),(471,4612194981816908029997),(472,105015575683230),(473,2150173131189928875083254047719454),(474,138555177050236),(476,15638241320),(477,9150598493086072537208),(478,51177853966212741009640274432440303622),(483,2150190459327278751542655389589525),(486,1711436585126035509),(487,132506789404712),(488,169328347742227),(489,15638257704),(490,93393873465262491872837670),(491,1044958823239434436),(492,8892375605650248097928),(496,1459212463857246212),(503,1044962120432017448),(504,1026937276964839556),(506,136353804124257),(510,1468220762757849094),(513,118210788663431),(516,631424684523279050670261641336),(517,4686036004052832485408),(518,10330316304961767612424),(519,127008022642823),(520,1035945575865442438),(521,74961518342852483327508600),(523,3137823),(525,128107534270601),(526,20771378191899166632398626289141383188),(527,990909030036832393),(533,557140121105158514752231809174),(535,66498779315106999467942022),(536,15053020595190753755202),(538,5977402679103629238312),(539,527400240132078502043860770857),(540,1157565306396729494),(541,631411988735840486944805003316),(543,47192624274219782528588158063958294559),(544,106389641527147772424486943),(545,11363649245956354228265),(546,42540448221151261597998151962686292172),(548,1711436583985127484),(550,172883881487317051625025712916627483803678),(555,140204712927451),(556,169328482099229),(558,9445818464106941358256),(559,1013431975707672717),(560,8194373286362901424020454916751380),(564,1720444884227964975),(565,126035202730826948493983789),(567,623994323909329192188529123368),(568,2576175538829538377218829278953548),(569,13577312602189103489072),(570,1148550411634614462),(572,123315119551120690450546719),(573,4259929638372505564529667108835480893705797676),(575,4169459613248996679725),(576,9298113876332685008950),(577,1720444884832075831),(579,37783101291044113199169589),(580,59488632178249292923294445953819410439),(581,1135023664799686749),(582,89767428088344877858275366),(583,628948499187500897586163130388),(584,628949711433905596564830068756),(586,1396185707164614678),(587,131955758366832),(588,8302039252440206442526),(589,9408821380522031284386),(590,2576168112700127722386565512773654),(592,7637744768021773295752),(593,38388006841621861051400221),(594,9372026980363983839378),(600,1008923420962299957),(601,72845344589573134576918664),(606,1153045213423575185),(607,93997782959210404992401449),(609,11363649242107861958661),(612,4686036006804967096351),(614,9335137996365679403184),(619,1032479775865302696978226315317),(626,10330604571072852557832),(627,1711436585126027349),(634,139103590596694),(635,76472860080309007312625748),(638,9445746390018416697501),(641,123159665344633),(645,4612235513110284541984),(648,8892312537111576248453),(659,136353737015396),(667,2515281263158786803703400460992540),(672,1139531116677685405),(681,1135030266232471708),(683,1153045214095073440),(688,72845455256526777952116878),(693,14020088505352818434077),(713,38388006990237899841339414),(714,765124324423195948499975774261),(716,792359005804023688162142953504),(717,38388006967746293205286972),(718,9408852904619977990301),(720,1085494518219137190),(723,4686036011203080978492),(724,123624471543818437576171552),(734,33854018585813373099032620),(735,1711436586065436741),(738,175925014814737),(739,107598567396306944564469796),(746,108203546823956623799140390),(747,123709353599109),(748,37783396461468940560269372),(749,557140121105158535093331165341),(767,77078319244940828349309135),(773,8412728730129971986462),(795,4464621029773900242961),(800,13429788193594314162220),(801,1139543212245418148),(806,963856087936049173),(808,10604380193),(813,140202162249878),(814,140202162446495),(819,21104030033901339282340340698035241020),(822,4685896366076104794132),(830,628946084066479752377378791590),(832,1144045712428294318),(837,13134644792563942072388),(838,2576175541247758991868556340953154),(842,4685936917164583174191),(847,9482774990001538523286),(864,262464748901864311817639362599),(868,9187564039927376830671),(871,2072628),(873,1876020),(874,1744948),(888,981902929958592655),(894,1013430876867125393),(895,10920940922624901677063),(910,1720444884026638398),(911,4685968442362444513312),(912,62871706577752443885592712),(934,1148557009174143191),(935,1396185707164516383),(936,1787965337157812228),(937,136904230830167),(938,1751958533056086060),(939,3318039),(940,1842008532686258180),(942,15385147558008749203476),(944,3514653),(945,3547445),(947,3252489),(948,3318025),(949,3318029),(950,76473450493253093336817872),(952,139104864895060),(955,3449113),(956,3514649),(957,3547417),(959,3318043),(960,34156213174254881670037540),(961,16979525716),(962,3547421),(963,35665599345142918407258143),(964,3547423),(966,3252517),(969,3252519),(973,3449129),(974,3481897),(975,3547433),(976,1769972931565568044),(977,14352044320389790793794),(978,1783483730447679532),(980,1819512527466643500),(981,1842030525603495980),(982,1153045214430224529),(983,14942340130748496445506),(985,123709487833223),(987,139652339761278),(992,2924855),(997,3547447),(999,16644735073),(1000,11843278096073809510408),(1006,3547457),(1007,32038969473756370651242500),(1009,1819524075560099884),(1011,3318085),(1013,3252551),(1015,3318087),(1017,175928370511920),(1018,11437512783995016241190),(1020,14610298737421724516418),(1021,107598235323386772274356229),(1022,8560329705424642687109),(1024,127558852468871),(1027,3416405),(1028,3449173),(1029,3514709),(1030,8892375593002575192173),(1031,93696104915636158239940630),(1035,1013431975707672733),(1037,1085494519159070935),(1038,4464580473187998277652),(1040,2150173131189928875084353894891550),(1043,131951194325124),(1045,9372026984762030350542),(1046,886400735498763035597200941135),(1047,3514721),(1049,123709756268701),(1051,3416421),(1052,3449189),(1053,3481957),(1058,3449191),(1059,3481959),(1065,1153061707440185489),(1071,3481969),(1074,15237560108916392214578),(1075,1008886589873487968),(1078,4686036011199792324630),(1079,38388006967746293205008422),(1087,4464643547772372779040),(1089,8855437072709656502429),(1090,3456780220052196516919280683034774613589639172),(1096,126034354072493372836585513),(1100,123709488029855),(1102,1387177408398270484),(1104,1441321209106374685),(1105,4686017987454964072479),(1107,140202431144086),(1116,35665525535645875243835414),(1117,631425893449107672498221555895),(1123,549710363957796167558068674705),(1127,14899929295),(1128,51177427936563469212387987540404125700),(1140,4685981958111477760031),(1152,7181353014),(1153,114362363994247),(1158,4686036011203080773682),(1160,4686017987455769378847),(1162,4464580473187998097437),(1164,51177427936563469212387987541813526534),(1166,1117012568181407864),(1167,563012082002665504),(1170,1261090910939283464),(1174,1080982120351064196),(1178,108203214755541699262930991),(1179,1116968032187777040),(1181,9150242661430939549736),(1183,118210788761747),(1185,2287666511357753425940),(1203,139652204839033),(1205,116558702518300),(1208,126458199482487),(1209,14363033721),(1210,1153045214363517088),(1211,2576145825548438628967520579952672),(1212,9445818463007228567728),(1214,1139543211977195725),(1215,9445881501853313941663),(1216,100616455241791),(1230,4612068853535994019869),(1234,13134545706772720951337),(1236,77380144857964065217847501),(1238,175925887426591),(1239,959367336615452819),(1240,572010483016966175),(1242,574472188238806583024339402884),(1244,1116972980930379896),(1246,4464643547772507095072),(1248,36574359943347429515198493),(1254,1148557008301383839),(1263,9408979020254428274903),(1271,1148557008301646014),(1278,61147003104702867452716371966354128924),(1284,1441220606745362485),(1289,11843381721201604542526),(1294,4686036011203080994878),(1304,828757449729155124),(1306,14093884498194169839678),(1308,136354877857879),(1309,9445818456959310586071),(1311,1387155418501275701),(1313,3383639),(1314,3383607),(1316,3416445),(1317,7564052382712138514580),(1319,1860056471401062422),(1320,11437512784544503603222),(1321,1085495068646211720),(1322,3383679),(1324,314474553264204533479919493149),(1325,4686035995259021262879),(1327,123709488226454),(1328,1261054626854256648),(1329,38388006967746293205008432),(1330,4868335444996472794894335831359633),(1331,1387177408264028189),(1333,169330361147421),(1334,31434358890913976117501960),(1336,8744711522236567945300),(1337,8322482228),(1338,108203214782563847118823494),(1339,4686036011203483729982),(1340,3121473),(1341,175925887311889),(1343,2548021),(1347,126035128889807458127020068),(1348,1860056473280561207),(1350,15503909014),(1352,122060220391559),(1353,140202162249863),(1355,851275997957562420),(1358,4686035995257209282592),(1359,8486529217774857560160),(1360,2535603293493525574025291447631910),(1361,2629943),(1362,4685720720192743718944),(1363,1445688469291827220),(1364,18740564052032768300023828),(1365,136905372737720),(1366,279807395833728110513388732462),(1367,11363685274753373151252),(1369,1441221707330674705),(1370,9335137994716412084412),(1371,77380587498732843845845076),(1372,139104865665144),(1373,262470492037476332793191841836),(1374,138552693194873),(1375,968383332164452484),(1378,107598567378292548068548676),(1379,139654620700759),(1381,127557107761288),(1382,3416373),(1384,9445872508949925167261),(1387,117111746961555),(1388,1148522920622260386),(1389,968361341596360756),(1390,210560637861920),(1391,8322187316),(1392,3449209),(1393,1035944469373296661),(1395,126458199482470),(1396,3383655),(1399,125358687854692),(1402,8194856082979735404881305390972934),(1403,633901471333153050184327495877),(1407,36572293687334791498874900),(1408,703187724824897537175839735820),(1410,38388006967746290453504048),(1411,8302025743298779676831),(1412,93699942342885268139728949),(1413,1391681012522254396),(1414,37783433282875301464145940),(1415,508962286787174429),(1416,136903559659604),(1418,117111746961556),(1421,3456759802610970293228846919682433648594952196),(1423,4686035995257343541280),(1424,257509664014224383754369138696),(1425,34155880916661281571020838),(1426,31434358922440823179313160),(1431,7221260807318735326679160785797124),(1432,38387896201690914952200230),(1433,136353804632183),(1434,1044958823239434373),(1435,1724948484660625468),(1436,1387141674270367780),(1437,169330495414325),(1439,1441221703438303264),(1440,75264044995183321272811561),(1441,11437512784544503603238),(1442,1396185707164639270),(1444,38386863008365906860605448),(1445,11437512784544772055078),(1446,10920981453922841731110),(1448,125908847075476),(1449,1387177410411552821),(1450,8855464076159572877366),(1451,8855400994427634491478),(1453,1711436586065559597),(1454,2287666510258040471572),(1456,85767611654165),(1457,139654687866980),(1458,4612235516959716245536),(1459,4612235516959112167456),(1460,1711436586065731629),(1463,8117414155484147056661),(1468,1080925488924762133),(1471,4685743240939995267094),(1472,954848891298807869),(1473,1148538865956675741),(1474,1387155418031472676),(1476,14093884496544566927422),(1477,1720444882952634419),(1478,257522056057331805708100116512),(1480,1148548761561579679),(1481,139654687866964),(1482,1711436586065690677),(1484,1157562006184059030),(1487,126035128835757662777286697),(1488,1878069769794920477),(1489,702644564997996597),(1490,175934679556156),(1491,15790975927630359339028),(1492,1121524414547886164),(1493,35667481097686021503836201),(1495,2287666510258040504352),(1496,572025877991751711),(1497,1080950232232017972),(1498,14093884498194169839647),(1499,123159665344598),(1500,116556286443604),(1502,3210012724991399206932),(1503,2287643989510319243286),(1504,138552828133500),(1506,136904230830164),(1507,175930249445405),(1508,136904231796832),(1509,7220817624784670948858919290986505),(1513,1013418780964036744),(1517,1607853794636169276),(1518,127008694264015),(1520,118210789040275),(1521,9150553435095270719608),(1522,1153061707440439455),(1524,77078171670984389509455913),(1526,314470321470415540720478142508),(1527,2393604140929220610521119093817382),(1530,8276134276314787336632057165553712),(1531,131955623329879),(1532,1153045213960839328),(1533,1153060607928934560),(1534,2251609938311388875172779078991902),(1538,114859316620748507757060116),(1540,4259615217133325877717608864581077478777798686),(1543,933445177628180507861923258416),(1544,11363464594522804396052),(1545,13134969046789310423076),(1547,8855473099851636269140),(1550,1148541614467629206),(1557,1387137825644027909),(1559,131403989049519),(1562,140202833797270),(1563,572017631386066966),(1565,38387564200826136200339488),(1567,101167352037439),(1568,9408668240540165488790),(1569,122060220391571),(1570,1711437685778513980),(1572,1085494518889906311),(1573,138555176222816),(1574,14093884498194169970750),(1575,7896165796796355649622),(1576,140754602934335),(1579,77380661294708645384437919),(1580,8855464076159304409142),(1582,1080990369707925609),(1584,9445818456959444811983),(1585,3210003715043230998548),(1586,10920940921525658525704),(1588,2213848007116409045024),(1591,138555176222817),(1593,3991994022093203360272889059534160422334963716),(1594,572025879400980511),(1595,1787965339640979460),(1597,2287662006658413101076),(1598,123709487833235),(1600,1441214007192395808),(1601,136353669718100),(1603,127008694296791),(1606,1396180759832092691),(1607,1117018059497611305),(1608,1153061706769350815),(1609,68917036422390967108542505),(1611,122060220588191),(1613,17114521807),(1614,9150589481488032718968),(1616,14430101663),(1617,7261716721353888740840251425882213),(1620,572023680109248543),(1622,519972560543226244764445460867938014035999),(1624,11437553347727475490847),(1629,13135216812939207835715),(1630,2039932),(1631,14020097521898996146236),(1634,208915598639163),(1635,1711436584052023325),(1636,9150553421901131186296),(1638,14093884496544902029359),(1640,572025879401029680),(1641,15503966423),(1643,8458022326779394266463513256206342),(1646,136905305620592),(1647,1819512527466668073),(1648,307042075775538654741461844009),(1649,1148550411231936732),(1650,2039860),(1653,13134568226422474448964),(1654,421967749342159459622661963987299036446724),(1655,3969881134529877421745685483828732001161388068),(1657,130857454854359),(1658,132507124949207),(1659,140203907670231),(1660,1441221708136013856),(1661,136353804124245),(1662,968378385771577503),(1663,1441220604194979871),(1666,10920940921525859852293),(1669,118207567093831),(1672,1148557009375469775),(1674,9445872500154502996125),(1675,7261573110636117258354211385303138),(1676,981902929958592674),(1680,16711950460),(1682,1148550411634647238),(1685,118210789040263),(1686,14429905031),(1687,77078171670978891816689784),(1688,4686022494353931821085),(1691,11843381719552337100862),(1692,8855464099249048592480),(1694,1044962121573073032),(1695,1085494518219407496),(1697,122408425186410819356295234),(1698,1724943532630138899),(1699,3136216737648075898897),(1700,132506654990502),(1701,77078356133924276428005582),(1702,8228216247351033626654),(1703,3136225748696426758176),(1705,945856316234855744563084771390),(1707,1441220604396478496),(1708,1391629878520086536),(1709,1400637077774827528),(1710,1148536114828992671),(1714,139652204839009),(1715,116560447152182),(1716,138552693194849),(1718,131955623329889),(1719,117662039179350),(1720,127557107327109),(1721,126458065109089),(1722,136903559970902),(1723,136904231059552),(1724,1044962121102794887),(1725,1044948926292172936),(1726,8560316187477793636484),(1728,1711436586065633325),(1731,127557309087877),(1732,8560316187478465282246),(1733,31132127499066211769253919),(1738,11363649242107258052628),(1739,122060220588167),(1740,68916594074382001775902852),(1741,14093884498194169970782),(1742,130857387729111),(1743,72845455265533977341075596),(1744,1153061708514058399),(1745,1013431976244519057),(1748,1396180759362289695),(1749,7261909810680282510471119617310798),(1750,1396172513025081391),(1751,8707854109071897763973),(1752,16711123028),(1754,140202431144134),(1755,1387164214124453908),(1756,170427993604127),(1761,76170739305844499481534505),(1763,1035950524204638342),(1764,14093884491596093440062),(1766,4685927890723740713001),(1767,127556637466705),(1770,9445818463007429894320),(1772,13134590746619634556964),(1773,1153054010859307168),(1775,563012082606710825),(1776,1387141674270367764),(1777,8744801651410431770822),(1780,8302034746649542385821),(1781,8117288054694580748349),(1782,9445881516150320652447),(1783,1153054010859307228),(1784,120960574529669),(1785,1139543211977195740),(1788,1013431976714281105),(1789,17614360195764928077432756408097587204),(1793,8818588628804915822788),(1794,1013430876330262687),(1795,136904633532500),(1796,1153061708514517214),(1798,9445746397716004716700),(1799,1031438677165801605),(1802,136904633532513),(1804,262460819745340580137078677510),(1805,59488916131983744046680402108340305926),(1809,1607818055877165076),(1810,14430101654),(1811,9445881514498435940514),(1813,302093036513242585241462652948),(1814,1441221703773904944),(1815,38387195256940211869229097),(1818,35665599345142918205931542),(1820,1441185968370737169),(1822,9150598491986426708088),(1823,1720444885033271351),(1824,1085494517749563588),(1825,3991994022093203360272890240274414771796033580),(1826,15385147558008279416877),(1827,1013431426018943109),(1829,1396185707164639263),(1830,131957436235919),(1832,9408960997608909955229),(1833,1396185707164639254),(1834,1143976435209003075),(1836,1008926177124515936),(1837,9445872508952140120269),(1838,37783396506504934216425501),(1839,262474421489161483201370275844),(1840,108203214782563847118413862),(1841,1441185969176043549),(1842,122060220588179),(1843,1153061707440644159),(1844,11363649242107862130708),(1845,20771398479259925572409333558976823340),(1846,136351858475049),(1848,14094316844858177626215),(1850,116558701961237),(1851,1693419988264558633),(1852,2211045119104011747347490360803356),(1853,933445177517486532621052477519),(1855,124826203092707527279206455),(1856,1400652473152299037),(1857,1387155418165714973),(1859,136353804877944),(1863,11437445230550092947487),(1867,309519165997544756919495245870),(1868,1148550411634614491),(1870,11363649245956354154516),(1871,208915598770235),(1872,1441220602986995729),(1874,1387137825308483604),(1875,175926021586975),(1876,175930383663135),(1877,7748194942240954539450896461873196),(1878,1148548761293144223),(1883,119688268305299409180672066),(1885,1711436585126035507),(1886,2150190453584401461496005454520324),(1888,1441220607818833937),(1889,1842030525804879918),(1890,30527664611779644701933609),(1895,1819512527802261548),(1902,13134568225872583925796),(1903,549700692145365843807275499662),(1908,1819512527668027438),(1911,13134550211474074664996),(1916,9408961001457536655543),(1917,860288145685758111),(1918,9445881510102470025350),(1919,1085495067304034440),(1924,8560316192426536075462),(1926,115457101795695841719599151),(1928,9150409306713055330424),(1929,1116978477548609557),(1931,1008892084881104917),(1935,9150598491985956544632),(1937,9335137992517052792977),(1938,9150598493085333971064),(1944,108203030288100962167349295),(1947,13577312604388730724400),(1950,1148557008704381135),(1951,132506520756388),(1952,9408956494009484279928),(1953,13577375657532561621039),(1954,631421964071222995437049077910),(1959,2535563671855448907461402672087084),(1961,9445818463007429730480),(1963,126456051982423),(1964,9408961006405338521757),(1966,911158025127196121707256872997),(1967,38387453479833145385943057),(1968,9335169517714511872120),(1969,13577312605488510992431),(1970,14093884491596093440031),(1971,14093884491596093177907),(1973,10921269704093625294884),(1976,38387195256953955764576297),(1977,139104864895076),(1979,1396198906136027189),(1980,38386863039906499495460884),(1982,262463237855265752722788368388),(1983,13577871053491706396720),(1985,122113314206249756928679968),(1989,1121528813467713696),(1991,1117019159478968419),(1998,6247244631740855176926266120110086),(1999,1085495067840979080),(2000,7748766872050815134043690043424806),(2002,122113314269304002955354144),(2003,14093884496544902553647),(2004,2072663),(2008,136901412159542),(2010,1139534415614607388),(2012,1387141674538803220),(2013,1044958821762605192),(2017,11807303344999421444116),(2018,391846156621488159),(2020,136354475212887),(2022,1396180759362314271),(2028,881482220727887451853708238889),(2029,515042602433362833698198765704),(2030,1085495067438268552),(2032,1153045214564884685),(2033,1459226208289464324),(2034,5192928280801425499380663983726754),(2035,1441221702901375008),(2036,15089733899766565249030),(2037,13135149190224514719780),(2038,547232369144430752099806093448),(2042,9445818463007429754929),(2043,108203214755541696914022447),(2044,127557309071495),(2046,132505782591621),(2051,9445881505702477226135),(2053,140203236532439),(2054,968378385838825631),(2056,208915598762037),(2057,67797767473017683897890858555283095584),(2063,8302021238599640678559),(2067,1400666217383387189),(2071,1153060607929049303),(2075,1148538315798208669),(2076,7932987261437885997188),(2078,968374535534575763),(2080,116560447070262),(2082,572010482547023901),(2084,572025878662783007),(2085,76774611676653672555249717),(2086,1441220604396478512),(2087,963857191810539654),(2093,2150170653798176453410861072367660),(2095,77076953830054865602134148),(2096,16979525729),(2100,37783285573811974187515926),(2101,59544208847036598541131836),(2102,1148536114761744543),(2103,175929444237329),(2104,136353669906519),(2108,881482829618542753614930550825),(2114,20771337599841348607198328976205774877),(2115,120410952949910),(2116,4611965270744698748960),(2117,11806479219254102499369),(2119,37783101291044111051563044),(2123,123709756727446),(2127,1387177408263913501),(2130,9187564039927511089359),(2132,1085494518890553540),(2133,1085495068176466053),(2134,8302034749398522790045),(2135,1387137825576951828),(2136,16979525732),(2138,572025875844210717),(2139,1148554809278128287),(2140,9445818460806594298029),(2145,4686035995257209094175),(2147,4686035995255330037789),(2149,172884213875458018691234231915361341915180),(2150,4686036006804967432262),(2153,1445725305682976790),(2154,999917325649174660),(2158,4612194984564613259293),(2160,1148554810285105367),(2161,77077876473537964384174254),(2163,175930249420817),(2169,968375087236694163),(2171,125358553464919),(2175,14020097521898996146268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b46da853f02a1 0x6f403a41519936 0x275c64d81511cb2 0x24a42838501138a) (w 0xad62fc8436837b 0x1a9a06bc14f01ad 0xe344a1414f84f2 0x3cc405c838a8737)) (q (w 0x135c05788431312 0xdac31880c10bd2 0x33942db80e913e2 0x1bcc4f489c50e72) (w 0x27b44d186c50d8e 0x1b0c4fa806113d6 0x34646bd40b986fe 0x29441c182f11cb2))) (q (q (w 0x1ed482f8a451ae2 0x378454981190102 0x6bc09a803f02b6 0xcfc1b580ff1252) (w 0x1b9c1bf86c313ea 0x27ac05c833d1312 0xbc60de89f300c2 0x4ec837821700e5)) (q (w 0x29143bc87d50646 0x1ed43de8acd0ed2 0x7c0748b5308c2 0x55c08c905f138a) (w 0x38d41c688fb1526 0x24a439c89f105e2 0x27d41b580ff13da 0x1844f586e70d86)))) (q (q (q (w 0xcfc19e898905f2 0x55e0de89f30172 0x294447d83831921 0x2d4c3da8a451f9a) (w 0x1b9c0ab86c7138a 0x2e419e833f1312 0x1844f586c313ea 0x2e607f81bd13e6)) (q (w 0xd4c0abc6c513d1 0x23ea178c06113d6 0xc8e1c1838d1d5a 0x27cc07f82f119c9) (w 0x27c2178c0b9037a 0x1bcc4fa86171bbe 0xd4e36289e90d86 0x1cb427585852155))) (q (q (w 0x27d46ef89f10c2e 0x27a41a983290d86 0x2712194c6c519ca 0x2d0221bc0e90da2) (w 0x1ce44fa89f10d8a 0x48c0a683290e66 0x2e417889890236 0x2e6205cc1bd13e6)) (q (w 0xd4c1bf42f18872 0xbc41a9cce50de6 0x3042c7803e85e3 0x1b1c67289c509de) (w 0x1844f589ed1346 0x1b0c4fa86c513d2 0x10e61a9873913e2 0x118647d803f1b15))))) (q (q (q (q (w 0x2fbc32b83230cb6 0x18c421c82dd0422 0xd4c39c89f10bd2 0x27d436289e90b6e) (w 0xbc44c486e70d86 0x312a178c06113d6 0x27a46ef83238d86 0x10e60de89f30d8a)) (q (w 0x18bc2148f6b0d59 0x20ec83c8edd07b6 0xc4425587bb0f3a 0x17b40f580e91cb2) (w 0x27a44e28c9b06d6 0x1ce436286c713ea 0x10e44f886c30c2e 0x2e4453806113d6))) (q (q (w 0x27cc67281bd13e6 0x162c2794439837a 0x229c4948d191cb2 0x1ed45228fcc895b) (w 0x163c5a988fb0977 0x1b9c36384ef138a 0xcfc361898913ea 0x2e41788439067a)) (q (w 0x6f44f9806113d6 0x2e60de89f31792 0x13c20dec6d90569 0x95c11942f1957e) (w 0xf4c202817684af 0xcfe203840282ef 0x8440838d5b1b71 0x27cc1a0826e8807)))) (q (q (q (w 0xab4062426f8d8e 0x27aa062c0b911ae 0x20437681770db2 0x23415388b310e6) (w 0x27c40da89290c62 0x9bc40e8989018a 0x2e446b836901c2 0x1b5403a86c713e6)) (q (w 0x27cc0de89e8818b 0x27d40dec6c70da2 0x9be54686cd13d6 0x1dd45668d950369) (w 0x19c13780ff0276 0x235c36a80e1037e 0x34fc0de89ea836b 0x6f664089f10972))) (q (q (w 0x27d40de8a7b1165 0x365456687d50d9a 0xda40da86d113d2 0x6fc06286d501c2) (w 0x27ca062c0b911ae 0x275c28081b58d8e 0x141c0be40c5818a 0x3020bec0c5138a)) (q (w 0x3ff423640c19bbe 0x219c19488a7095a 0x18bc042813d207a 0x3b740b2816307b6) (w 0x1ef441d8761134a 0x7ac6ca80f50f76 0x6fc03089eb046a 0x3d639c835306d2)))))) (q (q (q (q (q (w 0xbac85c851b1cb1 0x23ec09e897f0b1e 0x29143b08da902c6 0xbe437387b50f7a) (w 0x3d419e89891d06 0x27c439c861706a6 0x154c4f485310182 0x1b0c3628c9b13ea)) (q (w 0x24a44d181bf06d2 0x27ac78b88d713da 0x5f44e280fb00c2 0x141c27d89f313ae) (w 0x2e605c80c5138a 0x17440688ebd14cd 0xc413683f311ae 0x1b5c4f689a3003e))) (q (q (w 0x16dc54f80b913ee 0xc636889e913d6 0x156447d8cad1b35 0x219c08d8e65210e) (w 0x268c21e850d0062 0x1d8c1568d2d0632 0x2ba42db846b10f6 0x292402f887114aa)) (q (w 0x27ac54f86ed10e6 0x1b5c36889e90dea 0x3892018c0b913ee 0x396468c849f03ca) (w 0x17e05c89f71252 0x19640b7840513d5 0x18c4138868d11ae 0x268c36889e91a72)))) (q (q (q (w 0x27c405c89f713da 0xf943088efe818b 0x396468c8fdc81a3 0x342c12740f59252) (w 0x128a0b7ca551b92 0x36444e417d86de 0x79607f8494837b 0xfcc6be80410849)) (q (w 0x98413182090baa 0x2941b78a9c849f 0x9be05c89f711ae 0x2f12068c0d101e9) (w 0x9be46b826f0a62 0x33944f985070129 0x38d40978b5c812b 0x2e44fb838f0dc6))) (q (q (w 0x35da156c09505f2 0x254156832986d6 0x2644f442ad93e6 0x2b3444e8d768133) (w 0x4cc09a8a510f86 0xe3c37189f3055a 0xab604a80b913ee 0x27dc099886d00e9)) (q (w 0x141c4e280950172 0x15c1564353855a 0xdac1a089bc8873 0xd4c21c89f5018a) (w 0xe3c1568507138a 0x25405c89f70dc6 0x2f47cf805e855b 0x27a416982b50062))))) (q (q (q (q (w 0x271406286d10682 0x2e44fb85070dae 0xc61568989012a 0x55a02fc9f5036a) (w 0x27b44d189f10182 0x1844f5809513ea 0x20ec6098428818b 0xc4445987bb0972)) (q (w 0x3a40f585ed1a8e 0x10415d41b5812a 0x1061308263043e 0x292453a844917d9) (w 0x1f4c3ea83f315d2 0x109c1a4863b0c7a 0x1a8413c8b670796 0x1b7c1b586f50596))) (q (q (w 0xc441f983d48577 0x10410481e3084a 0xdac15d826104c6 0x3d3a130c5b70dbe) (w 0x33e416b8c450cc6 0x1f54446824f05e6 0x2b343b18ae914aa 0x98c0f183110f6a)) (q (w 0x268c25c86a11166 0x2e44fb86df13da 0x27a40da85b701d2 0x93e04a836b138a) (w 0x2d9c1e585b9154d 0x93c21480410596 0x6d419e86f304c2 0x1bd449489a313d2)))) (q (q (q (w 0x27ac1b580b913ee 0x185c04a80e900c2 0x262402f89c5018a 0x27d401889f3055a) (w 0x27d401889f30d8a 0x1b0c02b89f28083 0x2b7438c40418082 0x17e0b787d280af)) (q (w 0x8b2018c03100b9 0x1b144f48ddf067a 0x27ac05c89f713ea 0x5ba02ec9f100c2) (w 0x1e643cb8acd077a 0x4ac0f582130492 0x17c416e86590dbe 0x254361805c818b))) (q (q (w 0xab44c48041015e 0xbba109c03113e6 0x3e7c25989c5036a 0x27d407a89e906d6) (w 0x84c361861701a2 0xc44f9806113d6 0x56c05280af210e 0x262402081af007e)) (q (w 0x27ca018c095055a 0x1064eb85010ea6 0x4bc71a40318062 0x25617c838f0386) (w 0x2dfc40e823f0101 0x4cc09a815b15fe 0xc436a84b1012a 0xe3c36389f30dae))))))) (q (q (q (q (q (q (w 0x1d2057c0b913ee 0x27dc36b89e9056a 0xcda03ac6d50172 0x26f41c1833104a2) (w 0x56c08d8a8d153e 0x12c403f808110ce 0x262436a86d100ea 0x27cc36b8031015e)) (q (w 0x1d605c89f70d8e 0x17cc459815b14d9 0xe3c03c80770422 0x1644f58d2b1312) (w 0x27cc03a8055081e 0x19c05c89f70d8e 0xcfc01840558062 0xcc415f823080b3))) (q (q (w 0x55a03ac11b21e6 0x1e5c57485d10b6e 0x1b7c0188067048e 0x2e44fb806113d6) (w 0x27d463a88fa815f 0x3cfc321862f033a 0x17c44f489f10b92 0x27ac05c89f70bda)) (q (w 0x271428389f300c2 0x1bbc35540d180aa 0x34405782dd13e2 0x8c413482c30406) (w 0x18401882090272 0x1544e2850713e6 0x68c2b040af80b2 0x23ec0d780d19df6)))) (q (q (q (w 0x29643368f7911ae 0x24a436189f506d6 0x27dc03089eb0dbe 0x27cc67280e90172) (w 0x156402a89c50a0e 0x31404c40f58706 0x196438f803f014a 0x27c402e829905ba)) (q (w 0x2bc19b838301ea 0xfcc20a841900ea 0x2f8420d8e250ab2 0x219c041811b1cca) (w 0x2e44fb89ed1346 0x27ac02c803100ce 0x27cc67280e900c2 0x17602a89c50a0e))) (q (q (w 0x18bc0f585c913d1 0x27d41b5840b1a8e 0x2e44fb86c30c2e 0xcc28389f319ca) (w 0x22cc16d815b006a 0x1544e2805d00fa 0x1b141cf40338062 0x141c4f9806113ea)) (q (w 0x1b0c4f888b305b6 0x17403e815b0066 0x141c4f9803119ca 0x91a019c055138a) (w 0xd616e85f1091a 0x29243d28eb716b5 0x31dc17f86650cc6 0x2efc55280570faa))))) (q (q (q (q (w 0x7c03e815b167e 0x11840028adb029a 0x1b7c02c89ed1346 0x1b0c4fa826f0dea) (w 0xcc4c4838f0422 0x27dc018806113d6 0x271428389f30172 0x2034626400580aa)) (q (w 0x134c524889b0e0a 0x3a3c20187c30f96 0x185c36f88fb007e 0xe3c108803513e2) (w 0xc4033806113d6 0x27dc37a850713e6 0x1564598403f8172 0x46456d84ef05f2))) (q (q (w 0x1f425c8867007e 0x1416582db1166 0x1b0c4fa86f504de 0xe3c108803513e2) (w 0x2e44fb80331312 0x27ac02c803100ce 0x271428389f300c2 0xe0c7bc400580aa)) (q (w 0x46c73285590662 0x1b7c04a8989067a 0x2e44fb806113d6 0x56c02c807f10ce) (w 0x339407480310102 0x271428389f3000a 0x27cc672832900aa 0x1602a89c50a0e)))) (q (q (q (w 0xbac13140318082 0xd617387088067 0x2d2a01fc3631f71 0x10616a8cdf1d9e) (w 0x16603781e91641 0x1762f88211052d 0x29d46cd893520b5 0x1b7c2db8bed0e32)) (q (w 0x7bc2e040758dea 0x18f45ed80838c7a 0x7e4071409986e6 0x2be05e8f52814b) (w 0x4400b801b017d 0x3182062c5490a76 0xb9411740f58af2 0x2f405786a3025f))) (q (q (w 0x191c17586ac8267 0x17f44d44139874a 0xfcc07f8c1c82b7 0x15ec108817b063a) (w 0x45a0bdc87b0f96 0x4600d80170022 0x6400780150295 0x6e1ba82c4802f)) (q (w 0x52e14985810021 0x16cc2d785390301 0x15fc2ba8010833b 0x420d1cbf9033a) (w 0x155c4ba85b508ce 0x163c1d68f44836b 0x7be0048f8283d3 0xce411181230665)))))) (q (q (q (q (q (w 0x44c64681ee8247 0x12142d841ef8632 0x1cdc6a5874d0a9a 0xfe42e642138af6) (w 0x7440e6889e8447 0x27bc5d28110849f 0x271a088c7371a96 0x25f40084261950e)) (q (w 0xa4e68880c484df 0x2fa14cc54b0021 0x2fe00c800f002a 0x2d0c174820904b1) (w 0xab600b8383074e 0x23da15dc181160d 0x76a15fc8af0c6e 0x231c47b41db8a0e))) (q (q (w 0x6fc0db807b11a6 0x88c74b407b835e 0x148c29986bd05ea 0x299c01f82a711a2) (w 0x7544698e75007a 0x21fc15182cb05b2 0x19400f807b137a 0x272c00b8d971cca)) (q (w 0x2ba43b188731336 0x41bc45784b710e2 0x17bc376887b0fba 0x3914442403d8db2) (w 0x299428e80ff198a 0x36c0f18df9055a 0x234c47b824f01ca 0x11646d4881d1672)))) (q (q (q (w 0xf44c2834305f2 0x41bc4e988af0102 0x266c4e586eb0222 0x1d8c3e587dd0af6) (w 0x1bb44398a4910f6 0x1b640ed89cf0bde 0x81a01ec5071392 0xdac1b489d31f6a)) (q (w 0xf60ed8507007a 0xdac39e8e671379 0x1e1a03dc29313a6 0x1cb44c288f70706) (w 0x271c09c81d912fe 0x274c1b5807b0bd6 0x5b41058293035e 0x15ec01e84b50e7a))) (q (q (w 0x141c4e486d903b6 0x99a00bc973002e 0xf601f830b1fee 0x2b12019c1f70065) (w 0x14f42ed407b87ba 0x2046fc81d1084e 0x11ba088c0bf096e 0x1ecc06e8bb300fe)) (q (w 0x11c6178a9681bb 0x11e5d98a31062e 0x13b206ec3b901b9 0x15ec41981cd0bb6) (w 0x5c3674223817e 0x10d40fd8046849f 0x11e09183391cca 0x152c29e849b0021))))) (q (q (q (q (w 0x15ec39e8def017e 0x3c00a826a817f 0x19c131426b8032 0x44415f42938596) (w 0x3764e783b901ba 0x36e41b683011bf5 0x23da156c9ad1b52 0x3a7c01682ad0446)) (q (w 0x18c43458f310b82 0x261406e89c70b6e 0x266c4e58921008e 0x1f2c3ee89d30af6) (w 0x21cc524883710f6 0x1b64376887115d2 0x1552016c9cf0bde 0x31c22f8e4d1722))) (q (q (w 0x15ec0e786fd0192 0x7cc1304047896e 0x399408b801f0da6 0x4144c2878b0246) (w 0x20402388f7122a 0xb2c16c88af0706 0x6fc5e38ec1137a 0x1f7401688d31702)) (q (w 0x274c376887b10e6 0x17bc0ed857b049e 0x1b644e58017139e 0xd2016c5071392) (w 0x21c41c18a4915d2 0x1bb41f989bd10e6 0x1b4c4e38f090bd6 0x82c5c0851d035e)))) (q (q (q (w 0x12d439e80bf02da 0x1b3c4e981db0af6 0x1b6400b802d017a 0x5e4b985071392) (w 0x42016c26b1241 0x15ec7044035895e 0x8942ef40478e7a 0x2d2064c3cf0cd6)) (q (w 0x5a05ac07900fe 0x5e4b981db2016 0x13ba06ec12103d1 0x10aa0f4c80f01fe) (w 0x2192127c57b114e 0x16ca130c3010982 0x115c5fd81810316 0x3a9c47b426b8e6e))) (q (q (w 0x27bc4e682dd0706 0x6dc6ae88f6855b 0x1bac1a3836b1902 0x26140ed82ad13a6) (w 0xab62838017139e 0x74c12e807d1c1d 0x15340928d871e7a 0x9ac1038181018a)) (q (w 0x209c27089cd08ae 0x3162bd8e651b2e 0x1b6412ed00b1391 0xab43eb8ae11cee) (w 0x141c00b81db139e 0xab661a81da84d7 0x1a2c3f0842d07c1 0xf244e381050472)))))))) (q (q (q (q (q (q (q (w 0x20dc524885f0da6 0x21e41b6835f0fba 0x39dc43f887b10e6 0x17ec4cd89cb0db2) (w 0x23dc00989cf05ba 0x334c4e442398242 0x274c13582ad0472 0x365c413801f018a)) (q (w 0x399400b802d0dd6 0x141c4c281db0af6 0x1f2c0f4825c8473 0x273c2fd86ed10f6) (w 0x5c11c86dd0a0e 0x2b7a0f4c1db0af6 0x7820f4c1e90a0e 0x21ec3ee825d85ba))) (q (q (w 0x273c11c86dd1cee 0xa52135c507002e 0x73440b82959936 0xb745e388d31066) (w 0x21ec3ee81db0af6 0x8e436e81e91cee 0x9ac47b8017139e 0x32020f4c9730a0e)) (q (w 0x1f741d0836d0026 0x4c1e4423990f6 0x59c137426ba116 0x59e2bd873d1a22) (w 0x25ca137c64712f1 0xab60f481db02ce 0x234c1188c3f1cb9 0x9a45f480bf1b2e)))) (q (q (q (w 0xb4375857b03b2 0x274c0ed801703d2 0x141c4e486d9055a 0x325c4b942ad92e6) (w 0x141c15688f70b06 0x3f9423a42ad83b6 0xab433584b50c0e 0x7a40ed873d005a)) (q (w 0x1bb4628817a805b 0x7a439e80170af6 0x26140ed89730dba 0x2722016c507005a) (w 0x7a4283802d19ee 0x56c008402d92e6 0x140c335873d1d32 0x271c6928cf70802))) (q (q (w 0xb42f985f91392 0x5e28381e9002e 0x45a016cdaf0405 0x3e00c800f002a) (w 0x5c00e850900a9 0x2afc56b8d18802b 0x3c64d826d02a2 0x15612883308033)) (q (w 0x2e8a0adc4051c81 0x1fc22d841f085e 0x2a34212842106a2 0x5ee00783e3080a) (w 0x33c0a241db87a6 0x18942418900819f 0x7f42e441458c52 0x15842c68ede8407))))) (q (q (q (q (w 0x72c09084a7015a 0x1347be4251801e 0x67c36e838f02a6 0xbec63d41538f96) (w 0x33e067818e833f 0x3f0a027c04f0229 0x271a0c7c7dd0ec6 0xda41cd42ad8d96)) (q (w 0x17a429342bf81c2 0x41c45c42c3941a 0x104c58a891c858b 0x3c6978c9b02a2) (w 0x274428e8a2b05a7 0x28a429588e30a4a 0x284c50442d7a0c2 0x92c117845c85cb))) (q (q (w 0xcdc198821f04a6 0xb940728364845f 0xe3c37181c30b26 0x532125c1c906d6) (w 0x92c4ca8d2d135e 0xb5c82489071be2 0x14a44db8a170a3a 0x14944e8852b11c6)) (q (w 0x2652129d0611452 0x2c545f180d90736 0x640a8891d09e2 0x26c40dd8a2b1936) (w 0x166c50641bb801e 0x15642c78a8d1456 0x6ec48388831992 0x288c3688df11402)))) (q (q (q (w 0xdac4e888e304a6 0x147451485250a56 0xcf46ae4253a0c2 0xb640148b1a85af) (w 0x36b459c889d070a 0x1f2c3b18a090796 0xb9e17c836b0fba 0x24b4275807f1595)) (q (w 0xdfc19e86f30d3e 0x1b9c16240ab8156 0xcb487142ff85f2 0x1fc0f1825f043e) (w 0x271c64d892d211e 0x2ac36286f30d3e 0x18417f8985067a 0x2ae1bf89cf06d6))) (q (q (w 0x2ee41b589b113aa 0x94c36385250392 0x2b340de804284bf 0x41bc63487d503c6) (w 0x26c1f388af05be 0x26e17c836b1ae2 0x273c04d8b830529 0x1204621806500fe)) (q (w 0x27546a68a9305ae 0xdfc24581c90a3a 0x26e363852511ee 0x26140dec33d0de5) (w 0x1c440668749052b 0x273c1bf825f0136 0x1b1c2cb85251772 0x4184637906104a6)))))) (q (q (q (q (q (w 0x1df40a1409b84a6 0x8545228c7719da 0x2d743e981030052 0x355c834908905c6) (w 0xdac17f86e705f2 0x25fc396827b0706 0x120417f88f71a9a 0x72439c86f3067a)) (q (w 0x2ee44e5899b13aa 0x26c1ac90610d8e 0x147c1b5852b0a4a 0xb92014c00f04a6) (w 0x13bc19885590706 0x92c4c2833d0242 0x412447b899b1396 0xa43638bb90dbe))) (q (q (w 0xa612985250a52 0x12ac3258681029d 0x441d483a31df6 0x13c471290870662) (w 0xd64030833d0242 0xa4637409b801e 0xbc2014d06104a6 0x28347178995135e)) (q (w 0x33241698a8d1456 0x6ec6ef89071446 0x238c3688df11402 0x50e007836b13a2) (w 0x53e0f58e231349 0xf6c2318ff51719 0x1bcc80384ee8377 0xcdc339823084bf)))) (q (q (q (w 0x2b6471384eb04f7 0x12ac0dd809d0842 0x34b412f85850022 0x2ea46b687391936) (w 0x1841b58ddf0bda 0xbfc4c281b3001e 0x41244ea87010916 0xdac28e86c70a4a)) (q (w 0x377c0d942e38392 0x97c11a42f1939e 0xbc430b87390de6 0x345a17fc8f70b1e) (w 0x2fb4180c895108a 0x17b42db850b1d56 0xb2194c6df0dea 0xf9479f8645013a))) (q (q (w 0xe242558329138e 0x163417280110706 0x48436f81c90ab2 0x272c4cd824b130a) (w 0x18bc16d840a805b 0x35c47fe8daf115e 0x310c27981171a32 0xbc430b802d1522)) (q (w 0x92c4c28121210e 0xb8c47b82ff13aa 0x122c5dc89cb1336 0x50c38081c90d8e) (w 0x149429585290a3e 0x36c4007851d0052 0x2d12014c50504a6 0x744e3402d8422))))) (q (q (q (q (w 0x92e00e80308287 0x28ea129c66d0c15 0x1f6475442e38e86 0x1c412489d50f3a) (w 0x23dc45782db02da 0x4425784fd097a 0x271c0f585ed05c6 0x271436286c90e86)) (q (w 0xd2172c6c71772 0x41c2c9403585c6 0x23dc32886e713aa 0x13f425e898502da) (w 0x1bcc008833d095e 0x2714364874305c6 0xb941ac86c71772 0x15641b5825285cb))) (q (q (w 0xbc6336890484a7 0xbc42cd866d11fd 0xbc62ac836b04a6 0x421c17fc1810b59) (w 0x23dc0e683298242 0x33426489850932 0x16aa199c36b09c2 0x1cec0ca857b0302)) (q (w 0x271419989d5032b 0xb943638bb9139e 0xa428e86c31896 0x29147bb816e85cb) (w 0x32340044333871e 0x1ed444d8af50f96 0x3b434a8dc9042e 0xbe41c782970666)))) (q (q (q (w 0x3b62f485b70dbe 0x33f214bc0290009 0x8c408b8e6501a2 0x25c6b881a51b3e) (w 0x12e412881cb0022 0x1840909087001e 0x3dc408f40d18c2e 0x4841168156823f)) (q (w 0x312c0668989067a 0x94a0abc06113d6 0x34dc1e241cb81d2 0x94e6a3889e84a3) (w 0xe545d786b304a1 0x1bd40e581eb04a6 0x53a0e5c55906d6 0x284450280e909a2))) (q (q (w 0x13f42da81af0396 0x12bc25e816d0b56 0x1b243a182e30022 0x18428e84e10d8a) (w 0x15f419441cb86d6 0x2c1464b898a84a7 0xca64ff89f905ba 0x377c6a38df91179)) (q (w 0xca2199c36b03d6 0x15f41b580610d8a 0x39442be833316c6 0x23fc074866c8653) (w 0x1acc52a80ba867f 0x27fa1a0c7d30c72 0xbc419988fd0992 0x282a178c36b01d2))))))) (q (q (q (q (q (q (w 0x1b1417889f91bbe 0xbc6194806109c2 0xc2c17a86b318e5 0x2ba45668b3b1d4a) (w 0xf2c02c87d30faa 0x287c0db85f105ba 0x3a44858a27137e 0x15ec36284088667)) (q (w 0xca6194836b0666 0x282c3628ddf13f1 0x14740e582f10652 0x312c296852100c2) (w 0xa5c17280290d86 0xe3c1ca88f08397 0x1bd419f86df04a2 0x409c7e642f186d6))) (q (q (w 0x284448589990dce 0x16d42ac81af05e2 0x12bc0b685ab09fa 0xb8c3798011067a) (w 0x1841ac86c90e86 0x20cc0c042f186d6 0xca60e6857d0b5a 0x29545668aaf0125)) (q (w 0x37c0cf87d30faa 0x24140db839518ea 0xcce1b589b316f2 0x8dc53183bf0181) (w 0xdac26488f311fa 0x33448086c5067f 0x18c41a043338666 0x31d406f8d4f033e)))) (q (q (q (w 0x23fc07481b7072a 0xca419989ab1416 0xdac03084e10dea 0x12dc461434185e2) (w 0x28fc56687d520de 0x289c12985ad1332 0xdac728857d039a 0x304502425385e2)) (q (w 0x287c0db86c51422 0x65451389bf1216 0x184178834104a6 0x66c267889c84a7) (w 0x66e44d88930ec6 0x14b414b81cb04a5 0xb943618c4b0a42 0x2ed20e5c0290a3a))) (q (q (w 0x27542ac84990dbe 0x1ed40b685ab14aa 0x271c0088d95095e 0x1b14364874305c6) (w 0x325c47b425389c2 0x70c26489850932 0x94c4e7819513aa 0x94e0df836b09c2)) (q (w 0x26140b690b513a9 0x1bcc008833d095e 0xd64364874305c6 0x1b1411689c682db) (w 0x261447b833d0242 0x6544ea90b50992 0x39d4129816d139e 0xdac5dc89c511a6))))) (q (q (q (q (w 0x3a720b6c6c70646 0x1d0c46c86170b2a 0x2312129c36b0d8a 0x238426482979132) (w 0xdac08f88cd04a6 0x14c446e806111b6 0x16ac8528034823f 0xd639d857b032a)) (q (w 0xc8c298811f11cd 0x1474002803516c2 0x23340cd8184823f 0x1bcc46c833d0b6e) (w 0x1b7c1ac86c50e86 0x239c37a806111b6 0x65628e80350a62 0x484362822d11b1))) (q (q (w 0xccc06688cd067a 0x236c473819511c2 0x47c19185310a5a 0x13840b68005006a) (w 0x72c03080290a3a 0x47e00e89d0800b 0x5b6002802913e6 0x2aa40f583e51401)) (q (w 0x22fc0ba82db08da 0x12bc25e835b040a 0x24741ca8ad10c92 0x40bc07a8907011e) (w 0x5d63a080e91a2a 0x19241be8279015d 0x40bc07a891d15a2 0x5d4057c00f0e82)))) (q (q (q (w 0x7342a082fe82eb 0x27f47b241958afa 0x2e2a0cdc2dd0be2 0x42c46478e6913fa) (w 0x28342028be1094a 0x217c72589950336 0x1f645228a55159a 0xe5475487d30faa)) (q (w 0x5744db8195120e 0xb74380871101d2 0x27cc0b681751446 0x66e002851d0052) (w 0x24dc45f81d10e41 0x1c7c0c082cb05be 0x72e2ac85730776 0x14dc22584550d1d))) (q (q (w 0x1f64287856f10be 0x22fc16f8ea90e3e 0x27cc28e81cb1bf2 0xe540ae89b7142e) (w 0x28341e98cf2845b 0x23c11686570cb2 0x288c3808195120e 0xa44f9816d02ea)) (q (w 0x66e0cd80050a3a 0x734116c4b5160d 0xa44f9851d05c7 0x33d450642e5800a) (w 0xc4432b828917da 0x1acc52a8acd189a 0x67c6a787d30faa 0x23c1ca8c7501be)))))) (q (q (q (q (q (w 0x3a44db82e5120e 0x5b4296852106d6 0xa26002819b1452 0xa44f981cd04e9) (w 0x140cd82890e8a 0x295462642e58e22 0x353c3e982a10d66 0xe5463a80df033e)) (q (w 0x288c1728907011e 0x28a41b585210512 0x5b407489b70336 0x4c4640419b800a) (w 0x1e743ea880f048e 0x1ed43dd8acd148a 0x1b9c1088b5306d6 0x84c2f889951452))) (q (q (w 0xb740e68a0d01ba 0x147419440dd9446 0x4c6014800513e6 0x22fc61a80711249) (w 0x32043eb87771bf2 0x3a41038a2906d6 0x81a109ca230af6 0x27cc0cd8a2b017e)) (q (w 0x91e002851d0052 0xee4101c3ed0405 0x3040468a010c5e 0x283473288bf029a) (w 0x26548058df91b2e 0x91c514836b0736 0x23c05f8a230426 0x28ac2bd8131120e)))) (q (q (q (w 0x14740b680e90336 0x26dc50b802913e6 0x15f42474131800a 0x3841b485590af6) (w 0x22644ca414d91c6 0xa44f990b502db 0x66e002813111c6 0x25f481780f50021)) (q (w 0x14c408f42138e82 0x238c109811f9452 0xa44f98131029a 0x2652109c51d000a) (w 0xbc1b481c3192e 0x91e0a688e301c2 0x3c3455d8db71ee5 0x353c59d86b30d72))) (q (q (w 0x2b3436689d10a5e 0x1f54287856f14aa 0xe5406f866d0fa6 0x26dc50b8247120e) (w 0x238c070802f06d2 0x288c01489f30262 0x3832144c0050426 0xa2451487450336)) (q (w 0xa44f98131029a 0x1410987110a3a 0x28ac103811e8337 0x27cc28e82130336) (w 0x1409888e30052 0xa61b98c10800b 0x1d65748a5500e9 0x3dfa08fc37f0de5))))) (q (q (q (q (w 0x1984865413190be 0x84e84b82ba8337 0xa263738f311c85 0x241c22081410f45) (w 0x114c1f0865d0fc2 0x2c040b1868b132a 0x1e1441c882f1bc2 0x2234443888b0ec6)) (q (w 0xc3c515856b03e2 0x1b44500825b0c62 0x285c00284e1141a 0x131c07081c1136e) (w 0x18c4293414186ea 0x37843b1888d0ad6 0x5ea12dc37501c2 0x334c1e98c9d0b0e))) (q (q (w 0xa865858de082f7 0x42052c07f0149 0xb4c64d81510a9e 0xffc28842bb801e) (w 0x9b403f83eb087a 0x394c08581ee85a7 0x2832085c6e3071e 0x223400882e703b6)) (q (w 0x28ac1e68c9b02a2 0x28a41b58a9d0c62 0x143688a010d9a 0x288c0e489b7142e) (w 0x28a20a8c00f13e6 0x76e0bd86cd0282 0x241a0f7c36b1539 0x2d20edd04503b6)))) (q (q (q (w 0x2654202817717c2 0x1b34514825b0282 0x2d60078a2303b6 0x28ac00c80d309d9) (w 0x24dc0bb8a0d057a 0x223458a87dd20de 0x18c469683cd058e 0x544514899506d6)) (q (w 0x288c05a88e30d9a 0x280450b800509c2 0x3c4f987cf0da2 0x4a41c1822e8033) (w 0x38945148747193a 0x4840bd86cd09de 0x41140e18907132a 0x643e781c91456))) (q (q (w 0x2d6070836913e6 0x4ec63b810104cd 0x1ec417080b7010e 0xd3c14087a50eaa) (w 0x2f1c0b181650546 0x2e9c3ea87750ec2 0x1b345148129060a 0xda407080b50e22)) (q (w 0x7244db8a17000a 0x6434189f30f9e 0x34b44d78148810f 0x2a748618995120e) (w 0x28ac3668a2906d6 0x21c47182d30576 0x1f3c0e480050032 0x377c514401993e6))))))))) (q (q (q (q (q (q (q (q (w 0x288c36886cd1402 0x21e4f987cf0032 0xc0378189028d 0x337c3b5877f051a) (w 0x1bdc0948ea1178e 0x594663856b0e12 0x1d8c3b0888d02c6 0x427c5d387d50eea)) (q (w 0x1b345148375060a 0x3843688a0103d6 0x285c00288e30382 0x45a00cc01913e6) (w 0x26bc6968ca104da 0x26540f7829e816b 0xa7a05ac005016a 0x28ac05a89072092))) (q (q (w 0x21c4f981c90576 0x664f987cf0032 0xdd40708d591bc1 0x297c84b891c810f) (w 0x2de52f8198816b 0x2a5a069c00f0701 0x3c56c4129801e 0x51e0078c568283)) (q (w 0x3bea0a4c00f1a31 0x3c0b04151801e 0x5ee007903882c3 0x26d20c4c00f21a9) (w 0x3c0ec4199801e 0x766007897e8383 0x2afa092c00f0249 0x3c0bb41db801e)))) (q (q (q (w 0x8be007827882ef 0x10ea12dc00f0869 0x3c6204267801e 0x93e007824e84db) (w 0x1032007c00f0189 0x41c04340c580e2 0x98c0ef8a52810f 0x77e05e811700fe)) (q (w 0x6c3738a7f101d 0x34fc506401b820e 0x6c4043801b00ce 0xe3c6a787708037) (w 0xbe44718369005e 0x172425b809e810f 0xfb40fe80430852 0x277a021c3b900fe))) (q (q (w 0x26540438a2b2016 0xf7455d40878032 0x201c7868db709b2 0x1ae435f8a55159a) (w 0x1f542b3856f0d66 0x19b40cf8d4f0fa6 0x27e074839501be 0x1404f8247120d)) (q (w 0x744e889b7142e 0x238c1b4802f0032 0x91e3658a011446 0x7e4040832d04b1) (w 0x74c52f811705d2 0x365c73281411176 0x402c1058d4b139a 0x28ac2bd873713de))))) (q (q (q (q (w 0x21e00c8087048e 0x40bc266814903fd 0x49478441498e82 0xbbc0e9857d1be6) (w 0x2f410286cb0292 0x740438741096a 0x114c04540878032 0x58c0b2834f004e)) (q (w 0xb443ea8761078a 0x3ac5d08ba705be 0x285c511891f133a 0x662013ca2906d2) (w 0x2c344ca81e31e7e 0x3a400286f503de 0x6425a801d13a2 0x227437384ba8117))) (q (q (w 0x7040ec8995120e 0x22c515873d0272 0x3ec40d8043141a 0x2f425a8a2906d2) (w 0x238c0178087004e 0x6400e89d101d2 0x154529408b800a 0x241c1ed812119fa)) (q (w 0x430c07589950706 0x28a41b481ef163e 0xbc0438027017a 0x744e880e911c6) (w 0x77a02ac0050032 0x37b40a38c4305d6 0x1ed45228fcd120e 0x26541a1889d0dce)))) (q (q (q (w 0x283439e857b1452 0xac47848407008e 0x2f404580551456 0xbc0438027096a) (w 0x744e880e911c6 0x292023c019000a 0x45c0ef80b70656 0x70473282eb2172)) (q (w 0xac47848407008e 0x154515857b0e7a 0x9c25a80bd0116 0x14471802f010e) (w 0x6400e89d101d2 0x3aa40f18292808f 0x1de43e98b850276 0x1f0c3e48a45159a))) (q (q (w 0xbe43718fcd020e 0x15607489950686 0x17243ec84930261 0xfb40fe83c90852) (w 0x22fc08b82df00fe 0x72c6fc8d971cca 0x20ac6ce8a0d0cb2 0x23c1dc80550482)) (q (w 0x288c0ca8907072a 0x81c515801d13a2 0x21e00c80470a9a 0x16dc076856f0511) (w 0x1f1c50688470cb2 0x1b8c7e685e707a6 0x67c270899500aa 0x27c1b380e9072a)))))) (q (q (q (q (q (w 0x26dc00c801d13a2 0x136202ac005142e 0x201c42f8b851eba 0x1adc3ea87d9159a) (w 0xb7c02b83c90d72 0x1b7c0e58df9117e 0x179c1e98a0d0cb2 0x744e880e9000a)) (q (w 0x373a045c0470032 0x19642f486911946 0x3b620287fc81d7 0x2ba442f80eb141a) (w 0xb7c1e487d30fb2 0x365c73288bf022e 0x8942f140eb9bf2 0x195c32c8a0d080a))) (q (q (w 0x15404580eb0396 0x23c1ca80871402 0x81c5158195120e 0x288c02380190a9a) (w 0x108c1ed848680ab 0x3c7c1dc83ff1402 0x402c6fc8111141a 0x12dc13a87450af6)) (q (w 0x41bc45f893703a2 0x28a41b5875d0faa 0x3a40028a2300aa 0x11c00c801d13a2) (w 0x642a680ae80ab 0x241a043c055008e 0x90406f8f1f05c6 0xdac622888d0fba)))) (q (q (q (w 0x2fc51580871452 0x64002804700aa 0xbc3658026808f 0x744e880e911c6) (w 0x2802013c0050032 0x11c5118027161e 0x5346f9402791c6 0x9c00c82411ec2)) (q (w 0x21e806890680ab 0x2c7c86189950706 0x11c1a38005216a 0x28a44718369005e) (w 0x3fc07c408b80aa 0x2a4c621880f022e 0x6c3da8907148a 0x2744074889d0dce))) (q (q (w 0x12d44718047003a 0x154120857b1452 0x206c506808b1456 0x80200dc0270032) (w 0x3994137811707da 0x6c4ca81c11b2e 0x28ac39e857b0c22 0x6e00c80270116)) (q (w 0x19c02ac2ed0185 0x48409d81d30162 0x9a404284ef01fe 0x1d840e08d9702ca) (w 0xae43de89950ef2 0x33dc5008a0d1b2a 0x1cf410582410036 0x12d40458a2b0af6))))) (q (q (q (q (w 0x238c0178369004e 0x744e880e9000a 0x3c7a00dc0470032 0x1d146fc80dd035a) (w 0x71c13a857d117e 0xdac0aa81af011e 0x274407480051452 0x6c0238019003a)) (q (w 0x3c3410e40279446 0x92435986b900d6 0x1e6c7258e69169a 0x1f5c5228a55159a) (w 0x3aa41b387d30faa 0x23c1ca8315013e 0x7ac0ca8dcd120e 0x81c5008c8f1456))) (q (q (w 0xb74013854d0d96 0x26dc50b80051446 0x6400e89d101d2 0x5d2013c01b008e) (w 0x28ac00e89d10a9a 0x6400d8027017e 0x37a409080b4808f 0x1f7406f89070afa)) (q (w 0x3114150888d132a 0x11c514836b0dea 0x9c25a80bf1456 0x744e880e90036) (w 0x422a00cc0050032 0xdac1ca8c4514f2 0x9e2a180108037 0x62023c05f0791)))) (q (q (q (w 0x1b1c00c405f8d86 0x283c14189f8810b 0x3346b4408b9422 0x22e030808b1aca) (w 0x55c4fa833f1389 0x22c4f689eb13ee 0x18402f86c70d8a 0x1b1c6b3408b8032)) (q (w 0x2be6b38988813f 0x1b1c3a4811f067a 0x22e00c808b00be 0xe3c0668ae3056d) (w 0x3ae0408fba81bb 0x47e46180f987b6 0x1f5435b906f09b2 0x1ef456682a11016))) (q (q (w 0x3744ea8a3f01d2 0xaf40d940dd86d6 0x49648080611392 0x22dc15e86c51169) (w 0x1afc26c83db01d6 0x18483780e90616 0x22343b187dd1202 0xdac62288871012)) (q (w 0xdfc36185971896 0x1b0c2cb8c4b024a 0x121c837811e824b 0x1b143ae8a050faa) (w 0x49450889d501d2 0x1b0c625836b01ba 0x13840458597003a 0x641bf8061000a))))))) (q (q (q (q (q (q (w 0x2160428d6c8117 0x241206ec08b13e2 0x1f544c980df1132 0x1bd45bc875d0542) (w 0x1b0c62589cf06d6 0x289c06e8597003a 0x22e00c80050116 0x18bc3188203138d)) (q (w 0x2a4c62183cd104e 0xb9c47b8d4d111a 0x14144e489cb0156 0x1c4403081c91ad2) (w 0xc64089837f0d86 0x1487080b90d8e 0x23da06ec0190116 0x27244c280ab05ae))) (q (q (w 0x1840e485050d8e 0x37487080b9197a 0x438466e80190116 0x171a045c0190116) (w 0x20dc42f8aad17ea 0x1f642af855b1d86 0x25dc6e68ec50faa 0x1fcc0f585f71756)) (q (w 0x17450389f90392 0xc6408982f905ba 0x27fa055c38f0dc6 0x2ac05cca0b06aa) (w 0x1fd401540ab871e 0x1b9c31a8b4d1646 0x281401084bf0422 0x8617c8a11144e)))) (q (q (q (w 0x377c1da402b8156 0x27ac4fc80ab8d86 0xac05c806100ba 0x1843628021071e) (w 0x29547388c968043 0x20bc2d490128057 0x345c42588490fba 0x1b7c35a86fb0e26)) (q (w 0x17c402383830cb2 0x18470a404785ba 0x2e636389c680bb 0x11c1c183010e2d) (w 0x23dc6a181210e3e 0x8343d486c71336 0x1e0423f812b0c66 0x2e40f585b71b9a))) (q (q (w 0x1b7c2f881c90a0a 0x17416e88e90cb2 0x27c27089010d8a 0x22c00280850042) (w 0x1b1c6b240478032 0x262a023c019008e 0x220202ec9890156 0x27e462288fd0056)) (q (w 0x377c1b586f50036 0x1b1402e805f1896 0x22c0108061000a 0x2c3200dc0470032) (w 0x1b0c625836b0dea 0x2de436289ff03d6 0x6c4f8801d139e 0x11c00c808b000a))))) (q (q (q (q (w 0x377c02f8c4a8037 0x6c51386c5140a 0x6e0458019008e 0x1cec105817301f5) (w 0x35b2010c227006a 0x1b1436386c31b86 0x7464989f08057 0x377c01089e8806b)) (q (w 0xac3618c4b006a 0x7401040358d8a 0xac362803513e2 0x6e00c808b0036) (w 0x27143a181850529 0x226447f402186b2 0xb12015c9eb131a 0x7244e988f706d6))) (q (q (w 0x1b0c6b4403585f2 0x14140f789d4808f 0x1763618d690392 0x17e6b485052095) (w 0x1b1c02e80af0136 0x82042c6c30b2e 0x4ca010c9d5166e 0x16ac22284670482)) (q (w 0x12d436287430afa 0x22e30b86c300c2 0x118c17880eb03a5 0x90409981b508ce) (w 0x1b143a1808b088a 0xdac0108031096a 0x1840428c4b0d8e 0x11a010c6170d86)))) (q (q (q (w 0x1af424440478d8e 0xc2c48c823d047e 0xb540688e75161a 0x2ba453d83cb115e) (w 0xe4c3ee877b0ec6 0x2c7c36f888d1102 0x27544cd8c450dea 0x84023850506d6)) (q (w 0x24040308d730392 0x1b1c02e80af09c2 0x1b0c363805f0b2e 0x3a46ca8252808f) (w 0x227c47b88fd097a 0x22343ee8a7b01be 0xdac30b8c450b2a 0x375202ec7430d8a))) (q (q (w 0x19c31782490596 0x1e7441d8a531dba 0xc440a787bb07b6 0x27540f585ed01d2) (w 0x226402e8a11140a 0x1d0c5558445046a 0xdac36380310d8a 0x1401080471896)) (q (w 0x6c30b86c300c2 0xbac05240218032 0x310c12b823500ca 0x163c5498da104be) (w 0x1ce4379806103b2 0x141401a40478c2e 0xe0c13d40358dce 0x1084504859909d6)))))) (q (q (q (q (q (w 0x17b45cf81bb0faa 0x35a41b58505138e 0x97c2c280110956 0xd4057833d1a5a) (w 0x142cb81c91ae6 0x1b1436386c300c2 0x326c30b87390de6 0x6400d8021008e)) (q (w 0xbbc7ed80ea800b 0x8d402d83b10102 0x3be461a872d03a6 0x2fc25a857b0416) (w 0x326c30b87390de6 0x140184035808e 0x6400d8021006a 0x278c7d48a28800b))) (q (q (w 0x1eb44f94019800a 0x1f7483788bf09fe 0x1b445008cbf111a 0xdac5d889070a3a) (w 0x6e00289e31456 0x864e8800519f5 0x6438087450036 0x3c941a5401b9446)) (q (w 0x2fe4792819c806b 0x278c27f89f3039e 0x22fc27d89d1000a 0x223448387dd20de) (w 0xdac622874514b6 0x28ac00d80190e02 0x6e511800513c6 0x1672023c00507e9)))) (q (q (q (w 0x368c471405b8302 0xe2c04680b3117e 0x56450080d90c62 0x3f1448385830da2) (w 0x26543668a2906d6 0x1400d8a2313c6 0x1e0a02ec04713e6 0x3fb471e405f898e)) (q (w 0x1962c181cf0b5a 0x8946bc904f066d 0xfec039408587a6 0x16dc84785d103e2) (w 0x2145068a390586 0x1e943b387930092 0x4ec1c1839105b2 0x42467f83c50796))) (q (q (w 0x12dc0328907011e 0x24dc3ea87751086 0x18c404682a7117e 0x56450080d91bbe) (w 0x17c514836b0da2 0x278c50b805d0632 0x27cc002801b1446 0x144f19071008e)) (q (w 0xbcc45090848037 0xdac2b28569188a 0x1f6c3b98a551492 0x1acc070803f0ef2) (w 0x1263ba8acd14ce 0x14cc5d3876102c9 0xdac2b285690ff2 0x311473c870680bb))))) (q (q (q (q (w 0x15146f9405f8dea 0x22402e40659d0e 0x38f202ec7510862 0x73c01a80a1015a) (w 0x8940b04073917e 0x15943ac805c810b 0x31247c7405d8ad2 0x32c17e89b91c56)) (q (w 0x22607083690036 0x1394034806d00b9 0x22403980e10092 0xfa41f183eb1402) (w 0x13ec2718a5313a2 0x12d42b689070dc2 0x12427280670dea 0x15744f980651452))) (q (q (w 0x26dc50b801b0ab2 0x278c01788e301c2 0x14c4126405d800a 0x7ac0a78b0d089e) (w 0x2f45008a0d00de 0x139402e86110c0e 0x19451486f50092 0x15742b2856913e6)) (q (w 0x144f18a17136e 0xda401785590036 0x3f22024c8e301c2 0x6c00289e300ca) (w 0x3fac354405d8ab2 0x28343dd82cb1076 0x2f40f58d951552 0x2804032c3830c0e)))) (q (q (q (w 0x1b4433883570bfe 0x13ec2d589d11c7a 0x13fc4f984b50e7a 0x3840248a2b00ba) (w 0x278c471802f06d2 0x1262ac801b000a 0x12d40e690ad20e1 0x15742b689f3120e)) (q (w 0x6c024855913c6 0x151c671405d800a 0x11c4f9802100df 0x1564024805d1456) (w 0x1455c40218036 0x2aec1fb84e88093 0x3e7431d8523021a 0x290c3ed8a6b1142))) (q (q (w 0x1de456682a70eba 0x3841b487750ee6 0x2fb43038a0c80bb 0x14cc291862f0d4e) (w 0x36045ca86570596 0x22346cd8bc7188a 0x2b343b18a550faa 0x27cc25a89b70f6a)) (q (w 0x27443688a01008e 0x278c563801b09f6 0x3de41c486f5000a 0xbc0248a291456) (w 0x8447180e106d2 0x13a41928bc680e7 0x4ec034804b05c2 0x3e743aa810d0f62)))))))) (q (w 0x1cc5358db71b2a 0x3de41c9838900ba 0x285c4db8a2b158e 0xda401780210d06) (w 0x12451488e301c2 0x13ec4e886d11402 0x12e00d800513c6 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,14429388853),(4,1823994134176776196),(7,631425893744300613673848070185),(8,14631420108),(9,12281348129),(10,17114521721),(11,17114497145),(12,136347764326453),(13,136355548954677),(14,15101255893),(16,136347495686197),(18,1459212463857246217),(19,1013431426824708302),(20,11363757328498583478292),(21,8486470603907814309918),(22,11437553339481138307113),(23,136349911810081),(24,1835104),(25,72846340749789057327202344),(26,614086269680406192556596142200),(27,309521584181288437595578474516),(28,139652406165625),(29,7821991513133123534903),(30,2194764098992872730422402203215725178632685408551008714772),(31,1387177408666705940),(32,1000349247847516409075345989670),(33,8449622181446973169704),(35,136347495702581),(36,139104864895029),(37,1144050655263916085),(38,11437526295343385714695),(39,487330542497219261398660118514996592435218),(40,262464748901864310168371920935),(41,7674638256168252833927),(42,72845455256518530608234632),(43,38387896309803694757904416),(44,31434285157986374969884677),(45,9408852907369092604061),(47,517250301749823222766139517874676651491356),(48,2040039),(50,191584598571178520244258948843567788707363213851992084),(55,9408924968812025651357),(58,4605276767710307142546524546651228236683886636),(60,9195020328),(61,107598567378292548068614221),(63,9195003944),(64,9731907624),(65,107599010100150317097590829),(66,8523220015354293174312),(67,74961333771843800491032606),(70,4612194984562465603601),(71,136350046027809),(73,63473212974265539158703144723340951583),(74,4686004452467296084000),(76,37783433336941040000999469),(78,72845898136035275568423069),(82,8560081978854546120744),(83,1139543211977056444),(84,116558702239772),(90,9150598488687287386232),(91,123709488201878),(93,34894767858756870447681648983888226573354873077804),(94,16175145000),(95,1148550411231879325),(96,2535581006945672002912686948392992),(98,10330361345905977884689),(100,1148550411634270248),(102,4686036006804967055413),(103,389329884951174371177438968872876080586766),(105,139100905914525),(107,842259452048605331),(111,175930383761439),(113,8560081975006121230376),(117,1044958821762605096),(118,1044962122244219013),(119,86321663205428),(121,86321663090740),(122,9445818456959310553295),(123,1157548813722067094),(124,1044958818339430440),(125,116558702747701),(126,9297717512285737893918),(128,1787965338030366724),(130,1751958533391613983),(133,6491138634380455685770493152198660),(136,70125999572398986744700968),(137,1491011),(139,9798992004),(142,138552827412601),(145,968374534258720808),(146,41376785435891292391128923022991728680),(147,572025877991694367),(148,103915527053364),(150,1441185969645740053),(151,76775681952659249202339880),(153,5192925804921273132636621099343912),(160,140200551833772),(161,1026944424527822932),(162,210015244607574),(163,9445881505701738938527),(164,9335137996365679485104),(165,77379554494589265062920351),(167,31133566403657354145243156),(168,105015642783903),(169,71947041437491763859562157486280687620),(170,309519165370220336678976094228),(173,1085494518219407556),(175,708130115659372115451963482134),(179,1148557009375469783),(180,262470492037476332791379714052),(181,1387137825643929620),(182,9150598488684267241526),(183,1022603457747123634779745738814),(184,176475307556895),(187,8523364153083967897640),(188,115457101795697490987040815),(189,968382234062151812),(190,4686035991408582852637),(191,14362271799),(192,15101280465),(196,122060220391556),(197,1148541615004549206),(198,708140088780875086135868735505),(199,1950087778729721876),(201,29232541873130956378290099805755974053187679494173),(202,9335065932173900243101),(203,824246153117728854),(205,21104030014093996422269803700605632556),(206,1153045214564884640),(207,279255616047022100),(208,4686017987455299608605),(209,1153061707440627872),(210,923325345322639495),(211,6287839163020111044943508718927876),(212,8302030241950000717958),(213,1013431975707648145),(217,136903425556564),(222,1153058409375260712),(224,9408924968811555643564),(225,4685743240939995136020),(226,1153061707037728927),(234,1013406683718885509),(235,544994935452770372),(236,1153061706769203359),(237,118210855846020),(238,61964717119177838510112915),(239,72846082495373675332681768),(240,175925551824927),(242,1396198906136027186),(243,4612217475622701891606),(244,140203840405625),(246,21104030009141631691574042389962506284),(249,10773132750418941878276),(250,10773348923201055662084),(251,95118829191208),(253,90718635196456),(261,1153061707440644256),(265,8302025743295558443158),(268,71947041444919403689405532169012740118),(269,262474118076930293647676858374),(271,100617059360808),(272,127005338427432),(273,1148541614467309725),(274,127005875298344),(275,9408961005855784575124),(276,38387896246749454301323311),(277,1616862092596797462),(278,8892344074404871012511),(279,132503634845736),(280,1035923583015108649),(281,1035927981531652230),(282,101717039816745),(283,38388006967746293205024828),(284,13909669259035871125545),(288,15101255887),(289,4649875533854591027643909413584288548213080108),(293,14430150752),(295,9408852905716268376214),(296,38387896309794898664980512),(298,519972560624373217060127809748227319988240),(301,657599221734514728),(302,1441214006856851487),(304,124826092412243085223190547),(306,38387453524891682654838822),(307,77076658781228878789648436),(309,96720817640513391661809705),(310,1148519072331563158),(312,38388007003777839204311069),(313,4685968447862754172966),(314,77380403053824951515848824),(315,124826276857169123924754470),(318,11363464595622852960301),(322,762659319474213650280250245124),(324,3991987216445864941503620972782266136431878188),(325,111225344864159680141066285),(327,4686036011203349512252),(328,4686036006801745813524),(331,8302003207704966053916),(332,1013431426824650909),(333,115465624213968196416708655),(334,138554371768461),(338,34156213174254881670201392),(339,1878069771338424340),(340,38387896273771601955577897),(341,8620910540316525224013882622099503),(342,139102448812116),(343,123709353992340),(344,1148550411231920343),(345,13577366650333441073193),(346,64379912125497863817306153),(350,314474553079791145836574638166),(351,247727118711250973),(352,7646782895130054720405976321114141),(354,4353701847613021880351),(356,131402243891334),(358,1139534415615606897),(373,132503030833192),(375,132503030603816),(378,279808000370424893023302664236),(379,114859316629765052390809620),(385,14646976032994075500562),(388,9408961005855582716061),(393,14094708658023879335967),(395,846777896022474804),(397,1085495068176449671),(398,1396149973036613654),(399,37783101241478125596180500),(403,139652204838999),(412,101717106917416),(413,4888575750733817389420529544822816),(414,136901614297128),(418,1842040974185308206),(419,136351857418281),(422,100066162565253),(427,1148550411231813822),(428,136905372803112),(430,169328750534676),(440,51177427936563469212387985891740778502),(443,85771907293237),(444,51344007512731205387563696612996251701),(445,103916399468596),(447,16712015912),(459,4685968444562810036279),(460,402914429056558754460768382609948410003462),(461,2213857015963857444884),(471,4612194981816908029997),(473,2150173131189928875083254047719454),(477,9150598493086072537208),(483,2150190459327278751542655389589525),(487,132506789404712),(488,169328347742227),(489,15638257704),(491,1044958823239434436),(492,8892375605650248097928),(496,1459212463857246212),(503,1044962120432017448),(504,1026937276964839556),(510,1468220762757849094),(520,1035945575865442438),(521,74961518342852483327508600),(523,3137823),(526,20771378191899166632398626289141383188),(536,15053020595190753755202),(539,1031447466413039637),(543,47192624274219782528588158063958294559),(545,11363649245956354228265),(546,42540448221151261597998151962686292172),(550,172883881487317051625025712916627483803678),(556,169328482099229),(564,1720444884227964975),(568,2576175538829538377218829278953548),(569,13577312602189103489072),(570,1148550411634614462),(572,123315119551120690450546719),(573,4259929638372505564529667108835480893705797676),(575,4169459613248996679725),(577,1720444884832075831),(580,59488632178249292923294445953819410439),(584,628949711433905596564830068756),(586,1396185707164614678),(587,131955758366832),(588,8302039252440206442526),(590,2576168112700127722386565512773654),(592,7637744768021773295752),(609,11363649242107861958661),(612,4686036006804967096351),(627,1711436585126027349),(634,139103590596694),(635,76472860080309007312625748),(638,9445746390018416697501),(645,4612235513110284541984),(713,38388006990237899841339414),(714,765124324423195948499975774261),(718,9408852904619977990301),(720,1085494518219137190),(723,4686036011203080978492),(734,33854018585813373099032620),(735,1711436586065436741),(738,175925014814737),(747,123709353599109),(748,37783396461468940560269372),(767,77078319244940828349309135),(800,13429788193594314162220),(806,963856087936049173),(819,21104030033901339282340340698035241020),(822,4685896366076104794132),(830,628946084066479752377378791590),(838,2576175541247758991868556340953154),(864,262464748901864311817639362599),(871,2072628),(873,1876020),(874,1744948),(888,981902929958592655),(894,1013430876867125393),(895,10920940922624901677063),(910,1720444884026638398),(935,1396185707164516383),(936,1787965337157812228),(938,1751958533056086060),(939,3318039),(940,1842008532686258180),(945,3547445),(950,76473450493253093336817872),(955,3449113),(956,3514649),(957,3547417),(959,3318043),(961,16979525716),(962,3547421),(964,3547423),(966,3252517),(973,3449129),(975,3547433),(976,1769972931565568044),(978,1783483730447679532),(980,1819512527466643500),(981,1842030525603495980),(983,14942340130748496445506),(985,123709487833223),(987,139652339761278),(992,2924855),(997,3547447),(999,16644735073),(1000,11843278096073809510408),(1006,3547457),(1007,32038969473756370651242500),(1009,1819524075560099884),(1011,3318085),(1013,3252551),(1015,3318087),(1021,107598235323386772274356229),(1024,127558852468871),(1027,3416405),(1035,1013431975707672733),(1037,1085494519159070935),(1038,4464580473187998277652),(1040,2150173131189928875084353894891550),(1046,886400735498763035597200941135),(1049,123709756268701),(1051,3416421),(1052,3449189),(1053,3481957),(1065,1153061707440185489),(1071,3481969),(1079,38388006967746293205008422),(1087,4464643547772372779040),(1089,8855437072709656502429),(1096,126034354072493372836585513),(1100,123709488029855),(1104,1441321209106374685),(1105,4686017987454964072479),(1127,14899929295),(1152,7181353014),(1153,114362363994247),(1158,4686036011203080773682),(1160,4686017987455769378847),(1167,563012082002665504),(1179,1116968032187777040),(1181,9150242661430939549736),(1183,118210788761747),(1203,139652204839033),(1205,116558702518300),(1208,126458199482487),(1209,14363033721),(1210,1153045214363517088),(1216,100616455241791),(1230,4612068853535994019869),(1234,13134545706772720951337),(1239,959367336615452819),(1244,1116972980930379896),(1246,4464643547772507095072),(1248,36574359943347429515198493),(1294,4686036011203080994878),(1304,828757449729155124),(1306,14093884498194169839678),(1314,3383607),(1316,3416445),(1317,7564052382712138514580),(1319,1860056471401062422),(1321,1085495068646211720),(1322,3383679),(1328,1261054626854256648),(1329,38388006967746293205008432),(1331,1387177408264028189),(1336,8744711522236567945300),(1337,8322482228),(1339,4686036011203483729982),(1348,1860056473280561207),(1350,15503909014),(1352,122060220391559),(1358,4686035995257209282592),(1360,2535603293493525574025291447631910),(1361,2629943),(1365,136905372737720),(1367,11363685274753373151252),(1369,1441221707330674705),(1370,9335137994716412084412),(1371,77380587498732843845845076),(1373,262470492037476332793191841836),(1374,138552693194873),(1382,3416373),(1389,968361341596360756),(1392,3449209),(1395,126458199482470),(1396,3383655),(1399,125358687854692),(1403,633901471333153050184327495877),(1412,93699942342885268139728949),(1416,136903559659604),(1426,31434358922440823179313160),(1431,7221260807318735326679160785797124),(1433,136353804632183),(1434,1044958823239434373),(1436,1387141674270367780),(1439,1441221703438303264),(1442,1396185707164639270),(1444,38386863008365906860605448),(1448,125908847075476),(1449,1387177410411552821),(1450,8855464076159572877366),(1451,8855400994427634491478),(1458,4612235516959716245536),(1460,1711436586065731629),(1463,8117414155484147056661),(1476,14093884496544566927422),(1481,139654687866964),(1492,1121524414547886164),(1495,2287666510258040504352),(1496,572025877991751711),(1497,1080950232232017972),(1498,14093884498194169839647),(1499,123159665344598),(1500,116556286443604),(1502,3210012724991399206932),(1503,2287643989510319243286),(1504,138552828133500),(1507,175930249445405),(1509,7220817624784670948858919290986505),(1513,1013418780964036744),(1518,127008694264015),(1520,118210789040275),(1521,9150553435095270719608),(1522,1153061707440439455),(1526,314470321470415540720478142508),(1531,131955623329879),(1532,1153045213960839328),(1534,2251609938311388875172779078991902),(1538,114859316620748507757060116),(1540,4259615217133325877717608864581077478777798686),(1543,933445177628180507861923258416),(1547,8855473099851636269140),(1557,1387137825644027909),(1562,140202833797270),(1563,572017631386066966),(1565,38387564200826136200339488),(1569,122060220391571),(1573,138555176222816),(1574,14093884498194169970750),(1575,7896165796796355649622),(1580,8855464076159304409142),(1582,1080990369707925609),(1585,3210003715043230998548),(1586,10920940921525658525704),(1594,572025879400980511),(1598,123709487833235),(1600,1441214007192395808),(1601,136353669718100),(1603,127008694296791),(1606,1396180759832092691),(1607,1117018059497611305),(1617,7261716721353888740840251425882213),(1620,572023680109248543),(1624,11437553347727475490847),(1629,13135216812939207835715),(1634,208915598639163),(1638,14093884496544902029359),(1640,572025879401029680),(1641,15503966423),(1643,8458022326779394266463513256206342),(1648,307042075775538654741461844009),(1649,1148550411231936732),(1650,2039860),(1653,13134568226422474448964),(1655,3969881134529877421745685483828732001161388068),(1659,140203907670231),(1660,1441221708136013856),(1661,136353804124245),(1662,968378385771577503),(1663,1441220604194979871),(1666,10920940921525859852293),(1680,16711950460),(1688,4686022494353931821085),(1694,1044962121573073032),(1698,1724943532630138899),(1700,132506654990502),(1705,945856316234855744563084771390),(1710,1148536114828992671),(1719,117662039179350),(1722,136903559970902),(1726,8560316187477793636484),(1728,1711436586065633325),(1732,8560316187478465282246),(1738,11363649242107258052628),(1739,122060220588167),(1740,68916594074382001775902852),(1744,1153061708514058399),(1748,1396180759362289695),(1749,7261909810680282510471119617310798),(1755,1387164214124453908),(1756,170427993604127),(1763,1035950524204638342),(1764,14093884491596093440062),(1770,9445818463007429894320),(1772,13134590746619634556964),(1773,1153054010859307168),(1775,563012082606710825),(1776,1387141674270367764),(1777,8744801651410431770822),(1780,8302034746649542385821),(1781,8117288054694580748349),(1782,9445881516150320652447),(1783,1153054010859307228),(1788,1013431976714281105),(1793,8818588628804915822788),(1794,1013430876330262687),(1795,136904633532500),(1804,262460819745340580137078677510),(1805,59488916131983744046680402108340305926),(1814,1441221703773904944),(1820,1441185968370737169),(1822,9150598491986426708088),(1823,1720444885033271351),(1827,1013431426018943109),(1833,1396185707164639254),(1834,1143976435209003075),(1837,9445872508952140120269),(1838,37783396506504934216425501),(1839,262474421489161483201370275844),(1840,108203214782563847118413862),(1841,1441185969176043549),(1842,122060220588179),(1845,20771398479259925572409333558976823340),(1846,136351858475049),(1850,116558701961237),(1851,1693419988264558633),(1853,933445177517486532621052477519),(1855,124826203092707527279206455),(1856,1400652473152299037),(1863,11437445230550092947487),(1871,208915598770235),(1872,1441220602986995729),(1874,1387137825308483604),(1876,175930383663135),(1885,1711436585126035507),(1886,2150190453584401461496005454520324),(1902,13134568225872583925796),(1908,1819512527668027438),(1911,13134550211474074664996),(1918,9445881510102470025350),(1924,8560316192426536075462),(1928,9150409306713055330424),(1929,1116978477548609557),(1935,9150598491985956544632),(1937,9335137992517052792977),(1938,9150598493085333971064),(1944,108203030288100962167349295),(1947,13577312604388730724400),(1952,9408956494009484279928),(1953,13577375657532561621039),(1959,2535563671855448907461402672087084),(1963,126456051982423),(1964,9408961006405338521757),(1967,38387453479833145385943057),(1969,13577312605488510992431),(1970,14093884491596093440031),(1971,14093884491596093177907),(1980,38386863039906499495460884),(1982,262463237855265752722788368388),(1989,1121528813467713696),(1999,1085495067840979080),(2000,7748766872050815134043690043424806),(2002,122113314269304002955354144),(2003,14093884496544902553647),(2008,136901412159542),(2010,1139534415614607388),(2022,1396180759362314271),(2028,881482220727887451853708238889),(2032,1153045214564884685),(2033,1459226208289464324),(2035,1441221702901375008),(2036,15089733899766565249030),(2037,13135149190224514719780),(2044,127557309071495),(2053,140203236532439),(2056,208915598762037),(2063,8302021238599640678559),(2071,1153060607929049303),(2075,1148538315798208669),(2080,116560447070262),(2086,1441220604396478512),(2101,59544208847036598541131836),(2102,1148536114761744543),(2103,175929444237329),(2104,136353669906519),(2127,1387177408263913501),(2132,1085494518890553540),(2134,8302034749398522790045),(2135,1387137825576951828),(2139,1148554809278128287),(2140,9445818460806594298029),(2145,4686035995257209094175),(2147,4686035995255330037789),(2150,4686036006804967432262),(2153,1445725305682976790),(2158,4612194984564613259293),(2163,175930249420817),(2169,968375087236694163),(2171,125358553464919),(2175,14020097521898996146268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fa02ec0bd01d5 0xbc338835700ca 0x12d447180e106d2 0x27443688a010092) (w 0x1cf400289e309f6 0x11c4f9801b0096 0x2f4c3038dc68093 0x1de409d80670852)) (q (w 0x1741bb8d950f7a 0x74c1f182af0212 0x37bc2c18f41120e 0x1cf40d180491c7a) (w 0x27443688a010096 0x11c4f984b509f6 0x278c471802f01c2 0x3d7a024c01b000a))) (q (q (w 0x243d287e30cca 0xcd2025c06d0ea2 0xc6c48180bd068e 0x3c444dc8f2507c6) (w 0x175c4d790ad203e 0x26541c184fb13a2 0x144f181c31ef2 0x28ac00d84b506d6)) (q (w 0x1c040108491039a 0x11c4f980490032 0x175c4d7811680cb 0x69420982ae80e7) (w 0x13ec4e88547006a 0x124403281c7117e 0x124010800513c6 0x27cc25a80190e02)))) (q (q (q (w 0xcba010c01b008e 0x3fe448180bd068e 0x27420989950282 0x241c1f182af18c6) (w 0x151c037859d1e82 0x12d401084fb13a2 0x641b5804713e6 0x12400d800513c6)) (q (w 0x86034804a8033 0xd60e68f252159 0x241c3c181271451 0x27cc25a82af006a) (w 0x144f18a2b008e 0x274406c80490036 0x1ba01ac01901d2 0x11c4f982af1e82))) (q (q (w 0x36407489d1006a 0x6600d80490032 0x2c4200dc6c513b1 0x13fc00c80050a0a) (w 0x3982023c031006b 0x299c01f8ebd05ea 0x1f4475040499d4a 0x11c69080188097)) (q (w 0x1be27d89c880cb 0x19344c3829113cd 0x1b1c00c4089800a 0x26e36282268117) (w 0x11c00c808901f6 0xc9a044c08b00ca 0x3ec04d9041019a 0x22c044806100de))))) (q (q (q (q (w 0x22603280470032 0x26e4f086c717ed 0x22600c80050112 0x27644f385310579) (w 0x2764ee89db1386 0x4334531803f0d81 0x271c23f83791542 0x1bd460b89cb1336)) (q (w 0x1b94070837509f6 0x275450f80c0807f 0x1bc01f89bf140a 0x184002809d037e) (w 0x1cec36286c70632 0x641bf833d0de6 0x1404486c7092e 0xfe03280470032))) (q (q (w 0x144e181bf1339 0x377c0028d6e80df 0x18436889f88113 0x395475e409d9bbe) (w 0xbf472f85d10b9a 0x299c01490110d7a 0x14cc5748acd1492 0x5543e987d50a46)) (q (w 0x3840df8bc700b2 0x17c437282dd06ea 0x14cc0244029813a 0xc7c5748acd0a46) (w 0x38402c87d30faa 0x6bc4fd89a71902 0xa439d81a30d8a 0x22404e86e50be2)))) (q (q (q (w 0xb7402383750032 0xa601f80651bbe 0x1266ef86c521ed 0x19416e802900de) (w 0x1404d8019007e 0x22c05440298032 0xa6014800511aa 0x45a01fc4ff0061)) (q (w 0x14202cc07f00f2 0x8dc43783930712 0x42037c3af219a 0x3044ec4079a03e) (w 0x279c18486c5035e 0x27744cf80650052 0x22c4e1806113b6 0x2260238019000a))) (q (q (w 0x148486683b308e1 0x1b1409289d90a5a 0x270c04480cd0992 0x144cf89dd13b6) (w 0x165c045801900c2 0x226032836b008e 0x334362806f138d 0x272c03089c906d6)) (q (w 0x364631898480df 0x734113833d11ee 0x1cec18486c50de6 0xdfc1b5806f13aa) (w 0xa400c808909f6 0xa603280470116 0xa46ef80050035 0x22c024801900ca)))))) (q (q (q (q (q (w 0x6e00c80650052 0x6c4f0808b17ed 0x14588401b800a 0x2c20840298032) (w 0x42e47018f0907e2 0x51c39485ab05d6 0x23e42ff85831b42 0x29144f38fcd0d8a)) (q (w 0x5fc5a987b50b2a 0x12d4555833d130e 0x1841ac8bb70e86 0x646ba86c30036) (w 0x2e01484c7000a 0x10847fc8efd13cd 0x53c18883db0b2a 0x12d436289d903d6))) (q (q (w 0xdac5db87430c2e 0xa426380e90016 0x18400289db1aea 0x3bf2005c01b0032) (w 0x23da014c0e300c6 0x2ef4631838317ca 0x380c20a80288093 0xb2c6ea86ab1bc6)) (q (w 0x1f4c59c83c103c6 0xe343e18a45159a 0x39d47ac88f71b52 0x164c4ea86c50092) (w 0x1847ab8359000a 0xdac08782f90032 0x2c04584b500ca 0xa62014c01b008e)))) (q (q (q (w 0x25d446988f70b02 0x6fc0db8f8b0b6a 0x22c25a8029035e 0x3ec4023801b0032) (w 0x6c1ac81bd0032 0x13ec00540298032 0x1d0c01f40298052 0x2c00d80190052)) (q (w 0xd455580308053 0xa400d8019046a 0x23dc27e88d2808f 0xdac2ca8bb1213e) (w 0x11144e38bc103d6 0x12d43a186c50d86 0x1840028ba9138a 0xa4005801b0d06))) (q (q (w 0xd404587110032 0x110a01ac00b09f6 0x1e7c3b18c651d7a 0x18e0308e068093) (w 0x943f081050789 0x3b74041813b0c76 0x2b3441d87790faa 0x53c18887bb0f7a)) (q (w 0x16dc2f681eb036e 0x33bc448402586d6 0x7ac25a8061106e 0xa403181b30bda) (w 0x1d0c3638bc106d6 0x185c3618005007e 0x6400d800b09f6 0x375441f8fea80cb))))) (q (q (q (q (w 0x92412282cb0092 0x39409b80650f32 0x17b41b58109004a 0x6cc5e088f703d6) (w 0x1b1c36189cb1336 0x1d0c5c990b70c2e 0xd427d803f00c6 0x140058029008e)) (q (w 0x1042002c01b0032 0x86a005c4211ff2 0x4b41854019809a 0x9613f828a8037) (w 0x234c47b84f7115d 0x394c08181528053 0x233201ac7cb000a 0x1442e7403f852e))) (q (q (w 0x87c19740478b9a 0xb4434380468093 0xf635e803d209a 0x1ae435e8fa7008d) (w 0x2662028c6590db2 0x276a031c987002a 0x2792032ca11002a 0x3f62037ca2d002a)) (q (w 0xd2041c6230c4e 0x5448540359856 0x544fb408991f2 0xa407e408b93ae) (w 0x1347be801a8137 0xbe4155838f092a 0x6e06d80e5000a 0x2764ee8015143d)))) (q (q (q (w 0x27e4cf8015137d 0x2861b98aaf1809 0x2a61b3827d1c59 0xc2a04cc5b70131) (w 0x2082055c2fb06c2 0x645a240ad82d2 0x271200cc005071e 0x544ec409b8136)) (q (w 0x142422640af940a 0x32a4348847302f2 0x3d0c33084690726 0x2722059c2d1000a) (w 0x38a05ccae7003a 0x22c41e982250102 0x89467e40c1930e 0x30400e898511ee))) (q (q (w 0x26f416581e30706 0xda44e0906f0622 0x1f7428480310a0e 0x14376887b0ec6) (w 0xf4c40080728183 0x7446a88f9130e 0x48427940738062 0x12644c288f7080a)) (q (w 0x1424018850712e6 0x1cc0df80c08197 0x1436b85090196 0x20425b8d3c80e7) (w 0x1b344b988af07a6 0x141c0398ca905be 0x1ce00285090062 0x30655e801d13c9))))))) (q (q (q (q (q (q (w 0x1f2c1ae801900e5 0x1b5c376887b0ec6 0x2cd412d4019800a 0xf4c2028c8717c2) (w 0x1143668973130a 0x4d47d2810b0012 0x2cc00c80e501b6 0x1f743e58a5510be)) (q (w 0x1bb443d887110f2 0x142401885070dae 0xe44f34019800a 0x11436681e8808b) (w 0xc405c80c10032 0x1434185090a0e 0x396c33780d28033 0x289a039c741014e))) (q (q (w 0x273a053c9e1002a 0x4640e940b3803a 0x1642da807309e2 0x206c7848d890102) (w 0x7420284b507b2 0x141c05983cf0e82 0x1ce00285090062 0x1cc066c6cd12e5)) (q (w 0xc405c80c1000a 0x1400c85090a0e 0x1bb454488708033 0x1894480809d0dba) (w 0x6600280190c52 0x141c02c81771335 0x26ac4cf840517c2 0x354a039c0050226)))) (q (q (q (w 0x2d1458482090ab2 0x295443d87cb071e 0x292c4b540d190e2 0x4406a82bf06b6) (w 0x2a344c288f7012a 0x2f8463e81c717ba 0x20402c88af127e 0x321c1eb81811a7a)) (q (w 0xc405c8405003a 0x1436b85090a0e 0x11403980190bce 0x1200cc005002a) (w 0x33400240d38a12 0x16a00cc01913ca 0x140400c405ba06e 0x2e40184019800a))) (q (q (w 0x1405cc5090a0e 0x6fc0e3802881ab 0x741b38095036e 0x142428380310072) (w 0x6400280150dba 0x741f789848033 0xf4c28485070062 0x3540028019080a)) (q (w 0x142406080308033 0x1427080190053 0x47400280cd0033 0xd200cc0050032) (w 0xc6408982f90ec6 0x179c3008082806b 0x21cc0688035106e 0xab201ac40510f6))))) (q (q (q (q (w 0x142401885f9003a 0x1b7401a85070dda 0x11400c80d5000a 0xd6002801509c2) (w 0x3aa479182dd139d 0x22bc04d8fb503a2 0x398c27088d3138a 0xab201cc3951c72)) (q (w 0x1f5c57086ed0bf2 0x2e400e80cb0072 0x1b5c28485070062 0xd42708019000a) (w 0x13840028015008a 0x6600284e10052 0x6408e8005019a 0x14044804019800a))) (q (q (w 0xd600b87b68053 0x3e82041c5070009 0x1b64332820d0726 0x13c09d40958be6) (w 0x11c3ab87150042 0x14414d87e304aa 0xf1435c86bd05fa 0x5ac0d080ab1382)) (q (w 0xda40df84591142 0x1d8c3bd87dd01c2 0x29540a28ae910f6 0x1436c86ed10e2) (w 0x1c7435a882c809f 0xe3c0a2848308f6 0x2cc3a08ab68157 0x19640188fb50173)))) (q (q (q (w 0x3ba400484c30156 0xaac646804d06b6 0xe3c054801b1bc2 0x1f2c3ee887905f2) (w 0x514574887b0ec6 0x1bb44388a5509c2 0xff200dc0050db2 0x1360238e1b0cc6)) (q (w 0x4541ca82770171 0xc2c011835b0276 0x21ec3b1877b061a 0x1436c86ed10e2) (w 0xe000800309c2 0x1e443d487ef0099 0x7404d40238f42 0xc0db804d838e))) (q (q (w 0x470c80230d7a 0x1ea43ab8fb515d2 0x51443d876306ba 0x1bb44388a5509c2) (w 0x1c3a001c0050db2 0xd6c3a0801d14e2 0x7d402883110166 0x1d543c58003050a)) (q (w 0x2954270814515d2 0x21ec3b1835d10e2 0x3ed400286d90dda 0x63c654804c8007) (w 0x1d8c0188003215e 0x1436c86ed10f6 0xe270804f0036 0x84a026c43713d1)))))) (q (q (q (q (q (w 0x11ea028c121039a 0x305c7b2856f06ce 0x37c1ad8ab5139e 0x271c02888f7072a) (w 0x3ed4366898511a6 0x1f742e58003009a 0x29540a28ae910f6 0x1436c86ed10e2)) (q (w 0xe270804f0036 0x111c1f0864103ad 0x1d0481780f50022 0x40188fb50166) (w 0x8c3f388510cb2 0x36dc3d487ab008e 0x2ba443d876306ba 0x21c452a84e1028a))) (q (q (w 0x16dc00286d90dda 0x3bbc7f185c08003 0x16dc77483070fce 0x261402888f68047) (w 0xfe7da86cd007e 0x37c01f824b1389 0xc00080e50046 0x21cc41b887b0fba)) (q (w 0x1bb44388a55028a 0x13c00d80050db2 0x600c80d309c2 0x36ac2b887eb1045) (w 0x1ad437d85cd08ee 0xe4c38c871d1952 0x295457486650536 0x1436c86ed10e2)))) (q (q (q (w 0xc28380008007 0x1400c80d309c2 0x140436689c28003 0x140008507000a) (w 0x904097876c8003 0x744e384b50292 0x34c2e580310166 0x17bc2f585e70e22)) (q (w 0x141c00c80050002 0x140427a401b800a 0x17ac00d802395de 0x600c80050002) (w 0x6e4cf801d1335 0x1428085071346 0x1af40358488807f 0xda40df816b06e2))) (q (q (w 0x21ec3b1877b01c2 0x17cc376887115d2 0x234a026c0050db2 0x7401c88f7032a) (w 0x1343ee80311f6a 0x21ec3e5802d0052 0x21c45748a55012a 0x1b6401f85f30dda)) (q (w 0x8c0028507000a 0x33841cc4023800a 0xf4476e845119ae 0x8c0f589a50dfe) (w 0x21ec3b1879f007e 0x295404a8873106e 0x17cc376887115d2 0x428380050db2))))) (q (q (q (q (w 0x1400c80d3007e 0x27dc00e89d48003 0x1b3401a4019802a 0x428380050032) (w 0x52a000c00501a6 0x472011c19d17f2 0x27d400289d3003a 0x14283800101a6)) (q (w 0x239c00a88d48003 0xa600b89d4802b 0x292443d87630141 0x2cd40c4402d90e6) (w 0x27242be8882806b 0xe646d88ff13b6 0x276a01fc01d1add 0xd447b402b8056))) (q (q (w 0x7464384050932 0x38144198010809f 0x33aa028c547055e 0x9c2035c5bf0c76) (w 0x25600286310bea 0x26e4c3801d1309 0xd74016803d0615 0x1d8c3ee836b054e)) (q (w 0x40444388ae910f6 0x142f788731492 0x1460e68050807b 0x12050c38308e9) (w 0x1a2402b40a98a02 0x31d41ca89110d0a 0x1436b836b036e 0x1444e140ab8dea)))) (q (q (q (w 0xf4c02788f90c9a 0x2ac01c804f81b2 0x38407480a90002 0x41ac05740398d06) (w 0x151c5a884df189e 0xe400a80190052 0x41b580d3000a 0x38407480d90152)) (q (w 0x159c2b7805e8073 0x1f5431182511492 0x6dc06f8c75072a 0x1b5c07080e906d6) (w 0x2722055c6f5000a 0x13c47f88db00a2 0x62c671404f81b2 0x29c2a389e7055e))) (q (q (w 0x2ac00a80190052 0x140398039009e 0x36405480d30002 0x23e201cc0e101d2) (w 0x36400e864d00a2 0x48440b80b6809f 0x23dc4c281cd00e7 0xec46989c30932)) (q (w 0x384002804f0173 0x2a4074801b0156 0x1762027c00101a6 0xf6c67185eb16ae) (w 0x2d4426f818b015e 0xa42a389e7055e 0xe402780150032 0x41b580d3000a)))))))) (q (q (q (q (q (q (q (w 0x38407480d90152 0x17a01cc0d30062 0x15bc2838a490036 0x19b43ea86230ace) (w 0xdac00280df18ea 0x12d47cf8078809f 0x381402c8745017a 0x1440e680f10046)) (q (w 0x7446a88f90a8e 0x1c4438086eb0172 0x20c002804f0047 0xbdc2dc80ba80a3) (w 0x29545668a490622 0x1f5422a819f0ace 0x19b40d090c30fa6 0xdac06f8c75072a))) (q (q (w 0x6fc37a80050dae 0xfe054803e80bf 0xcea03cc1910a35 0x21419b82eb0706) (w 0x16b4112801100f2 0xe4028836b037e 0x1400080d30152 0x65c4c0833a80f3)) (q (w 0x3e7c2ef807f0d32 0x35241e985ab00f2 0xfc04a89e1096a 0x7447c802b044a) (w 0x6fc0e1809b00be 0x144041801b06d6 0x1400080d30072 0x65c19b40798152)))) (q (q (q (w 0x441c18f9f00fe 0x1b5c2ac857704a2 0x14e40134085800a 0x35240428079004f) (w 0x89401f809513c2 0x26c37a802b07a6 0x23e41b581bf0386 0x34c028805f003a)) (q (w 0xe405480830036 0xe2403a402b8002 0x264291853310e2 0x17ac2d386ed137a) (w 0x1bd400286d706d6 0x6c00e802b1ade 0x6fc0e189010106 0xdac01c80d300a2))) (q (q (w 0x273a015c0a90002 0x271c2148095017a 0x2dc02184a907ce 0x2a440908059022e) (w 0x126447b80fb1cca 0x57404d802b1386 0x17c1b581bf0386 0x20c00d80d300a2)) (q (w 0xc400080390152 0x17fc013402b81a6 0x9e05e86d119c6 0x2342ec80f91161) (w 0xdac00286310bea 0x1b44057403f803a 0xfe1e9803f0087 0x744f080390002))))) (q (q (q (q (w 0x1401580d30116 0x207401e40518152 0x1944b885ef0dda 0x160c01389e100a2) (w 0x41b587010112 0x22c00e89e70072 0x2a4015800501a6 0x2c1f1818a807b)) (q (w 0x1b442ff80270192 0x2e00e80bd096a 0xc2c013c6bd008d 0xe1c3b18ae905ea) (w 0xb429185330546 0x397443f887b10e2 0x25c42f786ed006e 0x2c4f0805100ca))) (q (q (w 0x279c01e82bf00c6 0x41b58701003a 0x22c04f809d0072 0x1406980a90056) (w 0x5c4b34037837e 0xac0028037007b 0x2c01f89e0806f 0x23e40db839b00c6)) (q (w 0x279c002836b00b6 0x9a01fc01d0e02 0xa9c574830b0d0e 0xb416883870ec6) (w 0x26f443d887310e2 0x25c42f786ed10fe 0x2c4f0803f00ca 0x23e40db839b00c6)))) (q (q (q (w 0x1c0400e89e700b6 0xf4002809d06d6 0xac0458037002a 0x1406980a90072) (w 0xad46b7400b8002 0x400e80050dae 0xc02640158016 0x6c06589c90be6)) (q (w 0x17c4808597000a 0x6fc0e180830036 0x13a001c36b01c2 0x20c00d80b90156) (w 0x2c2cb80050006 0xc2001c0150002 0x1400180158a12 0xd5c00840038152))) (q (q (w 0x160c0e283ad1fc2 0x141c02280290e7a 0x1b4415a80ae8037 0x6c00c80291666) (w 0x2242cb86eb0a0e 0x29c0058001000a 0x2eba00dc0050006 0xad435989710142)) (q (w 0xdac0db80af03d6 0x11400c80290da2 0x1405385970a0e 0xc00580010036) (w 0x146ef80428033 0x2c00085070052 0x5400c80050006 0x60028501000a)))))) (q (q (q (q (q (w 0xf4c64384050069 0x87c1db40038afa 0x1687980d70662 0x1b3a005c0010da5) (w 0x2cc4f040158002 0x6e7408db88033 0x109a013c0010da9 0x1f408b402b83b6)) (q (w 0x4518402d80ee 0xde0008316806b 0x339201cc00103e5 0x41bd403d8002) (w 0x10e0008a72807f 0x2b6a023c0010251 0x4181404d8002 0x1460008b2e809f))) (q (q (w 0x2eca02cc00101dd 0x4079405b8002 0x18e00081fa80bf 0xce2009c0010025) (w 0x40fb40658002 0xce000803280eb 0x48a03bc00104cd 0x33c0c640018002)) (q (w 0x3d3c23c877f0146 0x17140dc83450f52 0x1484296836d06be 0xd7c1b685bc80f3) (w 0x1f63338a1d14ee 0xe3c06f8aa31d1d 0x1f2c02083c28107 0x20c604889b0fba)))) (q (q (q (w 0x198c3d78431068a 0xe3c10886e70cca 0x1e2020c52d0a42 0x439c1e28093082e) (w 0x3fa203cc52d038e 0x1d3c23c813b042e 0x29145278777191a 0x79c03c87d30fae)) (q (w 0x16b40e68907020e 0x1b9c28e852d09a6 0x71c0ae8a17071e 0x16449d802a8107) (w 0xbc0be402b80be 0x54514408591c6 0x17e02f81168113 0x32c2046c54d0329))) (q (q (w 0x217c01240958dc6 0xb1461d847b0f8e 0x372435c856f1b52 0x6dc1c786e31712) (w 0x9632c81070456 0xe3c52281e502dd 0x73c25082cc8133 0x24dc45f82cb0dfa)) (q (w 0x2340178ab3167e 0x27e6258a28813b 0x27ca014c02913a1 0x734483408b8116) (w 0x28607f8107049e 0xf1c004806d0275 0x323435c8b690f52 0x291452487770642))))) (q (q (q (q (w 0x1f543eb8215042e 0xb7c1e48bbf0fa6 0x28e37381c703ce 0x29e4f1801713cd) (w 0x972054c5070051 0x205c00840ab82e2 0x45c0e6883300ee 0x463d9857b1886)) (q (w 0xc203bc2dd1d51 0xe5404340b38a0a 0x2ed424c40878706 0x13c48640b78ab2) (w 0x1b8c4ca4007800e 0x9c641404f8dae 0x9c4e840318062 0x2aec16780568177))) (q (q (w 0xc605980308193 0xcc408b803502a1 0x40328121009a 0x45c0318036806b) (w 0x8842d0405b80b6 0x16602c805e8197 0x9ca018c03d0061 0x50a02fc6590422)) (q (w 0x2764018800b0a0e 0x5ec27840cd8016 0x10140ad860701da 0xffc72340cf896a) (w 0x37a411681171b12 0x1ecc25a81cd009a 0xf450040d18016 0x342066c00b019a)))) (q (q (q (w 0x140406640d38c0e 0x280436390f681ab 0x33600580cd01aa 0x1f455d85eb00d5) (w 0x2874666847d0ace 0x20dc1ca88a314ee 0x1f7467c887114aa 0x21cc5248d8110f6)) (q (w 0x33437a86d70dda 0xc400a80c080d7 0x71c16d8b3e80fb 0x141c00e803a8183) (w 0x1f603e803b8062 0xc400e801513a5 0x1c3d240d78a0e 0x32a467f806b199a))) (q (q (w 0x295443d87dd036e 0x21cc5248d8110e2 0x33437a86d70dda 0x2f1c16581de800f) (w 0x2e403280011cca 0x7436b809b016e 0xfc01b406b8062 0x77c08b822f00c6)) (q (w 0x46c002403f80b2 0x1aa01fc059007e 0x295443d87dd0a0e 0x1c36b86ed10e2) (w 0x1ae03e890101ae 0x2e447b836f0325 0x141c05bc031003a 0x1b5c376887b0fba))))))) (q (q (q (q (q (q (w 0x1f4480800700d6 0x33c4e4400781ae 0xc4283801d0136 0x1f406680070bd6) (w 0x194388803e800f 0x270a01fc0310002 0x1c283806b804e 0x1f600a89e4800f)) (q (w 0x1c01885070031 0x165c00a809e800f 0x60a00cc031000e 0x2d9424e835b027a) (w 0x37bc317829d0ab2 0x1114219854b0266 0x7437a87010e22 0x2c05e8031096a))) (q (q (w 0x13c402381dc8137 0x42a4065893b1b12 0x74076840507b2 0x2c05e84b50056) (w 0x1c1431d80928173 0x1dcc5248a550197 0x14206bc6f50eea 0x241ed8261106a)) (q (w 0x19c034806d14a6 0x2605e83190226 0xf1c02887c10e9d 0x2409d84d501ce) (w 0x1ea43d2878d01ae 0x22fc04190c306da 0x285c18c81130222 0x16dc05e838f096a)))) (q (q (q (w 0x21405c8a0d0452 0x1bd4018801d13a2 0x1b8c483810703ce 0x4f46f54009811e) (w 0x167c2d18251093a 0x24028c0310ab2 0x241c04781070136 0x12d4015838f0dc6)) (q (w 0x274404280b9017a 0x2637a8031003a 0x24034c57d01a1 0x744e88085017a) (w 0x226c06540098062 0x1f2c020806d9492 0x165c74782a90f86 0xc6408986f50062))) (q (q (w 0x2dbc09d4041871e 0x12741ad8773027a 0x11942ac8251149e 0xfc4784806719a6) (w 0x3b420283d92152 0x79c0208a0d0c0e 0x241c04781070a16 0x12d450b86e30dea)) (q (w 0x744e88085071e 0x10600580090062 0x22fc52287d30181 0x8440ea80ff063a) (w 0x45c6ed869d016a 0x7340688de9141a 0x15f43d980d3009a 0xe3c04280090082))))) (q (q (q (q (w 0xc400e89d1096a 0xf400c80cd000e 0x2f8c00281168013 0x16000805900ca) (w 0x147466281ed0e09 0x28d42ac85670b56 0x1f4c3ea8a551492 0x22fc16d8e3900ae)) (q (w 0xc44db827503a2 0xe5437a850b0dbe 0xc44678f1e8083 0x2b426980c4809b) (w 0x38e43eb87770a5a 0x331473587048107 0x292451a85670106 0x1f54106866314aa))) (q (q (w 0x38e459280570fa6 0x37e445f807105b6 0x399408b801f009a 0x27444db85971b2e) (w 0x142c36f8031004e 0x162026c3950dea 0x40404b805100a6 0x1fec3d288bf0596)) (q (w 0x20dc7f38e391d52 0x226c449835f0fba 0xeec2d1871b04a2 0xe54020804d0ab2) (w 0x27444db86f50a16 0x16dc36f8031004e 0xc425a80cf141a 0x64066808f007e)))) (q (q (q (w 0x241c00489951202 0x14c405d4041800e 0x238c026c1b1218e 0x6400389070082) (w 0x15f40394041807a 0x5b40184053839a 0x1c0048041007a 0x29246c080928013)) (q (w 0x1e43e987d514aa 0x26c0288111117e 0x12d405c802b141a 0x5744db8a170dea) (w 0x13c08381e7073a 0x9c4e8852d132a 0x1062f380cd0062 0x334c2ac84d31691))) (q (q (w 0x17b450683d900ce 0x242f380cd0082 0x41c018802713a2 0x23c00c8907132a) (w 0x35140104041800e 0xd3407b40219c7e 0x32202bc00b07e2 0x159c02b844717da)) (q (w 0x6a42d680210ade 0x10a4213840707fe 0xc40f3802700ce 0x1bd41ce810700a2) (w 0x1f0c3e5806c8043 0x8409d83c70e9e 0x35c0288111117e 0x2e40158a0d0136)))))) (q (q (q (q (q (w 0x26dc50b86f5096a 0xe74018802713a2 0x13c483810703ce 0x26540478a9d06da) (w 0x36e2010c0cd0bce 0x1f4c3e581e10476 0x156471f8a4f1136 0x842f68a0d19a6)) (q (w 0x2400c80cd0082 0x1c4838995020e 0x17b40678a0c8043 0x3340048021007e) (w 0x9c03480070062 0x2600485e70062 0x86471804d120d 0x944299852317f9))) (q (q (w 0xdbc1c78a9d1a62 0x1bd40188597005e 0x13c47189b7142e 0x840c38899132a) (w 0x6400380310012 0xf44f14009807a 0x2600480070033 0x1c004803d1445)) (q (w 0x2ea004c501000f 0xf4004800709f6 0x2af2004c05f000f 0x1362010c015004e) (w 0xf1c1ed856f02be 0x86440384230512 0x224c65183970f12 0xb641158c371136)))) (q (q (q (w 0x41c06f8025096e 0x23c45f893703c2 0x285c04e8ab3120e 0x744e88597013e) (w 0x85450085b70062 0x1c1c7865904ca 0x3d9c04c40258016 0x1c01287d314aa)) (q (w 0x434c5594025871e 0x41c66989370ab2 0x2cd44838d7d0057 0x1014643800307a6) (w 0xc400e8025141a 0x844ca8113000e 0xac21340258016 0x321c0018181120e))) (q (q (w 0x179c2f48a0d080a 0x28040038031004a 0xe0058021132a 0x2cfc483808d005d) (w 0x1c16e803100ee 0x1d6403d8430804b 0x83c35e856f0ace 0x1c05580950626)) (q (w 0x2efc5e584948057 0xbc07f8a61034e 0x15f404684f311c6 0x3234682802b120e) (w 0x295441b879b0eee 0x1f4c3ea87d7148a 0x7420289d1004a 0x280402781130062))))) (q (q (q (q (w 0x283416e838f142e 0x26540038c8f0012 0x8404f80030016 0xec001c0310b2e) (w 0x9c12189848013 0x21cc330835f06da 0x1bb4346828f1cf6 0x24044c58c5916aa)) (q (w 0x1bd408980070d06 0xc02780090016 0x2140e882748013 0x1d14018801d13a2) (w 0x1c4400386830e02 0x960038ab3117e 0x2da487f8e9f0335 0x1f5452a8a49189a))) (q (q (w 0x1c31886f50fa6 0xe3c01389d1004a 0x245008a17132a 0x2c089804f0006) (w 0x2601080428007 0x32ec46c824311a5 0x21cc732883700b6 0x19841ad835f06da)) (q (w 0x1bb472e85590ade 0x1a0c50e8a771222 0x1b5c3808013000e 0xe54013800100ca) (w 0x19f419740218016 0x31741208225080a 0x1a0c01887110bce 0x960058065000e)))) (q (q (q (w 0x39ec7a18f4f0045 0x35431882c121fe 0x217c67c8cbb16d2 0x21e43ee88371492) (w 0x1bb4010887b10e6 0x4c0038031004a 0x1bd438083191202 0x2c00180090dae)) (q (w 0x23f402988d88043 0x240401880b70486 0x8e46078ca90632 0xb7443f835f06de) (w 0x4c43d87dd1fce 0x21cc41b8cbb0006 0x2438086d71cee 0x2c0038021191e))) (q (q (w 0x14006805a8043 0xd6c1b788e3006a 0x194000808716ca 0x1bd400986830e22) (w 0x2c0038a010c62 0x3d0c79b8f4e800b 0x1f64524885f21fe 0x14c48380770faa)) (q (w 0x744e890dd11c6 0x142c64789b70062 0xb7466886f50026 0x1c5008631000a) (w 0x240400480210016 0xe01e80030632 0x90c035400580fa 0x39ec330835f06da))))))))) (q (q (q (q (q (q (w 0x1bb4346828f10e6 0x27744cf86d70bea 0x1c00286310dea 0x64005800313b2) (w 0x1e2c01c40038006 0x140400140058eaa 0x1c8388002800f 0x205c6cc4003804e)) (q (w 0xf400140078016 0x280428080ae8007 0x1ba004c0030016 0x2a428080030d9a) (w 0x2a2006c0890006 0x1f3a00cc003004e 0x14f4378401d804e 0x6ac6fc80c7000e))) (q (q (w 0x24dc0ea81d1096e 0x78405182cb117e 0xa450b8113071a 0x2654050857b004e) (w 0x7404580bf1446 0x3400c89e31456 0x147475d40078006 0x29145248df91b52)) (q (w 0x28c3e987d5117e 0x88c483838d000e 0x15ec0508a230c62 0x44c00e808b017e) (w 0xa44f18a2b142e 0x644ca86e7004e 0x1e0018009001a 0x1ab4164829d0185)))) (q (q (q (w 0x20402e82ef15ee 0x2c25a80bd03a6 0xbac11980a48043 0x310c0ec8ded03b6) (w 0x3c2410584070042 0x2f439e84b50562 0x3762010c00b0af6 0x20e473f8f31000a)) (q (w 0x132c440888715d2 0x247c20e870d07be 0x8451185e90c62 0xdbc29887cf0116) (w 0x1c471802f1e26 0x16dc2e580270052 0x285c004800d0e02 0x265437389e31456))) (q (q (w 0xa2003c0030032 0xc00384fb004e 0x1941d58048800f 0x18c5f1826c8013) (w 0xc515806500ea 0x16402380368043 0x2f8c61a80b28047 0x28ac0138029014e)) (q (w 0x9600180070032 0xa1c00282f51ec5 0x58c0b285c1027e 0x1e1441c885f087e) (w 0x2234443888907ba 0x17a4318870d083a 0x26dc50b80131446 0x35744838a010b6e))))) (q (q (q (q (w 0x238c298836f1e26 0x19400080210046 0x2405380151452 0x6451580270052) (w 0xc012801f000e 0x70405940018016 0xa403f80bd0066 0x28ac01380a700ca)) (q (w 0x40128019000e 0x9c01484fb0006 0xc02240018006 0x9c00b40058a02) (w 0x402c0454005800a 0x45068a2b003a 0x1e001800513c6 0x401384fb1771))) (q (q (w 0x601e8005000e 0xc013803d0051 0x17c403089f8800b 0x2c0008c8f0bee) (w 0x9c4b38a2a800f 0xb6c02540038006 0x241c42988bf00e2 0xdbc2f682110036)) (q (w 0x33dc471809f141a 0x280405f81670e7a 0x2c0008597002e 0x402c5064009804e) (w 0x2451180ab0422 0x4e0138001002e 0x238c0098011120d 0x343188e6d21ba)))) (q (q (q (w 0x28044ca80091446 0x1400180170062 0x2600580270002 0x2c4048802d00a9) (w 0x82c118906d03a6 0x70439e824104d2 0x45c25a80cf017e 0xc2bd8d971cca)) (q (w 0x312006c0010062 0xa9443184d50ef6 0x1f7c39886570566 0x7c13590e70706) (w 0x399408b863105ba 0x14000857b1b2e 0x319417a82b28023 0x217c03d8e9f09ce))) (q (q (w 0x1f6441b8a490f36 0x18c400387d50fae 0x4400280010b6e 0x391c6fc88bf00e2) (w 0x26dc50b8a0d0482 0x15ec6cb8e65022e 0x43744718053120e 0x5c5118a010c62)) (q (w 0x9c0058001000a 0x34007809f2016 0x5c01885970012 0x601380010006) (w 0x5c0008cfb0009 0x1e80270006 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h28 h32 h44 h64 h76 h100 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,Z4145,Z928,Z928⟩,(R u100 Z1797 100),(R u100 Z2676 100)⟩,⟨⟨(R u100 Z186 100),Z3873,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1079 21),(R u101 Z1985 101),Z2858⟩,⟨⟨(R u12 Z513 12),Z3975,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u57 Z1251 57),(R u44 (R u12 Z2233 12) 44),Z3158⟩,⟨⟨Z721,Z4051,Z721,Z721⟩,Z1546,Z2417,Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z4161,Z969,Z969⟩,(R (R u100 Z1865 100) u108 108),Z2700⟩,⟨⟨(R Z298 u69 69),Z3898,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1130 21),(R u100 Z2044 100),Z2905⟩,⟨⟨Z557,Z3996,Z557,Z557⟩,(R Z1364 u28 28),Z2335,Z3237⟩,⟨⟨Z768,Z4084,Z768,Z768⟩,Z1579,Z2469,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),(R u101 Z1898 101),Z2777⟩,⟨⟨Z401,Z3916,Z401,Z401⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,(R (R Z1441 u76 76) u96 96),Z2365,Z3304⟩,⟨⟨(R u12 Z790 12),Z4102,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u32 (R Z1627 u28 28) 32),(R Z2563 u58 58),Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1040,(R u101 Z1936 101),Z2815⟩,⟨⟨(R u12 Z471 12),Z3957,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1205,Z2170,(R u57 Z3011 57)⟩,⟨⟨Z687,Z4032,Z687,Z687⟩,Z1506,Z2391,Z3337⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4129,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1734 u36 36),(R (R Z2644 u113 113) u123 123),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z936,Z4149,Z936,Z936⟩,(R u100 Z1801 100),Z2680⟩,⟨⟨Z262,Z3877,Z262,Z262⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z2872⟩,⟨⟨(R u12 Z519 12),Z3979,(R u12 Z519 12),(R u12 Z519 12)⟩,(R (R Z1310 u28 28) u58 58),(R u44 (R u12 Z2242 12) 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z736,Z4056,Z736,Z736⟩,(R u32 Z1557 32),Z2424,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z4165,Z980,Z980⟩,(R (R u100 Z1870 100) u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z333,Z3902,Z333,Z333⟩,(R u21 Z1140 21),(R u100 Z2048 100),Z2909⟩,⟨⟨(R Z562 u76 76),Z4000,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1373,Z2343,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z773,Z4088,Z773,Z773⟩,Z1596,Z2477,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3791,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1015 u28 28),(R u37 Z1906 37),Z2793⟩,⟨⟨Z405,Z3943,Z405,Z405⟩,(R u85 Z1171 85),(R u44 Z2118 44),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z645,Z4018,Z645,Z645⟩,Z1447,Z2369,(R Z3314 u96 96)⟩,⟨⟨(R u32 (R u12 Z796 12) 32),Z4117,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2590 u113 113),Z3578⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3837,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z2832⟩,⟨⟨(R u12 Z475 12),Z3961,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1220,Z2196,(R u57 Z3015 57)⟩,⟨⟨Z700,Z4037,Z700,Z700⟩,(R u32 Z1512 32),Z2399,Z3357⟩,⟨⟨Z897,Z4133,Z897,Z897⟩,(R u100 Z1752 100),Z2648,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z4153,Z945,Z945⟩,Z1817,(R u100 Z2685 100)⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,(R u85 Z1103 85),Z2009,(R Z2884 u64 64)⟩,⟨⟨Z524,Z3983,Z524,Z524⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2281 37),Z3211⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,(R u32 Z1561 32),Z2428,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u37 (R Z1888 u5 5) 37),Z2764⟩,⟨⟨(R Z352 u69 69),Z3908,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1144 21),Z2052,(R u57 Z2920 57)⟩,⟨⟨(R u12 Z570 12),Z4004,(R u12 Z570 12),(R u12 Z570 12)⟩,(R (R Z1390 u89 89) u123 123),Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u12 Z778 12),Z4094,(R u12 Z778 12),(R u12 Z778 12)⟩,(R Z1600 u96 96),Z2485,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u37 Z1911 37),Z2802⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1191 32),(R u44 Z2128 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z651,Z4024,Z651,Z651⟩,Z1470,Z2375,Z3321⟩,⟨⟨Z818,Z4121,Z818,Z818⟩,(R u37 (R u1 Z1672 1) 37),Z2618,Z3610⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3858,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1065 85),(R u37 Z1959 37),Z2840⟩,⟨⟨Z492,Z3965,Z492,Z492⟩,(R Z1229 u96 96),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u122 Z3093 122)⟩,⟨⟨Z706,Z4042,Z706,Z706⟩,Z1517,Z2404,Z3428⟩,⟨⟨Z903,Z4137,Z903,Z903⟩,Z1763,Z2654,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z4157,Z957,Z957⟩,(R u100 Z1851 100),Z2691⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,(R u85 Z1108 85),Z2025,Z2894⟩,⟨⟨Z551,Z3990,Z551,Z551⟩,Z1341,(R u101 Z2317 101),(R Z3233 u64 64)⟩,⟨⟨Z762,Z4064,Z762,Z762⟩,Z1569,Z2437,Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u101 Z1892 101),Z2768⟩,⟨⟨Z374,Z3912,Z374,Z374⟩,(R u85 Z1157 85),(R u100 Z2056 100),(R u57 Z2925 57)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4010,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1422,Z2356,Z3295⟩,⟨⟨(R u32 Z785 32),Z4098,(R u32 Z785 32),(R u32 Z785 32)⟩,(R Z1604 u96 96),Z2554,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1036,(R u101 Z1932 101),Z2811⟩,⟨⟨Z459,Z3953,Z459,Z459⟩,(R u32 Z1197 32),(R Z2142 u58 58),(R u57 Z3001 57)⟩,⟨⟨(R Z666 u69 69),Z4028,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1496 u89 89) u125 125),Z2382,Z3327⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4125,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3617⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3862,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),Z2852⟩,⟨⟨(R Z506 u76 76),Z3971,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u57 Z1239 57),(R u44 Z2226 44),(R u57 Z3112 57)⟩,⟨⟨Z715,Z4046,Z715,Z715⟩,Z1525,Z2413,Z3437⟩,⟨⟨Z921,Z4141,Z921,Z921⟩,Z1784,Z2662,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z4146,Z930,Z930⟩,(R u100 Z1798 100),Z2677⟩,⟨⟨(R Z188 u76 76),Z3874,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z2859⟩,⟨⟨(R u12 Z515 12),Z3976,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1256,(R u44 Z2235 44),Z3178⟩,⟨⟨Z722,Z4052,Z722,Z722⟩,Z1553,Z2418,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,Z4162,Z970,Z970⟩,(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z309,Z3899,Z309,Z309⟩,(R u21 Z1131 21),Z2045,Z2906⟩,⟨⟨Z558,Z3997,Z558,Z558⟩,(R Z1365 u28 28),Z2339,Z3245⟩,⟨⟨Z770,Z4085,Z770,Z770⟩,Z1591,Z2471,Z3519⟩⟩,⟨⟨⟨Z87,Z3786,Z87,Z87⟩,(R Z1011 u28 28),(R u101 Z1901 101),Z2790⟩,⟨⟨Z402,Z3917,Z402,Z402⟩,(R u85 Z1168 85),(R u57 Z2083 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z640 u5 5),Z4015,(R Z640 u5 5),(R Z640 u5 5)⟩,(R (R Z1443 u76 76) u96 96),Z2366,Z3307⟩,⟨⟨(R u32 Z791 32),Z4114,(R u32 Z791 32),(R u32 Z791 32)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2565 u58 58),Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1041,(R u101 Z1937 101),Z2823⟩,⟨⟨(R u12 Z472 12),Z3958,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1214,(R u44 Z2171 44),(R u57 Z3012 57)⟩,⟨⟨Z694,Z4033,Z694,Z694⟩,Z1507,Z2392,Z3339⟩,⟨⟨Z883,Z4130,Z883,Z883⟩,(R u100 Z1749 100),(R Z2645 u123 123),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z4150,Z941,Z941⟩,Z1808,(R u100 Z2681 100)⟩,⟨⟨(R Z270 u5 5),Z3878,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R Z2880 u64 64)⟩,⟨⟨(R u12 Z520 12),Z3980,(R u12 Z520 12),(R u12 Z520 12)⟩,(R (R Z1311 u28 28) u58 58),(R u44 (R Z2244 u36 36) 44),(R Z3183 u58 58)⟩,⟨⟨Z747,Z4057,Z747,Z747⟩,(R u32 Z1558 32),Z2425,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,Z4166,Z982,Z982⟩,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z334,Z3904,Z334,Z334⟩,(R u21 Z1141 21),(R u100 Z2049 100),Z2910⟩,⟨⟨(R Z563 u76 76),Z4001,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1375,Z2345,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z774,Z4089,Z774,Z774⟩,Z1597,(R Z2482 u108 108),Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3792,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1020,(R u37 Z1907 37),Z2795⟩,⟨⟨Z406,Z3944,Z406,Z406⟩,Z1182,(R u44 Z2119 44),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z647,Z4020,Z647,Z647⟩,(R u21 Z1449 21),Z2370,(R Z3316 u96 96)⟩,⟨⟨Z805,Z4118,Z805,Z805⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2594,Z3579⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3840,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1061 85),(R u101 Z1941 101),Z2837⟩,⟨⟨Z478,Z3962,Z478,Z478⟩,Z1221,Z2214,Z3052⟩,⟨⟨Z701,Z4039,Z701,Z701⟩,(R u32 Z1513 32),Z2400,Z3378⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,(R u100 Z1753 100),Z2649,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z946,Z4154,Z946,Z946⟩,(R u100 Z1845 100),Z2686⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,(R u85 Z1104 85),Z2011,(R Z2885 u64 64)⟩,⟨⟨Z531,Z3984,Z531,Z531⟩,Z1325,(R u37 Z2285 37),Z3227⟩,⟨⟨Z753,Z4061,Z753,Z753⟩,(R u32 Z1562 32),Z2432,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,(R u101 Z1889 101),Z2765⟩,⟨⟨Z353,Z3909,Z353,Z353⟩,(R u21 Z1145 21),Z2053,(R u57 Z2922 57)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4007,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R (R Z1391 u89 89) u123 123),Z2349,Z3291⟩,⟨⟨(R u32 Z780 32),Z4095,(R u32 Z780 32),(R u32 Z780 32)⟩,(R Z1601 u96 96),(R Z2486 u108 108),Z3557⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1024,(R u37 Z1912 37),Z2803⟩,⟨⟨(R u65 Z437 65),Z3950,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1192,(R u44 Z2130 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z656,Z4025,Z656,Z656⟩,(R u85 Z1475 85),Z2378,Z3322⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z4122,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,(R u37 (R u1 Z1677 1) 37),Z2619,Z3614⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3859,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z2841⟩,⟨⟨Z502,Z3967,Z502,Z502⟩,(R Z1230 u96 96),(R (R Z2221 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z710,Z4043,Z710,Z710⟩,Z1518,Z2409,Z3432⟩,⟨⟨Z904,Z4138,Z904,Z904⟩,Z1765,Z2656,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z959,Z4158,Z959,Z959⟩,(R u100 Z1854 100),(R u100 Z2692 100)⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,(R u85 Z1109 85),(R Z2033 u36 36),Z2896⟩,⟨⟨Z554,Z3991,Z554,Z554⟩,Z1358,(R (R Z2325 u105 105) u125 125),(R Z3234 u64 64)⟩,⟨⟨Z763,Z4081,Z763,Z763⟩,Z1571,(R u44 Z2448 44),Z3510⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,Z996,(R u101 Z1894 101),Z2770⟩,⟨⟨Z392,Z3913,Z392,Z392⟩,(R u85 Z1158 85),Z2057,(R u57 Z2926 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4011,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1424,Z2358,Z3296⟩,⟨⟨(R u32 Z787 32),Z4099,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u32 Z1608 32),Z2557,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,(R u101 Z1933 101),Z2812⟩,⟨⟨(R u12 Z462 12),Z3954,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u32 Z1199 32),(R u122 Z2162 122),(R u57 Z3002 57)⟩,⟨⟨(R Z670 u69 69),Z4029,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1500,Z2385,Z3328⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4126,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1712,Z2639,Z3618⟩⟩,⟨⟨⟨Z179,Z3864,Z179,Z179⟩,Z1076,(R u37 Z1971 37),Z2853⟩,⟨⟨(R Z508 u76 76),Z3972,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u57 Z1242 57),(R u44 (R u12 Z2227 12) 44),(R u57 Z3117 57)⟩,⟨⟨Z717,Z4047,Z717,Z717⟩,Z1532,Z2414,Z3439⟩,⟨⟨Z923,Z4142,Z923,Z923⟩,Z1785,Z2665,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z4147,Z932,Z932⟩,(R u100 Z1799 100),Z2678⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,(R u21 Z1081 21),(R u101 Z1987 101),Z2860⟩,⟨⟨(R u12 Z517 12),Z3977,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1288,(R u44 (R u12 Z2236 12) 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z723,Z4054,Z723,Z723⟩,(R u32 Z1554 32),Z2420,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z4163,Z971,Z971⟩,(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3900,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1132 21),Z2046,Z2907⟩,⟨⟨(R Z559 u76 76),Z3998,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1366 u28 28),Z2341,Z3246⟩,⟨⟨Z771,Z4086,Z771,Z771⟩,Z1592,Z2475,Z3521⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),Z2791⟩,⟨⟨Z403,Z3940,Z403,Z403⟩,(R u85 Z1169 85),Z2086,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z643 u5 5),Z4016,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1445 u76 76) u96 96),Z2367,(R Z3312 u96 96)⟩,⟨⟨(R u32 Z793 32),Z4115,(R u32 Z793 32),(R u32 Z793 32)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2566 u58 58),Z3575⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,(R u21 Z1044 21),(R u101 Z1938 101),Z2824⟩,⟨⟨(R u12 Z473 12),Z3959,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1215,(R u44 Z2177 44),(R u57 Z3013 57)⟩,⟨⟨Z697,Z4034,Z697,Z697⟩,Z1510,Z2394,Z3341⟩,⟨⟨Z894,Z4131,Z894,Z894⟩,(R u100 Z1750 100),(R (R Z2646 u113 113) u123 123),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z4151,Z943,Z943⟩,Z1809,Z2682⟩,⟨⟨(R Z272 u5 5),Z3879,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1086 21),(R u101 Z1998 101),(R Z2881 u64 64)⟩,⟨⟨(R u12 Z521 12),Z3981,(R u12 Z521 12),(R u12 Z521 12)⟩,(R (R Z1312 u28 28) u58 58),Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z748,Z4058,Z748,Z748⟩,(R u32 Z1559 32),Z2426,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,Z4167,Z983,Z983⟩,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z335,Z3905,Z335,Z335⟩,(R u21 Z1142 21),(R u100 Z2050 100),Z2911⟩,⟨⟨(R u12 Z566 12),Z4002,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1384,Z2346,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z775,Z4090,Z775,Z775⟩,Z1598,(R Z2483 u108 108),Z3534⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u37 Z1908 37),Z2796⟩,⟨⟨(R u1 Z408 1),Z3945,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1187 32),Z2122,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z648,Z4021,Z648,Z648⟩,(R u21 Z1452 21),Z2371,Z3317⟩,⟨⟨Z807,Z4119,Z807,Z807⟩,Z1659,Z2615,Z3589⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3841,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1062 85),Z1957,Z2838⟩,⟨⟨Z479,Z3963,Z479,Z479⟩,Z1224,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z702,Z4040,Z702,Z702⟩,(R u32 Z1515 32),Z2401,Z3388⟩,⟨⟨Z899,Z4135,Z899,Z899⟩,(R u100 Z1754 100),Z2651,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z4155,Z954,Z954⟩,(R u100 Z1848 100),(R u100 Z2689 100)⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,(R u85 Z1105 85),Z2019,Z2890⟩,⟨⟨Z538,Z3985,Z538,Z538⟩,(R u122 Z1327 122),(R u101 Z2304 101),Z3231⟩,⟨⟨Z756,Z4062,Z756,Z756⟩,(R u32 Z1563 32),Z2434,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u101 Z1890 101),Z2766⟩,⟨⟨Z363,Z3910,Z363,Z363⟩,Z1154,(R u100 Z2054 100),(R u57 Z2923 57)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4008,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1392 u123 123),Z2351,Z3292⟩,⟨⟨(R u12 Z782 12),Z4096,(R u12 Z782 12),(R u12 Z782 12)⟩,(R Z1602 u96 96),(R Z2487 u108 108),Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,(R u37 Z1913 37),Z2804⟩,⟨⟨(R u65 Z443 65),Z3951,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1193 32),(R u44 Z2132 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z657,Z4026,Z657,Z657⟩,(R u85 Z1481 85),Z2380,Z3325⟩,⟨⟨Z830,Z4123,Z830,Z830⟩,(R u37 (R u1 Z1678 1) 37),Z2620,Z3615⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,(R u85 Z1068 85),(R u37 Z1961 37),Z2849⟩,⟨⟨Z503,Z3968,Z503,Z503⟩,Z1231,(R (R Z2222 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z711,Z4044,Z711,Z711⟩,Z1519,Z2411,Z3433⟩,⟨⟨Z906,Z4139,Z906,Z906⟩,Z1782,Z2658,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3745,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z962,Z4159,Z962,Z962⟩,(R u100 Z1856 100),(R u100 Z2693 100)⟩,⟨⟨Z293,Z3896,Z293,Z293⟩,(R u85 Z1112 85),(R u100 Z2042 100),Z2903⟩,⟨⟨Z555,Z3992,Z555,Z555⟩,(R Z1362 u28 28),Z2329,(R Z3235 u64 64)⟩,⟨⟨Z764,Z4082,Z764,Z764⟩,Z1572,(R Z2459 u64 64),Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,(R u101 Z1895 101),Z2771⟩,⟨⟨Z396,Z3914,Z396,Z396⟩,(R u85 Z1159 85),Z2061,(R u57 Z2927 57)⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,Z1429,Z2359,Z3298⟩,⟨⟨(R u12 Z788 12),Z4100,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u32 Z1609 32),Z2560,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u101 Z1934 101),Z2813⟩,⟨⟨(R u12 Z463 12),Z3955,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 Z1200 32),(R u122 Z2163 122),(R u57 Z3003 57)⟩,⟨⟨Z671,Z4030,Z671,Z671⟩,(R u32 Z1501 32),Z2388,Z3331⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4127,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1729,(R (R Z2641 u113 113) u123 123),Z3619⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3866,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1077 21),(R u37 Z1972 37),Z2855⟩,⟨⟨(R Z511 u76 76),Z3973,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u57 Z1245 57),(R u44 Z2229 44),(R u57 Z3118 57)⟩,⟨⟨Z718,Z4048,Z718,Z718⟩,Z1536,Z2415,Z3445⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,(R Z1787 u36 36),Z2674,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,Z4148,Z934,Z934⟩,(R u100 Z1800 100),(R u100 Z2679 100)⟩,⟨⟨Z258,Z3876,Z258,Z258⟩,(R u21 Z1082 21),(R u101 Z1995 101),Z2863⟩,⟨⟨(R u12 Z518 12),Z3978,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1305,(R u44 (R u12 Z2239 12) 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z724,Z4055,Z724,Z724⟩,(R u32 Z1556 32),Z2421,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,Z4164,Z972,Z972⟩,(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z331,Z3901,Z331,Z331⟩,(R u21 Z1133 21),Z2047,Z2908⟩,⟨⟨(R Z560 u76 76),Z3999,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1372,Z2342,Z3247⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,Z1595,Z2476,Z3522⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3789,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),Z1905,Z2792⟩,⟨⟨Z404,Z3942,Z404,Z404⟩,(R u85 Z1170 85),Z2117,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z644 u5 5),Z4017,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1446 u76 76) u96 96),Z2368,(R Z3313 u96 96)⟩,⟨⟨(R u32 (R u12 Z794 12) 32),Z4116,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,(R (R u32 Z1630 32) u64 64),(R Z2567 u58 58),Z3577⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z2829⟩,⟨⟨(R u12 Z474 12),Z3960,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1218,Z2188,(R u57 Z3014 57)⟩,⟨⟨Z698,Z4036,Z698,Z698⟩,(R u32 Z1511 32),Z2398,Z3353⟩,⟨⟨Z896,Z4132,Z896,Z896⟩,(R u100 Z1751 100),Z2647,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,Z4152,Z944,Z944⟩,Z1811,(R u100 Z2683 100)⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,Z1102,(R u101 Z2000 101),(R Z2883 u64 64)⟩,⟨⟨(R u12 Z522 12),Z3982,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1313 u58 58),(R u37 Z2278 37),(R Z3208 u125 125)⟩,⟨⟨Z749,Z4059,Z749,Z749⟩,(R u32 Z1560 32),Z2427,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,Z984,(R u37 Z1879 37),Z2753⟩,⟨⟨Z336,Z3907,Z336,Z336⟩,(R u21 Z1143 21),Z2051,(R u57 Z2919 57)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4003,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R (R Z1389 u89 89) u123 123),Z2347,(R Z3262 u123 123)⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,Z1599,(R Z2484 u108 108),Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1022,(R u37 Z1910 37),Z2801⟩,⟨⟨(R u1 Z417 1),Z3947,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1190 32),Z2124,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z650,Z4023,Z650,Z650⟩,(R u21 Z1461 21),Z2373,Z3318⟩,⟨⟨Z812,Z4120,Z812,Z812⟩,(R u37 (R u1 Z1666 1) 37),Z2616,Z3602⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3854,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1064 85),Z1958,Z2839⟩,⟨⟨Z491,Z3964,Z491,Z491⟩,Z1227,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u122 Z3091 122)⟩,⟨⟨Z705,Z4041,Z705,Z705⟩,(R u32 Z1516 32),Z2402,Z3399⟩,⟨⟨Z901,Z4136,Z901,Z901⟩,Z1756,Z2652,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z4156,Z956,Z956⟩,(R u100 Z1850 100),(R u100 Z2690 100)⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,(R u85 Z1106 85),Z2021,Z2893⟩,⟨⟨Z550,Z3986,Z550,Z550⟩,(R Z1335 u89 89),(R u101 Z2311 101),(R Z3232 u64 64)⟩,⟨⟨Z761,Z4063,Z761,Z761⟩,Z1566,Z2435,Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,Z990,(R u101 Z1891 101),Z2767⟩,⟨⟨Z365,Z3911,Z365,Z365⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R u57 Z2924 57)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4009,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R (R Z1393 u89 89) u123 123),Z2353,Z3293⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z4097,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,(R Z1603 u96 96),(R u57 Z2490 57),Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1033,(R u37 Z1915 37),Z2806⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3952,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u32 Z1196 32),Z2135,(R u57 Z3000 57)⟩,⟨⟨(R Z665 u69 69),Z4027,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1487 85),Z2381,Z3326⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4124,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),Z2626,Z3616⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3861,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1073 85),(R u37 Z1969 37),Z2850⟩,⟨⟨Z504,Z3970,Z504,Z504⟩,(R Z1232 u96 96),(R u44 Z2224 44),(R u57 Z3111 57)⟩,⟨⟨Z714,Z4045,Z714,Z714⟩,Z1520,Z2412,Z3434⟩,⟨⟨Z920,Z4140,Z920,Z920⟩,Z1783,Z2660,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨Z967,Z4160,Z967,Z967⟩,(R u100 Z1857 100),Z2695⟩,⟨⟨(R Z297 u69 69),Z3897,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1129,(R u100 Z2043 100),Z2904⟩,⟨⟨Z556,Z3995,Z556,Z556⟩,(R Z1363 u28 28),Z2332,(R Z3236 u64 64)⟩,⟨⟨Z767,Z4083,Z767,Z767⟩,Z1573,Z2464,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1002,(R u101 Z1896 101),Z2776⟩,⟨⟨Z400,Z3915,Z400,Z400⟩,(R u85 Z1166 85),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z621,Z4013,Z621,Z621⟩,Z1435,Z2362,Z3302⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z4101,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,(R u32 Z1614 32),(R Z2562 u58 58),Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,(R u101 Z1935 101),Z2814⟩,⟨⟨Z469,Z3956,Z469,Z469⟩,(R u32 Z1202 32),(R (R Z2165 u105 105) u108 108),(R u57 Z3010 57)⟩,⟨⟨Z681,Z4031,Z681,Z681⟩,(R u32 Z1504 32),Z2390,Z3333⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4128,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1732,(R (R Z2642 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3868,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1078 21),(R u37 Z1974 37),Z2856⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R u57 Z1248 57),(R u44 (R u12 Z2230 12) 44),(R u57 Z3124 57)⟩,⟨⟨Z720,Z4049,Z720,Z720⟩,Z1543,Z2416,Z3447⟩,⟨⟨Z926,Z4144,Z926,Z926⟩,(R u100 Z1796 100),Z2675,Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
