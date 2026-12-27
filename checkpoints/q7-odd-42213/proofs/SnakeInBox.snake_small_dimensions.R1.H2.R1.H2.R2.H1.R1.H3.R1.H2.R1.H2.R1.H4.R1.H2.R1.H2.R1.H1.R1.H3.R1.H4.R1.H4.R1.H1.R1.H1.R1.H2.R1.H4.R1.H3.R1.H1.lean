import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2611882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 17046683755) (lf 1466531) (lf 1466531)) (lf 106115691372703) (lf 1843297)) (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 15503777927) (lf 139104396091597)) (node (node (lf 6641530511650192507012) (lf 131951865233436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388627) (lf 15101206735) (lf 2056371)) (node (node (lf 34636696870935) (lf 126455917625396) (lf 34636696870935) (lf 34636696870935)) (lf 864792845495894168) (lf 14698569883) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 11806208975238779568176) (lf 123709890896033)) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (lf 7449600047) (lf 12175328519692063703106) (lf 140203907735759)) (node (node (lf 84628054252200188107210760) (lf 131951999451166) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9002857885867424759956) (lf 1728595) (lf 2007221)) (node (node (lf 18144022470673) (lf 139650191573046) (lf 18144022470673) (lf 18144022470673)) (lf 68723570860085) (lf 123709890978005) (lf 141304359002353))) (node (node (node (lf 2617434119) (lf 3244363) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 141300197695649) (lf 134155586797732)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 7315497029) (lf 7584194641)) (node (node (lf 102815008792731) (lf 15033172003) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974220161190) (lf 102762974726248130400632852) (lf 64878971387960)) (node (node (lf 53330676293657) (lf 15436636262) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138589) (lf 9298167940976811344076) (lf 3187075))) (node (node (node (lf 10268778631) (lf 3375457) (lf 10268778631) (lf 10268778631)) (lf 828759099802173604) (lf 1459208065340948484) (lf 843817)) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 7449862223) (lf 974899)) (node (node (lf 85837127663781805736280076) (lf 11274838056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 3825639449) (lf 16510501062) (lf 14020088513050675347516)) (node (node (lf 123705863938193) (lf 139652204838996) (lf 123705863938193) (lf 123705863938193)) (lf 35738356211759) (lf 140202833862875) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 139654889193596) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200686117023) (lf 12986944728738600517712)) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 15503777927) (lf 16980484269)) (node (node (lf 7822230220957885309060) (lf 10940039198) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 93089501971846011145191444) (lf 123709085573265) (lf 9224480056518695862450)) (node (node (lf 52231030431767) (lf 138550545711156) (lf 52231030431767) (lf 52231030431767)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 14093884496544365527102))) (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 106115691421873) (lf 1013431976714698912)) (node (node (lf 114910844690577) (lf 9663963152) (lf 114910844690577) (lf 114910844690577)) (lf 12819226791) (lf 1695939) (lf 140203773452463)) (node (node (lf 101715094446217) (lf 11275624488) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 1745107) (lf 974951)) (node (node (lf 53328528793625) (lf 123158187999296) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 121510733455517) (lf 141304358904001))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (lf 2751766537) (lf 9445602264933595480224) (lf 6913024039)) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (lf 91882494582086001678942224) (lf 14832771277) (lf 132507057660081)) (node (node (lf 102815008776339) (lf 1925155) (lf 102815008776339) (lf 102815008776339)) (lf 3825655861) (lf 117112149942421) (lf 8389615675)) (node (node (lf 106113677910173) (lf 16107044931) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 9298154428528259072156) (lf 3260675))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (lf 828759099802157192) (lf 1745093) (lf 876643)) (node (node (lf 117108525670547) (lf 10940022812) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607889) (lf 14027448463) (lf 111830139851395718072385586)) (node (node (lf 121506840682651) (lf 126455112319016) (lf 121506840682651) (lf 121506840682651)) (lf 3825541145) (lf 53332287332377) (lf 14020088509751603462204)) (node (node (lf 123708011454617) (lf 131956428636256) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 15101321375) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 105015642808479) (lf 12986944728738332016672)) (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (lf 11611185293) (lf 14027366537) (lf 1957999)) (node (node (lf 30238650343447) (lf 105563719991326) (lf 30238650343447) (lf 30238650343447)) (lf 93091568025196665124454420) (lf 132506252353741) (lf 958517)) (node (node (lf 122608365609119) (lf 13087719478) (lf 122608365609119) (lf 122608365609119)) (lf 12819325083) (lf 68725987057749) (lf 140204578824383))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (lf 100617059360903) (lf 106115691389089) (lf 1153045214430625952)) (node (node (lf 7674638256168252850316) (lf 100065222246416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 101165338624136) (lf 12215148598) (lf 101165338624136) (lf 101165338624136)) (lf 93696104730989123407757334) (lf 1728659) (lf 7986798647)) (node (node (lf 18143888220177) (lf 131954281152576) (lf 18143888220177) (lf 18143888220177)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 141304224555201))) (node (node (node (lf 22541666164743) (lf 3424597) (lf 22541666164743) (lf 22541666164743)) (lf 101716168335525) (lf 565315) (lf 1108016365720846534)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 13758931085) (lf 9445818464107209818288)) (node (node (lf 981871590655615122) (lf 16107462768) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 1098999269653364884) (lf 16980599003)) (node (node (lf 123705863954585) (lf 17046683715) (lf 123705863954585) (lf 123705863954585)) (lf 139100905906333) (lf 53332690034719) (lf 3416479))) (node (node (node (lf 10268844169) (lf 3539303) (lf 10268844169) (lf 10268844169)) (lf 1433773) (lf 13758931077) (lf 1925347)) (node (node (lf 117108525703317) (lf 105563585773596) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 16040845519) (lf 2007251)) (node (node (lf 103914654638229) (lf 138549740404776) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719529) (lf 1794139) (lf 141304224522429)) (node (node (lf 8265006124671624773776) (lf 15772467302) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672799) (lf 17114587355) (lf 3522845)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148121765) (lf 9371810785588751548590) (lf 123710025212065)) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 13289160840) (lf 110620845065368920025317422)) (node (node (lf 10256524826167014998022) (lf 123155906297886) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101716973625493) (lf 15101206673) (lf 2072821)) (node (node (lf 999903581619609742) (lf 12214689846) (lf 999903581619609742) (lf 999903581619609742)) (lf 9224227824150620029082) (lf 68725718556701) (lf 9445881521099733975230))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 141300197744801) (lf 16443285669)) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 6241787981) (lf 7584211053)) (node (node (lf 32437673631771) (lf 1335363) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925158) (lf 48933972369429) (lf 2023655)) (node (node (lf 53328528777233) (lf 14228676692) (lf 53328528777233) (lf 53328528777233)) (lf 103916399665309) (lf 139103053717709) (lf 1157564759124213952))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (lf 97318121808009) (lf 1630403) (lf 1108016365720617126)) (node (node (lf 29139004465157) (lf 126454038577176) (lf 29139004465157) (lf 29139004465157)) (lf 97318390276241) (lf 8707854109071898083468) (lf 1007733)) (node (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 16577716423) (lf 16846119099)) (node (node (lf 88521223381137) (lf 14227955796) (lf 88521223381137) (lf 88521223381137)) (lf 1564735) (lf 69825364451359) (lf 3383707))) (node (node (node (lf 15944059559941) (lf 3211631) (lf 15944059559941) (lf 15944059559941)) (lf 1925295) (lf 15503843527) (lf 13429734148749316948012)) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (lf 12282405043) (lf 62128917192781) (lf 2023635)) (node (node (lf 8117414157133615939732) (lf 12080144436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 14832853203) (lf 9445872513900345000124)) (node (node (lf 417827) (lf 16107044971) (lf 417827) (lf 417827)) (lf 106115691405495) (lf 14966972575) (lf 3227941))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 1859747) (lf 17047576702) (lf 1859747) (lf 1859747)) (lf 140200686117047) (lf 53332690051161)) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 15503843527) (lf 139104396091565)) (node (node (lf 7822122132367603810436) (lf 138548935098396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824083) (lf 16174948559) (lf 1859795)) (node (node (lf 52228882915351) (lf 12080472116) (lf 52228882915351) (lf 52228882915351)) (lf 864792845361676440) (lf 16846119067) (lf 14093884496544902529118))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 11806208975238779568160) (lf 141302345474209)) (node (node (lf 44533509398541) (lf 83572547584016) (lf 44533509398541) (lf 44533509398541)) (lf 11879702695) (lf 1695949) (lf 140203907735727)) (node (node (lf 84628054252200188107194376) (lf 138549069316126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9002839869819446395028) (lf 6107603027) (lf 16443416757)) (node (node (lf 35736342749213) (lf 12885450816) (lf 35736342749213) (lf 35736342749213)) (lf 35738221977645) (lf 139103322218715) (lf 141304359002337))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 7121298999747529801888) (lf 1099008066618687652)) (node (node (lf 945853788618653843) (lf 86871619387416) (lf 945853788618653843) (lf 945853788618653843)) (lf 35737416572945) (lf 7315628109) (lf 7583965233)) (node (node (lf 120407194837147) (lf 15033720928) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 102762974708232082422267924) (lf 2056315)) (node (node (lf 53330676293649) (lf 1925187) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472885) (lf 8265136760400524181660) (lf 3195139))) (node (node (node (lf 11342520455) (lf 3408225) (lf 11342520455) (lf 11342520455)) (lf 792726454291169416) (lf 14295867589) (lf 925737)) (node (node (lf 99516071190675) (lf 139648178307096) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 14027448519) (lf 1007699)) (node (node (lf 85837127663781805736230924) (lf 13087604776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953443865) (lf 16510599366) (lf 14020088513050675216444)) (node (node (lf 123708011454621) (lf 126458870415456) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211743) (lf 123710025195679) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 105015911309471) (lf 106389051217826615441096736)) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 14027382981) (lf 15906480301)) (node (node (lf 17044108140563) (lf 92369580261406) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025198314593337380) (lf 15101206733) (lf 2007157)) (node (node (lf 86441664369572614550798358) (lf 139650057355316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819341499) (lf 68725718605909) (lf 14093884494345342271550))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 106115691421857) (lf 1153045214564941984)) (node (node (lf 6493974569610265067656) (lf 10939924496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 1794255) (lf 131407143362735)) (node (node (lf 828750302635262088) (lf 12080021539) (lf 828750302635262088) (lf 828750302635262088)) (lf 93696104730989123407855654) (lf 14698586323) (lf 974903)) (node (node (lf 35736342749201) (lf 126456722931776) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311901) (lf 139103053766813) (lf 141304358772929))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 9445602264933327044768) (lf 7449927719)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 15906513101) (lf 1153054011731837136)) (node (node (lf 120407194820755) (lf 1335403) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 121510330671253) (lf 8523833435)) (node (node (lf 123705863954589) (lf 16107724912) (lf 123705863954589) (lf 123705863954589)) (lf 103915996946589) (lf 9298167940976408625308) (lf 3293443))) (node (node (node (lf 10268778629) (lf 3342691) (lf 10268778629) (lf 10268778629)) (lf 385069) (lf 14295801989) (lf 1007723)) (node (node (lf 117110136283283) (lf 92369446043676) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 14966972615) (lf 2023669)) (node (node (lf 103914386186389) (lf 11275165736) (lf 103914386186389) (lf 103914386186389)) (lf 106115288719541) (lf 5973385241) (lf 141304224768221)) (node (node (lf 123708011454609) (lf 138553498501216) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705591) (lf 140202833862863) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (lf 12148088997) (lf 140200551833775) (lf 12986944727638820388896)) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (lf 15906218149) (lf 13960265924) (lf 69826572574767)) (node (node (lf 30238247673863) (lf 10603749406) (lf 30238247673863) (lf 30238247673863)) (lf 93091568025198314593222676) (lf 123709085556881) (lf 8389566549)) (node (node (lf 855771900802187406) (lf 116560447045686) (lf 855771900802187406) (lf 855771900802187406)) (lf 16845889723) (lf 53332555767837) (lf 140203773386943))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 141300197744825) (lf 13060772241828601151522)) (node (node (lf 7674638256168252850312) (lf 9664225296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 1053962173398220994) (lf 9372026984762365821102)) (node (node (lf 101165808427144) (lf 12885426211) (lf 101165808427144) (lf 101165808427144)) (lf 105015777091751) (lf 14698569875) (lf 17114783975)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 139103322218701) (lf 141303419248833))) (node (node (node (lf 22541666164741) (lf 3490133) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 680003) (lf 1108016365720846502)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 15906611405) (lf 1153054011731607728)) (node (node (lf 981886983952629915) (lf 16912449571) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825655849) (lf 1098995421161226388) (lf 16980598971)) (node (node (lf 106113677910161) (lf 17047249022) (lf 106113677910161) (lf 106113677910161)) (lf 7084401006900703232156) (lf 69825498701903) (lf 3449251))) (node (node (node (lf 11342585993) (lf 3178861) (lf 11342585993) (lf 11342585993)) (lf 1532077) (lf 14295801989) (lf 2056427)) (node (node (lf 99516071190661) (lf 10469531676) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 16040714383) (lf 2007219)) (node (node (lf 121506572181645) (lf 139649252048936) (lf 121506572181645) (lf 121506572181645)) (lf 106115288719513) (lf 6376104027) (lf 139104127525053)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 69823216607263) (lf 14967070879) (lf 3359007)))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (lf 12148056197) (lf 9371810785588751483038) (lf 141302345490641)) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 13960265864) (lf 140203907735783)) (node (node (lf 1253401) (lf 126454441230366) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 16174948497) (lf 16980549845)) (node (node (lf 999903581552459918) (lf 15772074038) (lf 999903581552459918) (lf 999903581552459918)) (lf 1548349) (lf 68725718491165) (lf 9445881521099197104318))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447522) (lf 106115557105825) (lf 134156258132164)) (node (node (lf 12013707411) (lf 126453501706256) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 7315529805) (lf 62129856946225)) (node (node (lf 50029859676187) (lf 1597603) (lf 50029859676187) (lf 50029859676187)) (lf 1107989974287311026) (lf 51133264076821) (lf 16577781943)) (node (node (lf 53330676293661) (lf 15033172035) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 121510330736797) (lf 1157564758318907584))) (node (node (node (lf 92918464454791) (lf 3178845) (lf 92918464454791) (lf 92918464454791)) (lf 101716168319113) (lf 1728707) (lf 9076870067985174806694)) (node (node (lf 46732801187861) (lf 10201423896) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 1695823) (lf 958515)) (node (node (lf 51129237069845) (lf 98967321215016) (lf 51129237069845) (lf 51129237069845)) (lf 4362543157) (lf 135254830104774) (lf 9372081034554964132026)) (node (node (lf 106113677893785) (lf 15772319828) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 69825364353055) (lf 3178761))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430754) (lf 13893165191) (lf 16980517101)) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 53331750395921) (lf 2023603)) (node (node (lf 8117414157133615939724) (lf 13087703092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101716973658265) (lf 14832853147) (lf 9445872513899808129212)) (node (node (lf 811043) (lf 16108052592) (lf 811043) (lf 811043)) (lf 106115691405471) (lf 17114587295) (lf 3309861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 106115691307167) (lf 53332690051105)) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 7315365933) (lf 13893165191) (lf 132507057627309)) (node (node (lf 7822230220957885309074) (lf 139648446742556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1482805) (lf 14027448465) (lf 1859763)) (node (node (lf 34636696870927) (lf 15772057652) (lf 34636696870927) (lf 34636696870927)) (lf 4228358203) (lf 9224371956933029675162) (lf 14093884496544902529086))) (node (node (node (lf 4630814725) (lf 3178813) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 11806208975238511067168) (lf 141302345375905)) (node (node (lf 82209907429036952849072140) (lf 85771570872336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819243183) (lf 1679555) (lf 132507191861423)) (node (node (lf 88520954912905) (lf 139648580960286) (lf 88520954912905) (lf 88520954912905)) (lf 9002857884217955877012) (lf 5704933395) (lf 2023543)) (node (node (lf 53328528793629) (lf 13087801408) (lf 53328528793629) (lf 53328528793629)) (lf 35738221977629) (lf 123709890977949) (lf 141304359002305))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 9445602264933595545776) (lf 134156257886372)) (node (node (lf 1220629) (lf 10200834072) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 7315496973) (lf 132507192107217)) (node (node (lf 102814874558611) (lf 15435874339) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558581) (lf 102762974726246480931749908) (lf 8523849851)) (node (node (lf 88521357631641) (lf 1597547) (lf 88521357631641) (lf 88521357631641)) (lf 106115557073053) (lf 9298167940976811344028) (lf 3227907))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (lf 828755251310133384) (lf 1679557) (lf 893035)) (node (node (lf 117108257235091) (lf 86871887822876) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 14966989007) (lf 1007667)) (node (node (lf 88521223397525) (lf 116559507521576) (lf 88521223397525) (lf 88521223397525)) (lf 4362543145) (lf 135254830104774) (lf 14020088513050138345532)) (node (node (lf 106113677861009) (lf 15033262176) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956087) (lf 15101321423) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 140200551866551) (lf 12986944728738600517664)) (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 13356277897) (lf 139104127393965)) (node (node (lf 30238247673875) (lf 98966650126366) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025198314593337364) (lf 16174948557) (lf 1024117)) (node (node (lf 86441664369572614550798350) (lf 105565330604086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12685107379) (lf 68725718605853) (lf 141304358887647))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 141300197744829) (lf 9445746397716005126304)) (node (node (lf 7674566190327676371080) (lf 92368640737296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 1925327) (lf 140203773255855)) (node (node (lf 87971199090824) (lf 12080930868) (lf 87971199090824) (lf 87971199090824)) (lf 93696104730989123407855638) (lf 14295916691) (lf 8523800679)) (node (node (lf 53328528793617) (lf 12885778496) (lf 53328528793617) (lf 53328528793617)) (lf 68723570810925) (lf 123709890928845) (lf 141304224686305))) (node (node (node (lf 891803995215036551) (lf 3375445) (lf 891803995215036551) (lf 891803995215036551)) (lf 3288670217) (lf 9445602263833815416992) (lf 108203214782563297027211302)) (node (node (lf 46732801122323) (lf 100065759117336) (lf 46732801122323) (lf 46732801122323)) (lf 97318524493969) (lf 14832738501) (lf 1153054011731837104)) (node (node (lf 120409073901723) (lf 1925283) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 1098999269653364932) (lf 8523833403)) (node (node (lf 88521357598865) (lf 16912449603) (lf 88521357598865) (lf 88521357598865)) (lf 139100905971885) (lf 1826911) (lf 3326211))) (node (node (node (lf 11342520453) (lf 3359079) (lf 11342520453) (lf 11342520453)) (lf 876591) (lf 1613957) (lf 1941739)) (node (node (lf 86321931657349) (lf 98966515908636) (lf 86321931657349) (lf 86321931657349)) (lf 8855234388183685070992) (lf 16040714439) (lf 2056437)) (node (node (lf 121506572230805) (lf 15771959336) (lf 121506572230805) (lf 121506572230805)) (lf 101717107974313) (lf 6510288921) (lf 141304224653533)) (node (node (lf 7084274890716363292816) (lf 139653010145376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705567) (lf 123710025097375) (lf 3326235)))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (lf 11342749829) (lf 140200551833759) (lf 123710025212113)) (node (node (lf 87420906365063) (lf 3539325) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 114362498449544) (lf 69826438291535)) (node (node (lf 30238650327059) (lf 13087522846) (lf 30238650327059) (lf 30238650327059)) (lf 103916265447589) (lf 132505178579089) (lf 8389566517)) (node (node (lf 999887088878043278) (lf 123157516910646) (lf 999887088878043278) (lf 999887088878043278)) (lf 12550824091) (lf 68725987057693) (lf 9445881521099734106334))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 106115691323553) (lf 1892579)) (node (node (lf 7674638256168252833928) (lf 13087408144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 828750302635262088) (lf 12886237248) (lf 828750302635262088) (lf 828750302635262088)) (lf 135802505322663) (lf 1744981) (lf 2089207)) (node (node (lf 53328528777241) (lf 139650862661696) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 123709890863261) (lf 1157564759124345056))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 811075) (lf 1071983720075411622)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849681) (lf 14832738445) (lf 1153054011597390000)) (node (node (lf 981886983818403986) (lf 16912769148) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825655833) (lf 9003002017000365523092) (lf 17114816731)) (node (node (lf 123705863954577) (lf 123159530176596) (lf 123705863954577) (lf 123705863954577)) (lf 9298023808194401632412) (lf 53332689936415) (lf 3514795))) (node (node (node (lf 11342651529) (lf 3309933) (lf 11342651529) (lf 11342651529)) (lf 1925293) (lf 1630279) (lf 1941613)) (node (node (lf 117108257235077) (lf 13087506460) (lf 117108257235077) (lf 117108257235077)) (lf 3557187603) (lf 8781650092566125265038) (lf 2056439)) (node (node (lf 6936696433977169445004) (lf 100067638165556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107875993) (lf 104576584825608357357961242) (lf 9445872513900345131228)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 96111964126363120197550110) (lf 140202699612319) (lf 3490079)))) (node (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 1581121) (lf 123710025113761)) (node (node (lf 927837191354310790) (lf 3441023) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 13960249480) (lf 132507192058063)) (node (node (lf 84628054144109948558278664) (lf 10604077086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 6936804533563976614036) (lf 132506252353681) (lf 16980549813)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 105180088500219139439820828) (lf 9445881518900173848766))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 141300197728433) (lf 134156258132132)) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 5436448781) (lf 7584211025)) (node (node (lf 10404369013426366930962) (lf 14227767331) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1107986675685277862) (lf 51132995510293) (lf 2023607)) (node (node (lf 35736342700049) (lf 15033983072) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021021) (lf 139103053717661) (lf 1157563658807279808))) (node (node (node (lf 9731907719) (lf 3211615) (lf 9731907719) (lf 9731907719)) (lf 101716705222793) (lf 1859779) (lf 925799)) (node (node (lf 46732801122309) (lf 15771828248) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 6376005711) (lf 1007735)) (node (node (lf 85837127537679366701088780) (lf 100066832859176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 31339638497305) (lf 14899888326) (lf 2072701)) (node (node (lf 123705863938201) (lf 131955623329876) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244511) (lf 12913288357382577569822) (lf 3522833))) (node (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 3288702989) (lf 1892551) (lf 16175177933)) (node (node (lf 117110136348821) (lf 10469859356) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 62128917192721) (lf 2056419)) (node (node (lf 8117414157133615890572) (lf 116560312827956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288604825) (lf 14967070931) (lf 9335178535360133824700)) (node (node (lf 1351843) (lf 16912449643) (lf 1351843) (lf 1351843)) (lf 140200686117051) (lf 140202699514015) (lf 3211559))))) (node (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 29139809902597) (lf 139654083887216) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117039) (lf 53332555800609)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 127007486173319) (lf 16980484301)) (node (node (lf 7822230220957683957892) (lf 10603487262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638464533) (lf 132506252353743) (lf 1728691)) (node (node (lf 52231030431771) (lf 131953475846196) (lf 52231030431771) (lf 52231030431771)) (lf 4228341787) (lf 1810525) (lf 14093884496544902398014))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 11806208974138999439392) (lf 1153045214564942032)) (node (node (lf 97316511015049) (lf 86871082516496) (lf 97316511015049) (lf 97316511015049)) (lf 16040468655) (lf 1794253) (lf 140203773452495)) (node (node (lf 101715631349909) (lf 11274616867) (lf 101715631349909) (lf 101715631349909)) (lf 9002857885867424645268) (lf 12470404363979179180050) (lf 1040503)) (node (node (lf 35736342749209) (lf 116561118134336) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311925) (lf 139103053766869) (lf 141304358904033))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (lf 2751782949) (lf 9445602264933595545760) (lf 1892455)) (node (node (lf 29138736029715) (lf 10939990040) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191848) (lf 14027432133) (lf 132507192107185)) (node (node (lf 120407060603027) (lf 15436374118) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 102762974726248130400518164) (lf 8389615707)) (node (node (lf 88521357631633) (lf 1925315) (lf 88521357631633) (lf 88521357631633)) (lf 139101174472877) (lf 9298167940976811278492) (lf 3252619))) (node (node (node (lf 9731907717) (lf 3514795) (lf 9731907717) (lf 9731907717)) (lf 828759099802173576) (lf 13758931077) (lf 909419)) (node (node (lf 99516339626131) (lf 10469269532) (lf 99516339626131) (lf 99516339626131)) (lf 132503030800529) (lf 16040730831) (lf 679987)) (node (node (lf 103914654638235) (lf 123156577386536) (lf 103914654638235) (lf 103914654638235)) (lf 4362543129) (lf 6510288981) (lf 114852565098911132447113276)) (node (node (lf 123705863905425) (lf 15772418144) (lf 123705863905425) (lf 123705863905425)) (lf 35738356146207) (lf 17114603743) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (lf 11611218085) (lf 140200551866527) (lf 12986944728738600452128)) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 14027382921) (lf 9298240007368015970476)) (node (node (lf 17044108140551) (lf 100066161770526) (lf 17044108140551) (lf 17044108140551)) (lf 93091568007182266614972436) (lf 14027432081) (lf 958549)) (node (node (lf 86441664369572614550765582) (lf 12214362166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12685107355) (lf 53332555767885) (lf 141304358756543))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 106115691389105) (lf 1153045214564843680)) (node (node (lf 7674638247921714299016) (lf 98965710602256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 1794243) (lf 9372026984762366017742)) (node (node (lf 101165808427156) (lf 12214255651) (lf 101165808427156) (lf 101165808427156)) (lf 93696104703966975552176150) (lf 1794259) (lf 8523800631)) (node (node (lf 53330676293663) (lf 15772155968) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810909) (lf 139103322218709) (lf 141304224686273))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 1597507) (lf 131407143297191)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 15906480325) (lf 1085498367919390896)) (node (node (lf 837756402579759250) (lf 16107044899) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543159) (lf 990909030104334484) (lf 17114833147)) (node (node (lf 106113677910169) (lf 16913031292) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 69825498701915) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380318609442) (lf 14295867589) (lf 1958123)) (node (node (lf 99516339658901) (lf 100066027552796) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 13893165199) (lf 2007267)) (node (node (lf 121506572230797) (lf 131952670539816) (lf 121506572230797) (lf 121506572230797)) (lf 101717107974297) (lf 1549291054346960920) (lf 141304224653501)) (node (node (lf 8264866511433774596240) (lf 15435915366) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 140202833862815) (lf 3490077)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 140200551768223) (lf 141302345490653)) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 114362498449544) (lf 69826438291503)) (node (node (lf 30238650327047) (lf 116558836432926) (lf 30238650327047) (lf 30238650327047)) (lf 103916265447573) (lf 16175079633) (lf 7852433461)) (node (node (lf 999903581619609754) (lf 126456051843126) (lf 999903581619609754) (lf 999903581619609754)) (lf 16845856923) (lf 68725718556749) (lf 9445881521099734106302))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 141300197744817) (lf 15906414757)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 5436448837) (lf 1974385)) (node (node (lf 1269787) (lf 1597475) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 51133264076883) (lf 17114783927)) (node (node (lf 35736342732817) (lf 14227767363) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472891) (lf 139103322218653) (lf 1157564759124345024))) (node (node (node (lf 9740061023700435124228) (lf 3211609) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318121824393) (lf 1614019) (lf 1108012517094375590)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 15906480269) (lf 974965)) (node (node (lf 981886983952621714) (lf 17046683683) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542185) (lf 1098999269653250196) (lf 17114816699)) (node (node (lf 123708011454623) (lf 126458065109076) (lf 123708011454623) (lf 123708011454623)) (lf 9298010295745849426076) (lf 69825498701855) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 3342701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532079) (lf 1695943) (lf 68727060930605)) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 1712209) (lf 2023651)) (node (node (lf 8117288054694580748428) (lf 105565196386356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703145) (lf 14967087323) (lf 9445872513900345131196)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 96114251522628260181950494) (lf 17114587343) (lf 3522847)))) (node (node (node (node (lf 2483101701) (lf 3506487) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 96716463925156082222497824) (lf 141302345490593)) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 745549) (lf 132507192058031)) (node (node (lf 84628054252200188107210772) (lf 15771877406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9002857885867424759972) (lf 8855446076609906966672) (lf 2007253)) (node (node (lf 18144022470681) (lf 138550679928886) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311931) (lf 105181121517887267174711324) (lf 9408965512754617893054))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 141300197728417) (lf 129757540286628)) (node (node (lf 12013756563) (lf 139647641436176) (lf 12013756563) (lf 12013756563)) (lf 35737416605713) (lf 6241755205) (lf 7584210993)) (node (node (lf 87421711769747) (lf 14228414548) (lf 87421711769747) (lf 87421711769747)) (lf 1107989974287311014) (lf 102762974726248130400632900) (lf 7986683961)) (node (node (lf 53328528744465) (lf 15435874371) (lf 53328528744465) (lf 53328528744465)) (lf 106115557138605) (lf 139103053652125) (lf 3162371))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (lf 6789194545579406164104) (lf 1613893) (lf 7584145449)) (node (node (lf 83418980732527781374738436) (lf 131951596797976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607917) (lf 7449747535) (lf 974931)) (node (node (lf 85837127663781805736280084) (lf 105564391079976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3825639465) (lf 16510599378) (lf 14020088513050675347548)) (node (node (lf 106113677893777) (lf 138552693194836) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956091) (lf 15101321435) (lf 3178773))) (node (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 1630343) (lf 16175177901)) (node (node (lf 117110136283269) (lf 15771861020) (lf 117110136283269) (lf 117110136283269)) (lf 12550856883) (lf 12396716465226540220432) (lf 2056403)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (lf 864792845495992488) (lf 14967070875) (lf 9445872510601273245884)) (node (node (lf 1368227) (lf 16913358972) (lf 1368227) (lf 1368227)) (lf 106115691372719) (lf 9371954918371161129118) (lf 3309863))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282e0d183e30845 0x28361b2834f12b9 0x283e4cb865d1339 0x62508c70f0e81) (w 0xcfa509c05900ca 0xc9a19bc3370df6 0xf2c18ec31d0de6 0xcea19fc0f9042e)) (q (w 0x1d143c34a1585f2 0x286639783f1142f 0x286e3af86e30a7d 0x28761fe840704f5) (w 0x287e36f86e30f0d 0x2886030806b0031 0x1dea511c7ab0c61 0xc323bdc77f0dda))) (q (q (w 0xbc438b877f81ae 0xf041bc8320944b 0x1cd42fb855a944f 0x28ae44c88189453) (w 0xbc408f832d0fc6 0x175c50c4a2d81ae 0x28c6447888c945f 0x18343af8a3390c6)) (q (w 0x18fc3778644946b 0x1bec38286528c7f 0x1be437f87948c8b 0x59405c814e946f) (w 0x5f41c78156829f 0x178c259417782ee 0x1bc42a74a398bda 0xbc4196454f8aae)))) (q (q (q (w 0x1c6c3a787748aaf 0x28f639a855e9477 0x28fe07180f30031 0x222c520c899112d) (w 0x158a521c7630f0e 0x11dc2aec55d0df2 0x154a522c5e50ac7 0x292607f8a4788d6)) (q (w 0x2622525c0cf0619 0x277a526c9870cf6 0x1dd2527c9dd0cf6 0xde44af4a518dea) (w 0x101413d4a5386f6 0x73c09943fb87f6 0x295e109826494ab 0x296623482130c7d))) (q (q (w 0x295252dc70d0e81 0x1e943bc4a5d86fa 0x3dc2a84a5f8e9e 0x298e447882e94c3) (w 0x2462532c889107d 0x4cc533c1e9039e 0x1d3c3bc4a6986fa 0xf0c38e8a5e94d7)) (q (w 0x225c44c886094db 0x1f6443e86e894df 0x29c6442881290fb 0x26a2539c64b0f09) (w 0x2442534c96714d2 0x4cc53481e903a2 0x13623f804c94d3 0x1d0253aca2b101d))))) (q (q (q (q (w 0x105419d4a778e22 0x223c4274a798e6e 0x126253ec86314f7 0x19ec31d4a7f88d2) (w 0x2632541c4691503 0x2572542c95f06ea 0x2a16542837306fa 0x23344648371119d)) (q (w 0xd241954a85950a 0xd2418748199032 0x1f663ec880e950f 0x2a2639c822d0cad) (w 0x11f432b4a8b88fa 0x236454588c8951b 0x219c4324a8f919a 0x2042548c83310cb))) (q (q (w 0x107e20f8a9394c6 0x206618787d91031 0x158254ac73d0675 0x1d143c14a9788fa) (w 0x2a6e44288509533 0x184a54ec5e90abd 0x2a7e42787d110c6 0x159c2a38a7d0c15)) (q (w 0xddc467460b8e1e 0x1532550ca531192 0x1d143c24aa388c6 0x2a9e3a78776954b) (w 0x1572530c72314c1 0xf943c34aa988fe 0x2ab636d87409557 0x9ea557c34f0656)))) (q (q (q (w 0x179c5544ab1844e 0x2ad644c882c9567 0x126a535c7a314d5 0x2ae64b78ab78a2e) (w 0x222a55dc70f0a89 0x28ac4164abd9132 0x2b0616b827a957f 0x24fc4ed8a1d13c1)) (q (w 0x2b161a487409587 0x18c2563c4630a9d 0xbc45434ac98a2e 0xc4c36d8308950f) (w 0x259407b895a8613 0x25d407b89928627 0x2b3633d877a9597 0x256a3f7c7d50fdd))) (q (q (w 0x294e529897706fa 0x2782567c3c30ef5 0xc7a568c98b01ee 0x3dc4ee4ad38426) (w 0x2a5c4c04ad5930e 0x202442f884295af 0x9ea56cc26f0942 0x8ac19e4adb8d46)) (q (w 0x2b7e17e832095bb 0xc72570c47f0031 0xf0c3bc4ae38416 0x151a573c71d15cb) (w 0x1f3c4054ae98e1e 0xd2440c480b84de 0x2bae37885609033 0x2062576c5290aa1)))))) (q (q (q (q (q (w 0xcea40cc2f10e56 0x1cac5624aef8e6e 0x2bce2fd8a3c95e3 0x154257ac71115e1) (w 0x2be62de8af78e36 0x2bee4ad837512e9 0x2bec1bd836f12b9 0x1264263849a95f7)) (q (w 0x2bfe143827a95fb 0x2662580c88f1021 0x1dea581c96b06ea 0x2c1e2df8b058d02) (w 0x2c2642988671029 0x153a585c47f0ac1 0x2c3623185bb01d2 0x1d02587c3010031))) (q (q (w 0x2c4e3888b1186b6 0xcda58ac3cf0641 0x103413d4b17844a 0x2ad655a88969633) (w 0x214a2a3ca9f0a8d 0x16444704a9f90ce 0x25fc0f489769637 0x2b8622c8ae0963b)) (q (w 0x18762ae861d0935 0x2c7e0ee81db1351 0x2462590c61f0ef1 0x992591c1dd038a) (w 0x2aa2592c1fd03fe 0xa3413d4b278bbe 0x2cae2f4855c9653 0x1e1a596c89910d9)))) (q (q (q (w 0x19ec365474b8e96 0x2cc63d68517165f 0x2cce37c87070679 0x189a59ac7510b09) (w 0x19ec3664b378b66 0x2cee39b833c9673 0x4b2404c80904dd 0x11f430e4b3d81c2)) (q (w 0x2cfe27686b48c3b 0xcf25a0c7b30da5 0x8b439d8481161e 0x15dc26684b2961f) (w 0x2d0e317863109d6 0x2d1629981470b09 0x2d1e16b820b04d1 0x4d25a4c2e50895))) (q (q (w 0x625a5c1db01de 0x58a48ac909122a 0x1cf419e4b4d8b2a 0x7fc1008931169f) (w 0xbe438e8b1496a3 0x2d4e1728266962b 0x22425aacabf0845 0x2d661868b5794e2)) (q (w 0x33c2ca83af0ec6 0x2d5c3b14b5b8e2a 0x1d8a5afc30916bb 0x16ec5634b618b2a) (w 0x2d8e038812c958f 0x222a5b2c0710265 0x1cbc3b1832b1456 0xcaa5b3c74507ca))))) (q (q (q (q (w 0xa8c2214b6987ca 0x2d541954b6b8552 0x22325b6c72f07ca 0x2dbe2118a6394c6) (w 0x19025b8c0ed0269 0x1d643844b7388d2 0x2dde2dd854e96eb 0x16545bccb5d0615)) (q (w 0xc325bdc715075e 0x6bc4614b7d8dce 0x1284532887896ff 0x1d3c3ca4b818d32) (w 0x2274442881c9707 0x2e163c3832b103b 0x1a3a5c3c8830f89 0x2e2631d86410526))) (q (q (w 0x1a3c146829304d1 0x2e363ad87089717 0x2e3e1dd83cd04f5 0x2e1c4204b918642) (w 0x1d8a5c3c4a1000a 0x1d8a5c9c7d1111a 0x2e563098a339466 0x2e5e0a185ab0b09)) (q (w 0x1c225ccc6870c75 0xcaa5cdc3030ea6 0x2e7e1a28b9d85e2 0xf4413d4ba18e5e) (w 0x29bc3c343bd877a 0x6541c884189747 0x1f3c3e644198332 0x1f3e17e80c28f9b)))) (q (q (q (w 0xc84205828f04f5 0x2e9617c8a150646 0x18225d3c2ff0e11 0x28bc2eb889f10ca) (w 0x2b7e0738ade9753 0x1d7a5d5c2ff04f5 0xf945d04bad8e8a 0x2ebe1f28b849743)) (q (w 0x15025d8c7510e11 0x2ece38b859301b6 0x2e125dac7450ec5 0x1d1439785d707e2) (w 0x2ee61fc8446976f 0x18325ddc88b0ec5 0x2dbc3b14bbd94fa 0x2f065498422977f))) (q (q (w 0x1a142594bc3861a 0x116436986cd09c6 0x28ce519860c978b 0xa343654bc7874e) (w 0x1d5c13d4bc98da6 0x2f3653187609797 0xfea3f5c7d70fd5 0x724226844b078a)) (q (w 0x2f4606888ec979f 0x2ba454dca9b1121 0x190433a845f0ebe 0x15025e9c7130c7a) (w 0x2f5e3b18bd58dc6 0x1f4c3ea889110a6 0x123eac813102a 0x1f523e2c7c70f8a))))))) (q (q (q (q (q (q (w 0x21442a047c78e26 0xc3444886e70fa6 0x1f4e38987c70ec6 0x1f5615482a30889) (w 0x2dd2409c141032d 0xe9c3e948518a5e 0x2246260875e90a7 0x7fc1198bab0675)) (q (w 0x2f6e17c831e97b3 0x214e06b835910a5 0x9ea410c7d71041 0xd345b44bdd8452) (w 0x1f5e3eb881697bf 0xc3240bc21917b5 0xe9c3728be18f8e 0x35c389885306b2))) (q (q (w 0x2f8e3898be090a7 0x1502402c80504dd 0x1b7c3af8be59536 0x12825f3c7130dba) (w 0xecc13d48419082 0xf2c1dc827a97d3 0x2fb6531876897d7 0x14fc5f7c6e30ec5)) (q (w 0x2fc63e8884f111a 0x9ec11c8753174d 0x1b4c5e482a304aa 0x14c45cd4ba783fe) (w 0x2fd62c9854697e7 0x2fde408888f0fc9 0xc3a5fcc28f0641 0x2f7a5fdc71701ae)))) (q (q (q (w 0xa41344bdf8e5e 0x2f4606b8bd097fb 0xcc25ffc6890c79 0x23c2198c72f0222) (w 0x1e1a600c1c1036a 0x29ec3f24c038dca 0x1f043df8004980b 0x1f0609f81968f7f)) (q (w 0x1502198c3f10661 0x109a427c7d1109e 0x164c3064c07905e 0x2f2e3398bca9813) (w 0x302e2a08c05023d 0x30360fa81f917f5 0x1f9a607c1430965 0xbfc1cc47e7910a))) (q (q (w 0x304e3a787969823 0x2e4260ac59311dd 0x2e460ff823905f2 0x1e7a60bc4730c81) (w 0x2d545cf4c19882a 0xc3437287629837 0x1f44408888d183b 0x204617080b08fa3)) (q (w 0x30a446c4730a9d 0x205460e4c1f827e 0x184a60ec7151126 0x1cbc5d74a919522) (w 0x30862de8550975f 0x1c541d780db17c1 0x308e1f18b9e97c3 0xc42612cbc10615))))) (q (q (q (q (w 0x6945194c278f8e 0x157a614c715075e 0xe543844c2b8a52 0xeb43b04c2d872e) (w 0x299442e4c2f8cee 0x26a2eec5dd0942 0xefc5f4485d8556 0x2d665ac876094cb)) (q (w 0x6640cb84ef181d 0x18a251cc4591472 0x14a42a94be98bd2 0xeac0d98426981f) (w 0x2f862cc8be09863 0x30ce36984cb0d99 0x23ba04ec2ab0139 0x1a2450e4c3581a2))) (q (q (w 0x1d3c1e18777088e 0x1c04143831e986f 0x2ca61cc28d0eee 0x16642a04c3b812e) (w 0x4e409d8ad8987b 0x9c4139841a8273 0x310631a8656987f 0x156a621c5e50ab5)) (q (w 0x1582622c52f0bbe 0x312639e8c478a62 0x1cf420185e70f31 0xed41e2827a9897) (w 0x21b655e886c876b 0xcf255ecbe50ec5 0x17243134be58096 0x313e27686b2989b)))) (q (q (q (w 0x314634a869715b1 0x8f2629c6350ca5 0x2ccc19d8c558552 0x1140994c578e0e) (w 0xcec5f28c5498b3 0x112a62ac561067a 0xffc1da4c5b85a6 0x2ee262ec44b089a)) (q (w 0xb7c169827b076a 0x142c3184c5f98ba 0x1f6444b4c618b66 0x225e2f4862e8fb3) (w 0x18ba62acb5118a9 0x18aa631c5070bca 0x2dc2632c5df0b4a 0x24409c4b7180d6))) (q (q (w 0x4cc014812e8123 0x4bc0718a1298cf 0x112a509c1e70266 0xb7c13d4c698546) (w 0x111c22683f907fe 0x31b633088d898d7 0x31be17c83390466 0xd0c637873b18d9)) (q (w 0x23745328c6f87fe 0x232c1a988cd118e 0x31bc4664c7186be 0x31be1af88cb06a6) (w 0x864639c3f904f5 0x31de0a0839898eb 0x198446c873b0679 0xd4c46682f90686)))))) (q (q (q (q (q (w 0xce263cc35f1196 0x205a63dc7370806 0xfe413d83430e42 0x31bc46e8353119a) (w 0x31c41af88cb118e 0xa4015831c98e3 0x312e3d58c4a98fb 0x8f463fc73b1429)) (q (w 0x320411b8c6c9903 0x23346378c7918e2 0x233c1af83531196 0xda41a18243118e) (w 0x8f40098a1298df 0x198c4e54a1385da 0x284c11b8a3f18e3 0xbe45ed8321050e))) (q (q (w 0x198c4ce4a138486 0x1ecc509835318f3 0xd0c5b58443088e 0x198c4fd4a1383d2) (w 0x31c451f823114ca 0x2dae3d9835318f2 0x8dc638c66113e1 0x271c51f83531336)) (q (w 0x2dac22582a314ca 0x284e50981e90686 0x116c22e84af1719 0x1c3438789de96d7) (w 0x32060f4812e971b 0x8e2509ca130686 0xc8409582f9008a 0x321633d87769907)))) (q (q (q (w 0xaa40f48c590471 0x316451f4c878486 0x9ec645c9c71913 0x320c5ed844d050e) (w 0x32240974c8d83d2 0x7a46468a65138e 0x281432e89f4991b 0x322c5b58c88991f)) (q (w 0x32343d8842d1906 0xbe420183f9066a 0x90c50982a9190e 0xc7219ac1e90686) (w 0xa9457f442d818a 0x2bfe02386569427 0xc8419382fb1425 0x27045104327889a))) (q (q (w 0x4cc39d80e30cc2 0x7a417c833d025e 0x3dc2a94b6b8686 0x321e01686409907) (w 0x322629f8a9b0ebd 0x322e3778705063d 0x18f2646c7330cad 0x1c141914c919916)) (q (w 0x14a464146ef8dde 0x132c3184c938e46 0x325e28b86d2992b 0x1264cc4d7011d) (w 0x1ec09c47cd8f9a 0x4e60d0815f02c6 0x157264dc7330ca5 0x179c2ae4c9d8bbe))))) (q (q (q (q (w 0x328639c8656993f 0x7a40994ca38c6a 0x28860718a20994b 0xd4c4c88ca51902) (w 0x31a419c4c818686 0xcd45b54c6987fe 0xcf219ac7211902 0x25c0cc4b6b846e)) (q (w 0x329604a80b29903 0x2c62653c38b0835 0x1c841904b198826 0x32ae2cc87629953) (w 0x32b6390821b0645 0x1e5c657c2ad0671 0x32c639b874f0826 0xbe450a82a90679))) (q (q (w 0x11c02184f49967 0x12cc06186a50032 0x168c310861902a6 0xac33d87750b66) (w 0x7740e881310646 0x32cc13d404384f6 0x329a65ac6f50ea6 0x26aa653ca151966)) (q (w 0x32e639d8cb78cc2 0x26bc1dd827b1966 0xbe41908323051e 0x285437c80c29977) (w 0x32ec1ea838b071e 0xc84191828f03ba 0x19744d84cbb85f2 0x1cec1ea89ab0086)))) (q (q (q (w 0xcf4599838b0dea 0x32ec00c8045066e 0xc8c190828f0056 0x269417c89af0262) (w 0x198c4d8404383ba 0x32f6240849a9977 0x26c44d58cbf8a2e 0x28fc660c6630cc2)) (q (w 0x26941a18043024a 0xcd41b28353131a 0x2fe419140438e42 0x330e2f38a3c97f3) (w 0x10c0978a210265 0xcd41a18365134a 0xc8465c8ca68087 0x32a2510c78105f2))) (q (q (w 0x74451086eb194e 0x28863c082f9025e 0xbe419e80451981 0x26945108a3f1972) (w 0x26d43d38cba9443 0xcd41a183651442 0xd4c4c640438086 0x20dc41a4a2186ca)) (q (w 0xcd40218a20906b 0xcd615183368087 0x329a51fcb191429 0xbe41908cb3174a) (w 0x28fe39b8a3e9973 0x100c65dc7371429 0x10e0218c6e9983 0x2e3a27ac09909e9)))))))) (q (q (q (q (q (q (q (w 0x1e5a637c2f91962 0x11a42a94cb19796 0x11402480aa998b 0x21be442886e998f) (w 0x2d42021c3650085 0xd4c49848858652 0x10e0218343110a 0x261a664c5af0aa1)) (q (w 0x119431d4ccb8cc6 0xedc13d4ccd8cfa 0x11c00c4ccf878e 0x1cf438383010ac2) (w 0x8f43238ad699a3 0x6405e83ff008a 0x334419d833d008a 0x1cf4097813318ce))) (q (q (w 0x2c744bb83430486 0xd7c4bd83650c02 0x36c61e4ad78086 0x9dc1eb4cd18e2e) (w 0xa9c609427784e2 0x1c043cb4cd3999e 0x335e31a865099ab 0xcd61ff83350895)) (q (w 0x154a66cc18102bd 0x20dc3fb4cdb805a 0xd7c1a989748fef 0x2b5e0218ad719bb) (w 0x337e1af83691195 0x24b256bc04315ae 0x10e0218ad706be 0x1e743cc86a31795)))) (q (q (q (w 0x27d41d588fa95af 0x338e1ec879899c3 0x1132672c2f914f1 0x190a673c3bf05be) (w 0x1e62674c7750dfa 0x33ae5e5827b081e 0xc9c380866d0eed 0xc9e1e184470642)) (q (w 0x1e6e3cd86f50f39 0x217204ec0490139 0x7fc11f479d8092 0x8ee0ff823a847f) (w 0x1ad23adc6730eb5 0x19bc35746b58cde 0x1ac633786b08d5f 0x90211cc1ff0471))) (q (q (w 0x7fc11e424183fe 0x1ace33786b2847b 0x872347c66d0d1d 0x19bc59f421d83fa) (w 0x2cfe1b58cc090bb 0x284a660c36f19c9 0x19bc6274a1383fa 0x289e0778a26989f)) (q (w 0x88a33cc6650cf1 0x114c293422383ee 0x118622884608a4f 0x18ca34cc6670d31) (w 0x7d410446338cd2 0x28961a38a248413 0x2d2a543c711150d 0xddc5a34b4b86f2))))) (q (q (q (q (w 0x2dce38f8b72968f 0x305a5ffc71917fd 0x1c8c6414c178e3e 0x33b639387869907) (w 0x2062555c72f1555 0x1cbc5b448198e22 0x33a638c8ce896d3 0x30e261ec7131879)) (q (w 0x115c5a14c39879a 0x2f6639d8bd89687 0x2e2a5e2c2751789 0x72c51c4b8b8cda) (w 0x315e37c8c569473 0x2aba516c3471459 0x11645874aaf8e56 0x2e163978b84961f))) (q (q (w 0x2e42614c5951851 0x10f46694b918e3a 0x334e3938740887b 0x2e92628c66718a1) (w 0x1c6461b4ba59966 0x31561948c54986f 0x12539c72914e5 0x1f0c00247cb8f96)) (q (w 0x163e480048f87 0x9ba3e4c80104dd 0x201c13748019006 0xe26411838884df) (w 0x1282401c83d0941 0x210c2504807907e 0x128642284a09047 0x15d2293c84b0a4d)))) (q (q (q (w 0x21ac319457590b2 0x20f643f86e88c67 0x1fca374c8810dd1 0x22641c447f39132) (w 0x15d644785748713 0x1fa241ec88f1079 0x219c3fa47e990ce 0x1fc641b87f08feb)) (q (w 0x1f223eec8370fb9 0x221c40147c9910e 0x1f0e44487c29007 0x201a400c8891001) (w 0x220c3fc48079112 0x149e44185268ff3 0x9ba002c87b0009 0x217c41d426f90f6))) (q (q (w 0x20ee42f8848906f 0x208a3e5c85f0f95 0x20ac3f6482390be 0x20ae4e380188fdb) (w 0x62254c4a90031 0x115c00c445b88b6 0x20fe49b801888af 0x62421c9c50031)) (q (w 0x116400c444f889e 0x117622e801888b3 0x62252c4a50031 0x258c00c44af895e) (w 0x21264dc8018908b 0x62425c9a50031 0x274c00c4859939e 0x219e4e5801890bf)))))) (q (q (q (q (q (w 0x62435c9910031 0x234c00c487b9382 0x22064de801890ff 0x62441c97b0031) (w 0x23d400c4887916a 0x5e00b84b28033 0x12ca444c93b0965 0x4c259400d801a)) (q (w 0x12ce4a688888027 0x20fa415c94d1055 0x252c421483f83e6 0x113e49c844e9087) (w 0x18ca22ec20308b9 0x24a4422463383f6 0x212649f8848908b 0x2162425c9351095))) (q (q (w 0x256442f485992aa 0x219e4a8886690bf 0x21ea435c93110d5 0x231c43f487b928e) (w 0x22064a1888090ff 0x221a441c92d1105 0x23a400c48879156 0x222638e8c388033)) (q (w 0x10f2447cbd9066d 0x1e9461b443d8852 0x22ae39e8c549133 0x127245ac061197d) (w 0x23d628b88d388d2 0x24de28b846d0939 0xf5249dc73b0cad 0xc8c31e82fb0cfe)))) (q (q (q (w 0x84c39086ef063a 0x17842f5801292c7 0x84c17e832292f7 0x269658c8aee9323) (w 0x26e607280f51089 0x26f61a7835b12e9 0x26824e0c69b0d99 0xc8a4e2c3e907c6)) (q (w 0xeac47649c78422 0x8ac22d49cb874e 0x141c31349cf9666 0x62c048818e93a7) (w 0x194a048c18f0126 0x101c225418f845a 0x31ca21ecccf087a 0x113422382d105ba))) (q (q (w 0x30de1ff844a97b3 0x30e65ec8ccf05a2 0xcf221ec43d088d 0x1e1262ac73d198e) (w 0xd418f4c738d22 0x14942918b86997f 0x164c0688546970f 0x48c6028ae88a8f)) (q (w 0x1f4c3728be2998f 0x2f8e3a787988fa7 0xb4616e82d104f5 0x110a16ec10d0f89) (w 0x173c3a54cef87b2 0x33c607388488e97 0x1832679c6ff0ac1 0xbec63b4cf58ba2))))) (q (q (q (q (w 0x17cc2978b9699ef 0x14c40614b978ea2 0x4fc67dc2fd19f3 0x100419d4cfd81ce) (w 0x33fe39e82f906d6 0x340639a85fb17c5 0x243a681c73517c5 0x2492682c9a10812)) (q (w 0x341668284010806 0x326064810b023d 0x1502683c36b17b5 0x218453d8a41143e) (w 0xcb2684c60d10c6 0x28ac2a086e70dbe 0x47c3f287e314f6 0x1d4c3bc4d0b8222))) (q (q (w 0x17ec2048d029a1b 0x13440474d0f8f4a 0x344e07e85509a23 0x3456294871d0b7a) (w 0x345e1f885d70f15 0x346607580ff089d 0x1de268dc47b0929 0x11dc5144d1d89a6)) (q (w 0x34862dc8aa29a3f 0x3400980171095 0x34009885e9a47 0x19c05a4d259406) (w 0x1e945f14d2780fe 0x329602e8ca49a53 0x184a695c36b0675 0x43c09044f989f2)))) (q (q (q (w 0x44c16e405180a2 0x34b62c8861285bb 0x1994335876113f9 0x110c20187b49a5f) (w 0x19ac3af4d31889a 0x34d62fc855c9a67 0x292269bc7490ec5 0x114429f4a498e46)) (q (w 0x1e945534d3988a6 0x34f604083fa9a77 0xe0269fc0c50245 0x350618e832505f2) (w 0x211e27f8803108d 0x350e39c847d0ab5 0x351617c836b0641 0x340a6a3c7a11705))) (q (q (w 0xab45c74d498f42 0x34ca6a5c1ff0cde 0xe7c69b4d338cca 0x14c06a81229a9b) (w 0x1cd42fd879880a7 0x32826a7c74f082a 0x1a6c3694ca188fa 0x1c741e18aa69aa3)) (q (w 0x1c741e18bda9aa7 0x1ebc4ce4d5586d6 0x268a6abc99f131a 0x35664e689c90f5e) (w 0xf0c19287010ef1 0x199c3c14d5b8e3a 0x1e944d84d5d8cd6 0x1ebc5034d5f8f42))))))) (q (q (q (q (q (q (w 0x28226b0cd5f136a 0x358450289b30f52 0x358e23e86509ac3 0xf7c2114d658d36) (w 0x1c8c2948d129acf 0x34ae17c8d2a9a27 0x108a6b4c03908ad 0x2a5a6b5c39f07ba)) (q (w 0x1cf46954d6d8a52 0x14a407e85549adf 0x35a60fe8d689ae3 0x1092691c9af1a45) (w 0x1d343c24d7387ce 0x35de61589b69aeb 0x171a6bcc111065d 0x11626bdc553099a))) (q (q (w 0x12ec50d4d7d802e 0xb7c2244a1b896e 0x1ea420481c915ae 0x208c43a86789aff) (w 0x360e34d86529b03 0x194a6b3c39f1acd 0x1a626c2c69f0466 0x1a663c387890e5a)) (q (w 0x19421fbc82907ed 0x11f434d85650e06 0x361e37e879e9053 0x3312414c7391051) (w 0x2c2a6c4c72301d6 0x1d3434c4d8b8e7a 0x201c56c887907be 0x1e2c36e878887bf)))) (q (q (q (w 0x1a623c4ca410d33 0x2aaa3c5c425156a 0x28ac520832d0dca 0x1ea450e8ad690f3) (w 0xb4c50e8cb09b1b 0x3512658c7a905be 0x363e39183c101fa 0x350a6c8ca410f0d)) (q (w 0x11f424d4d938a52 0x2dbe5b78bb49b2b 0x1f126cbc7530eed 0x14602880c900a6) (w 0x36662eb87451465 0x2b5a6cdc0131ad1 0xeac5df4417882e 0x2f342114bbf8b2a))) (q (q (w 0x174c2e78822979b 0x280c00b8d248b9f 0x349639787848ba7 0x244a3c4c78910c1) (w 0x2f6a6cec9d10bf6 0x3446854d9f8526 0x36862c8860c9a17 0x368e16f82d304f5)) (q (w 0x369610081fd063d 0x369e2b287030cad 0x35f26d4c591133d 0x219a6bec47708fe) (w 0x36ae4fd80170026 0x36b64168a2b0659 0x196243cc72f10f1 0x36be23e8d930f1a))))) (q (q (q (q (w 0x12726d8c5291491 0x2fb42134db388ce 0x15725f6c3a90cee 0x17e42ad4db588fa) (w 0xf9443c4db788ee 0x1944156823890f3 0x146c24d4db98cae 0x29f45744dbb80ba)) (q (w 0x126c57e851e9b7b 0x3706272849a9b7f 0x370e24d802d0925 0x315a6e2c0eb0aa5) (w 0x15026e3c32916a2 0xc8253ec60d14fa 0xac43584cbf997e 0x372e6818b831b93))) (q (q (w 0x116a6e6c8650c19 0x29bc3c14dcf8a62 0x2fac1904a6f8c1a 0xae46b94dd181fa) (w 0x118441b88749ae7 0x89419c4dd38cf2 0x375e33a87689bab 0x35926ecc5f10ab5)) (q (w 0x1ca43a04d658e6a 0x1d826eec9bf1bb7 0x129c2e24ddf874e 0x1cd44b945cb8b96) (w 0x9c0474de18bae 0x30226f1c0b10166 0x37960dd8c098ace 0x17b46f3c5010c5d)))) (q (q (q (w 0x654157809a9bd3 0x12ac2f1809b832e 0x37ae41e889a855f 0xbc26a8173011d) (w 0x2b605680b30516 0x38c145c0611089 0xa2a26ac12f0266 0x2dc4097813301c2)) (q (w 0x22ac23e8c488517 0x1844228301017a 0x2574633812f0266 0x4d25b8c3430692) (w 0x13546f6c06b01e6 0xd0c5b8895b09ab 0xc9e38e832696e3 0x12726f7c7371825))) (q (q (w 0x197455c4df18a2e 0x21145f2823712d2 0x2fe409280e301e6 0x25b439b89a5067a) (w 0x256c39082f91252 0x29042e68cec9573 0x21145da888b1552 0xc4c07180f30b32)) (q (w 0xfa43a2873d1972 0x1c341d58ab912e6 0x7a44af892912da 0x74448581dd11d6) (w 0x2c82189c95b0e42 0x18dc24e4ab98c32 0x18963bc877d0c4a 0x2f9431286210935)))))) (q (q (q (q (q (w 0x106c5ed88450726 0x329c09280e301e6 0x25b465c8cb30676 0x256c39082f91252) (w 0x7443c0831312e2 0x1eb43bb462583d2 0x2c8632e896f0cf6 0xcdc4b782b11661)) (q (w 0x3cc42282310cba 0x1dd2118c95b01c6 0x37d633d8df38f5a 0x54c2d1865d12de) (w 0x1ac03088450186 0x2e3c1dd82310262 0x1be439d89691642 0x24a44b686250dea))) (q (q (w 0x1c8417c81d103ba 0x8c6189897112b6 0x1d3c6378d9f0eed 0x8c44b987a3134a) (w 0xbe4390831312e2 0x257c506835b12b6 0x24a44b68b7103d2 0x11442242318686)) (q (w 0x18962d7854e8627 0x10f2590c67b0ee9 0x2daa21ec4030e6e 0x1b8c3b34b6b8e76) (w 0x2dc61a4895c8ecf 0x31be399869b1961 0xc4a6cfc38f02a9 0x319c19d83370602)))) (q (q (q (w 0x2bfe0228afe8627 0x305a6fbc67d0da9 0xd6c4af4df98056 0x37f603081329bf7) (w 0xd0c09783431372 0xcf402281309bff 0x380e2e6855e9c03 0x34ea702c6890eed)) (q (w 0x1a8c66784450d8e 0x1d1461446c79826 0x12c19b4e078bae 0x154c09289b90932) (w 0x14a4704c71f08d2 0x1d145c9889a9c17 0x38362ca83af142e 0x13f44b786830da9))) (q (q (w 0x1d0c7024e0f89ee 0x183c4308a410f0e 0x1c443938e0d12e2 0x161c344877a9c23) (w 0x25c438d8e0f1c22 0x25cc39385d71c1a 0xffc1fc840304f6 0x382c1ec842b086a)) (q (w 0x242c1a1892912da 0x23ac0f288ad039e 0x257c1a4895d03b6 0x37fc0ce871106b6) (w 0x3822705c23112ce 0x25742948e0b0872 0x37fc1ad834912be 0x1b8c6144dff8686))))) (q (q (q (q (w 0x73c475890b19a2 0x1b8c5194e0983b6 0x29ec38b8cd1075e 0x382e2c8860d10c6) (w 0xc4e39e83130265 0x382c145c28b11d5 0x18344318a7b1c12 0x380a704c5910ace)) (q (w 0x242c6688de10a42 0xc4c0ed81cf11d6 0x2aa44148dc699a3 0x381c6f089731c06) (w 0x76c0e788eb1216 0x13f44b783130b9a 0x334453d88630c26 0x159c1a185911c12))) (q (q (w 0x37fc4b2823112ce 0x10f63d2843c99a3 0x37842eb8d2912e5 0x173418981cf1216) (w 0xab4327823c9c13 0x1e946094e0f8096 0x1f462889689c23 0xf1c0b1888f00f6)) (q (w 0x2584493896d0736 0x197423e896898a3 0x31443bc87af12de 0x287c537857707da) (w 0x383c70889730bfe 0x157c27587010de6 0x1cf42b0833b066e 0x1b7c37185210a46)))) (q (q (q (w 0x1fc453d8a411766 0x3024434886310c2 0x23ac48580db0b26 0x38242b381db039e) (w 0x33444b8831312ce 0x37fc4b282310686 0x22b40f2831287db 0x64a189c34307da)) (q (w 0x242c456823d012e 0xcec0d281b90e76 0x38405c80bb11d6 0x319c19b8045108a) (w 0xc4c0ce8133025e 0x64e1a1823112ce 0x22b402c80e11089 0xc4e0d281ad11d6))) (q (q (w 0xc4c68485930515 0x4cc0978c67018a 0x3422145c5670bae 0x23ac06d83138b26) (w 0xa2c38b819d03b6 0x25cc48585d70ace 0x64c1ec84030802 0x1c5c11889670686)) (q (w 0x15820c9cdff12ca 0x64c6fd428b9666 0xfb6030845a8327 0x289a0c9c19316e1) (w 0x76c0974a1f8e42 0x25ca628c0ef16e3 0x28fc1cd85911b32 0x2c545fc832112e2))))))))) (q (q (q (q (q (q (q (q (w 0x28342b3870f05f2 0x70c09781c51216 0x8c44b3892912da 0x31444af80ef12ca) (w 0x64c4ad87210686 0x22b40ec812e98a3 0x256c1a180ef18a2 0x14c47014c518326)) (q (w 0x7340974cd19bc2 0x1640e681329bc3 0x3cc07188449bf7 0x4c26f0cdfb1bc2) (w 0x319c07981f100ca 0x2e9407988449bff 0x17342af86f10a62 0x25c25d2c92912da))) (q (q (w 0x3145208b91142e 0x2e946048d0910c2 0xcec19e8cb307b2 0xbe4387856712da) (w 0x33044b987270b26 0x4cc0c8855c9723 0xcf45c880450096 0x2e4617c873d0676)) (q (w 0x334422d8be50ab9 0x2e9649485cd1c06 0x3142a085210ac1 0x7c2704ce0117ca) (w 0x38c097813100e2 0x218c53d8e09108a 0x159c0dd8ba51812 0x37fc48582f90e1e)))) (q (q (q (w 0x10744b388eb0b26 0xd0c5068b910e7a 0x6ec4b2819312b6 0x3144475823112ce) (w 0x1e6c15382ec941b 0x226450e81e5088a 0x24a44b686890cf6 0x1e9438e83c31a76)) (q (w 0x29b426985c30aee 0x226638e83c31a76 0x2e466738a1d088d 0x6e44858de11159) (w 0xecc6544ba5834a 0x30c2af85f102a6 0x4bc0e787350a62 0x375a654c84505fa))) (q (q (w 0x1c1418e863d0736 0x375e3908cad0436 0x259438788eb0b26 0x257c4b3889912e2) (w 0xd0c0c9895b141a 0x218c518823118a2 0x37fe03081309bc3 0x28344af8de11952)) (q (w 0xd0c0c9895b18a2 0x148439a8b0a9953 0x3cc0718c3d108a 0x218c53d8ca9018a) (w 0x25c44b2856711d6 0x28344af89671132 0x8c40c9895b18a2 0x173455448998686))))) (q (q (q (q (w 0x4bc0e7890a9953 0x4c2668c0e319a2 0x21140798de180d6 0x22646048ca919a2) (w 0x259462888eb174a 0x64c4ad8a0d12be 0x22661a1823112ce 0x319a6ebc0f31bad)) (q (w 0x33444858845039e 0x2ed44b84cd18bae 0x4c2704c39b0786 0x2572709c0f318fa) (w 0x285c51783d9142a 0x1bac38e890b12e2 0xbf40978321039e 0x3824709884501c6))) (q (q (w 0x218c4308a311482 0x2e942c98cd11812 0x1352430c7270e1e 0x25741f8890b039e) (w 0x159c68483d91ade 0x21846ff80c50e1e 0x29525d2c593174a 0x175c2ae890b008e)) (q (w 0x25cc4308ba50b9a 0x28344af89651132 0x64c4ad8c5111d6 0x8c61a1823112ce) (w 0x256c430c4691905 0x8c429482310326 0x8c610d831c8327 0x118244cc65d12d1)))) (q (q (q (w 0x23aa41cc7bf1072 0x1bdc3204a0d8792 0x1cec44c4ba58dd6 0x314618088449133) (w 0x334633f82190c79 0x18f26ffc73918a5 0x15a46d04e098c6a 0x32be1588cae9b43)) (q (w 0x211270ac5290ac1 0x11a42a74e1781ce 0x64c1b388c89c33 0x38761b0895a9c37) (w 0x257270fc35512b9 0xd841aa895b1b1e 0x259447581931192 0x25726c7c5910b2a))) (q (q (w 0xd841aa895b167e 0x386c4af81931192 0xf242de8a5e9c43 0xbe444c833a9c47) (w 0xd0c1aa895d1133 0x64c464836112b6 0x2e8e5d1860c9c4b 0x1dec3bb85870e86)) (q (w 0x242c13d81a90526 0xf6420083ff07f2 0x25ba713c92912da 0xcec71286f5190a) (w 0x25cc393856d1c4e 0x386c4af8d551c42 0xd544ae82f90e3a 0x23241b0895b0686)))))) (q (q (q (q (q (w 0x86413d4e258326 0x31d61ff8c749c4f 0x38943d7896f1132 0xd0c494896d1aaa) (w 0xd544ae8e1b12be 0x64c464836112b6 0x227c0d48dcc9c4b 0xf642008a171216)) (q (w 0x22b4174896e9b9b 0x6740df86c10886 0x21943af860d0c12 0xd0c44d889f1462) (w 0x363c6e6870d0e8a 0xd544ae8e2512e2 0x38844b9856d0e4e 0x64c4648e1b12be))) (q (q (w 0x22b417487b49c53 0x6740df84470886 0x363c6e686010686 0xd544ae8e2512e2) (w 0x38844b9856d0e4e 0x64c4648e1b12be 0x1ae427d86789c57 0x3140c2815c89f7)) (q (w 0x1c842628d45014a 0xba445684fb0cf2 0xd544ae836112b6 0x1ae44b781931192) (w 0x1b3c28d81ee814b 0x25bc16380a50886 0xec435c817f02b2 0x209c412887307ea)))) (q (q (q (w 0x1f243f887dd101a 0xa141c288691002 0x28d4519860d0cea 0x1e0c15086911c56) (w 0x363c6e68e29142e 0x38944b887450e1a 0x18041a1896b124e 0x15b41b08e1b12be)) (q (w 0x257471089730e4e 0x2960c988c906aa 0x1c346c781b51465 0xf044b888eb0e8a) (w 0x256c052839b0786 0x64c46483610ada 0x38844b98e1b12be 0x576294854c814b))) (q (q (w 0x23240c2c36712bd 0x175c48542a18326 0xb1e201840112e6 0x25cc2eb8cff1215) (w 0x256c4ae82c71976 0x294150836106aa 0x2960c988c90686 0xd544ae83ff1add)) (q (w 0x25b453281931192 0x11a42a642a19252 0xe161fc8a12858f 0x22621d8c3ff1c4d) (w 0x25743d9896f07f2 0x2324052896706aa 0x22621fac3430326 0x25743d9896f0686))))) (q (q (q (q (w 0x2324052896706aa 0x2f6c1fa83b10326 0x25b41d8c35512ba 0x64c46483431252) (w 0x31d21fac2a10e42 0xd0c5ed892912da 0x8f2262c2a10e42 0x3c19b84fb8546)) (q (w 0x111439d81e30206 0x32fc2628a15088e 0x64c1a182f91a8a 0xa8439080a512ce) (w 0x64c4648e1f07ea 0x387c1c28bda87eb 0xd0c4b68447089a 0xa8439081931192))) (q (q (w 0x64c70f88c8870b 0x1f762d7877a898b 0x2f6a412c5170da9 0x24a44b684c518ea) (w 0x131615087210686 0xe6413d87d5066d 0x1be416385a102a2 0x285414380eb0dea)) (q (w 0x257417c8bdb1a8a 0x2324494896d06aa 0x78c1fa87210326 0x2944b3838503ae) (w 0xa841a184c5088a 0x25b439082a10762 0x64c46483431252 0x16641d78a42814b)))) (q (q (q (w 0x30e2150c7170e8a 0x29470e438583d6 0x205a052c1931192 0x3e465643b18796) (w 0x2324052818487eb 0x3e470b40a58326 0x13163868cd2830b 0x16842d68a450025)) (q (w 0x209e28b862e902f 0x22660fb81f90655 0x2842521c3550e81 0xd843a04c398ad6) (w 0x32ee2b5870f18eb 0x274267fc46b0a99 0x1c4c69c4d8f87ca 0xbf46b44d398b22))) (q (q (w 0x244a6e6c31d0642 0x47a70bc8f30286 0x385a70dc34d0382 0x154270bc1a9036a) (w 0x164c5744e1d9a32 0x2e42274e1f81a2 0x2ecc584830c9c43 0x3896388856701b6)) (q (w 0x1d02713c6a30f35 0x3d47104e298e56 0x1d02715c5511c43 0x38be4db8e2d8ace) (w 0x16041a487111c56 0x113a718c72b0af6 0xc8418e82fd0436 0x38d6079844e9c67))))))) (q (q (q (q (q (q (w 0xde41e18e3301c6 0x38c64e68e3112f2 0x26dc4bc83491c59 0x38c4385871b0e3a) (w 0x38b2718c72b139a 0xd246bb8e338e1a 0x25e271bc6eb0e56 0x26da71bce370e42)) (q (w 0x1cac1a48e331c56 0x15fc2bd8e311c6e 0x2e44c84e398b02 0x64c4498dd7089e) (w 0x16447198a9f06a6 0x375e386872b1a72 0x375c71dca61136d 0x15fc2bd8e311c6e))) (q (q (w 0x38e44bc83790b02 0x375c2b38e3a9baf 0x15ec2c08e3912f2 0x113c05c812e9baf) (w 0x26fa718c3791bda 0x15426a1c65d1a86 0x38e67108e378e3e 0x18ac3d98d431391)) (q (w 0x15ec6eb89bb03d2 0x375e4c785810afe 0x30e271dc56b0e81 0x38fe1aa8e3d8e56) (w 0x26dc68c87230aa1 0x39062bd85811c7e 0x402721c5170c4d 0x39162a680b9006e)))) (q (q (q (w 0x391e2bd85810aa2 0x1c44724c72b1485 0x26dc38f8e469c97 0x234439589791976) (w 0x223607d888c9c9b 0x3934727c147089e 0x39044bc8cbb136e 0x23444c7872b0af6)) (q (w 0x15ec7274dd79bae 0x1cac52d4e419c8e 0x15b4726c3551c8f 0x394633189609c9f) (w 0x2c4a729ca11136d 0x26dc4bc8e558ace 0x2734395871b0e3a 0x39663878e2c9caf))) (q (q (w 0xd3c3958e5b936e 0x397e2b687409cbb 0x25e44688e618e22 0x39742a88d191c42) (w 0xd3c395857b0b02 0x363c2114e579cae 0x1df43ba839b0f42 0x26fc34f8dfe9b1f)) (q (w 0x1b6410f8a73171e 0x2c4c3a08aaf12f2 0x27445158a4107ca 0x1dd46c787a1105a) (w 0x1cac4e189390efa 0xd3c7144a73869e 0x15ec2c18df49b1f 0x26dc70e89789beb))))) (q (q (q (q (w 0x350a731c70f0e22 0x37d44e4857f0b02 0x37d64e68e571376 0x38aa72bc2c7136d) (w 0x18b2715c57b0b02 0x37d2316c7ad0a3a 0x268c4c789cd0e32 0x1bac2af4df59bae)) (q (w 0x399e2bf85811ccb 0x39a62bf85810abd 0x39ae1d5859916dd 0x39b60ce81dd11e6) (w 0x18ac31485170f6d 0x1cd44e883e51cda 0x15ec2bf8e2b136e 0x1c343ae89a3069e))) (q (q (w 0x39c62b58ddc9cdf 0x3902739c70d069e 0x1ce473989b71c3a 0x399c7348e6f11a2) (w 0x37d42bd8581131e 0x397a70ecdd71346 0x3906386834f0e56 0x15fc2c08e651c55)) (q (w 0x38cc4db8e4111a2 0xd3c6fa8e1d1376 0x263c3958dd71346 0x37d610d83249baf) (w 0x1a9c70ec4790ca1 0xe546fa4e2b8e66 0xc72720c44f02aa 0x1e52733c37b0426)))) (q (q (q (w 0x2732734c7330d36 0xd3c3a04e6f94b6 0x39d62948af29ce7 0x25e473bc4691925) (w 0x363c3878711136e 0x2ddc0064e799346 0x270c227815108d6 0x118c38f855296ef)) (q (w 0x39d468f8b77002e 0x2dde71085291386 0xbc41d3887d1775 0x25e25ddc45508a6) (w 0x1d145dd886190c2 0x2744294872b0e1a 0x2dde2c389a316ee 0x39ee4e6871b1989))) (q (q (w 0x2dde710852916ee 0x11ac2318d7d0ac1 0x2ddc2a8854f0dd6 0x159c4db85291c42) (w 0x270c49c89bb1cf2 0x38e25bbcdd7131e 0x1c3c6c74e398a52 0x3404381769cf3)) (q (w 0x21e4e1844f02a2 0x5de0ee81d102a1 0x3273ecb1312f1 0x17a452286290a16) (w 0x179428086289cff 0x54407680869d03 0x3a044e1844f1cfe 0x39fe39c8d62810f)))))) (q (q (q (q (q (w 0x1a444df8e838c6a 0x244c0d5878b0cc2 0x22cc2e685e90586 0x1c431483e512c2) (w 0x4b428589d100ea 0x2e406080171986 0xd3c4e18e81010e 0x3a1638c8ab88f17)) (q (w 0x2724743c65d137d 0x157c3d687391d13 0x142c4e68e850c4e 0x29144e880171cda) (w 0xe3c1cb83e31986 0x5dc0a989130182 0x1c3c3c581dd03a2 0xd3c4e18e39136e))) (q (q (w 0x38e628380168f17 0x263c4d18dd70f15 0x17ac3cd478b96ee 0x3042af4e858d42) (w 0x179c39a862f02ee 0x5c006844e9d17 0x1324747c5071d1b 0x1e9c7454e919386)) (q (w 0x2c4138808e9d17 0x2400b80990832 0x2c46cf8e408163 0x108450b82b50b9a) (w 0x22cc39188351482 0x25e444a888b1226 0x1d8c0ce81a3036e 0x1d141d58b6f1776)))) (q (q (q (w 0x16c44e688f30e1a 0x161c4e185af0b5a 0x27441f2872b069e 0x2ddc3c58e911d16) (w 0x2c64c789a31bae 0x10661868b091575 0x114c17880db074a 0x2c26387834f08a2)) (q (w 0x37d437586f11539 0xe541c78b0912f2 0x113c479815102aa 0x3423b8dc29777) (w 0x270c2278bbb0b6a 0x22ca5ddce910b0e 0xeac0388b6f036e 0x13344e688f3093a))) (q (q (w 0x291400b85b30b6a 0x2c44db870f1776 0x3a4474589d107ca 0x2ddc3c585871386) (w 0x375c4c789a3069e 0x1d430e812c8163 0x198c32e8961137e 0x2eee23684948c3b)) (q (w 0x113c0bb806b0259 0x272430e8b769b3f 0x16bc4db40b18162 0x1876386870f139a) (w 0x26dc0798b0912f1 0x5b4710844f11e6 0x1e2c2c380b10172 0x662058c98f1346))))) (q (q (q (q (w 0x342f6862f09d2 0xebc4e685b30f62 0x25e41788349061a 0x215407983910fae) (w 0x113c0a8815511e6 0x31405c816d1576 0x161c22884531386 0x367c0b6c1e90e1e)) (q (w 0x270c522801689d3 0x2dde06d830c8f17 0x16d44e688f3075e 0x21543eb878b0b66) (w 0xd2417889b70e1e 0x5c2da88f28f17 0x1e2c55d8a4501b6 0x161c22884531386))) (q (q (w 0xde4097478b936e 0x5b4274878b12f2 0xc820b6c9b703d2 0x17140a9871d076e) (w 0xde471881db039e 0x13a605f80b902da 0x26dc2b3870f1589 0x25e22e2c9bb0e56)) (q (w 0x159c39584e9158a 0x26dc387816d1376 0xe3c1e0815489d3 0xde4118c2310f17) (w 0x113c2e2897901e6 0x113a0b6c16d09d2 0x8c61bc8e210462 0x54c274c1cf025d)))) (q (q (q (w 0xc84513838f0b8b 0x1c8c1bc8231017e 0x19844df42319c42 0x1cd42b0847d144f) (w 0x175c7068e7a9577 0x258455d89d107e2 0x4c40f489bb00ea 0x17140a48913025e)) (q (w 0x25e438880c111e6 0x25e20a4cb710e56 0x1ac09a45c595ea 0x76c0e78150826b) (w 0x52422781351577 0x2c40b682311c42 0x158209ac98f1bae 0x18d46dc41498e72))) (q (q (w 0x26fc0b6c73908fa 0xdf4562c9610cc2 0x87209ac0b1026a 0x18ec0358b718526) (w 0x1c7c23488f516e6 0x19844e489bf0c6a 0x1dea6cfc9610cc6 0x1d40984df58792)) (q (w 0x196a720c37d1c63 0x1ce454b465b8d4e 0x39ee7208ac4952f 0x159c4dd80870172) (w 0x1d0409a80b11bae 0x2c2043c98f0e56 0x26da09ace211cf6 0x38ba043c135010e)))))))) (q (q (q (q (q (q (q (w 0x26ec4c7872b026a 0x21e058808703d2 0x38d209ac5111d1d 0x1d40954e218172) (w 0x25e47108e409c5f 0x21c1a981930692 0x25e2043c0b1131e 0x1c3c38889b70462)) (q (w 0x21e6eb80b1010e 0x2c610983770639 0x1c3c4db870b1989 0x346410d844f0182) (w 0x15520c9c70f136e 0x55422785bd08e6 0xc9438382fb05fa 0x26dc1e18d190326))) (q (q (w 0x1c2c386870f139a 0x8c6724898e8327 0x38d64dd8e218ada 0x39062b58cc5136d) (w 0x26ea73dc2131589 0x36c44db4e8b9cbe 0x14a44db4e8f8ad6 0x2b12748c56b1c82)) (q (w 0x3a4e6eb878b0162 0x2fc19183771589 0x39ee73d87211d26 0x113c747ce8f0e81) (w 0x375c0c98e7b0172 0x21c46883550e56 0x17f43cd4193931e 0x2a5c4df4e7b8d42)))) (q (q (q (w 0x1d3c1e387769d27 0x392a74ac6890e32 0xe3c0aa80b91d22 0x32ec4db871f0ef2) (w 0x3a443a04e4b8e56 0x1d4c0aa80b91d2f 0x392c2d78e8a9d33 0x32ec4db871f1d32)) (q (w 0x392e39583550e22 0xd5472587b11d15 0x113a725c7110e56 0x3a5c745c0b901f6) (w 0x1c7c1aa8e4b1d33 0x1c443958cbb136e 0xd543958e989c97 0x179c2af4e998e3e))) (q (q (w 0x27442b687351376 0x203c43e87450e82 0x23cc06783af061a 0x14a472589cd1d32) (w 0xbc43888cbb136e 0x1154229819312f2 0x23441aa872b1bae 0x39020c9c98f010e)) (q (w 0x57c58985871c8a 0x1c7c29488150fde 0x32ec06789b7061a 0x1cac09b830505e2) (w 0x23440d9870d06aa 0x40a720c8f30756 0x234405c8d191d1e 0x25e43908e970e1a))))) (q (q (q (q (w 0x1c341aa872b1c82 0x1cac74b4e4191a2 0x1c84468870d06aa 0x2e407c844e9c8b) (w 0x39164d18e411c8a 0x1c7c7458e911625 0x39144bc8cbb136e 0x23444d1872b1c82)) (q (w 0x27344c780870326 0xc9410983809c83 0x2e41e78e458642 0x350a725c71d017e) (w 0x18747314d438bd2 0x189c3408e389cc7 0x26da71cc7ad0eea 0x398c71c85af1ce2))) (q (q (w 0x17a42af86f50e72 0xd546a189c91386 0x39126a1c71d0182 0x263c6a18153071e) (w 0x234438e80bf0172 0x64c72080871c96 0x38844684d439bae 0x38e631a8b729c43)) (q (w 0x15443b984690c7d 0x26dc5628213064a 0x350c4dd8e210e1e 0x2e472080870e3a) (w 0x2c4a05fc0bf0182 0x38863958d438ada 0x28b4722caf7136d 0x244c1f181a70222)))) (q (q (q (w 0x30405c813f0b6e 0x150c2c38e44945b 0x20543f78a9f02be 0x6cc1d280cf061a) (w 0x11442298a2d11e6 0xbc406080b9026e 0x391638d8cc8945b 0x26ec516856b136e)) (q (w 0x2fc4bc87111c42 0xd5439580b90182 0x268c4c7808711a2 0x33fa05fce410326) (w 0x306294871b0b5e 0x113a516c56b136e 0x8441c04e218182 0x2342725c321064a))) (q (q (w 0x28b4387898f1c92 0x21c71089b711a2 0x28b605f844f1c82 0xd54710c72b1421) (w 0x2344738c56d1cc7 0x39f468c8e4a9d1f 0x5640aa8395071e 0x15b44d1872b1bae)) (q (w 0x3a3c4db871b11a2 0x2fc2278a2d1376 0x39044c780870326 0x64e2948af6817f) (w 0x2fc4798e8b0b7a 0x28b44dd8e8f136e 0x21e4c780871c82 0x3b40be80270259)))))) (q (q (q (q (q (w 0x2fe284862e804f 0xe562af84eb0ac1 0x111c22682a51651 0x2d8a516c9c31272) (w 0xd1c19641cd839a 0x106257bc2f10222 0x1144229871701b6 0x2ca62b48e1e8833)) (q (w 0x375e2a884cd0aa5 0x2d26bdcd7b0aa1 0x36b42114e1f85ce 0x39060d7860c9b5b) (w 0x4d2725c2c30849 0x1d1455541359386 0x1cbc3a28deb1cfb 0x114c2e685e713a2))) (q (q (w 0x3a2e38a82f108aa 0x2bda671c74319c5 0x17a44898e8f87e2 0xbc438a86e91042) (w 0x1d14397845508a6 0x4c242855c9d2f 0x8d427886b29d33 0x18f211ac6570ca2)) (q (w 0x72c3154e9b8cf6 0x1e546e487989d3b 0x3a7e234863a9b93 0xbc438a83450619) (w 0x17c1be82669d43 0x3a961d2830c9d47 0x1c3c4db8469181d 0x1c7c6624c0f8e16)))) (q (q (q (w 0x3a9e2eb8912998b 0x303a556caad0659 0x207c3f48e1b018a 0x15b41aa872b065a) (w 0x1cd46bb4e1b8db6 0xf944e88d9d1aef 0x1d043878e1b07c6 0x15b44c783550e56)) (q (w 0x17e40094d9d91a2 0x1574690857b1c37 0x244c23f84690a9a 0x1e9429489d107e2) (w 0x1c3438789cd136e 0x3aa64d189c30e16 0x14a4690c71b1a41 0x1cac75487409d57))) (q (q (w 0x1d02754c56d06aa 0x3abe3958ead8db2 0x3abc3958ca90f0d 0x22844108aac9953) (w 0x27343d289d11952 0x36744d18ea91c9e 0x263c1aa872b010e 0x3a4a654c8d10ada)) (q (w 0x35644db865d0a52 0x15b43a0870d0e1e 0x263a6cec72b06aa 0x1592727c8d11ce2) (w 0x11bc37a8013090a 0x25e433d8d7114e6 0x16f40a18e290e22 0x1c6c29489c311e6))))) (q (q (q (q (w 0x1d4c2c181549d27 0x15ec2dc8e9882ab 0x270c33d8a731d33 0x3a4c0ac81550e36) (w 0x70472789b70f76 0xd542b681111226 0x107430087810f72 0x263c4688ca91b3a)) (q (w 0x2742749c087001e 0x35de7278e931aee 0x1c444bc846f1ae1 0x1c6c53981551c52) (w 0x394c340800f0b72 0x17ec00987b90f76 0x7046bb857f0bf2 0x4444898d9d083a))) (q (q (w 0x23441aa856d1952 0x263c39580871386 0x3c46104a738c02 0x121469a4c218e36) (w 0x375c2bd81510026 0x1c444bc80f714c2 0x14a438d8c211b1e 0x3c4e18e79136e)) (q (w 0x32a62948c20890b 0x180420e84850f71 0x35c61a18740890b 0x15fc55d870f0266) (w 0x3c23f80610aba 0x15fc70d81509aef 0x3c23f8eab0aba 0x26dc70dcca91b3b)))) (q (q (q (w 0x268c39589c31aee 0x4b422081309cf3 0x4bc2bd8aba8883 0xde429480f714c2) (w 0x2d1c1fd84429d27 0x1d8c489839b039e 0x224c02f82e5145e 0x213454f89611482)) (q (w 0x38cc69c859106a6 0x25e41bc8e93136e 0x1ed4386874515e2 0x12144d18e79139a) (w 0x1cac00789c31272 0x3672242c9d10c02 0x3a4c53087b90b7a 0xc32426c529001e))) (q (q (w 0x3c440788f3075e 0x1d14220887d018a 0x1c4470d89cd0f72 0x21344bc82f10692) (w 0x12142b389b700c2 0x115422989c313a2 0x2c2a242c6010e56 0x3974426c7350a52)) (q (w 0x224c6bb89a29127 0x121442689b70ace 0x263c395808714e6 0x2136281849c890b) (w 0x1712449c47f15f9 0x9a2530c00f1d26 0x25e402f82e50426 0xd0c1a9834912c2))))))) (q (q (q (q (q (q (w 0x26da539c72b0e82 0x29863958a611aee 0xdf46bbc66112c1 0x15fc4df8abb0266) (w 0x184294855d152e 0x29842b389b708fe 0xbc44304a61801e 0x1d1473e889b107a)) (q (w 0x173439a870d13a2 0x386c2ae8561139a 0x115422989c308fe 0x29844d185290e56) (w 0x29844d1834f1cb6 0x21864c7872b010e 0x572530c47f14fd 0x5762b6860d0b0e))) (q (q (w 0x1740558d3d0891 0x22cc04a814105a2 0x6fc489878b11e6 0x6740d48e17036a) (w 0x2ae00789c31272 0x1fac0278d3f1989 0x5744348a610a52 0x15b41aa84690156)) (q (w 0x1c442b68af08157 0x234405589790283 0x1cac38d8e6e8157 0x2b920aec56d06aa) (w 0x3c4e181551d32 0x25e473785cd1a2a 0x15b41aa872b0282 0x23440ae80ab02ba)))) (q (q (q (w 0x57673889b68157 0x5723c5ccbb12f1 0x26da055c8d10156 0x39bc38d871d0f16) (w 0x5762b683550e56 0x15b41aa872b1cdd 0x1e2e4c7886111a2 0x1bfc37a847f0ac9)) (q (w 0x1b0c58389c89167 0x108c21286110736 0x228444f883510ca 0x17342fc8aab0026) (w 0x55c4e883e51166 0x1d4c3a7858302aa 0xd5400789c30e86 0x2ac4d181c10ada))) (q (q (w 0x393c4db40ab91a2 0x21843c589c31b3a 0x5ac2a84155810e 0x394c29485bd0ef2) (w 0xd5439580ab02aa 0x2344043815d0ada 0x1e2c4c7848510c2 0x55638c8b208157)) (q (w 0x120431a822f1919 0x5ae37f877882bb 0x12162bf85e902a1 0x160e37a86ff0abd) (w 0x2c2a361cc950ef5 0x1a1c3be86eb0de2 0x4c2db838f072e 0x17a42f2848502ae))))) (q (q (q (q (w 0xe5e00789c30afe 0x1e2e3d881e90c55 0x26ec04383971551 0xbc441e43978156) (w 0x227e0d9842290c3 0xe9c459cb5515ed 0x69c2d88d1312f2 0x29fe489815107c6)) (q (w 0x29fc55dc5e91551 0x1cac007856b136e 0x8bc6514a7f869e 0x29fc3a04ae58912) (w 0x29fe1a7870d0e56 0x3a2c24280ef12f1 0x3c23f812d0aba 0x145c4e44b2180c2))) (q (q (w 0x2c825aac6630936 0x273453f88d102ee 0x26ec1cb8b27001e 0x5de4c780870156) (w 0x25ea53fc2f10619 0x1eac511862b0a16 0x2bf464e80129447 0x270c590c47f148a)) (q (w 0xde40834b2780c2 0xb1a646c133025a 0x12145544c958dd6 0x21c05589bb001e) (w 0x34562858628890b 0x25e400989d11d2e 0x16c46898e811446 0x39ba69ec1e31386)))) (q (q (q (w 0x179c4134d3f8ad6 0x34f469f89b69b3b 0x34f64e683550e56 0xb1c4db856b0989) (w 0x157c51186eb13a2 0x34f42c0857f0af6 0x2c9c46883551386 0x5dc4d1848503c6)) (q (w 0x2ac4dd8397139a 0x108a043c087131e 0x12c55b40ab834e 0x3cc092844f04ca) (w 0x18f433d896301c6 0x774390837b0426 0x2acc562417783d2 0x244c1f18e6d13a2))) (q (q (w 0x7a44d1834f03a2 0x1b2a1cbc70f131e 0x19ec5c78825054e 0xe5c4e687ad159a) (w 0xe5e4e189390a2e 0x26dc242c0f71c31 0x5de0bb83970b03 0x124c296804708b5)) (q (w 0x11a41638b730056 0xe5e49c851711ea 0x1cac1cb8c39136d 0x263c0bb88d106aa) (w 0x14a416341778e42 0x15ac4b1c9b7072f 0x18c43d68e6e9447 0x4c09a4d3d8e56)))))) (q (q (q (q (q (w 0x1eb433d87750ea2 0x14442838a5b139a 0x270c1aa8a231a7a 0x1d456241358e56) (w 0x2b16249849d008e 0x11b400b8013089d 0x177c7408ac508ca 0x4d446885170c52)) (q (w 0x1c844c789c302ee 0x1c1407180c2826b 0x11fc24d41778e06 0x5dc69ec44f00c2) (w 0x4d4043846d02ef 0x1ac0bb4d3f8a2e 0x21c28b8d3f093a 0x288c7314177826a))) (q (q (w 0x263c390817711a2 0x1c8409a87031cae 0x5de0718cfa826b 0x268a67dc5e70c4d) (w 0x14b42a84d3f9ce6 0x268c0f488d09c2f 0x38a270dc34f06aa 0x386c727c1350c3a)) (q (w 0xd4c7274e1b931e 0x393e4c782e512c2 0x13c4729c0131d19 0x270c36a86d309a6) (w 0x4d430a8e4f0aee 0x386c3d988270f66 0x365e33d8d968c2b 0x263c39586151a7d)))) (q (q (q (w 0x394a09ac1350c3a 0xa9436846159386 0x34fe1f28b6e8c3b 0x2344296806b08b5) (w 0x11c68c8e91198a 0x24e447a84690926 0x24da70dc5170e42 0x5dc69e8e4f80d6)) (q (w 0x386c4db856b11a2 0x4d604381350a2e 0x1a3a590c0611641 0x386e31f8d3d852e) (w 0x1612729c5010939 0x190470d86fd0b46 0x113c079821b0076 0x21c0bb852f0bbe))) (q (q (w 0x2c9c72986150e42 0x84c7284e1b826a 0x386c285849c9ca7 0xc8c1bd8e509c37) (w 0x113c07182fd1ca6 0x2c9c3908e1b08da 0x331270dc1351392 0x1d47284e538a5a)) (q (w 0x386e09a89c91c36 0x8c62b5870f0461 0x392272bc6350c81 0x1c3c70d88d10ad6) (w 0x205c2a64e1b931e 0x205e4e18d190a52 0x18942d687031711 0x11a440b854f198a))))) (q (q (q (w 0x270c3908e1b136e 0x177c59a4135826a 0x205e38c8c848c4b 0x2cd64c781350b89) (w 0x32162ef85e50c29 0x388a70dc3e50841 0x11a42494e238e36 0x168430a84771c93)) (q (w 0x2c244d14e5b8b5a 0x39760ee81e911e6 0x23cc20cc3af0831 0x161c2d985b5139a) (w 0x39b652286149cc7 0x273420c88f30b4a 0x396c4db8e630b0e 0x18ba737c2f10692))) (q (q (w 0x2c242f289a30f62 0x16dc2d188f30c2a 0x234472e8e631cde 0xbc472d89b70ad6) (w 0x1852584c5870692 0x13242d18e5b8a02 0x14042d286149cbb 0x13242c3841911e6)) (w 0x20cce5d139a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,8117414157133615931525),(33,15099961385),(38,91268995678343),(40,540414923435365266912758265446764116172825),(41,693273021504043192437245681669),(67,12215083075),(72,26125523834744210752942738446213621525698821931025),(77,67102983767833649421090950),(78,113260906135695),(82,11274756136),(85,96716463925156082222358553),(86,66800826099900788803485832),(88,869298094323605652),(95,9445746397715132317841),(96,139103322153093),(100,693273021504043187489376247827),(154,123707273420867),(156,25942836127355921462632720756362311845709443399697),(160,53330005368857),(164,15503868102),(167,837758051981418645),(170,1153060609606951132),(174,140203236073607),(181,9445872510600199430332),(182,127005808197766),(187,99516138332307),(194,6678478045741919027240),(199,9076870067985174683817),(201,139102986608788),(230,87421443276945),(260,1315075283132653572),(270,810742502202318980),(273,10847144907794660253702),(280,100061262929945),(282,628947897750357090497287733383),(284,819750800968704134),(285,1035927981531660455),(286,1035923583082487942),(287,1035927981128999046),(288,1035927981531652230),(311,14794766160564486242338),(315,1135011022027219100),(325,1107994372333822118),(336,314474553264204533479919493149),(343,68010157747890537750462598),(355,134155184283858),(360,8633945523490613641361),(366,119988322814686348131360772),(388,11363464596172608667668),(393,21103847432788343701251629107351101460),(398,846777897163456660),(403,633901771793477300343650123924),(408,93696436745360301518741529),(410,9445602261634725044384),(411,104465954168998),(415,828761848849604741),(450,5192923326925168382534466739126417),(452,124826092160020613624643610),(458,16510501071),(459,16376365269),(472,9002839870919159423133),(474,8633945525139679756445),(478,9335106447525364908189),(495,34894767841059528424976400193305442996530736103458),(502,7785255666367503343748),(506,828761849185149061),(507,120897230824728158263427102),(509,8633945526239057166495),(523,5192928282312693409309253218615455),(524,557139818541076697582825545778),(527,93391917921215851992055840),(534,846777897163456533),(542,631425893227580087885358186656),(544,1157531217375166600),(551,80273342496835),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(560,178125984538628),(578,120960574726297),(592,15053020595190753755202),(594,923326993851793540),(596,932334193106534532),(599,986377388634980484),(601,119860593524899),(610,69827377692728),(618,6789217063027384459304),(628,869295893823824020),(634,71939277558301698171330705),(636,106389641527147773028835360),(637,1035925232349929606),(659,1787978535727161362),(675,2352999700990719471290939779293209),(679,120960574849172),(683,93696104730989123407880214),(686,1818822),(689,1818831),(698,126035018123768025208995866),(704,990891434092167235),(705,2056414),(738,98961952628791),(741,1135030266232471708),(743,122408425186410819356295234),(745,1144034165945630846),(750,311992929939422357805041467422),(773,240188780772708476631948460052),(778,119860593524803),(782,77380144857966262831538351),(786,9335065932174169096346),(790,76473450434700800018350225),(793,224307217981506),(799,15839297700),(802,130857387319462),(813,77078097838972647616594086),(828,1639371844329504812),(839,1135039063399170220),(844,1720444884026638398),(855,1144046262788341966),(856,1080995317645164718),(857,1144046262788145326),(858,1144045712428351662),(865,77380587521268440410587296),(867,348491518001465400756512812298418118918306),(884,130568490055422470280331314),(887,1022418282630906004),(933,14093884494344469831742),(941,1144052860663316666),(947,114852565071885135562563644),(957,1153060608667254972),(959,762606126184779812882075762713),(964,1589840494832894014),(965,9335065933273747693721),(973,1153061708313116862),(974,113260906021007),(991,14351864145614343290884),(992,8191210140627843129491),(993,14499438098204019703812),(994,14647012050793696116740),(995,93394131665628081068408852),(996,14352044302795457003554),(997,14942159955973048942596),(998,15089733908562725355524),(999,945855437886095507),(1000,1032479775975929095683020595220),(1001,309512818362206001126114238484),(1002,9445602263833815408807),(1003,3547445),(1004,3137845),(1006,9445872506202488479932),(1011,3449113),(1012,3514649),(1013,3547417),(1014,3350811),(1015,3514653),(1016,3547421),(1017,3383583),(1018,3514655),(1019,3547423),(1020,3252517),(1024,14499618255385133416482),(1025,14352044320389790793794),(1026,14610298719827390726178),(1027,14499618272979467206722),(1028,14905446625006743552034),(1029,15089914065743839068194),(1032,72845455256526777146785932),(1033,8191210155471317229725),(1035,1153060609606951100),(1036,2287643992259098345492),(1038,3137847),(1040,3547447),(1041,14942340130748496445506),(1042,1153054011597529264),(1043,1153054010859307168),(1044,140203907670238),(1045,129202415255684),(1050,3547457),(1051,3318085),(1052,22972136520616394549673988),(1053,3318097),(1054,126035018231867610875183154),(1055,80273342496803),(1056,14610298737421724516418),(1057,80273342496875),(1058,756685010740740136),(1059,277330608654923736974124138512),(1060,954843394345042004),(1061,864771401797632064),(1062,132505044287624),(1063,126034796753829742013726740),(1064,9076897086833690108082),(1065,37782326460230225082359833),(1068,1134987379439861884),(1070,1144045712428294318),(1071,1143994578694602878),(1072,1032478869355459468289500438581),(1074,3514721),(1075,1080944183911415920),(1077,819735405523927094),(1078,3121511),(1079,3449191),(1084,124826276771579287373799446),(1085,1035908187637710950),(1086,124826092412252981700476978),(1087,684627416702812184),(1088,1008886589873487968),(1089,810728206269186100),(1090,12349530275),(1091,657604719426961424),(1092,9445872477612233072813),(1094,120960574529669),(1095,8634116662475946909868),(1096,114852565098911131373248581),(1097,13758431367),(1099,1153045213624926367),(1100,11437512784544570728483),(1103,96716463925156082222342169),(1109,8486448130995493683368),(1113,19607431447974447308873147609761701913),(1114,1085494518890045575),(1129,14295892104),(1146,132506252386440),(1162,711649014467035166),(1179,132506251755653),(1181,1040455772025577638),(1201,134155183226947),(1213,9408893443614701092999),(1224,9002839869818842284179),(1234,77077654905422054654574754),(1244,7859069664260307075112),(1246,100067638255673),(1248,9445881516151260635312),(1250,1144014365272825887),(1251,73751264213560905203613829),(1253,810733703222796349),(1255,63777626210742465494925444),(1257,9445818456959444811983),(1285,96716463916146683877253149),(1286,9334921799940239065116),(1287,131956831862838),(1288,64877092315192),(1289,1053947328648847525),(1290,1107989974287311029),(1291,14093884498194169839678),(1292,14093884498192558907423),(1293,7708157486397560741648699153326157),(1294,9408893426020367302818),(1295,869294245831483545),(1296,105565330546729),(1297,1098999261330694169),(1298,11363577188362450542617),(1299,15435587625),(1300,140201827098822),(1301,3383607),(1302,633896936090216858975716245571),(1303,14093884498192760234015),(1304,3416445),(1305,2535603292888472296343975930331168),(1306,2535603292888878138225496202870816),(1307,1153061708313116883),(1308,70730462401132714161070237),(1309,9445881522748330311893),(1310,17114579154),(1311,77077654905422054855901346),(1312,3383679),(1313,531488533610160153),(1314,1843407),(1315,1098995421160833157),(1316,117112082702469),(1317,762606125262424593148619759641),(1318,1067452076055724084),(1319,1067469668241768532),(1320,9445872512251077689564),(1321,833250047998459944),(1322,869295893823824008),(1323,828761848581243016),(1324,129756667748521),(1325,68727396302904),(1326,869287647486615688),(1327,9408979022452780179644),(1328,14295302279),(1329,3121473),(1330,8633945525140149616802),(1331,869283249036984350),(1332,55616233018501827335094302),(1333,9408979022453115945148),(1334,1148557007965921461),(1335,2576168112700718175857000131002400),(1336,3449141),(1337,596745435251661434641455800375),(1338,2548021),(1339,64877092077621),(1340,1148519072331612319),(1341,3416405),(1342,2352999702804366491168061698342932),(1343,93091568025198314727579668),(1344,1139544862318411972),(1345,1139544862318411989),(1346,833201119059836952),(1347,1387138925356941332),(1348,1040455772025577641),(1349,127008761110697),(1350,135255434215590),(1351,8338612924538794868760),(1352,11843246595068828188704),(1353,2629941),(1354,104465954169010),(1355,1892562),(1356,14093884498194169970782),(1357,3121493),(1358,135255031431327),(1359,3514709),(1360,833265441161150488),(1361,1098999269653364941),(1362,14093884498194169970750),(1363,9445881522748867313852),(1364,1818759),(1365,14093884496543291547703),(1366,93696104848086012321521686),(1367,11437377678205419708454),(1368,70729023410963282522292359),(1369,17114603655),(1370,3137857),(1371,132506252263560),(1372,76473782561664169179316385),(1373,15100797063),(1374,2535603292888287801877792377241620),(1375,2629943),(1376,70729281728435107755532450),(1377,7822288786995836600404),(1378,936856486847651907),(1379,117111746961556),(1380,1153054010859290784),(1381,6715303975492518330420),(1382,1153060609002799292),(1383,9445872506202152771765),(1384,9371635122109512581172),(1385,9002857885867424759977),(1386,8855126288044705611828),(1387,633902378211998707192077582498),(1388,2150158270771006118241827568320546),(1389,77077913407565104177053858),(1390,9076626847213796270215),(1391,9002857885867424587923),(1392,109412279795844),(1393,6936804533563641110676),(1394,15503532167),(1395,9445872513898734166197),(1396,12544200349672429617172),(1397,16510787782),(1398,134155184283796),(1399,1148522370933645490),(1400,63777580441653),(1401,17114480799),(1402,5906030645),(1403,93696104730988573517668377),(1404,1139527817807241364),(1405,833250047327371304),(1406,13758939272),(1407,1108012517093875847),(1408,3416373),(1409,833250050884157480),(1410,9445872508950931939516),(1411,9445872508949925167261),(1412,68010231751001125956280373),(1413,16510500999),(1414,117111746961555),(1415,69822808715649119333662852),(1416,531488533610242101),(1417,64877092151349),(1418,9334881264245931221140),(1419,855785096552505513),(1420,9408893424920318804130),(1421,9297843613625530097688),(1422,6641553030194527731764),(1423,725165861937872960),(1424,128657961197703),(1425,725165861937872926),(1426,101166412488840),(1427,123705326886979),(1428,12544222866020157857817),(1429,15101116575),(1430,3383655),(1431,1153060609002946768),(1432,139104396099809),(1433,116010826260646),(1434,123707272659011),(1435,9445872500154973159629),(1436,1153060609002946736),(1437,1148519072331612326),(1438,720662262310920328),(1439,140200686051509),(1440,8892402623948336406704),(1441,77379886544987041975279776),(1442,9224371956933029240979),(1443,869294245496037512),(1444,77380144655278989221634208),(1445,869294244422164616),(1446,703187724824897537175839735820),(1447,101167352135846),(1448,12349366326),(1449,8892199939422498898056),(1450,1013418776936865833),(1451,3121461),(1452,2535603292888877971571416651677716),(1453,309521885637763895933809172505),(1454,11400650854583918886972),(1455,2535603292888287675761057945911316),(1456,114852565098911131708653597),(1457,87971199090833),(1458,101165808427153),(1459,21104030021515892747557267085877198886),(1460,93696436785893249061896230),(1461,1040432681274720391),(1462,314456417236916848212670988320),(1463,2576175539735826751411898984890400),(1464,1067452079008948356),(1465,15168348324),(1466,74357940935341590908985522),(1467,762606126184779812882075762717),(1468,2535603292888287675761057946026020),(1469,309521885637763895933809229853),(1470,93091568128783305247465492),(1471,5829855727766254919704),(1472,2271904730338006202848682145497134),(1473,9445881522749001547998),(1474,314473645684251975838515740710),(1475,2150145892881844370974053398265860),(1476,76171329727822176865321156),(1477,76171182140342292813521032),(1478,16913170549),(1479,9335106447525834768546),(1480,42540468476324067326170671135197511840),(1481,15385147574505182036028),(1482,2535603292888472287334577115463712),(1483,139102919057565),(1484,1139544861311606980),(1485,76473634987712128386293907),(1486,93696104730989123407880230),(1487,93696104744503220824875046),(1488,11437553318590417379366),(1489,2576168112700238546999185020272672),(1490,16577495204),(1491,23386847576440456207811294243157932989970252095622),(1492,314474552489432276835339001887),(1493,8633900483645847994530),(1494,14020097521899197530204),(1495,314473645684265486637397852198),(1496,76473634987712128990462130),(1497,102762273731957281459183645),(1498,14020097521899197399100),(1499,314474552489270129104798400543),(1500,77378373745328265700499616),(1501,114362497958021),(1502,12581116359116990382112),(1503,2535603292888472165723091914457117),(1504,11400380605617169432608),(1505,2352920464969264934159934936055828),(1506,77380144857956366622785709),(1507,20771662175342365051649850821608644640),(1508,1153054011731607725),(1509,1148555905367113890),(1510,2535603292888877994092713793224736),(1511,633896029395834128106291191965),(1512,810733700538114069),(1513,4949467541759335415035345249148948),(1514,102763233088753752615854100),(1515,7708157486397560741648699153154068),(1516,5192876272810820787439669213397137),(1517,9002857885867559002276),(1518,70730683680981960566825122),(1519,93696436785892698970439705),(1520,37782178872750892799901725),(1521,9445881522749001416894),(1522,9076694401758298259591),(1523,37783322674486047780020244),(1524,1013430876397371551),(1525,8633927506343123763357),(1526,2535588436701121909004785076772896),(1527,14020088509750529646652),(1528,1032479775975929111078129664060),(1529,9335160520960952983699),(1530,2352999700990719471290939779293204),(1531,2531609),(1532,9002839869819446468756),(1533,93090424309049696622772249),(1534,6789194545579271823493),(1535,139103388934308),(1536,864776896871931929),(1537,14093884494344268267571),(1538,2793753),(1539,15347983836291233349664),(1540,12986944728738130296861),(1541,19275672138467955724196192034754838548),(1542,11363577186163292921881),(1543,9933070403),(1544,9224227824150620070042),(1545,9445881522749001547966),(1546,6715317457704702353462),(1547,124259109470341),(1548,77078245480485829779841183),(1549,2393485284176568275008929151631392),(1550,129359674799147903906914324),(1551,7748434239113395339411),(1552,1139527817807241369),(1553,93696104744499372399837215),(1554,2352920464969264934159934936088608),(1555,20771540421460900840649393269991833620),(1556,309521885637935051961304080413),(1557,16510599381),(1558,9076897086833086128283),(1559,114852565098911132782338093),(1560,96718677547953526690521113),(1561,1153054011731583152),(1562,6715317451105014849557),(1563,77378373727311667630825632),(1564,64876890751001),(1565,62870636662092569238446216),(1566,102763306749625409193877524),(1567,1144019871287582878),(1568,135255433986214),(1569,1108009217485824198),(1570,135255031505094),(1571,16510402707),(1572,13289054355),(1573,1148555359034024119),(1574,5192920848324896149781944565596316),(1575,1144046262788087982),(1576,6752314567678965612584),(1577,135255904018598),(1578,455617249381100922193300258951),(1579,69521019982603231002116230),(1580,828754151395762311),(1581,77380144655278989221683360),(1582,5192876272810673208979631618916509),(1583,5192893616363044901254203937390749),(1584,1153060607928934560),(1585,1153054010859184288),(1586,1153045214363123869),(1587,101165808427141),(1588,633899656173292975843179880608),(1589,5192893616363044919269153611989152),(1590,126454038077464),(1591,77077913385045457242562722),(1592,15772467241),(1593,14094388902452215595070),(1594,531488533610143769),(1595,75564874335441879278280861),(1596,131953609588777),(1597,9408708773487305965734),(1598,846777897163235461),(1599,1040435979876753589),(1600,8191210148874247463057),(1601,959382182505652377),(1602,123710025072707),(1603,1099002564899315845),(1604,2535603292888878115704199061323844),(1605,1022420481855627428),(1606,524944913231458391666273091716),(1607,138554573111420),(1608,9003074060848763150500),(1609,117111143178393),(1610,135804451725522),(1611,1153054011731746992),(1612,1067447680156934276),(1613,1148548762367180966),(1614,15101288646),(1615,17114603718),(1616,15503999142),(1617,15503769766),(1618,7674638256169192398983),(1619,628947895979280485144392540318),(1620,139102516387993),(1621,114852565098911130903347229),(1622,828761849185075333),(1623,9076874545743393079471),(1624,631423777865852868787929751714),(1625,1107986675685302447),(1626,626473528607488226524638052514),(1627,126456722620457),(1628,42207978943119045691711682398576197780),(1629,64876890726425),(1630,127007552766087),(1631,9002857885867424759941),(1632,1148518522441425049),(1633,17114603730),(1634,14295908500),(1635,1866199586675050582155596822380552),(1636,9335151503315465552020),(1637,131953475354665),(1638,134156593676493),(1639,9335106449725394895010),(1640,1099010815397634221),(1641,69826773712952),(1642,9445881518900173586611),(1643,135255904018630),(1644,5760432127447098322723087904333844),(1645,9002970490149545255045),(1646,100067638190121),(1647,98966247514153),(1648,9298194926832661831741),(1649,9445881518899099295807),(1650,1148519072331636895),(1651,77380144655275690485457056),(1652,9445872506202152796324),(1653,5192928282312435154891671529078943),(1654,1720444884831944766),(1655,7121289990348714803263),(1656,64079746868077093224218708),(1657,16846340294),(1658,106389051208818866430148639),(1659,75564874335441879479607453),(1660,97866870849683),(1661,1153061707440685264),(1662,99516473909395),(1663,1098999269653364869),(1664,1153061709319487647),(1665,1153061709319749822),(1666,869299739899117598),(1667,9002880406064719110308),(1668,21103847432788343848839105142306635796),(1669,157906306158329487247986210662206088126489),(1670,9445872510600199241915),(1671,140204712665247),(1672,887303695062114436),(1673,120960574726301),(1674,1013431976714674336),(1675,115457101777677044089806879),(1676,959366236432547907),(1677,936862535100989575),(1678,77380587633871627382005948),(1679,17114480847),(1680,139102516822221),(1681,981897982156210240),(1682,14093884496544365264951),(1683,7674638256169058181253),(1684,9408979023552426025150),(1685,1107991623957405877),(1686,106390084249003342833516576),(1687,1711506404651393084),(1688,5111761499046045117776241871945888),(1689,1711436585663029340),(1690,13893157023),(1691,14020088509750529458235),(1692,12544348973408136634435),(1693,9408979022453853921468),(1694,1135039063399170189),(1695,2576175539735826751410799204818976),(1696,604172774547398091968487817364),(1697,531478086706176025),(1698,9002880406064719110292),(1699,9408979023553701462238),(1700,1148557009375445182),(1701,1139542110049312935),(1702,14020088509750529499195),(1703,1153061709319430303),(1704,9445881516150924902576),(1705,9445881522748330090677),(1706,1139516820879220900),(1707,9482446177196128600118),(1708,1157493281471881280),(1709,77380587498735597255950484),(1710,1720444884563615838),(1711,1157565308946219072),(1712,1157494381789184064),(1713,135255904018658),(1714,140203907670242),(1715,96718751605150747711701024),(1716,108312969494662),(1717,96718677547955176494858271),(1718,16510673109),(1719,106115624263861),(1720,101712745365592),(1721,96716463898127336021942289),(1722,14093884494345342009403),(1723,11275132995),(1724,767558489734897463723427094553),(1725,623995532539951397781544075412),(1726,8634058123378378948740),(1727,5172623588276476220650027312472221),(1728,277331515939624790701357154348),(1729,9408947495606859612326),(1730,9076883578784056795311),(1731,9408947493957323702462),(1732,117112082702483),(1733,14094360711),(1734,631423777865834847792350462114),(1735,63777580523575),(1736,15237582629114894598206),(1737,15503966421),(1738,15503851656),(1739,9445872510601608528059),(1740,2576175539736011340464119670374431),(1741,70730204155725630730969234),(1742,1153061708514468000),(1743,8301994198857250185283),(1744,106390084249006641368006681),(1745,8892384591956164354210),(1746,1098981675520925859),(1747,1108012516825940134),(1748,9297978721614351212598),(1749,8855419053362740494448),(1750,2393485284176568275008928950255638),(1751,9482775007047123116198),(1752,14295670917),(1753,114362967720069),(1754,1892574),(1755,135254024773791),(1756,74357461319984127709347974),(1757,132504439890055),(1758,13023815695588877959188),(1759,8855446074960102162568),(1760,122609439654024),(1761,13960265861),(1762,9002970490152766840979),(1763,8486452634595120971910),(1764,633902378359595187678180262094),(1765,633902378470275652120437571790),(1766,73751743860435318383739014),(1767,116009349464196),(1768,4949487363611482252959311539224733),(1769,4132561606656395673604),(1770,74355948497810652570968233),(1771,1098995421161300116),(1772,1148553159608254662),(1773,63778587344952),(1774,1035891691875754040),(1775,114852565098911132446892085),(1776,101165338624133),(1777,515044718053547161499015979150),(1778,12986944728738130567197),(1779,1153045214564835488),(1780,1153045213557817503),(1781,115759148765143262890180658),(1782,828761847977156741),(1783,9445881522748464283831),(1784,132506252247176),(1785,76473782561672966145056988),(1786,9445872506202152771741),(1787,1153054009718317232),(1788,124259109249157),(1789,828749752879423623),(1790,101165808427143),(1791,15973802150),(1792,74355727132375417971966087),(1793,16510500959),(1794,9445872513900344737965),(1795,38388006895680449608409117),(1796,134156258173092),(1797,309514329740854972839673200669),(1798,2576175540341175249067532026814493),(1799,131404995559591),(1800,9408979023553499766974),(1801,846777897163366533),(1802,16510525638),(1803,1098999269652856979),(1804,14765695124),(1805,96718751334932021089067056),(1806,1108016365720846543),(1807,72845455238512378637287560),(1808,48384216334391),(1809,1148557007496159389),(1810,240186060320566859056284057629),(1811,9445881516150320775343),(1812,63777580449847),(1813,140203236540623),(1814,531488534214385720),(1815,828755250907390100),(1816,101166412406932),(1817,563014831117606968),(1818,1008906379874295833),(1819,120960574963860),(1820,15503892644),(1821,531488533408841753),(1822,46733002727449),(1823,5704704025),(1824,106389051217826615440973855),(1825,1153054010859307228),(1826,1139534415078768788),(1827,68725382774839),(1828,14295892166),(1829,96716463925153882192478225),(1830,68725382766617),(1831,132506251894917),(1832,11275214915),(1833,14295400595),(1834,531478088048451637),(1835,134155922342052),(1836,64877696294968),(1837,1013429776953212995),(1839,531488534214148121),(1840,531478086102196249),(1842,16443490514),(1843,846776247090618516),(1844,9445881521099398504670),(1845,2576175539735568496994866782535709),(1846,123709689528387),(1848,53332018651161),(1849,531488533610242103),(1850,17114505375),(1851,14295670937),(1853,9445881516149314142367),(1854,14093884498192558989367),(1855,15973802210),(1856,123709823770784),(1857,1949927),(1858,9445881516150522241214),(1859,15435964483),(1860,16108011587),(1863,93696437024583479422345241),(1866,1153061709319512237),(1869,1139544862318411940),(1870,9445746397716004724893),(1871,134156258132181),(1872,93091900089111838659616788),(1873,7121235938906178003079),(1874,762606125446892033885715275796),(1875,711638566623240259),(1877,16980287693),(1878,67627884675128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611882,get4 s2611882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10644db85a11cb5 0xd241788b090992 0x11dc03a849a8833 0x1bac5114b099b3e) (w 0x234429484770ab6 0x25e420c85011612 0x18424e4b098bca 0x1d146f58a189b3f)) (q (w 0x37ae395845508a6 0x18546f58eab1399 0x179c2ef891313a2 0x1c4417885cd0bd2) (w 0x4d459a8b0912f2 0x1bfc3ba4deb931e 0x160e2c185849cb7 0x142c6cf4e5d8a56))) (q (q (w 0x14b446880f508b6 0x11bc5518a230a9e 0x24e472e86150e3e 0x2cd420c8b091bd6) (w 0x21c4c7813512f2 0x2c26381863a9447 0x1064043852f0b05 0x2cd44c7813512f2)) (q (w 0x2b1209acc851cda 0x142c2b588d108ca 0x2cd451189b7026a 0x16d40e58628826b) (w 0x160e1f2832c8833 0xc2a511c0e5089d 0x14c454b4ac5874e 0x288e07a8a22966b)))) (q (q (q (w 0x205a6f5c56910a5 0x32ea72ec74f079e 0x140c3694e638e56 0x38d609a8e349cdb) (w 0x39be36a84e70d99 0x11a473cc6350c75 0x29644b08661137e 0x1d0438689cd0cf6)) (q (w 0x15b44c783550e56 0x26dc39181351376 0x15b44c785c50462 0x397a118c1351376) (w 0x298468c45c586aa 0x1c3c4db871112f2 0x18c7284a619c6a 0x8c44e48d1914c2))) (q (q (w 0x1c3c4db871112f2 0x8c671a8c0f1c6a 0x298625480610931 0x303e23b85031c91) (w 0x263a68cc2050c7d 0x6ec2114e359c52 0x18427284949c93 0x11fc24c4e518aba)) (q (w 0x152c2278e8b80c2 0x8c446880f501ca 0x30c23f844e9d1b 0x3312748c0870ac2) (w 0x291a746c5291d1a 0x1842274e9381ea 0x17c034844e9d2f 0x2d1c50e8d029d33))))) (q (q (q (q (w 0x134c2e180750aee 0x270c49c87a51a76 0xd4c4b0823111a2 0xd3c4d183c30e3a) (w 0x1c3c3a0834912f2 0x26ec74689b70ace 0x2d1e4c7872b026a 0x6740e78ea70c19)) (q (w 0x268c431823111a2 0x14fc53d8741069e 0x1c3c22884530b0e 0x26ec74689b70ace) (w 0x3a9e4c7872b026a 0x24e419380f31919 0x3a641a789a30686 0x21c1a4897902ee))) (q (q (w 0x1c3c3a0835312c2 0x26ec74689b70ace 0x23444c7872b026a 0x2d1c4e88ea70462) (w 0x26fc1098e08810f 0x1d746ac876d0cba 0xd0c56943278e3a 0xf0c38e835312c2)) (q (w 0xd244bc834f1346 0x26dc2b3870f0e82 0x1cac09a89bb1d1a 0x76c5164ad3931e) (w 0x1c0417d80870eee 0x1c741e1832715a6 0x25841a1823111a2 0x25e41a789a306a6)))) (q (q (q (w 0x159c38787410692 0x4d44dd8e8d136e 0x2c2043c98f0e56 0x21c2e583c101de) (w 0xd244b089a312f2 0x159c3a08353069e 0x26ec74689b70e1e 0x23444c7872b026a)) (q (w 0x8bc13240878462 0x197410989bf064f 0x113c2b38a731392 0x38c07989b71d32) (w 0x2734386898f01ee 0x23441bd81351376 0x2c60588a2d8462 0x1c8413489911d31))) (q (q (w 0x28b4539c37b0426 0x24e40588a650596 0x2c611888d11386 0xbec1328ab1089d) (w 0xc8c1448e99182e 0x399c53989910dde 0x26dc07b87230426 0x2c44d1834f1c66)) (q (w 0x26ec4e1893906f6 0x23444c7872b026a 0x1602058c9cd0462 0x2c44b083531c66) (w 0x263c39581351376 0x2734043823111a2 0x11ac3798e908163 0x14a4043854f0aa2)))))) (q (q (q (q (q (w 0x394585844e88d7 0x8c4468846b01ea 0xd2471989b70a52 0x263c39580b112f2) (w 0x325409a89bb139a 0x38cc4db80870a52 0x1cac05889790692 0x4d44dd89cd131e)) (q (w 0x11ae07b8aec8163 0x268c6ac8acf12f1 0x21c4c7834f0692 0x2c44e4867b0eba) (w 0x159c4b145819c6a 0x1c6404381351376 0x11ac4bc41358162 0x23443878711136e))) (q (q (w 0x2c438c80870462 0x160454b8e86810f 0x1572043c135010e 0x35f430a80611b82) (w 0x24e42368465089e 0x14c411888d11386 0x3a5a09ac0870a5e 0x185423b849900d6)) (q (w 0x14bc09a863b0d0e 0x1c6404387030a62 0x21e11888d10162 0x35f430a8c4914c1) (w 0x2c604389c31272 0x2a5c03a81291155 0x127427b860a8253 0x26dc2c981a50252)))) (q (q (q (w 0x31407080e511e6 0x26ec48983010186 0x15fc64285f3089e 0x14bc2af8d8b0b9a) (w 0x21c39e84510162 0x143423e8e888163 0x2c6058849d0932 0x113c2988a97144d)) (q (w 0x2c403a806112c2 0x4a6297855e8163 0x1cf42858615190a 0xdd46bb4135810e) (w 0x1ac24c847d137e 0x17340944231810e 0x164c265860b0c2a 0xd447989b70c7e))) (q (q (w 0x67406280ed01ea 0x26ec11881330262 0x126427b84e3026a 0x1144058806b093a) (w 0x312a058c0870e7a 0xc0419e41358e9e 0x19045b8863a8463 0x108a2c0c6f10e06)) (q (w 0x394729460b874a 0x244e38c8a808c2b 0xd024b1c7ad1599 0xd6c4bc498f8e7a) (w 0x1dd2513c9a30426 0x1c643a7867b0f42 0x29862018336945b 0x145c539c0750939))))) (q (q (q (q (w 0x2ac6383833a9503 0x1ec46348ccf0d85 0x270c49c81e906e6 0x1c6c2a64939810e) (w 0x8b419e4acf8b5e 0x3dc391832295a7 0x2d1e2468c4895db 0x1cf470081311ad2)) (q (w 0x38c5908d6896e3 0xbe405889c316e2 0x329c18f4b71810e 0x2aec6fe86f103d2) (w 0x1cf417c8d8b1566 0xb401b81309567 0x3236246813098d3 0x31a42278c4901c6))) (q (q (w 0x2c40438b711566 0x113c6468c489567 0x2dc604380b118d2 0x106c30f838b0ef5) (w 0x273424689390266 0x3844db88f30542 0x13342678b711446 0x27442e68c850e4e)) (q (w 0x157c54e83d90552 0x312419d833d1986 0x25e422783010a62 0x21c634873d1566) (w 0x15246c549398162 0x31a409981dd020e 0x152600780b1010e 0x1cf402280470515)))) (q (q (q (w 0x27342a48130939b 0x152655980871272 0x2c249cc4690161 0xb42278087168e) (w 0x11f44df402d8162 0x2584016866116aa 0x2c9c043854906ea 0x159c23489b6805b)) (q (w 0xb6058802d1376 0x30aa2a4c4a70bfd 0x2cd42274a238e7a 0x18d423e8657046e) (w 0x11b40438ab38e76 0x1c841914b278162 0xb46ee4b4785f2 0x2d5649c89b70e1e))) (q (q (w 0x289e1328b53144d 0x1c8410980e30645 0x23cc2e68c0896e3 0x113c29880e10abe) (w 0x19744e48a270456 0x6742a18a7b10c6 0x1cf40988133018a 0x114c5aa846d00ea)) (q (w 0xb4058808708a2 0x258449c89b70e1e 0x23ce59389bf0cc2 0x7a44e4c0750265) (w 0x1ca40168b131346 0x2dc44bc88f31376 0x19844b080870602 0x113e2278b27137e))))))) (q (q (q (q (q (q (w 0x268a479c46d0161 0x284c4bc83f91622 0xcdc13282670426 0x23cc227822b00be) (w 0x26fc394866112c2 0xb404389c3164e 0xb649c89b70e1e 0x11b43308ab3137d)) (q (w 0x21c016837512c2 0x1cdc60c402d8162 0x1cdc20a83408163 0xdb41098b46889f) (w 0x24e61b08a7691e7 0x35924e1c47d1881 0x5c4244a278c6a 0x2ace4ed8013001a))) (q (q (w 0x373a207c40f19ed 0x1ce42ae855f0912 0x2d9c3028b849623 0x18161f2874516da) (w 0xc7a593c2a70d65 0x2b025aac21305f6 0x1cec19c4ac18596 0x2ecc0d28bbc9833)) (q (w 0x1ccc3284bbd8b26 0x130c2b984a09883 0x323639c8d6c990b 0x1c4c2c887451469) (w 0x329e01c821c992b 0xc6c13482a304c9 0x18d4544431b971e 0x13d628284f499ef)))) (q (q (q (w 0x229e0e181af114d 0xcb25bfc1c116fd 0x1f3236bc6db0dae 0x2fc236dc0cd01ba) (w 0x5c43f4bf18b22 0x356646e800d0026 0x18962d1852f0c49 0x35b6280850b0025)) (q (w 0x9ea6bbcb191bdd 0x1de43ba82950716 0x27ec0068daa9b83 0xe5e38f83969b57) (w 0x373e39a852f1bb1 0x2d863a283af16c1 0x1d026ecc0f317f1 0x1c40954ddd86ce))) (q (q (w 0x19844e189f29bdf 0x38062d68aa29387 0x1ac271ac2830ed1 0xc2a159c2b309e6) (w 0x28c458083ad1c6a 0x7d40fc8ac49c6b 0x319c070883e958b 0x2f045624e53825e)) (q (w 0x2f064958715074e 0x17c0348991107d 0x2b1638a8ac49ccf 0x3a1e33088f3124d) (w 0x3a262ca83ab1465 0x271a746c3ff1ba9 0x20fa07fc72301fe 0x2dc419e80f30456))))) (q (q (q (q (w 0x295a4e3c2f911e6 0x3cc41f822b00be 0x2514743836d01c6 0x271e1b689c70e76) (w 0x295e07180f3107d 0xd9c38e8e6b12a5 0x255c499831f034e 0x10341fc838b120e)) (q (w 0x23141b682f90816 0x2dc638783d9138e 0xc7c5328ddd1265 0x1c3c2b582130e42) (w 0x25240f980eb127a 0x1ca465989c7118a 0xbe419e822d128a 0x1c8465f49c786da))) (q (q (w 0x9a45b8827b0512 0x3e4014893d11ce 0x271c41f80ff0422 0xcf46598a150456) (w 0xdb417c894903e6 0x271e3948ddc81ff 0x3fe479873d01fd 0x1b3a5b8c1a30845)) (q (w 0x8cc6294cbf8a2e 0x39ae330894498a7 0x249a743c0eb107d 0x3a5e07f8e918cc2) (w 0x198c4a7869f18a5 0x249c74b89450e76 0x11f46514e9781fe 0x3a662948cc49947)))) (q (q (q (w 0x24f2753c74512ad 0x1c3438789531506 0x1c9c6b289569507 0x1c8454187409d53) (w 0x19844a286351d52 0x3fc4938663129e 0x31246e1883e9d53 0x145c651847d046e)) (q (w 0x19844a28663129e 0x24f2757c0ff124e 0x3ace2b38eb1991a 0x19844a28eaf1282) (w 0x295a757c0ff124e 0x29946a2833d046e 0xda41b288c51266 0x1c847578ea90686))) (q (q (w 0x7cc33089450e76 0x3fc49382f91292 0x19ec4a940ff9d2e 0x159c4a04d458e1a) (w 0x3aa602a81229d2f 0x25ec00b800d107d 0x3abe4e6813292f7 0x16cc2d185010019)) (q (w 0x3ad64a4862f0c56 0x249c330816d1289 0x3ade52b8e3082db 0xc8a75cc65d1289) (w 0x295c6e64ebb8e0e 0x1d418d4ebd971e 0x19ec31e86ef1916 0x84c38e894903e6)))))) (q (q (q (q (q (w 0x8a41178ebc8637 0x3af631a82650c82 0x253c32e894500ea 0x25240f982130636) (w 0x2e3c6e64ebf8e3a 0x1b2c52b863b0d3e 0x145c31a88b50cf6 0x19843318945129e)) (q (w 0x25240f98ebf124e 0x1dbc5aa4ebf8e3a 0x2ffc31e822904f6 0x1d431a821304ca) (w 0x25240f9865d128a 0x253c33189270e3a 0x253a3b7cebf0f5a 0x3b063d68ebf8cc6))) (q (q (w 0x3b0e0098017107d 0x365c13d4ec5801a 0x1b2c18a82190d3e 0x145c31a867b0c7a) (w 0x198c330894f128a 0x1dbc1bd89271d82 0x1dbe38e894903e6 0x24bc3b78e3f1189)) (q (w 0x16bc1cb476f81fe 0x1dbe3b78ec1927a 0x9ec560822904c1 0x25141bb821316aa) (w 0x253c331865d124e 0x25240f9867b0d12 0x2ffa763c3c30e3a 0x1bfc5854ec98432)))) (q (q (q (w 0x3b1c4a287770e72 0xddc493816d0cc2 0x24bc1f289330786 0x3a1a0b6c71d01fe) (w 0x14a46d88cc51552 0x1c3c3c3893d0b9a 0x208445087410db2 0x24bc395816d1132)) (q (w 0x23142b6834301fe 0x24f20b6c76f1282 0x1d043878b0b9d32 0x3b2e07f892f0e56) (w 0x226448383d91a01 0x22660fc81f71af2 0x3ac68f801308b9 0x14a47558db10b4e))) (q (q (w 0xc5c49e8b730ef2 0x1d04765870f0632 0x25240b689570e9e 0x3fc497872b0e3a) (w 0x2504462856d0686 0x18d4541416d8ede 0x1c743a08661128a 0xc5e07f892f0e56)) (q (w 0x159c541ce771279 0x2504331894f062e 0xc5c75f4e778ede 0x1a6c3998c12862f) (w 0xdec73b89269d97 0x24f20b6c34302da 0x1c3c6a2892714b2 0x24bc3958741062e))))) (q (q (q (q (w 0x347c761431781fe 0x14a47558db10b4e 0x159c462893d08d6 0x250438e89490ada) (w 0x5b418d446b8ede 0xd4c4938355118a 0x231252cc0ff125e 0xc5c2b685671506)) (q (w 0x29663b7894114b2 0x1d045b9870f1279 0x84c75986351507 0x198c32e8927128a) (w 0x253c07f892f0e56 0x35163b7894114b2 0x251403a82131d79 0x7cc331865d124e))) (q (q (w 0x253c0b6871d1292 0x22644ab416d94b2 0x22660fc81f717be 0x35141aa816d1189) (w 0x32420b6c0ff125e 0x18d46b14a598426 0x1dbc18b87ba9923 0x24bc1a7841d02da)) (q (w 0x3b1c52c431781fe 0x253c331892706ee 0x5b438e83c30f5e 0x18d41098a8294b3) (w 0x19741a78927128a 0xc5c3d0894f0cc6 0x3fc4978a591266 0x15b4462431782da)))) (q (q (q (w 0xc6c3dd4a8386f6 0x5b42b6846b118a 0x1dbc4a08a8314b2 0x249c7598e6a82db) (w 0xc5c3b7894102da 0x5b607f892f0e56 0xc5e3cf86ff0ac9 0x25242f985f91d89)) (q (w 0x255c3a28bae8637 0x7e40fb85cd0bce 0x24bc1a7816d12a6 0x18c743446b81fe) (w 0x249c4a788f5198a 0x364c4a286610cba 0x24f42948db108d6 0x1d042b6856b1282))) (q (q (w 0x254c386872b118a 0x3fc497834f02da 0x25245908eb68edf 0x1984493876f06f6) (w 0x2bf418d81f094b3 0x11fc5f581330aba 0xb3c13d824116aa 0x99413482db05ce)) (q (w 0xdec10980750e42 0x198432e8927129e 0x107407f894903e6 0x1dbe4a28a590ede) (w 0x1cac4a08eb30e81 0xd3c0b689530e1a 0x29663b780ff125e 0x11f452c846b0ab9)))))))) (q (q (q (q (q (q (q (w 0x295c733446b8ede 0x296627880128edf 0x295c030855d15fa 0x195c1568a650642) (w 0x1ce44a481f30ca2 0x1bc4235893306f2 0x2a5c29787030e0e 0x38ec49e4a5788fa)) (q (w 0x254c386872b191a 0x295c462835502da 0x24ba52bc0ff125e 0x14b46c44a839c52) (w 0x1c841d98b54975f 0x6c40914d4586ee 0x1c8402f876e9ac7 0x1dbe235893306ee))) (q (q (w 0x26443778c87107d 0x98413480450e42 0x25240f98d451582 0x84c235893306ee) (w 0x30f433a87669323 0x117c53d8a310c7e 0x6c40918cc70fca 0xe6c2cc80731152)) (q (w 0x39c18f856b11ce 0x20fc17e80eb127a 0xd544c880c50052 0x13c022876f118a) (w 0x3514560826904c2 0x25240f983770426 0x254c38680ff125e 0x1c84235893302da)))) (q (q (q (w 0x13e52b89451d22 0x339c5328a1d18b5 0xebc47340ff9722 0x6c62018b4882db) (w 0x25242dd85a91d89 0x18d42dd8b8888d7 0x251438f84691c6e 0x1d9e4a4894f0cba)) (q (w 0x13c495835b1589 0x26463508e6c8edf 0x295e11784810cad 0x9ec034820d04d1) (w 0x8ac1128ac1107e 0x2bbc19b830105fe 0x2b16201894903e6 0x25044838e0711cd))) (q (q (w 0x24ac0f481cf03b6 0x132c24e4b49809e 0x18d403a8b890c76 0x18ea5c8c71f08d2) (w 0x2e444a24c5b8996 0x2e464a789490cba 0xebc06d8599184d 0x24ac38a81f503f2)) (q (w 0x2ee45604c27809e 0x13e62c784f89773 0x321e0278b131255 0x239c663c5b70ef1) (w 0xc3c18580db0736 0x24ac38b81f503f2 0x16f43bc4ce7809e 0x38de3518cce9b13))))) (q (q (q (q (w 0x399e0278a771255 0x4b2166c2cd1875 0x5ac6644c3b80ea 0x18c20b5c71b0b5e) (w 0x7a43c58cc989ca 0xe9426789330026 0x1d4441f88e7159e 0x3d407880e50dfe)) (q (w 0xe6c0b587dd0ef2 0x1c6c027892b1292 0xfa4211416b8b5e 0x17844a4897a9cd7) (w 0x35dc5f184f10d0e 0x29ac51d82951632 0x1c6c4a481f30e6e 0x39441f497b8b5e))) (q (q (w 0x167a535c0f51477 0x1cec629459f8972 0x31de17f8c769cdb 0x3a8c0348231107d) (w 0xb9439d822d04ce 0x2f060278bc09cef 0x3b0a743c5910fa5 0x16dc0ee85df004e)) (q (w 0x252476240279292 0x3ace31a8a8a9d47 0x3af632e8eb7928a 0x3b0e236806b0931) (w 0x157457e852f14b1 0x2cd441f8aff152e 0x18d423e86511d86 0x3ae452cc9490e72)))) (q (q (q (w 0x25ee4bd893c9d8b 0x7742f286c3004d 0x1bfc473855f0b6e 0x24f467380db0dea) (w 0xc2c1cd830f02d6 0x13c495871103ea 0xffc359402783f2 0xcf419b84830c8a)) (q (w 0x5ae39e822d0516 0x1ad2673cec5129d 0x3b1636686d509ce 0xffc1fc827b0d06) (w 0x333a763c94903e6 0x3b1c2228337044a 0x2b141728e771d8f 0xd6c493892f1266))) (q (q (w 0x7cc1a1835f0692 0x39de027892b1292 0x7cc1728ac51d8d 0x251474883731292) (w 0x2a72562ca5919ce 0x3b1e43e89070a42 0x3b361be80c51c61 0xfc44ab87350d8d)) (q (w 0xf6422581cf120e 0xdf41728ecd1032 0x7d44a481f303ee 0x339c38c804f1256) (w 0x25147488ac5125e 0x159c49e4ac594b2 0x25044738ca90e82 0x2c041858027074a)))))) (q (q (q (q (q (w 0x7dc3958b9f1036 0x24ac38881f503f2 0x32a449e4e91809e 0xe944a088e70ace) (w 0x7d40fc830b004e 0x9e027892b0e22 0x308447383a51c91 0x24ac2b3893d0a52)) (q (w 0x147444b4c21809e 0x6dc0d188a9120e 0x24ac1d28423033a 0x77456448a9809e) (w 0x22a44738ecd8b6e 0x2c044178c211282 0x2b144998e67004e 0x9e38c8ce71cee))) (q (q (w 0x17dc6e084c91d45 0x1e542f88bc90826 0x1d3c34d8ecb1aee 0x1c9c3948957128a) (w 0x9c39e894903e6 0x39dc38c8e91125e 0x9e562893319ce 0x24f440a88651811)) (q (w 0xef42dc830b11ce 0x1a0455387750736 0x1a8c4a08ea3035e 0x179c2fb85f1120e) (w 0x1cd43a78d011826 0x7d44a481f303f2 0x1734027892b0e22 0xad40dd8c069153)))) (q (q (q (w 0xc2c36a88e71602 0x1dd41cd84c90b7e 0x1c440fa81f90eee 0x301e340804f1256) (w 0xa8c3bd828905d5 0x2e9c61984c90a2a 0xd041ba804b1c1e 0x1bfc38085610676)) (q (w 0x25043408c070dfa 0x24bc2f4831b0e7a 0x255c1f483e5120e 0x39dc38c89491152) (w 0x24cc01383d919ce 0x39dc733431b958a 0x339c6a489570e4e 0x145618d802707b2))) (q (q (w 0x159c4a081d11d69 0x24f4025883f0a2a 0x1c1c29485310682 0x241c497873d0abe) (w 0x15744ab83e907ca 0x9c1ec831b1a92 0x9e6738ac51266 0x250449e85690e81)) (q (w 0xd8438885b70b7a 0x3a8a18dc04f1256 0x1b3436a86a5098e 0x18ec01c821d059e) (w 0x1d441e883bd0c7a 0x19ec0aa8acd0dfa 0x1c64027894903e6 0x2264759892e8a2b))))) (q (q (q (q (w 0x203c3318a2b124e 0xe6c1e4830b1266 0xd8438881f503f2 0x14544a7804f1256) (w 0x226601388c50636 0x3a8c24186ab0ca1 0x1dec344868704f6 0x1d4432e89451132)) (q (w 0x7cc37a86fd0ea6 0xc6c28a894f1292 0x3ae2355c027118a 0x253c35587791132) (w 0x231418d87190a2a 0x1c6c6c4431b804e 0xc2c606839b127a 0xd8438881f503f2))) (q (q (w 0x250228ac04f1256 0x1aae2b6856b12f6 0x1de41de86a918a5 0x7cc38d85bd1133) (w 0x1cac49787251292 0x255c3a78729128a 0x7cc44c48a98e4e 0x1ca44a287251292)) (q (w 0x1c4406b85410b0e 0x22a449e804f1256 0x1aac40a8a9f0dbe 0x1c9c4ab874f0a2a) (w 0x9c462872b125e 0x1dea18dc31b0e32 0xd8473045158d06 0x1c9c027892b0d57)))) (q (q (q (w 0x25042b58ec09133 0x1d0401388c51132 0x9c46283610e4e 0x22a6027892b0e22) (w 0x312c49983a5113d 0x2f8c1ec8819125e 0x2c0441781f70bce 0xc6c47380cf061e)) (q (w 0x1c4401388c506c2 0x7d4027892b03f2 0x22a44ab874f0e6a 0x2ecc7588944913f) (w 0x15b43a086df0e52 0x205454f889f1282 0xc6c47380cf061e 0x7e401388c506c2))) (q (q (w 0x13c495871103ea 0xc6e2d986c2804f 0x157c6338531139d 0x24cc39e81f303d2) (w 0xd241ad8927125e 0x13c495834306be 0x79c28e862e8d87 0x24f42948e44913f)) (q (w 0x7e41878c0d018a 0x24ac1b0871103ea 0x9c4a948a9809e 0x1a4415a86cc804f) (w 0x181c33a8783084e 0x2ed43a087610c06 0xd6c38887270e8a 0x2904027892b074e))))))) (q (q (q (q (q (q (w 0x2254580882f101e 0x180e013876f0fae 0x14a4303c0f11989 0x15b42b388c5127a) (w 0x13c49587110e82 0x1ca4513894492f7 0x2b16027892b1626 0x109c34882b51865)) (q (w 0x11d40d787290c9a 0x241c4a285f11d46 0x32346158d1f0ac2 0x159c49e8e750a52) (w 0x180c4ab8735158a 0xe9c1ad81fb03ee 0x203c596804f1256 0x9c3b78b01105e))) (q (q (w 0x2f0467187628c07 0x209c313819d0b0e 0xd6c38887350bce 0x2254027892b074e) (w 0x145c013876f0fae 0x24f2301c6031282 0x21f42c38537072e 0x180c4ab8745176a)) (q (w 0x1c440fd81f90e52 0x203c027892b074e 0x9c3b787d7112a 0x21f429b8eb0965b) (w 0x7e43938745176a 0x24ac1d3871103f6 0x1f5c44a880f009e 0x2cb44a280270ede)))) (q (q (q (w 0x14dc30189568a6f 0x2b1439389568a6f 0x13c49585371626 0xa5441289408a6f) (w 0xe2c48383d71c0e 0x317422588e70802 0x23141728b4918d6 0xd241b08927125e)) (q (w 0x7cc3a0834306be 0x13c49587111292 0x9c29b89330eba 0x2bd449546038e4e) (w 0xbfc6d1487d809e 0xdcc201844b0676 0x25240f9887d125e 0x255c39a85371266))) (q (q (w 0x3d46bd487d8c06 0xc042f8804b107e 0xcec51e85610de6 0x1cd41b98403066e) (w 0x2bc44974ac58a52 0x239c613893d158a 0x1c4443e81e903b6 0x9c3ae804f1256)) (q (w 0x180c4ab85371266 0x2b166ed894490fb 0x1cd438887970d36 0x23141b0860312ae) (w 0x2bc6027892b10fa 0xd8438884031505 0x2512541c04f1256 0x1bf43a087291aca))))) (q (q (q (q (w 0x23141b08a8315e2 0x1c44301895710fa 0x14dc499804f1256 0x2dec4bd88e68c07) (w 0x13c49581f503f2 0xc2c4bd816c90fb 0x11d432688710fae 0x7d40fc81f70ac2)) (q (w 0x13c495871103f6 0x1a446588c3282db 0x28f42f8816d1d46 0x25240f987351a3e) (w 0x1ca429485371266 0x24f40138c8d128a 0x21f475386030ace 0x24f464689450e52))) (q (q (w 0x5b630180270ace 0x25ee2d685a11d45 0x18c42ef85111d45 0x2de2541cc630c56) (w 0x3a8c2da88e7075e 0x2a0c2c388270bbe 0x367463189570e8a 0x24ac38881f503f2)) (q (w 0x5b44a08027009e 0x1a4433a86ca95e3 0x1c9c3a287830ec2 0x145c2e685e712ae) (w 0x1f5c44a880f1482 0x78c47383af0616 0x24cc0b6894115e2 0x1c440fa80270a6e)))) (q (q (q (w 0x2cb60fc804f1256 0x35e42ad873d125d 0x25144bd872908ee 0x28ac5968d930c4e) (w 0xc2c28b8529101e 0x241c2b583af127a 0x78c0eb88c511ce 0x5b44a08af103d2)) (q (w 0x1c440fa81f903ee 0x24cc013804f1256 0x24f20b6c6030a6e 0x25ec47383d90542) (w 0x2a0c62e844b12ae 0x7a42e685e70bca 0x9c4a481f30d86 0x24bc301873f0686))) (q (q (w 0xb941b088c50692 0x24ac0b6835f124e 0x1b0e29b8933009e 0x9a409880351475) (w 0x24f429480751b16 0xb9436189410ace 0xd84493892f118a 0x5b41a1835f0692)) (q (w 0x24ac29b89330c06 0x29ac098416d809e 0x249c1a180751b16 0x14a41a4892f06be) (w 0x13c4958361118a 0x5b43ae8b908a6f 0x23141af8927004e 0x180e027892b06c2)))))) (q (q (q (q (q (w 0xcd462e83b51771 0x159c61388e703b6 0x24cc4628603127a 0xd6c1b08927125e) (w 0x7cc1a1835f0692 0x9c027892b1292 0x1b0e52c89448c07 0x24ac38887410e52)) (q (w 0x1cfe2b38603009e 0x205436f8a9f0a81 0x231406b8c0d0e82 0x1c442b385910e7e) (w 0x180c013804f1256 0x24f46468eb8804f 0x9e0b6894f004e 0x25ec28084770925))) (q (q (w 0x9c4a08469072e 0x180e0b68ce6804f 0x9c49e856b118a 0x1ca475b892e804f) (w 0x198c3a089270e56 0x1c4430188c506c2 0x5b44a7804f1256 0x1c9c5894027804e)) (q (w 0x180e3888cd282db 0x239c0728c271279 0x4cc4e68e53107e 0x1cfe5a4812f18ce) (w 0x5ae4a7816b1d71 0x1cfc4a9883f8f5e 0x1cfe1b88781004e 0xdc43c0883f004d)))) (q (q (q (w 0xdc43c0816a907f 0x24f429b887c82d7 0x5ac3d989410ace 0x1cfc41f89530e8a) (w 0x24aa0b5c727004e 0x253a29bc04f1976 0x22644a087b31d7a 0x5ae0b588c5004e)) (q (w 0x25043d887b30ecd 0x24f429480270ada 0xebc06288e70a6e 0x2c04185830f0e82) (w 0x1c440fa81f91036 0x241a39fc04f1256 0x254c39f8d79153a 0x9c0fc81f70f62))) (q (q (w 0x14a4027892b0692 0x250239fc537127a 0x1ce4393873f1132 0x1cfe4a7865d128a) (w 0x206440783f11d8d 0x4bc39c80c5150e 0x23144a2837d03d2 0x253c39f87450cba)) (q (w 0x7dc3d887b312a6 0x1c440fd81f503f2 0x5ac4978727004e 0x29520fdc04f1256) (w 0xfc41be890700ea 0x7dc44c8819118a 0x24ac0b5892f03ea 0x1cfe0fd8941009e))))) (q (q (q (q (w 0x11023b3ce5f1189 0x1d042b688c500ea 0x7ec4a0873f018a 0x1c440b5892f0692) (w 0x1c9c013804f1256 0x7ee0ee8c3a82d7 0x32a449e85671282 0x1d041d2895311ce)) (q (w 0x7e4407830b0ede 0xd6c393871103ea 0x5ac499804f1256 0x24bc1ba8e308883) (w 0x7dc2208a2b16d2 0x5ac499835b03f2 0x241a220c04f1256 0x1ee450b85e907d2))) (q (q (w 0x11ac2a8871b12a6 0x157c2b085cd09d6 0x29045ef892f0e7a 0x9c0fc81f71456) (w 0x24f429489330f02 0x2502235c7270a6e 0x1d044a9856d1152 0xd6c388880f0ede)) (q (w 0x239c235804f1256 0x31422088c5019e 0x24ac0b589330e4e 0x185c1cb446b809e) (w 0x24f44a085290abe 0x9c39385371132 0x28ac5b4892f0e7a 0x7d4388830f101e)))) (q (q (q (w 0x24ac1ad81f703f2 0x187c4e4473f809e 0x29ac49e85671282 0x1c9c643855f1b16) (w 0xdd4220873d004e 0x2da4497873f118a 0x11ac187880f1456 0x7dc0fc81f50e22)) (q (w 0x24ac0b5893306b6 0x182c473476f809e 0x319c07683d9033a 0x1c1c29889cf0676) (w 0x231422083750ede 0x2da4497873d0e7e 0x203c5808a2b105e 0x24cc1ad846b061e))) (q (q (w 0x7cc0fc81f702d6 0x13c495871103ea 0x321c3d18e9682d7 0x1ca41ad8bc112a6) (w 0x319c4a28933033a 0x273c11683d90806 0x7cc1ba8b3315de 0x255c013804f1256)) (q (w 0x24f4298870702d6 0x2a2c4a241f58a52 0x7d446285370e52 0x7d63818529127a) (w 0x7de29b87291d6d 0x255c39a8daf004d 0x7dc49e822d02d6 0x24ac1b08711158a))))))))) (q (q (q (q (q (q (q (q (w 0x25ec1cb41f9809e 0x7e42b689411a3e 0x5ac4ab81f7127a 0x1e944a941f783ea) (w 0x159c6438c271266 0x3b407a88e7127a 0x251403487290262 0xc04116822b094a)) (q (w 0x17dc57783371d46 0x28f44a0878f0be2 0x7dc46283751986 0x255c01381f303ea) (w 0x11f44a241f382d6 0x1e9c4a78c9f0cba 0x255c01385671282 0x13c4958af502d6))) (q (q (w 0x29aa0fac1f3125e 0x15844628b0b08fe 0x1cd438887410ada 0x24ac1a4816b12ae) (w 0x7cc497872b009e 0x25040fa893d0a52 0x7d449e85291986 0x25120b5c16b12ae)) (q (w 0x5ac4938661152e 0x249c33086c283e7 0x14dc46281f582d6 0x7ce0f98529127a) (w 0x1c9c4ab87a71d7d 0x5ac493802703e6 0x198c513894e804f 0x1c9c4ab816b124e)))) (q (q (q (w 0x1d9a0f9c729128a 0x9c4a081f303ea 0x1c440b5892706be 0x2342013c04f1256) (w 0x1154319402d805a 0x5ae26b8d3c809f 0x3b2a0f9c7a51d29 0x32ec01641f58f42)) (q (w 0x7e639083b083ef 0x365a163c71f058d 0x1cf470a43b18e32 0x115639e8adc8883) (w 0x3212235c7a11cb9 0x1c845aa45378cca 0x18ce3978d168c17 0x35ca145c73d0515))) (q (q (w 0x198c4e146c38356 0x1d9e38a8b608e7f 0x37423b7c1bb177d 0x1cd46e5478f8e46) (w 0x3fe3d480fe907f 0x151a1c2c7b10709 0x1c4c50d4547836a 0x226639a856490fb)) (q (w 0x1b1a454c2c117d9 0x2408446c78f4a 0x1bdc32c4105820a 0xd9405241098caa) (w 0x151e2b485468cab 0x383232cc59710f9 0x2d444e7487d8e2a 0x2316624873d0ac2))))) (q (q (q (q (w 0x366a468c20b1aa9 0x9c41c48e7802e 0x241e3d18b829073 0x1dea41dc83b10e9) (w 0x2a6c61e4927899e 0x1c4c37286e70ec6 0x227e2f3889e9257 0x24be02f822b04c9)) (q (w 0x24ce0078007020d 0x14fa49ec52f0ac9 0x28c453d85971122 0x2506071812e9123) (w 0x2516393872b1341 0x18124a4c07504cd 0x181617883a70e2a 0x1df24a7ccc90c55))) (q (q (w 0xea43b149538b6e 0xcac020811892af 0x12c2ae4119865a 0x25ee023855c8657) (w 0x5400485e91621 0x1ce423e8c449387 0x1dfe179877e9437 0x183251dc6890ee9)) (q (w 0x4e225cc6110972 0x9c3df4139804e 0x1601380048f7f 0x2e1a3e1c0270f85) (w 0x9c3e64a59804e 0x1f1601387c48f9b 0x20223e5c0270f95 0x9c0484809804e)))) (q (q (q (w 0x202e013880a8123 0x1f22402c0271009 0x9c40047c9804e 0x9be013826e9003) (w 0x2b621efc02707bd 0x9c0284a6b804e 0xb7601382dc80a3 0x25a2013c0270db5)) (q (w 0xfa405546db8e52 0x2a0e3708c028157 0x23ea545c67b0d9d 0xd6c5e14a9b9952) (w 0x1e1c36c8a83035e 0x88a562c3e90bae 0xa7c32587cb0ffe 0x21e45d080b7022e))) (q (q (w 0x264a3ffca2b0bae 0x64c46a48798326 0x356243cc87906ea 0x34842d3849b08ee) (w 0x264a56cc8d50a52 0x2b641ba8add9d32 0x21e42c3860f09ee 0xdd44cf4ad98ace)) (q (w 0x1db43694af191c2 0x1af403a88df0d9e 0x161c12e860f09ee 0x1a44578887915b2) (w 0x3a6446a425d8ace 0x1ffc12e85671c62 0x285c34c802d1626 0x8c12180c50bae)))))) (q (q (q (q (q (w 0x108c4198865105a 0x6bc1f48ac5060e 0xfc3e6425d9a86 0x56c065818b031a) (w 0xfc0c6415b81b2 0x334013813d0316 0x1fb442d815b0b3e 0x12e426f84a11006)) (q (w 0x1fcc333860d0c22 0xfe4198865105a 0x974538835b0615 0x175c54187870db2) (w 0xd6c211413d87d2 0x6bc09e883102b7 0xd5c052413d87d2 0x9762bb85fe8317))) (q (q (w 0x30ac2a8856109d6 0x257439e85290e36 0x25c42b387ff12ca 0x314300817f0f02) (w 0x3242183c02d0316 0x3a642b389d70e76 0x19841238b9f15ba 0xb401f83070ace)) (q (w 0x285c34c8691035e 0x175c3c3874d0e96 0x20b451580c507d2 0x2c041858d430046) (w 0x4f40c58423105e 0x1e1c36c8a83035e 0xfe56283e90bae 0x4f642382bf14d5)))) (q (q (q (w 0x63a0c5c6450679 0x1c9c01f42478c6a 0x228441a815a807f 0xfe0d783e9007e) (w 0x56e14982870d9d 0x15e02b87bf0fb5 0xafe10487cb0ff5 0x5c00680131101)) (q (w 0x1434365430793ce 0x16ac6ac43578d02 0xbf443f44b98b7e 0x112226fc31f18fa) (w 0x1cf42af459f83be 0x1b52322c5310c23 0x1af628b86998cf6 0x38423a5c4cd124d))) (q (q (w 0xac130474d9c6e 0x337c052476d84ce 0x1c9c39489f68fb7 0x35c06788f68fdb) (w 0x1ffe0ff8bdc8fe7 0x13243cc36f1965 0xcea493c32b12f6 0x29c638386f906e6)) (q (w 0x1676401885b0b39 0xc2c1868023057d 0x200e1bc8dec857f 0x295a42dc36d17b5) (w 0x8945d54a578e72 0x32b2562c337134a 0x23256cc0f306de 0x2afc5054add852e))))) (q (q (q (q (w 0x2dda196c3e3065a 0x2b4a578c717074a 0x16447204ad38e76 0x27ec172896c9617) (w 0x19c43378e7e965b 0x19bc28b86ca9693 0x1cec1234b558cda 0x19b438f8e9e96c3)) (q (w 0x2dde4ed8b698ce2 0x25b20c7c73b031d 0x2cb25c3c6610426 0x27ea596c65d0cc2) (w 0x1ccc3cb4b918cba 0x2cb45a489f0974f 0x18f4653863a965b 0x2ee63998e109757))) (q (q (w 0x4ba5dfc0430149 0x3940984bc186e6 0x3b4070845897bb 0x266a5efc1d9025a) (w 0x84c31e4bed9b1e 0x63a601c6710cda 0x2b3a0c7c6710cde 0x2ccc2af4c078a52)) (q (w 0x280c2fd879e981b 0x2cb458989ae9843 0x309e5a489f10e52 0x300a61ec34f1c35) (w 0x308448f4c038e42 0x19cc1ec83e307ca 0x300c4c2491f8cde 0x280a613cc271843)))) (q (q (q (w 0xad448f8e1b0e6a 0xcda48fcb2d135e 0xf6448f899b06ea 0x2cb44d782b50842) (w 0x27fc38c8952923f 0xe6c1d283a711fe 0x2cb44d7866d0ce6 0x23fc0ee8b3c8ce7)) (q (w 0x280c4ff8bb50b32 0x24dc3d6847f08b2 0x27ec5aa8ab70f4e 0x247c4178a310cba) (w 0x23744f380750ce6 0x2da44ed856b0ace 0x300c4c2871106b6 0x2cb44d7894d184e))) (q (q (w 0x1082339cb4913e2 0x9c29b48ff9526 0x1d845da82210d2a 0x2e7c3c28aab061a) (w 0x28ac5208b011462 0xbc4210882d105e 0x1c5c39683e5068a 0x126a013c3a70e8a)) (q (w 0xea4535453780e2 0x25363878b76923f 0x25b44a9cb4918e1 0x1092339c6731337) (w 0x162c3af4a938382 0x2e444f84aab8e8e 0x15ac5bb4b3d9692 0xbac6dd8b3c9723))))))) (q (q (q (q (q (q (w 0x8f40258b2d04ea 0x9d63398b4904f2 0x9043228c691055 0x2adc5aa847f0c3e) (w 0x276c2b389e71be2 0x95c12a813316d2 0x2cf45c888dd04ea 0x95e3398b4904f2)) (q (w 0x8f411d804b0881 0x9d602585608477 0x25b46018b131309 0x2d244f887290cc2) (w 0x95e59689af04ae 0x1d0432a835b1841 0x187e2c88dea85d7 0x1262339c7450ec1))) (q (q (w 0x3c4097482b80ea 0x7446338b1093b7 0x19bc3d486cc965b 0x1b3259ec2570cda) (w 0x95c33689fb0cde 0x2da63938a4296ab 0x2e463308c0312d9 0x27c45c88c751309)) (q (w 0x1c342b687271692 0x1ecc4f38b3d1406 0x27ec4d787af13fe 0x1e0e34a8782930b) (w 0x261646e898516a9 0x21ca59ec70d138d 0x15b459e47c98f92 0x21cc6b289f090e7)))) (q (q (q (w 0x107433886010f72 0x279a439c9fb0eba 0x19b43378873197e 0x261446e89fb04ae) (w 0x95c336866f0d9a 0x25343a0487393f6 0x1e84501872706ce 0x1eb44f3856d130a)) (q (w 0x23744fd887313fe 0x95c336866f0d9a 0x1464314487393f6 0x1d241d0876091bb) (w 0x25361b68a148e93 0x19744c2ce7f13e1 0x21cc4ffc6710cde 0x280e1b8844a90e7))) (q (q (w 0x88e11188010ff9 0x6623fec4011405 0x16dc6fa479d8f3a 0x123431f4a038f62) (w 0x197465f89fa967b 0x279c12b866d0cde 0x2616338866f130a 0xc2a4f3c0f50261)) (q (w 0x1f5c2108b9d048a 0x1f82122c8351042 0x276a002c119000a 0xc0460f411983b6) (w 0x2bc43738bb28fc3 0xbaa4edc7d714f6 0x1c3c0c789f10e52 0x2fb44cd89850ace))))) (q (q (q (q (w 0x63e4c285670e1e 0x25b41be81db1391 0x902175c87312a6 0x41c49985ff0c8a) (w 0x1b3401a8b870f52 0x99c13489f114aa 0x1d473f8e3113f6 0x12b413c866f13fe)) (q (w 0x95c338866d0962 0x25b41be89850c02 0x26bc175887312a6 0x63e5bb8535031e) (w 0x66402482ab0479 0x72c227841504af 0x1eb41e78cc684f3 0x241422788e485d7))) (q (q (w 0x17bc13c44ad91de 0x16942da8d2284f3 0x35fc1e28ad68963 0x19be3d68ac88cdb) (w 0x2162338c5170925 0xdbc59d487380c2 0x25b61b98a6092a7 0x26161b984030675)) (q (w 0x195a4cdc18f1969 0x7fc13d49af846e 0xcec19e83f907fe 0xbe44a949f1831e) (w 0x19945d689fc93f7 0x1a6c31a8c4093ff 0x261639b898494c3 0x2102564c7370681)))) (q (q (q (w 0x18fa2cbc5970b16 0xf9c4024b3b8cf6 0xde418e4b4987ba 0x2dde024823c96ab) (w 0x2b5c5c1838b15b5 0x18ec0fe828f0dee 0x205c33d87191676 0x239256dc18f0e9e)) (q (w 0x1ebc4d44b8783a2 0x100c6944b918f5a 0x18d46c14b9f8e6e 0x1eb44c34bed8e66) (w 0x20dc3fd4c0392fe 0x1bf431d446188c2 0x26543d6899c8ff7 0x307e344821c906f))) (q (q (w 0x260452687191cf1 0x28760c78a1c949b 0x2d0a13dc18f04f5 0x63c1fd4b43831e) (w 0x223e0c7888e87f7 0xef25e7c18f179d 0x63c5f543bd831e 0x2e260c78b8897d7)) (q (w 0xed2532c18f14c9 0x63c51c43b5831e 0x30860c78c5c9473 0x2c62509c18f1425) (w 0x63c6674b19831e 0x2e3e0c78b8e984f 0x32e2620c18f19d5 0x63c51f4c45831e)))))) (q (q (q (q (q (w 0x26960c789a4947f 0x2f62006c18f0019 0x63c1684bd9831e 0x4e0c7801285a3) (w 0x363200bc18f002d 0x63c3c74c53831e 0x1b1e0c786c68f1f 0x3fa62ec18f1b45)) (q (w 0x63c63740ff831e 0x10f60c7843c98d7 0x35f262fc18f18bd 0x63c5904c6f831e) (w 0xe160c783849643 0x35da638c18f1b81 0x63c5604c75831e 0x32160c78d6c9583))) (q (q (w 0x1ffa473c18f11cd 0x63c3a647ff831e 0x63e0c78ac48e9b 0x251a562cd3313f9) (w 0x7fc4ac895117da 0x235c0eb88c2990f 0x7a447c4c9194ce 0x344414ca783b6)) (q (w 0x239466089049953 0xf844044cad91de 0x3400b886a87c3 0x216265acc851963) (w 0x4c43d4cb9802e 0x240265fc00d002e 0x2992663c9b10392 0x4c6544cc9844a)))) (q (q (q (w 0xb5c50e4ca9802e 0x18f2667c447089a 0xafa66fc20f0cfe 0x36c6534ce39c6a) (w 0x270402f824099cf 0x83c33f826904c2 0x1ea41be892d143a 0x2706203840305ca)) (q (w 0x33ae107867f0c7d 0x2112680c3b71581 0x2b0268bc00d002e 0x3486226844707f2) (w 0xedc6138ac1186d 0x8541324c379a42 0x34ce06b88cc9a53 0x1da203fc07f0075))) (q (q (w 0x1b941854d3d874e 0x340098cb89a87 0x35b61d588ea9973 0x2ada6a1cd430ec5) (w 0x6f44524d7380ea 0x8040fe83229aef 0x79c28e8e1e9af3 0x2b6e3d08ada9afb)) (q (w 0x35fe46f80d7130d 0x2f4446080db1195 0x2c8c5c388f89b07 0xd9c1a788cc9647) (w 0x36261738266970f 0x104c58c8beb15c5 0x254e115895295c7 0x363607080ed1101))))) (q (q (q (q (w 0x365e16782db04f5 0x23c26cdc1d7121d 0x216a6cec1e903ba 0x9ea42dc7210426) (w 0x3482205c4110816 0x368e1b881e30792 0x63a3fecd010ff9 0x16ac691418f9632)) (q (w 0x1b541538b8e9a03 0x1a0428683570eee 0xa3c3bd43578e3a 0x30d661a88cc9b5f) (w 0x230407380f910fd 0x15d63a385749b83 0x12723a3c2f912a5 0xc0456949538a3e))) (q (q (w 0x345e0098d169b97 0x9ea658c0131961 0x1c145444dd187f2 0x8b460c4a8995a6) (w 0x366e6cd89949bd7 0x38360fe8d5512a9 0x368a3fec7fd1a41 0x75c3fe4da38f62)) (q (w 0x2b0413447fd8f62 0x374270dc2131a8a 0x1a4c3c24dd187fe 0x10462088b168d27) (w 0x1cec67b8c4f048d 0x313e141830a848f 0x387e47087fd119d 0x9ea71ac7b318bd)))) (q (q (q (w 0x387a409c40b1026 0x368c4604e1f918e 0x2a226d1c8e1118e 0xb2c1da4a89961e) (w 0x4ba587cd211842 0x5ac01d4c2183a2 0x3a34532416b8c7e 0x83c5ff4d2185f2)) (q (w 0x36260398d889c6f 0x103a720c69f0ca5 0xaba207c27b1796 0x1eb40aa42af8296) (w 0x3976344827a9ca7 0x182c6458bff04f5 0x99413482a3171e 0x110a305c21300ea))) (q (q (w 0x2fac18e4e6183be 0x18c1934e6781de 0x1c4c2c88c0a864f 0x16942da80169ceb) (w 0xa7e14f87849cef 0x3a7273fc0210a85 0x105c6204e8d8b6e 0x2c3e0f18b0e882f)) (q (w 0x18fa620ce0d1269 0x170a748c67d08ca 0x16cc6544e958aee 0xacc3cf4e978b46) (w 0x11b431f4e9d8332 0x2c046714e9f842a 0x3a8e2368ba499c7 0x2f9422c4ea7842a)))))))) (q (q (q (q (q (q (q (w 0x3ad615182409d63 0x19e2677c39b19dd 0x13f430947c98f92 0x2d0c5404eb7837e) (w 0x18c275cc5171ae6 0x143436a4ebd8a22 0x2c3e1b88b0e9d7f 0x1b52760c5b51ab1)) (q (w 0xed46674ec78cfe 0x3b2e2cc88c0999f 0x112a667c1db199d 0x333e66784070596) (w 0x3b3e0fe81ff04c1 0x1092667c1db199d 0x2ca162c1c3058a 0xe8c1044ed18132))) (q (q (w 0x160a769c30d061e 0xf822c1c2f1068a 0x1bf474d43db87b6 0x1dd21f0c7191ca6) (w 0x1c6434384650ff6 0x1a0c6e884448ff7 0x340276ac37105ca 0x7cc50e4d018b7e)) (q (w 0x2f8a76bc79903e7 0x2f8e3a7879709e2 0x32d20dfc1bf1d51 0x18ac3178de90b46) (w 0x32d66cd890f18c2 0x2f6422583b705a1 0x243a168c40103a6 0x32c21dbcd9b1bd2)))) (q (q (q (w 0x243c1db8cb50bc6 0x32d615686b0876f 0x1902430c71710c1 0x307e38c863b183e) (w 0x366e236821b0c81 0x31742328e6f11cd 0x239e31e863b0ea2 0x3a6a6f4c35f0149)) (q (w 0x7f41018e6f8e32 0x3b6617f8c189d37 0x3b6e5928ac104cd 0x205c1d886fd11cd) (w 0x281a473c67b0e32 0x3b7e4b98edd8cc6 0x7cc61386a91771 0x2c9603a8b249773))) (q (q (w 0x237a354c6a90ca5 0x256a770c8c90cc6 0x1d02771c9870cc6 0xdf45924ee5814a) (w 0x1d02774c8c71dcf 0x198c4f94eeb9bd2 0x85472b4eed92d2 0x116467b4e5788da)) (q (w 0x87c102881899ef 0x1f409c4eef81b6 0x1d4c608413982c6 0x1ff61b887fc9823) (w 0x2542468c8d11ba1 0x3bc63318e9b9d36 0x309a779c70f1dc9 0x317277ac6cd0d3e))))) (q (q (q (q (w 0xd2453f4ef78762 0x9ec3ff86a89df3 0x11945cc46a98e66 0x233c550860a9733) (w 0x1d0277dc95f126a 0x1cec0c54efd86a6 0x387634e8e1c8317 0x9ea77fc2a30d99)) (q (w 0x1a8c63a4c7798ee 0x1b2a63ac3bd07a2 0xab477f4f018d4a 0x3c0e55a8a829dff) (w 0x18f2782c1b311f1 0x1df2783cbab050e 0x304a784c7510b56 0x17b43134f0b8d62))) (q (q (w 0x20bc21045ed8a02 0x39763a98e5c9e1b 0x1df4344840b18ed 0x1a1c2df877498ef) (w 0x27164e2890e9e1f 0xef43bc8e5d0ef5 0x3c2e5f18f0a9cbb 0x36be3448daf17fd)) (q (w 0x3972788c2f115e1 0x20c26c4f138b6e 0x1a1c23285bf0a1e 0x3c5601a86408107) (w 0x3c5e035846d025a 0x55a781cf031785 0x2a0c1864f198afe 0x20b44178a411602)))) (q (q (q (w 0x23fc1864a838842 0x344247fc2f107ca 0x135c56e40338066 0x2b6617c8ad889af) (w 0x227a497c375125d 0x1c9c54c489f8f4e 0x2eb63868bac95bb 0x3b32175c71d05d5)) (q (w 0x1bc6be4d118f5a 0x160e39785829afb 0x1af26cdc7211b35 0x1c4477c46bd8f5a) (w 0x361639d8d849d9b 0x296277cc7191e1d 0xd14302445388a6 0x114622888388c0b))) (q (q (w 0x369a3bfc7170efd 0x1cf460648398e72 0x29363ae8a4c94b3 0x3482606c715185d) (w 0xddc70d4c2f86ee 0x103e5f5840e9a43 0x6c26d3c1e31c69 0x1c546ef41b18f52)) (q (w 0x34f638a8d3c9bbf 0x182a157c00f055d 0xdf4667460b86f6 0x30de1b88c36999f) (w 0x397263ac7a118e9 0x1c647894e1b8e32 0x2fc63898bf09c6b 0x2312495c5991255)))))) (q (q (q (q (q (w 0x1c4c44848c58652 0x2cb62f48b2c9123 0x3b52571c36d15c5 0x35e46224e5d8f5e) (w 0x19b6204866c988b 0x23fa73ac5691ce9 0x18041db48ff868a 0x31de38c8c76876f)) (q (w 0x6c2048c1a10121 0x1ea433641b186e2 0xede3d883b68cdb 0x1b4a63bc3bd18ed) (w 0x204a352c5030d4a 0x32640c40b1902 0x2a9a76ac50b0a02 0x6cc08f4aa79a3a))) (q (q (w 0x81e103830e9a3b 0x2302781cf030845 0xb12787c1bb0382 0xb160e184fd1522) (w 0x170c15285770f35 0x55433d83570d9a 0x205c5c786a308d6 0x4b21abc7a10e9e)) (q (w 0x36c477446b80ca 0x3c4e06d88fa9523 0x3c6e46c80d111f5 0x278a346c68d0019) (w 0x3c7e4b38f1d8cc2 0x25ba790cc6d1191 0x27da791c65d0cc2 0x24a2792c9730cc2)))) (q (q (q (w 0x1a8c3654ef19de2 0xd5c40b8517171e 0xd5e33d874f0f42 0x25ac4fcc66313f1) (w 0x31e663c895c9e4f 0x3ca637b87050675 0x63a795c14d0b09 0x26f43a0418f86ea)) (q (w 0x3cbe1b388ca9e5b 0x1c745c78d0d04f5 0x256434d8c9a9a1b 0x91a64dc1ff0406) (w 0xd6c7974f318562 0x2602799c7411e5f 0x3cde4c38f358cba 0x345a79cc07511bd))) (q (q (w 0x2be279dc5a70b72 0x2f8a57cc0e90a5a 0x6e44604f3d8806 0xb4422388a30792) (w 0xb460ce88c70802 0x230445183c917b1 0xb4446181a5035a 0x37d2168c8c7033a)) (q (w 0x2ee452f45bd8b7a 0x305c01a854e97b3 0x7fc19e4c1788e6 0x16cc5594df58402) (w 0x9bc1fb4f3f8b46 0xfde152827a84df 0x2d827a0cb13134d 0xfa47814f319e62))))) (q (q (q (q (w 0x3d1617f83409e87 0x1e1a556ca2b1559 0x23fa3c3c8211142 0x18b21d1c3a30582) (w 0x5c22b462d83aa 0x11cc23784b30026 0x11ce5a2801688df 0x32a2583cc75160d)) (q (w 0x37a7a3c5a70b72 0x37e01687bf0fbe 0x22023dfc3751b95 0x4a3efc0e501ea) (w 0x223a6e5c4c709ce 0x1c647044f499ba2 0x3cf639b8f3c9e97 0x19ec2348b091989))) (q (q (w 0x14ac2a64b098e36 0x219a7a6c71b0b4e 0x3ba44944f4f81ca 0xdf403a8b529ea3) (w 0xf1c50e874c9ea7 0x116c08085548e9b 0x12cc00b800d0026 0x155638d868708de)) (q (w 0x5527aac6fd102d 0x17847344f578ea2 0x39ee2048e7a9eb3 0x3b327adc5030935) (w 0xd9c4bb4f5d819e 0x19744a84f5f86c2 0x3d8e28086269ec3 0x2b3a7b2c50b0c4d)))) (q (q (q (w 0x1c6c23785551cb6 0x12cc22d45558b5e 0x1bfc77c80131cb7 0x15545678af9111a) (w 0x2c622aac5af08de 0x1c447754acf9792 0x9c416a8de295f3 0xf1c1e18baa85ab)) (q (w 0x19ec0aa8acd0dfa 0x5c22e863a959b 0x1c6c2378013001a 0x6e44514de38cf6) (w 0x19d431d41b99182 0x36966d2892c9dd7 0xf6a7b3c66113e5 0xb0621384230582))) (q (q (w 0x280216ac09705a9 0x345a1edc9ad0f4a 0x3d3a7b4c50f0a0a 0x11a45394f4f81ea) (w 0x3b462828ed09ed7 0x219a7b6c469092d 0x35527b7c06300da 0x131c31d4f718426)) (q (w 0x197446f44c78996 0x24027bac8d91ee7 0x26aa7bbc8fb0cba 0x3b627bcc9b10cba) (w 0x87276ccedb07f2 0x11c24940318062 0x17b44904047893a 0x10ac6ea45ed9b56))))))) (q (q (q (q (q (w 0x375638386f9184e 0x325b8c3a516e1 0x23727bdc5030a1a 0x96c24e4f7d83c2) (w 0x2de05b80de9eff 0x22960dd81c31149 0x9ea7c0c5e70ab5 0x1d5c6c28651178a)) (q (w 0x31ac5d386fd0eaa 0x1d5e20187a90d36 0x3e025d3ceb31e4d 0x2f1639e8c4b0dfe) (w 0x2e9a6c2c39713b1 0x1e4c0844f27944e 0xe9c5e647939072 0x280479389ee9f07))) (q (q (w 0x1ac4f34f279332 0x3e163308b0293cf 0x38c45ee80f51085 0x3e14330896b00ea) (w 0x159c4ec85291b16 0x3c9c4cc856d11b6 0x3e265b888fc9f0f 0x260c0ee883506b6)) (q (w 0x19346ec8c6710e2 0x24741ec88430e52 0xcec4d28be5043e 0x199c4a58a5914f2) (w 0x11d4322873d0cd2 0x1c1c37885e7193e 0x330c37f8c4b135a 0x2762438c9991f0a)))) (q (q (q (w 0x236c5f2c56b1856 0x3e1c4f285e710e2 0x3c9c50089990e7a 0x3e1e2f3861090e3) (w 0x27647c5c70f1bb5 0x1c3c6ee4f8d8a52 0x14a462589d9135a 0x1ca44cc8f870dfe)) (q (w 0x1c241e68c8a9bbb 0x14a417c8a3f0432 0x27f44ec89830e9e 0x1c2c386870f0e22) (w 0x27f2385c73d1296 0x23f45ed876f079a 0x7e410c83d906ce 0x28fc50a8721135a))) (q (q (w 0x3e1e335894b167e 0x32d27c7c70b1bb5 0x384479e83370d8e 0x252c4d683db0806) (w 0xd847c743db9402 0x1cf43858f871306 0x1ca449c46c79402 0x377436389e4996b)) (q (w 0x21c47938a011332 0x3400b88428d8f 0x376c7934ddd8026 0x236c363834310e2) (w 0xdb4330896a9f0f 0x1b1c7c387111306 0x1b1e46d89991e4e 0x26127c3c5290ab5))))) (w 0x28044d683db0de6 0x7b7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3456776130016821883179682374889717299893288964),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,2576175535806559587752570792615984),(22,548888),(24,810742502202318989),(25,108313439338637),(31,4685909879624235917343),(33,15099961385),(35,13960249479),(38,91268995678343),(39,27381252195),(40,65968618583418611683686311699910221849),(41,693273021504043192437245681669),(43,19948751844240868136501252),(63,59243416400319521383055493),(65,139101979517073),(67,1491011),(72,389300641935232441916208542080267184160785),(77,67102983767833649421090950),(78,113260906135695),(82,11274756136),(85,96718751334932021088870425),(86,66800826099900788803485832),(88,9408965508355497320607),(91,25388475337674377253666820),(95,9445746397715132317841),(96,139103322153093),(100,693273021504043187489376247827),(111,25388475337673277540712452),(127,77077913200372033191690400),(130,954862087519273109),(132,130857387475110),(140,959372835851313305),(148,16510599387),(154,1148557008301465783),(156,3166850113202627106908418604445470220431294481),(158,152464114477142015958780054190553332850734),(160,53330005368857),(164,15503868102),(167,837758051981418645),(170,1153060609606951132),(173,1085498366040055973),(174,140203236073607),(181,76171181955672715442585733),(182,69824894476341),(187,99516138332307),(194,6678478045741919027240),(197,1071983717256716454),(199,9408663730893022838937),(201,139102986608788),(216,9408924951217222000800),(220,5756068777312087449624),(223,693275741697817789794676277265),(230,87421443276945),(249,1148557006153965730),(250,1148557009375518910),(251,64876890841141),(252,828762948898234525),(253,1013402835428253844),(259,762606125114837128110189740037),(260,1315075283132653572),(270,810742502202318980),(273,262474118076930293647676858374),(280,1107986675685179539),(282,628947897750357090497287733383),(284,819750800968704134),(285,1035945023961890983),(286,1035923583082487942),(287,1035927981128999046),(288,1035927981531652230),(290,589388667972923711196955085386996326481961),(291,9372026980360896495785),(299,69521425837986203972141215),(302,9371954918371362455710),(311,311992928758686608703401328670),(314,135254024446087),(315,1135011022027219100),(316,631418941572030871145016451229),(317,102266259734690),(325,108864000680102),(335,115457101795695838296924199),(336,314474553264204533479919493149),(343,8302021209459294101648),(345,131957436235919),(351,419247151191322671839676169852613948489734),(352,8194885795656482901274490455908384),(354,279803768724218858952743911441),(355,14765695186),(358,62870599741582824055120008),(360,5192923314532166053416879282987032),(362,596749970605233053198351302801),(366,14647012062339038109700),(373,9335178533710127866013),(387,1008926177124515936),(388,11363464596172608667668),(393,21103847432788343701251629107351101460),(395,9408947493956987961534),(397,9445872500153832145056),(398,846777897163456660),(403,1040432680335081607),(405,14899536007),(406,2393485283571957786742675004956694),(408,93696436745360301518741529),(410,9445602261634725044384),(411,104465954168998),(415,828761848849604741),(427,9408979020802975768738),(450,76472859994754360032903313),(452,124826092160020613624643610),(458,16510501071),(459,1802453),(465,314471832996512338944708681748),(472,1153060609002537147),(474,869298643609600157),(475,76472860044298903668310046),(478,1139514621251829917),(493,5132058765743224878257060509999168),(495,4259615214973086965939501976721855834537443372),(496,1139543211977179300),(502,7785255666367503343748),(506,828761849185149061),(507,860289795288826018),(509,869299742987010207),(517,860288145685758111),(519,77075699505508196780597405),(520,828762948495548575),(523,633902378211998707190869541023),(524,8302034746649542385821),(527,93391917921215851992055840),(534,846777897163456533),(542,77078355922229802355146912),(544,14295810231),(551,1148518522240155807),(552,342311506039324676),(553,32039670540121858879045636),(554,828762948696875143),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(560,161083554308100),(565,720660062952104069),(567,119861063303365),(569,75566055071188231870718099),(578,120960574726297),(592,15053020595190753755202),(594,923326993851793540),(596,932334193106534532),(598,53803323994514284572033052),(599,986377388634980484),(600,8302030241949530955840),(601,119860593524899),(604,9335047910074916995096),(610,69827377692728),(611,134155586904269),(618,6789217063027384459304),(619,130302598054029),(623,4949373464363045048728027246149656),(628,869295893823824020),(634,8781650092015765151889),(636,106389641527145573804253216),(637,1035925232349929606),(650,9445872508950931800237),(659,1787978535727161362),(667,114362498097297),(675,35062427820024499074736153),(676,9371954918370355814558),(679,120960574849172),(682,633901772974222061043531022488),(683,93696104730989123407880214),(686,1818822),(689,1818831),(698,126035128804232467466305562),(704,950367285595668612),(705,11437553318590417379350),(715,119688268305299409180672066),(718,2150173130585465956269840052797468),(719,77378373754336014173970577),(734,9445872506201683009693),(738,531488534214139929),(741,1135030266232471708),(743,122408425186410819356295234),(745,1144034165945630846),(750,311992929939422357805041467422),(758,633897843965317323446612262942),(769,69824894402613),(770,38388006895667805359087654),(771,117112082505881),(773,1139510222869774489),(776,14899888311),(778,14295441555),(782,77380144857966262831538351),(783,4612122914324849532953),(786,139103322202266),(790,76473450434700800018342033),(793,14093884489946423025695),(799,15839297700),(802,14899667091),(810,11274821689),(812,114860497212358231730036813),(813,77078097838972647616594086),(822,631423777865780788651822932125),(823,1139543211977179296),(824,132506252263620),(825,14020097521899197530172),(828,1639371844329504812),(838,9335119974269313196165),(839,1135039063399170220),(841,115457101795695841719599151),(844,1153060609002700976),(850,1153054009650970799),(852,77077544414110445611589794),(853,64877696032793),(855,1144046262788341966),(856,1080995317645164718),(857,1144046262788145326),(858,1144045712428351662),(862,139104395993264),(865,11806208971939372064785),(867,83571340304438),(875,11437508280944943357974),(877,126455112458280),(884,130568490055422470280331314),(887,1022418282630906004),(901,1148519072331112555),(927,135256037703721),(931,9408663735840825090183),(932,14020088509751603191861),(933,1153060606586691772),(934,77078356160951919358484642),(939,77078097884011391729721506),(941,1144052860663316666),(947,14020097521897922011165),(950,828759099802173573),(951,309521886338924824917369618461),(957,1153060608667254972),(959,93090424327067394069930009),(961,115457101795695841048772687),(963,11474446838078146068542),(964,1589840494832894014),(965,9335065933273747693721),(967,64382089111547529435299997),(969,1148544911861604518),(973,1153061708313116862),(974,67102983902946036691493008),(991,1040432130579177619),(992,8191210140627843129491),(993,1769950938648330244),(994,1787965337157812228),(995,93394131665628081068408852),(996,33853944816841031409844268),(997,1823994134176776196),(998,1842008532686258180),(999,945855437886095507),(1000,1032479775975929095683020595220),(1001,309512818362206001126114238484),(1002,9445602263833815408807),(1003,3547445),(1004,3137845),(1005,98967322034233),(1006,9445872506202488479932),(1007,8265100695865148883040),(1008,7748456757111532191891),(1011,3449113),(1012,3514649),(1013,3547417),(1014,17047535735),(1015,3514653),(1016,3547421),(1017,954848886466486293),(1018,3514655),(1019,3547423),(1020,3252517),(1021,140754468700365),(1022,76472859994753809337565343),(1023,1040433780048076967),(1024,1769972931565568044),(1025,869294244623491205),(1026,1783483730447679532),(1027,14499618272979467206722),(1028,1819512527466643500),(1029,1842030525603495980),(1032,72845455256526777146785932),(1033,549700692219197857197966221469),(1035,1153060609606951100),(1036,2287643992259098345492),(1038,3137847),(1040,3547447),(1041,14942340130748496445506),(1042,1153054011597529264),(1043,1153054010859307168),(1044,140203907670238),(1045,108864805871769),(1050,3547457),(1051,9482765964655509372982),(1052,127008492798118),(1053,2990417),(1054,126035018231867610875183154),(1055,77380661434356521609445582),(1056,14610298737421724516418),(1057,80273342496875),(1058,756685010740740136),(1059,277330608654923736974124138512),(1060,954843394345042004),(1061,864771401797632064),(1062,132505044287624),(1063,126034796753829742013726740),(1064,9076897086833690108082),(1065,37782326460230225082359833),(1068,1134987379439861884),(1069,103366375415977),(1070,1144045712428294318),(1071,1143994578694602878),(1072,1032478869355378396349382189109),(1074,3514721),(1075,1080944183911415920),(1077,819735405523927094),(1078,3121511),(1079,3449191),(1080,69276413927478),(1081,9297848144166145523836),(1084,1107986125795221657),(1085,1035908187637710950),(1086,314474553264218049226603929629),(1087,684627416702812184),(1088,1008886589873487968),(1089,810728206269186100),(1090,12349530275),(1091,657604719426961424),(1092,9445872477612233072813),(1094,120960574529669),(1095,1040435979876753580),(1096,126035128930331057606770765),(1097,13758431367),(1099,1153045213624926367),(1100,140202632429766),(1103,1148550411231371409),(1106,702640713217089569),(1107,711647912471830561),(1108,309520072839492420532810653728),(1109,8486448130995493683368),(1113,19607431447974447308873147609761701913),(1114,1085494518890045575),(1122,891813893571420292),(1128,76471679394125893476884642),(1129,14295892104),(1134,1013431976714305681),(1139,9445872508949119860898),(1145,100617462030484),(1146,132506252386440),(1151,314471831225602389870454898708),(1155,9408979023553500029150),(1161,139104396001476),(1162,711649014467035166),(1167,20771337592410081520240230993746149422),(1171,14899331207),(1173,37782178872753091688767508),(1175,824251651548455047),(1177,954862087519248519),(1179,132506251755653),(1180,64877092053017),(1181,1040455772025577638),(1182,135254830178502),(1184,828761847977156755),(1186,17047142519),(1188,828759099802173593),(1190,1107989974220185769),(1191,1153045214430617760),(1193,72543814246076458940366984),(1195,114852565098911131373150253),(1201,1139543211977179324),(1206,1148524020133839001),(1213,14899290247),(1218,1148524020133937305),(1223,104465887019174),(1224,1153061708514320560),(1229,76473819184913246393303202),(1234,9408668240540568223906),(1239,9076838540037124972679),(1244,7859069664260307075112),(1246,100067638255673),(1248,631422264937479220554433241140),(1249,127008693805203),(1250,9371765731442414837814),(1251,522474187529920537),(1252,101166412464281),(1253,810733703222796349),(1254,101167351799943),(1255,63777626210742465494925444),(1257,9445818456959444811983),(1261,8783315829693635436171862257082397),(1267,117110337642629),(1272,9076667380160534036652),(1276,16107003945),(1277,1148518522441482393),(1279,14020660472952130461788),(1281,1139540463197888669),(1285,96716463916146683877253149),(1286,9334921799940239065116),(1287,131956831862838),(1288,64877092315192),(1289,105015844151461),(1290,1107989974287311029),(1291,14093884498194169839678),(1292,14093884498192558907423),(1293,15503991003),(1294,1148524020670759074),(1295,869294245831483545),(1296,105565330546729),(1297,14899912887),(1298,11363577188362450542617),(1299,17114734823),(1300,140201827098822),(1301,3383607),(1302,140204713058524),(1303,14093884498192760234015),(1304,3416445),(1305,2535603292888472296343975930331168),(1306,2535603292888878138225496202870816),(1307,1153061708313116883),(1308,8301953676907440758941),(1309,9445872513900345000109),(1310,17114579154),(1311,9408668240540769550498),(1312,3383679),(1313,531488533610160153),(1314,1843407),(1315,1098995421160833157),(1316,117112082702469),(1317,762606125262424593148619759641),(1318,9334935305787561263156),(1319,1067469668241768532),(1320,9445872512251077689564),(1321,833250047998459944),(1322,869295893823824008),(1323,127008760995975),(1324,122058140213414),(1325,68727396302904),(1326,869287647486615688),(1327,9408979022452780179644),(1328,140203907670214),(1329,3121473),(1330,869298644079460514),(1331,869283249036984350),(1332,55616233018501827335094302),(1333,262470492037476332793191841836),(1334,1148557007965921461),(1335,2576168112700718175857000131002400),(1336,950365636999438489),(1337,114362364010649),(1338,2548021),(1339,64877092077621),(1340,1148519072331612319),(1341,3416405),(1342,2352999702804366491168061698342932),(1343,93091568025198314727579668),(1344,1085491218409136281),(1345,21103847425351937794003856275733348372),(1346,833201119059836952),(1347,1387138925356941332),(1348,8523224525001905684612),(1349,1139543212849496240),(1350,135255434215590),(1351,8338612924538794868760),(1352,6715317451105015078933),(1353,96717644530288698027540505),(1354,104465954169010),(1355,1892562),(1356,14093884498194169970782),(1357,9335088446319585181724),(1358,135255031431327),(1359,3514709),(1360,833265441161150488),(1361,1098999269653364941),(1362,14093884498194169970750),(1363,77380661434362020106969276),(1364,1818759),(1365,14020088509751603454037),(1366,124825944703162713570205718),(1367,11437377678205419708454),(1368,1108001519562064055),(1369,981901280825409620),(1370,3137857),(1371,132506252263560),(1372,76473782561664169179316385),(1373,15100797063),(1374,2535603292888287801877792377241620),(1375,2629943),(1376,869296994543542434),(1377,7822288786995836600404),(1378,1711506404651393116),(1379,117111746961556),(1380,1148522370866495654),(1381,6715303975492518330420),(1382,77380587606848379209392296),(1383,633902378027517747959585759394),(1384,9371635122109512581172),(1385,1040432681274720425),(1386,8855126288044705611828),(1387,633902378211998707192077582498),(1388,100617461899397),(1389,1148557009375445188),(1390,1720444885033402462),(1391,9002857885867424587923),(1392,109412279795844),(1393,631407152995754114171500994708),(1394,15503532167),(1395,9445872513898734166197),(1396,12544200349672429617172),(1397,16510787782),(1398,7859141737249454194841),(1399,1148522370933645490),(1400,93090424349583742737989661),(1401,17114480799),(1402,5906030645),(1403,93696104730988573517668377),(1404,92366896300085),(1405,833250047327371304),(1406,13758939272),(1407,1108012517093875847),(1408,3416373),(1409,833250050884157480),(1410,9445872508950931939516),(1411,633902378470253114877692625053),(1412,139104395894932),(1413,871547570167862407739535269919),(1414,117111746961555),(1415,77379554359464781218594973),(1416,127008492503172),(1417,64877092151349),(1418,9334881264245931221140),(1419,855785096552505513),(1420,1148522920622260386),(1421,9297843613625530097688),(1422,6641553030194527731764),(1423,725165861937872960),(1424,15100747911),(1425,725163659088871452),(1426,101166412488857),(1427,1144046262788145329),(1428,12544222866020157857817),(1429,15101116575),(1430,8523409173135913902233),(1431,1153060609002946768),(1432,139104396099809),(1433,116010826260646),(1434,1892499),(1435,9445872500154973159629),(1436,1153060609002946736),(1437,139104395755684),(1438,129755728085129),(1439,140200686051509),(1440,8892402623948336406704),(1441,9445746390018014355616),(1442,9224371956933029240979),(1443,828762948898160788),(1444,14610298723676822274079),(1445,869294244422164616),(1446,703187724824897537175839735820),(1447,101167352135846),(1448,12349366326),(1449,8892199939422498898056),(1450,7121289988698641997972),(1451,3121461),(1452,2535603292888877971571416651677716),(1453,309521885637763895933809172505),(1454,11400650854583918886972),(1455,2535603292888287675761057945911316),(1456,130857387352233),(1457,87971199090833),(1458,101165808427153),(1459,21104030021515892747557267085877198886),(1460,572020930256494617),(1461,1040432681274720391),(1462,314456417236916848212670988320),(1463,2576175539735826751411898984890400),(1464,96716463925153882997776413),(1465,15168348324),(1466,74357940935341590908985522),(1467,1035923583082487951),(1468,2535603292888287675761057946026020),(1469,309521885637763895933809229853),(1470,93091568128783305247465492),(1471,711652310518341665),(1472,2271904730338006202848682145497134),(1473,9445881522749001547998),(1474,314473645684251975838515740710),(1475,100065759207481),(1476,9298258023415256023236),(1477,76171182140342292813521032),(1478,16913170549),(1479,1139514621721690274),(1480,1157564208629153856),(1481,15385147574505182036028),(1482,2535603292888472287334577115463712),(1483,139102919057565),(1484,139104597328077),(1485,76473634987712128386293907),(1486,93696104730989123407880230),(1487,1148557008100139191),(1488,11437553318590417379366),(1489,2576168112700238546999185020272672),(1490,16577495204),(1491,131956898979947),(1492,314474552489432276835339001887),(1493,9003074081739215569064),(1494,1711437685778645084),(1495,14295670931),(1496,76473634987712128990462130),(1497,102762273731957281459183645),(1498,14020097521899197399100),(1499,314474552489270129104798400543),(1500,9408979015304142626978),(1501,114362497958021),(1502,240188780625134525140777033757),(1503,15100870713),(1504,869295344135118996),(1505,2352920464969264934159934936055828),(1506,1148541613326737591),(1507,20771662175342365051649850821608644640),(1508,1153054011731607725),(1509,1148555905367113890),(1510,2535603292888877994092713793224736),(1511,77378373727307818400473245),(1512,810733700538114069),(1513,4949467541759335415035345249148948),(1514,102763233088753752615854100),(1515,7708157486397560741648699153154068),(1516,77078356151939224357576866),(1517,9002857885867559002276),(1518,959367885968531592),(1519,60150036978056947204948102),(1520,37782178872750892799901725),(1521,9445881522749001294014),(1522,1108007561305202713),(1523,37783322674486047780020244),(1524,1013430876397371551),(1525,851279847053607069),(1526,140203907670182),(1527,14020088509750529646652),(1528,126035128817741066922393660),(1529,9335160520960952983699),(1530,2352999700990719471290939779293204),(1531,2531609),(1532,9002839869819446468756),(1533,93090424309049696622772249),(1534,6789194545579271823493),(1535,139103388934308),(1536,864776896871931929),(1537,9482765963555997745204),(1538,2793753),(1539,139103322153156),(1540,12986944728738130296861),(1541,19275672138467955724196192034754838548),(1542,14020088513050473570349),(1543,16174981327),(1544,9334908288592877379738),(1545,9445881522749001547966),(1546,6715317457704702353462),(1547,124259579633797),(1548,8523251547150365376678),(1549,2393485284176568275008929151631392),(1550,129359674799147903906914324),(1551,9335070422577039343748),(1552,1013411081899679892),(1553,93696104744499372399837215),(1554,2352920464969264934159934936088608),(1555,1139516821281816738),(1556,309521885637935051961304080413),(1557,16510599381),(1558,9076897086833086128283),(1559,74356059200793093166407842),(1560,96718677547953526690521113),(1561,1153054011731583152),(1562,6715317487940734992405),(1563,77380587377132908953485472),(1564,64876890751001),(1565,92919471218836),(1566,11806488200064943972400),(1567,1144019871287582878),(1568,824258248550875200),(1569,1108009217485824198),(1570,628947897897755379609068019860),(1571,16510402707),(1572,13289054355),(1573,1148555359034024119),(1574,5192920848324896149781944565596316),(1575,762606127070223528420134240301),(1576,6752314567678965612584),(1577,77078097884006443927306402),(1578,455617249381100922193300258951),(1579,69521019982603231002116230),(1580,828754151395762311),(1581,1099002567919771844),(1582,1085473625552068770),(1583,633898145016018457555637633181),(1584,1153060607928934560),(1585,1153054010859184288),(1586,1153045214363123869),(1587,101165808427141),(1588,108314244620421),(1589,9408924972108614082722),(1590,126454038077464),(1591,981896882308792452),(1592,633901773896676362166604251298),(1593,14094388902452215595070),(1594,77078356138405333248000157),(1595,626473225859519980254772060317),(1596,131953610522678),(1597,9408708773487305965734),(1598,846777897163235461),(1599,1040435979876753589),(1600,549700692145365843807275557009),(1601,959382182505652377),(1602,123709689569415),(1603,89618654298214),(1604,2535603292888878115704199061323844),(1605,1022420481855627428),(1606,1892565),(1607,138554573111420),(1608,869283245211238424),(1609,117111143178393),(1610,314474552895283167754157989920),(1611,1153054011731746992),(1612,1067447680156934276),(1613,132506654630014),(1614,15101288646),(1615,17114603718),(1616,15503999142),(1617,1892518),(1618,7674638256169192398983),(1619,869283249036984348),(1620,981897982156111924),(1621,114852565098911130903347229),(1622,54709649410832983379918876),(1623,9076874545743393079471),(1624,981897982156128310),(1625,1107986675685302447),(1626,56630754844697),(1627,126456722620457),(1628,1135026966690889852),(1629,64876890726425),(1630,127007552766087),(1631,1035947774888738918),(1632,1148518522441425049),(1633,17114603730),(1634,14295908500),(1635,8855162322339282550812),(1636,58337644489923968843964578),(1637,131953475354665),(1638,134156593676493),(1639,77380661164101506740494489),(1640,1099010815397634221),(1641,69826773712952),(1642,9445881518900173586611),(1643,135255904018630),(1644,5760432127447098322723087904333844),(1645,9002970490149545255045),(1646,100067638190121),(1647,1099010815397568681),(1648,9298194926832661831741),(1649,4649875534352767478232966197173575029786558470),(1650,1148519072331636895),(1651,58336611337101117405700117),(1652,9445872506202152796324),(1653,132504305901737),(1654,1720444884831944766),(1655,7121271971551084273725),(1656,64079746868077093224218708),(1657,16846340294),(1658,106389051208818866430148639),(1659,69822218352273219801628804),(1660,97866870849683),(1661,1153061707440685264),(1662,99516473909395),(1663,1098999269653364869),(1664,9335047910077265846336),(1665,1153061709319749822),(1666,869299739899117598),(1667,9002880406064719110308),(1668,21103847432788343848839105142306635796),(1669,157906306158329487247986210662206088126489),(1670,77380587498728999716487330),(1671,140204712665247),(1672,1139543211976663193),(1673,120960574726301),(1674,1013431976714674336),(1675,981897982156013608),(1676,15839297573),(1677,936862535100989575),(1678,693273020766173422891324063764),(1679,17114480847),(1680,869294245227544712),(1681,981897982156210240),(1682,14093884496544365264951),(1683,7674638256169058181253),(1684,828755251309904005),(1685,1107991623957405877),(1686,106390084249003342833516576),(1687,1711506404651393084),(1688,5111761499046045117776241871945888),(1689,6715299436706505596949),(1690,13893157023),(1691,14020088509750529458235),(1692,12544348973408136634435),(1693,9408979022453853921468),(1694,14020088505352482988085),(1695,2576175539735826751410799204818976),(1696,604172774547398091968487817364),(1697,7708078258235046477295710500200484),(1698,106115422920873),(1699,9408979023553701462238),(1700,1148557009375445182),(1701,1139542110049312935),(1702,14020088509750529499195),(1703,1153061709319430303),(1704,9445881516150924902576),(1705,9445881522748330090677),(1706,1139516820879220900),(1707,9482446177196128600118),(1708,981897982155882520),(1709,77380587498735597255950484),(1710,1720444884563615838),(1711,1157565308946219072),(1712,1157494381789184064),(1713,693273020434010430175254290440),(1714,140203907670242),(1715,96718751605150747711701024),(1716,108312969494662),(1717,96718677547955176494858271),(1718,6198808639032118452264),(1719,106115624263861),(1720,101712745365592),(1721,1085491218543354009),(1722,14093884494345342009403),(1723,5756032705080064180249),(1724,1098979476296196244),(1725,623995532539951397781544075412),(1726,8892344046363163631756),(1727,8855247886883912065045),(1728,277331515939624790701357154348),(1729,810733705034899477),(1730,14764826708),(1731,9408947493957323702462),(1732,1085468676608802961),(1733,14094360711),(1734,8264848494286016135264),(1735,63777580523575),(1736,15237582629114894598206),(1737,15503966421),(1738,15503851656),(1739,1085469776657326242),(1740,2576175539736011340464119670374431),(1741,15168086149),(1742,1013398437112578076),(1743,114362363879559),(1744,106390084249006641368006681),(1745,557131355101487052448212418584),(1746,1098981675520778292),(1747,72846082535910472508784797),(1748,9297978721614351212598),(1749,1080983771162443888),(1750,2393485284176568275008928950255638),(1751,1153060607996166317),(1752,14295670917),(1753,114362967720069),(1754,1892574),(1755,135254024773791),(1756,74357461319984127709347974),(1757,132504439890055),(1758,13023815695588877959188),(1759,8855446074960102162568),(1760,6678405983748827086872),(1761,13960265861),(1762,9002970490152766840979),(1763,8486452634595120971910),(1764,633902378359595187678180262094),(1765,1076480171736342663),(1766,73751743860435318383739014),(1767,17114554566),(1768,869299743725289634),(1769,4132561606656395673604),(1770,5131972098758095542163329988706465),(1771,1098995421161300116),(1772,73751264213560905472090245),(1773,63778587344952),(1774,119860593524843),(1775,14020088513050138124341),(1776,101165338624133),(1777,9335137988668292710604),(1778,12986944728738130567197),(1779,1153045214564835488),(1780,11274756149),(1781,8523251547150365376681),(1782,828761847977156741),(1783,828750302635262097),(1784,132506252247176),(1785,76473782561672966145056988),(1786,135252279746723),(1787,1153054009718317232),(1788,124259109249157),(1789,828749752879423623),(1790,101165808427143),(1791,15973802150),(1792,1099002018432434381),(1793,16510500959),(1794,9445872513900344737965),(1795,38388006895680449608409117),(1796,134156258173092),(1797,309514329740854972839673200669),(1798,869295345544487036),(1799,131404995559591),(1800,9408979023553499766974),(1801,846777897163366533),(1802,16510525638),(1803,1098999269652856979),(1804,14765695124),(1805,9445872497402972487837),(1806,1108018014988288207),(1807,4563997778070674828351404945965080),(1808,48384216334391),(1809,1148557007496159389),(1810,240186060320566859056284057629),(1811,9445881516150320775343),(1812,63777580449847),(1813,140203236540623),(1814,531488534214385720),(1815,828755250907390100),(1816,101166412406932),(1817,563014831117606968),(1818,9445872500151751557277),(1819,139103388934313),(1820,15503892644),(1821,531488533408841753),(1822,46733002727449),(1823,5704704025),(1824,9076883578784056729766),(1825,1153054010859307228),(1826,1139534415078768788),(1827,68725382774839),(1828,96717644530288698296041501),(1829,96716463925153882192478225),(1830,68725382766617),(1831,132506251894917),(1832,932353987671433351),(1833,1139548160853287132),(1834,531478088048451637),(1835,134155922120837),(1836,64877696294968),(1837,65894242622850078675615876),(1838,626470506403660189539518193826),(1839,531488534214148121),(1840,58337681405931764137042065),(1841,46732935602201),(1842,16443490514),(1843,55617266207344130883035289),(1844,9445881521099398504670),(1845,96718751334932021088878623),(1846,130857387352239),(1847,139104396001444),(1848,53332018651161),(1849,531488533610242103),(1850,2535541386516779351824868166516756),(1851,1013431426018943123),(1852,134156258173124),(1853,9445881516149314166943),(1854,14093884498192558989367),(1855,841834288809837219199997517829),(1856,123709823770784),(1857,1949927),(1858,9445881516150522241214),(1859,309514329519480519412582621204),(1860,2535603292888472296341775363342365),(1861,13154590855),(1862,9445872500154972758173),(1863,93696437024583479422345241),(1864,16174915748),(1865,1098995421160874117),(1866,8265145769249046364316),(1867,9335065932723052249140),(1868,1745044),(1869,16979878000),(1870,5172633493308612027649046307143839),(1871,15839076485),(1872,93091900089111838659616788),(1873,16577233029),(1874,762606125446892033885715275796),(1875,16577273989),(1876,693273020434064477219409002513),(1877,16980287693),(1878,67627884675128),(1879,828762947488784519),(1880,609126650177158998776142250116),(1881,15503646889),(1882,1035927981732978822),(1883,106389641527147773028409361),(1884,9445818456955887550617),(1885,9002961468658854166676),(1886,9445818456959310471328),(1887,1153054011597365424),(1888,68010231796101449700802584),(1889,13288808581),(1890,77380624486822979638263982),(1891,1153054009718079661),(1892,139103388999853),(1893,5756068766866458976280),(1894,1387141674270367764),(1895,101166882300067),(1896,7637744768021773295752),(1897,51181200588545263619611380445050208260),(1898,123709689569413),(1899,633902378470293669816944828578),(1900,69822587354720234819076232),(1901,7121280983148990349448),(1902,139654083887145),(1903,139654084231294),(1904,131952670867480),(1905,131953476304948),(1906,756669616369631272),(1907,106114214813849),(1908,106114214813720),(1909,134155586797677),(1910,131956831748198),(1911,50478740777295149074391069),(1912,16979919011),(1913,756669614490558504),(1914,5192923329041194566371423450169506),(1915,77380587593311189900599458),(1916,1153060609606656157),(1917,9334917291935585861656),(1918,531488533610160169),(1919,1153054011597119655),(1920,9445818463005819134127),(1921,21103847425351937794003856275733217300),(1922,8264843959344669401113),(1923,9003074081739215610024),(1924,9335151509363181977757),(1925,633902378470275652120437309614),(1926,15347983837391013478448),(1927,702645111263600673),(1928,93090424349583742872231965),(1929,8486204891529061244949),(1930,1099002567046897797),(1931,1099002564631011461),(1932,1004404982089474194),(1933,8486204919017993052181),(1934,126458870366249),(1935,126458870956128),(1936,126455112728600),(1937,16107503719),(1938,139653413142654),(1939,69276414033974),(1940,124807321944247),(1941,75566055071195379099197599),(1942,6715425555642174865473),(1943,98966247579705),(1944,9372026980361433440425),(1945,6641512478557770285121),(1946,126455917715508),(1947,131956831846452),(1948,1080956828496298008),(1949,9335047913926496157736),(1950,9445881522746383933623),(1951,9335065932723455115348),(1952,7822284243258397327413),(1953,21103847425351937720198863931708792852),(1954,1107989974488637606),(1955,9335047913926496256052),(1956,8523265057949247439010),(1957,139104060498084),(1958,139102919499972),(1959,8855396506223854534768),(1960,106113811152920),(1961,1085473624411127961),(1962,1153060609002856636),(1963,1153060609002799323),(1964,77380661420846272550281435),(1965,132505044304008),(1966,11363464595622852796441),(1967,105565196328985),(1968,16107462759),(1969,1153045214564942031),(1970,1153045214564942029),(1971,131956831289385),(1972,981899629007347752),(1973,117111948386457),(1974,117111948624008),(1975,1080956829100482672),(1976,1139516820879220905),(1977,131951596724248),(1978,131956831617048),(1979,131956831649820),(1980,131956831944768),(1981,132505782591621),(1982,1013431976714281105),(1983,936856487049109669),(1984,1148553160010907846),(1985,2535603292888877994092713524764704),(1986,833250050884558902),(1987,135254830129350),(1988,792328777197504346311495163935),(1989,56630755106872),(1990,950318352160194616),(1991,77075810226469297596334136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260a7c8c7291625 0x3e3c58986550c16 0x191c1ed894b0e52 0x26645008f850e7a) (w 0x26b41ad898287b7 0x210c62589a51bb2 0x1bfc37887071f1a 0x19146618a590096)) (q (w 0x182e4a585e7193e 0x1644326886d1589 0x29644ec8475043e 0x19a43338a230aba) (w 0x260a436c72913fa 0x16444ec84851626 0x19940d78a350b0e 0x76c6334ac58cd6))) (q (q (w 0x30a442188fd1bb3 0x29c4180898304ea 0x100c4c28d6f066e 0x17ec48e8ac5135a) (w 0x1ca4385886d0b9a 0x27944fe873d0cd6 0x1b1c7c283db0c16 0x26645008f2710e2)) (q (w 0x35742e6886c87b7 0x1c34393888b1482 0xe9c4d6460b93fa 0x23f424281191306) (w 0x161c2c8859513b2 0x1c3430589ff1a5e 0x1c346b8460b93fa 0x260c1168de88d8f)))) (q (q (q (w 0x1d041ec8a15066e 0x19ac4458a410f0a 0x26b2385c7270cce 0x121408c89831bbe) (w 0x16442ca89d911fa 0x27bc38589ff0b0e 0x1cf433586650c16 0x1c9c4fe86c70e1a)) (q (w 0x182e4e688428233 0x2f04633813301c2 0xebc4d688fd1b3a 0x1c2e33586651bbe) (w 0x1314436c85b177d 0x34bc1cd870b1306 0x1c9c4fe86c70e1a 0x157a08cc11913ca))) (q (q (w 0x1e142e683d91562 0x4644458a411aba 0x199c33589fd0d8e 0x9ea08cc7270e7a) (w 0x29dc6f48b171c6e 0xcec794898305fe 0x1c9c39e894b142a 0xdc24c46c78232)) (q (w 0x25ac7188075118a 0x199c32684750cc2 0x38dc6e844758cd2 0x2c4c53b89ad1bd2) (w 0xcf438282f91306 0x1cf44a58475043e 0x2b043b68cf68c9b 0x29dc4d68de914ae))))) (q (q (q (q (w 0xc0417f89831626 0x252c19e870505f2 0x387400646698e7a 0x1c645cc852f1086) (w 0x2e9c54b8b350c6a 0x27bc33482370e7a 0x1e1444e886f0c9a 0x199c33586c707b2)) (q (w 0x260a08cc1190e4e 0x4641a1836f14ee 0x4ca08cc9990e4e 0x27ba305cc670c16) (w 0x27f2326c661152e 0x377c4fc88fd1a22 0xfa441a8a3116e2 0x357448e88a11136))) (q (q (w 0x19ac33285cd0bd2 0x19844f746698e4e 0x2794334855d08fa 0x193429489d90ace) (w 0xdcc5818983135a 0x266408c834306de 0x26b47c4891c8cd3 0x7a40e881dd106a)) (q (w 0x159c3c289e51142 0xcec30589d907b2 0x193438385310a52 0x1cf4333866b1bd2) (w 0x210a326c2430e4e 0xe2c1c881771c26 0x182e4a0860a8723 0x1b1e2b38c8d13b1)))) (q (q (q (w 0x279459681e90835 0x8dc1c8860b0d8e 0x2274437847513de 0xcf41ec821f0f0a) (w 0x252c17c8879142a 0x1e0439e86670cd6 0x2ad43c243918e4e 0x247447e83e916e2)) (q (w 0x199c33581d103ba 0x27240f489ad06b6 0x362c421441b8e4e 0x38c429480e501ea) (w 0x106c4f2856713b2 0xe444c1864d12d6 0x4664cc81190cd2 0x156a1c8c69d19ad))) (q (q (w 0x1c9c71d441b8de2 0x1cf45f2874088eb 0x182e4fe870d0e4e 0x26b4326cc2f10b5) (w 0xd9c5df89830cd3 0x1cf44a5860b06c2 0x26641ed811911b6 0xce412784448c17)) (q (w 0x23446aa83c30f62 0xd9c4c189ad05f2 0x252c1a18bbf06c2 0x30e44ec424f8e7a) (w 0x1c9c127873d1856 0x26641ed811911b6 0x11bc603460b8c16 0x2762363c70f13b2)))))) (q (q (q (q (q (w 0x1b1c3a0856b1d56 0x93e1278ddd0e4e 0x1b1e0d383e91f05 0x2a8a385cdc308ad) (w 0x15ac4ec85290e46 0x3612436c86d0e82 0x260c1b087410ad6 0x27fc1cd858710da)) (q (w 0x2b7444d8a310ec2 0x93c4fe87270e1a 0x236c333866b0cca 0x17342f285df1bba) (w 0x26641ed81190c16 0xd9c334896a849f 0x182e39e894b06d2 0x3aac2d38c6f0ac1))) (q (q (w 0x1cf44a583971b62 0x1c3c4fe89d90a52 0x182c3a046678e1a 0x236c393856d0cce) (w 0x1c9c355460b93ca 0x182c4c189e511b6 0x26641ed8119049e 0x93e5be85408233)) (q (w 0xf6e2b480d7023d 0x128c28686b502b5 0x163406f415b84e2 0xb43e288410b2e) (w 0x1e1435d8dde8b2f 0x203c3eb8a41112a 0x1c54178830d11fe 0x277a305c72f0e8a)))) (q (q (q (w 0x8e2333c9eb11ea 0x19a632986510096 0x2e22335c72f1d1d 0x20fa35dc6eb0dee) (w 0x168c163483f8f46 0x19744eb486d8a56 0x21c64ee8a1b10df 0x12ba44ec3671c75)) (q (w 0x4a45d281fd0436 0x189c55d855d0916 0x72c0a683d30296 0x1dd414a862b03ae) (w 0x18943a885a30ef2 0x1bac378855e829b 0xc54098414d829a 0xe3c320814f07a6))) (q (q (w 0x122c24787791476 0x157c2ae86eb0dee 0x5343a8852f0c4a 0x168c31581dd0c4e) (w 0x283a0a7c5a30f16 0x3dd42b5811f0222 0x3cdc18488150fd2 0xedc731890c862b)) (q (w 0xd24466438f9186 0xd544ba43b786c2 0xc541e9c3b71196 0x19041cd8205071e) (w 0x1bdc39e848b0ef2 0x157c2ae8d830dd6 0x18ac0ce81ed15ce 0xc5631385190a2e))))) (q (q (q (q (w 0xc540b38e650ef1 0x53c29786251436 0x5343158751094e 0x21b4438414d8b46) (w 0x168c3138517029a 0x53e1b88b16829b 0xc561b383551319 0x1ec41c7c5df0299)) (q (w 0x275c33089648f17 0x21c633189dc90db 0xf0c10c8dd1088d 0x1112468cd5506d6) (w 0x1cf419c48fd9582 0x111477b82ed0faa 0xf0c3d882191ba2 0xdac1c28d5505f2))) (q (q (w 0x3912176c75d1c1a 0x30629480c10202 0x78c3a5894f0965 0x301c06085af0792) (w 0x3063d88015127e 0x1dec67483c70061 0x142c232868709b2 0x17947b140318f62)) (q (w 0x1ec40188ab3070b 0x19146e188488063 0x179428084771552 0xbb43c580311e7e) (w 0x13662f2855e8063 0x1e2c39e85290aaa 0xc617680310f62 0x30dc1b88dd5058d)))) (q (q (q (w 0x23f2176c7b10b5e 0x1de434487531ba2 0x3dc406082ed0fba 0xc41b8878b0f62) (w 0x12a2060c71b0b5e 0x11dc24a8aa900da 0xbb62f286450a02 0x3cfc2aac6870ef5)) (q (w 0x1914424474b9566 0x1794176846d1552 0x1ec449f878b0e96 0x10ac58b8c2685db) (w 0x24fc61b82ed0e97 0xc406083710f62 0x30c1fc81528063 0x1cf418085310676))) (q (q (w 0x1164346877a8183 0x29142af85610c32 0x1ec461b873d0f16 0x1bfc3788e0485db) (w 0xcec4f8842b05da 0x30461b873d08aa 0xdc43d88b0f0ffa 0xdc43a542ed8f16)) (q (w 0x1a3455c855e8d1b 0xbb438086f30e0e 0x4143d88c370e7a 0x14d43d88b0f1ee2) (w 0x15ac30142ed8062 0x24b44ac860386c2 0x10743ae82ed1882 0x304209ac1350062))))))) (q (q (q (q (q (q (w 0xbb621a8ac10876 0x1c043798ab914b1 0xdc422a822b0d1a 0x1db23a5c7b1186e) (w 0x13b4368477986e2 0x18643108d590aba 0xbb472e877b0b66 0x3dc408280c102a2)) (q (w 0xdc470f80310a6a 0x1d746d18159083a 0x231c3d88c370f16 0x1de41168f75026a) (w 0x1ec461b815105da 0x304463874b10fe 0xc429a8f71020a 0x368c0ac841d1c3e))) (q (q (w 0x1e2c1b8875d026a 0x309c112876c8ef3 0x30dc0a882ed0ef2 0x231c3a5887f0f62) (w 0x14d47b881050182 0x56420e8e1f0062 0xdc43ae81351b46 0x370c22d40318f16)) (q (w 0x11dc26c8aa90c8a 0x3062f2873d0a02 0x379a09ac3f30d25 0x31bc33841518bca) (w 0x5c0068dab08ae 0x16cc3fd42ed8026 0x1ec433182ed0e97 0x1db43a58d168edb)))) (q (q (q (w 0x1e2c3d88ef10182 0x5c08340318062 0x7a40a88bc118ce 0x1e2c44288d106e6) (w 0x7a43d88c6106e6 0x1de62db85af0062 0x116c3eec73d0ac1 0x12cc00b800d08b2)) (q (w 0x37f46308779129e 0xdcc0f4878b0f62 0x1cd448340318062 0x1e2e33089d68ef3) (w 0x294205fc5e5017d 0x1bac20d47fb8dd6 0x12cc3b68d168837 0x1ec41c7815118c2))) (q (q (w 0x115c637882b03d2 0x3400980170966 0x7a40a8838f18c2 0x1cd47c0476d8f62) (w 0x124c28b8daa8ffb 0x21ec3d8838f0cba 0x31bc22b84a9152e 0x25f2415c7b1071e)) (q (w 0x126a468c70f0e22 0x321400985e512f6 0xe3c637882b11fb 0x2914259482b8f62) (w 0x20ac47e845a920f 0x1ec41c7890718de 0x23f637a8cf29057 0x23f43fd8aeb0ee9))))) (q (q (q (q (w 0x16cc23f89078d0e 0xa04048491d8f62 0x2c043fa8bfb144a 0xbc4335881b103e) (w 0xfc46ad8883068e 0x221c00c81fd0222 0x210c42f8849122a 0x2474252887f10d6)) (q (w 0x7ac0f185cd0206 0x3184285862703ae 0x20ac25a85b31d56 0x1db401880870f62) (w 0x1da2048c017001a 0x17fa3b2c7650db2 0x17fe2ae85610afa 0x354091802115d1))) (q (q (w 0x218c53d88690fd6 0x1da61d78f5c81ab 0x102c4c782550675 0x1d3c3dd42558e7a) (w 0x22ba3fac77b0efa 0x100454a481f80e2 0x29840258bec9057 0x1ce423c83909087)) (q (w 0x11bc2d6854c8723 0x1bcc3838dd688f3 0xf40108452923b 0x47c0918ae90a82) (w 0xae415d88468043 0xae636f8740807b 0x114e4318a7b0a7e 0x252e22c845b0ab5)))) (q (q (q (w 0xfa4a7cd911059 0xac40c54999874a 0x62e1388233111e 0x3172447c3a7007d) (w 0xcec22589cd85fe 0x24bc0348cf693f3 0x1efc1ba822d04ca 0x7fc10186568f7f)) (q (w 0x27f639c847d125f 0x27fe2fb85f11951 0x2cd424982750e15 0x12ca385c47d0e72) (w 0xb947674a258b4a 0x179c51b87fc9477 0x294633d8f4a8ffb 0x21aa54ac3751109))) (q (q (w 0x16d45124aa3910a 0xd0c1a78aa2944b 0x2a8e008800b002a 0x1de22cec4c30b39) (w 0x27f44a347798bce 0x80c0fe8b729563 0x2c00a88491573 0xdec5924ac58022)) (q (w 0x2ac449686611252 0x19845584add918e 0x2c54a884515cf 0x12ca54ac0150022) (w 0x205a575c5f10bee 0x190a40bc74f0f42 0x80c0fe87190cf6 0x2c962da8d149607)))))) (q (q (q (q (q (w 0x125bece2d1285 0x37617880cd01ba 0x219a5d3c56714ed 0x2c00a865d1d22) (w 0x2f9655881fd0022 0x1cd427784f3062d 0xc5c09484b2862f 0x242439a8aeb0332)) (q (w 0xf641f1819d10be 0x2a8c2108427187a 0x242600880150016 0xdfa18bc3170331) (w 0x98a575c12f1876 0x7f4330892900ea 0x2f9448482b503fe 0x212c5588a9510d6))) (q (q (w 0x231c008800b002a 0x24a40fd89429213 0x23a406286610ace 0x2c045788ecd0e82) (w 0x2ac43948909105e 0x2b14387884b1546 0x231c54a886b05e2 0x2b7400a80110016)) (q (w 0xe3c3d68f609213 0x7747408ab10966 0x25544748b7d0b6e 0x2f9448483a7074a) (w 0x2a8c562870f15ba 0x544258ab10e52 0x23a646380110016 0x157404d84ef0329)))) (q (q (q (w 0x23a43308f50832b 0xf0c38e8da489df 0xdcc4424909925a 0x18266de8608952b) (w 0x155a1f5c3eb1ae9 0x197443d45578692 0x24b41bc89089547 0x1c345f387409213)) (q (w 0x2b760eb8896958b 0x2bb25bec4c90c55 0x8060fe820106f2 0x251a576c1bd1d51) (w 0x80c0ff865d1942 0x2f9e2d88d1297cb 0x2a8a603c51917d1 0x11642b04aa38e72))) (q (q (w 0x2a8e5518be508b6 0x304617883a71b59 0x1aca614c70f19a5 0x30be32b8651055a) (w 0xf5261ec7230a99 0xf561c58271080e 0x97e1b6822b04bd 0x2e22620c7a30299)) (q (w 0x125a62dc49318b6 0xa4c265821d0056 0x3ada24bcb890c76 0x1bdc2af4b898ada) (w 0x1b9c55e4cd78e06 0x1c4c3e383110dca 0x2c045188d428623 0x2af62c88a088f8f))))) (q (q (q (q (w 0x33a666284690b01 0x3092679c5f30251 0x9ea67bc715074e 0x217a68ac9f105fe) (w 0x350e23486151d16 0x38042d08a450ba5 0x32343f64d558a52 0x35544f6856d0e82)) (q (w 0xe5c01a8d4311c6 0x3b7a6a1c71f1d32 0x16e410985d3181e 0x1c44504898b1e9a) (w 0x11a41cb8d430e1a 0x362c4d04d4393c2 0x1854568885f0692 0x2b464f08e990a52))) (q (q (w 0xda44c5821312e5 0x350c56888e306c2 0x2b464f08e99006a 0x350e27684f10ab9) (w 0x35562dd85a90019 0x310e39c84831885 0x37126adc37b1c61 0x18d449d4d5d8e46)) (q (w 0x3b6c17f8dea9aeb 0xc226c2c371045a 0x35726c8c0cf075e 0x16c470c4d5d8a5a) (w 0x368e14880329b3b 0x3aba6d2c06f0169 0x177c0944dbd86e6 0x19c623e86709b8b)))) (q (q (q (w 0x303c2e9857719ad 0x2dcc381854d1d22 0x278438f846915a2 0x16a42a845d38ace) (w 0x12742858b8a8aa3 0x218a5c5c46d1d3e 0x11624edc86913b6 0x2f0a05dc0350176)) (q (w 0xbc41a281b3019e 0x39f427087849bab 0x32c0208a410b2e 0x36b42cd882d0046) (w 0x34fc2118cf71786 0x1d14178834516da 0x1c541f28dd50e5e 0x6ac72545978756))) (q (q (w 0x35463d38d509bab 0x13043a086dd0ebd 0x1c4c32c861308a6 0x1a1475f44538b22) (w 0x34b62b48d2c8cb3 0x326ebc4e50a3d 0x1ffa637cc6f08ee 0x38dc546888317e6)) (q (w 0x18d472b8a570e72 0x1ffe7718f370e32 0x364c79b4a8d8d6e 0x13246544bf38d6e) (w 0x32a26eec57709ca 0x3b40964de78b42 0x38161f48b6e9bd7 0x1582706c2b104f5)))))))) (q (q (q (q (q (q (q (w 0x3aac61585f318de 0x1c0804e138a52 0x3a5c75e8ca89c33 0x32a270fc38f18c6) (w 0x177c722c5070a22 0x256a725c62b0c62 0xa547064e578cc2 0x38361c586d50da6)) (q (w 0x1b2e36582d30d69 0x111272ec5fb0cd9 0x1b8c53e49cd939a 0x232c6c18569146a) (w 0x28d638988ed0b2a 0x37da365c6cb0da9 0xfe47a24df78a1a 0x309c77b4e638e7a))) (q (q (w 0x1b745c94e6585a6 0xc0c0614b93905e 0x303c7008de69d1f 0x379e294871f072e) (w 0x11e638f84791951 0x124a33ec67d1cf1 0x3aa66c9847d1bba 0x3abe2498ddd0ab9)) (q (w 0x191446585c512e9 0x3a9c61545c58c2a 0x143465485c5095e 0x3aa44c08729125a) (w 0x303c7a389890e1a 0x11a41cb8eaf08fe 0x3a9e72689748b8b 0x232c441856d0c8a)))) (q (q (q (w 0x171424e8f6b00da 0x11fc6078f471312 0x171623483971d5e 0x2ec2b6833d1d4d) (w 0x3a44465825b04a6 0x1564654849d1ed6 0x11fc2e285771bba 0x256c7a389891d5e)) (q (w 0x260479b8661181e 0x11a474c83971d52 0x391c4c445c5925a 0x310c2ef84789d4f) (w 0x379c4c38f3717e6 0x11e629485c512fe 0x15922e2c9ff1479 0x145c79b49ff8e7a))) (q (q (w 0x379e28187fe97e7 0x1ce4120867b1dfd 0x256c7a9832b0abe 0x25d4395874119ba) (w 0x25da754c7ff0f5e 0x25d4754872b1e5a 0x23442bc8ddd0c22 0x25f42b384c91952)) (q (w 0x379c74b897f1e8e 0x3abe39e81289d53 0x1b7c3a0835512ea 0x184c4318a7b0a82) (w 0x3aa44658d83036a 0x23444bf88ed0ace 0x3d1c74b85ab12fa 0x161c27b8de71952))))) (q (q (q (q (w 0x65a6f3c4c91bba 0x37747574e978392 0x25d46f384c90b82 0x2624386874106aa) (w 0x379c4be897f0ace 0x1c940944ea99196 0x13242e08ddd1d52 0x37743084ea99bce)) (q (w 0x65428d8f369d5f 0x24340e28aa9152e 0x37742c384f71752 0x15ec4bf85671312) (w 0x15e47548eaf12ea 0x379c2e584c90b82 0x377451e419592fa 0x379c26485c10af2))) (q (q (w 0x32a20cac1951316 0x2fcc2bcc5011436 0x65623c84c9032a 0x28a22e0c7a91cd1) (w 0x139c2718a37946e 0x34961f28d249bbb 0x262a5b4c56d16d1 0x239a6f3c7a119a6)) (q (w 0x2a5a754c7af184e 0x3d5c6544eaf8a5e 0x1b5435281951d7f 0x1ebc7328ea91bee) (w 0x1a963ff867b125a 0x1b540ca85031d7d 0x3afe3ff867b1bee 0x2724718817103e1)))) (q (q (q (w 0x26f432a86110be6 0x1df46f383431e5e 0x146c654852f0ea2 0x23440ca850d0a06) (w 0x1a944bb867b0e32 0x1ffc35e897f0ace 0x5c675f847912fa 0x1d041a189491e5d)) (q (w 0x1ad433082ad12b6 0x12ac75789811293 0x11e44be856711a2 0x1a944bb86bd12fe) (w 0x3afc3d0898b0e4e 0x1ffc33d81710d9e 0x94412d804c9bcf 0x14c44e78e6f1106))) (q (q (w 0x3a7c49689ff0e06 0x3cb2026c7ff0cf6 0x11e44be856711a2 0x1a944bb86bd12fe) (w 0x3afc3d0898b0e4e 0x19844ad804d0ffe 0x13c41c884f31302 0x24b46f38c6f1952)) (q (w 0x1ffc33d81710d9e 0x18d44a48a4c809b 0x1342518b9908ca 0x262c39381710d9e) (w 0x25fc2b38ebf0f42 0x23444be8a8d0d7a 0x1ffc33d871908f2 0x32a2026c6a512ee)))))) (q (q (q (q (q (w 0x29320b8c5f30bf2 0x3a7c236895b0cc2 0x9463ff867b151a 0x3c1c33086351301) (w 0x1194654425b92b6 0x260452683911d5e 0xe3a4a4c7ff151a 0x38b2526c97f1806)) (q (w 0x300e4ba872b137a 0x394c2d98a451951 0x1d4c546897f149a 0x1c6433d825b1b2e) (w 0x293602687ff125a 0x38c444180e103e1 0xd0c79784551392 0x300c17f82550e82))) (q (q (w 0x293439486010ace 0xb6c1738d971292 0x25dc026825104b6 0x234438c867b0d4a) (w 0x24b423c87ff12fa 0x9463d78e64809b 0x95639a81f317c5 0x96e3d287351dad)) (q (w 0x1592352c7a504a9 0xab432b47ff8e0e 0x1acc39c847d0c6a 0x179c41f46af8d5e) (w 0xfb603583ec907f 0x152217bc2f70711 0x1cd46a343898946 0x167e174859e8a93)))) (q (q (q (w 0x152635085f70a91 0x31624a4c1c71901 0x29361be88ed03b6 0x17c0988479020d) (w 0x564007800706fa 0x11e44be4a4d949a 0x3cda5f1c567151b 0x293402f837d16a6)) (q (w 0x6543154a4d95ca 0x1ea435a462b8c5e 0x314a572c6cf0daa 0x12240a44c038e6a) (w 0x8c639e82308293 0x3db2640c06d1a51 0x220a694c06308f6 0x3cda640cc810462))) (q (q (w 0x99c5a984351b0a 0x27c221acc8100c6 0xc040a283990dea 0x83c4418dd104f6) (w 0x8941da822b042a 0x124436a4399925a 0xcec675867f0872 0x220c180873d13e2)) (q (w 0xb941cc826900da 0x10d4115822d1e6e 0x25d47af87db0686 0x336a1ccc8cb06aa) (w 0x3c70c443581ea 0x177c2f28ca88923 0x19ce38686729903 0x247a66dc7551b91))))) (q (q (q (q (w 0x35ac549842707ce 0xac45c143e78382 0x247e3a7879918e2 0x2bc05981d9011d) (w 0x31c615886b28167 0x108a6a3c6351c6d 0xa241fb4d85956a 0x6ec74443f78716)) (q (w 0x199e3338a049bcf 0x1f16085810f0f89 0x150c2a084bf08a1 0x1cec24089ae88a3) (w 0x28143318970897f 0x14ce2998b74935f 0x8cc73682b10681 0x387400b42b18e76))) (q (q (w 0x190431e84cf0d1e 0xe4c3e78c7f0632 0x1c2461687530eb2 0x18d439d82730a62) (w 0x1d6a139c72105f2 0x23da1c9c4ab1c56 0x3a0a3a9c9a70756 0xe4c00b87550d66)) (q (w 0x19fc19280bd0e12 0x190431e84cf052a 0x8cc13d82191d92 0x1c8417c86350e76) (w 0x31c21c9c273002a 0xc643c8863d0cfe 0xd0419e870904f6 0x1c8417c80bd0562)))) (q (q (q (w 0x24ec2768273002a 0x1cec31a83930ca6 0x18f414a8324817b 0x9ea18cc7210432) (w 0x9cc05e83190562 0x2f617c8635002a 0x190401b84bf08ad 0xbe431a82190632)) (q (w 0x3342139c0bd0e42 0x2a8c43342b18e42 0xeec34e868e8633 0x11c4192863d001a) (w 0x18d422b80371ad2 0x1b1424943938e42 0x18ec10d8aa310ce 0x9ec42883930c82))) (q (q (w 0x1944497823304e6 0x1c8417c873b0cae 0x11f431a84bf017a 0x9ce5f28950817b) (w 0x2ec21c9ccd3140d 0x3e401d469d8a5e 0x86c23886428d67 0xf3419244718e42)) (q (w 0x237a321c7210432 0x864683475b86d2 0x1e463908dd114ca 0x23923e7c655119d) (w 0x26946224867834e 0xc62497c2f917f2 0x246249dc0e701f2 0x24aa5bac8b90356))))))) (q (q (q (q (q (q (w 0x196a495cbe101b6 0x121e11b873b090e 0x154c2a685a90921 0x162c2ba45538a56) (w 0x16b468b45758a46 0xbfc509465b8b42 0x2b4c19b82671427 0x1efe3df837500ea)) (q (w 0x2b4e22c84570931 0x1efa5d8c50d0939 0xad435e47bf845a 0x2fe0f580be97c3) (w 0x2a8a0f5c0cf1ac5 0x1c8410d832105fa 0x35944a34aa3863a 0x25441018c2d89de))) (q (q (w 0x330c4a14c4597ca 0x31c62948c450ada 0x31c449f856b1859 0x80e5f289510406) (w 0x1cac3878a431889 0x80e10184031262 0x25465f28c9b12a1 0x28743c08ab91585)) (q (w 0x3a6a101ca1d0406 0xa945e54a1d97ca 0x246a152cd511cd2 0x14c44414a43817a) (w 0x108413f87609587 0x298c5da427f8752 0x298e1f283ab0842 0x2e1617883f11709)))) (q (q (q (w 0x9ca5f2cbe5190d 0x3c8c7764b039606 0x31163d28f3c985b 0x3cfa638c7a91cf5) (w 0x28ec1394c878b5e 0x288e2f48a229477 0x2ea2f0c5e11881 0xffc0a740bb83fa)) (q (w 0x7f638c8b98829f 0x301a3a4c7150e91 0x1cbc1f541d583aa 0x2e662fb8ddc87d7) (w 0x2aaa3c8c3ff0f21 0x1ebc4734aab8e26 0x1d5e39b875691cf 0x383218bc5fd062d))) (q (q (w 0xd8c57645fd87ee 0x2bb62008e9686c7 0x28da2bcc50b0af1 0xebc4954a378bee) (w 0x2b363d78acc9257 0x1c2a176c4b305d9 0x1c543e341ff83fe 0x1f1e6bc892e8e17)) (q (w 0x1b1a01ec26d0079 0x1b45c5426d8e2a 0x4e60d081388d8f 0x37201ec03d0279) (w 0x119424e40dd805a 0x68633f8824827b 0x2482497c5171aa1 0x34625c5c91b0cba))))) (q (q (q (q (w 0x14f469e870b0cea 0x14f61d38a3108be 0x209a385c4c51311 0x19f2603c7b303d2) (w 0x2c8c314467d88ca 0xa8c3344c418c02 0x3d62334c6cf0ca6 0x27d264dc7a70eaa)) (q (w 0x2c6456b4cd18cc2 0x238c4c88d589a0f 0x341e39b8d069a7b 0x358e33f82db1049) (w 0x194a6bccc6b1aa1 0x1ccc37e8bcb0546 0x2f2e00683188547 0xbb26eec143027e))) (q (q (w 0x19c41c88a1b08ca 0x1f744354e0d8d6e 0xc323eec45908b6 0x386617883470e2a) (w 0x394e1b58dd10671 0x292e38a83af1495 0x1b3a732c46d0c81 0x20b433a8a4118e6)) (q (w 0x1c343a28423179a 0xf946c28d2498e7 0x3a470b4d858366 0x84c24586689c2f) (w 0x382431a87390ca2 0x225a334c7211cf2 0x32fa44bc5e916fa 0x177c46e45138a26)))) (q (q (q (w 0x144a46ec1e10b6e 0x20c65f45098a12 0x237428486290bca 0x1552041c1e10b6e) (w 0x2ad467645098b6e 0x6ac1f48e6b0a27 0xf3c4d5898106b6 0x246c284839b0792)) (q (w 0x27dc7b285cd0bd2 0x22ec2db87430e9e 0x32fa041cef90106 0x16dc1c78083070a) (w 0x12bc07681fa8107 0x1eb44a38c2d1642 0x26020fdc625028e 0x1c3c38889d717ce))) (q (q (w 0x15ac1cb89d68a13 0x32fa2aac36719a6 0x774314850103f6 0x14242db855511b2) (w 0x1ec44d587a313ee 0x177c65f41fb8106 0x29ca0fdc1fb0bca 0x155446c8c2d08ca)) (q (w 0x27dc28485b70c36 0x1ec44d587ad0f46 0x2c9230dc1fb0106 0x16dc2aa88d903ba) (w 0x26ac3d189f70a12 0x186c0fd80830f62 0x11640a380c28107 0x9ea0fdcc6f08fe)))))) (q (q (q (q (q (w 0x3ca458b850999be 0x1c1417f85088aab 0x186e1ad892a8a13 0x155619d82ff0aa9) (w 0x15740588e0f089d 0x17ec30886ff0e0e 0xbc41a28bc28c4b 0x2c5e0358dea91bb)) (q (w 0x31ba5a1cb431be1 0x16942c24b7d964a 0x16841634ced8286 0x2b041304deb8a56) (w 0x35161bb82131a8a 0x1552704c5fb1b69 0xd4c66945558de6 0x8541344e0f933e))) (q (q (w 0x1f5613b87d49cdb 0x1e62439c06b10e5 0x282273dc7550bea 0x1c3c31a8d651c1e) (w 0x27ac64689df0ace 0x25c433089f51c1a 0x14342494e0f935e 0x2be44c44e8988ca)) (q (w 0x277c2b38e0f017a 0x28244f58727191a 0x27d431a8d651c1a 0x26be4b889af0cc2) (w 0x18d471c8469092d 0xdec4d74af98e3e 0x4c45d788729c1f 0x3aea439ce0f01ee)))) (q (q (q (w 0x1c8c07b84350056 0x383e3878e72886b 0x164c27b845f0c11 0x27ac24d84990ace) (w 0xdec1938c8f156e 0x3bc48180c500ea 0x216423f855d0b9a 0x21cc4ef80f301c6)) (q (w 0x2d3a193cd5b0426 0x1c0c2b0460985f2 0x21062ea884090e7 0x330a193c327135d) (w 0x8b476c4b4f8a62 0x232c40f81329ab7 0x25fa40fc19d0352 0x2f241524e398bce))) (q (q (w 0x1a6c64d879b1c8a 0x1712152c7a7125a 0x119423f8b4f08b6 0x393c4ad8a731ae6) (w 0xa944c08bf30cc2 0x7945b242a5925a 0x1c4c2cc8a628b8b 0x2d962cc8d3e94e7)) (q (w 0x2fce236806d0939 0x36ca722c4cb0c7d 0x3a5e0068f7b00da 0xfa40d785d71745) (w 0x11fc0388bde9d37 0x36ca74fc55d17bf 0x31bc4418db38a1a 0x4a429883ed08fe))))) (q (q (q (q (w 0x3abe496855f0aba 0x37e63818df90b01 0x29ac45088351acd 0x1a2c31f43df87be) (w 0x2044084d67841e 0x142637985089023 0x25f42b5804d0e15 0x262c08d87db08f2)) (q (w 0x3834665470b9d66 0x3844414ccb92fe 0x3a240b885fe9d77 0x332c300847d1d5e) (w 0x18d470e870b1196 0x5c61218ee30e76 0x232c0b887bf12b5 0x1e4a0b8c92d0e16))) (q (q (w 0x289c0b8470b88fa 0x1e7a0b8ceb31dc6 0x38ea327c5650c9e 0x1ca43c9c8cb1e5e) (w 0xa9438781711302 0x232c79784748f3f 0x273c6348a808f7f 0x26044968e5706ea)) (q (w 0x1cf42af864502e2 0x332e0268988939f 0x1e7c4c589cf0f7d 0x1c3c3df479f8e1e) (w 0x56c540821c8f7f 0x273e74884651c9e 0x179c640898b0f7e 0x262a3cfc1710f3e)))) (q (q (q (w 0x117c74d8ceb031e 0x31453e8ae90dc6 0x1d041a186551c62 0x24b4585886314f6) (w 0x1c3c0b889810e52 0x26242c881af17c6 0x63e3cf897f009a 0x1cf40c785cd1d5d)) (q (w 0x5c44c087291e66 0x1e7c4bf8be30e1e 0x3cd20c7c1711e6e 0x3b4235465582e2) (w 0xcec0c88eae88d7 0x1044284873d1392 0x261c330895b15f6 0x2604194892d0caa))) (q (q (w 0x1e4c0c7890d02e2 0x5c44c087290e1e 0x17ec615418f951a 0xe640f741918e6e) (w 0x36646778ba28733 0x16444c587450bae 0x26241b882e50362 0x198479b804d12b6)) (q (w 0x2f8c0b889810e52 0x25dc23c88d112fa 0x10460d681b1831e 0x100c32aca710c21) (w 0xd0c40f81b08f27 0x5c44c087290e82 0x104423c88d117c6 0x136c1128ae48363))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c6c0851b1b12 0xa1426086b705d2 0x1d8c5948f370e82 0x148c33a8a7b1462) (w 0x29f451a88630dc6 0x1ca44bc89830c1a 0x23445f181711302 0x7944658bd1033a)) (q (w 0x77c47685931996 0x25dc23c897d0362 0x146c7634285831e 0x3cdc17487a918a6) (w 0x63c4bb8171125a 0x262c2e688af0e7a 0x35c414244118bae 0x260439488af0822))) (q (q (w 0x11e44688be302e2 0x142410789f0850b 0x1d4172814f04d2 0xd0c330839912b6) (w 0x1ca44968f370e82 0x2f8c30081711302 0x11e4468873d02fe 0x27c0d8818f12ee)) (q (w 0x146c652409f850a 0x155441541b185d2 0xcea142c4010e7a 0x39b21ccc14f0a12) (w 0xd0c142441180da 0x24b479a8987098a 0x1344c4866112b6 0x24340b8898117c6)))) (q (q (q (w 0x136e0c78977013e 0x31c473d8df71951 0xb944c587370f52 0x19844ad84db1e6e) (w 0x260404f890d0802 0x27e0c7897702e2 0x358c1cccdd10731 0x63c4bb87b306e2)) (q (w 0x5c44c0866112b6 0x27c4bf873d125a 0x25d204fc1711e6e 0x13475341719c52) (w 0x27c4ba895b19ba 0x207a0c7c97f17c6 0xfc42eb8ba3035a 0x1d44bb8a55121a))) (q (q (w 0x1cac1a183d3069e 0x63c5f1809f12ea 0x11e44be85910e8a 0x334c026898912fe) (w 0x2f8c02689890e1a 0x1ea466744db92fe 0x111413b82408a47 0xb943d4852316a6)) (q (w 0x262c4968f371382 0x25dc526834309b6 0x25fc5f18e47069e 0x63c04f89751312) (w 0x1264236888289b7 0x293426d847d166a 0x2624723834f12ee 0x27c4ba804d00ea))))) (q (q (q (q (w 0x63e0c7897f17c6 0x25d20b8c8d102e1 0x2a345f1809f1c42 0x25fc04f818f07a6) (w 0xa5e14b8c98831f 0x63c3d385e70c55 0x180471c82a487a7 0x272c5b242a5831e)) (q (w 0x11e44be88d11996 0x262c04f89bd12ea 0x23b40ce8977054a 0x18a226dc18f03ba) (w 0x290450b85cd0a2e 0x34fc2118587105a 0xf944de818f0e56 0xa944c5809f12ea))) (q (q (w 0x1b3a291c9cb0e1a 0xbc6ca829710ba 0xb9c1668b2b025a 0x22bc28e8d7d00de) (w 0x148c0d181b7121a 0xbe47682a5031e 0xa5e0c787ad1c3d 0x11fc0968b171d75)) (q (w 0xbc0c78d7300ea 0x25dc26d82971312 0x19847068980805f 0xbe017895b031e) (w 0x5c214bc56b1519 0xa5c23c809f137a 0xbe01788cb12ee 0x25f40b8c56b1c8d)))) (q (q (q (w 0xd54026898908f2 0x1b2a026c09f12ea 0x27e26984cd0ce2 0x392c6318c81032a) (w 0x2c741e987b30c56 0x63c300802f083a 0x63a017c04d1196 0x1360178f370af2)) (q (w 0x2c420cac4ab19b5 0x24b47718f3717e6 0xbc0c7898b0bce 0x2b0c26c404d809a) (w 0x295c2bc8c2f17e6 0x63c77186350e72 0x3cdc0268781005e 0xbc79b847d005e))) (q (q (w 0x1362598c6e805f 0x34648080d111bd 0x2e8a0c7c7ad165d 0x1d145bd42979d5a) (w 0x94612886bc854b 0x36c166c3af1d99 0x1e6c1fe8c5c87a7 0x17ac1fec6a11322)) (q (w 0x136e532802e88f3 0x1c342b585991a15 0x145c6bc451d86aa 0xe9420f830c8a47) (w 0xba20fc0db05e2 0x136400945558786 0x18d415845799b8a 0x17ae0628e988563)))))) (q (q (q (q (q (w 0x18ae39987550f31 0x1f1a3cfc7ad166d 0x1efe37886f906de 0x8c08a811701bd) (w 0x1cac71d40df9b5a 0x29ac3498d80822f 0x1a4e50b878509c2 0x1f8e3958aad0fc5)) (q (w 0x65240fc0bd005d 0x16442a048838be2 0x3ee07d8a46915f 0x3b12465c0d71d0d) (w 0x10bc1fd84050cfe 0x292c5fb81ea880b 0x10be154824083d7 0x36aa468c5d71a11))) (q (q (w 0xe3c2d78eab070a 0x1aec26c45af8f62 0x11a46f58e011b56 0x277429485af0e3e) (w 0x16be2b6856b13d2 0x33e235dc5e319d9 0x3a409f8c2b0df6 0x1bac6db8d5491db)) (q (w 0x23b418c80fb111a 0x36aa07dc5291552 0xc6e1c781510636 0x36aa2d7c5af15e9) (w 0x2d1457048ed89a6 0x36aa486c7550be2 0x207450c492d8be2 0x30ec616495b8cd6)))) (q (q (q (w 0x29747914975991a 0x27cc4ba8f4f00c2 0x25d24bbc1cf191a 0x21f448081db01e2) (w 0x25dc49083f10bae 0xd243958e3313ba 0x3a624baca0511be 0x1cd42b0847f1e9e)) (q (w 0x13046e949778a52 0x25e63958e328983 0x25dc4ee497d8692 0x237c4ba8a0712fa) (w 0x2e9a4baca050b5e 0x25fe1a489778e56 0x3d3424a84e51b55 0x18423f855d08d2))) (q (q (w 0x27747558e991e9e 0x24b24c0c8df12fe 0x3aac2948c2b1a3e 0x17c409449838e6a) (w 0x26044ba49878e6a 0x16645ae49758b5e 0xf4e38883d3075e 0x30b24c0c0e10631)) (q (w 0x30b24c4c13306fa 0x7a423e898900ea 0x1194249498993d2 0x32745228dab0a16) (w 0x25d44f488df1312 0x37f418c45af8b5e 0x7a44bacded1282 0x237a4c4c02f06f2))))) (q (q (q (q (w 0x2ebc4c5c9dd1c7e 0xf0c3d8831a937b 0xc646d8898a8637 0x16bc4c4802f137a) (w 0x2f9c71d89dc9317 0x281438683550e56 0x281a4dec8df0636 0x302c1f885211986)) (q (w 0x15ac06885990a3a 0x67c088870d06aa 0x3482068c8df1202 0x9cc616819f9ede) (w 0x15e24e0c00f005e 0x14a44e08e010e72 0x26f406889dd0e46 0xc6c55d8a051242))) (q (q (w 0x16bc4c58989005e 0xc6e23d849281a3 0x3314075854b0632 0x292431085a11b56) (w 0x14a416387231c02 0x30e44ee447b805e 0xd5439580d108f6 0x3462d7898911be)) (q (w 0x316a23dcf391a41 0x73c4ba454b8c6a 0x3aac502457986f2 0x15dc2fc8e471b56) (w 0x2ebc1cb83191552 0x27a46d8856d06aa 0x1886017857911be 0x18844c4ca1113b9)))) (q (q (q (w 0x237c2b683550e56 0x27a42d7802f0af2 0xde44ba457981a2 0x28144c18a068c43) (w 0x1f8c72389dd07e2 0x4442b683551ce2 0x9542bb88ec8fc7 0x297c3a7825b1a76)) (q (w 0x956139841d1abe 0x175c36c87870dad 0xd543958b6907e2 0x3a644c446d78222) (w 0x15b4395811f018a 0x237c1aa81a90222 0x27a42bc89210c42 0x1f8c2d7802f01a2))) (q (q (w 0x15e4490862111be 0x16bc01780d113d2 0x9cc0398d208c43 0x67a3c3c5af005e) (w 0x7bc1e0872115be 0x11ec1bb82730236 0x18842bc80d104e6 0x67e3c385af005e)) (q (w 0x1f8c4ee85eb023d 0xd4c088856d1ce2 0xc4a23dc19d12de 0x31456a870f0ace) (w 0x159c2c982968627 0x175c1898e9913ba 0xc4e3958a0707e2 0x1cac74c8e5913b9))))))) (q (q (q (q (q (q (w 0x36fa2f5c96f06a6 0xc6423f855d0bee 0xbc09280f301c6 0x67418985eb03ca) (w 0x76c480896f06a6 0x67c4f4847b11be 0x3442bc89210c42 0x2f461640d18b5e)) (q (w 0x216c6648d44833f 0xbc139819f0627 0x9520cfc0d1133a 0x309c1c982558e32) (w 0x15b41398ca30466 0x22bc36f89388467 0x22f40df87e514f6 0x35c495890103be))) (q (q (w 0x15b46f4896f0e22 0x277423e8af883bf 0x30b41198a0503be 0x27a4068899d11be) (w 0x67c6f48711060a 0x175c3c98a0683bf 0x1b7c53b42338b9a 0x15e62b38bbd08f7)) (q (w 0x22ac6c583010631 0x16be2948c8d13ce 0x8cc2d7857913b9 0x77c0ed83731202) (w 0x27a4068899d1bd2 0xe244a941df833e 0x1a34574825508be 0x382c4318a0514f6)))) (q (q (q (w 0x18441ca85cd1812 0x159c03a81e5033a 0x24044f4859301b6 0x8ce139873d03b6) (w 0x26141ec88d1140d 0x5fc119870714e2 0x36c2b38711033a 0x76c48089e90b26)) (q (w 0x279c6c583188467 0x8cc4ee852917ba 0x27ca119c37100ea 0x9cc0048a89196a) (w 0x27ca004c56d06e2 0xdc449c87291ab6 0x237c0048f6f0ada 0x26740cf81df0466))) (q (q (w 0x25ba004c9e901a2 0x48c5fd822d0492 0x17343f587d71072 0x16444578a7d10aa) (w 0x11f422089dd01ae 0x1b8436f872913e6 0x3444ce8a051272 0x6a42b683610e22)) (q (w 0xf2412a41df93d2 0x15b41b087110726 0x9262eb85788467 0xd8412443899ac2) (w 0x9cc61382548493 0x954156873e84ab 0x38441398c3712de 0x281c4ce84030e7a))))) (q (q (q (q (w 0x8cc48083890492 0x1d741b080d1083a 0x31144968b9e8467 0x8cc4ee8eab0726) (w 0x26741b0856d03be 0x1c4400489e901a2 0x2cd429888aa83bf 0x272463383190602)) (q (w 0x9261b982339bfa 0x3444ce81df11be 0x8ca004c19f0012 0x1cec616419f839e) (w 0x193a0efc4010676 0x34c43da84fb0bf6 0x2814465839b088e 0x1bec20083370ada))) (q (q (w 0x27a40ef87070e02 0x954687839284ab 0x95638789e90ada 0xbc12a82371ecd) (w 0xcdc46f81df05f2 0x67c4b7875b0802 0x8ec3da833483bf 0x1cf464681911c26)) (q (w 0x2774200833704e6 0x343c502419183be 0x29e401782ef03d6 0x31fc61641df967e) (w 0x281c3938939005e 0x74c45e805503be 0x25bc3ad8191198e 0x237c2b68401083a)))) (q (q (q (w 0x216a02ac9e9033e 0x1aac139802f14ca 0x27cc394814f133a 0x24842008337045a) (w 0x237c4f48055133a 0x1564ce8921033e 0x24e44ee86df1765 0x29ec33089f3191a)) (q (w 0x33c45e81bf0fca 0x15b420e8cc703a6 0x119424b8bd28323 0x36ac6bf85910de2) (w 0x18d44ee8a050aca 0x343c2fd83171b9e 0x1b74503847d191a 0x198449c8cd313e6))) (q (q (w 0x15b4017871112de 0x644200873d11be 0xdc44b7837311be 0x1541a1836b005e) (w 0x26744f480091242 0x38046d5400981a2 0x14a426c8deb0e3e 0x2f141c940558e7a)) (q (w 0x28143868f6708fa 0x1544ee856b0062 0x11946b34055933a 0x37140a78c6f1a2a) (w 0xdc4139873d118a 0xdc4363414f92de 0x25bc0a780310323 0x92202ac99d00aa)))))) (q (q (q (q (q (w 0x9cc189414f83d2 0x1545df8361005e 0x2674004814f11be 0xb94208405581a2) (w 0x53e1a18bbf01a3 0x341a068c37101a1 0x1f5468a419f8bce 0x374439e8d6f066e)) (q (w 0xf5c1c6833a83bf 0x8ee4e6833a83d7 0x9263d9843b1049 0x1b4a12ac47d1b85) (w 0xc4e28b80c10d6a 0x17941c28f870b91 0x217425184ab066b 0x15ac4f043858d6a))) (q (q (w 0xe14368438991c6 0x37441ff8429052a 0x1cf428b87b30062 0xe4e21d89f8870b) (w 0xe4c3d982490895 0x369c39e87b3070a 0x312c380833a8493 0x2d1a1c2c73d0806)) (q (w 0x7ac10d89370052 0xc411d8249052a 0xe140058da70e7a 0x7ae3d9851704aa) (w 0xfe41ff8c5d0625 0x2c3d9838503d6 0x277a0f5c51704aa 0x3211dc8e10ad6)))) (q (q (q (w 0x319463186310b6a 0x2b12124c7b303c6 0x20946c182958cea 0x1ecc01889af10da) (w 0x21b42b58f208627 0x37dc00685a10626 0x3440a787b30b0e 0x53e28b82550492)) (q (w 0x390c2ef8df70019 0x1ecc1b58373029e 0x11dc19a414f83d6 0x398a0f5c4a30956) (w 0x2c0a78c5d09f6 0x7ac12a80d1000e 0x1ecc39e85170492 0xb7c32c40d18062))) (q (q (w 0x18bc2bb8630829f 0x34606880548493 0xcda12ac66110f5 0x9dc35a4313808a) (w 0x358c6e8819f088a 0x325c060864d1d66 0xdc41728a3b161e 0xcd639e87b30062)) (q (w 0x4c00b84570925 0x1cf40608dc518de 0xe145738928870b 0x12ca19ac517066a) (w 0x371463743939b8a 0x4a208c73d1892 0x10a639e8dc5148a 0xcd6068833500a9))))) (q (q (q (q (w 0x28ea21dc6611251 0x251c21d844186e2 0x53c0ef443b93fa 0xc41b88b0f03bf) (w 0x369c0ef444b8f66 0x3a420efc7b30062 0xdac3d9814f043a 0xcd421d844b03be)) (q (w 0xc22068c05501a2 0x77e1d686730506 0x1aac37086dd16b5 0x20ec33c428386c2) (w 0x290a184c4bb09fe 0xcd6017890b0cc2 0x8f221dc32711c1 0x1e44695444b966a))) (q (q (w 0xbc1b5873d110a 0x112e22587dc86d7 0x3aa224bc3c311cd 0x159c46a44bb87fe) (w 0x12ec02a44fb8ada 0x11062208ef08977 0xa425444bb8976 0x16be393893889ff)) (q (w 0x27522f5c8e700a9 0x1c141a046218ad6 0x19ec5d58eff0dee 0x1ebc1b583050e32) (w 0x17ac61383c70976 0xa140f743c780aa 0x30dc1128f531b12 0xf2461383c706e2)))) (q (q (q (w 0x1543d780d10bd6 0xe743bf42858882 0xf262998016878f 0x18d423e846d18b5) (w 0x281430f89dc8883 0x120c51b44bb91be 0xea440545338d4e 0x19362f48e8c8bd7)) (q (w 0xe6c1e18d990875 0x16d42d2800c8787 0x19ce5ab8bb48cb3 0x3d0a346c5171685) (w 0x3b0431846c7834e 0x3e4678473f8492 0x17442f475b91ee 0x16422d405d80ce))) (q (q (w 0x182a02cc12d08d6 0x10406e446b87ca 0x2ed444a88210b06 0x1cbc1f28605007e) (w 0x3761d383450e2e 0x916178834b0489 0x2e0443a826b0cf1 0x15cc26184e11046)) (q (w 0x34bc6ef8e7d0f0a 0x91444a88a1176a 0xca4043872f0e8a 0x2e8a122c715074e) (w 0x1cbc2eb83f1034a 0x1386295855084d7 0x32f2122c3e50489 0x1d74122455195fe)))))))) (q (q (q (q (q (q (w 0x15ce0dd8bf4848b 0x182e32c8e7708b1 0x126232cced51b85 0x396a3bfc48115fe) (w 0x35b44b84787801a 0x4c5e547d592be 0x207469247e3802e 0x1a9c2fb8b829047)) (q (w 0x20e600987868d4f 0x1f8a3c4c7890c19 0x2f0a41dc5ab0b7e 0x16e43f1439d873a) (w 0x75c44b45a78b4e 0x21d66e787e283af 0x115a181c3030791 0x153467f85850172))) (q (q (w 0x1d1441185828793 0x142e28587e28b07 0x3042235c3a708d5 0x2d5c70c482387c6) (w 0x33c1d787150ec2 0xeb46278760910b 0x350c3bc48c58e2a 0x139c62648d1907e)) (q (w 0x6546e487950946 0x24b61a68d8491db 0x271242ec2a710b9 0x254e3a28bcd07ca) (w 0x2f0a4c1c1b31aed 0x3a424c4c2f107ca 0x262e28684651efe 0x11a474c8e8b1371)))) (q (q (q (w 0x294723856712ca 0x26f639a8194935f 0x259c4e0c56719a5 0x3caa4e2c0a50bbe) (w 0xba4e4c52f0be6 0x179c6e443c18782 0x272e37886ed1a3e 0x161c2c98a0d0ef5)) (q (w 0x27c63718a6e939b 0x17dc51484ed1705 0x17c423744ed8e6a 0x13b479d891f0a9a) (w 0x1e9438d87350a52 0x13246cf446f9252 0x14a46bd854d1372 0x15b4464871f08c6))) (q (q (w 0x2942f88d171c8e 0x25cc4b881590c02 0x27e62948a3c923f 0x347c4b9846f123e) (w 0x391a237c9730a52 0x96a48fc567014a 0x354c53684d31d2a 0x1d3c3d286011252)) (q (w 0x28344bb802e941b 0x11bc4b2891f12e2 0x11be0ac8973014a 0x25942b3872b1de5) (w 0xe5c4b2491f9c46 0x2943a0856712ef 0xff63d483fc941b 0x28664b8870d1dc9))))) (q (q (q (q (w 0x28642b389f912c9 0x2866475891f0e56 0x159c4b280f1158d 0x1cac05287411453) (w 0x345c48f89710e1a 0x28d472f88c8946b 0x29450c85f70be2 0x247c4b8870d0e56)) (q (w 0x17ec3e0491f91d6 0x247a204c1c90812 0x2732237c97308de 0x345c75589650d0e) (w 0x31145cf87a50be2 0x2c344c38c6e8f83 0x362c44688451892 0x23ac4b2891f8a52))) (q (q (w 0x1f044b885950b22 0x1f064ae89290b0e 0x30b248fc929123d 0x1c0c298845b090e) (w 0x31bc2fb856507fa 0xff639b89291a2e 0x2b2411b8ddb12d1 0x1c3420180a50e0e)) (q (w 0x2fea243cd8b0ace 0x21543eb84651a32 0x1d0437086df115e 0x35c2b3870d014a) (w 0x1d542f88b44939b 0x2b1433a89cd07fa 0xc044c288c901ae 0x2cfc0178487108a)))) (q (q (q (w 0x247c4b28567014a 0x35c15c8c0a87fb 0xae60d485670e1a 0x218c25084f912dd) (w 0x29ec2ea85d10eae 0x1ca44578a7d12d2 0x42c3a087cd0dbe 0x35c15c81a9021e)) (q (w 0x24a44b580a512c2 0x3762085c5670e1a 0xae620e88c9150a 0x19b418b89cd1bb9) (w 0x19d40e485fb15da 0x35c0858ac51216 0x1c00d836b0572 0x247c4b2856707fa))) (q (q (w 0x100c39b8929014a 0x25ba00dc7c112ba 0x1ca436089690eae 0x35456287410c26) (w 0x24a4052810b01ae 0x3560d485670e1a 0x76c4c28dfd18a1 0x10744648a850572)) (q (w 0x3541b5410b92ba 0x16a468f8d1681ab 0x3544b285290b76 0x6c312890b0216) (w 0x345a00dc7c112ba 0x31145cf85f11df2 0x6c4b887a50e9e 0x15e4017401b92ba)))))) (q (q (q (q (q (w 0x16e426989651aa6 0x343c48587a5014a 0x15e4755896481ab 0x345c06a8a6d005e) (w 0x343c2e685f11216 0x3560528c45173e 0x261413a89b91239 0x42e294873712da)) (q (w 0xa0c13acd6f005d 0x42e201810b1192 0xbc3a080bd0db5 0x42c4b285671256) (w 0x3544b8870d014a 0x2cfc01740bd91d6 0x23ac06a89710506 0x17c42fb8d1681ab))) (q (q (w 0x2f406a88c90f26 0x25cc237895d0036 0x179c6da8c2c8037 0x6c4b386b712e6) (w 0x11e433f8ae4817b 0x179c601827105be 0x25bc28b89290a46 0x259c4b987ab017a)) (q (w 0x10b4017401b8036 0x18c404f8d16817b 0x1ecc28b87810492 0x196c163409f8036) (w 0x9444b840d58a52 0x24a406a89650a3a 0x145c56e890b07e2 0x3444ae801b0f66)))) (q (q (q (w 0x7a4464819d0d6e 0x27e04f81e311d6 0x370c24d897b00ed 0x2fc2f2847703d2) (w 0x1ecc28b809f18c6 0x6c2b68c28813f 0x2b344b840bf814a 0x159c14b85870b22)) (q (w 0x257460783f112ca 0x21146238c490dd6 0x370c24d81ad00c2 0x1c9c0528537115a) (w 0x140c00d809f12ce 0x17e448584eb0b9a 0x14a41ca40d58ac6 0x257405f873d12ca))) (q (q (w 0x242c06a88c90dae 0x6c04f89670bf2 0x11dc69a40bf8ac6 0x25942c3839681ab) (w 0x335c7758bac8217 0x226c518871f08d2 0x974308895d145e 0x42c4bb8f3b12e2)) (q (w 0x5fc05f87810a52 0x259400d809f12ce 0x9c638789c08217 0x27c4b380a50216) (w 0x2a84017410b8036 0xbc52984d48573 0x9c21fec1cf083a 0x27c4b3842d814a))))) (q (q (q (q (w 0x294262446f8036 0x2aa41e444798036 0x64c68b87510be6 0x3cec38d85291d56) (w 0x64e4b2892912e2 0x1c3400d87271419 0x2fc085890b0326 0xf26237809f12ce)) (q (w 0x26e41668dbd12b9 0x22543eb8e99018a 0xff40e7801b0ece 0x64c23c856d1192) (w 0x259c05f810b1216 0xb362378965013e 0x23ac51485a91a2d 0x15b446483c9059a))) (q (q (w 0x11bc4b2819308f2 0x259c05f810b1216 0x29d43b4409f813e 0x11dc72840bf95ee) (w 0x1abc2788db48217 0x27c61681939d06 0x196204fc01b0f02 0x1ce461642cd9436)) (q (w 0x23221e4c6b71c2a 0x25c4723856d135e 0x29432d8f3b12ce 0x303c1e4896e87fb) (w 0xe5c1fe83c988ee 0x1f540db8d3e87fb 0x2942c3860b11d6 0x11e63ae895f1252)))) (q (q (w 0x29447587d516c9 0xf7a243c75d12be 0x1b0c0c6827f0126 0x15d441a87f71462) (w 0x4dc450889b096a 0x242c0bb8e7d1a2e 0x2fa457585cd138a 0x121c0ee80e10c52)) (w 0xca44b580a512c2 0x29144af83e50e1e 0x27f8e8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,3456776130016821883179682374889717299893288964),(4,131956429299824),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,106114147401768),(16,31060032055518113687527301553520585352446738636820),(19,2576175535806559587752570792615984),(22,548888),(23,1474612),(24,139103321989303),(25,108313439338637),(30,18611342099260499994968268333807779889),(31,4685909879624235917343),(33,15099961385),(35,13960249479),(38,119860593524935),(39,27381252195),(40,65968618583418611683686311699910221849),(41,693273021504043192437245681669),(42,16107708528),(43,19948751844240868136501252),(44,522459663977790121340132540561),(46,1143994579432841342),(63,59243416400319521383055493),(65,1139537164662710374),(67,1491011),(72,76776124611460026378846401),(77,67102983767833649421090950),(78,113260906135695),(79,12953387048),(82,11274756136),(85,96718751334932021088870425),(86,66800826099900788803485832),(88,9408965508355497320607),(89,4219246330294658315468693994274948),(91,25388475337674377253666820),(93,896314743211597958),(94,846777896021688341),(95,309520675420667692544063414297),(96,123708951158946),(100,693273021504043187489376247827),(104,123708011634800),(106,1695903),(110,21104029974474171992605097036339150869),(111,88305756529438436896101956550799275827601630277337109),(125,1080985970655092893),(127,77077913200372033191690400),(130,954862087519273109),(132,130857387475110),(133,113812608065671),(139,522464289777704985),(140,876598),(148,16510599387),(154,115457101795695841719476255),(156,386578382959305066761281567924922548912145),(158,13960323208),(160,53330005368857),(164,15503868039),(166,1153060607929073883),(167,1153054009516892333),(168,140752589545632),(170,1153060609606951132),(173,9372031483412244439205),(174,140203236073607),(181,76171181955672715442585733),(182,69824894476341),(184,562996686424039449),(187,99516138332307),(194,6678478045741919027240),(197,127005942538415),(199,1139543212849635536),(200,76171182086293049904013445),(201,17047617767),(202,77380661402831324217852123),(207,77380661380305076589265058),(208,1153054010858930349),(216,8892199926227688104071),(220,5756068777312087449624),(223,693275741697817789794676277265),(230,87421443276945),(234,123709823377553),(235,1153045213423870111),(239,940927521831035310835316924436),(245,9445868008100419199132),(249,1148557006153965730),(250,1148557009375518910),(251,64876890841141),(252,828762948898234525),(253,519996479059265932686594834564),(254,16980394189),(255,127007687573671),(256,959372835650035865),(257,140200686117036),(259,762606125114837128110189740037),(260,1315075283132653572),(270,810742502202318980),(273,262474118076930293647676858374),(280,101167352037523),(281,1080965077920907417),(282,628947897750357090497287733383),(284,819750800968704134),(285,1135023664531472473),(286,1035923583082487942),(287,1035927981128999046),(288,1035927981531652230),(290,314474553042879622396837797929),(291,9372026980360896495785),(292,1153045214363517088),(295,56498437090246746967971531993240739860),(296,1139543211976958114),(298,1035908187637710889),(299,69521425837986203972141215),(301,9408979025751449280674),(302,9371954918371362455710),(303,55315034761450421757214855),(309,314473645795067565861780054045),(310,2576175541549805776640902447751193),(311,311992928758686608703401328670),(312,69825498619960),(313,1966243),(314,106115624263732),(315,1135011022027219100),(316,631418941572030871145016451229),(317,102266259734690),(319,1379410629325391310963190702083045934937429632565226242065),(321,563003283292266521),(322,139101174423664),(325,108864000680102),(330,71633466912564755923664916),(331,2576158202832953021506340379885600),(335,115457101795695838296924199),(336,314474553264204533479919493149),(337,77078282337941328869294242),(338,314474552489270128005286756381),(343,8302021209459294101648),(344,132506654777517),(345,131957436235919),(348,833201118925619224),(351,419247151191322671839676169852613948489734),(352,8194885795656482901274490455908384),(354,279803768724218858952743911441),(355,14765695186),(358,127008694124677),(360,5192923314532166053416879282987032),(362,596749970605233053198351302801),(366,14647012062339038109700),(373,9335178533710127866013),(374,1013429776751886448),(379,124826092160020613624684570),(385,74357940935334443680751763),(387,1008926177124515936),(388,4132561609405778722832),(392,309512818362206001125912772628),(393,855785096552194183),(394,105565330546713),(395,1148531717184946335),(396,131951194325124),(397,114363102429319),(398,846777897163456660),(403,138550613057660),(405,14899536007),(406,2393485283571957786742675004956694),(408,93696436745360301518741529),(410,824251101389160478),(411,104465954168998),(415,828761848849604741),(427,9408979020802975768738),(433,84628054292737532555853841),(437,12953509940),(450,8301971694054259572868),(452,1144030863786229849),(455,140754468741339),(456,16175128783),(457,1108009217217364131),(458,16510501071),(459,1802453),(460,609139344230310852058326311074),(462,2352920464969228040671787516952596),(465,314471832996512338944708681748),(472,1153060609002537147),(474,869298643609600157),(475,100065759141941),(478,1139514621251829917),(480,106115556941876),(481,262729393945795522524581234257493139644440),(483,93090424349585392206782489),(484,117111881269288),(489,4612235504314862706717),(490,9408974489714014150812),(493,693275741587137331949958537238),(496,1139543211977179300),(499,29231426687488808817556849196952186265974580961305),(501,1720444884026351671),(502,950348592085876873),(506,828761849185149061),(507,105016045478050),(509,869299742987010207),(510,117109263097896),(514,5192925804921051605065203113541791),(516,1148524018523152531),(517,860288145685758111),(519,77075699505508196780597405),(520,1013422078626644115),(523,633902378211998707190869541023),(524,8302034746649542385821),(525,16443490502),(527,19275530104648536072677763754773184541),(532,123708749832327),(534,756674562896863272),(535,1035932929870848134),(538,7859141737247776252037),(541,138550612819992),(542,77078355922229802355146912),(544,1135041262623973509),(549,52594472011435342715453494),(551,1148518522240155807),(552,6896306493930186499686380270043140),(553,7708157486396859747357849876365344),(554,828762948696875143),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(560,161083554308100),(565,314474553079606472410241867796),(567,1085473624343355432),(568,1062973770632175749),(569,75566055071188231870718099),(570,572020930055176217),(572,20554831287735998704983533591122618601026160492561),(573,48384082116661),(578,120960574726297),(584,810733705035423879),(587,1139543209829376162),(592,15053020595190753755202),(594,923326993851793540),(596,932334193106534532),(598,53803323994514284572033052),(599,986377388634980484),(600,8302030241949530955840),(601,119860593524899),(604,9335047910074916995096),(605,623994323171112632275012427829),(607,127008761110663),(608,504463086280081412),(610,69827377692728),(611,134155586904269),(619,130302598054029),(620,135255031431375),(621,869298643609600052),(623,4949373464363045048728027246149656),(624,1098998719897116820),(628,869295893823824020),(630,1153061709319651535),(631,10939588632),(634,8781650092015765151889),(637,116558433886297),(639,7637681711578803675270),(644,8892154900677781692578),(645,1080987620258488526),(649,1445725307562344510),(650,9445872508950931800237),(657,9408924972110761697442),(659,1787978535727161362),(665,140754603008207),(667,114362498097297),(670,1032479774832127383070377943061),(675,35062427820024499074736153),(676,140204713058511),(677,9298258023415591518404),(679,120960574849172),(680,1108012517094457479),(681,73752555629771149290963079),(682,139101174472756),(683,11437512784544503603222),(686,1818822),(697,2352999700990719471290941993885716),(700,29319919496377373091422237),(704,950367285595668612),(705,38388006954214600514904086),(715,314474552821352054828417941533),(718,2211045119104011747347490360803356),(719,77380144655278989489971345),(723,1139542661952872654),(727,69824894378009),(734,9445872506201683009693),(736,9408965510005369061569),(738,106115221364881),(741,1135030266232471708),(743,122408425186410819356295234),(745,1144046804959764569),(750,311992929939422357805041467422),(752,140204712927451),(757,123617277219031559224901678),(758,633897843965317323446612262942),(766,9445818447611515347106),(767,9372053998111913722014),(769,69824693051417),(770,38388006895667805359087654),(771,117112082505881),(772,101167352160422),(773,68010231742054406217244806),(776,14899888311),(778,14295441555),(781,4612082381928203198493),(782,77380144857966262831538351),(783,4612122914324849532953),(784,1008922871206715417),(789,9445881510652762874046),(790,76473450434700800018342033),(793,14093884489946423025695),(799,15839297700),(801,1139510223473844372),(802,14899667091),(806,1153060607928557725),(807,631424986976108392360879571111),(810,999905232900513945),(812,123709689479301),(819,9297771570876174303316),(820,8892402629997193773237),(821,11437553313092724842521),(823,1139543211977179296),(824,132506655137988),(825,11400659863432441069628),(828,1639371844329504812),(830,134156593717453),(838,9445818456957900816520),(839,1135039063399170220),(841,34894767858756870447681650797276955995298635137068),(844,1153060609002700976),(846,9335160520960953245874),(850,1148557007093506210),(851,9445881522749001490639),(852,77077544414110445611589794),(853,64877696032793),(855,139654084813006),(856,1080995317645164718),(857,59244043621148172366184581),(858,1144045712428351662),(861,9224385467181551575197),(862,139104395993264),(865,11806208971939372064785),(867,21103847425351937720198863931641634836),(869,633902075796053849198806286529),(875,572010482681241625),(884,130568490055422470280331314),(887,1022418282630906004),(901,140203236253862),(927,633893309866241387797308178456),(931,9408663735840825090183),(932,1711436585125765173),(933,140754468741325),(934,77078356160951919358484642),(937,7822284264151601283133),(941,7822234720708013490204),(946,1711436585126035516),(947,14020097521897922011165),(948,11363757329598631878681),(950,139103321989273),(951,309521886338924824917369618461),(956,140204713033953),(957,1153060608667254972),(959,1108012517094359175),(961,115457101795695841048772687),(963,8043730788922128744582),(964,314470019017617731374748778528),(965,126458064961577),(967,64382089111547529435299997),(968,869299743725363362),(973,1153061708313116862),(974,67102983902946036691493008),(975,9335137992517187403981),(991,7785390790851347816596),(993,1769950938648330244),(994,14647012049144898576388),(995,74357940782199960312914068),(996,33853944816841031409844268),(997,1823994134176776196),(999,864783497632882712),(1000,1032479775975929095683020595220),(1001,309512818362206001126114238484),(1002,9298023796647515365416),(1003,3547445),(1004,3137845),(1005,98967322034233),(1006,729663412976517174),(1007,8265100695865148883040),(1008,7748456757111532191891),(1009,131956026753228),(1011,3449113),(1012,3514649),(1013,3547417),(1014,17047535735),(1015,3514653),(1016,3547421),(1017,954848886466486293),(1018,626471413208899039531325980860),(1019,3547423),(1020,3252517),(1021,1153060609405583580),(1022,1153061708313141446),(1023,135254830006451),(1024,1769972931565568044),(1025,869294244623491205),(1026,1783483730447679532),(1027,14499618272979467206722),(1028,1819512527466643500),(1029,1842030525603495980),(1032,72845455256526777952116878),(1033,549700692219197857197966221469),(1035,140204713058492),(1036,2287643992259098345492),(1038,3137847),(1039,15503646772),(1040,3547447),(1041,2535593373952841004539380874076182),(1042,1153054011597529264),(1043,1153054010859307168),(1044,140203907670238),(1045,869295895434641567),(1050,3547457),(1051,9482765964655509372982),(1052,981900731069595794),(1053,1139542661952815261),(1054,126035018231867610875183154),(1055,9408979020254428274894),(1056,980480551227337207140613373983),(1057,140203907670151),(1058,756685010740740136),(1059,277330608654923736974124138512),(1060,954843394345042004),(1061,864771401797632064),(1062,132505044287624),(1063,126034796753829742013726740),(1064,9076897086833690108082),(1065,37782326460230225082359833),(1068,1134987379439861884),(1069,103366375415977),(1070,1144045712428294321),(1071,1143994578694602878),(1072,1032478869355378396349382189109),(1074,3514721),(1075,5829873724570430832665),(1077,819735405523927094),(1078,126458065649748),(1079,126458065199188),(1080,131955623100457),(1081,16510640326),(1082,1148549860200906950),(1084,1107986125795221657),(1085,1035908187637710950),(1086,314474553264218049226603929629),(1087,684627416702812184),(1088,1008886589873487968),(1089,9445881518900308132059),(1090,37783433354930146722947097),(1091,657604719426961424),(1092,9445872477612233072813),(1094,120960574529669),(1095,4686035998006323879967),(1096,126035128930331057606770765),(1097,13758431367),(1099,1153045213423599775),(1100,140202632429766),(1102,531488533408915481),(1103,1148550411231371409),(1106,702640713217089569),(1107,711647912471830561),(1108,309520072839492420532810653728),(1109,8486448130995493683368),(1111,841837009926003066741801500692),(1113,19607431447974447308873147609761701913),(1114,1085494518890045575),(1122,940927521757234823741596647469),(1125,309514329519480519412582621209),(1128,1148557009308401889),(1129,14295892104),(1134,287221736446443472858439221268),(1139,1139543209829433506),(1140,12886237208),(1142,348491517981192895277601423239033053151388),(1145,100617462030484),(1146,132506252386440),(1150,2056390),(1151,314471831225602389870454898708),(1155,1153060607593390278),(1156,1139516819536814132),(1158,77077138554222772764254340),(1161,139104396001476),(1162,711649014467035166),(1167,77077138527192379309662248),(1171,14899331207),(1173,4612082381927599218717),(1174,314473646274561299195126587417),(1175,1148550411634614448),(1177,954862087519248519),(1179,132506251755653),(1180,64877092053017),(1181,1080963426908545158),(1182,135254830178502),(1184,828761847977156755),(1186,17047142519),(1188,67102135271651103913255057),(1189,9076797972452616487044),(1190,1107989974220185769),(1191,11843381719552337100862),(1192,15503483006),(1193,345757127933512777645051570341548197871648),(1195,114852565098911131373150253),(1197,38388006882151508784439321),(1201,1139543211977179324),(1206,1148524020133839001),(1210,1080965077786689689),(1212,563003285439971383),(1213,14899290247),(1214,563003285439963189),(1215,53332018651189),(1216,8855144304644721787012),(1217,702640711069343769),(1218,1148524020133937305),(1219,2089179),(1220,2576153241400134782323466004856852),(1221,132504909979817),(1223,104465887019174),(1224,1153061708514320560),(1228,4685909879623765975069),(1229,76473819184913246393303202),(1234,9408668240540568223906),(1246,9445881515601102094555),(1249,127008693805203),(1251,522474187529920537),(1252,1126020867820052639),(1253,77380661402834073668075745),(1255,76775681912124103709851801),(1257,9445818456959444811983),(1261,874014987433613927515362336797),(1267,117110337642629),(1272,2576158206762072624727727478038560),(1276,17114579157),(1277,1148518522441482393),(1278,1892515),(1279,122059885166775),(1281,1139540463197888669),(1285,96716463916146683877253149),(1286,8117324062048572416040),(1287,131956831862838),(1288,64877092315192),(1289,860288146155643045),(1290,1107989974287311029),(1291,14093884498194169839678),(1293,15503991003),(1294,2072739),(1295,869294245831483545),(1296,105565330546729),(1297,123709353812127),(1298,1013431426018992285),(1299,17114734823),(1301,3383607),(1302,140204713058524),(1304,3416445),(1305,2535603292888472296343975930331168),(1307,1153061708312993990),(1308,8301953676907440758941),(1309,106115221495971),(1310,17114579154),(1311,9408668240540769550498),(1312,3383679),(1314,1843407),(1317,93091900048575593386844185),(1319,1067469668241768532),(1320,139104396042404),(1322,869295893823824008),(1324,122058140213414),(1325,68727396302904),(1328,140203907670214),(1329,2576175539735826751408600114397213),(1331,869283249036984350),(1332,55616233018501827335094302),(1333,262470492037476332793191841836),(1336,950365636999438489),(1337,314474552046588804282506936349),(1338,2548021),(1339,64877092077621),(1340,1148519072331612319),(1341,3416405),(1342,2352999702804366491168061698342932),(1343,93091568025198314727579668),(1345,21103847425351937794003856275733348372),(1346,833201119059836952),(1347,1387138925356941332),(1349,1139543212849496240),(1351,8338612924538794868760),(1352,6715317451105015078933),(1353,96717644530288698027540505),(1354,106115154337945),(1355,1892562),(1356,14093884498194169970782),(1357,9335088446319585181724),(1358,135255031431327),(1359,3514709),(1361,6936804533561963102321),(1362,14093884498194169970750),(1363,77380661434362020106969276),(1364,1818759),(1365,1711436585126027349),(1367,11437377678205419708454),(1368,1335398),(1369,981901280825409620),(1370,3137857),(1371,132506252263560),(1372,1745059),(1373,15100797063),(1374,9372080965826292457557),(1375,2629943),(1376,869296994543542434),(1378,37782916774056632907137044),(1379,117111746961556),(1381,6715303975492518330420),(1383,633902378027517747959585759394),(1384,139649050722388),(1385,729663413110751364),(1387,633902378211998707192077582498),(1388,100617461899397),(1389,1148557009375445188),(1390,1153045213625196703),(1391,9002857885867424587923),(1392,109412279795844),(1393,631407152995754114171500994708),(1395,1335337),(1396,12544200349672429617172),(1397,7084369478403434422420),(1399,1148522370933645490),(1400,93090424349583742737989661),(1401,17114480799),(1402,5906030645),(1406,13758939272),(1408,3416373),(1409,16980148387),(1410,9445872508950931939516),(1411,633902378470253114877692625053),(1412,139104395894932),(1413,871547570167862407739535269919),(1416,127008492503172),(1417,64877092151349),(1418,9334881264245931221140),(1419,87971467567237),(1420,1148522920622260386),(1421,9297843613625530097688),(1423,725165861937872960),(1424,15100747911),(1425,725163659088871452),(1426,1013431975707672733),(1427,1144046262788145329),(1429,15101116575),(1430,8523409173135913902233),(1432,139104396099809),(1433,116010826260646),(1434,1892499),(1436,1153060609002946736),(1437,139104395755684),(1438,129755728085129),(1440,8892402623948336406704),(1443,828762948898160788),(1444,14610298723676822274079),(1445,869294244422164616),(1446,703187724824897537175839735820),(1447,17114603667),(1448,12349366326),(1450,7121289988698641997972),(1451,3121461),(1452,2535603292888877971571416651677716),(1454,11400650854583918886972),(1455,2535603292888287675761057945911316),(1456,130857387352233),(1457,87971199090833),(1459,21104030021515892747557267085877198886),(1461,1040432681274720391),(1462,314456417236916848212670988320),(1463,2576175539735826751411898984890400),(1464,96716463925153882997776413),(1465,15168348324),(1466,8264852992934283845665),(1467,1035923583082487951),(1468,2535603292888287675761057946026020),(1470,68010268689585749164818589),(1471,711652310518341665),(1474,314473645684224953690861387807),(1475,100065759207481),(1476,12987016787981905371153),(1477,131956831666206),(1478,16913170549),(1479,1139514621721690274),(1480,1157564208629153856),(1481,11843372710703680684092),(1482,2535603292888472287334577115463712),(1483,139102919057565),(1484,140754602827983),(1485,76473634987712128386293907),(1486,93696104730989123407880230),(1488,11437553318590417379366),(1489,2576168112700238546999185020272672),(1490,16577495204),(1491,531478088048377909),(1492,314474552489432276835339001887),(1496,132504910069896),(1497,102762273731957281459183645),(1498,14020097521899197399100),(1499,314474552489270129104798400543),(1500,9408979015304142626978),(1501,114362497958021),(1504,869295344135118996),(1505,2352920464969264934159934936055828),(1506,1148541613326737591),(1507,20771662175342365051649850821608644640),(1508,1153054011731607725),(1510,2535603292888877994092713793224736),(1511,77378373727307818400473245),(1513,4949467541759335415035345249148948),(1514,102763233088753752615854100),(1515,7708157486397560741648699153154068),(1516,77078356151939224357576866),(1517,9002857885867559002276),(1518,959367885968531592),(1519,896305396825923729),(1520,139104395993137),(1522,10939777126),(1523,123709353795741),(1524,1013430876397371551),(1525,851279847053607069),(1526,140203907670182),(1527,14020088509750529646652),(1528,126035128817741066922393660),(1529,13960028293),(1532,9002839869819446468756),(1533,93090424309049696622772249),(1534,6789194545579271823493),(1535,139103388934308),(1536,864776896871931929),(1537,9408924967160811716770),(1538,2793753),(1539,1085491220154163353),(1540,12986944728738130296861),(1542,14020088513050473570349),(1543,16174981327),(1545,9445881522749001547966),(1546,6715317457704702353462),(1547,124259579633797),(1548,8523251547150365376678),(1549,2393485284176568275008929151631392),(1550,129359674799147903906914324),(1551,9335070422577039343748),(1552,1013411081899679892),(1553,93696104744499372399837215),(1554,2352920464969264934159934936088608),(1555,1139516821281816738),(1557,16510599381),(1558,16108011688),(1560,96718677547953526690521113),(1561,1153054011731583152),(1562,6715317487940734992405),(1564,64876890751001),(1566,990909030104334517),(1567,1144019871287582878),(1568,68010268698597895616839708),(1569,127008694223055),(1571,16510402707),(1572,13289054355),(1573,1148555359034024119),(1577,77078097884006443927306402),(1578,455617249381100922193300258951),(1579,69521019982603231002116230),(1580,828754151395762311),(1582,1085473625552068770),(1583,633898145016018457555637633181),(1584,1153060607928934560),(1585,1153054010859184288),(1586,1153045214363123869),(1587,101165808427141),(1588,108314244620421),(1589,9408924972108614082722),(1590,126454038077464),(1591,119860459266210),(1593,328066765209693651387346689078954278977568),(1594,77078356138405333248000157),(1595,626473225859519980254772060317),(1596,131953610522678),(1597,9408708773487305965734),(1598,846777897163235461),(1601,959382182505652377),(1602,123709689569415),(1603,1139534415615606868),(1604,2535603292888878115704199061323844),(1605,1022420481855627428),(1606,1892565),(1607,138554573111420),(1608,869283245211238424),(1609,117111143178393),(1610,314474552895283167754157989920),(1611,1153054011731746992),(1613,1148550411634614491),(1614,15101288646),(1615,17114603718),(1616,15503999142),(1617,1892518),(1619,869283249036984348),(1621,114852565098911130903347229),(1622,54709649410832983379918876),(1623,9076874545743393079471),(1624,981897982156128310),(1625,1107986675685302447),(1626,56630754844697),(1627,126456722620457),(1628,1135026966690889852),(1629,64876890726425),(1631,1035947774888738918),(1632,1148518522441425049),(1634,14295908500),(1638,134156593676493),(1640,138553901154345),(1641,69826773712952),(1642,9445881518900173586611),(1644,5760432127447098322723087904333844),(1647,1099010815397568681),(1648,9298194926832661831741),(1649,4649875534352767478232966197173575029786558470),(1650,1148519072331636895),(1651,58336611337101117405700117),(1652,959365687951917188),(1653,132504305901737),(1657,16510574751),(1658,106389051208818866430148639),(1659,309504657153562302308401053728),(1661,1153061707440685264),(1662,99516473909395),(1664,9335047910077265846336),(1665,1153061709319749822),(1666,869299739899117598),(1667,77380661380303427321823394),(1668,21103847432788343848839105142306635796),(1670,77380587498728999716487330),(1671,140204712665247),(1672,1139543211976663193),(1673,120960574726301),(1674,74356059178275094559817890),(1675,981897982156013608),(1677,936862535100989575),(1678,693273020766173422891324063764),(1679,17114480847),(1680,869294245227544712),(1681,981897982156210240),(1682,14093884496544365289527),(1683,7674638256169058181253),(1684,959381083732123783),(1686,106390084249001693230137369),(1689,6715299436706505596949),(1691,14020088509750529458235),(1692,12544348973408136634435),(1694,633898145938445729384700559384),(1695,2576175539735826751410799204818976),(1696,604172774547398091968487817364),(1699,139103724478633),(1700,1148557009375445182),(1701,1139542110049312935),(1702,14020088509750529499195),(1703,1153061709319430303),(1704,9408924972110761820336),(1706,995412629462950021),(1707,9482446177196128600118),(1708,981897982155882520),(1710,117111143178387),(1712,1157494381789184064),(1714,140203907670242),(1716,108312969494662),(1717,96718677547955176494858271),(1722,127006882062502),(1728,277331515939624790701357154348),(1729,810733705034899477),(1731,9408947493957323702462),(1733,14094360711),(1734,8264848494286016135264),(1735,63777580523575),(1736,93091900048575592447320089),(1737,15503966421),(1738,15503851656),(1739,1085469776657326242),(1740,2576175539736011340464119670374431),(1741,15168086149),(1742,123709353599124),(1744,106390084249006641368006681),(1745,108312969576589),(1746,62870636635070971071570060),(1748,9297978721614351212598),(1750,2393485284176568275008928950255638),(1751,1153060607996166317),(1752,14295670917),(1753,132504909578373),(1754,1892574),(1756,74357461319984127709347974),(1757,132504439890055),(1758,869295344135118983),(1759,8855446074960102162568),(1760,6678405983748827086872),(1761,13960265861),(1762,16510623963),(1763,8486452634595120971910),(1765,1076480171736342663),(1766,73751743860435318383739014),(1767,17114554566),(1768,869299743725289634),(1769,4132561606656395673604),(1770,96716463925153882192470033),(1771,8855446084306689687696),(1773,63778587344952),(1776,101165338624133),(1777,9335137988668292710604),(1778,12986944728738130567197),(1779,309521886338924840862033125405),(1780,11274756149),(1781,15101288661),(1783,828750302635262097),(1784,132506252247176),(1785,76473782561672966145056988),(1786,135252279746723),(1787,140753663271088),(1788,7859263342685864657033),(1789,828749752879423623),(1790,101165808427143),(1791,15973802150),(1793,16510500959),(1794,2576175539735826751410799204630559),(1795,38388006895680449608409117),(1796,17114652831),(1798,16175128801),(1799,531473140246126647),(1802,16510525638),(1803,1098999269652930707),(1804,93091900066591091609247764),(1805,9445872497402972487837),(1806,1108018014988288207),(1808,48384216334391),(1810,240186060320566859056284057629),(1811,9445881516150320775343),(1812,63777580449847),(1813,140203236540623),(1814,531488534214385720),(1815,828755250907390100),(1817,563014831117606968),(1818,9445872500151751557277),(1819,139103388934313),(1821,531488533408841753),(1822,46733002727449),(1824,9076883578784056729766),(1825,1153054010859307228),(1826,114912724025508),(1827,68725382774839),(1828,96717644530288698296041501),(1830,68725382766617),(1831,132506251894917),(1833,609124836751527081486377599138),(1834,531478088048451637),(1836,64877696294968),(1838,77078097883990498928222365),(1840,58337681405931764137042065),(1842,134155586535557),(1843,55617266207344130883035289),(1844,9445881521099398504670),(1845,96718751334932021088878623),(1847,139104396001444),(1848,53332018651161),(1849,531488533610242103),(1850,2535541386516779351824868166516756),(1851,1013431426018943123),(1852,134156258173124),(1855,841834288809837219199997517829),(1856,123709823770784),(1857,1949927),(1858,9445881516150522241214),(1860,16174915782),(1861,13154590855),(1863,945858736420978835),(1864,16174915748),(1865,1098995421160874117),(1866,8265145769249046364316),(1867,1085487370789527685),(1868,1745044),(1870,5172633493308612027649046307143839),(1871,999888188255445137),(1872,93091900089111838659616788),(1873,16577233029),(1874,762606125446892033885715275796),(1877,16980287693),(1880,609126650177158998776142250116),(1882,1035927981732978822),(1883,106389641527147773028409361),(1884,9445818456955887550617),(1886,9445818456959310471328),(1889,13288808581),(1890,77380624486822979638263982),(1893,5756068766866458976280),(1894,1387141674270367764),(1896,7637744768021773295752),(1897,51181200588545263619611380445050208260),(1902,139654083887145),(1904,131952670867480),(1906,756669616369631272),(1907,106114214813849),(1908,106114214813720),(1911,50478740777295149074391069),(1914,5192923329041194566371423450169506),(1916,1153060609606656157),(1917,9334917291935585861656),(1918,531488533610160169),(1919,1153054011597119655),(1920,9445818463005819134127),(1921,21103847425351937794003856275733217300),(1922,8264843959344669401113),(1924,9335151509363181977757),(1925,633902378470275652120437309614),(1926,15347983837391013478448),(1927,702645111263600673),(1928,93090424349583742872231965),(1929,8486204891529061244949),(1930,1099002567046897797),(1931,1099002564631011461),(1932,1004404982089474194),(1933,8486204919017993052181),(1934,126458870366249),(1935,126458870956128),(1936,126455112728600),(1938,139653413142654),(1940,124807321944247),(1944,9372026980361433440425),(1949,9335047913926496157736),(1952,7822284243258397327413),(1956,8523265057949247439010),(1958,139102919499972),(1962,1153060609002856636),(1965,132505044304008),(1971,131956831289385),(1972,981899629007347752),(1977,131951596724248),(1978,131956831617048),(1979,131956831649820),(1980,131956831944768),(1981,132505782591621),(1982,1013431976714281105),(1985,2535603292888877994092713524764704),(1989,56630755106872),(1992,56630754943029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6740d58be91215 0x257c387847904fe 0x38c1bf427f948a 0x79c0388b630266) (w 0x1af442e818e83cf 0x145c3c0827f12e2 0x2c8442281e7115a 0x79e194846f1c9e)) (q (w 0x79c7448c9d1a2d 0x159c4648967148a 0x1d04616865d0ad6 0x2941fe89650e1e) (w 0xba0f3c72f12d2 0x15ac726427f97ce 0x3f607e802e87bf 0x3af21fec71514fd))) (q (q (w 0x11e66318d170b66 0x121e351861d0f2d 0x371a20bc5fb082d 0x184452c855d0096) (w 0x13ae38a87d089ab 0x1f4a077c0ef005d 0x5940cc44f9874e 0xbf401741658336)) (q (w 0x6ec3728bc285fb 0x147638a83a50ede 0x158e00d87271dc9 0xba24bc497005d) (w 0x11642ae437986f2 0x15d6009800d002e 0x44c086801d0f95 0xb0408f812302c6)))) (q (q (q (w 0x6cc41a87eb0fe2 0x215444a8bd6803b 0x604137410d8e26 0x108c68e82bb070e) (w 0x20d4454801d1862 0x6cc3f8815f0fd6 0x1fc40b1401d8756 0xba089c599021a)) (q (w 0x85c017411f8796 0x606105802e82c7 0xba105c31f005d 0xcfc01742178646) (w 0xc7e50a802e8583 0xba190c321005d 0xefc01743238766 0x3de07b802e867f))) (q (q (w 0xba192c325005d 0xc14080431d863a 0x3e607c802e8203 0xba083c305020d) (w 0x38c01740e781ce 0x3ae075802e81c7 0xba079c0f3005d 0x1c8c01743b38e3a)) (q (w 0xf2e390802e877f 0xba1bbc377005d 0x844017437b86f6 0xdb61b6802e8423) (w 0xba1b7c36f005d 0xc141eb42f985f2 0xbee17d802e87af 0xba1dcc3b9005d))))) (q (q (q (q (w 0x84c01743bb8776 0x86610c802e8427 0xe0a10dc21b005d 0xc141bf4383860a) (w 0x876182821c86ff 0xba1e7c3cf005d 0x2c5401743cd879a 0x18765a5802e8ba3)) (q (w 0xba312cbdb005d 0x31f4017465b97d6 0x1b6e660802e8cdb 0xba372cc83005d) (w 0x2224017471d9926 0x1c8e5fc802e8e43 0xba3abcb8f005d 0x32cc017476f947e))) (q (q (w 0x1f06645802e8f27 0x9da377c6ef005d 0x33f40174277860a 0x1f366a0802e8f97) (w 0xba3e8cd4b005d 0x3fc017478f8f1e 0x2176672802e81ff 0xba444cd13005d)) (q (w 0x7e40174185830a 0x22a66e6802e83f3 0xba0bbc177005d 0xc142c043f587ea) (w 0x24766d8802e8b03 0xba479c8f3005d 0x12140174977968e 0x25064a0802e890b)))) (q (q (q (w 0x412499c3051265 0x200c0174105860a 0x137e26f802e9007 0x1f6a43cc879005d) (w 0x2b6401747db860a 0x25364a6802e935f 0xba4cdc99b005d 0x27ec01742eb85d6)) (q (w 0x270650f802e9373 0x360a4e2cd21005d 0x370401749cd860a 0x103e207802e93f7) (w 0xba42dc85b005d 0x32b40174a1595c6 0x287e733802e9433 0xba514cadf005d))) (q (q (w 0xc1460f4a2f9df6 0x28fe6cd802e946b 0xba1abc357005d 0x8040174a439a1a) (w 0x291e5aa802e8403 0xba524c30515d5 0x1d1c0174a4d987a 0x97e12f802e8e8f)) (q (w 0xba529cd5d005d 0x1f1c01747918f22 0x1ace359802e8f8f 0xba238c471005d) (w 0xc142a946438c86 0x24ee49d802e8aa7 0xba248c3050921 0x394c0174a579546)))))) (q (q (q (q (q (w 0x273e18289ce94b3 0xba334c669005d 0xc9c01746098c12 0x29761828df8864f) (w 0xba21ac435005d 0x25d4017443b8876 0x1efe3df802e92eb 0x33a23adc75b005d)) (q (w 0xf0c0174305860a 0xbe158802e8787 0xac62a186e717f5 0x1d0437086dd16b1) (w 0x18d47324a5f8cea 0x16a42dd87e294cb 0x34e069820694db 0x17dc71587031131))) (q (q (w 0x140428542078906 0x142e65786b08a03 0xee617d83b90649 0x26f22bdc57b02a5) (w 0x18bc41385011436 0xe7c2f548998bce 0x26f603684988bd7 0x252a537c5fb0ab9)) (q (w 0x156c298832b1b86 0x347a53fc47d0e72 0x23a43ee4a818a52 0xbb435b87e29513) (w 0x3714026856085db 0x29d4525404d89b2 0x292e1a382f10cd6 0x5a3e1c7c310ad)))) (q (q (q (w 0xe5c2d685a1148a 0x12544bd84fe94eb 0x13fe2948469198a 0x13fa546c0551361) (w 0x1f8c2808c6f0bca 0xe5c2d685a104e6 0x16b41768c0f14ea 0x3227fc3970b42)) (q (w 0xac7488ba51b8a 0x31ba2d0c93708da 0x157253ac5a30b66 0x72c31485a516fa) (w 0x2a8628b85e9127e 0x2a8e28b87b315b9 0x157c37586f71999 0x31bc74b84a50a62))) (q (q (w 0x2ab62ae8a45127e 0xad41578da511a9 0x34fc531819d0366 0x337c04785850b0e) (w 0x1bd437b84a70296 0x14c42af8aad0dd6 0x2fcc47b87531092 0x277428b8abb1542)) (q (w 0x10742f4865d10da 0x23e3868647069e 0x129e2aa893f11cd 0xcfc26b84710119) (w 0xec37781db03ca 0x200c035846d148e 0x1d0201dc3790436 0x17c43ca408d89f6))))) (q (q (q (q (w 0xcba238c7350eaa 0x156a197c2f10692 0x1c0c02644d7967a 0x84c31e8e910dee) (w 0x1323cac6750796 0x2ada026c6fb0e0e 0xc943ad847f00c6 0xf2c1098e91009a)) (q (w 0x69c4a9839b0756 0x15b44ea808f122e 0x1e041aa83291c9a 0x1b5c4ea87950e1a) (w 0x1e5670689d68eb7 0x245c36b89d50eb6 0x1d6c706886c8eb7 0x1d6e48b86d713aa))) (q (q (w 0x17e420d84411621 0x24fc23e8e830d5e 0x131220dc75d0f02 0x106c48b444189f6) (w 0x20844ea83311c1a 0x349426288a10ada 0x328c741821f0d22 0xcc63a2835513ae)) (q (w 0x23c4ea84fb1c8d 0x106e32e89dc811f 0x69c08888230eb5 0xcc420d872b122e) (w 0x46c198808f06aa 0x5343f1408f86aa 0x3a0a088c15118c2 0x1794706814d8d5e)))) (q (q (q (w 0x1bec10b43318bce 0xebc655475b8dd6 0x1c9c09a48038e26 0x31bc7ad8d22826b) (w 0xbe44554823926a 0x29ec12748ab86de 0x2622127c7171602 0x3842524935868a)) (q (w 0xe946d6495381da 0x374c555498985e2 0xb4c222449f893e 0x3dec24e42d38f52) (w 0x282c55f8c22948f 0x374339830c9417 0x16441a282f1074e 0x19ce1d38c1a81bb))) (q (q (w 0x1b3660983f70d99 0x13e41d3853d17e1 0xbf4190453d8b22 0x2ae41f688d29543) (w 0x13242e348d38c2a 0x1a3e265868e9557 0x13ae1d7859509d5 0x126426584e31071)) (q (w 0x1c0c234871f0c76 0x185455c83ed0a56 0x346c3f144cb91a6 0x11a46f585ad190a) (w 0x185418c8061058e 0x138e38f84cb1d26 0x12542d385771555 0x18423f810b0aba))))))) (q (q (q (q (q (q (w 0x3a4c30a831909c6 0x132c30382c70e3e 0x18422c410b88d2 0x3a2a24ac49d0926) (w 0x1d451a44e388d2 0x12bc22e84990b8e 0x132428b84e308b2 0xb1c749810b092a)) (q (w 0x185426586e50c0e 0x42e234871f1572 0x1572163cde30b8d 0x145c28182c70aee) (w 0x125623484930992 0xa0c15282f11199 0x5044cf42a5876e 0x1aac460414191c2))) (q (q (w 0x19145688141054a 0xd42bb8101130e 0x3314102867b0b8e 0x1c945d2863b199a) (w 0x1c7c29a86f70df2 0xa96300810b08d2 0x2304265c7290d55 0xe62271c10b11f6)) (q (w 0x1f6c1db88cf19d6 0x11a455c834306b6 0xdc41cc45ad8216 0xe662348ceb1572) (w 0x314c6fb85771a79 0x22543b385d30f52 0xe6446683fd0fae 0x3140858ab905ca)))) (q (q (q (w 0xe662348ceb075e 0x9bc3b28b57150d 0x173c33c8209030e 0x28c03e80790c1e) (w 0x21dc3fc880d0592 0x202440588051002 0x57c14e827d070e 0x3c3c213851d169a)) (q (w 0x19847908399119e 0x29dc41788630fde 0x1ca42d684eb183a 0xebc01688db11b2) (w 0x161c35b810b0506 0x3d341634079818a 0x28e60784691d56 0x28c4fa84cb11c1))) (q (q (w 0x3a6423e84e300f2 0x125415286010216 0xa452e8cc480f3 0x22120c3c46900da) (w 0x27b431d87450cea 0x191451e86f7132a 0x14a4234871f1856 0x9f608584ff11ae)) (q (w 0x1a443c68a9913d9 0xa762e68df70d9e 0xa7414382590439 0x8146c8880f1482) (w 0x15dc2e38e9109a6 0x123c0c3845904fa 0x23e405189eb1572 0x1ca408588d706c2))))) (q (q (q (q (w 0x13fc24a847d13c6 0x2e94615429d80f2 0x15dc13e84af006a 0x23e414e849d1556) (w 0x3a6427f80a313d6 0xd62348ab900f2 0x18c66688f50b8d 0x331458483050e06)) (q (w 0xd400384910aa6 0xd608584690e3e 0x1c0c2968c170201 0x1c7c01a854d0a9e) (w 0x4a01ac10b08d2 0x116c6668063109a 0x385c381852b0b02 0x1c7c55c854d111a))) (q (q (w 0x34a203cc03508d2 0x20e42c0845b0a06 0x28e2348ab90a5a 0x40600985030635) (w 0x94c08484cb10f5 0x18ec28d86c500ee 0x220424c849316e6 0x3a422c887f08ba)) (q (w 0x1c7c55c80a3198a 0x16a408085b10216 0x11a401a80790b76 0x1dc0c38a4680ef) (w 0x11a401a80790b52 0x40451f84a8806b 0x331427087031072 0x1c7c55c80fd158e)))) (q (q (q (w 0x1de234803514a6 0x124c5268517058d 0x116425284a908b6 0x11a401a8a531572) (w 0x1434023407780ee 0x11a403b80478202 0x29203bc035123a 0x25ec24c407986d2)) (q (w 0x12bc526857708fe 0x294c48e80770a56 0xd62348ab9006a 0x1de33f82190c7d) (w 0x1f3a051c6f71b0d 0x3144bb40e980f2 0x3f6090811d0686 0x4063b88f010ead))) (q (q (w 0x3a6448e80eb0631 0x207c4b440eb806a 0x4863d38e84823b 0x23220c3c2190649) (w 0x17346c9427d8216 0x1ca44af8de712d2 0x13143a0801b0dba 0x1c3427f8967014a)) (q (w 0x9f62b6827c8037 0x6a14ec4ff12ce 0x6e27f896704fa 0x1c34052829d0e81) (w 0x3554624884484fb 0x14a448f8d8b08fa 0x25cc4ae8969040e 0x9f4393872b0e52)))))) (q (q (q (q (q (w 0x3a9200dc01b11d6 0xf2479d427d8e22 0x6e1cb801b12e2 0xe1214ec5010c4d) (w 0x14c44ae88ab139e 0x2c84727884503ce 0xa963c089290a2e 0x2941528e3312cd)) (q (w 0x2832152c01b12ca 0x6c4b2870f0e5a 0xfa44a78e6a858f 0x11e454e819d1216) (w 0x1fec1cd86ff0e86 0x1eb44b18df3071e 0x1c6433d82c712ce 0x29446482a512e2))) (q (q (w 0x19744b7872d0c8e 0xb1e3878474854b 0xa9400d8965014a 0xa94237895e854b) (w 0x6c4b2865d12de 0x1c3c3948e2c854b 0xb2600d8965014a 0x191c2f38e431859)) (q (w 0x61410d87cc860b 0x6162148645108a 0xc1410dc7a71859 0x259c15289730c8e) (w 0x38ec46442a58592 0x286c32c88448593 0x23244b38b21166a 0x6c4b2856b0ace)))) (q (q (q (w 0x1194208430588fa 0x154424988451b72 0x286c70685010cb2 0x11f439c86351252) (w 0x3c6248db88637 0x391428f43878e72 0x3da42738f7b0056 0xe662368dc30932)) (q (w 0x21143bf8dcb0aa1 0x1ce431a83870732 0xe1e18d847d1d06 0x25ca1ccc2a512d2) (w 0xc141cc8cd31b9e 0xa944b4870f08fa 0xa9600d8965014a 0x11f439c85cd1279))) (q (q (w 0xe663878562860b 0xc161528305070d 0x18f422f82050561 0x2572158c0d70c76) (w 0x1eb472143879c52 0x22b474f88ea8793 0x7040e181bb1192 0x1f5473543fd9252)) (q (w 0x2284464883503ba 0x29426287850ad6 0x257c1f4801b12ca 0x10460ce89710e8a) (w 0x23240c283df12b9 0x12840ee83cb096a 0xe6c2f587d5074e 0x6c4b2896112d6))))) (q (q (q (q (w 0x23220c2c97112be 0x166447582c703ba 0x104434b818516de 0x145c4b88629033a) (w 0x176c1f489670792 0x173405285d70bb2 0x1c3c4b4872d054a 0xc14616801b12ca)) (q (w 0x296a04fc09f12be 0x2fa40e888c90ad6 0x2941e4851712e2 0x259a0c2c01b12ca) (w 0x27c4858185141a 0x6c4b2870f185a 0x25a439682a50b9a 0x131c637409f860a))) (q (q (w 0x19040158499093a 0x11b429787030de2 0x2aa422d41859252 0x17344948531030a) (w 0x2941644185854a 0x1ca400d89650e1e 0x61451e42c992d2 0x27c4b982a50b9a)) (q (w 0xf601e83e6813f 0x24d200ec01d0219 0x15920c2c0db074a 0x155a152c73d0a62) (w 0x2572182cb9d0082 0x4763958729023a 0xf9472443df8e82 0x2ba425b802087cf)))) (q (q (q (w 0x6c21689648043 0x1c0c0fe85c28823 0x27c2e58611130e 0x25cc60485cd0036) (w 0x6c30089650822 0xf7a214c8eb0376 0x159c38780a513b6 0xe1a1efc01b12ca)) (q (w 0x29447583df0852 0x6c4b285670e1e 0x1b745e3811c870f 0x16fc0d789710e82) (w 0x17dc2fd8d171216 0x161c05285cd0aee 0x1c3c2088973013e 0xe1c00d89650ace))) (q (q (w 0x289c41d897087bf 0x4744b4853d040e 0x29443187410e52 0x1c3c2088973013e) (w 0xe1c00d89650ace 0x25a453f8ca2823b 0x13dc3a089290e52 0xf7c1fe811d0c26)) (q (w 0x1c3c04f8587014a 0x29600d89650ace 0x2944af85670731 0x345a052c01b12ca) (w 0x259c04f85b50b4a 0xc6c164411d814a 0x376a164c0a512ce 0x79a1c3c70f0ad6)))))))) (q (q (q (q (q (q (q (w 0x79e05289670636 0x25740f3821b12e5 0x86e05289670636 0x1bc43818f1708b5) (w 0x188c10d86110c8a 0x2c8404f89290c2e 0x86e05289670592 0x20942d082870439)) (q (w 0x134c2668c2d0c7e 0x27c1b78dc50b92 0x259c522831b0036 0x30b2143c2c9014a) (w 0x25cc5a788451c9e 0xb24590831b03ce 0xa1a0f3c0a512ce 0x86c0f3895d0e7a))) (q (q (w 0x22ac4e782328437 0x315c30c85e70b92 0x24a439e84d51b8a 0x2c8418d809f0036) (w 0x6e05289670592 0x86c00d81e712b9 0x168c5228d168037 0x2944b3809f0b66)) (q (w 0x291408e401b8036 0x6e05289670036 0x27e63786a1146d 0x1dea052c0c50649) (w 0x200a08ec7ad079e 0x1b9c3718af116ae 0x79e60e8a9f0a8a 0x179c3d185e10539)))) (q (q (q (w 0xa1e2d98b048437 0x252a14ec95904a1 0x5c2598013001a 0x1cd42f385490f3e) (w 0x1ec41c78517053a 0x29143a587e2853b 0xa763d8838f053a 0x231c128876d1ee5)) (q (w 0x16cc48342518eda 0x236423e8a451ab2 0x1ec43b6838f04a2 0xb26331801a84a3) (w 0x2463d8838f0121 0xa743c08687148a 0x19ac08b89168637 0x1c44766880f1456))) (q (q (w 0xe6c2aa83470fe6 0x2440eb85b30ef6 0x13fc18d8a03148a 0x94414e87810f62) (w 0x45e1be801a8123 0x75e3f989cd11a9 0x2e72128c6870fc5 0x1cbc5158a41053e)) (q (w 0x2cf4624429d87de 0x9a413d867f053f 0x216c109838b07ee 0x1e4c17c833b118e) (w 0x2e1c074835b0e7a 0x54a18dc8cf0686 0xfdc5fe4347930e 0x21fc108885b11e6))))) (q (q (q (q (w 0x1cf422a833b0636 0xd6c17c80e9118e 0x3a64678b870686 0x3a418dc81f1ee9) (w 0xdf64678b8706b6 0x237a1c5c6b70635 0x38cc46b4399806a 0xe2e1c5839887bf)) (q (w 0x1bf40be82910c79 0x1c643bd877d0872 0x18d411e42918d12 0x8c414c8709041e) (w 0x5bc00783010a62 0x3dd20abc73d02ae 0x1e246f4869116c2 0x20445181ad052e))) (q (q (w 0x1c9c27d815702ea 0x10cc21b84390f5e 0x235c2eb83d90ed6 0x230c20188e30062) (w 0x1a2438c8f090f22 0xffc61382910b0e 0x231c20083f91ba2 0x5be1a18cd282af)) (q (w 0x55c3bb86ff0729 0xffc61382910972 0x231c6e886890e32 0x159c68441578e7a) (w 0x23044e68593034a 0xf6446a871702ae 0x238c01888d70bae 0x1e4420088c30806)))) (q (q (q (w 0x3b820abce99118e 0x3b82148c6fd1c6e 0x1df40b98299041e 0x309c21b87af0522) (w 0x3744344871907fe 0xb420b9c157118e 0x1c9c27d8ba302de 0x1d0c38b803111ae)) (q (w 0x386c3bb88d50b0e 0x309c1ec81730b7a 0xc446b85d707fe 0x1004461840311c6) (w 0x374434487190f22 0xe546ac416f918e 0x1bd437f87510b72 0x1a2438c87770ef6))) (q (q (w 0xe542d34173820a 0x1ebc39e8529072e 0x55c0b7810502e6 0x231c6138dd10f22) (w 0x91c164410587fe 0x3dd20abc03511be 0x100c1ff8157006a 0xa6404088a282af)) (q (w 0x230410781ad076a 0x13ec43e8de91746 0x317433f872704e2 0x16442eb8745118e) (w 0x3cc47ba416f91aa 0x5bc46a82711bd2 0x41447081570f22 0x100c47184011186)))))) (q (q (q (q (q (w 0xffc1fc88c71ba2 0x37146ac416f87b2 0x30431f84d102e7 0x231c560820f0532) (w 0x1a2c0b942478e7a 0xed416482470182 0x1c9c46382a11182 0x5ce47088df0e7a)) (q (w 0x2aa443f81910591 0x237c0b985cd0c8a 0x5cc35b80d082e7 0x1e440b788d711aa) (w 0x100c471810502ae 0xffc1fc88c71ba2 0x383446b410587b2 0x1c9c40f8b130ace))) (q (q (w 0x21fc129823082af 0x3a444c580471be2 0x2fcc1c28dc508ca 0x1cf44638f210a2e) (w 0xdf41ef88df02ae 0x11e3938105119e 0x11e023839911a9 0x23520abcb610035)) (q (w 0x3cc4770416f806a 0x1e0402386b71eea 0x5ce42d801a808f 0x19747ba8635151d) (w 0x64619486b70cc6 0x9a4123c29f10fd 0x91a129c46d08aa 0x94c199826300c6)))) (q (q (q (w 0x83c675867f08da 0x289c79085091b2e 0x231c58c840d0826 0x64446f804711c6) (w 0x18fc0628294808f 0x1fe236806700fe 0x2b120c8c4fb1625 0x17a43da42478b22)) (q (w 0x7242048449032e 0x36a44c9413f827e 0x11b423e89bc84a7 0xa5660a89928523) (w 0x1c3c36e86df1911 0x128c25585c2853f 0xb464f88a7c8593 0x6320f3c0db03cd))) (q (q (w 0x5da049c5db0126 0x115c1e083230af6 0x12141df82011152 0x3dc1bc84e90e3a) (w 0x806134801a831b 0x3bf201dc0f30075 0x383443d43338e56 0x1ecc75c801b0cc2)) (q (w 0xde40f489410632 0xecc2aa8320872b 0xe544a08880877f 0x6521efc3790076) (w 0x65639a8c030c56 0x1f403d82f714d5 0x1fdc3f8809302c2 0xfc43b188951116))))) (q (q (q (q (w 0x26540ca89ed0e8a 0xa6c13a85710afe 0x136c215843f02a6 0x250c1cd833f0646) (w 0x1ee0ce813713ca 0x1ec03ec3cb0641 0x79465388b90b32 0xf7c58f81cf14ce)) (q (w 0x107408d802d0e1e 0xefc193817713aa 0xe5444080e305fa 0xee1bc803b0216) (w 0x52424487030469 0x19744f187391622 0x1e0400380110d6e 0x17fc3818e1c80f7))) (q (q (w 0x1ce40a484890127 0x271478f41538f02 0x27a40a9801100c2 0x2bf203dc1cf00f6) (w 0x15742fb883900c2 0x1cd42b08987001e 0xec23f807b13da 0x1ee1bc8dfc801f)) (q (w 0x1ea0a9c2130035 0x37f2007c03b001e 0xec007837903d2 0xde421a818c801f) (w 0x1ee27789468077 0x250422e8ca110f5 0x36e20b0c379039e 0x1ce459a847d08ba)))) (q (q (q (w 0x38c17e8216831b 0x63443d83cb032b 0x19841bc806b00c2 0xd1c79241e58036) (w 0xc840ce83c30646 0x5dc4a0891b1382 0xf2c0b080e305fa 0x8fc43d85670b22)) (q (w 0x18401d818d10da 0x198438683790236 0xee0f2802b0036 0x112a0b0c00f0652) (w 0x2a54304827507fe 0x58403580610076 0x9d201dc00f06f2 0x265a0b0ca950f22))) (q (q (w 0x14840a4818d8cc2 0x11fc2ae85cd14fa 0x38c56587dd0ace 0x24c409880c501e6) (w 0x23bc4878595034a 0x295430e870d0036 0x27f456941e586f2 0x289c70e85fe8427)) (q (w 0x2a5c3818663151a 0x6c300873908fa 0x4c407b886c846b 0x8d4723856706f2) (w 0x29540b081e506a6 0x6c0078379083a 0x239c004403b8076 0x155400d86010cc6))))))) (q (q (q (q (q (q (w 0xec193800f1212 0x1cac2a089928013 0x3b9c4e2400f8dbe 0x2a82004c00900ea) (w 0x2b842b0403b81c6 0x5860798de081ef 0x27520f2c95100f5 0x198400d4235806a)) (q (w 0x17e02f801a847f 0x84a132c2650035 0x30cc1834213966a 0x1bf42e042758722) (w 0x9d217bc5f71c56 0x31ac3d4869b08e2 0x328c4f142759286 0xc1a190c9e90cba))) (q (q (w 0xfb470e832395fa 0xc9e4a187030afa 0xc1a1a3c36f0edd 0x108a1bcc5f90be6) (w 0x2da1cac3a7068a 0x47c3b740b78046 0xdbc17c807d06de 0x1e041948a1901de)) (q (w 0xdb4790407d91d2 0x6bc03e8b7f10ba 0xd0203ec41d0376 0x17bc20a894d04ae) (w 0x235c39b819d05f2 0x285418f425780fa 0xdb4460873713f6 0xb640c0825e8683)))) (q (q (q (w 0x8ac02d83391632 0x228c790836d0682 0x95c46181a30356 0x1074474873705f2) (w 0xb640c0826880b7 0x23a41a3806f06de 0x4aa037c05b083a 0xdbc0ce80f300d2)) (q (w 0x221c0d5891484af 0x38c1b78e2e84bf 0x1b6c0ce825704be 0x1be02d806f0e8e) (w 0x26e411e804b193d 0x68c48c873710f2 0x1bc02d86db00fa 0x3bc64f88f884af))) (q (q (w 0x8f4022804b0256 0x1bc12b88791372 0x67403e805b06de 0x25c5bb405b8e6e) (w 0x10540cc894d00df 0x260c47284ad0bde 0x1e040ce82f90652 0x16c0d981a70e6e)) (q (w 0x9e411f891a80fb 0x16c0d3807d05f2 0xb040738914812f 0xcf43b78a150456) (w 0xdb44a68a791bea 0x1cdc17c807d012e 0x3c7a03ec05b034e 0x1f448c8415129a))))) (q (q (q (q (w 0x16c0d381c10e6e 0x6cc0d188c280b7 0x1f443388c080fb 0x24640d388d680fb) (w 0x6ec00c409796fe 0x3c1446b423f9102 0x68c48a42579e1e 0x6607980e30032)) (q (w 0x4ba12fc81f00b5 0x31643044269833a 0xdbc0ce82690032 0xdbc0ce8dfc8033) (w 0x3cc0718a8884d3 0x9a4610811b0652 0x6620e836f0032 0x102c19e86eb0e45))) (q (q (w 0x9a617c8313008a 0x6413cc0ef025d 0x2dd200cc36f033a 0x6dc47c4313914e) (w 0x21e450f88a51172 0x4ac032802b0eb6 0x23a41b7819d01e6 0xae00c841d0236)) (q (w 0x1efc13487e11101 0x23a41b780ef0256 0xdbc6f740658236 0x23e40db88b90683) (w 0x10740ce802b00ca 0x37ec11f43478032 0x6dc45c834701c6 0x67448c806511f2)))) (q (q (q (w 0xac00c841d06de 0x8fc1b78dfc80cb 0x640ce80ef01c6 0x1c4452423f8056) (w 0x19411f819d0256 0x1f84443434786de 0xd1c1a0831304d2 0x70c11f812b0f7e)) (q (w 0x23a41b7819d00ca 0xac00c841d0236 0x6bc13c88f88057 0xdbc00c802b0346) (w 0x11c18f4019833a 0x6439e85d10876 0x197c46f402b834e 0x30fc21d899b05d6))) (q (q (w 0x236418f801b008e 0xac4fd8b6b08aa 0x69c04b88e90e7a 0x97c20e82f902fe) (w 0xb1a015c1590032 0x249400c88c306ce 0x245a032c02b04be 0xae015806504fe)) (q (w 0x37d418f81f90815 0x22e2015c02b0e7a 0x235a032c8a30382 0x1c82095c1bd0386) (w 0x315421d82e10f76 0x6f617c887f008e 0xd9c4f682c713a9 0xb0404081bd0382)))))) (q (q (q (q (q (w 0xc7c3c9840b0f1e 0xbe439e87cb1bea 0x25c12f819d083a 0x64015812b00ca) (w 0x288c16388f68057 0x6cc4828367012f 0xac12b807d04be 0x86431241bd8032)) (q (w 0x11c21d83b30eae 0x1cf43c9831f0816 0x1f420e81bd11d2 0x662015c0190056) (w 0x2412037c98f00de 0xd0c12f81b3012e 0x25e00c802b04ae 0x3562037c81f00dd))) (q (q (w 0x6f62d985a3148a 0xdb40de862d1dc1 0x23040db88a30bd2 0x64015809704ae) (w 0x10ec023806e837b 0x17a40db88a3037a 0xbe412b80971182 0xac1b68019033a)) (q (w 0x16d451c89fe80df 0x214192817d0de2 0x21fc32d881302c6 0x66402482ab13f6) (w 0x263c3e581590bd2 0x29c359409785f2 0x58c26984cd0532 0x27ec43f8d5902fa)))) (q (q (q (w 0x2640a1811f0102 0x6640cb89490092 0xbe44c787cb02b2 0x50e2dd8440814f) (w 0x35640a188890881 0x19405385f30bf2 0x11c04b812b11ae 0x238c4748343033a)) (q (w 0x107412f80190056 0x23446b406580de 0x1c3c47187270686 0x6412f838b11aa) (w 0x1a0c08e40a78056 0x25c2058ee10b6e 0x23a4032843b014e 0xdb400c819d083a))) (q (q (w 0x157a032c06f0056 0x29145928cf30f0e 0x1cf43e585e91576 0x3c7a037c06f033a) (w 0x1940e0806f103e 0x3c82032c02b06da 0xdb419a81a7103e 0x6600c802b00ca)) (q (w 0x15b41c484ff13d9 0x1eb4143402b8236 0x1aa4181886a80cb 0x351c0ae81fd1c56) (w 0x31e439987190c6a 0x2a9a037c931141e 0xa4403740978e9e 0xe4a037ca0f18f2))))) (q (q (q (q (w 0x212a053c735148a 0xd0c03c83671476 0x29c42f8cd300f3 0x119442c870d0ad6) (w 0x13fc03d8849143a 0x33ea03dc45713fa 0x2ae422b40a78f4e 0x4ae77488e8823b)) (q (w 0xb1a0a1c0790e81 0x2b9c00d812b00f2 0x1e622b811d1092 0x1c34394856d0285) (w 0x39bc42c807b1102 0x2f9418c845d1ad2 0x1e622b807903ca 0x2fc4574839b0149))) (q (q (w 0x2f9203dc59114f6 0x2c0a052c7270e52 0x244a08ec85900f2 0x216418c807908ba) (w 0x50e28b85008257 0x272208ec0150239 0x17a41bc415d8eb2 0x5f6673800882c7)) (q (w 0x1ffa0ccca1d11cd 0x74c0d841bd8df6 0x70e39a88828363 0x182a0fcc7330d4d) (w 0xd14788423f944a 0x9a6395832e84bf 0xd5a13cc40705a5 0x1d3c12d427f806a)))) (q (q (q (w 0xa1e17c8a5884b7 0x22ba148c36f063d 0x37d468a42c18e26 0x67e3d3819e85a7) (w 0x291a170c735082d 0xd6c13e42eb88da 0xc16395830484fb 0x442069c35d01a5)) (q (w 0x19943e44111904e 0xcbe3328d80863f 0x15d219ac5691195 0x1cac05f43418966) (w 0x9b63a2826c817f 0x193a1a3c56708a5 0x76402c43578e66 0xd761a2841e80b3))) (q (q (w 0x19ca1bcc3451311 0x1e84366438b868a 0xefe1a28a0a8727 0x1b1a080c7730201) (w 0xd544bc435986b2 0x79e1d781e68787 0x6a1efc72718e5 0xb6400d42d785ae)) (q (w 0xb6e16d801a85b3 0x6a106c20d0035 0xb2c00d41818302 0xb8e171801a8597) (w 0x6a172c2e50035 0xddc00d437186e2 0xb9e173801a86ef 0x6a167c2cf0035))))))))) (q (q (q (q (q (q (q (q (w 0x1cc00d425984b2 0x1d603a801a80e7 0x6a034c0690035 0x84400d406380c6) (w 0xdd61ba801a8423 0x6a1b6c36d0035 0x89c00d4225844a 0x8a6114801a844f)) (q (w 0x6a117c22f0035 0x83c00d422d845a 0x85610a801a841f 0x6a036c06d0035) (w 0xdec00d422b8456 0x986130801a86f7 0x6a133c2670035 0x90c11c401b84c6))) (q (q (w 0x8f6121823c8473 0xe0210ec2430439 0x90c1c142638486 0x90e121837e8703) (w 0x33d21bfc6650d25 0x50c24943838b12 0xf2c0a9864087df 0x159c01a884887f3)) (q (w 0xa4c10e43fd8632 0xfe2203c6410c76 0x21ea204c36906c2 0x217c530840d9bb6) (w 0x2124183856904e2 0x1c34204803507de 0x4ac18c807908ba 0x12a425784a508b2)))) (q (q (q (w 0x8b432b43ef90fe 0xfe41a487dc8813 0x212a208c07908ba 0x10441af83650012) (w 0x334c42f441187de 0x21ec1838d6507fa 0xc6422e866105da 0x1c3425484af094a)) (q (w 0x12621fec4110256 0xfbc1fe841180ea 0x21aa1f7c45900f2 0xd841aa884b06d6) (w 0x42c4d343fd86ce 0x4940938200882f 0x46c2778ab0824b 0x335419c412787de))) (q (q (w 0xd418c441f8e6e 0x8e615482388853 0x24e2204c73b0811 0x21fc1f7856b014a) (w 0x116432840a5824e 0x117418c869b12a2 0x10a4424442b90be 0xdc419b40a5814a)) (q (w 0xed2214c401045a 0xcdc221842d844a 0xca41b8840116a2 0xd8438a8cd28803) (w 0x10ae399842a886b 0x1e418c86710819 0x212218cc12b0e1a 0x49c43f856b09fe))))) (q (q (q (q (w 0x10341fe8318881b 0x21aa18cc12710fe 0xff443f440d9c8e 0x1e41fc43fd824e) (w 0x95203cc0a508ba 0x10340528079103e 0xc64440856d07fa 0x1e6095812710fe)) (q (w 0x35d2095c42b10bd 0x323c331822d0902 0x8ec53b4255940a 0x99c0a9834306ea) (w 0x35d44fa87290036 0x8ec3a043fd806a 0xbfc19e834306ea 0xff416782db04f6))) (q (q (w 0x1984387873d00c6 0xd44fa89df0e52 0x95612a89551aea 0xff6115823719a1) (w 0x9561fe847f04a9 0xff616d820f0035 0x1e4118893906d9 0x1d403688e10476)) (q (w 0xd465189f50e52 0x99410a87dc881b 0x10ae19483750462 0x32ec1b6815304c9) (w 0x1984206842b11c2 0x277c65189f50e52 0x323a206c955006a 0x7c2206c40d1946)))) (q (q (q (w 0x1b24347442b85ce 0x1cf41ba833c886f 0x105418b879c887f 0x178c0cb4317889e) (w 0x8ac03c44418296 0x8b412a840c8893 0x20bc0918427049a 0x27d440a8b010fd2)) (q (w 0x24e4370872904fa 0x33c1b083a50366 0x26143808356849b 0x111212aca7112da) (w 0xb3c13d427d86ee 0x8ac145435785b6 0x112e1d38ea08517 0x5ae10a846d02d5))) (q (q (w 0x2c1a229c0750935 0xdc463d44558f42 0x17a448b4457845a 0x117610a826088b3) (w 0x319c6de80e100f1 0x11be1b981db1782 0x233223ac22b066d 0x139c6e144798062)) (q (w 0x8bc109847d0d5e 0xc8403a89e31d06 0xc8635b86630cba 0x139c2a88dc300f1) (w 0x1ce474186350d5e 0xc844f4448588fa 0x1262247c7810913 0x11f4761449188da)))))) (q (q (q (q (q (w 0x2a5c1938b108927 0x11f459a848f0926 0x3d6a193c9430e72 0x123e2b085ff07da) (w 0x3092249c943188e 0x8145c8839b0626 0x19ec73781550efa 0xe6c58f817a82ab)) (q (w 0x22c29c82bf0896 0xff42628525118a 0x88443087d71462 0x23e4450889b043e) (w 0xf4c50b8b850c92 0x15fc0aa89eb0e8a 0x1bac37b85cd04ba 0xc1c249855d11fa))) (q (q (w 0x2bf4281851b08da 0x1e0403a84530822 0x26ec388872702fe 0x42c4ea832713c6) (w 0x19841f8834905e2 0x123a045c32713c6 0x22c4ca873d1892 0x22e4a1817f0f02)) (q (w 0x31e06382f5061d 0x22320aac71f0a95 0x373c191417b9aaa 0x27542dd839684bb) (w 0x16a448642bf8ad6 0x5ee540817b1b9e 0x2a040bd82bf060d 0x5ee4a1856b13aa)))) (q (q (q (w 0xe6c1d38b1f02f1 0xafe1b98c5e82f3 0x8c457784130479 0x18403c8b350602) (w 0xbd6098806b00ea 0x278c23e820704b9 0x27a4331865d00ea 0xc8e0bd88d704bb)) (q (w 0x1b520a2c1451d1d 0x5141ab86cf0f1a 0x133c03c8531147a 0x11fc24e895308ce) (w 0x1d44a18afd0a1a 0x311c1f6849a8827 0xc1c6378d1f0a06 0x3c72247c7351286))) (q (q (w 0x1c0c666449388fa 0x125639a85610de2 0x125218bc5fb062d 0x114a209c4130926) (w 0x125663784938a06 0xc8c2098987091d 0x23720bdc17b11ae 0x17dc2ae432387c6)) (q (w 0x261c4a18c6f060e 0x198c53089e88827 0x2b82247cf1d08fa 0x14c41f684131b66) (w 0x27a44a18af314de 0x422250c9190cba 0x278a084c481045e 0x120648c84a11c12))))) (q (q (q (q (w 0x12861ba83231329 0x127404e84d1015d 0x143c25182e704ce 0x4cc0f8825d015f) (w 0x107424780750826 0x12840bd848102fe 0x68c247871701b6 0x27540bd88f90902)) (q (w 0x2bc0f844a18216 0x5ec03a84130266 0xdec240817f083a 0x1206250825d091e) (w 0x82c079870701ed 0xecc0a9803b063a 0xeac1d289eb06f6 0x250c39a84810736))) (q (q (w 0xee247817b11f2 0x1ea4101814f0825 0x2bf423f824081ef 0x17c41c683070676) (w 0xa3c13b8c0307ae 0x80407b84450e9a 0x250c03a899104ce 0xb9413a87350012)) (q (w 0x123c0bd81170f52 0xee12e803b1352 0x14a432e8a9713c5 0x5ee01a89e881ef) (w 0x97631080f781ee 0xee01d827791ae 0x19742b5817b13a9 0xe361f88918851f)))) (q (q (q (w 0xf5e08b807514d1 0xec12e848911ad 0x1a1421c86d08827 0x4cc35a82df0a1a) (w 0xfb41ff8dd118de 0x184432a81290c8a 0x11dc23e83730e7a 0x29043c1813887ff)) (q (w 0x225444583f30fe2 0x36c40185990542 0x26ec648810b13aa 0x171445c872713ca) (w 0xebc4f6874506e6 0x23e435b828513d6 0x11f44f1800908de 0x235c20983ff0b9a))) (q (q (w 0x250c01d89a904ba 0xfce33080748273 0x11f44f181390266 0x26a412e88d706e6) (w 0x27541ec82a08273 0x158470a85cd14e2 0xa144f581390aba 0xec4f687270012)) (q (w 0x23e439e84130d6e 0x97446b89a908de 0xec19389ec8273 0x4b2150c25d11ae) (w 0x81440c80c502fa 0xb941338201043e 0x8d43308009022e 0x235c09c89950826))))))) (q (q (q (q (q (q (w 0xa844f189a904ba 0x278c12e88d707e6 0x56c10e412d8542 0xfc433083d682b7) (w 0x265401d89ed025a 0x235c15089e30272 0x2cca096c9a904ba 0x4e61ba8a97045a)) (q (w 0x10fc13382ff06ad 0x8ac21f417d86ea 0xbe407980e31102 0x3c7211ac36f0262) (w 0xc9c78e425d903e 0x31ba150c03b13da 0x27a4094855d015e 0x7c4781865d0b9a))) (q (q (w 0x10744a18159074a 0xec4f6891907d2 0x674388812d06b6 0x3b4570828a864f) (w 0xc9c47c80e11b1a 0x4cc062813913c6 0xa841ba82350262 0x3c52150c73d1286)) (q (w 0x3ac4378870318d2 0xbbc30886450aba 0x1cf47818bc30b9a 0xbbe062871106b6) (w 0x41c05d8c690c81 0x1bcc38383010ac2 0x11d419d8f290fbe 0x2c8c1d282ef07b2)))) (q (q (q (w 0x4c4099819d038a 0x27b44a18375046a 0x5fc39e812d0076 0x365428683068177) (w 0x19844f489e30722 0x11945d841078cc6 0x33cc08380ba846b 0x26a05dc73d0542)) (q (w 0x23fc0ce82b5016a 0xe942458da3126a 0x172c47c89131cde 0x30c2c280c51b1a) (w 0x250c570814b02ee 0x2ec4ca89ed025a 0x14bc554855d0e1e 0x33cc37d86f70dea))) (q (q (w 0x8d40b180d50682 0x275401d832113d2 0x854751409b8216 0x11f44f186610136) (w 0x58c1a0855d19e6 0xc844f4823501aa 0x3e0c1bd409b8076 0x10dc4f582010e8a)) (q (w 0x18fc59d86750cfe 0x278c1898661042a 0x14bc24e8a970a36 0xf941a782eb08da) (w 0x4b44f680bb132a 0x275419089e90e1e 0x30e04d803b0216 0x15fc3a28f8302ed))))) (q (q (q (q (w 0x2cec2af867513d6 0xec4f68ba50c7e 0x23e20b1c52f025a 0x1c6433d81779e12) (w 0x30944f5839b074a 0x8140a982f119ee 0x2b8428d831302c6 0xd3c4a18499093a)) (q (w 0x27b405d899507ca 0xc844f4870f025a 0x1984061809b0076 0x27542978a9713c6) (w 0xe940bb41638216 0x33dc61289eb0736 0xc4c5ef88f882ef 0x22c0bb82a18346))) (q (q (w 0x54c31b863905e2 0xf941a78943040a 0x2464096803b13da 0x24644a182a082ef) (w 0x27ac0bc83de8543 0xd5c2af8e6f0aee 0x7ec0a286fb0e0a 0xec4f68d8d028e)) (q (w 0x2b8423f852f025a 0x61447c41459286 0x22c24582a1028a 0xec4f683e5069e) (w 0x1c3c0bb8919025a 0x3bc215408b93aa 0xdec09881330402 0x19840b181770116)))) (q (q (q (w 0x10742978a9713c6 0x1c3c05d8995025a 0xec19089e9046a 0x30c04d810b13aa) (w 0x31bc08384928117 0x27a411a808b060e 0x22e01d89430642 0x250c1838c6f1eb5)) (q (w 0x2ee32e817a8137 0x30e045828f11ad 0x27540618c8d13c5 0x22e04588d70ad6) (w 0x30e10f82050035 0x235a083c53115c1 0x18413b412d8ad6 0xfcc4f141458116))) (q (q (w 0x22c0358881166a 0x3dc4ea812d028a 0x80475a8264825b 0xcf45098266828b) (w 0x89413d4147866e 0x269458c82ff066e 0xd2400489a882c7 0x54c4bb4177869e)) (q (w 0x5ee57a899482f3 0x391a0c2c3011309 0x35d20bbc12d02ee 0x51c13241fb845a) (w 0xa3e115806304ef 0xa8619c83f704c1 0x27b44d4827513c5 0x2ec4f142ef93d2)))))) (q (q (q (q (q (w 0xc1e39a874c8177 0xb4a190c7351cb9 0x100c222827905be 0x136c112828685bf) (w 0x13242434287867e 0x1a0404b87750eae 0x8d2193c3b30e9e 0x3a546fb8e9104b2)) (q (w 0x373c6914259806a 0x2b6c2fe84650916 0x26ac33082591a06 0xc1c68083930d36) (w 0x19ec51685490e6a 0x4408e4259902e 0xdc416f411d8016 0xc1e0c0820285bf))) (q (q (w 0x4c2f8867f1805 0x42634d8108867b 0x11413d81810401 0x89420f433f844e) (w 0x3bd40cc43418d46 0x3b120ccc2e50cf6 0x1d4133867b1dfe 0x6660cc811705ca)) (q (w 0x1e21c9c2291c81 0x14c449383ed1776 0x16cc2d182ec87af 0xfce2f289d285db) (w 0x264a1ffc2cf0d69 0x104e4d380910062 0x13cc2768b9907ad 0x29d42f3877905da)))) (q (q (q (w 0x86e3ae811d0436 0x39ba1ebc5151a0d 0x54c080841f9eaa 0x872215c75d023a) (w 0x1b5201ccdaf0072 0x18fa10ec67f05b6 0x2c8403c443782a6 0x4a42e444399c9e)) (q (w 0x1d45708df108ce 0x145c39a85e708a6 0x1ff2094c1dd169e 0x169465c8c6f0d42) (w 0x4742f38e430b6a 0x35445e482a2823b 0x4c05242a38d36 0x1d5421fc00d002e))) (q (q (w 0x1cd42f381210f32 0xcfe19f8260888b 0x5c009800d00f1 0x2c00880a4801b) (w 0x134c0064013802a 0x5e0a882490c62 0x1e6c23e87010a15 0x100c5e283711896)) (q (w 0x982124c7350bce 0xcf422282410862 0x179c601814f0526 0x264441280130a46) (w 0x145c17286d30d46 0x20416c8298829f 0x83c31e4081841e 0x29216cc7190d12))))) (q (q (q (q (w 0x802052c05f00d2 0x1122146c28d0526 0x18920a3c147041a 0x38c3e341818302) (w 0x26e407984488527 0xdec39b82930f8e 0x17ec20a8e9c867b 0xd841be44318e6e)) (q (w 0xdb41158608888b 0xdb41e681808457 0xd9c1be41818766 0xcf61e5833c8767) (w 0x23621e6c36d10b9 0x112630f8e550e52 0xcfc100806900f1 0x3bc50f83b9059e))) (q (q (w 0x54c1bd83cb032a 0x11be1ba813288cf 0x936470824d1205 0x5e2240c08311f5) (w 0x121e115836d1276 0x5400580110631 0xb5c10184468633 0x58c0a382008407)) (q (w 0x11e623c88e08913 0x78c1e082030899 0x376a101c3770f56 0x1c444c6899706b6) (w 0x31bc6238126889b 0x83c31f846508da 0x58c4c3828d0e6a 0x4c2268375051e)))) (q (q (q (w 0xa3e57a80750e6a 0x1f1402b86c31009 0x3b4a02bc0c9021e 0x150c2c7802508c2) (w 0x7c02b40258a82 0x20d43f583db0246 0xc34140802510aa 0x24e437086df17f6)) (q (w 0x704388865d137e 0x27ca00fc3c701ae 0x114200fc01f1f22 0x24e408786df1cfe) (w 0x2a7c1ed81230192 0x1c4400f88150fd2 0x94200fc0d70382 0x59c63b87f50d5a))) (q (q (w 0x2c438c8b9702d2 0x82012c74f0bf6 0x93c26e88550fca 0x37940af86130fe2) (w 0x3ddc4ed83a50b26 0xacc0cd8137004a 0x17ec20a84310162 0x323c3a7801f1716)) (q (w 0x3dd40e080d70c3e 0x7e22280130e22 0xf5a010cf9111b1 0x31d400685f10b56) (w 0x963d0854908aa 0x2bc402bc9f511f6 0x2c4c37087290163 0x2ecc02b40c98026)))))))) (q (q (q (q (q (q (w 0x2a7c49c86df0e52 0x187c0648013102a 0x464222801f0042 0x376c4d5401f889a) (w 0x7e2228711003e 0x7c4f18f911351 0xea00fcaf5051e 0x7e00f80218ace)) (q (w 0x5aa01dc7a30435 0x186c1f78f7701da 0x4c01d8c8f1642 0x4a201dcb4f00ea) (w 0x390c317845314ea 0xec02bc5170f4e 0xee00f85e70026 0xbb2064c14317d1))) (q (q (w 0x474126410f8a92 0xe9c52f411d933e 0x11b410a8c8f0c7e 0x191406083ef107e) (w 0x179c00987111552 0x38f4507412386b6 0xd6c7ba80d70246 0x390c087811c8247)) (q (w 0x67a08ec5e70f4e 0x47442988cd043a 0x390c2c385170026 0x48c57a85e70f4e) (w 0x3de201dc01f0076 0x7c2f3801300ae 0x11143a0411d8076 0xec4d58729023a)))) (q (q (q (w 0x37140a1403b8e22 0xfbc08ec46d093a 0x4c03a8b4f1642 0x48e2b58f750e6a) (w 0x338a02bc5e700ad 0xe2c066882f0442 0xf641788323072a 0xb8456b88cd1186)) (q (w 0x1ca41d3821d033e 0x67402b88d911c2 0x390c3178587021e 0xd6c09185170f4e) (w 0x179c39a80130e22 0xec2b5802d003e 0x233c02b8f78819b 0x7c01d856b019a))) (q (q (w 0x106c4eb401f8026 0x32066c01f0077 0x1d411a8987092a 0x27540668f4109f6) (w 0x7c4eb87290026 0x245c1ec88b28247 0x67c1708ad71326 0x6744ef83a7043a)) (q (w 0x29c44c88d5021e 0x33428b87a700ae 0xd6c39481230bce 0x1cd400f89a713ae) (w 0x1a24040401f8026 0xdb40c089a480af 0x137401e408185f2 0x2bcc0b08106807b))))) (q (q (q (q (w 0xdec09940a794de 0x117c03d40cd80ea 0x126c2d28b7c80f7 0x14640398f7d03c2) (w 0x2c840a241078632 0xdec03a833d02a6 0x30435880a28247 0x89418c85e7147e)) (q (w 0xbe439a836d0672 0x28c1fb82008147 0x1b41b6831902e6 0x8ac32280790422) (w 0x9fc46840a38bce 0x32094c319003e 0xc642da85a5013e 0x27e2f387a71c86))) (q (q (w 0x5cc15082250cb5 0x4de1b682f902a6 0x1c3c19e8d8f141d 0x283a0b0c01f1ef2) (w 0x8438784871c52 0x338400e41678d6e 0x39c45078081191e 0x59c7bb8f1b0b26)) (q (w 0x26fc0b08f750766 0x9cc7bc89e313de 0x7c3c086b70cba 0x3dd200ec0210e1e) (w 0x3bc098416182c2 0x2362077c07506f6 0x3bc074c0e91bb6 0x7c01081610e1e)))) (q (q (q (w 0x2bc637845282cf 0x3344c381f10a36 0x3a403a837b014e 0x840b0870f02ce) (w 0x33600f878103ca 0x1c3c7bc89c713e5 0x376c4fa40e98042 0x5861b380210e1e)) (q (w 0x843878ddb132d 0xd9c723416786ce 0x584723816682d3 0x3e2a0b0c3670042) (w 0x4dc0b0416786ce 0x74074873504fe 0x1e20b5c0cd003e 0x2e00a800b0022))) (q (q (w 0x464f58e71133d 0x561b3838713e9 0x1fc47248cd91a39 0x164408688350fd6) (w 0x23ec6708f1b1236 0xf3400a816713c6 0xd9c0b5825702c2 0x3a413f811b0042)) (q (w 0x7c005801d019a 0x263418a8e46802b 0x28c45f782c082c3 0x3f20b3c59114f6) (w 0x60c25e88470142 0x218c6d08d2d0baa 0x1fc40af813b02ce 0x314089810d0fd6)))))) (q (q (q (q (q (w 0x24444788c010736 0xdb409b817302f2 0x16440a98161079a 0x268c4d689a91366) (w 0x334074827f002a 0x1c3c00f8021003a 0x283a00ac7350016 0x28c7ba83b302e2)) (q (w 0x172200ecc8f0246 0x27c0a98e91130e 0x2862f387a71c86 0x54094801f003a) (w 0x740508f78803b 0x5600f80150252 0x80200ec3b30e81 0x5401d40a3859e))) (q (q (w 0x235472689928077 0x1cd4077813709f6 0x24fc01d827f13be 0x37f2066c015003e) (w 0x8040a282e703e2 0x1d41bd80a7067a 0x29c27d801c814f 0x269c4ea8153019a)) (q (w 0x9fc5c689d70e52 0x5400f893f0076 0x7c01d827f0142 0x51200ac015127e) (w 0x1d0200ec2650096 0xab4133401f971a 0x7cc78587970596 0xee13987a50e9e)))) (q (q (q (w 0x12e00a865d00a9 0x840258af5132d 0x70c77c800c8097 0x9cc3d2874f0d4a) (w 0x29e2f8800c8143 0x1bf4066c4cd0c75 0x189c47685c909a6 0x22644e5814303c6)) (q (w 0x1cd446885e70386 0x12e00a804b0f56 0x58c0a382d70249 0x1d40c2823305ea) (w 0x3a61b8873704e6 0x99a077c2e31cc1 0xb8c03980ef085a 0x1cc0f740ef86e2))) (q (q (w 0x9cc687843d0076 0xee07483710e6e 0x29dc43186df109d 0x323c45d85911712) (w 0x1c3c13980a101de 0xd8402a865d0806 0x2860748f7501ae 0xec7bb892b191d)) (q (w 0x3dd44f183610142 0x5402a80e90cba 0x92201dc0210096 0xec3d58bc508ee) (w 0x80201dc04b002a 0x265a025c2e300e6 0x278a050c7290e56 0x19745078f751ce2))))) (q (q (q (q (w 0x5401d800900aa 0x3a4143817281d3 0x1cd400a803b04e6 0x189c26980cc81d3) (w 0x7ac0a186fd0fc6 0x23440e188ed1396 0x3a43d582030bce 0x21bc00a803b0e6a)) (q (w 0x314a01dc01500aa 0x8d4107800d0be2 0x1cd43d482e51322 0x233454280750402) (w 0x5401d82e5083a 0x135c10040cd8026 0x14bc601820f0cfe 0x26446fb800d0be2))) (q (q (w 0x3a639a87a905ca 0x3360108af50199 0x80413080630481 0x436172827901fb) (w 0x8405089390199 0x1d40c28488819b 0x3a2089c3710e6e 0x33401d83710026)) (q (w 0x53c44c40cd802a 0x1adc06680d10247 0x33600a803b0f52 0x5401d811701d1) (w 0x13ec49c40e98026 0x275c39480e911aa 0x2ada074c0cd13aa 0x49603a81e90d1a)))) (q (q (w 0xec3d4812301d1 0x44c46a40e9802a 0xed44ef88f70506 0xb7c3a6834113aa) (w 0x1cdc201837101a2 0x1adc00980cd01d2 0x5401d87a905ca 0x9f4183810c8027)) (q (w 0xdac1bb87a905ca 0x146c2fa81ee819b 0x30cc3698c97001a 0x136c1ea86a31c4e) (w 0x243d4899101fe 0xddc06683c10aaa 0x5401d801305ca 0x138016))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,3456776130016821883179682374889717299893288964),(4,12953264180),(5,163),(6,14631420108),(7,841863306497648997241446924308),(8,9298167919530025328665),(9,140203169316904),(11,1153051811835936928),(12,100609676443681),(13,792724804889280552),(14,69520577260744911948415016),(15,1135023662249476152),(16,140202765656149),(18,9408979020801029456029),(19,2576175535806559587752570792615984),(21,139646433173529),(22,548888),(23,132506654711860),(24,139103321989303),(25,108313439338637),(26,1974485),(28,633901773011124547591359340585),(30,1961687838644820449342636554425488106048161370531629883417),(31,4685909879624235917343),(33,15099961385),(35,860288144343277592),(37,869295894159302696),(38,15101165747),(39,27381252195),(40,65968618583418611683686311699910221849),(41,693273021504043192437245681669),(42,16107708528),(43,9334899273145271853096),(44,63776814436900834930475153),(45,9408875406115842981921),(46,1143994579432841342),(47,84121834545192),(49,9195020328),(50,1139543211977056444),(52,84121834528808),(54,9195003944),(55,1148557009308008502),(57,9731907624),(58,10268778536),(59,132504305901620),(60,9798992004),(61,69290958676034209611202124917330583604),(62,711654513232584737),(63,3326703931999677916888118722207800),(64,9408978988913782063144),(65,1139537164662710374),(67,1491011),(69,123154429902937),(70,7822104099275181662264),(71,64077754475566205757743129),(72,139103321989175),(73,628947897787250577544389902494),(75,9445881522748867059900),(77,8892339569704993620064),(78,113260906135695),(79,140203907621021),(80,15436529783),(81,8892159402077714448424),(82,689131016530862120),(83,140202699505868),(85,96718751334932021088870425),(86,66800826099900788803485832),(87,72845344625600831278874664),(88,28136750191703114558617061465355394289338008641586),(89,4219246330294658315468693994274948),(91,25388807397082652425232390),(93,126458871324768),(94,846777896021688341),(95,37781219506949420338094105),(96,123708951158946),(97,792708303892570149),(99,93091568007182265675358227),(100,1013430877068460191),(104,123708011634800),(105,93091567993669817861349381),(106,1695903),(110,2576175539736011308926277559689240),(111,88305756529438436896101956550799275827601630277337109),(113,84122639949876),(115,86321663205428),(117,14295285812),(119,58337681383401670097117224),(121,84122639835188),(123,15034130528),(124,86321663090740),(125,1080985970655092893),(126,69520023849412203543560232),(128,626470505813431943620986159156),(130,869299743725125656),(131,1013431972486324264),(132,1148550411633877032),(133,1745049),(135,1148557009375469789),(136,1153060607929073824),(139,106115288473640),(140,876598),(142,135255030825093),(143,103915459944500),(144,1148550411231813822),(146,9445818456957498105896),(147,84122438516868),(149,1040411787265081470),(150,15033172057),(154,14093884496544566468639),(156,127005875183656),(158,13960323208),(159,5111761489676759335294023853383827),(160,9297978751853001449525),(161,15101280465),(162,69520023849405603923410984),(164,15503868039),(166,139654084747470),(168,140752589545632),(169,11073388584),(170,9298240004068071751876),(171,130857387352104),(173,628946386224030563605103943721),(174,120960977428639),(178,8191210140077953032334),(180,562998336295460889),(182,69824894476341),(183,132501352382488),(185,103366374359080),(187,1008890437559910455),(188,828762946682650664),(189,1008906378532290613),(190,72844532887798994326061096),(194,1148524020133732499),(195,9002857882568352759860),(197,127005942538415),(198,126456051449897),(199,1139543212849635536),(200,7822104099273906331701),(201,17047617767),(202,9002839860471919697972),(204,633902076238798204621919821864),(208,1153054010858930349),(216,1085473623739867271),(220,5756068777312087449624),(222,14899790003),(223,693275741697817789794676277265),(230,87421443276945),(234,123709823377553),(235,954848893110493205),(239,940927521831035310835316924436),(243,2535588430354003115126697197215773),(250,1148557009375518910),(251,64876890841141),(252,1153061709319823567),(253,127006882062376),(254,16980394189),(255,127007687573671),(256,828759099466383400),(259,17114652879),(260,1315075283132653572),(261,9002857885867223318580),(262,95118829854760),(263,11611185192),(265,127002720911492),(266,11074052136),(267,9002839868169239298100),(268,11611185204),(273,262474118076930293647676858374),(274,100617059360808),(275,96218475716648),(276,127005338427432),(277,100614374064168),(278,127005875298344),(279,127004801294376),(280,101167352037523),(282,16174915720),(284,860287595594170409),(285,1135023664531472473),(286,1035923583015108649),(287,8302030241950000717958),(288,1035927981531652230),(289,864792845494951977),(290,314474553042879622396837797929),(291,37782916796574631043989524),(297,9298113876332685008950),(298,77077544396099896600879257),(300,77380661434357070962114624),(301,1148557008100139170),(302,1008906928287809577),(303,11363577191111229612061),(304,828759099600830504),(305,864792845495762985),(306,828753601908244520),(307,828759099600601128),(308,1396146124611698710),(309,314473645795067565861780054045),(310,314474552895139031673011953689),(311,311992928758686608703401328670),(312,69825498619960),(314,9408924972110694588512),(315,9076626847212990693416),(317,102266259734690),(319,1148557009374953524),(321,563003283292266521),(322,139101174423664),(323,74356059200793091890380840),(325,891813893571141672),(326,1067454278367510568),(328,1107989974219956276),(329,609140250887782074881512988724),(330,7822239228153448603702),(331,2576158202832953021506340379885600),(334,124826276897675129070723119),(335,37783322674486047780020292),(336,4989940759450500810370859561926696),(337,633902378396466152879324528802),(338,122059079737491),(343,8302021209459294101648),(344,462835199239806348869435394827056459456537),(348,833201118925619224),(351,633898145016013942411003928729),(352,102763306790159455309414420),(354,279803768724218858952743911441),(355,69824693075993),(356,1008927826794635420),(357,106114751782952),(358,127008694124677),(359,132503030849576),(360,172883050861806457100675712488001159561236),(361,9076667380160534003884),(362,596749970605233053198351302801),(363,106114751766568),(364,139103388934184),(365,132503030833192),(366,14647012062339038109700),(369,106114751537192),(370,132504104607784),(371,132503030603816),(373,132505781993605),(374,139103322218702),(375,8264708860154424852544),(378,1148519072331407508),(379,1148550411634467009),(380,12282388532),(381,12550823988),(382,12013690932),(385,74357940935334443680751763),(386,11437260579666835972103),(388,4132561609405778722832),(392,309512818362206001125912772628),(393,1008893187613794337),(394,105565330546713),(395,9408663734190953717904),(397,1080964526083833880),(398,846777896022474804),(399,4132561606655657492524),(400,9408924951215812632733),(401,287221736372633977464543240212),(402,9002857882567748780084),(403,633902378470275652668515172404),(405,14899536007),(406,2393485283571957786742675004956694),(407,33853944744784538091667500),(408,15503991007),(409,63777580441641),(410,37782510914146418796437529),(411,104465954168998),(415,460569311695856328558663598120),(419,940937193163679166728839299104),(427,1085469776657268776),(428,2576153250165031459983562138394644),(430,2352969983477604496554597858672669),(433,84628054292737532555853841),(437,12953509940),(438,101717106917416),(439,101717107744820),(440,106115288719400),(442,101717107744808),(443,106115287646248),(444,292173496603562474858977927190),(445,101715093651496),(446,105563317280792),(447,4259615217133407037070513422980605916079407148),(448,864792843481686057),(449,106390084249004992301891615),(450,8301971694054259572868),(452,1144030863786229849),(454,8264852983588434993207),(455,140754468741339),(456,16175128783),(457,9076883578784056729640),(459,1802453),(460,117108189823000),(462,2352920464969228040671787516952596),(465,314471832996512338944708681748),(472,1153060609002537147),(473,105563317346361),(474,869298643609600157),(475,100065759141941),(476,9002853371271070253108),(477,139100906020916),(478,1139514621251829917),(479,292173496529775498564542390301),(480,106115556941876),(481,563003285439963161),(484,1139543211977195740),(485,2007092),(487,139100905775156),(489,4612235504314862706717),(495,40047212550011432053880776452055957536),(496,1139543211977179300),(499,792320012116377257676275900445),(501,1720444884026351671),(502,950348592085876873),(505,1153054010859290831),(506,828760198508224564),(508,124257967702056),(509,869299742987010207),(510,1085462629093277736),(511,76775681952659249202339880),(512,58337423097458341394489384),(514,5192925804921051605065203113541791),(515,9003029029247045247017),(516,1040455772025577512),(517,860288145685758111),(518,1135007722552475772),(519,77075441242078467832651828),(520,108864805740584),(521,1139534415010627648),(523,105563384610880),(524,8302034746649542385821),(527,1153060609002537124),(532,1040437629076889640),(533,633901773564531379452405776424),(535,1035932929870848134),(538,572025878058803225),(539,129755525840936),(540,132506251894930),(541,138546787024920),(543,119860593524789),(544,8302021225952035725459),(546,105563317280821),(548,69518843001042870689341493),(549,11363757335096324431892),(550,8486367065096313028661),(551,1148518522240155807),(553,114362498097192),(555,9408879915220948369448),(556,1013432525932625950),(557,950348591616016516),(558,828759099600576552),(563,8892060312989568761896),(565,314474553079606472410241867796),(567,824246703007793192),(568,140754603065563),(569,75566055071188231870718099),(570,855785096552177704),(572,8301904111468586385432),(573,48384082116661),(576,1139537164662259740),(578,139654084747410),(584,13288669317),(587,1139543209829220404),(591,940872212921232512895949307908),(595,9335137985368414650420),(600,8302030241949530955840),(605,623994323171112632275012427829),(607,127008761110663),(608,504463086280081412),(610,69827377692728),(613,56631358824473),(620,135255031431375),(621,869298643609600052),(623,4949373464362417805378079053742104),(634,8781650092015765151889),(636,309512818362206003874893307924),(637,116558433886297),(639,1843413),(649,1445725307562344510),(659,1787978535727161362),(665,140754603008207),(667,114362498097297),(670,1032479775274934820228047503413),(675,35062427820024499074736153),(676,140204713058511),(682,139101174472756),(686,1818822),(697,2352999700990719471290941993885716),(700,29319919496377373091422237),(705,38388006954214600514904086),(715,314474552821352054828417941533),(718,2211045119104011747347490360803356),(719,77380144655278989489971345),(727,69824894378009),(741,1135030266232471708),(745,1144046804959764569),(750,311992929939422357805041467422),(758,633897843965317323446612262942),(766,9445818447611515347106),(767,9372053998111913722014),(769,69824693051417),(770,38388006895667805359087654),(776,14899888311),(781,4612082381928203198493),(783,4612122914324849532953),(793,14093884489946423025695),(799,15839297700),(801,1139508573870653492),(802,14899667091),(806,1153060607928557725),(812,123709689479301),(819,9297771570876174303316),(820,8892402629997193773108),(821,11437553313092724842521),(822,846777894210412596),(823,1139543211977179296),(830,134156593717453),(844,1153060609002700976),(846,9335160520960953245874),(858,1144045712428351662),(861,9224385467181551575197),(862,139104395993264),(869,633902075796053849198806286529),(875,572010482681241625),(884,130568490055422470280331314),(887,1022418281489924148),(901,140203236253862),(912,9445872477611964604468),(927,633893309866241387797308178456),(932,1711436585125765173),(937,7822284264151601283133),(939,1139514621251829812),(948,11363757329598631878681),(959,1108012517094359175),(965,126458064961577),(970,1085491219482329172),(992,1022420481855488052),(993,1553778156534546436),(997,87421711704116),(1000,1139542110049198132),(1001,309512818362206001126114238484),(1003,3547445),(1004,3137845),(1009,131956026753228),(1011,3449113),(1012,3514649),(1013,3547417),(1014,17047535735),(1020,3252517),(1026,1783483730447679532),(1027,14499618272979467206722),(1029,1842030525603495980),(1032,72845455256526777952116878),(1035,140204713058492),(1036,2287643992259098345492),(1038,3137847),(1039,15503646772),(1040,3547447),(1041,8892312540409842696256),(1042,1153054011597529264),(1043,1153054010859307168),(1044,140203907670238),(1045,869295895434641567),(1051,9482765964655509372982),(1053,1139542661952815261),(1054,126035018231867610875183154),(1056,980480551227337207140613373983),(1057,140203907670151),(1064,9076897086833690108082),(1074,3514721),(1079,126458065199188),(1080,131955623100457),(1081,16510640326),(1082,1148549860200906950),(1086,314474553264218049226603929629),(1090,37783433354930146722947097),(1095,4686035998006323879967),(1096,126035128930331057606770765),(1097,13758431367),(1099,1153045213423599775),(1100,140754602959008),(1102,531488533408915481),(1103,1148550411231371409),(1114,1085494518890045575),(1151,314471831225602389870454898708),(1166,14295277620),(1173,4612082381927599218717),(1174,314473646274561299195126587417),(1175,1148550411634614448),(1177,954848892909838389),(1178,314471831225602389870454767636),(1179,132506251755653),(1180,64877092053017),(1181,1080950232232017972),(1186,17047142519),(1188,67102135271651103913255057),(1191,11843381719552337100862),(1193,7563894739682481840262),(1195,114852565098911131373150253),(1197,38388006882151508784439321),(1206,1148524020133839001),(1210,1080965076377346100),(1214,563003285439963189),(1215,53332018651189),(1216,8855144304644721787012),(1218,1148524020133937305),(1228,4685909879623765975069),(1239,100615582687284),(1249,127008693805203),(1255,76775681912124103709630517),(1267,117110337642629),(1276,17114579157),(1277,5608481308422950846488),(1287,131956831862838),(1288,64877092315192),(1293,15503991003),(1296,105565330546729),(1297,123709353812127),(1299,17114734823),(1300,9002857885865813893172),(1301,3383607),(1303,9334917227613350330392),(1304,3416445),(1305,2535603292888472296343975930331168),(1311,15167692852),(1312,3383679),(1313,77380587498725151291490356),(1314,1843407),(1316,7084369467407848341557),(1317,38388006706510022328950809),(1319,1067469668241768532),(1320,139104396042404),(1321,117111142899764),(1322,869295893823824008),(1323,6936804515419081547828),(1329,2576175539735826751408600114397213),(1330,134155922079877),(1334,1080985420899664029),(1337,314474552046588804282506936349),(1338,1139534415615549602),(1339,64877092077621),(1341,3416405),(1342,2352999702804366491168061698342932),(1345,21103847425351937794003856275733348372),(1346,833201119059836952),(1348,7084207323526201786392),(1349,1139543212849496240),(1350,16107044928),(1352,6715317451105015078933),(1353,96717644530288698027540505),(1355,1892562),(1357,9335088446319585181724),(1361,132506252222623),(1362,14093884498194169970750),(1364,1818759),(1367,11437377678205419708454),(1369,981901280825409620),(1370,3137857),(1371,132506252263560),(1373,15100797063),(1374,9372080965826292457557),(1378,37782916774056632907137044),(1383,633902378027517747959585759394),(1392,109412279795844),(1396,12544200349672429617172),(1402,5906030645),(1406,13758939272),(1408,3416373),(1413,871547570167862407739535269919),(1416,127008492503172),(1417,64877092151349),(1419,87971467567237),(1420,1148522920622260386),(1421,9297843613625530097688),(1423,725165861937872960),(1424,15100747911),(1425,725163659088871452),(1426,1013431975707672733),(1427,1144046262788145329),(1429,15101116575),(1430,8523409173135913902233),(1432,139104396099809),(1434,1892499),(1436,1153060609002946736),(1440,8892402623948336406704),(1444,14610298723676822274079),(1447,17114603667),(1454,11400650854583918886972),(1455,2535603292888287675761057945911316),(1457,87971199090833),(1459,21104030021515892747557267085877198886),(1462,314456417236916848212670988320),(1464,96716463925153882997776413),(1468,2535603292888287675761057946026020),(1475,100065759207481),(1477,131956831666206),(1478,16913170549),(1480,1157564208629153856),(1481,11843372710703680684092),(1482,2535603292888472287334577115463712),(1483,139102919057565),(1485,76473634987712128386293907),(1486,93696104730989123407880230),(1488,11437553318590417379366),(1491,531478088048377909),(1492,314474552489432276835339001887),(1498,14020097521899197399100),(1499,314474552489270129104798400543),(1500,9408979015304142626978),(1505,2352920464969264934159934936055828),(1510,2535603292888877994092713793224736),(1511,77378373727307818400473245),(1513,4949467541759335415035345249148948),(1514,102763233088753752615854100),(1516,77078356151939224357576866),(1518,959367885968531592),(1519,896305396825923729),(1520,139104395993137),(1524,1013430876397371551),(1526,140203907670182),(1533,93090424309049696622772249),(1535,139103388934308),(1536,864776896871931929),(1537,9408924967160811716770),(1538,2793753),(1539,1085491220154163353),(1542,14020088513050473570349),(1548,8523251547150365376678),(1554,2352920464969264934159934936088608),(1561,1153054011731583152),(1562,6715317487940734992405),(1564,64876890751001),(1568,68010268698597895616839708),(1569,127008694223055),(1572,13289054355),(1580,828754151395762311),(1586,1153045214363123869),(1590,126454038077464),(1591,119860459266210),(1603,1139534415615606868),(1606,1892565),(1607,138554573111420),(1610,314474552895283167754157989920),(1611,1153054011731746992),(1613,1148550411634614491),(1615,17114603718),(1617,1892518),(1624,981897982156128310),(1626,56630754844697),(1627,126456722620457),(1629,64876890726425),(1631,1035947774888738918),(1638,134156593676493),(1641,69826773712952),(1648,9298194926832661831741),(1657,16510574751),(1659,309504657153562302308401053728),(1666,869299739899117598),(1672,1139543211976663193),(1683,7674638256169058181253),(1686,106390084249001693230137369),(1689,6715299436706505596949),(1691,14020088509750529458235),(1692,12544348973408136634435),(1695,2576175539735826751410799204818976),(1700,1148557009375445182),(1702,14020088509750529499195),(1703,1153061709319430303),(1707,9482446177196128600118),(1712,1157494381789184064),(1714,140203907670242),(1717,96718677547955176494858271),(1738,15503851656),(1740,2576175539736011340464119670374431),(1742,123709353599124),(1744,106390084249006641368006681),(1754,1892574),(1757,132504439890055),(1759,8855446074960102162568),(1762,16510623963),(1767,17114554566),(1770,96716463925153882192470033),(1771,8855446084306689687696),(1784,132506252247176),(1791,15973802150),(1793,16510500959),(1794,2576175539735826751410799204630559),(1795,38388006895680449608409117),(1796,17114652831),(1798,16175128801),(1799,531473140246126647),(1802,16510525638),(1804,93091900066591091609247764),(1808,48384216334391),(1810,240186060320566859056284057629),(1812,63777580449847),(1813,140203236540623),(1817,563014831117606968),(1818,9445872500151751557277),(1821,531488533408841753),(1822,46733002727449),(1825,1153054010859307228),(1827,68725382774839),(1834,531478088048451637),(1836,64877696294968),(1844,9445881521099398504670),(1845,96718751334932021088878623),(1847,139104396001444),(1849,531488533610242103),(1850,2535541386516779351824868166516756),(1851,1013431426018943123),(1852,134156258173124),(1856,123709823770784),(1857,1949927),(1864,16174915748),(1865,1098995421160874117),(1877,16980287693),(1883,106389641527147773028409361),(1890,77380624486822979638263982),(1893,5756068766866458976280),(1896,7637744768021773295752),(1902,139654083887145),(1911,50478740777295149074391069),(1918,531488533610160169),(1919,1153054011597119655),(1924,9335151509363181977757),(1926,15347983837391013478448),(1929,8486204891529061244949),(1931,1099002564631011461),(1932,1004404982089474194),(1933,8486204919017993052181),(1934,126458870366249),(1956,8523265057949247439010),(1971,131956831289385),(1978,131956831617048),(1979,131956831649820),(1980,131956831944768),(1981,132505782591621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611882 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a00acaf51339 0x11f403a841108da 0x233201dcca3045e 0x3a601080cd95ea) (w 0x2e6c095821514c9 0xb64006827b0a5e 0x8bc31a81fd0e32 0x27aa07fcca30452)) (q (w 0x187c0bd410d8282 0xec07480ff021a 0x1ccc3c086351c56 0x2bf43f140e98042) (w 0x11f403a8dcf040e 0x44e1168ca2821b 0x2bd44c640e981d2 0x4c00580e90226))) (q (q (w 0x11f464f40e98042 0x4a60a186308247 0x3a6009812301d1 0x7fc1098dcf1ef5) (w 0x1a6c6ff810900ea 0x4de6b2870308fa 0xa8c71585110019 0x1e9c2f38e690dfa)) (q (w 0x20ec2e1413b9936 0x96c5ec80970be2 0x7e40058bb90e32 0x10244cf40978f4a) (w 0x10220a0c635012e 0x5020a3c4570e0a 0x2bd400980e908fa 0x4fc09541418042)))) (q (q (q (w 0xb8c03f8d05121e 0x184c10288b10352 0x1f5c431830f1d6e 0x3c360885514f6) (w 0x328c1178a770dc2 0x23bc12387d30736 0x1c3c3c08d33119a 0xedc495875d00aa)) (q (w 0x434074847d028e 0x50457a85910026 0x11f40a3817b0042 0x3e01080e90026) (w 0x1ea423882f70019 0x35c123407f8d36 0x30cc03f413f86c2 0x1fe172869b0f52))) (q (q (w 0x48c0748013001e 0x38ac07f400f8026 0x3a639987810c6a 0x3c005808100dd) (w 0x8b4115840c80df 0x3c009806f133e 0x117c14f874080df 0xf2c31e86410cea)) (q (w 0x94c387863502a6 0x1d744c689950766 0x8b43858c188103 0x43404082f906da) (w 0x84007801300de 0xc9c238800c80df 0x1ba040c5490f42 0xfe2037c013144e))))) (q (q (q (q (w 0xc543a040ff8c6a 0x46008843a8283 0x51e39580211c1d 0x51c0868141119d) (w 0x1cac010870f0026 0x26a20a0c06f0652 0xca4008414f9ce6 0x46399869b0102)) (q (w 0x51c09b83c3119d 0x1bc007800b0022 0x1cac0a780130282 0x46010870f00de) (w 0x38ac13d83030255 0xf2c33e8a650726 0x1e0431a802f02a6 0x115a037c1090e66))) (q (q (w 0x133c43a408185f2 0xf2c31e86411c56 0x3c23e863502a6 0x4c008807f0026) (w 0x460918012801f 0x43427d400f801e 0x44c009407f8026 0x43657a89928213)) (q (w 0x3c4ea807f0212 0x4ac34d81568257 0x436007810d0026 0x4ac086813709f5) (w 0x48c007801313aa 0x2c074410d8026 0x1cac1a7801f0026 0x275403f81091326)))) (q (q (q (w 0x25c4d340e9801e 0x7c007801301d2 0x23544c983550e56 0x3a44d380090102) (w 0x2754086801300fe 0x4340378011001e 0x3d9a007c00b0026 0x3a008c00f0cc6)) (q (w 0x17342bc40138cc6 0x1fe201825480df 0x342f881bd0d39 0x81c31a871903fa) (w 0x44502873308fa 0xfb46df40818026 0x2cd454b853300b2 0x13e43de80c508fa))) (q (q (w 0x1d74008800b083a 0x24ac48089e90b22 0x84007835f0102 0x254c0ba40598026) (w 0x8dc0068f190112 0x17dc2f882ff078a 0x26140ed8f4912da 0x26c403f8373030a)) (q (w 0x2404008800b00b2 0x3c1af80811256 0x540bf80130042 0x248200ac0130042) (w 0x4c00880151c12 0x5425d8a8c802b 0x4c4f480810eba 0x7f200ac0110246)))))) (q (q (q (q (q (w 0x3cc22d40598c6a 0x184417a86451552 0x47c0c3407f86de 0x24ec52b40818796) (w 0x25e17d88508113 0x544ce881f0021 0x26c41b28e290026 0x4c010870f001e)) (q (w 0x3d9a008c01300aa 0x4c008800f0246 0x4e1e080888023 0x46007801110e1) (w 0x564f581f513c5 0x284789802513e9 0x22639480110016 0x946a4806f11f5))) (q (q (w 0x54513844d13ea 0x84008800b0cc2 0x560078365083a 0x198413f8a2713e9) (w 0x3c0058015004b 0x353a00ac3d90022 0x27d4226891b0f42 0x440078661144e)) (q (w 0x5420e806f8042 0x44007800b004a 0x289c12c89f4802b 0x3584007800b0cc2) (w 0x9600886b70f02 0x2e4c2134015802a 0x6bc2c880a19626 0x278a074c3a70e1e)))) (q (q (q (w 0x3a40088661144e 0x8400a800f06ca 0x84513844c81d3 0x1844383831681e7) (w 0x23ec2fd81c5039a 0x42633088d91236 0xc4a050c3a70141 0x20a2086c19d16c6)) (q (w 0x230a08fc0110bf6 0x3cc084811f021a 0x3a4495841d0022 0xe9c3e980c50c3e) (w 0x3c1b285910142 0x2863878021002a 0x17ec330882913c5 0x28448c8011001e))) (q (q (w 0x289c4cb40a181d2 0x198414888d881d3 0x3ce0078735103e 0x4262138b930e81) (w 0x2c2c1c1803d0c25 0x28c44198869068e 0x1f943f487eb14f6 0x4241d48b4900a2)) (q (w 0x3a4079881f137e 0x1adc1ee81af0cc2 0xd941ec870f0022 0xf608c8591001e) (w 0x103c02481650101 0x17ec227829b047a 0xe7c48d8ce104de 0x64084881f0752))))) (q (q (q (q (w 0xf433080e905f2 0x4400587810232 0x1d7401083d90e1e 0x1644050800f06ca) (w 0x33340064019802a 0x6412e8994807b 0x3a200cc00f0142 0x126008800f0cc2)) (q (w 0x23ec3d481db057d 0x29f2040c9ab11b2 0x6a42c88e750312 0x289c04080d708f6) (w 0xd7c49580490cc2 0x1c3c008800f0016 0x28600488cc8093 0x36841a383831081))) (q (q (w 0x42669c81a900a2 0x26aa050c0a11319 0x1984074836b144e 0x440078049021b) (w 0x26ac19088fa8093 0x24ac3308a271236 0x44007800b06be 0x8400a80190092)) (q (w 0x64008800f021a 0x26a413a8f1c802b 0x440078019002a 0x152419380a6802b) (w 0x6639a87a11a92 0x843878efd001d 0xf200ac0150e56 0x1e6437686fd0eaa)))) (q (q (q (w 0x4843d387350bce 0xf6400a803d8022 0x2fb44218238802b 0x1e9c0878e428093) (w 0xe9c78640a78bce 0xe6c5e1410d8a7a 0x27d404481af102e 0x1c3c008810d00de)) (q (w 0xd9420e8021002a 0x1b84007866113c6 0x137424f85dc80df 0x14fc08480530c26) (w 0x1f9c43289570c1a 0x164453d8a311122 0x27d441788311066 0x3cc00c805b1526))) (q (q (w 0x1e0436e86df00de 0x5438786b70016 0x4407483650042 0x19844df89e30232) (w 0x843878741001e 0x4200cc00f06ca 0x6600c8053944e 0x27d2037c10d0161)) (q (w 0xf2c10c807700f6 0x2c04037827f05f2 0x10943a0882f0dc2 0x2c4f1891b035e) (w 0x198400a870f0022 0x289c00783650042 0x3a400c84151632 0x3c33080110016))))))) (q (q (q (q (q (q (w 0x6fc60282c0802b 0x167c3a088bb0dbe 0x20406b83350736 0x941af892b11f6) (w 0x26ac3d4840306d6 0x1e0417780e9144e 0x1c3c00886b70016 0x66010800f0cc2)) (q (w 0x1c3c0108333002a 0x19c49b4015801e 0x191421c807903da 0x226406884151552) (w 0x1adc4cb85e7013e 0x443d3800f0cc2 0x2b3a012c015007a 0x1a6c64d80490286))) (q (q (w 0x1e9c007800b004a 0x9600a803d0022 0x2362033cb4f0871 0x198438780671c76) (w 0x5400780430022 0xca402480250e56 0x3c00a803d004a 0x2f7c29b40158022)) (q (w 0x349c04a8078804b 0x1f2c0e389491022 0x144402403d8a36 0xe8469b40499ad6) (w 0x19e3d0869880a3 0x24ac224802511f5 0x353418f875e804b 0x1b7c36e8a311122)))) (q (q (q (w 0x12401e891a80df 0x1fc12388d91e36 0x183426e85cd0612 0x20bc3f288630c26) (w 0xad400886b70016 0xaf415b89bf13de 0x5400782c31176 0x1d0201ec05b0b22)) (q (w 0x1262c8870f00de 0x27d402480250079 0xaf445d851b00ce 0x278c4cb82c3056e) (w 0x2c330824b0032 0xad400886b7001e 0x3c1998021002a 0x6602980210e1e))) (q (q (w 0x27d2010c3a716f1 0x3c3308053014e 0x2b12012c0190022 0x3c6c2c386750ad6) (w 0x27c721882511b2 0x198409d88bb113e 0x1e9c15a800b0bce 0x9400c80430022)) (q (w 0x9600a800f0586 0x4400a82b5125d 0x684601403d8032 0x179c01e86611356) (w 0xad400c87a7004a 0x44007800b002a 0x198451389d6802b 0x3e00a8011001e))))) (q (q (q (q (w 0x461ad83491319 0x3a00ac9f9001d 0x2f7457040198216 0xdd403a89e70ac2) (w 0x29b47bb40258a52 0xf66478283072e 0x80200dc1530035 0x14e0368049842a)) (q (w 0x49a02dc2dd04d1 0x3aac470406781ea 0x3dd423e815480df 0x3c085806e80ef) (w 0x542fb85f1001a 0x64231807680df 0x17dc2f8800d001e 0xd4037875d002a))) (q (q (w 0xd401e4019801e 0x340078eab191a 0x6400a85f70be2 0x294c5708e148033) (w 0x1cd400c891d08c6 0x17dc2f8800d001e 0x179c07b800b002a 0x31a00ac00f002a)) (q (w 0x1ebc0cc40198412 0xb2c169403d8016 0x1cf4082844305ae 0x233c0ce8a85119a) (w 0x1de107820080df 0x389203dc7271ca9 0x24e41d286e10dbe 0x206179839c80ff)))) (q (q (q (w 0x33da044c1c50265 0xc8c1f1873101be 0x1c541d382f1068a 0x9ec17f833a812b) (w 0x236204fc00b0816 0xac2053c8fb01e2 0x2c631a87170cf6 0x19ec33e8f090019)) (q (w 0x37e0ec8b62818f 0x15a041c08313c5 0x253c211405787a2 0x3c628b8be881d3) (w 0x1aea079ca411549 0x3d62978dc50dea 0x278207bcb1b11a9 0x7242004105957a))) (q (q (w 0x1e4593845c8213 0x12fc11886530906 0x1cf431a822d0812 0x43e76588d4821b) (w 0x27a064c0f50191 0x1cf408482d70596 0x2d7470c40f586e2 0x83414c41098e2a)) (q (w 0xc041698079010a 0x11d419b833b044a 0x32042c3710e7a 0x34c260411999e6) (w 0x1504574875f0dce 0x1c5c5808a7b1462 0x1c5c53d8bd501ae 0x371400640d381ae)))))) (q (q (q (q (q (w 0x2c13d411f948a 0x48e00583fa8243 0xef2093c00b179d 0x2c26d412b8016) (w 0x4ee00583b4826f 0x31ba0a0c00b0ead 0x2c58841478016 0x5560058b2c829f)) (q (w 0x290a0abc00b1c69 0x2c060415f8016 0x58600585fc8183 0x10120b1c00b07d9) (w 0x2c1c241658016 0x5ae005849682cf 0x4020b8c00b14e9 0x2c57041018016))) (q (q (w 0x5ee005846682eb 0x5f2077c00b01dd 0x2c1ab417d8016 0x60e005833e8303) (w 0xa820c2c00b050d 0x2c01241878016 0x9623e82cc8017 0x626146820f0c7d)) (q (w 0xbc406580d90009 0x20843eb844b000b 0x2d9c0d188950442 0xe941f28597176a) (w 0x1c54398834505e2 0x1a1416d86ce8197 0x5f4112809f0d6a 0x1cf406a807506ea)))) (q (q (q (w 0x3a44035815a81b3 0x24c54b415b846a 0x111a049c47d0e72 0x384052417d8246) (w 0x114a052c133025e 0x5f20ccc50308ee 0x5f609381c905ae 0x246a0cfc3a507cd)) (q (w 0x6864f189971446 0x6be4cb824513e9 0x27dc4eb80dd13e9 0x2ed42ce8760837b) (w 0xb2c09d41c38e8a 0x19a093c12702fa 0xd14235406781ca 0x1c542cc81e681cb))) (q (q (w 0x4963d981248277 0x5f62108ab51549 0x320e6c10b11b1 0x18c03c41d98a0a) (w 0x88c02d41e180da 0x16e1948087100a 0x277a0f2c3050445 0xc44d041e78826)) (q (w 0x24447040318122 0x544d0409188f2 0x7be00a89f683d7 0x32058c7190161) (w 0x5450441f38bbe 0x1d242ce805083eb 0x5449240518e22 0x7f600a89b483f3))))) (q (q (q (q (w 0x28020ffc01513d9 0x544e84203802a 0x39e41768038840f 0x18d4528867b0e32) (w 0x23ea01cc7ad0722 0x2752104c9f50106 0xc44f641e783ce 0x782018c1f5002a)) (q (w 0xcc42ad849b0a62 0x11f439c8a1b0286 0xf940f28ba0841b 0x83e27f89d683cb) (w 0x4b42b584591b69 0x13fc11d42118ada 0x8663d68110842b 0x277210dc015140d))) (q (q (w 0x32344db421d89fe 0x26fc103872703ee 0x81e0fd899283ef 0x83a111cc490909) (w 0x15b42b5812d041a 0xac57a422d8b5e 0x8c61168015045f 0x11f411881fb03d5)) (q (w 0x4b2116c22d03de 0x83e2b6856b041e 0x15ac09684ff040d 0x4b2118c47d0ada) (w 0x7d4669856d042a 0x8ce1078af4842b 0x198c27f803913b9 0x1d04163856d025a)))) (q (q (q (w 0x8cc39583610e22 0xe600a822f045a 0x31a0ecc50f03b1 0x59a063c7190722) (w 0x264c0a1865900b2 0x83c23e84ff1436 0x16bc2b6856b025a 0x198c14240598072)) (q (w 0x83e0f58015136a 0x29ec33180b10435 0x2c61b087e51602 0x31a03fc36100fd) (w 0x198c10d818b0256 0x32344f0807f120a 0x5401581ef03d6 0x17455b8edc80ff))) (q (q (w 0x22fc03f89ed1892 0x278406b80b106c6 0x83c20e8381191a 0x7bc01581eb08fa) (w 0xe400a822d00b2 0xe61b08711042a 0x4b449c40598996 0x1fe39484ff00bb)) (q (w 0xd8403f82c703cd 0xc601881fc80ff 0xffc0c7407f80fe 0x264c28b86bd0182) (w 0x24e4096821d09fe 0x1c441d281b3126a 0x16403f87290c8e 0x1fe01c865d0f02)))))))) (q (q (q (q (q (q (q (w 0x1fa058c0bb13a9 0xb3c0ab407f819e 0x1fc27f88f70d7a 0x191c058821d0f5a) (w 0xb1c01c865d00b2 0x13fc4db407f86c2 0xe4330807e8177 0x27b427f89e080ff)) (q (w 0x1fc65d80c7802a 0xe601c872900b2 0x277a03fcd2700f1 0xe402c89eb09fe) (w 0x1fa02cc361058e 0x1fe0e982e90362 0xe601c805903e9 0x55e2b68059886a))) (q (q (w 0x391a0c5c0151209 0x63e2b6803906c2 0x63c0d8c11303d5 0x27820abc15703de) (w 0x146c03f418f801e 0x15b465a815680ff 0x17a432c814e82af 0x3c4f68a1b08fa)) (q (w 0x7bc0fc80c70a6a 0x1660ab805903a7 0x149c000800300b5 0x202c402804f0dd2) (w 0x28ac520829d07d6 0x1f5c33b86b90b1a 0x1da44428109101e 0x1c9c1b08711075e)))) (q (q (q (w 0x3ea001c2f10e8a 0x23ec48d89d70bd2 0x3ee4e1848480b7 0x1adc02d84ff122e) (w 0x16e2b58157025a 0x15ac01c87810006 0x8c40d089d68007 0x1642b581d30006)) (q (w 0x2a8c48b400382ae 0x4b427f856b134e 0x2a340d0c1570213 0x2a32001c0590006) (w 0x33c02c81a100b6 0x55c0e987810006 0x7e455189ec8007 0x42421a801503fa))) (q (q (w 0xe4001865d151a 0xb1c4ec400382ae 0x27941b0820309fe 0x62001c1570006) (w 0x1fe441e85270002 0x1444058805009e 0x228460682c7026a 0x17642ed8b011462)) (q (w 0x256c05f881b1042 0x1c4417883f10cd6 0x63a2872706c2 0x664f181131329) (w 0x13fc4eb847d040d 0xd840008019058e 0x7dc00181570072 0x13e1728b408003))))) (q (q (q (q (w 0x13c028c20d1355 0x2a9409686910a2e 0x19ac41088a10e82 0x1c9c1b0871107e2) (w 0x16e27f899280b3 0x3444cb82310989 0x2a3402c801900a2 0x55c01c83610002)) (q (w 0x1c9c02e40018006 0x14627f89a68033 0xb1c5528691009e 0xfc433588211142) (w 0x16628b872706c2 0x14602d80d100a1 0x2a3400c8059058e 0xe41b080010cba))) (q (q (w 0x31a000c00302ae 0xd84388872b1c76 0x1d02001c1b102ae 0x1ca400a80198056) (w 0x1c44000800303de 0x15ac4ec400186c2 0x279410184ff098a 0x55c01c83610002)) (q (w 0x17642ed81c28003 0x20bc33280e91462 0x69c055826d07d2 0x35c1d383610e22) (w 0xe3a28727019e 0x1cf40e58b25023d 0x23dc22c89171326 0x17627f8059811e)))) (q (q (q (w 0x35c05d8003019e 0x2fe01c81570002 0x2fc0c58d9d031d 0x2fe06780d7018a) (w 0x2fc09684c503fd 0x2fe0ab803906c2 0x15ac51880bb0385 0x20bc33285d90bb6)) (q (w 0x2ac136835902da 0x31e1d383610e22 0xdfa02ec60300ba 0x29045808a3103be) (w 0x20bc26180810bb2 0xfa41ac8e05105a 0xd8438880ab04da 0x6cc3a28727074e))) (q (q (w 0x78408e80788103 0x116439e86451552 0x6cc49a805b09fe 0x17404083a70e22) (w 0x2fc30180bb02ae 0x1312000c0390002 0x55c1b08001025a 0x21cc20440018072)) (q (w 0x1cf449c87ed08fa 0xe244f08e3d03d6 0x40ff84ff001e 0x2a32000c36102ae) (w 0x8443c5405d8cc6 0x186a055c7271272 0x20405540bf8ad6 0x20606780bf0176)))))) (q (q (q (q (q (w 0x2ec02c8003018d 0xe30080810c06 0x269c48b8aa300b9 0x15ac49540598006) (w 0x11f4111405d86c2 0x16c35b865d13ae 0x17402c8a4b00a2 0x16202dc0030f02)) (q (w 0x427f8361058e 0x198c02840598072 0x1ecc41340518006 0x256c2e68663151a) (w 0x269c47b81e300a2 0x26aa001c00300b6 0x16e33080519c1a 0xd8402c82c70005))) (q (q (w 0xe27f80390002 0x131402cc56d0259 0xe41b0800300bb 0x15ac01a818e8007) (w 0x38343f640818436 0x86c01a800f1272 0x433180030102 0x2ae01a821a8103)) (q (w 0x17cc1028e910019 0x1fc3eb82a517f6 0x11f41c888bf10aa 0x1b7c3f681bf0582) (w 0x34c49c87e50dc2 0x2bd41d681fd03d6 0x41406b83350c3e 0x7e4055800f13c2)))) (q (q (q (w 0xa0c0c5875d06c2 0x1754184407f8436 0x218c53e81bf1a5a 0x24e406986df0fca) (w 0x35c19a813f075a 0x2ac00789e1020a 0xd84388807f0352 0x7fc02c86630eba)) (q (w 0xc00080390102 0x1cf4748811e8003 0xf4c5af88cd040a 0x1c4446081d7021e) (w 0x235400a88e30e8a 0x4551837d09fe 0x16940a3855c8007 0xc0e5841901e2))) (q (q (w 0x3812001c5170bd2 0x344467837d00fa 0x230408783d3119a 0x230c46a87450e22) (w 0x77c19740398002 0x14ec2ed8b011462 0x3a441784c30b16 0x1c447358bcd1c0a)) (q (w 0xfa41ad87450e4e 0x8d42f281f280b3 0x16203fc073020e 0x1fc4518b130356) (w 0x230c46a8727005a 0x13fc46f80030072 0x206000801511c6 0x1ecc0f181510e7d))))) (q (q (q (q (w 0xe404088cf0157 0x13fc00a88e30006 0xe00088df0a2e 0xebc46780ab1181) (w 0x237c28b8003074e 0x38cc0b740038002 0x238c46f872706b6 0x400188d7002a)) (q (w 0x80418081e08073 0xd0c1db82051056 0x13ec0eb8e330622 0x23042ca803511aa) (w 0x400a88e30e4e 0x25f40b7408185ca 0x237c04080f5119a 0xe4467800311ae))) (q (q (w 0x41cc40818002 0x11c07788a28157 0x381c1db81ad1182 0x3dc27d82711466) (w 0x230c2eb80ab11aa 0x1c4401c88cf0102 0x5447187450eba 0xe6000800311ae)) (q (w 0x233c46180f50199 0x13ec1d788c1074e 0x235c46f8039006a 0x212040c0010006) (w 0x1bc0238c950cea 0x175c1388349076e 0xd446a84fb0102 0xebc46788c105ca)))) (q (q (q (w 0x235c01c839b074e 0x237c00a88e30006 0x30446640038002 0x75c1e488ff05da) (w 0x238c388864d0bd2 0xad43d684ff002a 0x44201cc0010d7a 0x75c0f68a830b9a)) (q (w 0xfa41be84ff0e22 0x5447188cf1186 0x194006406f8002 0xe3c2db812b07e6) (w 0xe403740658f5a 0xb9c03288c1074a 0x1af446782b5059e 0x447080910f5a))) (q (q (w 0x1c9c01a81908073 0x446b801511c6 0x446f80030072 0x1be27d8cd280cb) (w 0x235c4718711006a 0xa141db88df0072 0xc4708065119e 0x3dd2001c001002a)) (q (w 0x435b801501f6 0x196388806e8073 0x1adc0008c8d1ee9 0xe446b80650006) (w 0x4001801511c6 0xedc2148f748073 0x1adc0008039088a 0x310c0a640398006))))))) (q (q (q (q (q (q (w 0x50c6ca81e10a62 0xc35b80151436 0x400186b71eea 0x11f40fd88cc80cb) (w 0x20745ce406f8002 0x328c348821f0c66 0x1bc1f887271d06 0xe4461806511ae)) (q (w 0x3dd4000801511c6 0xe600080030d6e 0xedc7ba80150219 0xc35b80390686) (w 0x383463640038002 0x1ad201cc0010006 0x237a032c0c1054e 0xc33180010072))) (q (q (w 0x136201cc00111ae 0x1ce40a684850a62 0x237c01a808c80df 0x1c9c001835f0072) (w 0x1c44000801511c6 0x4e4000c0030cc6 0x47c0a1813c8007 0x1cf401cc0751b8a)) (q (w 0xe000800313c6 0x11ca040c03b0001 0x2f844fa4085847e 0x3c4c1d2813b11fe) (w 0x177c37a808511f6 0x26ac006845f023e 0x8d44eb8df10936 0x49459084390332)))) (q (q (q (w 0x1c4408580750a2e 0x27cc4cb83490002 0xc04089e303de 0x1afc1f581e4811b) (w 0x23fc5158a410576 0x36c1d2880f0746 0x2922048c71104be 0x23ec07281dd018a)) (q (w 0x27bc20e80910412 0x265c1a481ef13c6 0x408589d70006 0x4ca001c081011a) (w 0xc7bc81e9022e 0x1adc04089e300ea 0x292001c001011a 0x2046c001022e))) (q (q (w 0x2dc18640918216 0x408d87110616 0x1045158004814b 0xde45b68935105a) (w 0x6ec1d28999033e 0x408d802d0e22 0xf9439582f106b6 0x1060ed808c800b)) (q (w 0x2d9a046c0d50231 0x1d1438880210186 0x861d382f10692 0x2c5c22980e102e9) (w 0x28140ee85171492 0x2aca055c0011206 0x1c6411a81991e12 0x277c47b8a4f13ba))))) (q (q (q (q (w 0x197400080750122 0x27d454d89d6816f 0xfc1cd8271016e 0x2aca01fc0810002) (w 0x27745cb80d5046a 0x395448b89df11ee 0x432e80750122 0xfc04080150fda)) (q (w 0x5d457e40b7800a 0x2c5c5248cbf01c2 0x7145cb807501aa 0x2dc4fa891b11f6) (w 0x2040008005007e 0x2ac4f5403f8022 0x2c4a055c0030cba 0x20400a87ed0116))) (q (q (w 0x292205bc00100ea 0x2c840008b171302 0x2ee00081dd1a22 0x8d41c7814708a5) (w 0x2ec48087ad0a2e 0x197403a80ab016e 0x2ee000803f0006 0x36c01187c30add)) (q (w 0x30941108115126a 0x5b41df832d0346 0xb438880bb074a 0x543f680010236) (w 0xf9417880110102 0x26a011c03f0006 0x27a448c8235172e 0x324490409b91f2)))) (q (q (q (w 0x3c205dc5b71a22 0x23944808b2b02e2 0x1d4055809b0176 0x459180030cba) (w 0x2d41fe80328137 0x110415782b5085e 0x36c0e8800d11fe 0x2c8428b81991be2)) (q (w 0x199c49189cf0872 0x20438889eb191e 0x564001865d002a 0xce0008075074a) (w 0x87422c81d10431 0x752055c4ff122e 0x248445e8a4505da 0x23fc0db82b50d7a))) (q (q (w 0x2dc05580db126a 0x197438880010066 0x8c04d83a50006 0x1fb472a4023807e) (w 0x42c4c98033802a 0xe3a01fc0010102 0x32c401f8995106e 0x197403a82350332)) (q (w 0x8c4cb899f141e 0x2e9a011c0810002 0x20420b80150fda 0x2e441c7403f8002) (w 0x8d4006803f1352 0x26cc7bc80750332 0x4404080010046 0x2a943ec80a48047)))))) (q (q (q (q (q (w 0xe9c110864b0b06 0x201fc3e505e2 0x23ec05381c51492 0x1401f81bd1236) (w 0x1c4406e8605111e 0x543f680010236 0x8c3ae80110102 0x1d40458af4807f)) (q (w 0x1fc45b408b8002 0x87404a88f70356 0x25627f80010236 0x18a42ac89cf023d) (w 0x54040851708a6 0x4a204dc00103ba 0x77404d87b718ca 0x26e3ae80150002))) (q (q (w 0x340ce85df0c51 0x66428b823500b2 0x161c04d890115ea 0x25401382b50042) (w 0x46c01680750116 0x4001865d074e 0x20b432580f280b3 0x1fb402c8b71077e)) (q (w 0xf941d38081002a 0x8fc07840598006 0x8745548b2b01aa 0x13fc22c891711ee) (w 0x177c11a843e812b 0x403a85171882 0x3194480409b9d02 0x1edc49088970bda)))) (q (q (q (w 0xad401085870136 0xb45918095004e 0x19743ae80150236 0x22c00080750006) (w 0x3c42c380ca8043 0x245c10e89d903a2 0x22c27f802107a6 0x1d14000811b005a)) (q (w 0xfc02c80030cba 0x23ba010c0230022 0x157c09d86f5010a 0x37c42ef845308be) (w 0x265421c8b210a2e 0x264c6588e550a5e 0x1d408582350332 0x1fb40008021141e))) (q (q (w 0x8c0088081002a 0x9e4bf898c8043 0x145c2ef84b10c51 0x23c401389a9163e) (w 0x105c11a83d31046 0x26347bc80750332 0x401187450042 0x20401940218102)) (q (w 0x7d417683c88047 0x1bd4042818b0276 0x177c229845f0abe 0x10e459085171be2) (w 0x34297802303fe 0x86c4f082350332 0x7f432e810b00ea 0x4008802113ee))))) (q (q (q (q (w 0x4c2008c0150102 0x87c1028819018a 0x2a3417282670402 0x1d408b841d0cba) (w 0x2010c3f10002 0x15e44eb40238082 0x175c01088fb0122 0x8601183490102)) (q (w 0x1ebc7628eff04cd 0x248c5c5867b05ca 0x20403a8a550042 0x440008117002a) (w 0x99c1728f768043 0x2edc2eb821f10fa 0xbc4000811707e2 0x543f683490046))) (q (q (w 0x42c48b40278102 0x45c03a8a55004e 0xd2453b85670002 0x8404080150fda) (w 0x24ac0fa40218022 0x8c01e85d30316 0x1974085821b13c2 0x204000802113ee)) (q (w 0x861a48011002a 0x8041338eef0161 0x45c0408075024a 0x197454682e50002) (w 0xe32013c41d0006 0x9c47c402d94aa 0x107432e8a8d024a 0xb400080030046)))) (q (q (q (w 0x19745468075024a 0xc0008117083a 0x19740928a8c804f 0x84001802703fe) (w 0xe008841d0002 0x267c6ab86911671 0x6942eb8e0705a2 0x2a444778295121e)) (q (w 0x264c0118a550ace 0x283c085807505ca 0x10743f687110cba 0x26840008011022e) (w 0x2040018997002a 0x26540928a0e8043 0x400880030042 0x1ec47b40038102))) (q (q (w 0x143406c401191e2 0xa2a010c73d011a 0x3840768a8902ea 0x1d409883290236) (w 0x8e001800106ea 0x9e02480770165 0x664173851b013a 0x7c44cc8f79046a)) (q (w 0x8c040817f0022 0x1d413b846f0016 0xc39e800106ea 0x146c05780268017) (w 0x8404e81f105ce 0x8c00a80810332 0xdd403a827708de 0x46001873d0002))))))))) (q (q (q (q (q (q (q (q (w 0x27c04684650311 0x89400580111716 0xdd4040807504ee 0x2e00080030e7a) (w 0x2c4d4812d02d9 0x1cf401c80008017 0x2e00580118006 0x86c4f685d31625)) (q (w 0x27dc0fe865d0022 0x20400a87ed0016 0xb4c16b80768017 0xdd403a8277044a) (w 0x2c00080030e7a 0x2e03080008007 0x734008c27113ad 0x17fc39c89e313ee))) (q (q (w 0x11fc2ae849b09ca 0x198400a835f0236 0x8600580010006 0x46c29481490399) (w 0x8e00080030cc2 0x24cc0ee81c50041 0x2c09981310046 0x6bc4fb40238002)) (q (w 0x9e00186610cc6 0x9c016c47d0921 0x444fb4033802a 0xc1af801193c6) (w 0x198400a802d0073 0x14a4749402d8006 0x4019802d0e36 0x90c0988000805b)))) (q (q (q (w 0x73401c40338006 0x1ac03c8b35007b 0x198400a80010236 0xd74240403f8006) (w 0x9c0ce83e90586 0x27dc4cb88bb13ae 0x1e459a812f1236 0x427f807100d6)) (q (w 0xc33080150e22 0x90c0198023007e 0x1447d40338006 0x544f189f7132e) (w 0x1ac59a8078800b 0x7440e280050083 0x40198131025e 0xc12180230cc2))) (q (q (w 0xe401682128067 0x19c3308015007e 0xc12180230066 0x94109402d8002) (w 0xe940d18bc2804b 0x20c47d83e905e2 0x246c4fb8997004e 0xc330835f0e22)) (q (w 0x9602080248073 0x401686010072 0xc1218023002a 0x232016c033018a) (w 0x1439c847d15fa 0xc33080010112 0x1e407080048073 0x401c80290082))))) (q (q (q (q (w 0x1601180030cc2 0x27cc01381710cdd 0x140e88b2b02aa 0x540008033005a) (w 0xc12186610cc6 0x408d803c800b 0x17fa011c0030cc2 0x11f46da849b09ca)) (q (w 0x54010803f0046 0x2e00588928043 0x94011c15b13e5 0x198c00a811f0016) (w 0x439e80030cc2 0x198c0118000804f 0x2bf2011c0030cc2 0x2c011804108fa))) (q (q (w 0x540138021011a 0x1600280010e7a 0x19844d580150125 0xc33189b100b6) (w 0x1bc4666400b800a 0x1ce4005808d152e 0x144d889ab0c6a 0x1600186630cc2)) (q (w 0x53c2ff84f11d05 0x1e23e8739000e 0x5c36588b50049 0x301c3d985170bca) (w 0x24c008400b83d2 0x198402a800b0122 0xc1af80010cc6 0x592005c005002a)))) (q (q (q (w 0x12340cb8a550866 0x157403c84070296 0x1bdc2f98f171552 0x56c046800d0dd6) (w 0x140e780150006 0x154000800b01aa 0xe00280030cc6 0x2a5c046816315f9)) (q (w 0xc39c8b3508fa 0x25c000c0010016 0x18c24c40038242 0x423480eb08fe) (w 0x2e1658120800b 0x3ac39c86350efd 0x198c33089f308d2 0x1600280350002))) (q (q (w 0x46000815307c1 0x5600083bb0761 0x18f200bc3b90241 0x13ec71040218f82) (w 0xd0c1bd88cd11aa 0x15ca011c001000a 0x13ec4fd84f70e1e 0x1f440718a8b11aa)) (q (w 0xb3c0c1826100f2 0x5041dd80c5006e 0x10dc3e086ef08be 0x54c002867b1cde) (w 0x5740f840258002 0x346dd818118b2 0x741008265028a 0x66401d80751d22)))))) (q (q (q (q (q (w 0x9e000817b02a6 0xb603c80690289 0x9e0bd85cb004d 0x4300841d000a) (w 0x238c5c384c48067 0x10ec002803309f6 0x3c0008023004a 0x2a46eb4025800a)) (q (w 0x74195849b15fa 0x25d4016820104ca 0xf2c0ca803b00ea 0x8c00ec00102a6) (w 0x2842011c601004a 0x13ec0078b87128a 0x8e002802311aa 0x28fc046800700f1))) (q (q (w 0x18d439c867d166a 0x1e2a003c0010796 0x3c00380259cb2 0x3c4a28601000a) (w 0x10740118a21000a 0x3c0c980248067 0x25140118a21000a 0x10740198005001e)) (q (w 0x1400480268047 0x5ac51740258002 0x17340cd40278002 0x9ac51988c30067) (w 0x6e415482ab0172 0xf0409b82171182 0x78426f82fd0736 0x12c100826100c6)))) (q (q (q (w 0x13ec07b88cf05ca 0x10ec5c680250e8a 0x180400283cb004e 0x415c81530142) (w 0x7f400488e2804b 0x3c01280278002 0x38cc4d34025800a 0x400283530012)) (q (w 0xd471988d4806b 0x41a980050876 0x240038cb6806b 0x4002800f0c02) (w 0x1c0b588ce800f 0x3c4a28001006a 0x40508025000a 0x180415c801c800f))) (q (q (w 0x1c3c2b38efd0002 0x25140508009134e 0x8c0038005001e 0x2f45e940258002) (w 0x3dd45ca86350736 0x2ea446181270372 0x10ec3da80f70e8a 0x13ec00786010796)) (q (w 0x13f400288d50e1e 0x237c0a9804b1146 0x89c13240358002 0x28fc0f080790242) (w 0x1f0417e82fb05b2 0xf2c01a85550416 0x28415c800102a6 0x233c003800f004e))))) (q (q (q (q (w 0x400280250046 0x235427d870f1dfa 0x140078945004a 0x1e00080230142) (w 0x1f0402f80a30281 0x6545288e6f005a 0x8e00081530796 0xf2c144828d0041)) (q (w 0x8600081530402 0x2abc36c864b1259 0x23dc4168a2b0e82 0x7041cd83cf0846) (w 0x278404789df07ca 0xa5a012c001001e 0x943be85871c06 0x275c37b86fd0e06))) (q (q (w 0x277c5278a511cde 0xf2c4f0808f07ca 0x1adc0e08005001e 0x15b4508800102a6) (w 0x264c16381ea804b 0x3c4a28025006b 0x1c08d8b87000a 0x941c8878a804b)) (q (w 0xc0064037800a 0xbc741867d0d3e 0x19844eb86350e72 0x1401283cb006e) (w 0x25142b68a110002 0x46c0028b87001e 0x8a40af4003800e 0x275c31a8ca317fe)))) (q (q (q (w 0x180420e87bb0cba 0x278404789df13ba 0x40a98005001e 0x2b41538016801b) (w 0x76427a80991da2 0x16fc02b81c7028e 0x54c1e58b971076 0x21ba00bc00100e6)) (q (w 0x173400b82c9029a 0x161c1628297116e 0x7042b68601001a 0x23c4ef83e513ba) (w 0x3c4f086d7122e 0x144ee8663000a 0xc01a856d1422 0x2514003811b170e))) (q (q (w 0x277a001c005001e 0x5e1aa800d9c8e 0x5c0008005094d 0xd545088005134e) (w 0x3c4a280070ada 0x1e200bc003000a 0x41e08a290cda 0x28cc019890e804b)) (q (w 0x2e40da87451b32 0xe6c01481030556 0x1f0437780fd085e 0x23bc61a8bd30c6a) (w 0x9841008045004a 0xf2c0a9837705ca 0x264c003856d0236 0x267c3a2800504a6))))))) (q (q (q (q (q (q (w 0xda416340298002 0x268400380290067 0x1c3c001898d001e 0x5ac00280171326) (w 0x40018017131a 0x7240298102802f 0x48c09082cb0886 0xbf418e811b000a)) (q (w 0xf2c0a9820b05f6 0x1f0416c800106ee 0x54c1bb800d0aaa 0x1b5c48b83550ada) (w 0x4002800f13c2 0x144ee89a70cc6 0x284400380170006 0x2514003856d06aa))) (q (q (w 0x2a006c005001e 0x18c17d82010042 0xf2c1e080130416 0x2e000837702a6) (w 0x151c22f80ff141d 0x22c427e800b11de 0x26740a983770096 0xc4c68017000e)) (q (w 0x1400689930e1e 0x264c4d080330002 0x14003800f001a 0x80403180248007) (w 0x54c1e582e506ee 0x19840bd40078002 0x2e000800511aa 0x201c3a088570add)))) (q (q (q (w 0x298c34a858d0b36 0x1d4c10082b502fa 0xb421d8b8d00be 0x54c1bd8023032a) (w 0x191c4ec80870796 0x63c1f2834f0e62 0x23dc46a8009134e 0x400280030016)) (q (w 0x27744ea87950cc2 0x8a005c003000a 0x10aa006c00106f6 0x1eb400882ed0a0e) (w 0x4001800d11ae 0x4e0008324801b 0xbf200bc00101c5 0x41e540218002))) (q (q (w 0x9600082f88047 0x4da014c0010571 0x439040338002 0xde0008140806b) (w 0xfd201cc0010f95 0x44d7403b8002 0xfe00089fa807b 0x207a020c0010c85)) (q (w 0x433440458002 0x12e000843a8093 0xba029c00106d5 0x4073402f8002) (w 0x15e000836e80ab 0xee202cc00101f1 0x4080405b8002 0x186000815280bf))))) (q (q (q (q (w 0xdea004c0010011 0x418d40678002 0x1ae000837680d3 0x652038c00106d9) (w 0x40b940758002 0x1ee000817880ef 0x10aa040c0010525 0x411540838002)) (q (w 0x21e0008184810b 0x6a044c0010141 0x2c8401640018002 0x184011806700ea) (w 0x344f488df0037 0x3602586470006 0x8400b80410241 0x19840064021854e))) (q (q (w 0x2cc40108438801b 0x6c0bb40218d7a 0x126a016c6470006 0xfc02a817500c6) (w 0xbaa01fc15900b2 0x3c40f080790b4a 0x6ac46180391576 0x4c1cd83df033a)) (q (w 0xfc02d8181009a 0x1fc28b8e911146 0x1400788e300c2 0xc46b8023170e) (w 0xb5412080008027 0x1f44518abb00e6 0x34fc15a819d036e 0x230408783ab14e6)))) (q (q (q (w 0x2e1c28b8e910026 0x184389864707ca 0xc46b800f11c6 0x2c006802d000a) (w 0x3f41568c968003 0xa43d982e504c2 0x1843238001119e 0xc006802d11ae)) (q (w 0x191c00d40018cc2 0x446f800313d2 0x251470740018cc2 0x235c00489a9001e) (w 0x2c0018005025a 0x1eb400a8020801b 0x1a7c09040138096 0x2362010c02f0092))) (q (q (w 0x1eb400a80210026 0x10e2009c04b0cf6 0x8c030806700ea 0x17342898dd48043) (w 0x37c48d86291176 0x5c0ee80391cee 0x2d8c45d4029948a 0x29cc69f82c3033a)) (q (w 0xa447d8ce10b32 0x383428b8439002e 0x1d141a787130eba 0x34009802107ca) (w 0x7ba005c00b0002 0x34000800b1c1a 0x34004800100a2 0x2c70688d88017)))))) (q (q (q (q (q (w 0x1ba005c00d0002 0x3400589f3001e 0x27b2000c0050002 0x40078355058e) (w 0x2e001800513aa 0x4464385070105 0x3600289df0f5a 0x107c176850700bd)) (q (w 0x4603087ad0022 0x140078945003d 0x41a6800d0ad6 0x23a006c00b0022) (w 0x4e1a68005058e 0x5a200bc00d0002 0x7e002800f0056 0x360068001002e))) (q (q (w 0x1af401a82a70241 0x27d43d680151662 0x107413186611c1a 0x3400980158236) (w 0x52009c0010016 0x4005800d003e 0xab4130400d8026 0x1ac172804f01fa)) (q (w 0x1416389a68027 0x145c009835503fa 0x3400080611c1a 0xb1c01840158016) (w 0xd44001800503ce 0x7e16389d6802f 0x38341a880050cc2 0x2c00b870d0032)))) (q (q (q (w 0x400a8351001a 0x2e002800f128a 0x4006c355058d 0x86c002800b13ba) (w 0x844ce40018016 0x44668003132a 0x2674706818c8017 0xc00089950016)) (q (w 0x2c18a82c68017 0x140008993083a 0x18d428b80128017 0x30d43a2859917a6) (w 0x44003899f11de 0x46c4c6802300c2 0x267400580890ad6 0x44c98003132a))) (q (q (w 0x10c1634007800a 0x264c0058089000e 0xc0008995000a 0x1c00789a0800f) (w 0x72000c0050002 0x1e00086b700ce 0x1cbc003834b1421 0x26a4096800513aa)) (q (w 0x1e00188d70012 0xc002800d13a9 0x6c7ba4007800e 0x1bc00380010d6e) (w 0x1c3c080010d6e 0x7c32e80008013 0x26004800506aa 0x1adc003878100dd))))) (q (q (q (q (w 0x2003c0090002 0x1e00380098cc6 0x3c471806f0035 0x7fc00086b7000a) (w 0x251461c400b8006 0x140c78005001e 0x9a005c0070016 0x1c0078355069e)) (q (w 0x1e004800b000a 0x435b806f141d 0x1c0018995001e 0x1cf40c34001800a) (w 0x940258037044a 0x403b807100c2 0x1e11281868007 0x277c73780370dee))) (q (q (w 0x184012800513ba 0x26000807700e2 0x2272003c007006d 0x1400787ed0e1e) (w 0xc005c001008a 0x159c09640038012 0xf403a80788013 0x403880610046)) (q (w 0x94023833a801b 0x214006873d00e2 0x63a008c0030002 0x1b449b401380ba) (w 0x5628b8e9102ce 0xd9c00980610002 0xc00289dd000a 0x1fb444e40138022)))) (q (q (q (w 0x40228005001e 0xc00987130022 0x462b4812c8007 0x9401d805500f1) (w 0x4e000807100f6 0xb94019822504c1 0x18400289dd134e 0xc000807700e2)) (q (w 0x21c00389b2802f 0x1dc0388061004a 0x439e80030002 0x13dc0b0833a800f) (w 0x3c3a287b9172a 0x1c4012800503fa 0x26c4389875d0736 0x4400388f10b32))) (q (q (w 0x4c4d48c01002e 0x1dc39e8087119e 0xc0008085001a 0x1cf404389b1002a) (w 0xc000807700c2 0x1adc00580688007 0x4042800d0006 0x114002886e800f)) (q (w 0x1e00380010006 0x11439e80871ef1 0xc35b800100ee 0x275c3308003800e) (w 0x1e0028001008a 0x1c3c1b280090e81 0x114002800f0fda 0x1600380010006)))))))) (q (q (q (w 0xc02182c70095 0x19435e400b800e 0x2c00080451662 0x40228f670f02) (w 0x7ba002c003000a 0x4022800b8cc2 0xc33180050006 0x1c00484c4800b)) (q (w 0x202004c00306ca 0x27cc46c843900ae 0xc02280230cc2 0x2420e80010e7a) (w 0x1c16380030cc6 0x114005800306ca 0x1600280010006 0x11433080531355))) (w 0x280030002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h52 h60 h64 h75 h100 h107 h108 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4160,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1585,Z2435⟩,⟨⟨Z287,Z3841,Z287,Z287⟩,(R u21 Z1081 21),(R u100 Z1801 100),Z2793⟩,⟨⟨Z506,Z3957,Z506,Z506⟩,(R u121 Z1277 121),(R u100 Z2042 100),(R u121 Z2941 121)⟩,⟨⟨Z736,Z4043,Z736,Z736⟩,(R Z1445 u124 124),(R u101 Z2320 101),Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R Z1628 u64 64),Z2476⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,(R u21 Z1144 21),(R u37 (R Z1888 u5 5) 37),Z2840⟩,⟨⟨Z590,Z3977,Z590,Z590⟩,Z1337,Z2064,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z779,Z4064,Z779,Z779⟩,Z1507,Z2356,Z3292⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,Z1651,(R (R u114 Z2591 114) u116 116)⟩,⟨⟨(R u65 Z450 65),Z3918,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,(R u37 Z1911 37),(R u52 Z2871 52)⟩,⟨⟨Z647,Z3999,Z647,Z647⟩,(R Z1393 u75 75),Z2140,(R (R (R u60 Z3075 60) u64 64) u188 188)⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,Z1538,Z2376,Z3318⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3758,(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z1037 u116 116),(R (R Z1735 u36 36) u50 50),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z486,Z3938,Z486,Z486⟩,Z1224,(R u37 Z1972 37),(R u57 Z2922 57)⟩,⟨⟨Z695,Z4020,Z695,Z695⟩,(R u60 Z1410 60),(R (R u107 (R Z2220 u75 75) 107) u108 108),(R Z3180 u64 64)⟩,⟨⟨Z818,Z4123,Z818,Z818⟩,Z1558,Z2411,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u50 50),Z4167,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1589,(R Z2456 u64 64)⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,(R u85 Z1104 85),(R u107 Z1811 107),(R u114 Z2797 114)⟩,⟨⟨Z511,Z3962,Z511,Z511⟩,Z1309,Z2046,(R u121 Z2945 121)⟩,⟨⟨Z743,Z4048,Z743,Z743⟩,Z1470,Z2332,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,Z1634,(R Z2483 u108 108)⟩,⟨⟨Z399,Z3898,Z399,Z399⟩,(R u85 Z1166 85),(R u101 Z1894 101),Z2850⟩,⟨⟨Z605,Z3982,Z605,Z605⟩,Z1341,(R u121 (R u107 Z2093 107) 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z784,Z4070,Z784,Z784⟩,Z1515,Z2362,Z3299⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u52 Z1005 52),Z1656,(R u52 Z2598 52)⟩,⟨⟨Z463,Z3922,Z463,Z463⟩,Z1205,(R u101 Z1933 101),Z2901⟩,⟨⟨Z656,Z4006,Z656,Z656⟩,(R u60 Z1398 60),Z2152,(R u57 Z3112 57)⟩,⟨⟨Z806,Z4095,Z806,Z806⟩,Z1542,Z2380,Z3323⟩⟩,⟨⟨⟨Z181,Z3764,Z181,Z181⟩,(R Z1041 u116 116),(R u114 (R u100 Z1752 100) 114),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z492,Z3942,Z492,Z492⟩,Z1228,(R u101 Z1988 101),(R u57 Z2929 57)⟩,⟨⟨Z701,Z4027,Z701,Z701⟩,(R u60 Z1414 60),Z2236,(R Z3184 u64 64)⟩,⟨⟨Z822,Z4137,Z822,Z822⟩,Z1563,(R u107 Z2415 107),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,Z1596,(R Z2460 u64 64)⟩,⟨⟨Z308,Z3876,Z308,Z308⟩,(R u85 Z1108 85),(R u100 Z1857 100),Z2806⟩,⟨⟨Z518,Z3966,Z518,Z518⟩,Z1313,Z2051,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z760,Z4052,Z760,Z760⟩,(R u85 Z1487 85),Z2341,Z3252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,Z979,Z1638,(R Z2487 u108 108)⟩,⟨⟨Z403,Z3902,Z403,Z403⟩,(R u85 Z1170 85),(R u101 Z1901 101),Z2855⟩,⟨⟨(R (R Z615 u75 75) u108 108),Z3986,(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,Z1366,(R u121 (R u107 Z2106 107) 121),(R u57 Z3014 57)⟩,⟨⟨Z788,Z4075,Z788,Z788⟩,Z1521,Z2368,Z3306⟩⟩,⟨⟨⟨Z149,Z3710,Z149,Z149⟩,Z1017,(R u37 (R u1 Z1666 1) 37),(R Z2641 u116 116)⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,Z1216,(R u101 Z1938 101),Z2909⟩,⟨⟨(R Z666 u69 69),Z4010,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1402,(R Z2166 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z810,Z4101,Z810,Z810⟩,Z1546,Z2386,Z3331⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3792,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1060 85),(R u114 Z1757 114),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z498,Z3946,Z498,Z498⟩,(R u57 Z1239 57),(R u101 Z1998 101),(R u121 Z2933 121)⟩,⟨⟨Z709,Z4032,Z709,Z709⟩,Z1425,Z2276,Z3200⟩,⟨⟨Z827,Z4149,Z827,Z827⟩,Z1572,(R u107 Z2420 107),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u114 Z927 114),Z1601,Z2465⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,Z1128,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2829⟩,⟨⟨(R Z534 u43 43),Z3972,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1328,(R u100 Z2055 100),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z775 u75 75),Z4059,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1496,Z2348,Z3260⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,Z1642,(R u114 Z2587 114)⟩,⟨⟨(R u65 Z437 65),Z3909,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R u37 Z1907 37),(R u52 Z2860 52)⟩,⟨⟨Z621,Z3991,Z621,Z621⟩,Z1389,Z2121,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z792,Z4082,Z792,Z792⟩,Z1532,Z2372,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z172,Z3735,Z172,Z172⟩,Z1027,(R u101 (R u65 Z1698 65) 101),(R Z2645 u116 116)⟩,⟨⟨Z476,Z3933,Z476,Z476⟩,Z1220,Z1957,(R u57 Z2915 57)⟩,⟨⟨Z671,Z4016,Z671,Z671⟩,Z1406,(R u107 Z2213 107),(R u121 Z3150 121)⟩,⟨⟨Z814,Z4118,Z814,Z814⟩,Z1553,Z2398,Z3341⟩⟩,⟨⟨⟨Z258,Z3820,Z258,Z258⟩,(R u85 Z1068 85),(R u100 Z1797 100),(R Z2776 u50 50)⟩,⟨⟨Z502,Z3952,Z502,Z502⟩,(R u121 Z1265 121),Z2025,(R u121 Z2937 121)⟩,⟨⟨Z720,Z4036,Z720,Z720⟩,Z1432,(R u101 Z2307 101),Z3207⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4154,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1580,(R u107 Z2426 107),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4161,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1586,Z2436⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,(R u21 Z1083 21),(R u107 Z1808 107),Z2794⟩,⟨⟨Z507,Z3959,Z507,Z507⟩,(R u121 Z1280 121),(R u100 Z2043 100),(R u121 Z2942 121)⟩,⟨⟨Z737,Z4044,Z737,Z737⟩,(R Z1446 u124 124),(R u101 Z2322 101),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,Z959,(R Z1629 u64 64),Z2477⟩,⟨⟨Z369,Z3895,Z369,Z369⟩,(R u85 Z1156 85),(R u101 Z1889 101),Z2841⟩,⟨⟨Z591,Z3979,Z591,Z591⟩,Z1338,(R u57 Z2070 57),(R u121 Z2982 121)⟩,⟨⟨Z780,Z4065,Z780,Z780⟩,Z1511,Z2358,Z3293⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,Z989,Z1653,(R u114 Z2592 114)⟩,⟨⟨(R Z455 u75 75),Z3919,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1199,(R u37 Z1913 37),(R u52 Z2878 52)⟩,⟨⟨Z648,Z4000,Z648,Z648⟩,Z1394,Z2141,Z3105⟩,⟨⟨Z797,Z4092,Z797,Z797⟩,Z1539,Z2377,Z3319⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3759,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1038 u116 116),(R u100 Z1749 100),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z488,Z3939,Z488,Z488⟩,Z1225,(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z697,Z4021,Z697,Z697⟩,Z1411,(R (R u107 (R Z2221 u75 75) 107) u108 108),(R Z3181 u64 64)⟩,⟨⟨Z819,Z4134,Z819,Z819⟩,Z1559,Z2412,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,Z1591,Z2457⟩,⟨⟨(R Z296 u69 69),Z3873,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u100 Z1845 100),(R u114 Z2798 114)⟩,⟨⟨Z513,Z3963,Z513,Z513⟩,Z1310,(R u100 Z2048 100),Z2946⟩,⟨⟨Z747,Z4049,Z747,Z747⟩,(R u85 Z1475 85),Z2335,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,Z1635,(R Z2484 u108 108)⟩,⟨⟨Z400,Z3899,Z400,Z400⟩,(R u85 Z1167 85),(R u101 Z1895 101),Z2851⟩,⟨⟨(R Z612 u75 75),Z3983,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1363,(R u121 Z2096 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z785,Z4072,Z785,Z785⟩,Z1516,Z2365,Z3300⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u52 Z1007 52),Z1657,(R u52 Z2601 52)⟩,⟨⟨Z465,Z3923,Z465,Z465⟩,Z1213,(R u101 Z1934 101),(R Z2906 u116 116)⟩,⟨⟨Z657,Z4007,Z657,Z657⟩,Z1399,Z2161,(R u57 Z3117 57)⟩,⟨⟨Z807,Z4096,Z807,Z807⟩,Z1543,Z2381,Z3325⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3774,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1044 21),(R u100 Z1753 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z495,Z3943,Z495,Z495⟩,Z1229,(R u101 Z1995 101),(R u121 Z2930 121)⟩,⟨⟨Z703,Z4028,Z703,Z703⟩,Z1421,(R u60 Z2239 60),Z3187⟩,⟨⟨Z823,Z4139,Z823,Z823⟩,Z1566,Z2416,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z924 114),Z1597,(R Z2461 u64 64)⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,(R u85 Z1109 85),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2815⟩,⟨⟨Z520,Z3967,Z520,Z520⟩,Z1314,Z2052,(R u57 Z2952 57)⟩,⟨⟨(R Z771 u75 75),Z4054,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u85 Z1488 85),Z2342,Z3257⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,Z1639,(R Z2511 u50 50)⟩,⟨⟨Z404,Z3904,Z404,Z404⟩,(R u85 Z1171 85),(R u101 (R Z1904 u69 69) 101),Z2856⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z3987,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,Z1372,(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨⟨Z789,Z4077,Z789,Z789⟩,Z1527,Z2369,Z3310⟩⟩,⟨⟨⟨Z155,Z3713,Z155,Z155⟩,Z1018,(R u37 (R u1 Z1677 1) 37),(R Z2642 u116 116)⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,Z1217,(R u101 Z1939 101),(R Z2910 u116 116)⟩,⟨⟨(R Z668 u69 69),Z4013,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u60 Z1403 60),(R Z2167 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z811,Z4102,Z811,Z811⟩,Z1547,Z2390,Z3333⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3810,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1062 85),(R u114 Z1758 114),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z499,Z3947,Z499,Z499⟩,(R u57 Z1242 57),(R u101 Z2000 101),(R u121 Z2934 121)⟩,⟨⟨Z715,Z4033,Z715,Z715⟩,Z1426,(R u37 Z2278 37),Z3204⟩,⟨⟨Z830,Z4150,Z830,Z830⟩,Z1573,(R u107 Z2421 107),Z3460⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,Z35,Z35⟩,(R u114 Z929 114),Z1603,Z2469⟩,⟨⟨(R Z349 u69 69),Z3882,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2837⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,Z1331,(R u100 Z2056 100),(R u121 Z2978 121)⟩,⟨⟨(R Z776 u75 75),Z4060,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1500,Z2349,Z3261⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,Z984,Z1646,(R (R u114 Z2588 114) u116 116)⟩,⟨⟨(R u65 Z440 65),Z3911,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,(R u37 Z1908 37),Z2863⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,(R Z1390 u75 75),Z2130,(R u121 Z3040 121)⟩,⟨⟨Z793,Z4085,Z793,Z793⟩,Z1533,Z2373,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z173,Z3742,Z173,Z173⟩,Z1029,(R u101 (R u65 Z1703 65) 101),Z2646⟩,⟨⟨Z478,Z3934,Z478,Z478⟩,Z1221,Z1958,(R u57 Z2918 57)⟩,⟨⟨Z678,Z4017,Z678,Z678⟩,(R u60 Z1407 60),(R (R u107 Z2217 107) u108 108),Z3155⟩,⟨⟨Z815,Z4119,Z815,Z815⟩,Z1554,Z2402,Z3351⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1798 100),(R u114 Z2790 114)⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,(R u121 Z1268 121),Z2026,(R u121 Z2938 121)⟩,⟨⟨Z721,Z4037,Z721,Z721⟩,Z1434,(R u101 Z2311 101),Z3208⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4155,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1582,(R u107 Z2427 107),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,Z4163,Z883,Z883⟩,Z1587,Z2439⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,(R u21 Z1085 21),(R u107 Z1809 107),Z2795⟩,⟨⟨Z508,Z3960,Z508,Z508⟩,Z1288,(R u100 Z2044 100),(R u121 Z2943 121)⟩,⟨⟨Z738,Z4045,Z738,Z738⟩,(R u21 Z1449 21),Z2325,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R u1 Z45 1),(R u1 Z45 1)⟩,Z967,(R Z1631 u64 64),Z2481⟩,⟨⟨Z377,Z3896,Z377,Z377⟩,(R u85 Z1157 85),(R u101 Z1890 101),Z2842⟩,⟨⟨Z602,Z3980,Z602,Z602⟩,Z1339,(R u57 Z2074 57),Z2999⟩,⟨⟨Z781,Z4066,Z781,Z781⟩,Z1512,Z2359,Z3294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,Z1654,(R (R u114 Z2593 114) u116 116)⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,Z1202,(R u37 Z1915 37),Z2888⟩,⟨⟨Z650,Z4003,Z650,Z650⟩,Z1395,Z2142,(R u57 Z3106 57)⟩,⟨⟨Z804,Z4093,Z804,Z804⟩,Z1540,Z2378,Z3321⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,(R Z1039 u116 116),(R u114 (R u100 Z1750 100) 114),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z489,Z3940,Z489,Z489⟩,Z1226,(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨Z698,Z4023,Z698,Z698⟩,(R u60 Z1412 60),(R u107 (R Z2222 u75 75) 107),(R Z3182 u64 64)⟩,⟨⟨Z820,Z4135,Z820,Z820⟩,Z1560,(R u107 Z2413 107),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1592,(R Z2458 u64 64)⟩,⟨⟨(R Z297 u69 69),Z3874,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1106 85),(R u100 Z1848 100),Z2799⟩,⟨⟨Z515,Z3964,Z515,Z515⟩,Z1311,(R u100 Z2049 100),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z748,Z4050,Z748,Z748⟩,(R u85 Z1478 85),Z2339,Z3245⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,Z1636,Z2485⟩,⟨⟨Z401,Z3900,Z401,Z401⟩,(R u85 Z1168 85),(R u101 Z1896 101),Z2852⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z3984,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z1364,(R u121 Z2100 121),(R u57 Z3010 57)⟩,⟨⟨Z786,Z4073,Z786,Z786⟩,Z1518,Z2366,Z3304⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3707,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u52 Z1008 52),Z1658,Z2620⟩,⟨⟨Z469,Z3924,Z469,Z469⟩,Z1214,(R u101 Z1936 101),(R Z2907 u116 116)⟩,⟨⟨Z660,Z4008,Z660,Z660⟩,Z1400,(R Z2164 u108 108),(R u57 Z3118 57)⟩,⟨⟨Z808,Z4099,Z808,Z808⟩,Z1544,Z2382,Z3327⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3784,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1052 21),(R u114 (R u100 Z1754 100) 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,Z1231,(R u101 Z1996 101),(R u121 Z2931 121)⟩,⟨⟨Z704,Z4029,Z704,Z704⟩,Z1422,(R u60 Z2242 60),Z3198⟩,⟨⟨Z824,Z4140,Z824,Z824⟩,Z1569,Z2417,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z925 114),Z1598,Z2463⟩,⟨⟨Z331,Z3879,Z331,Z331⟩,(R u85 Z1111 85),(R (R u100 Z1866 100) u108 108),Z2823⟩,⟨⟨Z524,Z3968,Z524,Z524⟩,Z1325,Z2053,(R u57 Z2953 57)⟩,⟨⟨(R Z772 u75 75),Z4056,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u85 Z1490 85),Z2345,Z3258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,Z1640,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z405,Z3905,Z405,Z405⟩,Z1182,Z1905,Z2858⟩,⟨⟨(R Z617 u108 108),Z3988,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1385,Z2117,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z790,Z4078,Z790,Z790⟩,Z1529,Z2370,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z158,Z3715,Z158,Z158⟩,Z1020,(R u37 (R u1 Z1678 1) 37),(R Z2643 u116 116)⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,Z1218,(R u101 Z1940 101),(R Z2911 u116 116)⟩,⟨⟨(R Z669 u69 69),Z4014,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u60 Z1404 60),Z2168,(R u121 Z3143 121)⟩,⟨⟨Z812,Z4115,Z812,Z812⟩,Z1550,Z2391,Z3337⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3816,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1064 85),Z1765,Z2753⟩,⟨⟨Z500,Z3948,Z500,Z500⟩,(R u57 Z1245 57),Z2009,(R u121 Z2935 121)⟩,⟨⟨Z718,Z4034,Z718,Z718⟩,Z1428,Z2299,Z3205⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1574,Z2424,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,Z930,Z1606,Z2470⟩,⟨⟨(R Z352 u69 69),Z3883,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2838⟩,⟨⟨Z587,Z3975,Z587,Z587⟩,Z1335,Z2057,(R u121 Z2979 121)⟩,⟨⟨Z777,Z4061,Z777,Z777⟩,Z1501,Z2351,Z3262⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,Z985,Z1647,(R (R u114 Z2589 114) u116 116)⟩,⟨⟨(R u65 Z441 65),Z3914,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1193,(R u37 Z1909 37),(R u52 Z2865 52)⟩,⟨⟨(R Z643 u5 5),Z3995,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1391 u75 75),Z2135,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨Z794,Z4086,Z794,Z794⟩,Z1536,Z2374,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3752,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1032,(R u101 (R u65 Z1704 65) 101),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z479,Z3935,Z479,Z479⟩,Z1222,(R u37 Z1960 37),(R u57 Z2919 57)⟩,⟨⟨Z693,Z4018,Z693,Z693⟩,Z1408,(R (R u107 (R Z2218 u75 75) 107) u108 108),Z3158⟩,⟨⟨Z816,Z4120,Z816,Z816⟩,Z1556,(R Z2408 u43 43),Z3399⟩⟩,⟨⟨⟨Z262,Z3833,Z262,Z262⟩,(R u21 Z1079 21),(R u107 (R u100 Z1799 100) 107),(R u114 Z2791 114)⟩,⟨⟨Z504,Z3955,Z504,Z504⟩,(R u121 Z1271 121),Z2031,(R u121 Z2939 121)⟩,⟨⟨Z723,Z4039,Z723,Z723⟩,Z1437,(R u101 Z2313 101),Z3209⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4158,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1583,Z2428,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z4164,Z897,Z897⟩,Z1588,Z2448⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,(R u85 Z1103 85),Z1810,(R u114 Z2796 114)⟩,⟨⟨Z510,Z3961,Z510,Z510⟩,Z1302,Z2045,(R u121 Z2944 121)⟩,⟨⟨Z740,Z4046,Z740,Z740⟩,(R u21 Z1461 21),Z2329,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R Z1632 u64 64),(R Z2482 u108 108)⟩,⟨⟨Z385,Z3897,Z385,Z385⟩,(R u85 Z1159 85),(R u101 Z1891 101),Z2849⟩,⟨⟨Z603,Z3981,Z603,Z603⟩,Z1340,(R Z2086 u43 43),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z783,Z4068,Z783,Z783⟩,Z1513,Z2361,Z3298⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u52 Z993 52),Z1655,Z2594⟩,⟨⟨Z462,Z3921,Z462,Z462⟩,Z1204,(R u101 Z1932 101),Z2889⟩,⟨⟨Z651,Z4004,Z651,Z651⟩,Z1397,Z2143,(R u57 Z3111 57)⟩,⟨⟨Z805,Z4094,Z805,Z805⟩,Z1541,Z2379,Z3322⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3763,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1040 u116 116),(R u100 Z1751 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z491,Z3941,Z491,Z491⟩,Z1227,(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z700,Z4025,Z700,Z700⟩,(R u60 Z1413 60),(R u60 Z2235 60),Z3183⟩,⟨⟨Z821,Z4136,Z821,Z821⟩,Z1561,(R u107 Z2414 107),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z922 114),Z1595,(R Z2459 u64 64)⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u100 Z1851 100),Z2803⟩,⟨⟨Z517,Z3965,Z517,Z517⟩,Z1312,(R u100 Z2050 100),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z749,Z4051,Z749,Z749⟩,(R u85 Z1481 85),Z2340,Z3247⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,Z1637,(R Z2486 u108 108)⟩,⟨⟨Z402,Z3901,Z402,Z402⟩,(R u85 Z1169 85),(R u101 Z1898 101),Z2853⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z3985,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,Z1365,(R u121 (R u107 Z2102 107) 121),(R u57 Z3012 57)⟩,⟨⟨Z787,Z4074,Z787,Z787⟩,Z1519,Z2367,Z3305⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,Z1016,Z1659,Z2639⟩,⟨⟨Z471,Z3925,Z471,Z471⟩,Z1215,(R u101 Z1937 101),(R Z2908 u116 116)⟩,⟨⟨(R Z665 u69 69),Z4009,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u60 Z1401 60),(R Z2165 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z809,Z4100,Z809,Z809⟩,Z1545,Z2385,Z3328⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,(R u21 (R Z1059 u5 5) 21),(R u114 Z1755 114),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z3945,Z497,Z497⟩,Z1235,(R u101 Z1997 101),(R u121 Z2932 121)⟩,⟨⟨Z706,Z4030,Z706,Z706⟩,Z1423,(R (R Z2245 u36 36) u43 43),Z3199⟩,⟨⟨Z825,Z4148,Z825,Z825⟩,Z1571,Z2418,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1599,Z2464⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,(R u85 Z1112 85),(R (R u100 Z1867 100) u116 116),Z2824⟩,⟨⟨Z529,Z3970,Z529,Z529⟩,Z1326,(R u100 Z2054 100),(R u57 Z2956 57)⟩,⟨⟨(R Z773 u75 75),Z4058,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u85 Z1493 85),Z2346,Z3259⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z1641,(R u114 Z2586 114)⟩,⟨⟨(R u1 Z408 1),Z3907,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,(R u37 Z1906 37),Z2859⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,(R Z1388 u75 75),Z2118,(R u121 Z3038 121)⟩,⟨⟨Z791,Z4081,Z791,Z791⟩,Z1530,Z2371,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3726,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1021,(R u101 (R u65 Z1692 65) 101),(R Z2644 u116 116)⟩,⟨⟨Z475,Z3931,Z475,Z475⟩,Z1219,(R u101 Z1941 101),(R u57 Z2914 57)⟩,⟨⟨(R Z670 u69 69),Z4015,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1405,(R Z2169 u108 108),(R u121 Z3144 121)⟩,⟨⟨Z813,Z4117,Z813,Z813⟩,Z1551,Z2392,Z3339⟩⟩,⟨⟨⟨Z188,Z3817,Z188,Z188⟩,(R u85 Z1066 85),(R u107 (R u100 Z1796 100) 107),Z2768⟩,⟨⟨Z501,Z3950,Z501,Z501⟩,(R u57 Z1248 57),Z2011,(R u121 Z2936 121)⟩,⟨⟨Z719,Z4035,Z719,Z719⟩,Z1431,(R u101 Z2304 101),Z3206⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1579,(R u107 Z2425 107),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3578,(R u1 Z38 1),(R u1 Z38 1)⟩,Z936,Z1627,Z2471⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,(R u21 Z1142 21),(R u37 Z1875 37),Z2839⟩,⟨⟨Z588,Z3976,Z588,Z588⟩,Z1336,Z2061,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z778,Z4063,Z778,Z778⟩,Z1504,Z2354,Z3263⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R u1 Z99 1),(R u1 Z99 1)⟩,Z986,Z1648,(R (R u114 Z2590 114) u116 116)⟩,⟨⟨(R u65 Z449 65),Z3917,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1196,(R u37 Z1910 37),(R u52 Z2866 52)⟩,⟨⟨Z645,Z3996,Z645,Z645⟩,(R Z1392 u75 75),Z2138,(R u60 Z3062 60)⟩,⟨⟨Z795,Z4089,Z795,Z795⟩,Z1537,Z2375,Z3317⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,Z1036,Z1712,(R u52 Z2654 52)⟩,⟨⟨Z481,Z3936,Z481,Z481⟩,Z1223,(R u37 Z1961 37),(R u57 Z2921 57)⟩,⟨⟨Z694,Z4019,Z694,Z694⟩,(R u60 Z1409 60),(R (R u107 (R Z2219 u75 75) 107) u108 108),(R Z3179 u64 64)⟩,⟨⟨Z817,Z4122,Z817,Z817⟩,Z1557,(R u107 Z2409 107),Z3412⟩⟩,⟨⟨⟨Z284,Z3835,Z284,Z284⟩,(R u21 Z1080 21),(R u107 (R u100 Z1800 100) 107),(R u114 Z2792 114)⟩,⟨⟨Z505,Z3956,Z505,Z505⟩,(R u121 Z1274 121),(R Z2034 u36 36),(R u121 Z2940 121)⟩,⟨⟨Z724,Z4041,Z724,Z724⟩,(R Z1442 u124 124),(R u101 Z2317 101),Z3210⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4159,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1584,Z2432,Z3505⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
