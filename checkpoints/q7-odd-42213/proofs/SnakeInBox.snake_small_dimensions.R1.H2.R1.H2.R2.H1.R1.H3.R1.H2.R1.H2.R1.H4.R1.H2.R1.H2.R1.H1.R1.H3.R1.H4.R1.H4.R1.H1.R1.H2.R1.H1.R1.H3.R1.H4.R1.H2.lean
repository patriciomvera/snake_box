import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2755306 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 92368640737296) (lf 286725) (lf 286725)) (lf 1417357) (lf 16040714383) (lf 132506789388489)) (node (node (lf 918828892453732493) (lf 12885426211) (lf 918828892453732493) (lf 918828892453732493)) (lf 4362412057) (lf 9003002018649834291348) (lf 62129856946257)) (node (node (lf 1677893641) (lf 15436636262) (lf 1677893641) (lf 1677893641)) (lf 1597507) (lf 139103053652125) (lf 2023543)) (node (lf 811043) (lf 114912455614661) (lf 123709890896033) (lf 1157564759124213952))) (node (node (node (lf 9463472261) (lf 548888) (lf 9463472261) (lf 9463472261)) (lf 12819226767) (lf 132505178595529) (lf 68727060930661)) (node (node (lf 7674566190327676371080) (lf 11274838056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16980123829) (lf 123159866687700) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 139651399532616) (lf 10805813403) (lf 10805813403)) (lf 55531042021381) (lf 69825498701855) (lf 8389615675)) (node (lf 810742502202318980) (lf 745539) (lf 59930430971973) (lf 3227943))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 8855378520966094717072) (lf 132507057627309)) (node (node (lf 46731190509587) (lf 109963242962996) (lf 46731190509587) (lf 46731190509587)) (lf 69823350956079) (lf 53332555817045) (lf 2023669)) (node (node (lf 18144022470673) (lf 138552827412566) (lf 18144022470673) (lf 18144022470673)) (lf 8412670172895966150788) (lf 123710025162911) (lf 68727262249052)) (node (lf 1035923583082487942) (lf 6241755205) (lf 4353927054535982596166) (lf 3227973))) (node (node (node (lf 110510650499207) (lf 105563719991326) (lf 110510650499207) (lf 110510650499207)) (lf 12148170899) (lf 8043744303020015894674) (lf 110621361578709332567638062)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 140200551866527) (lf 105181121531399715726917660) (lf 2007157)) (node (node (lf 87045020344130017658339344) (lf 131956831289446) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 127008023060679) (lf 1843297) (lf 9445881521099733975230)) (node (lf 1433773) (lf 7449747535) (lf 62129454243881) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 62127843434569) (lf 1080992019110461640)) (node (node (lf 87420906365063) (lf 14227767331) (lf 87420906365063) (lf 87420906365063)) (lf 8254906427) (lf 51682885648454) (lf 508967238281003056)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 811075) (lf 9298167940976811278492) (lf 8523800679)) (node (lf 88253503491431971867082756) (lf 114912455598217) (lf 8302034753247350751392) (lf 3195139))) (node (node (node (lf 10000375941) (lf 14362001432) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 132505178595473) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148121757) (lf 1794139) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 69825364418639) (lf 16980599003)) (node (lf 56628003282983) (lf 1794253) (lf 4280113054993776934948) (lf 3162411))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 132504104607917) (lf 1728595) (lf 8855504637150434525356)) (node (node (lf 46730922074117) (lf 125356405981236) (lf 46730922074117) (lf 46730922074117)) (lf 11732417495893935505438) (lf 51133398294557) (lf 2007219)) (node (node (lf 53328528793625) (lf 15033262176) (lf 53328528793625) (lf 53328528793625)) (lf 56630687899719) (lf 140202699612375) (lf 9445872513900345131228)) (node (lf 97318121824421) (lf 14027432133) (lf 128108608413863) (lf 3211591))) (node (node (node (lf 110512261111941) (lf 116558836432926) (lf 110512261111941) (lf 110512261111941)) (lf 1482805) (lf 522468140014780484) (lf 140203907735759)) (node (node (lf 954862087519248530) (lf 15772155968) (lf 954862087519248530) (lf 954862087519248530)) (lf 140200551768223) (lf 139103053766869) (lf 958517)) (node (node (lf 106113677910161) (lf 16108052592) (lf 106113677910161) (lf 106113677910161)) (lf 127008023044231) (lf 53332622934096) (lf 141304359002353)) (node (lf 1925295) (lf 7449862223) (lf 62129454227529) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 62128917192781) (lf 909419)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 12953542837) (lf 122610110881991) (lf 132507192107217)) (node (node (lf 120407060603027) (lf 117661166649416) (lf 120407060603027) (lf 120407060603027)) (lf 1859779) (lf 53332690034775) (lf 17114783959)) (node (lf 125905692598437) (lf 119311039013001) (lf 9445746396616225063072) (lf 3326211))) (node (node (node (lf 13221666949) (lf 876568) (lf 13221666949) (lf 13221666949)) (lf 62126769446929) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 10403094675) (lf 11275165736) (lf 10403094675) (lf 10403094675)) (lf 864793395117523100) (lf 4501428942933745877018) (lf 1007735)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 117111478853765) (lf 105784551419033653416149022) (lf 16846119099)) (node (lf 96218610196615) (lf 1925327) (lf 128108474179749) (lf 3326251))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 6107619411) (lf 69826572574823)) (node (node (lf 46732801122309) (lf 131953475846196) (lf 46732801122309) (lf 46732801122309)) (lf 12953575599) (lf 53332555767837) (lf 2023603)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 56630151012359) (lf 122609976598687) (lf 572024230804963390)) (node (lf 1044931881915957412) (lf 14832738501) (lf 9076870068535266164902) (lf 3244363))) (node (node (node (lf 900812293645844612) (lf 126454441230366) (lf 900812293645844612) (lf 900812293645844612)) (lf 1564839) (lf 522468140014665748) (lf 140203773452463)) (node (node (lf 1761427) (lf 13422362691) (lf 1761427) (lf 1761427)) (lf 12953575585) (lf 139103322218709) (lf 7852564565)) (node (node (lf 123705863938193) (lf 17047576702) (lf 123705863938193) (lf 123705863938193)) (lf 8486466157489704943750) (lf 123710025212121) (lf 141304358904001)) (node (lf 3288703013) (lf 14966989007) (lf 7584161833) (lf 3342703)))) (node (node (node (node (lf 4630585349) (lf 286744) (lf 4630585349) (lf 4630585349)) (lf 11879702671) (lf 62128917192721) (lf 1958123)) (node (node (lf 927837191354310790) (lf 16912449571) (lf 927837191354310790) (lf 927837191354310790)) (lf 16980074677) (lf 123709622509781) (lf 141303419347121)) (node (node (lf 981886983952621714) (lf 13422649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 55531042054213) (lf 69825498701911) (lf 2023639)) (node (lf 99517413499013) (lf 8560262138234951729288) (lf 15504023779) (lf 3326229))) (node (node (node (lf 2617319431) (lf 17046683672) (lf 2617319431) (lf 2617319431)) (lf 132503030849705) (lf 123709085524113) (lf 132507057823949)) (node (node (lf 1728659) (lf 139649252048936) (lf 1728659) (lf 1728659)) (lf 1135012671294636188) (lf 14832853147) (lf 1007699)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 125907840311429) (lf 140202833862875) (lf 563017031416119388)) (node (lf 127004935774343) (lf 1679437) (lf 9003056068993060733092) (lf 3211583))) (node (node (node (lf 40133852274697) (lf 139648446742556) (lf 40133852274697) (lf 40133852274697)) (lf 3557187603) (lf 14295916691) (lf 69826572574767)) (node (node (lf 117108525670547) (lf 13087801408) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117039) (lf 68725718556749) (lf 1859795)) (node (node (lf 35736342700049) (lf 138553766936676) (lf 35736342700049) (lf 35736342700049)) (lf 98531217821735768159698950) (lf 9371954918371161194654) (lf 141304358887615)) (node (lf 1044931881915941000) (lf 8707854109071898083468) (lf 7047274597) (lf 3178833))) (node (node (node (lf 95118293082253) (lf 138549069316126) (lf 95118293082253) (lf 95118293082253)) (lf 532533) (lf 8117540287063797563540) (lf 8855513644349823500462)) (node (node (lf 1761415) (lf 15033172035) (lf 1761415) (lf 1761415)) (lf 12953460897) (lf 139103322218653) (lf 16980549813)) (node (lf 1008894837821505680) (lf 468418346611163204) (lf 123710025113761) (lf 141304224555201)) (node (lf 1450157) (lf 16040714439) (lf 128108608659625) (lf 9663873040))))) (node (node (node (node (node (lf 155655) (lf 98965710602256) (lf 155655) (lf 155655)) (lf 1941677) (lf 8781650092566125265038) (lf 132506789388457)) (node (node (lf 918828892453707908) (lf 548899) (lf 918828892453707908) (lf 918828892453707908)) (lf 532521) (lf 1761367) (lf 62129722695729)) (node (node (lf 2214797321) (lf 1925315) (lf 2214797321) (lf 2214797321)) (lf 565315) (lf 9298167940976811344076) (lf 1040503)) (node (lf 1351717) (lf 119310502125765) (lf 141302345474209) (lf 1157563658807279808))) (node (node (node (lf 10000343173) (lf 1597464) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 114912858284177) (lf 62129722662989)) (node (node (lf 7674638247921714299016) (lf 13087604776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953428125) (lf 119311374647496) (lf 8892402629997261095088)) (node (node (lf 121506572230797) (lf 117661971955796) (lf 121506572230797) (lf 121506572230797)) (lf 97926090784102505085681668) (lf 69825364451415) (lf 8523833435)) (node (lf 1026915284316102788) (lf 12175328519692063703106) (lf 59930162274341) (lf 3260711))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 8855446076609906966672) (lf 139104127590605)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 69823350956063) (lf 68725987057755) (lf 2056437)) (node (node (lf 53328528793629) (lf 139652339056726) (lf 53328528793629) (lf 53328528793629)) (lf 1630279) (lf 140202833862863) (lf 16980599021)) (node (lf 1384489) (lf 7315497029) (lf 4353927054535982596134) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 10603749406) (lf 110512261111943) (lf 110512261111943)) (lf 1532083) (lf 1744981) (lf 140203907735783)) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (lf 12819226783) (lf 123709890978005) (lf 1024117)) (node (node (lf 88521357631633) (lf 138553901154406) (lf 88521357631633) (lf 88521357631633)) (lf 118210990497927) (lf 53332690051153) (lf 9445881521099197104318)) (node (lf 1532077) (lf 6375989319) (lf 7047274569) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 62128917192783) (lf 1049465172316979368)) (node (node (lf 113809185431687) (lf 14362001443) (lf 113809185431687) (lf 113809185431687)) (lf 1564859) (lf 64877494984786) (lf 508967238012370992)) (node (node (lf 50029859676187) (lf 17046683715) (lf 50029859676187) (lf 50029859676187)) (lf 1614019) (lf 9298154428528259072156) (lf 8523800663)) (node (lf 88255274414894044026257412) (lf 128107668906181) (lf 9445746397716005191840) (lf 3227907))) (node (node (node (lf 11074117765) (lf 15033171992) (lf 11074117765) (lf 11074117765)) (lf 35737416605713) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (lf 16980025517) (lf 6376104027) (lf 1007733)) (node (node (lf 52231030448159) (lf 14227955796) (lf 52231030448159) (lf 52231030448159)) (lf 125907840344261) (lf 52232641437727) (lf 16980598971)) (node (lf 10846892702916925472774) (lf 1925325) (lf 4280131071041755185188) (lf 3195179))) (node (node (node (lf 1368199) (lf 117658213859356) (lf 1368199) (lf 1368199)) (lf 106114751733905) (lf 5839167571) (lf 9298240007368015970476)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 12953575611) (lf 68725718605853) (lf 2056439)) (node (node (lf 53328528793617) (lf 15772418144) (lf 53328528793617) (lf 53328528793617)) (lf 47833655336967) (lf 122610245099679) (lf 2089087)) (node (lf 128104984289447) (lf 14832771277) (lf 9076870068535266394310) (lf 3227975))) (node (node (node (lf 110512261177481) (lf 117658348077086) (lf 110512261177481) (lf 110512261177481)) (lf 522446697188851732) (lf 522468140014780436) (lf 140203907735727)) (node (node (lf 954862087519248516) (lf 131954281152576) (lf 954862087519248516) (lf 954862087519248516)) (lf 1581121) (lf 121510733455517) (lf 8389566565)) (node (node (lf 123705863954577) (lf 16912449643) (lf 123705863954577) (lf 123705863954577)) (lf 7896134315035445444742) (lf 53332622934048) (lf 141304359002337)) (node (lf 1925307) (lf 7449731087) (lf 7047258185) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 139647641436176) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 62128917192777) (lf 876643)) (node (node (lf 113811198828687) (lf 876579) (lf 113811198828687) (lf 113811198828687)) (lf 12953542813) (lf 14967054551) (lf 132507192107185)) (node (node (lf 120409073901723) (lf 123158724870216) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 69825498701915) (lf 2089207)) (node (lf 99517145063557) (lf 8560262142083443769540) (lf 1859683) (lf 3350935))) (node (node (node (lf 13221798021) (lf 1925144) (lf 13221798021) (lf 13221798021)) (lf 91880723694654925561987088) (lf 123709085556881) (lf 110016824881924623630434348)) (node (node (lf 12013707411) (lf 15771959336) (lf 12013707411) (lf 12013707411)) (lf 1135012671697354908) (lf 14967087323) (lf 974931)) (node (node (lf 10805829775) (lf 139652204838996) (lf 10805829775) (lf 10805829775)) (lf 125907571875973) (lf 105785658228184424664121374) (lf 9372081034554964132026)) (node (lf 127005338443943) (lf 1794243) (lf 9003074085041039229124) (lf 3178801))) (node (node (node (lf 40133852209159) (lf 15771861020) (lf 40133852209159) (lf 40133852209159)) (lf 8855234388183685070992) (lf 5839151123) (lf 62129856897103)) (node (node (lf 83417800140907063963435012) (lf 138550545711156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953575583) (lf 68725987057741) (lf 2056419)) (node (node (lf 53328528777241) (lf 126459138850916) (lf 53328528777241) (lf 53328528777241)) (lf 56630687883271) (lf 140202699579551) (lf 572024230268092478)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 9076870067985174806694) (lf 3260747))) (node (node (node (lf 42333143932933) (lf 10604077086) (lf 42333143932933) (lf 42333143932933)) (lf 2023615) (lf 119311307530389) (lf 131407143362735)) (node (node (lf 1302663) (lf 13423370312) (lf 1302663) (lf 1302663)) (lf 106115691323553) (lf 123709890928797) (lf 7852433461)) (node (node (lf 123708011454621) (lf 138554572243056) (lf 123708011454621) (lf 123708011454621)) (lf 1646665) (lf 123710025212065) (lf 141304358772929)) (node (lf 7315267629) (lf 16040730831) (lf 7047028777) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 11274616856) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 101553901283135817486237712) (lf 1925347)) (node (node (lf 1187857) (lf 17046683683) (lf 1187857) (lf 1187857)) (lf 16980074653) (lf 119311441764553) (lf 132507057660081)) (node (node (lf 1286173) (lf 15772221512) (lf 1286173) (lf 1286173)) (lf 46734143692805) (lf 53332690001951) (lf 2056315)) (node (lf 125906229502117) (lf 8560262142083443769480) (lf 1053968771944571074) (lf 3326241))) (node (node (node (lf 4764803079) (lf 86871887822876) (lf 4764803079) (lf 4764803079)) (lf 106114751783057) (lf 132505178546321) (lf 132507057823917)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 14967070931) (lf 1007667)) (node (node (lf 8191210140627843104910) (lf 14362173526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 125908377182341) (lf 123710025195679) (lf 68727664967788)) (node (lf 11745419399) (lf 5436448837) (lf 9003074083391570215076) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 10603487262) (lf 40134926082057) (lf 40134926082057)) (lf 3959840787) (lf 14698602707) (lf 69826438291535)) (node (node (lf 117110136283283) (lf 109964048269376) (lf 117110136283283) (lf 117110136283283)) (lf 140200686117023) (lf 51132995575837) (lf 1859763)) (node (node (lf 53328528744465) (lf 139653278580836) (lf 53328528744465) (lf 53328528744465)) (lf 118211393167559) (lf 9371954918371161129118) (lf 140204578693311)) (node (lf 385069) (lf 1695823) (lf 57731273498697) (lf 3293521))) (node (node (node (lf 112710479126669) (lf 139648580960286) (lf 112710479126669) (lf 112710479126669)) (lf 3557105689) (lf 9003002018649834406036) (lf 9372026984762365821102)) (node (node (lf 117658348568710) (lf 15033983072) (lf 117658348568710) (lf 117658348568710)) (lf 17248559281) (lf 139103053717709) (lf 16443547861)) (node (lf 303139) (lf 468414498119122952) (lf 123709890961617) (lf 141303419248833)) (node (lf 15906250925) (lf 13893165199) (lf 132506789404873) (lf 85771570872336))))) (node (node (node (node (node (lf 286727) (lf 105562780467216) (lf 286727) (lf 286727)) (lf 15906218125) (lf 1712209) (lf 128108474212521)) (node (node (lf 25840603766799) (lf 1597475) (lf 25840603766799) (lf 25840603766799)) (lf 532505) (lf 52232641470535) (lf 62129722499121)) (node (node (lf 17593863929864) (lf 16107044931) (lf 17593863929864) (lf 17593863929864)) (lf 581699) (lf 8265136760400524181660) (lf 974951)) (node (lf 55528894341157) (lf 110514274869385) (lf 141302345441489) (lf 3162371))) (node (node (node (lf 11074084997) (lf 13422362648) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 132506252353743) (lf 62129722662957)) (node (node (lf 7674638256168252850316) (lf 109962437656616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16980123821) (lf 123159866687688) (lf 9445818464107209818288)) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (lf 97926681079912863791333380) (lf 52232909938719) (lf 8523833403)) (node (lf 1026919682631049348) (lf 1695949) (lf 4280131071041755430980) (lf 3309863))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 132503030833321) (lf 8855446076609906933904) (lf 139104127590573)) (node (node (lf 15944596496389) (lf 117659824472116) (lf 15944596496389) (lf 15944596496389)) (lf 69823216705567) (lf 53332555816989) (lf 2007267)) (node (node (lf 18144022437905) (lf 125359358771296) (lf 18144022437905) (lf 18144022437905)) (lf 47834058006599) (lf 123710025097375) (lf 17249050861)) (node (lf 2751782949) (lf 7315628109) (lf 4353900032388126785574) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 13087522846) (lf 92918464454789) (lf 92918464454789)) (lf 1466515) (lf 51132995625029) (lf 132507192058063)) (node (node (lf 810733704834072708) (lf 126456722931776) (lf 810733704834072708) (lf 810733704834072708)) (lf 17114325167) (lf 139103322218715) (lf 958565)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (lf 127007083520135) (lf 53332690051105) (lf 9445881518900173848766)) (node (lf 1925293) (lf 7449731143) (lf 7047274537) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 126453501706256) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 53331750395977) (lf 1080992018976014504)) (node (node (lf 96217938927759) (lf 15033172003) (lf 96217938927759) (lf 96217938927759)) (lf 1532059) (lf 64877025181766) (lf 508966138500743216)) (node (node (lf 102815008792731) (lf 17047249022) (lf 102815008792731) (lf 102815008792731)) (lf 1630403) (lf 9298167940976408625308) (lf 7986798679)) (node (lf 99517413531813) (lf 119310502109321) (lf 9445746397716005126304) (lf 3252619))) (node (node (node (lf 13221601413) (lf 15301640216) (lf 13221601413) (lf 13221601413)) (lf 62125695672337) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 3422724115) (lf 125355600674856) (lf 3422724115) (lf 3422724115)) (lf 16980025501) (lf 6376087635) (lf 958563)) (node (node (lf 423372451981025306) (lf 15772319828) (lf 423372451981025306) (lf 423372451981025306)) (lf 112713432342661) (lf 69825364418591) (lf 17114816731)) (node (lf 10847144907794593103878) (lf 1695939) (lf 130307497681061) (lf 3244331))) (node (node (node (lf 1630343) (lf 123155772080156) (lf 1630343) (lf 1630343)) (lf 132504104607913) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 46731190509573) (lf 12080472116) (lf 46731190509573) (lf 46731190509573)) (lf 106115691405471) (lf 53332555767885) (lf 2023651)) (node (node (lf 53330676293663) (lf 131956428636256) (lf 53330676293663) (lf 53330676293663)) (lf 56629748359175) (lf 140202699612319) (lf 572024230805094494)) (node (lf 97318121808009) (lf 15906513101) (lf 9076870068535266394278) (lf 3162443))) (node (node (node (lf 756683911430455428) (lf 123155906297886) (lf 756683911430455428) (lf 756683911430455428)) (lf 12148056213) (lf 522464291522641940) (lf 132507191861423)) (node (node (lf 1302675) (lf 138551351017536) (lf 1302675) (lf 1302675)) (lf 35738289045536) (lf 139103053766813) (lf 8389566549)) (node (node (lf 123708011454623) (lf 16913358972) (lf 123708011454623) (lf 123708011454623)) (lf 8486430125394151096454) (lf 53332622835744) (lf 141304359002305)) (node (lf 128655344124076) (lf 4058707078566841466894) (lf 7047258153) (lf 3285391)))) (node (node (node (node (lf 106662426886276) (lf 10469212184) (lf 106662426886276) (lf 106662426886276)) (lf 11879702695) (lf 53331750363153) (lf 1007723)) (node (node (lf 927828394321764486) (lf 1925155) (lf 927828394321764486) (lf 927828394321764486)) (lf 16980123835) (lf 14967038151) (lf 141303419363561)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734412161093) (lf 53332690034719) (lf 16577781975)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 6913040483) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 16107044888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783081) (lf 132505178579089) (lf 110016824868412175078228012)) (node (node (lf 1269907) (lf 131952670539816) (lf 1269907) (lf 1269907)) (lf 1135012671697289372) (lf 14832853203) (lf 974899)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 125908377247941) (lf 105785658223678075989245982) (lf 2072701)) (node (lf 11342766215) (lf 1925339) (lf 9003074085041039229092) (lf 3309875))) (node (node (node (lf 13745036271621) (lf 131951865233436) (lf 13745036271621) (lf 13745036271621)) (lf 1466419) (lf 14430150867) (lf 62129856897071)) (node (node (lf 83418980840616371454885892) (lf 139650057355316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 17114341567) (lf 53332555702301) (lf 2056403)) (node (node (lf 53328528777233) (lf 15772450916) (lf 53328528777233) (lf 53328528777233)) (lf 98530627489893313900199942) (lf 140202699514015) (lf 572022031244836926)) (node (lf 1044928033423917192) (lf 15906611405) (lf 1908841) (lf 3293515))) (node (node (node (lf 86321394720901) (lf 15771877406) (lf 86321394720901) (lf 86321394720901)) (lf 2023591) (lf 121510599237781) (lf 140203773255855)) (node (node (lf 14429708423) (lf 14228676692) (lf 14429708423) (lf 14429708423)) (lf 141300197744817) (lf 139103322218701) (lf 16980549861)) (node (node (lf 123708011454609) (lf 139654083887216) (lf 123708011454609) (lf 123708011454609)) (lf 44535120453701) (lf 123710025179345) (lf 141304224686305)) (node (lf 7315234853) (lf 14027448463) (lf 132506789404901) (lf 3187075)))) (node (node (node (node (lf 4630683653) (lf 12080021528) (lf 4630683653) (lf 4630683653)) (lf 11745419407) (lf 101553901350691461298487312) (lf 2056427)) (node (node (lf 44531361882121) (lf 98967321215016) (lf 44531361882121) (lf 44531361882121)) (lf 12953493677) (lf 123709622509769) (lf 141303419314353)) (node (node (lf 144131132739452940) (lf 131954818023496) (lf 144131132739452940) (lf 144131132739452940)) (lf 55530236715013) (lf 69825498701903) (lf 8523849851)) (node (lf 125905692565637) (lf 8560262142083443753096) (lf 1876069) (lf 3227941))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 132506252353681) (lf 139104396091597)) (node (node (lf 15944596496403) (lf 12080144436) (lf 15944596496403) (lf 15944596496403)) (lf 69823350956091) (lf 9224371956933029675162) (lf 811091)) (node (node (lf 1318945) (lf 15772336214) (lf 1318945) (lf 1318945)) (lf 7822338331541218279556) (lf 123710025162959) (lf 68727664967772)) (node (lf 15503581351) (lf 6241787981) (lf 9003074085041038983332) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 92369580261406) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11289668610479358230546) (lf 14430134419) (lf 69826438291503)) (node (node (lf 99516339626117) (lf 116561118134336) (lf 99516339626117) (lf 99516339626117)) (lf 12819325087) (lf 68725718556701) (lf 1728691)) (node (node (lf 53330676293657) (lf 15435915366) (lf 53330676293657) (lf 53330676293657)) (lf 127007486189767) (lf 9371954918370892693662) (lf 9445881521099734106334)) (node (lf 483375) (lf 5436465223) (lf 7584161895) (lf 3277149))) (node (node (node (lf 112710479093893) (lf 11274616867) (lf 112710479093893) (lf 112710479093893)) (lf 434217) (lf 9002984002601856041108) (lf 9372022478413690945710)) (node (node (lf 18143619751945) (lf 15301640259) (lf 18143619751945) (lf 18143619751945)) (lf 17248559265) (lf 121510330736797) (lf 16443547829)) (node (lf 319523) (lf 468418346611163144) (lf 123709890961569) (lf 1157564759124345056)) (node (lf 1417381) (lf 16040845519) (lf 132506789404841) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087408144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 53331750412361) (lf 132506789159081)) (node (node (lf 43432789811215) (lf 13422362659) (lf 43432789811215) (lf 43432789811215)) (lf 335897) (lf 531476438915366982) (lf 508967238281003088)) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (lf 680003) (lf 9298167940976811344028) (lf 974935)) (node (lf 55528894275589) (lf 128106595147913) (lf 9445746397716005191888) (lf 3187075))) (node (node (node (lf 13221568645) (lf 14227767320) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 123709085573265) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 116559507521576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16980123805) (lf 123159866671304) (lf 9445818464106941382832)) (node (node (lf 8117288054694580748428) (lf 125358553464916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 97926681115943859833552900) (lf 69825364451359) (lf 17114833147)) (node (lf 1368103) (lf 1679555) (lf 4280131071041755430948) (lf 3326247))) (node (node (node (lf 1171591) (lf 109961632350236) (lf 1171591) (lf 1171591)) (lf 106114751766673) (lf 8855446076609772716176) (lf 9298240007368016167084)) (node (node (lf 46731190542357) (lf 123157382692916) (lf 46731190542357) (lf 46731190542357)) (lf 69823216607263) (lf 68725718605909) (lf 2007251)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 56630151028807) (lf 140202833862815) (lf 16980484317)) (node (lf 3837138962656239321096) (lf 3984911095072614285324) (lf 4353927054535982366758) (lf 3162439))) (node (node (node (lf 110510650499205) (lf 109961766567966) (lf 110510650499205) (lf 110510650499205)) (lf 12550824083) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 954848892909928580) (lf 12885778496) (lf 954848892909928580) (lf 954848892909928580)) (lf 17114325151) (lf 123709890977949) (lf 958549)) (node (node (lf 123705863954589) (lf 16107044971) (lf 123705863954589) (lf 123705863954589)) (lf 127008023109831) (lf 53332689952801) (lf 9408965512754617893054)) (node (lf 1532079) (lf 5302181903) (lf 7584161893) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 15771762704) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 62127843418185) (lf 893035)) (node (node (lf 113810124972175) (lf 15301640227) (lf 113810124972175) (lf 113810124972175)) (lf 2056379) (lf 64877494984774) (lf 141303419363565)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 1728707) (lf 1826911) (lf 17114783975)) (node (lf 95119098552453) (lf 128107668971721) (lf 9445746397715736690848) (lf 3293443))) (node (node (node (lf 11074183301) (lf 15435874328) (lf 11074183301) (lf 11074183301)) (lf 62125695639569) (lf 114912724066449) (lf 68726792233005)) (node (node (lf 1220755) (lf 126455112319016) (lf 1220755) (lf 1220755)) (lf 16979959965) (lf 8255168603) (lf 958547)) (node (node (lf 423372451981025294) (lf 131955623329876) (lf 423372451981025294) (lf 423372451981025294)) (lf 125908377215173) (lf 69825364353055) (lf 17114816699)) (node (lf 11745435815) (lf 1794255) (lf 130307766132901) (lf 3309867))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 5704933395) (lf 1957999)) (node (node (lf 46732801187861) (lf 15772057652) (lf 46732801187861) (lf 46732801187861)) (lf 140200686117051) (lf 68725987057749) (lf 2023635)) (node (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 56630687948871) (lf 140202699579599) (lf 572024230805094462)) (node (lf 792726454291169416) (lf 14027432077) (lf 9076843046387410583718) (lf 3195211))) (node (node (node (lf 900799099506311300) (lf 125354929586206) (lf 900799099506311300) (lf 900799099506311300)) (lf 1098977826827436180) (lf 4280059003001081724948) (lf 140203773452495)) (node (node (lf 14429708435) (lf 139650862661696) (lf 14429708435) (lf 14429708435)) (lf 12953575601) (lf 123709890928845) (lf 8389566517)) (node (node (lf 106113677893777) (lf 17046683755) (lf 106113677893777) (lf 106113677893777)) (lf 8486466154191170060422) (lf 53332488618016) (lf 141304358904033)) (node (lf 1417261) (lf 14027448519) (lf 7584161865) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 10603446296) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 62127843385361) (lf 1941739)) (node (node (lf 927837190414786694) (lf 16107044899) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550840477) (lf 9076798002144061571270) (lf 132507191877809)) (node (node (lf 981886983818403986) (lf 126457259802696) (lf 981886983818403986) (lf 981886983818403986)) (lf 55530505183301) (lf 53332690001999) (lf 2023655)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 106993846205060452603936802) (lf 3227925))) (node (node (node (lf 1105927) (lf 16912449560) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 1466515) (lf 138549740404776) (lf 1466515) (lf 1466515)) (lf 1135009372759752860) (lf 16846135515) (lf 1007715)) (node (node (lf 10671579279) (lf 125358687682646) (lf 10671579279) (lf 10671579279)) (lf 117111747289221) (lf 123710025195735) (lf 68727732019293)) (node (lf 15503532199) (lf 1053962173398220994) (lf 8707908163813707907236) (lf 3326259))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 14698586323) (lf 69826572574799)) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (lf 106115691307167) (lf 68725987057693) (lf 2056371)) (node (node (lf 53330676293661) (lf 131956697071716) (lf 53330676293661) (lf 53330676293661)) (lf 98531217785703672605851654) (lf 8265145767599913156766) (lf 141304358985951)) (node (lf 1044931881915957384) (lf 15906480269) (lf 62129454243941) (lf 3342667))) (node (node (node (lf 95117487743109) (lf 131951999451166) (lf 95117487743109) (lf 95117487743109)) (lf 135252682358950) (lf 9003002018649834406084) (lf 9372026984762366017742)) (node (node (lf 1761439) (lf 14362894422) (lf 1761439) (lf 1761439)) (lf 141300197744801) (lf 123709890863261) (lf 16980549845)) (node (node (lf 864779649745649808) (lf 139654889193596) (lf 864779649745649808) (lf 864779649745649808)) (lf 40136939708425) (lf 123710025179297) (lf 141304224686273)) (node (lf 11879686309) (lf 14966972615) (lf 128108608659657) (lf 3219847)))) (node (node (node (node (lf 4630814725) (lf 12885426200) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 123709085573321) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 105564391079976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953493661) (lf 123709622493385) (lf 9445818464107210014928)) (node (node (lf 88521223397525) (lf 138551887888456) (lf 88521223397525) (lf 88521223397525)) (lf 55531042086981) (lf 53332689936415) (lf 8389615707)) (node (lf 125906229436549) (lf 745551) (lf 59930162520133) (lf 3326245))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 8855446076609906966728) (lf 139104396091565)) (node (node (lf 46730922074131) (lf 13087703092) (lf 46730922074131) (lf 46730922074131)) (lf 35738356146207) (lf 1810525) (lf 4501537042519412064306)) (node (node (lf 18144022470681) (lf 131955757547606) (lf 18144022470681) (lf 18144022470681)) (lf 8412634141899923931268) (lf 140202833862871) (lf 68727664902236)) (node (lf 15503515783) (lf 7315529805) (lf 1892455) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 98966650126366) (lf 92918464454791) (lf 92918464454791)) (lf 1482931) (lf 14698569875) (lf 110620845065368920025317422)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (lf 17114325179) (lf 68725718491165) (lf 9224480056518695862450)) (node (node (lf 53330676293649) (lf 15772467302) (lf 53330676293649) (lf 53330676293649)) (lf 113812943986823) (lf 9371950412022486253726) (lf 9445881521099734106302)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 62129454243913) (lf 3211615))) (node (node (node (lf 774704907479523460) (lf 12080021539) (lf 774704907479523460) (lf 774704907479523460)) (lf 434201) (lf 9003002017000365523092) (lf 1974385)) (node (node (lf 2214797333) (lf 15302418532) (lf 2214797333) (lf 2214797333)) (lf 1153027620231053472) (lf 139103053717661) (lf 16443416757)) (node (lf 417827) (lf 468418346611146760) (lf 141302345474257) (lf 1157564759124345024)) (node (lf 15906218149) (lf 14966972559) (lf 128108608430249) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d424bcc349090d 0x112c245497b8e3a 0x1ce435c846892fb 0xb3c16c81ec92ff) (w 0x1acc35c8750859f 0x260e3b985909303 0x122624786b30911 0x123e388854f092d)) (q (w 0x15aa4c2c3490911 0x1b142de498789a6 0x1b6c2e645b78b6e 0x22c05145bd8da2) (w 0x1d724c4c3b70106 0xcfa4c5c6cf0daa 0x11dc23d86370062 0x115c37b87290e92))) (q (q (w 0x47c0588114931b 0x49c1468118823f 0x120436384788233 0x120636a847a88f3) (w 0x1d224c7c6f70e92 0x11aa4c8c6f70e4e 0x1c7439e49938896 0x38c198847c932b)) (q (w 0x1e8e3f687a2932f 0x234446986371191 0xb3416b81ec9333 0xb5e2ca85c0859b) (w 0x1a2a4cdc7f70f9d 0x1814471499d8bba 0x173a4cfc89f11b6 0x26861b08715036e)))) (q (q (q (w 0x237c44f88db11ca 0x268c2ff88e49347 0x1d324d1c89f11b6 0x1ae43a649a58e3a) (w 0x14642b649a7890e 0x11c637384709353 0x7b24d5c32908ed 0x26b60c6819512aa)) (q (w 0x11ba4d7c5d91289 0x1c0c3a7446f8dce 0x26ce0c681ec9363 0x11e24dac24103d9) (w 0x1bdc46149b78652 0x1f843ea49b98df2 0x26ee0ef83a30f5e 0x26f630c866b03d9))) (q (q (w 0x269a4dfc0db0029 0x521f3c3e707d6 0x1e4c3d843eb86c6 0x115423d47b183be) (w 0x2706225846c934f 0x270e1cc83c90735 0x11e24e2c1f703d9 0x271e19484fd01b2)) (q (w 0x272641a85e71059 0x6dc4e5c7170ba1 0x273e16f81ec939b 0x20da4e8c6dd08fd) (w 0xc341f549d3899e 0x27562ca85a887d7 0x1d424e0c6e71381 0x1ca425e49d78e46))))) (q (q (q (q (w 0x1ebe3d781de93b3 0x75a4edc6510ea9 0x19f24eec5ff0372 0xf441db49df87f2) (w 0x1b243a449e18966 0x117c08884bc93c7 0x279632885c08223 0x93417f49e78b2a)) (q (w 0x27ae12286a893d3 0x1b0c3b049ed8c7e 0x27c64c0848a93df 0x75a432c8650029) (w 0x1cf24f9c607049a 0x38c4df49f589ae 0x27de3108740937f 0x26da4fcc4b70dbd))) (q (q (w 0x12fc39e49fb89fa 0x11f44f0847a93fb 0x27fe36a876693c3 0x1b7a500c32f0b71) (w 0x53440b47318e62 0xe8c4cd87e89407 0x1c9c3ae4a058cbe 0x28263f9878a940f)) (q (w 0x16cc2dc81ff0c95 0x7ec0ff81d89417 0xaac0f64a0d8c96 0x28243e84a0f8532) (w 0x9ba504c3a3000e 0x66413749b39366 0x28463f987d08333 0x121a509c6b70b4d)))) (q (q (q (w 0x16ca50ac70b0a32 0x1cac36f4a178c86 0xabc0f6426784ce 0x1e4c3c8429b8536) (w 0x11a435e85a4855f 0x1e4e13186de8f23 0x1ce250cc0ed102d 0x1ca436f4a1b8e3a)) (q (w 0x1344067846a943b 0xc6446d4a1f8de6 0x104c2b74a2191c6 0xfbc32083b69447) (w 0x289618686a70d42 0x289e35381fb0d3d 0x7b2514c69f0c9a 0x18a439d4a2b8e5e))) (q (q (w 0xbfc15182cc945b 0x10642b64a2f82ca 0x28ce18c84689463 0x15ba51ac0c7107d) (w 0x1e2c0034a37880a 0xf34326478b8f1a 0x1cc23c6c6a10d4e 0xc644644a3988b6)) (q (w 0xf0c39c4a3b9182 0x28fe12f88ce947b 0x2a2520c1b303d9 0x1eb40ef4a438496) (w 0x29160db88a48f5b 0xe8a523c6b70b49 0xa440f647d18fa2 0xaa414b81ec9493)))))) (q (q (q (q (q (w 0x293647488411497 0x187436b828f1365 0x293e35c873c9367 0x143c3b34a5188d2) (w 0x43e08784bc94a7 0x99a52ac72d0a9a 0x94038426788ba 0x28d60658a3494af)) (q (w 0x11b2322c6450b69 0x54c4204a598626 0x1aec3a84a5b82ba 0x1e1c3c280068d77) (w 0x1e1e268846a8f0b 0x15aa52ec4d10ad5 0xb543af4a5f82a6 0x28ae30e8a2a94c3))) (q (q (w 0x15aa529c71b14a5 0x1c9c3af4a638a1e 0x299e19d85b894cb 0x1ce2534c0330029) (w 0x29b63758a6b8c42 0x11e2537c2e70ecd 0x146445c4a718676 0x99436f4a739152)) (q (w 0x227a53bc45914eb 0x13444c94a79836e 0x15aa53dc0cf0de6 0x266c3ef4a7d8286) (w 0x14d629a899b8746 0xad253fc29d1491 0x1bac4fb4a8183fa 0xacc0f182b89507)))) (q (q (q (w 0x14b416187508567 0x1a9c1e686a08573 0x6660cc8a48950b 0x29261a4852d0911) (w 0x1234543c6bd0b81 0xbfc11d8a7e9513 0x2a3605780e69517 0xedc08b80930275)) (q (w 0x11fc27784e30ae2 0xcc0f3829f08fa 0x5b44df826f0332 0x2340534117802a) (w 0x15c6328874c8333 0x26ea547c4dd08d5 0x3ea084c1090216 0x7b2548c00b0012))) (q (q (w 0x7e41294a938ce2 0x125a54ac2ff0436 0x19443454a978a7a 0x116c29b84969533) (w 0xb5429f87609537 0x25b453f4a9d8e32 0xa8c0f64a9f8542 0x151c3b04aa18526)) (q (w 0x2a962ca85c29547 0x1c74553c4dd0e79 0x19ea555c6ed1553 0x19744dd4aad87f2) (w 0x1af42e2465d8cb6 0x2ac62cc85cc955f 0x170a559c6511549 0x8f417f4ab58ca2))))) (q (q (q (q (w 0xbfc1688aa0956f 0x2ae411e8aa09573 0x2af621585909577 0x7142d34abf89ea) (w 0x165455986eb0c42 0x109429e858e838b 0x71638481c49583 0x1cea042c0850211)) (q (w 0xd0c2e941098c42 0x14b443c4ac38c9e 0x11e2562c94112ee 0xa2c5404ac7897e) (w 0x105c1bf4a8184de 0x2b2e10a82fe9593 0x2b3614e8a7f059a 0x8ec567c08d044d))) (q (q (w 0xa7453f8acd059a 0x2b460de8276959b 0x1654569c3490b89 0x2b5e32785c095ab) (w 0xbfa56cc6e31329 0x87c10a87650aee 0xb44389877304ee 0xd24557848c95b7)) (q (w 0x127c24c88251052 0x179456c84dd104e 0x9dc0d381bd105e 0x45a557c70304be) (w 0x14b440b80f301da 0x127c41283490912 0x20a456c84dd104e 0x1b3c38b8719105e)))) (q (q (q (w 0x2b6c41c8aaf0d82 0xa7c40a825f1046 0x20dc4198a7f05a2 0x45e13e881d0542) (w 0x8f4113864f0e99 0xcbc41681c5106a 0x205c2968985104a 0x11dc4df80f3008e)) (q (w 0x9f440e882308f6 0x1b3c360871d0e06 0x20bc2f287191052 0x2b620e2c2d10e2e) (w 0x20dc0e28aaf897e 0x26fc557847a838b 0x2aac41381c50376 0x207441186c10d9e))) (q (q (w 0x29a20e2c83704fa 0x2abc23d84790172 0x208c37f89bf04de 0x2aac41349bf906e) (w 0x71413b81bb137e 0xb4414f881504be 0xa8441b883314fe 0x71608b827d103a)) (q (w 0x2bc4f0897d104d 0x151c29f80fb1052 0x1b0c36a850f0a86 0x20bc3af87650e0a) (w 0x9dc0de821f0376 0x71441c87130ee6 0x208c53f82d1022e 0x9f440e825f1066))))))) (q (q (q (q (q (q (w 0x716381897a822f 0xb5413b49bf8a5a 0xc4c2d449e18e26 0x2a763b98a9c94d3) (w 0x45e1438117103d 0x137422586e308d5 0x17cc2f2891695bb 0x276e38189da95bf)) (q (w 0x2712570c3490919 0x1142e749c5842e 0x2b961a1837c95c7 0x25f2573c6e7151d) (w 0x143c0e24ae98e0e 0x2bb632889a495d7 0x9ba577c52d15d1 0x1a9a578c6c50db6))) (q (q (w 0x1a579c601086e 0x8f453f42af855e 0xb44565827695eb 0x1b0c3608a609597) (w 0x17c42f6895695ef 0xbfc1688a7e95f3 0x2bf638582b895f7 0x9ba4e7c2e5139d)) (q (w 0x9da57fc6fd033e 0xb943af8b01843e 0x2a62581c7130e4e 0x1c5c5684a99882e) (w 0x2c1e1a18486960b 0x1a22584c1fd04dd 0xa3c36f46898ca2 0x2c3615d82769617)))) (q (q (q (w 0xae2587c5950b89 0x2b5215cc70b0e3a 0xaec4df4ad58e1a 0x97c5818a0e9623) (w 0x2c4e515875e9607 0x11f458ac32f0345 0x17ec1cd4b1784de 0xb3417f4b19886e)) (q (w 0x105c3fc4b1b82da 0x45e1418116963b 0x7b258fc4f108f5 0x217a590c2a5052a) (w 0x33c5474b238a5a 0x79c15b4b258de6 0x86c53242b783c2 0x1b5c3af4b279642))) (q (q (w 0x2cae2cc85ca9653 0x9f4596c2871039 0x2c661b28b18965f 0x1d943b0866b1455) (w 0xe8c50887c09663 0x189c599c3251423 0x2bd457d4b358c42 0x1d8c365876495eb)) (q (w 0x215454789728ec7 0x247c18c89588ecb 0x1cce30e8732951f 0x19da33ec6190cf9) (w 0xc341b846778c32 0x19e630c867886e3 0x166a1b6c30d06d9 0xc341b5459b8622))))) (q (q (q (q (w 0x1186187846086d7 0xcf21a0c30b0681 0xc2c19f433d8616 0xdbe186836e867f) (w 0x192233dc6190cf5 0x185c32546498c2e 0x191e30b86468c97 0x277a326c6170c99)) (q (w 0x186455649df8c32 0x18d63078634955b 0x18c2319c60f0c65 0x5f40d546318c1e) (w 0x6b60be81ac8357 0xc9a12ec17f04b9 0xc0c19243278606 0xd561828354864b))) (q (q (w 0xd5a1acc30506b1 0x5ec0c44357860a 0x198630886608313 0x197a191c3030645) (w 0x184c2cb465f8c22 0x62e0bd818a8b2f 0x28024eec06313b9 0x1bd43224a018df6)) (q (w 0x299e37d8a668c8b 0x25e256ac5db15a9 0x7945124afb8e1a 0x26ce36189b283cb) (w 0x2aca506c6171419 0xecc4c64a258bae 0xf9e29483e6931b 0x1ce2559c4d714f9)))) (q (q (q (w 0xbec5934b378dda 0x2cd63078b34964f 0x2b3232ec6110cb9 0x177c54c4acd82d2) (w 0x262600889889533 0x1a570c70d15c1 0x1e24003478f8f1e 0x1e263d481de800f)) (q (w 0x9720efc7ab03bd 0x1edc12e47a98f6a 0x1eae3e683a284bb 0xe8a3dac7cf0745) (w 0x1f541d147b78fa6 0xe8e3eb83a28f9b 0x1f1a2cbc7e30b2d 0x1fd43c447c78fea))) (q (q (w 0x1eae3fa87aa8f13 0x77a003c7f7000d 0x1fdc3da41df8fee 0x1e5e3f987968f6b) (w 0x1e823cec7f30f39 0x1fcc3e047a18fe6 0x1f2e3f987ca8f83 0x1f0a3dbc7ed0f6d)) (q (w 0x1f843ed47c38fc2 0x1e3e3f0878e8f9f 0x1e7a3e6c7e10f99 0x1ef43d3479f8f7a) (w 0x1e663de87988f4f 0x9723cdc7bd0f35 0x240c00a425d8f7a 0xeb61d680148f7b)))))) (q (q (q (q (q (w 0x52187c30f0029 0x221400a430b8616 0xc0618080148fa7 0x52186c30d0029) (w 0xe9c00a43118622 0xece1d98014874f 0x523eac8a30029 0x23cc00a47d791fe)) (q (w 0x1f8647a80148fb7 0x523f1c8d90029 0x243400a47ed9212 0x1fd648380148fe7) (w 0x523fbc8f70029 0x208c00a48859202 0x228e47d80149047 0x5245fc8bf0029))) (q (q (w 0x211400a4807900e 0x4e00983b6802b 0xeda006c00d076d 0x6042cb40118022) (w 0x165e3848a24876f 0xf9a422c3a91319 0xbbc59343e78e16 0x23ce1818b3491b3)) (q (w 0x245247ac0091311 0xe7247bc5f30bda 0x23ee21b8601065e 0x173a084c6eb0211) (w 0x24060db88ff8e2e 0xf4c324c2030c91 0x7540fb81a49207 0x241e0dc85ff13ba)))) (q (q (q (w 0x1b5c3978b090569 0x10dc303839a856b 0x23041a488ca9213 0x114c1a5878a921b) (w 0x232a4c4c48b0912 0x9ba4c6c8d10ca2 0x1be412f8a258326 0x23442f388c8964f)) (q (w 0x256c2f38974966b 0x21bc2f588669673 0x179c2f789149677 0xad636182b4967b) (w 0x2cfe2ec85e712c1 0x161a324c6490e91 0x2d0e2a18b41884a 0x2d1637286e91191))) (q (q (w 0x2d1e23b83d30c91 0x2d2646085eb1191 0x75413b82df1389 0x198c2fe85bd03ae) (w 0x4ba4e2c1b70e26 0x4bc043812d010a 0x21e0db85cc810b 0x180c2cc812d8cc6)) (q (w 0xb6417f412f8e26 0xbfa46ccb2111b2 0x2c8411d8b4b85a2 0x2d3e189847e969b) (w 0xc8a5a8c15d1445 0x1adc39c4b538f7e 0x28225aac6eb0b4e 0x11c2504c44f089a))))) (q (q (q (q (w 0x10442b74b57818e 0x2d6e393876096b3 0x91e123823b03d9 0xe8a4ebc51313ad) (w 0x1a1a5aec40b0822 0x14542b54b5f8c46 0x1f343f3863496c3 0x2d8e2cf86be8c6b)) (q (w 0x15aa5b2c4c108d1 0x2da62608b678a26 0x21ea5b5c71116b5 0x2d825b6c2d305aa) (w 0x13345ac44c18982 0x154c16d8b6a899b 0x13145b34b598eda 0x2d861ad848e898b))) (q (q (w 0x11ea5b3c4fb1355 0x4c3f14b6f81c6 0xdfa5b8c00d0022 0x443f94b738632) (w 0x2d6a5bac971001a 0x12fc2354b778eda 0x2dee162875096f3 0x5ec0c085a7111d)) (q (w 0x2dfe07b886096fb 0x16925c0c0f90fe5 0x133c2b74b838c42 0x2e1e38e8108970b) (w 0x2d5631084cf16a9 0x1ce25c4c2d50ecd 0x126c23d4b8b8c2a 0x2e3e390873c971b)))) (q (q (q (w 0x1d3a4cbc6ff132d 0x11a2105c20b041a 0x18ca5c8c3070606 0x18ce30787ab0fca) (w 0x106c3ecc7ab0fb1 0x1c541b084968fcb 0xc8c15787c49727 0x2b3a3e2c303003a)) (q (w 0x1da45034acf85c6 0x2e5e1738b5a972b 0x283a5ccc6130b4d 0x2cc25cdc619043e) (w 0x2e763b882d5053a 0x2e7e07c80f10fd9 0x1e425c5c60f1715 0x1ce25d0c62b063e))) (q (q (w 0x2e8e31583bb148e 0x2e96430855311dd 0x83610682091549 0x2e9e1f183e90b81) (w 0x2ea6150829f10ad 0x1a9a5d5c3bb0645 0x16542d24bad8cc6 0x2e3622a8b8c975f)) (q (w 0x2ec630a86110e99 0x2ece3b4876d11d5 0x2ecc477877712e9 0x1f1623387c49767) (w 0x25cc476877112ed 0xf142d24bb39766 0x2ede1b085ca976b 0x11fa5dcc6630bf6)))))))) (q (q (q (q (q (q (q (w 0x1c145874bbb88aa 0x2ef602d837c961f 0x14742b683e10e99 0x2e663078b98977f) (w 0x1cea5e0c62d0e75 0xcc1854a47948e 0x2f1620a837e9787 0x2f1e3168a131781)) (q (w 0x3400980110fad 0x2f2e0f987409793 0x1d843b386630f05 0x2f3e3828aa4979b) (w 0x1fb25e8c5210389 0x38423f4bd381c6 0x23a45b84bd588aa 0x2f5e392874e96e3))) (q (q (w 0x2f6623e83d10a11 0x25fa5edc0130619 0x197a5eec3bb077e 0x133c2b54bdf8fe2) (w 0x2f8e38f873c97c3 0x2f962fd86630b99 0x2f9e33381bd0b99 0x1fda5cec7131739)) (q (w 0x24f4009800d0022 0x2fae369876697d3 0x98406d8b09162d 0xe5258bc9970dfe) (w 0x273c3b04bed8652 0x2fbe39387690556 0x1d4a5f8c44d08d1 0x2cc23a9c7550d62)))) (q (q (q (w 0x2c4a3aac771059e 0x1dc4124823d059e 0x2fce18e837a9627 0x2fd6375862b0e71) (w 0x2e4e24d84551725 0x11ec23e83d1067d 0x2fe600580db17ef 0x15aa5fdc6670ba1)) (q (w 0x135c2b54bfd8a42 0x147428987cc97ff 0x147428987d09803 0x2d962268b648a27) (w 0x2dd64b8801316e9 0x10fa601c6210d19 0x88c53f4c0587de 0x2a2e0b48acd1516))) (q (q (w 0x2b36124823d03d9 0x9ba603c4150ad9 0x18843c84c098dae 0x523c8c6f1099e) (w 0x20ea605c0e101c6 0xd8c5ed4c0d853e 0x443fa4bdb86b6 0x15ba607c9690026)) (q (w 0xeec2d24c1196ba 0x305606d830c9827 0xe7260bc455132d 0x1c7c39c4c19865a) (w 0x302e06d8c0a9837 0xe4a2cdc61b0b35 0xe4a60ec39b004e 0x36c23e4c1f8682))))) (q (q (q (q (w 0x308e11186789843 0xe52612cb6b140e 0x10bc1ca4c278082 0x28a2614c067065a) (w 0x13ec4c84a298cd2 0x2340524c2b8c7a 0xb8c568423f847e 0x30b6044809e95a3)) (q (w 0x2b9a5e2c0591789 0x18ac2d24c2f818e 0x15b2618c6eb062e 0xf41aa4ba7974e) (w 0x30d63e187e69867 0x30de1f083dd0b81 0x1943f14ba7974e 0x1fa43304c3980be))) (q (q (w 0x30f63758a509877 0x125a61fc1af04ed 0x7d40c44c418a92 0x2ee63888bb89887) (w 0x11c2096c5fd0259 0x170a622c3210192 0x1c6c35b87670c9e 0xdb2623c7050e7a)) (q (w 0x341864c4987f2 0x11f427784e3015e 0xdaa625c04d08ee 0x313602683f7092a) (w 0x141a627c51b0ad5 0x301a283c50d0752 0x84041450d82b6 0x163a603c0a5014e)))) (q (q (q (w 0x314e2a28c51883e 0xdc2576c70915d9 0x1c4c53243f787ee 0x315e31b874898ab) (w 0x2d2a46cc71311b1 0x316614a8b21159a 0x291a61ec3191879 0x291e18c86210dd6)) (q (w 0x2c4e38786631625 0x2b8a62dc31906f5 0x18e435440438086 0x317635c848a95c7) (w 0x122a62fc61f0b49 0x179c45a4c618e0e 0x19ac5904c63915a 0x1db446c4c6594ca))) (q (q (w 0x319e3b68a6491b3 0x15b262cc77718b1 0x10642b74c698826 0x194c1a385c098d7) (w 0x31be2878a5c98db 0x22ba638c13d14c5 0xde2639c8a50bc6 0x265445c4c758692)) (q (w 0x2c561988b1498ef 0xc9263ccaf10b71 0x68a3c2c7850f7e 0x229a63dc26f1612) (w 0x1774344497d92fa 0x31fe22b847e98fb 0x31a2640c71316ed 0x15a2641c1430a42)))))) (q (q (q (q (q (w 0x146c2b64c858a36 0x32263788a32990f 0x11fa645c70b12f5 0x88c5804c8d9786) (w 0x323e58a84789603 0x324607180db0fa9 0x19e2649c2851035 0x9fc44e4c9587fa)) (q (w 0x2d5e18c8b56992f 0x206c13f829f1139 0x326e59489e09933 0x20f264ec1bd0ce2) (w 0x70264cc4d71932 0x5242b541c18096 0x32860a98a5c993f 0x9dc057804b0fa9))) (q (q (w 0x329662e874c9947 0x22dc41e8c9914bd 0x9fc44e82a1053e 0x324e649889f1036) (w 0x11aa653c0590209 0x195c3a64ca98196 0x18ce0fa86329957 0xd141f3c3e707d9)) (q (w 0x1c242b843ed8cae 0x2e0e3758b828ae3 0x11da656c79d0fa1 0x86c5504caf88aa) (w 0x32c651782db0ec6 0x28aa659c285113d 0x273c3b187611602 0x32de659881a996b)))) (q (q (q (w 0xb4c45c852110b9 0x3dc42e4cb985aa 0x29ce45c8a730a42 0x1b8c64c85dd188d) (w 0xa840de88b7115e 0x1c4c65c88b314fe 0x69c2878b9d116a 0x32dc6498a7313c2)) (q (w 0x206c13f889d04be 0x22e43b98af694e7 0x20f458084dd15b2 0x229c45b829f14fe) (w 0x1b0436486ff0df2 0x324e53988ab1166 0x1b54057847b12f9 0x1d7c38288a901f6))) (q (q (w 0x5b428785730a7e 0x32d458081bb115e 0x1c4c4f08c9d1596 0x29cc455877315b6) (w 0xb4412f829d1926 0x31dc4bec8b314fe 0x2b6e15088b70dc6 0x31de24f832f08ed)) (q (w 0x8a44008a991169 0x5b458d8a8b15ea 0x22ac4598a4910ba 0x22bc38c88a914e6) (w 0x7d432e4a998e2e 0x16a42d2874d058a 0x3cc42e852d137e 0x22b418985950bb2))))) (q (q (q (q (w 0x265c63b84770faa 0x2a64452849f162e 0x1c6438b88a9115e 0x22ac450887d0d9e) (w 0x1b8c14e8c9314e6 0x25f445c871d0e06 0x229c26584df097e 0xa8445b8adb09ba)) (q (w 0x323a450c29f107a 0x12644d34a99893e 0x229452488a9134f 0x22bc42e826f1532) (w 0x6ec0de816d1922 0x229c45082771596 0x22ac56d84bf09ba 0x20f414e8c9314e6))) (q (q (w 0x29fc168825f053e 0x22e415088b71166 0x11643ea48a192fa 0x2b6e6488aff08f6) (w 0x22a44578a4910b9 0x9dc38c871701e6 0x164564485d8376 0x20c0548801115f)) (q (w 0x116423f8313066a 0x2bfc2c28a570faa 0x21746488adb04de 0x13744538109115a) (w 0x22942f78ad9097e 0x97c41e8a731156 0x9ba041c71d1036 0x42445645859532)))) (q (q (q (w 0x38c65186cf18ee 0x29cc455825f0b0a 0x22d445b871d155e 0x161455588a68b0b) (w 0xbec17e88b50106 0x29cc45588a10ef6 0xa7c41e829d1926 0x29fc16882a1116e)) (q (w 0x20e4be88b91166 0x125a2c2c4370d51 0x5d45a64801809a 0x206c0418c9690bb) (w 0x228626e8b568107 0x32ca452c0dd15fd 0x169a041c81b0106 0x15aa453c5950bae))) (q (q (w 0x26c24bec4c30a22 0x10dc2c749b18e3a 0x12b42354a57893a 0x32c2364a738956) (w 0x2a6618183070dce 0x11ea56dc5990dbd 0x15ba5a6c4770062 0x19ac3b14c8f82a6)) (q (w 0x324e0a58a309923 0x161a64bc51b14f9 0x11e264cc437093a 0x172a651c0df0662) (w 0x198c3ae4cb386ba 0x1c545db4cb78e1e 0x32ee2a187629973 0x17cc1bd4cbd8cd2))))))) (q (q (q (q (q (q (w 0x68265fc303060a 0x16c65f4cc183fe 0x330e197847c997f 0x331633485550ec5) (w 0x18f460fcc1d183d 0x331e2c28437093a 0x2c7a664c0c708d9 0xf4423e4b1f8dee)) (q (w 0x2f6423d4ccb88f6 0x33360a6856a97b3 0x1d82667c6370b69 0x330a611c75d1846) (w 0x1bdc5b34cc38df6 0xe725b3c4550936 0x19a43b14cd18842 0x315e37a8c5699a7))) (q (q (w 0x1b2e36586d51001 0x1aa266ac6511361 0xcbc23c4cd7849a 0x336e22c847a99b3) (w 0x192a66ec2170d49 0x11646614cdf840a 0x338e2cc85b899c3 0x1d8a672c53713b1)) (q (w 0x1d22673c3f107e6 0xf241e684770daa 0x80c3254ce98dee 0x33b622d880099d7) (w 0xe4a677c4210d4d 0xd6c2108601065e 0x33ce33686a099e3 0x11a267ac36d092d)))) (q (q (q (w 0xcbc6574cf7899e 0x33e636c85b2995f 0x16ca67dc7271539 0x1b1c36c85b91982) (w 0x33f621b839c9983 0x279267fc1b703a9 0x1d224f2c309060a 0x1bd439386370ed2)) (q (w 0x340e10886609a03 0x341627886f708ed 0x341e278876b1321 0x9ba684c3a90ab5) (w 0x29ba685c25f0dfa 0x6546854a6f8e26 0x32065b68c809a1b 0x210a65fccbf1041))) (q (q (w 0x752687c0c7053e 0xd02688c5ff00d2 0xd061c98c1d07a6 0x1dbc1d284251451) (w 0x3400987e09453 0x19ea689c92d0022 0x8d44da4d158436 0x345e38b8276936b)) (q (w 0xdc268cc44b0919 0xe4c1ce83f9008a 0x347638785ca9a37 0x347e1e284ab0745) (w 0x17423c9c7170f25 0x6822e8c6630e1e 0xab44204d218066 0x171410881aa9a47))))) (q (q (q (q (w 0x16644804d258b82 0x31b62ef8c6c9a4f 0xaba501c15d1405 0x2942694c0c301a2) (w 0x4c4114d2b899e 0x34b6419800d0022 0x3396272845b19c9 0x34be20f842b0021)) (q (w 0x34c62f185ef12c1 0x7b262ac9cf18a9 0x34ce3a482030516 0x303e4b4800d181d) (w 0x860158021039d 0x34d60178023039d 0x3102657c6fb195d 0x27d2620c71108b6))) (q (q (w 0x52c2b64d378e3a 0x349a69dc4151a73 0x13bc4d54d278bf2 0x89420086789357) (w 0x100636b8aca844b 0x14b438182c313e1 0x34f62258ae093e3 0x2b4a69fc2d1187d)) (q (w 0x2b4e0c0817d0e1a 0x350644b8ab51121 0x225a6a1caaf08fd 0x180c6a04ab5956a) (w 0x5f4143887d0bf2 0x350638185d50302 0x181c6a2c28710f9 0xc643108887112e)))) (q (q (q (w 0x35044478b7d0b52 0x1b8c2ea818102f6 0x1eac22883549a8f 0x22442e185c50cb6) (w 0x225c3df85fb0f8e 0x16a431586210646 0x350435f888f16fa 0x14000817f02fa)) (q (w 0x224c441818102f6 0x1c7438186e30baa 0x640c8d4706e6 0x1637f80e31449) (w 0x1407880f90fa5 0x17f44488ad31116 0x2df4310887d112e 0x221c6a0888f050e))) (q (q (w 0x20646a388890002 0x637185d504be 0x2ffa0bdc49b182d 0xa1440c417f82ae) (w 0x22540d78a7e8647 0x226c191888113c2 0x20646a2825f0002 0x415088988003)) (q (w 0x419188808003 0x64c01181d48003 0x10413681d486ab 0x413883550fa6) (w 0x29fc44047c7815e 0x1f1c13b81af050a 0x1f1e40c825f112a 0x22042ec824d1569)))))) (q (q (q (q (q (w 0x216c0ca89f1111e 0x10407981d503ae 0x2bc13a83550fa6 0x1c04000818102fa) (w 0x1c5c44887131136 0x1f1e3e387191116 0x223428c815b0ad9 0x101421d84370ffe)) (q (w 0x194444b824d0d46 0x170c30f88870c9e 0x6040be8b7d15a6 0x5f644785d90dca) (w 0x2b720c0c21703a1 0x64c0e847ff818e 0x9dc07882170fa6 0x1c6407c8001035e))) (q (q (w 0x225453f47d384be 0x226a42dc3231102 0x222c380889102fa 0x1f4c13b8d1713c2) (w 0x220442d82d1035e 0x20643e38d0d0646 0x20646a2800104be 0x5f6287848a8003)) (q (w 0x2ac2191c52d0915 0x1b9c4c947c7837a 0x216e2688a7c8fa7 0x2ee243ec52114f9) (w 0x126c66148818b32 0x1c3c532488388aa 0x16645db48878cc6 0x222e1e183789113)))) (q (q (q (w 0x1d8a446c18d03a1 0xcf2447c64f0a1e 0x14643a6489187a6 0x135c2b748938e3a) (w 0x225e2678992912b 0x2fea44cc70f0ec1 0x116458b489b8366 0x29fc1678ab694fb)) (q (w 0xb544f44ab1853a 0x17341fc836a956b 0x2b4e3278686956f 0x2c5e37d832f08fd) (w 0x313a55bcab71201 0x19a46774b7d8292 0x206613f8818976f 0x16ca5dcc18f03b1))) (q (q (w 0x98c13b4bfb879a 0x313e0cb85b6982f 0x33be0db824b03ad 0x16420ccc2370331) (w 0x1f1a6a0c437093e 0x10142b647c78e2e 0x1341b54d458a1e 0x352616a8c669a8f)) (q (w 0x1b6c2448ac31949 0x2b0e28c871704ee 0x2682587c5d9161d 0x10c435449a18b32) (w 0x206443f4d4b8c7a 0x143c63440018002 0xc2618483b69033 0x20821dbc3d719bd))))) (q (q (q (q (w 0x1da4443487f9532 0x2a6624d8cae910f 0x2d0a47dc49f11f5 0x1bfc5ea4b438ede) (w 0x2f3e2ec8bce97ab 0x2b42096c70f0259 0x1bec63b4ad18e2e 0x32be1e58ce898ef)) (q (w 0x33c25b7c6ff16dd 0x1c244f24cdf8936 0x33a63078d1e93cb 0x268244dc5fd1135) (w 0x13a442249a18bf2 0x175e2eb89e6908b 0x2fe215ac7270569 0xec451449e78dfe))) (q (q (w 0x2fe63778d369453 0x2942483c009120d 0x183c31a4a518dda 0x2fbe3898bee8c6b) (w 0x2fd25d0c6ed1741 0x1abc5274bf5877a 0x30963888c2499e3 0x3272558c7711561)) (q (w 0x1de442e4c9d8e2e 0x2a263868a8890bb 0x34625c1c5e71705 0x1bac5d14d198e0e) (w 0x2f763768bdc9747 0xfb25e3c1f1178d 0x1c4c65a43ed8a52 0x32963858ca4996b)))) (q (q (q (w 0x31925e6c70f1799 0x1dd46634c658eda 0x2b0e3838ac2998f 0x1112623c6e3188d) (w 0x3aa222c447074a 0x1572074c0e90016 0x20a075c559075e 0x1c242eb44478506)) (q (w 0x157622c89e68ab3 0x241a2ebc70b1125 0x13645d0489380c6 0x279e1728c9c920f) (w 0x2f725d0c3bd1745 0x1bac5e34ba389b2 0xfb620483ec978f 0x1e12204cadf18e5))) (q (q (w 0x1dac50347858002 0xd24229848c95bf 0x10dc2514bdd8e1a 0x2e5a639c58b0b1a) (w 0x16c419f4b978e26 0x17022d8cccb0066 0x347e2ca8c9d8692 0x121c1bc8449169d)) (q (w 0x1c9c3b68898969f 0x2f264aa8bc89133 0x1c9c69bc7130dbd 0x10dc24f85869a9b) (w 0x35461a5848c9a9f 0x1ab635e86ad08d5 0x16426a9c0390355 0x10dc24f84f302e6))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c2994d558ef6 0x12fc2b745338f6a 0x30560718c148fbf 0x305423f838308f5) (w 0x136451e84688707 0x356612f80049aaf 0x15ba6adc4d717f9 0x135c20a8d5d82aa)) (q (w 0x148428d89429abf 0x21ac28c887a9ac3 0x17ac48e486b9ac2 0x1d9a59ecb3d12ae) (w 0x21ac2b54d618ce2 0x284e50981089ac7 0x1c3c2e986191525 0x3400988069527))) (q (q (w 0x15a26b2c80f0022 0x13dc2c64d67899e 0x8443454d698862 0x1acc6554d6b8412) (w 0xb6c55146b38d72 0x32ae0db89e09547 0x1a1c34581f30c69 0xf0c31289ba9adb)) (q (w 0x35be00085a90b4e 0x35c638a83611535 0x35ce39185230e99 0x122a6bac52d1949) (w 0x14a44dd4d778a4a 0x11fa6bcc0010a46 0x15aa6bdc6c50db2 0x19726bec56d077a)))) (q (q (q (w 0x4003465d8002 0x28260008a08800f 0x1e2a157c001055d 0x43c7478b8002) (w 0x1ebe00087ae8f1f 0x1ec2042c0010109 0x43d647b18002 0x1e2600087888f5b)) (q (w 0x26220efc00103bd 0x44dd49898002 0x1f1600087c49377 0x155a000c0011a51) (w 0x1ad435d4d298966 0x1aee2fb88888d6b 0x8ae3f2822b1375 0x16640db85f90b99))) (q (q (w 0x7fc0fb86a29113 0x1eb43d081aa9aff 0x3606209868a8f5b 0x4c00680111145) (w 0x10b434f4d839296 0xabc1d14d858c7a 0x36262098b329b0f 0x187c31085bb1059)) (q (w 0x208a2ddc6db0d92 0x27740eb8d8b80d2 0x940e849dd8bfe 0x1b5c4f14d8d83ae) (w 0x20d458e882493c7 0x363e5978082963b 0x3646381870512c9 0x1a1a0cec19d0b6d))))) (q (q (q (q (w 0x364e32b874d07be 0x36560f081e70561 0x1c540dc83690b9d 0x145c28887d09b2f) (w 0x366e4e787669b33 0x361a040c2050101 0x8c1ca4d9d862a 0xc8a6cfc33108f2)) (q (w 0x6dc2e943238e16 0x25a412688b29b43 0x369638b88889b47 0x34b26d3c4cf08d5) (w 0x1141b54da984fe 0x186438b80869b57 0x17d42e640878c36 0x1f443e583569b5b))) (q (q (w 0x17742f28da29b5f 0x31ae0ad8c6a9b47 0x34b46d8c2871165 0x36ce1d583b1076a) (w 0x16ca6dac27f119d 0x186c30b832f0df6 0x554268856e9b6f 0x16dc18984709b73)) (q (w 0x36f6389875e9b77 0x1c442878ae91279 0x1c744b8875f0ec6 0x186430e84bf0e7a) (w 0x36fe4b6892d0dce 0x36f630c861d1b79 0x9da6e0c6291375 0x7a454f41c18382)))) (q (q (q (w 0x143c38987669b87 0x1064696815b0ada 0x35946de87731b06 0xeac1da83b10496) (w 0xbbc6d9824d12d2 0x36d26dec61d0c32 0x371641981e9153e 0x21d40b68dbf0b19)) (q (w 0x36dc24e893d1aea 0x10644aa894b0c0a 0x26742878621080a 0x1cd432885710d12) (w 0x5cc2854dbf8e3a 0x18146db85870b1e 0x101420c89551296 0x1a244ce850f0c42))) (q (q (w 0x19441da83ab0ae2 0x1b7a285c71d0e6a 0x186c30e84550e32 0x142a344c6ff04be) (w 0x36f44b88da31b7e 0x92c6b2824d12d2 0x36cc1d583b50762 0x142e6e2822905de)) (q (w 0x142c48d84171339 0xec41258d650452 0x25a432883ab076a 0x36f44b88db3049a) (w 0x28fc68b42fb85f6 0x28fe387875e8a17 0x1c5c2e681b71b61 0xbec4af86190c36)))))) (q (q (q (q (q (w 0xeac1d883b51a5a 0x36de1a184889b47 0x142a0e5c1cb1b61 0x368c0e5850b84fe) (w 0x34b417d895f05de 0x72e1d583b1076a 0xa1c45981b70a15 0x1c3c63342ef92be)) (q (w 0xeae08b808285f7 0xc321dacaa9153d 0x16d2285c0310162 0x7ac0f48955135a) (w 0x2d320f5c61b0c2e 0x26b627886f708aa 0x23a46d1c2851065 0x53463441cb8396))) (q (q (w 0x186438b8da09b7b 0x29a423f4da18c36 0x1d9a6e3c1831b7f 0x372630c861d0a7e) (w 0x7aa6e5c25f04ed 0x9da0f5c9550dfa 0x131c39c4dcd8d92 0xa144744dcf8e3e)) (q (w 0x374e32a89ba9ba3 0x1e926eac71d0e75 0x19726ebcd250f1e 0xa7c4294dd98986) (w 0x15a26eec1531bb7 0x188c4dd4ddf8a32 0x1241b64de18c4a 0x15bc26b8dda8093)))) (q (q (q (w 0x376e202894b1bba 0x29826eec05906f9 0x298630c861d0e26 0x376c6e14de38ee2) (w 0x20cc2fe8db09b87 0x185c4b486190d42 0x181c6d84ddb8396 0x1a946e18db49bcb)) (q (w 0x23a40e586170c32 0x180c1d54dc392d2 0x24b418c89551bcf 0xdfc1a4893d0d12) (w 0x101435085d506fa 0x246c21e880f00b2 0x185c30c86a5086e 0x370c6da89690396))) (q (q (w 0x370e4198ddb12be 0x148449e80f710e9 0x203c0ad856d0a32 0x72c35184050876) (w 0x2b92407c6170c32 0x22cc2e585f300b6 0x186c30c80870e2e 0x22ce2678c3c8c37)) (q (w 0x24b2572c5191309 0x36d40f586891166 0x186c4af8ae5127a 0x72c35184051b62) (w 0x203c48d86170c32 0x1ddc4b68de312e2 0x25a4474877b1296 0x2b94344893c8397))))) (q (q (q (q (w 0x16a462185a483d7 0x22cc0f5892c8c2f 0x257c4aa827f119e 0x1ddc4b685fd0c06) (w 0x1dec4a58de312e2 0x25a447481cb1b62 0x147432d874c83d7 0x7ac6f2891a8c37)) (q (w 0x25a44198dc30396 0x7ae3ec841c8397 0x2c3a0e5cda30395 0x1bdc5c6441d86a6) (w 0x203e15e8bd68fb3 0x15ac2b684c316b9 0x25a6390873a9237 0x25b66d18dc511d1))) (q (q (w 0x21c6d085ff1a8d 0x1dcc53040878762 0x21c4af8aed12e2 0x72c4b6894b1b66) (w 0x21e6d188e90906 0x72c419857105dd 0xaec6e489710e3a 0x21c49e894b0e32)) (q (w 0x2a746e842ef92da 0x20cc30e81c512e2 0x21c49e896d1296 0xc645c1408785de) (w 0x135c52f42ef8b2a 0x233c14f88530763 0x25b4142827f11d2 0x128a043c833010e)))) (q (q (q (w 0x252e2c6858b0872 0x1a1a4afc3bd0d19 0x29863138739077a 0x7a414f83b510a5) (w 0x24b40f4c96d0dc6 0xaf43d743b58d12 0xb4c17f46898582 0x18743898b8890a7)) (q (w 0x36c3de46198c32 0x24b44aa80051a1a 0x21d407981e90212 0x97c0e58db30a5a) (w 0x25c438e827f119e 0x20cc14288e90c32 0x72e4b680870a1e 0x25c413f83b5119d))) (q (q (w 0x20cc14288e90c32 0x24f2043c0870a1e 0x355a043c0870396 0x7a637181cb8896) (w 0x16da1dac0df14e1 0x170a1c3c387070a 0x19442b886198d6e 0x83c10985c28c3b)) (q (w 0xfa41ef868a8f7b 0xabc1a9848c9067 0xc7c5da846890eb 0x121c1f289a4919f) (w 0xd4c68c48e98a52 0x1edc3ee84e0925b 0x1b9c2638be289c3 0x1f761508d228f6f))))))) (q (q (q (q (q (q (w 0x278449ec29f10b1 0x21643b98cb492ab 0x97c14f829d109a 0x343c236496d810e) (w 0x22624b8c30311ae 0xa1c041489985b6 0x2e263838d7294e3 0x21b25c6c71b0ae1)) (q (w 0x1d9a5dac16502e6 0x1e3c3d44bd795a6 0x310e1518b3097c7 0x14a438e81cb0745) (w 0x5742b74d0f8a46 0x17ec21b83929aaf 0x18dc30086a89b43 0xc6c1a28d869b47))) (q (q (w 0xd3c0d489ba9b63 0x36ce3ee88ec8353 0x20746dac2a1106d 0x6fc2e74dc3903e) (w 0x132426d8d869b8b 0xc541d14dc9819a 0x2dee3928b7a9ba3 0xd3c3288d731665)) (q (w 0xa8440e4d738692 0x198c2cc8d1c9bb7 0x1f341844de38bea 0x31521a2c3450692) (w 0x21c4e74c55810e 0x136426387d0939f 0x21c59088369bcb 0x37466e884689bd3)))) (q (q (q (w 0x25dc6f5c2a111a9 0xc541a58db09bdb 0x1dd43bb88e09b63 0x13841e2895e9bdf) (w 0x2dda255c8330956 0x2542419c71305aa 0x1dac470495f8ef2 0x257c4774b778eda)) (q (w 0x2e5c430495f96ee 0x198c6d64b779902 0x1d82640c70f0b32 0x12326d6c71305aa) (w 0x41d18df187c6 0x36b26f9c8210896 0x31cc41a4df58ee2 0xa844634c739056))) (q (q (w 0x2dda6fbc94f11c2 0x207c15088d50eda 0x29c428d8519106e 0x111c13e8ae90a1e) (w 0x37e6538882a96ef 0x1dd44684dfb822e 0x2ddc6fd4dfd918e 0x22ec3938dac96ef)) (q (w 0x1b4c2d94dff91aa 0x37260608dc89c03 0x37fa701c2a1103d 0x37fe46a88bb0eda) (w 0x1d72702c5f50b65 0x16647024e078e36 0xb3e04382ce9c0b 0x23d20f6c08703d9))))) (q (q (q (q (w 0x21c16648f5810e 0x28be0438a2e859b 0xa6a3c6c0870f19 0x21c525429b810e) (w 0x282e0438a0a9497 0x2a8253fc08714fd 0x21c55c4aa1810e 0x2bd60438af49573)) (q (w 0x2c8258dc0871635 0x21c5074b21810e 0x2c0e0438b02941f 0x324e2c0871389) (w 0x21c123400d810e 0x460438010848f 0x2fba009c0870025 0x21c3aa4bef810e))) (q (q (w 0x31960438c648eab 0x2b32545c0871515 0x21c6254acd810e 0x2ac60438ab09897) (w 0x3162589c0871625 0x21c46c4c59810e 0x2aee0438aba91b3 0x32d25edc08717b5)) (q (w 0x21c6584cb5810e 0x2176043885c9963 0x26d2699c0871a65 0x21c69749b5810e) (w 0x366e0438d9a9a5f 0x232a043c0871481 0x217c45d88d51132 0x70c39a8b769133)))) (q (q (q (w 0x38265c5896a9483 0x119c705c3c30e81 0x7d40c54e0d8dce 0x8bc5e586308317) (w 0x76c6b58630845f 0x62c11781c7035a 0xddc2b781610e82 0xabc060848d06ea)) (q (w 0x2ccc28d827d0896 0x1e6c3d3879f003a 0x38343e687e70746 0x119c3838b771c12) (w 0x145c28886e71482 0x70c538882115d2 0x38247068b331aa2 0x112c233801d16ee))) (q (q (w 0x29c441087070dce 0x2ba428885171482 0x1b9c67b41618386 0x112c0b08b770317) (w 0x70c6fd41618386 0x2a7a0b0c161035b 0x1dcc16d87630ce2 0x76e5708b32838f)) (q (w 0x20840ed422f9c16 0x62c5c58e0b003a 0x1b9c2258b77099e 0x144428b816114e2) (w 0x5860d681c315d2 0x6b6415816d102d 0x21320edcb9d1299 0x1dec57a479b853e)))))) (q (q (q (q (q (w 0x2906538881e8fcf 0x133c3e94bcb8386 0x382e0e18df89c13 0x32d2706c1611c12) (w 0x20543b9825f0552 0x383456e881d1072 0x2ba4287827d14e2 0x5860b08bcb0386)) (q (w 0x22fa706c7731961 0x5845bb4e0f801a 0xeac41541618386 0x58428c8dfa96ef) (w 0x70c22381c315d2 0x37ee53f881e82c3 0x22ec46a8df511a1 0x18844dd82071bf6))) (q (q (w 0x1cf43a0871b0c5a 0x145c2888b8f1042 0x27dc0ed4df58a1e 0x45c46388e112a2) (w 0x29c413e8df503b7 0x241c0e18ae90a1e 0x2d8a6fac6e702c2 0x1c746878a1b04ba)) (q (w 0x112c2348b8f1bea 0x9f457487070dce 0x5840e18a711042 0x1dc441a425d8182) (w 0x207c5b688390ec6 0x6a4552864f0a1e 0x1c843a0862d0c42 0x12346d785950d7e)))) (q (q (q (w 0x1e5c0698003015a 0xc8418c831f1b32 0x145c28c85110316 0x1c1c373844b0a36) (w 0x2ba4538882104fa 0xe12e81610386 0x2ba4287827d03b5 0xe0b086e70006)) (q (w 0x167c06980ad0d7d 0x1c746878a1b0f32 0x112c23483210006 0x9f457487070dce) (w 0x5840e18a711042 0x2d8a001c7d304ba 0x133c5bb40d38e6e 0x20c40e18a710006))) (q (q (w 0x31ca001c1c314e2 0x58641c88350ede 0xe0e184470005 0x6a637384dd0e81) (w 0x70c13e8a711b85 0x71c4b140038006 0x71e4a7887912ee 0x283a0edcdff11a5)) (q (w 0x9765848d9b1602 0xaac38989cf0ec1 0x20dc39bc76b0e4e 0x1e6640e882b1072) (w 0x22125b1c0130fd9 0x2dde00680130022 0xe0e184470005 0x6bc53f4daf8106))))) (q (q (q (q (w 0x97c38982771beb 0x36bc40f881705a6 0xc7c43a83a29bf7 0x11ac2348b91017e) (w 0x1c1c373844b188a 0x23945ce89609c23 0x1dc41c988da9c27 0x1d7270ac56f080a)) (q (w 0x198c68e8e150da6 0x32aa70ac70f0bfa 0x38544758e1784be 0x1ac1ca4e159c26) (w 0xe4a406c917101a 0x278446d4e198bfe 0x203470c8a4504be 0x38542b784050832))) (q (q (w 0xc4c246834301fe 0x11ac64484691c22 0xc38386e70896 0x37ec28885170a1e) (w 0x120c2b084a11b5e 0x38444b240ff88c6 0x97c0638955036e 0x20e44bb88ef1c12)) (q (w 0x144428b8daf01fe 0x1c4c5658a7e81ff 0x20ac0d6877304be 0x345a406c81f1072) (w 0x14ca4aac25f05ce 0x25c4234831f1be2 0xc7e38386e70896 0x2f8c3d281dd0355)))) (q (q (q (w 0xb5c2e183530f1e 0x10745f145338b2a 0x14cc33081dd0422 0x11ac05688750fe2) (w 0x1b9c22586bf188a 0x7762ca80030e0e 0x10762ca85330d7d 0x253a0eec26903b9)) (q (w 0x2db43b1877314d6 0x14cc53588ec8a67 0x11ac056841d0c9e 0x1b9c22586bf188a) (w 0x7742ca80030e0e 0x29e44aa41dd84d2 0x10767098e1710c2 0x107453581c711d9))) (q (q (w 0xe7c1d084af03ba 0x143c00186e7063e 0x776063893c838f 0x20340e388ef0fa6) (w 0x26d207fc0ff1b5e 0x1dcc17f81c78522 0x205c41581ad05b6 0x253218fc81f1072)) (q (w 0x32d21cfc7730ee2 0xe863b9825f053a 0x251a20ec81f1056 0x10741d08e171c22) (w 0x31c52644af9b5e 0x1dbc65a81e108d6 0x97c373844b11d6 0x12bc47688e113ee)))))))) (q (q (q (q (q (q (q (w 0x146c28786e7083a 0x107607f85250a56 0x23bc3e980c712d9 0x3fc28d841d1072) (w 0x27dc41a40ff8a1e 0x33c40a8cb10ee2 0x20dc40b881d1c12 0x1dc44f4441d8dce)) (q (w 0x28d442f88d102ca 0x9fc46944af8196 0x234a406ce090a67 0x203406584af13ee) (w 0x143c3738b6d083a 0x203220ec0ff1b5e 0x107445d881f0196 0x1cbc4da441d81fe))) (q (q (w 0x6b43b98dad05fe 0x383446344af9056 0x1f4c0658a3510be 0x12be6d78b6d095e) (w 0x35a433484e71a59 0x586415883502c2 0x107407f850f095d 0x22ec654881e883b)) (q (w 0x32a441c480d8dce 0x2a924aac6e711aa 0x32ac4f0882f034e 0x36b43b186d70c9e) (w 0x36bc415877305aa 0x25c62258707101a 0xbfc522c2351541 0x5cc535c2d50ee6)))) (q (q (q (w 0x32c51a88c71597 0x146c4b887d316db 0x3fc4068955083a 0x3fe287844b1b5e) (w 0x1dec126829d1635 0xbfc14e82ce883b 0xa7c42a41c7838e 0x36224b8c835018e)) (q (w 0x2f8e181856f099a 0x74654c8f30e81 0x3f46d8837c9963 0x1d0207ec303017e) (w 0x65437e826f0b76 0x32c407e85bb905a 0x145c6d78be30ace 0x7418980bb0a22))) (q (q (w 0x3626373844b0316 0x65430186fd18f1 0x71c0b2884e98f3 0x31e4416886f018e) (w 0xc4c6c489710ee2 0x146c6d7844b0316 0x31c5d44df18176 0x11ac6f88dfb906e)) (q (w 0x25d26f8c6e70896 0x362418980bb18f2 0x25dc4ad818b1c12 0x36bc07f844b1be2) (w 0x21340b6883a9b13 0x1dcc0e34bb5976a 0x31c5da879b038f 0x36c4654431f863e))))) (q (q (q (q (w 0x742dd80bf091a 0x112c2348b910626 0x2ec6d787070dce 0xa7436887548b77) (w 0x1b460ca86fd04de 0x1b444274ca9905a 0x25c414f8ca9018e 0xc7c29585250b76)) (q (w 0xc7e6d780bb0a1e 0x37ea0eec1dd1071 0x362407f81dd063e 0x19ac55041dd8fa6) (w 0xc7e16d87710ec6 0x81c39083c31b81 0x16ee550873d0e82 0x33c40a831f106a))) (q (q (w 0x20dc40e88170316 0x1b46373844b1042 0x2f8c2b380fd1961 0x217c0c5831f11a2) (w 0x28d406480cb11a6 0x146c28b85110da2 0x3f628786e70896 0x1d8c350863b059d)) (q (w 0x20d40b0824d0c06 0x58641581730ee6 0x62e22584af12a9 0x62c29585250b75) (w 0x33c40a816108d2 0x208441b882d103a 0x143c373848308c6 0x112c4aa80fd1b5e)))) (q (q (q (w 0x383a0b0c0ff03ba 0x12be009818b8022 0x3fc07e8b6d02c1 0x112c0ee89551b5e) (w 0x64431d85b481fb 0x3f43e941618c06 0x64431d85b681fb 0x2b8447241dd8c06)) (q (w 0x238c44f899f0bf2 0x16ee05d8d0c8a57 0x112c4068003113e 0x3f607f80fd11c6) (w 0x1f4a07fc58511b5 0x273c59840fd81fa 0x20cc07e46d18e26 0xa844aa49718a1e))) (q (q (w 0x255607e844b12e2 0x2d2a4b8c2951369 0x2cc614a8b21136a 0x203440f80c71a45) (w 0x3f44aa87d30896 0x283c1748c9081fb 0x25560cb81d4901b 0x20ba5a5c2e903d9)) (q (w 0x60658001125a 0x1d9c34a8d1b1476 0xbac3c18313179a 0x24b623184830942) (w 0x2db640b80cb10bd 0x207446580bf10e9 0xe725f1c7070896 0x2094035843b0c0e)))))) (q (q (q (q (q (w 0x20b40af8c890ff2 0x11a41898d570ade 0x2a945994c918dce 0x30fc5154ca9922e) (w 0x2ccc2ce892d0dae 0x1c1c225848d06ea 0xe8c2028713003a 0x45f14cb18776)) (q (w 0x77449686d3025a 0x10141dd83a31962 0xbac3c1801d0626 0x8bc41740018e26) (w 0x324441b859d025e 0x2db417380011aae 0x144428b851b0a1e 0x112c234801d1722))) (q (q (w 0xbac3c187d30dce 0x118c24184a11b5e 0x346c65440018ac2 0x1d9c1ba864f0d2a) (w 0x6bc0db89b3091a 0xc4c2418277034e 0x1c4c12f83bb080a 0xb9c1428816825b)) (q (w 0x463c8c91025a 0x144428b851b0a1e 0x741898b910176 0x1b9c225870708d2) (w 0x36bc17587830fa6 0x158423184830942 0x27bc584400181fa 0x1c4c40b8cb505ce)))) (q (q (q (w 0x146c287828504be 0x407e87d30176 0xa1439e8836825b 0xb9c3b0871b0dce) (w 0x4b438987d316da 0x407e851b0a1e 0x607e82851072 0x338a096c285106d)) (q (w 0x445b1412f8bf2 0x80c2c2422f801a 0x181c3b78cb5048a 0x32244fb8825106a) (w 0x1b9c4158839105a 0x3f234acd0d04be 0x36bc34a892d850a 0x1f4c05d80010a1e))) (q (q (w 0x32c46340018896 0x9e440e46959056 0x3f44f7c2851367 0xa1440e40018002) (w 0x9dc0d78a4a93ef 0x2d8e12f871305ce 0x6000892d106d 0x24b630186370b6d)) (q (w 0x1c4c3e980bb04b9 0x97c37c88390e4e 0x407e850f050a 0x2054067881c8003) (w 0x32c416425d946a 0xba46b04b919192 0x181c2c24c798e1e 0x3f400089ee9923))))) (q (q (q (q (w 0x3f63b4880c8003 0x203643c8b6310ad 0x20525b1c2a11b65 0x20345b182ad050a) (w 0x1344267851b1b5e 0x1a6c2db480d8002 0x181c0eb4b6383b2 0x6540974ca9849e)) (q (w 0x25b44704cb18dfa 0x428784dd050a 0x37da4b6c80d1056 0x2034415896d050a) (w 0x348e4e78c3e92db 0x1c4c12f82a91496 0x205414288409ac3 0x36ce1728a4a9b13))) (q (q (w 0x36bc1d08d611b11 0x143c000896d09ba 0x362614288ec9ac3 0x35843cc87370742) (w 0xe86287880d12da 0x4dc14d8237013d 0x27a093c075024e 0x27dc0ed4137811a)) (q (w 0x428784cf0e6f 0xa1445d47998742 0x20324b6c173101b 0x227440e896d14d6) (w 0x20fc3cc88c70006 0x1e661d0800109ba 0x25b61a18d271219 0x143c1d087990e6d)))) (q (q (q (w 0x1cde13f882a8743 0x1e6600084cf0742 0x29ae11c824503d9 0x207a6b0c60703a6) (w 0x2e5c3b68df184f2 0x143c13f8837102e 0xe8439b83a10a36 0x3cc3f647998f32)) (q (w 0x12aa6fdc879172f 0x8344dd44ab8462 0x2054565881e9c1b 0x384613f83a09c1f) (w 0xe8470882791c1d 0x207a3cccdaf0f32 0x9fc13c88371066 0x4287879909ba))) (q (q (w 0x137449e43a18742 0x61d088d50002 0xb7617182dd03d9 0x23bc3ccc2851071) (w 0x20e413f83a10002 0x37b447740018742 0x214e4b88852927b 0x20e4000827f1279)) (q (w 0xe8441c82850742 0xb54632400195d2 0x1d7249ec7130743 0xff42ab497187f2) (w 0x2dc2632cb5b14ca 0x86c5074ded89da 0x18f42168d850d52 0x15342aa8b709c1f))))))) (q (q (q (q (q (q (w 0x29ac33586a49c23 0x1d241e58299141e 0x384e37c87270c7a 0x38564638d0d1289) (w 0xe7402685ff06e1 0x15e62a18579072a 0x205406b80dd1045 0x12c638f84b09c2f)) (q (w 0x1a9a70dc265117d 0x174270ec4370c0e 0x1a8270fc1b70bfe 0x38862fe8663048a) (w 0x2ba2711c2cb03d9 0x389e0008e258a32 0x38a60c1861f0b4d 0x20b4715c1091069))) (q (q (w 0x20ac40b8d0d083a 0x17fc480441d8176 0x345a717c8851c5b 0x21441698e31836e) (w 0x21d412f829f1076 0x2fc22583051a1e 0x1c7420e87ff0192 0x389c38386e71b5e)) (q (w 0x112c24680010a5a 0x2b44526441d8e0e 0x32412f887511ca 0x218468787ff017e) (w 0x112c20e88d7103e 0x1c1c37380010a5a 0x1d94084884e883b 0x1cd442687e71a1a)))) (q (q (q (w 0x36bc14f8bb50e3a 0x2b7429686e70896 0x2bc00a47658002 0x29fc4da81af1a6a) (w 0xa7c41d80f30522 0x14b47138daf0eca 0x1d96000841d15ba 0x21d25dac0f30fc5)) (q (w 0x18b46bc88e504b6 0x1cec1038ad101a6 0x34344718321149a 0x1c7438386e70896) (w 0x97c29688610606 0x35c06e8bb481a7 0x1d94430884101a6 0x11ac56e83031a1e))) (q (q (w 0x36bc225841d08da 0x438e81cb0a5a 0x1b6c13b40d38dce 0x1c5c0db890104b7) (w 0xd0c46085ff05a6 0x2f8c157848d0696 0x36bc22580bf0192 0x22ec296885f1a1e)) (q (w 0x1b9c000881d117a 0x232a20ec0d30e0e 0x36344648d730bf2 0x123445f8621002e) (w 0x2c6c3bd80ed11a2 0xa8c39d8235035e 0x3cc45e871d1542 0x2c6e05788be8ecb))))) (q (q (q (q (w 0x20fc20e876508d9 0x22ec40e885f0ffe 0x36bc22580d3118e 0x1c740e5852d1c4e) (w 0x34e38386e70002 0x10765d480c71b69 0x207c47680c70fb9 0x28946fd441d883a)) (q (w 0x97c13b80ed0d82 0x2a7c43c82d1035e 0x346c70e47658542 0x37ea512c24d0c0e) (w 0x26d40d78d35015e 0x1d941508291153e 0x36bc000852d01a6 0x3cc07687e28ecb))) (q (q (w 0x354c5e74a9f964e 0x1f34082852b0f4a 0x23ac32887d309b6 0x39c69a83550472) (w 0x6bc56888e5015e 0x59c4208a0f040e 0xc2258463027a 0x2a7c12f85290a46)) (q (w 0x14b443088d7103e 0x2744ce452b8002 0x53c0838105023a 0x23ac402813b0ca2) (w 0x8a411c82370432 0x239405780e71a6a 0x283c16e81af15a2 0x14ac3ee82ad0556)))) (q (q (q (w 0x23b4430825f153e 0x10743b288e1103e 0x143c7138daf08c6 0x27606980010a5a) (w 0x41e3bc816d10a5 0x22ec469811d90be 0x389c6d7809d118e 0x2ba406980010a5a)) (q (w 0x37241578dd0813b 0x8661a286be81a7 0xa4430289b503b1 0x3040694345832a) (w 0x3cc45f40c1819a 0x34e0da89f2819b 0x69220ec2d11c45 0x14ae0e781d70c06))) (q (q (w 0x30fa3b2c31b1b39 0x9bc52582dd0d82 0x214e12f81930552 0x2ea607680f31145) (w 0xaba5f1c2851055 0x1ea26b9c0bf0192 0x286c2cf86bf015a 0x742338b33171e)) (q (w 0x2b63e6871d0dce 0x167e41188531029 0x1ea61888e2f0fb5 0x214c4238e2d10a1) (w 0x21d43d4819315e2 0x13742cf80bf0192 0x1b9c22580ad08d2 0xc1429485230e0e)))))) (q (q (q (q (q (w 0xa142cf40ad8686 0x36bc05687a995ba 0x112c24683051a1e 0x1b9c383809d0396) (w 0x3cc07680010e3a 0x3046b9859e815b 0x36bc056834b0f52 0xc1468785290a46)) (q (w 0x404e844b091a 0x3cc07686e70e0e 0x205c142809c815b 0x2b6000852d015a) (w 0x30607980ed1045 0x167e40b8837164e 0x36bc04e80ad050a 0x385a056c0010a5a))) (q (q (w 0x2b74142881701e6 0x1ea600080bb0a5a 0x35845e786511069 0x283c10381af0356) (w 0x39c0c980230532 0x20941ab82af0156 0x2bc1aa80e68157 0x2cca073c1b70bfe)) (q (w 0x1f343d283a30156 0x2ae18187b50f92 0xd5623180171519 0x39c1abc353105d) (w 0x14a429188250156 0x20bc693882c8157 0xd0c0558ae10632 0x1c1c2258463091a)))) (q (q (q (w 0x4001883706aa 0x1ea4270811b050a 0x148c3e983c10a32 0x2ec23683030a52) (w 0x2b437380010896 0x1d3a055cdaf013a 0x131c10c40ad8cb2 0x1c1c373844b0e3a)) (q (w 0x65467140e7860a 0x2ae0558ae88433 0x1c5c6938aad1111 0x2ac4fb809c86ab) (w 0x14ec2a284ae813b 0x207c25588348157 0xdfc02e87790eea 0xef43ca858b106e))) (q (q (w 0x37cc003816709b2 0x34412e869516da 0x11b406580c3019e 0x1b9c225887f1aa2) (w 0x27413480030e0e 0x148c29685190a1e 0x120c25184bf0002 0x31ca003c46306e6)) (q (w 0x97434a8b6d02ce 0x17613484630196 0x1b9c225800708d1 0x59e34489b0800f) (w 0xd5a255c2790139 0x6bc076848d13ba 0x12ac40f8aa1046a 0x9745b68df3104a))))) (q (q (q (q (w 0x112c26c846d0196 0x27413487070dce 0x1c00085230a5a 0x20d43ba805c86af) (w 0x164c467405d8196 0x17fc6d285cd1722 0x19444178717036e 0xef402e86870c9e)) (q (w 0x209441b84e1078a 0x21fc23680cb019e 0x9a4373844b0906 0x14b428c850f013a) (w 0x12fc00085290a46 0x20dc083881e80bb 0x1c1ab805c878b 0x1b9c34a846c800f))) (q (q (w 0x1c234405d84d2 0x274373844b00ba 0x1632003c0010a32 0x36ba02ec775084a) (w 0x1dec55d4007800e 0xb4c3bd89e886af 0x1dec3ba88ec89c3 0x36c412c80e68d2b)) (q (w 0x28ba073c3190606 0x123212cc77b049a 0x72c291870701ce 0x39e373844b0e3a) (w 0x38aa3cac27f0139 0x1e5440f881504b2 0x2740008b250e3a 0x9fc41142598896)))) (q (q (q (w 0x96419280170f4b 0x1efc07980ed0956 0x14a438e81cb0f56 0x1b9c07383030a46) (w 0x1e0038001013a 0x14b4003827f102d 0x146439b809d0002 0x456c8001013a)) (q (w 0x20ac1e28816800f 0x14b428c84ab0f2a 0x2ba46d780070002 0x18dc37a8e008003) (w 0x207a003cc570c06 0xa9c40a409d84fe 0x20ba0e5c83701cf 0x9660d381b7179e))) (q (q (w 0xc966c681a503a1 0xf160d587a10fa1 0xde2255c4210cf9 0x183c39d43bd877a) (w 0xa1447347958c2a 0x20c43ca896b020e 0x1464296894910e6 0x185438386e70e9a)) (q (w 0x400188b10c22 0x6dc2e1895c8c2b 0x184e3098611034e 0x278447382851061) (w 0xc45887070c26 0x233412f861512de 0x9fc41840038002 0x2ae2000c0010006)))))))))) (q (q (q (q (q (w 0x2ab42e64003948a 0x16dc1db80348c27 0x2134063882a876f 0x1e5669f8a7e8c2b) (w 0x1e523d4cb1104ed 0x36ac0eb479584be 0x214e1b883968fa7 0x32a2322c1910c89)) (q (w 0x199c2e6487f80d6 0x181c11c81d89113 0x25ae28d8ccc919f 0x6c611c81b103ad) (w 0x1d1c11c866d0d49 0x1dd462b4747941e 0x18dc30185b4945f 0x2aee1d4855e948b))) (q (q (w 0x7540ec8215141d 0x188441a4add832a 0x16d4018889095d3 0xd3c24448918b72) (w 0x2e463768da69623 0x4a639c6271b81 0x22ea654c4e709ee 0x1d9a666c83f054e)) (q (w 0x5cc0014ce38cea 0x1d1e21287468007 0x2b7e337870f15bd 0x343e31c832b0b6d) (w 0x2a84151866b0f19 0x139c654818a9aa3 0x139427a84ae8317 0x369e32789ca9b3b)))) (q (q (q (w 0x2c426d7c3490ab1 0x19bc1b54b118a52 0xd2e1a58d869b63 0x36d636086cd0b71) (w 0xc3220dc15f0835 0x3b45cb4dc1809a 0x37462fc8cfe9b93 0x37ce26c84c71375)) (q (w 0xbd64da82f5182d 0x16426d5c3f91b55 0x10b43544dfb8862 0x389e27b8d2c9c47) (w 0x3252715c4dd1029 0x27846d68af7035e 0x361a64ac6c90d86 0x369a6c3c353069e))) (q (q (w 0x1b4c5224da78686 0x276a716c6f5145e 0x38043a44e2f8586 0x380637a86430656) (w 0x38ce18c812f1059 0x2a224bcc70b12f1 0x14046f64e3586a6 0x38de385848a9bdb)) (q (w 0x1d8471cc2a5059d 0x1d7c1fe8b5a9c77 0x9ec0414e3d8e4e 0xbfc14a824684f7) (w 0x1d9271fc2d302d2 0x1ca45b847658606 0x1c3464e4e418c92 0x390e31f82ce993b))))) (q (q (q (q (w 0x1ad612a8b0d0d69 0x1a9a586c1fd0341 0xa946904e458cca 0x17d4690c5b30b6a) (w 0x391e2cc86f50c6e 0x15a2724c2151395 0x390c3504e4b8816 0x221e5898663110e)) (q (w 0x390e199819f0b71 0x1bd42cc86371a41 0x17b42f8882d106a 0x27b2690c5d51036) (w 0x9dc20e89a9080a 0x1c5c0db89dd04ca 0x26a61268c59027a 0x3874726c6671641))) (q (q (w 0x26a612689a91056 0x277420e82651a2d 0x191414a89b5010e 0x20d42f3882d0b32) (w 0x209469085d51352 0x26a60008269105e 0xb3c17d86711bd1 0x20bc4d48839054a)) (q (w 0x17b44a249a98e6a 0x9f40414d219156 0x333e37a8cce9bd3 0x345a631caf918c5) (w 0x26d40eb4e4f84c6 0x22e42f889749ca3 0xbee33882fa9ca7 0x227272ac6710b99)))) (q (w 0x227272bc8c90bda 0x74272cc8d10be2 0x65432289b5010e 0x370a72dc5990522) (w 0x4d4c7351352 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,1153045212618367133),(2,959366238378991749),(3,77380587593330983257538729),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(16,792726454290980997),(33,9076843046387410083975),(36,1035941177416278159),(46,76473450434700800018735264),(64,1067465272343003277),(65,1376296),(66,17614177678839714107991178874240344081),(67,1040433780048076967),(78,12885426229),(85,8302039248048468779060),(86,4686022498755535159343),(96,10671390744),(102,810735353900073012),(105,8892235973167319941255),(115,139101173153816),(116,116560313417877),(117,1144037465621446814),(126,9408979020803646857375),(127,5192893616968946841751801333088320),(131,1139534413736255647),(132,68727664943205),(135,75566055071195379098968221),(136,9224371956933029240979),(139,1843241),(140,544759509646406076895413289100),(142,76472859994752160069222430),(143,837758051981418645),(147,42041297915282864026091046714267992197),(150,16912449601),(151,9003051565391419875492),(155,53199193144132843315757192),(176,9003096601389706879145),(179,122106193817082702546346028),(189,968391031363379333),(190,122603466055762),(191,563003286044024861),(192,8560149533948669903012),(196,10773132750418941878276),(197,68010231742057156204273716),(204,62870599741582824055120008),(206,8707908163811694452869),(212,68726725189661),(213,1324083581899038726),(214,869283245211238424),(216,8892375574860163776647),(224,9076834016644946051240),(226,69827377741886),(227,9408852893623049855136),(229,106111193808920),(237,8191165085937522180148),(238,1085493417432424617),(239,1769972931565568044),(242,633898146676441616215547707565),(244,563017029469773901),(245,2271892347914856037619194541916176),(246,12483674284),(261,572024230804594735),(262,4353900032388327940143),(268,73753035326200002047811753),(274,131957436235919),(277,1248986025796747394734326425294449235749904430),(279,1135026966690889852),(287,72845455265533977341075596),(291,106115355779217),(300,761200153629335576),(301,135255165485222),(302,98966516178965),(307,76473634987712128721838227),(317,11274723353),(333,16979968157),(343,1842008532686258180),(345,138551351476380),(346,9408969986663605567636),(347,138550546129052),(348,572025877991792671),(358,106115691282591),(359,140200686117036),(363,4353927054535982620742),(366,12819202207),(375,4612194981816908292169),(378,9482734445509794406566),(381,9408979015304142635183),(384,80273342496835),(388,222108194734179),(389,108311694327940),(390,109411205955716),(391,116008275722372),(392,124804368744580),(399,9408924967160811610269),(401,69824827506719),(402,70126110063690805182537894),(403,11953940565911115702276),(414,954875284611965060),(415,1026932878649892996),(416,586853704731496090487578239174),(418,8449514115399096279176),(421,17614096576439607659686152916426702852),(426,9372026980363983503529),(427,1085491218207735965),(428,12027736550504854511622),(437,963883583378350214),(438,1035941177416278150),(439,1035945575462789254),(440,1035945575865442438),(449,604181237950603220591672991878),(451,8707894637619850805385),(463,1157565304919687264),(464,1148557009711145153),(465,15053020595190753755202),(467,112709740839044),(469,1843368),(470,113809252466820),(472,563003286043729945),(473,120406322233476),(474,8449599696438547423365),(475,5111761501465224958596606862622853),(478,3837341644433029382212),(482,2150158270771006118235230095859718),(499,38387453479846891496267846),(501,968384434159108228),(502,572019280922140745),(507,1035950524204638342),(512,9445863504498644082848),(516,126457260343401),(525,6815166954715201037145109479039009),(526,12953575596),(546,1080987069898621072),(547,1376321),(560,981902380739747986),(567,414377900465750036),(568,50583239688212),(572,990910679573102740),(576,9261364524272049627284),(580,6308945990),(583,9408812373322977894598),(597,76775681952659249403863214),(599,981897982156111924),(600,4612109407376003186714),(608,436899197338517535),(610,572010485097168925),(614,508960089911697440),(624,8892344059558377029791),(643,1135030266232471708),(645,896324638145159302),(646,436900845800595473),(649,119688342092277903713206338),(661,596741507091464576815783280772),(665,138550545711129),(666,2555846082063747991168796903096350),(684,572019281996062790),(686,8412688192242479177875),(696,572024230469492830),(700,42373706459991562486304825594690674824),(706,77380144848956865694474416),(715,572019281996062758),(717,15436906723),(719,6678482544392065499160),(728,4949484888639168088682494141178004),(731,1062977070777794724),(733,125906229469205),(734,1071984270166614182),(744,9408924972660920205478),(747,572025879535558743),(777,5152341178370962201361576002699430),(778,1008892084881104917),(779,5922750837791199965689772211765252),(780,4538430527368699109414),(781,4686022498754864357455),(782,38387748713329811161595942),(792,13429734148748914294828),(793,307042983687519092713074475045),(794,307042076661112988414421516332),(802,9335097462319832473769),(803,1135039063399366828),(804,633901773896676373164203933900),(805,1135039063399170220),(806,1135037413527748780),(814,314470321470415540720478142508),(815,13503521126143398363182),(816,13503584177088541343790),(827,1144046262788341966),(828,1080995317645164718),(829,1144046262788145326),(830,1144045712428351662),(836,14905541226988472623148),(842,1157557610485874752),(854,54432000286740),(857,572019281391935567),(858,1107976776321843251),(861,9076870067985376272585),(869,1130525566757953671),(872,1153061708514443436),(920,74357940935341590908985522),(921,1144052860663316666),(923,15033172021),(931,633901773564549400997741895849),(937,69826371108926),(938,9408947495606255362220),(945,1153061708313116862),(946,262470492295739760873408970758),(962,247610980104290664207699984388),(963,4280081520999218257940),(964,1751958533056086060),(965,1787965337157812228),(966,633901471333153050184327233708),(967,1823994134176776196),(968,37783101295547713162223684),(969,9224471042172615540923),(970,135252883710121),(971,3252501),(972,17046683713),(973,1008912431550562332),(974,3252517),(975,3350821),(976,3252519),(977,3285287),(978,80273342496821),(979,3350823),(980,74355505694857300365991967),(981,14352044320389790793794),(982,32038674249289998237229062),(983,1819512527466643500),(984,1842030525603495980),(986,14499618272979467206722),(987,8389353557),(990,4353900032388126728239),(992,3252549),(993,3318085),(994,28110329535436439895031814),(995,1071984270167023791),(997,3252551),(998,14942340130748496445506),(999,3318097),(1000,14610298737421724516418),(1001,574468863360725217921069293734),(1002,756685010740740136),(1003,1026900988382969956),(1004,9335043411426850447508),(1005,900800198816596040),(1006,139100368142364),(1007,121502545084448),(1008,954843394345042004),(1009,864771401797632064),(1010,2271892346101135253292025345753104),(1011,1085491218207908000),(1014,1134987379439861884),(1017,1143994578694602878),(1018,1080944183911415920),(1019,963850593599782998),(1023,562997787881611289),(1024,9076798002144061571207),(1027,657604719426961424),(1030,105565196288025),(1031,572022031244599355),(1036,1004364845820747808),(1041,80273342496792),(1049,140204712902849),(1058,77380587593325485431103688),(1065,4706088545150464936051577227116678),(1069,436900846605951005),(1070,139103321989265),(1074,711649014467035166),(1077,1144031963700273247),(1082,1012670619247540833864292384772),(1086,572010485164269597),(1087,1085478022457639057),(1088,9408924972111030313161),(1089,1031442526463664276),(1090,1035908187637710950),(1091,77380661434357071499550913),(1092,74357830281905344559308966),(1093,4021858626415561875526),(1094,8560104498502420471974),(1095,1153061705090981983),(1096,604184865318429938479321612437),(1097,8523422693281852891271),(1098,563003285104230429),(1099,4612208489316315996180),(1100,626464761902786407186028724254),(1101,9076883578782177681577),(1104,4612140928723895689241),(1105,1008886589873487968),(1106,1031423832416821381),(1107,4280153591239049781284),(1111,4169432575156343218193),(1113,563005485268770889),(1119,810728206269186100),(1127,8892235963271715520648),(1132,140204712665248),(1140,4686036009552672604239),(1145,309519165997544756919897989124),(1146,4422080338314117699579800034803847),(1147,125357748199465),(1149,8892362091552025682056),(1151,1044962122311188646),(1152,1044962122311188649),(1153,131957302001861),(1155,563007134804648013),(1156,72846082639502610793832584),(1158,8486403092793753395252),(1165,1010196855158174857030877593632),(1174,9335137994714465509540),(1182,140204713058497),(1189,633893310382813301946463813777),(1194,8560320667435773526149),(1199,1157564200911634496),(1204,68727262249019),(1205,436899747228819487),(1206,69218382681307851570864180),(1208,77380661420849020725223623),(1212,4685936917166730920009),(1213,572025880072405054),(1214,563003285842878496),(1215,4612208495363965493316),(1216,69825297276990),(1217,77077323026176458423279776),(1218,56631157776457),(1219,563003286044123168),(1220,119990241451739539671891972),(1221,1153061708313116883),(1222,8855473082259450224692),(1223,77380587570808037050065044),(1224,9445881522748330311893),(1225,522468140149022740),(1226,69827377922140),(1227,7969952822025367494789),(1228,8744567407048492089396),(1229,12950091770787864870978),(1230,508967237945262128),(1231,8597047484457519939624),(1232,1040457422434017449),(1233,68311392817365298662866984),(1234,572025880072536158),(1235,9003024538847128756372),(1236,5192923314529140355006391371956248),(1237,73752777004220180550230217),(1238,9335065929974877429893),(1239,1026943867390058592),(1240,69827377872958),(1241,12080128024),(1242,106115355779241),(1243,8117540287063462060180),(1244,139104663273524),(1245,262470492037476332793191841836),(1246,1148550412171165868),(1247,572025877991768095),(1248,47834460618772),(1249,8560262140434176327816),(1250,1148550411634155656),(1251,7969952819276588228755),(1252,131956697014296),(1253,1071984270166769830),(1254,1071984270166769833),(1255,17114325164),(1256,9003002016999425859732),(1257,1134960438653132824),(1258,4280113056093489889316),(1259,572022030372397118),(1260,9335052421375286984858),(1261,572019281996005438),(1262,69822882466588920370053144),(1263,1144045712428294318),(1264,140200686010534),(1265,1153060608667254963),(1266,572019282063188035),(1267,1153061707843117231),(1268,9445818439365110866080),(1269,77380144848956864553394345),(1270,77380587593332631719485609),(1271,1474625),(1272,69824827367455),(1273,8892235973167320187016),(1274,563017031416029213),(1275,12080128052),(1276,74357940935342691024781490),(1277,7969952819276588228756),(1278,121504424476788),(1279,9408947493956988068030),(1280,8560320698775009566884),(1281,86867928686625),(1282,2271904730338006202848682145497134),(1283,9445881522749001547998),(1284,262468981064678267941168398340),(1285,623995533130310267332200071364),(1286,76171182140357687318487176),(1287,16980025518),(1288,11990861078954968186946),(1289,37783212016548400826458148),(1290,572010484829143110),(1291,76473561146694288360972484),(1292,9865248792),(1293,572025879938302044),(1294,76473634987712128990462130),(1295,436895898602479645),(1296,8412616123095850721344),(1297,508960090381426720),(1298,348489191385925354324619846342153684394153),(1299,9445818464106941382829),(1300,77078319244940828349309135),(1301,140204578291884),(1302,563017031416160301),(1303,9335178533710396661980),(1304,508960090515308561),(1305,4280099539246220197961),(1306,810733700538114069),(1307,114905475416096),(1308,74357940935341591244529842),(1309,8412616116498780954676),(1310,4612235521359776161861),(1311,9445881521099197178046),(1312,12886278208),(1313,62871263824369476659413128),(1314,76473561187226685007012004),(1315,4612194982366664106057),(1316,572013783363952671),(1317,12148129949),(1318,864790645934915612),(1319,68727262117971),(1320,68725651447876),(1321,9408947493954839863391),(1322,9408830389920510238877),(1323,77380144799411771564171424),(1324,887272903971323924),(1325,864776896871931929),(1326,436900846605959197),(1327,436900847075696665),(1328,37783433390990833404936269),(1329,122602056810528),(1330,9445881522749001547966),(1331,8560320698775009263749),(1332,7268539639779721756708),(1333,132503634845865),(1334,563017031214735452),(1335,1148555359906676895),(1336,1376281),(1337,522469789684899860),(1338,9224480056518695862419),(1339,9224480056518695886995),(1340,1040437078246555688),(1341,436896998315434013),(1342,7969952817076222886035),(1343,12953493678),(1344,623995531359238162279860240532),(1345,68727060865116),(1346,9445818464106941358256),(1347,4353927054535982473286),(1348,495453140528324678),(1349,1153027619626934417),(1350,116558702747780),(1351,9298185943824139460677),(1352,14362591365),(1353,77077544414117043620905126),(1354,633897844481704544924962390160),(1355,74357239914028594649227462),(1356,1031445275377049801),(1357,9076811514592278274246),(1358,1148555359034204353),(1359,76471642455594051726114880),(1360,12953436317),(1361,77380661420849020926435487),(1362,4353927054535982620710),(1363,563017031415930909),(1364,572025879938113565),(1365,69827377668125),(1366,1144046262788087982),(1367,14832099453),(1368,1148550409084117152),(1369,563003286043746333),(1370,9445881516148374446240),(1371,4990047236500344315685011329433734),(1372,1153027619291398301),(1373,9371950409822926119070),(1374,77379554481080115515695264),(1375,77380587521266241387438240),(1376,77380144799408473029337248),(1377,8523251537251001966679),(1378,9372081014208897974367),(1379,972894630654935133),(1380,4169432575156343152648),(1381,1148541612990996637),(1382,132504104681649),(1383,8781442908838572581009),(1384,127005539819679),(1385,1076422440597127248),(1386,463926292795432998),(1387,8818075149170713051206),(1388,8523849820),(1389,75566940623003906559590578),(1390,9335097462316812542088),(1391,9408979015306290381007),(1392,56630687973449),(1393,77380144830940816776732848),(1394,572013784035156041),(1395,562996688168656916),(1396,1080932637361348632),(1397,122604070346814),(1398,572025879736934494),(1399,69824827531295),(1400,124806717800596),(1401,77380144857962415681773744),(1402,1153054008711487648),(1403,1153061708783009985),(1404,131956697014313),(1405,463922444504809545),(1406,572024228724351007),(1407,1031423832416747653),(1408,135255970693295),(1409,140754603188405),(1410,127006345150639),(1411,896281203341713490),(1412,1098977826827509908),(1413,9076897086833086128306),(1414,98967322140804),(1415,56631627399206),(1416,69825901289551),(1417,1148550411634352305),(1418,7859218307238809895077),(1419,8449599694789079015572),(1420,72846304040972138493051015),(1421,810729855536627764),(1422,1080973871396036632),(1423,9335065929974743187604),(1424,16980123822),(1425,6641539505101927538740),(1426,562996688168853533),(1427,1139510222869659781),(1428,9445881518900173586611),(1429,9076870068535266418886),(1430,12080021545),(1431,1474601),(1432,1153060605781156000),(1433,2150183033198643116711202311913476),(1434,1080989266974941236),(1435,563017030879117397),(1436,1144046262049292393),(1437,1026930676807311390),(1438,131956697792617),(1439,131956831232101),(1440,77380144799411771899838671),(1441,9408924968811891458255),(1442,15302295669),(1443,348491185633614272747359012979740235178194),(1444,1026930678283706420),(1445,1148522920823586975),(1446,9003002018649834406021),(1447,332152148205239737023341769194789487059014),(1448,4169401060404647960601),(1449,14315051745353585434628),(1450,37783101295547713162223652),(1451,3726656680789190877209),(1452,1148557007630377119),(1453,9445881522749001416894),(1454,123314603042287727034376258),(1455,4169459613798752714829),(1456,9408812373322977894601),(1457,596757225082641086838088171656),(1458,522470889196527684),(1459,1139528917520589001),(1460,572010485097603104),(1461,9445881522747390746814),(1462,810734800049782805),(1463,8117540287063797440645),(1464,981897982156210240),(1465,3837377677628564643848),(1466,1144034165945630846),(1467,1035947774888738918),(1468,995359295028215828),(1469,572022030170808351),(1470,436899747228540953),(1471,118210385412126),(1472,1144032512651067518),(1473,563012082607079492),(1474,563003285440167968),(1475,69827377897573),(1476,69826371084375),(1477,68727262240860),(1478,1130473333042503774),(1479,68727262117947),(1480,563003285440184340),(1481,1040453574143418569),(1482,9408979023553701462238),(1483,1134994527070748796),(1484,522476387627212836),(1485,139104261415079),(1486,1148550411030372533),(1487,138552894587004),(1488,563007134804615245),(1489,68725181653069),(1490,8228216236355917185054),(1491,35667149065323536439697440),(1492,123155973701728),(1493,11953868506667541897220),(1494,77380661380308928101482672),(1495,4280131071041889673284),(1496,69826908086366),(1497,1157494381789184064),(1498,864778549428518976),(1499,77380661380308926490812592),(1500,8560081978854747472005),(1501,9003002018100078477460),(1502,3837283095438648746009),(1503,4686022498754461556768),(1504,563017031416061997),(1505,108312969494662),(1506,3837359656632179695633),(1507,563007134804353069),(1508,1026940575633997924),(1509,12885426217),(1510,631425591586592153365460287678),(1511,60480052568102),(1512,572025878662856735),(1513,76170185763930494244798588),(1514,8117535783463230546077),(1515,5172633493307947764658478781366352),(1516,5111771402567281864138860839272596),(1517,8043748802220925706372),(1518,56630687899667),(1519,15053047628335000698926),(1520,563003286044188704),(1521,15033172033),(1522,77078097884011393944461478),(1523,9076883579334148505775),(1524,981902380337037398),(1525,9408947493957323702462),(1526,65289853509026811628535944),(1527,1148557009375445173),(1528,522468140417458244),(1529,3837377671030823256069),(1530,563017030409265229),(1531,604183655912936430039030988932),(1532,572025878662783005),(1533,73753035317191154398240964),(1534,572010485164277791),(1535,563003286043754525),(1536,122408425186410819356295234),(1537,4612194982366664065072),(1538,8855446076609772716231),(1539,515044718053547161499015979150),(1540,1130537659036631188),(1541,959366236432547868),(1542,869294244488265756),(1543,1080983771162443888),(1544,1010193228122421060965725913120),(1545,35062833733974060490694733),(1546,959376134184804486),(1547,135252682432678),(1548,70125667467949770584162437),(1549,563013732344234075),(1550,8560262142083443769477),(1551,574473094970082798742581878982),(1552,73752444949314404689027219),(1553,633902378359595187678180262094),(1554,633902378470248625024578281678),(1555,7969930299079227113607),(1556,7969916788280344584325),(1557,9445881522748665798861),(1558,53198639737299335484866695),(1559,562996688168656921),(1560,4612154448320548937801),(1561,12027664488512367419431),(1562,2990405),(1563,4353900032388126875727),(1564,7084310912915574169664),(1565,14462814868921438027822),(1566,563005484933226569),(1567,1107989973884592297),(1568,1148538315999994054),(1569,633902378211998707192279056541),(1570,454914145603756037),(1571,5172623582532897679568863211782182),(1572,1076486768202145926),(1573,604182749218571719067553030340),(1574,14966915271),(1575,8707908163811694420101),(1576,77379554490087314904653984),(1577,77379554463060768935116959),(1578,1153061709319880876),(1579,9445872513900143747292),(1580,139104395731104),(1581,3837377677628094857224),(1582,67627884724311),(1583,8744279165676485886020),(1584,6308946002),(1585,131956697530473),(1586,5192928284428498070106432943407262),(1587,9408979023553499766974),(1588,508960090515644448),(1589,508960090381033489),(1590,4353940564784773193801),(1591,1004356048922083357),(1592,122606351818844),(1593,2535581007852476998544656895000622),(1594,3837386685927331012676),(1595,8449622216635707965641),(1596,9408965504507206557855),(1597,73752887527039391577047172),(1598,572019282331623472),(1599,9003002020299101733012),(1600,1148550411634647206),(1601,4685981954811332124701),(1602,436899747228942367),(1603,436896997979717663),(1604,454914145604223049),(1605,572025878461734974),(1606,604181237950603200797040853126),(1607,436899746758762521),(1608,77380144848953015792959657),(1609,508960090515300369),(1610,77380661398327724590244009),(1611,436899747228540957),(1612,77380144799411771899830473),(1613,77380661402830222222934182),(1614,4058752127208774099017),(1615,436900847075713049),(1616,436900846605934617),(1617,8117540287063193264261),(1618,69826371108951),(1619,328780366661976081),(1620,1013431426018943123),(1621,1148544911525953705),(1622,10810269458237556883522),(1623,9445872495206566863053),(1624,1040457421158785193),(1625,74357719601440902302261449),(1626,1153061707239014572),(1627,9445881521099398504670),(1628,8781695141208057897161),(1629,9445881514501254799550),(1630,9445881516150522241214),(1631,4899495977),(1632,70126147096801536703266948),(1633,8449581680390569533588),(1634,9445881516149314142367),(1635,42041724001885539835292774635983650992),(1636,4280027476153482846233),(1637,9002984002601856114836),(1638,1139509666066628636),(1639,9335137996365948010660),(1640,72846340893922941463986312),(1641,9445881516150320914622),(1642,572025879736934462),(1643,77380144848956864553558185),(1644,8449599696438547783828),(1645,9003002018649833898131),(1646,77380144857966262831538351),(1647,8892362086054467592393),(1648,8449581680389965119635),(1649,77078245480477032680243375),(1650,1139534415481462938),(1651,1153061706366836926),(1652,15053034108739421585474),(1653,138554573168844),(1654,9076798003793396162695),(1655,8560329687829369200776),(1656,8389361747),(1657,77380144848956864486310063),(1658,4990042282019735149658621567631494),(1659,4612208489316181753924),(1660,9003074085041039106244),(1661,1148557008301646017),(1662,72846340934460285912645768),(1663,1044962118485704840),(1664,1148557009375502556),(1665,13503584177088541343783),(1666,9335065929974743187652),(1667,1148557009039925461),(1668,9371954918370355814558),(1669,125906229428372),(1670,125906229469332),(1671,8892375604549394178212),(1672,8523301078498788278405),(1673,981901280825409620),(1674,1144046262788145329),(1675,127006345150630),(1676,5839167558),(1677,591805464962424588981524570308),(1678,9408911461862038323398),(1679,35667370430758769629257801),(1680,1026943871617933408),(1681,9408947460968484798633),(1682,727944410248868925175312482310),(1683,127008962560169),(1684,8265145769249180598430),(1685,563013731605979204),(1686,119860593524760),(1687,1013429776953188487),(1688,131956831232073),(1689,77380587633871626241040558),(1690,792726454291046533),(1691,9408965511654300860594),(1692,436900846270406673),(1693,436900845800644625),(1694,56630687998025),(1695,1107991623152033961),(1696,77380144799410671918325920),(1697,73752334255331463746543741),(1698,122609573044256),(1699,117661570236615),(1700,1148557009711120577),(1701,77380587593332632860598448),(1702,9408979022453182972082),(1703,77380144799411771899814089),(1704,5192928284126082183796331721916573),(1705,1324083581899038729),(1706,8892344070555641061533),(1707,436899746759057433),(1708,117110136447109),(1709,4686035998004109107229),(1710,436899746758762513),(1711,563003284634443793),(1712,72845197060661489580671112),(1713,9371909846632638414880),(1714,981897982155816976),(1715,563003286044188752),(1716,77380144799411770892746909),(1717,508963937866604583),(1718,20605326119329653072614739004164243522),(1719,1293597046759004971236982133828322460260745252),(1720,8523409192380991725769),(1721,15089819494548301324294),(1722,69826371051551),(1723,531474789647925279),(1724,2576128491667288936085707345477676),(1725,1022438075987951764),(1726,53332622811168),(1727,8892402627796626940069),(1728,4169459613798484222000),(1729,1008926177124515936),(1730,77380587593335931865243849),(1731,2150190460839210870385628521054212),(1732,138551351017497),(1733,7416352306241809203224),(1734,1044931881915957381),(1735,1474728),(1736,17047535735),(1737,38387896309805347112812623),(1738,105565197295772),(1739,8560329705974398263431),(1740,119687567288493311217205314),(1741,9408965512754617893036),(1742,9335065932723052249140),(1743,66498890031625530464845957),(1744,72846304040972138493558980),(1745,77380587593330982452273328),(1746,130857387729065),(1747,1044962118283944007),(1748,119860593524789),(1749,1076477972109123721),(1750,1153061709118423233),(1751,4685981958111746515017),(1752,77077839584549018143350918),(1753,140200551817373),(1754,1112516666678870180),(1755,13355434071),(1756,436895898468065297),(1757,71335183677927803335647252),(1758,4169401061504159588383),(1759,40545916528978668292919869428718125092),(1760,13355860100),(1761,68174016315416),(1762,9076843046387410583687),(1763,40545916528978668920253289720189853794),(1764,138549136490620),(1765,135252682383526),(1766,135256373444774),(1767,563013732344225877),(1768,1040457419346706568),(1769,18777597050402363529304283675741339692),(1770,69827377922156),(1771,19608222563471558257265569583452962820),(1772,21104030009139818081447655068085469228),(1773,139101173350424),(1774,3837283095438648614929),(1775,572010485164728400),(1776,2292182188181463838263381710028846),(1777,1148550411634647238),(1778,119688268305299409180672066),(1779,132506789388513),(1780,1376309),(1781,1144053406526062644),(1782,9335047910077265846336),(1783,1157564208629153856),(1784,12885336088),(1785,2535563671855448907461402672087084),(1786,106115020169383),(1787,1008874492694888500),(1788,15033761888),(1789,77380144799410672119685280),(1790,9482765963555997745204),(1791,9335052399378812108852),(1792,77380587552798586611278025),(1793,139100368142360),(1794,9003096605238333579460),(1795,9445881518900173848699),(1796,563003285574426644),(1797,15033172009),(1798,1315888263718934526743289963345492793302065196),(1799,77380587593332631518388405),(1800,9408843892471847182400),(1801,77380661434357069687201961),(1802,8264902534729476866100),(1803,815233455163146264),(1804,69823436013043914066395305),(1805,810746348211044404),(1806,77380144857960215047700649),(1807,9408924972109151125673),(1808,77380661380311127124451497),(1809,77380144848956864352297136),(1810,69825498636373),(1811,8302030248547540246552),(1812,8744499848655498158178),(1813,702630267588354072),(1814,76473450452716847795347620),(1815,4685981958111276572703),(1816,127006345150633),(1817,4949479930832758328380949130682392),(1818,495453140528324615),(1819,69825297309778),(1820,140204712665279),(1821,77380661434362020241326273),(1822,9445881522749001294014),(1823,1153060605781074065),(1824,42540427918934314938687739277767868480),(1825,73753035317191153861173381),(1826,77380144830941916288377008),(1827,76473450461726244261494952),(1828,8781695141206178537647),(1829,508960090515800143),(1830,1139543212916793537),(1831,127006345224358),(1832,8560158547195238596744),(1833,1144046258022760553),(1834,77078097843478997297914022),(1835,1026919682362122292),(1836,1080962877890568244),(1837,76473118420332917489574057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755306,get4 s2755306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d445682a11c8d 0x18dc41644098812 0x93459086670d42 0x17ac204882f106a) (w 0x26a41b985f30bde 0x2532456c0010baa 0x26a63bc87771c4a 0x17c4455ce251155)) (q (w 0x1ddc72987791352 0x26a645680010eda 0x9dc17a80b713b9 0x2de38b81b7083a) (w 0x4be1998197025d 0x17542cc8645016d 0x445687771392 0x259205bc9a9104a))) (q (q (w 0x1de405b89471c4a 0x20d205bc8ad0eda 0x22b43bb80b70bde 0x287c4a640b78002) (w 0x161453d882a915b 0x20b440a89b50c6e 0x1754412881b106a 0x179415382950002)) (q (w 0x2dc00085d90bba 0x234240dc2a1103a 0x1ddc3bc8855115a 0xa8400085dd1036) (w 0x34f405b844b054e 0x86c3e340b7816e 0x184e30985ce9037 0x2c8415282cf05f5)))) (q (q (q (w 0x22b621b8da285f7 0x36344d4c04100dd 0x3400887da93bb 0x5bc41f4a1f8026) (w 0x34f613f88d494f7 0x175459c8e5b12c9 0x2514083886e9673 0x25d42ee8b389b47)) (q (w 0xc960d783249673 0x27041898b79000d 0xc9451a86e70896 0x345a4e0c0010baa) (w 0x36340eb80411c36 0x177420e81af1196 0x42ea827f11a2 0x2c8404189b51382))) (q (q (w 0xa841538295054a 0x22aa4e0c0b7050e 0x99413b48ab850e 0xb441b2830d16f3) (w 0xd546938717036e 0x177437a88cb025e 0x9fc4608b3511a2 0x1ddc05b88ab0002)) (q (w 0x22ae4e0876d0ef2 0x386e4ab85dd12a5 0x2dc7298b391a79 0x27043b687770002) (w 0x270415088aa9383 0x93472686a09157 0x1cd446888cb1332 0x10244ccc27f0baa))))) (q (q (q (q (w 0x17cc2f785eb0bc6 0x22ac1b980b70002 0x206c33987d29383 0x24041aa8da5036e) (w 0x2cf42ea88b50b32 0x42f985ef1a62 0xdcc24189c10eee 0x1f4e150874b1156)) (q (w 0x10242f18999016d 0x1cd43e98bb30bd6 0x22ac1b985ef0be6 0x207c05bc2a10002) (w 0x102605b88bb04fe 0x198c62a863f1c41 0x7b40438e548fa7 0xcac50b481b8e1e))) (q (q (w 0x26662108e449157 0x8e470e8e2511c1 0x227c2048a0f0cce 0x23942f588db0bda) (w 0x270605b80010bb2 0x23bc155866318a9 0x42ec88e51382 0x39224e0c409016e)) (q (w 0x199c34f86a10702 0x23942cc85b3141e 0x17542f985e511b6 0x35821c0c6370df2) (w 0x1a843548b9b0712 0xa642f1823911b6 0x16d42cc88e5141e 0xe0444f8195125a)))) (q (q (q (w 0x17544e088e30c6e 0x102437c80b70002 0x207c66487dc8703 0x238c47282190626) (w 0x17c42f385dd113e 0x102437c838111d6 0x42ea86e70896 0x27445d4219816e)) (q (w 0x2ecc7128dee8703 0x1cd410c867f0713 0x285e1a18d189383 0x1cd42f8838911d5) (w 0xe2610c80b70002 0x6542cc87450b69 0x179c2ee88e311ca 0xe2444f89c111d6))) (q (q (w 0x175410c84090df2 0x1aa205bc0b70002 0x19945ba42198682 0x199465943898cc6) (w 0x87c10a86a08813 0x5460a8884c8e8b 0x2992170c2e11695 0x15142c3489f8cf2)) (q (w 0x14043a449c1883e 0x2afc0554b398c86 0x2ae6298d9d0b16 0x227a59ec3cd0c91) (w 0xa2c158489f9c7a 0x2cf659e87488563 0x374a5a5c6710f8d 0xf5c0404b758ca6)))))) (q (q (q (q (q (w 0x2e6e24e8d708103 0x26b235dc7150d75 0x180468749ad8932 0x1f161e087c49967) (w 0x352a551c7731545 0x1c0c4d24cc98eea 0x286e3718a1a9a1f 0x390a522c6f51489)) (q (w 0x1dd44564d3d8dfa 0x2f9e38b8be6915b 0x2ce2204c5fb0811 0xc1c5044b398dea) (w 0x352e377873c9413 0x347a6b0c4511aed 0xc0c3c24d1f8e1a 0x35c63898d9a8f0b))) (q (q (w 0x186a6bbc6ef1459 0x5cc1ab461b8e12 0x2ad63b88ab486af 0x221a6cdc7691c25) (w 0x148464948878ee2 0x34ae3768d2a9927 0x2cca1c1c6ff0705 0xa8454f4b338606)) (q (w 0x31ce3078c72953f 0x361a307c60f1bc1 0x1c2430e4305860a 0x2dd63088b748c3b) (w 0x1cf2456c8ad198d 0xb6c6214cc78dc6 0x1d1e3ba87469887 0x354243ac70d10e9)))) (q (q (q (w 0x5040424d518ee2 0x2e665cc8d6e810b 0x310a68fc5db1a3d 0xa9c6a84c438ee2) (w 0x49e0b181269aa3 0x35be210866d0d4d 0x38ba6c3c35f072d 0xfe46a34dd38a5a)) (q (w 0x326f0cda51a4e 0x3f2709c42b083e 0x57440a40fd8a8e 0xba46714e2182ae) (w 0x12cc3b142e98aaa 0x383c3508505042e 0xab462b86370c02 0x1da43938a0f0cd6))) (q (q (w 0x183e30785a499c7 0x383e45c85e512c9 0x10dc507866b0d3d 0x338e31b876919c6) (w 0x38be272853b0b15 0x1f4a721c447016d 0x79440d47d38ed2 0x17644b24e4594d6)) (q (w 0x17644654e4792b6 0x26bc4a34e499192 0x393628c848a935f 0x2dc4fb8279016d) (w 0x395607987f29ca7 0x2dda3ccc7d30f31 0x366c62a83fd0976 0x1f4e155876917de))))) (q (q (q (q (w 0x31541fe84bb1791 0x1f4c2ec8bef1b36 0x391c6a687690556 0x1be412f87990b36) (w 0x1f4e4b588168f33 0x25ae41685d9105d 0x390c05b87990001 0x38945f147999ca6)) (q (w 0x2a323ccc0b70f32 0x24b468682ad0062 0x390c2318799032a 0x226c50747999ca6) (w 0x394c38b8d190686 0xa144b54a8d9c86 0x2a3605b8001151a 0x44009800d0621))) (q (q (w 0x139427a874717c7 0x2a340ca8e2d148a 0x1d1e7218e530f32 0x27223cccb3f1c35) (w 0x43a380b7050a 0x1b6c131881a816f 0x1d1e0db89cf1a2e 0x232a40dc22306a9)) (q (w 0x9da522c8d10bba 0x36d450781af0302 0x112c52c825f032a 0x2dc72185d50dce) (w 0x394c2dd80011ca6 0x245a05bce43016e 0x1d220c0c91d0bba 0xb5471e45bb8e52)))) (q (q (q (w 0x146428d889894b3 0x20cc41c48998a1e 0x2052546c50f0a32 0x38fc3fc82a702aa) (w 0x205c0a180e6967f 0xbc23c40e7967e 0x353619d8a67167f 0x7b26cdc2031321)) (q (w 0x1da44a84e1b837a 0x17dc5004e2d8eea 0x14b462e4e3d8b32 0x7fc0d24afd95fa) (w 0x7b20ffc1d11b1a 0x10ac1ce4217842e 0x6dc38b8ab698bb 0x49e06f8126956f))) (q (q (w 0x27bc721c27f1175 0x16640cb8a669ca7 0x193c6db89ca9cb7 0x146472686b90e9a) (w 0x1f8c61c81269b6f 0x2402093c0f301da 0x33fa726c311061a 0x3b472682dd031e)) (q (w 0x206c6d24cff81e6 0x174c36d8d169037 0x26041a1864f0576 0x1c5c2458489194a) (w 0x205c72ec52d1303 0x1c1c0db81071cbf 0x2602730c2fb1072 0x6dc730882b151a))))))) (q (q (q (q (q (q (w 0x398617d88390e0e 0x11e422c82a701c9 0xcbc24f84f118ee 0x399606c88be9cc7) (w 0x314c7178abf1a59 0x1de42b08817035a 0x38be2f7868698a7 0x263a66cc49f19b1)) (q (w 0x240e27f84791206 0xc2a4c7c3a51575 0xcec19a80110026 0xdf418b834a9577) (w 0x1efc193434b86fe 0x399e4f788ba8f7f 0x2264296811d118d 0x1c2c4c0411d85d6))) (q (q (w 0x16fc08e81b71133 0x47613f8e531b1e 0x13fc3948457021d 0x127c66c8902821f) (w 0xea42ab490389fe 0xbec7334557874a 0x9fc08e88d51cd3 0x13a427d84ae823b)) (q (w 0xb401380a09cd7 0x207c7308d8e805b 0x28208ec11d13de 0xfcc0084e618112) (w 0x1ec45ef4e6d8792 0x341619f8d0497bf 0x330a737c71314b1 0x18dc197860119f2)))) (q (q (q (w 0x13a43244cf98dee 0xb542ab8c651ce3 0x1c9c37b87131066 0x2cc409a88329ce7) (w 0x39de13f88349ceb 0x187c73cc313175d 0x39f649e809c9cf7 0x39fe36786dd04ed)) (q (w 0x36fa740c27f1071 0x23d26dfc4490d7a 0x7e435248f5808a 0x11fa31fc3f10c7e) (w 0x34008830f01ca 0x1bdc3218abb0026 0x1c3948aba9d07 0x1ca462b400798ae))) (q (q (w 0x315431f8a069d0b 0x32da31fc6690e26 0x1abc6df4e878a72 0x331616d8cc48d5f) (w 0x360a6dfc27f118d 0x7b2744c4e909f6 0x1cac3228a6b19e6 0x1cae30186370da6)) (q (w 0x1a9216cc2d91975 0x347c4124cf38862 0x26a42954e8b905e 0xc940d786071522) (w 0x784126810710ba 0x34b429c8b5a8a57 0x30ac6cd8713139e 0x208a5adc4f11072))))) (q (q (q (q (w 0x347c4724e8d850a 0x332435285fd0c9e 0x1f8c02081ce9d1f 0xcfc23f80db04da) (w 0xea422b8d59035e 0x13c450782390dee 0x18f42188e8e9d23 0x238c46d8e9116e2)) (q (w 0x3a3e1c08a0f0472 0x18fe729863f1071 0x88420188f506dd 0x3f43b1805d02ee) (w 0x10941d783a50a86 0x1761558a0f0cda 0x1ed443a84ad1311 0x19843f487f10fd6))) (q (q (w 0x2f7416b831d062e 0x1b942ca83490b4a 0x25bc485892112ca 0x17542fe805d12b6) (w 0x19b435286a70c3e 0x120c50782070472 0x10941ed87070cfe 0x176278863f055a)) (q (w 0x8e4127829b02ed 0x353c4e083fd1c3a 0x13c402e849f1a82 0x1bdc5a68d0480bb) (w 0x1cac00340fd89e2 0x1cd439b8df68443 0x100e4478a88863b 0x3ea16cc67505b1)))) (q (q (q (w 0x15dc30485790082 0x41c389832514ee 0xa846cd8b311066 0x341c393864907a6) (w 0x166c14a89b51642 0x120c27886f705f6 0x15e613f8dfe895b 0x20ca0c0cd310301)) (q (w 0xa842568e830a72 0x16962788d07054e 0x161a16cc2d91641 0x19d624f863f883e) (w 0x392395c6790ec5 0x494481488f815e 0x161a092c49f157e 0x2b7a47ac49f0856))) (q (q (w 0x54c41749038a86 0x50c40a498990a2 0x15ba4e0c56b16fa 0x20ea26ac40d09aa) (w 0x17ec4cc4abf82a6 0x2941008c069333 0x207c1508d8e8403 0x91c0488c0695bf)) (q (w 0x24615282951642 0x2b7e041828715bd 0x1fe2603c2871b85 0x33320aac81502aa) (w 0xa241644ccd8fba 0x200a144c9db0ae2 0x1ae471b4d059462 0x1ae44bc4d078ae2)))))) (q (q (q (q (q (w 0x111c56f49798ae2 0x6ac3d187ba95bf 0x35d41a9820f0512 0x19442ac8bcf13b6) (w 0x194c1a782d68f47 0x2ec65d8896e8f77 0x18744ed820f0511 0x1d34109865e8513)) (q (w 0x37de39a8dc29a63 0x39f271bc0f3102d 0x1ddc66b4e7d85d6 0x3a0e63488ea99af) (w 0x10141f987df000d 0x1ddc1268cd70d42 0x2572003c6370c06 0x30ea4aec6111a3e))) (q (q (w 0x347c56a87b50422 0x64193495d92ba 0x366261dc37d06f2 0x20ea748cc3b0f82) (w 0x205c4308153054e 0x3a560728b169d27 0x31a41328a91104a 0x20d473984571602)) (q (w 0x31945328d291642 0x370c09e8e7d1cea 0xa9c15082d51cde 0x20cc38988d90eda) (w 0x2b7c2b084830e6a 0xc9273ec81f151a 0x9343038b2113da 0x20d2003c0070eee)))) (q (q (q (w 0x209400389ed9a0e 0x20bc2b68405130a 0x207c5468269023a 0x3a5e56f8e7d1072) (w 0x4f44178c5913d9 0x37dc1348e97023a 0x207c5468e7d1072 0x1814197839693db)) (q (w 0x37de13c89ec951b 0x283a56ec60515b9 0x1c4c12f82ab1a46 0x205a73ecadf1a47) (w 0x3066ac8afd0182 0x20e456f89ed0e0e 0x27b66fb881d1cfa 0x121635e84850b81))) (q (q (w 0x27b257ec8d91081 0x3a544604df784fe 0x115c6348a9104ca 0x23446948e731602) (w 0x319c73a889f18ca 0xa9c16a8e6f127a 0x22ec6ff87130eda 0x1584241874b1bee)) (q (w 0x230249ec11d15be 0x15b42028985000e 0x341c468400795be 0x235445d800718cb) (w 0x232a003c93d1bee 0x1e003811d1bee 0x24f603180690fe9 0x1e4f68285000d))))) (q (q (q (q (w 0x1464287857913d9 0x340c2e24007800e 0xa140034579890a 0x2b7c691800793da) (w 0x144062810498cf 0x181c24481d7060a 0x261463088db08a6 0xa645078a6b035e)) (q (w 0x23bc42084c50542 0x1c15689ed0542 0x23aa535cd7d15be 0x29ae0038a6b0542) (w 0x23ba694c2a1000d 0x29ac6948df79a0e 0x319c3838bb118ce 0x2ed2535c9ed050a))) (q (q (w 0x1fca633ca9f01b6 0x356454f80f301b6 0x2802435cd2310d6 0xa144354d298c0a) (w 0x1c535886b8a32 0x29ae4f6848315be 0x239272ac0ed1ca9 0x26044774e738542)) (q (w 0x348c73981b70542 0x1c56f8a6b0e0e 0x120c43589ed050a 0x1e00389ed15be) (w 0x10bc5b88e11021d 0xa9c393819905d2 0x261446d829b00d6 0x3a4c57e82a7100a)))) (q (q (q (w 0x57409e8adf0e26 0x1c0ad814902a6 0x316442a410f93da 0x32920ccc2a7027a) (w 0x93c0d78acf0c9e 0x218440288eb0536 0x2b7c0cc884111de 0x56c0a4815302ba)) (q (w 0x66608789ed000e 0x37dc1538d0710b1 0x54c0ae810f0332 0x2012087c9ed000e) (w 0x2bf441984ff024e 0x23ba093c13d1d26 0x14640938859054e 0xa9c47241278a1e))) (q (q (w 0x474093810f1312 0x5240a9815d15be 0x1f744f6800702b6 0x27b4003815d02a6) (w 0x43e3a289f2800f 0x49e41785dd1069 0x66647285d911c5 0x3400883110b65)) (q (w 0x32bc1f980131576 0x1ddc66b86a1108a 0xba631b86f7049a 0x23023a2c00d061d) (w 0x20923eec8cb0bc6 0x742435c82f0bc6 0x17744724981835e 0x2c4072498991d6)))))))) (q (q (q (q (q (q (q (w 0x39441658e4e8163 0x23ac2f388e293db 0x19441a48a8894d7 0x2bf6003882a95bf) (w 0x2bf252ac45714a9 0x2aa652c083050e 0x26346ba885f02da 0xe4a055c8bb11aa)) (q (w 0x3292657c39d008a 0x6145cc4ca58756 0x2dec1a9820f0f5a 0x15645528b8913b6) (w 0x1b9438386510a5a 0xbc461f4df78b2a 0x30fe36e86cf1642 0xa8459084830a55))) (q (q (w 0x2bf4652881f1c23 0x1c1c3dd8df69c9f 0x20b441888210386 0x20e424f8c53106a) (w 0x3a2c6ed8779095a 0x1de425688390ca2 0x1e644168835103e 0x314e6528afd1c9e)) (q (w 0x23846dfc2a11b7d 0x393e0038c531bef 0x38467278e111949 0x218404982e3044d) (w 0x348c4778a491d1e 0x69c1c08a0f0472 0x236c68f8ad50c9e 0x393c0038def194a)))) (q (q (q (w 0x346a049ce1111c6 0x8e470e86a91cf6 0x10dc13f88bb141e 0x1b940498607093e) (w 0x393c70888e30332 0x329400384831bde 0x1c18e409398a6 0x23046d788d085c7)) (q (w 0x12b413f8deb0542 0x368a18ec2e30ef2 0x24544ad89790a5a 0x1de4256831d12ae) (w 0x36fa18ec00705c6 0x2aa6d1cc53000e 0x127c25682a104fe 0x329418e8da30ef2))) (q (q (w 0x390a055c09318a6 0x348c45d431d84d2 0x23d4720431d863a 0x36bc28788db0cea) (w 0x1bdc18e88ef0f46 0x238427888eb0386 0xf12256c8e3000e 0xf163438d6b0c46)) (q (w 0x367c13f8c671175 0x218424f83c5080a 0x2e2446d834306a6 0x36bc2ac8aa51aea) (w 0x1eec256895f0ca2 0x239c47588e309e2 0x1e6405588e111ae 0x1c3838c530126))))) (q (q (q (q (w 0x2d6a049cca50386 0x208a02ec77500ba 0x3044d940ab81c6 0xbac652805d0e0e) (w 0x3a2a02ecafd0126 0x348c3278d95024a 0x31544e78649113e 0x1c9c3b587131b36)) (q (w 0x329437b882d1072 0x2bf4278809305d6 0x61440e412580ba 0xb0406087ad1732) (w 0x20c441081c3057a 0x1fe411882ec8183 0x143c2c4813d02d6 0xf1420280c113b6))) (q (q (w 0x374c5c48353102e 0x1c1c2ac87bb154a 0x20c427888210386 0x127c32885950dca) (w 0x20b441a86511d16 0x24c652805d024a 0x3202ec96b15fa 0x172060c421085a)) (q (w 0x2fca02ec093050a 0xd4c244409380ae 0x8c6229848a824b 0xb061a48bdd1bad) (w 0x28ba1a9c9e51209 0x20ac110c4f10442 0xb642d243c59c5a 0xb8c41c881f05b3)))) (q (q (q (w 0x9e4003895f078a 0x2a22171cca500ba 0x37bc11043c58ca2 0x205c2968d06895b) (w 0xb8c40f8835020e 0x329402e8afd095a 0x882171c279000e 0x1b6469442218eea)) (q (w 0x14b471b44ad98ee 0x348c411883912f2 0x20946868d5901b6 0x20d440e8195095a) (w 0xb8c57e84f10442 0x37da171c05d194a 0x12b22d2c285000e 0x37aa324ce63032e))) (q (q (w 0x23ba16cc22105b2 0x257c16c88bb1a46 0xb8c13f85a5000e 0x2c8a003cca500ba) (w 0xa844688979020e 0x36c5da886085b3 0x25e46868d590a5a 0x88416c88eb1176)) (q (w 0x12b2110c27f0b4a 0xb6645d88db032a 0xb6415086491181 0x13c413f80070442) (w 0x329402e82e30b4a 0x20bc003c2e3050a 0x9fc15088ca80bb 0x2392110c05d000e)))))) (q (q (q (q (q (w 0x1740038221050a 0x380c02ec11d000f 0xb660f38a0e8443 0x884652831d11dd) (w 0x2182110c05d0542 0x29e454f82e39cba 0x1c38382a10386 0xc761108ca500ba)) (q (w 0xb8a256c2a100b9 0x12b43f181b901e6 0x88418e80db01c6 0x329402e80070e0e) (w 0x17469188388443 0x39742cf42e3994a 0x1c3838735036e 0xc761718ca500ba))) (q (q (w 0x208c0db80f31cbd 0xb8c18e80db01c6 0x329402e80070e0e 0x6dc38b8dca800f) (w 0x884142800680bb 0x8863c487b2800f 0xb8e2f483190f21 0xc7629f849d092d)) (q (w 0x2f9c2e581e503d9 0x28fc369872d0e5e 0xb543b886631626 0x2a7436a831c83cb) (w 0x17fc2e744ad8e32 0x38c57f459f86c2 0x22c43ca88e68b4b 0x9fc4668287050a)))) (q (q (q (w 0x125a324c93b0e32 0x20c233ac4550932 0x199459546498c92 0x1e4636384968f13) (w 0x121a1e1c3c30c61 0x18c661b83df0d7a 0x2d414681210229 0x211422047a38262)) (q (w 0x2cf23d6c3a9075e 0x1ca43d6843718ee 0x23723d6c45709ca 0x211641387b3850a) (w 0x1eb2458c0b7000e 0xa1441447ad8dee 0x162a4afc8df1277 0x257a098c4e50262))) (q (q (w 0x5b4458813119ca 0x24ea098c4e50b16 0x5dc05b812119ca 0x162c17585870872) (w 0x2312090c13109ca 0x22c641482a104fe 0x279605b89b391be 0x28fe67287a30b15)) (q (w 0x486272812113ca 0x257a4f2c80106d9 0x1e8c6724a9f816e 0x162c05b88290f47) (w 0x139451f4aa589ca 0x1642f58b72947f 0x28fc40489371222 0x1ca4517843d154a))))) (q (q (q (q (w 0x2dc2728587080a 0x1e8c54f4aa58242 0x484552844102ea 0x162c2c383a9075e) (w 0xa84461412189ca 0x209c142827f11ba 0x1c46f44418f5a 0xa6408f47a391ba)) (q (w 0x115c58f88c5097a 0x47e2728729000e 0x1e8c08f8285104d 0x161c098844102ea) (w 0x48451f84e50b16 0x4c613f8826823f 0x2c7c5a680b10979 0x9a409886f708ae))) (q (q (w 0x1ca42208171023e 0x484272858b0b0e 0xa8413f88c28163 0x48613f8828823f) (w 0xeaa0b5c16b1295 0x194471741719b1a 0x209441c882f106a 0x2d414681148883)) (q (w 0x1eb607b82a719ca 0x252e46180b71189 0x252c09080b70261 0x1b046e64a3f8dee) (w 0x73c2d781a4953f 0x1d244d485af83ae 0x2c840d78a91153e 0xa8415282f105f2)))) (q (q (q (w 0x1eb43bc872909ca 0x26a61d5817502da 0x89c33b8a2f0a55 0x2a442d78063012a) (w 0xbc417c8b21035e 0x1c4c38b8749054a 0x139415083af0d82 0x5b43d687790e52)) (q (w 0x18c07d452b82ea 0x9dc54882650b5e 0xbc417c8b21035e 0x28fc1508749054a) (w 0xa841d589a90a56 0x1eb43bc872909ca 0x14e46d6452b82da 0x1c05b87e08b5f))) (q (q (w 0x1de459883aa8f5b 0x1c461452b8a56 0x1c41382a104fe 0x28be1ad84969353) (w 0x12644d680e5163d 0x14f431f4a3f88aa 0x23144d481208c7f 0x28fa4d4c2a11352)) (q (w 0x26a4150800301e2 0x209a4d4c3ab0ef2 0x12ba08fc9a9023e 0xfe411349a984fe) (w 0x125c186800d07f6 0x2a4627a85730afa 0x161c1f783cd0019 0x9fc4014aa5892e))))))) (q (q (q (q (q (q (w 0x16413f88c095fb 0x167c57ec10515fa 0x34113863d0cee 0x2a96552853d012a) (w 0x2a941d683a71351 0x26a65488a35027a 0x2a966c6806f03ad 0x2bf2591c319175d)) (q (w 0x2a444f189a9093a 0x30fc0d782770db6 0x3e417882f91642 0x4f41508a3501e2) (w 0xc0838b3110ba 0x1c6408f852b0ef2 0x38cc220410799f6 0x9c4128b1d1592))) (q (q (w 0x60c0e7805100d2 0x1fe4373883504d6 0x20ba220cd8d0baa 0x17f4412882d1646) (w 0x187c22086070c06 0x36344f182550baa 0x6bc5488a9f04ee 0x1c641788b21187e)) (q (w 0x217412e86e719f6 0x1de459882f9103a 0xa8407880f91046 0x41c0e5811b023e) (w 0x22c2083c52b0e6a 0x41e083811f016e 0x28ba048c2a70121 0xc3a08fc53d093a)))) (q (q (q (w 0x47c07c80f1183a 0x1c6424e841f06b6 0x166470d85d28397 0xbc616380ac84ab) (w 0x110624e853d18a1 0x2ddc1858bdb1b41 0x44009800d181e 0x41c1d5452b893a)) (q (w 0x2fa405b8d1290bb 0x125c36c85d29163 0x441b649a98e2a 0x14dc05849e387de) (w 0x1e4636087908163 0x230a18ec7110639 0x1d02517c6e70dd2 0x295239fc73f0d56))) (q (q (w 0x18142db4a3589d6 0x177c63a4a55865e 0x19bc1b38d1c8bbf 0x3e4078830a9523) (w 0x236c74188e09593 0x378c0278c8095fb 0x2aec2778476963b 0x1b2436e8cca9657)) (q (w 0x67c5788a66967b 0x1bfc07089a696b7 0xc341878496934f 0x1f845ea801496e7) (w 0x2dde25f84cf09ae 0x2d7a5ccc00111bd 0x14644bc4b5f8822 0x1c8438f8c7292f3))))) (q (q (q (q (w 0x2ed60c781ce8e43 0x2bea5eac0af01f5 0x138257dc4510a46 0x9c50644e182da) (w 0x2dc0038924941b 0x153c2a484ae97e7 0x2314003894a981f 0xef61e083bc9297)) (q (w 0x1a1631086851875 0xde2298c99b0a61 0x1e1a4cdcc37068e 0xf8c4dd47878dce) (w 0x30fe2f1837c986f 0x19d2628c4131129 0xfbc1b64c5386da 0x2af62778abc98ab))) (q (q (w 0x8ca633ccf108d5 0x189c4bf42218442 0x9fc45f4233862a 0x170c61985c092ff) (w 0x31d614287e29867 0x208a60dc4c31835 0x31c6334c81850e 0x138c2c54ca58dc6)) (q (w 0x14dc6294ce58a6e 0x187c50d4c53875e 0x13746788ae699f7 0x319e3738c669a47) (w 0x269a6cac7150b3d 0xb543b149a789e6 0x1dcc29f836d07f2 0x368e07b88649b37)))) (q (q (q (w 0x351624b8d450729 0x1ce2608c4c11821 0x12fc6634daf8c4e 0x372e26c82329b7f) (w 0x173c2e5821f0cf5 0xa1c02e87d49b9b 0xaec41187a5117e 0x375e2878d0e9ba7)) (q (w 0x3a345b887950755 0x1c641d383b3075a 0x1b7c2908b8c9bd7 0xc4407b825f10ca) (w 0x374c4428719061e 0xe9c1d68deb1b06 0x1c745364b8d8766 0x1fb43eb84cf1ba7))) (q (q (w 0x1bfc37c86fd0fc2 0xecc6f58d83171a 0x22fa5c6c3a7075a 0x30ca5c6cb8d0f4a) (w 0x2a826f5c7d10f96 0x1bfc23b4def811a 0x179c5058bc89bef 0x2f22701c67f0baa)) (q (w 0x380e2f38e030dfa 0x31ac4328a8b100d 0x360c3be8b770a42 0x1d2c7468b710cfe) (w 0xeb41d381c51046 0x2e343f683b30616 0x201c0db83aa900f 0x193c44287150ba6)))))) (q (q (q (q (q (w 0x1fb438e874f19aa 0x1c0c5c6830d0622 0x3a3442e8b70900f 0x201c1d383b3075a) (w 0x1c5412f86de9517 0x1d444ed871b110a 0x201c37c830f0622 0x368a403c703171a)) (q (w 0x2a2c6c188070a42 0x201e1d983a7075a 0x276e290814918d1 0xecc4038da9117d) (w 0x22fa403c3a7075a 0xa1c13f87d50f2a 0xecc1d68e8d16e2 0x201c3f98711074e))) (q (q (w 0x1ae453648079046 0x2e362678a829517 0x282a64ac7731929 0x302c23f4da38c0a) (w 0x36a637f84bf09ae 0x282c708ca830fad 0xc3c6d486ff0cfe 0x43f0849f1b06)) (q (w 0xc2c3d288bf1c06 0x2fa43d687ed0622 0xeb41d98a1f100e 0x18147084e1b874e) (w 0x127c6c18da91c36 0x1f843f68a1f061e 0xc2c3d68e030002 0xeb44038be90622)))) (q (q (q (w 0x1e9445f83b3074e 0x2a0c6d18bc89c23 0x1bfc7088477097e 0x380c3f680010fc2) (w 0xc2c188867f0f5a 0x287c4038be9061e 0x22fc1d383ad0766 0x32043ea4bc98f4a)) (q (w 0x34da5e4cbc91903 0x3844bf4d3784be 0x129423b847d0a12 0x1f841b9830f0616) (w 0x2fa43d685ef0002 0xecc1d383ad100e 0x2b826d1c8231792 0x17bc3288571090a))) (q (q (w 0x1fb438e8bc90e0e 0xeb44038be90f5a 0x1f5a242c3b3074e 0x12144428cb10212) (w 0x1eb43f6830b0e3a 0xe9c1d6880717d2 0x5b407d44858766 0x12143f98c75038e)) (q (w 0x201c3ea87a5117e 0x208c1438da31046 0x172c0db860c890b 0x1bfc4bf460d8ba6) (w 0x43f08823090a 0xeb44038be90bde 0x12165e483b3074e 0x1eb620985110ad1))))) (q (q (q (q (w 0x20024bfc53d1001 0x391468e4bc98a6e 0x17f4369872d0e5e 0x31d63b78cb70cc6) (w 0x347635886b90919 0x73a63fc6ff18fd 0x10bc1cb4da3836a 0xe4c5fd8a0a9c07)) (q (w 0x3846639873a97f7 0x1aae35c86ab1465 0x28ce12f804b13c1 0xb0270dc4dd1879) (w 0xb0602b80530e1a 0x1e22716c4d30add 0x16c423e478986ce 0xce0198b3e8b63))) (q (q (w 0x2a8259fc32f1981 0x2cfc6614e2f8476 0x23540ca88b8967f 0x125a719c27f050e) (w 0xff638a85cb07fa 0x325c0c0f11701 0x20e271bc4fd09d6 0xd9c54b4e41850e)) (q (w 0x390445c4a978e2a 0x390e3268c909c83 0x75a610c6ff1841 0x6e62fe81b90082) (w 0x33a26fdc4ef1bf5 0x2e023d3cd250f4e 0x20e413f88d50326 0x15f43f34b819c82)))) (q (q (q (w 0x2a0c4ba8d6312a2 0x25dc610847f097e 0x29a437f8943000e 0x1c4bb86e3015e) (w 0x16547238e551286 0x1b3c4ad805d12ca 0x16a2534c41d0f2a 0x11fa674c5950dc6)) (q (w 0x349618986ff04da 0x39064bb8a8312e9 0x75c2be826d0b61 0x390412689f30fce) (w 0x1bfc0038d25097e 0x2df22bec7950d9e 0x33a42be895109ae 0x9d453487f30082))) (q (q (w 0x2594723813f0f2a 0x395442c805d10f6 0x6340c9829f083a 0x9fc45c895b11aa) (w 0x25dc0c182871c66 0x23fa2bec943000e 0x98c71845b18b32 0x15f2534c1b71ca2)) (q (w 0x22e22bec9331702 0x116461048b9850e 0x3086314873e9703 0x20e42be828511dd) (w 0xc9e1dd83268afb 0x3682674c24d03a1 0x13ac23d4d2586c2 0x116406d847a9c67))))))))) (q (q (q (q (q (q (q (q (w 0x2cc1864e418dfe 0x1dbc5d640b3805e 0x11ec5a6888e9c8b 0x116c37d84e30932) (w 0x388e3208e229c9f 0x397631c86030d51 0x397e1d283af0a11 0x32221c3f10885)) (q (w 0x21a5edcbdb06b6 0x19142cf88bf04ce 0x16640978d970e2a 0x2cd472c8a450dea) (w 0x2e4c460412f8baa 0x99e33f85ef148a 0x12cc1f883cb095d 0x191652a88c88b3f))) (q (q (w 0x12ba52ac4e3095d 0x1d7a219c433084e 0x2b4c2e94a95952a 0x144c39185708ba7) (w 0x144e3e487cb0f6a 0x2b4e2668ba71bd5 0x2dca6f5c429095d 0x39272cc0f501de)) (q (w 0x223c5fb4e638012 0x39d6290885e9ce7 0x39ee2128431095d 0x3e473ec0f1117d) (w 0x35a40c5858a9d07 0x14dc73d418b9582 0x37526b4c58b0b22 0x3a2e30f8dd58dc6)))) (q (q (q (w 0x120c4a588d30d52 0x2072747c3ab049a 0x200c61f8e9380b2 0x10dc21e88c1121a) (w 0x30fe4658e8f080a 0x252c4698cd51195 0xfd404b4e8f8906 0x14b442f813b008e)) (q (w 0x26d414689a50a1e 0x25e17f82350496 0x25c6eb8aaf0b19 0x23444c68e8f0576) (w 0x234c4658709187e 0x25e1d584831296 0xa362968c651195 0x38741fac64f1a1d))) (q (q (w 0x2614460828d049a 0x25c0b6885f0a5a 0x252c46988cb0756 0xcbc5fd40978906) (w 0x170c1a1890d0b26 0x1a2c10581ab0b8e 0x1c743848589080a 0x232c576850f131a)) (q (w 0x6ae37d88d111a6 0x6ac24f890d0789 0x42456c88c9097e 0x1f443d080011186) (w 0x2e244668aed0a52 0x23444658a61117a 0x1c743718a45131a 0x38d4241894b11a6))))) (q (q (q (q (w 0x2bb4296885f02da 0x252c46988cb0386 0x29144c688d10906 0x25e1d580970ef6) (w 0x35a45608dfb14a9 0xd341bd41ab8932 0x19f2146c4671ae6 0x12ba1e2c69f047a)) (q (w 0x317c350458d8c7e 0x2abe1628df28c7f 0x189463e81f1114d 0xf4c50641f18dca) (w 0x18960cb85b50b72 0x283655081bd159d 0xd0c1b085591195 0x1d04390873c959f))) (q (q (w 0x28aa3a0caa1040e 0x1a9c257866b1c46 0x1cbc3968acd176e 0x1aae3558b3697f7) (w 0x217a1e2c3c50d51 0x30fe2908b3781ee 0x2322289c5131865 0x38bc55c4c5f94da)) (q (w 0x31962678b7c9573 0x2c82571c42d15c5 0xca42574c7d847a 0x115454b8d251736) (w 0x337c4d58a549a4b 0x349472486fb1532 0x12ba52ac49908aa 0x11ea595c6fb1656)))) (q (q (q (w 0x22fc59584e3015e 0x1bec44e8d971cb6 0x2d242f98599152e 0x126452a88c10fba) (w 0x29d252ac5d508aa 0x1154057847b096e 0x29d62cc87150df6 0x38123c4c7150f11)) (q (w 0x12bc55d8d258c72 0x396c45f8a750f12 0x166444e88d11b2e 0x23043ee85f30bde) (w 0xe4a3c4c6fb0baa 0x29d65c983610b3e 0xe6403480631635 0x13ac6ae883e9637))) (q (q (w 0x10ec2168803095e 0x2a6466f84bf080a 0xe740348e7c99bf 0x220c58d836319be) (w 0x29142f2889d065e 0xcbc54c8a751196 0x2b223c4c5d50f12 0x29d61b08e19183a)) (q (w 0x6dc0788d8d0765 0x217a58dce53049a 0x200c257854b1a72 0x101421d842d07e2) (w 0x395c5c9850f14ea 0x1e245a48b351c92 0x396c73e47898baa 0x22742ea85991b2e)))))) (q (q (q (q (q (w 0x2d243ee88c10be6 0x2caa3c4c7890936 0x2cd41338a970a6e 0x126452a88d1148a) (w 0x99e22a8789118e 0x15b23c4cb2d1139 0x33b41b64a558292 0x14c3c5436d9882)) (q (w 0x10dc522405380ae 0x17bc4684a758fba 0x10e421e8b2d9182 0x231400088c299bf) (w 0x5740a98ccc99db 0x35a60af88ba9a73 0x20726b9c5210ad1 0x65c6944dd782b6))) (q (q (w 0x200c6eb87de9a53 0x101420f8423118e 0x37ce07b894a8fbf 0x200c40e8141194d) (w 0x109c461883f04ba 0x1f7c46084f109f2 0x12fc2028d728283 0x15ba27cc141118e)) (q (w 0x281c3b688bb029a 0x101427c88d50e22 0xfcc0a088c7097e 0x217a0a0c59f1296) (w 0x5060a084f99be6 0x1f7e21d8d5d1005 0x54c51bc4bf146d 0x20fc6ce88c7103a)))) (q (q (q (w 0xf2c0a084af09da 0x28de51b88c68283 0x35ce1698def0275 0x57445d814910be) (w 0x4f440e815b1006 0xf2c28184b9146e 0x231c0a0859f0a0e 0x37be0a4856e946f)) (q (w 0x2d246f18b1d06d5 0x329a58ec43f0fba 0x207412e8e19829e 0x234473d84e7107e) (w 0x337c40188c10bde 0x207266fc8c3146e 0x139c717c83f0ffe 0x231466f841f095e))) (q (q (w 0x230c0a088d30796 0x2e6c2574cdf946e 0x2c6c40e4e35883e 0x22744688d971cf6) (w 0x2d242f985ef0b32 0x29d466f8e351182 0x28de2ea83cb146e 0x12bc73d841f1659)) (q (w 0x29d651b83cb09c6 0xf2c25783f31b49 0x1f7446085f3113a 0x377c46a4b1b9692) (w 0x101458d83af163a 0x29d446383cb097e 0x2c6e51b8267118a 0xcbc37d85991415))))) (q (q (q (q (w 0x1f7c58ec5d5166a 0x5041e584bf080a 0x20fc58d8a75118e 0x1d52596ca3709d6) (w 0x1f7c5224cdf8e26 0x1014275883f165a 0x28dc53a88c7097e 0x2c7452247df9636)) (q (w 0x2c6c3ef84af0842 0x1f7e0a083cb146e 0x28de4018dd70add 0x12bc20f8423118e) (w 0x29d61e584bf080a 0x15bc58dc1531039 0x13ac463883f163b 0x12fc2028a7509c6))) (q (q (w 0x2cb663c8aa094eb 0x373438e859918bd 0x234c25f8b2d11aa 0x12d424b838f096e) (w 0x141c38a859f06c2 0x38d40a08503075e 0x29d44618001118a 0x22ec1e587df11a2)) (q (w 0x15bc0a4815d10be 0x231471a88c7103a 0x101453a88c30002 0xe3e3ef83cb097e) (w 0x2e1c46485f91b1d 0x1b644c585cb11aa 0x2a7c38b847d11a2 0x394c05d82d3036e)))) (q (q (q (w 0x22bc18981050756 0xfbc401814f00b2 0x20fc257843307e6 0x15fc2bd84f309c6) (w 0x446183cb0b3e 0x23443ef80f7118a 0x230440e814111a6 0x1d0445d414f871e)) (q (w 0x10fc5a883db1cbe 0x12fc45e814f118e 0x234c46886e30796 0xe3c460881d0282) (w 0x10146f788c6829f 0x53c42f881d097e 0x26a40db8d8e8867 0x2f41a588c88a0f))) (q (q (w 0x4146b08da5018a 0x230c27983ab107e 0x141c46280010e0e 0x109c4018059028a) (w 0x22f41ed83f307de 0x1f7c2cf8405119a 0x217c1c788c1103a 0x2f6219857b029e)) (q (w 0x2a74062cad911a9 0x230c00088c51ca6 0x2f425784e3096e 0xf2c25f881d0866) (w 0x2f60a088d30fbe 0x125c1a18e9306f9 0x230c00088c50e2a 0x230440184e3096a))))))) (q (q (q (q (q (q (w 0x15ec21b843d1cf6 0x2f43ef859f080a 0x53e6ab88ba828b 0x313a1a5c771196d) (w 0xc4c51d889d0bea 0xde45de8e590c3e 0x15bc0a4885f1436 0x20740a7834b11aa)) (q (w 0x230438a84970686 0x230c25b84b5094e 0x234c3ef80bd118e 0x140c20284bf0b3e) (w 0xe3e0a281410796 0x10141c7843b146d 0x51446380bd097e 0x109e58d883e871f))) (q (q (w 0x10a451b443389d6 0x51446384bf080a 0x10cc2b74507817a 0x10141c78507095e) (w 0x51446383cb097e 0xd2c0ab88ba871f 0x10ce27584b7107e 0x10a46218d691005)) (q (w 0x1c3c21984af0a12 0x217c2b4851911aa 0x464288c30ade 0x12fc202838f118a) (w 0x2f43ef83cb0b3e 0x2f60a08145118e 0x2cda0a2c14b0add 0x10142b7838f8292)))) (q (q (q (w 0x319a219c81d097e 0x138c27388c304ba 0x10cc463841f095e 0x50446983cb097e) (w 0x12bc25c8d728867 0x20fc401885f0852 0x53c0a9815b0292 0x15bc09e83cb0b3e)) (q (w 0x53e40e84bf080a 0x113c1a683470ec9 0x164235847106fa 0x12a4461881d04ba) (w 0x39ec0d5818b1006 0x15fc2bd8581087a 0x1014466814f118e 0x234c371859f097e))) (q (q (w 0x2f446587df0282 0x1ab20a7c4331182 0x1c141a185c104ba 0x62c62080c48317) (w 0x8cc5c78c2116ea 0x12a427184e71186 0x1f7c37184bf117a 0x10cc460814f11a2)) (q (w 0x50446980bd1196 0x6ae4c5848e8317 0x12bc4f183f3018a 0x167c25f857f0316) (w 0x234c05e84330796 0x1c6424b40bd8282 0x30141d7850308aa 0xf2c2cf80bd087e))))) (q (q (q (q (w 0x2f60a08433029e 0x231c2b7838f1039 0x12fc20280bd0af6 0x12bc1ed8740817b) (w 0xf2c25f88bd09d6 0x2f446280011186 0x50446986e30fbe 0x12fc58e414f9176)) (q (w 0x339c257418b907e 0x231c2bf84e30467 0xf2c20282d50316 0x2f446280011186) (w 0x53e0a788bb0fbe 0x12bc39e83f31c0d 0x167c25f857f09c6 0x231400088c30796))) (q (q (w 0x234c37187df017a 0x8ca214c7130282 0x62c42f84eb05ce 0x10a44638783190a) (w 0x101433f814f05d6 0x230c0a083cb097e 0x1f7c05e88c50002 0x20fc51a8dea829f)) (q (w 0x57c0ab885f1006 0x12fc202856f190a 0x231400088c30796 0x53c46887df017a) (w 0x8ce2718e7a82af 0x1dc43b1869705fd 0x4f442f88bb05b6 0x231c2b78c8502ae)))) (q (q (q (w 0x10140a788d10466 0x4461859f097e 0x3143ef80bd118a 0x2f625f814111a6) (w 0x5061f983ef0355 0x19120a7c63b1c09 0x59a0abc61f0c42 0x16545c141678ca2)) (q (w 0x143c57688d48467 0x10ce5ba85c08853 0x226c40e8b211ca5 0x395c724871506c2) (w 0x12ba247c94b025e 0x1aa46b780bd1d0a 0x1ddc63e8b2115c6 0x4bc24786370baa))) (q (q (w 0x1544257412f9296 0x3bc45f448f8a96 0x4be0978e668973 0x2cca281cc7d1ccd) (w 0x2f42dd4507803a 0x2b8c3548d6f095e 0x27bc45d87771642 0x1bd431b86010a06)) (q (w 0x152e2688b1c8a07 0x1d246668779118e 0x2f420288bb0e52 0x1344153883e8aa3) (w 0x200c4638dd70ade 0x10142578423083e 0x252c05e8a991186 0x15fe6dc8ccc8af7)))))) (q (q (q (q (q (w 0x10ac21788c71006 0x22ec37a85510af6 0x2f454c88c3080a 0x1aec4c645519296) (w 0xbec46545818c9e 0x167e381870511aa 0x2a64461854b1999 0x1de4058454b9296)) (q (w 0x15ec2a588c7093a 0x101405e8551079a 0x16321e6c8bb1296 0x12743bc80b11c02) (w 0x1c4452c454b9296 0x5a473a856a8aa3 0x333404884d102a6 0x8b431a457b9176))) (q (q (w 0x1a2c34384cd16d2 0x15ec401841902b6 0x154446a8581103a 0x23441e6859d117a) (w 0x230c2a588c70a06 0x1cd44a58a99025e 0x35b2116c3db1176 0x10646eb84cd16d2)) (q (w 0x23442ce812f117a 0x1cd44a585030b02 0x15ee0b48090899b 0x14842c6ca5d1999) (w 0x200c2bd885f0b77 0x8b43b688d5099a 0x22ec2a588c707b6 0xf344a58a991186)))) (q (q (q (w 0x15ec09e80908af7 0x1db446a84cd1006 0xf3425783db045a 0x2a64461854b118e) (w 0x3942048c8bb1296 0x170c03f81a700d6 0x235415382950ca2 0xac4658b0d0322)) (q (w 0x164c2cc85b70eda 0x22ac1958e0107b2 0x4bc28188d10c86 0x217a015c6f50b3e) (w 0x2354100808d10fa 0x8ec153876d05fa 0x234100407f9642 0x3092100c23b02d2))) (q (q (w 0x143c29088d505f6 0x80442f814314ba 0x2c8466684d100fe 0x2a644618503054e) (w 0x1fe1d788bb1296 0x1fc40184190afd 0x152c463802b0122 0x23444a58a991186)) (q (w 0xae1e688bb0a06 0x1fe01584ed0315 0x24601584ed084d 0x62e3c3850708d1) (w 0x1c541b085991b99 0x14d42c08c331196 0x252c241812916b2 0xebc281812f06e6))))) (q (q (q (q (w 0x233425487b50f92 0x1c4471d4201917a 0x80452e422d8eda 0x102c0c580910d7a) (w 0x21f403f885f0822 0x28bc11688d50e06 0x13a4259883f1186 0x2334254872909da)) (q (w 0x22ec2ce83731296 0x140c468802b097e 0x166428988ca80ff 0x118c28288ab0b26) (w 0xdcc24188cd117a 0x1c0c2b086f5025e 0x102c208894b0b02 0xe4a048c50311a2))) (q (q (w 0x126c5b3832f17b6 0x46c0488b1c8317 0x252c0c588c3097e 0x18407784848123) (w 0xb3409d406180ce 0x184050812300f2 0x327a030c16f011e 0x18442f80a18a42)) (q (w 0xf6c2668803103a 0x24441f8501095e 0x252c0c588c3097e 0x11aa030c50311a2) (w 0x1ae439184690a0e 0x15a43a684110816 0x1c0c2c080610a1e 0x12fc2ce8373119a)))) (q (q (q (w 0x230c517850311a2 0x20fa030c94b0316 0x143c607850110b6 0x1c9c5ac822d10be) (w 0x62c461806111aa 0xf3445d894b00fe 0x2174463402b8056 0xae45d802b00c3)) (q (w 0xae01586051b1d 0x295203fc76d0aa1 0x27bc01540918a42 0x17dc10f85ce8057) (w 0x19ec38a83610b32 0x9743c340ef8cee 0x230c2248123907e 0x22ec153894b08aa))) (q (q (w 0x27bc45d806113de 0x27bc42e88ba80c3 0x297453d802c8317 0x367c03388c3072a) (w 0x15ac51884bf1006 0x125c24283f107fe 0x1c6407c80f1187e 0x62c46389ef1176)) (q (w 0x12bc5b088d517b6 0x231a100c0611296 0x804166c18b1a72 0x26e47384201903a) (w 0x235217ec7291186 0x303c61143cd984a 0xd8456788d50e22 0x5242dd43f18cfe)))))))) (q (q (q (q (q (q (w 0x310446a881d13de 0x19fc10082fd1296 0x2cdc0c588c70056 0xebc39483f11296) (w 0xac464894b0402 0x1c4471c8a648403 0x2b3c16b88d50c9e 0xd0c1b088cb0e0a)) (q (w 0x22ec01588c9025e 0xf3217ec94b13de 0xf364a5850f0a42 0xf341f8c85b1999) (w 0x230c1d289ef0cfe 0x231c4a5820116ce 0x134466643cd8316 0x144c205851d0ad2))) (q (q (w 0x217c5ac88d5131a 0x22f44658595079a 0x19fc1b98483119a 0x4bc1dc89ef1176) (w 0x2d9c461802b1192 0x62c463894b0402 0x37cc17d855a879b 0x22ec1e68715092e)) (q (w 0xea41d2806113de 0x80417e818b1296 0x5246148d04879b 0x3e4078885f090a) (w 0x235440e850f16b2 0xf343808703092e 0x22ec4a5820105fa 0x62c463806113de)))) (q (q (q (w 0xcc41f888c28403 0x19c40e81491a8a 0x1c6407c80f1090a 0x252c5678c931006) (w 0x1484030802b1192 0x22ec100876d11aa 0x13e40c588c713de 0x77c3dc828880c3)) (q (w 0x147430d8d6b0e4a 0x170c5af85130816 0x2d6446a898d03e2 0x120c46688bd0252) (w 0x27bc45d867f06e6 0x232c38285951296 0x2324097818b118e 0x1c446a441f18056))) (q (q (w 0x2b4c327898d11aa 0x7c442f81490982 0x22f446587050b2a 0x4bc1b98483119a) (w 0x22ec33f802b1192 0x230c0c588c713de 0x252c030881d0936 0x7c646a8e6900c3)) (q (w 0x33ba100c3a51a11 0x200c6c785ff00d6 0x27bc45d81f11926 0x2cdc030818b118e) (w 0x1c445ca40619296 0x12746ce858683e3 0x252c4638dfd086e 0x2762144c06111a2))))) (q (q (q (q (w 0x2d9c23b8bdb0a16 0xd8c46189b908aa 0x12fc24d87d91296 0xbf652e856b1186) (w 0x252a1e6c4471175 0x8ac17643f1892a 0x2dec6be856d13ae 0x7c446a85210586)) (q (w 0x2e9c2e2864f0422 0xdcc46688bd05ae 0xd0c03088d1025e 0xd8446585950e0a) (w 0xa240a5802b1192 0x217c4a5835b07e2 0x3332115c8031be6 0xbf2115c22b0236))) (q (q (w 0x193c0f888d50a42 0xac464812f05ae 0x1c141a1806111a2 0xa240a583611196) (w 0x217c4a5835b07e2 0x8ac41f88031be6 0x22743038cd68457 0xb0e3038d8e8513)) (q (w 0x10ec3bb82510d4e 0x184468864f0456 0xd0c01588c905ae 0xd84465812f0e0a) (w 0x74a176c3cd1296 0x93c03586a31c52 0x193c0d382ed0c0e 0x2d1409782d70b8a)))) (q (q (q (w 0x232c2ca87050686 0xac464894b06c2 0x184468822b0876 0x4be0c588c68057) (w 0x37fa0c5c6070755 0xa220e9c81d050a 0x8ae03088d1165e 0x86c52e829b107d)) (q (w 0x10b43b486a91b0a 0x230c03088d10c7a 0x86e097894b16ce 0x53410d8607088d) (w 0x10b431e822b1176 0x143c2a98c0f10be 0x23444a588d503a6 0x12e20a6c12f00c2))) (q (q (w 0xb0c60e40f581ea 0x22fc0a4856d080a 0x252c07880f9103a 0x4bc015806111a2) (w 0xb342c6402b89f2 0xac24d88c3103a 0x30fc09789ef1296 0xae4a5812f029a)) (q (w 0x186334854f03e1 0xde2097cd310ea1 0x1474203874d07ca 0xdfc01d8358829b) (w 0x1d342b1803b86f2 0x1ed43e587e90cbe 0x365a0a6c14d0fa2 0x234a0e9c5990bf2)))))) (q (q (q (q (q (w 0x162a0f8c94b1abe 0x230210dc58f017a 0x2824234422b9a76 0x1dc433e42898192) (w 0x1d5214dc6a30d52 0x225441f42cd8e22 0x1c441d042ed880a 0x27bc17488ba85fb)) (q (w 0x230a174c8d10c06 0x20fc54f84d11776 0x63c5e1816f083a 0x34d401081cf0152) (w 0x12fc07888bf00ca 0x135c59088d28043 0xd64550883e86b3 0x9446c78021035e))) (q (q (w 0x2c5c2d488c88043 0x3643e2801b06b3 0x5c02a88bf020a 0x6dc4658125060a) (w 0x233400088c3036a 0x6e46084bf0912 0x36406a801d06b1 0x18c0c188bf020a)) (q (w 0x27cc0e88d8d00a2 0x1f4430387970036 0x34ec1ee84bf1182 0x12242b6856b1afa) (w 0x230c22486bd08a6 0x233445e800118c2 0xd5c463811b049a 0x38c417b86a88037)))) (q (q (q (w 0x36458b8e4903fe 0x18c45f826508b2 0x34ec20284bf1182 0x231c09e856d0ad6) (w 0x75c0b2885f06ae 0x1562ea824d1b1a 0x356031835f1519 0x11fa17bc06912a9)) (q (w 0x1bec197845901b2 0x12fc26788c306b3 0x22fc07888c516fa 0xac46985d505ee) (w 0x2f8402a88c285ef 0x1c5c0f288d50a42 0x217c09e8e49166a 0x17540b988c702ca))) (q (q (w 0xbcc5348a4480ab 0xbdc03181d713e6 0x217c0b988c700aa 0xac46985d502ca) (w 0x1540d78aa080ab 0x6c51888d080ab 0x146c46986e312fa 0x76a179c8c51296)) (q (w 0x86a0edc50f0a42 0x399217bc53f0ee6 0x297c41f43cd81be 0x217a1f8c4bf09fa) (w 0xfc424783ff993e 0x102e25f850f103a 0x14f4213c4ef095d 0x102e259840b118e))))) (q (q (q (w 0x12bc229c3371591 0x102c23c85370a7a 0x80419b80f48953 0x2f044dd40f588f2) (w 0x15ac4c38bbf0986 0x123c42f8149058a 0x7144d2821301ea 0x232438e84a9118e)) (q (w 0x1b8437b86fb11a6 0x22f4287840b08f6 0x1d2c40e8455119a 0x2ebc0a640f58e06) (w 0x23044dd8c690c5a 0x2efc2b583310986 0x261c56482c7058a 0x234c464871d038a))) (q (q (w 0x1b8437b86fb0626 0x233445e847b08f2 0x1c0c13384550906 0x53640e81490a42) (w 0x20fc647841305d1 0x12fc40e88d309fe 0x227456c832f1182 0x231c25f881d050e)) (q (w 0x3e41988e7c85d3 0x5a4729440b9182 0x148442f808f005a 0x39ac41f81530ad6) (w 0x200c56c88d309fe 0x102c1b98bc5067e 0x99c25f80bd05d2 0xb6189881d118e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,1153045212618367133),(2,959366238378991749),(3,16980287575),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,1477470137584289396618747758831836927840200846568109318161),(16,40047354606126769435363898720883810356),(21,139101711269940),(22,37222866829355136053790673143174520884),(25,990910679572848773),(29,807168341448901064183173947460),(33,9076843046387410083975),(36,1035941177416278159),(41,14647043593583743614985),(42,33400768344859013278274305859181027345),(46,127006345175209),(48,1148557009375387855),(63,1148557007630491841),(64,130302598054029),(65,1376296),(66,2150168173686488538573141885296657),(67,1040433780048076967),(72,572010484358963225),(73,3837377671030823395333),(75,574473699764948415592690016308),(78,12885426229),(80,572010485164269593),(85,7859128208856238309400),(86,4686022498755535159343),(88,9445872500154771898583),(89,896314743211597958),(91,16979255381),(96,1085487370991116421),(98,1144013269787967540),(102,810735353900073012),(105,8892235973167319941255),(106,69218862422775455957721223),(115,9445872482554397073432),(116,116560313417877),(117,1144037465621446814),(119,76775645059170552631640265),(122,552186547448598109962160300084),(126,626466576952128180762808254664),(127,5192893616968946841751801333088320),(131,139103321989289),(132,68727664943205),(135,5192893616968946733665959965696136),(136,9224371956933029240979),(139,1843241),(140,544759509646406076895413289100),(142,139103724535895),(143,9076811512392852299977),(144,14362001461),(145,6641530481409327251508),(146,56631157776391),(147,131956831232024),(150,16912449601),(151,906210496653208166023113195598),(152,14227767349),(155,53199193144132843315757192),(160,77380661294731738014687439),(162,436899746758778897),(166,36558151416938174099768733079951540255),(167,9003096602489420021933),(168,8264843959344669401113),(170,702640713216827416),(171,4320650951881496143985566611775540),(176,9003096601389706879145),(179,1000293939749555010061099081772),(181,633893310382813301946463805585),(184,1044958820420599941),(189,968391031363379333),(190,122603466055762),(191,563003286044024861),(192,131956832010345),(196,10773132750418941878276),(197,132506789355721),(204,1035953271506542656),(206,8707908163811694452869),(212,68726725189661),(213,633902377916765230322947842246),(214,869283245211238424),(216,8892375574860163776647),(220,1085494515601842311),(224,9076834016644946051240),(226,69827377741886),(227,9408852893623049855136),(229,1044958823038181577),(233,1040457422433755271),(237,54406237112089987783229471),(238,1085493417432424617),(239,1769972931565568044),(242,9408947495606926762177),(244,563017029469773901),(245,2271892347914856037619194541916176),(246,12483674284),(248,64684172614138495804612625),(255,71637415128336662732808358),(256,1144037465621373086),(261,572024230804594735),(262,4353900032388327940143),(267,105015844151468),(268,42540184500304882955576795958911484080),(269,77379554490087313092378676),(272,262462633281657466569179332624),(274,131957436235919),(277,60452932245498838565249041),(278,9408979025751449460929),(279,1135026966690889852),(280,64877494984723),(281,563012082741321796),(287,72845455265533977341075596),(291,106115355779217),(298,74357719596936201284042924),(300,761200153629335576),(301,135255165485222),(302,98966516178965),(307,968391029953470516),(317,11274723353),(324,19275956102105927014381308689546125318),(326,67958890910146362530300894817481302024),(333,4888645092304779248445423617441966),(343,1842008532686258180),(344,864796143896592540),(345,138551351476380),(346,9408969986663605567636),(347,138550546129052),(348,572025877991792671),(352,2109625644049759155253442961940489),(353,132506789159092),(358,9408924967162288283820),(359,140200686117036),(363,4353927054535982620742),(364,16980074677),(366,12819202207),(368,140200551743647),(369,4612194980717128228937),(374,63173015605361177673498656),(375,4612194981816908292169),(376,4686022498755535036447),(377,2386442464141097661766347838829559699384508433),(378,9482734445509794406566),(379,631417430082859082966994518068),(381,140204712976577),(382,1148557009375387841),(384,80273342496835),(386,262474421489161483201370275844),(388,222108194734179),(389,108311694327940),(390,109411205955716),(391,116008275722372),(392,124804368744580),(398,9408852905719624179910),(399,9408924967160811610269),(401,69824827506719),(402,70126110063690805383889065),(403,11953940565911451246596),(414,954875284611965060),(416,586853704731496090487578239174),(418,8449514115399096279176),(421,9408965510005369061569),(425,1080933736537448515),(426,9372026980363983503529),(427,132506252222621),(428,8449599694788474675347),(437,963883583378350214),(438,5172623584951930333818784113606856),(439,1035945575462789254),(440,1035945575865442438),(448,12886376512),(449,66498779337646440900370566),(451,8707894637619850805385),(452,8892407130847169839230),(455,7932910652957837762585),(463,1157565304919687264),(464,1148557009711145153),(465,15053020595190753755202),(467,112709740839044),(469,1843368),(470,113809252466820),(472,563003286043729945),(473,120406322233476),(474,8449599696438547423365),(475,5111761501465224958596606862622853),(478,468425493705203782),(481,13429734148748914237484),(482,5192925804921273141655915116216513),(486,7859123709654858776628),(499,38387453479846891496267846),(501,968384434159108228),(502,572019280922140745),(504,547233880228008331995431469081),(506,131400163369054),(507,1035950524204638342),(510,574474002033400409435856822470),(511,54407491490686452155973657),(512,9445863504498644082848),(513,633902376145346312360340152390),(516,9076883578784056991945),(525,6815166954715201037145109479039009),(526,12953575596),(531,68010231796105301280063540),(532,76775017604102487041433652),(537,160632054641749060741287430213405925392428),(544,9445746393866841956512),(545,8855446084306689687696),(546,1080987069898621072),(547,1376321),(553,118211795853509),(560,981902380739747986),(567,414377900465750036),(568,50583239688212),(572,990910679573102740),(576,9261364524272049627284),(578,80273342496881),(580,6308945990),(597,76775681952659249403863214),(598,9408852905719020175553),(599,981897982156111924),(600,4612109407376003186714),(608,436899197338517535),(610,572010485097168925),(618,436891499951816733),(624,1085491218207809695),(643,262473514794756239832910438421),(645,896324638145159302),(646,436900845800595473),(661,557138912068617926376648736870),(664,2150173131189928875084353894891550),(665,138550545711129),(683,1008928926440464542),(684,572019281996062790),(686,8412688192242479177875),(696,572024230469492830),(700,4081207893252417013112401724319334124317425734),(702,139649050722388),(706,77380144848956865694474416),(715,572019281996062758),(717,15436906723),(722,1031441424804364421),(727,9445881521098324664513),(728,1044962122512515238),(731,1062977070777794724),(734,1071984270166614182),(744,9408924972660920205478),(745,4990044759108075236517432364171344),(747,572025879535558743),(751,4169428079254102941764),(774,609139043659274608960014450886),(775,157909795706376601273423300838951926317102),(777,628947897750361596845895303334),(778,1008892084881104917),(779,5922750837791199965689772211765252),(780,4538430527368699109414),(781,572024229798355023),(782,4685981958661636603942),(786,623995533130310267332199784581),(792,35667149065317488052002886),(793,307042983687519092713074475045),(799,42540184515161370876649045244567633988),(803,1135039063399366828),(804,876630),(805,1135039063399170220),(806,1135037413527748780),(814,314470321470415540720478142508),(815,13503521126143398363182),(816,13503584177088541343790),(826,9076811516241478590662),(828,1080995317645164718),(830,1144045712428351662),(834,53836269410296945255788731606604759089),(836,14905541226988472623148),(842,1157557610485874752),(853,4612172462718655832137),(854,54432000286740),(855,604181237950323944081884602404),(857,572019281391935567),(858,1107976776321843251),(861,1071983720276877513),(869,1130525566757953671),(872,1153061708514443436),(912,37783470270965980770877486),(917,633902377990588238712735776942),(920,74357940935341590908985522),(921,1144052860663316666),(923,15033172021),(927,8389492828),(930,8043730788922128744582),(931,1148545463831855273),(937,69826371108926),(938,9408947495606255362220),(945,1153061708313116862),(946,262470492295739760873408970758),(962,30225949719762040749342724),(964,12080971828),(965,1787965337157812228),(966,633901471333153050184327233708),(967,1823994134176776196),(968,1103503968993730758),(969,9224471042172615540923),(970,135252883710121),(972,131956832239721),(973,1008912431550562332),(974,3252517),(975,3350821),(976,3252519),(977,1139528366354497600),(978,80273342496821),(979,1315892347107337570578722998814350221695582214),(980,74355505694857300365991967),(981,14352044320389790793794),(982,4169401060405856100425),(983,1819512527466643500),(984,1842030525603495980),(985,116561118134297),(986,14499618272979467206722),(987,8389353557),(989,35667481111223211886567503),(990,4353900032388126728239),(991,14315123807345938309124),(992,3252549),(993,3318085),(995,1071984270167023791),(997,3252551),(998,14942340130748496445506),(999,3318097),(1000,14610298737421724516418),(1001,5829608027039447130136),(1002,756685010740740136),(1003,1026900988382969956),(1004,9335043411426850447508),(1005,900800198816596040),(1006,1035937877538447412),(1008,954843394345042004),(1009,864771401797632064),(1010,2271892346101135253292025345753104),(1011,1085491218207908000),(1014,1134987379439861884),(1017,1143994578694602878),(1018,1080944183911415920),(1019,963850593599782998),(1023,562997787881611289),(1024,9076798002144061571207),(1027,968354193227153521),(1030,105565196288025),(1031,572022031244599355),(1036,1004364845820747808),(1037,9372026980363983642793),(1041,80273342496792),(1049,140204712902849),(1058,14228652116),(1065,4706088545150464936051577227116678),(1069,436900846605951005),(1070,16980385985),(1074,711649014467035166),(1077,126457259827224),(1082,123616465476733269268643844),(1087,1085478022457639057),(1088,9408924972111030313161),(1089,1031442526463664276),(1090,1035908187637710950),(1091,9408979020804318355649),(1092,74357830281905344559308966),(1093,4021858626415561875526),(1094,8560104498502420471974),(1095,98966516703364),(1096,604184865318429938479321612437),(1097,8523422693281852891271),(1099,4612208489316315996180),(1100,1040422781911285847),(1103,633902378470275652120437309614),(1104,4612140928723895689241),(1105,1008886589873487968),(1106,1031423832416821381),(1107,4280153591239049781284),(1110,5132046386948807711423298992128176),(1111,4169432575156343218193),(1112,9335034403677772824780),(1113,563005485268770889),(1116,139649252048921),(1119,810728206269186100),(1127,8892235963271715520648),(1132,140204712665248),(1140,4686036009552672604239),(1145,309519165997544756919897989124),(1146,77379554490089514330595529),(1147,125357748199465),(1149,8892362091552025682056),(1151,1044962122311188646),(1152,1044962122311188649),(1153,1148557008704381135),(1155,563007134804648013),(1156,72846082639502610793832584),(1158,8486403092793753395252),(1165,1010196855158174857030877593632),(1174,9335137994714465509540),(1181,14362001473),(1182,8855342471824217809008),(1189,139102583685172),(1198,313080715180081920597080500675855549800514),(1199,14362869846),(1204,68727262249019),(1205,126459138875416),(1206,69218382681307851570864180),(1208,77380661420849020725223623),(1212,4685981958111478079561),(1213,572025880072405054),(1214,563003285842878496),(1215,74357239914028594649227399),(1216,1044931882318635172),(1217,77077323026176458423279776),(1218,56631157776457),(1220,1080990367291875392),(1222,8855473082259450224692),(1223,1144036915261579422),(1224,9445881522748330311893),(1225,522468140149022740),(1226,69827377922140),(1227,7969952822025367494789),(1228,9445818460256972906672),(1229,35667149065323535231688772),(1230,508967237945262128),(1231,8597047484457519939624),(1232,1040457422434017449),(1233,68311392817365298662866984),(1234,572025880072536158),(1235,1013428127954018461),(1237,73752777004220180550230217),(1238,1139534415213011077),(1239,1035953273654026336),(1240,69827377872958),(1241,139102582915136),(1242,106115355779241),(1243,8117540287063462060180),(1245,262470492037476332793191841836),(1246,1148550412171165868),(1247,572025877991768095),(1248,5755821051844456275999),(1249,8560262140434176327816),(1250,1148550411634155656),(1251,7969952819276588228755),(1252,131956697014296),(1253,1071984270166769830),(1254,1071984270166769833),(1255,17114325164),(1256,9003002016999425859732),(1257,1134960438653132824),(1258,4280113056093489889316),(1261,4685981954811332124697),(1262,70125077028004430244610185),(1263,1144045712428294318),(1264,140200686010534),(1266,4990042282019735149658621567631559),(1267,1153061707843117231),(1268,9445818439365110866080),(1269,77380144848956864553394345),(1270,8560329687829369372808),(1271,1474625),(1272,69824827367455),(1273,8892235973167320187016),(1274,563017031416029213),(1275,12080128052),(1276,74357940935342691024781490),(1277,7969952819276588228756),(1278,121504424476788),(1279,9408947493956988068030),(1280,8560320698775009566884),(1281,86867928686625),(1282,2271904730338006202848682145497134),(1283,9445881522749001547998),(1284,32039670540121858879045636),(1285,623995533130310267332200071364),(1286,71939609532123985485209745),(1287,16980025518),(1288,11990861078954968186946),(1289,37783212016548400826458148),(1290,572010484829143110),(1291,13355376725),(1292,9865248792),(1293,69827377856604),(1294,76473634987712128990462130),(1295,981897982156275784),(1296,8412616123095850721344),(1297,508960090381426720),(1298,348489191385925354324619846342153684394153),(1299,9445818464106941382829),(1300,77078319244940828349309135),(1301,140204578291884),(1302,563017031416160301),(1303,14228553845),(1305,140200686035079),(1306,1148538315798208669),(1308,74357940935341591244529842),(1309,8412616116498780954676),(1310,4612235521359776161861),(1311,76472860093849494552281234),(1312,12886278208),(1313,62871263824369476659413128),(1314,1080990366486569012),(1315,4612194982366664106057),(1316,572013783363952671),(1317,12148129949),(1318,864790645934915612),(1319,68727262117971),(1320,68725651447876),(1321,9408947493954839863391),(1323,77380144799411771564171424),(1325,864776896871931929),(1326,436900846605959197),(1328,37783433390990833404936269),(1329,122602056810528),(1331,8560320698775009263749),(1332,8560329687830778683528),(1333,1080989267780247616),(1334,563017031214735452),(1335,1148555359906676895),(1336,1376281),(1337,522469789684899860),(1339,9224480056518695886995),(1340,1040437078246555688),(1342,7969952817076222886035),(1343,12953493678),(1344,623995531359238162279860240532),(1345,68727060865116),(1346,9445818464106941358256),(1347,4353927054535982473286),(1348,495453140528324678),(1349,563012082607030355),(1350,69218862422772157221511304),(1351,9298185943824139460677),(1352,9408884439714182652111),(1353,77077544414117043620905126),(1354,42540468498610616544782824195403022480),(1355,8523409190731657134287),(1356,1031445275377049801),(1357,9076811514592278274246),(1358,1148555359034204353),(1359,16443228326),(1360,12953436317),(1361,9408965512753745240223),(1362,70125077028004430244610182),(1363,563017031415930909),(1364,572025879938113565),(1365,69827377668125),(1366,1144046262788087982),(1367,172884213733436579276844224388776767881247),(1368,1148550409084117152),(1369,563003286043746333),(1370,1148550409084018848),(1371,70126220951341722898866310),(1372,1153027618217631889),(1373,1031444175731146949),(1374,77379554463064067738771616),(1375,5829873742162616893465),(1376,77380144799408473029337248),(1377,8523251537251001966679),(1378,9372081014208897974367),(1379,972894630654935133),(1380,14430019716),(1381,1148541612990996637),(1382,132504104681649),(1384,127005539819679),(1385,88308406002982763132865663129140931158206651082227744),(1386,463926292795432998),(1387,8818075149170713051206),(1388,8523849820),(1389,75566940623003906559590578),(1390,9335083936124767641736),(1391,4685981958661636546633),(1392,56630687973449),(1393,77380144830940816575373488),(1394,572013784035156041),(1395,562996688168656916),(1396,1080932637361348632),(1397,122604070346814),(1398,572025879736934494),(1399,69824827531295),(1400,124806717800596),(1401,77380144857962415681773744),(1402,1153054008711487648),(1403,1153061708783009985),(1404,131956697014313),(1405,572013783632502857),(1406,72543814219048257260617760),(1407,1031423832416747653),(1408,135255970693295),(1409,140754603188405),(1410,127006345150639),(1411,896281203341713490),(1412,1098977826827509908),(1413,9076897086833086128306),(1415,56631627399206),(1416,69825901289551),(1417,1148550411634352305),(1418,7859218307238809895077),(1419,8449599694789079015572),(1420,72846304040972138493051015),(1423,9335065929974743187604),(1424,16980123822),(1425,35062833733975160203681865),(1426,562996688168853533),(1427,1139510222869659781),(1428,9445881518900173586611),(1429,4645228938148338070026940874915892),(1431,1474601),(1432,1153060605781156000),(1434,1080989266974941236),(1435,118209580007454),(1436,9445872513899338244253),(1437,1026930676807311390),(1438,972894631259168916),(1439,4706086069875033720009534223843460),(1440,77380144799411771899838671),(1441,9408924968811891458255),(1442,15302295669),(1443,348491185633614272747359012979740235178194),(1444,1026930678283706420),(1445,1148545463832322223),(1446,9003002018649834406021),(1447,332152148205239737023341769194789487059014),(1448,4169401060404647960601),(1449,14315051745353585434628),(1450,37783101295547713162223652),(1451,3726656680789190877209),(1452,1148557007630377119),(1453,8560320691626036068485),(1454,123314603042287727034376258),(1456,9408812373322977894601),(1457,596757225082641086838088171656),(1458,522470889196527684),(1459,1139528917520589001),(1461,9445881522747390746814),(1462,810734800049782805),(1463,8117540287063797440645),(1464,981897982156210240),(1465,74357129233564148096352388),(1467,4361203391989789400602839052197981),(1468,135252682260627),(1469,572022030170808351),(1470,436899747228540953),(1471,118210385412126),(1472,972894630655205523),(1473,563012082607079492),(1474,563003285440167968),(1475,69827377897573),(1476,69826371084375),(1477,68727262240860),(1478,563012082607071317),(1479,68727262117947),(1480,563003285440184340),(1481,1040453574143418569),(1483,1134994527070748796),(1484,963875880353570880),(1485,1040455223679312073),(1486,1148550411030372533),(1487,138552894587004),(1488,563007134804615245),(1489,68725181653069),(1490,8228216236355917185054),(1492,123155973701728),(1493,11953868506667541897220),(1494,77380661380308928101482672),(1495,4280131071041889673284),(1496,139645896450142),(1497,1157494381789184064),(1498,6494033129601170997381),(1499,77380661380308926490812592),(1500,8560081978854747472005),(1501,9003002018100078477460),(1503,4686022498754461556768),(1504,563017031416061997),(1505,108312969494662),(1506,3837359656632179695633),(1507,563007134804353069),(1508,74357239927539943622721671),(1509,12885426217),(1510,631425591586592153365460287678),(1511,60480052568102),(1512,572025878662856735),(1513,76170185763930494244798588),(1514,117658348593286),(1515,5172633493307947764658478781366352),(1516,5111771402567281864138860839272596),(1517,981902929958609095),(1518,56630687899667),(1519,277332120402588641210264829996),(1520,563003286044188704),(1521,124809201172684),(1522,77078097884011393944461478),(1523,1085495069049110703),(1524,981902380337037398),(1525,9408947493957323702462),(1526,65289853509026811628535944),(1527,1148557009375445173),(1528,522468140417458244),(1529,139103254085719),(1530,563017030409265229),(1531,604183655912936430039030988932),(1532,572025878662783005),(1533,42540468501084985170998721322782457908),(1534,572010485164277791),(1535,563003286043754525),(1536,122408425186410819356295234),(1537,4612194982366664065072),(1539,68174016315433),(1540,1130537659036631188),(1541,959366236432547868),(1542,869294244488265756),(1543,9408843898519966613556),(1544,8275502924778873331428477901209631),(1545,35062833733974060490694733),(1546,959376134184804486),(1547,135252682432678),(1548,70125667467949770584162437),(1549,563013732344275035),(1550,8560262142083443769477),(1551,574473094970082798742581878982),(1552,68727060791341),(1553,633902378359595187678180262094),(1555,7969930299079227113607),(1557,9445881522748665798861),(1558,53198639737299335484866695),(1559,562996688168656921),(1560,4612154448320548937801),(1562,2990405),(1563,2150170653798176453410861072367660),(1564,7084310912915574169664),(1565,802216581217963559589350285382),(1566,563005484933226569),(1567,7932910669453532586036),(1568,1148538315999994054),(1570,454914145603756037),(1571,5172623582532897679568863211782182),(1572,1076486768202145926),(1573,604182749218571719067553030340),(1574,14966915271),(1576,4612194978516493926429),(1577,609136020865056176127402901638),(1578,1035942826683719814),(1579,9445872513900143747292),(1580,139104395731104),(1581,3837377677628094857224),(1582,70125999545371894375547016),(1584,6308946002),(1585,131956697530473),(1586,4612122915425703157785),(1587,68725651447828),(1588,508960090515644448),(1589,508960090381033489),(1590,4353940564784773193801),(1591,1004356048922083357),(1592,122606351818844),(1593,309519165997544756919495245870),(1594,9408924972110761935017),(1595,8449622216635707965641),(1597,73752887527039391577047172),(1599,8117553797861740028052),(1600,92368775725188),(1601,4685981954811332124701),(1603,436896997979717663),(1604,454914145604223049),(1605,572025878461734974),(1606,604181237950603200797040853126),(1608,77380144848953015792959657),(1609,572019281592836113),(1610,77078060986019097074999465),(1611,436899747228540957),(1612,77380144799411771899830473),(1613,77380661402830222222934182),(1614,4058752127208774099017),(1616,436900846605934617),(1617,8117540287063193264261),(1618,563000536660680729),(1619,328780366661976081),(1620,1013431426018943123),(1621,1148544911525953705),(1622,10810269458237556883522),(1623,8560262142083443753095),(1624,1040457421158785193),(1625,1085493418036633764),(1626,1153061707239014572),(1627,9445881521099398504670),(1628,8781695141208057897161),(1629,9445881514501254799550),(1630,9445881516150522241214),(1631,4899495977),(1632,70126147096801536703266948),(1633,8449581680390569533588),(1634,9445881516149314166943),(1635,8389607516),(1636,9335137996365679403184),(1637,9002984002601856114836),(1639,9335137996365948010660),(1640,72846340893922941463986312),(1641,9445881516150320914622),(1642,572025879736934462),(1644,8449622216635707891860),(1645,9003002018649833898131),(1646,77380144857966262831538351),(1647,1148550411030372524),(1648,8449581680389965119635),(1649,631425893486010170043717460149),(1650,77379554476576516559511712),(1651,1153061706366836926),(1652,8892375584755768672420),(1653,138554573168844),(1654,963886880570277940),(1656,8389361747),(1657,77380144857966263972503728),(1658,4990042282019735149658621567631494),(1659,4612208489316181753924),(1660,76473450452711899523522708),(1661,130300651741276),(1662,72846340934460285912645768),(1663,8560329686729857687688),(1664,1148557009375502556),(1665,13503584177088541343783),(1667,572019281996005463),(1669,125906229428372),(1670,125906229469332),(1671,69827377872990),(1672,8523301078498788278405),(1673,981901280825409620),(1674,1144046262788145329),(1675,127006345150630),(1676,5839167558),(1677,591805464962424588981524570308),(1678,8255103046),(1679,495452590638293065),(1680,1026943871617933408),(1681,68725181227028),(1682,9003096602489420095684),(1683,127008962560169),(1684,8449626716386238996613),(1685,68725986992196),(1686,119860593524760),(1687,1013429776953188487),(1689,77380587633871626241040558),(1690,792726454291046533),(1691,9408965511654300860597),(1694,8560320698774204096645),(1695,1107991623152033961),(1696,77380144799410671918325920),(1697,73752334255331463746543741),(1699,117661570236615),(1701,68727664771125),(1702,70126147164368727669645445),(1703,77380144799411771899814089),(1704,77077913376036608720371869),(1705,1324083581899038729),(1706,8892344070555641061533),(1708,117110136447109),(1709,4686035998004109107229),(1710,436899746758762513),(1711,563003284634443793),(1712,64877293658143),(1713,9371909846632638414880),(1714,981897982155816976),(1715,563003286044188752),(1717,508963937866604583),(1719,77380144830928721678827695),(1720,1148555359906676908),(1722,69826371051551),(1723,563017031214342189),(1724,2576128491667288936085707345477676),(1725,1022438075987951764),(1726,53332622811168),(1727,8892402627796626940069),(1728,4169459613798484222000),(1729,1008926177124515936),(1731,70125372315538792245166215),(1732,138551351017497),(1733,7416352306241809203224),(1734,1044931881915957381),(1735,1474728),(1736,17047535735),(1737,38387896309805347112812623),(1738,8523413693780588830886),(1740,119687567288493311217205314),(1741,631418941572174998429800865926),(1743,66498890031625530464845957),(1744,72846304040972138493558980),(1745,792726454156722311),(1746,130857387729065),(1747,1044962118283944007),(1748,527425932573040667241065750621),(1749,1076477972109123721),(1750,1153061709118423233),(1751,4612235521361185570893),(1752,77077839584549018143350918),(1753,140200551817373),(1754,1112516666678870180),(1755,70126220681077910997311575),(1757,71335183677927803335647252),(1758,4169401061504159588383),(1759,14832083066),(1760,13355860100),(1761,68174016315416),(1762,9076843046387410583687),(1763,40545916528978668920253289720189853794),(1764,138549136490620),(1765,4612208498112274735177),(1766,628947897750361596845895565510),(1767,563013732344225877),(1768,1040457419346706568),(1769,572025879736918108),(1770,8523849836),(1772,21104030009139818081447655068085469228),(1773,139101173350424),(1774,3837283095438648614929),(1775,572010485164728400),(1776,1040457422366900393),(1777,1148550411634647238),(1778,119688268305299409180672066),(1779,132506789388513),(1780,1376309),(1782,9335047910077265846336),(1783,436899746758778905),(1784,12885336088),(1786,106115020169383),(1787,8117540287063797563573),(1788,15033761888),(1789,77380144799408472895103136),(1793,70125261608051102956265608),(1796,563003285574426644),(1797,15033172009),(1798,1315888263718934526743289963345492793302065196),(1799,1144040760464621673),(1800,2535603292889062574132238068695086),(1801,1013429776953188485),(1802,8264902534729476866100),(1803,815233455163146264),(1804,328778717394534417),(1805,563005484463366173),(1806,77380144857960215047700649),(1807,9408924972109151125673),(1808,85768417058849),(1809,77380144830927622167199917),(1810,69825498636373),(1811,8302030248547540246552),(1813,702630267588354072),(1814,563003285104599072),(1815,6641530496802624282676),(1816,127006345150633),(1817,73752555643291296035217556),(1818,571996308160240326075376631860),(1819,995412629462950021),(1820,140204712665279),(1822,1040457422299799716),(1823,1153060605781074065),(1824,990910679572979859),(1825,42540407629093444163093665006644199593),(1826,77077913376038260135559344),(1827,1144040764491153513),(1828,1035953270701236276),(1829,508960090515800143),(1830,8560329674633686073476),(1831,69219305194177219739943068),(1832,8560158547195238596744),(1833,12886376473),(1834,139648648118398),(1837,8560329707623531487365),(1838,77380144817418472820965545),(1839,1135030266232430748),(1840,62870046294216368882516103),(1841,810733704834072711),(1846,1076480171736342663),(1847,1153061709319626945),(1849,4949472509238775234879744009011332),(1851,16107044917),(1852,7268539641978946379877),(1853,8892344073304956895284),(1855,14161526950),(1856,17046683701),(1857,118209580662836),(1859,77380661420846272550281435),(1860,9335061429123894853728),(1861,15905841277),(1862,80273342496833),(1864,1182081069604079713180101155827970467391127618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c016814d166d 0x12fc0508b36805b 0x2074463802d08f2 0x23e56c88d2805b) (w 0xb425f8455163e 0x12f405a83b2817b 0x2d622a8bdb0662 0x200c2c481751ca5)) (q (w 0xdec1bc8059080a 0x20041a180b51182 0x1b0436187910626 0xb405e847b08f2) (w 0x3d4133881d08aa 0xb42298478805b 0x231c61f83f0817b 0xb405e80f589de))) (q (q (w 0x3d440e402d903a 0x3d60ba8a42817b 0x23420a6c0f90799 0x187c39d42e9970e) (w 0x223c014803107b2 0x28fc469871d017a 0xe945958b45029a 0xb405783a908aa)) (q (w 0xcfc21882e8867f 0x23240a68a3f11a6 0xea41d284551656 0x2b6219fc02d015e) (w 0x1bdc46983f189ae 0xf3445f883f169a 0x2bc19f88c701f2 0x2f60168455017a)))) (q (q (q (w 0xc423b84bf0141 0x115407b888f10be 0x234c37b811b005a 0x20fa19fc81d07e2) (w 0x536016833f029a 0x12f2007c00f1cc5 0x12ba19fc4770a16 0x200a205c5370a7a)) (q (w 0xfbc46080f5194e 0x125c08f80290046 0x394c38c80f116e6 0x207422a813f1b1e) (w 0x2cdc08d800f0176 0x231c205802d095e 0x223a07ac0bd029a 0x156446844539b3e))) (q (q (w 0x1dec729448f9196 0x114c1a1848f0953 0x102c016881d0b0e 0x393c46484e3017a) (w 0x231c07a8b9b0236 0x10dc1744453829a 0x232401588d308a6 0x231c08d80f51c9e)) (q (w 0x386440142e9829a 0x12a42c3443d887a 0x234c5c388d1087a 0x232417488c101fa) (w 0x46c07a84e31c9e 0xb405d881d08aa 0x2f40a688c70816 0xf3438c880081eb))))) (q (q (q (q (w 0x231c20580f5107e 0x115401680bd029a 0x104c01088d0805b 0x394c04880a1080a) (w 0x207424d88c101f2 0x217c0168499118e 0x8428688028043 0x126c460885f0a42)) (q (w 0x20740168499118e 0x1d445f402181ee 0x1ec11f8aa0805b 0x126417b409182d2) (w 0x231a05ec02111aa 0x207409e80bd071e 0xb3c40c8b6a817b 0x23041d082a511a2))) (q (q (w 0x135c469802b0eda 0x2f401088d50e22 0x377446040f5907e 0x200c2028343103a) (w 0x5363968c2281fb 0x10ac71a8437095e 0x161c1f7817501fa 0x14fc3b986750436)) (q (w 0x8446a87110932 0xca405a40fd84ce 0xf3423d84790d86 0x115424d80f9092e) (w 0x2d601088d50e22 0x104c31082d517ad 0x2eea11fc77111a2 0x2322174c6fb0676)))) (q (q (q (w 0x3c445f82e9047e 0x234c13387111b5a 0x231c01088d5054e 0xf3405a88c101fa) (w 0x42608488c8847f 0xbde1e688bf05d2 0xbdc468877119a5 0x1c6c15388d305aa)) (q (w 0x8446a872d095e 0x8fe07c80f1047e 0x191c0b7844507b1 0xba4151811919be) (w 0x3c445f807d066e 0xea407c83cd01ee 0x235415380b5047e 0x46203ec0fd0042))) (q (q (w 0xfc1e680710016 0x94455a80a50152 0x1014401816f00f6 0x31a4468856d0a1a) (w 0x303c2a48373103a 0x3f4463850f0aa6 0x1c601088d5017a 0x126c19483cd08f1)) (q (w 0x303c03888c101f2 0x3f446380f500fa 0x1c625f802111aa 0x281a03ec7691855) (w 0x1c9c3b08d330446 0x3d637b8769016b 0x109a111c9bd1ae1 0x94607e823f89c6)))))) (q (q (q (q (q (w 0xc40ec86930b6d 0x64c68686030046 0x8c02087e08547 0x1b5c13b42f7815e) (w 0x18c21c7c7130ece 0x7e410b43d987ba 0xa2e0e782178516 0xf7636286c117c9)) (q (w 0x168c1e18c35064d 0x25720fac01f03ea 0x1bac60d43278b7e 0x1c5c1b28dc48787) (w 0x102e22f89f887df 0x66e0cd82030b69 0x17dc213c6fd0b32 0x7b422f8730887b))) (q (q (w 0x192c2048be7045e 0x2e436f44458e2e 0xa3c12f871708a7 0x1ccc229445f83da) (w 0xea422f81e71696 0x1bf412f8717088a 0x16641f78d3d0fda 0x2c2a21ec43d0bee)) (q (w 0x97c2cc87170172 0x66c0f644458dfa 0x111437e8599037a 0x66e37e819a88a7) (w 0x17340cd8b0103d9 0x166438b844508a6 0x224457f444584be 0x114e37e819f1a7a)))) (q (q (q (w 0x173c6e681bf0759 0x166438b84531b82 0x2c2a22fc44504be 0x18ec1d781ed08c2) (w 0x67c69e85b506d6 0x23fa247c6fd0012 0x1664254c1bf009a 0x18dc18585b28973)) (q (w 0x1664229845f0972 0x117e22286fd04be 0x1fdc3f98aef10c9 0x37042e781bf0fc2) (w 0x97c22984450e2e 0x175c45144cd8b32 0x6fc3fb87f309db 0x1c5c2298dc10b9e))) (q (q (w 0x13e6222825f0b32 0x140612f8ad1141d 0x13e42808453172d 0x111412f8599099a) (w 0x192c14c81ec899b 0x16e42da83390336 0x6fc186819f091e 0x1c5c2e685cb0f8e)) (q (w 0x111437e825f0b32 0x117c3388a0e8337 0xfbc19e445f8336 0x282c2da819f1786) (w 0x1b7c23083a90c96 0x97c2cc87171456 0x198c22f84450dfa 0x5ac432433d8336))))) (q (q (q (q (w 0x1b425f850f0a5a 0x1f6c1cb8a1b0e9a 0x1a4426680010be6 0x16cc38e861f0d1e) (w 0x1fcc3f68dcd0e16 0x1f843fb87d50616 0x12e4726830d075a 0x111437e85990e2e)) (q (w 0xcf422f819b0c9e 0x12d42c3416b884e 0x1a4436f800d0976 0x192c14786650d1e) (w 0x16d419c84cd0946 0x5ac0cf8d3d0b72 0x166438b81ed067a 0x66c32786fd04be))) (q (q (w 0xdaa0b5c42708be 0x23fc026830d1a7a 0x16640b581bd0ce6 0x351a0b5c19b088a) (w 0x299c185419b8cca 0x349c640433d8b72 0x173c0df833d033e 0x166437e84450336)) (q (w 0xcf20cdc71702d6 0x172c0df830d033e 0x111437e85990b9a 0x1fd20dfc71702d6) (w 0xcf40cf836b890a 0x11142cc84a90dfa 0x127c276445f82d6 0x18dc348843d0726)))) (q (q (q (w 0x15f418687f70b66 0xfbc69e832f1c7a 0x193c22f819b0cc6 0x16640b58463037e) (w 0x32020b5c4450dfa 0x111419e8195033e 0x37120cdc6fd0b32 0x192a0dfc71706d2)) (q (w 0x16d400682990cca 0x16641858bc30672 0xeac45142998dfa 0x18dc3f68a1b099e) (w 0x1f841d387f50712 0x16cc0cf861f100e 0x7b451c82990b72 0x349c2e581bd084e))) (q (q (w 0x1bf412f87170b9e 0x5ac0df819b088a 0x1d0c325419b8b32 0x7b436f81bd1112) (w 0xce40068a3908b6 0xc340cf85b90b6a 0x1bf412f8717084e 0xd9c2cc81bf088a)) (q (w 0x20d20b5c16b0336 0x67e45a819b850e 0xa660b585f90bea 0x29fa19cc45b1439) (w 0xa1c413433d85a2 0xe26143882886d3 0x449f44279152 0x97c19e8d16887b))))))) (q (q (q (q (q (q (w 0x5ac2fc8446888b 0x17e42228a4108bf 0x952222c16b0b92 0x111c40f42559602) (w 0x29fc14e8254888f 0x111412f87170522 0x5ac2fc8a4084ab 0x1374652416b84aa)) (q (w 0xdaa222c84104ab 0x5aa06ec0d701ba 0x273c60b416b88be 0x1bec55d85b288bf) (w 0x234c71788c288c3 0x11dc275800e891f 0x1cca23ec45708fa 0x2aa251caad03ce))) (q (q (w 0xcbc0a740ab81b6 0x10b41ce414f8df6 0x2e0c46944a98652 0x174a25ac8c911a2) (w 0x164c246834306ea 0x12e62d585a70d7a 0x1c145878d0305ad 0x133637d8ada8977)) (q (w 0x32ac3b9853f0e55 0x13b638c8d3f05aa 0x414639828d0e71 0x4ac16382c50746) (w 0x3354530852f0a4e 0x11c2095c71d15da 0xa9c46942898512 0x2fc064878b1bca)))) (q (q (q (w 0x207445e88cd04ba 0x3c407c8806817f 0x2fc2368a09002e 0x2074144846319da) (w 0x17bc72988cd0dce 0x103c1a3834d103a 0x136450440bf86ea 0x15c080846d08e2)) (q (w 0x4ac298405786fe 0x2b2c46a865115da 0x2b9c235883f098e 0x32646388bd119a) (w 0x9742338acb0189 0xc5418d8a090192 0xd1c05f805706ee 0x437388cd069a))) (q (q (w 0x207408388d30bde 0x1d9a02bc8c70756 0x2fe38d86b715ae 0xef450d83bf1115) (w 0x3266bc8488818b 0x40664582131349 0x39ba083c10d0275 0x1dc4662410d8eda)) (q (w 0x4ee2788e888257 0xf32146c5f91cb5 0x13bc47a431581c2 0xd1e0718b5a8637) (w 0x16ba1bac49f1355 0x1bbc4b443778e5a 0x103e22d8bc8879b 0x50222dc60115c5))))) (q (q (q (q (w 0x1bb46e741418a9e 0x11b638687ba88cf 0x2c8a27cc5eb18b5 0x1c4c0f245018de2) (w 0xff61b383fc83cb 0x2f7a0d5c54f0355 0x78419245038c22 0x14163008ce2864b)) (q (w 0x27021ecc70d07b1 0x1c5c306450b8a36 0x144e3858db68a1b 0x1a12160c05b0581) (w 0x366c1b7451d8d06 0x20e415c881686df 0x20dc2a18545050a 0x272229ac285016e))) (q (q (w 0x1341958371138a 0x15162ea89c3073a 0xcac4e48e1f12d5 0xf744e4454b870a) (w 0x1d1c65880af1612 0x152c1c98371036e 0x15140318069074e 0x175429c8d2d0856)) (q (w 0x27bc12f82850756 0x151615c883887bb 0x14d4000848307ba 0xf7614280b7106e) (w 0x385c52580630361 0x2dc15c88368a97 0x65465981268573 0x9143a3455182d6)))) (q (q (q (w 0x15444e4896b1c8a 0xae441c85391a5a 0x42ea83dd0aea 0x27bc29a82850756) (w 0x25ac09c805c87bb 0x205c29d8d2d0aa2 0xa141d5800107ba 0x20b209cc9ef0a6a)) (q (w 0x17bc2f5882f0532 0x4e414cc8250bc6 0x4e6142800113de 0xa66142829913dd) (w 0xf764b185d912b1 0x1dbc65a863b13d5 0x152c40a45358756 0x10dc29a88391552))) (q (q (w 0x1754686816b024e 0x27bc12f82850756 0x3cc6c58cfe8a6b 0x20e415c881701da) (w 0x27244b58c7500ba 0xa644f788370a6a 0x1b9c05b82850272 0x4e61d580010baa)) (q (w 0x209426e8cfb1921 0x1dec12685eb102a 0x44e4882d053e 0x209214cc0b7106e) (w 0x49c2f1877b15e6 0x29fc043821f105e 0x74414889b5053a 0xa641488195136a)))))) (q (q (q (q (q (w 0xeac00085d5103e 0x37d40e840878272 0x6542ea8291136a 0x8e44c042998756) (w 0x5ac4c487ff149a 0x42ea80b711da 0xeac0008299032a 0x1c5c42842b98272)) (q (w 0xa7c42787950bb2 0x14ee38b87948a6b 0x429a8aab07ba 0x26d44464535816e) (w 0x6dc02e82cb083a 0xae429a83aa8a97 0x1a47264535810e 0x218407680f319fe))) (q (q (w 0x17ac15d88db137e 0x23b40cc88e300ba 0x2dc04382b90a6a 0x4e400083ab0baa) (w 0x1b4c0ee8d70810f 0x2bfc22980310546 0x1743f189890332 0x151c17380ed01e6)) (q (w 0x343215cc25f0baa 0x9dc0cc81b517aa 0x114e389825f00ba 0x1dbc2f1863b01fd) (w 0x29e44c488e50332 0x273c0c681f903a2 0x175447782b908a6 0x1e5207fc3ab022e)))) (q (q (q (w 0xa6472382b98e26 0x120c04380ff0a96 0xeac00085d508c6 0x2b9c40a40878272) (w 0x20dc41c8acb04ba 0xeac043844b016e 0x2354565848e81ff 0x2dc23180ff04fe)) (q (w 0x205207fc0870756 0x49c1ab8299964a 0x2dc04b827f106e 0x42ea80870896) (w 0xa6441b445381fe 0xc247829984fe 0x21c22580b708c6 0x994718448f8756))) (q (q (w 0x5c440d8041061a 0x123c17a877b03ae 0x16640db87171202 0xeac00085d508a6) (w 0x1aa207fc0ff0e96 0x10dc3bd824d03fe 0xeac2ea8b49166a 0xa641ab89c882e3)) (q (w 0x3fc0db817104fe 0xeac22580b708a6 0x21c1c080870002 0x107471840878272) (w 0x11ac5c5850681ff 0xcac692413988d2 0x1dbc3968e8682e3 0x20e45db8d2c8533))))) (q (q (q (q (w 0x18ec122858485eb 0x28ac10a85cc8703 0xdaa10ac70f0da6 0x1b8c7084453801a) (w 0x19e46b844698e3a 0x9da247c1e303ce 0x21c46f4507883a 0x14fc400453591ba)) (q (w 0x13bc50f45478e22 0x36466d455189c6 0x2dc00389288ab7 0xf9468745759272) (w 0xf046d743e387c6 0xf841ef8d0e8af7 0x98c0b081ec87bf 0x52c64343e18db6))) (q (q (w 0x14645f0457f8832 0x83c10985c68b03 0x16364f28790841f 0xf461c983d1183d) (w 0x31da2cfc4f31945 0x7422d1c45709c6 0x16ae0ca8291136a 0x12fc35745af8c06)) (q (w 0x3184498829f0a16 0xf7443c80af0002 0x60c6e487ed12b2 0x18c0e88d8d0b56) (w 0x261448f860713e6 0x258c38c89410a32 0x93412f805d0a0e 0xbac33f8bb3153e)))) (q (q (q (w 0x14cc14e877b129e 0x2bc3f645bb906e 0x73c137804100ca 0x5d42528bf68b93) (w 0x16ec43f82ff04da 0x2b144988d0712e6 0x64c1ee8dc90002 0x92c54f85c9032a)) (q (w 0x25dc3678e3112c6 0x9dc38c894113c2 0x2ee2136cd890a66 0x38944a743dd80d2) (w 0xae44694533810e 0xa1413f808311da 0x14cc4bb42b9850e 0x206c53442b98572))) (q (q (w 0xae615c88368a67 0x380a2e4c19703b1 0x100412945d38656 0xb5417f81f9152a) (w 0x1cb42a6876084a7 0x17de3b88bac8803 0x183645b8287106d 0x2eba318c6c31811)) (q (w 0x7aa31ac6e50bb2 0x27b20f5c4c709b2 0x26d45da4645836e 0x38b2323c2cb083a) (w 0x145c28883a316ba 0xf5c32646659236 0x18b46ea4205840a 0x19de28c810087af)))))))) (q (q (q (q (q (q (q (w 0xffe287855307fd 0x1d8433dc71b0e79 0x23443b886e305aa 0xffc38886839446) (w 0x2f440e802111aa 0xb5405f468580e2 0x232c1a18705198e 0x230424d8b93092e)) (q (w 0x115403883ff0d0a 0x2354388881d04ce 0xbf446842678042 0x2354038856f0826) (w 0xac46080bd0042 0x392a038c26711a6 0x1cf439f87210a3e 0x51620c8144817b))) (q (q (w 0x31ac26b8293107d 0x99e4a588d31006 0x2074133824b1b1d 0x99c4da8d8e84cf) (w 0x1c3435e857884cf 0x14c206837c8527 0xa4c3f487eb0f6a 0x146428b851115c2)) (q (w 0xd242f188bd119a 0xd24244881d17ba 0xa4e3d58b5280a7 0x2eaa1ffc70b11d1) (w 0x1ebc4dd87c308ce 0xdd425743bb8776 0x1b5429f854319da 0xddc57b875f0ec6)))) (q (q (q (w 0x103616a87130ee6 0xc5e18b8ba106fd 0x163219bc33708f1 0x1a460c45118d8e) (w 0x33040128a008af3 0x101c2b6458d8db2 0x19e451587668d0b 0x189631288be8d1f)) (q (w 0x3752348c18f1a21 0x1c0c2eb812f0d02 0x1f343f785190e3a 0x22f4466856d177e) (w 0x146438e87030b7e 0x47446984d30986 0x4be08e88d315b2 0x193c24182671419))) (q (q (w 0x235408e88d30bae 0x1a4e1f1848884cf 0x130c2698267140a 0x217c2eb867715b2) (w 0x54c0a48803107e 0xa1445d812f02b6 0x16fc45e88cd0a32 0x235408e88d30e06)) (q (w 0x1dec0b68d40825f 0x47434988d284cf 0x18ac6ea46938a52 0x138445d86890f9a) (w 0x1d3c0f788c910be 0x7b41f08b891aea 0x98c2de88890c9e 0x22f446686c90db6))))) (q (q (q (q (w 0x1a4c38e87030e2e 0x47446981b70bfa 0x13843d4885e8d27 0x1c5c0db86931ca6) (w 0xeac468811d11a6 0x10c55b4693918e 0x1c5c2cc85f90a66 0x235438e84830212)) (q (w 0x203c4dd40438cfe 0x193c10380c51712 0x23246d2835512da 0x10c45d8a2d170e) (w 0x1c7437188bd119a 0xfb42f783730cfe 0x1a4c08e88d30e06 0x231c1d588d5025e))) (q (q (w 0x29dc45f4043825e 0x349c2d183ef0946 0x1bec2cc8da5051a 0x2322062c5ff0e2e) (w 0x1e24062828d970e 0x1a4c33f80431182 0x4bc46380871186 0x10e46a811d11a6)) (q (w 0x14c416382c50775 0x343c3a78687099e 0xc841eb8dd308ce 0x188425a8a611b26) (w 0x2cd42c9871d0c9e 0x365446989cd1192 0xac1b089a10bfe 0x1c0c45e88cd06e6)))) (q (q (q (w 0x23140108a2f1186 0x2032062c8d1036e 0x231c5c388d310ba 0x3c4312411d93b6) (w 0x27bc45d885d153e 0x16642fc881b03a6 0x276c463811d1192 0x31446088d1036e)) (q (w 0x2cdc46a8043118a 0x22fa062c043118a 0x9340788d8d01f2 0x47672985fd036e) (w 0x312097c6c907c1 0x363c02188c5023a 0x9c0ce4043903a 0x90c0fd838700de))) (q (q (w 0x1d1c0c881d11ba2 0x6dc69385f9009a 0x3161208e5280df 0x12fc11f8c6b118d) (w 0x230c286847f0cde 0xdfc1be8a3b0686 0x234420b8b490086 0xb5454f806f1182)) (q (w 0x32ac36e86db036e 0x17f44f788bb0086 0x207440180c503a2 0x14403280270046) (w 0x31440e4051836e 0x394a062c1b7039e 0x207408ec26513c2 0x10402881d3917e)))))) (q (q (q (q (q (w 0x14602181b7018a 0x2074020811d117d 0x12e431088d2818b 0x476462894b0e0e) (w 0x47407880f91d19 0x3e408e43218e2e 0x22ec6558265117e 0x3144e288d10642)) (q (w 0x1c5c0288183031e 0x23045a288c9036e 0x146021806f1692 0x2a4c3388c4d0ecd) (w 0x1b5c36d826303da 0x1c5c02889cf1c62 0x74a028c1b70086 0x17fc44987470d22))) (q (q (w 0x6dc021806f00a2 0x28ac3c940439b1e 0x22445f405183da 0x4764c685d6818b) (w 0xd0c48686751189 0x15a41df873883a7 0xf6c04c432189a6 0x1f9405381b5035e)) (q (w 0x101404d806b10fe 0x116458b409b8cfe 0x27cc020831501f6 0x6c7248aa1035e) (w 0x2334126809b1006 0x4a44fb88bb117a 0x232c40e89851182 0x252c46986e30086)))) (q (q (q (w 0x2a34084401b8906 0x1ae4244806b0686 0x23442bf8c611006 0x25f46be8d8f0036) (w 0x101425f8c651186 0x261446081490ada 0x20fc28d80431196 0x234c40e8b7d09ae)) (q (w 0xbca00dc4831296 0x6c0b7880300aa 0x261426b88c1107e 0x20746c7814916fa) (w 0x27dc45d80431196 0x120c4a588d30a36 0x76c015822a8037 0x23ca02ac9f711a6))) (q (q (w 0x82400e873f1b02 0x311c05e8c670caa 0x2ad44688a4514a2 0x1c6402188cb117a) (w 0x1c446184cf145e 0x147c287801b118a 0x148446a82d50a2a 0x766c789f71176)) (q (w 0x133c2b581491039 0x6c46280711186 0x7600e89f71176 0x5246348c5911a1) (w 0x76c01588c1103a 0x27dc45d801d11a6 0x27dc0ed856a803b 0x2b4a04dc01d027a))))) (q (q (q (q (w 0x1ce43f285dd0d02 0x15bc35c86bd1746 0x1c1445e88cd0246 0x4f451780431196) (w 0x5bc41f84d10136 0x1c4461801d1006 0x27dc45d801b118a 0x235434185150a3e)) (q (w 0x4f438c850f0a42 0x5bc41f84d10136 0x1c4461801d1006 0x27dc45d801b118a) (w 0x5bc41f84d10ad6 0x231403888c31006 0x4f44fb88bb0036 0x2fec6d6409b803a))) (q (q (w 0x235430380bd8ee2 0x1484468889d1182 0x2cbc20284150a1e 0x133c2b7856b028a) (w 0x7409e809b00aa 0x6c46280711186 0x2cdc00dc9f71176 0x146405e88d4803b)) (q (w 0x15ac287801d118a 0x234409e856f080a 0xac46984d718d6 0x200c40e8165107e) (w 0x22ec00d885f02d2 0x31ac46882c313ee 0x207401588d309ae 0x59441f81691006)))) (q (q (q (w 0x27dc45d801b10be 0x1c426888c280ab 0x230420a81f10ade 0x594401883f00aa) (w 0x27dc45d813d02d2 0x354a02ac01b10be 0x2cbc68f8ad50422 0xdf43d087c11876)) (q (w 0x22f446685631b32 0xdcc48683bd0002 0x1c602188cb0bc6 0x23140388c6900a5) (w 0x1c600e80431196 0x14e02180531195 0x14c04dc0f71189 0x217c038856f0826))) (q (q (w 0x261446540718036 0x7446280bd8086 0x29b42bd8e908213 0xde446a8713017e) (w 0x143c2b3851900a6 0x243446986e30212 0x74462894b0002 0xb4c38288bd119a)) (q (w 0x27dc45d801b10be 0x10c46585e306e6 0x2434244405380e2 0x14c2b280bc8213) (w 0x6c42f809b00e2 0x3b400b80cc80a7 0x235455a8d8e80e3 0xe8c24386b90c36))))))) (q (q (q (q (q (q (w 0x8c403882af060a 0x1c1445e88cd024a 0x27dc45d80431196 0x217c26184d300aa) (w 0x230401588d30036 0xc7c46a407180a6 0x20fc038850f0a32 0x217c4fb88bb09ae)) (q (w 0x230401588d30036 0x19ec6d6407180a6 0x146446a8771017b 0x1b8c4fb88bb0a1e) (w 0x14c460802b11a6 0xac04740cd80e2 0x200a047c0531182 0x54c0ad883f0122))) (q (q (w 0x4ac20084af103a 0x23c46a87130ee2 0x3342b58569080a 0x6c42f82d300e2) (w 0x234404d89f71176 0x229a038c01b10be 0x63c0c488c902ae 0x7bc6c781c31a52)) (q (w 0xac46986e31456 0x363a047c0170da6 0x1b5c45f808f1a7e 0x232c53780ed01e6) (w 0x10c11289f71176 0x312047c7130cfe 0x106400b880301da 0x494118856d055e)))) (q (q (q (w 0x23543cf808f0a1e 0x2314676811d0cca 0x1c1445e88cd003a 0xac469801b10be) (w 0x177433f80531182 0x7602188cb00e2 0x27c053807505d9 0x92c13181c080eb)) (q (w 0x19c03a823b048e 0x1c4c07680f3117e 0x3dc462811d11aa 0x1544fb88bb05a6) (w 0x1c433f801b10be 0x14c460802b11a6 0x2a7c4e840758086 0x363c55081af1a7e))) (q (q (w 0x12fc26b883f062a 0x1c4c03a880318d6 0x22fc08e833111aa 0x3b407988c519da) (w 0x217c169801d01ee 0x234c4fb88bb0036 0x19fc02988c10056 0x10c46580710bba)) (q (w 0x3b4016809e803b 0x92c0358aa1011a 0x1e244fb88bb01e6 0x54c41f815b1006) (w 0x15402988c1003a 0x6e40e801b10be 0x330a00ec0690b91 0x21c05c88c3093e))))) (q (q (q (q (w 0x223c02588c501f6 0x7427082771d06 0xe0420e82b7025e 0xc12685d50fba) (w 0x27dc45d885d0ef6 0x232c2f2889d1c92 0x25c46a402b8086 0xac38c8713118a)) (q (w 0x27dc45d80430baa 0x1c4c52488d48057 0x231446080431196 0x379c04b402d8e32) (w 0x22ec021871311aa 0x231c38c88c513ee 0x62c30540538036 0x10c38988d5012e))) (q (q (w 0x1c6446289f71176 0x14e029801b118e 0x1384303802d10bd 0x231446a809700a6) (w 0x22ec02187190e26 0xb600d88c713ee 0x26fc1eb82c50191 0x165464e82111862)) (q (w 0xb5464d405395aa 0x193c0d3805311aa 0x23242ca8c9d15aa 0x181c30188c1121a) (w 0x10c46588bd119a 0xac3bd885d11a6 0x231c270885f005a 0xae4fb88bb0036)))) (q (q (q (w 0x1cec3aa86b902f9 0x39ec354861f0406 0xac04b88d506ee 0x10c4658705049a) (w 0x1dec42e88d30dc6 0x231c01689f71176 0x20fa015c7890036 0x1b8c1d58003154e)) (q (w 0x2174469871d0ef6 0x27dc45d801b118e 0xac46280211186 0x19040c586a8805b) (w 0xb543b18669095e 0x1cbc566853f0da2 0x39ec01588c5153a 0x1dec01688d506ee))) (q (q (w 0x6c46389f71176 0x20fc45088c880a7 0x2cbc44e800302c2 0x22ec3bd885d11a6) (w 0x944461400393ee 0x207402988c10006 0x1b4c3b186d10cd2 0xb5454e853f0d86)) (q (w 0xac462802d11aa 0x22ec00d88c70ef6 0x69c4f0400393ee 0x74c32786d70b8e) (w 0x1c4c16a87631b5a 0x232c3828003148a 0x22ec00d88c70086 0x2434544402b93ee)))))) (q (q (q (q (q (w 0x2914010898d118a 0x8602188cb0006 0x143c29f81091189 0xb43b9802a805b) (w 0x6c463802111aa 0x8602189f71176 0x16420b805706f9 0x6c46381751006)) (q (w 0x291446889f71176 0x230401088c30006 0xae40e80431196 0x30845c7844d0865) (w 0x97426e8ae70d5a 0x372c38288bd107e 0x2ae4129402d8dc6 0x2aba029c7731596))) (q (q (w 0x3dc42f8ad90a5e 0x33541078dd50c52 0xb402988d515da 0x234c38288bd119a) (w 0x22ec00d88c710ba 0x33b438c88d113ee 0x844618003148a 0xac02188cb1182)) (q (w 0x27dc45d801b00ae 0x232c46080211186 0x86021800311a2 0x12bc11f842b1305) (w 0x127c3b9821b0a86 0xb1416384688057 0x217c293852f005b 0x232c45e8cd501ee)))) (q (q (q (w 0x27dc45d885d11a6 0x231c021800311a2 0xd6c27640558036 0x15e54e84ad0dae) (w 0x15c46a805515d9 0x232c2318ced0756 0x6c463885d11a6 0x291446889f71176)) (q (w 0x15601080430006 0x115407e811f047d 0x231c4fb88bb0e32 0x15446180210036) (w 0x2e24530829280af 0x7c46a871d131a 0x11dc453846d192a 0x22f44668b830626))) (q (q (w 0x127c1b98a450dc6 0x232c2ca8057118a 0x217446986210086 0x2cbc44e89f71176) (w 0x230c0108c771192 0x234400d88c700aa 0x1814146401f8006 0x1034038c8d5012e)) (q (w 0x21744698d3f0cf2 0x291446889f71176 0x231401080430006 0x8fc00f86dd00ae) (w 0x154461801b118e 0x8fc00f87890d9e 0x154461801b118e 0xac214858880eb))))) (q (q (q (q (w 0x217446980431196 0xc46889f71176 0xebc02a88c3093e 0x231c0108075083e) (w 0x1dcc46a408d8036 0x122c287852d0b0e 0x1124046816d10be 0x154461849f003e)) (q (w 0x23140108075083e 0x10c465870500ae 0x27dc45d801b118e 0x23542968aec803f) (w 0x15cc2c1885f017a 0x15c46288d102da 0x1b8c02188cb0006 0x6c463885d11a6))) (q (q (w 0x7c25f89f71176 0x7c0158070803f 0x6c463885d11a6 0xc46889f71176) (w 0x15446180210086 0x1d41d78057118a 0xe00d88c70756 0x88200dc3af0299)) (q (w 0x7e343868b03e6 0xa010c3fb0091 0x27a41d5402b9562 0x12653f80028087) (w 0xa02ac4371449 0xf0451e40578542 0x5e41ba8e4280e3 0x9342dd85ab05fe)))) (q (q (q (w 0x20dc136829f0c0e 0x10746e485070d9e 0x356437f825f053a 0x1d4683897280eb) (w 0x27844bb8dc9158a 0x258c241825f1ab2 0x2b144c24075800e 0x97c6ac89e11b92)) (q (w 0x258c03a891f0906 0x1d629d8df5000e 0x42046c0db17a5 0x3392047c40f12fe) (w 0x1cb43b040918932 0x134449840978e1e 0x2f614781ec8137 0x206a062c4131acd))) (q (q (w 0x1be0db8d1700de 0x1f8a064c2b50005 0x33637f8e41169a 0x3f64a082b91261) (w 0xdaa084c5490035 0x225a08ec0df01b2 0x1a82091c6f30196 0x43a092c6a90956)) (q (w 0x93435481250722 0x1c05b892e821f 0x152408883ea824b 0x13bc4db41118e5a) (w 0x2fd403983c68257 0x1e3c26f80710c56 0x5361af839280e7 0x18140abcdf50b55))))))))) (q (q (q (q (q (q (q (q (w 0x9941b54161833e 0x318c2a5879882fb 0x135c28541d38baa 0x3c4150893f12e6) (w 0x25ca0edc29f10aa 0x7c6092851b0762 0x24fc07c817b06d5 0x215441a81db03e2)) (q (w 0x1e5445a41db853e 0x449f82870e32 0x5840e981db125e 0x39dc001891d106a) (w 0x4944b94161929a 0x76e13f8002824b 0xd1449781d30001 0x7c612f893d000a))) (q (q (w 0xdac41a81db033e 0x3dc07980ed127e 0x58648e816110ee 0x67e07c80f106d5) (w 0xe8a0f9c5ff0c89 0x1ebc6b0823100e6 0xb1416383d70f62 0x1c7429681c51622)) (q (w 0xd1443b897512ae 0x24f401b80f31466 0x1b8c482896706d6 0x1ce4b0870712e6) (w 0x12fc3898ad912e9 0x25cc0398e410f2a 0x127c29d829f10aa 0x1ce42e8087125e)))) (q (q (q (w 0x1ce039819f127d 0x24fc104c7190f29 0xc039800b03e2 0x58441a83ab04fe) (w 0xf74326400b923a 0x181c2c2801d0af2 0x10dc3bd83ab049a 0x58629f86d080e7)) (q (w 0x7c641b8dd51071 0x1ca107c3d50c99 0x388a039c85d093a 0x7cc42942118492) (w 0xe94004860700d2 0x21c414421b865a 0x86c1d54221904e 0x368210dc073086e))) (q (q (w 0x12cc2c8422b86ba 0x21c49942318b1e 0x74326423b9286 0x9343038c9107ba) (w 0x86c1d5877b10ba 0x21c424421b8016 0x21c689423f9096 0x193c4d8424797d2)) (q (w 0x193419780548493 0x181c42e829d0a96 0x127c3bd824d1922 0x346c1ae8d2c84a3) (w 0x127c19785a30726 0x7fc12c882c84a7 0x944001827f04a6 0x38743278607086e))))) (q (q (q (q (w 0x1dec1d5824d1922 0x80c0ab864c83ff 0x7fc110827f0006 0xeac12686071922) (w 0x55e005877b10ba 0x3c4564830d0725 0x10dc0c5849d01f2 0x55e10d800b02ae)) (q (w 0x3e40ffc0f1074d 0x4ae24f812a8407 0x94649c80871251 0x17ec10880ff0755) (w 0x994057812b04a2 0x7cc1d542538ef6 0x94424f8bec83e7 0xe9c026804103e6))) (q (q (w 0x3ea0f9c43704a6 0x2bc447855f1466 0xc6c277812b04ce 0xea41d2877b1aaa) (w 0x94e48483aa8257 0xf4c10886d10789 0xa12ec3a50716 0x62c1cb4267973a)) (q (w 0x10dc3bd857704ba 0x2bd40ed425384a6 0x104110825304bb 0x94e2df877b009a) (w 0x8ea12ec77b04b9 0xd042bb8cdf1baa 0x97464882110c3e 0xeac12686071cba)))) (q (q (q (w 0x16fc12983710442 0xe9421b877b03e6 0x80c42e812b01fa 0x4ae005821b02ae) (w 0x20920abc3d71375 0x2bd400181f384fe 0x19140db89dc8407 0x8461d5824d0bfa)) (q (w 0x55a10dc4e10755 0x2c4416284df0996 0x24540abc1c515b2 0x81c490852d0b5e) (w 0x1e5453f871304ea 0x76c48b891911e2 0x209442e891f0756 0x5d442388670422))) (q (q (w 0x80c488817302da 0x80e095800b0ef6 0x2b046fd8091143d 0x3fc13d42118932) (w 0xc25e811503c6 0x2d345b786c30d92 0x314c29b80f10fb6 0x23c07b8551143e)) (q (w 0x3fe22a84990e32 0x9340f1ce8b0d49 0xdbc1fc89210756 0x109429e8a970cea) (w 0x217448f808f01fe 0x209422a84990e32 0x23e3bd821102e6 0x1e5415b867d03c5)))))) (q (q (q (q (q (w 0x2a9207fc24d074a 0x3fc0dc85fd036e 0x37da07fc719049a 0x9ec0018b6f1592) (w 0x161c29f892101fe 0x2094047843109de 0x1154108817302ea 0x2c3bd82030932)) (q (w 0x23e42e812b123e 0x76c04382091221 0x23c48788250756 0x14844bd40ff8256) (w 0xb543b882fe8257 0x76e1e689ba8373 0x15a0f1c29f0005 0x846412820384fe))) (q (q (w 0x2442129ca631739 0x219c07b83b10a32 0x94c49084d70142 0xa7c423815309ae) (w 0x84448f81f30006 0x3fc0058913104a 0x135c143883c8423 0x94e001829f15b2)) (q (w 0x212400280ed0029 0x94c12f80f3053e 0xc56c84cf09ae 0xb1416389ba84a7) (w 0x3e4605847a84bb 0x9b637f84550936 0x11ec7208033061d 0x116407d40338dfe)))) (q (q (q (w 0x2c540d789f284f7 0xcc13d8da9071a 0x302c584826f14fe 0x135c13686ff04be) (w 0x18c0694033897e 0x21240198287107a 0x133c26b8253053e 0xc108800b15b2)) (q (w 0x3f403a860c8067 0x183410480759282 0x205a019c0030066 0xa7c40a40d381ee) (w 0x3c441142098006 0xfc4104425381f2 0x133c26b884884db 0xcc136883684f7))) (q (q (w 0xcc40718ac68067 0x21345558925198e 0x26ba136c71d053e 0x42ea8d210a96) (w 0xa3637e86ff124a 0x1e545558a7d1249 0x9b613688a30f36 0x1e540d18dbf162d)) (q (w 0x228c05c80af04de 0x2e612f85070096 0x165458882930b51 0x60c4a384df0996) (w 0x9bc4a28b0515b2 0x38c2d28a7f1a42 0x213405c8017000a 0x9b42508463053e))))) (q (q (q (q (w 0x252447c8483051a 0x12c20e871d0dc6 0x348a002c25f0a0e 0x249414f884d0c2a) (w 0x24d407888a302f6 0x97c283804b000a 0xfd41134005853a 0x12fc58b40b9808e)) (q (w 0x38520d1cc7b15b2 0x228c05781a302ae 0x2ea4436852d0172 0x251c4a488f904be) (w 0x29fc1038291159a 0xa7c4268aab124a 0x38c6a140b98006 0x2aac49280b90662))) (q (q (w 0x9d449a829f109a 0x1b3c38c871704e6 0x253c00180050d82 0x84407f800b0066) (w 0x19c07888a2800b 0x81432680a30aae 0x10ec35386a50c02 0xbe4335821d02f2)) (q (w 0x4d414f829d14fe 0x2ac45ce8a3313c2 0xce12f8951073e 0x28c2ab806703fd) (w 0x1a9430082050c9a 0x4d40bc843b0d4e 0xa7c3b88ab1173a 0x6ec1488acd053a)))) (q (q (q (w 0x19e53f821f043a 0x1fa43da862f03bd 0x170c2e283e50cc2 0x1cf45c786b70e3e) (w 0x364437184d70e7e 0x383c4bb885912ca 0x6bc033896f1216 0x29fc20e8207160a)) (q (w 0xa7c019825f034e 0x64c6744067853a 0x395441c88b90c0e 0x21ea05cc25f13c2) (w 0x1c644a180b9192e 0x25dc42c850709ae 0xa7c14e806713c2 0x2c002803304be))) (q (q (w 0xa84001821101fe 0xce6f480058006 0x24d2033c2d11641 0x10ec04a40b997e6) (w 0x89c3538133008e 0x17ec33381bd1332 0x3b41d988b0808f 0x5e44478cf901ee)) (q (w 0x18c31b845b021e 0xc94023887f1b1a 0x2cc40d78e511ade 0xa5411e80330c0e) (w 0x84407f82a71642 0x2c3bb800504d2 0x134c6ec403380ce 0x77c3dc82c8808f))))))) (q (q (q (q (q (q (w 0x43e1f9843e812b 0x24d204bc539012d 0x7f40e84133816e 0x1884355413583f2) (w 0x43e1e7810e82af 0x2c12029c17300a5 0x59440a41a385a2 0x15bc28d84d7102e)) (q (w 0x284a0b2c13d0ada 0x320ddc6210dd6 0x16420dec4f709ce 0x140a0efc2311c4e) (w 0x382415c41f987ca 0x38dc19b41ff816e 0x39b41cd4205801a 0x76a10ec3991396))) (q (q (w 0x17a452341db9aee 0x4ce09989248463 0x38ca11ec66f1975 0x32a4186426d88ae) (w 0x384c60e41bd837a 0x10ac20f8b7084e7 0x107c697874484eb 0x12c10e428d8856)) (q (w 0x44229421d8082 0x2dc46f428f8026 0x130c39e429191ba 0xa7e0088744852b) (w 0xa8627484fb051d 0x1efa15ac42b051d 0x25c428842c38f56 0x156a163c6c30f22)))) (q (q (q (w 0x116414642c989e6 0xcbc2d18c77073a 0xbce2258cf685db 0x6a0cec1fb0339) (w 0xcfc23d401b8e22 0x7ee39484e90dee 0xbe631086271875 0x4e2182cda90005)) (q (w 0x112c0f487390b42 0x7a62678ad88273 0xa18ac9a70005 0x33743af40e181c2) (w 0x32b430b431b8cd6 0xc9628b8684863f 0xcb61d7854906d9 0x1a2a130c2610005))) (q (q (w 0xa105c6590416 0x9bc001418d831a 0xaa6154800284df 0x39214ec29d0005) (w 0x35c00140e584d2 0x36e06d800281af 0xa071c0e30005 0x1bfc00143378df2)) (q (w 0xd0637e8002867f 0xa0c9c1930005 0xa5c001425f84be 0x6560ca8002852f) (w 0x6920d0c2690341 0x9a415941a584d2 0xaae15580028567 0xa1aaca4d0005))))) (q (q (q (q (w 0x292c00142ad855a 0xd7e584800286bb 0xa1b6ca810005 0x2c0c001436f941e) (w 0xdde578800286eb 0xa15bc269056d 0x2fbc0014379964e 0xe062ae800286ff)) (q (w 0xa1c3c9970005 0x2294001438b981a 0xe7e1348cc0871b 0xa0bdc17b0005) (w 0x342c00143a59a1a 0xe0e1c180028753 0x3a21d7cc150005 0x356400140e984d2))) (q (q (w 0xefe1348b6c8777 0xa1e0c7950005 0x385c0014345868a 0x71e0e38002878b) (w 0xa1e3c7e70005 0x34f400143cf9b66 0xf6e1348e5287ab 0x27ba1f0c5050005)) (q (w 0x9a415843ed84d2 0x17602e80028563 0xa1f9cadd0005 0xd1c00142d985b2) (w 0xfd65bb8002868f 0xa1fdc269111d 0x34dc00144019bee 0x103e5c08002881b)))) (q (q (q (w 0xa20bc2691ce5 0x31fc00144299466 0xa8e15180028857 0x11f219ec33d0005) (w 0x2ac001443384d2 0x37606e80028157 0xa007c269001d 0x5ac001443f8b4a)) (q (w 0x1136318800282d7 0xa229c2690b19 0x33400144678a76 0x1d603a8002819b) (w 0xa0e9c1d30005 0x9a459f408d811a 0xe2d7800284d3 0x8ea236c7130781))) (q (q (w 0xeac090846d15b2 0x248c0b9823f09ba 0x8fa23ec85d01fa 0x8ec56c84dd03c6) (w 0x217407e8923038e 0x9720e3c3ab08fa 0x71a11fc52f0a4e 0xf8c1be41c78242)) (q (w 0x378449b425d87be 0x17cc2f589391152 0x9ba23ec3730bc6 0x24dc05d85951b8e) (w 0x6bc25f8003020a 0xf0402486cf15b2 0x11b423389431272 0x202402c82871152)))))) (q (q (q (q (q (w 0xf1c09e81751052 0x11f4090833f04be 0x217404789410dc6 0xa3a001c93f038e) (w 0x14c202cc4eb09fa 0xb6293852f005a 0x19e2047c41f0569 0x2e6c00d42b59602)) (q (w 0x14fc2c78a57011e 0xdde1bb85b88037 0x2d8220fc6b10c31 0xc32233c4550936) (w 0xa341c9800f0046 0xcbc1768cd908b2 0x1002146c5a318ee 0x115424e8329013a))) (q (q (w 0x1b0c54e8e80813b 0x3fc2428b4d02f6 0x127422a80f906e6 0x367c54d808e85db) (w 0x15644b1446d893a 0x1cc236834306c2 0xdcc3f6895901fe 0x217407c87191532)) (q (w 0xb466a407385da 0x23f4437895315da 0xd846ea86210c4e 0x3fc33f848508da) (w 0x3dc54c83730ac2 0x120c32480f90e32 0xb6078807305da 0x127419482790801)))) (q (q (q (w 0x1ce016809d08aa 0x28c34e848f0efd 0x161c2c4839d02ee 0x5dc3bf858a813b) (w 0x27421b8439091e 0xa408a81e70132 0x11e429b84bd0046 0xcc44d6800d0d86)) (q (w 0x3e407b859f169a 0x115438c811f093a 0xa603980f1005a 0xa404cce8d0fc5) (w 0xa6078802d01f2 0x2e6c295867f051d 0x47c03980290b7e 0x23aa014c4550e32))) (q (q (w 0x1c6408f402d8016 0x138c22a828f00e7 0x1ca04ec02909de 0x62c1c9407388aa) (w 0x44006830d0616 0x3c404e843700e6 0x127401484e309de 0x17409a82dc8053)) (q (w 0x15243ae4073836e 0x20da04ec7110e5a 0x2dc15c411584fe 0xf6c07c80cc823f) (w 0x2a5c29b8b7109de 0x2dc209ac4550932 0x3320c5c4ef09c6 0x4d4400818b07b6))))) (q (q (q (q (w 0x1c5422a8499152e 0x4d615d805c819b 0x23b4664823906dd 0x17f41ed813515d6) (w 0x14dc5b8853f11de 0x3bc35d418b8a7a 0x23ac2f78a6b11b6 0x3c40318e4c83cf)) (q (w 0x127413a89c30af2 0x14dc5b883610bfe 0xf6c09a42758a7a 0x238c510860e826b) (w 0x1b9c46b82751b4a 0x1c8c32786590cae 0x4d43a887530d6e 0x62c47581e716f6))) (q (q (w 0x14f428780cd11ba 0x23bc381854110c2 0x5aa09ac3ab0a7e 0x64c145418b84fe) (w 0x174078819f1872 0x2884457880507b6 0xdcc1d581b70316 0x23ac06688dd0bde)) (q (w 0x29040e189a2819b 0xd8424e84970db2 0x16fc24180cd11b6 0xbc2066c1350e2a) (w 0x18042d9418b8e06 0x16da0e1c32b0c72 0x24d20f3c605032a 0x9d623184cf038e)))) (q (q (q (w 0xae630080c10739 0x27d2176c14318a1 0x9fc1e042f18e36 0x20a446f8713084e) (w 0xf6e1e585088657 0x118220cc4191ab9 0x11862848be30c6e 0x9fc236c1550add)) (q (w 0x101421b843b0e6e 0x12fc300832f0726 0x2cc38b84cc88fb 0x142422b84b71986) (w 0x397c1b88e3d02e2 0x11f437d8483000e 0x741fd40b38ac2 0x9e46f4881f049a))) (q (q (w 0x220c13f801d8c02 0x1cdc059c0b30242 0x1563bd805482e3 0x5d4661802300d9) (w 0xfdc02a858f08a6 0x23ec21b8601065e 0x114c66140558ef6 0x1b619780690046)) (q (w 0x4c11580551be1 0x13bc036830d04fe 0xcbc0b888fb0b46 0x1cda02ac47d0c02) (w 0x15605980550052 0x18c0e188fb0a11 0x330c67c82690db2 0x154004800f0866)))))))) (q (q (q (q (q (q (w 0x156300832f0df6 0x1b6422c8d4d01c9 0x1bec02a847708f2 0x4202ac601065e) (w 0xc3c0e1806319a2 0x156c36c8457073e 0xcbc37d8477076a 0x352059c0550c02)) (q (w 0xa7c1cf830f0842 0x356300832f08b2 0x39600884210299 0x35466180d90f49) (w 0x2cc27e84eb01ca 0x536197860100aa 0x13ac0a6806d0571 0x180419780550166))) (q (q (w 0x3941ea83ac80ab 0x330c13686d9053e 0x180437d80e113f6 0x1b61978055081e) (w 0xe4c200843708c1 0xc341d383ad061e 0xcbc02a840f0c02 0x10b465740b380da)) (q (w 0x1b641c340e581ca 0x394059414d87aa 0x180402a814d065e 0x29c4236882a8167) (w 0x168c036840501cb 0xecc657843b097e 0x10042078601029a 0x2cc22b832f00aa)))) (q (q (q (w 0x79c34d81d682e3 0x32bc022804f02e2 0x2cc207814d0766 0x116197860100aa) (w 0x1141cc806301c9 0x100425f85a300da 0x32bc21d840508ae 0x103c0a680b30766)) (q (w 0x116197860100aa 0x1ff451a8ddf1025 0x52440487fb1aca 0x20e2027c15302b6) (w 0x52c40b8a351bbe 0x20a469681550ff2 0x13e24d856f009e 0x4c117830f0609))) (q (q (w 0x108421680c10022 0x1b6538881480ab 0x38403684d70c19 0x12fc6f480550856) (w 0x1014022832f009e 0x13e210842d0876 0x126c0278007084d 0x3cc1d9404f808a)) (q (w 0x35ec0a580d9102e 0x205428c84eb0ada 0x2fe413f88290ff2 0x1bec74585b317c6) (w 0x10ec202849b0c02 0x1141978421085a 0x1560278197032a 0x1b6027827f0329))))) (q (q (q (q (w 0x12c0d8812f04ed 0x1c4c4e780af0766 0x12fc275846c8097 0x1b4696804b162e) (w 0x10b421d84050c02 0xcbc0ee83910842 0x15f40278197008a 0x18045b1846300aa)) (q (w 0x114197804f0722 0x13fc27484608097 0xa141a288ec80ab 0x13c1c8883704fe) (w 0xfca025c0450096 0xe4402580070242 0x12e022849b009e 0x13e22c8457053d))) (q (q (w 0x9fc142834511c1 0x13c025882b0722 0x11424f842d0842 0x13c0258df880db) (w 0x11424f842d0842 0x127c39b404b80da 0xf04470406d808a 0x1b40ca8db5050a)) (q (w 0x127c4158601065e 0x18c6c3406d808a 0x1dc422d40b3875a 0x1041cb40c1849a) (w 0x20ac0368a7081cb 0x1b7a036c045093e 0x1b345f5412f84c2 0x35622b80d4829b)))) (q (q (q (w 0x13ac2598cdf0565 0x1dc406082f482ab 0x774300874b02aa 0x20e2060c24d065e) (w 0xfb440f80c115b2 0x126c4148007106e 0x30613f84bf008a 0x73411c89df072d)) (q (w 0x5563c086a90d3e 0x37a20adc7590381 0x29c422340c18182 0x1ce20bac3a502e3) (w 0x11d40ba41b18dc6 0x3041b9867f000a 0x2bc41140c1808a 0x88a0bac27f01e6))) (q (q (w 0x1cb42a684bd0226 0xfdc334814c8227 0x32cc5008397001a 0x2401780231c7a) (w 0x1804197811302ea 0x11cc060804b0936 0x1aa2089c2e7008a 0x1b6c0fb8d7f02b6)) (q (w 0x53c31d85b30b6e 0xcbc37d81e103ba 0x44c389804b0c02 0x39602680e48227) (w 0x2f540258601065e 0x44e08980450936 0x280401780af0f49 0x27cc40f414f8c02)))))) (q (q (w 0x6d4031827f07da 0xbc31d81a1029e 0xcbc37d8a010b66 0x2cc14d414f8c02) (w 0x5541268d3f01b2 0x20a40038de9003a 0xcbc01785ad04fe 0x44c025849f0c02)) (q (w 0x1b6c36680450936 0xc42017c14f0b32 0x207c06c8ce9036a 0x18046f483ed003a) (w 0x17c02f029e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,1013427576855461974),(2,106110388863028),(3,16980287575),(5,131954348261448),(6,119860593524869),(7,85771907293237),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,77380661308242536896733344),(14,72846230145876463758778392),(15,18777576767993061740090821619862536208),(16,126457260597391),(20,123709488275657),(21,1148550409083945012),(22,131948912115776),(23,596756317797944510869475336216),(25,1144053406525947976),(29,807168341448901064183173947460),(33,9445818456957498409120),(34,1085493418774929609),(35,2576175538225075449395465035399212),(36,12953436212),(37,1085493418573570249),(39,117112150016204),(40,77078024051996352979517612),(41,9408947495056700874909),(42,5132046386948955325913233922572492),(43,16980123700),(44,1080985420899664029),(46,127006345076788),(48,1148557009375387855),(51,16980123839),(54,1085493418573504608),(55,1080990919531315369),(56,563017031415865413),(57,1044962118485663796),(58,1135024766794563636),(62,1148557009375371469),(63,1148557007630491841),(64,130302598054029),(65,1376296),(66,2150168173686488538573141885296657),(67,15100207189),(70,9298118361792853803060),(71,1080987620258488521),(72,9445746396066402181280),(73,3837377671030823395333),(74,32038895686787773401235486),(75,9445881510652964200638),(76,105562915258500),(77,9298113844446847803421),(78,1153061708313092311),(80,572010485164269593),(85,959348643239198744),(86,4686022498755535159343),(88,9445872500154771898583),(90,77380661434359821083853020),(91,16979255381),(92,139103255052384),(94,16845750444),(95,5172623582532897670569360605634630),(96,1085493419110473929),(98,4612194978517903646793),(100,9408969986661927780404),(102,72544072586067930838990873),(105,14428651544),(106,596756317797989577106949963829),(107,86321663205428),(109,117107988783156),(110,1080950232232017972),(112,117108525670452),(113,117107988668468),(114,1044949476249731207),(115,9445872482554397073432),(116,116558702747701),(117,1144037465621446814),(119,76775645059170552631640265),(122,77078356160951921304895701),(126,138552828133500),(127,123708011053128),(128,4686036009553142407215),(131,67102393593621030745907342),(132,77380661402831324217827543),(134,140204712779969),(135,8855513638850856026253),(136,631415919036265033522105000068),(138,16912449589),(139,1843241),(140,544759509646406076895413289100),(142,1080981019094589574),(143,8322211925),(144,14362001461),(145,4612122915425703338009),(146,131949717749847),(147,131956831232024),(149,4686036009553343528991),(150,16912449601),(151,75566940623001156504936500),(152,14227767349),(153,1139533865390080096),(154,69823768121998931426541593),(155,53199193144132843315757192),(156,170161456540424460939207442738804144275525),(157,1139532216055480416),(160,9445881502405955821775),(162,508960090381082641),(166,1148548762098712766),(168,8264843959344669401113),(171,4612194980716792684617),(176,9445881516150522306732),(178,58336611211000877729579032),(179,1000293939749555010061099081772),(181,15504023604),(184,1573032),(189,968391031362986036),(190,131953408917636),(191,563003286044024861),(192,131956832010345),(196,10773132750418941878276),(197,572024230469034015),(198,95119098552372),(201,92919806599220),(202,125905424130100),(204,1035953271506542656),(205,16107044905),(206,8560320682279919001733),(207,16107888772),(209,127006546477231),(210,1026915284114505781),(212,68726725189661),(213,77380661366789332052598982),(214,869283245211238424),(216,68727664902236),(220,1148550409084076192),(221,563012082808430628),(222,8302030241950000717958),(223,1044962122311327879),(225,9003096601389707141321),(226,69827377741886),(227,1013427578131193942),(229,1044958823038181577),(233,1080989267847356468),(237,170161456479584663999728471862468642512942),(238,1085493417432424617),(239,633893310161398325464884551704),(241,12953296948),(242,1148550411701772481),(243,8707894637619649519668),(244,69827377766485),(245,20771459326487225480858085001590751248),(246,12483674284),(248,139654889046040),(249,13422362677),(250,4132561611055247695909),(252,33854018585800178959499308),(253,626464763342037829934531534982),(255,53332153114644),(256,1144037465621373086),(257,16980123673),(258,65894427121817113412665477),(260,106106361970712),(261,38387896309805346844180527),(262,4353900032388327940143),(263,1135037413527888044),(264,109964115705928),(266,77078282337941882249027756),(267,1564849),(268,42540184500304882955576795958911484080),(269,132506252222623),(270,70126220915314025458876551),(272,123709421158424),(274,131957436235919),(278,9408979025751449460929),(279,1135026966690889852),(280,563012082606973001),(281,563012082741321796),(285,1144038014773264510),(286,9445881510652964102334),(287,314468810017930061362114166815),(291,8302016735550037934284),(292,131400163369022),(296,1035951623716372582),(297,14429487128),(298,68725181227033),(300,761200153629335576),(301,135255165485222),(302,4686036001855554265096),(303,1466420),(304,12013690932),(307,1148550411030372404),(310,9002997515050206601364),(311,1098976176620339252),(313,70125999554385140944257157),(314,7896075727001489162325),(317,954848891298914397),(324,2353021985120352418747718345891846),(325,860280448701726856),(326,4706086072595375136131620367728693),(327,131956026753228),(328,1139528367697559616),(329,2150158272584468679683760567369732),(330,563017031416029275),(331,12550643764),(332,1148550411634614491),(334,12953428020),(336,1139542661952872654),(337,8892407129744369295412),(340,11611119668),(341,16979959860),(342,16979828788),(343,1842008532686258180),(344,864796143359590453),(346,9076879079582744559794),(347,138550210428981),(352,257522661627167865631523676169),(353,2150183033198864486649485104529412),(355,5192928282312841019316481390469320),(356,9003024536647970824339),(358,9408924967162288283820),(359,140200686117036),(363,4353927054535982620742),(364,16980074548),(366,12819202207),(368,140200551743647),(369,4612194980717128228937),(372,8449599695888791535749),(374,4612194978516493918237),(375,4612194981816908292169),(376,1130472233732153373),(377,4612208489316315996228),(379,116558232887380),(380,6571810230749138825169523169632326),(381,140204712976577),(382,1148557009375387841),(384,80273342496835),(388,222108194734179),(389,108311694327940),(390,109411205955716),(391,116008275722372),(392,124804368744580),(394,1013428127953821748),(395,4612154448319139618824),(397,633902378359595188228338614447),(398,9408852905719624179910),(399,10597068951718816410459395735713513373264205119492),(400,4612235521360111845453),(401,69824827506719),(402,436896997912944672),(403,20937612818534210775861838628795260994),(405,140202094542912),(406,77078097834465200302645448),(411,16980549684),(412,76473634987712128990503090),(414,12953575476),(415,16443416628),(416,16443547700),(419,1044961021926613044),(421,9408965510005369061569),(425,1080933736537448515),(426,864786790262145052),(427,132506252222621),(428,8449599694788474675347),(430,11678228532),(431,1098976177224319028),(436,14227767337),(437,131951194325124),(438,623995531359238160629116338228),(439,16979968052),(442,140754603188276),(443,73753035317174658703458356),(444,1139503624390484020),(447,1148557009375445044),(448,8412688192242478899252),(449,66498779337646440899985460),(451,7969952822025367101492),(452,14362001449),(453,869281592991006748),(454,1031422181739896884),(455,1148548761762906278),(464,1148557009711145153),(465,15053020595190753755202),(466,125905423990836),(467,112709740839044),(468,125905088446516),(469,1843368),(470,113809252466820),(471,959376132037197876),(472,563003286043729945),(473,120406322233476),(475,5111761501465224958596606862622853),(477,117109330845748),(478,468425493705203782),(479,711615473925734421),(481,563009333828001883),(482,671110015247155224),(483,1085491218207735860),(486,68726724976693),(487,140200551620660),(488,574473095154568256077478568134),(490,8560320698774203703348),(491,69827377799213),(492,468430991934496847),(493,9298167940976811319452),(494,8560194570494967881861),(495,69827377635407),(496,77078356138427325427032116),(497,69827377619015),(499,38387453479846891496267846),(501,968384434159108228),(503,1044962122311213191),(504,69827377766429),(506,4361203381411245748106015319760948),(507,1035950524204638342),(509,85771907268661),(510,70126220951342823417462991),(511,572025877991931983),(512,8117540287063797563444),(513,633902376145346312360340152390),(516,9076883578784056991945),(517,74357940935342691024519315),(518,9408965511654300860468),(519,972894630654926900),(523,4949472509238775234879742398201909),(524,508960090381066257),(525,6815166954715201037145109479039009),(526,12953575596),(527,554003234286264358),(532,140200685658164),(542,1080981565830135893),(543,1031441424602669108),(544,9445746393866841956512),(545,8855446084306689687696),(546,7084252354571519131673),(550,137999716352052),(557,9445818459157327061168),(559,1148553157460459686),(563,1148536116775346377),(564,314474553079719074496292274222),(567,414377900465750036),(568,50583239688212),(572,990910679573102740),(576,9261364524272049627284),(578,80273342496881),(580,6308945990),(596,72846340893926240267346056),(598,9408852905719020175553),(600,4612109407376003186714),(605,906210194052755325548975734854),(608,436899197338517535),(610,572010485097168925),(618,436891499951816733),(636,454910296508121096),(640,3984965150914137202761),(643,1107991623152009382),(645,702614874358472735),(646,72544330867513709645332678),(649,8560329672983143260247),(654,6571810230749138735093132105924657),(666,1013427578131185728),(674,9371508987230991671320),(675,9408852906269715611783),(696,572024230469492830),(698,139103657705574),(702,139649050722388),(703,508960090045538321),(704,4686035998007800537120),(715,572019281996062758),(717,15436906723),(721,1031448024424554697),(728,1044962122512515238),(731,1062977070777794724),(734,1071984270166614182),(744,9408924972660920205478),(745,70126147069782688925884552),(747,572025879535558743),(751,4169428079254102941764),(763,77077913376038258994585776),(777,628947897750361596845895303334),(779,5922750837791199965689772211765252),(782,4685981958661636603942),(793,307042983687519092713074475045),(794,59380540940356),(799,42540184515161370876649045244567633988),(803,7121303492900588421253),(804,876630),(805,1135039063399170220),(806,1135037413527748780),(814,314470321470415540720478142508),(815,13503521126143398363182),(826,9076811516241478590662),(827,4686036009553343733807),(828,1080995317645164718),(830,1144045712428351662),(834,436900846203641888),(836,14905541226988472623148),(839,5172623587974540044265836049186988),(842,1157557610485874752),(854,54432000286740),(855,604181237950323944081884602404),(857,572019281391935567),(858,1107976776321843251),(861,1071983720276877513),(869,1130525566757953671),(872,1153061708514443436),(923,15033172021),(927,8389492828),(931,1148545463831855273),(938,9408947495606255362220),(945,1153061708313116862),(946,262470492295739760873408970758),(962,30225949719762040749342724),(966,633901471333153050184327233708),(972,131956832239721),(974,3252517),(975,3350821),(977,1139528366354497600),(978,80273342496821),(979,1315892347107337570578722998814350221695582214),(982,4169401060405856100425),(983,1819512527466643500),(984,1842030525603495980),(985,116561118134297),(986,14499618272979467206722),(987,8389353557),(990,4353900032388126728239),(992,3252549),(997,3252551),(998,14942340130748496445506),(999,3318097),(1000,14610298737421724516418),(1001,5829608027039447130136),(1003,1026900988382969956),(1004,9335043411426850447508),(1008,954843394345042004),(1009,864771401797632064),(1014,1134987379439861884),(1017,1143994578694602878),(1019,963850593599782998),(1024,9076798002144061571207),(1041,80273342496792),(1049,140204712902849),(1058,14228652116),(1069,436900846605951005),(1070,16980385985),(1074,711649014467035166),(1077,126457259827224),(1082,123616465476733269268643844),(1088,9408924972111030313161),(1089,1031442526463664276),(1090,1035908187637710950),(1091,9408979020804318355649),(1092,74357830281905344559308966),(1100,1040422781911285847),(1103,633902378470275652120437309614),(1105,1008886589873487968),(1110,5132046386948807711423298992128176),(1113,563005485268770889),(1127,8892235963271715520648),(1132,140204712665248),(1145,309519165997544756919897989124),(1147,125357748199465),(1153,1148557008704381135),(1155,563007134804648013),(1174,9335137994714465509540),(1181,14362001473),(1199,14362869846),(1204,68727262249019),(1205,126459138875416),(1212,4685981958111478079561),(1218,56631157776457),(1220,1080990367291875392),(1223,1144036915261579422),(1224,9445881522748330311893),(1225,522468140149022740),(1226,69827377922140),(1229,35667149065323535231688772),(1230,508967237945262128),(1231,8597047484457519939624),(1234,572025880072536158),(1239,1035953273654026336),(1240,69827377872958),(1241,139102582915136),(1242,106115355779241),(1245,262470492037476332793191841836),(1247,572025877991768095),(1251,7969952819276588228755),(1252,131956697014296),(1255,17114325164),(1257,1134960438653132824),(1258,4280113056093489889316),(1264,140200686010534),(1266,4990042282019735149658621567631559),(1267,1153061707843117231),(1272,69824827367455),(1277,7969952819276588228756),(1278,121504424476788),(1279,9408947493956988068030),(1280,8560320698775009566884),(1281,86867928686625),(1282,2271904730338006202848682145497134),(1285,623995533130310267332200071364),(1288,11990861078954968186946),(1290,572010484829143110),(1291,13355376725),(1292,9865248792),(1293,69827377856604),(1296,8412616123095850721344),(1297,508960090381426720),(1299,9445818464106941382829),(1300,77078319244940828349309135),(1302,563017031416160301),(1306,1148538315798208669),(1315,4612194982366664106057),(1316,572013783363952671),(1319,68727262117971),(1321,9408947493954839863391),(1325,864776896871931929),(1326,436900846605959197),(1328,37783433390990833404936269),(1331,8560320698775009263749),(1334,563017031214735452),(1337,522469789684899860),(1339,9224480056518695886995),(1340,1040437078246555688),(1345,68727060865116),(1346,9445818464106941358256),(1347,4353927054535982473286),(1348,495453140528324678),(1349,563012082607030355),(1351,9298185943824139460677),(1352,9408884439714182652111),(1355,8523409190731657134287),(1356,1031445275377049801),(1358,1148555359034204353),(1359,16443228326),(1360,12953436317),(1361,9408965512753745240223),(1365,69827377668125),(1369,563003286043746333),(1372,1153027618217631889),(1373,1031444175731146949),(1374,77379554463064067738771616),(1375,5829873742162616893465),(1376,77380144799408473029337248),(1377,8523251537251001966679),(1382,132504104681649),(1384,127005539819679),(1388,8523849820),(1391,4685981958661636546633),(1392,56630687973449),(1394,572013784035156041),(1396,1080932637361348632),(1398,572025879736934494),(1404,131956697014313),(1405,572013783632502857),(1406,72543814219048257260617760),(1408,135255970693295),(1410,127006345150639),(1411,896281203341713490),(1415,56631627399206),(1417,1148550411634352305),(1419,8449599694789079015572),(1420,72846304040972138493051015),(1424,16980123822),(1428,9445881518900173586611),(1436,9445872513899338244253),(1437,1026930676807311390),(1438,972894631259168916),(1440,77380144799411771899838671),(1441,9408924968811891458255),(1443,348491185633614272747359012979740235178194),(1445,1148545463832322223),(1446,9003002018649834406021),(1447,332152148205239737023341769194789487059014),(1448,4169401060404647960601),(1450,37783101295547713162223652),(1451,3726656680789190877209),(1452,1148557007630377119),(1458,522470889196527684),(1459,1139528917520589001),(1461,9445881522747390746814),(1464,981897982156210240),(1465,74357129233564148096352388),(1468,135252682260627),(1469,572022030170808351),(1471,118210385412126),(1474,563003285440167968),(1475,69827377897573),(1478,563012082607071317),(1479,68727262117947),(1480,563003285440184340),(1481,1040453574143418569),(1484,963875880353570880),(1485,1040455223679312073),(1487,138552894587004),(1489,68725181653069),(1490,8228216236355917185054),(1496,139645896450142),(1499,77380661380308926490812592),(1501,9003002018100078477460),(1504,563017031416061997),(1505,108312969494662),(1506,3837359656632179695633),(1507,563007134804353069),(1509,12885426217),(1510,631425591586592153365460287678),(1511,60480052568102),(1512,572025878662856735),(1514,117658348593286),(1516,5111771402567281864138860839272596),(1517,981902929958609095),(1518,56630687899667),(1520,563003286044188704),(1528,522468140417458244),(1529,139103254085719),(1532,572025878662783005),(1534,572010485164277791),(1535,563003286043754525),(1536,122408425186410819356295234),(1537,4612194982366664065072),(1539,68174016315433),(1544,8275502924778873331428477901209631),(1545,35062833733974060490694733),(1555,7969930299079227113607),(1558,53198639737299335484866695),(1559,562996688168656921),(1560,4612154448320548937801),(1563,2150170653798176453410861072367660),(1566,563005484933226569),(1568,1148538315999994054),(1570,454914145603756037),(1571,5172623582532897679568863211782182),(1572,1076486768202145926),(1573,604182749218571719067553030340),(1574,14966915271),(1577,609136020865056176127402901638),(1578,1035942826683719814),(1579,9445872513900143747292),(1580,139104395731104),(1582,70125999545371894375547016),(1586,4612122915425703157785),(1587,68725651447828),(1588,508960090515644448),(1590,4353940564784773193801),(1591,1004356048922083357),(1592,122606351818844),(1601,4685981954811332124701),(1604,454914145604223049),(1605,572025878461734974),(1606,604181237950603200797040853126),(1609,572019281592836113),(1612,77380144799411771899830473),(1616,436900846605934617),(1617,8117540287063193264261),(1623,8560262142083443753095),(1625,1085493418036633764),(1626,1153061707239014572),(1627,9445881521099398504670),(1628,8781695141208057897161),(1630,9445881516150522241214),(1631,4899495977),(1635,8389607516),(1636,9335137996365679403184),(1637,9002984002601856114836),(1639,9335137996365948010660),(1642,572025879736934462),(1648,8449581680389965119635),(1651,1153061706366836926),(1653,138554573168844),(1656,8389361747),(1657,77380144857966263972503728),(1658,4990042282019735149658621567631494),(1662,72846340934460285912645768),(1664,1148557009375502556),(1667,572019281996005463),(1671,69827377872990),(1672,8523301078498788278405),(1674,1144046262788145329),(1675,127006345150630),(1676,5839167558),(1678,8255103046),(1679,495452590638293065),(1681,68725181227028),(1685,68725986992196),(1686,119860593524760),(1690,792726454291046533),(1699,117661570236615),(1701,68727664771125),(1703,77380144799411771899814089),(1704,77077913376036608720371869),(1709,4686035998004109107229),(1711,563003284634443793),(1712,64877293658143),(1713,9371909846632638414880),(1717,508963937866604583),(1720,1148555359906676908),(1722,69826371051551),(1723,563017031214342189),(1725,1022438075987951764),(1729,1008926177124515936),(1745,792726454156722311),(1747,1044962118283944007),(1749,1076477972109123721),(1750,1153061709118423233),(1752,77077839584549018143350918),(1754,1112516666678870180),(1757,71335183677927803335647252),(1758,4169401061504159588383),(1760,13355860100),(1761,68174016315416),(1765,4612208498112274735177),(1769,572025879736918108),(1770,8523849836),(1773,139101173350424),(1777,1148550411634647238),(1778,119688268305299409180672066),(1780,1376309),(1782,9335047910077265846336),(1783,436899746758778905),(1784,12885336088),(1789,77380144799408472895103136),(1796,563003285574426644),(1797,15033172009),(1798,1315888263718934526743289963345492793302065196),(1805,563005484463366173),(1808,85768417058849),(1809,77380144830927622167199917),(1810,69825498636373),(1813,702630267588354072),(1819,995412629462950021),(1820,140204712665279),(1822,1040457422299799716),(1823,1153060605781074065),(1826,77077913376038260135559344),(1827,1144040764491153513),(1840,62870046294216368882516103),(1852,7268539641978946379877),(1855,14161526950),(1861,15905841277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc01780df0039 0x28546ea8940803b 0xfdc1fc8d710afa 0x2401283970686) (w 0x187c31b863b0812 0x1b54224804f01aa 0x28042d981c30d9e 0x118c00e8d7b162e)) (q (w 0x126c300832f0df6 0x304036804b008a 0x1164072830e8013 0x12c6bd8b1707aa) (w 0x2419786010182 0x140ca8170803b 0xbe1b9867f0012 0xbc50080e50621))) (q (q (w 0x2400e80db01c6 0x26300832f0096 0x7608280bb0751 0x2bb2017c9cf0ebd) (w 0x36c1b540458a32 0x12e004888302f6 0x194c1a78a87090d 0x130c3da404f8a2e)) (q (w 0x2ce3b78cbc80db 0x107a060c52116f5 0x1944384820b1ad6 0x2f6c33481aa81ab) (w 0x39629f837e81b3 0x13e2082c643051d 0x103201cc039007a 0xe9406484590b36)))) (q (q (q (w 0x9dc0da80ab1046 0xcfc389825f00ba 0x1046d1403d8776 0x273c055818d048a) (w 0x97c19f803d06da 0x2ec189846e8227 0x24ea0a7c3a503ce 0x208c4b5800101e2)) (q (w 0xf740e881b5036e 0x181c13c818d048a 0x143c15f808482ab 0x193c1f28d711376) (w 0x20bc0d38259161e 0x5544e7874704ee 0x97c41888210c0e 0x2ba4416871304f2))) (q (q (w 0x53c416862b0c5a 0x1c6c35c871f0c3e 0x9e439e8b8f0e7e 0x1f4a042c4dd0dce) (w 0x17544b584cf00e6 0x47c04380011056 0x1fe4042881480e7 0x764467824f06ba)) (q (w 0x20e4412860700d2 0x64c6788ad91912 0x14bc18f408584f2 0x20940e285950632) (w 0x17f43038839105e 0x2a7c0e882bb05ca 0xd7413781af0472 0x13642638815078a))))) (q (q (q (q (w 0x20c4410808509ba 0x24ec07c86e50506 0x9e40c9801704be 0x20940db8d10810b) (w 0x53e41685eb12d6 0x5c407c80851045 0x24ec07b881701e2 0x8e469a4085903e)) (q (w 0x20dc1b78379035e 0x208c0c9814f010a 0x1cc49d80f901e2 0x20b440f827902e2) (w 0x1c129893a80e7 0x9da042c2790776 0x151412f8713079e 0x44e0898544829f))) (q (q (w 0x94c4148085106e 0xeec41180ed102e 0x5c413c8073104e 0x6bc0a74155903e) (w 0x3b440b815506ba 0x20a404288371046 0x5c413c83bb04a6 0x5560398827103e)) (q (w 0x205c08981b5029d 0x94c414815501e6 0x209c1dd8085106e 0x207c13c817100e6) (w 0x6d402081d480e7 0xbc49681f08227 0x764369861f0d32 0x7742dc8db50b6e)))) (q (q (q (w 0x208c15180310046 0x65430180af0226 0x5c40398341074a 0x9da017c81f04f2) (w 0x6bc0cf8d35042e 0x348c41b803186de 0x49c000893b0e32 0xbc12f817100de)) (q (w 0x9e41e280bb104e 0x97c018406f903e 0x18840d440318e32 0x24ec018883700e7) (w 0x1bc41689c90002 0x207c13c8171078a 0xc6413802f106a 0x1be093816b1391))) (q (q (w 0x344441b8a471049 0x6dc0cf819306f2 0x44e1d2882d106a 0x20520a7c28b04ed) (w 0x53c0d7835d00e6 0x20dc177882500d2 0x1c6412f819306f2 0x20bc12983a5105a)) (q (w 0x24ec07c80310226 0x20d40b888270002 0x207c13c802f00de 0x60c0dd88368063) (w 0xe94137882d010a 0xbc037883504be 0x207c13c8031067e 0x6340a7407382e2)))))) (q (q (q (q (q (w 0x2e1c41c89cf010b 0x5ac38b8041105a 0x17612f81b500ba 0xf44e780410109) (w 0xf60da825f0e26 0x14a43e68a2d02cd 0x1b8c6838a610a46 0xf441c86510e3a)) (q (w 0x1c41b805d105e 0x2ac07080f91052 0x20d4037803100e6 0x20840b88279005e) (w 0xf9a018c81f1062 0xf61ef865b0a52 0x135460086850745 0x1763d787b1098a))) (q (q (w 0x11e2037c2831b85 0x191c69a802713fa 0x1bac38e82cb136a 0x19c41b82d51072) (w 0x208c1d5882d0932 0x1ce07880f904e2 0xaec03989bf1051 0xb5441c82d3102e)) (q (w 0x20aa039c067106e 0x1c0c03980858256 0x205c16a88390576 0x1ce033883705a6) (w 0x20e2089ccd51069 0xcec0cf412b97a2 0x126454b86751896 0x143c296882908aa)))) (q (q (q (w 0x1c5c37d8839038a 0x17d412486a0829f 0x53c3bd8acd0c76 0x4ae41c812b1056) (w 0x115424c89e50ce9 0x1a9441484250e32 0x714327850f0a5a 0x2b3431d80091362)) (q (w 0x20bc08988390ef6 0x19c41b80730256 0xb2c20e82d3102e 0x44e16a88390576) (w 0x20bc3848085106d 0x1cc09581131072 0xb5420e82cb0576 0x19c41b82d3102e))) (q (q (w 0x2160f4882680e7 0x20e4033883700e6 0x1aec417411385aa 0x20d43a7864f0ca2) (w 0x4ae38188370e3a 0x884095867f01fd 0x180c6f4412b86e6 0x18ec4d8864f0d42)) (q (w 0xcf441b877b159a 0x107416a883900ce 0x44c41582bb0596 0x1afc232873c829f) (w 0xc243e582570076 0x1f343e889bb0d02 0x3354056874f03b6 0x71429785271b96))))) (q (q (q (q (w 0x21c0a788350bde 0x205c41888210e06 0x1bb438e81ef05a6 0x20942ce8837104e) (w 0xcf4089882b0256 0xb5441c806700e6 0x205201dc2bb083a 0x19fc07f83571c36)) (q (w 0x2e1c41a40ad904e 0x20aa056c82d015a 0x209c01d80ad03d2 0x20e4033883700e6) (w 0x19e018803b85aa 0x2052039c5db0a01 0x44e2b780ad89a2 0x32e2095c13d02de))) (q (q (w 0x215a077c3fd01de 0x1eba04dc27b0136 0x36c42e7414f879a 0xd8418e41558b9a) (w 0x59e0ec808282b7 0x5c60f18aab0029 0xe520bac1950105 0x65624a82010886)) (q (w 0x20d0c2f3023d 0x6a63eb87e10bda 0x6ae1b9867f0009 0x2d3a0ddc5f10001) (w 0x20e0c52907be 0x177400041c38bca 0x7665a38748839b 0x20a0edc4d70e7d)))) (q (q (q (w 0x1b4c1a541d583aa 0x1220eec54f1522 0x1d7c36b8de90346 0x339c6c141a38e1e) (w 0x1cb45898a850bee 0x198c38782d50ebe 0xb540d141e78ee2 0x79c2fe87710cc6)) (q (w 0x2d9c0fd8bda8347 0xf120f3c36308aa 0x7c605d88371a46 0x20aa0fbc49f0591) (w 0x51e501886d028e 0x54671081511055 0xbac0fdc2850061 0x1fe40ae880a8403))) (q (q (w 0x5640af882a82bb 0x18ac038863482b3 0x153c147415f8dc6 0xd341be420b8a92) (w 0x31b422787650206 0x1ab4235847114e6 0x40e38286e70bde 0xeb469682030fd9)) (q (w 0x26604c83a70766 0x23a111c6070105 0x5640ae408f886e 0x426388810882b3) (w 0x47a091c123023d 0x37c102415d8b02 0x10e3bd8042840b 0xcb2115c49f1579))))))) (q (q (q (q (q (q (w 0x127400d42498e22 0x95e5f0811e8037 0x314a12cc00907c1 0x5bc55c42698052) (w 0x8b6393822c82df 0x47a080c70b0201 0x97c283427b98ca 0xa6e38586768517)) (q (w 0xdda0b0c76f02c1 0xa4456429f8682 0xace18583f48547 0x281215cc7b7023d) (w 0xc0c14942bf8c22 0xb1e36082c68527 0x13a02ac4f100a9 0x1c3c0aa404f8e1a))) (q (q (w 0x2fe35880be82ab 0x7aa164c5d90975 0xd3c01e41eb899e 0x76637b81d8807b) (w 0xc5a165c6270a39 0x127c14642f38bd6 0x1b0c1af80bc851b 0x90404140bd8dae)) (q (w 0x90e12180828483 0x20a122c2450105 0x634041418f831e 0x8d611a8082831b) (w 0x20a125c24b0105 0x180c041424d849a 0xc0e2fc808285eb 0x20a182c6050105)))) (q (q (q (w 0x17fc04143098bfa 0x93e1278082862f 0x20a0e4c1c90105 0x8dc04142398472) (w 0x1ae0358082846f 0x20a032c0650105 0x18c041405f80be 0x64e0c9808280c7)) (q (w 0x20a0d7c1af0105 0x6dc04141b38366 0x6460c88082836f 0x20a0cbc1970105) (w 0x6d4041406980d2 0x7460e88082836b 0x20a0e7c1cf0105 0x654075408383ae))) (q (q (w 0x4e609c811e81d7 0x1fca0cac7070381 0x5d42dc41c19436 0x93404141d78682) (w 0xcb60db85ce863f 0xa1413f80050fc5 0xd16411833b890a 0xd3e3898b2904ed)) (q (w 0x7020ebc2f503ad 0x1c5c19641c19bc6 0xdc674585b6865b 0xdac331830d0b95) (w 0x2a821bbc7f30622 0xc241bb4379835e 0x93417f437786d6 0xdde387837686ff))))) (q (q (q (q (w 0x11dc5b98573078d 0xdac19f84550932 0x1c6414287e30616 0x11c21c8c7a51046) (w 0x5cc00a80c709ba 0xc6414287e30132 0x1f5c19d83910fc2 0x1e94411828703ae)) (q (w 0x561b5830b0622 0x10c16a81710fe5 0x1f8c1c887e1002a 0x208c1b58099050a) (w 0x1c6c66340158f4a 0xc445fe87f3081a 0x1e9419f80990566 0x21940a487e108aa))) (q (q (w 0x54451882301ee 0x75c45987d68087 0xdac04c833b050e 0x1e9441183110616) (w 0x10e02180151146 0x702063c0bb18cd 0x179430f8885061a 0xdac1a081d70b66)) (q (w 0x17543d283110616 0x21c45184cf0002 0x5c604c80430fee 0x38940e0c3770fe5) (w 0x1f5c0d485d9110a 0x404388a302e2 0x5c602187f708c6 0xc24188830d0659)))) (q (q (q (w 0x21d43f841a986d6 0xd2419382c908a2 0x86c43242b397ba 0xacc5728a491146) (w 0x30c41be809307b2 0x26424283010582 0xa143f185eb06d6 0x22141a487d70b2a)) (q (w 0x208c19d82870352 0x75a04cc0430fee 0xc443d28099050e 0x266411836b0616) (w 0x9fc142807511d9 0x10e078804283af 0x10c07e4025804a 0x273c0c781d48567))) (q (q (w 0x63c20e430180d2 0x23b2185c1d51a2e 0x1a4185812d825a 0xd842e786db0566) (w 0x7b2159c0fd0e32 0x2782186c2450472 0xcd42db4311836e 0x351c19643198c72)) (q (w 0x2a401f80a4864f 0x2960db8898807f 0x2a641b8007104d 0x360a19ac19703a1) (w 0x103c45143779882 0x38dc651439182f6 0x27ec1368d828733 0x442136c33f01c2)))))) (q (q (q (q (q (w 0x119c1cc8c4109d6 0x93e12781668223 0xc0c2cc819714cd 0x10041ed8394873f) (w 0x31046c18b670652 0x29b21d2c46708aa 0x102a05fc5dd017e 0x9845ec83610b36)) (q (w 0xfac1d7804b0276 0xe1c1d283630706 0x119c22a8711067e 0xca41c283768277) (w 0x1041c8436388ce 0xc2a09dc13b06c6 0x8d40d281ed04c6 0x6dc04181d50482))) (q (q (w 0x2fcc4a741a5862e 0xd8e12281d08617 0x20a1bbc1750751 0x6c21c2c1b70612) (w 0x117a0d8c627077a 0x17c61643878e26 0x74203cc24300f2 0x93a1c8c277042e)) (q (w 0x1ef461b424f80ca 0x19743a782d7134a 0xb5e38e87090b2a 0x1bbc31681850b4d) (w 0xe742488396874b 0xa2c14381ae874f 0x1c4439b829d0092 0x6bc14543a99056)))) (q (q (q (w 0xc6a145c29d0092 0x18f43a4836f0796 0x27218dc3370e4e 0xc6c1b78b710cd6) (w 0xeae17e80610e22 0x9f41d6c2f51b75 0x237415880cf03fa 0x18dc2a484e916d6)) (q (w 0x34046f68841097e 0x7f61d582fd00c2 0x7260e483870619 0xbd41d686a90322) (w 0xf2c46e80cf04fa 0x18dc0fe8b7100fa 0x34046f68841097e 0x7f61d582fd00c2))) (q (q (w 0xac61118069074d 0x1cc4ea899b0c65 0x129c0a043a78b2a 0x274542822f176e) (w 0x93433183090bee 0x50435343ab81fa 0x1cc4ac41418cd2 0x1ce48f861f0c72)) (q (w 0x1221d6c18d03a1 0x8bc542866b04fe 0x93425382490282 0x50623183ab01fa) (w 0x1aa41e982b1173d 0x934711842d059a 0x15243968dac8563 0x8ba1d9c46301fa))))) (q (q (q (q (w 0x118c07e83b30562 0x5060a0824d176e 0xac62a7829d0599 0x10d4352866b0091) (w 0x8bc0398bc51022 0x247c4b1824d0562 0x9fc23180fd0492 0xbd41118a8f094e)) (q (w 0x118c1d581410baa 0x19ac0d7834e80e7 0xc240d988888283 0x152408289908367) (w 0x41603f822d0542 0x20cc150849303b1 0x41422a8727021a 0x440098014820b))) (q (q (w 0x5627a84e5001a 0x4361d384c917e1 0x18fa0ecc53d1681 0x199c0d982390b26) (w 0x217446e41b38612 0x18ec12286a8845b 0x5d42db422f85ea 0x151c67a424585ea)) (q (w 0xd52150c7110a7e 0xd3458741e183c2 0x241c4cd82890072 0x239c51088e30b2a) (w 0x236c2f187050dda 0x2aec31c82448073 0x39145138214848b 0xfe415042158cc6)))) (q (q (q (w 0x115424c86750ec6 0x25c14742898a7e 0x15dc59e4097847a 0x90407d82ff001e) (w 0x7b45518761153a 0x14c36b826504c6 0x25c387831113ce 0x3404c409785aa)) (q (w 0x37ec006c0130022 0x4624c8ac10122 0x163c2c584e3011d 0x14e40064013893e) (w 0x4e11580130a86 0x1d8c1b086d70569 0x14fc16a84ad153a 0x43c04f40918e22))) (q (q (w 0x8944ce8229014e 0x64c137409f8c9e 0x89613f803081f7 0x273c13b81af06dd) (w 0x894114c25f0556 0x2372115c7830e26 0x104c6f7423d9732 0x207c4308263899e)) (q (w 0x23b446e88db11d6 0xaae07b837503f6 0x37415ac2551099 0x253c177894506ee) (w 0x251c489894d1056 0xdd407c82ab124a 0x8f2115c22b044a 0x8ae0c0822b0402)))))))) (q (q (q (q (q (q (q (w 0x1b543658c49092d 0xaae38887610ec6 0x5d414f83131a55 0xc6c006429f85ea) (w 0x1da438880610492 0x2dc42538248859b 0x238c5b283a70772 0x1da403081fd1442)) (q (w 0x235c115867f0e6a 0x178c11e87050dce 0x7ec46d88dd11ca 0x133c063829e83fb) (w 0x207c01c8225018f 0x23940fe88ed099e 0xe611581fb11ba 0xe40fec1fb11c1))) (q (q (w 0x8ae1a885c08073 0x7c607c81f106ed 0x29c03d808b051d 0x1dac1ba403f807e) (w 0x3e406e83768117 0xbbc12a88e31082 0x23ac40f808b11da 0xe40fd853511ca)) (q (w 0x7ec46d408b844a 0x2d2045c8450116 0x9fc0724015802a 0x9540f040a78a6a) (w 0x29c476816104fe 0x7ec46e8535103e 0x348a01cc0390116 0x4ac0bc408b819e)))) (q (q (q (w 0x9fc41b88d9054e 0x20aa053c1290826 0x20d205ac94f0406 0x205a053c27f014e) (w 0x21e2067c83716b2 0x31ba072c2a701ee 0x21e441d883302a6 0x4ae388828a8253)) (q (w 0x29c06780e50251 0x216c42340a78256 0x219c41982a70a1e 0x2d407b80a7123e) (w 0x6bc0e740a78072 0x1e94550819700ca 0x5143fc80f10496 0x22cc41a8815105a))) (q (q (w 0x22c07c84cf04fe 0x288a067c1f30e6e 0x133c20980c50206 0x21b44338877077e) (w 0x120c32480cf102e 0x20bc1318870818b 0x3144a38961122e 0x29c01c80f70256)) (q (w 0x31617e8836814f 0x9fc3b882cd00e5 0x154c1554073818a 0x50455040cf85b6) (w 0x3963b8881505aa 0x20b2081c08b04fe 0xb54155412983e2 0x7863b88be10a1e))))) (q (q (q (q (w 0x7840a481530715 0x40c39a88b30252 0x129c0398771019e 0x19fc1088039014e) (w 0xe41d48039014e 0x29e42e883680e7 0x14c40a40cf84fe 0x1c44067808b04fe)) (q (w 0x33e01c80730256 0x316062808b01c9 0x40e01c80cf04fe 0x33c08182670071) (w 0x4ac09880730a7e 0x409040738072 0x251c2f18912819f 0x443580cb03fe))) (q (q (w 0x1cc01c82eb0656 0x21c09840cb8262 0x1cc01c80cb038e 0x32e389828a80e7) (w 0x32ca01cc03900e6 0x14e4123845b0392 0x8bc4e786d10166 0x8a2039c4370ede)) (q (w 0x40e4b980b38e22 0x166c006825f0671 0x1843b482590636 0x622090c711066e) (w 0x59c4cf8b55188a 0x32d40f7818d0486 0x2f84608850f0f3e 0x133c0a2880500d6)))) (q (q (q (w 0x19fc05988ed0f06 0x52412f88d706e6 0x62647080f710c2 0xe5c07880690675) (w 0xc4c3f782c90686 0x2e8c28f8d2b0f9a 0x2e145f088e3080a 0x88c09088ed018e)) (q (w 0x524260818911d6 0x3e407b8861103e 0x7ec46b88e511c2 0xe41b9874b0c92) (w 0x8f2063c001044a 0x406381899276 0x193c4ff831c818f 0x69c5878bcf0686))) (q (q (w 0x20bc12f806704ee 0x4a629f87110252 0xf540e586790299 0x9dc0d7853f060a) (w 0xe20a6c25f0e22 0x89406380b30252 0x53410b81668253 0x5c40c98069060a)) (q (w 0xd720a6c0f901e2 0xaa42268d711602 0x4a206ec25f01ba 0x13745454129850a) (w 0x64c06e8841185e 0x53440f834511c6 0x1c441b980f901e2 0x4a4476867f0a7e)))))) (q (q (q (q (q (w 0xe406382250166 0x5c611280b28253 0x37040de824f02ed 0x10dc1118a2907a2) (w 0x584078818d045e 0x326400d80f901ee 0x14fc41a84370ede 0xe41128171093a)) (q (w 0xd140c980dc837b 0x215438880f901e2 0x14fc1b9897304aa 0x139c06c800c81bb) (w 0x1dbc64c849d09ee 0x93c1a240d98a7e 0x5840788177031a 0x6c06c80f901ee))) (q (q (w 0x374111801b8ede 0xdcc0948171037a 0x62406382250072 0xbc09380c78002) (w 0x376142898881b3 0x2e42094c28501b1 0x2ec0b0c4cf149e 0x2384476819906ee)) (q (w 0x37409081290313 0x1b9c112803901b2 0x5343cc40d9818e 0x175411283730036) (w 0x6e06c8039018e 0x8940fd82910311 0x36600d80c70dce 0x176449f8073126d)))) (q (q (q (w 0x36404382510bba 0x6e01c80c70036 0x1ce1388217039d 0x20a00dc01b1089) (w 0x227c3af8235043e 0x31e3b687271c72 0x1fc0848b390019 0x24d203fc76d0e4e)) (q (w 0x58206cc947039a 0x194c11540dd8dce 0x189c47986b70f0a 0x34ac3db873f0e7a) (w 0x37406180d1099e 0x2c41788370e0a 0x1fc13f859d0dce 0x1ac1bc808280ff))) (q (q (w 0x1fc39b40c38496 0x1ac0bc407f86e6 0x1c4c5ac88d9018e 0x22c41b40c7860a) (w 0x31c13f80d1902a 0x1fe01c801b00fe 0x1fc063c27f024d 0x20b45c6883680ff)) (q (w 0x37639b82a704fe 0x1db441980e718dd 0x48613f881501a2 0x484426808b0169) (w 0xdcc005807f01ba 0x24203fc01b0072 0x1fc3b984ad06b6 0x33c03fc01b0072))))) (q (q (q (q (w 0x24e409181268123 0x2c06c80910bba 0x1fc01c83730036 0x2d604381c68123) (w 0x32c00d807f0122 0x76a03fc1310036 0x1fc06540918c42 0x8bc3aa407f8036)) (q (w 0x95c5c2850f080a 0x44b5882b0ee2 0xbac062832b01fa 0xbfc09e87130742) (w 0x1fc126877105aa 0xdcc07f827f0036 0x6c03f867f0072 0x6c03f81ab0262))) (q (q (w 0x17bc11e401b8072 0x207a01cc8db11d6 0x874187407f819a 0xd840ad827308ba) (w 0x32062c49d1736 0x1b4c10a8a910862 0xa643b7853f196e 0x6c17d81148197)) (q (w 0xb8c41640cd844a 0xc0c13f8825106a 0x9040c781d0819f 0x33c2de867100a2) (w 0x2a7c73f86db0382 0x6dc18880f901e2 0x89400d874b05aa 0xcb2066c737019a)))) (q (q (q (w 0xd84067c3110db6 0x89400d80cd062e 0x1b6c1528050819b 0xc444f38a9f1cfe) (w 0x3f43b682d5036e 0x36606682250036 0x449b81571221 0x55206ec5d50606)) (q (w 0x6dc0678121809a 0x10f2091c3110db6 0x6c09185d501ba 0x90404140dd844a) (w 0x19c40e0805100d2 0x1b6c13285bd06ca 0xc440678a9f1cfe 0x37418b82d5036e))) (q (q (w 0x89400d874b099e 0x175450b832c819f 0x24d418880010db6 0x334112801b019e) (w 0x77400640cd81b2 0x2763318771013a 0x15a438d850f0695 0x27407e84cf0e72)) (q (w 0x2a1444384050c3e 0xc240d185f70d42 0x33412687710cc6 0x27611286e70036) (w 0x2d418886d71539 0x27600d8225013a 0x2092062c3170189 0x26a066c8350bde))))))) (q (q (q (q (q (q (w 0x247c4e78b510552 0x345c41b88ed129e 0x6c12f81b70166 0x2ca04dc09d0206) (w 0x3e415940cf813a 0x26c18b80cf036e 0xf4c675409b8036 0x5d41a085b50b72)) (q (w 0x238a067c5990606 0x3660fd88db05c6 0xad406c825510a9 0x345c4e780670552) (w 0x6c12f81b702d6 0x70204dc09b013a 0x3c407c8d170602 0x26c18b825f036e))) (q (q (w 0x26e04e801b0e96 0x3e40e081930721 0xc2412f81b701e2 0x6c387874b0136) (w 0x1a40e0409b813a 0x80401c40d980c6 0x273c0c683908073 0x1c3c12f81b71a2e)) (q (w 0x27400d8039062e 0x2f541af40398136 0x273c173804d0d8a 0x6dc68b85d10b9a) (w 0x198c04e870f04be 0xe404d801b0612 0x13612f83108073 0xe600d809d0072)))) (q (q (q (w 0x1dac19b89030029 0x4b400ac53f0e1e 0x26e00d809d0072 0x27401c8015019d) (w 0x8c442a40158036 0xaa412a8847109e 0x6dc68b89cf00ce 0x27400a80c504be)) (q (w 0x5604d801b0072 0x5404dc93b0a69 0x26a00ac039010e 0x5418480cb010e) (w 0x27402680390036 0xe609880158036 0x166418181210b61 0x54422409b836e))) (q (q (w 0x13446e409d85d6 0x5400d8039013a 0x273c18683ac802b 0x97c0db8d1705be) (w 0x9f400a401b8612 0x13614180148073 0x27600a8039180e 0x19c4f081a7188d)) (q (w 0x1c44143882f04be 0x3165e584cf0be2 0x20b40a1838d1029 0x3dc0cf8b8d102e) (w 0x13406240cf84be 0x31600a8039013a 0x143c2b58287019d 0x133c00a8039018a))))) (q (q (q (q (w 0x2e3441640c5813a 0xe404e80c502d6 0x5204ec015050e 0x5408b809d1c16) (w 0x2740cd8014813b 0x2740dd8388813b 0x5ac4b040c5802a 0x24fc00085e515f2)) (q (w 0x5401c809d018a 0x31608b8014813b 0x27604e83690029 0x33e13e8c070029) (w 0x17b44a3816b1289 0x220446d40dd8bca 0xaa081c1e511c6 0xa1c40f826718e2))) (q (q (w 0xe4267809d002a 0x33e06780148073 0x134067803911c1 0x48401c83a88243) (w 0xcaa01cc04d019e 0x400a80390506 0x1201cc015022e 0x40c067c8e504fa)) (q (w 0x17942ea809d0cfe 0x40e00a85ed0be6 0x542f985e5019d 0x4e2067c09d0cfe) (w 0x143c28b8bcd0e36 0x6846f18343090e 0x79447088e3099e 0x2dc225811f0baa)))) (q (q (q (w 0x378c28d8b068243 0xb9c47088e310c2 0x1b9c15c812103ca 0x542f685f30baa) (w 0x40c195844b0e0e 0xe402680cf013a 0x5600a8369018a 0xe602f806506d5)) (q (w 0x2d9c10581e7092d 0x13624d84550e22 0xfac1b580630729 0x1004207805907b6) (w 0xca424d845502f6 0xd7c65a405f851e 0x9fc12f833f01c2 0x52451184d71082))) (q (q (w 0x1e0c47680f710c2 0x236c00a881f02e2 0x3160fd88e111d6 0x2e9440f814915f9) (w 0x7ec47080c50a1e 0x89402f40c58e96 0x119c02687830212 0x32062c015018a)) (q (w 0x1f403080f509d2 0x97c07d40618e22 0xcfc05580cf833e 0x31424c85471be2) (w 0x383207ac01508aa 0x300c1d28c6d079a 0xba441685950c42 0x130c26b881501be)))))) (q (q (q (q (q (w 0x104c41084bf09a6 0x2a840d7838e8207 0x1fe440a8065013e 0x15bc0a2813d0286) (w 0xdac07b88170206 0x192407c82d501e2 0x3d441988370906 0x104c0c0882f0e0a)) (q (w 0x5441288351056 0x27c3b98288813f 0x3d4388801505aa 0x8d4167868e813f) (w 0x27c14541038482 0x27e13f871101ea 0x27c19f83af019d 0x31424c85470cea))) (q (q (w 0x3d600a84550e22 0x27e07a809f0255 0x69c41683050105 0x205426b8c47017e) (w 0x13408a827f105e 0x115424b83430206 0x2c034873705aa 0xe6401480c506e6)) (q (w 0x126c2338711033e 0x2fe0638015013e 0xfac396859b025d 0xcfc0bd805f0096) (w 0x1344008497017e 0x27c014849b08ce 0x13600a84550e22 0x1a4182819702cd)))) (q (q (q (w 0x246048882c80bf 0x20d441b8a831059 0x9c5dd84bf04fe 0x9040c781cf0046) (w 0x1b6c1cf867100a2 0xc440cf838f153e 0x115411282d505f6 0x14600a804d036e)) (q (w 0x3c40d480e3019d 0x14404fc33f01f2 0x2f6a026c015009a 0xe6408883eb138e) (w 0x2f62028c4670936 0x18408a40bf8816 0x36b2030c015009a 0x207c3b880e505e2))) (q (q (w 0x18413c827f0dd2 0xea41124061809a 0x64c5cf406180c2 0x97c19f808d04de) (w 0x38c07d408d81f2 0x97c07c80f10132 0x18600a8061067e 0x28a063c3090195)) (q (w 0x5dc20b807700ca 0xb9c16a830d045e 0xb1c00882df139e 0x3154010876f0512) (w 0x13cc38886750a8e 0x115406382a11686 0x322008c4990052 0x13cc00882b1075e))))) (q (q (q (q (w 0xa843348b430eba 0x12642a38675018e 0x134030876f0052 0x4600a84550e22) (w 0xa1c037402184fa 0x2092026c0210022 0x166c05f4061850e 0x1441d7838304c2)) (q (w 0x200424b83eb0096 0x1c4424d8b9302f6 0x205a025c33f08aa 0x3dc41a881505da) (w 0x134018826703c6 0x18400882870042 0x5402687350096 0x42010c0210022))) (q (q (w 0x42010c0211c16 0x412008c021022e 0x5403e82250eda 0x442a78549001a) (w 0x20d2010c27f106e 0x20ac40b881f1b7a 0x84059808c8097 0x14fc1d44021802a)) (q (w 0x3c408c404d8022 0x4f40a587f900f6 0x16408e8c69102e 0x152400685530a1e) (w 0x20d407c80110a9e 0x2acc40a4061802a 0x154c287881700c2 0x14fc41580210022)))) (q (q (q (w 0x11e2030c27f0022 0x1be02c811d0926 0x4f413f8bff01c9 0x89412681b9009a) (w 0x84008850f00c2 0x14fc04f80c48043 0x13600a80110042 0x3c405e80e30131)) (q (w 0x10343ad87570282 0x91407c801b0b36 0x15240068455009a 0x8419f80110a9e) (w 0x84095401b802a 0x8613e801b8036 0x14fc28782870095 0x12e00d80110aa6))) (q (q (w 0x10a424980ab1995 0x153c2a4800d08aa 0x44010804b067e 0x12e00d8287002a) (w 0xc42b584d70411 0x1f401088370a1e 0x153c2a4800d0096 0x207a025c0150022)) (q (w 0x12c0a381430412 0x154c29f8021102e 0x20ac00d82870022 0x6c14380110a7e) (w 0x20dc5b388248037 0x152400680150043 0x12e00d80110a9e 0x2a6418283db0739))))))))) (q (q (q (q (q (q (q (q (w 0x205403480910936 0x14fc07c806f033e 0x2094194800b0e6a 0x3400d82250096) (w 0x54008854f0a92 0x1440bc81b88017 0x10b4254839300d6 0x2094111849b0652)) (q (w 0x54112800b049a 0x152400685530a7e 0x9f400d80110a9e 0xfac1ed8c268017) (w 0x103c20080e10156 0x5ec5b383291996 0x2c19f88250936 0x3429f801508aa))) (q (q (w 0x6c008854f0a92 0x236a025c27f0017 0x4ac00d800b050a 0x2e00582870096) (w 0xf6c1f58c270131 0x332c200840f01c2 0x126c0bd8b670652 0x1154025833f0016)) (q (w 0x1524006853f002a 0x1cdc005c0110a9e 0x4ea025c0110a7e 0x244c24d804b04da) (w 0x14fc2a7801b0016 0x34a005c0150022 0x20e463480118a42 0x9fc41288350016)))) (q (q (q (w 0x12e00588388037 0xa9c41b404d8022 0x7ac13c881f00a3 0x15b42b58415080e) (w 0x19fc005804d1762 0x12c38188210036 0x1360f9827f104e 0x38fa030c71d1a95)) (q (w 0x205c40f87f90eee 0x158c13c8061106e 0x12c2908113082a 0x2052030c01b009a) (w 0x9fc026806114ba 0xcc46d40618262 0x22c48f827900df 0x134030890f108e))) (q (q (w 0x6e005801b0cfe 0x13640f84cf00a1 0x1861538ad9106d 0x12c13c881f009a) (w 0x13613f882704fe 0x2c42c81531071 0x46026801b0022 0x34440f8c591069)) (q (w 0x9e405685690826 0x4400d804d027a 0x3dc41d4011904a 0x6c008814902a6) (w 0x54c4134011809a 0x6c02680111092 0x238426788ec8023 0x8dc09b401b91ba))))) (q (q (q (q (w 0x25cc267892e809b 0x1f64e9882680ef 0x126c3ec8b4d07f5 0x262045c6f708aa) (w 0x345419a408d873e 0x3c42e683670132 0x16640db832d037e 0x27e18180918e32)) (q (w 0x32051ce2b104d 0x192a056c4fd09d6 0xc1402f85b7033a 0x2f60cb83b68167) (w 0x1a40b38bc319f9 0x20205fc2230132 0xd41ce85b70872 0xc140348333032e))) (q (q (w 0x33245ed82a2806b 0x20624e87750162 0x184c2e68673064d 0x16641818717036e) (w 0x2c1402f817c8163 0xfbc30982d1046a 0x1c5c0db83170b32 0x322c080809480bf)) (q (w 0x120204ac5231ac2 0x19bc02c40c58d86 0x26e13e809a80b3 0xc4413280d90349) (w 0x96c19640c78e96 0x32e38b81b70612 0x175c0608bc10cb9 0x2842067c6ef0e3a)))) (q (q (q (w 0x1a3434582f90ca6 0x4e3b9801281b3 0x396292810b0961 0xccc0cb8c5d0165) (w 0x43c11340f5860a 0x7b411b804d007e 0x2240b182e1020e 0x3201fc16300f2)) (q (w 0x3cc04c404d8846 0x18c04c407981da 0x174c059406380d2 0x2641a18333032e) (w 0x1ac07980ed091a 0x315c3698cce80d7 0x2dc11681328113 0x2094004882c8167))) (q (q (w 0x3ee20d8568816f 0x1df204fc09f0161 0x1fe440a816f054e 0x20a40698c931906) (w 0x20d440f803b1586 0x9fc0db88391056 0x2c613f882f04f2 0x205c64980c1003d)) (q (w 0x9e4328883101ee 0x2c44bc80d51052 0x20ac41c84130e06 0xdcc13f80cd106a) (w 0x47423d401f84fa 0xc4407986c90dba 0xfc08e80c48163 0x258a01fca35179a)))))) (q (q (q (q (q (w 0x3cc08e40c58aea 0x16401f40d588f2 0xf24730403f8ec6 0x16603d80d50132) (w 0x1ee1a484031309 0x20bc25280b1103d 0x31a428d8817097e 0x104c2b784d7102a)) (q (w 0x20a40548373106a 0x7c04e84630016 0x2c613c827f1056 0x193c2868c4d071d) (w 0x20b436d86210d0e 0x26c03381b70622 0x20ac41a8413103e 0x20a404e84630152))) (q (q (w 0xdcc066801f0016 0x3204dc27f105e 0x1554056820500b2 0x6dc0768039007e) (w 0x5643c18a3500ce 0x26c1758151028e 0x1c25280b1027a 0x7c0058829013a)) (q (w 0xe613f882f06e6 0xe201fc4c30f59 0x2f1c0a7403984fa 0xb0c3e0820d0596) (w 0x643e887cd01b2 0x34740d8401986fa 0x13c1a485df0032 0x1c1c054803f0072)))) (q (q (q (w 0x20c441588290826 0x9fc41080cd106a 0x7c04e800b08c6 0x217446f401986e6) (w 0xe61168930803f 0x250201fc1af04ed 0x1dcc04b401f803e 0x14e389805280b3)) (q (w 0x20b204bc6bd0581 0x1d2c04f809b970e 0x29c417883506e6 0x27204fc27f0032) (w 0x20bc04f883900b2 0x9fc018827f0032 0x205c6bb823e80b3 0x2bb438e8cd514c2))) (q (q (w 0x194411280a701ee 0x64414800b1072 0x16441888351042 0xdcc13f80cd0dd2) (w 0xdcc0668ade813f 0x27c13f8059106a 0x207c3b9807a815b 0x19c1b980cd0032)) (q (w 0x2b441c809f00b2 0x6613e827904fe 0x9202cc32b1285 0x93418f81d101f2) (w 0x144a012c1b70612 0xc24289409f836e 0x2b647288e114f2 0x20bc4148025103d))))) (q (q (q (q (w 0x2c613c801904fe 0x345c0658dab0b79 0xc240db803b070a 0x120c065c81f049a) (w 0xdcc00c827f105e 0x172058c2790162 0x2c840608815040e 0x3dc0738817054e)) (q (w 0x20dc05387771056 0x2c438288311042 0x207c414800b1072 0x18202ec01904fe) (w 0x3042908d0f008e 0x2fe440a80f7102e 0x207c00588391042 0x186058870504fe))) (q (q (w 0x764006867d19e5 0x126413484bf0c3e 0x209c15b8ad91baa 0x20ac1ab877b01a2) (w 0x20e405885bf00c2 0x1cd400c824d0016 0x9fc40f80f90e32 0x9e413f882900ba)) (q (w 0x2c843368054801b 0x18dc18c80890d42 0x60c0c2882d05ea 0x643bb824d04fe) (w 0x73c05d8c8c80ab 0x1ad403284bf04d6 0x14840bc81af0ad6 0x3c404c82a71642)))) (q (q (q (w 0xdfc07c80e701a6 0x15401d871901ee 0x20ac00884550dee 0x1ba441b80a70eee) (w 0x20a4005883906e6 0x9fc40f824d001a 0x16541d240118032 0x59c013837080ab)) (q (w 0x15441682f5032e 0x4407c80f10132 0x178c00c881f049a 0x20a400588390162) (w 0x3613c800d04fe 0x20ac0d6877b06fd 0x261401d8ae50a5a 0x207c058800d0032))) (q (q (w 0xec03d401184fe 0x6400888390ee2 0x207c05885e3001a 0x3613e827904fe) (w 0x464a2885d12b1 0x1a1a00cc01f1269 0x7e37486231826 0x125c1cd845d00c5)) (q (w 0x12745cd808f026a 0x9e1b083170e2a 0xee1cf83590131 0x31c1c38b4b03d9) (w 0x13202ec1b7062e 0x1c01c404d885e 0x18605c8019010e 0x2a8403181af0105))))))) (q (q (q (q (q (q (w 0x64471e406581da 0x20e00a893280f7 0xe49a800311bd 0x237a044c0ff11b5) (w 0x15c2013c8e5004e 0x29846bb8353047e 0x19fc32885dd19aa 0xffa058c71d0dd2)) (q (w 0x265205cc5290d66 0x30613f86e90146 0x1dec0b9844103bd 0x20e40608279103e) (w 0x10dc24e80290016 0x3413f8825106a 0xb1414a82d68183 0x1546ea81c50c56))) (q (q (w 0x1ba4012882f12d6 0x148438e88311042 0x2c41c882b102e 0x9fc4128009016e) (w 0x207c0608835001a 0x21407b827f04f2 0x304415800b1072 0x3dc414402584fe)) (q (w 0x94414405584fe 0xcc40f402584fe 0x20dc006800b04f2 0x9613f8829004a) (w 0x67c01a8dd31059 0x3a411280a709ba 0x2094014849d104e 0x20a40058839001a)))) (q (q (q (w 0x9fc40a80250cfe 0xc142cc80ee8067 0x2e1c058882d105e 0x126c012867f1062) (w 0x209c22a800d104a 0xcc415852110b6 0x2c41c8055102e 0xd613f8829102a)) (q (w 0xe5424b804d01d5 0x13a4034833117b6 0x19fc38c808b033e 0x1154412849b004a) (w 0x209c01a8021106e 0xcc415852110b6 0x2c41c8055102e 0x3413f8829102a))) (q (q (w 0x217407a809a8043 0x2c41c849d014e 0x9433f819f00d2 0x9fc4128829044a) (w 0x2440d24033801a 0x14201ac00b062e 0x20a4005883915da 0x20ac2908035105e)) (q (w 0x8940cf80690066 0x19fc0108055102e 0x20a40058839004a 0x86006827f104a) (w 0x33f458c83310131 0x9624f822300c6 0x2054354861f03b5 0xce0b28d51080a))))) (q (q (q (q (w 0x13bc657803b0519 0x168c37d8a0b011e 0x1c24f8599065e 0xc5c01084830442) (w 0xd6006827f104a 0x1c42b4864f14a5 0xa4c2698411003e 0x8cc2d383c3030e)) (q (w 0x3437485950c42 0x1c4c13f80671062 0x1a406f80bc803f 0x1fe42bf881700f2) (w 0x47c054403b8186 0x49c01a89c8809b 0x89400680ff0cfe 0x2de4031405184fe))) (q (q (w 0x1560d28717036e 0x19fc0338825006a 0x9fc112800d01fe 0x1a63748e78806b) (w 0x12fc23c800f17a9 0x19fc029849f0e7e 0x1884034801302da 0xd4417822501fe)) (q (w 0x134241822100a2 0x3413f88250042 0x3407f8b871072 0x20ac010804d044a) (w 0x2bc670400f84fe 0x168c047839d00c6 0x3c4168305065e 0x20944158221093e)))) (q (q (q (w 0x9fc0108483001a 0x209402a896a801f 0x9fc0338225001a 0x1f44ca88388027) (w 0x1ba40098009002a 0x34412800f0e6a 0x4e13f8021009a 0x894063809f1071)) (q (w 0x209c004800f0446 0x209401080130002 0x205a01ac00d04fe 0x205426180cf00ca) (w 0x1c745fc8ad90642 0x209411188210a32 0x2dc0268225049a 0x4c0068001104e))) (q (q (w 0x8400787070dd2 0xd613f8035105e 0x88c3b880330371 0x240268225049a) (w 0x9fc4128001104e 0x840078013001a 0x2401a88388013 0x1ec02e400984fe)) (q (w 0x49c4e4805f002a 0x9fc112800d104a 0xfbc04640138012 0x20e436d8265018e) (w 0x1c5c0db809f04ee 0x8940068825062e 0x9fc000882700ce 0xce010800f0026)))))) (q (q (q (q (q (w 0x142c3fc806b102d 0x205426b841919e2 0x3441283050e6a 0x11441c801f105a) (w 0x134019882f009e 0x2441a800f0e0e 0x9fc01080130002 0x89439a803a806b)) (q (w 0x7c416832f060a 0x20bc02780451072 0x20d4007804d0066 0x4c00088270012) (w 0x3413f88250042 0x1972004c27d006a 0xa2a006cd1f15f6 0x23b414381d70e32))) (q (q (w 0x3e00488370402 0xddc21f80db0131 0x4e004825f01f2 0xcbc1828db50721) (w 0x7e004825f02ea 0xc2010c00900ad 0xce004800f1bb6 0xce01982870025)) (q (w 0xcc49d80570f45 0x24231800f000e 0xafc1f18194801f 0x2b6407084bf0986) (w 0xa6c2eb8321102a 0x1b8c38e851907e2 0x132c07240338012 0x36c137403588a2)))) (q (q (q (w 0x240f1403b84c2 0xee004803a808b 0x7a027c4df1435 0xddc41280ab036a) (w 0x261415f40518012 0x15ac192829b0986 0x1b8c28c85d70642 0x1e9c39d40538e3a)) (q (w 0x347435e8cf107d2 0xd2457080371512 0x20bc43580ab130a 0x3c371816b06ee) (w 0x1441b987071042 0x14600480131052 0x20a412f843f04a5 0x286441140558012))) (q (q (w 0xfc441c84290a16 0xc40f1881509ae 0x45c12f882b087e 0x24007805100aa) (w 0x6d402081d4801f 0x156079886080a3 0xd40c582c508d1 0x73a01ac71d137e)) (q (w 0x12402bc041046a 0x17600481b502ea 0x4fc57080970039 0x236c47288d700aa) (w 0x7c02e884111be 0x10fc0708099036a 0x5ac12f801306ee 0xa1c0ba803b050a))))) (q (q (q (q (w 0x4e0048341001e 0x17541a380510131 0xa1c0ba803b0026 0x3e0048341001e) (w 0xa72009c00904dd 0x24070401d8012 0x15600480da803f 0xcfa02ec00901c5)) (q (w 0x2412f405f8012 0x1a6004829680cb 0x122035c0090559 0x241af40498012) (w 0x1ee004836c80e3 0x32203ec00906dd 0x241c040858012 0x236004835c8117))) (q (q (w 0xe32015c0090055 0x246e1408f8012 0x25e00482d88123 0xcf204dc0090629) (w 0x2430b409f8012 0x2ae00480aa8153 0x1d2057c00902d5 0x240e940758012)) (q (w 0x1600480048163 0x5d205bc00901ad 0x240c940bd8012 0x30e004818c8183) (w 0xa2a063c00906ed 0x2406e40c98012 0x336043893e8013 0x20e2067c0151285)))) (q (q (q (w 0x5411d40d1802a 0x356007882681a7 0xbd403e81af0721 0x23c05b809881af) (w 0x742047c0c700ca 0x2de1268049035e 0x3c49788dd05ea 0x23b206cc201017a)) (q (w 0x19406488eb01ae 0x3f206bc201017a 0x47c06b87191366 0x35e06c8201001e) (w 0x3240478445103d 0x364100871901f2 0x2b9400240db81ae 0x207c415882f01a2))) (q (q (w 0x376057800f1052 0x296c00a815d11dd 0x23c06c800f01ba 0x238406d88df00a2) (w 0x80405e82f5016e 0x24fc03b899280a3 0x2ec0078051129a 0x35c3768735018e)) (q (w 0x14d2028c0db01b2 0x2f400782f5016e 0x33402880db0402 0x14606c80db00a2) (w 0x9dc0cf802300e5 0x8e38c8065035e 0x8c03e825511d9 0x23c40f88dd1082)))))))) (q (q (q (q (q (q (w 0x3c38c80f90192 0x14433f80c7017a 0x8414840238402 0x1de0118201001e) (w 0x8d40d782f7039d 0x2f400788dd0092 0x2b62047c201018e 0x2de46f894304ea)) (q (w 0x2dc0e68e09128d 0x19fc007809c816f 0x2bc05b409d80a2 0x80402880c70176) (w 0x3c011807701fa 0x14d2028c09d011e 0x8040078051016a 0xa0c011c08f0046))) (q (q (w 0x2bc0e1882e80a3 0x7a441b40778046 0x14440f882b0042 0x28c56c408f81aa) (w 0x207c41a80a706ae 0x276028800f011e 0x2984314823f0c39 0x335438e8dd5034e)) (q (w 0x178432886e704ee 0x20bc40b809f014e 0x1c6404e808f103e 0x2bc03288290c92) (w 0x35441080510046 0x1de03b80d480a3 0x142007c00f01a1 0x1dc414800f01ee)))) (q (q (q (w 0x3c1438022801f 0x15402e8098801f 0x17406080128047 0x3e4021805180be) (w 0x237c5e5805d80ca 0x28203bc1fb11ba 0x3dc03588610036 0x2dfa00dc8e108c6)) (q (w 0x6c4208ca10a42 0x1dc0fd88e1103e 0x1c64064401b92be 0x242047c01b00ef) (w 0x205c40a81431ab6 0xbac14380f7008a 0x23c705808f0036 0xfc40108940811f))) (q (q (w 0x6c49a80451096 0x136026801b811e 0x343e780fb0ad5 0xf5c1908689008e) (w 0x343c15e86110cb6 0x1b8c38e8519038a 0x360078821105a 0x1c5c032806704ed)) (q (w 0x207c006882f036e 0x75a006c01b009a 0x47c3d98483000e 0x13605280c4808f) (w 0x11e00d80470019 0x23403882390f19 0x88c420864f003e 0x2b9446d83f11a1e))))) (q (q (q (q (w 0x17c03287350a32 0x7e00d80ad001e 0x345c16e80c306c5 0x17540cc8861036e) (w 0x7c46e823d04f6 0x120c032828511d6 0x1cd43c0801b001a 0x36007874b008e)) (q (w 0x23b200fc007106d 0xa0c40f4047800e 0x360068287001a 0x1c6241800700e9) (w 0xca047c01b001a 0x20b40028ae50bd6 0xce007805f1042 0x14a048c3730009))) (q (q (w 0x6c28c83b11086 0x2afa029c00d000a 0x26407980530292 0x22c022806500a2) (w 0x120c0198091094a 0x3c047801b001a 0x340478033050e 0x8407e40338036)) (q (w 0xcc00d800d0906 0x42f5800480a7 0x23e007882d104e 0x9ec68b82d31675) (w 0x254c49381b70002 0x24a204ec00f00ca 0x146404e88b3014a 0xbcc036409d95ca)))) (q (q (q (w 0x84c32f8ad90fd2 0x343c12e89271256 0x16c65f81c50002 0x14572809d11ee) (w 0x23c00785190122 0x3400d803300a6 0x120c683804c801b 0x6c00685190067)) (q (w 0x134140801e809b 0xca00fc01b008e 0x47c00f88dd0506 0x7e006801b0a32) (w 0x213c0468ad112a5 0x5fc0328d0710de 0x3c28c88e313e2 0x7c006801b170e))) (q (q (w 0x7c038801a803f 0x1141f8884e809b 0x7c0068b87001e 0xda4019404d809a) (w 0x3400d811f0a32 0x2c40004033809a 0x19fc5c3800f124e 0x3400f804d0066)) (q (w 0xc2c00d400d8036 0x340fe401f801a 0x292444c89468067 0x6d4079886d0a5a) (w 0x3400d80510132 0x2b44024404d80ca 0x22c143804c80a7 0x20ac0028373094a)))))) (q (q (q (w 0xcc006801b0906 0x251400f8b87001e 0x26c200fc00f001a 0x345c15d8d191b4e) (w 0x175400489af036e 0x7c492811f0002 0x3c00680650036 0x362f380008013)) (q (w 0x6e04080970619 0xa1400fc00f1059 0x238c08b80768067 0x3c00489370066) (w 0x19402880788067 0x14b44c28952809b 0x3fc064886f0e2e 0x45c14288e30436))) (q (q (w 0xcc4ab8009003e 0x3c405f401f801e 0xc32019c49d01f2 0x16e07880bf00d2) (w 0x1a646e809b1081 0x23b202ec05d11b9 0x88c019801b049a 0x127407c805a8037)) (w 0x7dc01240338012 0x15403d405b80be 0x1b6022803080ab 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,963831899351597120),(2,12952928328),(3,16980287575),(4,1835135),(5,2089175),(6,62129185677397),(7,229),(8,1026926826234871904),(9,134152365310100),(10,2089172),(12,963838496421363776),(13,72846082634999006199545896),(14,1581229),(15,8523743332),(16,2072769),(17,14295408774),(18,72846304040970489225691176),(19,557133773284865897570389786649),(20,123709488275657),(21,140203907358880),(22,131948912115776),(23,16174809112),(24,1572888),(25,8892299027959344259112),(26,314474553079705563697409941533),(28,1013426472713093184),(29,134154714120339),(30,572025879065714767),(31,1107989973884592168),(33,14429503620),(34,1581213),(35,959372282068394048),(36,1581230),(37,14429437976),(38,14295490600),(39,572025879401177117),(40,117109934825512),(41,127006546477215),(42,623995532134005922472846917779),(43,7121231433657148825640),(44,117656200593472),(45,72846304040970489225781288),(46,968379478638592040),(47,2007253),(48,1139528361791193152),(49,110510717607976),(50,179),(51,1564696),(52,8302003212647936819228),(53,2072733),(54,1286168),(55,9372085510108856516672),(57,105014367420456),(58,138552827977852),(59,14429986856),(60,1302660),(62,2072750),(63,8855477610603995463744),(65,14228111444),(66,1148555906574942356),(67,15100207189),(68,1013419874837921856),(70,1425565),(73,3837377671030823395333),(74,2576175540340806287160611915120684),(76,9798992004),(84,722992045628808589561739673604),(85,117107988676632),(89,9335016388171966111808),(92,572025879736803407),(96,11074052136),(97,11611185192),(100,16510361640),(101,72846303991423737304252440),(103,117661972283478),(104,14228111384),(105,123709421158526),(126,138552828133500),(127,123708011053128),(128,572025878461734959),(134,11327953591190840475725988886535497305615761948701),(139,1843241),(146,131949717749847),(175,563017030543646797),(207,16107888772),(215,11745419304),(217,42540285934636727102365054825505783848),(218,11208286248),(219,15503515688),(226,69827377741886),(237,68726725287965),(250,4132561611055247695909),(252,33854018585800178959499308),(253,1572929),(256,65),(263,1135037413527888044),(268,42540184500304882955576795958911484080),(269,132506252222623),(273,132506789158952),(294,132504104607784),(298,68725181227033),(343,1842008532686258180),(352,257522661627167865631523676169),(363,172884213733463819398723349341585698930732),(388,132506789404712),(401,69824827506719),(456,9076843017246325637160),(465,15053020595190753755202),(491,69827377799213),(580,6308945990),(645,702614874358472735),(666,1013427578131185728),(702,139649050722388),(715,572019281996062758),(717,15436906723),(806,1135037413527748780),(814,314470321470415540720478142508),(842,1157557610485874752),(855,604181237950323944081884602404),(974,3252517),(1082,123616465476733269268643844),(1113,563005485268770889),(1181,14362001473),(1204,68727262249019),(1205,126459138875416),(1223,1144036915261579422),(1229,35667149065323535231688772),(1255,17114325164),(1296,8412616123095850721344),(1316,572013783363952671),(1339,9224480056518695886995),(1340,1040437078246555688),(1405,572013783632502857),(1451,3726656680789190877209),(1469,572022030170808351),(1475,69827377897573),(1479,68727262117947),(1518,56630687899667),(1566,563005484933226569),(1671,69827377872990),(1675,127006345150630),(1703,77380144799411771899814089),(1711,563003284634443793),(1713,9371909846632638414880),(1722,69826371051551),(1778,119688268305299409180672066),(1827,1144040764491153513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755306 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1b4142806b11d9 0x1140fd406b808a 0x2a400b804280db 0x16544cd8de50f3a) (w 0x3e446b88e70dd6 0x2640608390802f 0x23941848a7901e2 0x236c5108c3d002e)) (q (w 0x19438c80f90066 0x1ac03680690e06 0x2408b811b008a 0x3240174017801e) (w 0xce00481170e32 0x6cc26d810d11c9 0x1bc5108b5700fa 0x1d2c34a88ed0036))) (q (q (w 0x17446b87190012 0x3c381801f0dca 0x45c420805d04aa 0x1c6406482850012) (w 0x5c0198009022e 0x24ec0014017803e 0x242b080170007 0x9341b08218802f)) (q (w 0xa424e84370ef6 0x45c412802f12d6 0x17ac004800f0baa 0x22403b80268037) (w 0x17642f5801b050a 0x5c0048117003e 0xe00485610006 0x20d4142807711d5)))) (q (q (q (w 0xc49f8009022e 0x18403a80468007 0x21c24185610072 0xc1c1918862802f) (w 0x18446ba88728037 0x2dec08081f8804f 0x1c2c2968d750912 0x13a014c3d70006)) (q (w 0x263c6a740338c56 0x88c354820f0c9a 0x3c004874b086e 0x2410d877b003a) (w 0xf5c16b401d849a 0xa6014801e8073 0x10e14282eb005d 0x205a023c01d103d))) (q (q (w 0x32c10d882f1492 0x120c0238089005e 0x10c00b8735022e 0x1972017c0090006) (w 0xb141eb809502be 0x1c743858d0f038a 0x14b447388d7003e 0x15468b40478006)) (q (w 0x19453c802500b6 0x134430402580be 0x944728047009b 0x2408b8483003a) (w 0x7600187350086 0x1aba012c0470051 0x7d425f80370046 0x25a45c78875055e))))) (q (q (q (q (w 0xdec1be80390746 0xf457d8bdd0126 0x118c2ca83490582 0xcc2f586eb00be) (w 0x13200fc01f0006 0x10c0048117004a 0xc5248028804b 0x21c400f883a8053)) (q (w 0x6c01387170052 0x94022821b0192 0x45c001801d0112 0x5c01780430012) (w 0x6e02180090006 0x21c07f802910d1 0x3f410d80030012 0x158400d80b30a6a))) (q (q (w 0x10c00480030906 0x7c02989608037 0x21dc032804510aa 0x23ac01688350052) (w 0x494043892f0402 0x259c48280030012 0x4447140038036 0xa008c00f0ac2)) (q (w 0x304039401b8b2e 0x3c413b819f00c6 0x19438c807d035e 0x2408b80030cfe) (w 0x67a00ec20111da 0x19438c83910182 0x74304801b034e 0x45c001867f0b7e)))) (q (q (q (w 0x3c10080090022 0x4403f88e48023 0x804001867f0012 0x46004811700ee) (w 0x440018b8711c5 0x45c03b800f0402 0x2e1c00140118012 0x15840088019126e)) (q (w 0x4600780090402 0x80400880170011 0xd403c886e802f 0x207a00cc84f0172) (w 0x6200dc815008a 0xc47e88e3008a 0x14410080170022 0x3c004811700ca))) (q (q (w 0x6600b8003170e 0x5c00c8b87124d 0x440018009010e 0x12c4144003801e) (w 0x21453b40098006 0x23405580118132 0x1c4c13b81af036a 0x14402f80671072)) (q (w 0x200bc00300ca 0x5c04180151c8e 0x16fc2cd82eb0012 0xfa000c003001e) (w 0x26389806505ca 0x1c4c02f80230021 0x614280008023 0x1044e780c300e5)))))) (q (q (q (q (w 0x23400881b504ee 0x24389806500a2 0x259400b80148013 0x4600780030b36) (w 0x440db80671a2d 0xbac000828500ca 0x26402080728003 0x15a008c05f0076)) (q (w 0xec04c8049036a 0x20c2be805f00a2 0xc032800111de 0x3403b80ce802f) (w 0x23bc00b846312b6 0x3600780030002 0x1401088b312ed 0x4477895b001a))) (q (q (w 0x360078003002e 0x344a8807701a5 0x4477801708c6 0x5a440b40018006) (w 0x135c6af850b0ff2 0x16441a88150056 0x42006c0030016 0x6dc68b89cf0186)) (q (w 0x22008c06500a2 0x1c4c008859b0192 0xc00780010106 0x2423180148013) (w 0x1401840018002 0x261438000800b 0xa0441c4005800a 0x358a008c0010006)))) (q (q (q (w 0x54c26b80f901e6 0x4c42c89770046 0x4447780450042 0x15f44a880651072) (w 0x32008c00300be 0x1c41b881f008a 0x44005882b00b2 0x2400180050402)) (q (w 0x20e2002c0030106 0x45c00240098006 0x80400d40058002 0x1c41b862103b6) (w 0x20b4002882b0106 0x3c004800b1052 0xa1c00081170006 0xc06884630002))) (w 0x1050e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h44 h60 h64 h75 h76 h81 h91 h94 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755306 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3900,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z2000 101),Z2685⟩,⟨⟨(R Z297 u69 69),Z3987,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1411 28),Z2169,Z2862⟩,⟨⟨(R u28 Z579 28),Z4090,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1659,Z2375,Z2999⟩,⟨(R u21 (R u1 Z849 1) 21),Z1845,Z2476,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3926 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1169 85),Z2043,Z2764⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,(R u94 Z1539 94),(R (R Z2272 u76 76) u124 124),Z2907⟩,⟨⟨(R u94 Z700 94),Z4113,(R u94 Z700 94),(R u94 Z700 94)⟩,Z1732,Z2392,(R u57 Z3112 57)⟩,⟨(R Z930 u81 81),(R u37 Z1882 37),Z2553,Z3501⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3946,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1219,Z2060,Z2795⟩,⟨⟨Z466,Z4038,Z466,Z466⟩,Z1562,Z2330,(R u121 Z2930 121)⟩,⟨⟨Z779,Z4131,Z779,Z779⟩,Z1763,Z2415,(R (R (R Z3184 u30 30) u64 64) u190 190)⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),(R Z2615 u179 179),Z3635⟩⟩,⟨⟨⟨Z174,Z3966,Z174,Z174⟩,(R u121 Z1271 121),Z2112,Z2830⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,Z1595,Z2353,Z2946⟩,⟨⟨Z798,Z4150,Z798,Z798⟩,Z1799,Z2435,Z3260⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),Z2654,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),Z2017,(R Z2694 u124 124)⟩,⟨⟨Z331,Z3995,Z331,Z331⟩,(R u21 Z1462 21),(R (R (R Z2192 u11 11) u44 44) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,(R u37 (R u1 Z1678 1) 37),Z2379,(R u57 Z3010 57)⟩,⟨Z904,Z1857,Z2483,Z3319⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3930 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1182,Z2047,Z2768⟩,⟨⟨Z405,Z4024,Z405,Z405⟩,(R u94 Z1543 94),Z2276,Z2911⟩,⟨⟨Z724,Z4117,Z724,Z724⟩,Z1749,Z2399,(R u121 Z3137 121)⟩,⟨Z943,(R u101 Z1891 101),(R Z2565 u178 178),Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1223,Z2064,Z2802⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R Z1574 u27 27),Z2336,(R u121 Z2934 121)⟩,⟨⟨Z784,Z4135,Z784,Z784⟩,Z1773,Z2420,Z3205⟩,⟨Z1016,(R u101 Z1932 101),Z2630,Z3644⟩⟩,⟨⟨⟨Z183,Z3970,Z183,Z183⟩,Z1288,(R (R Z2138 u44 44) u170 170),Z2840⟩,⟨⟨(R Z508 u76 76),Z4074,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1599,Z2361,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z811,Z4155,Z811,Z811⟩,Z1811,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3292⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),Z2659,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3916,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),Z2025,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z336,Z4003,Z336,Z336⟩,(R u94 Z1527 94),Z2201,Z2888⟩,⟨⟨Z651,Z4104,Z651,Z651⟩,(R u101 (R u65 Z1704 65) 101),Z2383,(R u121 Z3037 121)⟩,⟨Z922,Z1862,Z2487,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3934 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,Z2051,Z2776⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1547 94),(R Z2299 u173 173),(R u57 Z2919 57)⟩,⟨⟨(R u75 Z751 75),Z4122,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1753,Z2404,(R u121 Z3150 121)⟩,⟨Z968,(R u101 Z1896 101),Z2583,Z3525⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z1228,(R u57 Z2076 57),Z2811⟩,⟨⟨Z479,Z4046,Z479,Z479⟩,(R u91 Z1584 91),Z2342,(R u121 Z2938 121)⟩,⟨⟨Z789,Z4140,Z789,Z789⟩,Z1784,Z2426,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z1037 u92 92),(R u101 Z1936 101),Z2645,Z3665⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3974,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u91 (R u75 Z1384 75) 91),(R (R Z2143 u44 44) u170 170),Z2850⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4079,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u94 Z1635 94),Z2367,(R u57 Z2954 57)⟩,⟨⟨Z818,Z4161,Z818,Z818⟩,Z1817,Z2462,Z3299⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),(R u60 Z2665 60),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3920 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1158 85),Z2031,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4013,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u94 Z1533 94),Z2250,Z2900⟩,⟨⟨(R Z670 u69 69),Z4108,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1726,Z2388,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z926,Z1868,(R u121 Z2516 121),Z3420⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3939 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1215,Z2055,Z2791⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4033,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u94 Z1552 94),(R u101 Z2311 101),(R u57 Z2924 57)⟩,⟨⟨(R u75 Z769 75),Z4126,(R u75 Z769 75),(R u75 Z769 75)⟩,Z1757,Z2411,(R (R Z3179 u64 64) u190 190)⟩,⟨Z972,Z1905,Z2591,Z3608⟩⟩,⟨⟨⟨Z159,Z3960,Z159,Z159⟩,(R u57 Z1245 57),(R u121 Z2100 121),Z2815⟩,⟨⟨Z492,Z4066,Z492,Z492⟩,Z1588,Z2346,(R u121 Z2942 121)⟩,⟨⟨Z794,Z4146,Z794,Z794⟩,Z1791,Z2431,Z3246⟩,⟨(R Z1041 u92 92),Z1957,(R u60 Z2649 60),Z3689⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,(R u60 (R u28 Z1407 28) 60),Z2165,Z2855⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4085,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u94 Z1646 94),Z2371,(R u121 Z2979 121)⟩,⟨(R Z825 u76 76),(R (R Z1839 u44 44) u164 164),Z2470,Z3306⟩,⟨(R u94 (R u85 Z1104 85) 94),(R u101 Z1996 101),Z2677,(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u94 (R u85 Z1111 85) 94),Z2009,Z2686⟩,⟨⟨(R Z298 u69 69),Z3989,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u60 (R u28 Z1412 28) 60),Z2170,Z2872⟩,⟨⟨(R u28 Z582 28),Z4094,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2376,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z883,Z1846,Z2477,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3927 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1170 85),Z2044,Z2765⟩,⟨⟨Z402,Z4021,Z402,Z402⟩,(R u94 Z1540 94),(R (R Z2273 u76 76) u124 124),Z2908⟩,⟨⟨Z706,Z4114,Z706,Z706⟩,Z1734,Z2394,(R u57 Z3117 57)⟩,⟨(R Z932 u81 81),(R u37 (R Z1888 u5 5) 37),Z2560,Z3503⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,Z2061,Z2796⟩,⟨⟨Z469,Z4039,Z469,Z469⟩,Z1563,Z2332,(R u121 Z2931 121)⟩,⟨⟨Z781,Z4132,Z781,Z781⟩,Z1765,Z2416,(R u94 Z3193 94)⟩,⟨Z989,(R u37 Z1911 37),(R Z2616 u179 179),Z3639⟩⟩,⟨⟨⟨Z177,Z3967,Z177,Z177⟩,(R u121 (R u91 Z1274 91) 121),Z2117,Z2837⟩,⟨⟨Z505,Z4071,Z505,Z505⟩,(R u91 Z1596 91),Z2356,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z805,Z4152,Z805,Z805⟩,Z1800,Z2437,Z3261⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),(R u60 Z2655 60),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),Z2019,(R Z2697 u124 124)⟩,⟨⟨Z333,Z3997,Z333,Z333⟩,(R u94 (R u85 Z1475 85) 94),(R (R (R Z2193 u11 11) u44 44) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z622,Z4101,Z622,Z622⟩,(R u101 (R u65 Z1692 65) 101),Z2380,(R u57 Z3011 57)⟩,⟨Z908,Z1858,Z2484,Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3931 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1196,Z2048,Z2770⟩,⟨⟨Z406,Z4025,Z406,Z406⟩,(R u94 Z1544 94),(R u37 Z2278 37),(R u57 Z2915 57)⟩,⟨⟨Z734,Z4118,Z734,Z734⟩,Z1750,Z2400,(R u121 Z3138 121)⟩,⟨(R Z957 u27 27),(R u101 Z1892 101),(R Z2567 u178 178),Z3519⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3951,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1225,(R u57 Z2067 57),Z2803⟩,⟨⟨Z475,Z4043,Z475,Z475⟩,(R u91 Z1580 91),Z2339,(R u121 Z2935 121)⟩,⟨⟨Z786,Z4136,Z786,Z786⟩,Z1774,Z2421,Z3211⟩,⟨Z1022,(R u101 Z1933 101),Z2641,Z3645⟩⟩,⟨⟨⟨Z186,Z3971,Z186,Z186⟩,(R (R Z1313 u30 30) u154 154),(R (R Z2140 u44 44) u170 170),Z2841⟩,⟨⟨(R Z511 u76 76),Z4075,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1606,Z2362,(R u57 Z2951 57)⟩,⟨⟨Z812,Z4158,Z812,Z812⟩,Z1813,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3293⟩,⟨(R u85 Z1073 85),(R u37 Z1974 37),(R u60 Z2661 60),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3917,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),Z2028,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z346,Z4005,Z346,Z346⟩,(R u94 Z1529 94),(R u75 Z2203 75),Z2889⟩,⟨⟨Z660,Z4105,Z660,Z660⟩,Z1712,Z2385,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z923,Z1865,Z2488,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3935 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1203,Z2052,Z2777⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1549 94),(R u101 Z2304 101),(R u57 Z2921 57)⟩,⟨⟨(R u75 Z755 75),Z4123,(R u75 Z755 75),(R u75 Z755 75)⟩,Z1754,Z2406,Z3155⟩,⟨Z969,(R u101 Z1898 101),Z2588,Z3545⟩⟩,⟨⟨⟨Z150,Z3956,Z150,Z150⟩,Z1231,(R u57 Z2080 57),Z2812⟩,⟨⟨Z480,Z4048,Z480,Z480⟩,(R u91 Z1585 91),Z2343,(R u121 Z2939 121)⟩,⟨⟨Z790,Z4141,Z790,Z790⟩,Z1785,Z2427,(R (R Z3235 u64 64) u191 191)⟩,⟨Z1038,(R u101 Z1937 101),Z2646,Z3666⟩⟩,⟨⟨⟨Z265,Z3975,Z265,Z265⟩,(R u91 (R u75 Z1386 75) 91),Z2147,Z2851⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4080,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1640,Z2368,(R u57 Z2956 57)⟩,⟨⟨Z819,Z4163,Z819,Z819⟩,Z1818,Z2465,Z3300⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),(R u60 Z2667 60),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3922 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),Z2034,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,(R u94 Z1536 94),Z2251,Z2901⟩,⟨⟨Z671,Z4109,Z671,Z671⟩,Z1727,Z2389,Z3105⟩,⟨Z927,Z1869,(R Z2537 u81 81),Z3475⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3940,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1216,Z2056,Z2792⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,Z1553,(R u101 Z2313 101),(R u57 Z2925 57)⟩,⟨⟨Z774,Z4127,Z774,Z774⟩,Z1758,Z2412,(R (R (R Z3180 u30 30) u64 64) u190 190)⟩,⟨(R u91 Z979 91),(R u37 Z1906 37),Z2592,Z3610⟩⟩,⟨⟨⟨Z161,Z3961,Z161,Z161⟩,(R u57 Z1254 57),(R u121 Z2102 121),Z2823⟩,⟨⟨Z495,Z4067,Z495,Z495⟩,Z1589,Z2347,(R u121 Z2943 121)⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,Z1796,Z2432,Z3253⟩,⟨(R u21 Z1044 21),Z1958,Z2650,Z3694⟩⟩,⟨⟨⟨Z288,Z3980,Z288,Z288⟩,(R u28 Z1408 28),Z2166,Z2856⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z4086,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,(R u94 Z1647 94),Z2372,(R u121 Z2980 121)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1842 u44 44) u164 164),Z2472,Z3310⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2679,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3903,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1112 85),Z2011,Z2689⟩,⟨⟨Z308,Z3990,Z308,Z308⟩,(R u60 (R u28 Z1413 28) 60),Z2181,Z2875⟩,⟨⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z4095,(R (R (R Z587 u11 11) u44 44) u140 140),(R (R (R Z587 u11 11) u44 44) u140 140)⟩,(R u37 (R u1 Z1672 1) 37),Z2377,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z901,Z1848,Z2478,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3928 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),Z2045,Z2766⟩,⟨⟨Z403,Z4022,Z403,Z403⟩,(R u94 Z1541 94),(R (R Z2274 u76 76) u124 124),Z2909⟩,⟨⟨(R u94 Z709 94),Z4115,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1735,Z2395,(R u57 Z3118 57)⟩,⟨(R Z934 u81 81),(R u101 Z1889 101),(R Z2562 u178 178),Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1221,Z2062,Z2797⟩,⟨⟨Z470,Z4040,Z470,Z470⟩,Z1569,Z2333,(R u121 Z2932 121)⟩,⟨⟨Z782,Z4133,Z782,Z782⟩,Z1770,Z2417,(R u94 Z3199 94)⟩,⟨(R u28 Z991 28),(R u37 Z1913 37),(R Z2618 u179 179),Z3641⟩⟩,⟨⟨⟨Z179,Z3968,Z179,Z179⟩,(R u121 (R u91 Z1277 91) 121),Z2122,Z2838⟩,⟨⟨(R Z506 u76 76),Z4072,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u91 Z1597 91),Z2358,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z806,Z4153,Z806,Z806⟩,Z1801,Z2439,Z3262⟩,⟨(R u85 Z1064 85),(R u37 Z1970 37),(R u60 Z2656 60),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),Z2022,(R Z2699 u124 124)⟩,⟨⟨Z334,Z3999,Z334,Z334⟩,(R u94 (R u85 Z1481 85) 94),(R (R (R Z2194 u11 11) u44 44) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z647,Z4102,Z647,Z647⟩,(R u101 (R u65 Z1698 65) 101),Z2381,(R u57 Z3013 57)⟩,⟨Z920,Z1859,Z2485,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3932 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1198,Z2049,Z2771⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 Z1545 94),(R u37 Z2287 37),(R u57 Z2916 57)⟩,⟨⟨(R (R Z747 u11 11) u143 143),Z4119,(R (R Z747 u11 11) u143 143),(R (R Z747 u11 11) u143 143)⟩,Z1751,Z2401,(R u121 Z3143 121)⟩,⟨(R Z962 u27 27),(R u101 Z1894 101),Z2574,Z3521⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3952,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1226,(R u57 Z2070 57),Z2804⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,Z1582,Z2340,(R u121 Z2936 121)⟩,⟨⟨Z787,Z4137,Z787,Z787⟩,Z1775,Z2424,(R (R Z3232 u64 64) u191 191)⟩,⟨Z1027,(R u101 Z1934 101),Z2642,Z3661⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3972,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u94 Z1331 94),(R (R Z2141 u44 44) u170 170),Z2842⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4077,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2365,(R u57 Z2952 57)⟩,⟨⟨Z813,Z4159,Z813,Z813⟩,Z1814,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3294⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1983 u167 167),(R u60 Z2662 60),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3918 u76 76),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1156 85),Z2029,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z348 u69 69),Z4006,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u94 Z1530 94),(R u75 Z2214 75),Z2890⟩,⟨⟨(R Z665 u69 69),Z4106,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1723,Z2386,(R u121 Z3039 121)⟩,⟨Z924,Z1866,(R u57 Z2490 57),Z3352⟩⟩,⟨⟨⟨Z87,(R Z3936 u76 76),Z87,Z87⟩,Z1213,Z2053,Z2778⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4030,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u94 Z1550 94),(R u101 Z2307 101),(R u57 Z2922 57)⟩,⟨⟨(R u75 Z757 75),Z4124,(R u75 Z757 75),(R u75 Z757 75)⟩,Z1755,Z2408,Z3158⟩,⟨(R u91 Z970 91),(R u101 Z1901 101),Z2589,Z3560⟩⟩,⟨⟨⟨Z152,Z3957,Z152,Z152⟩,Z1235,(R u121 Z2093 121),Z2813⟩,⟨⟨Z484,Z4049,Z484,Z484⟩,(R u91 Z1586 91),Z2344,(R u121 Z2940 121)⟩,⟨⟨Z792,Z4143,Z792,Z792⟩,Z1787,Z2428,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z1039 u92 92),(R u101 Z1939 101),Z2647,Z3668⟩⟩,⟨⟨⟨Z284,Z3976,Z284,Z284⟩,(R u91 (R u75 Z1387 75) 91),Z2156,Z2852⟩,⟨⟨(R u75 Z556 75),Z4082,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1641,Z2369,(R u121 Z2977 121)⟩,⟨⟨Z823,Z4164,Z823,Z823⟩,Z1819,Z2466,Z3304⟩,⟨(R u21 Z1083 21),(R u101 Z1988 101),Z2674,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3923 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1167 85),Z2035,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z366,Z4017,Z366,Z366⟩,(R u94 Z1537 94),Z2254,Z2903⟩,⟨⟨(R (R Z692 u30 30) u142 142),Z4110,(R (R Z692 u30 30) u142 142),(R (R Z692 u30 30) u142 142)⟩,Z1728,Z2390,(R u57 Z3106 57)⟩,⟨Z928,Z1870,Z2541,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,Z2057,Z2793⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,Z1557,Z2325,(R u57 Z2926 57)⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,Z1760,Z2413,(R (R (R Z3181 u30 30) u64 64) u190 190)⟩,⟨(R u91 Z980 91),(R u37 Z1907 37),Z2593,Z3613⟩⟩,⟨⟨⟨Z162,Z3963,Z162,Z162⟩,(R Z1256 u27 27),(R u121 Z2106 121),Z2824⟩,⟨⟨Z502,Z4068,Z502,Z502⟩,(R u91 Z1591 91),Z2348,(R u121 Z2944 121)⟩,⟨⟨Z796,Z4148,Z796,Z796⟩,Z1797,Z2433,Z3258⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),(R u60 Z2652 60),Z3746⟩⟩,⟨⟨⟨Z291,Z3981,Z291,Z291⟩,(R u60 (R u28 Z1409 28) 60),Z2167,Z2858⟩,⟨⟨Z576,Z4087,Z576,Z576⟩,(R u94 Z1648 94),Z2373,(R u121 Z2981 121)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1843 u44 44) u164 164),Z2474,(R Z3311 u124 124)⟩,⟨(R u94 (R u85 Z1107 85) 94),(R u101 Z1998 101),Z2680,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2016,Z2692⟩,⟨⟨Z309,Z3993,Z309,Z309⟩,(R u60 (R u28 Z1414 28) 60),(R (R Z2191 u44 44) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,(R u37 (R u1 Z1677 1) 37),Z2378,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z903,Z1854,Z2482,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3929 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,Z2046,Z2767⟩,⟨⟨Z404,Z4023,Z404,Z404⟩,(R u94 Z1542 94),(R (R Z2275 u76 76) u124 124),Z2910⟩,⟨⟨Z719,Z4116,Z719,Z719⟩,Z1737,Z2398,(R u121 Z3132 121)⟩,⟨Z936,(R u101 Z1890 101),(R Z2563 u178 178),Z3506⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3949,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1222,Z2063,Z2801⟩,⟨⟨Z472,Z4041,Z472,Z472⟩,Z1573,Z2335,(R u121 Z2933 121)⟩,⟨⟨Z783,Z4134,Z783,Z783⟩,Z1771,Z2418,(R u94 Z3204 94)⟩,⟨(R Z1012 u148 148),(R Z1931 u166 166),(R Z2619 u179 179),Z3642⟩⟩,⟨⟨⟨Z180,Z3969,Z180,Z180⟩,(R u121 Z1280 121),Z2135,Z2839⟩,⟨⟨(R Z507 u76 76),Z4073,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u91 Z1598 91),Z2359,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z807,Z4154,Z807,Z807⟩,Z1808,Z2444,Z3263⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),(R u60 Z2658 60),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),Z2023,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z335,Z4001,Z335,Z335⟩,(R u94 (R u85 Z1482 85) 94),(R (R (R Z2195 u11 11) u44 44) u171 171),Z2887⟩,⟨⟨Z648,Z4103,Z648,Z648⟩,(R u101 (R u65 Z1703 65) 101),Z2382,(R u121 Z3036 121)⟩,⟨Z921,Z1861,Z2486,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3933 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,Z2050,Z2773⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4027,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u94 Z1546 94),(R u37 Z2290 37),(R u57 Z2917 57)⟩,⟨⟨(R (R Z749 u11 11) u143 143),Z4120,(R (R Z749 u11 11) u143 143),(R (R Z749 u11 11) u143 143)⟩,Z1752,Z2402,(R u121 Z3144 121)⟩,⟨(R u91 Z967 91),(R u101 Z1895 101),Z2580,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,(R u57 Z2074 57),Z2806⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,Z1583,Z2341,(R u121 Z2937 121)⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,Z1782,Z2425,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z1036 u92 92),(R u101 Z1935 101),Z2644,Z3663⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3973,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1338 u92 92),(R Z2142 u170 170),Z2849⟩,⟨⟨(R u75 Z551 75),Z4078,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u94 Z1634 94),Z2366,(R u57 Z2953 57)⟩,⟨⟨Z817,Z4160,Z817,Z817⟩,Z1815,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3298⟩,⟨Z1076,(R u101 Z1985 101),(R u60 Z2664 60),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3919 u76 76),Z35,Z35⟩,(R u85 Z1157 85),Z2030,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4009,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u94 Z1532 94),Z2217,Z2895⟩,⟨⟨(R Z669 u69 69),Z4107,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1724,Z2387,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z925,Z1867,Z2511,Z3415⟩⟩,⟨⟨⟨Z88,(R Z3938 u76 76),Z88,Z88⟩,Z1214,Z2054,Z2790⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4032,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u94 Z1551 94),(R u101 Z2310 101),(R u57 Z2923 57)⟩,⟨⟨(R u75 Z761 75),Z4125,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1756,Z2409,Z3166⟩,⟨(R u91 Z971 91),(R u101 (R Z1904 u69 69) 101),Z2590,Z3561⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,(R u57 Z1242 57),(R u121 Z2096 121),Z2814⟩,⟨⟨Z491,Z4065,Z491,Z491⟩,Z1587,Z2345,(R u121 Z2941 121)⟩,⟨⟨Z793,Z4144,Z793,Z793⟩,Z1788,Z2430,Z3240⟩,⟨(R Z1040 u92 92),(R u101 Z1941 101),Z2648,Z3670⟩⟩,⟨⟨⟨Z285,Z3977,Z285,Z285⟩,(R (R u91 Z1389 91) u92 92),Z2164,Z2853⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4084,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1642,Z2370,(R u121 Z2978 121)⟩,⟨⟨(R Z824 u76 76),Z4167,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1822,Z2468,Z3305⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z2676,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3925 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),Z2042,Z2753⟩,⟨⟨Z400,Z4019,Z400,Z400⟩,(R u94 Z1538 94),Z2260,Z2906⟩,⟨⟨Z698,Z4112,Z698,Z698⟩,Z1729,Z2391,(R u57 Z3111 57)⟩,⟨Z929,(R u37 Z1879 37),Z2547,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3944,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,Z2058,Z2794⟩,⟨⟨Z463,Z4037,Z463,Z463⟩,Z1561,Z2329,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z778,Z4129,Z778,Z778⟩,Z1761,Z2414,(R (R (R Z3182 u30 30) u64 64) u190 190)⟩,⟨(R u91 Z982 91),(R u37 Z1908 37),Z2594,Z3632⟩⟩,⟨⟨⟨Z173,Z3964,Z173,Z173⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2109 121),Z2829⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,(R u91 Z1592 91),Z2349,(R u121 Z2945 121)⟩,⟨⟨Z797,Z4149,Z797,Z797⟩,Z1798,Z2434,Z3259⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2653,Z3752⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3983,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u60 (R u28 Z1410 28) 60),Z2168,Z2859⟩,⟨⟨(R u28 Z577 28),Z4088,(R u28 Z577 28),(R u28 Z577 28)⟩,(R Z1657 u92 92),Z2374,(R u121 Z2982 121)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1844 u44 44) u164 164),Z2475,(R Z3312 u124 124)⟩,⟨(R u85 Z1109 85),(R u101 Z1999 101),Z2683,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
