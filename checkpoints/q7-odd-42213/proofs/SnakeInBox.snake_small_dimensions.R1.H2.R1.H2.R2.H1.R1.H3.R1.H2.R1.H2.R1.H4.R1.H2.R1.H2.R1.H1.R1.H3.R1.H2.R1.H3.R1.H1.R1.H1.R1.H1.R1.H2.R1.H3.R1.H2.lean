import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1475731 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419399) (lf 8855446076609906966672) (lf 8389615707)) (node (lf 6198790635083801870468) (lf 1080961229026328744) (lf 15101272217) (lf 3227941)) (node (lf 117108525703317) (lf 1613893) (lf 1585320401457250336) (lf 3359063)) (node (lf 85837127663781805736280076) (lf 1794255) (lf 1135037413527748780) (lf 138548935098396))) (node (node (lf 11074084997) (lf 101716168319113) (lf 12544200348022960848916) (lf 141304224522429)) (node (lf 82208726765350394861289480) (lf 103916265447603) (lf 1810525) (lf 3178801)) (node (lf 5838659603) (lf 125908377247941) (lf 59930430971973) (lf 3342691)) (node (lf 2214830105) (lf 14832738445) (lf 141303419363565) (lf 117661971955796))) (node (node (lf 11208417415) (lf 7315234853) (lf 990910679573102740) (lf 3260675)) (node (lf 14161207443) (lf 101716973658265) (lf 123709890978005) (lf 3408193)) (node (lf 1261025489527685140) (lf 14430101703) (lf 16040648871) (lf 3482023)) (node (lf 123705863938193) (lf 13893165199) (lf 1007735) (lf 2064508))) (node (node (lf 79790579942186610048679940) (lf 16040452239) (lf 999917878962077846) (lf 3277077)) (node (lf 46732801155093) (lf 68723570810925) (lf 53332690001999) (lf 3457353)) (node (lf 7969822186296669536392) (lf 119310502125765) (lf 68727060930605) (lf 85771570872336)) (node (lf 125906229469349) (lf 123709085573321) (lf 1728691) (lf 125906229469349)))) (node (node (node (lf 1204357) (lf 26940786647049) (lf 6107619411) (lf 138555311210682)) (node (lf 9887797121271134789636) (lf 417811) (lf 6376104027) (lf 3309863)) (node (lf 99516339626117) (lf 55530236715013) (lf 141302345490593) (lf 3539287)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 16175194287) (lf 125355600674856))) (node (node (lf 11074183301) (lf 828759099802173576) (lf 12544308438262509764628) (lf 1139548160517701820)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 68725718605909) (lf 3391797)) (node (lf 10268893319) (lf 1026932878649892996) (lf 107598678058756990325784612) (lf 3457381)) (node (lf 2214797329) (lf 5436465223) (lf 141303419347153) (lf 131955757547606))) (node (node (lf 1122313) (lf 15906250925) (lf 12618104422856248672326) (lf 3416479)) (node (lf 1220629) (lf 101716906541208) (lf 139103053766813) (lf 3522881)) (node (lf 101715094462613) (lf 57729259987013) (lf 15973531814) (lf 3252619)) (node (lf 29140078370853) (lf 1712209) (lf 1007715) (lf 29140078370853))) (node (node (lf 92919001325703) (lf 3288702993) (lf 123709622509769) (lf 3473689)) (node (lf 46732801122309) (lf 139100906021021) (lf 123710025162959) (lf 3195211)) (node (lf 155037179543579) (lf 119310502125705) (lf 13429788191944442740780) (lf 1179664)) (node (lf 125906229436549) (lf 132505178595473) (lf 8389566517) (lf 125906229436549)))) (node (node (node (lf 872488965) (lf 10920940892388331929608) (lf 14295916691) (lf 14020088513050675216444)) (node (lf 918828891648401540) (lf 102266662445202) (lf 14967087323) (lf 3457321)) (node (lf 6641530511650192507012) (lf 11953868503918762827780) (lf 8302034753247350751392) (lf 3342687)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 1974385) (lf 138550545711156))) (node (node (lf 2617319431) (lf 1532077) (lf 121510599237829) (lf 141304224686305)) (node (lf 7674638256168252833928) (lf 846777897163571364) (lf 53332555767837) (lf 3522869)) (node (lf 14429642887) (lf 47833655336967) (lf 130307497435301) (lf 3309933)) (node (lf 10805813401) (lf 7449731143) (lf 1153054011731837104) (lf 131956428636256))) (node (node (lf 40134925950983) (lf 15906349229) (lf 12618104422856248573974) (lf 3547567)) (node (lf 29139004465171) (lf 16845856923) (lf 139103322218653) (lf 3293509)) (node (lf 101715094446217) (lf 57729796874309) (lf 57731139051561) (lf 3375485)) (node (lf 55528088969221) (lf 53331750395977) (lf 811059) (lf 55528088969221))) (node (node (lf 110510650499205) (lf 62125695639569) (lf 14564384921) (lf 3195163)) (node (lf 86321931657363) (lf 139100905906333) (lf 14967038159) (lf 3342667)) (node (lf 14698127515) (lf 972891882211819716) (lf 139104396091597) (lf 123155503644696)) (node (lf 1026919682362613892) (lf 132506252353741) (lf 974935) (lf 1026919682362613892)))) (node (node (node (lf 2483200005) (lf 92919941079177) (lf 981902380739747986) (lf 141304224768237)) (node (lf 13892722831) (lf 11363716799950764785700) (lf 14967070875) (lf 3195179)) (node (lf 47830433718291) (lf 112713432342661) (lf 1859683) (lf 3473761)) (node (lf 122056529363086) (lf 14832738501) (lf 111225344864161882050265136) (lf 125357748158536))) (node (node (lf 4765048839) (lf 3288703013) (lf 990910679573217476) (lf 3187075)) (node (lf 10134659219) (lf 846777897163456660) (lf 68725718556749) (lf 3506487)) (node (lf 13745439023113) (lf 13893181639) (lf 1062975421309026468) (lf 3342703)) (node (lf 15100813465) (lf 16040730831) (lf 974965) (lf 138553766936676))) (node (node (lf 22541666230281) (lf 11879702671) (lf 122609976631495) (lf 3457297)) (node (lf 29139004497941) (lf 8389107765) (lf 139103053652125) (lf 3342663)) (node (lf 119309428007049) (lf 12101532526851584983048) (lf 68727060930661) (lf 3473789)) (node (lf 10773348927599370608644) (lf 53331750363153) (lf 2056403) (lf 10773348927599370608644))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 14564368585) (lf 3391773)) (node (lf 117108525670547) (lf 1135011022027194524) (lf 53332690051105) (lf 3424597)) (node (lf 1286173) (lf 972891882211803272) (lf 130307497500845) (lf 109961632350236)) (node (lf 161630893957126) (lf 132505178546321) (lf 17181638840) (lf 161630893957126))))) (node (node (node (node (lf 155653) (lf 95668787273862) (lf 1728595) (lf 16980599003)) (node (lf 7379454317793297612932) (lf 1080961229026328720) (lf 14564270233) (lf 3309861)) (node (lf 99516071190661) (lf 46734412161093) (lf 1585320401323032608) (lf 3408215)) (node (lf 85837127663780156267462668) (lf 14631420108) (lf 1957999) (lf 1277980))) (node (node (lf 13221568645) (lf 828759099802173604) (lf 12544308438262509879316) (lf 1153060609606910172)) (node (lf 82209907429036952849055752) (lf 101716973740197) (lf 53332555817045) (lf 3211569)) (node (lf 5838659591) (lf 117111747289221) (lf 59930162274341) (lf 3375461)) (node (lf 53328528777241) (lf 15906480269) (lf 132507192107185) (lf 138552693194836))) (node (node (lf 13355901063) (lf 7315365933) (lf 1761367) (lf 3293443)) (node (lf 12013756563) (lf 12416622761) (lf 123709890977949) (lf 3440961)) (node (lf 1261021641035644936) (lf 14430036103) (lf 15973761222) (lf 3506545)) (node (lf 123705863905425) (lf 16040845519) (lf 974947) (lf 123705863905425))) (node (node (lf 84122371432583) (lf 1071953480082833550) (lf 123709622509781) (lf 3375385)) (node (lf 29139004465157) (lf 68723570810909) (lf 1576312652513886286) (lf 3490121)) (node (lf 7969822190145161576584) (lf 110514274869385) (lf 62129722466349) (lf 109960827043856)) (node (lf 125905424130181) (lf 132505178595529) (lf 137454121795762) (lf 125905424130181)))) (node (node (node (lf 1204359) (lf 10920688686960707141640) (lf 5839151123) (lf 2072701)) (node (lf 86321394720901) (lf 12550840499) (lf 6376087635) (lf 3375401)) (node (lf 117108525670533) (lf 55531042086981) (lf 141302345474257) (lf 3277149)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 132507191861423) (lf 138549740404776))) (node (node (lf 13221666949) (lf 828759099802157192) (lf 119311307530437) (lf 1153060608667254972)) (node (lf 7674638247921714299016) (lf 103916265447573) (lf 68725718605853) (lf 3424565)) (node (lf 14429659287) (lf 1026937276964839556) (lf 107598678076771388835266596) (lf 3506533)) (node (lf 53328528744465) (lf 6376005711) (lf 141303419347121) (lf 138552827412566))) (node (node (lf 13745036271623) (lf 12684992677) (lf 12617996332616565440534) (lf 3449251)) (node (lf 15944596496403) (lf 12685107355) (lf 123709890928845) (lf 3547567)) (node (lf 101715094462601) (lf 40136939708425) (lf 130857051930790) (lf 3449251)) (node (lf 55528357437477) (lf 53331750412361) (lf 1007699) (lf 55528357437477))) (node (node (lf 110511187370119) (lf 7583703085) (lf 15101272279) (lf 3490073)) (node (lf 83417800140907063963435012) (lf 103915996946589) (lf 15101321431) (lf 3244363)) (node (lf 155037179535378) (lf 119311039013061) (lf 139104396091621) (lf 85772107743256)) (node (lf 810742502202318980) (lf 123709085556937) (lf 7852564565) (lf 810742502202318980)))) (node (node (node (lf 1409359877) (lf 10920940892388331913224) (lf 14698602707) (lf 14020088513050138345532)) (node (lf 918828892453707908) (lf 1482805) (lf 16846135515) (lf 3506473)) (node (lf 7822122132367603810436) (lf 11953940561512800755716) (lf 9445746397716005191840) (lf 3375457)) (node (lf 14966546583) (lf 14832771277) (lf 62129722695729) (lf 1474612))) (node (node (lf 4764803079) (lf 1532079) (lf 121510599237781) (lf 17248952545)) (node (lf 1204243) (lf 846777897163571348) (lf 68725987057741) (lf 3359031)) (node (lf 963853893275631750) (lf 1468216364308684806) (lf 129757741859012) (lf 3342701)) (node (lf 10805813393) (lf 7449862223) (lf 1085498367919390896) (lf 138553498501216))) (node (node (lf 22541666164741) (lf 15906218125) (lf 119311441748167) (lf 3383707)) (node (lf 46731190509587) (lf 1548349) (lf 139103053717709) (lf 3211591)) (node (lf 119307280490633) (lf 57729796874249) (lf 62129453998121) (lf 3391869)) (node (lf 55528894341157) (lf 62127843418185) (lf 679987) (lf 55528894341157))) (node (node (lf 92919001325701) (lf 7583703057) (lf 123709622493385) (lf 3244315)) (node (lf 99516071190675) (lf 1135011022429913260) (lf 1008928926708973774) (lf 3178833)) (node (lf 120407060603027) (lf 936859236700815496) (lf 139104396091565) (lf 125354526933016)) (node (lf 1026919682631049348) (lf 123709085556881) (lf 17248755897) (lf 1026919682631049348)))) (node (node (node (lf 4630683653) (lf 101716705222823) (lf 1744981) (lf 141304224768221)) (node (lf 13892706439) (lf 11363716799950764785684) (lf 14698569883) (lf 3244331)) (node (lf 1677910023) (lf 125908377215173) (lf 23757357155) (lf 3490145)) (node (lf 122056529330318) (lf 15906480325) (lf 13577312605488510795824) (lf 131954818023496))) (node (node (lf 10134560903) (lf 4094042157) (lf 990910679573217428) (lf 3195139)) (node (lf 10403094675) (lf 417831) (lf 68725718556701) (lf 3522871)) (node (lf 18143619751945) (lf 14430052551) (lf 129757741613220) (lf 3408241)) (node (lf 15100813457) (lf 14027448463) (lf 1007733) (lf 1867876))) (node (node (lf 40133852274697) (lf 16040468655) (lf 999917878962176198) (lf 3358995)) (node (lf 46731190542357) (lf 4094009373) (lf 9298167940976811278492) (lf 3375433)) (node (lf 6789122479188201341064) (lf 12101532530700077023240) (lf 62129722662989) (lf 3506557)) (node (lf 99517413531813) (lf 62127843385361) (lf 2056371) (lf 99517413531813))) (node (node (lf 110511187435657) (lf 97318390276241) (lf 119311307448473) (lf 3490077)) (node (lf 117110136283283) (lf 499761) (lf 53332689952801) (lf 3473749)) (node (lf 51129505521685) (lf 181425459019852) (lf 139104127393965) (lf 123155772080156)) (node (lf 96218610196615) (lf 132506252353681) (lf 1769656) (lf 96218610196615))))) (node (node (node (node (lf 141838207991812) (lf 1384489) (lf 5839167571) (lf 16980598971)) (node (lf 42334217805837) (lf 1466419) (lf 8265118743802991411352) (lf 3211559)) (node (lf 117108257235077) (lf 55531042054213) (lf 141302345490653) (lf 3473751)) (node (lf 121506840682637) (lf 1679437) (lf 24562753614) (lf 109962437656616))) (node (node (lf 11074117765) (lf 792726454291169416) (lf 12544308434414017740820) (lf 1153060609606910140)) (node (lf 114910844559503) (lf 101716973740181) (lf 68725987057755) (lf 3326257)) (node (lf 10268893331) (lf 125908377182341) (lf 107598678076773038304280644) (lf 3391845)) (node (lf 2214830097) (lf 8707854109071898083468) (lf 141303419363537) (lf 1736788))) (node (node (lf 13356032135) (lf 11879686309) (lf 65427317907527) (lf 3326211)) (node (lf 14161240211) (lf 12416622745) (lf 139103053766869) (lf 3473729)) (node (lf 1261025489527685128) (lf 963883583378350214) (lf 15973761190) (lf 3539313)) (node (lf 1008894837687255184) (lf 16040714383) (lf 974931) (lf 1008894837687255184))) (node (node (lf 92918464454791) (lf 1450033) (lf 119311441764553) (lf 3408153)) (node (lf 46731190509573) (lf 103916399665309) (lf 123710025195735) (lf 3539273)) (node (lf 7969822190145161560200) (lf 119311039013063) (lf 68726792429645) (lf 131951059927056)) (node (lf 99517413499013) (lf 114912858284177) (lf 8389566565) (lf 99517413499013)))) (node (node (node (lf 9798992004) (lf 10920940892388331929636) (lf 14430150867) (lf 14020088513050675347548)) (node (lf 95118293082253) (lf 12148170899) (lf 6376087579) (lf 3408169)) (node (lf 117110136348821) (lf 46734412128261) (lf 141302345474209) (lf 3211615)) (node (lf 8117414157133615939724) (lf 6241755205) (lf 16040714415) (lf 1376296))) (node (node (lf 13221798021) (lf 2441260) (lf 121510330785989) (lf 17249050865)) (node (lf 7674638256168252850316) (lf 101716973625493) (lf 53332555767885) (lf 3473717)) (node (lf 118207768879239) (lf 1630279) (lf 107598678076773038304034852) (lf 3539301)) (node (lf 6509830169) (lf 7449747535) (lf 141303419117745) (lf 1753174))) (node (node (lf 22541666164743) (lf 11611185293) (lf 12618104422856248672278) (lf 3482023)) (node (lf 29138736029715) (lf 16845873339) (lf 123709890928797) (lf 3178821)) (node (lf 119307280507017) (lf 44535120453641) (lf 62129454227529) (lf 3187075)) (node (lf 29139809902597) (lf 62127843434569) (lf 1007667) (lf 29139809902597))) (node (node (lf 110512261111943) (lf 3288670225) (lf 123709622509721) (lf 3522841)) (node (lf 83418980732527781374738436) (lf 139100905971885) (lf 15101321423) (lf 3260747)) (node (lf 10537361555) (lf 114912455598217) (lf 132507057823949) (lf 98966247473176)) (node (lf 1026919682631073957) (lf 132505178579145) (lf 7852564533) (lf 1026919682631073957)))) (node (node (node (lf 2483101701) (lf 97318121824421) (lf 14430134419) (lf 114852565098911132447113276)) (node (lf 9731956871) (lf 33538661720085) (lf 14967070931) (lf 3522857)) (node (lf 1237015) (lf 117111747322053) (lf 9445746397716005126304) (lf 3408225)) (node (lf 87971266216078) (lf 15906513101) (lf 13577312605488510992464) (lf 117661166649416))) (node (node (lf 2617368583) (lf 12483674284) (lf 119311307415701) (lf 141304157569248)) (node (lf 1543675923) (lf 828761849185206420) (lf 53332555702301) (lf 3408183)) (node (lf 1253401) (lf 1468220762757849094) (lf 129757741858980) (lf 3211631)) (node (lf 15100813469) (lf 14027448519) (lf 1153054011731607728) (lf 1835104))) (node (node (lf 40133852209157) (lf 8707709976289488437388) (lf 122610110881991) (lf 3178761)) (node (lf 46732801122323) (lf 4094074925) (lf 121510330736797) (lf 3227975)) (node (lf 101715631349897) (lf 12101532530700077023300) (lf 1621353596925313064) (lf 3416479)) (node (lf 55528894275589) (lf 62128917192781) (lf 111830139851395718072385586) (lf 55528894275589))) (node (node (lf 110511187370117) (lf 11216124826914660876304) (lf 15101272277) (lf 3293467)) (node (lf 117108257235091) (lf 1135011022429913244) (lf 1843297) (lf 3375445)) (node (lf 12550627475) (lf 972888033719779464) (lf 139104127590605) (lf 1245208)) (node (lf 1368103) (lf 132505178579089) (lf 2097368) (lf 1368103)))) (node (node (node (lf 4630814725) (lf 101716168335497) (lf 51132995510293) (lf 141304224653533)) (node (lf 927837190414786694) (lf 11363716796102272647188) (lf 16846119067) (lf 3309867)) (node (lf 47830433718279) (lf 117111478853765) (lf 1876195) (lf 3514795)) (node (lf 122056126677134) (lf 13758931085) (lf 13577312605488242360368) (lf 138551887888456))) (node (node (lf 11208302727) (lf 7315267629) (lf 972894631594852500) (lf 3227907)) (node (lf 12013707411) (lf 319511) (lf 68725718491165) (lf 3350935)) (node (lf 10330320810210796666888) (lf 118210990497927) (lf 16040878279) (lf 3441009)) (node (lf 88521223381137) (lf 14966972615) (lf 958547) (lf 138554572243056))) (node (node (lf 40134926016521) (lf 11745419407) (lf 999917878962176150) (lf 3391763)) (node (lf 29138736029701) (lf 8389107757) (lf 1826911) (lf 3408201)) (node (lf 7969714099905612644488) (lf 12101532530700077006856) (lf 62129722662957) (lf 3539325)) (node (lf 125905692598437) (lf 62128917192721) (lf 1859795) (lf 125905692598437))) (node (node (lf 110512261177481) (lf 132503030833321) (lf 14564368537) (lf 3178789)) (node (lf 86321931657349) (lf 499745) (lf 1585320401457348688) (lf 3490133)) (node (lf 51131384569869) (lf 1695949) (lf 1080994217999302828) (lf 125354795368476)) (node (lf 11745435815) (lf 8855446076609906966728) (lf 17181638840) (lf 11745435815))))) (node (node (node (node (lf 1106053) (lf 26940786663461) (lf 6107603027) (lf 16846119099)) (node (lf 9887797121270329483268) (lf 434227) (lf 1794139) (lf 3227943)) (node (lf 117110136316053) (lf 46734143692805) (lf 141302345490641) (lf 3490135)) (node (lf 6936696433977169445004) (lf 5436448837) (lf 16175194319) (lf 117659019165736))) (node (node (lf 13221601413) (lf 828755251310133384) (lf 102762974726246480931749908) (lf 1153060609606779068)) (node (lf 6493974569610265067656) (lf 103915996995749) (lf 53332555816989) (lf 3375413)) (node (lf 118207768879251) (lf 954875284611965060) (lf 107598678076773038304280612) (lf 3424613)) (node (lf 6509830173) (lf 1695823) (lf 141303419363505) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 52232641372183) (lf 3350935)) (node (lf 7748434236364146507923) (lf 12416524441) (lf 121510733455517) (lf 3506497)) (node (lf 1261025489527668744) (lf 1646665) (lf 15168225446) (lf 3359091)) (node (lf 1351717) (lf 8781650092566125265038) (lf 974899) (lf 1351717))) (node (node (lf 110510650499207) (lf 3288703017) (lf 14564384981) (lf 3424537)) (node (lf 46732801187861) (lf 139100906021045) (lf 15101321435) (lf 3162443)) (node (lf 1269787) (lf 114912455614601) (lf 68726792429613) (lf 138548129792016)) (node (lf 125906229502117) (lf 123709085573265) (lf 8389566549) (lf 125906229502117)))) (node (node (node (lf 1089541) (lf 10920940888539839889416) (lf 14698586323) (lf 14020088513050675347516)) (node (lf 112710479126669) (lf 12550824083) (lf 8255135771) (lf 3424553)) (node (lf 117110136283269) (lf 55531042021381) (lf 141302345441489) (lf 3318163)) (node (lf 8117414155484147122316) (lf 7315497029) (lf 131957436039342) (lf 123157382692916))) (node (node (lf 1105927) (lf 1433773) (lf 117112149942421) (lf 17249050849)) (node (lf 7674638256168252850312) (lf 103915996881045) (lf 68725987057749) (lf 3506485)) (node (lf 14429642899) (lf 47834058006599) (lf 125909316706469) (lf 3228009)) (node (lf 6509830161) (lf 6375989319) (lf 1153054011731837136) (lf 125359358771296))) (node (node (lf 40133852209159) (lf 15906218149) (lf 12618104419007622332438) (lf 3514795)) (node (lf 46730922074131) (lf 12550824091) (lf 123709890863261) (lf 3227973)) (node (lf 119309428007063) (lf 57729259986953) (lf 62129454227497) (lf 3219847)) (node (lf 55528894308389) (lf 62128917192783) (lf 811091) (lf 55528894308389))) (node (node (lf 84122371432581) (lf 7583703081) (lf 14564384969) (lf 3162395)) (node (lf 83418980840616371454885892) (lf 139100905971869) (lf 14967070935) (lf 3293515)) (node (lf 12550643867) (lf 119310502109321) (lf 132507057823917) (lf 109961363914776)) (node (lf 1026915284316102788) (lf 114912724066449) (lf 7852433461) (lf 1026915284316102788)))) (node (node (node (lf 4630585349) (lf 101716168335525) (lf 14698569875) (lf 14020088509751603462204)) (node (lf 11745239183) (lf 11363464594523139899412) (lf 16846151899) (lf 3162411)) (node (lf 1677910035) (lf 125907840344261) (lf 9445746396616225063072) (lf 3440993)) (node (lf 122056529363094) (lf 14027432077) (lf 13577312605488510992432) (lf 123158724870216))) (node (node (lf 2617434119) (lf 1417261) (lf 121510330671253) (lf 3162371)) (node (lf 82814444134824463330082835) (lf 846776247694688404) (lf 68725987057693) (lf 3424567)) (node (lf 18143619768341) (lf 118211393167559) (lf 125909249589412) (lf 3285391)) (node (lf 10805780625) (lf 14966989007) (lf 1153054011597390000) (lf 131956697071716))) (node (node (lf 40134925950981) (lf 11879702695) (lf 119311441649815) (lf 3293453)) (node (lf 15944596496389) (lf 4094074909) (lf 139103053717661) (lf 3293511)) (node (lf 119309428072601) (lf 12101424440460528091144) (lf 1941613) (lf 3441021)) (node (lf 10773348923201055662084) (lf 62128917192777) (lf 2056419) (lf 10773348923201055662084))) (node (node (lf 110512261111941) (lf 97318524493969) (lf 123709622493337) (lf 3326235)) (node (lf 99516339626131) (lf 1135011022429847708) (lf 53332690051153) (lf 3391829)) (node (lf 14698111123) (lf 972891882211819656) (lf 139104127590573) (lf 98966515908636)) (node (lf 2751782919) (lf 123709085524113) (lf 2097336) (lf 2751782919)))) (node (node (node (lf 10000343173) (lf 101716705222821) (lf 12544308438262509879364) (lf 141304224653501)) (node (lf 1187857) (lf 93091568025196665124454420) (lf 9224371956933029675162) (lf 3326251)) (node (lf 5838675991) (lf 125907571875973) (lf 1876069) (lf 3539297)) (node (lf 1318945) (lf 15906611405) (lf 13577312604388730732592) (lf 1638472))) (node (node (lf 13355786375) (lf 4094009381) (lf 990909030104334484) (lf 3252619)) (node (lf 10403111059) (lf 1396180759026647062) (lf 105181121517887267174711324) (lf 3375425)) (node (lf 10330320810210796666888) (lf 13490512007) (lf 15235342503) (lf 3457393)) (node (lf 123705863938201) (lf 16040714439) (lf 958515) (lf 1966192))) (node (node (lf 40134926082057) (lf 16040452263) (lf 972895731106496662) (lf 3178773)) (node (lf 46730922074117) (lf 8389107741) (lf 53332690034775) (lf 3424585)) (node (lf 7969822190145161576596) (lf 114912455614661) (lf 68727060930637) (lf 3383707)) (node (lf 99517145063557) (lf 101553901283135817486237712) (lf 1859763) (lf 99517145063557))) (node (node (lf 110512261243017) (lf 132503030800529) (lf 15101272265) (lf 3195173)) (node (lf 99516339658901) (lf 175925887369248) (lf 1585320401457348640) (lf 3539285)) (node (lf 85837127663781805736280084) (lf 1794253) (lf 1135039063399170220) (lf 131951865233436)) (node (lf 11342766215) (lf 8855378520966094717072) (lf 2056315) (lf 11342766215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c3e1c74b0e2d 0xae23e3c4ff0f8b 0x1132084c10903be 0x9340c347c9880a) (w 0x172c20f47cb8496 0x1d5c37d87cd8c1a 0x1c9c394864b0c9a 0x1564182854d0a5a)) (q (w 0x1ac03a800c8f9f 0x1f4e3aa87248fa3 0x171422547d58e76 0x194c380844b88a2) (w 0x242228c1450cc6 0x38414d4091873a 0x1c022e2c2870bde 0x1f6636d87d78ebe))) (q (q (w 0x1d4a3edc75f0d65 0x1f7e38a87dd8eaa 0x1f861ce8399031d 0x1f8e02680530009) (w 0x15123f2c2610139 0x47c0a047e78bbe 0x1fae3eb86628fd3 0x139c1c147ed889a)) (q (w 0x174c22647ef89da 0x3e400647f18b8e 0x1fce21c843b0056 0x323fac4050845) (w 0x10f23fbc0f30206 0xa6a3fcc10f063a 0x16f416b87fb81b2 0xb0c2fd47fd8ba6)))) (q (q (q (w 0x120c24087968fff 0x1dbc23f87708f2f 0x1d5433c476f8f2e 0x1c043af86f48cf3) (w 0x20063aa86c08ee3 0x1752401c75f0e25 0x1aaa2eac6530e8e 0x1d5437b47478e96)) (q (w 0x1c02403c715100b 0xcec2a348039006 0x202e38e871a9013 0x203e280880d8d8e) (w 0x5aa408c8010d51 0x1aa414e448f891e 0xcec22f48138c92 0x205e3a586f8902b))) (q (q (w 0x10e240cc4eb08b9 0x7fc023481b862a 0x19c63a78670808f 0x110240ec1db0469) (w 0x1874299481f862a 0x12842ab86289043 0xa5e14382969047 0x19ea412c56b0c55)) (q (w 0x41c3d2467b8c9e 0x1c3c37748278f26 0x20a6116837b0d3a 0x3ec415c28d0565) (w 0x20be07d800c905b 0x108621085bd0851 0x1a7e11686470d3d 0x189a418c5d10a51))))) (q (q (q (q (w 0x135c21d483385de 0x131c26a8382906b 0xdd41c88376906f 0x20ee3aa86a89073) (w 0x20f626c85710c55 0x1bf441fc71d0d5d 0x1094421c29d1083 0x211e2f78287108b)) (q (w 0x212624184710f29 0x212e39487410df5 0x140a426c529084a 0xcf422f484f900e) (w 0x214e40882fe90a3 0xa7e14f85d3084d 0x1bf242ac84f0851 0x17bc42248578e3a))) (q (q (w 0x216e16185f690b3 0x1e3242ec5570c55 0x1284313485f858e 0x218e264838290c3) (w 0x8b2432c5d30849 0x7fc114469d8d3a 0x21a6268883290cf 0x1244435c3990705)) (q (w 0x105c0b9849e90db 0xd0419c879490df 0x1d1e3a387568f2b 0xb8c30888718536) (w 0x21ce2f480d9096e 0x1d5a43ac8370fe5 0x1d1c30848778e96 0x20be087882e8e8f)))) (q (q (q (w 0x73c1378853052d 0xde401082b690a7 0x1104269839305ee 0x10441c1800d062a) (w 0x178a43cc5e1081e 0xe0c146887b8926 0x10ec18e8315001a 0x21e64178879087a)) (q (w 0x135418a810b0881 0x103c2088383001a 0x135440f487d90ea 0x110240fc40f0706) (w 0x1f4418a83790726 0x1f4620784110706 0x160443fc5b30c69 0xd7c1c184c51103))) (q (q (w 0x10f421d83150636 0x3d400647d18fa2 0x1f463e88883820a 0x572442c8110535) (w 0x21b421d488780f6 0x220e441886d887a 0x222611984970c11 0x10f419283231101)) (q (w 0x1034097800d021e 0x1034441845c9117 0xa4430d85e29107 0x220c0a481270876) (w 0x20043a94883881a 0x1aa43aa868c9003 0x153c14c820d111b 0x592447c1cf04de)))))) (q (q (q (q (q (w 0x1d2c361489181fa 0xe6c2bf48938d1e 0xef424c84f2912b 0x10ea44bc19b032a) (w 0x1f4230dc5e30c36 0x1f462a080450672 0x14da442c88505fd 0x181c2f148998636)) (q (w 0x21d4086881e9137 0x80c117823310f2 0x1d1c14c481f8586 0x1d1e2f482e3096e) (w 0x207e23c881f0bf5 0x21d243cc2870535 0x22760228345081a 0x81444fc2c90bf5))) (q (q (w 0x228e16b82fe9143 0x1c5c452c74b0dbd 0x1404454c35b114f 0x1ade3a586b69157) (w 0x15fa456c7490c79 0x22be2998537049e 0x15fc124824f0455 0x22ce30485e29163)) (q (w 0x10fa176c2ed0469 0xad415c85e10c42 0x22de3a5868e916b 0xbb245cc4a1087d) (w 0x22b437542ed85ce 0x1842456c37b000a 0x207415a48bb8fbe 0x194c35982be917b)))) (q (q (q (w 0x23061438298917f 0x149a461c7490dd5 0x1d5436e48c58b92 0x23261aa88c78dee) (w 0x232e0b884c9093d 0x14ca466c28b0469 0x15d429a48cf8aea 0xa3c30285e291a3)) (q (w 0xba41788234851f 0x218e26c886291a7 0x342bd802b0749 0x5bc05d8383046a) (w 0x234c0c8818d02e2 0x180c43743a590c6 0x23c0458383001a 0x9521d2c863074a))) (q (q (w 0x2ec11a800d0052 0x18a40c8818d0c0a 0xff41ca8397014a 0x97404e88d3074a) (w 0x191c32240a590c6 0xe5e14680c684ab 0x14dc12485ab1129 0xb0c0f085350456)) (q (w 0x107c2e78524874b 0x16ae32486f70e4a 0x1c1a322c0450405 0x21be35c86478e3a) (w 0x4ca224c5f10891 0x3dc41548d5817e 0x42446bc00d1057 0x236e0e7820c91b3))))) (q (q (q (q (w 0x95c10148dd8a9e 0x125430185e291bf 0x39c211449589e6 0x8d2279c5ef0962) (w 0x180c30283830af6 0x218c469862b0c4e 0x73c2a8852890c7 0x1abc16c85c491c3)) (q (w 0x239616c829a91c7 0x101422448e7850e 0x23a61eb85028893 0x17d245dc8bb09fd) (w 0x6cc05748eb88ce 0x95c10d820291db 0x1a4c137821091df 0xf5c1ad86e30c9e))) (q (q (w 0x23ce02f88f18aa6 0x1e1e2da87870f52 0x112c437c86f057d 0x1b9247ac11f050e) (w 0x237c2da48f78ca2 0x23ee38e86e291f3 0x23e43df48fd8d26 0x1e7c1da805f11e2)) (q (w 0x1e343d28479068a 0x150402281f5065a 0x23b43c148f98bea 0x16c06c88ed8ed2) (w 0x194c33181450282 0xafc1e083b50d66 0x47c14383450f3e 0x1e4c23c81ad0be2)))) (q (q (q (w 0xb0c10d821d0f4a 0x1140fa87ad11f2 0x194433648f98bea 0x1e9247fc1470cdb) (w 0x1dd447c890191d6 0xc1420f48f98bee 0x1dde06d87769207 0x1d5a482c3c90a05)) (q (w 0x18342108907902e 0x14d429b85570602 0x172c21149098bce 0x193c3ab86fd0c22) (w 0x242e35586af0c96 0x24362f382d90b8a 0x1e4c487c0e1095e 0x12489c85b1223))) (q (q (w 0x242a48ac63f0c7a 0x24243dd490b8bce 0xa5c2e681c7039e 0x179c16c890b0536) (w 0x1be42114909895e 0xa6c3ab85d30c96 0x245e2f3890b0c22 0x244c29f89090f19)) (q (w 0x242647c877501c2 0x31a3e3c7c7028d 0x178c0068609093a 0x8cc15182ad03d2) (w 0x182c10182c91233 0xe542c0491b8bee 0x1eda48ec5b10b6a 0xd623c4c78911e6))))))) (q (q (q (q (q (q (w 0x95c48e491f8aa2 0x7d41018789045e 0x15642d887be8f13 0x173c13285250aae) (w 0x1c94349841f0422 0x1b8c324864f0dee 0x17c2a883590dba 0x7d43c483050f1a)) (q (w 0x1e2625785e70c16 0x14dc2ab83010f99 0x1e4c10189190a6a 0x179c30586f70ea6) (w 0xf242da4919895e 0xc041cd83570afe 0x8bc12b85350a6e 0x11419682031236))) (q (q (w 0x192436e805f0c16 0x121422984571232 0x1e2427a841b0bea 0x244c4848347065a) (w 0x150429f88f90eea 0x23e4489878d008a 0xafa229c5f70eea 0x1d4435c860d0b9a)) (q (w 0x1c1c2ac86530c9e 0x247422787bf0e02 0x95c20285f1023e 0xcec10187ad045e) (w 0x7d419687bb0f3e 0x179c3058541008a 0x23e44898453095e 0x1640a247898eea)))) (q (q (q (w 0x194c05586630ed2 0x113c2bf87010746 0x10142f8811f0b6a 0x8bc12e8257035a) (w 0xd9410187ad0a66 0x1e7c19d836106d2 0x1504022832d0f1a 0x114c3c485f50a7e)) (q (w 0x182c3ba88f91226 0xd961c8832686c3 0x45426e840308b9 0x1be40a284ff083e) (w 0x192432586650e2a 0xd92229c7530eae 0x104c44d4365805a 0x242601681ea8f13))) (q (q (w 0x2412489c05f123d 0x155c32585b30e2e 0x114c1ac860d0dbe 0x179c196805f0aa2) (w 0x155c2d94453895e 0x140c30683c9120b 0x192432587150eae 0x12bc2f386f70df2)) (q (w 0x140c3e1868e9233 0x246e32886948f87 0xd5a35dc6510d75 0x3248ec503114e) (w 0xacc0848921851a 0x24960fe82349247 0x249e1eb855306b5 0xa1c14e492980be))))) (q (q (q (q (w 0x1944358492b81c2 0x1ac61cd83268ca3 0x14d429b892d8046 0x80a497c1e1074a) (w 0xdfc2f186090466 0x341938415051a 0x1142998535005a 0x24ce45385029263)) (q (w 0xf643e1c7c30415 0x17c478876504da 0xf743e14765835a 0x1e6c3b1826f00b2) (w 0x24c23b1c1ad0eca 0x31a3b2c53503c2 0x51c0a280c9022a 0x15b41c181ad093a))) (q (q (w 0x1e3402f89270f7e 0x192433286dd0f3e 0x178c2ff860d0ea6 0x7a40068415051a) (w 0x1f0e2ab8045065a 0x17c3b483d91239 0x1e7c3c680ab035a 0x97412b857f0b52)) (q (w 0x8c0138203045e 0x14dc180839b064e 0xcb43b2892f0f86 0xa6a2d4c60b008a) (w 0x38448647659216 0x242e2f387648f87 0x1dd429f85a91221 0x179c1a0833b0836)))) (q (q (q (w 0x10a22d4c361095e 0x15341eb83051192 0x24363cf87bf0f76 0x244625787c30ee9) (w 0x243248ec69b0459 0x12bc2f3833b065a 0x24c62e48524921b 0x9fc2d989190aae)) (q (w 0x51c02f83530f1a 0x19343b486650e52 0x1bec1e483d90c92 0xc1421488550dee) (w 0x6b4486879f0f76 0x12bc2f3833b0a82 0x10a62a887b686a7 0x1dd2375c6eb06f5))) (q (q (w 0x8d21a9c5a906a6 0x248c486c2eb05ca 0x77c49049198586 0x1e0a490c2b90566) (w 0xb3445e4923921a 0x248c49042cd8bb6 0x22f602281fd0586 0x248e20f85cb0c21)) (q (w 0x24d632486f70ea6 0x154402f83590dba 0x1e7c3dd878d060a 0x12bc19682d30bce) (w 0x1cfe3a0873e926f 0x24e6281859f0e32 0x153428188a706a9 0x114a49dc3d7060a)))))) (q (q (q (q (q (w 0x17cc10181ad04ae 0x15640e387bf0572 0x172c2e7860d0a52 0x1bdc3928753083e) (w 0x17c1ac86dd0c92 0x1eec3c683050aa2 0xcb445e89370f3e 0x179c19d8541008a)) (q (w 0x1e4c06d80c9095e 0xd842d4891106a6 0x15341aa43538eea 0x18b43df4453860a) (w 0x24ec3cf45a98f82 0x22f60d687bb0b52 0x1e3249bc8ef0b69 0x1b7c42d83550aa2))) (q (q (w 0x1c5c070864b0f26 0xc142f5850310aa 0x1efc1e48936927b 0x17dc0d6893b127a) (w 0xcb445e879f0f76 0x176c15b48bd808a 0x71c3c982ef1066 0x51c10780c901c2)) (q (w 0x193432786690d26 0x15441ac86e10dc6 0x6b40fe878d00be 0x1eec3c1830510c6) (w 0x12840fa832d0f82 0xd0419d879f0962 0x1e4c1618920927b 0x66a49fc0c901c2)))) (q (q (q (w 0x4543b481b3014a 0x24fc0a3814100b6 0x1e0c3c681fd11a6 0x140426e88f30f82) (w 0x192c32687170cd2 0xf5c22986df0dc2 0x1140fa84f5065a 0x16440d683410676)) (q (w 0x24f43dd879f0b52 0xcec2a088bd0962 0x8d420a828e814b 0xa3e0f181dd001a) (w 0x17bc3c184b110a9 0xa2c1678793031e 0x104c01580270bc6 0x24fc11a8383064e))) (q (q (w 0x18642bb85750602 0x14d429b861f0c3a 0x23cc3c681fd051e 0x16a40d6879f07ae) (w 0x14fc02281f5065a 0x2943e083410676 0xf5c42a428f8836 0x15ac18084b10f7e)) (q (w 0x14dc3c185ef01c2 0x85c43187930a6a 0x6b42fb81fd10b6 0x15ac47987be8c33) (w 0x19360fa832d0a6a 0x218e35487550cc9 0x24dc2b583650a65 0x1e3432688f30f7e))))) (q (q (q (q (w 0xa3c3cf85f70c32 0x7d419680a50f82 0x106c29f8541008a 0x2372052c3410676) (w 0x84041428f84de 0xd9612582b28107 0x1b8230cc4b11275 0x1b86334864d8e82)) (q (w 0xa423bbc0e10eed 0x1b840a340c38186 0x23764638424917b 0x249a49bc285056d) (w 0x1f8a45ec05f117a 0x14d249dc63f0c7a 0xd4c052493d8aee 0x201433240a58eea))) (q (q (w 0x24fe256841e86a7 0x18e631c86370009 0x51246cc2c311b1 0x1c043298663035a) (w 0x25062f8811f089e 0x1eac2028775065a 0x4ec17f4943814a 0x1ee429b8301084a)) (q (w 0x1a6c116823f0396 0xa243f1863d0c7e 0x1bd435c82bf0b7e 0x1c1c329864f0d7e) (w 0x17c408f844f0e02 0x71c20281f5065a 0xbfa09dc78b0412 0x1bdc32482098d82)))) (q (q (q (w 0x4ee29f813a847f 0x3243c084b10845 0xa1415882b5121a 0x193c37a86b9057e) (w 0x113c38087070ca6 0x1ee42f8811f0bd6 0x7f4161885b074a 0x71c4a180490276)) (q (w 0x1dd429f81f5065a 0x4ee05287ab080a 0xbfc3c5826f0b51 0x1e04169890d03fa) (w 0x50406480db0566 0x1ee24a1c5f7035a 0x8343de88af0a9e 0x99c1fc835f07de))) (q (q (w 0x1a6c0d9822d015e 0x18f406d863f0f02 0x95c0a0879d0ece 0x17c02c87e304ba) (w 0xb0c3c58203035a 0xafc14282891286 0x198c34586bf0d72 0x1c0438386530c9e)) (q (w 0xcb42f8811f089e 0x101429f804503ea 0xcb409d89410092 0x2943d584050eea) (w 0xd7e3eb86a68277 0x19a431fc7410d21 0x1fa43f5844e8f7b 0x250620285f1023e)))))))) (q (q (q (q (q (q (q (w 0x250e070832d035a 0x2943d5813b0f22 0x68c27f413b8eea 0x2516437844e8f23) (w 0x251e2f8811f050e 0x183430882431051 0x138426f83870b9a 0x107c27f8503057e)) (q (w 0x1bd438987510d72 0x1c0438386530c9e 0x179c2f8811f089e 0xcb40d68405095e) (w 0xd4c0a0494983ea 0x105c2f1494b8846 0x4ec4a487ac929b 0x184209dc775014a))) (q (q (w 0x2464101494985be 0x253e08d81449233 0xe0a46ac8d50315 0x1d2c333495182e2) (w 0x5044aac6c312a7 0x250e4a187ac92af 0x66444b816d0265 0xa143b484950366)) (q (w 0x1ae40a282bf00b2 0x1c1c329864f0cc6 0x47c19c844f0e02 0xcb43cf878d0be2) (w 0x1e32099c1ad09ea 0x97409985a911e6 0x1e0c17788d90406 0x14fc02281f5065a)))) (q (q (q (w 0x4ec4a187930c16 0x12562028775014a 0xcb424a80db1281 0xafa24ac775035a) (w 0x12543d649438ba6 0x47c3d64495814a 0x13ca4acc775014a 0x113a11fc2d7047e)) (q (w 0x25643d684050be2 0x2566052832d0e02 0x4ca4adc4f30f05 0x1e0c42d891904ba) (w 0x251c06480db0f26 0x14fc3d684050fd2 0x11433181ad068e 0x13d420d85f5090a))) (q (q (w 0x4ec24a89590ca6 0xcb40fa8775014a 0x4ce23c8344814b 0x1e1c3ca413b8f42) (w 0x125619683b50682 0x7d424a89010275 0x17d40528541008a 0x11e43d2413b8eea)) (q (w 0x1e34479879e892b 0x16d43df81f5065a 0x110c24a8345076a 0x11412b81fd0276) (w 0x17d405287750a82 0x1e1e431829c8277 0x4ee022813b0405 0x5143fe805b11d9))))) (q (q (q (q (w 0x1acc32986630d4e 0x17c44a38287057e 0x1e4c3cf81ad023e 0xcb41a283c1076a) (w 0x86c10e84950886 0x1140fa813b0586 0x17dc2fa80a50eea 0x86e05287a48277)) (q (w 0x4ec10d84670f59 0x128421d413b8bea 0x1c4c0a085030192 0x13141c144958cc6) (w 0x10f421d83990f2b 0x10e426987948f43 0x1e8405c800d0056 0xd04233840d08ba))) (q (q (w 0x103422e4795808a 0x18dc3a6867c8f43 0x9ac31bc00503ae 0x542f681170236) (w 0xa6c0a0814705fe 0x1aa433386c7052e 0x1c6c324864b0c9e 0x23cc28087150e2e)) (q (w 0xb5c14381ad07ae 0x17c447a464f81b2 0x2274327878291db 0xcec1a084670f3e) (w 0x7d419688ed0f5a 0x234c46a819a91db 0x1e343b481fd0366 0xd14479805b0782)))) (q (q (q (w 0x135c3f984790f3e 0x5143fe80c90f06 0x194c33186a70282 0x251c15f84030d66) (w 0x1e543d6811f0be2 0xcb414388ed09ba 0x16a410d804503ea 0x4ec30581ad0f26)) (q (w 0xbb449047958eea 0x207a3f9c1fd0586 0x23cc3cf881f8672 0xcb42d487f30f1a) (w 0x20bc305853f03ea 0x11440f48d5808a 0x11e42fd481f8a7e 0x86c46a879491db))) (q (q (w 0x3209dc7750276 0x1784146843f0046 0x76c12382b50456 0x323cac82f1242) (w 0x178c0ef88d58822 0x1e54466882f056a 0xdf41c0891909b6 0xb342338479068a)) (q (w 0x7f416189210bf6 0xb36022882f0a7e 0x1e5609d84f50f1a 0x1822466c943089d) (w 0x1141a283810276 0x2406192853691eb 0x16042d9863511f1 0x178c208800d1202)))))) (q (q (q (q (q (w 0x150415082a911ea 0x13d409d80a50a7e 0xdf412b8233045e 0x11440f8345076a) (w 0x3448088808543 0x13d415a88f5851a 0xd141da837d105e 0x7a444049198bee)) (q (w 0x10444a1c00d1103 0xd141da837d0bc6 0xa8448c82a70bee 0x13d41178257103e) (w 0x1142a0853f0276 0x1acc38088cc8543 0x182415047018be2 0xd141c082330276))) (q (q (w 0xbda150c045103e 0xd04233840d10ea 0x8bc09d80450542 0xf2444542a18466) (w 0x199c32587170a06 0x128408a81ad028a 0x1e7c21d845d00be 0x23ac233840d10da)) (q (w 0x1dd42a084f50682 0x1e54022882f0276 0x192e40f8257045e 0x199e05285f311f1) (w 0xadc43ac02d0019 0x10ec22085e10822 0x21d421f488b905e 0xacc15c85e1051a)))) (q (q (q (w 0x114417888b0cce 0xa344a148cd8542 0x23e62fb82b30572 0x2aa47ac2a311e9) (w 0x16cc3b180af030a 0x7bc208843d0a62 0x71c0418881001a 0x199c2fa88f5056e)) (q (w 0x233425084db11f2 0x14fc2a081f5065a 0x4ec166882f0eea 0x974117879509ea) (w 0xe041be82a104ae 0x207c3258345076a 0x25540a24083808a 0x512150c2ff030b))) (q (q (w 0x20c101464b80be 0x4ec02284f5059a 0x194c08f87008107 0x29404187a4859b) (w 0x7f448688d88107 0x199e16c860e814b 0x1d8e08a84dd08b9 0x45444b479589fe)) (q (w 0x11e443e4881857e 0x2b2466c045068a 0x173430848d9811a 0x1d4c48cc29b11eb) (w 0x19ba4a1c6490d52 0x119c44e466f8e9a 0x241244ec8cd0676 0x1d4417f860f04ca))))) (q (q (q (q (w 0x172c38086530d7e 0x1eb431a8947023e 0xcb444e83b50682 0x4ec2a081f509ea) (w 0x17a43ba81ad0436 0x1d8c28048cd85b2 0x1d8e2068713092a 0xafa466c8cd0f05)) (q (w 0x1c54233840d0f2a 0x194c32487ad0d66 0x172c35386a9128e 0x12dc439829b0b82) (w 0x17a416c88cd01b2 0xa1c10d81f5065a 0xa6a324c775035a 0x16e43cac66b107e))) (q (q (w 0x117408a82bf0282 0x193c32984dd0d66 0x1e043b182d701b2 0x10343ce889d07ae) (w 0xcb419d834108ce 0x6b4143821b03ea 0xca22dcc13b0eea 0x2a410a808b0a6a)) (q (w 0x6cc458843f015e 0x1e2c3b385f30942 0x23cc02d84950a06 0xed419c879d07ae) (w 0x1e0444e837d0782 0x5143fe80c90092 0x198c35387130282 0x47c20187010ca6)))) (q (q (q (w 0x16442dc87ab128e 0xcb40d686490b52 0x4ec3ba853f03ea 0x200c28042158436) (w 0x1b840a2421b8896 0x18241188580892b 0x14dc3dd45b98b66 0x193e0b680c68c93)) (q (w 0x20e04182150f25 0x4ec04183610f81 0x17d447581328107 0x32447f871e8267) (w 0x1abc48c413b89fe 0x1e4a10ac5e90eb6 0x194e2fd8361858a 0x140a370c08308fa))) (q (q (w 0xd840414763901a 0x1da40db80ae8f57 0x1ff6478804900ba 0x120c2d4879f0f1a) (w 0x7d43f9820304ae 0xd141e083b5065a 0x1fdc2fd848308e2 0x2ba3f9c083008a)) (q (w 0x17417b8767037a 0x95c47888f90092 0x80c3c5822f0466 0x1d9e3fb84f503ea) (w 0x1e043dc81a70c31 0xcb43b380a5125e 0x20c2a0853f008a 0x1fcc2d4879d0f46))))))) (q (q (q (q (q (q (w 0xdf41da83c10f26 0x17ec2388483068a 0x1b8404180450f56 0x18641b085f68c33) (w 0x11c42fd46198106 0x1c74395852c8dc3 0x1e2e03780a88ecf 0xa3a3cec05d11e1)) (q (w 0x17ea3d1c45311fa 0x120c2fd47f388fa 0x1e8e1eb87a2901b 0x234441fc9090a65) (w 0xc9c29b48738aea 0x178c148800903d6 0x233643983830c06 0x2334478c4130705))) (q (q (w 0x1e8c3dd487390e6 0xcb40fa85a90f3e 0x8cc2fa888310e6 0xb1c0228203045e) (w 0x1e8e14984710bf6 0x2336359875f0d15 0x17d444187a30f49 0xb1c02282030466)) (q (w 0x1e3414984710bf6 0x11c41a085fb058e 0x1e8e30c80830a7e 0x20d2441c62d0b69) (w 0xa1c44048f38822 0x66a440c7ad0be2 0x1c1c22788ff822a 0xcb444086b90e3a)))) (q (q (q (w 0x24163d684050be2 0x13cc48cc1b10f05 0x228a4acc4050dfa 0x6c43b4878304e6) (w 0x256438e86c7036e 0x1fcc3d28905033e 0x20c27a81f5058e 0x1ff2451c7ad0c32)) (q (w 0x228c101878d04ae 0xcb40fa85a90f3e 0xf041da83bd0106 0x1da23fec045068a) (w 0x220c05787bf0f3a 0x1e7c0ab81590f1a 0x17dc2fa82c711de 0xd141da83c10ffa))) (q (q (w 0x11419681f50f46 0x23fa0abc0830a82 0x1c1c224844f09ba 0xcb444086b90e3a) (w 0x1eb420285f109ea 0x67c11f891882b3 0x1e94137840502b2 0x1f442d4878d0f5a)) (q (w 0x97427a88ef045e 0x17ec16380450406 0x55c19d84830bea 0x55e0fa80830c32) (w 0x13ca11fc5f11289 0x186620284b1109e 0x1d920abc1570f81 0x1c1e2f482e301ce))))) (q (q (q (q (w 0x1fca3b2c5590c19 0xa44459479d858e 0xb4416785e28f47 0x1ff6163880c85a3) (w 0x1c741ec871b0a05 0xbfc3e886c70f3e 0x12dc383826d0f4a 0x6c40db87830ed2)) (q (w 0x8fa440c2d909ea 0xcb43d68897022a 0x116444485e29147 0x4ac0ca819b0186) (w 0xe041a244598466 0x49420187d10f46 0x56444b88a30f4a 0x14fc02281f508b2))) (q (q (w 0x8bc143829309ea 0x22020acc25d0466 0xa1c1178159033e 0x23bc2f982030f1a) (w 0x182c0418045058e 0x6c444b415982ae 0x8fc38381150f06 0x1eb4202832d03ea)) (q (w 0x13d43d1c2870f4a 0xd141e087a5095e 0x1fcc2fd84710906 0x55c041804502b2) (w 0x1e2e045878a82b3 0x592165c2cb05e5 0x1f4624182c700fe 0x1c6c38e86c705fd)))) (q (q (q (w 0x9b417f471b8a06 0x183c3a087589103 0x223c14785cd0d22 0x22262ac82d90bd2) (w 0x17ea451c2c70bf5 0x11c432948ff858a 0x1eaa329c1590106 0x5643c947ab82b2)) (q (w 0x1eac3f987a482b3 0x95c47c49058106 0xa34006820303ca 0x79649082b90566) (w 0x1be420f84050f59 0x14dc3ab83010e96 0x16cc2ab85810c2e 0xb4c30582a70c6a))) (q (q (w 0x1f3c3d346f98bce 0x1e9e2f388490f52 0x113c08a81b102b5 0x1c0c3d384050be2) (w 0x16e430887530eaa 0x178c01081e90bfe 0x1fcc305800d0832 0x71c2f384af11fe)) (q (w 0x6722dcc7f7056a 0x18242f180c50182 0x95c17b86f90b72 0x14fc196822f0466) (w 0x12bc16983c10702 0xef41da81e5120a 0x23fc241834506fa 0x56404187f70ca6)))))) (q (q (q (q (q (w 0x150427a860b0f56 0x1da2060c157008a 0x4541ec819b036e 0x1c0c38a844f0a06) (w 0xc1420f86f70eaa 0x1e0c0d385f10f76 0x120c3d684050f3e 0x24bc2f384af11fe)) (q (w 0x2414060890d0406 0xef41da83c103ca 0x23fc241834506fa 0x1eac3f981590fee) (w 0x14fc022832d0ca6 0x182c04184f50a82 0x8c417c40c182ae 0xb1c2fb415985ea))) (q (q (w 0x20c022820303cb 0x11f42fa42f58182 0x1e4a2dcc7a505f3 0x11c42fb82c50f46) (w 0xbe42dc84af0bea 0x55c06082f504ba 0x17d2041c4f50106 0x55e3da80c18902)) (q (w 0x17d217ac405128d 0x21c430745b988fe 0x1eb417a87a48ca7 0x17d417ac46b08ea) (w 0x154c10846f7865a 0x1d7c3df868b04de 0x47c1da87010b6a 0x17c23587ad068a)))) (q (q (q (w 0x80c3c685f504ae 0xcb437b879310b6 0x1dd43da85b90f3e 0x20c0ab81f5008a) (w 0xdf445741578a82 0x11ac1ac83450602 0xf044a84541865a 0xf063f7819b032e)) (q (w 0x1c743718541113d 0x17c2a982110d26 0x4d414980450f3e 0x1e3444487bb04de) (w 0x1bde0fa87bf0f82 0x14dc010857903d5 0xfac18b83790a66 0x11fc44f457988fe))) (q (q (w 0xa4c319853f0dee 0x55c04187b50c5e 0x21f43c146f7826a 0xa6c2e280d90f4a) (w 0xafc359875f0d4e 0x11fc3d685f1023e 0x1140fa833b0672 0x18bc3e082d90bd2)) (q (w 0xa1c0ab80830f6a 0x156429a87ba8d67 0x251c3d646f98aae 0x227421d83410806) (w 0x3643d28783099a 0x7d414d85c50192 0x1f0416c85e9065a 0x55c04187b50c5e))))) (q (q (q (q (w 0x23c422e4753850e 0x47c3d687ef0682 0x183c2e082bf022a 0x1d543a586b50eae) (w 0x1be43a986a90d56 0x14fc0fa85fb042e 0xb642f486330f7e 0x20c3da862f0f82)) (q (w 0x1e8e37b828702ae 0x109418083050c91 0x117420687a501c2 0x172c15f811509d6) (w 0x1d5c37e860f0b82 0x1d543a5871d0d6a 0x1aac35783450df2 0x1d4c1be82170d52))) (q (q (w 0x1e7c17a87a30bf6 0x7d437b82870d66 0x1efc29f8045065a 0x1f0416c85e90c66) (w 0x55c04187b50c5e 0xbfc0cf845885eb 0x14dc1cd853488b3 0x1d543548299038e)) (q (w 0x15e41a284590d82 0xb642f4829306fa 0x9bc143862f0f82 0x12042fd82c70f1a) (w 0x14d222cc6330f7e 0x15e62bf88af1212 0x97444487bb08b2 0xb1c101878d045e)))) (q (q (q (w 0x1f0402281f50bf6 0xa4c31987bf0c5e 0x14fc17a87750902 0xbd60ab80830f6a) (w 0xd6222cc48111fd 0x17c182821111fa 0x101408f823e8c93 0x19243cf833b0f5a)) (q (w 0xc0422046a9865a 0x172425085250d57 0x1d5c392860f0c2e 0x1a3c346874b0eaa) (w 0x20bc3cf805f0422 0x1dd402281f5103e 0x15642f2826f08b2 0x1efc2a7862f0f82))) (q (q (w 0x55c04187b50c66 0x1e4c2fd82c30f1a 0x1d7c38046b385ea 0x1eb416687508def) (w 0x1e7c2e6833b0c1e 0x1acc3d286490d52 0x11643ba832d03ea 0x1f042ac85e504de)) (q (w 0x18cc3df854f0c5e 0x1e340ab80830f6a 0xbd43c985fb0586 0x47c37b868a859b) (w 0xcec3f187ad0422 0x1924354879f0512 0x133444546a9865a 0x1d2431e86a90f4a))))))))) (q (q (q (q (q (q (q (q (w 0xb7c11687830d36 0x153c16682d305ba 0x1dd431787c103ea 0x1e34137804508b2) (w 0xbd43c985fb0586 0x20c3da86330f7e 0x13343c142cd82ae 0xb4c16f888b0d53)) (q (w 0xef41da85108d67 0x6843c1889d099a 0x1b0c35982ff033e 0x154c108868f0e96) (w 0x7d440f879f00be 0x1dd431787c1008a 0xb0c3c6826f08b2 0x1efc17a87930bf6))) (q (q (w 0x55c04187b50c66 0x2b404788ae8d67 0x6a41e483010ed2 0xbfc1ad8359033e) (w 0x1d2c38e86c30dc6 0x17c108868f0d26 0x2ba37bc7bf04de 0x1da429983f706c6)) (q (w 0x183c0cf81a90aae 0x1d7c35f875105fe 0x101411f87010b9a 0xcb419d87ad023e) (w 0x19a40a346f98bce 0x1e0c3a080db0342 0x154c10886f70d22 0xcb437c879f00be)))) (q (q (q (w 0x1a463df826f0f82 0x14cc2c285570b2d 0xd641ad8301079a 0x1d2c38e873d0dc6) (w 0x154c108868f0d26 0x37c0ec468f80be 0x198c345820b0286 0x1c04144875f0fc6)) (q (w 0x1eb408f8405047e 0x18f4347879f0676 0x1d3c3a4867d0e6a 0x1a5c34c869b0e9a) (w 0x1e9434882dd045a 0x9bc16687bb0d66 0xb0c101878d04ba 0xcb40fa85fb11de))) (q (q (w 0x18bc3e0853f008a 0x1dd40ab86330f7e 0x1ed417a879308b2 0x23dc2a0420b8106) (w 0x192410887bb0d2a 0xcb4137805f0aa6 0x1e7c23a87a50f7e 0x6844a0425d88fe)) (q (w 0x1e34052878301b6 0x11d43d687a504ba 0x11643ba820b08d6 0xcb40fa82f50f26) (w 0x18cc317853f008a 0x2960ab80830f6a 0xc1430b8907083d 0x82e48d820c82af))))) (q (q (q (q (w 0xbfa12ec95705fd 0x1c1a166c2df0342 0x12142fd42f58976 0x15060d887d08a7f) (w 0xa7431ec5d10a4d 0x1a4623385fa8d1f 0x154c10887bd028d 0xce4242469580be)) (q (w 0x17c108469b8682 0x2ba371c5530d67 0x12ec21146f7812e 0x1c0631985f68df3) (w 0xd72383c51d0a8d 0x21dc3934725918e 0x1e8e296860f0ea7 0x116a3d3c4e908b5))) (q (q (w 0x117a3d4c41309ca 0x17ac21247ab882a 0x1f8e23f85fa8fa3 0xd623f7c3bf0b1d) (w 0x1d2c39e47f78fb2 0xb8c25d829e903f 0x1d2c393429f81ce 0x1d2e42585248e4f)) (q (w 0x212627284c30a25 0x183a425c0751121 0xcb42a548778ab2 0x1e8a43ec1f50b06) (w 0x1bf23d1c3050ab2 0x1d4c30a46fd8ece 0x1ab414f46158a5a 0x12042fc429f8df6)))) (q (q (q (w 0x1ca63a087288ecf 0xae2444c6330bf9 0x207c36f488b81fe 0xf6c1ae859f0dbf) (w 0xcb42a3481f80ba 0x15ac312489183ea 0x227e01f8546913b 0xd72463c5df0561)) (q (w 0x177c15a48f787b6 0x95612a800491f3 0x24163df82710ed1 0x66a48cc4bb0f05) (w 0xd9415a4921812e 0x1b2636586c886cb 0x642365c3db0b3d 0x179c3d1492f804a))) (q (q (w 0x17bc07386f88f47 0x251628e85428df3 0x107a444c4811111 0x11fc2fe46fd8dfa) (w 0xdec46186ce928f 0x9340f746cf8626 0xf143f248c3804a 0x24601380908fcb)) (q (w 0x219a061c2cf0185 0x17bc49542cf80da 0x1e2e0de878a9257 0x23824a8c46f0bf5) (w 0x179c14f48e18bda 0xf060da83c0853f 0x19223e7c5e50f9d 0x179430a46498aa2)))))) (q (q (q (q (q (w 0x9c6138881e8c2b 0x123d1c54d0f45 0x18ec00246438c86 0x1632080048c77) (w 0x2da320c65b016d 0x1a5c11640b78cba 0x8b634c822c8cb7 0xdea32ec6e706f5)) (q (w 0x1bb41bd46978dd2 0x1b9e377837a8d33 0x146a1bdc6f106f5 0x1d7c320451b8e42) (w 0x2de3aa80b68c83 0x19aa32cc7410cb1 0x1d3432d466b8e3a 0x19763a6865c8cb7))) (q (q (w 0x18ea33fc74f0cfd 0x1d3c116463b8e9e 0x1a5e3a78696845b 0x1a1a340c7490d01) (w 0x1d2436a46878e92 0x1ba63a4872e8dab 0x1a62002c7370009 0x1c3c32b46998e6e)) (q (w 0x19d638786748caf 0x1b5a368c70f0da1 0x1c3c32146d78e1e 0x1b9e38786e68c87) (w 0x1a9233bc6bd0ced 0x17b444746a58d7a 0x9c62a982708d7b 0x14e2347c1cf0d1d)))) (q (q (q (w 0x12842ee86170aae 0x14b229cc441087a 0x20c414c46ed839e 0xb643c046ef839e) (w 0x1f4c37746f185ae 0x1b02377c5ed1076 0xb5c25d82ff1286 0xa62387c0e70bde)) (q (w 0x1d5c32887270c7a 0x153c2ac860f0eba 0x21da31ec5e9039e 0x15bc17b471d8bca) (w 0xae415a85350516 0xaca390c1e111f2 0xad2397c36505ee 0x1b2a39bc1e1051a))) (q (q (w 0x20a2365c2730ab2 0x149c294823d071e 0x102c1988914871f 0x1e7a3a0c44d0896) (w 0xad23a4c7bb060a 0x1ca4293474d83be 0x18f414c85c90d5a 0x15640e785ed0a9e)) (q (w 0x1d56180843e8e9f 0x18f631e85cd0e9d 0x6423a7c1ad11d1 0x18323afc2b91186) (w 0x1f4c3ee85270b92 0x36c21047818bca 0x20c61eb835c903f 0x21de25880db10a9))))) (q (q (q (q (w 0x223e0a383530841 0xd724a1c4b101b6 0x71c29449339266 0x107c06485cf0572) (w 0x15f24abc5eb0842 0x1f4c4ab4959849e 0x219414d4957900a 0x242a432c83b100a)) (q (w 0x165a485c9170b9a 0x45c48a49178b06 0xf3c1ea837a92bb 0x257e2ad837a879f) (w 0x25860a282bd0421 0x232a4b1c26f05fd 0x232e30184ef0826 0x31a4b2c66d0e89))) (q (q (w 0x5b41468415025e 0x19b44b0496781ee 0x1cc42b449619236 0x46c12a47318dce) (w 0x51c0a280df019e 0x45c067814092d3 0x25b6251841e92d7 0x3242ec4a110b9)) (q (w 0x14330496f812a 0x19861ce8092800b 0x25c608b80cb0281 0xb6c4b0893b1239) (w 0x19b44b886c905fe 0x135c086843a9277 0x25ce36f835c92e3 0x167a4bac0cb0c85)))) (q (q (q (w 0xd724bbc2130a46 0xafa4bcc05f060a 0x234053497b83ee 0xf54281497d812a) (w 0x46e08d895c92ff 0x1034232833b08b5 0x2606257850292bb 0xca24c1c0c90875)) (q (w 0x64421f839d004e 0x4c44284985821a 0xf7c32e86f290a3 0x1034232845c87bf) (w 0x1bce12f82ec8cbb 0x3ba4c3c23b0c2d 0x37c0a34005800a 0xe1c18840ef80a6))) (q (q (w 0x33c06584be8623 0x1bac34c89150e16 0xadc2ed8626897f 0x159c11d860e8d33) (w 0x183e498860e8477 0x8ea385c0b50009 0x253a11dc567118a 0x8f44c348c5809a)) (q (w 0x7440298212847b 0x1034232881483a3 0x51c01b870a88cb 0x84a01bc211028a) (w 0x14b2385c1470f7a 0xe6426d494f838e 0x2240504987887a 0x161c1a083c68113))))))) (q (q (q (q (q (q (w 0x286278809907d2 0xf1e1c3838b0f99 0xcd44c4c6d50dd5 0x13fc3e281449317) (w 0x116c22f84dd022a 0x263e133869c931b 0x229e28088a706b9 0xda490c1b31241)) (q (w 0xc14336891b1276 0x140c499871f0612 0x22a4281403780be 0x22a6203841e8613) (w 0x18a249dc955028d 0x19341ae49558c0a 0x1d4c29249918cd2 0x150c12f82348ea7))) (q (q (w 0x15cc2eb86050a8e 0x23124c9c62b0c4e 0xe6419449958cda 0x3ec4cbc43b087a) (w 0x6cc05449998012 0xe0404c83e909b6 0xfa630286248703 0x152226dc05f0f3d)) (q (w 0x17ec22b899b8b12 0x267e3de820e933b 0x10f44d0c30106b1 0x34334810f0c9a) (w 0x454098832d028a 0x119c4cc845d08b6 0x159c30a49a3881a 0x107a30ac1cb05ba)))) (q (q (q (w 0x21ac21e49a586a6 0x15444d1486b8876 0x150a4d3c7bb0f3e 0x269c3d249a98bae) (w 0x180430a49a789b6 0x190c12a869d06f6 0xf2c1e880cf01be 0x15442578933111e)) (q (w 0x128401b4615860a 0x1da44c9826d07b2 0xe0c2a880a10682 0x1e0c17788cb107a) (w 0xa4c30a85a90f82 0xde18289430b22 0xf44373840712d9 0x8444bc898f0796))) (q (q (w 0x19a4402863f0c9a 0xc142a885eb0cca 0x101c4628036880f 0x263c0e58212806f) (w 0xcd436986d7045a 0x19344bc83590796 0xaf40a286690c7e 0x18560fb8551060a)) (q (w 0x269c3dd879f006e 0x128409d403789b6 0x10342338439087a 0x4ee18084dd0f4a) (w 0x117c326832d123d 0x340a381310cd2 0x13c443580c9021e 0x119c4cc879f09de))))) (q (q (q (q (w 0x10ea369c7a5081a 0x1b4a48fc40d08ce 0xdc26d87bb0276 0xcd44c786488277) (w 0x3bc4b486430db2 0xf2c20388c512d6 0x1e7c1828551114e 0x18543cf40ef89ba)) (q (w 0x20f2077c7bb01de 0x4ea19ac62d05de 0xde26d803701de 0x512077c5530851) (w 0x101e108813b8f7a 0x1b92214c0ef1345 0xf5c137897912c2 0x3bc3df87a50f76))) (q (q (w 0xdc3cf84db0852 0x185601b87be8853 0x9bc28089610e3d 0x137430a83d70c93) (w 0x136c3cf80ef0852 0x12bc27f4037806e 0x136e25b84fe8853 0x51c30ac7c50a01)) (q (w 0x185630a81448da7 0x4c43dec34308bd 0x255c16989348f8b 0xde0d6803692c3) (w 0x1fe24b5c3370705 0xc641bc47f9881a 0xcdc278845a8633 0x126418a896a866f)))) (q (q (q (w 0x31c21e865d08be 0x103414680fb025e 0x12660338376818f 0x197641c832b06e9) (w 0x25ae22f812f0019 0x11bc06387f90019 0x31e237840d10a2 0x1da23fcc8390705)) (q (w 0x116c27787f900e2 0x97c1014337866e 0x17743fcc5470a86 0x814006833712db) (w 0xe0c0338838866f 0xfe41bb49a38ed2 0x13c44d149a780ce 0x4c442884610826))) (q (q (w 0x25aa19ec46f067a 0x11bc19b8009082a 0xcde01b833b067a 0xdc2040c0810cb9) (w 0xdc219ec3770046 0x12bc4c6496b8656 0x8144b687c10f4a 0xf42a3498d80b2)) (q (w 0x1c428865d0bba 0x18b419d898d0cbb 0x25b422d498d88de 0x1efc2a7864909ba) (w 0x20419e83c9040a 0x27c32e8205026a 0x263419d87bb00b2 0xdc2378337018e)))))) (q (q (q (q (q (w 0x31e07d843c8103 0xcde27f88070845 0xdc23780810be9 0x2062498608806f) (w 0xda324c4150019 0x24341594037835a 0xdc3d6465d821a 0x230c2f082b6806f)) (q (w 0x25b631a85f4900f 0x18b44c6c4790be9 0x26ae1dc858e9347 0x14024d6c4af0f9d) (w 0x26be1e58355075e 0x8924d8c32d08b5 0x215c20f49b383fe 0xc2c3e649b58e56))) (q (q (w 0x1f7440285e50aca 0x25862f28960936f 0x150c4dcc0a50a89 0x26f618d81ee9377) (w 0x6ae0d583d90a01 0x17e24dfc0ff0565 0x10642f145f98c5e 0x270e24085f89383)) (q (w 0x1b2a4e2c56b0c45 0x109a365c3db12e6 0x12042fd497390ae 0x11b40958818938f) (w 0x206601e889e88db 0xb642ac87530c2d 0x200c22647538bda 0xcbc375489f89fe)))) (q (q (q (w 0xf761ee859e9393 0xc4a4dec31d1379 0x7ba4e5c6390d9a 0x14d21b2c2b506ca) (w 0x1bf24e6c56f03ce 0x69c30c46fd860a 0x150c04185448c33 0x27462c18544939f)) (q (w 0x1dc4481c5eb1205 0x275631685f693a7 0x56a4ebc51d0a69 0x14ca4ecc0fd00de) (w 0x27762ab89db8a3a 0x80c04b8257014d 0x11e44de844093bf 0x207e182881e93c3))) (q (q (w 0xdc24f1c51d139d 0x1e824f2c46f0676 0xc6c21c47a188ce 0x1d2c21249e788e6) (w 0x27ae12380a693d3 0x227a4f6c3050841 0x27be25284df0812 0x157c47487df0c2d)) (q (w 0x8f417f47df8966 0x122c211423d85ba 0x47c227448b8912 0x27ce28e85e293e3) (w 0x10ea31ec2d90c79 0x250a4fac4390056 0xa3443a49438346 0x50243ac2b90566))))) (q (q (q (q (w 0x6b40a049f781b2 0x21d643a843e93f3 0x27ee06d84b10841 0xa6a4fec4830be9) (w 0xb5417f49ff9082 0x78415c4a0184d6 0xeec0cd4a038582 0x2816073829a8777)) (q (w 0x10fa503c24f03d5 0xcec1ba4a098a62 0x283626b86289417 0x1cb24b5c33d12d5) (w 0x18bc434420b8416 0x283e328872c90d3 0x117a2fec47d0bf9 0x221a508c45d077a))) (q (q (w 0xb141594887836e 0x6dc03c815a9427 0x10ec1cc843c942b 0x261e4c3843a942f) (w 0x17d250cc2650449 0x10c22e4a1b8c66 0x10342338a1d88b6 0x2886316885a943f)) (q (w 0x150c10083c30b1d 0xedc4784a238a8e 0xddc41c845f08c2 0x23c601e804108de) (w 0x144a512c46b1435 0xaa429a4a27836a 0x28ae02d81449453 0x1102516c1011069)))) (q (q (q (w 0x104421d4a2f8636 0xfa62b583e89463 0x572519c2530afd 0x147429b4a35822a) (w 0x28e62768510946f 0x16724ffc9ff0849 0x17d251dc27307b6 0x9bc2ce4a3d8c5e)) (q (w 0x1fe44788546947f 0xac15c48f18676 0x14d446883270c3e 0xb0c0f086910a6e) (w 0x290628e88f08d23 0x50a521c62d0be9 0x71c29d4a4586a6 0x291e0ff82268a77))) (q (q (w 0x14ca524c41308b9 0x1774503c537140e 0x20e041845e9497 0xad2083c1070569) (w 0x58a526c1e101e6 0x9340f54a4f80fe 0xcf41cd832a94a3 0x3843f44a5386e2)) (q (w 0x295e3f882be94ab 0x118422e83430c91 0xd0c04a80468c93 0x296612d858e808f) (w 0x296e0f0828b0561 0x234c2c482790b61 0x9e411445b18c56 0x11d42fa4a5d83fa)))))))) (q (q (q (q (q (q (q (w 0x14cc125890894bf 0x209431185d70a6a 0x2552484c62d0ad6 0x9524aac23511a6) (w 0x24d2530c0d501d2 0xfac1c14935895e 0xa9414843eb87c2 0x1aec37f40bd817a)) (q (w 0x206e265881a854b 0x1a04091897b03ad 0x298e34e891d0c86 0xb8414c82410c2d) (w 0xbca532c7dd1076 0x22ea179c22f0466 0x1d32533c4b705be 0xc14294474d821e))) (q (q (w 0x29ae2f082b494d3 0x17e624082c50bf1 0x16e2536c1e9064d 0x79c49e4a6f8c5e) (w 0x155c169862894e3 0x11e032804694e7 0x1f9a511ca230ff1 0x120c47f4a7584b6)) (q (w 0x29e616286e094ef 0x1fd22fec2c50bf9 0xf642814a7b895e 0x266e0fe899a94fb) (w 0x15141dfc3bf0689 0x2a061ca853294ff 0xdc24bfc4ad12fd 0x297a541c32d0792)))) (q (q (q (w 0x3243554a858c5e 0x1bde13b86f6950f 0xbfa544c30113b5 0xcb41ba4a8b835a) (w 0x2a3e0168326951b 0x22ca548c3010a55 0x22ce16880c302e2 0x11a519c3a31465)) (q (w 0xb0452640478262 0x2a4e16287f2949b 0x26da376c5ed0dd9 0x17c44f849b78972) (w 0x21962f7886493e3 0x16aa4bcc55112f1 0x17b434745ab8bd6 0x21de0d188768d1f))) (q (q (w 0xf1a307c5e50c1d 0x8e411d43c78bce 0xe061be83808477 0x295a365c54d0d95) (w 0xa345264a578be2 0x26662088998949b 0x8ea1e3c4b9078d 0x2e43d5423b8bca)) (q (w 0x128c256837a8f57 0x35e06b8974952b 0x18ac34c85d91411 0x43417784d70c4e) (w 0x16d42c5838292eb 0x15f4194821f06d6 0x8d4016839b03de 0x93c21d843f0566))))) (q (q (q (q (w 0x17642ed86050c06 0xbbc41986990c56 0xa722c5c4d7021a 0x1c9420f4a0983aa) (w 0x2a5e20283050e4b 0x64254cc841052d 0x20ca54dc8c3036a 0x18aa419c6030992)) (q (w 0x1f5c52b4a9d8736 0xe645474a9f8fb6 0x298454a4aa18a6a 0x17bc48184251547) (w 0xa745078528954b 0x1fac3e44a0f8bda 0x47c0a147eb8282 0x2aa612d89aa954f))) (q (q (w 0x11324dfc2c1137d 0x49c0064aab8232 0x1c342714127825a 0xa2415f412d8d2e) (w 0x197c07546978242 0x8e40ec40eb8c72 0x48409180ea8e1b 0x4bc3244aad823e)) (q (w 0x1ea2557c00909d6 0x1b6419947a98676 0x2ace2ee843e9563 0xe26280838909fd) (w 0x276a55ac3cb1051 0x2ade2b5851d1542 0x1a26321868903f1 0xf7e1ef82691051)))) (q (q (q (w 0x16ca370c2c70dc1 0x167255cc24f048a 0x128c19b4abb87ae 0x47c3f54abd89be) (w 0x263c17f47eb8be2 0xf2c1978354957f 0x136e0d384da9583 0x20a254ec3991539)) (q (w 0x841114ac38aca 0x17940ab4ac58452 0x94c128819082af 0x2b264928548958f) (w 0xa6414d80190c6d 0x7fc1a185468c6f 0x3ae05a80ea9597 0x2b3627084df0dd5))) (q (q (w 0x2b3e1cf83950a21 0x28162f782d71409 0x1102568c3031159 0x11ee18e810508f6) (w 0xcca569c03f0689 0x59256ac6eb0daa 0x50a56bc1630172 0x15844144ad981c2)) (q (w 0x82e105852695b7 0x2b76109888d0531 0x2b7e2f681cf050e 0x2ac254fc11f153d) (w 0x174c4f84ab184aa 0x20fc29a4ae1857e 0x2b8e090844c907f 0x32572c0f502bd)))))) (q (q (q (q (q (w 0x2b9e0ae80fd01e2 0x1102574c32d08a5 0x12a43064aeb821a 0x17c1094aed8c02) (w 0x2bc634f873895df 0x2bce0cf84a10321 0x24e214ac29505fd 0x156c4144af58ab6)) (q (w 0x24ec17f455d8aba 0x241e48389029277 0x17b414c4af78c1a 0x224c1094af9839e) (w 0x50257dc2ff1127 0xc144324afd822e 0x118c288486581c2 0x12a4454446389d6))) (q (q (w 0x99c10948a9860a 0xe342814aff8396 0xd72580c3d106ba 0x7dc48a4b0380be) (w 0x12243064b05923a 0x47412a4b078c02 0x12b44144b098232 0x1e4625b87909617)) (q (w 0x2b82586c4ad0a05 0x2b8608f80330062 0x20a2587c1231229 0x2452588c2fd12fe) (w 0x4740a14b1381d2 0xe41084b15809a 0x167258bc3330066 0xcca1d9c3b30756)))) (q (q (q (w 0x95436c837b1152 0x1b660fa85468667 0x83e107870d0421 0xebc00b834b0d9d) (w 0x1f24245844f0286 0x10142118425071a 0xd2e185893e802f 0x1c3616a81d3052d)) (q (w 0x22b6183832f1159 0x18ac34c8557129d 0xea41d88594927f 0x954199851a8753) (w 0x12e425486ea8763 0x10941c689ca929f 0x173430649cb8846 0xc0c19888ac9633))) (q (q (w 0x29460128a50915b 0x2c6e198805106b1 0x7dc2278033041d 0x83e33f863b0246) (w 0x76233fc57703d5 0x9bc2cf41d98482 0xebc1d583548483 0x2c7e5328636963b)) (q (w 0x66a590c30b1599 0x185a04dc1290136 0x173414c4b2385b2 0x2c9e16a869c964b) (w 0x113a592cb250c21 0x39c3b64b298662 0x113a3b6c7770ed6 0x1dde08a814f151a))))) (q (q (q (q (w 0x1dea546c1231651 0x1d823bdc1b10372 0x5923b0c1b1036e 0xb544144b2980f2) (w 0x2cb613f82289657 0x28da296c5590a59 0x12c0a24b2f83c2 0x12bc244812c8097)) (q (w 0x9f411a4b318972 0x5bc11a427d84f2 0x6440c5808d1667 0x23242124b3591a6) (w 0x2cde0b681969193 0x2ce616a81d30531 0x1e5e3cb8a4f0f3d 0x56a59dc1f90d2d))) (q (q (w 0x2cda59ec0690252 0xc1c5684b37824a 0x33c06f825495a3 0x10941828016967f) (w 0x2d0e1d48ab09683 0x151a5a2c48102bd 0x1fbc2a24a7f94fe 0x2d160df8b44968f)) (q (w 0x2d263c180db0ee9 0x1b2a5a5c5c9071d 0x18d2365c30500b6 0x1f8c3a44b4d8b5a) (w 0x2b1613c8ac4969f 0x17da527c483149d 0x77449e4b518c5e 0x2d562c4854496a7)))) (q (q (q (w 0x124522ca450849 0x2d5e15c82270192 0x23ec3e48b1d0259 0x1cac25c84a90fae) (w 0xc1429687cf0e46 0x10941a987e88f9f 0x6bc53e4b1d880a 0x2d6613c822a94fb)) (q (w 0x7ee13c81fb0451 0x213e48183d7109d 0x20143358647002d 0x25f25adc6b50d72) (w 0xbbc445497d80ca 0x15de2bb82349117 0x296c463893d0469 0x89c115825705da))) (q (q (w 0x241e4838610918f 0x296e30085671585 0xae4169890702ae 0x1d925afc0ff16bb) (w 0x1b7456047659262 0x1ed4257893516be 0xae41698405060a 0x273a498c79f01fe)) (q (w 0xa2c11a87bf0b12 0x146448382d30566 0x1bec39485290b92 0x1ed425789ad1206) (w 0x1e7c07f8405060a 0x116449881c703b6 0x2b042028b5c9263 0xc1425789610dba))))))) (q (q (q (q (q (q (w 0x26b6034800c92c3 0x291a5aec27d0456 0x32523c00d00d2 0x291a5afc22703fe) (w 0x2584523c0f30206 0x241c16f878292c3 0x25840e385290b92 0x12bc48186fb0e52)) (q (w 0x1e7c20283050f6a 0x26b2498c4591262 0x18d42fb496180e6 0x8d414589be96c3) (w 0x69c4274b63921a 0x24c649887c0909f 0x225629b88950a69 0x2d665ae807316b1))) (q (q (w 0xa345ac88950f75 0xad448682e505d6 0x225607f82b911f2 0x22545acc1e10f75) (w 0x94417b48959262 0x23e415a85350516 0x1eec17bc1e11406 0x2d96358853496bb)) (q (w 0x24c444a8a4716b9 0xae244ac93116b2 0x2d7a498c0ff121a 0x95c49882f70206) (w 0x29344b0822b044e 0x179c2f587b903c2 0x213a081c7fd112a 0x1a453f42578962)))) (q (q (q (w 0x23e417681fd044e 0xbde52384430572 0x8a23dcc6c90e89 0x151453f825b00d2) (w 0x2d8c4df81fd0bbe 0x26d4294406985de 0x76c03445298bd6 0x76e4e187b480d3)) (q (w 0x76c2d482570f05 0x1a42fb860b080a 0x40c17b879f0886 0x187c29a40698f76) (w 0x231a0edc2b911f2 0x29344b082f783c2 0x1a63fe810300d2 0x40e0fe82770445))) (q (q (w 0x55a427c5eb13d1 0x2256169890d1232 0x7d421282a5057d 0xac45ab80c9050a) (w 0x1da408188950572 0x1efc08f85590d96 0x1dd43cf87c10e92 0x1c0420285eb0be2)) (q (w 0x106c29f80690f76 0xdea152c0690886 0x47c3e746cb967e 0x13d403487750f7e) (w 0x71c3e085f10bd6 0xe455842a5854a 0x1eec152879e8f9f 0x106c221853f0e02))))) (q (q (q (q (w 0x2d4429f42a580d2 0x2c7244ac4430836 0x2252463c0db0342 0x14d2152c2a500d2) (w 0x2cbc2fb83a5125a 0x1ac244ac1e10a3a 0xae29b85350056 0x1214317841b1129)) (q (w 0x106c15285fb10b6 0x1f8c152c0690886 0x225603487748d63 0x26ac1be832b06e5) (w 0xcfc2a4825b14b2 0xb3e03681ff059e 0xda652e83691335 0xacc15c828b1039))) (q (q (w 0x17ea48cc90d103b 0x25f2496c63506d2 0x24b442d493184f6 0x24b448c8782925b) (w 0x1ac444a80c901b6 0x12bc4a5492d854a 0x6b449687c10bce 0x47c35887b5080a)) (q (w 0xcb44f8492d912a 0x25f64ea82ce92c3 0x324dac1ad0fd5 0xbbc084882b12fa) (w 0x25f620d80db0f06 0x245414481690c81 0x424415800d005e 0x1e0c566867705de)))) (q (q (q (w 0x12c4256830f152a 0x2c7455e84e10cc6 0x25f43f589f91296 0x1ed42f5811f035a) (w 0x225449684050f76 0x2b6a187c2a50d62 0x18bc4a346778abe 0x1cde39b800c8d63)) (q (w 0x3de00680f70f05 0x47c44f84dd032d 0x71405d80b90be2 0x3dc0bc84b10226) (w 0x1cdc202841b035a 0x1f435887750f6a 0x24b417b806d00ee 0x1a603482a5061e))) (q (q (w 0x1e4a07bc1250019 0x163c2a1406980d2 0x44e53f834503fa 0x1a2152c74b083d) (w 0x1dc454640698586 0x1832187c4051206 0xa9442b85c90eb6 0x17ac2b2830b083e)) (q (w 0x2a3419887f68c1b 0x1fdc4f847378be2 0x1dc64c881448e97 0x22ba3fbc7d712c1) (w 0xcb43834895864e 0x1344513492d83ea 0x1a6034879292c3 0x2d52152c3050549)))))) (q (q (q (w 0x175c3028235124a 0x29840ea884692fb 0x12e44a7837b122a 0x3541d849918952) (w 0x109429283a90662 0x205c393873f089e 0x1d443ab87590fae 0x17bc3d1871d03aa)) (q (w 0x15640ab84b9060a 0xcc419943b1880a 0x215c39d844f0752 0x1c8c39587d30fae) (w 0x213c29280d501d2 0x55c25c83b10b92 0x15642f78405060a 0x215c3ad8b228667))) (w 0xec62f786f90976 0x113c3e483a91661 0x1a9c35687d70e7e 0x6f98536))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(11,465562775817031554876772452715713861435412),(21,8449626715836416032917),(27,8412530502476195242009),(35,118208842571911),(37,10330320810210796642311),(52,761165517469425716),(64,138555311235258),(65,7969961829222340280417),(68,370271745889421828350556932640439307141124),(72,108313439240333),(77,999912927468396679),(80,132505581248657),(82,1630375),(91,126033542186047456325828627),(94,102266997989525),(96,17181712537),(97,12081062043),(99,7969952822025031950483),(107,1823973793681547270),(117,15717068780757343856017412),(119,1080989261941514281),(123,84122774061188),(129,828758550046343313),(131,7859141737249454194841),(132,6936804533563372576901),(137,72543888069082650577805446),(141,218254736023556),(147,118207768879236),(150,432397797070323788),(153,1153038616421261446),(157,1337586683192983560),(171,309517654545131344502293340220),(172,138551150149788),(194,1445673074249875464),(213,12986944728737324933137),(232,89464348029139843910148101),(236,10773389486384832880644),(237,77682818994166703393636500),(242,17181253785),(253,8892159402078049992839),(260,228702445502496),(261,2353026940507877404979661744947236),(263,4382561986973044717026659258541512194208710660),(266,15790975927630359339028),(269,29319919505397767626555414),(278,3219500),(285,114861087508177387602190381),(286,114859759342610676980228128),(287,3210102802481169088534),(288,13577312604388730732585),(298,224851335888900),(299,34155881083312062117519389),(302,2213825479221123923988),(312,4169450589554852831249),(318,132503634845865),(327,10920981453922841731110),(330,11806154924345126027285),(331,1387141674136010772),(335,128150748948012475185659933),(336,2213825479221123923976),(338,2353026940507877405003853953908809),(357,1135011022027194523),(358,1441220603456757785),(359,594280135451025377758901493892),(360,124258908332187),(374,139100905971886),(377,138551150149807),(378,562996686222671901),(379,9335083926778918805640),(380,17181614233),(388,257520848017045989606123896840),(391,35667038335313450162003975),(392,11953868506667541897220),(396,7969930301278451204229),(409,170160791865576866510209813457558305153046),(410,1139543210634682525),(411,287231409033736142291944603668),(414,972891882211819653),(421,102762974766785474849292365),(425,2793753),(431,2810165),(432,12416393268),(434,68915560935102388437680260),(436,8892308035160411332777),(445,224306412503116),(448,623994625845600194305648066696),(452,1585320401457225760),(455,7220825052424906872834492666880036),(459,7748447747163028619411),(466,77682782100701645718757512),(468,13577312604388730724423),(472,4612172453921891459101),(473,13577312602189103489072),(477,999914030134198422),(479,1076477972109123718),(480,1013422079700344982),(483,14021056788617746849869),(487,1837530776884428881),(494,111225344855152483302244369),(495,33853243727977340482420785),(500,9445872508951535780027),(501,123709689569481),(515,257506036793998641153001570312),(528,1531274456545656852),(532,12987070831177568526368),(548,1540282755446382662),(549,1540282755446259734),(552,28412966809682178847457288),(553,99136086627470547662479430),(556,15100977305),(561,8302025743299115614368),(562,118211795820694),(566,123709488251033),(573,990909029500002437),(581,12544308439912179998740),(583,155039394127890),(586,1481701871268839432),(588,7969930299079226695815),(607,2515249074903823188992562502352900),(621,1585335794821480477),(633,12544222866021097578525),(653,27381235811),(660,257522057164280582913217036324),(662,881451091183207301929778053156),(668,63142975006437219698499025649118642236),(669,129757741613093),(671,8265105231903792234648),(672,905316444371361940),(686,508966688055312462),(699,1139541013222080686),(700,623994323798635247736668389544),(709,9445872501803636400285),(724,17247993968),(725,126034501659974905484714052),(728,77380587593334831548014749),(732,17181712585),(738,1387155418501259289),(746,124826092412252981700476978),(764,139103321890969),(766,140751784026265),(774,37782769240638638900527181),(775,940942028867007175288410374204),(778,29319919473846178935914504),(780,3579060210201847570461),(781,636377653089677302541762052244),(795,51177630844839428400516100105909190662),(796,213856219611140),(797,216055242866692),(798,563012082606710825),(799,3481897),(800,124824616366432827151122451),(801,222652312633348),(802,109413085282471),(803,3514711),(804,999917878961684612),(805,10330505466592283009046),(806,3481929),(807,7748434238013413949587),(808,3547445),(809,309521886338974361763887595540),(811,3318029),(812,3481873),(813,3186732),(814,7859141737249454276765),(816,887303695062114436),(819,14020088513050675347509),(821,3514649),(822,3547417),(823,3186971),(824,3219739),(826,3318043),(827,563012083143884878),(828,3416349),(829,3514653),(831,76473302878739515617616004),(832,3252517),(835,3252519),(836,180165426779570180),(839,881506399244266231986032812052),(840,636377653200402804079133630633),(842,279796513545776008663348224020),(843,1396180761509675027),(844,77380587498732848476881044),(845,8265118742703144231064),(846,3309612),(847,3350572),(850,3350833),(852,123709890928668),(853,990910679572709445),(856,139103322054840),(857,89464347903039054343880729),(859,3449143),(861,3547447),(862,34155880916661281571020838),(868,3547457),(869,27203967239144241109311494),(871,30226466255621554296102916),(872,3318085),(873,29319919473846178935898120),(874,3252551),(875,3318087),(876,15168225319),(879,3023177),(880,14429790361),(881,89464679944432381115809817),(883,222657145061452),(884,3252585),(885,217709342736460),(886,107598382910851808959569961),(887,126034354072493372836585513),(888,138548934582325),(889,1139542110049312935),(891,7674633757517434462344),(892,766336079113012422781907204852360305705530200153630359572),(894,2353026940507877377978407697588260),(896,16175079608),(899,15369552038),(901,257506036793989633953746812936),(902,1387164214124453908),(903,4612068853535994019869),(909,3579082725449863135264),(910,14020088513050473963580),(912,623994626029900987564490457236),(914,2353017033360195295243216618029064),(915,3449189),(916,3481957),(919,76169189653278907144831124),(920,37480722248671019093557292),(923,31435281412784490186604551),(927,3481969),(928,983027758704023976658423955460),(931,37783433305389451108974621),(932,125357748035653),(933,257517825333530544712202788872),(934,7859141737249454235781),(935,12987016787981905764377),(937,309519165813126866775161995317),(938,990909030103941189),(943,4624934140076169162931527503552660),(944,88520953921552),(945,1445708812874547232),(946,63145550647122476797166260155119796292),(947,140752589357209),(950,810733705034899477),(951,119303454654488),(952,257515709381282286892631638024),(955,56828574069463901416803014457846063186),(957,88520954478620),(960,126035128867289459990429732),(963,10367592616121956859924),(964,1017933926738911410),(965,7674552683927042113669),(968,12987070831177568067609),(970,10367592619970448998420),(971,55616823422429918950850632),(974,14295572633),(976,122060220833942),(979,8302007728900404797638),(980,1013430327178879177),(981,972895730300788883),(988,3023169),(990,972895731106103431),(993,563000536660877337),(994,118761685926023),(995,29319919527889374464344072),(996,12618104422856248696854),(997,6383316631413488566420),(998,940937193163764747767149928516),(999,2878016373707140907012),(1000,12544240880419607183380),(1001,3416421),(1002,3023205),(1003,3383639),(1004,2810185),(1005,3383607),(1006,3416445),(1007,309520072839514945129158246432),(1008,7564052382712138514580),(1009,15101141176),(1010,131401304367238),(1011,15973376166),(1012,1261055726567235604),(1013,3468379745756368805908),(1014,10367601645863683375126),(1015,131957435981998),(1016,1540282755446104086),(1017,14295695513),(1018,12544308438262644121620),(1019,1860096053350121497),(1020,124258102870150),(1021,93091568025196665124397081),(1022,13490266265),(1023,14496997545),(1024,3121473),(1025,2892119),(1026,3416405),(1027,68916557090809215412502669),(1028,124259243991206),(1029,3514721),(1030,13490389145),(1031,1445708813008764960),(1032,2629941),(1033,15385107004170954899476),(1034,972895731106521238),(1036,15167725703),(1037,8302007727800893153481),(1038,6936804533563708219540),(1039,102762421323924269040902169),(1040,9482765990501684060356),(1041,1139548157295566941),(1042,9445872508951536042172),(1043,84122639433780),(1044,49483258363948),(1045,846777897163399315),(1046,959370087072440467),(1047,117110136283270),(1048,99136086640987943144554504),(1049,1153060607526084765),(1050,9335025395928627650708),(1051,121510330744989),(1052,972890232944377992),(1053,3416373),(1054,9445872508949925167261),(1055,8707894651362471149736),(1056,2793781),(1057,12581201904967103053844),(1058,287227781813447336650000859156),(1059,3136315825087020564500),(1060,77379554476576516559077533),(1061,65289410679057909577621637),(1062,2353017036080758018233946767392788),(1064,972895731106521223),(1065,34155880916661280966967316),(1066,287231408959917638049996210196),(1067,3514709),(1068,25692699239112873404039188),(1069,17181352105),(1070,1153060605445120093),(1071,12416393256),(1072,1153060609606516829),(1073,2531609),(1074,126034243319974085320417305),(1075,828759099801927815),(1076,1139548159779184797),(1077,8043753310768959438996),(1078,8228220751506054955156),(1079,1544799546729873430),(1080,14056941434712359321620),(1081,344403809059726016964636602484242100093096),(1082,544758000333941088814342766726),(1083,35062427820024499074736153),(1084,1387172460931489812),(1085,1017935026519163058),(1086,124252263604263),(1087,77682782141239542809231536),(1088,1441184868859117585),(1089,1139543212849496240),(1090,35061062616831362475491348),(1091,7969898747490334834833),(1092,132506252148889),(1093,9334881263145278742681),(1094,2531625),(1095,27808430103891370167140360),(1096,15167184935),(1097,11843278096073809494024),(1098,623994323798635252136325742724),(1099,8265105224754282021006),(1100,1031448573777617060),(1101,1017933926403367090),(1102,9445872513900143747260),(1103,292183169190877664491052728342),(1104,118759336640553),(1105,14496899225),(1106,3449161),(1107,257520848090832965900827885576),(1108,102763306875734995457712201),(1109,257520848090832965900962103304),(1110,27204041057644087159070738),(1111,9298240002969432588484),(1112,76171182140342292813521032),(1113,9298176942126201544859),(1114,636377652609971868687901425812),(1115,3449129),(1116,959382182505381981),(1117,309521886338924840862301519904),(1118,279803768023161506162335227924),(1119,1860051520645808150),(1120,1387172460931489828),(1121,125355601207437),(1122,1261030437799796743),(1123,4280036485002005028889),(1124,2353017031244464421442125558218772),(1125,139102919516317),(1126,2548009),(1127,1139536614974398660),(1128,1139536614974398628),(1129,139100905914525),(1130,117112149426308),(1131,6936804533562567082116),(1132,62870636653085369849487502),(1133,89464348029142593159110694),(1134,12138480064792407605268),(1135,97318054715526),(1136,107598124629397786098835497),(1137,1927609365695995929),(1138,11363757363133736697876),(1139,1387177412491911188),(1140,12987016787981905764384),(1141,17181630677),(1142,14295834808),(1143,101716705206406),(1144,124259243991208),(1145,9335025395925070807187),(1146,14020088509750529458227),(1147,99136086640974748669059080),(1148,1022418282630906004),(1149,3514697),(1150,2695465),(1151,14496997529),(1152,1031448573777313925),(1153,12544240884268099321929),(1154,131951059410985),(1155,2535603292888619861285517658759228),(1156,9335137994716076212392),(1157,4612100396326377136148),(1158,103915996954781),(1159,563003285439946777),(1160,684615869347307573),(1161,99135643779503741924089881),(1162,218254266122244),(1163,13577880060690827116592),(1164,6789217066326523355284),(1165,3547433),(1166,3244076),(1167,120960709206164),(1168,999895335081001105),(1169,940937193163764738970587004988),(1170,102266125492391),(1171,99136086609449551411879944),(1172,99136086609449551411879961),(1173,1387155418031357977),(1174,15368511527),(1175,66497856797758229383905413),(1176,6383334645811997974663),(1177,257520848017045989605989679112),(1178,126035128903314407644758076),(1179,846776246755033139),(1180,279807093712985204193264795680),(1181,2213825479221123907592),(1182,1139536614974136484),(1183,484604630923275869447128457227154668429380),(1184,3210116313278843133972),(1185,3579051193653321211912),(1186,15973785798),(1187,140752589496504),(1188,14020088513050675216413),(1189,287229897544375165541547163668),(1190,1126024166354862227),(1191,1783494178157273166),(1192,14430052536),(1193,3449113),(1194,9335115471767049961629),(1195,8458230325794783761826883509592132),(1196,1080994217999302821),(1197,12544488584996383768629),(1198,122060220833993),(1199,15053052130835049431118),(1200,9445872500154973225117),(1201,1441214007192395808),(1202,3023129),(1203,118209647976595),(1204,15090697706921468829704),(1205,68916741666351189388239046),(1206,138554573062360),(1207,80274080784516),(1208,9335025395928627847325),(1209,129661574212671980068962324),(1210,9445872502353392214173),(1211,61150491679154695724429164440912732168),(1212,99135643833552435346219033),(1213,11437512777946494058503),(1214,1139548710608666793),(1215,12987016787981436035104),(1216,12987070831176964505632),(1217,990910679573217301),(1218,4624934147632914851794182187778205),(1219,623989487689483388551901184148),(1220,179776191578188),(1221,3320801285721727492102),(1222,17181614281),(1223,27112382505),(1224,20771236187791819339199692236713508870),(1225,9445872508950931882172),(1226,1950081180787482631),(1227,68916741670855888258367620),(1228,8412688192242479177875),(1229,132504440135849),(1230,8892299018614703702167),(1231,10367538566328553340936),(1232,12101951378659562012680),(1233,139104395894985),(1234,10367592637564782788676),(1235,8892303531561723240583),(1236,16846274758),(1237,131957436063918),(1238,761192459464155268),(1239,871608923411475773052359835680),(1240,999917878962176071),(1241,792726454156722311),(1242,3579091736499086106644),(1243,1878069770868924493),(1244,15973761223),(1245,1949922),(1246,7859218307238809895077),(1248,75566202636138020875944082),(1249,139103321915545),(1250,9445872513900143747292),(1251,15101001881),(1252,14610226678178284904519),(1253,56494542827986648748514142050712600580),(1254,1085493419445756077),(1255,15973761121),(1256,15167963247),(1257,12654921348710356631625),(1258,16980517048),(1259,15839568036),(1260,55616491367525793297211525),(1261,15839568068),(1262,15369535597),(1263,50781046356990708696547462),(1264,66498779297098099254927508),(1265,15973785697),(1266,118211460276420),(1267,8449622216635707965641),(1269,57128128270896396512624776),(1270,12544240884268099248148),(1271,37783285731457754636484630),(1272,1540278906820018201),(1273,137454323122354),(1274,990910679573217413),(1275,10330415389651731947542),(1276,1261061223655587860),(1277,12544222866020157857817),(1278,17181515929),(1279,287227781813447340498492997652),(1280,1441214006722666528),(1281,8449455562006065258644),(1282,1387155418031472669),(1283,8449626707038980866180),(1284,93091568209844249846513669),(1285,972895730502500488),(1286,9335178530960543547549),(1287,257522057164172478927826354196),(1288,972895731106570390),(1289,846776247694598292),(1290,6789163011584847675537),(1291,972894631594926228),(1292,761199607497687089),(1293,16175079640),(1294,999917878962176135),(1295,122060220833927),(1296,139104395632809),(1297,1080988170349756584),(1298,16175079639),(1300,8707894651363075236021),(1301,10330505461644010897425),(1302,9335025395928627650713),(1303,8449599696438547783828),(1304,990910679572709523),(1305,138554573168781),(1306,7969714099905478328343),(1307,15369535652),(1308,8302025743848535875744),(1309,13577312605488242302993),(1310,16980386008),(1311,13577312605488242360361),(1312,125908511432872),(1313,16980517080),(1314,287227781813447321254958891016),(1316,999919528296767638),(1317,8449559153044570308740),(1319,7416419872882147139734),(1320,98967322140813),(1321,71637267500358471861739718),(1322,10330568541177731350553),(1323,12618969113984703447062),(1324,131957436039345),(1325,563017580702113870),(1326,1085468677011480712),(1327,17181712597),(1328,1842018980395655174),(1329,6287839161207644630207252029128708),(1330,126035128903311656718057517),(1331,37783433390982036237582365),(1332,881448370657337264749968695332),(1333,950360688592978068),(1334,69218825511269061470101669),(1335,16980385993),(1336,1139536614974202029),(1337,1139548159443050557),(1338,98418170388646),(1339,13490364569),(1340,14429888665),(1341,102763306875732796166021140),(1342,1585320401322975249),(1343,1017931176953036934),(1344,1031448573509214404),(1345,972888033584619591),(1346,16980386005),(1347,990910679572062229),(1348,15839567941),(1349,1441205211099430937),(1350,12618104419007622356999),(1351,954875284611965093),(1352,107601666485343975293861924),(1353,14295670937),(1354,1837521980522930254),(1355,2353017036080536666313911580565512),(1356,1535760461839237140),(1357,564568668108900889777277214868),(1358,1153060606586691772),(1359,1860038328989302809),(1360,71335072983983906331623621),(1361,29319882602901320300142598),(1362,56494238584414953737772551930726752262),(1363,1261055726097432584),(1364,131957436063921),(1365,103367511432038389123325971),(1366,3209967671400791711748),(1367,123709555400851),(1368,2878016373705731522564),(1369,1022438075987951764),(1370,3579073718801438154796),(1371,9335137994716143583432),(1372,1085498366040055973),(1373,111225344864159682557190192),(1374,287231408923033159851550441492),(1375,1819630175344992288),(1376,99135754568063921825587268),(1377,4612176966318148927532),(1378,8892159402078050238597),(1379,8744747577974843482260),(1380,1071965575448985769),(1381,124259243729031),(1382,1783478785128718412),(1383,8744770122914773704864),(1384,27203967239142594794635270),(1385,963883583378350217),(1386,3320765255824928464902),(1387,7969822190145161552008),(1388,10330559516384411435016),(1390,2353017023687608002572683399430152),(1391,31435797822528365793714184),(1392,103374595089849080822702087),(1393,12618104422856248672275),(1394,65289853400915678338400403),(1395,65287897924442826694787206),(1396,99139259521503217662427209),(1397,8117540287062857916573),(1398,14020088509751603454037),(1399,89464347903039054343864345),(1400,3006508),(1401,6936682918229545033761),(1402,2292169807269766144998056078475296),(1403,2535603292888878156238794730913865),(1404,11363649245956354228265),(1405,31434285135464528206888968),(1406,1261025489527668755),(1407,10920940921525658525704),(1408,871608923411475771952847912968),(1409,99135754491495030840434713),(1410,198180926210064388),(1411,14020088509751603486811),(1412,1842020078028251140),(1413,3579087234548726612012),(1414,12986944723789992796192),(1415,1787976882365546500),(1416,871543943390385547803764432940),(1417,14647097629632178044934),(1418,10330568516986596392967),(1419,807226369961993509482862608425),(1420,14020088509751603462195),(1421,99135754523020228232028167),(1422,35062058885136425397985300),(1423,4650124622541221962466333610029901077178105862),(1424,119687382821052574121762885),(1425,14020088509751603462197),(1426,940927521757207821935511511076),(1427,27112480821),(1428,65288783422205408773832849),(1429,405366852517601333),(1430,8892159398779313856648),(1431,125907236200617),(1432,563002186465452110),(1433,95669055627419),(1434,76472675441732034132869265),(1435,999887088743817363),(1436,11363716822490753155117),(1437,93702598237121689726115846),(1438,6789163015433339699335),(1439,1842018978516606982),(1440,3813890259493122497546590849932919702821191700),(1441,7464206541237527588615242020601860),(1442,8301863581822666064020),(1443,1080988168738947238),(1444,85772108210197),(1445,7220842387212345020977469918158884),(1446,1157563657733415089),(1447,1026944422447325253),(1448,16980385976),(1449,1139536614974136489),(1450,132506319184038),(1453,6308121575647479361091357823385620),(1456,138554573062328),(1458,69219342056131922356371588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1475731,get4 s1475731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1475731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe406a80e91685 0x1cfc15f829b089e 0x1d6435d86510fae 0x101438e875d0ea2) (w 0x1e8e14385590bde 0x2ce422783a91051 0x19443eb873b102f 0x12e439687230fa6)) (q (w 0x17bc20287530a4a 0x18042e482870ab2 0x1c8e16c83330f46 0x19443eb873f102d) (w 0x10143ae87510eb2 0x4b2396c2870bde 0x1cfc22787c90752 0x1a9c35687538fae))) (q (q (w 0x1cb4591841d0536 0x1e8c30087230616 0xb642f784050666 0x114a391c2870ab2) (w 0x1cac1e6832f11f6 0xc140ab85251322 0x156416c85ef080a 0x1d443a9875882af)) (q (w 0x173437c472d880a 0x17bc202872d0cce 0x12a425c80e105b2 0x1e8a37cc0690f86) (w 0x1dec0af81150666 0xec424084f500d2 0x1a416c84050ab2 0x57c064887882bf)))) (q (q (q (w 0x1efc38e875d0ca2 0x57e03482d90bde 0x48409181570f2d 0x1e0c0df8723022a) (w 0x17243df85590762 0x13d4034840502be 0x57e31987be82af 0x1dd4199c11f0df1)) (q (w 0x13d40ab815f0ab2 0x2d3c29241578c66 0x156438e87570e4e 0x55c2e085c30f7e) (w 0x1a416c86330bde 0x17c408f872282af 0x55c16387bf0eea 0x1f0431984f500d2))) (q (q (w 0x20ec58f41578f76 0x1f24197812c82bf 0x12a435387d7089e 0x1014485829b0972) (w 0x9ac1d943b18bde 0x1f5c3a186370892 0x1b9436d88fb0ca2 0xdec1e6832f06aa)) (q (w 0x17bc1028a61083a 0x5a1d9c069050e 0x1abc3eb866b10ae 0x170e2e280178d4e) (w 0xb1c4e3463781c2 0xa1c1d880e10eea 0xb6427a879f0be2 0x321d8c11500d2))))) (q (q (q (q (w 0x1be656b86db8252 0xb1c03f81bf1096 0x18dc3ba472388fe 0xa1c17a87830e46) (w 0x17bc08a83b10be2 0xec603482d90a3e 0x3f407889ad02c5 0xb1c2408b45037e)) (q (w 0x58e08f85c281e3 0x1e0c078877501c2 0xec42f8828705ea 0x147c03485ef05b2) (w 0x2862078c7c102ae 0x4a407b415783ea 0x1dd43fe879e81ef 0x1b74560837a8763))) (q (q (w 0xc3c49a860114c2 0x18342f78305120e 0x2c8a187c405095e 0x1f7449a82990a46) (w 0x12bc16c85ef1076 0xebc3e74523850e 0x101422787c9057e 0x242c18787ba8b87)) (q (w 0x170a187c4af05b2 0x1ad4381890b01aa 0x34291800f050e 0x12bc16c830f0f76) (w 0x4a409287b50be2 0x3e078811500d2 0x1fc0b080c91215 0xb1c16c879f0906)))) (q (q (q (w 0x12bc034830f02c3 0x3c07887b50be2 0xc3e1d78b30801f 0x1a2291c0f10f69) (w 0x1f0400785231222 0x1cdc018823e801f 0x1f643e4460d8662 0x245454a8acd1582)) (q (w 0x12b406a80e914c2 0x13cc4208a048c6f 0x1c344144723850e 0x169c4f1470d9076) (w 0x3403981e30456 0xb1c31a8129024a 0x1dd4291800f01e2 0x1ce0348523121e))) (q (q (w 0xc2438a833102bd 0x1240d783d90a06 0x6c450a815b0ed2 0x32406a81610f06) (w 0x101414387231216 0x12bc16c85ef040a 0x7d415f40f1858e 0x1a428f80f082bf)) (q (w 0x148c48780730eea 0x3e3e0800f00d2 0x2772039c3470a7d 0x27fa078c5950602) (w 0x9cc49d41618bde 0x2222184c1a900b6 0x122c0964523858e 0x215c4f887c9075e)))))) (q (q (q (q (q (w 0x1abc00b830b0fae 0x47c2e281610d4e 0x38416c85f1050e 0x1a42f784050eea) (w 0x5a245c52309ea 0x148e2e28161060a 0x27c43e4830f0845 0x1a9c35787d710ae)) (q (w 0x17bc2028522861f 0x47c14385f101c2 0x122e24587c08a47 0x1dd400782c70ecd) (w 0x1efc2ac83328a7f 0x17bc0b1433389ea 0xb64199816381c2 0xc3a199c5f100d2))) (q (q (w 0xc3e08f85f1080a 0xcce29f848b0665 0xc1429182fd1639 0x1f02245c0e10bde) (w 0x7943ba43338666 0x1712007c00f0a7f 0xb6400780e1061e 0x1c32187c0690bde)) (q (w 0x199418583af09be 0x295458e89410fd6 0x6b403480e10bde 0xccc18787b3001e) (w 0x137c16a8b0a8e1b 0x1fac0b1894b075e 0x1c342f8811f1282 0x1ecc00780e1035a)))) (q (q (q (w 0x17bc2028333061e 0x2374418400f80d2 0xc3e018835a82c7 0xa744e5801d0849) (w 0x762f7883b100a 0x201459c834b1051 0xcce14385ef1076 0xc1a5c4ad0d9d)) (q (w 0x201400e84250846 0x18dc20f46cf8bde 0x13842f7840515a2 0xc3a386c0d509be) (w 0xcc4382823f0c9a 0x161451d430f951a 0x1c9437d80610e7e 0x18dc38687390caa))) (q (q (w 0xc3c530863915a2 0xa1c2f78205080a 0x35426f84e107ae 0x2322030c06901d2) (w 0x48c090844715a2 0x12b425183b28cab 0x1c4c28084fd05fa 0x10143e4830f0fae)) (q (w 0x1a406a83d7050e 0xa6c17e85008767 0x1c243eb86510e26 0x1c3614385ef0f92) (w 0xa6c14e82d503ad 0x108c25188ac83af 0x1abc3eb88570892 0x18e433e81d70d4e))))) (q (q (q (q (w 0x1c9619684488cfb 0x16ac39d85850b29 0xf3c1bd855b0616 0x167a2adc739152a) (w 0x9ac37d85ab8e7e 0xdec48e841f0ac6 0x298448a8a95079e 0x1c9e07480d50bde)) (q (w 0x201416a87151621 0xa1c2f7842502c2 0xd2e000834a8e5b 0x9ee13d82770469) (w 0x2af439bc3cf0a01 0x101416a82fd0d3e 0xc1c0eb47518bde 0x2014212883b0d9e))) (q (q (w 0x19442e247538bde 0x1fac3e482fd0e12 0x1d5e08f85f101c2 0x684502886314a9) (w 0xb542e24767850e 0x199454a883b0d3e 0x27e4270877b9296 0x68c4a54797835a)) (q (w 0x18bc3da47a38962 0x2b4439347b3801e 0x15043cf80610246 0x137c27080c901aa) (w 0x1c8c3c185f10b52 0x1dd420280690c16 0x1d22030c00f0f66 0x1cb43ba851f0ffa)))) (q (q (q (w 0x182c26f80610b52 0x1a400787b309c2 0x1d4c35a4541880a 0x95434086871676) (w 0xc0c1878acd06f6 0xa1c10283d7060e 0x137c2f885a90e5a 0x3c3d984e10c16)) (q (w 0x293a187c40500d2 0x120c03f884b0df2 0xc3a03fc1b1058e 0x1fc3cf80610a82) (w 0x1a439187830eea 0xf5c32a87b3080a 0x1dd4030807f0f3e 0x16a426f84e10bde))) (q (q (w 0x1a430587230f06 0x18600787b3080a 0x47c0d6877b13f1 0x1014270806101c2) (w 0x1863d980690bde 0x1f241d9863713a5 0x1fc3cf85a900c2 0x1c8c3c187750be2)) (q (w 0x101403487b30c16 0x6bc453430f801e 0x28540ad87690092 0xb1c030830f022a) (w 0x1fc3cf83d70362 0x1a439187830eea 0x3c30585a9080a 0x29fa187c0c90f66))))))) (q (q (q (q (q (q (w 0x147451b815b0432 0x1d2418283b3022a 0x16a403084430602 0x32459e807f0f3e) (w 0x101439187830362 0x182c2f88775058e 0x86600780690f66 0x86418781230c19)) (q (w 0x1dd4143807f0f3e 0x1a43d987230f06 0x2a5427e4219880a 0x193438a82551582) (w 0x58c37d8805002a 0x17bc2028425108e 0xf5c38681210246 0xc1433e40158be2))) (q (q (w 0x48c0908015060e 0x1e7c1eb82190e1a 0x1dd4391878300fe 0x10142f882870b52) (w 0x182c03485ef040a 0x1d5c03087b3001e 0x28da00ac06900c2 0x234c4c940618602)) (q (w 0x1dbc2fa41639336 0x1dd416389c28433 0x39c3c143078f6a 0xece00a853e861f) (w 0x175c29b83011639 0x24ac31381c705fa 0x148c3dd801705a6 0x258423f879f0916)))) (q (q (q (w 0x137407085ef09a2 0x17c43b387830eae 0x10143cb448b823e 0x47c3ab80e10bde) (w 0x148c24587b48a47 0x3c03483b30917 0x1c193400f802a 0x7d451b88d114fe)) (q (w 0x5649582bf038e 0x21121d9c86f0899 0x15062f781cf060a 0x8fa306c8430845) (w 0x8fa31bc1f70662 0x150c0fa823f865a 0xed428a46558a8a 0xf140cd43bd877a))) (q (q (w 0x225c383467d8786 0x1be62c7825f04c2 0x16aa393c05d11ed 0x17442a045ab8aae) (w 0x19f437c4541909a 0xefe1df87f88df3 0x17bc0e783050a81 0x1944394868e8a83)) (q (w 0x1f2a3a9c6ff0df6 0x19bc0b4475782da 0x1874544841e8cdf 0x19bc36647678942) (w 0x1b362c385488cdf 0x523b7c5d70c4d 0x110c20d8b5b002e 0xa1c07085ef0a3a))))) (q (q (q (q (w 0x161c2da40158be2 0x9430e8190802f 0xeca2dac5370a66 0x16d21d9c12303ee) (w 0x14da2dac31f01fa 0x14da33fc5330cfe 0x151a18fc31f03d2 0x217434740418082)) (q (w 0x20ec40287d30846 0x264054468f8bde 0x1e5e43182968ef7 0x1b323d9c5510a81) (w 0xc5c46746cd8672 0x5e1f180168f9f 0x17da3ecc5710b6d 0x210e4fe88178592))) (q (q (w 0x8d2422c26d1125 0x175c30289cf0b12 0x161c1c1484b8ae6 0x15ce2b98234909f) (w 0x217631688430f3d 0x17bc07081ad066d 0xdac12285b690df 0x14744ed883f0a6a)) (q (w 0x14744ed85f51542 0x1324314436b9212 0x15ac1b548798c06 0x17bc0e786fc86d7) (w 0x10143d987ba8dfb 0x21842a886fc9113 0x1bf631685571096 0x20f4425c84f139d)))) (q (q (q (w 0x18943c185d70c06 0x18b420287bb0dfa 0xa62301c88901ce 0x2a5432885290ba2) (w 0x2c6c55282550dfe 0xc1437786dd1582 0x17bc2028551039e 0xb4c3dd80d501d2)) (q (w 0x21743c986031112 0x180e06088168a53 0x1ed431680c10ee9 0x15442a0852901c2) (w 0x15063dd840510ba 0x1c042fa84810591 0x18b429485410f1e 0x14d454e8a8e8a53))) (q (q (w 0x18b444e85d70a66 0xdac29445418ad6 0xdae3c6862d0836 0x1efc3dd854f0ea5) (w 0xa3c19c86d88a53 0x1eec3cf83830bae 0x14a42ab86250f7e 0x101421186ff1236)) (q (w 0x27f43ba46258bde 0x38437ec79f0db3 0x9bc54587728e03 0x1e643db87af13fa) (w 0x1b243288297039e 0x108c31286ff05a6 0x18962f784050e02 0x1892129c253030d)))))) (q (q (q (q (q (w 0xdac25084c909b2 0x273c39d89168c4b 0x1ed4137854f0d1e 0x189c2ab85d70f7e) (w 0x6b4429468f8c56 0x1a3c16987bf0dfa 0xdac3dd87b5080a 0x1e0a312c7010c4a)) (q (w 0x19440e7829705ae 0x69c17f47538dfe 0x1ebc3be826f05ae 0x1bfc36487530f6e) (w 0x1ec4279877e8ea7 0x6b44fe876a8ee7 0x1ed427988530ef2 0x108c250868f05a6))) (q (q (w 0x10143a987730bde 0x1ebc279877c8d1f 0xdac20287530d1e 0x27f43bc44f38c4a) (w 0x189427980e70eda 0x13cc2dc879e89e7 0x13cc421878489e7 0x1384584895e89e7)) (q (w 0x108c437894b0a52 0x14c2f78405157a 0x153c13781ad0e16 0x2641c14529839e) (w 0x9240c680a702e2 0x6360d9857d011a 0x2c405482590501 0x6341f7808f0af6)))) (q (q (q (w 0x2343bd418d8366 0x6cc4d582350b1e 0x2bc1f78382811b 0x234130825b0b1a) (w 0x18a42eb8605139e 0x6360d9818d10f2 0x1643b485290942 0x214c38582d30092)) (q (w 0x153c137879f035a 0xcfc5734259839e 0x84c02483750eee 0x1ab40d887d70c7e) (w 0x211c14e83010d4e 0x101440685f1050e 0x9643ba84830bde 0x1e7c137854f039e))) (q (q (w 0x182c2d487bb0f6a 0x256c3da42598c5e 0xdac20282590ea6 0x1f2212cc4f30c5e) (w 0x1af435387d7057a 0xecc3218b270532 0xa1c0e785ef080a 0x1a3414742bd8be2)) (q (w 0x156c53081f70666 0x101415e84e109be 0xa3e2a780d501d2 0x182c2d487bb0f6a) (w 0x1e3427982590c5e 0xaf6302857684b3 0xcce3cf85230db1 0xb243cf89470f69))))) (q (q (q (q (w 0xcce1998219026a 0x18bc279c5230f69 0x156e38a87508a53 0x48405b866f0625) (w 0x201400e84250006 0x2af414387230ab6 0x10142f78337095a 0x7614385ef110a)) (q (w 0xc043eb872506e9 0xbf414d81610d4e 0x740d7876900f6 0x9bc3cf85ef0766) (w 0x7614385f1080a 0x1b3c211834b0849 0x2caa05bc5ef100a 0x166a0b0c2ff12fe))) (q (q (w 0x278c29a85830aae 0x13ec30681c70a3a 0x1c5439d816109f2 0x138426f80b70d82) (w 0x1dd42418287003a 0x1ed43cf826f0a52 0x1014199862f0b52 0x96428f85ef0c16)) (q (w 0x1ac327800c803b 0x2de0d8815d00ea 0x1da20b0c7010039 0xc4e08a81af110e) (w 0x1f5c36087c905fe 0x72414c86a71076 0xecc3218b270d3a 0x17c413785ef080a)))) (q (q (q (w 0x2cdc0064333850e 0x6c40ae807500d6 0x3428e85b48697 0x6c41a581250252) (w 0xbc428e883e8697 0xccc26e834b0c3e 0x1e7c3ba87830906 0x58431785a90f6a)) (q (w 0x38407380e901aa 0x964305801d0192 0x1be44f1401d8f1a 0x7600e879282c3) (w 0x1eea12cc04d0289 0x2b04551428f851e 0x1be2199c41d1636 0x12142fb81b1029e))) (q (q (w 0x1eec3c185f513c6 0x106c3d9814f89ea 0x18641a384050886 0x53a1a5c7bf07ae) (w 0x110c20d828f0a3e 0x1efc1eb8619068e 0x6b445e414f8696 0x53e0a7878c8697)) (q (w 0x53e0a786030f69 0xece24081bf0a2d 0x234c31382bd0c55 0x1c193867e857b) (w 0xd2c496869489f3 0x24ba1a5c26f035a 0x14dc0d8861f01fa 0x1d9c18089db0cfe)))))))) (q (q (q (q (q (q (q (w 0x28fc39d8805084a 0x101428e89e30b06 0x18bc3da860b0b52 0x167c181873089f7) (w 0x14a6326873f06aa 0x1eec1a584fb0ee9 0x154c2f784050f66 0x16a41eb86190f06)) (q (w 0x13ee31787b50c16 0x2b444568051124d 0x107c27e84e109be 0x2014452880b0666) (w 0x101439d873d0e86 0x3541eb85530bde 0x160c4f1828e80a3 0x9bc27d80511576))) (q (q (w 0x182c2d487b50aa6 0x1e4c3c6814f0c5e 0x20c2028c01d06d6 0x134415e414f91fa) (w 0xaf640782fe851f 0x1062199c1c90531 0x18da062c0c50936 0x9c330436b8246)) (q (w 0x11a623487a88833 0x282224dc5f10d2d 0x17ac45444fb8bda 0x156e2f68b3889fb) (w 0x199a296c5e50a59 0x17a459145778bd2 0x16d62f88a8c8af7 0x24d2301c5530e4d)))) (q (q (q (w 0x17a4532460d8bce 0x187e2f58a968c33 0x2b82312c5eb1099 0x17c453146378be2) (w 0x1986177882a8c9f 0xca41b781fb0af9 0xa2c11a843b0736 0x21d4003824f03de)) (q (w 0x18a42f0843f0a62 0xae426b82b30bb6 0x162a0fdc2ef021a 0x6cc498436f92ea) (w 0x15f62f885c28a63 0x252a2c5c9d50f7d 0xce40d689930942 0x16e41c1811f0f6a))) (q (q (w 0x16a419a86fd1066 0x1e7c202860b0f7e 0x1b5458b45c385de 0x19a4185863f159a) (w 0x27e44a08b1d09c2 0x9bc2f581ad136a 0x1e0a185c11f0a9e 0x47c18587a30b86)) (q (w 0x29bc3da8a770eea 0x10143dd879f0bd6 0x16fc1868b1c8617 0x126c15f8ad51562) (w 0x1c1c3fc81f5005e 0x137c331832d0fb6 0x26d43f4894109c2 0x1ed43ba81ad023e))))) (q (q (q (q (w 0x1e7c2f88a6f14ee 0xc2e3c6830b0a3a 0x277a186c05f154d 0x56c46187e70252) (w 0xbbc07f888b1426 0x1da43b085830f06 0x180c55d82570092 0x1efc3da826f1062)) (q (w 0x1dd416289d51386 0x19b4326873f061a 0x17ac21286ff0df6 0x10143dd87490aa2) (w 0x1b8a24dc30b068e 0x1bcc2a087bf04de 0xcb4383854303ea 0x19a43eb863f13e2))) (q (q (w 0x14741a3830d0cc6 0x7a436d86f88b87 0x2754330888b0362 0x11643da89e3058a) (w 0x69c25885028bb7 0x1d0c40585db0f06 0x278c2a98583147e 0x27543da87bf07ae)) (q (w 0x170c3ba82c508b2 0x1014221841b0936 0xc143e8430b8616 0x144185878c88b3) (w 0x16bc12d82348617 0x175c1f18a710b6e 0x16be16289d48937 0x1e4a245c48b0f25)))) (q (q (q (w 0xb1c3ba84f389e6 0x1fc3ba45b78616 0x18bc245407f8f3e 0x13d431782190917) (w 0x1fc3c142198b6e 0x1ac427987b50e46 0x101410c87930f3e 0x18142b9407f8616)) (q (w 0x86646986270c56 0x32279c2c30b15 0x15ce17786610212 0x17ac01787a30f06) (w 0x1ed4102855515aa 0x1ba4161879f0d62 0x1c7c279897f159a 0x1fac33683af09be))) (q (q (w 0x47c0d689f91282 0x1ed41498069080a 0x1fc161879f0d62 0x1fe18583b10616) (w 0x3a1d8c5230f25 0x1bd43eb89f1069e 0xc142f58459148a 0x1e3a1a7c11f080a)) (q (w 0x122c1d8811f002a 0x561a3834f0f76 0xd3e3df854d001d 0x541a7862d0a7d) (w 0x1dd21d8c30b00fe 0x184396448b858e 0x3427084df03c6 0x45409481250e1a)))))) (q (q (q (q (q (w 0xf5c3c181b102c2 0x1efc4e183070e46 0x1e4c3dd877513aa 0x17c420284430916) (w 0xec4185807f002a 0x6a402d8146802b 0xc1e317848480c3 0xc1a1a7c9d5069d)) (q (w 0x216c0ed85fb02a6 0x54e16182f703c2 0x54c0edc34f0f75 0xb0c20d8443068e) (w 0xc2c03f801502a7 0x1fe0358376802b 0x50217bc2db1051 0x22fc33143078342))) (q (q (w 0xcbc57885848617 0x112455d82410486 0x1b243eb873f05fe 0x140438f87130e32) (w 0x90e1eb826f0aa6 0x5e36688df002d 0xd3e0d381ad0ed5 0xec600380170705)) (q (w 0x1b3400b803d06e5 0xf8c1d8832b0d36 0x106c19a88330706 0x36c3c140178c5a) (w 0x15ac1f4849a8657 0x20cc00b8383113a 0x18b419582ef066a 0x1f4c49f40178eea)))) (q (q (q (w 0x227c38184a1083a 0x17ac0648405089a 0x15f415d8210866b 0x19a43ed87d70c7e) (w 0xaee08f81450cc6 0x2a541e78af506f5 0x2cfc02682ba86e7 0x138426f83730763)) (q (w 0x6b406f854f066a 0x9bc08f85f1019e 0x181414589c0866b 0x16343fc82350016) (w 0x29c43e783830d36 0x106c221851d13c6 0x17cc19a87bb1066 0xcac177878d0f7e))) (q (q (w 0xe0a19ac017068e 0x23426484d90b1a 0x12402c8769031a 0x37c1a389cf0576) (w 0x9bc19580cf035a 0x1efc3c687bb0a9e 0x1c1a046c32b05de 0x8320c6c33f0402)) (q (w 0x32100c2bf119a 0x79c0f48235031a 0xae42ef828b011a 0xbbc19a882b0566) (w 0x1dd400b80c90656 0xd1c00a801d0f6a 0x128c3898736802f 0x1014226889f0fae))))) (q (q (q (q (w 0x138426f8372803b 0x37c2a783b1003a 0x47c2f880cf035a 0x265459f408d84de) (w 0x1014226801d0e12 0x25fa00ec11f0be2 0x2ac41bd89f11006 0x33c06f8405167e)) (q (w 0x1fe43fb8662831b 0x14740c6802f118a 0x7426f84e1080a 0x1efc04687bb0f1a) (w 0xd1c0d68a430f1a 0x5400b87b50eea 0x107438f874e802f 0xf5c0a287710cda))) (q (q (w 0x1e7c3df855300be 0x6b4521811f0f1a 0x110c20d84850eea 0x5e00a80170f6a) (w 0x284c0e382850401 0x7616282ef1116 0x23600b8a7700a1 0x15c3af84a10c3d)) (q (w 0x1e0c07582ef0362 0x32420287bb04ae 0x154c1eb8293026a 0x110c2ed40578f1a) (w 0x1c642b1852881d7 0x2b3427084df088e 0x245412185031272 0x1e0c07281a70962)))) (q (q (q (w 0x48c02b851f01d6 0xf5c162860b016a 0x15e3c6826f0aa6 0x255c39d89d11575) (w 0x177c0d8875f0942 0xbbc00e8a1303ea 0x1d243dd82570f06 0x154c2f882c5080a)) (q (w 0x16bc3df826f0f3e 0x1cd42c2401d8f1a 0x1f5c39f820f1576 0x1c7c38987191236) (w 0x12c4121850309c2 0x1e0c07280d3034e 0x15c00e851f01d6 0x1efc1eb855304de))) (q (q (w 0x1e343cf85f10b5e 0x1ed414980c9080a 0x5400b808d00a2 0x760a78212802f) (w 0x1a6202bc06f02b9 0x18bc26882ef1536 0x1bc2fc8b4880df 0x14400b80150192)) (q (w 0xe0c2c689ba80df 0x2d60da8514811b 0x21a42eb88330119 0x18ac2ba828f0c5e) (w 0x2d2431784d105de 0x1bc0288017002a 0x5e02880170bf2 0x512028c30f0f25))))))) (q (q (q (q (q (q (w 0x1f6c3eb89530c6e 0x1e4a037c6bf0d86 0x34e00a877501c2 0x8aa072c0170ffa) (w 0xee40f1878b0506 0x2d4c1e2800d0b1a 0x17ec0a681250226 0x58459e851d13c6)) (q (w 0x1ed402881db0362 0x110c3cf81e50c5a 0x34c16380150192 0xb1c4e180e5002e) (w 0x2884069c01701a6 0x78416740e5802e 0x198408482b9001a 0x32420d8b4905de))) (q (q (w 0x5c06982c3002a 0x110c039879f01ca 0x5c06982c30836 0x34c53b879e802b) (w 0x5c0698153002a 0x5c06982c316a2 0x5e176881c802b 0x1ce3d285a91319)) (q (w 0x1ed43d2863114bd 0x4643f6814081a7 0x73c38540e58816 0x1eec2a7826f00be) (w 0x2682075c7bf0f3e 0xf9c2884113865a 0x49607c88f28233 0x6420a6c0290881)))) (q (q (q (w 0x2262045c08b0216 0xb6c34e414f8a3a 0x586338816882a7 0x5a618d83f706f1) (w 0x14740c6cb470e0d 0x5454287a483b7 0x47c4fc87b483cb 0xcc41c683568403)) (q (w 0x1a1c1e881f90a06 0x137c270891d1052 0xa5c11c82fe841b 0x8343a0420f85aa) (w 0x1a1c0fc80010c6e 0x83608f85f1123a 0x17c415f81ad041e 0x90e3da8287023e))) (q (q (w 0x1f5c32686c70e3e 0x19ac336883b0fb6 0x80433286630cd2 0x80212bc1e5040a) (w 0x15742cd420183ca 0x75c1e7858505f6 0x16f420484e10536 0x401c89f10896)) (q (w 0x1ce4340868703f2 0x1e7c34f891d00e6 0x17c415f80150c16 0x6b4107811f050e) (w 0x1cfc36381e50f6a 0x19ac41d87db0fae 0x80433286630cd2 0x662000c257040a))))) (q (q (q (q (w 0xee41db82631666 0x600087928073 0x17dc2d4834b01d5 0x275430583470486) (w 0x1f5c332883b035a 0x19ac36386690c9a 0x198c3ed866d0e3e 0x1e7a039c11f13f2)) (q (w 0x1cc3d280eb91da 0x41648b510f6a 0x10e2000c793002a 0x43ba40738822) (w 0x75e2398a2e8003 0xd720f2c3210705 0x8061e4850f0d56 0x962107c0331561))) (q (q (w 0x7243274243823a 0x1c0994257839e 0x220c55983b50652 0x9e45aa85710ad6) (w 0x96614a82128267 0x19a4335863f0d8e 0x1e62131c26f028a 0xa0e077879b0a9e)) (q (w 0x10ec19f831d11a9 0xa3e23c837706f2 0x104414ac8190019 0x10ec22080230bba) (w 0x4ca147c479051e 0x11e42d8816303fa 0x135c10c85891486 0x28aa099c2c90c5a)))) (q (q (q (w 0x154c58141638352 0x95e14382568577 0x98e02f855304c5 0x113422784e1041d) (w 0x1b2448d8258841f 0x24a4223850084b3 0x98c12c86e50e3e 0x17c1eb81ad04de)) (q (w 0xe41fe42598aa6 0x1bdc0fe80a7011e 0x2cd404b822f04ee 0x12402d87690366) (w 0x28041064039868e 0x1934363871f057e 0x19ac33687db0fae 0xe40a286630cd2))) (q (q (w 0x1efc143811f0be2 0xe63da81ad040a 0xc5432a808d1355 0x110420185dd081e) (w 0x1e7c23c828f106a 0x47c26b8a850072 0xb240754039850e 0x1efc01c878d04b2)) (q (w 0x1e0c0648a850f6a 0x275201cc00101b2 0x3643c180390266 0x543d280010192) (w 0x113201cc7930003 0x197c076408d8812 0x102c571408f8c72 0x3ae01c8774812f)))))) (q (q (q (q (q (w 0x3b61eb826f0579 0xe0a054c0950151 0x25ea099c3910772 0x2a1c14b420d8246) (w 0x223414b42638dde 0x103c21c42bd8426 0x260a176c4c5059f 0x1fc4226829b0806)) (q (w 0xc3e3cb814685f7 0xd6a195c2d701b2 0x1e544fc4335892a 0xd2e14382d701b2) (w 0x1da20afc15f0a8d 0x17f43ba435780b6 0xd7601e837686b7 0xc32088c0b90221))) (q (q (w 0x175c51443738f0e 0x27144ea88251212 0xf44566438d8ad6 0xed60a98abe8763) (w 0xf2c25383e98dce 0x69c28084ff0712 0x102625a850287fb 0x137c1f4848b87a2)) (q (w 0x1e0c0d383fd09c2 0xff60d187e887d3 0xa0224ac0990331 0x9ac34e449b848e) (w 0xf5420444c985fe 0x2614403819087ab 0x56e031815a8813 0xbfa268c55d0481)))) (q (q (q (w 0xe0a26cc2db04ce 0xf3a1f7c3ef07ca 0xf3e28084ff094e 0x54e37381530991) (w 0x57a279c121161d 0x13220afc32d088e 0x143e3738447964e 0x27da28ac3d502a5)) (q (w 0xd342254529823e 0xd362458acd0a02 0x1dd229fc1051495 0xfb41c14555904e) (w 0x102c55543ed87c6 0x158e2ef87f88abb 0x15ae3778a730dd9 0x15c63148959056d))) (q (q (w 0x137c362873f09a1 0xf5c07682ff09c2 0x196c35040ed84de 0x34e00a80d289a3) (w 0x19b4363871f07d1 0xfa608f81450cd6 0x1e343cf805f035a 0x3ac1b780d306b6)) (q (w 0x20c2069c62d05f2 0x1efc1eb826f12ee 0x193431f80ef0f76 0x47c0a286690e7e) (w 0x1dd40d6805f01df 0x1ed4069879f0f1a 0xbfc4088af886b7 0xd6a2bac1a705ae))))) (q (q (q (q (w 0xe6c2b8435b85f2 0x11042ec85e1141a 0x7ec17785f312e2 0x1e320fdc4d7021a) (w 0x1e32077c34f01de 0x1e7c3ba80ef00be 0x2aea077c0eb03f6 0x1cec46d835510fa)) (q (w 0xd3e1eb868d0dba 0x9bc1a787d30ad5 0xc042d487bb0f26 0x28b422085d90bba) (w 0x182c26b810103f6 0xb5c076434f88fa 0x1eec3c181a70f26 0x182c141834f0b52))) (q (q (w 0x1ed40778a930f1a 0x34e3cf835b01a6 0x8f434e40ed950a 0x19e433d86c10eb6) (w 0x283c2e9862481df 0xd3e0e78551060a 0x25121aac46b1479 0x3840a0435b8b0e)) (q (w 0x194412b82988ad7 0x185a2b8c2870d76 0x1b042b084d902f6 0xa64321883b0d3a) (w 0x17c41438257041a 0x34407185710eba 0x4a40cb40e38bd2 0xc940f2800d09ce)))) (q (q (q (w 0x60c21381670f4a 0x21c10a867b10ae 0x17a4059800301a2 0x1e7a001c3010372) (w 0x4418d82130aa6 0x109c04387a5039a 0x19ec42b863f0306 0x17a414d82150d5a)) (q (w 0x130421d40118602 0x39c3d281e5081e 0xc24780110192 0x130428840038b96) (w 0xc840f283ff09ce 0x69438787a50636 0xe9c4ed8003013e 0xa1c30886010cee))) (q (q (w 0x1eec13781b90bd2 0x157c2b085570c7a 0x25bc0cd40038f7e 0x10ec1ff814901ea) (w 0x794273840f0a22 0x6e418d8321064a 0x14cc2ee84388023 0x19dc3d283a70022)) (q (w 0x1efc25084ab0976 0x177423640878aae 0x71c07185350f5a 0x1aec32882990536) (w 0x19d404380030eba 0x155c2b0869d0cae 0x18f43dd85e9050e 0x13ac3d040038f7e))))))))) (q (q (q (q (q (q (q (q (w 0x1e9407187ad0256 0x1aec3288a050536 0x42043c5e9050e 0x3244148539074e) (w 0xa6414d81c70392 0x14fc21c409f8bd2 0x13b408c40d18882 0x6943b480d10022)) (q (w 0x27c41d86c105fe 0x12f425584bb0f4a 0x21c3ae86170942 0x9bc31e87bb0006) (w 0x18cc2f481b90f7e 0x1e0c3c687b50f82 0xb142f982c7050e 0x1442001c3610de2))) (q (q (w 0x25ba008c4ed0776 0x66c21d83ff0176 0x139c2078511032e 0xc8418d801103ca) (w 0x154c55d4011864a 0x27e1378574810f 0x3462ac854f0b2d 0x38e2a286450a85)) (q (w 0x19ac42b86471681 0x1ee42cd4119880a 0x5ee2df8b1882cf 0x60e30985bb0c2d) (w 0x4e0a280130281 0x6b413382dd15f5 0x14dc0118224832f 0xb8419941cd83c6)))) (q (q (q (w 0x1a7c3998568841b 0xb860d4888084af 0x252a199c0231161 0x11621b0c4bb080a) (w 0x2c4a1ddc34f0b9e 0x13744d843ff81aa 0xeee07083ba884f 0xc0e181855f0f99)) (q (w 0x11b60d6826f0e15 0x24aa1afc35f13e1 0xeee0e783bb1082 0xbfa247c4cd0881) (w 0xd12255c2730352 0xb7434e43bd877a 0xc0a264c4c9097b 0x37c32143038972))) (q (q (w 0x97c2c74539819e 0x10f229fc5470a86 0x17c56c455f88ce 0x15a626684388ac3) (w 0x20a22c2c4790871 0x162e25984a509c2 0x16be250882f087d 0x1014186835308b1)) (q (w 0x16de2f38af68b63 0x26a23bc477091d 0x287204dc4ed0372 0x172c227448f89ca) (w 0x2a0445745c18b82 0x16ec15245c386e2 0x3b2152c5cb0b92 0x216c3d2838d131a))))) (q (q (q (q (w 0x16a43e08039002a 0x2afa01cc1350b22 0x19ac36384bd897a 0x17c2ddc11f028a) (w 0x263442d879f0f1a 0x16942ee89ce8bb7 0x17f623c828f0876 0x20c41d480331315)) (q (w 0x12b425183d708a6 0x2bac3c94033860a 0x2d2418344538f4a 0x1712301c7750f06) (w 0x60a1afc40506be 0xe0a309c6c10fba 0x189e26084cb0672 0x18ae0c1880112c5))) (q (q (w 0x25aa318c2df0342 0x286c3df46398672 0x1f7447a8af88c8b 0x6bc440464f9076) (w 0x20ec3ee8b248cb7 0xf9c1f983828cbf 0x140c2c5850087cf 0x5425787c08b17)) (q (w 0x97427082f68cc3 0x47c0d680cb01ca 0x2c142708a5681cb 0x18fc36381d102a6) (w 0x19ac16d87db0fae 0x50412e86630cd2 0x47c2a7826f035a 0x103c09989ce83a3)))) (q (q (q (w 0x10ec220828f0bba 0x12d407281d10192 0x7ec1378783094e 0x263452187750b52) (w 0x1e343dd84a114ee 0x13d406985f108f2 0x39633087a50f82 0x119c3ba80010f59)) (q (w 0x1dd20e8c79308fa 0x5407087ad08e2 0x7463c981d10f4a 0xb6e3c98a930f49) (w 0x50431485ab0cd1 0x18140d680c90866 0x15341eb801705ce 0x9ec13b87bf0c6a))) (q (q (w 0xb0c1148b2d04ca 0x11d43da84790f3e 0x9ee23387ad023e 0x1e0a00bc0170c69) (w 0x18843aa42e7896e 0x16442a686350ee2 0x159c54885ae85ef 0x1f4c38f858b0a06)) (q (w 0x17940a286650cda 0x47c3da82f70b52 0x8ec1a8852a85ef 0x1f4c3ee82750ace) (w 0xa8435281450cca 0x16a42f289ef06f6 0xbdc1eb83cb07a2 0xb4c2f8811f0f6a)))))) (q (q (q (q (q (w 0xafc0fa8a7e8477 0x81411d85d10a32 0x51433187db0be2 0x47c3cf82c30bee) (w 0x194433423b8f5a 0x21456688ba85ef 0x17c415f869d0b9a 0x202c1a64085896e)) (q (w 0x60404286b90c8e 0x1e0c25b80ef02d6 0x190c0fa865d0ce6 0x1541148a5d122a) (w 0x104411d8049009e 0x27bc17b800d0166 0x1efc2d4827f0bca 0x1da43d685f1023e))) (q (q (w 0x1ed416185f705a6 0x8ea042c7750f3e 0x9ec53f80490bba 0x5c13b81fd05ee) (w 0xabc15380850b22 0x7843dd81df038e 0x1ffc233847508f2 0x1da416185f70eea)) (q (w 0x1940ff827a802f 0x1da400b882d001a 0x1ffc0f087bb03be 0x5e16185f70eea) (w 0x2161598a751039 0x28c281817d0541 0x19a433686590e3e 0x324086813f0f06)))) (q (q (q (w 0x2161618265010a 0x138425b85150b51 0x1c7c0d5850309be 0x1e0c335866d0d8e) (w 0x47c064810d027e 0x8a2051c05b07b2 0x177c0fe8819010a 0x20b4159881d001a)) (q (w 0x1c7c2c540858586 0x9a40a285a90cda 0x21416982a104e6 0x5c1ec805b0146) (w 0x1eb42fb811f035a 0x11d4233879f0f6a 0xb0c0ef87ff08f2 0xb6c3ba87930f4a))) (q (q (w 0x99c2c585a8802f 0x1b1c16982a112c6 0x514336871f0cd6 0x1b9c55f4085823e) (w 0xf2c1e885a913de 0x19ac363808507ae 0x17c08f85f1028a 0x119c3cf87b50f5a)) (q (w 0x17ec2fb847908ea 0x1dd43c682a905a6 0x1ed423a85fa810b 0x1dd404281ad0147) (w 0x267c1fe40858552 0x252401c40ef83ea 0x24a42de84f70f7e 0x27c419a84510b82))))) (q (q (q (q (w 0xe3a01cc11f00be 0x17942a3851913de 0x1c1c3dd80d30f82 0x193401c832d065e) (w 0x19a43e987dd0fae 0x17c438586650cc6 0x1ed407783fd023e 0xe63c6879f00be)) (q (w 0x1efc4f185a113b5 0x15442a985f70f76 0x10d415687830072 0x71c064810d0866) (w 0x1ed423c879f0f1a 0xe623387ad08ea 0x1ed40bc805f07d1 0x1e7c23387ad08ea))) (q (q (w 0x3be3ba878d08f2 0x47c09dc13b0425 0x1eb43df855304de 0x11e43cf805f08ce) (w 0x13841978450827f 0xf44259850282d7 0x27bc38f816b0dce 0x1f040a285db0cda)) (q (w 0x17cc1b7811f0be2 0x11d43da84790f3e 0x2c020bcc4670f5a 0x1eec326871f0aa2) (w 0x79c334866d0dce 0x8d40a2816b13de 0x162408f85f10b76 0x177c14587c1139e)))) (q (q (q (w 0x4fc0bc82b313aa 0x71c01c80ef0f06 0x119c3d684750f6a 0x1e3423c879f00be) (w 0x11d43da81ad0eea 0x17c30a40398eea 0x4fe1a0835a81df 0x259c2788a1f0019)) (q (w 0x186c249898703ca 0x10f429785f50bc6 0xdc48f840d03d2 0x5e627a878d0f5a) (w 0x13743b481b30929 0x1c7c28184ff07b2 0x261c0f2866d02de 0x17c24981450c12))) (q (q (w 0x14bc216879f0bc6 0x128427a878d137a 0x14cc2d089ce82fb 0x47c0be843d0bba) (w 0xc8442789e282fb 0x5f421d8441081e 0x2aa0bec17903ce 0xf6440c8769012a)) (q (w 0x154419487710722 0xc043dd834700be 0x6042fe879e8303 0xb400681ef048a) (w 0x10ec22085dd0822 0x2ae20c0c8c30f1a 0x7a61c1884f07c6 0x140c2b284e107bd))))))) (q (q (q (q (q (q (w 0x1f4c38f852b09fe 0x51415086650cda 0x17942f8811f13de 0x2ae429e83768477) (w 0x12402c876907f2 0x131c3c182df0476 0x2042f1851903d2 0x7bc1948231068e)) (q (w 0xc040168399085a 0x16443e0878d038e 0x1da20f4c4a10f76 0x12402c837907f2) (w 0x113c541850283df 0x198c33687d70e3e 0x1e020f7c1ef028a 0x5140cb86651586))) (q (q (w 0x7bc3cf805f0aa2 0x10f4201889f09c2 0x1eec0c084a103d2 0x1e340e3863502fa) (w 0x1f0408f89ef09ea 0xa8c15681790be2 0x9bc043417d8bea 0x17d439f85830b52)) (q (w 0x34c0a2866913c6 0x13d43c6834700be 0x27820c0c60b023e 0x79c18d851d1042) (w 0x13840a94197931a 0x1c7c27f83d509be 0x54e335866d0d8e 0x202c27f83d51599)))) (q (q (q (w 0x35c48a83b50d8e 0x14c0a983070196 0x153c3c1813b009a 0x65c3dd81fb01ca) (w 0x263452185a904de 0x182c08f878d038e 0x5e40be81810f3e 0xe43ba82a3055a)) (q (w 0x1363d2879305b6 0x128425b84530f05 0x13401c85fa8197 0x1e4c16d8017010a) (w 0xb6c3ba81ad0f4a 0x7941f38a38809b 0x6440c588c302e2 0x1da4266810d0882))) (q (q (w 0x67c0d081a90f06 0x4ee318878281cb 0xfaa0a9c4a1099a 0x5e621d828f081e) (w 0xdc20a9c55902a6 0x75c18d850b0c4e 0x18cc3df81530f76 0xab45428a5f0f82)) (q (w 0xe42fd878d0eea 0x2441f3851082a7 0x440b88193049a 0x62c0c884410812) (w 0xb7c3c181b5099a 0x84c31f86c512c6 0x18cc3df826f0aa6 0xab45428a5f0f82))))) (q (q (q (q (w 0x54c3cf805f0bf6 0xe402687b501ca 0x1dd400b878d010a 0x1e940e3879305b6) (w 0x17a416c8adc802f 0x1efc3e0826f0aa6 0xaf201cc6330c5e 0x1f04137855305b2)) (q (w 0x297c319862f0f7e 0x1363c681c70192 0x1eb428884dd05f5 0x4dc48f8201033e) (w 0x1b1414b84a112c6 0x20ec32f87d711f6 0x1a3434586930c7e 0x9bc2a982d90426))) (q (q (w 0x1efc3e085bf0b8e 0x11d4319862f0072 0x684195408580be 0x1340428a5e8123) (w 0x1363c681c700be 0x11040eb802d03e1 0xc6c52589e6810b 0x11d4042802903e2)) (q (w 0xcf418d81f0810b 0xfac23a862706e2 0x1343cf80850982 0x16a2026c2930eea) (w 0xb6432f40e592c6 0x1e0c26b87c10bd2 0xdca09bc4a10122 0x9642364153850e)))) (q (q (q (w 0x536016814c82fb 0xc3a0c0c2930591 0x17ea0c5c1ad05b2 0x93c4ed41818302) (w 0x10d40f881eb0327 0x27ca0cbc2930052 0x273c427849d0186 0x1ed4149860b0c6a)) (q (w 0x16a42a9817c8187 0x1e7c02f87b50186 0xc840c788170eea 0x64c21584310a5e) (w 0xa4c0f5824b049a 0x65c23387ad009a 0x17c0e380910f06 0x1e343ba84790f3e))) (q (q (w 0x5f642282e08187 0x103c299856d1095 0x64e192843f1566 0xe0c32d83810ed1) (w 0x4dc26384d50d82 0xb6412c87bf0326 0x1e0c3da860b0316 0x1dd43cf805f0122)) (q (w 0x62e07587c0826f 0x30c0108025026e 0x119c3d6804d0526 0x1e3423c81c7032e) (w 0x4de0d981908187 0x13540c9c3810705 0x5f43b48137098e 0x8431e82d90f7e)))))) (q (q (q (q (q (w 0x7c42a887c10496 0x1eec46180d303da 0x71c04887830186 0x119c3d6804d0526) (w 0x1dd423c879f00be 0x512026c1970f1a 0x24608f88c110c6 0x25ba026c04d0301)) (q (w 0x6dc0ae80a701ea 0x2b4c2778a488187 0x206433e87f903ca 0x34e18d851d02aa) (w 0x178c2d485ff0e8d 0x2f421785910f06 0x19f40ae858f0202 0x16a205ec28708fa))) (q (q (w 0x1cfc46080870bd2 0x196c36086c51076 0x2f40d8878305ae 0x34c061876904da) (w 0x160c28e847d0f1a 0x3dc18d879f13c6 0x93c12682f913b6 0x7ac1178231048a)) (q (w 0x1fcc14981c703e2 0xf643b1865a810f 0x6dc3c1876905ae 0x113a05ec19f0362) (w 0x17c43ed87d702be 0x3942f488c081a7 0xf5c16c85a8826f 0x1a9c3898503026e)))) (q (q (q (w 0xa1c44f80d30d7e 0x64c31a40d38be2 0x1e0c3b484d709aa 0x4de27a81a7035e) (w 0x2f606980bd1469 0xfb41f783930801 0x1e7c1ba83790672 0x128427a8137017a)) (q (w 0x1eb420785dd0806 0x41423e843d081a 0x34e31e87c0817b 0x5343c680bd05f1) (w 0x21c010802d004a 0xbe2012c47d038e 0x21e01287b50c5e 0x12402e80c30ed1))) (q (q (w 0x3dc122824d0072 0x5343cf81eb05f2 0x1e3414981c7010a 0xa1c01287b508fa) (w 0x340018ae48073 0x21c23e82f901ee 0x132c1c1809b0372 0x1ed401c84cd0982)) (q (w 0xc0604085804a 0x214082802102ca 0x21c0dc8039099a 0x13401287b508fa) (w 0x204a01cc79d004b 0x27e43e086650bd2 0x1ed43d6811f01d6 0x71c1438a5f11d6))))) (q (q (q (q (w 0x86a026c7750526 0x512042c4e10796 0x1a2445f40878616 0x244460804f0d4e) (w 0x3ac3e085e905b2 0x1e7c3d6811f0be2 0x33406e898d11d6 0xa4c0e38287009a)) (q (w 0x1da2026c775040a 0x145c27383e70352 0x1ed423a819f0a26 0x6843c1409b835a) (w 0x6b43da809b099a 0x1d5a026c775009a 0x26e298800d01f2 0x1bdc02183f30781))) (q (q (w 0x1474383818d14fe 0x110c021c7b5068e 0x13342318042817b 0x1ed423a81690f3e) (w 0x3404a81988087 0x103c0b8843b01f2 0x884021850707ce 0x26c0f980a3042e)) (q (w 0x11d42668633029a 0x6a43da87830ed2 0xa4c0cf81ad0342 0x2f424787ac8137) (w 0x4405c8111001a 0xf9c20784390876 0x6ec31984750a16 0xe8403940118f6a)))) (q (q (q (w 0x2540498419001a 0x4405780b10086 0x11d40f981690f3e 0x463da81bb0c66) (w 0x342078177093d 0x142c28383e70bfe 0x29c058871d012a 0x440ee824d0f76)) (q (w 0x1d7425587690376 0x230441d86510d82 0x71c10b8221043e 0x18cc3df87750526) (w 0x18bc3e082d90bd2 0x15ea008c04d0f6a 0x128432885590eba 0x78c0a688c10f76))) (q (q (w 0x17a416c80a30022 0x18cc31787bf0f82 0x1340e387b508ea 0x10e206855e8023) (w 0x10c039c0eb0f59 0x18d4149802d0052 0x13400884f50b22 0x1e9400b80250072)) (q (w 0x28e14980ea812b 0x1e0c3d084dd079d 0x34092812f0d3e 0x9ac357880b008e) (w 0x25405187ad08ce 0x26c17f84ab0ed2 0x18d441d86c10eea 0x13400884f50b22)))))))) (q (q (q (q (q (w 0x1e9400b80250072 0x1e7c0308768808f 0x7cc00688510a62 0x247c0a681250192) (w 0x1cc26b8467081a 0x18d402382d70f06 0x1dd402682930b22 0x9401c801109ea)) (q (w 0x1abc33580170f4a 0x18dc0668688808f 0x50415f80958026 0xa1c08f85f10122) (w 0x1f6c2f682050f5a 0x32051c2d90fae 0x1e7a053c12f0262 0x1e8440a84dd0356))) (q (q (w 0x8b43518275014e 0x103423381f3046e 0xb4014855e8163 0x71c05180b1081a) (w 0xbfc3dd82050526 0x1b0402385a905b2 0x1abc41d866b1016 0x1dd4026809b0d4e)) (q (w 0x5c01280390022 0x74441a40118f4a 0xb5c06487c10f06 0xa1c460829d05b2) (w 0x11e0e385ed0526 0xb5c3e08a0d0f05 0x11c2ec88c105b2 0x71c0f9824f0496)))) (q (q (q (w 0x11e3dd85ed0526 0x1e0c0e884d70881 0xa7416c82d70f82 0x17b414982871182) (w 0x44023802d0052 0x1e9400b81c70f76 0x23042f4818a8023 0x2540a2402d8526)) (q (w 0x19ac023c2bf0282 0x1a9c35787db0fae 0x29c3d685f1005a 0x2561438775022a) (w 0xa1c08f85f1008d 0x19ac35387d70fb6 0xb63ba802d0d5e 0x79421c839f13b5))) (q (q (w 0x1e8427884ef0706 0xb43d68467081a 0x26c10281c7012a 0x78c01c8775009a) (w 0x1e9400b80250022 0x10e427881e4805b 0x103405387a11196 0x1e0c03984d708ce)) (q (w 0xb416c82d70f82 0x94149801103c6 0x463d280170072 0x1fe200bc4c70f05) (w 0xd043d340258082 0xe60558768805b 0x2b52020c411018d 0x134413a4047875e))))) (q (q (q (q (w 0x4740258274809b 0x1a7411686430d46 0xb2c0c8404b85fe 0x69417f40738312) (w 0x18bc475409585be 0x1e0c51687c08137 0x11da051c2d905ae 0x3ec21d40b18202)) (q (w 0x26e44a240bd8822 0xee431c40c18a3a 0x30e2a1853f06fa 0x1f5c54f88910895) (w 0x13041c140c7823e 0x256309809481bb 0x2d4a08ec2a50b6d 0xfd43ec41258a3a))) (q (q (w 0x4c60538648825f 0x90209bc4bb0c61 0xe6c199414d8dbe 0x5560f185350a6e) (w 0x30a0b4c0c505a1 0x1141de41718676 0x16e428e89450a8a 0x5f606288b2808b)) (q (w 0x60618683530fe9 0x24520c5c56d13b5 0x4c20c6c055009e 0x103422d413183c6) (w 0x1474565419388ce 0x1e8405c800c832f 0x6cc0cd41a5943e 0x27d40d2891e8337)))) (q (q (q (w 0x24a0d5c40d08ce 0x24e05580af037a 0x2be013839d064d 0x6ce58183cd1051) (w 0x1eac22f80bf0311 0xd8c51b40bf882a 0x147410e82210a8e 0x7460d38a668313)) (q (w 0x226a0ebc41710f5 0x94415b41e9882e 0x258a0f3c1e70a6a 0xe744ed4185830a) (w 0x8cc30441ed8746 0xe2c41441ef8fde 0x24320f8c23d0c2e 0x280c390854503fa))) (q (q (w 0xb0428e81e10056 0x4a6094815a83e7 0x13fc28084a51569 0x7e415f415b8712) (w 0x86e54c84248403 0x25a034c29300d1 0x11cc40d40978be2 0x8de23a8568845b)) (w 0x29a211dc5e715d9 0x17a410642458bd6 0x2161978084841b 0x126c5e90cbd)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9334863232798682423321),(1,9482761462708102701152),(2,25389360799403214108672004),(7,92915712581717),(8,1351764),(9,1261025489527685125),(10,16979255381),(11,121510733455388),(14,2292169806059954773563903186337800),(18,124258102870167),(21,8449626715836416032917),(22,1013428677844287695),(25,500950144747628311465798867457996697018441),(27,8412530502476195242009),(28,7674638246272312606736),(32,972894630655205523),(33,118211795779732),(34,77380034136963377419436192),(35,3505286739757552427014),(37,435607954910499000600004662269200734240772),(38,504430099253493776),(40,98966516178965),(43,65287897906426778783719557),(48,1261048029516038161),(52,815244448266641493),(55,11843201526082977316871),(57,623988277361513036796581281932),(63,7969930299079226761351),(64,138555311235258),(65,7969961829222340280417),(66,3579060206902842753046),(67,35665156524193311313018888),(68,370271745889421828350556932640439307141124),(69,66498779238544706290983045),(70,12618104422856517148694),(71,25388475337673277540712452),(72,287228385464632841379900497928),(73,4219246330294658315468693994274948),(74,37782916774041237261099025),(75,188022797295635),(77,139103322169557),(79,34155881083294467783729181),(80,132505581248657),(81,7969952822022145286197),(82,1630375),(83,14429642884),(84,7674566190327542120583),(87,116561655931021),(88,1013427027301343385),(90,9445746397716005126301),(91,534853572993206891474937102484),(94,990910679572979859),(95,544758907212818263323842863244),(96,1949925),(97,72543961910107639308165318),(98,117661972979867),(99,1860110897226899481),(101,65289225945870155555438644),(104,111225787599531549271654441),(105,1134969235282763817),(107,1823973793681547270),(110,1013431426489106636),(113,130857051734184),(114,11807073700452095041568),(117,139100301754455),(118,9335079439123485098071),(119,240188780329932554224498057238),(120,111229624522298881059979333),(123,10268893316),(129,828758550046343313),(131,7859141737249454194841),(132,6936804533563372576901),(136,6641530511650326749316),(137,12101960436988187844616),(140,8701445908877896846757420702285844),(141,218254736023556),(142,309517654655852345189689081929),(146,139103590260905),(147,118207768879236),(148,6789122479188067098759),(150,432397797070323788),(151,9445872508949925068945),(152,8449608703637936480421),(153,131406270963909),(155,37783101313553311820128281),(157,47152719159955102896562201),(159,132506520838351),(166,12138466566639385706537),(167,125908377215140),(169,287228385944248190045396344852),(170,76171182104325590422462597),(171,761198506106298407),(172,138551150149788),(173,106390084249006640562798624),(175,93700089479932066428149810),(176,216060074885147),(177,1261048029516054545),(179,11843318662559812943920),(180,1017931177758515355),(181,240186664672854735527751106568),(184,72543961910107639509582025),(188,8302025743848871370900),(189,1711436585126035507),(190,76170665527929835294531739),(192,287229897618175675176329617428),(193,1711436585126035516),(194,34154368198067297917779976),(196,1031434828002959497),(197,132506520756420),(198,1787969185918369801),(201,122060220833990),(203,125908511170695),(205,999885439006548110),(210,999917329071644804),(213,122060556394709),(217,54500639996985495234348321209336537113),(230,8449626696043126374533),(232,4612235521360111845405),(235,1017935026518900883),(236,10773389486384832880644),(237,131956764688550),(242,1031444175731146949),(243,8449626698792509481108),(244,1017933924859789459),(246,15369609357),(247,9298289548613520146631),(248,63144820480376744562186669519052177440),(249,5111763979158692330856487885021337),(253,77682819043730490698145949),(256,93702598237101348761026566),(260,228702445502496),(261,2353026940507877404979661744947236),(262,11363757328498919055401),(263,56826890384325049247278468474989518852),(266,15790975927630359339028),(268,9445872508950931685533),(269,287227781813447340498492882964),(278,1013427028241260745),(283,1013427028241186973),(285,1711436585126027349),(286,114859759342610676980228128),(287,7342195999587315269654),(288,13577312604388730732585),(289,10330568516987066195975),(290,107598235323386772274618404),(294,15385147558008749203492),(297,71635791567149200395419796),(298,224851335888900),(299,558506283889164332),(302,2213825479221123923988),(305,567642167764628043597491691458048284762148),(312,4169450589554852831249),(318,132503634845865),(321,1080989268317118505),(327,990909029970157716),(330,124254612955268),(331,1387141674136010772),(335,128150748948012475185659933),(336,2213825479221123923976),(349,99136086532888357612363801),(358,1441220603456757785),(359,990912329042010308),(360,124258908332187),(371,85770296369245),(374,1139531116745236676),(377,138551150149807),(378,562996686222671901),(379,828759099802001543),(380,17181614233),(385,940937193163764750515459170377),(387,1261023840260243476),(388,4169292956418183430161),(390,10330568534579856220180),(392,11953868506667541897220),(393,65289410539439720031854615),(396,7969930301278451204229),(399,1031448572972146821),(410,257515709381291294091886379016),(411,287231409033736142291944603668),(414,972891882211819653),(421,4280081503403475410966),(423,30528992889953937791459348),(426,16980386007),(427,79169736351753),(430,7969930299079226876039),(431,3210116313280722411545),(432,2535588428842845678459030853566484),(434,68915560935102388437680260),(436,8892308035160411332777),(437,3210102804130436554759),(445,224306412503116),(454,9445872508951536042152),(459,7748447747163028619411),(466,77682782100701645718757512),(468,13577312604388730724423),(472,14610258207774461272137),(473,9445746396615687774361),(477,3726625148993387438105),(479,8818561598410118725766),(483,14021056788617746849869),(494,111225344855152483302244369),(499,123709689569425),(501,123709689569481),(502,132505782591689),(503,119860794826897),(510,10330613578271906013204),(511,1787975784867209222),(515,257506036793998641153001570312),(528,1531274456545656852),(531,972895731105652807),(532,12987070831177568526368),(547,1819630178901860384),(548,1540282755446382662),(553,8117540277714391040052),(556,12544240880419607224340),(562,118211795820694),(564,123709756727497),(573,990909029500002437),(581,12986944719391476154397),(588,7969930299079226695815),(589,1080967826297438376),(597,1441214007192264721),(606,1819630179707068448),(607,2515249074903823188992562502352900),(612,1819630179707658272),(620,1441176622521909277),(621,1585335794821480477),(633,218258896773124),(636,5132016674573996467982646822371463),(637,11363649242107861958661),(638,12544348975607361216585),(647,96718234938697844852695072),(650,871606505891877943168431554589),(653,27381235811),(657,436896998315434009),(660,10330568523584135995417),(662,107599010140684363212816420),(668,1824004580007124998),(669,129757741613093),(671,131956563624134),(672,9335137994715539505340),(682,81919253839896),(685,1387164214124494893),(686,12618104422856248205331),(688,84627943648308485461057558),(689,108863665012870),(693,10330559516384881221654),(696,1072091136079911856251622014980),(697,9334881263145614286982),(698,30528955852337957577236509),(699,1711436586065690677),(700,623994323798635247736668389544),(701,1711436585126035509),(702,6937351633570501068157775008382980),(706,990909030104375492),(709,106390084249002792741863456),(724,17247993968),(728,30528587061584315375886356),(730,1540278906820042759),(732,17181712585),(737,623994323798635254335147655364),(738,1387155418501259289),(746,124826092412252981700476978),(764,139103321890969),(769,1261093667771949078),(774,15385147560759206117436),(775,940942028867007175288410374204),(777,1445724207111176252),(780,15385147558008279416877),(783,257522056942897136030431387656),(786,257522057164249056065618214932),(789,37783101313557161385992224),(795,12618969110132251762695),(797,216055242866692),(798,563012082606710825),(799,3481897),(800,124824616366432827151122451),(801,222652312633348),(802,15101263984),(805,10330505466592283009046),(806,3481929),(807,1032479775975969645672121409577),(808,3547445),(809,309521886338974361763887595540),(810,8781668040435791446038),(811,3318029),(812,3481873),(813,1441205211099373585),(816,53332555784277),(821,3514649),(822,3547417),(827,563012083143884878),(828,3416349),(836,180165426779570180),(840,636377653200402804079133630633),(842,279796513545776008663348224020),(846,3309612),(852,123709890928668),(857,89464347903039054343880729),(859,3449143),(861,3547447),(868,3547457),(869,27203967239144241109311494),(870,132505044328614),(872,3318085),(873,29319919473846178935898120),(875,3318087),(880,14429790361),(883,222657145061452),(885,217709342736460),(891,7674633757517434462344),(899,15369552038),(909,3579082725449863135264),(916,3481957),(919,76169189653278907144831124),(927,3481969),(931,37783433305389451108974621),(932,125357748035653),(933,257517825333530544712202788872),(934,7859141737249454235781),(935,12987016787981905764377),(946,63145550647122476797166260155119796292),(951,1153060608063275196),(952,257515709381282286892631638024),(964,1017933926738911410),(968,12987070831177568067609),(970,10367592619970448998420),(974,14295572633),(976,122060220833942),(981,972895730300788883),(990,972895731106103431),(993,563000536660877337),(994,118761685926023),(995,29319919527889374464344072),(996,12618104422856248696854),(997,6383316631413488566420),(1001,3416421),(1002,3023205),(1003,3383639),(1005,3383607),(1006,3416445),(1007,309520072839514945129158246432),(1008,7564052382712138514580),(1009,15101141176),(1010,131401304367238),(1012,1261055726567235604),(1015,131957435981998),(1017,14295695513),(1020,124258102870150),(1021,93091568025196665124397081),(1023,14496997545),(1026,3416405),(1028,124259243991206),(1029,3514721),(1030,13490389145),(1034,972895731106521238),(1036,15167725703),(1039,102762421323924269040902169),(1041,1139548157295566941),(1044,49483258363948),(1045,846777897163399315),(1047,117110136283270),(1048,99136086640987943144554504),(1051,121510330744989),(1052,972890232944377992),(1053,3416373),(1054,9445872508949925167261),(1055,8707894651362471149736),(1060,77379554476576516559077533),(1063,132507191951564),(1066,287231408959917638049996210196),(1067,3514709),(1068,25692699239112873404039188),(1069,17181352105),(1071,12416393256),(1074,126034243319974085320417305),(1077,8043753310768959438996),(1078,8228220751506054955156),(1080,14056941434712359321620),(1081,344403809059726016964636602484242100093096),(1083,35062427820024499074736153),(1087,77682782141239542809231536),(1091,7969898747490334834833),(1095,27808430103891370167140360),(1098,623994323798635252136325742724),(1103,292183169190877664491052728342),(1104,118759336640553),(1105,14496899225),(1106,3449161),(1109,257520848090832965900962103304),(1110,27204041057644087159070738),(1111,9298240002969432588484),(1114,636377652609971868687901425812),(1115,3449129),(1116,959382182505381981),(1123,4280036485002005028889),(1125,139102919516317),(1128,1139536614974398628),(1129,139100905914525),(1131,6936804533562567082116),(1132,62870636653085369849487502),(1136,107598124629397786098835497),(1137,1927609365695995929),(1138,11363757363133736697876),(1139,1387177412491911188),(1140,12987016787981905764384),(1141,17181630677),(1142,14295834808),(1143,101716705206406),(1144,124259243991208),(1148,1022418282630906004),(1149,3514697),(1151,14496997529),(1152,1031448573777313925),(1153,12544240884268099321929),(1154,131951059410985),(1157,4612100396326377136148),(1158,103915996954781),(1159,563003285439946777),(1160,684615869347307573),(1161,99135643779503741924089881),(1162,218254266122244),(1164,6789217066326523355284),(1165,3547433),(1166,3244076),(1167,120960709206164),(1168,999895335081001105),(1169,940937193163764738970587004988),(1170,102266125492391),(1173,1387155418031357977),(1177,257520848017045989605989679112),(1179,846776246755033139),(1182,1139536614974136484),(1185,3579051193653321211912),(1189,287229897544375165541547163668),(1190,1126024166354862227),(1191,1783494178157273166),(1192,14430052536),(1194,9335115471767049961629),(1198,122060220833993),(1202,3023129),(1203,118209647976595),(1204,15090697706921468829704),(1205,68916741666351189388239046),(1206,138554573062360),(1209,129661574212671980068962324),(1212,99135643833552435346219033),(1214,1139548710608666793),(1216,12987070831176964505632),(1220,179776191578188),(1222,17181614281),(1223,27112382505),(1227,68916741670855888258367620),(1228,8412688192242479177875),(1229,132504440135849),(1230,8892299018614703702167),(1233,139104395894985),(1234,10367592637564782788676),(1235,8892303531561723240583),(1236,16846274758),(1237,131957436063918),(1239,871608923411475773052359835680),(1241,792726454156722311),(1243,1878069770868924493),(1250,9445872513900143747292),(1252,14610226678178284904519),(1254,1085493419445756077),(1255,15973761121),(1256,15167963247),(1258,16980517048),(1259,15839568036),(1260,55616491367525793297211525),(1261,15839568068),(1265,15973785697),(1266,118211460276420),(1269,57128128270896396512624776),(1270,12544240884268099248148),(1271,37783285731457754636484630),(1272,1540278906820018201),(1273,137454323122354),(1276,1261061223655587860),(1277,12544222866020157857817),(1283,8449626707038980866180),(1285,972895730502500488),(1287,257522057164172478927826354196),(1288,972895731106570390),(1289,846776247694598292),(1290,6789163011584847675537),(1291,972894631594926228),(1293,16175079640),(1297,1080988170349756584),(1298,16175079639),(1304,990910679572709523),(1305,138554573168781),(1307,15369535652),(1309,13577312605488242302993),(1310,16980386008),(1311,13577312605488242360361),(1312,125908511432872),(1313,16980517080),(1320,98967322140813),(1321,71637267500358471861739718),(1324,131957436039345),(1325,563017580702113870),(1327,17181712597),(1328,1842018980395655174),(1333,950360688592978068),(1334,69218825511269061470101669),(1335,16980385993),(1340,14429888665),(1341,102763306875732796166021140),(1342,1585320401322975249),(1346,16980386005),(1354,1837521980522930254),(1364,131957436063921),(1366,3209967671400791711748),(1367,123709555400851),(1368,2878016373705731522564),(1371,9335137994716143583432),(1373,111225344864159682557190192),(1375,1819630175344992288),(1378,8892159402078050238597),(1379,8744747577974843482260),(1380,1071965575448985769),(1381,124259243729031),(1382,1783478785128718412),(1383,8744770122914773704864),(1385,963883583378350217),(1387,7969822190145161552008),(1391,31435797822528365793714184),(1396,99139259521503217662427209),(1399,89464347903039054343864345),(1401,6936682918229545033761),(1404,11363649245956354228265),(1406,1261025489527668755),(1407,10920940921525658525704),(1408,871608923411475771952847912968),(1411,14020088509751603486811),(1414,12986944723789992796192),(1418,10330568516986596392967),(1419,807226369961993509482862608425),(1424,119687382821052574121762885),(1428,65288783422205408773832849),(1431,125907236200617),(1439,1842018978516606982),(1444,85772108210197),(1445,7220842387212345020977469918158884),(1446,1157563657733415089),(1450,132506319184038),(1453,6308121575647479361091357823385620),(1456,138554573062328),(1458,69219342056131922356371588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1475731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25212cc5e50c9d 0x17bc10d409585be 0x36e06d83608437 0x14520afc44502bd) (w 0x155c29d4269834e 0xc0420e857b049a 0x64213ac2d90fba 0x92e52880730496)) (q (w 0x9de5198ac700e5 0x9ee08f82870ca9 0xa7619f894d0019 0x2d626184e70169) (w 0x147459781e116c9 0x8c2d1822a854b 0x78415281f30a6a 0x786160851d165e))) (q (q (w 0x7ce30084890c21 0xce42c689ab06e1 0xf4458642a7939e 0x46c25f89f8857b) (w 0xdec4b48055009e 0x128c25781ad0dd6 0x2cfc57e42c1895a 0x25a402a804f04aa)) (q (w 0x6b408f889e84ab 0xa1c30c869c8597 0x107c00d8aad0c86 0x1c540918121100a) (w 0x10142148337113e 0x17a414d401b895e 0xb8c3fd4123850e 0x147440442db8bd2)))) (q (q (q (w 0xbee07c8a3085c3 0x27c422683af1051 0xc2e08f85f10fae 0x17c44f880470899) (w 0x14e425e4047823e 0x19b436482430fd2 0x14c06f81428487 0xc3e08f830680a7)) (q (w 0x6aa18dc18d1239 0x71c495432589d6 0xcce0e18b288657 0x25ca0a6c14d12f1) (w 0xd1429f43378b9e 0x21642e88624868b 0xdf40038894869b 0xd4628e853f0ff2))) (q (q (w 0x51432580cf041d 0x17c4202805313f2 0x1ca1a9c1ad023e 0x276c29a80af03ba) (w 0xa920eec51d04ee 0x1cba0aac51d02aa 0x10541cb817512ce 0x6dc0944175851a)) (q (w 0x17ac18181b28253 0x1d6447d83050aa2 0x1cac42b84fd0e52 0xc0e2e789028367) (w 0xbfa1adc05f0f8d 0x99c16e85670c26 0xd863ea852485bb 0x14921b7c33f0931))))) (q (q (q (q (w 0x160c2a585190366 0x244c06881f5065a 0x1b7439d86b315fe 0x15642f2854f0d1a) (w 0x26020d9c05f04de 0x8ec1884373835a 0xe1c34e88290da2 0xdee09a88a08623)) (q (w 0x28da037c11f00dd 0x7d40e387070226 0x229445b821115de 0x16444b6411380be) (w 0xfb403b83188703 0x6944cb43198706 0x12cc37341a5881a 0x1b0c38b84c90e9e))) (q (q (w 0x12dc38d4387835a 0x1fe21c4c1a705be 0x1cf21c5cad31032 0x278c2c18a3f0226) (w 0xe3e2a9826f07ae 0x140a02bc0fd00ad 0x3f625b82df03e2 0x3f20f8c9af0581)) (q (w 0x14744e643a3834e 0x203400185b8876b 0x11e419443bd89ea 0xb2a194c43b087e) (w 0x15c438442cb8be2 0x108a1e0c5f10f92 0xf1446c43cf895e 0xf5611789ab0b1e)))) (q (q (q (w 0x1f2c29a825104a5 0x9dc125853484a7 0x92e0df84cd0202 0x26ac101807f06a1) (w 0x147407181db0fde 0x64203fc5f50c66 0xe6c51b82ad0552 0x38e519857f073e)) (q (w 0x4944be8ab71389 0x76e55b838c8323 0x1f820b3c16705fd 0x3c4418416f82de) (w 0x273c2c183d70aa6 0x7a41c140f18a3a 0xf5c137816683d3 0xf662378a0a871b))) (q (q (w 0x7ac1be80070689 0x276c51b88af049e 0x11ac31a43458a3a 0x1fba1efc5fb0bee) (w 0x17342bb43e9845e 0x1d6c29a829b0aae 0x1bfc42b81c70ca2 0x38420284250436)) (q (w 0x15e210dc2d90bd2 0x4721f6c83f0736 0x15ca08ec5590a9a 0x13340bc43f38586) (w 0x920bcc479021a 0x13a401684610bba 0xdc16440258682 0x5362a7814c87eb)))))) (q (q (q (q (q (w 0x183a204c4af0239 0x1bec42b87290eb6 0x174c2e58652882b 0x116220bc2d90bd2) (w 0x15642a68305082a 0x110418082ba882b 0xf6c36180c9114a 0x98a15dc4ab0612)) (q (w 0x962131c1cf1076 0x1212cc2630942 0x5043e485cb03a2 0x1c7c336889f0026) (w 0x13fc38987d70aba 0xc0c1224005835a 0x215c3568729095e 0x21437542458d5e))) (q (q (w 0x4e60668139031a 0x22aa0b8c46f02e1 0x117c22e832d09ba 0x3bc2138334831b) (w 0x3be02f818d022a 0x6361a785cf0699 0x1ca4357833711c1 0xb8c073829f052e)) (q (w 0x1dd214bc4bb039e 0x1e343dd879f0776 0xfc426783b2853f 0x20bc0a882c88607) (w 0x73c0c6403f807e 0x24620a8c3050aa2 0x252c3c180c906d2 0x101431a81ad01b6)))) (q (q (q (w 0x198400a87c10bce 0x1dd408f847f0f6a 0x1dd206dc5f70906 0x36c3c9418d8a46) (w 0x120c23f87b5031a 0x1ed40c687930586 0x1eea06dc47f0906 0x1efc204815582aa)) (q (w 0x101400a87c10836 0x3cc50a43358f3e 0x8ac0ef80f7001a 0x1da413f807905ee) (w 0x240c402871514fa 0x121419a81e10f76 0x5420d84f50cc2 0x1eb406d879f080a))) (q (q (w 0x15340aa40f38586 0x3cc3da86330f7e 0x106c161885b00d2 0x1eb406d879f002a) (w 0x38408c88e280d3 0x17c42408775023e 0x3ce00a87c10bce 0xb6430682750e91)) (q (w 0x285408a82008233 0x29f431d87690d0a 0x1ad438187150b6a 0x32406a80e90232) (w 0x1f042f882d91216 0x1e7c1028405002a 0x12141638661050e 0x1a43c980f30f6a))))) (q (q (q (q (w 0x1eb420d80db0f3e 0x36e451818c80d3 0x1dd410d834906bd 0x15343dd851d1146) (w 0xb642fa86330f7e 0x1e7c06d87b5001e 0x50a007c0150f82 0x1f5c33580470c6e)) (q (w 0x1abc25c84a90fb6 0x3842e287c30d4e 0x1f0416c8405023e 0x228c3ba4047802a) (w 0x1e4c0078347008e 0x1a43ff80690f5a 0xf3419886ca801f 0x156402f814d0e96))) (q (q (w 0x101408e84a90972 0x187a034c0150f82 0x253c3da80050762 0xcc43df89150c66) (w 0x1a406f80cf065e 0x1d242a885b10e96 0x179c20285f10f76 0x17c08f80150f82)) (q (w 0x1f8453640058f3e 0x2434299853502d2 0x27342c485a1046a 0x38c4ed40698a3a) (w 0x1d2c1178301036a 0xd442a9832d0fde 0x2d2403487bf0c6a 0x101400a841b0192)))) (q (q (q (w 0x14060879f00be 0x17ec16287750bea 0x1eb4007878d0526 0x57c14488ac81b7) (w 0x1f5c063842513e2 0x199433184a9100a 0x36c186818116b6 0x1e7c002851f0a3a)) (q (w 0x1f042f384050be2 0xa4c007878d002a 0x1dd42fa87ad023e 0x27ca002c5fb058a) (w 0x1e0c0f7818f018a 0x28cc09b837f073e 0xab43df88af0b86 0x155c2d082a30552))) (q (q (w 0x1f0420d89db146e 0x3c3c687ad002a 0x17ec16287750bea 0x316060851d000a) (w 0xebc0af82891561 0x31c58a805313e2 0x1bfc37a866d0fae 0x10142f88b5b084a)) (q (w 0x47c00a87c10bce 0xddc2d289aa81b7 0x1fe412f803d01c7 0x662079c51d0e0e) (w 0x12bc13087b5036a 0xa7420f8235092e 0x7a40b9880503ce 0x341c18703051a))))))) (q (q (q (q (q (q (w 0xcb419f8339089e 0x1e0c06d80c901e6 0x3141808317118e 0x147c28e80c1063e) (w 0x1f042f384050be2 0x47c007878d002a 0xb143ba85f50f5a 0x31600283470bf6)) (q (w 0x90a068c26f01a1 0x1c2400a87c1035a 0x34405289d081b7 0x1ed450d87bf0186) (w 0x106c382873f01b6 0x1e343d680150f82 0xd72079c7bb001e 0x1fe42a385430b4a))) (q (q (w 0x3cc4f8832d0186 0x1eb400784050836 0xc044d240c38bea 0x1ed41b8866106a6) (w 0x179c20286330b4a 0x3c3c680150f82 0x8ec09640f38f5a 0x1cec08cc7dd136e)) (q (w 0x18d42ac80d109ea 0x1f042c180f30f7e 0x1134007878d002a 0x1eb42f88405023e) (w 0x47c08c844c81e7 0x1f042ac85f1080a 0x1b5c34e4119802a 0x72c08c868d162e)))) (q (q (q (w 0x153c13784f50416 0x179c3df86350ab2 0x11341d780150f82 0x4662f88405023e) (w 0x263c108852102f5 0x83c2be841f0dce 0x1f744db87db0c7e 0x19a406f80cf100a)) (q (w 0x137c4a586650cc6 0x1ed433081ad06a6 0x15240fa81190c66 0x17c422683af01e6) (w 0x543e085e7080a 0x1eb408f800f0f1a 0x2c5a079c32d068e 0x9bc1d4823b1312))) (q (q (w 0x286c3df85590a9e 0x1f744db873f0f6a 0x1c0c38280db1236 0x543e080f30e12) (w 0x17d43d6800f0f1a 0x30c28c87bb068e 0xb143ba8005018a 0xeb418840f38bf6)) (q (w 0x149c12085250396 0x1efc2ac854f01a2 0x1cfc3da80531436 0x36c33687d30fba) (w 0x113c38487030e0a 0x1eec061851901e6 0x47c0028347018a 0x17c42fd82c50eea))))) (q (q (q (q (w 0x543e085e7080a 0x16007878d0f5a 0x71c1808a370e91 0x17c2a982130e96) (w 0x36c3da847f0f3e 0x3c3c687bf04de 0x17c422787091236 0x30e3d6811f080a)) (q (w 0x1d240c5884f0181 0x5a43f040c58602 0x213c11a890d0316 0x11428e89cd0b12) (w 0x107c48984a10f76 0x67c1fd80b5018a 0x18cc0a280c90ed2 0x121402f830d02c6))) (q (q (w 0x1f042f3841b0f3e 0x19343818805002a 0x1c2433686030e0a 0x47c20285f1089e) (w 0x4d4007878d0f5a 0x1ed2022c0050186 0x113c022847f01b6 0x1e3400284050be2)) (q (w 0x1163d6811f001e 0x8f41b983c71051 0x1bc40287dd0e3e 0xd4c55886650cda) (w 0x36c1d780df019e 0x6b4165894b13de 0xd1c23f87b50cc2 0x1f042f384050be2)))) (q (q (q (w 0x47c007878d002a 0x12a409640b58f5a 0x76458340c38972 0x263c456868315de) (w 0x37c06785390692 0x30c0c08903083e 0x19a440287dd0c7e 0x1f042f384050cca)) (q (w 0x346198832f002a 0x107c3dd80c506a1 0x179c202841b1206 0x3c3d680150f82) (w 0xbf40f940db8f3e 0x121c06d88570eb6 0x2cfc061871109c6 0x179c0688145061a))) (q (q (w 0x47c14980150f82 0x3c3c6805f065a 0x1eb43cf8331065e 0x11405a848509ea) (w 0x30e002841b026a 0x107c06d84871159 0xc340678915129e 0x1c0c336880500a6)) (q (w 0xcc406187c90e12 0xcb405a879f065e 0x10142f8811f008a 0x1eb400a87c10bce) (w 0x116007878d000a 0x101420f80c516c1 0x198400a87c10bce 0x276446b40538f6a)))))) (q (q (q (q (q (w 0x1134308811505a6 0x1bd442b87d70eb6 0x3fc3b4812900a6 0x6c3c1819f035e) (w 0x121c30084df03a2 0x198416285e70be2 0x543e087b5080a 0x1fe42ee8396816b)) (q (w 0x2764094800d02da 0x1e0c08a832d01fe 0x17c426d844d0892 0x1bd43eb82c5001e) (w 0x1c5453e8769036e 0x1984241879f100a 0x1424087b5080a 0x1dd43d680150f82))) (q (q (w 0x1a406040c3808a 0x4a4006828d06ca 0x17dc0db80ff13b2 0x8f44144069858a) (w 0x2432067c5e7057a 0x158c2a48a130b12 0x113c15f832d03ea 0x19dc3df8069022a)) (q (w 0xbf430881830b9a 0x3fc09487ad0be2 0xe8c3c180cf058a 0x29f43b480c309c2) (w 0x1aec3eb87150eb6 0x1bd440288570d92 0x3c2f3841b0dfe 0x1ed420286610f3e)))) (q (q (q (w 0x120c05a80150f82 0x1402287750902 0x168445740698f5a 0x147406085f70a66) (w 0x14c3dd830106fe 0x19840348903083e 0xb1424187b50f3e 0x101402287750902)) (q (w 0x1eb400a87c10bce 0x12a41854005800a 0x60433181c90972 0x179c202856102a6) (w 0x38408f80150f82 0x1e4c3d68775008e 0x116007878d000a 0x543e085e714f5))) (q (q (w 0x14e2418a1a808f 0x654267814904ed 0x9840be8579107e 0x1f8c03f83bd045e) (w 0x18f43dd851d0182 0x1ed40dc80530f7e 0x239c3578857008e 0x1f042f3841b0906)) (q (w 0x143c987ad002a 0x11e022800f0f1a 0x286c11783ed0689 0x14e28e848100fe) (w 0xf3c37f865111c9 0x5443dd80530f6a 0x101420d80470f3e 0x1eb400a87c10bce))))) (q (q (q (q (w 0x1e4c143800f0f1a 0x281a023c045000a 0x83448e4053864e 0xa1c2a881cf048a) (w 0x112430089c880d3 0x10142f887d70baa 0x2d600a87c10bce 0x107c18080c50689)) (q (w 0xdfc56680b50dea 0x298428d85e7070a 0xdac1ff80690f76 0x19843cf8047050e) (w 0x3c3c680050f26 0x1eb400a87c1080a 0xefc0038052816b 0x1eec28e80c1016a))) (q (q (w 0x1e7c1b583ff00d2 0x101400a87c10836 0x1e4c143800f0f1a 0x1a63d68047000a) (w 0x6c40be8253107d 0x3042fa86350b42 0x2d624184f50a3a 0x215c2248b21083d)) (q (w 0x25ac3578703065a 0xb642d28af9049a 0x179c20285f50c6a 0x120c27a82870f82) (w 0x1a405a87bb039e 0x11c06480510cc2 0x106c3d68015008a 0x143c9800f0f1a)))) (q (q (q (w 0x4542be40c3939e 0x93405b86b50e06 0x1f042ef85dd05b2 0xd1c07480d5050e) (w 0x2d43dd81cf0906 0x324028866100d2 0x1eb400a8045008e 0x1e4c007878d0836)) (q (w 0xc4c1e040b5800a 0x179c2f882d90036 0x3c3c680150f82 0x3a406a80e70192) (w 0x1eb40028793008e 0x2b3402280690906 0x2d43d680c3070a 0x7dc11f87f88037))) (q (q (w 0x6c1ff84f3005e 0x1e343d68405016a 0x11c0748287001e 0x61a00dc0050f26) (w 0x94c179857903da 0x1efc31e87bb00fe 0x1e4c3c68a1b02fa 0x1eea017c1bf0902)) (q (w 0xbc3df851d0c7a 0x12043c687931436 0x1a616c8af8805f 0x14400d802f0f69) (w 0x1402280470192 0x1eb400a87c1001e 0xc0c1c140058836 0x1efc31980251092)))))))) (q (q (q (q (q (q (q (w 0x1ca43da852d037e 0x11c418286ad048a 0xa5c3c18069000a 0x154418281cf053e) (w 0x17bc143879f0a3e 0x2bcc210400f840a 0x1b743368805028e 0x1fe419683590dca)) (q (w 0x2bc1cd8053000e 0x28dc29a802b0602 0xb6c16981c70f06 0x38402f85c51256) (w 0xa1c149879f0836 0x3c3dd851d040a 0xd441f4857e802b 0x28dc29a839b0b42))) (q (q (w 0x17d416c8299038e 0x1420d877508e2 0x182c10285ef050e 0x3c3dd80c10a3a) (w 0x223c0cf81868037 0x104c11a84af05a2 0x1624427856f0f6a 0xc04057839b144a)) (q (w 0x28dc29a802b0f7e 0xb4c0e387830aa6 0x171449582db002a 0x106c00d80e100be) (w 0x1474143879f000a 0x5600787bb0182 0x276c16c83011245 0x1dd423885f50b42)))) (q (q (q (w 0x1ed425780c10bde 0x1ed44878005144a 0x3c3dd8005144a 0x19443ae86af10ae) (w 0xf6c2cc401b802a 0x8405589050ed2 0xe6c1ca8a3703d6 0x15e441f81ed0aae)) (q (w 0x154c117825b04c2 0x6c3df83510fde 0x160c00a86ad0e7e 0x3c3dd851d0182) (w 0xa4c3cf841b0c16 0x1634439400f840a 0x5628e822f0466 0x163c3fc837d09f1))) (q (q (w 0x76a00dc51d0fde 0x30400a801b0c5a 0x57200ac0050836 0x1443b481bd0256) (w 0x544024805d0192 0x73c2a88293003a 0xd543da401b84de 0x11c452187bf0036)) (q (w 0x543dd8749053e 0x14102800f0f82 0x12007c2930f3e 0x56007878d0dc2) (w 0x156416c84170829 0x13ac098401b81c2 0x14740e081dd0056 0x1eec25087830ed2))))) (q (q (q (q (w 0x6c3e182f50612 0x38451e87c105b2 0x106c23580150eea 0xa1c149879f000a) (w 0x562c8800f0f1a 0x1f041c084711221 0x7600a87b5000a 0x19b4452880b03e1)) (q (w 0x6b43a2873d0e86 0xae18487688043 0xb4c46985f30206 0x283c3148623038e) (w 0x155c4e785190bae 0x8455d859f0b06 0x215443b84a10f06 0x17bc14383050a9a))) (q (q (w 0x1dd40d680e107ae 0x1da2017c0050dc2 0x115433580610336 0x24ac38386af08ae) (w 0x25540e381fd04c2 0x1dd4070879f0a6a 0x30428e80050dc2 0x116007878d024a)) (q (w 0x27e40a381170635 0x59c3a282d50cda 0x11e0d683d70b36 0x21dc25080450f05) (w 0x155c4ed830110aa 0x1eec0608583008e 0x1e7c1eb85ef005e 0x1b843ba81ad01c2)))) (q (q (q (w 0x7400a87b5000a 0xe2017c00f0f1a 0x1fbc335826100c2 0xc9c38386af0722) (w 0x87c10b82211256 0x14d405781c703c6 0x1e7c20d851d13b6 0x14370877501c2)) (q (w 0x167201cc00f0f1a 0x1d242a688550042 0x17bc2c180390f76 0x3842c8879f07ae) (w 0x143708775035a 0xbc2fd80150f6a 0x822017c00f0f1a 0x128431482d310ca))) (q (q (w 0x1eec3a485d710aa 0x17bc01789e3139e 0x6b4070879f07ae 0x1ed400286e10eea) (w 0x3c3c6801d002a 0x2154010859e803b 0x278c3dd87490a9a 0x742ab80470b06)) (q (w 0x1b843ba80e1035a 0x1400a87b507ae 0x3c3c685ef0f3e 0x1cac47d8032802b) (w 0x153442a85250042 0x273c3dd87490a32 0x17bc002844313c6 0x6b4070879f07ae)))))) (q (q (q (q (q (w 0x21540108594803b 0x6b41eb83050a9a 0x1374490858e8043 0xb042808115074e) (w 0x6b4335880b13f2 0xc9a017c4b10f06 0x28dc46880a5039a 0x24ac1d381c70a7e)) (q (w 0xbc36386af0a1e 0x1e3420d84ad0946 0x1da41328591001e 0x6b41eb801504e6) (w 0x1eec28e890f0f82 0x38400e85830042 0x28da019c79f0bde 0x1c7c18086510656))) (q (q (w 0x1eec019874f10aa 0x17bc00e85830042 0x6b4070879f07ae 0xc044ed8748803b) (w 0x89402487708067 0x24740fe84fb0236 0xe9c0e3858f04ae 0x1b1c357850f1256)) (q (w 0x243c2c88287005e 0x17bc42a84a3095a 0xbe1eb81ad01c2 0x219456486dd15d1) (w 0x18a416982e905e2 0x278c4e787bb0bae 0x21dc2508783005e 0x155c2c9803310aa)))) (q (q (q (w 0x243c0d687c1003a 0x3c3c685ef01c2 0x9cc3b4826b04ca 0x763cf83d7002a) (w 0x74017c6e10ee9 0x76007878d000a 0x8ac56b80290019 0x1e40e1833305ee)) (q (w 0x2b3a014c46b058e 0xf5401c857f09d6 0x1e0c06083df0382 0x1dd400d82f50f76) (w 0x11ac51e87c10052 0x9cc3b4801d0f6a 0x1e34143879f000a 0x541328591001e))) (q (q (w 0x232c0508382802b 0x6e447805b0ed2 0x8643b781fd16a9 0x1e0c41e801b0942) (w 0x6e07082d305ae 0x4bc1d388cb0705 0x1da454a878304fe 0x18412a89ed13f6)) (q (w 0x2194357866510ae 0x1eec3a4801b0b8a 0x6b43e085a90322 0x1420d80e1121e) (w 0x3c3c680150f7e 0x1e34002802f0f3e 0x28943da400f801e 0x1400a87bf001e))))) (q (q (q (q (w 0x1b9c0e5869c801f 0x20143e984fd0a5a 0x5341e683d30366 0x1eec3a4854d0ab2) (w 0x2bc05640158f3e 0x155c3b481c113b6 0x28ec13087830792 0x1fbc166859d0b2e)) (q (w 0x160c52c86c30e7a 0x3040898351004a 0x9bc20d87c1002a 0x1efc3ff878d0aa6) (w 0x3c3c9846b1436 0x11ac51e879f000a 0x17e41ef4015800a 0x286c00a8775058a))) (q (q (w 0x3c3c9800508d6 0x1e4c53c8004802b 0xe3c3df401b801e 0x3240b7401d8f6a) (w 0x314257818b111e 0xa2c3c487c10706 0x162448682350a82 0x6b400e89cd027e)) (q (w 0x14743cf805f0836 0x6c3ba80370182 0x3c3c980050886 0x2152014c0150f6a) (w 0x160c06480211046 0x177c2a485eb0566 0xd0c3dd87490bae 0xbbc0cb81ff1596)))) (q (q (q (w 0x1efc31a83d707e6 0x216c161879f000a 0xa43c6800f0f26 0x1dd400a87b5035a) (w 0x12444740218036 0xacc2d380c90452 0x2b2c1a185df0a92 0x424415800d03fe)) (q (w 0x3415781748073 0x9e44ce83430446 0xb94492899b158a 0x1401c82eb121a) (w 0x275400d8775035a 0x16442d484af0586 0x3c3c9885b0042 0x543da80290f1a))) (q (q (w 0xc0459787488043 0x1e4c014878d0042 0x8c1d24021801e 0x216c1528b2f0d22) (w 0x3c43df40298a3a 0x8d201cc0c10b42 0x742c480c50f12 0x1cfc01c85f70546)) (q (w 0x19a451b824f0c9a 0x250c0a383010066 0x304014878d00be 0x1e4c002841b0a3a) (w 0x68c5a4879f001e 0x543da80210f06 0x3f2014c01b0eea 0x16a41e582df03e6))))))) (q (q (q (q (q (q (w 0x216c474850309fe 0x1c543ad80370f1a 0x1bfc40288570d92 0xa43dd85eb103e) (w 0x843c181a30962 0x543da801b0eea 0x110c3cf800f0f26 0x243c2d4400f800a)) (q (w 0x294c31440158b22 0x140416984a10792 0x20ec38f85c509fe 0x13742b586650cda) (w 0x205422d81ad022a 0x5c42eb85dd0c6a 0x13d419d841b002a 0x3c23787ff0f26))) (q (q (w 0x3c23785f5000a 0x56002802f000a 0xddc0368aaf0019 0x1ed423483eb067a) (w 0x3c19d846f002a 0x2fc3c14015800a 0xec3ba800d026e 0xddc2ac839d024e)) (q (w 0xe0c3df89e5067a 0x141428485070f82 0x11a45378025144a 0x20542fa878d0f76) (w 0x5447885dd08b6 0x14007833b08de 0x1e3409a83f48037 0x8409587748043)))) (q (q (q (w 0x177440a801b0f6a 0x110c00a895111e2 0x56002800f08de 0xb840c481fd01c5) (w 0x3042fa85fb1482 0x3c237833b002a 0xc740534005800a 0x143d2846507b2)) (q (w 0x1eac1e1886c801f 0x1dc10e800d0a92 0x103419d800f00da 0x1e9423c88ed12ba) (w 0x7140cc400f800a 0x5626384910982 0x44427381c50329 0x5419482fb093e))) (q (q (w 0x56208837f02ee 0x2ec1c183c30339 0x10ec17d83150222 0xdc200dc4110872) (w 0x1e0a010c3150726 0x156413984cd012a 0x8442787bf0c6a 0x1f9400a801b0942)) (q (w 0x1eec2a385490bae 0x3410e8011029e 0x1f43b4807700da 0x3c3d680eb0f82) (w 0x263423c87ff0f3a 0x6e00287a511da 0x128409e866b0429 0xd8c21e85850192))))) (q (q (q (q (w 0x1da420881a90036 0x1b403b807d001a 0xb643ba811f0092 0x3c3d680eb0f82) (w 0x11e43ff87930f3a 0x22200dc0050f4a 0x159432b8031006a 0x15ec0ea869d0d12)) (q (w 0x186432c82bf05b6 0x1f6c41d87dd049a 0xbfc35f86c10d8a 0x47c2f882870352) (w 0x8b406e402185b2 0x843b4827f0c6a 0x29419c822504ca 0x440a787bb131a))) (q (q (w 0x1f043ba8793040a 0x1ffc00787ad01d6 0x128400d879d08f2 0x143d284110166) (w 0xe0c4d480148043 0xf8c1fc85a5013a 0xddc28586351336 0x2400580211072)) (q (w 0x3ac4c68011029e 0x1ffc3ce800f0f5a 0x6c00287a508f2 0x342d689b2802b) (w 0xdd4285831d0c6a 0x142c5a6402186ee 0x34112831d06f2 0x54010833f014a)))) (q (q (q (w 0x1eb4075898d0022 0x1e7423c87ff001e 0x5600d80050f4a 0xde418c83eb0c69) (w 0xce4006831d059e 0x1eb4075898d067e 0x1e7423c87ff001e 0x5400d80050f4a)) (q (w 0x15242d68aa88043 0xc7400681ff044a 0x44010837706ea 0x143d28479131a) (w 0x55c17f40218036 0x20ec3ed86c1057e 0x1e0c0d082db0d4e 0x6c00a802105f6))) (q (q (w 0x3ac08f87c105b2 0xa1c00787ad0be2 0x1ffc3ce87930eea 0x143d284790022) (w 0x10ec07a82c8801f 0x1ed200ac411017a 0x221c0dc87690cb6 0x20ec36080f702ba)) (q (w 0x73c05180f50532 0x1e4c16482870bda 0x2620880090f1a 0x6e02c826d0541) (w 0x21fa010c2510b01 0xe0c0eb84c10a7a 0x1da2012c3770672 0xdc1fc811f0036)))))) (q (q (q (q (q (w 0x142c3da8635035a 0x1bc06b869c8053 0x6b416682dd04ba 0x130426387b50f06) (w 0x9943d68383023e 0xddc012833b0672 0x18843e080210052 0x1dd415b8a1705a6)) (q (w 0x2447f828d01f6 0x1e3400a84a10822 0x440a787bb001e 0x1e944c688ed08f2) (w 0x96c24d4009800a 0x9647785490b4e 0x18d42ac81790275 0x53c3dd898d0f7e))) (q (q (w 0x1f04007878d0022 0x1e9423c88ff0eea 0x13841d14029800a 0x1f74363871f0f22) (w 0x1e0c332866b0cda 0x2434243811f028a 0x162442781ad006e 0xa450d85b30f6a)) (q (w 0xdb41b18021004a 0x3ec0208775142e 0x1284208800b11fe 0x1f042f280090092) (w 0x3c3c680150c42 0x1eec4c688ed08f2 0x143d28011029e 0x1efc36683828043)))) (q (q (q (w 0x18f410184c709aa 0x843c982f302b2 0x5400586210f82 0x53c3dd800f0f1a) (w 0x263447684790022 0xada00ac0050f4a 0x1ed2010c28d01f6 0x2b7c32d854f0c8a)) (q (w 0x1da441d826d0d82 0xb24051807b15f2 0x53c3dd88ed08f2 0x124208800f0f1a) (w 0x843c982870012 0x143d28011002a 0x1c4033800c8013 0xa1c0e78a0e802b))) (q (q (w 0xff44b282408043 0xdc31487830aae 0x1e4c2aa82ab03f6 0x131421d80c90042) (w 0x18d42a785d70a32 0xc0429f840f0f6a 0xf941f783f70f7e 0xdbc4d383750792)) (q (w 0x23b44c68479067e 0x1e94008814f0f76 0x96007878d000a 0xfbc1fb82ed0c69) (w 0x3418e837907f2 0x1e9423c898d004a 0xb22012c009000a 0xa623d8441021e))))) (q (q (q (q (w 0xbe1e483890f69 0xe0c17687c10a16 0xa441b83930f06 0xdd419f8339001a) (w 0x1e343b4826d06f2 0xe0c01780168063 0x142c3e0863507c6 0x1e4c143809e802f)) (q (w 0x1e0c4e785df056e 0x135c31085a90266 0x1ed400b860b098a 0x53c3dd850b086e) (w 0x1e343b4826d0022 0x3419f8377062a 0x3c0128031063a 0x11e4004898d11da))) (q (q (w 0x101a019c0050f4a 0x842aa811f00b2 0x14640fa843b0192 0x273c2a487ad0bba) (w 0x153c1db83b912ba 0x182c4d185a90802 0x9b4008814f0f76 0xddc18a83010f1a)) (q (w 0xc418e800d067e 0x244c688ed001e 0xcc00287a508f2 0x943b487b5035e) (w 0x40408682c8806b 0xbc20787830876 0x1f0431a83e30706 0x1e343b4826d006a)))) (q (q (q (w 0x3419f8377062a 0x3c0128031063a 0x11e4004898d11da 0xbe01980050f4a) (w 0x156428c83610481 0x1efc29f85e50a9e 0x29bc50d83e10f82 0xcfc1bb83c9005e)) (q (w 0xc4180831d001a 0x263423c88ed004a 0x1e94008814f0f76 0x24007878d000a) (w 0x142c16783ea804b 0x177414a402f88f2 0x11e447685850052 0xf400f800c8053))) (q (q (w 0xee42ee8549087a 0x5c4d18401054e 0xbc3da80290726 0x11e44c6836706da) (w 0x1da413680050f4a 0x1e340048025002a 0xb4c00d4017801e 0x47c0d4801b856e)) (q (w 0x1d42f087750592 0xcfc01f800d087a 0x444f283710f5a 0x143d2847911da) (w 0x543b4800f0f1a 0x7e00b8009004a 0x1e3400884370035 0x177c476800f0592))))))))) (q (q (q (q (q (q (q (w 0x543b481a91032 0xec23287ad023e 0xc74006806b0eea 0x2400287a5003e) (w 0x155c1ee401b804a 0x29bc314854f0f6a 0x1b1c16687c10b52 0x1e0c334866b0e7e)) (q (w 0x324155810d027a 0x1eb408f801b051e 0xb242eb84650352 0x1ac40c803b0eea) (w 0x5c00f831d001a 0x12400a876904da 0x3c3c68009004a 0x2634476814f0f76))) (q (q (w 0x2600287a50022 0x1efc00e82831061 0x1ed4004879f00be 0xeac2468828801f) (w 0x12dc3c8817f0a06 0x16442fa85a905be 0x1c7c26c848b001e 0x19b433c864d0d8e)) (q (w 0x51c33286690cd6 0x15543c181ad00be 0x143d28293021a 0x3243da80090f3e) (w 0x17d43a380e4802b 0x98c01086c10b92 0x143d28551039e 0x69c14380090f3e)))) (q (q (q (w 0x16841c687be802f 0x17d429a85830aae 0x5c3dd851d0182 0x28c0808783034e) (w 0x543c9837b0eea 0x1e7c00287a50022 0x5606487b50012 0x9943d680830449)) (q (w 0xbfc0248115023e 0x19ac36081470282 0xb6409186af1076 0x6b43ff87930022) (w 0x143d2879d0eea 0x45c3218446802f 0x13c364866d0282 0x1404369871f00aa))) (q (q (w 0xf5c3d681ab09ba 0x5c3e085a90002 0x17d43c98775035a 0x543c687ff0f3a) (w 0x1e940648435085e 0xc04004879f000a 0x206411240018f6a 0x213c191800d03fe)) (q (w 0x3ac13d86350b4e 0x1774208840f0f26 0x10ec3ff85f50806 0x448f87ad0022) (w 0x143d2879d0eea 0x9fc1ab82a0802b 0x7d4043401b84ca 0x7611582230092))))) (q (q (q (q (w 0x1f0431a82d90036 0x17c4149828701d6 0x1dd408f87b5035a 0x860118294803f) (w 0x89c11582471249 0xae4145828d0042 0x7c3c988f9056a 0x243cf80110be6)) (q (w 0x9600287a50f3a 0x9743df87df0271 0x17a4132801b0542 0x6b42f889ef05b2) (w 0x8e40254029823e 0xa6400982ff019a 0x19ac35f83870246 0x1ae43ed86b71076))) (q (q (w 0x27bc2f480850d6a 0x6b4143811f05b2 0xf442c540138be2 0x19b411c871f1052) (w 0x1240a282a10122 0x4c15f81f5044a 0x17a416c89ef0052 0x1e4c07582870f82)) (q (w 0x21400a802510b6 0x1e743ba81ad023e 0x1eb42f880110f1a 0x143d28001123e) (w 0x56004879f0f6a 0xa843ed8207057d 0x17a416c86630122 0x6b408f87c1028a)))) (q (q (q (w 0x17c43ba80eb00be 0x1952012c793050e 0x1efc4148385109e 0x1eea017c26f04ce) (w 0x2be40fa832d0e0e 0x1f5c41d82bf089e 0xbfc35f86c10fb6 0x17c404289ef005e)) (q (w 0xb6414380090f3e 0x122c56684da805f 0xa6400c808f122a 0x1b1c41d880b11ce) (w 0x243cf80050d82 0x6616c85e9050e 0x1da40db802102b9 0x45409080190cb6))) (q (q (w 0x1e9423e8135005e 0x243cf836b000a 0x3200cc2d9050e 0xbe0ae805700c6) (w 0xe0c039809913d5 0x52c0458323004e 0x1e0c3b4802f01ee 0x640cf81a7035e)) (q (w 0x100c3c987c10fe6 0x10ec20784110bba 0x1eb400a802508fa 0x243cf87b5123e) (w 0x6600287a50002 0x9c414080930ed1 0x4cc2ab858d078a 0xc8449e81e50042)))))) (q (q (q (q (q (w 0x16a406089010a6a 0x182c52180ed0bea 0x1774208840f0032 0x44012847d0876) (w 0x448f87ad0602 0x1e7c3da80050f4a 0x6600a82050012 0x11f41628a6b0875)) (q (w 0x2afc1c286e6804f 0x273c4f782d3109e 0x177420785a9056e 0x17c421d85f50bc2) (w 0x51433586c702d6 0x6b4004879f00be 0x440138775023e 0x143d2891f0f5a))) (q (q (w 0xb4c49b402f8b22 0x1b9c4898abf02be 0x213c0f283850f76 0x19a432687db0602) (w 0x198c063866b0d8e 0x161c08f805f028a 0xa2c30389f28063 0xdfc19483b5046a)) (q (w 0xefc2c480070062 0x17c0b58205139e 0x47c0d680090f3e 0x1eb400880270eea) (w 0x1e94017842b123e 0x2c043734007800a 0x1eec1698551157e 0x1c2ef851d056e)))) (q (q (q (w 0x1b1c334864d02d6 0x514336871f0cd6 0x6b4004879f00be 0x440138775023e) (w 0x143d2891f0f5a 0x1c26f808c800f 0x19a43eb864d001e 0x6b408f81450cc6)) (q (w 0x64013877500be 0x247c3d685f1002a 0x443d287b50002 0xc04004879f000a) (w 0xf9c51185108003 0xa841968769033e 0x47c169874b0576 0x103c3ba82b700be))) (q (q (w 0x1eb42f084030bba 0x4448f843b004e 0x9bc004879f0aa6 0x286c3df87ff0f1a) (w 0x1e00287a508ea 0x1c1c07682cd0f81 0x19343638359065a 0x1a54334866b03ea)) (q (w 0x154c00287a5061a 0x1e7c02f87bf04de 0x560d0878d0012 0x1e0c00a83250f59) (w 0x1c064810d0aaa 0x286c18082930ffe 0x143d2800108ea 0x18f404d87c0800f))))) (q (q (q (q (w 0xb427281e50f76 0x11d450d87bf0356 0x10bc00387930002 0x34a00ac0050f4a) (w 0x6610287bb01da 0x9e164824b0005 0x14742fd85f5150a 0x81400a87ad0032)) (q (w 0x286c3df84f50012 0x143d2800108ea 0x58200ac0070f26 0x25c320868503e6) (w 0x13c34481f90816 0x50c15f830700aa 0xc943d685f1023e 0x1f6c3eb866b0eba))) (q (q (w 0xa6c35386af0ca2 0x1dd43e085e905b2 0x543c6879d150a 0x1e7c00287a50192) (w 0x1e4c14380010012 0x13b42c74015800e 0xf9c0dd85110dee 0x9cc0d482a0805f)) (q (w 0x1954017876900b6 0x1e740108775023e 0xa1c3df80090f3e 0x1774201891f0f5a) (w 0xb6421d840f0822 0x2a143e080070f26 0x423a8a1b002a 0x17d2010c0050f4a)))) (q (q (q (w 0x1e3400c85fb004e 0x2a143d685dd0042 0x1e4c00a891f0876 0x11d450d87bf000e) (w 0x143d2800109ea 0x4ac50840018012 0x13d431a84c510d6 0x421b842d0862)) (q (w 0x21aa003c0050f4a 0x3ba00ac4c1005a 0x15340038775035a 0x1efc3da83d70f76) (w 0x10b421b80150f3e 0x1e9400080090862 0x13c40c94007800a 0x18d4262886b0682))) (q (q (w 0x10c42168437002a 0x5600287a50002 0xb642ac88710305 0x3ac14385ed0f82) (w 0x12843ce87ff0f26 0x143d280010862 0x1f4c3ee87648043 0x1aa2013c5590bca)) (q (w 0xc63e0863505be 0x1334286800302c9 0xc343ba863509ea 0x3b43e080270cca) (w 0x543d680210f1a 0x1eec4cb854d0046 0x128418080090f3e 0x421b842d0862))))))) (q (q (q (q (q (q (w 0x563df80050f4a 0xc43ba81a90c55 0xa4405582c50ed2 0x1e343fc800b1032) (w 0x1efc25080050f4a 0x2ac015400b8f82 0x1e7410e87750062 0x1c1c1e289f30016)) (q (w 0x26ac3f7858f0102 0x15fc11782310492 0x14d42ab861d1466 0x5428e80c10bf6) (w 0x10c4004879f0022 0xe6400287a5085a 0x3a00ac7bf0002 0x1b743ba82cd0d52))) (q (q (w 0x1e4c01382c50d82 0x143d2826f0c7a 0x1efc00084a10602 0x10c400a85f4801f) (w 0x5600287a50002 0x17244eb88e10f75 0x1d740c186110aae 0xa6c35686510e52)) (q (w 0x8614382d90bd2 0x154457f84df1051 0x1e7c02f87bb006e 0x147401c85348047) (w 0x140c1e583d10046 0x18fc326873f0e3e 0xd6c0a386690cda 0xb143ba805f035a)))) (q (q (q (w 0x5c3c680210f26 0x17d42fd87b50b52 0x4400a85911436 0x128418080090f3e) (w 0x1e94000842d0862 0x168429a4015800a 0x14008851d0182 0x27bc1e88828802f)) (q (w 0x17c408f816b1266 0x17c0d6803705ba 0x15443c982c50eea 0x172430840218f76) (w 0x1944394875d11c2 0xa1c16c8af90d5a 0x863dd85e50042 0x17942bd8a5b0c21))) (q (q (w 0x29f4026402385b2 0x194440582ff0ab6 0x8c3ae875b0d92 0xb643c18837074e) (w 0x1e4c0d680d9050e 0x1e343ce87ff0eea 0x16a400b87bb0042 0x286c2fa85fb0f6a)) (q (w 0xc04004879f0b22 0x1e9400084310942 0x1dd200bc015000a 0x13343ce878301b2) (w 0x182c31e86350f1a 0x217c3ba40218f7e 0x1ed43c180d9013e 0x843e08a8509ae))))) (q (q (q (q (w 0x143d28001050e 0x8600b87bf002a 0x3c3d680ed0f81 0x1e4c3ff878d000e) (w 0x1e9400084310042 0x1efc3dd854d000a 0x17ec004879f002e 0x143d280010862)) (q (w 0x18d406c86a8800f 0x1e743ff87750f26 0x2041e289f30016 0x9244d587ef0b1e) (w 0x28cc2bf822f0462 0x17ec29a85570c3a 0x44003851d0182 0x143d2842d0862))) (q (q (w 0x5c00a80010732 0x1e9400084310bea 0x119c21c4001800a 0x2c044144007881a) (w 0x193438f82dd13de 0x3b4334866d0f82 0x8142a8805f0c96 0x6b404285f10f76)) (q (w 0x162a005c79f023e 0x1c7c0ad802309ee 0x199433681d30fba 0x89402481450122) (w 0xb6401482bf03ea 0xa1c2f687c10026 0x216c007c79301d6 0x451b87bb0f1a)))) (q (q (q (w 0x6b404285f10022 0x1e7c17c8775023e 0x1eb452f87b50012 0x4e00287a511d6) (w 0x27bc2598aff1051 0x3b433487c10c7e 0x154402f864b0016 0x47c0428013040a)) (q (w 0x1ed43ba85f1035a 0x23ac52f82f90f5a 0x1eec004879f0f4a 0x140088001146e) (w 0x49c3de800c8027 0x5620680f5020a 0x1e94233840d0f89 0x194416d4017800a))) (q (q (w 0x134c27f87c10e3e 0x1e0c14383830346 0x2e407c87931422 0x1ed400b800d1332) (w 0x69426e84910a0a 0x4c0088a370012 0x1dd400384a1081a 0x119c0008043002a)) (q (w 0x85200bc0050f4a 0x1f0427f82e31016 0xe0c3da84d30346 0x1e8426e84910a0a) (w 0x1284233840d1422 0x1eec2f6834a8043 0x8408a8011146e 0x43c3c9810b0f06)))))) (q (q (q (q (w 0x119c00a8775002e 0x400380430192 0x5600287a50026 0xb426084cb0705) (w 0x119c00380150f6a 0x400287a5081a 0x228c00c878c800f 0x19b418787750aaa)) (q (w 0x3243c181830eba 0x10f411b84a10062 0x1c3d680090872 0x1e9450d87bf0ab2) (w 0x1eec009862f0f82 0x140088001146e 0x41c00c8792802b 0x228c05880030f1a))) (q (q (w 0x440008a370012 0x18bc27a80070f5a 0x1e9450d87bf0026 0xe00a85e1000a) (w 0x68416f805f0309 0x14a406c8794802f 0x1e343ff8793050e 0x1efc16f81a1002e)) (q (w 0x18bc3e085e51436 0x440008a370f76 0x47c004879f000a 0xc3ba80070f5a) (w 0xbc2a240178026 0x1e343b4806503fe 0x6416c8309001a 0x110422980c90216)))) (q (q (q (w 0x1dd400b8783099a 0x1774208840f0006 0x18bc3df87c1002a 0x243cf87a51436) (w 0x140088001146e 0xe00387ad0026 0x1eec10287ff001d 0x140088001146e)) (q (w 0x6b404281350be2 0x1ed4004879f023e 0x3e00387ad0006 0x2c3e082930195) (w 0x3c3c680ed004a 0x440008a370f4a 0x1eb400187b5000a 0x4d4004879f000e))) (q (q (w 0xe2c1d080a8801f 0x161c42785a5077e 0x11042ee840f139e 0x1da40db8635087a) (w 0x154412c86c10cb6 0xb143c982d90f1a 0x1eb407687c10fe6 0xc3da87a51146)) (w 0x28dc3dd8013000e 0x243cf80010022 0x560078775000a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,197),(1,1843416),(2,85),(3,215),(4,201),(5,564565040593162413588603019289),(7,1769497),(8,1351764),(9,256),(10,1769620),(13,596740600138399532516481638422),(14,3732399173048902754089564060721174),(15,5213133920892902589761361864630325),(18,6641512467010951913513),(66,3579060206902842753046),(118,9335079439123485098071),(253,77682819043730490698145949),(300,8458299659199629899992081759641641),(308,106397278551254631734427677),(318,132503634845865),(371,85770296369245),(391,1261055726365909012),(621,1585335794821480477),(698,30528955852337957577236509),(821,3514649),(822,3547417),(916,3481957),(931,37783433305389451108974621),(934,7859141737249454235781),(935,12987016787981905764377),(1017,14295695513),(1105,14496899225),(1114,636377652609971868687901425812),(1116,959382182505381981),(1307,15369535652),(1333,950360688592978068),(1445,7220842387212345020977469918158884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1475731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1d1c27084df1695 0x4043c184db0aea 0x1ab438a8729002a 0x73c16c829904b2) (w 0x1fcc1628793050e 0x3b42a887c10bca 0x3c3ba88a30f1a 0x1e7c3d280030f6a)) (q (w 0x451b87bb0012 0x1c3d680050022 0x2c08682e68007 0x1dd43c6879f004a) (w 0x11d43da80ed0f82 0x1e94004800308fa 0x451b80070f5a 0x22e2007c0050022))) (q (q (w 0x3c012800b14d6 0x28dc004879f0f1a 0x1c3d680110002 0x11d43da80130be6) (w 0x1e94001847d0eea 0x9f400e400b800a 0x88a007c2850516 0x3ec006801b03fe)) (q (w 0xac415a874d05a6 0x129c134400d801e 0x19b4363871f0e9e 0x1e0c064830f0cd6) (w 0x1efc31a81fb116a 0x7c0428793001a 0x28dc004879f035a 0x17cc2f880110002)))) (q (w 0x47c23a87b50026 0x1e94001847d0eea 0x2c00387ad000a 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h31 h32 h44 h64 h115 h116 h122 h124 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3980 u15 15) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s1475731 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u115 Z981 115),Z2061,(R u57 Z3111 57)⟩,⟨Z188,(R Z1230 u96 96),(R u124 Z2268 124),Z3491⟩,⟨Z498,Z1712,(R (R Z2460 u44 44) u64 64),Z3716⟩,⟨Z695,(R u101 Z1895 101),(R Z2804 u117 117),Z3959⟩⟩,⟨⟨(R u65 Z64 65),Z1029,(R Z2139 u44 44),Z3200⟩,⟨Z374,Z1315,Z2329,Z3545⟩,⟨(R u27 Z528 27),Z1755,Z2553,Z3774⟩,⟨(R u32 Z789 32),(R u101 Z1940 101),Z2887,Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1083 21),(R Z2169 u122 122),Z3323⟩,⟨(R u65 Z447 65),Z1434,Z2356,Z3615⟩,⟨(R (R Z588 u28 28) u44 44),(R u115 Z1808 115),(R u115 Z2639 115),Z3830⟩,⟨Z818,(R u101 Z1997 101),(R u57 Z2919 57),(R (R Z4167 u63 63) u127 127)⟩⟩,⟨⟨Z162,(R u85 Z1171 85),(R Z2221 u123 123),Z3417⟩,⟨Z475,Z1518,Z2387,Z3656⟩,⟨Z615,Z1846,Z2768,Z3896⟩,⟨Z924,Z2042,(R u121 Z2944 121),Z924⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1001,(R u57 Z2076 57),(R (R Z3155 u117 117) u127 127)⟩,⟨(R Z272 u5 5),(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3505⟩,⟨Z502,Z1728,Z2471,Z3724⟩,⟨Z719,(R u37 Z1907 37),(R u115 Z2839 115),Z4026⟩⟩,⟨⟨(R u65 Z69 65),(R Z1040 u116 116),(R Z2143 u44 44),(R Z3209 u122 122)⟩,⟨Z401,Z1325,Z2335,Z3564⟩,⟨(R u79 Z543 79),(R Z1761 u97 97),Z2565,Z3780⟩,⟨(R u32 Z794 32),(R u37 Z1959 37),Z2899,Z4129⟩⟩,⟨⟨Z141,(R u85 Z1106 85),(R Z2191 u44 44),Z3331⟩,⟨Z459,(R (R Z1441 u91 91) u96 96),Z2365,Z3619⟩,⟨Z594,Z1821,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3854⟩,⟨Z894,Z2011,(R u57 Z2923 57),Z894⟩⟩,⟨⟨Z175,(R u32 Z1196 32),Z2254,Z3436⟩,⟨Z479,Z1536,Z2413,Z3663⟩,⟨(R (R (R Z642 u5 5) u15 15) u29 29),Z1853,(R Z2778 u53 53),(R (R Z3917 u63 63) u127 127)⟩,⟨Z929,Z2047,(R u57 Z2953 57),Z929⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1014 u28 28),(R u121 Z2100 121),(R Z3181 u64 64)⟩,⟨(R Z296 u69 69),(R (R Z1282 u81 81) u91 91),(R u101 Z2304 101),Z3512⟩,⟨Z506,(R Z1734 u33 33),Z2483,Z3757⟩,⟨Z723,(R u101 Z1932 101),Z2859,Z4048⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1062 85),Z2154,Z3304⟩,⟨Z405,(R Z1336 u122 122),Z2342,Z3570⟩,⟨(R u79 Z556 79),Z1774,Z2586,Z3816⟩,⟨(R u79 Z804 79),(R u37 Z1970 37),(R Z2907 u116 116),Z4137⟩⟩,⟨⟨Z151,(R u85 Z1111 85),(R Z2195 u44 44),Z3339⟩,⟨Z465,(R u85 Z1493 85),Z2371,Z3639⟩,⟨Z605,Z1830,Z2663,Z3873⟩,⟨Z899,Z2022,(R u57 Z2927 57),Z899⟩⟩,⟨⟨Z180,Z1201,(R u124 Z2259 124),Z3443⟩,⟨Z486,Z1546,(R u79 Z2426 79),Z3670⟩,⟨(R u79 Z648 79),(R Z1865 u116 116),Z2793,Z3931⟩,⟨(R Z933 u81 81),Z2051,(R u57 (R u27 Z3015 27) 57),(R Z933 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1018,(R Z2112 u97 97),Z3186⟩,⟨(R u79 Z335 79),(R Z1310 u28 28),(R u101 Z2317 101),Z3519⟩,⟨Z516,Z1751,Z2488,Z3761⟩,⟨(R (R u79 Z774 79) u95 95),(R u101 Z1936 101),Z2882,Z4106⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1077 21),(R Z2164 u122 122),Z3318⟩,⟨(R u65 Z434 65),(R Z1340 u122 122),Z2346,Z3578⟩,⟨Z567,(R u115 Z1797 115),(R Z2592 u122 122),Z3825⟩,⟨(R u79 Z810 79),(R u101 Z1987 101),(R u57 Z2914 57),Z4146⟩⟩,⟨⟨Z158,(R u85 Z1158 85),Z2207,Z3395⟩,⟨Z471,(R u32 Z1513 32),Z2375,Z3651⟩,⟨Z611,(R Z1842 u44 44),Z2764,Z3877⟩,⟨(R Z908 u17 17),Z2029,(R u121 Z2940 121),(R Z908 u17 17)⟩⟩,⟨⟨Z184,Z1215,(R u124 Z2263 124),Z3452⟩,⟨Z492,(R Z1552 u96 96),Z2439,Z3710⟩,⟨Z671,(R Z1870 u116 116),Z2798,Z3949⟩,⟨(R (R (R Z959 u17 17) u23 23) u51 51),Z2056,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R (R Z959 u17 17) u23 23) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z983 u81 81) u91 91),Z2064,(R u121 Z3137 121)⟩,⟨Z191,(R Z1232 u96 96),(R u124 Z2269 124),Z3495⟩,⟨Z499,Z1723,(R (R Z2461 u44 44) u64 64),Z3718⟩,⟨Z696,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,(R (R Z3960 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1037 u116 116),(R Z2140 u44 44),(R Z3205 u122 122)⟩,⟨Z379,Z1316,Z2330,Z3546⟩,⟨(R u27 Z532 27),Z1756,Z2560,Z3775⟩,⟨Z790,(R u101 Z1941 101),Z2889,Z4122⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1085 21),Z2170,Z3325⟩,⟨(R u65 Z449 65),(R u124 Z1435 124),Z2359,Z3616⟩,⟨(R (R Z589 u28 28) u44 44),(R u115 Z1811 115),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3831⟩,⟨Z821,(R u101 Z1998 101),(R u57 Z2920 57),Z821⟩⟩,⟨⟨Z172,(R Z1180 u95 95),Z2250,Z3432⟩,⟨Z476,Z1519,(R (R Z2406 u15 15) u63 63),Z3658⟩,⟨Z616,Z1848,Z2769,Z3906⟩,⟨Z925,Z2043,(R (R (R u121 Z2945 121) u122 122) u123 123),Z925⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1010 u28 28),(R u57 Z2080 57),Z3158⟩,⟨Z284,(R u121 Z1268 121),(R u37 Z2287 37),Z3508⟩,⟨Z503,Z1729,Z2475,Z3746⟩,⟨Z720,(R u37 Z1908 37),Z2842,Z4032⟩⟩,⟨⟨(R u65 Z70 65),(R Z1041 u116 116),Z2145,(R Z3210 u122 122)⟩,⟨Z402,Z1326,Z2339,Z3566⟩,⟨(R u79 Z545 79),(R Z1763 u97 97),Z2566,Z3782⟩,⟨Z795,(R u37 Z1960 37),Z2900,Z4131⟩⟩,⟨⟨Z146,(R u85 Z1107 85),(R Z2192 u44 44),Z3333⟩,⟨Z460,(R u85 Z1481 85),Z2366,Z3620⟩,⟨Z599,Z1822,(R (R u115 Z2646 115) u123 123),Z3861⟩,⟨Z896,Z2016,(R u57 Z2924 57),Z896⟩⟩,⟨⟨Z176,(R u32 Z1197 32),(R u124 Z2255 124),Z3437⟩,⟨Z480,Z1543,(R u79 Z2415 79),Z3665⟩,⟨(R (R (R Z644 u5 5) u15 15) u29 29),Z1855,Z2790,Z3918⟩,⟨(R Z930 u81 81),Z2048,(R u57 Z2954 57),(R Z930 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1015 u28 28),(R u121 Z2102 121),(R Z3182 u64 64)⟩,⟨(R Z298 u69 69),Z1288,(R u101 Z2310 101),Z3514⟩,⟨Z507,(R Z1735 u33 33),Z2484,Z3758⟩,⟨(R u79 Z763 79),(R u101 Z1933 101),Z2872,(R (R Z4049 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1066 85),Z2156,(R u124 Z3307 124)⟩,⟨Z406,(R Z1337 u122 122),Z2343,Z3572⟩,⟨(R Z562 u91 91),(R (R Z1788 u33 33) u51 51),(R (R Z2588 u116 116) u122 122),Z3817⟩,⟨(R u79 Z805 79),(R u37 Z1972 37),(R Z2908 u116 116),Z4139⟩⟩,⟨⟨Z155,(R u85 Z1112 85),Z2198,Z3341⟩,⟨Z466,Z1500,Z2372,Z3644⟩,⟨Z606,Z1837,Z2666,Z3874⟩,⟨Z901,Z2023,(R u57 Z2928 57),Z901⟩⟩,⟨⟨Z181,(R u32 Z1202 32),Z2260,Z3445⟩,⟨Z488,(R Z1548 u96 96),(R Z2429 u127 127),Z3689⟩,⟨Z651,(R Z1867 u116 116),Z2794,Z3932⟩,⟨(R Z934 u81 81),Z2052,(R u124 Z3097 124),(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1020,Z2117,Z3187⟩,⟨(R u79 Z344 79),(R Z1311 u28 28),(R u101 Z2320 101),Z3521⟩,⟨(R u27 Z520 27),Z1752,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3762⟩,⟨(R (R u79 Z775 79) u95 95),(R u101 Z1937 101),(R Z2883 u64 64),Z4110⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1078 21),(R Z2166 u122 122),Z3319⟩,⟨(R u65 Z437 65),(R u31 (R u27 Z1352 27) 31),Z2348,Z3579⟩,⟨Z576,(R u115 Z1799 115),(R (R Z2593 u116 116) u122 122),Z3827⟩,⟨(R u79 Z812 79),(R u101 Z1988 101),(R u57 Z2915 57),(R (R Z4147 u63 63) u127 127)⟩⟩,⟨⟨Z159,(R u85 Z1159 85),(R Z2217 u123 123),Z3401⟩,⟨Z472,(R u32 Z1514 32),Z2379,Z3652⟩,⟨Z612,(R Z1843 u44 44),Z2765,Z3878⟩,⟨Z920,Z2030,(R u121 Z2941 121),Z920⟩⟩,⟨⟨Z185,Z1220,Z2264,Z3456⟩,⟨Z495,(R u32 (R u31 Z1608 31) 32),Z2444,Z3712⟩,⟨Z684,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2799,Z3952⟩,⟨Z968,Z2057,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z989,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨Z267,Z1235,Z2271,Z3500⟩,⟨Z500,Z1726,Z2464,Z3721⟩,⟨Z712,Z1905,(R (R (R (R Z2832 u23 23) u51 51) u53 53) u63 63),Z4022⟩⟩,⟨⟨(R u65 Z67 65),(R Z1038 u116 116),(R Z2141 u44 44),(R Z3206 u122 122)⟩,⟨Z389,Z1317,Z2332,Z3551⟩,⟨(R u79 Z539 79),Z1758,Z2562,Z3776⟩,⟨(R u32 Z791 32),Z1957,Z2893,(R (R Z4123 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1103 85),Z2187,Z3327⟩,⟨(R u65 Z450 65),(R u124 Z1436 124),Z2361,Z3617⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1813 u97 97),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3832⟩,⟨(R Z829 u96 96),(R u101 Z2000 101),(R u57 Z2921 57),(R Z829 u96 96)⟩⟩,⟨⟨Z173,Z1182,Z2251,Z3433⟩,⟨Z477,Z1532,Z2409,Z3660⟩,⟨Z617,Z1849,Z2770,Z3914⟩,⟨Z926,Z2044,(R u57 Z2951 57),Z926⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1011 u28 28),(R u121 Z2093 121),(R Z3179 u64 64)⟩,⟨Z287,(R u121 Z1271 121),(R u37 Z2291 37),Z3509⟩,⟨Z504,Z1730,Z2477,Z3752⟩,⟨Z721,(R u37 Z1910 37),(R u115 Z2851 115),(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),Z2148,(R u124 Z3301 124)⟩,⟨Z403,Z1328,Z2340,Z3568⟩,⟨Z547,Z1765,Z2567,Z3783⟩,⟨(R u32 Z796 32),(R u37 Z1961 37),Z2905,(R (R Z4132 u63 63) u127 127)⟩⟩,⟨⟨Z149,(R u85 Z1108 85),(R Z2193 u44 44),Z3335⟩,⟨Z462,(R u85 Z1482 85),Z2368,Z3632⟩,⟨Z600,Z1825,Z2659,Z3866⟩,⟨Z897,Z2017,(R u57 Z2925 57),Z897⟩⟩,⟨⟨Z177,(R u32 Z1199 32),Z2256,Z3439⟩,⟨Z481,Z1544,(R u79 Z2417 79),Z3666⟩,⟨(R u79 Z645 79),Z1857,Z2791,Z3923⟩,⟨(R Z931 u81 81),Z2049,(R u57 Z2955 57),(R Z931 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1016,(R u121 Z2106 121),Z3183⟩,⟨(R u79 Z331 79),Z1305,(R u101 Z2313 101),Z3515⟩,⟨Z512,Z1749,Z2485,Z3759⟩,⟨(R (R u79 Z771 79) u95 95),(R u101 Z1934 101),(R Z2880 u64 64),Z4104⟩⟩,⟨⟨(R u1 Z100 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2158,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u1 Z408 1),(R Z1338 u122 122),Z2344,Z3574⟩,⟨Z565,(R (R Z1791 u33 33) u51 51),(R (R Z2589 u116 116) u122 122),Z3820⟩,⟨(R u79 Z807 79),(R u101 Z1985 101),(R Z2910 u116 116),(R (R Z4140 u63 63) u127 127)⟩⟩,⟨⟨Z156,Z1128,Z2201,Z3351⟩,⟨Z469,(R u32 Z1511 32),Z2373,Z3645⟩,⟨Z608,(R Z1839 u44 44),(R (R Z2671 u51 51) u60 60),Z3875⟩,⟨Z903,Z2025,(R u57 Z2929 57),Z903⟩⟩,⟨⟨Z182,(R Z1205 u23 23),(R u124 Z2261 124),Z3447⟩,⟨Z489,(R Z1549 u96 96),Z2435,Z3707⟩,⟨(R u79 Z656 79),(R Z1868 u116 116),Z2796,(R (R Z3939 u63 63) u127 127)⟩,⟨Z936,Z2053,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z936⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1023,Z2135,Z3198⟩,⟨(R Z349 u69 69),(R Z1312 u28 28),(R u101 Z2322 101),Z3524⟩,⟨Z521,Z1753,(R u121 (R u115 Z2516 115) 121),Z3763⟩,⟨(R (R u79 Z776 79) u95 95),(R u101 Z1938 101),(R Z2884 u64 64),Z4112⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1080 21),(R Z2167 u122 122),Z3321⟩,⟨(R u65 Z440 65),(R u31 (R u27 Z1358 27) 31),Z2349,Z3613⟩,⟨(R Z586 u28 28),Z1800,(R u115 Z2632 115),Z3828⟩,⟨Z814,(R u101 Z1995 101),(R u57 Z2917 57),Z4163⟩⟩,⟨⟨Z160,(R u85 Z1167 85),(R Z2219 u123 123),Z3403⟩,⟨Z473,(R u32 Z1515 32),Z2382,Z3653⟩,⟨Z613,(R Z1844 u44 44),Z2766,Z3879⟩,⟨Z922,Z2031,(R u121 Z2942 121),Z922⟩⟩,⟨⟨Z186,Z1221,(R u124 Z2265 124),Z3488⟩,⟨Z496,(R u32 (R u31 Z1609 31) 32),(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨Z691,(R u101 Z1889 101),(R Z2802 u117 117),Z3953⟩,⟨(R u115 Z969 115),Z2058,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u115 Z969 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z990,(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨(R Z270 u5 5),(R u57 (R u27 Z1239 27) 57),Z2276,Z3501⟩,⟨Z501,Z1727,Z2469,Z3722⟩,⟨Z718,(R u37 Z1906 37),(R u115 Z2838 115),Z4024⟩⟩,⟨⟨(R u65 Z68 65),(R Z1039 u116 116),Z2142,(R Z3207 u122 122)⟩,⟨Z400,Z1319,Z2333,Z3563⟩,⟨Z542,(R Z1760 u97 97),Z2563,Z3778⟩,⟨(R u32 Z793 32),Z1958,Z2894,Z4125⟩⟩,⟨⟨Z139,(R u85 Z1104 85),Z2188,Z3328⟩,⟨Z455,(R u124 Z1440 124),Z2362,Z3618⟩,⟨(R (R Z591 u28 28) u44 44),Z1818,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3833⟩,⟨Z883,Z2009,(R u57 Z2922 57),Z883⟩⟩,⟨⟨Z174,(R u32 Z1193 32),(R u124 Z2252 124),Z3434⟩,⟨Z478,Z1533,(R u79 Z2412 79),Z3661⟩,⟨Z618,Z1851,Z2771,Z3916⟩,⟨Z927,Z2046,(R u57 Z2952 57),Z927⟩⟩⟩,⟨⟨⟨Z35,(R Z1013 u28 28),(R u121 Z2096 121),(R Z3180 u64 64)⟩,⟨Z288,(R u121 Z1280 121),(R u37 Z2296 37),Z3510⟩,⟨Z505,Z1732,Z2478,Z3756⟩,⟨Z722,(R u37 Z1911 37),(R (R Z2856 u117 117) u127 127),Z4041⟩⟩,⟨⟨Z88,(R u85 Z1060 85),Z2152,(R u124 Z3302 124)⟩,⟨Z404,Z1331,Z2341,Z3569⟩,⟨(R u79 Z551 79),Z1770,Z2577,Z3795⟩,⟨(R u32 Z797 32),(R u37 Z1969 37),(R Z2906 u116 116),Z4133⟩⟩,⟨⟨Z150,(R u85 Z1109 85),(R Z2194 u44 44),Z3337⟩,⟨Z463,(R u85 Z1490 85),Z2370,Z3635⟩,⟨Z601,Z1828,Z2660,Z3868⟩,⟨Z898,Z2019,(R u57 Z2926 57),Z898⟩⟩,⟨⟨Z178,(R u32 Z1200 32),(R u124 Z2257 124),Z3441⟩,⟨Z484,Z1545,(R u79 Z2421 79),Z3668⟩,⟨(R u79 Z647 79),Z1859,Z2792,Z3928⟩,⟨(R Z932 u81 81),Z2050,(R u57 Z2956 57),(R Z932 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1017,(R u121 Z2109 121),(R Z3184 u64 64)⟩,⟨(R u79 Z334 79),(R Z1309 u28 28),(R u101 Z2316 101),Z3517⟩,⟨(R u27 Z515 27),Z1750,Z2487,Z3760⟩,⟨(R (R u79 Z773 79) u95 95),(R u101 Z1935 101),(R Z2881 u64 64),Z4105⟩⟩,⟨⟨(R u1 Z102 1),Z1076,Z2161,Z3317⟩,⟨Z429,(R Z1339 u122 122),Z2345,Z3575⟩,⟨Z566,Z1796,(R (R Z2591 u116 116) u122 122),Z3823⟩,⟨(R u79 Z808 79),(R u101 Z1986 101),(R Z2911 u116 116),Z4144⟩⟩,⟨⟨Z157,(R u85 Z1156 85),Z2205,Z3378⟩,⟨Z470,(R u32 Z1512 32),Z2374,Z3649⟩,⟨Z610,(R Z1840 u44 44),Z2753,Z3876⟩,⟨(R Z906 u17 17),Z2028,(R u121 Z2939 121),(R Z906 u17 17)⟩⟩,⟨⟨Z183,Z1214,Z2262,Z3449⟩,⟨Z491,(R Z1550 u96 96),Z2437,Z3708⟩,⟨(R u79 Z657 79),(R Z1869 u116 116),Z2797,Z3944⟩,⟨(R u27 Z944 27),Z2055,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u27 Z944 27)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1026,(R Z2138 u44 44),Z3199⟩,⟨Z353,Z1313,Z2325,Z3525⟩,⟨(R u27 Z522 27),Z1754,Z2541,Z3764⟩,⟨Z777,(R u101 Z1939 101),(R Z2885 u64 64),(R (R Z4113 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1081 21),(R Z2168 u122 122),Z3322⟩,⟨(R u65 Z443 65),(R (R u27 Z1365 27) u28 28),Z2354,Z3614⟩,⟨(R Z587 u44 44),(R u115 Z1801 115),(R u115 Z2636 115),Z3829⟩,⟨Z816,(R u101 Z1996 101),(R u57 Z2918 57),(R (R Z4164 u63 63) u127 127)⟩⟩,⟨⟨Z161,(R u85 Z1168 85),(R Z2220 u123 123),Z3412⟩,⟨Z474,(R u32 Z1516 32),Z2383,Z3654⟩,⟨Z614,Z1845,Z2767,Z3881⟩,⟨Z923,Z2034,(R u121 Z2943 121),Z923⟩⟩,⟨⟨Z187,Z1227,(R u124 Z2266 124),Z3489⟩,⟨Z497,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2458 u44 44) u64 64),Z3715⟩,⟨Z694,(R u101 Z1891 101),(R Z2803 u117 117),Z3957⟩,⟨(R u115 Z972 115),Z2060,Z3105,(R u115 Z972 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
