import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138553766936676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 105015642841255) (lf 128108608413863) (lf 3162443)) (node (lf 3422740499) (lf 1630403) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 125905692598437) (lf 14027432077) (lf 1859763) (lf 688163)) (node (lf 11611185293) (lf 8120868937) (lf 17249067249) (lf 13422362691))) (node (node (node (lf 4630814725) (lf 136355548954736) (lf 4630814725) (lf 4630814725)) (lf 94905178124558541550665754) (lf 57731273269289) (lf 3473761)) (node (lf 47832447049751) (lf 1026932878649893058) (lf 62129856897103) (lf 16107044880)) (node (lf 88858040197222780681601030) (lf 13893165199) (lf 17181909224) (lf 16912769148)) (node (lf 16040452263) (lf 68725987057693) (lf 3383707) (lf 16644595832))) (node (node (lf 13355786375) (lf 16980091053) (lf 136904835915977) (lf 3178861)) (node (lf 50029859676187) (lf 8486466157489704943750) (lf 9372026984762366017742) (lf 15435874332)) (node (lf 26940786663461) (lf 132505178579145) (lf 1711436586065559612) (lf 136350717116456)) (node (lf 16174686377) (lf 140202699579599) (lf 3408169) (lf 14362001492))) (node (node (lf 900812293645844612) (lf 140200551866551) (lf 893035) (lf 3449251)) (node (lf 1351843) (lf 1679555) (lf 9445818463007429755056) (lf 15301640222)) (node (lf 1532077) (lf 122609976631447) (lf 14093884496544365527102) (lf 138550545711156)) (node (lf 11363464594523139899412) (lf 13134568226422339960868) (lf 3424567) (lf 136353804124246)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 104465887019158) (lf 1044962122311188646) (lf 3342667)) (node (lf 1220629) (lf 55530505183301) (lf 139104396091597) (lf 245776)) (node (lf 99517413499013) (lf 14832738445) (lf 16712114405) (lf 786467)) (node (lf 8707709976289488437388) (lf 14967087323) (lf 3162371) (lf 14362001475))) (node (node (node (lf 11074117765) (lf 139654620758136) (lf 11074117765) (lf 11074117765)) (lf 33539064504349) (lf 66527500738601) (lf 3375461)) (node (lf 12282159239) (lf 56630151028807) (lf 69826438291535) (lf 245788)) (node (lf 127005875314855) (lf 62128917192783) (lf 8389615675) (lf 100066832859176)) (node (lf 1450033) (lf 16913244364) (lf 3277079) (lf 17047249022))) (node (node (lf 13355901063) (lf 34638576148511) (lf 132506789388489) (lf 3342703)) (node (lf 33537051025429) (lf 128106595147973) (lf 1974385) (lf 16643981340)) (node (lf 89464347826477860678582308) (lf 5839167571) (lf 139104664527037) (lf 12080144436)) (node (lf 3959857203) (lf 6510321745) (lf 3195179) (lf 876628))) (node (node (lf 42333143965709) (lf 1564849) (lf 1941739) (lf 3187075)) (node (lf 1351717) (lf 1794255) (lf 811091) (lf 16912449566)) (node (lf 1925295) (lf 122060220809366) (lf 140204578824415) (lf 109963377180726)) (node (lf 846776247694688404) (lf 8707908163813707907236) (lf 3326265) (lf 15435874400)))) (node (node (node (node (lf 1335443) (lf 16107044971) (lf 1335443) (lf 1335443)) (lf 31339772813353) (lf 62129454243941) (lf 3424597)) (node (lf 46732801187861) (lf 55531042086981) (lf 139104127590573) (lf 12080021520)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 16443547829) (lf 15435874339)) (node (lf 7449485359) (lf 1810525) (lf 3260675) (lf 15301640259))) (node (node (lf 7231862348606289805445) (lf 68723570810925) (lf 62129453998121) (lf 3506533)) (node (lf 118209782145159) (lf 127008023060679) (lf 140203907735783) (lf 12080021532)) (node (lf 127005338427527) (lf 53331750395921) (lf 17114833147) (lf 11274977320)) (node (lf 62125695672337) (lf 53332690001951) (lf 3359007) (lf 125357748158536))) (node (node (lf 40134925950983) (lf 69823216672815) (lf 128108474212521) (lf 3457393)) (node (lf 34636696870935) (lf 128107132035269) (lf 13577312605488242360368) (lf 1335326)) (node (lf 89464347826477860678565896) (lf 14698602707) (lf 9445872513899808129212) (lf 117659824472116)) (node (lf 12550840499) (lf 15504023779) (lf 3375413) (lf 16912449620))) (node (node (lf 17043571204103) (lf 2105521) (lf 1941613) (lf 3416479)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 2056437) (lf 12080021539)) (node (lf 3288703013) (lf 6510272597) (lf 1153061709118423230) (lf 125356540198966)) (node (lf 1098981675319459988) (lf 1892455) (lf 3547567) (lf 16643981408)))) (node (node (node (node (lf 1409359877) (lf 16912449643) (lf 1409359877) (lf 1409359877)) (lf 1405189058262908968) (lf 62129454243913) (lf 3408215)) (node (lf 98966046916740) (lf 125907840344261) (lf 9298240007368015970476) (lf 14362001424)) (node (lf 30239321546759) (lf 14966989007) (lf 140754200461544) (lf 16107462768)) (node (lf 11879702695) (lf 68725987057749) (lf 3416479) (lf 1925187))) (node (node (lf 4764917767) (lf 16980091067) (lf 128108608659657) (lf 3424615)) (node (lf 10067542152) (lf 118211393151111) (lf 140203907735727) (lf 688156)) (node (lf 8486285992611741450374) (lf 62127843385361) (lf 17114816699) (lf 126455112319016)) (node (lf 16174686383) (lf 69825364451359) (lf 3227941) (lf 131954818023496))) (node (node (lf 11342520453) (lf 17114325179) (lf 136904835670185) (lf 3252619)) (node (lf 303139) (lf 1044949476249747592) (lf 132507191877809) (lf 13422362654)) (node (lf 1044931881915957384) (lf 12544200348022960848916) (lf 1720444884832075870) (lf 12080472116)) (node (lf 1482805) (lf 13134568226422340206660) (lf 3506485) (lf 126458199326806))) (node (node (lf 13825851535) (lf 581699) (lf 68727060930637) (lf 3539325)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 2056419) (lf 1335363)) (node (lf 7315365933) (lf 8120967255) (lf 141304359002353) (lf 131953610063926)) (node (lf 11437260579666835947542) (lf 13208337187768711561254) (lf 3211591) (lf 15301697636))))) (node (node (node (node (node (lf 1106053) (lf 139653278580836) (lf 1106053) (lf 1106053)) (lf 100617327796375) (lf 131407143297191) (lf 3195211)) (node (lf 82814444134824463330082835) (lf 1728707) (lf 139104396091621) (lf 3473791)) (node (lf 99517145063557) (lf 14832738501) (lf 1728691) (lf 1335380)) (node (lf 15906218149) (lf 8120967241) (lf 17249050873) (lf 13423370312))) (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 12685107379) (lf 66528037642341) (lf 3490145)) (node (lf 10256777031044682629126) (lf 918844288368394372) (lf 62129856897071) (lf 16643981328)) (node (lf 100617059377319) (lf 16040845519) (lf 2056315) (lf 17046683683)) (node (lf 16040583343) (lf 68725718556701) (lf 3326221) (lf 16912449603))) (node (node (lf 10134610055) (lf 139100905971885) (lf 136904835915945) (lf 3342701)) (node (lf 12483518610) (lf 1646665) (lf 8855513644349823500462) (lf 876572)) (node (lf 31339370061863) (lf 114912791199944) (lf 14020088513050138345532) (lf 138549740404776)) (node (lf 1080961229026328744) (lf 122610177982670) (lf 3457321) (lf 786516))) (node (node (lf 1155085) (lf 140200551833775) (lf 909419) (lf 3473785)) (node (lf 1368227) (lf 1794253) (lf 1007715) (lf 15435874334)) (node (lf 1925293) (lf 118211661586583) (lf 141304358887647) (lf 139650057355316)) (node (lf 11363464596172608667668) (lf 128108474179749) (lf 3473719) (lf 138552827412566)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 100617260679318) (lf 1071984270166769830) (lf 3359055)) (node (lf 29139004465171) (lf 55531042054213) (lf 139104396091565) (lf 286736)) (node (lf 125906229502117) (lf 15906480269) (lf 16712114357) (lf 1335392)) (node (lf 1433647) (lf 14967070931) (lf 3187075) (lf 14362894422))) (node (node (node (lf 11074183301) (lf 139654889193596) (lf 11074183301) (lf 11074183301)) (lf 68723570860085) (lf 57731139051561) (lf 3391845)) (node (lf 14429642887) (lf 98530627489893313900199942) (lf 69826438291503) (lf 286748)) (node (lf 127004935774343) (lf 53331750412305) (lf 8523833435) (lf 11274838056)) (node (lf 62125695688745) (lf 1826911) (lf 3440925) (lf 13422461000))) (node (node (lf 13356032135) (lf 69823216705591) (lf 132506789388457) (lf 3375473)) (node (lf 10478164998020038606868) (lf 110514274869385) (lf 62129856946225) (lf 16912449564)) (node (lf 89464347790445215167578120) (lf 6107603027) (lf 9445872513900345131228) (lf 13087703092)) (node (lf 3557187603) (lf 1585320401457348688) (lf 3244331) (lf 1925204))) (node (node (lf 9887797121270329483268) (lf 2105535) (lf 1958123) (lf 3219847)) (node (lf 29140078370853) (lf 1925327) (lf 811059) (lf 17046683678)) (node (lf 1532067) (lf 118211594469526) (lf 140203773386943) (lf 12214501430)) (node (lf 1098981675319574692) (lf 9003056068993060733092) (lf 3359035) (lf 876640)))) (node (node (node (node (lf 1597587) (lf 16108052592) (lf 1597587) (lf 1597587)) (lf 66524279136309) (lf 66527500755045) (lf 3473749)) (node (lf 46732801122309) (lf 55531042021381) (lf 139104127393965) (lf 1597456)) (node (lf 8412526040113556504708) (lf 7449731143) (lf 2039929) (lf 15436374118)) (node (lf 4228243495) (lf 68725987057755) (lf 3293443) (lf 15302418532))) (node (node (lf 4764803079) (lf 68723570810909) (lf 66527500509225) (lf 3539301)) (node (lf 1237141) (lf 118210990497927) (lf 132507192058063) (lf 12214255644)) (node (lf 127005875298439) (lf 62127843418129) (lf 16980599003) (lf 117659019165736)) (node (lf 62125695639569) (lf 69825498701903) (lf 3490079) (lf 126457259802696))) (node (node (lf 11342520455) (lf 69823216672799) (lf 136905372803273) (lf 3482023)) (node (lf 10551960982613777399830) (lf 1044949476249747652) (lf 13577312604388730732592) (lf 11274616862)) (node (lf 792726454291169416) (lf 14430134419) (lf 9335178535360133824700) (lf 12080382004)) (node (lf 12148170899) (lf 8634112179769926238370) (lf 3391797) (lf 17046683732))) (node (node (lf 25840603766799) (lf 140750240579760) (lf 68727060930661) (lf 3441021)) (node (lf 55528088969221) (lf 1679437) (lf 2007267) (lf 12080930868)) (node (lf 4094042157) (lf 5839167561) (lf 1153061708313116862) (lf 126456051843126)) (node (lf 1499191) (lf 13208364209916567371846) (lf 3178821) (lf 16912449632)))) (node (node (node (node (lf 4630585349) (lf 16913358972) (lf 4630585349) (lf 4630585349)) (lf 1531963) (lf 62129454243881) (lf 3318163)) (node (lf 1237015) (lf 112713432342661) (lf 9298226494919463764140) (lf 786448)) (node (lf 56628540153895) (lf 16040730831) (lf 140754200461544) (lf 16643981347)) (node (lf 12819243183) (lf 53332555767837) (lf 3449251) (lf 16107044931))) (node (node (lf 4765048839) (lf 139100906021045) (lf 136905372803303) (lf 3457383)) (node (lf 1269787) (lf 127008023044231) (lf 140203773452495) (lf 14362001436)) (node (lf 8486322021408760414342) (lf 62128917192721) (lf 2072701) (lf 11275165736)) (node (lf 11879686313) (lf 69825364418591) (lf 3309861) (lf 136352864600136))) (node (node (lf 13490004101) (lf 12819292335) (lf 9150666052579048063144) (lf 3375481)) (node (lf 319523) (lf 1044949476249731208) (lf 9445818464107210014896) (lf 688158)) (node (lf 1044931881915941000) (lf 1761367) (lf 1720444884832075838) (lf 15772057652)) (node (lf 11363464596172608782372) (lf 13134568226422340206628) (lf 3522869) (lf 14362173526))) (node (node (lf 10035389090457605734408) (lf 680003) (lf 68727060930605) (lf 3359103)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 2056403) (lf 1597603)) (node (lf 11879686309) (lf 8120885321) (lf 17249067261) (lf 136351656640566)) (node (lf 11437233557518980268054) (lf 13208364209916567142438) (lf 3227975) (lf 15772450916))))) (node (node (node (node (node (lf 1204357) (lf 15435915366) (lf 1204357) (lf 1204357)) (lf 105015642742935) (lf 1071984270166999238) (lf 3244363)) (node (lf 12013707411) (lf 1859779) (lf 132507057823949) (lf 3506559)) (node (lf 125906229469349) (lf 15906480325) (lf 1126034062429536434) (lf 14362001443)) (node (lf 15906349229) (lf 1794139) (lf 17249050865) (lf 688195))) (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 9224227824150620029082) (lf 62129454227529) (lf 3514795)) (node (lf 12282159251) (lf 1026932878448541828) (lf 69826572574799) (lf 16912449552)) (node (lf 127005338443943) (lf 16040714383) (lf 8523849851) (lf 17046986878)) (node (lf 16040452239) (lf 14832845004) (lf 3522833) (lf 16913031292))) (node (node (lf 13355835527) (lf 1135011022429913260) (lf 128108608430249) (lf 3211631)) (node (lf 14631002258) (lf 40136939708425) (lf 9372026984762365821102) (lf 1925148)) (node (lf 31338833174537) (lf 131955422773452) (lf 1711436585126035516) (lf 139649252048936)) (node (lf 1466419) (lf 139652943790286) (lf 3522857) (lf 15301640276))) (node (node (lf 15944059559941) (lf 1144019321196298414) (lf 876643) (lf 3506553)) (node (lf 1466531) (lf 1925325) (lf 1007699) (lf 16107044894)) (node (lf 1433763) (lf 122609976533143) (lf 141304358887615) (lf 12214362166)) (node (lf 103915996995749) (lf 9003074085041039229124) (lf 3506487) (lf 139652339056726)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 104465886920854) (lf 1071983720075411622) (lf 3178833)) (node (lf 46732801122323) (lf 46734143692805) (lf 132507057627309) (lf 1335312)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 16980549861) (lf 15301640227)) (node (lf 3288719399) (lf 14967070875) (lf 3227907) (lf 786499))) (node (node (lf 13221666949) (lf 68723570860061) (lf 66528037642313) (lf 3424613)) (node (lf 14429905047) (lf 118211393167559) (lf 110620845065368920025317422) (lf 1335324)) (node (lf 100617059360903) (lf 62127843434513) (lf 8523833403) (lf 13087604776)) (node (lf 62125695688721) (lf 69825498701915) (lf 3490077) (lf 117661166649416))) (node (node (lf 7305658333200028598407) (lf 69823216705567) (lf 136904835899593) (lf 3408241)) (node (lf 10478164998020038606860) (lf 128107132035271) (lf 13577312605488510992464) (lf 17046683676)) (node (lf 89464347826474012186542088) (lf 5704933395) (lf 9445872513900345131196) (lf 109963242962996)) (node (lf 3959873587) (lf 1859683) (lf 3309867) (lf 16107044948))) (node (node (lf 112711552835717) (lf 1548465) (lf 1925347) (lf 3375485)) (node (lf 55528357437477) (lf 1794243) (lf 679987) (lf 11274616867)) (node (lf 1053944579064430754) (lf 122060220711062) (lf 1153061709118554334) (lf 117659958689846)) (node (lf 1098981675319574676) (lf 9003074083391570215076) (lf 3391803) (lf 1925216)))) (node (node (node (node (lf 873787397950718084) (lf 16643981419) (lf 873787397950718084) (lf 873787397950718084)) (lf 66524279136297) (lf 57731273498665) (lf 3490133)) (node (lf 12147925139) (lf 97926090784102505085681668) (lf 9298240007368016167084) (lf 13422362640)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 206716307046456) (lf 1925283)) (node (lf 7449468967) (lf 53332555816989) (lf 3326211) (lf 15435874371))) (node (node (lf 1543626759) (lf 68723570745373) (lf 132506789404901) (lf 3359079)) (node (lf 1237129) (lf 127007083520135) (lf 132507192058031) (lf 548892)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 16980598971) (lf 11275075624)) (node (lf 11879702697) (lf 53332689936415) (lf 3522847) (lf 13422649416))) (node (node (lf 13490004103) (lf 69823216607263) (lf 136905372803241) (lf 3359091)) (node (lf 10551960982613777399822) (lf 936859236700815496) (lf 132507192107185) (lf 12080021534)) (node (lf 1044931881915957412) (lf 5704933445) (lf 9445872510601273245884) (lf 125356405981236)) (node (lf 12550856883) (lf 1876069) (lf 3424565) (lf 14362083414))) (node (node (lf 43432789811215) (lf 1597507) (lf 62129722662989) (lf 3473789)) (node (lf 55528894341157) (lf 5436448781) (lf 2007251) (lf 12214255651)) (node (lf 7315267629) (lf 8120885333) (lf 1148555359906676926) (lf 12214689846)) (node (lf 31339772698647) (lf 13208364209916567371814) (lf 3227973) (lf 17046683744)))) (node (node (node (node (lf 2483200005) (lf 17046683755) (lf 2483200005) (lf 2483200005)) (lf 4228358203) (lf 66527500755017) (lf 3375457)) (node (lf 30238650327059) (lf 125907571875973) (lf 1957999) (lf 15435874320)) (node (lf 56628540203047) (lf 14966972615) (lf 17181909236) (lf 16644333688)) (node (lf 16040468655) (lf 68725987057741) (lf 3514795) (lf 16107724912))) (node (node (lf 10134560903) (lf 12685058221) (lf 132506789404873) (lf 3506535)) (node (lf 17044376608787) (lf 7896134315035445444742) (lf 140203773452463) (lf 786460)) (node (lf 8486322024707295297670) (lf 101553901283135817486237712) (lf 1711436586065690716) (lf 15771959336)) (node (lf 132503030833321) (lf 69825364353055) (lf 3227943) (lf 138551887888456))) (node (node (lf 110512261111941) (lf 17114325175) (lf 8855486620552901755048) (lf 3408249)) (node (lf 417827) (lf 12175328519692063703106) (lf 9445818464107209818288) (lf 14362001438)) (node (lf 10994736881380318609442) (lf 12617996332616565440534) (lf 1720444884831944766) (lf 131953475846196)) (node (lf 11363464596172608782356) (lf 13134550210374361710628) (lf 3359031) (lf 15772336214))) (node (node (lf 1204243) (lf 811075) (lf 68726792429645) (lf 3383707)) (node (lf 99517413531813) (lf 14832771277) (lf 2056371) (lf 13422362659)) (node (lf 15906250925) (lf 6510256201) (lf 141304358969585) (lf 138550679928886)) (node (lf 11437260579666835849238) (lf 131407277777095) (lf 3293511) (lf 131956697071716))))) (node (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 104465887019174) (lf 1071984270166999206) (lf 3293515)) (node (lf 7748434236364146507923) (lf 1613893) (lf 132507057823917) (lf 3539327)) (node (lf 125905424130181) (lf 15906611405) (lf 16980582645) (lf 14362632278)) (node (lf 15906218125) (lf 6376104027) (lf 17249018097) (lf 1597524))) (node (node (node (lf 13221568645) (lf 138555109113976) (lf 13221568645) (lf 13221568645)) (lf 1548349) (lf 62129454227497) (lf 3539297)) (node (lf 14429642899) (lf 1630279) (lf 69826572574767) (lf 17046683664)) (node (lf 100616656707719) (lf 1712209) (lf 8389615707) (lf 98967321215016)) (node (lf 8781505959783715618958) (lf 16913244378) (lf 3358995) (lf 17046683715))) (node (node (lf 11208417415) (lf 1564735) (lf 136905372803301) (lf 3285391)) (node (lf 14631256219) (lf 4899512329) (lf 9372022478413690945710) (lf 16107044892)) (node (lf 31339370061861) (lf 1728595) (lf 139105067180221) (lf 100067638165556)) (node (lf 3691421747) (lf 53332690051153) (lf 3162411) (lf 15435874388))) (node (node (lf 24740957921293) (lf 1564861) (lf 1007723) (lf 3539321)) (node (lf 1859747) (lf 1695939) (lf 1007667) (lf 16643981342)) (node (lf 1532079) (lf 122060220809414) (lf 141304358756543) (lf 13087719478)) (node (lf 134702859460773) (lf 9003074085041039229092) (lf 3522871) (lf 15301640288)))) (node (node (node (node (lf 1597575) (lf 139653412798566) (lf 1597575) (lf 1597575)) (lf 855784546461073558) (lf 1908841) (lf 3391829)) (node (lf 29139004465157) (lf 55530236715013) (lf 139104127590605) (lf 11274616848)) (node (lf 6641602578041397330052) (lf 1695823) (lf 16980549813) (lf 15302156388)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 3252619) (lf 1597536))) (node (node (lf 13221798021) (lf 33538661785629) (lf 66528037642281) (lf 3457381)) (node (lf 118209782145171) (lf 127007486189767) (lf 110621361578709332567638062) (lf 11274616860)) (node (lf 127005875364007) (lf 62128917192781) (lf 8255135803) (lf 109962437656616)) (node (lf 62125695672361) (lf 69825498701911) (lf 3522845) (lf 13422559304))) (node (node (lf 1122313) (lf 34638307647519) (lf 136904835899561) (lf 3441009)) (node (lf 10478164998020038557708) (lf 128106595147913) (lf 13577312605488510992432) (lf 286750)) (node (lf 89464347826477860678582280) (lf 6107586579) (lf 9445872513900345000124) (lf 12080283700)) (node (lf 12282405043) (lf 6913040483) (lf 3326251) (lf 16643981396))) (node (node (lf 13691617421) (lf 2105533) (lf 2056427) (lf 3391869)) (node (lf 29139809902597) (lf 1925339) (lf 1666398938913718322) (lf 11275624488)) (node (lf 1417261) (lf 999917328870719638) (lf 1153061709118554302) (lf 12214599734)) (node (lf 1098977826827436180) (lf 9003074085041038983332) (lf 3350935) (lf 16107044960)))) (node (node (node (node (lf 1089541) (lf 16644923512) (lf 1089541) (lf 1089541)) (lf 66524279119913) (lf 66528037642343) (lf 3359063)) (node (lf 12147925125) (lf 97926681079912863791333380) (lf 8855504637150434525356) (lf 688144)) (node (lf 30239724216359) (lf 14027448519) (lf 141303956283625) (lf 16107044899)) (node (lf 7449600047) (lf 68725718605909) (lf 3350935) (lf 15436636262))) (node (node (lf 2617434119) (lf 12685107381) (lf 136904835916005) (lf 3408231)) (node (lf 1220745) (lf 127008023109831) (lf 140203907735759) (lf 13422362652)) (node (lf 8486322024707362447522) (lf 53331750363153) (lf 17114816731) (lf 125355600674856)) (node (lf 132503030849705) (lf 69825498701855) (lf 3178789) (lf 15772221512))) (node (node (lf 110512261111943) (lf 12819325111) (lf 132506789159081) (lf 3539315)) (node (lf 10551960982613777367054) (lf 1044945627757707400) (lf 132507192074417) (lf 1597470)) (node (lf 1044928033423917192) (lf 5704818709) (lf 2089087) (lf 126455917625396)) (node (lf 12282388627) (lf 55531981545509) (lf 3473717) (lf 125358687682646))) (node (node (lf 13825597574) (lf 565315) (lf 62129722662957) (lf 3506557)) (node (lf 55528894275589) (lf 7315497029) (lf 2007219) (lf 12215148598)) (node (lf 4094009381) (lf 6510272585) (lf 141304359002361) (lf 15772074038)) (node (lf 11437260579666835947558) (lf 108202919607636519910162470) (lf 3293509) (lf 126459138850916)))) (node (node (node (node (lf 4630683653) (lf 17047576702) (lf 4630683653) (lf 4630683653)) (lf 8254906427) (lf 66527500754985) (lf 3408225)) (node (lf 30238650327047) (lf 125907840311429) (lf 69826572574823) (lf 1925136)) (node (lf 56628540137479) (lf 16040714439) (lf 16712106216) (lf 16912449571)) (node (lf 12819226791) (lf 53332555702301) (lf 3547567) (lf 16643981379))) (node (node (lf 11208302727) (lf 16980091061) (lf 132506789404841) (lf 3539303)) (node (lf 32437673631771) (lf 8486430125394151096454) (lf 140203773255855) (lf 15301640220)) (node (lf 1384489) (lf 132505178595529) (lf 1711436586065690684) (lf 131952670539816)) (node (lf 16174686381) (lf 140202699612375) (lf 3375401) (lf 139651399532616))) (node (node (lf 13490266249) (lf 17114325167) (lf 1925227) (lf 3424633)) (node (lf 811043) (lf 1695949) (lf 9445818464106941382832) (lf 786462)) (node (lf 1433773) (lf 122609976631495) (lf 1720444884026638398) (lf 136351522422836)) (node (lf 11363446580124630417428) (lf 13134568224772871192612) (lf 3408183) (lf 131955757547606))) (node (node (lf 1543675923) (lf 1614019) (lf 68726792429613) (lf 3408255)) (node (lf 95119098552453) (lf 15906513101) (lf 1859795) (lf 13423108168)) (node (lf 12684992677) (lf 8120967253) (lf 17249067257) (lf 139650191573046)) (node (lf 11437260579116744491030) (lf 131407277777063) (lf 3342663) (lf 136354743648356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20b61c1837f0f55 0x20be3e083790f85 0x20bc1bf83750fa9 0x7a427b81f09063) (w 0x7c60e7820883d3 0x94c419c5250ab9 0x96412f816c906b 0x20e6272855c906f)) (q (w 0x1934315c6710c55 0x155427885509077 0x15561e083668aa3 0x20f61fc84eb03f5) (w 0x20d241fc67d0bb9 0x19c43374841876e 0xfba422c61f1087 0x7da1f4c3e909e6))) (q (q (w 0x3ec0ae8251022e 0x162c2c785b70b96 0x94600085890b1a 0x15b21f7c49f0ab5) (w 0x139c0fc45b789f6 0x71c0fc48478aba 0x212e33e867a9093 0x15042ae884d8cda)) (q (w 0x2146421864c909f 0x209a429c4cd0a7a 0x1fca42ac50b0a1e 0xf3c1f948578b06) (w 0x19ec33e865a90b3 0x14c42bd854e90b7 0x175433085aa90bb 0x15fc2c1882a8b57)))) (q (q (q (w 0x2186335860290bf 0x218e11f850f10b9 0x219633d867d0c39 0x19562d0865509dd) (w 0x1342433c6610ba9 0xacc0264869882e 0x209c2bd882890d7 0x20fc2e8486d90be)) (q (w 0x1164290486f83ee 0x1ca43bd876910e3 0x183e338860e90e7 0x11441f248758c3e) (w 0x21e610981de90ef 0x16ae06785ab03c1 0x102243dc1290811 0x1894311487d8562))) (q (q (w 0x21fe158836a8c47 0x1532308c6610c21 0xacc1b648818a62 0x221620987e69107) (w 0x1482443c67d0cd9 0x6ec0b6488988a6 0x1f2c41b87d29117 0x17740fb488d8e06)) (q (w 0x21e60e38878911f 0x18d4448c67d0c95 0x142c28387609127 0x225e22c851e912b) (w 0x16b244cc4830aa1 0x186c303459d8b3a 0x16b60ae82dd0b9a 0x1d32303c51d0f75))))) (q (q (q (q (w 0x9ca44dc7bb0a16 0xacc00a489d8382 0x143c11f854e913f 0x5742cb85ce9143) (w 0x84c43788788b9f 0x228e41c835890df 0x147c452c4f506d5 0x1972454c2b3114f)) (q (w 0x21ba455c5d30ce2 0x20dc139486f838e 0x20d2456c23f01fa 0x82a432c3cb10ca) (w 0x73c0f648af89ee 0xb5c17d82d89163 0x22ce0bd816c85f7 0x5245ac6710ba5))) (q (q (w 0x153a3d0c71d0f42 0xe341e248b789ea 0x986130816c9173 0x13b60f084ed06b1) (w 0x227a30ac6250c29 0x7040ad489f8502 0x22f6281836a9177 0x22fe07080e302ad)) (q (w 0x18d2460c6610cbd 0x231631488c38cfa 0x82a463c52b0ab9 0x9ac10448c98a06) (w 0x17362e6815c9197 0x21a4448c8910cf5 0x156a466c49f0abe 0x4ac0ac48cf9122)))) (q (q (q (w 0x13dc2a548d1888a 0x6ec07e815a91a7 0x7e42cc85de91ab 0x21e410981c70ba6) (w 0x1b4436b801491af 0x23661d080ce8daf 0x38c072820b0ded 0x115c0e0815891b7)) (q (w 0x219e433867291bb 0x150246fc6610ce5 0xe842a0486790ce 0x8cc2c187e291c3) (w 0x2396200851e91c7 0x4a43b688410db9 0x78447186ba91cf 0xf6c1f084eb06ae))) (q (q (w 0x239c39980f1084e 0x166c33d85d50c5a 0x14f433686730b42 0x1f943ef852508e6) (w 0xe64290857f0b0e 0x1f8c3a887c10fae 0x2394283850b0a12 0x1f02471c4010562)) (q (w 0x1f42472c7ad06fa 0x1d3a473c7bd06fa 0x23ae3a688e986fa 0x23b63b4837d0ed5) (w 0x1efc477c525109d 0xda412385670756 0x1f32478c0ad0412 0xe643e2858708e6)))))) (q (q (q (q (q (w 0xf7a479c5410a7e 0x53423984eb058e 0x3c421587cd03b6 0xb1e3d587c50b0e) (w 0x76c47881c711d9 0xdf41cc87b101e2 0x17042ea862d058e 0x19bc33985990b36)) (q (w 0x142427b84f511e6 0x142c475850711ce 0x13ac1ab81de858f 0x175431683db07c2) (w 0x109c29e86730b36 0x3c42c387b908e6 0x1ae41be83990f62 0x142408a82c70466))) (q (q (w 0x142c475850711ce 0xd5e2bf87d2858f 0xd5c1be857f0f7d 0x23b405688ca8bab) (w 0x23ac29282c70422 0x13dc283850b11ce 0x238c472851f0baa 0xdf439842c78802)) (q (w 0x1b6247ac72f11e3 0x168433d88f79082 0x1ee4239853d0cda 0x1ec42ea85250b0e) (w 0x1b6a47cc37d0732 0x8ac2d648fb9082 0x12941ce83930462 0x133429e853f094e)))) (q (q (q (w 0x19ec2d0864b0cda 0xcd4239842511f6 0x175429285870f9a 0x1eac3e487850e02) (w 0x4a447688f90f8a 0x142447388eb11ea 0xb1c28f85070a16 0x1004290840111c6)) (q (w 0x175604480b8858f 0x8cc35c48e38136 0x168433d88fa91f3 0x23e429f48fb8cda) (w 0x14943e6847311f6 0x1d3c3b583570b0e 0xdc428487c50a16 0xd7604d835c91f7))) (q (q (w 0xf6c12384e90412 0x185c33d862d1066 0x19b433985a10b36 0xebc239842711e6) (w 0x161c1ab87cd0a4a 0x1cc407888f90f8a 0x1d3c3e288fb0252 0xa9c27b850b0a12)) (q (w 0x100416383710a42 0xb1c1b887d10a3e 0x100429085830802 0xb744308644858f) (w 0x14c42b644ad895a 0x1a0433085e08b37 0x185e2ae81f70bc3 0x172c322c6590b19))))) (q (q (q (q (w 0x60c24c467b8002 0x5b224cc3e507d6 0x1812430c23b0486 0x191616e80010c8a) (w 0x23ce2cc866f0a81 0x181247dc1c703b5 0x138c1ed48fd8cb2 0x24060e781ee91ff)) (q (w 0xf72481c1c703ed 0x165c2ca490581e2 0x165e07881488b2b 0x14f2483c1d502d9) (w 0x94c30b49098a4a 0x77a30bc525076e 0x10ac1ee490b81d2 0x14e40b6490d81e2))) (q (q (w 0x243e15887688a73 0x19ca488c50b0a35 0x163400049138c22 0x1684447458d8b1e) (w 0x67c0cc82728b1f 0x1ec423987b88b43 0x4bc4838208911f 0x73c0f5490781c6)) (q (w 0x17162cf85c4922b 0x5b248bc59f0bcd 0x11cc39f4919824a 0x176a48dc7370b0e) (w 0xa343d8459f8b3e 0x19ec0ae428d8526 0x19ee08589148bb7 0x7da2e5c5cb02b9)))) (q (q (q (w 0x138c1ec491d89d6 0x248621587fc923f 0x5b2302c60505b9 0x194c3284923846e) (w 0x7b2492c6210ca3 0x5fc0f649278056 0xcd419d86949253 0x24ae24883e68d2b)) (q (w 0x2496c4e70ab9 0x170a2c4c58b0b12 0x9742b7458b8ca6 0x14e623785388b87) (w 0x7ea497c5310add 0xedc36d4931838e 0x24d627b82089267 0x24de078842b0299))) (q (q (w 0x24e604d83ab06d1 0x24ee0ee84e70a81 0x16662cc85d30cde 0x174e33b85d91275) (w 0x1ae2337c67d0b7d 0x14f249ec3990742 0x71c30b493f88e6 0x11ec118853e9283)) (q (w 0x2516285851e9287 0x133a491c23d1245 0x6ac4a3c5591122 0x19f43144949894e) (w 0x13ac1ed45dd8bba 0x137c17f84da9297 0x233e46784ce929b 0x16b24a7c49f0ab1))))))) (q (q (q (q (q (q (w 0x13424a8c0bf0182 0x25562ac89539122 0x18b24abc6610d01 0x249c48a495991be) (w 0xd4c1b54915839e 0x206c4914927815e 0x221c31a495b847e 0x11cc1fa853f110f)) (q (w 0x4440f5495d879e 0x82a4afc16103a2 0x13124b0c0490096 0x110428f4963863e) (w 0x133c330864e92cb 0x67c09c49678c72 0x140c464820912d3 0x259e4b383f492d7))) (q (q (w 0x82c104896112d1 0x25724b4c0ad06d6 0x259a4aec525093e 0x25b61e7849f08e6) (w 0x7fa4b7c3bb1069 0x1a042f1856109ce 0x18e431d86610ca6 0x20ee41d84ce8ac3)) (q (w 0x24411983a309d9 0x25c627183f289db 0x17c427585e703fd 0x25bc2b0868707ea) (w 0x158612980a10776 0x179e1ac89130a85 0xf6a316c6610c59 0x11fc076854312b2)))) (q (q (q (w 0x1edc229881288ff 0x255e4ab86389227 0x18ea4aac52512a9 0x8d423f463b8ca6) (w 0x25be05688da88ff 0x19bc31a496992d2 0x1eac22987cc8c6b 0x2254108877c8cdf)) (q (w 0x1cc4a849738a0e 0x1c403985da92eb 0x34c06b80bf017a 0x1ce239853e80e3) (w 0x9742b783ff040d 0x184c2eb84ec87ff 0xdac200820a92ef 0x18be329862e92f3))) (q (q (w 0x10dc329c5090a3d 0x25f6097820692f7 0xb5232fc8df0cbd 0x97410348df850e) (w 0x8c01281e892ff 0x10cc20f87b28047 0x81402381349303 0x120c2a64205833e)) (q (w 0x1f3424f87c69307 0x66e0cd88b2930b 0x134a459c0410811 0x15ba428c53d10a2) (w 0x7aa4c3c40d09f2 0x7ba4c4c4f30a02 0x24c5c4f30a02 0x19c4a845958b2a))))) (q (q (q (q (w 0x21424c6c0cb019e 0x13c42e148518a4a 0x263e099820a8b87 0x1a9a4c8c50b0a39) (w 0x15824c9c8250366 0x2843724561893e 0x98c13049958ef2 0x265e1d1854084c3)) (q (w 0x2666288810d03dd 0x82a4cdc1a1040d 0x26760e781f1033e 0xb624cfc3cf07e9) (w 0x24a40f749a1856a 0x454123820c9253 0x26961e783f89347 0x15ba4d3c25d03e1))) (q (q (w 0x6cc41149a98a72 0x6cc3e649ab8d4a 0x11c10349ad8d2e 0x26c64ab855e935f) (w 0x25ba31cc6610c71 0x8e40b6466183e6 0x59c12242398482 0xf44202416782be)) (q (w 0x16d62f885b49367 0x26d63af82150e8d 0x26de10b82110ef5 0x12e429c49b5936a) (w 0x17d24dcc5730ae2 0x23f614b82dd11fa 0x26ee3de828b1001 0x60601481810221)))) (q (q (q (w 0x26f6278825f0ae1 0x602102c0e30409 0x38c09d418181c2 0x4de07181368277) (w 0x1302263c46b098d 0xa0416044c188d6 0x130e23584c28583 0xf4a15fc281057d)) (q (w 0xa0415e43d3850a 0xa8613f82a0857b 0xa8a152c27f0549 0x38c09a42a384fe) (w 0x4f6071813c826b 0x131209cc0e30271 0x11a424b44c588d6 0x12562348494892f))) (q (q (w 0x44224dc4690935 0x384087411181c2 0x44e0708112821f 0x66a480c50b1201) (w 0x11ac4b1419b81c2 0x1206230848092c7 0xa5a090c0db0241 0x9e4155429784ee)) (q (w 0x3e606c80f88557 0xa52257c463095d 0x36407d429584ee 0x234602b88d081f7) (w 0x257a495c50d1255 0x10444b6416b82d6 0x2576208895c92bf 0x25a2456c0e11159)))))) (q (q (q (q (q (w 0x364128496983e6 0x164e2c9800084a3 0x20a000c5910001 0x171c0ae40838b4e) (w 0x5762e4815c8b23 0x8822d3c5eb0441 0x180416e42218bda 0x172630182dc8b8f)) (q (w 0xc5216ec60905b9 0x195c27743158c16 0x16c633e85b089df 0x169a041c67d0105) (w 0x19f418a45a78cfa 0x8863388220862b 0x16ba2d9c6250b65 0x17c42d245af8be2))) (q (q (w 0x164633485908b4b 0x5722e3c6690b8d 0x19ac2e4415d8cd6 0x16e632c85b88b93) (w 0x17d22dec6590b79 0x19642fd45eb8cb2 0x632380008bdb 0x17f22f8c61b0bed)) (q (w 0x186c2c945f58c36 0x168e2f785a28b27 0x522f4c5ef0bd1 0xa0c00a42e785ce) (w 0x9fe13f80148507 0x5213ac2750029 0xa1400a42818502 0xb861708014850b)))) (q (q (q (w 0x52176c2ed0029 0x1e4c00a45ef8e5a 0x17ee3c180148bef 0x522fec7870029) (w 0x1ea400a46018f4a 0x18263ce80148c07 0x52305c78b0029 0x1e5c00a461b8ece)) (q (w 0x191e3c780148c4b 0x5232bc74b0029 0x4c17840158d26 0x196637d82f08027) (w 0xbc2004c00905e1 0x1c5432c400f801e 0xf4e07383d285e3 0xa1213ac6f904e9))) (q (q (w 0x142c48a428581ce 0x17be37785ee8cb3 0x17ea2fbc70f0bed 0x1c0c2fe45fb8dfe) (w 0x180639086008bfb 0x1822301c7250c05 0x1c1c30546098e32 0x186e37b861a8c17)) (q (w 0x191a312c7130c49 0x1bcc32b46478e16 0x5634680148caf 0xf82334c9070419) (w 0x10a43d8466b81e2 0x4c3d046718866 0x19f640b8009001e 0x167c316894b03b5))))) (q (q (q (q (w 0x11cc29f86790ce6 0x153a346c0f1084e 0x44a349c497030a 0x1114468815702f6) (w 0x22ac0ee46ef8256 0x1bde10981c70a2a 0x16b237dc2610411 0xf74230817505ee)) (q (w 0x12c426d470f87b6 0x108c3e64715887e 0x108c404472d8f8a 0x1a4c2a5474b8826) (w 0x72c05e80828d27 0x34c4ba80d68107 0x14e20e5c0d700ea 0x15bc2038487024a))) (q (q (w 0x112c1e884b10e2a 0x175c31783da8897 0x109c34681db09c6 0x1a34273847301e2) (w 0x1a3601581ea8a73 0xa520b5c16b03a2 0x138c29e47678be6 0x1e0e315884307b6)) (q (w 0x19161a6834b0c89 0x125e1838183092d 0x7b23c3c5310ae1 0xfd20b5c1d102d6) (w 0x1e2e1e7849f0236 0xb723c7c3ad118d 0x13323c9c329065e 0x13ec1b5479788ea)))) (q (q (q (w 0x1e9608d899e8f3b 0x1ea606d80d90291 0x22ae21784270ffd 0xc8c468c3bf0cf9) (w 0xfe2483c92f0f0e 0xedc2af49158236 0xc1c2a7494b84a6 0x14c4440890712db)) (q (w 0x25d61568554920f 0xfca4dfc57b0f0d 0x15724e0c3cf093e 0xf6c386424d849a) (w 0x211a4e1c0d901be 0x189c30e89171096 0x271e23983d8938b 0x9dc13e87910f46))) (q (q (w 0x1f1429280729393 0xe643c149cb8fa2 0x14a42a049cd88e6 0x156a116c22d139f) (w 0x22024e8c18f0322 0x275624589d38af6 0x11842e386410901 0xcf42e3860c93af)) (q (w 0x12060ba8480867b 0x7da2e3c46507b5 0x5cc2a2460d831e 0xe601c83f893b3) (w 0x276e0c8818d133d 0x2776287823f1161 0x7da01bc0370071 0x12c426f4039848e)))))))) (q (q (q (q (q (q (q (w 0x27861e783d893bf 0x278e287823f1101 0x118424085cf0c85 0x279625885728c87) (w 0x10f44f3c2b10809 0xf341ed49e98962 0x171e23085c693d7 0x9fa4f6c91f0a7d)) (q (w 0x740a649ef805e 0x4c00785f693e3 0x5d44ec49f38012 0x8fc390895a93b3) (w 0x27d6258840a92b7 0x27ba4fbc2470ab9 0x11941ec49ef81c2 0xf341ee49f988c2))) (q (q (w 0x90c245888093f7 0x4c14042438a1e 0x12d4097840693fb 0x24007860a93ff) (w 0x1012500c7dd0026 0xac4258836f09fe 0x13e42ba4a03887a 0x27d45018405040a)) (q (w 0xdaa501c2b10962 0x26e2502c2b30162 0x26a24dcc581106e 0x16040df81b9106e) (w 0x280e21e8a029353 0x10543d2831307f1 0x2532503c11b079e 0x12c44d4843d0962)))) (q (q (q (w 0xa9c1b64a098b02 0xcfc1a0867c9417 0x283e29a854c941b 0x284637483b71055) (w 0x18fa509c00f13dd 0xeb4302463f922e 0x163c2df43ad8766 0x10c621889208b1f)) (q (w 0x5b2490c47309a5 0x7aa50ac1bf0372 0x20da50bc0e501c2 0x13f40f742438486) (w 0x286e15d836a9433 0x27f615682b313f9 0x249626989250795 0xdb250ec5270a79))) (q (q (w 0xa9416b4a1f8562 0x68409a4a2185f6 0xd12511c409080a 0xf4a512c2d905f6) (w 0x9c16943d388da 0xa941694a2785b2 0xd8c46d896a9453 0x1a340f648db83e6)) (q (w 0x28ae0d184c28d1b 0x133a516c7870b36 0x19441ed899f0282 0xacc058836c945f) (w 0x28ce1a982829463 0xa0c01f82a505a9 0x28de19383ca946b 0x15ba51cc5250ab1))))) (q (q (q (q (w 0xc6c2624a3b8972 0xa2423e83d8947b 0x28fe01d82aa8513 0xd9a520c11f03f5) (w 0x10f42024a43877e 0xc7c15f4a458962 0xea417183a6948f 0xea63118664874f)) (q (w 0x114c524c5870a41 0x127c29288529497 0x127c2928946949b 0x11cc29288ce928f) (w 0x293e241854a919f 0x25e6056897912d1 0x179a528c65109a1 0x150a2f3c4e309d2))) (q (q (w 0x185433a835909ca 0x294e1ec86310c5e 0x18c452ac61506b1 0x179c2a183d909ca) (w 0x295e25889a88a87 0x22ca52cc041057d 0x121427048b3807e 0x3a42cf81e094b7)) (q (w 0x297e2bf851c94bb 0x1504530c8450795 0x1cfc29282330676 0x1d14357868f0e86) (w 0x298e52f85830b0e 0x2996105803f0171 0xda2533c5830a39 0x13544e94a69815a)))) (q (q (q (w 0x24bc25c823904e6 0x4b6096820c89ab 0x23ba479c8f30cfd 0x1cd2477c3a10466) (w 0x24ba535c73106fe 0x68409c4a6d8af6 0x82410383ff0152 0x170c27884f70a42)) (q (w 0x1cca537ca5f0afe 0x29ce0568a7186e2 0x147453ac4f70412 0xda41d58a6294ef) (w 0x82428183710e66 0xe6453b8a7514e6 0x29ce2838a6694c7 0x1d045318a758e86))) (q (q (w 0x298e398873514d6 0x23d4399844112d1 0x13d4290873106e2 0x9ac39a851d09ee) (w 0xdfc3a04a6394c6 0x298e398873514c6 0x29de05688c906d5 0x29c63988a710e69)) (q (w 0x15b418f83fd0985 0x13d42788367137a 0x26f619d84d287fb 0x1aa53cc45311e9) (w 0xcec19787930b46 0x1d141fe83ab0796 0x210407b80f50182 0x188c0f088d90196)))))) (q (q (q (q (q (w 0x19dc2cf85af1096 0x11cc2a286790cda 0x1cec3958a790e7e 0x142439b8399038e) (w 0x1b4c11987310122 0x1d0c290851d0d5e 0x2104369406b94e6 0x8cc2a0866d1096)) (q (w 0x1d1429287310732 0x29cc3a1806b0afe 0xff602a828280d7 0x1aba2d1c44d0ca5) (w 0x84c3a08a7100d6 0x1ae39a8a630e52 0xaa625082a907e5 0x2e2369c49f0abd))) (q (q (w 0xcec52647298136 0x1ce448d868f0f27 0x297c3a28441089a 0x161c39f840f0a16) (w 0xe6c47a851d128a 0x1d0453a850b0e62 0x1c9c39a86af14d6 0x25642a2406b80d6)) (q (w 0x298e13781e89237 0x24a40884a71805e 0x14b42ae492983de 0x1014163840694f3) (w 0x29f61e883e694f7 0x7c24cdc1a31335 0x130a4d7c1cf135e 0x90c26a4a7f8646)))) (q (q (q (w 0x135602381388487 0x2a0621b83d114f5 0x271a0bec17d04e5 0x224426649c7879e) (w 0x2a0e24f894f1123 0x213a542c57f0ae1 0x213e29283a30466 0xf6a543c9570ab5)) (q (w 0x7da544c3cf0822 0x196a545c0db01ba 0x110c15f4a8d907e 0x74c4f74a8f88b2) (w 0x1e12548c1e903da 0x12745404a9386e2 0x1e141b887889503 0x2a5e1bf8784952b))) (q (q (w 0x2a6e3cf8a998f1a 0x12ec54ec2af0809 0x2a86258856c953f 0x1452551c09103b9) (w 0x2a9e3158aa58cba 0x2452554c05f0171 0x28a2555c27d04f2 0x9042a64a29944e)) (q (w 0x2ab6248850d0a62 0x2412557c4410f29 0x18ca558c27d04ee 0xc741b54ab38b3e) (w 0xadc2aa4ab586d2 0x10862108aaa956f 0x2aaa55cc50b03d9 0x272639589c9118a))))) (q (q (q (q (w 0x1261b3804906d1 0x114c22c89c90f35 0x2aae0b081109393 0x179215cc2b906d9) (w 0x26c41f945b38b66 0x4c419184c48bcb 0x3a098c409080a 0xdac1b6831906a2)) (q (w 0xfc02382d905f6 0x2af6023836a9577 0x28ae2b68a2b0ae1 0x2726207844d1391) (w 0x22da55fc23303b9 0x12dc2b948b789f6 0x2b0e15a82d69583 0x122527c50d149d))) (q (q (w 0x16cc0fc4ac589f6 0x71c0ee45b381a6 0x71c1098abe958f 0x74c1a98086957f) (w 0x283a043c0a7012a 0x196c28a4a0f8906 0xae605582b89593 0xb524c1c50d1305)) (q (w 0xac42054acb80b6 0x1e042108794959b 0x122210c4530876 0x27245574acf86a2) (w 0x147a557c5211393 0x2abc3c04ad18886 0x1e34283876506fa 0xfe2557c51d0f0a)))) (q (q (q (w 0xd4c43f4ad39186 0x288c55d840895ab 0x1e4255dc4410562 0x1954284866d127e) (w 0x272429283990a3e 0x15fc2c187a70f46 0x71c3c2837d0f02 0x1e343b2827d04f6)) (q (w 0x160c4e44ad7955e 0x1d245578765128a 0xdf43c249c995ae 0x1e344e48aaf8f02) (w 0x2724525879a9393 0x24344c8874895af 0x1e4421086370c56 0x148422a84470e56))) (q (q (w 0x1d9413e82770b0e 0x2b5c3c089c90f36 0x1d9619f84de8843 0xb524e4c0e907d1) (w 0x2ac1b680550632 0x10862108a9a95af 0x2a6a56cc35106d1 0x2a45324adb8ca6)) (q (w 0x2b76135820c94cb 0xdcc3c04adf8096 0xc7456f82be95c3 0x1084056836b06d2) (w 0x1e9c24f85e495bf 0xdb412385670756 0x25ac28189610412 0x2b843c480ad15be))))))) (q (q (q (q (q (q (w 0x11343cd87950f0a 0x111c227897b0a3a 0x9f437c82790a12 0x2a6c56d840f0842) (w 0x141c2bb851c84f3 0x15de2bf896284fb 0x29222f2c05f11b9 0x97410647958876)) (q (w 0x159c18c83c48f37 0x15451882b305aa 0x225c4b4813906a2 0x14740cf82010882) (w 0x161c22e47a78a3e 0x18c41cd8a5492d7 0x1d240448ab10d6a 0x25a416781cf0172))) (q (q (w 0x2b413b827b06d6 0x1ad6395840f0842 0x140c46487a70411 0x147c4b288970d6a) (w 0x9e43c88421015a 0x2a4c3c48a970f3e 0x9e63c2837d0f02 0x2241e5887506b1)) (q (w 0xe6416d80b9064e 0x1e8c1d5845900be 0x141c1b4887f12d2 0x1e0413c84f509ee) (w 0x2a5c3cf878506fa 0x9ec5498789015a 0x21fa13cc42104ee 0x9e43c646b589ea)))) (q (q (q (w 0x9c01680b884f3 0xb8e17183c48f23 0x194c29082a50ace 0x8241b482c9055a) (w 0x1e440eb8353124e 0x159c1e247a3815a 0x28d428e820905be 0x13d428183511192)) (q (w 0xacc518844d05a2 0x1e8c13a88a9140a 0x9e437c80ad0f22 0x2a542108a990f3e) (w 0x9d63c68aaf0f1a 0x17f20bec17d1101 0x1f2c00780090026 0x25404b85fc84f3))) (q (q (w 0xda415d8a3285a3 0x674262456786da 0x4140e881ea8df3 0x1e9e0da888a8f47) (w 0x43a43ac5070a3d 0x1064154488b805e 0x10e02180768553 0x2382454c3511485)) (q (w 0x130a470c5250466 0x299a192c1a5064a 0x15fc4c84a338a16 0x253c1db86ce946b) (w 0x127c1fa863b0d06 0x1472367c0df01b6 0x1154223845312d6 0x142c20786cf0e2e))))) (q (q (q (q (w 0x1c24519871f0a4a 0x147c51a87230e22 0xe8429e496b8a16 0x270c31786750d56) (w 0x10dc38b870d08e6 0x25ac4a2840f0876 0x28d439185250e12 0x14f24b5ca330e3e)) (q (w 0x1c3423989c312b2 0x28d6056836a9467 0x25ac38d837f0e01 0x1c4424f83f492d7) (w 0x25ae4b587089487 0x37c06c828b07b9 0x1c6e1bf871a9527 0x145254ac1b30f51))) (q (q (w 0x197254bc58b0cc6 0x140c0f74a998f06 0x2abe54685149537 0x279a558c4b1125d) (w 0x26c41fa4adb87a2 0x2b7e27d836e9363 0x2b8629283af0ab1 0x270a571c2150a29)) (q (w 0x1e8a4e1c70d08e6 0x56a572c511046e 0x12dc3b24ae780be 0x1d962178514896f) (w 0x1c22574c2ff07c9 0x9ca575c70106e2 0x2a4c3864aed844e 0x6a45764aef8dfa)))) (q (q (q (w 0x2a2c3d481db048e 0x37448b85c50b3e 0x25ac378821101b2 0x1ea6311863c81bb) (w 0x2a92345ca950d15 0x12e411c4a8b916a 0x2a9612e8a6c952b 0x1482549c42b1525)) (q (w 0x25a2576c58708aa 0x14744b4c4f509ee 0x2a4c31980dd0dea 0x114c21d870d0dfa) (w 0x1c14524840f088e 0x2bb4376858715d6 0x10dc52140dd8e02 0x175c461862f1386))) (q (q (w 0x1c5c06f80db0ba2 0x2bba06dc40f01ba 0x1c04207844f08b2 0x11cc329870c9487) (w 0x1c2429283990a7a 0x15fc2c187230e3e 0x1c5c52185211527 0x175c317870101ba)) (q (w 0x1c5a521c59f0cf2 0x19e438080dd1526 0x109c4e14a938b3e 0x1424283870d0e3e) (w 0x175c31780dd0e2e 0x1462521ca430dda 0x147228cca431526 0x36c38f4a439486)))))) (q (q (q (q (q (w 0x290c2bf85830e46 0x1b3c38840db8a32 0x14941cc8a33086e 0x160c391871f0e12) (w 0x103c06e87170afe 0x13b435545198e02 0x36422c86fd0516 0x36c380896b0de2)) (q (w 0x270c31886150e1a 0x1c5c28c851d0a12 0x29cc38f840f01ba 0x1bd4108868a81b7) (w 0x171406d86ed12f2 0x142438f89c30c66 0x147453984f509ee 0x37438b8aeb0e0a))) (q (q (w 0x1464207896b0de2 0xac414382d681b7 0x1bf438883df00be 0x1094208862d0dda) (w 0x14f45198673084e 0x1c3439184730a4a 0x1c24284857f0732 0x29cc28f85210e3e)) (q (w 0x2bac38280df01b2 0x36c38080dd0e2e 0x36638087090e36 0x131a06dc0a715a9) (w 0x37626d84e10636 0xa8a06fcaaf1205 0x255c4a743df805e 0x146612e820889db)))) (q (q (q (w 0x2ac230ac57b1559 0x104c4d245798af2 0x1a2e2868a0e8c63 0x21d2346c50b0d19) (w 0x14443d146ab8882 0x20e04580828d9f 0x2702376c41b0f15 0x15ec45646f18822)) (q (w 0x1bbe00186ee8deb 0x90a016c02d14e1 0x10543d242438b02 0x1bbe02b86ee8dfb) (w 0x90a380c2e51411 0x10a43fb42438a1e 0x15c3d04705883e 0xf3c48247098e82))) (q (q (w 0x1c460098a128e1b 0x87403f80370bb5 0x5240ef81db031e 0x17142cf890303f6) (w 0x36408d81c7122e 0x5240b981da8bb7 0x71c2e2859f0bb6 0x163c0a445db8236)) (q (w 0x46c20a89db032e 0x1fc2c9458f8dfa 0xf740fd801f006e 0x22d4315883f03be) (w 0x10840e385c10b7e 0x105407883cf03e6 0x77a00fc0d90236 0x71c2cf85db0032))))) (q (q (q (q (w 0x13ba03fc1f30842 0x164c14a8527069a 0xb1417b84cb0902 0xf741ed870f0036) (w 0x524019807f0c66 0x17c4320801f029a 0x7cc21085cd0b22 0x46c20a83f9140e)) (q (w 0x3c40e3858f079e 0x7e06c86fd08c6 0xd36297834f09dd 0x14a414a864509dd) (w 0xbdc30289d70bd6 0xd2c3b3429581b2 0x14bc1a684ef0b12 0x132c0ba801f052a))) (q (q (w 0xf741ed82c505ee 0x7cc210807f0c66 0x52437e8463140e 0x10541fc814d0066) (w 0xa5606c83cf0236 0x1542162c0f703bd 0xc0c1ef434b860a 0x77c55983dc869b)) (q (w 0x63c48e83f4869f 0x1fec4f943df8322 0x132e1bf87d28903 0xdac1b4831d1171) (w 0x2c001809889df 0x16261a8836e8a5f 0x1f922c7c1a102a5 0x1baa2edc3b70762)))) (q (q (q (w 0x176e2ed86dd075e 0x1ca1a1c34309b9 0x246c54445eb91fe 0xcec19b87b88be3) (w 0x2400980148c83 0x134200ac69f001e 0xdb20c6c18d032a 0xdb20cac0470096)) (q (w 0x145201ec03d0082 0x1c5e41a870f90b6 0x16b238dc9530abd 0xf741ed82f708ee) (w 0x12442a542f781b2 0x36403844918d26 0x1c7e06c895080e3 0x2391c0d91319))) (q (q (w 0x364322400181b2 0x165606c85948c8b 0x164a2c6c0d90b19 0x3642e6459381b2) (w 0x72e06c81ca8b9b 0x172a2e7c0d90b9d 0x3642c845cb81b2 0x57606c815c8b23)) (q (w 0x190a2d6c0d90b59 0xd406a40d981b2 0xe241e2403581a6 0x1d9e21c8ada8c87) (w 0x1cca3c5c5930b99 0x2b9a3d1c7d701e2 0x10444d847a588b2 0x16ea42dc3cf093e))))))))) (q (q (q (q (q (q (q (q (w 0x48207dc0fb0b26 0x191a090c5cb0b7a 0x1fb40098009001e 0x16f62ca82dc8b77) (w 0xe921a5c3030695 0x22b62a685510a66 0x29b245cc0f103bd 0x940aa48ff952a)) (q (w 0x13f4469490582b2 0x2466071891891a7 0x2ac0ca803d10d5 0x21ae0568208807b) (w 0x7407d491b8a06 0x24ea00ec1db03ba 0x210c45a83a30122 0x2476130857481f7))) (q (q (w 0x8920c3c18700dd 0x1cf249dc4f90a02 0x101a4a8c8130382 0x2b41054953886a) (w 0x263655781f892d7 0x8cc1d1847314a5 0x2706283854c934b 0x25424e1c11b1205)) (q (w 0xfba4a8c417083e 0x127c46743ef8a4a 0x11a423789c0919f 0x161c22385209383) (w 0x27ce1bf85ba93af 0x1f2c17782e505d6 0x283e4eb88171413 0x1dda0a8ca9702a1)))) (q (q (q (w 0x45408d8a13840e 0x282e50583fa9467 0x283c0b481630385 0x11ec2d641638ff6) (w 0x283e2bf856e8387 0x15ba521c3790fd9 0x294e237846b04d2 0x294a538c139040d)) (q (w 0xdfc3e54a5384e2 0x85408d814e9527 0x28ce0e78a32829f 0x76c1258179003d) (w 0x20fc45a81c71386 0x18ac1ed85bf1186 0x10541e780f10b82 0x16fe2c189c082f3))) (q (q (w 0x16fc40d82330d89 0x135410449c1844e 0x76c0e284d5840e 0x22d40bc87771382) (w 0xfc413481690b82 0x282440b8a53103e 0x17060b1873d01e2 0x1ddc4e0c0ad0419)) (q (w 0x17040a481150236 0x105413481a901e2 0xbbc500873d02c6 0x1dda2e0c2e505d6) (w 0x206a519c11b1466 0x161c2c1881312be 0x28ce5198a959322 0x6a451985c10eb5))))) (q (q (q (q (w 0x207c0b1873d04d2 0x1706504881714a6 0x8341b5804b0271 0x8443bb80ad1236) (w 0x29c254bc73d02d2 0x1d6a538c9af039e 0x205c2e08a971466 0xb940d48a011412)) (q (w 0xfc413482ef05d6 0x294c40f81630e7a 0x1ddc08d8a948b83 0x5a413483f114e2) (w 0x58c529881f0e7a 0x290c2e04a338352 0x28ce51988171487 0x16ec23983af128d))) (q (q (w 0xbac17285871026 0x29cc28e881b05de 0x290c40b84d509ee 0xfc413481690352) (w 0x1704529881f082a 0x5220b4c1630e7a 0x46c10885c182f2 0x1d6c07881690eee)) (q (w 0x58c20a81a91466 0x58e529881f0e7a 0x1fb20b4c26d0a99 0xcb42d64a338676) (w 0x4541098a12865b 0x230c460899f0a2a 0x28cc434864b0c9e 0x143c286875b0902)))) (q (q (q (w 0xbbc17582e509ee 0x11a423781a902d2 0xbbc175801504d2 0x254440d849f05ca) (w 0x207c0b181c11026 0x16fa0b4c27114a6 0x206c0b4881704da 0x5dc10e85ce82d3)) (q (w 0xf6c03982a905ba 0x210c46183870512 0x192c52681930c56 0x257c46784730c9a) (w 0x12044aa84d1079e 0x1edc207844f0672 0xbac17288710a42 0x127c3cc845f05de))) (q (q (w 0x2a4c2dd41778a4a 0x294c40f8177102e 0xbac00a81c11026 0x6a40b182e505de) (w 0x152a00ac27102d2 0x58e234846f0a0e 0x5a61f3888b07c9 0x1f743e583710fd9)) (q (w 0x8761be87ec82ef 0xac4144c7b70f96 0x5de00a880702ee 0x265a1c3c0470269) (w 0x117e113895b0a4a 0x205c220821d0f6d 0x11ac3e584051412 0x11b400a880702ee)))))) (q (q (q (q (q (w 0x212c49681f6802b 0x5de333865b122e 0x206a10ec8c906d1 0x13dc103416382c6) (w 0x46c07885c08903 0x16542ff45bf882a 0xe640b145958556 0xdf43e541638722)) (q (w 0x3e42dc85ca8b83 0x149c1cb853c81f3 0x17fe4c8875a8b73 0x1922327c04b1579) (w 0x16b2257c4af0b9e 0x18d44cf45cf8946 0x231400f46358b2e 0x8c411580f11512))) (q (q (w 0x1a7a00fc4730a72 0x10441cc88530676 0x14243fd87cb08e6 0x160c40d85250a3e) (w 0x1fb453d8807093e 0x161c409846d08d6 0x11b6290857f103e 0x152c17782e50749)) (q (w 0x160c283846f08d2 0x17062e087b68c93 0x1b1234fc46d0882 0xcd452646c58742) (w 0x1edc362879988e6 0x1f76403846d081e 0x19d4461862d145d 0x222e1e7866d0ce6)))) (q (q (q (w 0x1b1644586c50a79 0x103c3ee84590e7a 0x127c239852508da 0x15fc40f85871026) (w 0x1a7c28e87dd900e 0x1eda462c6491036 0x233e236844106fa 0x1cf438685dd1385)) (q (w 0x204c48984550516 0x17022eec46d081e 0x7c39e895190e2 0x283c3bb82470bba) (w 0x11ac237881f0b86 0x233c403846d0a2e 0x2314285875b0f96 0x244a2eec6491036))) (q (q (w 0x1cf23adc46d06fa 0x14f43db888b08b2 0x1d6c239849f0f32 0x233c40385dd0a4a) (w 0x231428b87cb02c6 0x192440d846d081e 0x142428e41638fda 0x113414445dd8ff6)) (q (w 0x58e23681630ff6 0x9743bb82110bfd 0x17fe34f87ec8513 0x11a423585870685) (w 0x114c17282eb002a 0x1fb200ac81308da 0xe942a542eb92a2 0xb94237881b0a0e))))) (q (q (q (q (w 0x283a172c46905de 0x11ac237881f0512 0x177423986c48513 0x103c144849f0a4a) (w 0x542ff880708da 0x58c17587ed0e7a 0x11342e0401585ca 0x1fb423687dd0ff6)) (q (w 0x17fc00a85831036 0x11dc23a85ac802b 0xa2607881da82c7 0x772172c045057d) (w 0x7240ed42eb844e 0xbbe25485588393 0xa4c1ee43438766 0x4642c643b381e6))) (q (q (w 0x8ac29f44698b96 0x253a235c5ad0a52 0x1c3c419446d8a4a 0xb3c16583e888df) (w 0x11d627183f48597 0x16b2254c49f129e 0x65c1fa453f8726 0x2a4c40b41978326)) (q (w 0x77200ac7ed002a 0x1454333859f0baa 0xf3c03f814c8b83 0x14341f3407f81e2) (w 0x1776049858c8bab 0x1b4a0a0c141133d 0x8222ffc4a91346 0x5b2291c52313ee)))) (q (q (q (w 0x82c12b825b01c6 0x27c2324c0150412 0x10f44fa469f8032 0xc4418984cc8d8b) (w 0x936296824c8623 0x942125c24b14f1 0x94607881c701d6 0x522189c0910d79)) (q (w 0x12c44d9417382e6 0x6ac2e5473d886a 0x8ac0e441af835e 0x7dc10f86548393) (w 0xf4425889528eb7 0x1e6612e85708eef 0x1b7a3dbc11b07f5 0x13e41f247cb8776))) (q (q (w 0xf4421a83e48fbb 0x1fee00a88368fdb 0x1bd20b6c01502d9 0x5433446f5802a) (w 0x126600a84988cd3 0x66a403c0151245 0x54130419b802a 0x8e600a823884c3)) (q (w 0x1bea409c01510c1 0x5400446fb802a 0x3e00a800e8013 0x26a2009c0150025) (w 0x544dc4817802a 0x90e00a82429037 0x295a40fc0151429 0x544fe4833802a))))))) (q (q (q (q (q (q (w 0x218600a8aba906f 0x1c423d3c0150f4d 0x5448e4711802a 0x233e00a8918918b) (w 0x195200ac01511fd 0x7343ad48ff839a 0x23fe29488fe8eb7 0x522489c3a30d85)) (q (w 0x195a48cc0e90352 0x25fc30d491d8012 0x25461d186bc9247 0x24724a9c115133d) (w 0x15c248ec013001e 0x38c491495584de 0x440728007001a 0x1bd40e887a69247))) (q (q (w 0x8fc50b81e903da 0xf3c1ed46f58a1e 0x268e1e783dc92b7 0xf824d4c49d0ae5) (w 0xc7c2b649b988e6 0xb5422b834493e3 0x95c0b649f585ae 0x27f619885bc93ef)) (q (w 0x2b9422887a702b5 0x96c4fb4a09820a 0x2414089815493ef 0x241619f84c682ab) (w 0x1fc2509c0910d65 0x11643d74a1586ea 0xdc450a850b0a3e 0x28561b8875306e6)))) (q (q (q (w 0x1d5a28dc4430a35 0x28be4a785591502 0x56a4abc957133d 0x1b22519c457036e) (w 0x127c4b84a438736 0x24ae495816c92e3 0xdd4529c3710fe1 0x1b3c4c4892a94af)) (q (w 0x55c0ad81991026 0x204e48f893e8d9f 0x56248fc50b112d 0x22fc367492b84e2) (w 0xdc43d74105820a 0x133a4c4c3730d9f 0x15fc407417182e2 0x128c08e83f494e3))) (q (q (w 0x70e23c81c294f3 0xbda28dc5830a35 0xcec35142f789c6 0x121414c83e89503) (w 0x2a4e1c483a487d3 0xb5c16d83170581 0x25864b08280952b 0x55c54bc1990279)) (q (w 0x113c3294aad82b6 0x2ac61358934955f 0x148255dc34109c1 0x179c4d24abd8886) (w 0x1af404883a30466 0x2b6e04886b695ab 0x1fec5078a7f1509 0x1afa53fc1bb036a))))) (q (q (q (q (w 0x213449f4a858122 0x1e2e08f878a95cb 0x14c2c9807d0bf5 0x47c0a985cd00b2) (w 0x152a03ec115023a 0x143424782990fba 0x2b9e43887ae8fbb 0xa4c575c8c30529)) (q (w 0x5e40ef834f0ba2 0x8440e380f1079e 0x946077825083bf 0x18cc31485c515d5) (w 0x71c1e780f107b6 0x185630a87fa95d7 0x135c40b4aef8ae2 0x1d6e41f875a89af))) (q (q (w 0x14c42b783230f0d 0x11362268520902f 0x2bc610385a109a9 0x29ea579c1a10419) (w 0x6842614af5893a 0x2be6299854e95ef 0xbda57dc4b309bd 0x157c2ae84a7094a)) (q (w 0x17c46a42f7849a 0x11e023840891ab 0xa64388833f09c1 0xf9c1f28533103e) (w 0x1cd421487e687cf 0x1c4610b806a8a67 0x2bf63f7842f0e69 0x1e9e45f87a702b1)))) (q (q (q (w 0x260c34584f907cd 0x29b21f3c4830a1a 0x108c3f34aff897a 0x17c45f4b018fde) (w 0x233c3d348bf8dfe 0xecc14a47a780be 0x178c315858b0c76 0x71c07883cf0bbe)) (q (w 0x6760ce84c2919f 0x12a6461884b0951 0x2c0e06780690e45 0x8e412087fb15fd) (w 0xf9e22483e695ff 0x4c004800f0bf5 0x1ff420b87f6960b 0x136c25a8238960f))) (q (q (w 0x1a2e345881e9613 0x2bea563c213158d 0x122c0b64afb867e 0x10ec21e87ba9617) (w 0x2a762598a9c961b 0x270a0ccc19909b5 0x10544ad48cf919e 0x6660d0819892b7)) (q (w 0x29f2587c0550099 0x10540ef4a7d886a 0x2c46261892e83bf 0x1b4a41dc83b1511) (w 0x2c422f0c9c30bc2 0x12842e74b11902e 0x2c4e07581da8b9f 0x16220c3c30b030d)))))) (q (q (q (q (q (w 0x11241f4430b877e 0x162620a870c87d3 0x1912386c43d1539 0x5d406c427b84f6) (w 0x53e20f814e81b3 0x1e9a2dfc2110b7d 0x9dc47e4645888a 0x7e108801e84ef)) (q (w 0x70a0bcc21102f1 0x11840b141c388c2 0x1e9e0e08a7e82c7 0xf7a2e7c4630b9d) (w 0x2444d2411d823a 0x18d620a863487bf 0x2baa291c4fd0a45 0x104441d48fd882a))) (q (q (w 0xa5607882949077 0x942445c41b1115 0x1ed403e42518422 0x269610889c280fb) (w 0xa5207dc23301f5 0x8442f042958422 0x1f63c0807c8bc3 0x153c2a885351615)) (q (w 0x153e56985d08a6b 0x1e06461858b0529 0x1f2175c8b505d5 0x1f607480f701ea) (w 0x220207bc3030a95 0x29cc529430392da 0x143c11d816a9103 0x1adc048874c8477)))) (q (q (q (w 0x1cdc209873892db 0xdd444047058e0a 0x270e28082089103 0xf4453e817f02d1) (w 0x221644287e894ff 0x3c00980090509 0x1d2e3a58b06953b 0x2172569c25d102d)) (q (w 0x38c105485d95fe 0x8bc2e640e581ca 0x109c3d84aeb8452 0x164a218c4310f72) (w 0x2c1e575808b011e 0xa22585c50d14f9 0x99c0964289838e 0x23c162412d8472))) (q (q (w 0x22e40478294858b 0x178c45a858b0c76 0x23e10881c70bbe 0x29fa00ac2670029) (w 0x7aa2c5c483086a 0x58413240fd81fa 0x8440354a7f82be 0x167c34f88b8962b)) (q (w 0x23f44ad86330b8a 0x46c0e3841501e2 0x2c5e19184dc91fb 0x10ac079828f07b9) (w 0xa3e11c853481e7 0x1fa21eec33f05b1 0x131c26e45358236 0xbc617882829633))))) (q (q (q (q (w 0x1fe2e2811b00fd 0x2bea58dc0f10b8e 0xcec3484afb887a 0x1a3e19d868e963b) (w 0x11c419d81b31249 0x285e50b86f2963f 0x2c8607185e50dfd 0x1bda2f2c1230bc9)) (q (w 0x58c2694b238116 0x416228810482c7 0x2c9636084170d8d 0x22593c1770a29) (w 0x1b7a594c33f0682 0x14c3234b2b84a6 0xbde46382f680a7 0x21fa463c31f0985))) (q (q (w 0x13dc52f4b2d815a 0x2b4598c519165f 0xdfc3f54b338fb6 0x2ccc40a4b358f92) (w 0x2cce40e8775166a 0x1b0a32fc65f0a29 0xeac2af46c38742 0x2cde106821d048e)) (q (w 0x18dc3f580f11399 0xfdc3fc87c91022 0x201439d85a308a6 0xc742008a8f057e) (w 0xdac327840f054e 0x13dc281851f06d2 0x118c0f882090eb2 0x114e08a80ad08ca)))) (q (q (q (w 0x1ed44fc828b0f91 0x20144bd89650ff2 0x119420785171362 0x118c2af867f0c56) (w 0x119c489893e8a2f 0x244c2c388109227 0x145c32987f90f92 0x118c2af867f1086)) (q (w 0x20642298247022a 0x2a1c1fb451794e6 0x147c2078401100a 0xdb41b482a709ea) (w 0x118c23385170756 0x91c08a80ad08ca 0xfde539881908a6 0xdac327831d151d))) (q (q (w 0x148427a897906d2 0x114c10083f70a3a 0xc765398819015a 0x210c29e86c30fd5) (w 0x206418e8b370cfe 0x118c233846114e6 0x2cd440a431d815a 0x26ca18ec775063a)) (q (w 0x13d41b343f78966 0x114e14583de8803 0x2cca230ca2704fd 0x101218ec7db063a) (w 0x89440f44638882 0xed41e5446584e6 0x119e08b8468876b 0x4d2110c0bf0441)))))))) (q (q (q (q (q (q (q (w 0x11a620384050096 0xafa28bc42707c1 0x9042a846538092 0x17f23bac48b0d87) (w 0x13fc20647f99102 0x37a4d8c3671227 0x22942a540df8236 0xe2c1e248a58f3a)) (q (w 0x10124d9c36d06d6 0x724fcc4bb056e 0xf6a00ec47b08e6 0x1a0431586390282) (w 0x11b424f89470cfe 0x1dda0a0c473079e 0x2c4a3bbc73d0096 0x140c1b342318462))) (q (q (w 0xa041418366928f 0x2c4e4608514951f 0x2c4c3398aa713d9 0x1e5e197879693db) (w 0x2ae2553c26b0a39 0x2c4e4c881cf04de 0x2c4c168826b135d 0x8cc29c49af9322)) (q (w 0x13c427b83fe9627 0x2cce3e983570a3a 0x2cce59983570a41 0x110459ac3770f55) (w 0x110c27b89790f82 0x2ce63e1851d09ea 0x26b4428c3a110a1 0x1f0c23983350d72)))) (q (q (q (w 0x2ccc59c85830fa2 0x1cc421d87cd081e 0x1f1422087ab0886 0x10ee28f8437886e) (w 0x1e5c4a4822b0a7d 0x109c4e5853d1286 0x1a0c39888430ca2 0x2b84187887b0cfe)) (q (w 0x266c262896308e6 0x142453d87c5093a 0x149421d84f309ee 0x1f042ed88750fa2) (w 0x1d3c3e48785015a 0x132421b8557135e 0x2bd451c430f9666 0x19b4123884b1386))) (q (q (w 0x1d3c35c88e111de 0xebc1878437135e 0x21d43e8443b9666 0x22ba21dc4370876) (w 0x1f04453851f058e 0x1f0c21b830f0876 0x1f3421b8a48861f 0x75440f430f861e)) (q (w 0xddc52587aa886f 0x161c28e443b8f86 0x1f0418789690a7f 0x253a21dcaed0876) (w 0x14941db88e1109a 0x2cc453987d30fa2 0x1f1c4d7874f0d72 0x1f0c21d87cd061e))))) (q (q (q (q (w 0x150429381c290eb 0x1b6a0e1c3a1045a 0xddc3e0487590ea 0x22be43a80ad114f) (w 0x21c42e1899b0271 0xc3c3e9835714be 0x1eac43a82030152 0x26144ab8ae09293)) (q (w 0x1f143e884111292 0x22bc3d585a314e6 0x2b43e0843b0f9a 0x45418787c710ea) (w 0x23bc35c48af8f86 0x12044bf82470fa6 0x26bc3a7851d09ee 0x1f043e183b1115e))) (q (q (w 0x1f4443a86db015a 0x238435c43b194e6 0x2b8433f8843115f 0x1f441d88357130a) (w 0x26bc3a787c314e6 0x2b43e0843b061e 0x164029430f90ea 0x16644087c280a7)) (q (w 0xac407180e70811 0xefc48e43b18e0e 0x193c230443b8782 0x118615880db05a6) (w 0x172e15585ed0b95 0x9ec2fc875b02b9 0x5d40a4415d8556 0x199c2e280ed12b6)))) (q (q (q (w 0x1652076c65d0c56 0x7f40fb80330102 0x85408e8197029e 0xce2e289170236) (w 0x186a040c57d1111 0x34003801112de 0x5d62418b0a823b 0x65e292870f0ab5)) (q (w 0x22fa13dc08d0bb9 0x17f2155c2c308b2 0x44385857d86fe 0x1c2a2cac00d000e) (w 0x17f22eec70706f2 0x34003801106fa 0x71c30b86d08eb7 0xaac2f7811b162a))) (q (q (w 0x1bfc008800d000e 0x1b46392870b0eb6 0x1b463688a730e41 0x2042f7801f0e31) (w 0x3400380110556 0x17ec1be870a90eb 0x142438185f710ea 0x1b4413e8a5f0e42)) (q (w 0x1c00885950e3a 0xddc38545fb801a 0x502368c6610e0e 0x1c642fb8721082a) (w 0x292c2d18a730bde 0xeec36886ff0556 0x1c1c49187250dae 0x34003861b0cc2)))))) (q (q (q (q (q (w 0xdd42fe41418022 0x1e8430d86610e0e 0x3400880070282 0x143c50b41418bf6) (w 0x1c2a2fdc6f3047e 0x1bb42fb46d18eb6 0x2b84305811d0b46 0x117c33688c31096)) (q (w 0x17bc38c8725093e 0x1bfc1558a4b14be 0x1ab450b870b0da2 0x1c842ca871d0a16) (w 0x50437987030bf6 0x59400680070022 0x1fe4330860a823b 0x4408e86248283))) (q (q (w 0x2122155c00d000e 0x15dc290445f8426 0x1c4c2208409080e 0x59407380e3023a) (w 0x5942be87a082cb 0x3400380110992 0xfca0b2c75b0dfe 0x28722bbc3f5147e)) (q (w 0x1e042eb43938726 0x17822cac1c70ba2 0x59438545e184a6 0x11cc14589ec82cb) (w 0xe5e1cb85408d5b 0x59417682e70789 0x68426246d18aae 0x2a3a376c409080a)))) (q (q (q (w 0x186a368c1650da2 0x7c2f74707946a 0x2c1422088710c4a 0x17dc056837d0c36) (w 0xdac29086570bfa 0x14744c886010a12 0xa042bf85bb04fa 0xb8417682e70506)) (q (w 0x17be368860302ca 0xbb417082e713e5 0x17f42f787a102ca 0xcec0d984d28bdf) (w 0x28041b885fc8bef 0xb8417385bb0bde 0x1262173c16505da 0x182a24cc2d315d2))) (q (q (w 0x28a22f7c0a50152 0x372157c441055e 0x3760af817b0306 0x1b320bdc11b1261) (w 0x139c03946018466 0x167c33a81db00e7 0x11cc54486330c5e 0x19240ea816c83b7)) (q (w 0x1014191836689cf 0xc7c191836c8c17 0x11e0238a228c37 0x151232bc3cf069d) (w 0x195a23dc23508f6 0x1cc0f0465781e2 0x18cc317859f0cea 0x2ab2039c4731512))))) (q (q (q (q (w 0x20a2368c1570c9e 0xdf41bf87bf1496 0x1c9602f88ba8e43 0xa02390c7210fa5) (w 0x2aea042c02b010a 0x29c1b5475b891a 0xd1618c83448f03 0x1fe641b82ad0011)) (q (w 0x1bb416f831b055d 0x2a1c37e42af88c6 0x1494572883488c7 0x212617e82da906f) (w 0x205a43ac3b7106d 0x225453346158c2a 0x14ac4a747618ec2 0x17e42f685c9075a))) (q (q (w 0xa9c45e820e875b 0xfd61fa83f3022a 0x212c49f8a2f0ea9 0x14ae30f861d1086) (w 0x1ac22e4c8e90ea5 0x1ad44b245ed8742 0xedc2f688368bf3 0x17b605686d50e8e)) (q (w 0x1d3c1cc87930d21 0x17b42fc87570822 0x1d842d1875508e6 0x17b63a68a4b0eba) (w 0xe8419d852b0795 0x1d8429286b10d22 0x1d742f68751075e 0x2782295c74d1496)))) (q (q (q (w 0x14ac3a945ed8822 0x134a2fcc75f0b92 0x19445448147163a 0x11cc33986750c5a) (w 0x5bc3fd46918e4e 0x1ad624e85cf0ade 0x6762b7819d04e5 0x18dc4b381471399)) (q (w 0x9743a386fd0236 0x14a411386b5033a 0x1a4449f85450a4e 0x28ac1e7843b05e6) (w 0x11041cc89750eae 0x13d42398727081e 0x21c4290874f09e2 0x1d242d1851d0eaa))) (q (q (w 0x1d4c264857f0de6 0x1d3a0a3c7610e9a 0x1a463a8875306e2 0x17242fc8763028e) (w 0x2043ae41478ebe 0x1d342fc8763028e 0x9ca040c75f0b92 0x21c44754147886e)) (q (w 0x10de3af87530afe 0x188c2d683290795 0x259c31e847b0356 0x14a435a86fd1116) (w 0xf3c23983a10a4e 0x91c01a41ab8236 0xecc2b7871f02ba 0x127425084a307f2))))))) (q (q (q (q (q (q (w 0x222c2da88c30c5a 0x11fc33c866d0ce6 0x1d1c08d81ab127e 0x10ec36a82f312f2) (w 0x1d5c51583cf0756 0x103c220897508e6 0x13d427b87550eba 0x168c525852109e2)) (q (w 0x1c9c2e4874d0a3a 0x1d643a4874f086e 0xd6c2bf80810de6 0x1d8435887530742) (w 0x147a01ac6910ebe 0x1d7a040ca7b09e6 0x23a401a87630a56 0x5560af8154806b))) (q (q (w 0x212c0aec3ad0aed 0xd43a941ab9186 0xeb61a08a5a806b 0xece0dc82390d15) (w 0xaf221bc5811541 0x219215ec73d0eee 0x16dc2aa443b876e 0x14a619d83ca8947)) (q (w 0x14ae4da811b164d 0x293a01bc0371481 0x16141d945558b0a 0x154c137854a8767) (w 0x17262bd8aee8a97 0xfd22fcc57b0c29 0x80c1b743f5815a 0xa9c1f942038a06)))) (q (q (q (w 0x10e40d084088c2b 0x130426282b107a2 0x1a4602a82d48d17 0x3da358c9ef05ad) (w 0x13d41af82d5060a 0xff602d83fc81ef 0xb8a0e6c1cd0b4d 0x15ac26e42e385be)) (q (w 0x169e1dd88368ad7 0x1ad60eb80af0415 0x28aa36ac8930999 0x16044f246f38a6e) (w 0x13160d184c48e4f 0x17c15884451441 0x36c15886b08e8f 0x138c01b801c8d63))) (q (q (w 0x210c46185410a8a 0x196c04589170b3e 0x145437b86670cba 0x8cc10981c7082e) (w 0xdac1678a58803b 0xb9c304408b956a 0x18260b28718859f 0x1444086829f07d9)) (q (w 0x27dc403867a853f 0x2a44c7467b8a22 0x66e0ea819a8e93 0x9fc167843d05ad) (w 0xd0416d427f8502 0x1b0e24986c28e9b 0x120c3f6834d02e9 0x145454681fc82eb))))) (q (q (q (q (w 0xe0c38541fd84a6 0x47438989e90dfe 0x17740b2871901ce 0x11242ea434d8ff6) (w 0x1c6407380e10906 0xafc1b540e782ca 0x146e283851a82cb 0x18222eac57b15a5)) (q (w 0x2b42f745dd9642 0x21607080848bdf 0x3f2070c21111f9 0x10d41fb40fd847a) (w 0xeb622483ac87ef 0x19ea37fc3530f01 0x16141f3467b84b6 0x162e286858a87cf))) (q (q (w 0x182a147c585051d 0xf04251460b856e 0xa560e382948947 0x1182096c00d0259) (w 0x105407640e381c6 0x108e21186ac81db 0x2c6a230c4150cad 0x105403f4657882a)) (q (w 0x3de27d80f680ff 0xbda295c41f0a55 0x104c37042f78b8e 0x105c37245c78dc6) (w 0x2416746ad8dc6 0x1f1c20f87308e27 0xa0414187068e33 0x11542c389108503)))) (q (q (q (w 0x1c1e292893e8507 0x191a306c60d0291 0x21f23a8c0a70156 0x7a23aac3d10872) (w 0x641a74757812e 0x23ec0a685950036 0xf3c0e3811b02f2 0x233c404475981e2)) (q (w 0x1d763bc87fd0e7e 0x10023b0c8810f8d 0x13a452a46538ca6 0xa5631d82948ec7) (w 0x196c48b88c31079 0x46c31a47778cce 0x2940eb85188c6b 0x112c243834c814b))) (q (q (w 0x112e0e085810e2a 0x16523c0c3710fe5 0xe6c36542938526 0x23ec58388788f27) (w 0x16044ef47ed8426 0x20de1bf87d0902f 0x73c04b809512c1 0x1f441bf87f2907b)) (q (w 0x56c26c89e690cb 0x136622b8aad144e 0x115c26c82b11559 0x247c41b882689b3) (w 0x13c450c48378fe6 0x222627a8a9a90fb 0x224e1b4838d018d 0x20de41b88e70fe5)))))) (q (q (q (q (q (w 0x211a44ac1cf0415 0x2594473484784a6 0x1944268849f101a 0xcec1cd85290c42) (w 0x1a944d588230d96 0x297c2c3886d1422 0x103c41387f30fa2 0x209c42a89451322)) (q (w 0x1f441bf88370e86 0x3a42f847438fe6 0x11cc0f681ef044e 0x130c1ff85208be3) (w 0x170c3cc899b0646 0x15fc2648a5f09e2 0x9040be43ff965e 0x71c58a846082fb))) (q (q (w 0xdfc3a745c38122 0x1e6646186308e9f 0x135201ac5130069 0x13d432944d59336) (w 0x20de3118a368ca7 0x22f61b784030ae9 0x29a245fc4f70aa5 0x1d3c3a948e99236)) (q (w 0x205a01ac0350ebe 0x1bca3a7c1c1087e 0xc8417246f385d2 0x74c04a8ab885cb) (w 0xecc0b5881e8643 0x5ae0e0823f0a1e 0x18323a9ca730fc1 0x183608b89170b8a)))) (q (q (q (w 0xeb23afc091157d 0x11a240bc3e91232 0x23ae25883d1086a 0xd247ec8070069) (w 0x14dc2b84919847e 0x23461e088d0923b 0x253a491ca1b059d 0x292c3df493192e2)) (q (w 0x292c36c4825904a 0x97453746e58dca 0x25a436787ac9293 0x11543ca830f0a7e) (w 0x14fe3dc85870a42 0x91c481808f0d6d 0x6a43ac822704e6 0x1cbc08d85bf162a))) (q (q (w 0x1b3c44d86068d9f 0x103c3ca87b30a26 0x148422387b108aa 0xa342ca46078b0e) (w 0x25b411985c303c2 0x1eac0e380f10d6e 0x9f4285889b0f7a 0x1da430388250a3a)) (q (w 0x111c39787b10a7e 0x1e5429087b308aa 0xa3628987b90b0e 0xc8c0ce81670985) (w 0x1d741238a0f0ae2 0x252401a8779162a 0x142c337840f0882 0x168c290887109e2))))) (q (q (q (q (w 0x292c2bf827d14be 0x23c481427d851a 0x6a413982470d8e 0x46c3ac85bf044e) (w 0x1ff439f8b151012 0x1134438840f0882 0x562223ca4b0a42 0x13cc1578271058e)) (q (w 0x113622c8a4b12ca 0x1b1c1db825311dd 0x160c41187ef0dca 0x292c13e8825088e) (w 0xa345258779051a 0x72c11a8540888f 0x94c1db852504ea 0x16d41d0843b0662))) (q (q (w 0x210433f88430d0e 0x11fc2e5891488ab 0x1bf41e784ab045a 0x168c39f840f0ffa) (w 0x265404f891f128a 0xcac421863908aa 0x210421d867f0d02 0x1a8437286c70742)) (q (w 0x29cc41185250fde 0xd428589651012 0x292c4088779088e 0x111e13e8825051a) (w 0x9bc55c80b303e1 0x11564c881cf04d6 0x95458180910f99 0xcac477881104ea)))) (q (q (q (w 0x19dc2d786230796 0xd411988e10cf2 0x1b1c1d083b708aa 0x20943f786a10dca) (w 0x111c539882304fa 0xb3a13ec28d1496 0x1f42146c929012a 0x1bca223c7e30f02)) (q (w 0xa4c230447f877e 0x1f12149c1c71172 0x67c09e446193ae 0x12ae2798860833f) (w 0x130e270890509b5 0x1f32270c2330ded 0x14fe13e882106fe 0x36c1588691059d))) (q (q (w 0x7ec0c9878a8b7f 0x64e0e3821308be 0x22922e1c3bf15b1 0x219a2e5c2fd05fe) (w 0x181e3af82330746 0x2aa229fc53f0fdd 0x7a2337c095014e 0x8fc4e98863092e)) (q (w 0x125e02f8a08847f 0x1a46025803f05a9 0x2be05880af059d 0x289a0a3c14715e1) (w 0x2422367c43d0562 0x6fc3ad465f8cbe 0xec621e83b08dcb 0x96c40f848d1631)))))))))) (q (q (q (q (q (w 0x1bce16f825713ee 0x25f23acc37f0f5d 0x1eaa3aec80704ce 0x36c09c47598eb2) (w 0xb441408aa90f17 0x1a4417182a48f73 0x19840f987b91462 0x73c056820b133a)) (q (w 0x202608487568f7b 0x1ef4159833f1365 0x267433081f30f72 0xdfc0e780ad0416) (w 0x139c403867b1012 0x2b4330899d03e2 0x1d6401a88310aae 0xdd43e147b98a7e))) (q (q (w 0x204622b88d48f7b 0x1a423c5c78b0501 0x26cc171833f054a 0x20443c582b31462) (w 0x139c33d88071012 0x1f540f88895133a 0x1a4638581f30f7a 0x1ef605687bd0fa9)) (q (w 0x14fc2ab87b90d22 0x269a348c0350eb2 0x20c23dcc7f50f7a 0x1c844d387bd815a) (w 0xd429f86910f72 0x1d6c21e86f28d23 0x22b4379c25d0682 0xf1419f8b168eb7)))) (q (q (q (w 0x95c40f875a8f73 0x1d6e2c289f70916 0x1bcc5498a691061 0x161412b881f13ee) (w 0x1d6c27a853f0eb2 0x27dc24585510eb2 0x50212bc53f0b0a 0x5060088007001a)) (q (w 0x96c0a0823904ad 0x122e3b087d884af 0x51a02cc0590fa9 0x161412b8147913a) (w 0x1ef433446f38a7e 0x1bcc2c28273037e 0x83a334c53f04ae 0x2bec28081a70086))) (q (q (w 0x10f44ff84b5025e 0x4be0dc82728087 0x10e0dc85850085 0x1ccc3eb87a312b5) (w 0x145432e862b06f2 0x1c14388848b00b2 0xbb402d85c0841f 0x14140e281d70ff2)) (q (w 0x89c24485470a92 0xdac38283d30e22 0xe2446942ed815a 0xbb41bcc7b90412) (w 0x23a448d80ad025a 0x10c0dc8585041e 0x2b41bc40438472 0x20c40dc858511d2))))) (q (q (q (w 0x95c3ac804308e2 0x1a4429f86690472 0x136c28084d48087 0x1434241858b02d2) (w 0x7643ac80430892 0x90412b85850d22 0x14fc33482390372 0x1d6433482390bca)) (q (w 0x1262021c1410a7e 0x4b61e882b1053a 0xc7c26285650a41 0x13cc240887b080e) (w 0x50656881290886 0x182c1be890f0dd9 0x19b44258ae10eda 0x1dac1cc849d0e0e))) (w 0x13d43bf876f14f6 0x147c3be857f09e6 0x1dc4221851b157a 0x5060a0877912f6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1148557009375174818),(14,20771641885506934479092479140827562013),(15,37783101291044110716018729),(17,103366240837765),(22,141300466098309),(25,2654550175237601619135848983813537964417168734711540162564),(26,1474612),(27,7261870192367526728186649626689543),(28,11437841544018766741542),(30,999917328266281095),(33,9372085500763611988040),(35,70126220951332925597876375),(36,122060220809351),(41,92918531563616),(44,16980295776),(53,11274756136),(56,389300641935207681905832873525591345864708),(57,309519165776233357734404456468),(62,272255139980640308113162197339474774777893),(63,8783169755489636329807197258555433),(64,1121527164670107745),(65,124824616379946375282081811),(66,896314743211597958),(67,118209647952019),(69,8597218684474540343433),(71,93997782959210404992327709),(82,17114259603),(87,1080982120351064196),(108,37480832969660160073408558),(109,127008023060627),(110,77380624486820780614983845),(111,299612925378680540035212025897),(112,3984960646211910934569),(113,70126220901799928511668391),(114,12282257558),(115,139103590490275),(118,113945058982852335593922598),(121,13134536697924534214661),(123,5192923323600253524790751226568840),(124,262460819671553603842240454660),(125,15385147554160190070813),(126,1098977826827509929),(130,9335083936124767641736),(135,810742502202318980),(136,1026915284316102788),(137,1026919682631049348),(142,1335399),(144,262460819745340580137078677510),(150,5111771407403501718994232245035141),(151,1153054008510218415),(152,628946084066479763374172848263),(154,819750800968704134),(155,1035927981531660455),(156,1035923583082487942),(157,1035927981128999046),(158,1035927981531652230),(160,1121528264114118710),(163,77380144821912175702892706),(167,89464975227449398050234376),(168,36573843218337834285170696),(170,70126110063690805383864486),(174,2341921085449123768912464039332733233478656735290516373570),(177,500914421562682570026284331018341694439470),(178,69521167673662057521266822),(179,138551150149807),(181,1139543209024037026),(182,102266259734690),(184,111225344864161882049978405),(185,732891937579010106412285345828),(186,76473561187227784720392392),(187,113945944395045975534002214),(188,89767428043307229095829545),(189,93695551301644764466978838),(190,9445881522748866937005),(192,125355601207437),(195,1941645),(198,13577312602188096593959),(201,3456780220052196516919280683034774613589639172),(202,122060220457095),(203,38388007003778938716012600),(204,9445818463007429484711),(205,860288146155643045),(206,633902378359568160581247025340),(207,1035932929870848134),(213,309054892152831567086397611950091439056867654382452802),(215,14610330271413866733609),(225,63140865380791356107833936900438474781),(228,11363757331797856657444),(229,389300641935232441916208542080267184160785),(230,124826092160020613624684570),(237,309519165776233357734605922340),(239,314467903544966805623409025044),(244,103366241058964),(248,104465887043734),(254,314473343821704931506752053270),(257,8191322751510859112615),(258,105014636109975),(270,999917327058518166),(272,1032478867289171909012273487901),(278,1711436584052023325),(280,93091900048575593386975273),(284,139100905914530),(285,1139536062601142440),(287,77078356151944172696674452),(289,1148557009375109282),(293,1720444882952609847),(294,1720444882952609823),(296,421971238626495623837783361260723659489286),(304,1148522920622260386),(314,67),(315,262473514794756239832910438404),(316,119860593524820),(317,14647097636781151133702),(318,16711024712),(319,69822882403525879189782660),(320,7932829615108083712054),(321,136905372377257),(322,124804368744580),(324,93091014622876103441031209),(326,604187283132972998913174847620),(327,9335151512112028041378),(329,255046176605932330365764313108),(330,1052338497703708889209842769924),(331,11953940561512800755716),(335,8707894651364148945029),(336,125358017413317),(337,112163609419908),(338,125358017388676),(340,13208377720165357969481),(341,1884323),(343,5152348606011197913644326721233094),(348,122060220784775),(350,77077913371533560258347208),(351,1035941177416278150),(352,1035945575865442438),(354,93091014604860055328366597),(355,1121523314164293729),(357,8707894637619850805385),(359,131951194325124),(360,99515802632276),(366,15053020595190753755202),(368,923326993851793540),(369,17047478477),(370,126457260597391),(371,80273342496881),(373,15385435768593221828628),(375,14093884496543895765071),(376,65894242622850078675615876),(379,520010609877152226476819235011253307211807),(381,1044947826982305928),(385,77380661434362020106969276),(389,1148538315932745878),(391,16711606356),(392,13577312604388730724423),(393,52782262820885),(394,124825649582289029129879566),(398,7181353014),(400,136901815607443),(402,131957436235919),(406,18777495598733614405249227525909217297),(414,2271892346101135253292025345753104),(417,14093884496543895789647),(418,131956362322124),(421,1153060606586691772),(422,140200551743609),(423,2109620692288900960889202582781972),(427,141303955308628),(430,12618253041643951898694),(451,819750800968704151),(457,1711436585126076507),(459,14020088513048997437500),(467,2064605),(468,3088737),(470,9445818459157327061168),(472,1085494517279514710),(473,1139543212245262498),(474,12986944727638283509791),(489,15436906723),(494,8892375592454497812616),(495,2535581006341135292618278774939677),(499,9335137994714801209506),(500,1085493418036633764),(503,14093884498193834369086),(506,886430054901723530367471509602),(507,1085494519158923462),(510,950370033166598281),(511,140204444147825),(512,134705074331846),(528,1491011),(529,309521583996807482212182622264),(536,1080989268317118505),(539,1148555360108077278),(541,38388006895682650443800607),(547,16913186940),(549,77077913371533557238087801),(550,5213208216942591965838039575494753),(553,2535581006341135292618279110483997),(554,16711606453),(559,11437526295343385714710),(560,136905371713620),(561,314473646274732458521425010729),(562,633900866870027045895014727834),(563,2150098843603716459575852614696964),(564,71939646596776408078729384),(565,517249969098023311461261407400700556984364),(566,14093884498193834369118),(567,38388007003775639510040632),(570,13208422760010325221414),(573,14020088508101261893661),(575,9445881515601102069975),(584,633901773896676373163666931885),(586,1135039063399366828),(587,1031434827734524066),(589,1135037413527748780),(593,9445881514500583710918),(596,124826276857169123925016614),(597,75264672216056508718694568),(598,2271904730338006202848682145497134),(599,311994743918519647700338982956),(603,77380661380308926490812592),(608,1144046262788341966),(609,5192925804921273141655914646208686),(611,1144045712428351662),(613,139646433435745),(619,1148550411768438946),(620,40047577729965988079268194428772204677),(624,37783396443427600794361876),(627,824254400864469142),(630,13245334269153927553118),(631,1144032516946223254),(651,107598567396306944564469796),(652,140200014921878),(653,139104932913321),(657,14094442976435948740702),(660,12987016787982040137745),(661,41209759713577058666120828988944736297),(663,12080816263),(665,1026913082138239072),(666,1035880694544670759),(668,37783101282014371540017193),(671,16107044936),(673,63140865368410444705342629295335899156),(677,1139548161054703836),(679,11400556268545175502886),(680,1153060608667254972),(682,1139548160853319900),(688,2576175538829575279709225532833823),(691,8523395679379461947524),(693,633902378027508749007809142960),(699,7261909808262209505806627541467208),(700,1148557009375518910),(702,657599221734514785),(708,13134545706772720951337),(710,1787965337157812228),(711,8818336396986193051784),(712,1751958533056086060),(713,1823994134176776196),(714,93393320049403090404974596),(715,732891939054749636707565772838),(716,126035128795207673676472340),(717,1153061709319880926),(718,3514653),(719,3547445),(720,140750106255527),(721,16711983305),(722,3547409),(723,314474553079768621790184005663),(725,227799103071384261606796066828),(726,262470492037476332793191841836),(727,3547421),(728,3383583),(729,232751467802138580158089740310),(730,3547423),(731,1153061708313116883),(732,1711436585126027349),(733,119860593524832),(734,262470492037476332790507159556),(735,72544072541028086879649924),(737,140202431144086),(738,3547433),(739,1035953266741813278),(740,9408979025751919280290),(741,77380587476226396823011478),(742,1819512527466643500),(743,279808000370424893023302664236),(745,129359674799147903906914324),(746,140204712779959),(749,139652338819167),(750,11342733384),(752,314470925933343350887830331423),(755,309517654471344368206515503124),(756,3350841),(757,7708197100478707265419444872511524),(758,13134590746619634556996),(759,100615448461398),(760,4949356131387888663211541839781980),(762,3318087),(763,111225344855152483302187025),(764,1148557008570015906),(765,16979877940),(766,80273342496852),(767,7748766888976957276835357435682910),(768,1143983582973763637),(769,1143994578694602878),(770,14610298737421724516418),(771,37783433413493434687594525),(772,1966243),(773,8560329705974398599375),(774,1072087508158732360147104243748),(775,3416405),(776,3449173),(778,13208765033582005379170),(779,314474552489270129104798400543),(781,131406069620886),(785,3514721),(786,1035908187637710950),(789,3416421),(790,3449189),(791,3481957),(792,13208413748962578186278),(794,272377942209133271887645114409),(796,3449191),(797,3481959),(799,2941239),(800,1080973868241920017),(801,139652943814862),(802,1040442027324833961),(803,80273342496864),(804,100617260728470),(807,118211594215559),(808,3481969),(809,9039940546092196282568),(810,1860053722890649650),(811,8783169831047500055721520677691433),(812,1121499673590669445),(815,38388007003777839204630584),(816,14429905059),(821,107598382910851808959569961),(823,968384432951337107),(824,1026930674324283433),(829,1031429330310701218),(830,1117012568181407864),(837,76775645059170552631640265),(838,1121499673456427141),(839,756666866315436072),(840,824225259779063860),(841,633901773896676373164203933900),(842,109958746873937),(847,89464347826474012186419205),(853,139104932913353),(854,1080990362527146014),(856,70126220901794977823129734),(858,118209782268051),(865,1153060607593390253),(866,9408924972109151125670),(871,8892371093253386739845),(872,574473699396090096414495113352),(873,14093884491596093440062),(874,13245271212161739063376),(875,80273342496798),(882,9445818460806594502829),(886,76775645027646455489872070),(887,8523422693281852891271),(888,13208440776058035019846),(890,1148557005348479124),(891,4464580473187998277652),(892,1144046262788145329),(893,9408663734191759048854),(894,13208364209366676987945),(895,14430027923),(896,9408924972109419585698),(898,1035953269896061033),(899,14020097521898996146268),(900,74960817064825511073480744),(902,1085494518957596873),(903,210564597743672),(905,8855419053362740609158),(906,77380661380311127124476073),(907,314474553374930038865850195999),(908,1035920281392980052),(909,314470926191642825358326612016),(911,2150128559605231334346751075393563),(912,139654150996065),(913,3166850113202627131669033295454382120826470417),(914,1085495067035377828),(915,1148550411634589886),(916,9933226007),(918,1080989263015518292),(926,1148550411634647238),(929,16912916604),(931,8523422700979843571844),(932,127005875388551),(933,1080990369707925609),(934,8892375591354986168456),(935,1148550411634475177),(936,118207634505824),(937,139102583193686),(938,1040457422434017446),(939,103366241058949),(942,8523247043000847974562),(943,93091900341327161687711773),(945,15827752322189144653844),(946,1693419987928547369),(947,1071983720276877513),(954,1153060609002799277),(955,933438225492831269580582469654),(960,138546787311701),(961,126035128867289459990429732),(963,1153061709319749822),(965,4361215769275373875454511189884982),(967,1720444883154198590),(968,13221675141),(969,1134975282328608853),(970,16712081639),(971,111225344864159682825822285),(972,15237555597070628864038),(973,140200014823574),(974,138003139313814),(976,1116972980930379896),(978,1121506819946389668),(979,77078245493992227595428002),(980,2941281),(987,108202919607636518030991401),(997,69825431593047),(1006,77380587552798586611278025),(1014,51177732271744540592822693277680771078),(1020,8043748802220925706402),(1021,140200551743650),(1028,103366241132677),(1033,7708197100478707265419444872773700),(1035,49186628737656739627865972672712482854),(1037,1148550411030200482),(1046,13422764129),(1047,14362288212),(1048,1753209),(1049,1148550411634221218),(1050,14093884498192558907423),(1051,1932159145617375324),(1052,1720444882952806462),(1053,34156213174254881670037540),(1054,896316943308701845),(1055,3383607),(1056,14093884498192760234015),(1057,3416445),(1058,3121505),(1059,945879886450947027661186392086),(1060,8560284658432313163912),(1061,3383679),(1062,3137917),(1063,38388006882168002063015965),(1064,2576175538829722858170914072559645),(1065,309521886228302930912586989648),(1066,134702322122872),(1067,141303955292256),(1068,13208364209916567396422),(1069,38387564200851427920691238),(1070,9408979022453518598306),(1071,141303955308668),(1073,140204712886453),(1074,16912449657),(1076,111225640025578959729721392),(1077,118210252169394),(1078,141295700902008),(1079,36572293687334791633207316),(1080,140754200109225),(1081,9445552686847001804840),(1082,314474553079768624539298619423),(1083,73753182891143743537709225),(1084,11363739315200122454036),(1086,138000857333908),(1087,1040449725517078678),(1088,16979255381),(1089,999917328266346631),(1090,1035953266741813344),(1091,3121511),(1092,116010624778388),(1093,115154353777909426801123369),(1094,105014904209492),(1095,8855464086055177527368),(1096,14130714927699797540944),(1097,968389381089091734),(1098,100617462005910),(1099,136905573867689),(1100,9445872508951536042172),(1102,1153054008510218409),(1103,7933005284632488460420),(1104,1153060609606779061),(1105,7748722306208515335563014614532116),(1107,117654254420041),(1108,140202431144134),(1109,1117018059497611305),(1111,14020097521897922265141),(1112,1098981675453816980),(1113,1044962122310688903),(1114,3416373),(1115,1153060607593439420),(1116,93091014604860055328464916),(1117,1085495064887853192),(1118,5172633488774476053746941877870742),(1119,9335178530961013309619),(1120,3449209),(1121,3383655),(1122,77078245444448234050519202),(1123,1080995317645107374),(1124,116010759012502),(1125,141299526549654),(1126,314473344153958015459305963568),(1127,2109625644956379683443027552411689),(1128,9408956492909435781240),(1131,36572293687334791498874900),(1132,85838345315539249942134796),(1133,69521167678161807717236870),(1134,1085478022457639048),(1135,936859236700323909),(1136,14020097521897922011165),(1137,9126993941),(1138,117661166739542),(1139,138551887888481),(1140,122060220645559),(1141,77077913371533558110601384),(1142,109963377385526),(1143,38388006895683748747452445),(1144,92365486891048),(1145,1724947384947671100),(1146,109962437861416),(1147,115459795042852448668024887),(1148,68725114380341),(1149,11363464596172743024676),(1150,103915527094324),(1151,15237573608719084118071),(1152,1121496924677243028),(1153,11437260579666835972134),(1155,5192928284428571947153069450952824),(1157,11363937474133482684436),(1158,107598124629397786098835497),(1160,140754200363189),(1161,1071983719068778662),(1162,108202698242201285109932073),(1163,3547447),(1164,16980090932),(1165,118211661512887),(1166,1153061707239350462),(1167,136902688022697),(1168,111225787599528250737033264),(1169,72544072541029182968316036),(1170,279807093712985205293581991984),(1171,118210789040275),(1173,1157552658925797512),(1174,1720444882952634419),(1175,1153061709319880894),(1176,945894393560867997995703713862),(1177,69825498701908),(1178,134702926586006),(1179,732891031327367257607480066056),(1180,118211593625623),(1181,1022421581635739802),(1182,8389402717),(1183,14020088513050473963612),(1184,314474552489270129104999727135),(1185,14020088513050473570349),(1186,16712007861),(1187,122060220711091),(1188,140204444147880),(1189,14093884489946423025695),(1190,9445818464106941358256),(1191,14093884496544566927454),(1192,68725919948885),(1193,13208620918393929523301),(1194,1148555358832672957),(1196,3121509),(1198,38388006967746293205008422),(1199,38388006967746293204910118),(1201,1144046262788087982),(1202,136905574113481),(1204,1103508366972870824),(1205,118209782366374),(1209,9187582030679942570025),(1210,1148536116574019785),(1211,128150748948012475185659933),(1213,16711999717),(1216,1035937873579024425),(1217,9445872513900143747260),(1218,1080990362929848404),(1219,77380661366797577248817318),(1220,13422485589),(1221,124806717800596),(1222,36573843245363831035543574),(1223,1040432131183132807),(1224,17181909173),(1225,1144046255203557417),(1227,14020088513048594579485),(1228,1031423832416747653),(1230,100617462079638),(1231,13208364209916567396390),(1232,8560329696077853819015),(1233,13134550211474074664996),(1234,11437445230550093045801),(1235,140200014946454),(1236,1153061707239112815),(1238,131947032879145),(1240,8781690632659889864870),(1241,1144032516678140054),(1243,1116992766971650089),(1244,107599010140684363212816420),(1245,9298185943824139460677),(1246,111225344855152483302244369),(1247,140204712902846),(1248,118210252169382),(1249,124807321936022),(1250,106692389477358200485765142),(1251,107599010140684363347304516),(1252,1062977070777794597),(1254,1032479775865302696979031826468),(1255,1711436584052031547),(1256,1720444884831576111),(1257,1148557009576886460),(1258,9408979022454189424813),(1259,16712081637),(1260,1711436584051941421),(1261,13208337187768912715823),(1262,139100503318676),(1264,13134568226422474448964),(1265,1153061709319864501),(1267,8781695141208057897161),(1268,9408924972110828986569),(1269,13135104156977221902372),(1271,108312969494662),(1272,9445881521098123239623),(1274,62267206887067865901768840),(1275,105015642783906),(1276,9408884439714182652111),(1277,13135104154777997049892),(1278,17614238560735380225211535125561524228),(1281,77077913371529712034717864),(1282,968389382095954055),(1283,13208332683068297371689),(1284,8449514108801221148808),(1285,886432171444096440866301599782),(1286,9150670547930928717944),(1288,1144052852139499615),(1289,819701865049923605),(1290,92914571714612),(1293,1040449725516660871),(1295,1040453574143320214),(1296,8560316181430479683716),(1297,70126220951332925597876358),(1298,8855482103757322895496),(1299,1044949476249747589),(1300,8560316185279173566662),(1301,77380661420845722727334094),(1302,77380661434356521609445582),(1304,999917328266616967),(1305,8892235963271715520648),(1307,1585381974309847132),(1309,9445881521099398168751),(1310,1144046262788169902),(1313,1116958684795871317),(1314,9408924972110828871878),(1315,1076486768202145926),(1317,16712081609),(1318,314474553079800153585719410768),(1320,15680241429891131244592),(1321,136347495620693),(1323,16643711061),(1326,15975623494759893843988),(1327,17114800372),(1328,1715924790651093072),(1329,141299392217236),(1330,100617260531847),(1332,122060220809399),(1333,11275280424),(1334,140204713033918),(1336,1157562008867946598),(1337,2072825),(1338,136900472963112),(1339,118210789040294),(1340,108203030288100962167349295),(1341,9187550532977523703905),(1342,9003096605238333579428),(1343,139650796011693),(1344,1116958685869645905),(1345,314473646385435442613838397520),(1346,1026875696326549525),(1348,13134590746619634556964),(1349,169882667515960),(1352,9002898420463094104198),(1353,14967087308),(1354,70126184003803232857030790),(1355,1035927981732978822),(1356,113945870671143168243367972),(1358,124809201172684),(1359,9408884439714182586569),(1361,93090424327065744601137181),(1362,140204713033911),(1363,16712106175),(1364,110512261218452),(1365,1026923530653311108),(1367,16711983273),(1368,141303687340182),(1369,2924853),(1371,1148544913002610895),(1372,1121499673456427156),(1374,140754200354985),(1376,9445881516150320914622),(1377,8560329692229227577479),(1378,138003609215111),(1379,11363739317949035880468),(1380,226507516346424),(1381,936859236700815493),(1382,8781695141207319584934),(1383,122060489285767),(1384,136905574113449),(1386,2535581007550171806214197543993397),(1387,7933032307332180639879),(1388,122060489285782),(1389,900766659550552085),(1390,141299526451350),(1391,1130525566690705558),(1392,14093884498193632993367),(1393,1693419987324559401),(1395,1153058405146689608),(1397,14905446626656480772125),(1398,16712081577),(1401,1076464776828543126),(1403,1080995317645164711),(1404,9445872510600199495868),(1406,1080956277666685024),(1407,1148557008704086178),(1408,1080989263015518304),(1409,386578382959305066761281567924922548912145),(1412,5192923329041194570895913798467746),(1414,1085495618804056136),(1415,7416482921626991706247),(1416,77380661434356521609183406),(1417,37783101282012172315336733),(1418,92362802389045),(1423,586817734613034031755032862737),(1425,36573843236356081890598931),(1426,1080990362527146012),(1428,1085487370991116421),(1429,69825431330871),(1430,1040449725517078711),(1432,140204444147862),(1434,109957673050196),(1435,115460348697398782632910958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a625d82b70945 0x1dba0dcc4ab12c9 0x23b43b7420f86e2 0x504107876d0372) (w 0x2244570420f8ed6 0x17bc4c782e684af 0xbb60e78097012a 0x3c4335862f12ed)) (q (w 0xde60578922863f 0x14fc1c4c37d0f99 0xac415744078fde 0x14842b184818882) (w 0xac404084f30802 0x2322245c44112ca 0x4ce1bc82e70266 0x13d428188cb0a39))) (q (q (w 0x2a9a163c2c706d6 0xb1c105820d09ee 0x9740be42c7841e 0x83c05682c682fb) (w 0x73c3ae8658858f 0xde61b8830e85cf 0xb1c1bb84998f5a 0x11cc42844a3841e)) (q (w 0x12d653987e28957 0x1a6435d81b30956 0x10c425183ff0fca 0x83c1638499066a) (w 0x1f5a1ffc40712f6 0x25ec24c83ff06ee 0x1f121ffc2c7041e 0x83a218c7d706e2)))) (q (q (q (w 0x1aac1ff437986f2 0x12742ed85588933 0x18b41ed83cd14f6 0x2734383867f0ce6) (w 0x111c23985250732 0x155c1bc87c10932 0x10c407884270882 0x25ec20382c707fe)) (q (w 0x1f942bf852086f3 0xde416383ff0882 0xde6107830f06e2 0xf3639983710e61) (w 0xb1e163814106f2 0x18243a482e70519 0xd40e7c1cf0a16 0x83c0a0897b058e))) (q (q (w 0x18ac42185ea851b 0xc7c35e42c788e6 0x11cc213828b05cf 0xd7218fc7e70e6a) (w 0x91c16389350c32 0xeec35e884f0466 0x1f5415386df0692 0x13cc3fa8481055e)) (q (w 0x1ebc22089651292 0x1cd40788427063e 0x73e3f381cf006a 0x73c157ca730fe5) (w 0x50410784070f86 0x5063ca828d12f6 0x18bc2ec87631219 0x8cc048897703c6))))) (q (q (q (q (w 0x102a0e7c3a301e2 0x11320f1c4b3056e 0x200a107c05f12f6 0xdc43fa428d92f6) (w 0x1b3218fc7e5058f 0x8443df828b039e 0x20aa146c28d0282 0x2b42146c28d14e6)) (q (w 0xdf43fa435d8a16 0x1ac426c43798f7e 0x1d1c377848b09e6 0x5040f98ad100be) (w 0xc7c1bc835d0882 0x5040f981b90fea 0xde42d1831f06f2 0x61424d431f8fa6))) (q (q (w 0x22e455989b8830b 0x210c409437981e2 0xd21ddc4730c56 0x21142a2402d805a) (w 0x101e2bf8abc87ff 0x202205c94308d5 0x19b44258ae1093a 0xc7c1ae803511c2)) (q (w 0x1f4435c87c1080e 0x10c622187c30a36 0x1eac19a842510a5 0x12743e6852508e6) (w 0x1e541ab87c50916 0x10c4290897b0102 0x146c3e887c3127a 0x11361b884318886)))) (q (q (q (w 0x110c3d6820f0a41 0x10c4226840706fa 0x11361be827c841f 0x10c4235c37304f9) (w 0x7841eb85e68917 0x19e4336859f0caa 0xe8c04882330a82 0xd40e386bd07af)) (q (w 0x1f9c239835d0933 0x14940a084310692 0x111c4bd831f0916 0x101c10787d50a36) (w 0x1be42018154841f 0x1e542bf86ed12c6 0x25ec29089450102 0x2b4427984f50c16))) (q (q (w 0x20d20aac20f0886 0x177c33f81ff1272 0x109456a435d84a6 0x120423987af0516) (w 0x1e542bf87e70fde 0x141c01a81550fe6 0x2514290897b09e6 0x110c218820f15a2)) (q (w 0xf844ac870682ab 0xa34215828b08e6 0x1ebc3f7857f01e2 0x14843f380350e6a) (w 0x5040f981b9128a 0x83e3ca897b02aa 0x13a41ac808914c5 0x19ac1ec80e9006a)))))) (q (q (q (q (q (w 0x19cc308862d0a2e 0x11cc2bf831f0e0e 0x25ec3f387950fde 0x26441738034851b) (w 0x1fbc1458473051a 0x6e43f387350f5e 0x1e544bd814103e6 0xb9e05582ce851b)) (q (w 0x554107840f0519 0x9ec0d7420f92a2 0x119c49b859700a2 0x17142cf82310392) (w 0x145c04680930c66 0x7cc210847306f2 0x10ac078828b038e 0x251424c4051962a))) (q (q (w 0xc7c29289890882 0x1f541a481410afe 0x1e543f78473041e 0x1eba046c97b0fce) (w 0x142c220803500a2 0x1fbc046851d0a42 0x1cd44bd87950fce 0x1460aa81410fd6)) (q (w 0x1f0a046c9910069 0x159a028c2af00a2 0x18bc17b409385ce 0x24c0538566835f) (w 0x7261be87c48127 0xdf436c420f8f62 0x8cc354427b8db6 0xe2413e428d8a72)))) (q (q (q (w 0x212c420827a855f 0x83c15787070cda 0x7cc0dc8051127a 0x25ec3ca81550282) (w 0xa2c0e786c6841f 0x9f439f87fd0f9a 0xd261be805084f7 0x1cbc29c82330d6d)) (q (w 0x23e429c43798f62 0xde41a487c50e62 0x2c5413d81f30372 0x15fc4c880350282) (w 0x1e544bd820f063e 0x1e4c3e8420f82aa 0x6e410788e684f7 0x5540a081f314e6))) (q (q (w 0x29cc22341b980a2 0xdc4028420f8372 0xde60dc87ad0f56 0x109c2d383c904ad) (w 0x1f043e2828d08e6 0xa3212bcb150e62 0xdc439987d710ea 0xc7c58a82570732)) (q (w 0x2042bf8035093a 0xde42208521128a 0x1440aa814104fa 0xd24040c97b0372) (w 0x6e445380508283 0x14610781410102 0xd2040c8b31341 0x22cc16b41419572))))) (q (q (q (q (w 0x241784155856a 0x4c00787128373 0xadc023861a841f 0x95e23989bc808f) (w 0x6e2146c6410d41 0x27c432941b9801e 0x10ea15ac4f10802 0xcbc0d542f18676)) (q (w 0x104449f88530cda 0x14941e7849f08e6 0xf1c36a815c8357 0x11b41a181ab073a) (w 0x11cc2928411079e 0xc444ed840a82bb 0xe4c3788797099e 0x1a0c42186390ca2))) (q (q (w 0xd40ae867f0d02 0x1f0c3e48785123e 0x149402887c70822 0x238435f41ab88e6) (w 0xedc236867f1086 0x1fdc48f80350dc2 0x21c42c180511002 0xc7e0568ab08623)) (q (w 0x2a2437188750ee5 0x17c18f86d101d2 0x14f4339862d00a2 0x13d4292887108e6) (w 0x572197c4590a3e 0x1f6c3ec815d893e 0x212c13a8051065e 0x9f4239853d0cda)))) (q (q (q (w 0xcbe1cc83710a4a 0x94c42d81151255 0xc7c50886e90efa 0x2034223805f0a3e) (w 0x11640288311065e 0x160c13e8aaf0aae 0xa1c2f6431190e2 0x19fc193862b05b6)) (q (w 0x1494208846d1506 0x6a43d2431f88e6 0x6a408a895e865f 0x17c22c87a502ae) (w 0x230c4a981588693 0x2a2441d86290352 0x11cc02f834901d2 0x215c3f3849f0822))) (q (q (w 0xd2622c80510fd2 0x17c0d583af063d 0x1f1c4c287c50fa2 0x21c42c183490622) (w 0x144557827d1496 0x142422e41ab88b2 0xc4602885210a3a 0x9f218fc2a711bd)) (q (w 0xd2639a84c911e2 0x42e085823d03d5 0x1c1a1bcc411138d 0x1cfa0aec15d109a) (w 0xe2639a83490d1e 0xf2c30f80fb0d5d 0x25d451583ab0712 0x264427884f5006a))))))) (q (q (q (q (q (q (w 0x5743a2857f14be 0x1cc41be83990e5e 0x1cec035872b06b6 0x1cdc02887390e6a) (w 0x1cd41e683490e7e 0x1cd42d188f480d7 0x246a035ca7500d6 0x10f4566434984ba)) (q (w 0xe4e1568ad68713 0x5c623b817107b5 0x8741b6804b11b5 0xd21cec0ad14d2) (w 0x7c401a43af8be2 0x74e0e9803483e3 0xf1e236884d11c1 0xf3625389d109a1))) (q (q (w 0x20c21ecc5850ee9 0x42401a43e186b6 0x7ae0f580348213 0xd20f7c1ef0069) (w 0x8dc01a41ed83da 0x8f611e8034846f 0x2620f4c1e90069 0x25401a409983b2)) (q (w 0x25e04b8034812b 0xd2201c50b0069 0x144401a44078a1e 0x40e08180348817) (w 0xd2122c1d90489 0x74401a41e583ca 0x436086803483a3 0x44a087c1d9021d)))) (q (q (q (w 0x79c01a411383b2 0x108642a803483cf 0xd2212c9110069 0x251401a442b9202) (w 0x11064d380348863 0xd2011c0230069 0x262c01a44439332 0x59e0ec8166888f)) (q (w 0xd2233c9dd0069 0x218c01a44819162 0x90e12180348917 0xd224cc68d0069) (w 0x228401a449b9522 0x21e04380348947 0x14ba168c2d10069 0x267401a44ab83b2))) (q (q (w 0x131650480348967 0xd2267c6f50069 0x3f401a423b8476 0x416082803481fb) (w 0x14aa26ac67b0069 0xa0c01a41d983b2 0xa7e14f80348507 0xd226cc91f0069)) (q (w 0x1d0c01a44e9912a 0x141e43e80348a03 0xd2285c8890069 0x20f401a450f8eae) (w 0xbb617680348a23 0xd222ac4550069 0x5ac01a45179012 0x146e4f1803482d7))))) (q (q (q (q (w 0xd2190c3210069 0x125c01a452b8cde 0x8fe11f8034892f 0x1f1a01ac10b0069) (w 0x2a8a085c7cf00a2 0x94c22f452f838e 0x92412785cc8a7b 0x42c985a90146)) (q (w 0x97c13681a68003 0x2c3450682d28147 0x2b2c2df424f8f76 0xbfc2a842d38562) (w 0x2bfc2a8454785fa 0x155c38e882710da 0x6cc49284730a93 0xeac28780928ab3))) (q (q (w 0x3a407882270ab2 0x193442187830a8a 0x1c742a4847309a6 0x158e0d984270992) (w 0x11144d882050ae9 0x13ec1b68a9f0976 0x816158836709fe 0x12ee1d08a6111c1)) (q (w 0x150e4f089590a85 0x159628a85990cb9 0xc7a2c5c70f0da5 0x1cc442c837900be) (w 0x222c19388c30c5a 0x1c1c429866d0ce6 0x149420883f1130a 0x245218fc7cd08e6)))) (q (q (q (w 0x245c46181f709d6 0x10921bcc6670cb6 0x1f3a212c58308b2 0x10962128583905e) (w 0xf842cbca730f9d 0x1d1c081850e87c3 0x92c3c781628b33 0x1294253884b0ca2)) (q (w 0x145438d865b0cc6 0x16643988215135a 0xcec3c287c50e5a 0x1bb20b1c7cd0d2e) (w 0x10e41e88767008e 0x1c0c1588163092e 0x165c48c855703e6 0x1b6c3e183b704a6))) (q (q (w 0x1452023c3e10f82 0x1f140e5885b03ea 0x1334294849705f2 0x230432886230e62) (w 0x1a140d881b30b6a 0x233434386810d06 0x1f1c4c284170da6 0x1ae434b833b008e)) (q (w 0x1b6c3e18253076e 0x1e143e487030b2e 0x8407c40478f9a 0x210c3c183bb045a) (w 0x249430f81b1035a 0x8619d84730a52 0x3e62b6826b0ae9 0x13f456282d1075d)))))) (q (q (q (q (q (w 0x89c0f4416389e2 0x17f442181030a8a 0x133401e864d05a2 0x58c07c849d064a) (w 0xcec3e980210756 0x1f0c49e869702ba 0x1e143e487cd08e6 0x4fc1f8835b0586)) (q (w 0x1f3c20986b90a56 0x2882010c7c509b2 0x40c2fe803d8566 0x840e0845702b6) (w 0xd32010c05f0a56 0x15bc00784dd091a 0x160418583c109ae 0xf2c24e87d3064e))) (q (q (w 0x212c31186fd106a 0x145432d86651186 0x1f0c36d83ab127a 0xacc1b6879d1442) (w 0x1c0c00180ab00aa 0x1cc410a87c50826 0xb0c348876b0042 0x58e52587cf0992)) (q (w 0xdac32d82a70f31 0x104c05383530a2a 0xcc25741ad8f8a 0x230c1168a070dfa) (w 0x197432d80ed1086 0x14540fe87770cce 0x2e449e86b90136 0x17f400b805b0f86)))) (q (q (q (w 0x58c16886db035a 0x104c39882150236 0x1f243e28021079e 0xb0c348876b0f0a) (w 0x292c3e7835b0992 0x61c14f806e8067 0x7a40188447047a 0x3b6086805b053a)) (q (w 0x205c3e286570065 0x196c2e2862b1186 0x46c28a86670cba 0x20b438087c70e32) (w 0x160410a813f0e06 0x63c10d80d882c7 0x5b404789a501c2 0x12e428d87c50c6a))) (q (q (w 0x260c3e386b9093a 0x15e400a892f0912 0x160438187d10a62 0x9e40b182f30f9a) (w 0x22341df83c10f86 0x1f3410a87031036 0xefc2b6408f8fa6 0x18bc07940d98a6e)) (q (w 0x8cc14485d70b2a 0x29cc58a87d10d72 0x161c264827d011a 0x4fc02887c7079e) (w 0x3ce576873108c2 0x58e0e3821303f5 0x1e020c3c2cb06cd 0x95436f418f9102))))) (q (q (q (q (w 0x10044a381ee835b 0x86e11989968363 0x1eda125c11b06f1 0x92c46182471352) (w 0xdf43f842798cb6 0xa7e2c288268513 0x240a0bec57b02f9 0x27c0fd40d181a2)) (q (w 0x3440fd42cb8232 0x11241f240d1838e 0x110217cc299090a 0x1604097430b8bde) (w 0x10641e78452825f 0xe641be815c864b 0x1e243ed87c106f3 0x1f943ea80510fb2))) (q (q (w 0x1f842c387df0afe 0xebc43888e4875f 0x1f843ea8aaf0fae 0x1c6a1d7c7e1096a) (w 0x106c24f833b0366 0xf863a987e28777 0x1f5a1f2c4c90899 0x2343b68509003e)) (q (w 0xf943ef894914be 0x1443ec857f0f82 0x1f841d787330faa 0xf962e78474875f) (w 0x9f21d7c3af07c1 0x12ec19d8337866e 0xf843f086bb0d32 0x1f541d785db0fca)))) (q (q (q (w 0xf2a1f8c7e108aa 0x1a641d08529066e 0x188c2ed87e10d76 0xfc43b688410d0a) (w 0x1f541d787e507c2 0x23cc42043378dba 0xf860e981ec875f 0xf2a1f8c831066d)) (q (w 0x8cc3be444d8f52 0x10e456144538d66 0x11d6119856488c3 0x13e429b82f90b75) (w 0x12262c08a3a85f3 0x932252c0af03e1 0xec09044a7876e 0x486086850e8077))) (q (q (w 0xb36166830d0ff1 0x13fc54e834101c5 0x22a436289e90782 0x12be21e82b11406) (w 0x1ae0358a6b0e81 0x7a225aca7f04e5 0x13b4378451b8206 0x2ac44187ba89db)) (q (w 0xe5e29383968adb 0x1f4a13dc93d04f5 0x1f443b586db106a 0xb7c17483a48af3) (w 0xef403a80d48b2b 0xa844ba85ba81ab 0x1fbc21187ae8543 0xefc15084b90536)))))))) (q (q (q (q (q (q (q (w 0xeac38b87f50ade 0x85429987e70f86 0xee425642a180d6 0xee6239847d077a) (w 0x1c5c28a81970496 0xa9c3fa82530cbe 0x85415081b10ae2 0x25c13a806b0a66)) (q (w 0x140401787e70fd6 0xa8604687f10316 0xe043f78a330f5d 0x1fa42b787f512ba) (w 0x54c08a81250342 0x1fc428083a30542 0x246447e826d04ce 0x142c283808d044e))) (q (q (w 0x1c017802d03d2 0x1dbc35e86df0f86 0x1f9c04b80b9015a 0xef408f85bc8543) (w 0x20d431880bd0182 0x230c42587e9019a 0x19e433682b10b5e 0xa9c1c085410f5e)) (q (w 0xbcc17187f10362 0x1bc04683a30a4a 0x8f413780630a02 0x7a401882271232) (w 0x1b7c3f5801704ea 0x2b43b785570d7a 0xee2031c0970172 0x1c5c0cb811b022e)))) (q (q (q (w 0x14cc10a81fd0cbe 0x1ac12987e70fd6 0x118c24f87ee822f 0x14404687e90b0e) (w 0xe8c29281170fe2 0x1ac12987e704ea 0x14cc10a898c822f 0x29cc0f687f1038a)) (q (w 0x45c28084071232 0x94c031810300d6 0x1dbc04d86bd0dbe 0x1f9c04b80b9015a) (w 0x8fa031c2a10f86 0x1d9208bc4070486 0xb5208fc4731532 0xe043d741979652))) (q (q (w 0xd941df81970363 0x85408f87ef1036 0x1ac3f380070a66 0x8fe2bf808c83fb) (w 0x3a4084810303f9 0xd9416a81b08213 0x1bc180826f0ae2 0x141c018823d04ce)) (q (w 0x8fc3f8810903d2 0x1fd408b85010746 0x1f0c00382a100c6 0x2e4056876f0d7a) (w 0x56c0354031812e 0x2341c087f080c7 0x4343d781e904de 0x1f0c04b803101da))))) (q (q (q (q (w 0x714421835c8063 0x7bc3b7811b0a82 0x144201842b0fd2 0x142c29283810fe2) (w 0xafc05a836a80df 0x9bc2b784bf097a 0xe8c03787f50ff6 0x23f43d785010d7a)) (q (w 0x141c1138919047a 0x8c02d806b0a16 0x1b7c0188053004a 0x1f0c04b8007000a) (w 0x24640f6403187e2 0x7342d64053880e 0x354066806900ce 0x19e433685b50b5e))) (q (q (w 0x1fd429282530a82 0xe141c6876f123a 0x9bc063818b03e2 0x89c11b88fd04ce) (w 0x1be05d87eb0e16 0x21c1a9855709dd 0xfc401886470ea2 0x44455481b08177)) (q (w 0x31a066c1e90ea2 0x1fd406681610b86 0x1bc0f6840b0176 0x1b7c35e869b0746) (w 0x21c3e1875104ea 0x2540e980530a02 0x1be01883f10c8e 0x1fc4046826f0641)))) (q (q (q (w 0xc6018864700de 0x1ac19c81b309a1 0x1f9c2d1844f0f5e 0x1a0c42186510e0e) (w 0x1dbc12983ef0cfe 0xe8c36f84550d36 0x1fd43f7849f0d7a 0x8fc3f48587081e)) (q (w 0x29cc04684310fe6 0x1354252406f80a2 0x125c03582150ede 0x230438385150fce) (w 0x11b433f86811086 0x1ebc159836d0756 0xc00684170702 0x1fc435e83a30156))) (q (q (w 0x1aa05dc4c900de 0x103c237812b042a 0x186c0988253081a 0x26cc1d584ff0ede) (w 0x159c50d82bb0266 0x2c26480bb0fd2 0x1fc40558003001a 0x2ee2ab86df00de)) (q (w 0xe4c16c84490549 0xe043d78055019b 0x1fbc00189b30632 0x2ac1b682e30f86) (w 0xf8c15240d58aae 0xc18c839305b2 0x42602a80ab06da 0x1bc3f880bb01a9)))))) (q (q (q (q (q (w 0xacc0d840bb8f86 0x1bc3f880bb01ab 0x2a4c25140bb8f86 0x45e1b6879d05c6) (w 0x1fc40adc1b10f85 0x7f61528392839b 0x1fa424e87671366 0xeac00186d30abe)) (q (w 0x2ac159836d05c6 0xe4c4fa42a18aae 0xacc0018105054a 0x2bf4571410580aa) (w 0x1a04460810500d6 0x7c43b782530542 0xb8c2c2826b0fde 0x734159836d022e))) (q (q (w 0x2ac2ab80bb0a02 0x1b7c3e1806f0fe2 0x122c18389d28177 0xbfc16a42a19232) (w 0x14d40a442bb860a 0x199c3f385c508c2 0x8540d98515023e 0x27642dc85ce823f)) (q (w 0x134c26688ff0cea 0xf6c32686290c5e 0x1fa41e784730f06 0x1ac26287470fce) (w 0xc9c1a087ef023e 0xc006827505aa 0xbcc3e1806f0fe2 0x47e02a82fb081e)))) (q (q (q (w 0x26e43f489e90fdd 0x1f9c309862f1346 0x47c14383e306b2 0x13fc1a387c301d2) (w 0x22427a82a10a02 0x15417d840f0172 0x2c1b683c10372 0x47e055836b0b86)) (q (w 0x15bc0d081a50099 0x52647e826f04ce 0x3402a811f03d6 0xe8c281879d0d36) (w 0xf040dc82a10a02 0x13d42e1800b06da 0x2ec3fa80ab06d6 0x52208fc6bd0f86))) (q (q (w 0x3428581eb016e 0x6c20a4c50309ea 0x1f0c03787f1023e 0x6e620382a0823f) (w 0xc2c3b780d5023d 0x1fc400180bb0fea 0x1f0c1f8803100de 0x1be283856e8063)) (q (w 0x2ee27a850303d9 0x28ea06ac37f0f8d 0x7a428388fd04ce 0x35408d814d01d2) (w 0x17142c084af0556 0x1ac10a85150cce 0x47c1bf89ac823f 0x20b4035804f016e))))) (q (q (q (q (w 0x21040d98688823f 0x53616189930a7e 0x196c42588410e41 0xdfc36d41ed8a2a) (w 0x212c0a681ed0543 0x47c10a85150cb6 0xc403583f1105a 0x180c42086d6823f)) (q (w 0x203c42086e2829b 0x21a0a6c14d01b6 0x21fc11b8625018e 0x2dc2e1850b03d2) (w 0x16c02a814d016a 0x212c0a780e9105a 0x145433385c50cb6 0x1ac027821502a2))) (q (q (w 0x13e01883f1023e 0xfac24280270545 0x260420583d114fa 0x10cc29f840f0ce2) (w 0xa145114027885e 0x7ba08fc0db0562 0x1894205809503a6 0x16c02a811f0e0a)) (q (w 0x1ac20f840f004e 0x47c1bf8718804f 0x9c012840f00aa 0xf444598060823f) (w 0x9408f86711302 0x7cc027840f004e 0x9e035803107e2 0x182027c3830ed1)))) (q (q (q (w 0x7c44fb823d0046 0x1860278661015a 0x2ac01f84e9009d 0xdfc3b5403f80c2) (w 0x7c412d878a809f 0x13c33080ad09d2 0x9c01f805b00aa 0x2882013c03107e2)) (q (w 0x25c28882ed08b6 0x1a4405c84d50992 0x144c33080ad03e2 0x145a01fc3f10586) (w 0xdfc0194061847a 0x47e04b80ed01aa 0x1a5c4d682570f89 0x1ac29f837f029b))) (q (q (w 0x54628a86630ca2 0x25c0768705023e 0xfc027806b042a 0xc416183f1004e) (w 0x2ac05380310afa 0xec4167411f87e2 0x1ac422341ed84fe 0x5420f7c2b11446)) (q (w 0x3b40f7840f087a 0x2ac08f81ed012e 0x13c10a82c3014e 0xfc40188027007e) (w 0xea4294411f80d6 0x1c344d941518eca 0x1a5c0a8853f095e 0xdb427f83ab06fe))))))) (q (q (q (q (q (q (w 0x85416182b110fe 0x20dc16c41ef80d6 0xdb422486650756 0x1c6415980330a2a) (w 0x2e449e82d10f8e 0xcc0a8853e8067 0xdb41d5837f0d2e 0x24f40f782ab113e)) (q (w 0x47c05c8097012a 0xb0c01f804f042a 0x9c035803107e2 0xce0568440804f) (w 0x9e01880271059 0x45a01fc6950519 0x144405681f104d6 0x17ec20389190902))) (q (q (w 0x47e1bf8030822f 0x14a0a8c9f703e1 0x7c20e9c09503a6 0x20b401841ef89aa) (w 0x46c1c487c683e3 0x9940bb85a10346 0xf9c139823b0a2a 0x854023858502d6)) (q (w 0x1b6c3b583b704a6 0x1f4c2fd806b022e 0xf9c3e2416b9232 0x5ac3b58429008e) (w 0x1f4c2fd806b022e 0xc41f881f11232 0x11e08f80270a02 0xd3408fc0610125)))) (q (q (q (w 0x83c549847f0f0e 0x15ec24581b90b2a 0x14042fd80470486 0x2b62013c3f1004e) (w 0x2cc2ca820f1526 0x11e267848b0372 0x1f1a0b5c3bf0189 0x1d1c010c37f0042)) (q (w 0xb3a0bbc609098a 0x68e2958aa9012e 0x17c1a6806102ed 0x7c60238501105a) (w 0x5de02f809702ed 0x9bc136858f0add 0x40c28d850711fa 0x5dc55480ab059e))) (q (q (w 0x20b4295805f03e2 0x11e30480470a02 0x1314081889f1441 0x17c22b85dd1176) (w 0x20b40f8c2c30a56 0x9c1f8804704af 0x95c1f840478062 0x2aa212bc031004e)) (q (w 0xdb2132c51b05ce 0xb3c44f810505c6 0x182413280970166 0x20b4059c1d31232) (w 0x8dc3228020820b 0x13140bb8265047a 0x1404416852b00be 0x11c12b8609020a))))) (q (q (q (q (w 0x8601883f1004e 0xedc38388450a51 0x1ffc280827b0d46 0x2cc29f88290dce) (w 0xb0c26c805f098a 0x5743d940278c12 0x1ed43df87b100a2 0x29343e340478f76)) (q (w 0x72419a847306fa 0x2ce218840f00a2 0x234059837d06ad 0x4161be87ce8167) (w 0x9c13a80470166 0x2ce1f880310042 0x8405982af1041 0xdf43dd40b38062))) (q (q (w 0x2abc0bbc7cf02bb 0xc401080270166 0x29cc0bb40b387e2 0x8401380b30a02) (w 0x1f3a013c3f10062 0x9ec53980b39486 0x9e0188021004e 0x9c0f8828302ed)) (q (w 0x9e018802107e2 0x5de0ff863f1229 0x72638e83e702b9 0x202c1e884390261) (w 0x1eec2b683bb113e 0x1a8c3bd828904a6 0x1c7437383b7022e 0x208409081d30f42)))) (q (q (q (w 0xc441487cf0392 0xfc43ff802700d6 0x2b40f741178042 0x1b9c17886a28263) (w 0x4c43bd88291042 0x1f3c28083990e3a 0x74e04a83e08393 0xc9c224889f05b1)) (q (w 0x1b9c1be843b0f76 0x1c74098877b016e 0x74c3e781210732 0x15405c41ef8816) (w 0x2ac0f7837d0f76 0x14040e481d30f42 0xfc409087cf022e 0x1ffc20588290062))) (q (q (w 0xebc37341178042 0x140436483a10a4a 0x1dec08b82271232 0xc41f887ff0262) (w 0x45e01088290e3a 0x1b9c05688410ef5 0x12ca098c05b0172 0x1b9c420877b015a)) (q (w 0xe842a0866d1096 0x1c7411388fd0d92 0x8d40e541c98a4a 0x1dec2a0833104a6) (w 0x210c31183cb0d46 0x1b2404d80ad0b6a 0x2e4343867f0d0a 0xedc1be87bb0262)))))) (q (q (q (q (q (w 0x8c3e783990dce 0xfc413a85250392 0x25c01088150062 0x30403a89fc8263) (w 0x35c1e58119017a 0x16d431181ff01a6 0x2f63438685122e 0xa9c207811b02ed)) (q (w 0xcec16a82db095a 0x34e193832b0662 0x50c0a2806700f5 0x16d42d281ff00e2) (w 0xf2c31389c5122e 0x15743c784e301a6 0x1a8c1cd80bd1296 0x9d405c86c90136))) (q (q (w 0x1f3c02981c5102a 0x1dec3738253076e 0x1f3c0c5815d08ce 0x8ec24d802302da) (w 0x4c428084211232 0xc00b809700c2 0x8438e806b0062 0x227c1b5405387aa)) (q (w 0x1e84055871d0f76 0x13d428181ea80e3 0x7a404a837d00e2 0x841f887cf0062) (w 0xb8c08489b280f7 0xdf43dd856d113e 0xc404a87a10156 0x14c1f887cf0e3a)))) (q (q (q (w 0x9c08b80211052 0x29c05587a0817b 0x29c05e80b8814f 0x20a4029807b07e2) (w 0x2f608b80270042 0x1e841a98893010d 0x2f41be87bb00aa 0x29c03d811102c2)) (q (w 0xfc441480530f9e 0xc4013811707aa 0x2104373407b8042 0x15043bd866d1096) (w 0x8f428081510a4a 0x1c7403d82271232 0x14c3e78a43014e 0x9c08b83f11052))) (q (q (w 0x1efa029c0310042 0x15e41be88ed11ee 0x9ec1e5861d1096 0x744112407b807e) (w 0x2e4281808a817b 0x22e21880510282 0x1140d3803502d9 0x13040628503017a)) (q (w 0x1240ca8ac506da 0x1ec1d582b9159e 0x14415584030b46 0x9c422a8a730a02) (w 0xc8416780ab04d6 0x116046826f0b0e 0x1264d982e303f9 0x11422e889f06da))))) (q (q (q (q (w 0x9bc19082cf0156 0x161c02882ab0862 0xd1416a4045811a 0xb3203dc36505c6) (w 0x30c03d8947071e 0x74422e84950302 0x8c04584fd0a06 0x10c424c81210a1e)) (q (w 0x18400280510556 0x29cc01683a7012e 0x114137808d0b0e 0xfc40138053011a) (w 0x291c2ba40278062 0x3b422184fd128e 0x2552016c0970006 0x18b454480e90a0e))) (q (q (w 0x1ffc23985450ce6 0x14041138097005a 0x208440587fb1232 0x8fc11e871d1036) (w 0xda427d8954805b 0x8f43fd802d014e 0x8fc36483a10e3a 0x1eea016c9190a02)) (q (w 0xc5415482a7161e 0x151427181c300ea 0x187442188c30a82 0x9d419d85290c3e) (w 0x12e441040458742 0x6840d286a3008a 0x28a022c18b093a 0x1e74327889f05ca)))) (q (q (q (w 0x9bc022856f09f6 0x23f411380a705c2 0x1fec36489190a02 0xeac405871d047a) (w 0x21c11f86e711a2 0xb41df8237018e 0x16c2858164808b 0x25c00180b9004a)) (q (w 0x106c0d98a5080a7 0xcec294806b0c42 0x12e40d0882102a6 0xe84283856f093a) (w 0x14142b480a280eb 0x79c0f2813b07a6 0x1dc03a8103021a 0x2d4137826d0d46))) (q (q (w 0xc04b805306c2 0xb41d583c1008a 0x140447e80331016 0x8f43fd86c91232) (w 0x1562016c23f0e3a 0xaec16a8821064e 0x1ffc1be87bb049e 0xe9c017806b081e)) (q (w 0x49420284430f9e 0x261c27c84fd0a0e 0x1fec13786a30ade 0x140436483a1047a) (w 0x23f401684bd1232 0x23441df83ab0e3a 0xd9405a8097047e 0x9bc012806e808b))))))))) (q (q (q (q (q (q (q (q (w 0x1fec04b80450172 0x23f401684bd047a 0x15ba022c23f0e3a 0xb8450d826f09f6) (w 0x31c0438045014e 0x1fec11b83bf11a2 0x23f401684bd047a 0x15ca022c23f0e3a)) (q (w 0xb425e804504de 0x1c7411e87fb11fa 0xfc40138031047e 0x2274088402d8042) (w 0x31c205816104b2 0x1162c0808703a6 0xe441cc848b0a01 0x1fec08f8a2c80a7))) (q (q (w 0x90c483859511a2 0x1084436848b0372 0x8fc38e85570a02 0x4dc2b187fe80df) (w 0xd419d804d00d6 0x140c351807901fa 0x1c402a889f0576 0xf0446881050f76)) (q (w 0x14ec1d38033006b 0x1f3c029806f1042 0x1e84053825f0062 0x8fc38e87fb00c2) (w 0x74c01083f1004e 0x4142b6404d805a 0x1843d0804d00eb 0x9c11f871d0ff6)))) (q (q (q (w 0x74c1f880310042 0x1d43d0404d805a 0x1e8401a81d300c2 0xcc0af8061014e) (w 0x208429d83a70e3a 0x8fc3e7805300de 0xc41f88021004e 0x52a01ac02d03a6)) (q (w 0xa5c08d81b30036 0x21dc2f9880b00d6 0x1ffc143859108c2 0x27341ac822d08f6) (w 0x62c2e2860f1086 0x14a40b686270c3e 0x103c05e80e90112 0x13fc0a480b90d46))) (q (q (w 0xaec17d84fb068e 0x1eec0388055113e 0xcc3bd871d102a 0x5ac1d5806f0d92) (w 0xb43e7805303a6 0x8446882f30062 0x2ac0018027047e 0x134410837d07e2)) (q (w 0x8fc01887cf006a 0x28da00dc021004e 0x109c4e6830d0c3e 0x1ffc24a80e900d6) (w 0x143c28d8029005e 0x6c17080970242 0xe9c38e83ab11a2 0x14c03788210a76))))) (q (q (q (q (w 0x84013823f0f9e 0xb40e9803107e2 0x17dc351401b806a 0x109c23989cd0c9a) (w 0x146c3ff80e900d6 0xa604b81210a1e 0x6c3d0837d0ad9 0x1bc410802903a6)) (q (w 0x8fc018802d0f9e 0x6e1f88021004e 0x21c0f48aab018d 0x1c415981a3012a) (w 0x102c1b5837d0f76 0x29c2e1801b09ea 0x1f3c03788210052 0x84013802d047e))) (q (q (w 0x11200dc3f10062 0x8fc05387a10b86 0xefc1b281968053 0xdf440d80b90f76) (w 0xa40308023005e 0x8fc38e87cf03d2 0x25c04a87a08047 0x15aa011c23f0046)) (q (w 0xb6423282bb09ae 0x227c50684fb11a2 0x1c743dd80710ada 0x170c001800b0b02) (w 0xdf403885030156 0x170c0628003016e 0x1f3c011800b0156 0x8fc00d8031005a)))) (q (q (q (w 0x2e01083f1004e 0x2e402080bb06d5 0x6c01180ab0016 0xc40108027005a) (w 0x46c2b0400b87e2 0x8616387d28037 0x160a011c8310fe1 0xa6005802786b6)) (q (w 0x1daa00dc41b0035 0x6e00d876f06e2 0x6c36f83710db5 0x29cc28084550042) (w 0x9a00dc00b047e 0x6c010c00b14ae 0x9f4529401b80d6 0x9e1ba800b0586))) (q (q (w 0x9f42c1801b0016 0xb0c005835b0036 0xb0c13e80288037 0x2a013c00b004e) (w 0x1f4a014c01b142a 0x9c264823f063e 0x125c3e287c304f6 0xa42128501023a)) (q (w 0x160c00d800b06b6 0x6e005835b0052 0x9e00587c3166a 0x2c013801b1311) (w 0x9e1b887e88037 0x8402887c70016 0x144013400b8036 0x11cc070876e8037)))))) (q (q (q (q (q (w 0x25243f3801b0016 0x2b9c52f850900d6 0xdcc1b8827d0afe 0x861b886bc8037) (w 0x19b442587cb08d9 0x8400585250436 0x6c3fa80510fd2 0x1fa200dc37108d6)) (q (w 0xe64023402180a2 0x144c2ab81ab0f5e 0x149c03e83e4804f 0x3d41eb88c311fe) (w 0x1cc1aa82910cda 0x1e9c11983df0a8a 0x10442788adb0d6e 0x223c1cc8a5f079e))) (q (q (w 0x1ebc3d987bf0f62 0x71c26480510556 0x9f455780270016 0x1512014c2750036) (w 0x2a2431786750c02 0x1b441cc847301d2 0x29c427a87f51006 0x21c402f88970afe)) (q (w 0x2abc005805108b2 0xa4289801b066e 0x9d458a8aaf004e 0x7cc13e801b0016) (w 0x3a430081da805b 0x29c427a88030da2 0x21c402f88970afe 0x2abc013802908b2)))) (q (q (q (w 0xcdc028800b04ea 0x7cc13e85130036 0x3440654027805a 0x174c2ef80298b3a) (w 0x1afc542823301f6 0x7c3f386e10732 0x2c4c3fb401f8236 0x7e2d1801f0d82)) (q (w 0xc42018c0510016 0x132401887bf0afe 0x9c035802d04fa 0x46c4a086d88063) (w 0x14400587af0f66 0x1ac018801f00d6 0x9f4028800b004e 0x149410d401f805a))) (q (q (w 0x8cc0488072804f 0xc61db84ba805b 0x2b401f8b310f7e 0x1da43d786b70db2) (w 0xce13e84c90016 0x19b419d84a90d39 0x1afa01ac0270976 0x1fa201fc6c109da)) (q (w 0x9c01a866d0952 0x4541b582a7007e 0x9ac207820d1236 0xe7428e851f0756) (w 0x2c29281ab12d2 0xcc2d1827d00a2 0x6c19b80ad003e 0xcbc4de40358a26))))) (q (q (q (q (w 0x3a4078865100d6 0x8cc2a2802d0cea 0x1b3423984110732 0x203c40186a70fea) (w 0x2c0568b31006a 0xcc2d1827d00a2 0x144c00d8337003e 0x3c42bf8872805b)) (q (w 0x284c1bc80730efe 0x1dcc3b8876f08a6 0xc7401985a3005a 0x2c13a827d003e) (w 0x6c19b853b00a2 0xb61be801f8a26 0x1fba019c57f0fe9 0x1fa435e87e7064a))) (q (q (w 0x142400f80510016 0xd601680330a3a 0xa2c01fc1cf0d79 0x2c3b787e7162a) (w 0x25a40358509003e 0x1474028803515da 0x6c19b802d0066 0x2c5401f40338a26)) (q (w 0xa2c576806b0016 0x2bb44b4876f003e 0xcdc2c3851d00a2 0x275c3f385130036) (w 0x1fba00dc01f06fa 0x1af200dc01b005a 0x11b433f8843004e 0x8400d80330016)))) (q (q (q (w 0xf345814035805a 0x19d42d7884b0ca2 0x9c19c86790cda 0x1fac34d82330746) (w 0xd41de86bd0626 0x1064292800b04ea 0xb4010801f0036 0x6e01686df0066)) (q (w 0x138c3be841107e9 0x253c4a58801048e 0x230c42585a30da6 0x1a94294861d11ce) (w 0x127c13d86e91422 0x1fcc028880d0aae 0x144c0c7833714e6 0x25cc149401f8036))) (q (q (w 0x2c03589490efa 0x14244008051101a 0x8600d8a7314be 0x244010845911cd) (w 0x14843f9800b0d96 0x29cc00f882b10be 0x230c03f401f8036 0x25cc3be86330c52)) (q (w 0x1ac4b488010b12 0x2bb44eb89bb0a3a 0x9f441182c30b0e 0x29cc4068819003e) (w 0x2c00d818f066e 0x1f4200dc51300a2 0x1daa00fc01b14e6 0x1f3400d830f01e6))))))) (q (q (q (q (q (q (w 0x250436d40218036 0x2c5400f83570f86 0x2abc035811b0016 0xc3c3b585130216) (w 0xb6284851d0036 0x1eac1bb801b0f85 0x11cc070806b10e2 0xc3c3b5801f0042)) (q (w 0x42c01687c50016 0xf2a019c01b0a26 0x1ae41d5823307fe 0x14ec02882b504f6) (w 0xcd401983370a3a 0x38403588710f56 0xc3c3b5801f08e6 0x42c01687c50016))) (q (q (w 0xce010801b0a26 0x1f4c29283b71505 0x1eac20883350066 0x38403588710db6) (w 0x1dac00f802108e6 0xb43e2800b061e 0x1f0c00d85130216 0x24cc54140338036)) (q (w 0x11cc20887ab066a 0x42c01687c50042 0xd5c29287c30a26 0xd600f801b0066) (w 0xd5c01a82c30355 0x11cc070806b0066 0x1dac010802d0f8a 0x144c005810b061e)))) (q (q (q (w 0x151200dc01f0036 0xa200fc2330742 0x862e885d9107e 0x1fca014c15700d5) (w 0x2374035402d89c2 0xd6c06d81ec8067 0x20cc18b84de806b 0x160439e84b1057a)) (q (w 0xe043e1403f886a 0x10da020c0510fe2 0x1161e089f909f2 0x1d3c21f82ff0b76) (w 0x36438588330e2a 0x1032023c4b10b02 0x97427c836f070e 0x1c9c21b85b704be))) (q (q (w 0x160425883c1056e 0x1c0402087ae809b 0x11c06c804d0b76 0x10638585810962) (w 0x1f54028837b0fe1 0x3c44f540478082 0x1c94035853308d2 0x2c22f85df0c56)) (q (w 0x10f426d84710306 0x12c41ea80470f5e 0x91c38588330b02 0x97c02887f1069a) (w 0x1043ea86df0142 0x23aa023c25d0ede 0x97402387e70896 0x1443f8870b04be))))) (q (q (q (q (w 0xfc54f82f8808f 0x13c4020870b086a 0x12c4023856f09f2 0x614139403f8b02) (w 0x20cc16f831909ba 0x11c39380590e16 0xfc02085810962 0x15bc29b87270786)) (q (w 0x1042c084b1008e 0x1fa43aa87ae807f 0x1fbc20b842d1602 0x11e17d85ba8083) (w 0x13fc1c583fd0e1a 0x2b8a026c43d0e16 0x23bc36440538cba 0x2c1db801b04a6))) (q (q (w 0x9dc078821880b3 0x7740f083590bd2 0x304496883905ba 0x2364065825500ca) (w 0x16bc42586110e46 0x19cc198832b0b3e 0x8cc25d86790cda 0xa2435186c911c2)) (q (w 0x205413a839900b2 0x2c04483b70036 0xf143218af880b3 0x1be298830280c3) (w 0x1c61df83c1041d 0x2a03ac45700d5 0x39c1f340778626 0x1ee1e0820480f3)))) (q (q (q (w 0x122203ec25f025d 0x14340ba407f84be 0x22e29885c8810f 0x139a046c2110525) (w 0x1824049409581ca 0x25e10888ce8127 0x4b2050c0af0265 0xb2416640a38872)) (q (w 0x613a8000815f 0x1aa05ac1bb00d5 0x3fc03540bb837a 0x30e0da806a817b) (w 0x1aa063c1c100d5 0x10fc03540d188a2 0x35e222806a81a7 0x1aa070c1b700d5))) (q (q (w 0x15c035405f80be 0x396091806a80af 0x1aa073c12500d5 0x4a403540ed8256) (w 0x3f6080806a81e7 0x1aa07fc10700d5 0x49c035405d80ba 0x40e0a9806a8203)) (q (w 0x4d2035c15900d5 0x4fc09c4107827e 0x42e09f810e8213 0x1aa086c13f08b5) (w 0x85c005410f818e 0x45e02f82d68223 0x46602f807505ad 0x191a05bc0b700c5)))))) (q (q (q (q (q (w 0x6c3d0411d8afa 0x3fc140411d823a 0x47e0f986b50052 0xa410380bd13ed) (w 0x48e080811c8243 0x1e6c28c84fd1179 0x3840b641259236 0x18f449840bb8176)) (q (w 0xca41da40e18d0a 0x17c03a82d8824f 0x138c30a836c8253 0x162c2ad809b0756) (w 0x199c48b825308be 0x145432d884b1186 0x2c4106412b893e 0xc6c51340b18202))) (q (q (w 0x3b401a82b10d16 0x10402f87e90ece 0x103c21784171602 0x289c08e40418992) (w 0xf44345831b0102 0x20615887670872 0x1d4404980490c8d 0x12606d80810562)) (q (w 0x4b618c879105a5 0x1dba097c2b106da 0x4c604d80ad0a7a 0x1dbc41f82131591) (w 0x122099c0ad0262 0x10409989b3025e 0x12615885570fde 0x101407384f3051d)))) (q (q (q (w 0x157c214849d0712 0x157429287f30266 0xeac32182530d0e 0xd9c3f3876f122e) (w 0xd4414e80ad0262 0xcfc59482d71366 0x1c2c2ab86cf00b6 0x4be024843d0562)) (q (w 0x1d4443f804d0acd 0xac406d8049025e 0xcfc06640498e16 0xdac4d9864707fa) (w 0x1363a8870b0dfe 0x132066c51303b1 0x181c35e404d85c6 0x190c2aa87f30a4a))) (q (q (w 0xa743a8836d0f3a 0x155c0948119067e 0x107c06f412f8f86 0x1fa41098253025e) (w 0xff41ee40df8092 0x2b4493836b1366 0x155c22480df0ede 0x98c08440df8e16)) (q (w 0x36c0eb86b50412 0x16c02f8055023a 0x11a02ac0ad0172 0x1ddc28a412f9152) (w 0x1dbc20f82150236 0xac404d80ad0fd2 0x4ce45485c3054e 0x1fc209ac24b0a29))))) (q (q (q (q (w 0xf041b641378036 0x170c38587f90b76 0x1fbc39e87e68273 0x1443f8842f0852) (w 0x197407d800a8277 0x2cb209fc2150a2a 0x4fc3b781418692 0xac409d80510fe2)) (q (w 0xd2c2a382d28277 0x1fcc2bd803f15fe 0x4cc03d85bb0276 0x1fc441883810f5e) (w 0x1f0c35e870b00a2 0x14c175806e80a3 0x85420f857b0a1a 0x4fc3f94053838e))) (q (q (w 0x2343f3841f00a6 0x1d7a029c00b0122 0x58c3f985df116a 0x4e42dd809b0bf2) (w 0x2343f380530e16 0x1ebc099800b0122 0x11d2029c7e90236 0x68455287f30746)) (q (w 0x85c02a84ab0212 0x2b4005879b0122 0x107c3d780530ede 0x1f0c35e88310702) (w 0x15d2028c0510fd2 0x245424e84eb0072 0x46c41f88c30f6e 0x14602881368073)))) (q (q (q (w 0x1e6a029c1a90205 0x8a054c0a90202 0x2ac09c40238036 0xd3412f813d0dca) (w 0xfc00d87f104ba 0xacc09e41338b02 0x88c2dd886b05f6 0x59c40d8245077e)) (q (w 0x4cc139801502fe 0x1d425b806b00c6 0xfc005870b00be 0x4f201fc581018e) (w 0xfc0ad41338c9e 0x8c00d87f100a2 0x14402f815a807f 0x4ba09bc01b0fe2))) (q (q (w 0xe043d780d70562 0x1fc40288ab70f86 0x4be09b80230036 0x35c158807b008d) (w 0xd443e183810f5e 0x6c3f88051025e 0x3e2023c1370046 0x4e42dd83610636)) (q (w 0xd4427d82fb05b2 0xac13880b6825f 0x227c1af80b91456 0x1c2c0978363055a) (w 0x40a097c35309f6 0xac07c827115ee 0x227c1af80b91456 0xd4c27d8363055a)))))))) (q (q (q (q (q (w 0x1fcc1d1801c81f3 0x14642a5876f0277 0x6c3f8800b0f1a 0x4fe28184f509f6) (w 0x1dbc515857b0059 0x105c00580ad06c2 0x6c3f887ef0fd2 0x15ec07b402d89f6)) (q (w 0xdb409f83a705fa 0x1fbc2dd82bb005a 0x1af43e180910fd2 0x1c2c07c83510016) (w 0x4ec2bd8692805b 0x165409c80ad0ede 0x4bc068802d05be 0x1af43c684fb09ea))) (q (q (w 0x1fbc00d87f10016 0x1512016c7c30fd2 0x1f9c2388631110e 0x1b403180d1015e) (w 0x21404a8099016a 0x45407282a703ae 0x170c09c836b0a32 0x2b402a80a90f36)) (q (w 0x8cc1d186f70ede 0x105c38587f3074e 0x1f0c048801b0fe2 0x64a036c00b0d7a) (w 0x20c32a88d7043e 0x2a241aa809b08ee 0x20fc317834f0172 0x175c1e780170056)))) (q (q (q (w 0x2b1c3f381130ba2 0x3a40688213038e 0x2704081806b0ede 0x67406181a1044e) (w 0x1e341a68b1114da 0x24420b86df0fd6 0x14c44ba800b0d7a 0x1ebc016806d0af6)) (q (w 0x6c3f887c30702 0x1fbc09b80470fd2 0x5e0288023007e 0x1dbc43c82131515) (w 0xc240c4825d01d2 0x1b0c12084931622 0x16ec00b815f016a 0x25d4036857b08fe))) (q (q (w 0x2441c087af005a 0x2c02886bd0f86 0x1fa420b81370046 0x1fc401f87ef008e) (w 0x6c0e640178036 0x8c02486de8047 0x1fc400b87f50016 0x4ac36f402d8036)) (q (w 0x2c109802d0fd2 0x1fbc01180410fea 0xfe00b801b0fe2 0x2cdc1d581151415) (w 0x127c461884b0bfe 0x454068811e808f 0x1c2c37883fb0fce 0x1242028c05f093e))))) (q (q (q (w 0x246c2ca809504d6 0x26cc07282e309ea 0x29dc1b6879d06d6 0xccc196406d815a) (w 0x13dc2a98471099a 0xe1412381ad0412 0xf142af8523049a 0x1fac3c683ab0c86)) (q (w 0x1532041c7f30fea 0x13d413587f90926 0x29a44748ad909f6 0x25411c816f0106) (w 0x18ec3418b3701ca 0x1b415382ad00a2 0x85c02f80b90956 0x196c01385150fe6))) (q (w 0x127c023866d0c96 0x1b7c34d80490fd2 0xfc3b780ad0d7a 0x1fbc01180410f86) (w 0x6c3f8800b0e16 0x13c0170fea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150148362716445149295238034014212),(4,119860593524869),(5,52),(7,119860593524871),(9,119860593524883),(10,1148557009375174818),(11,2089056),(13,249),(14,20771641885506934479092479140827562013),(15,14020088505352818434077),(16,51343297467445643249689348427890270228),(17,1638496),(19,16107888736),(20,1044926384022028328),(22,15503908960),(24,38388006895676051561898013),(25,1085478022256066600),(26,8523364146483743998084),(27,7261870192367526728186649626689543),(28,68626567915882331977682571984680443945),(29,262464748901864310168371920935),(30,70126110221330533619654788),(33,9372085500763611988040),(34,9408924972660920344783),(35,1022603458964712334133191049319),(38,628946385965821202365083058272),(39,100063679094838),(41,747687707224186920),(42,1148536115969843348),(43,110510113611816),(44,45037172816655589613150239),(46,110510113595432),(47,13490004008),(48,77380624540870572743704764),(49,1044931881580167208),(53,1044931881714384936),(55,9445881522748867059900),(56,1148549861341847756),(57,309519165776233357734404456468),(58,132506789158952),(59,6443147285),(60,1139543212245459132),(61,1148544913002586313),(62,140203907317935),(63,140204511731887),(64,76775645023141755612635282),(66,896314743211597958),(67,9335137995816192155848),(69,1148557008570138786),(70,31133566480215799031472148),(71,532366205352081450969143369769),(73,1080990919061856388),(74,100616992293014),(75,257522661737839316826474324009),(76,81923415244853),(80,72544072541014339292790897),(81,623995533130305763731834478725),(82,17114259603),(83,1117010915222388856),(84,140200014569512),(88,968378385771323432),(89,136347495702621),(90,11879686184),(91,1044931881580273704),(93,1085469776657268776),(94,95118829854760),(97,11879702568),(99,16174686248),(102,3691713021208388999742394338811945),(104,128108474212392),(105,132506789404712),(106,126451958202465),(107,128108608430120),(108,1153061708313092311),(109,127008023060627),(110,77380624486820780614983845),(111,40047638577194799624386101802697138207),(112,129359748680723983330164806),(113,70126220901799928511668391),(114,100617059360808),(115,127005338427432),(118,127004801294376),(121,127005875298344),(123,5192923323600253524790751226568840),(124,42374010713466475469221142201294192680),(125,15385147554160190070813),(126,125905692565544),(127,125905155432488),(128,100616522227752),(129,792724804889280552),(130,136347495702601),(131,819750800901324841),(132,1035923583015108649),(133,774709854475821097),(134,9150666052579048063017),(135,1085495064686297128),(136,8120639529),(137,1026915284114505781),(139,1044945627757707304),(140,1085478024404041768),(142,9798992004),(144,574459493152452393686250070056),(145,824250550828695592),(146,77077544396111991228784790),(147,12987016787981905813535),(148,1085481872896081960),(149,35725578552354923345286464728943992863),(150,594281042551281521393707171973),(152,767587809691228790695454482463),(153,8486470663287214555303),(154,299612925378716572130832998441),(158,1035927981531652230),(160,1148544913002537143),(163,77380144821912175702892706),(166,7464521014276055611560769406795817),(167,89464975227449398050234376),(170,8560329705973458960519),(173,13422764128),(177,11437526291494960676886),(179,138551150108725),(180,1153061707843297487),(182,102266259734690),(184,911231467481445198121057140781),(185,732891937579010106412285345828),(188,89767428043307229095829545),(189,93695551301644764466978838),(190,1148557009576452269),(195,584376917737195185381775278217),(198,13577312602188096593959),(204,9445818463007429484711),(205,860288146155643045),(207,1035932929870848134),(215,578543496978539943169106604862463350702111),(216,109959283736661),(229,389300641935232441916208542080267184160785),(239,314467903544966805623409025044),(241,8892375605649576943782),(257,8191322751510859112615),(263,131956026753228),(269,14020088513048594522141),(270,999917327058518166),(272,1032478867289171909012273487901),(280,93091900048575593386975273),(284,139100905914530),(296,421971238626495623837783361260723659489286),(304,1148522920622260386),(314,67),(316,62645062229639214594139666909661421609),(317,16912228445),(330,1052338497703708889209842769924),(335,1157561459850313848),(336,8120967198),(338,125358017388676),(349,1067465825119158408),(352,1035945575865442438),(354,93091014604860055328366597),(357,93693817303195486557298695),(361,8855477605105967636676),(369,17047478477),(375,14093884496543895765071),(379,520010609877152226476819235011253307211807),(381,1044947826982305928),(414,2271892346101135253292025345753104),(417,14093884496543895789647),(421,1153060606586691772),(457,968387732828618887),(459,1711436583985127484),(470,9445818459157327061168),(473,1139543212245262498),(483,314474553079777631738687561757),(492,139104395952301),(498,487304788603388880635069062198890726785062),(500,1085493418036633764),(507,1085494519158923462),(512,134705074331846),(550,1616845598848942160),(559,11437526295343385714710),(566,14093884498193834369118),(573,14020088508101261893661),(575,9445881515601102069975),(595,1720444883153936415),(596,124826276857169123925016614),(597,10000326709),(602,9445876983410950799533),(603,77380661380308926490812592),(605,38388006895683749955411997),(609,5192925804921273141655914646208686),(611,1144045712428351662),(613,139646433435745),(652,140200014921878),(663,93090424327065744735379485),(668,37783101282014371540017193),(671,16107044936),(673,20771378191899166632398626289141383188),(676,77078171648469690242531448),(679,11400556268545175502886),(680,1153060608667254972),(690,309521583664725542743728103444),(691,8523395679379461947524),(694,9150584977883774517320),(699,7261909808262209505806627541467208),(710,1787965337157812228),(713,1823994134176776196),(714,1810639),(717,1153061709319880926),(718,3514653),(719,3547445),(720,140750106255527),(725,227799103071384261606796066828),(726,262470492037476332793191841836),(727,3547421),(728,3383583),(729,232751467802138580158089740310),(730,3547423),(737,140202431144086),(738,3547433),(739,1035953266741813278),(741,77380587476226396823011478),(742,1819512527466643500),(746,140204712779959),(752,314470925933343350887830331423),(762,3318087),(764,1148557008570015906),(770,14610298737421724516418),(772,1966243),(774,1072087508158732360147104243748),(775,3416405),(779,314474552489270129104798400543),(785,3514721),(789,3416421),(792,13208413748962578186278),(801,139652943814862),(804,100617260728470),(808,3481969),(830,1117012568181407864),(847,89464347826474012186419205),(854,1080990362527146014),(856,70126220901794977823129734),(858,118209782268051),(865,1153060607593390253),(866,9408924972109151125670),(873,14093884491596093440062),(882,9445818460806594502829),(891,4464580473187998277652),(893,9408663734191759048854),(896,9408924972109419585698),(900,74960817064825511073480744),(902,1085494518957596873),(911,2150128559605231334346751075393563),(916,9933226007),(933,1080990369707925609),(934,8892375591354986168456),(936,118207634505824),(938,1040457422434017446),(947,1071983720276877513),(973,140200014823574),(1006,77380587552798586611278025),(1014,51177732271744540592822693277680771078),(1020,8043748802220925706402),(1021,140200551743650),(1037,1148550411030200482),(1046,13422764129),(1047,14362288212),(1048,1753209),(1055,3383607),(1056,14093884498192760234015),(1057,3416445),(1059,945879886450947027661186392086),(1060,8560284658432313163912),(1061,3383679),(1063,38388006882168002063015965),(1070,9408979022453518598306),(1074,16912449657),(1076,111225640025578959729721392),(1078,141295700902008),(1079,36572293687334791633207316),(1084,11363739315200122454036),(1087,1040449725517078678),(1090,1035953266741813344),(1100,9445872508951536042172),(1105,7748722306208515335563014614532116),(1108,140202431144134),(1109,1117018059497611305),(1111,14020097521897922265141),(1114,3416373),(1115,1153060607593439420),(1116,93091014604860055328464916),(1119,9335178530961013309619),(1121,3383655),(1122,77078245444448234050519202),(1123,1080995317645107374),(1125,141299526549654),(1128,9408956492909435781240),(1136,14020097521897922011165),(1137,9126993941),(1140,122060220645559),(1143,38388006895683748747452445),(1149,11363464596172743024676),(1153,11437260579666835972134),(1157,11363937474133482684436),(1161,1071983719068778662),(1163,3547447),(1165,118211661512887),(1168,111225787599528250737033264),(1175,1153061709319880894),(1181,1022421581635739802),(1182,8389402717),(1189,14093884489946423025695),(1190,9445818464106941358256),(1191,14093884496544566927454),(1205,118209782366374),(1210,1148536116574019785),(1218,1080990362929848404),(1231,13208364209916567396390),(1234,11437445230550093045801),(1238,131947032879145),(1241,1144032516678140054),(1243,1116992766971650089),(1247,140204712902846),(1248,118210252169382),(1249,124807321936022),(1252,1062977070777794597),(1255,1711436584052031547),(1258,9408979022454189424813),(1267,8781695141208057897161),(1271,108312969494662),(1275,105015642783906),(1277,13135104154777997049892),(1282,968389382095954055),(1286,9150670547930928717944),(1295,1040453574143320214),(1296,8560316181430479683716),(1298,8855482103757322895496),(1300,8560316185279173566662),(1301,77380661420845722727334094),(1302,77380661434356521609445582),(1304,999917328266616967),(1310,1144046262788169902),(1314,9408924972110828871878),(1326,15975623494759893843988),(1330,100617260531847),(1334,140204713033918),(1339,118210789040294),(1340,108203030288100962167349295),(1344,1116958685869645905),(1354,70126184003803232857030790),(1355,1035927981732978822),(1362,140204713033911),(1376,9445881516150320914622),(1388,122060489285782),(1390,141299526451350),(1391,1130525566690705558),(1397,14905446626656480772125),(1401,1076464776828543126),(1403,1080995317645164711),(1407,1148557008704086178),(1409,386578382959305066761281567924922548912145),(1412,5192923329041194570895913798467746),(1417,37783101282012172315336733),(1423,586817734613034031755032862737),(1425,36573843236356081890598931),(1426,1080990362527146012),(1429,69825431330871),(1430,1040449725517078711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd04246826b09b9 0x27dc3fc84c7037e 0x2b44748ad904b6 0x2c0a01fc2ad0562) (w 0x9542d7884b05de 0xe8c42786790cda 0x1b7c3e180910436 0x149434d87eb0f1a)) (q (w 0x10c3f982330fea 0x132400d87f10586 0xac43f4800b0d7a 0x5c013803f0756) (w 0x91c427403f8e16 0xdac1d5891b0f86 0x10c3f9803f06da 0x6c3f8800b0586))) (q (q (w 0x9c26480170fea 0x1fc40ad86bd015a 0x4c436f403f8036 0x9c00b804c8083) (w 0x8c159836d0006 0x31c03140498156 0x221436f8253012e 0xa744f787c30fce)) (q (w 0x1fd4002805b05ae 0x6c3f8800b002e 0x8c01f876f004e 0x1601687e90092) (w 0x37c066805f1441 0x9c00b87f504a6 0x1fc4005803f0ede 0xb43f480230036)))) (q (q (q (w 0x143a8836d0756 0x1a7c14a40058dbe 0x94c4d2886f0bc6 0x1f9c07881790dbe) (w 0x103c03a84490236 0x84c01380170fea 0x1fc4005803f0ede 0xb43f480230036)) (q (w 0x3a403b886e8093 0x31c0358063022a 0x13600d87f10016 0x134028c41f0269) (w 0x1dbc10980270f86 0x6c3f8800b007e 0x14153802d0fd2 0x14402f40278092))) (q (q (w 0xfc3b78213004e 0x8c00d87f10016 0x14153802d0fd2 0xfc3b78b2b0092) (w 0x482002c0170fea 0x30c089816d03aa 0x3cc0358029016a 0x14418402381ae)) (q (w 0x2ea002c01b0fe2 0x9e4b5806b03aa 0xb614c84490e99 0x153a01fc0db0101) (w 0x2a5c0144049854e 0x66c035404d80c6 0x5b2028c20d0416 0x9840ea820d01ca))))) (q (q (q (q (w 0x404087406d8df6 0x206028802880ef 0x1da041c0e90205 0x42202bc05700ea) (w 0x13f403f856f0962 0x9744e080ad0a32 0x1f60b3807c80ef 0x21a03fc2410969)) (q (w 0x120c584889900f2 0x25e0758000810f 0x21e1d98435010d 0x2400780130239) (w 0x1c006811c8013 0x94c4d240078022 0x3e119852e801b 0x48a008c82d002d))) (q (q (w 0x18c009c051017a 0x9ec00e405180da 0x763e887850d72 0x5a057c41d0f5d) (w 0x12c026401786fe 0x1bc004404b8052 0x15ec2fc850d08fe 0x2d405b40bb8c12)) (q (w 0x2b402a806d0026 0x4e304805f014a 0x23ea05bc29d1529 0x89c14c848f1392) (w 0x17e405d847f041e 0x34400e86090af6 0x1454333859f0f86 0x1f1c20b876b0426)))) (q (q (q (w 0x44161853f002e 0x2dc08e40bd9062 0x17c05280a90026 0x4405e801381a2) (w 0x8a4591858c8153 0x14a05bc5ad0c0a 0x12844cf8869022a 0xe7c1ca83c9016e)) (q (w 0x3a416286630ca2 0x29e42cf87ed01ea 0xf3c32d88c3006e 0x14543338917038e) (w 0x29b2029c213082e 0x27424e81f9048e 0xdc2fa85930aee 0x224394845e816f))) (q (q (w 0x2bac2e686f70492 0x1b6c0298127016e 0x1994311805f06b6 0x167c3f680f5058a) (w 0xdc3e48a790f0a 0x71c1e7865b1186 0x105c28a8667122e 0x1f1c00882c30a7e)) (q (w 0x5c05487c50426 0x14fc35c801d1062 0x1f0c3e380110586 0x9ec226401d802e) (w 0xa9c19d817d0c62 0xdac08a869709ee 0x270428c806d0756 0x20c405688e91236)))))) (q (q (q (q (q (w 0x182400e876b04ba 0x1f1c00882c30a7e 0x5c3e180a90f8a 0x61c031401d8016) (w 0xd4440d80fd090e 0x12dc1d68009077e 0xde2c08075018e 0x45443c88e303f5)) (q (w 0x17c031806b01d2 0x142029c1c70426 0x14602f80a5015a 0x29403189ef0231) (w 0x31c02b807500be 0x167c029406d8582 0x104c28a8667122e 0x4403a80370f8a))) (q (q (w 0x1f1c003801d018e 0x5c3b58213002e 0x14403640539062 0x12dc003805300ae) (w 0x16040088075018e 0xd200ec00b003a 0x35c02f8117053a 0xd63aa80ed0562)) (q (w 0x22a403d82fb041d 0x14e15880d700be 0x217403783bf0749 0x1c57f850d0116) (w 0x114004406d8af6 0x116258858101b2 0x112054c0d90011 0x160425880d3129a)))) (q (q (q (w 0x14c4164045818e 0x5c3e18831003a 0x5c417801d008a 0x98c57988c4803b) (w 0x231c101404582be 0x11410682090aea 0xa9c56f8570808b 0x5ec13c82470136)) (q (w 0x2de3338917134a 0x2f65528af70f35 0xb7c156831b1451 0x22c516859b021a) (w 0xe2045c57b000e 0xda41b684fb054e 0x49201cc17b0136 0xf92066c0ad04ba))) (q (q (w 0x2cb405e40d38236 0x175441680ad1236 0x33402240bd84ba 0x2b428c84fd04ba) (w 0x8cc0448564808b 0x1ae449e821700aa 0x2f43e8882d0016 0x743e6842f0f86)) (q (w 0x11205ec0170ed6 0x287c0084045800e 0x91c3e3845f0136 0x245c2bd89bf016e) (w 0x1f3421785150cce 0x5c005801d042a 0x6404b40b7817a 0x53c37b88fb013a))))) (q (q (q (q (w 0x1f1c11389a502f6 0x1f24286806d00de 0x167c2e2857b06b6 0x145433389170596) (w 0x1b6c10a87cd085e 0x5c00581c7003a 0x6605b8071017a 0x167c0e3860d0fd9)) (q (w 0x1be10a85150cce 0x3c43e289ad0031 0x245c16586b900de 0x2c0e385150cce) (w 0x1f3421787850f92 0x1b6c00e80bd042a 0x1b405d4019802e 0x1004051814c80db))) (q (q (w 0xe43e382b10126 0x21e201cc7d10f9a 0x27400080ef0d3e 0x17144d2817b0236) (w 0x71c10a82cb0b3e 0x12f40834001922e 0x1d5421c83d102aa 0x534049c2990ece)) (q (w 0xe403880010f8e 0x7cc1ad87c9105a 0x194448b865b0f86 0x2c0e382310cc6) (w 0x1454333859f0fa2 0x5c3e6842f0032 0x1b6c05e801d042a 0x5c4174019802e)))) (q (q (q (w 0x8ac4e740198032 0x2c00086da8073 0xd6c333841f0f92 0x742ab808f02de) (w 0x1c600c84c9002e 0x97403b891b1409 0x1c428a40778b02 0x1dc3b58111083e)) (q (w 0x7400c88310022 0x1c04054401d802e 0x743e384b102d2 0x160400388310022) (w 0x18a008c019002e 0x2104354401781fa 0x2b4324401991c2 0xee0c6803a803b))) (q (q (w 0x15ba038c4fd117d 0x82410684fd15ee 0x129c0b8803a811f 0x127c1e784a901c2) (w 0xee208884b076e 0x8c35a805d0e11 0x1ffa011c00701e6 0x2cc3f8405d8a72)) (q (w 0x28e1db85e0812f 0xcf204bc01b012d 0xd0c06082f51606 0x212c12a80cb019e) (w 0x19b425d88ef0b5e 0x238429283b70cf2 0xf0456040a98466 0x2de00387fa8167))))))) (q (q (q (q (q (q (w 0x8e205dc00702d9 0x1c2b340bd800e 0x3360038afe8183 0xeca00ac0070029) (w 0x1c2fc40cf800e 0x37e003814681b3 0xda028c00700a1 0x1c07c4037800e)) (q (w 0x9e003802681c3 0x1fc2003c007010d 0x1b9a043c7bb020a 0xc437340a38146) (w 0x270c04283ea81df 0x824143836b0172 0x246c0588359015a 0x252c12384e50ef6))) (q (q (w 0x202c24f86d3129e 0x1f3c068850d006a 0x183c02f86e7076e 0x2c630e884b0c3e) (w 0x212c24f894b0075 0xa1c12988a28077 0x35c01181170ef6 0x1ffc01d880b0562)) (q (w 0x18ac42586510162 0x187431086230c1e 0x205404b83cb0c3e 0x8e37383b70f9e) (w 0x2414c88490fb9 0x22da004c0d101b2 0x2dc2ca89750482 0xee29889bf1456)))) (q (q (q (w 0x72c08181f51215 0x2c0c1238269045e 0x1274250811514da 0x1a8c15383f307f2) (w 0x1e7c40a809706d6 0x1f3c048805f0dce 0x189c2d7859f0b6a 0x18744618a79038e)) (q (w 0x30c0d080828163 0x89c05e892f03c2 0xbf43618551016e 0xd9414d82bb05aa) (w 0x20e468805f014e 0x2c407085cb01ed 0x1f3c04881c70106 0x1ffc1e788210822))) (q (q (w 0x202c02f847f0012 0x234417983ab00a6 0x23a004c6270b3e 0xf2a041c0ad04ba) (w 0xf04041877b0012 0x21b4029803b0756 0x24454080231052 0x208436480970f9e)) (q (w 0x2629d80870fe2 0x11c011c0a30ef5 0x1a8c0d984d10c96 0x8a01dc49f0836) (w 0x8e540803b015a 0x1b4113802103b9 0x71c08d808d0ffe 0xf04041877b136e))))) (q (q (q (q (w 0x20a4436808b0dce 0x208404b880b0046 0x243e780910a76 0x8636487f1010e) (w 0x22e2011c3b70dcd 0x26ca01dc1c70422 0x2b40508a1f025a 0x6ba036c0db0562)) (q (w 0xec2e885d71096 0x1b9c036877b04a6 0x1ffc45580f10046 0x20843cf8557007e) (w 0x1fc400487cf0122 0x2604380210d92 0xb4c17f82fd0a91 0x334454867d0696))) (q (q (w 0x24414886d00f6 0x21c29d80210562 0x4741a983688013 0x15b402680ff014e) (w 0x86068805f0586 0xbec3138a5d0095 0x841d588d10796 0x4c068877b038e)) (q (w 0x2084540805f012e 0x49c0c8871e8027 0x188c0658921099a 0x19dc14885af0ca2) (w 0x150c07a86790cea 0x11cc2088073003e 0x1f3c04880130ffe 0x2a0437380311052)))) (q (q (q (w 0x8cc3cf8815012e 0x11b2009c80b1042 0x2384336884b0046 0x26dc0448054803f) (w 0x8cc0788b1300e6 0xe5c23c80d28043 0x11ec01c85410a8a 0x3ec2cf86370cf2)) (q (w 0x1e7c3bd89b70a5e 0xfb2018c41b0466 0xac3518299163e 0x23444e184f70132) (w 0x97428c80550756 0xc40568045014a 0x20a401087ff0f9e 0x202c009841b003e))) (q (q (w 0x4e41086c9012e 0x14c54080ef1051 0x1b44db401f9042 0x208401f87ff1626) (w 0x26dc049805c8043 0x1ec454867d0282 0x4c158801f0042 0x21c00488270466)) (q (w 0x263f888210d92 0x4f2009c0d1002d 0x164c25585cd0316 0x27c04e80bf0172) (w 0x16740e580cb0136 0x19c03480650b62 0x7842d585d10bb2 0xc0cf4017838e)))))) (q (q (q (q (q (w 0x89c03c82730226 0x1fc04886a3002e 0x23bc41385850f9e 0x1e7c04b877b04a6) (w 0x18c074806b102a 0x1b240048075018e 0x17c3738829076e 0xa7c06e4017810e)) (q (w 0x2e43e7809500b2 0x20a400b80ad01ca 0x1d4063806b00c6 0x21c02f86e70012) (w 0x4cc27a89d4802f 0x5413985a1016e 0xc01e401f8b02 0x14400f807d027a))) (q (q (w 0x17c0358017006e 0x21c0048075018e 0x269412986e6802f 0x89c29785d1107e) (w 0x2440ef87ff00f2 0x21c00486c90f9e 0x26dc3bd880b1052 0x1f3a00fc7f1002e)) (q (w 0x238433c859f0a5e 0x26dc00f88270466 0x1fc400b86c90ef6 0x6644e0401f9052) (w 0x120c03c84c304ce 0x862c28449019e 0x7141b5804903c1 0x57c12d801d1236)))) (q (q (q (w 0x1654321401d815a 0x25408483d91462 0x760568115003a 0xab413384f700c1) (w 0x29dc4e0820b043a 0x12ac532402b815a 0x37c2d082010212 0xf3c015801d044e)) (q (w 0x843ff80f1082a 0x24440580090b0a 0x5c00f87cf0d92 0x1b9a00ec0870fe2) (w 0x24400e88270152 0x1e7c04b88290f9e 0x2426486c9102a 0x1fc440580870586))) (q (q (w 0x5600a8078803b 0xfa401680250215 0x2cc2e1867d0dca 0x26940bd82470136) (w 0x209c00785d1107e 0x2343ff8449002a 0x1dec4db87cf0122 0x5c00e80770b02)) (q (w 0x1fc404380090d92 0x3b4358400f9016 0x31c02f806300d6 0x78c4d94015887a) (w 0x7dc0fc81150136 0x1ffc01d85d1107e 0x16143e780070122 0x71c12988ef104e))))) (q (q (q (q (w 0x10f4364877b136e 0xac441480230dce 0x21c00780150fe2 0x13fc38640078012) (w 0xac40568b2d1366 0x21c0078007002b 0x283407140078012 0x291436288a909fe)) (q (w 0x3c21e82b1000e 0x4a2003c0870012 0x28a2004c33f055a 0x10f416f83f7067e) (w 0x1e00d8006801f 0x1f3c00383710fc1 0x154403888ca800f 0x6c00387f0802f))) (q (q (w 0x1fa200dc82d000f 0x1dfa00ec007105a 0x44375401f8022 0x8e00887f48043) (w 0x62012c041000d 0x196c425865d1086 0xb641880068033 0x279c17480c51275)) (q (w 0x9b451e8a250176 0x39c13480c7016a 0x2884017802900c6 0xac417d8a29022e) (w 0xd402f80d701b6 0x44002802d105a 0x4540194029800e 0x94c09589030a7e)))) (q (q (q (w 0x84c28a8667122e 0x17c01682c3000e 0xa406a80070542 0x1ae2017c01b000e) (w 0x23ec04d85b30192 0x22445a837f0172 0x3a4481886f0bbe 0x31c0358063022a)) (q (w 0x1c10984170a7e 0x17c161840f038e 0xa406a83b704a6 0x6640354031800e) (w 0x120c06385850986 0xc437485c70d5a 0x1c008802900be 0x1c017882d081e))) (q (q (w 0x1ac0638b24805f 0x185c1db811511de 0x145420781c704a6 0x1c01482130032) (w 0x1c1bf805f0db6 0x66003802f105a 0x6400380110995 0x1c0278019800a)) (q (w 0x37200cc0190ede 0x21404a820904d6 0x9c03189b301ca 0x2e406380750012) (w 0x1ae2004c0ad00be 0x2b74015402786fe 0x2f400b402b815a 0x11c41c8802b01ca)))))))) (q (q (q (q (q (w 0x192c3e884cd0796 0x11c1e3833b0c3a 0xdfc3e38697130a 0x2429f83b7004e) (w 0x2b402f80b90956 0xb400380110032 0x1c15082c30052 0x2200bc007105a)) (q (w 0x5c002400980ae 0x5e26587f4800b 0x160038011000a 0x39404a80b50025) (w 0x17c00480810e96 0x2b400380110052 0x14207802d0032 0x7441680ae8013))) (q (q (w 0x1401480070012 0x14b41148220800b 0x7e4037809d04a2 0x9d40e382530596) (w 0x145433389170cba 0x260038005042e 0x4e02d80db0239 0x1fa43b7800d0dbd)) (q (w 0x3600280070046 0xa82004c0090d81 0x199c48b89a504a6 0x1c00282170a2a) (w 0x23ea00cc007009e 0x408d80eb02e6 0x6440e8021003e 0x199c2cf85c506b6)))) (q (q (q (w 0x1410b80110a2a 0x20140044001800e 0x4371880f0ee6 0x14543338917001a) (w 0x1c00282170022 0xe4c3b382a48003 0x3044d982e30646 0xe15880030156)) (q (w 0x1b8420480f113f5 0x117c0b18253022a 0x26cc143829d0136 0x1421e800f05ae) (w 0x19743158667122e 0x4c06d811d0562 0x2600380110006 0x26c08a891310fd))) (q (q (w 0x252c4238903093a 0x1410b83b704a6 0x212c15082b1000e 0x145433389170cb6) (w 0x360028007042e 0x94c50f83ab05ed 0x1f9c36f802501e2 0x2429f803f001a)) (q (w 0x199c48b82c304ea 0x196c425865d0c56 0x4400282170a2a 0x13c3b74009800e) (w 0x5c00380010012 0x22ba000c0070022 0x1af2004c00706fe 0x219400487c301f6))))) (q (q (q (w 0x210c0038005042e 0x3543f440098cba 0x240218047001b 0x196c00080ad0586) (w 0x1410b80110a2a 0x1c0088017000e 0x54036853e8013 0x1c00880010012)) (q (w 0x107c00640018586 0x2600380050002 0xa743f3837f0f89 0xc08e801305ae) (w 0x4400480db0562 0x140008429081e 0xe00d8001800e 0xc00380010361))) (w 0x1c41880030f86 0x16 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h80 h92 h96 h106 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4146,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1378,Z2630,Z3661⟩,⟨(R u1 Z420 1),(R u101 (R u65 Z1698 65) 101),Z2777,Z3883⟩,⟨Z922,(R u101 Z1935 101),(R u121 Z2943 121),(R Z3995 u106 106)⟩,⟨(R u85 Z1108 85),(R u44 Z2237 44),(R u96 Z3299 96),Z4079⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4162,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1470,Z2657,Z3761⟩,⟨Z531,(R Z1759 u106 106),Z2812,(R Z3914 u72 72)⟩,⟨Z957,(R u101 Z1997 101),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4014⟩,⟨(R u85 Z1168 85),Z2345,Z3341,Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1541 96),Z2681,Z3810⟩,⟨Z622,Z1817,Z2853,(R Z3954 u78 78)⟩,⟨Z990,Z2049,(R (R Z3181 u58 58) u64 64),Z4031⟩,⟨(R u96 Z1226 96),Z2425,Z3509,(R Z4114 u106 106)⟩⟩,⟨⟨(R Z190 u72 72),Z1592,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),Z2911,(R Z3973 u79 79)⟩,⟨(R u85 Z1062 85),Z2209,(R Z3237 u59 59),Z4048⟩,⟨(R Z1313 u58 58),(R Z2567 u58 58),Z3575,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1390 u92 92) u123 123),(R Z2644 u123 123),Z3670⟩,⟨Z459,Z1724,Z2793,(R (R Z3897 u72 72) u79 79)⟩,⟨Z926,(R u101 Z1940 101),(R u121 Z2974 121),(R Z3999 u112 112)⟩,⟨Z1128,(R u101 Z2304 101),Z3317,Z4083⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4166,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1506,Z2662,Z3775⟩,⟨(R u76 Z546 76),Z1771,Z2823,(R (R Z3940 u78 78) u79 79)⟩,⟨Z971,Z2019,(R u57 Z3112 57),Z4018⟩,⟨Z1182,(R (R (R Z2381 u78 78) u106 106) u112 112),Z3427,Z4102⟩⟩,⟨⟨(R u65 Z129 65),Z1565,Z2685,Z3825⟩,⟨Z677,Z1847,Z2859,(R Z3958 u78 78)⟩,⟨Z1011,(R u57 Z2067 57),Z3202,Z4036⟩,⟨(R u57 Z1242 57),(R u44 Z2446 44),Z3519,(R Z4118 u106 106)⟩⟩,⟨⟨Z262,(R u96 (R u80 Z1640 80) 96),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨Z883,(R u101 Z1895 101),(R u57 Z2926 57),(R Z3979 u79 79)⟩,⟨(R u85 Z1068 85),(R (R Z2219 u108 108) u123 123),Z3251,Z4053⟩,⟨(R Z1335 u92 92),Z2590,Z3587,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1396,Z2648,Z3710⟩,⟨Z478,Z1729,Z2797,(R Z3901 u72 72)⟩,⟨Z932,(R u37 Z1959 37),(R u121 Z2981 121),Z4003⟩,⟨(R u21 Z1133 21),Z2329,Z3323,Z4087⟩⟩,⟨⟨Z87,Z1518,Z2666,Z3782⟩,⟨Z558,Z1799,Z2837,(R Z3944 u78 78)⟩,⟨Z981,Z2026,(R u121 Z3132 121),(R Z4023 u106 106)⟩,⟨Z1198,Z2389,Z3460,Z4106⟩⟩,⟨⟨Z151,Z1571,Z2689,Z3829⟩,⟨Z736,Z1856,(R Z2884 u64 64),(R Z3962 u79 79)⟩,⟨Z1015,(R u121 Z2102 121),Z3208,Z4040⟩,⟨(R u121 Z1268 121),(R u121 Z2516 121),Z3563,(R Z4122 u106 106)⟩⟩,⟨⟨Z305,(R u96 (R u80 Z1652 80) 96),Z2753,Z3875⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121),Z3983⟩,⟨(R u21 Z1077 21),(R u44 Z2224 44),(R Z3260 u123 123),Z4057⟩,⟨(R Z1340 u92 92),Z2594,Z3620,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4158,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1419 u12 12) u32 32),Z2653,Z3718⟩,⟨(R (R Z510 u78 78) u106 106),Z1750,Z2803,(R Z3908 u72 72)⟩,⟨Z944,(R u101 Z1986 101),(R (R Z3099 u108 108) u123 123),Z4010⟩,⟨(R u85 Z1156 85),Z2341,Z3331,Z4092⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1530 96),Z2676,Z3787⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1809,Z2841,(R (R Z3950 u78 78) u106 106)⟩,⟨Z985,Z2030,(R u121 Z3144 121),Z4027⟩,⟨(R u96 Z1217 96),Z2398,Z3491,Z4110⟩⟩,⟨⟨(R u76 Z181 76),(R u96 Z1583 96),Z2693,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1869 u108 108),Z2895,(R Z3969 u79 79)⟩,⟨(R Z1040 u92 92),(R Z2142 u58 58),(R (R Z3232 u59 59) u64 64),Z4044⟩,⟨Z1288,(R Z2562 u58 58),Z3569,Z4126⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),(R u37 (R u1 Z1672 1) 37),Z2767,Z3879⟩,⟨Z904,(R u37 Z1913 37),(R u121 Z2939 121),Z3991⟩,⟨(R u21 Z1085 21),(R u44 Z2229 44),Z3292,Z4061⟩,⟨(R Z1364 u59 59),(R Z2618 u59 59),Z3644,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1381,Z2639,Z3663⟩,⟨Z429,(R u101 (R u65 Z1703 65) 101),Z2790,Z3884⟩,⟨Z923,(R u101 Z1936 101),(R u121 Z2944 121),(R Z3996 u106 106)⟩,⟨(R u85 Z1109 85),(R u44 Z2240 44),(R u96 Z3303 96),Z4080⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4163,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1478 85),Z2658,Z3762⟩,⟨(R Z534 u12 12),(R Z1760 u106 106),Z2813,(R Z3915 u72 72)⟩,⟨Z967,(R u101 Z1998 101),Z3105,Z4015⟩,⟨(R u85 Z1170 85),Z2348,Z3380,Z4099⟩⟩,⟨⟨(R u65 Z125 65),Z1544,Z2682,Z3817⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1818,Z2855,(R Z3955 u78 78)⟩,⟨Z994,(R (R Z2059 u72 72) u112 112),(R Z3183 u58 58),Z4032⟩,⟨(R Z1231 u72 72),(R (R Z2430 u79 79) u112 112),Z3512,(R (R Z4115 u106 106) u112 112)⟩⟩,⟨⟨Z247,Z1597,(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R u57 Z2923 57),(R Z3974 u79 79)⟩,⟨(R u85 Z1064 85),Z2211,Z3245,Z4049⟩,⟨(R Z1314 u58 58),Z2583,Z3577,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1391 u92 92) u123 123),(R Z2645 u123 123),Z3680⟩,⟨Z465,Z1726,Z2794,(R Z3898 u72 72)⟩,⟨Z927,(R u101 Z1941 101),(R u121 Z2976 121),(R Z4000 u112 112)⟩,⟨Z1129,(R u101 Z2313 101),Z3318,Z4084⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4167,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1507,Z2663,Z3776⟩,⟨(R u76 Z547 76),Z1787,Z2824,(R Z3941 u78 78)⟩,⟨Z972,Z2020,(R u57 Z3117 57),Z4020⟩,⟨Z1189,Z2382,Z3454,(R Z4103 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),Z1566,Z2686,Z3826⟩,⟨(R Z694 u16 16),Z1848,Z2863,(R Z3959 u78 78)⟩,⟨Z1012,(R u57 Z2070 57),Z3205,Z4037⟩,⟨(R u57 Z1245 57),(R (R Z2459 u16 16) u64 64),Z3521,(R Z4119 u106 106)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 (R u80 Z1642 80) 96),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨Z894,(R u101 Z1896 101),(R u57 Z2927 57),(R Z3980 u79 79)⟩,⟨(R u85 Z1069 85),(R (R Z2220 u108 108) u123 123),Z3257,(R Z4054 u106 106)⟩,⟨(R Z1336 u92 92),Z2591,Z3589,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1398,Z2649,Z3712⟩,⟨Z479,Z1732,Z2799,(R Z3905 u72 72)⟩,⟨Z934,(R u37 Z1970 37),Z3052,Z4004⟩,⟨(R u21 Z1140 21),Z2332,Z3325,Z4088⟩⟩,⟨⟨(R u1 Z92 1),Z1519,Z2667,Z3783⟩,⟨(R u80 (R u76 Z592 76) 80),Z1800,Z2838,(R Z3945 u78 78)⟩,⟨Z982,Z2027,(R u121 Z3137 121),Z4024⟩,⟨Z1201,Z2390,Z3465,Z4107⟩⟩,⟨⟨(R u76 Z175 76),Z1572,Z2690,Z3830⟩,⟨(R Z747 u16 16),(R Z1865 u108 108),(R Z2885 u64 64),(R Z3963 u79 79)⟩,⟨(R Z1036 u92 92),(R u121 Z2106 121),Z3209,(R Z4041 u112 112)⟩,⟨(R u121 Z1271 121),Z2537,Z3564,(R Z4123 u106 106)⟩⟩,⟨⟨Z308,(R u96 (R Z1654 u92 92) 96),Z2764,Z3876⟩,⟨Z899,Z1905,(R u121 Z2932 121),Z3984⟩,⟨(R u21 Z1078 21),(R u44 Z2225 44),(R Z3262 u123 123),Z4058⟩,⟨Z1341,(R Z2615 u59 59),Z3632,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4159,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1447,Z2654,Z3756⟩,⟨Z512,Z1751,Z2804,(R (R Z3909 u72 72) u112 112)⟩,⟨Z945,(R u101 Z1987 101),(R (R Z3100 u92 92) u123 123),Z4011⟩,⟨(R u85 Z1157 85),Z2342,Z3333,Z4095⟩⟩,⟨⟨(R u1 Z104 1),Z1533,Z2678,Z3789⟩,⟨Z618,Z1811,Z2849,(R Z3951 u78 78)⟩,⟨Z986,Z2031,Z3158,Z4028⟩,⟨(R u96 Z1219 96),Z2401,Z3495,Z4111⟩⟩,⟨⟨(R u76 Z182 76),(R u96 Z1584 96),Z2695,Z3858⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1870 u108 108),Z2907,(R (R Z3970 u79 79) u106 106)⟩,⟨(R Z1041 u92 92),Z2170,(R (R Z3233 u59 59) u64 64),Z4045⟩,⟨(R Z1310 u58 58),(R Z2563 u58 58),Z3570,Z4127⟩⟩,⟨⟨(R Z379 u16 16),(R u37 (R u1 Z1677 1) 37),Z2768,Z3880⟩,⟨Z906,(R u101 Z1932 101),(R u121 Z2940 121),Z3992⟩,⟨(R u85 Z1103 85),(R u44 Z2231 44),(R u96 Z3294 96),Z4062⟩,⟨(R Z1365 u59 59),(R Z2619 u59 59),Z3645,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1384,(R Z2641 u123 123),Z3665⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),Z2791,Z3885⟩,⟨Z924,(R u101 Z1937 101),(R (R u121 Z2945 121) u123 123),Z3997⟩,⟨(R u85 Z1111 85),Z2276,(R u96 Z3305 96),(R Z4081 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1496,Z2659,Z3763⟩,⟨(R u76 Z541 76),(R Z1763 u106 106),Z2814,(R Z3916 u72 72)⟩,⟨Z969,(R u101 Z2000 101),(R u57 Z3106 57),Z4016⟩,⟨(R u85 Z1171 85),(R (R (R Z2377 u78 78) u106 106) u112 112),Z3399,Z4100⟩⟩,⟨⟨(R u65 Z127 65),(R Z1551 u78 78),Z2683,Z3820⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1822,Z2856,(R Z3956 u78 78)⟩,⟨Z997,(R (R Z2061 u72 72) u112 112),(R (R Z3184 u58 58) u64 64),Z4033⟩,⟨Z1235,(R (R Z2432 u79 79) u112 112),Z3515,(R Z4116 u106 106)⟩⟩,⟨⟨Z258,(R Z1605 u79 79),(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),(R u57 Z2924 57),(R Z3977 u79 79)⟩,⟨(R u85 Z1065 85),Z2214,Z3246,Z4051⟩,⟨Z1319,Z2588,Z3578,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1392 u92 92) u123 123),(R Z2646 u123 123),Z3689⟩,⟨Z469,Z1727,Z2795,(R Z3899 u72 72)⟩,⟨Z929,Z1957,(R u121 Z2977 121),Z4001⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3321,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),Z1510,Z2664,Z3778⟩,⟨(R u76 Z548 76),Z1796,Z2829,(R Z3942 u78 78)⟩,⟨Z979,Z2021,(R u57 Z3118 57),Z4021⟩,⟨Z1192,Z2385,Z3456,Z4104⟩⟩,⟨⟨Z139,Z1569,Z2687,Z3827⟩,⟨(R Z695 u16 16),Z1850,(R Z2880 u64 64),(R Z3960 u78 78)⟩,⟨Z1013,(R u57 Z2074 57),Z3206,Z4038⟩,⟨(R u57 Z1248 57),Z2488,Z3524,(R Z4120 u106 106)⟩⟩,⟨⟨Z292,(R u96 (R u80 Z1646 80) 96),(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨Z896,(R u101 Z1898 101),(R u57 Z2928 57),Z3981⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2221 u108 108) u123 123),(R Z3258 u123 123),Z4055⟩,⟨(R Z1337 u92 92),Z2592,Z3591,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1403,Z2651,Z3713⟩,⟨(R u76 Z488 76),Z1734,Z2801,(R Z3906 u72 72)⟩,⟨Z936,Z1983,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4008⟩,⟨(R u21 Z1142 21),Z2333,Z3327,Z4089⟩⟩,⟨⟨(R u1 Z99 1),Z1520,Z2674,Z3784⟩,⟨(R u80 (R u76 Z596 76) 80),Z1801,Z2839,(R Z3947 u78 78)⟩,⟨Z983,Z2028,(R u121 Z3138 121),(R Z4025 u112 112)⟩,⟨(R u96 Z1213 96),Z2391,Z3467,Z4108⟩⟩,⟨⟨(R u76 Z176 76),Z1573,Z2691,Z3833⟩,⟨(R Z748 u16 16),(R Z1866 u108 108),Z2889,(R Z3964 u79 79)⟩,⟨(R Z1037 u92 92),(R u44 Z2119 44),Z3210,Z4042⟩,⟨(R u121 Z1274 121),Z2541,Z3566,(R Z4124 u112 112)⟩⟩,⟨⟨Z309,Z1659,Z2765,Z3877⟩,⟨Z901,(R u37 Z1909 37),(R u121 Z2933 121),Z3985⟩,⟨(R u21 Z1080 21),(R u44 Z2226 44),(R Z3263 u123 123),Z4059⟩,⟨Z1349,(R Z2616 u59 59),Z3635,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4160,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1449 21),Z2655,Z3758⟩,⟨Z524,Z1754,Z2806,(R Z3911 u72 72)⟩,⟨Z954,(R u101 Z1995 101),(R (R (R Z3101 u92 92) u108 108) u123 123),Z4012⟩,⟨(R u85 Z1159 85),Z2343,Z3337,Z4096⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1537 96),Z2679,Z3791⟩,⟨Z619,Z1813,Z2850,(R (R Z3952 u78 78) u112 112)⟩,⟨Z988,Z2034,(R (R Z3179 u58 58) u64 64),Z4029⟩,⟨Z1221,Z2402,Z3501,Z4112⟩⟩,⟨⟨Z183,(R u96 Z1586 96),Z2696,Z3859⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2909,(R Z3971 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2196 u59 59),(R (R Z3234 u59 59) u64 64),Z4046⟩,⟨(R Z1311 u58 58),(R Z2565 u58 58),Z3572,Z4128⟩⟩,⟨⟨Z406,(R u37 (R u1 Z1678 1) 37),Z2770,Z3881⟩,⟨Z920,(R u101 Z1933 101),(R u121 Z2941 121),Z3993⟩,⟨(R u85 Z1106 85),(R u44 Z2234 44),Z3295,Z4063⟩,⟨(R Z1366 u59 59),Z2626,Z3649,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1389 u92 92) u123 123),(R Z2642 u123 123),Z3668⟩,⟨Z455,Z1712,Z2792,Z3886⟩,⟨Z925,(R u101 Z1939 101),(R u121 Z2973 121),Z3998⟩,⟨(R u85 Z1112 85),(R u37 Z2278 37),(R u96 Z3308 96),(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4165,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1500,Z2660,Z3764⟩,⟨(R u76 Z542 76),Z1765,Z2815,(R Z3917 u72 72)⟩,⟨Z970,Z2011,(R u57 Z3111 57),Z4017⟩,⟨Z1180,(R (R (R Z2378 u78 78) u106 106) u112 112),Z3401,Z4101⟩⟩,⟨⟨(R u65 Z128 65),Z1553,Z2684,Z3823⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u44 Z1833 44),Z2858,(R Z3957 u78 78)⟩,⟨Z1000,Z2064,Z3193,Z4034⟩,⟨(R u57 Z1239 57),Z2437,Z3517,(R Z4117 u106 106)⟩⟩,⟨⟨Z261,(R u96 (R u80 Z1635 80) 96),(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R u57 Z2925 57),(R Z3978 u79 79)⟩,⟨(R u85 Z1066 85),(R (R Z2217 u108 108) u123 123),Z3247,Z4052⟩,⟨Z1332,Z2589,Z3579,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1393 u123 123),Z2647,Z3708⟩,⟨Z476,Z1728,Z2796,(R Z3900 u72 72)⟩,⟨Z930,Z1958,(R u121 Z2979 121),Z4002⟩,⟨(R u21 Z1131 21),Z2325,Z3322,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1517,Z2665,Z3780⟩,⟨Z554,Z1797,Z2830,(R Z3943 u78 78)⟩,⟨Z980,Z2025,(R u57 Z3124 57),Z4022⟩,⟨Z1195,Z2388,Z3458,(R Z4105 u112 112)⟩⟩,⟨⟨Z141,Z1570,Z2688,Z3828⟩,⟨(R Z697 u16 16),Z1854,(R Z2881 u64 64),(R Z3961 u79 79)⟩,⟨Z1014,(R u57 Z2083 57),Z3207,(R Z4039 u106 106)⟩,⟨(R u121 Z1265 121),(R u57 Z2490 57),Z3525,(R Z4121 u106 106)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R u96 (R u80 Z1648 80) 96),(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨Z897,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3982⟩,⟨Z1076,(R Z2222 u123 123),(R Z3259 u123 123),(R Z4056 u112 112)⟩,⟨(R Z1338 u92 92),Z2593,Z3613,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4157,Z35,Z35⟩,Z1409,Z2652,Z3716⟩,⟨(R u76 Z499 76),Z1735,Z2802,(R (R Z3907 u72 72) u106 106)⟩,⟨Z941,(R u101 Z1985 101),Z3089,Z4009⟩,⟨(R u21 Z1144 21),Z2335,Z3328,Z4090⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1527 96),Z2675,Z3786⟩,⟨(R u80 (R u76 Z602 76) 80),Z1808,Z2840,(R Z3949 u78 78)⟩,⟨Z984,Z2029,(R u121 Z3143 121),Z4026⟩,⟨Z1215,Z2392,Z3488,Z4109⟩⟩,⟨⟨Z177,(R u96 Z1580 96),Z2692,Z3841⟩,⟨(R Z749 u16 16),(R Z1868 u108 108),Z2892,(R Z3968 u79 79)⟩,⟨(R Z1039 u92 92),(R u44 Z2132 44),Z3211,Z4043⟩,⟨(R u121 Z1277 121),Z2551,Z3568,Z4125⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R u37 (R u1 Z1666 1) 37),Z2766,Z3878⟩,⟨Z903,(R u37 Z1911 37),(R u121 Z2934 121),Z3986⟩,⟨(R u21 Z1081 21),(R u44 Z2228 44),Z3291,Z4060⟩,⟨(R Z1363 u59 59),Z2617,Z3639,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4161,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1462 21),Z2656,Z3759⟩,⟨Z529,Z1757,Z2811,(R Z3913 u72 72)⟩,⟨Z956,(R u101 Z1996 101),(R (R (R Z3102 u92 92) u108 108) u123 123),Z4013⟩,⟨(R u85 Z1166 85),Z2344,Z3339,Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1539 96),Z2680,Z3792⟩,⟨Z621,Z1814,Z2852,(R Z3953 u78 78)⟩,⟨Z989,Z2043,(R (R Z3180 u58 58) u64 64),Z4030⟩,⟨(R u96 Z1223 96),Z2420,Z3508,Z4113⟩⟩,⟨⟨(R u76 Z187 76),(R u96 Z1588 96),Z2700,Z3860⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2910,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u85 Z1060 85),Z2207,(R (R Z3236 u59 59) u64 64),Z4047⟩,⟨(R Z1312 u58 58),(R Z2566 u58 58),Z3574,Z4129⟩⟩,⟨⟨(R u1 Z408 1),(R u101 (R u65 Z1692 65) 101),Z2771,Z3882⟩,⟨Z921,(R u101 Z1934 101),(R u121 Z2942 121),Z3994⟩,⟨(R u85 Z1107 85),(R u44 Z2235 44),(R u96 Z3297 96),Z4064⟩,⟨(R Z1367 u59 59),Z2627,Z3651,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
