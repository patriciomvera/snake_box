import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450157) (lf 123710025162959) (lf 3539287)) (node (lf 9961593105864873598982) (lf 12819292335) (lf 15638012073) (lf 13087506460)) (node (lf 981886983818403986) (lf 1044949476249747592) (lf 8389615725) (lf 16644489336)) (node (lf 89464347826477860678582308) (lf 14765695172) (lf 3162407) (lf 89464347826477860678582308))) (node (node (lf 4630814725) (lf 11363446580124630417428) (lf 15101296848) (lf 3375461)) (node (lf 1812111379) (lf 581699) (lf 15906676909) (lf 138549069316126)) (node (lf 999886538786652302) (lf 5436448837) (lf 8523849825) (lf 17047249022)) (node (lf 483375) (lf 66526426865737) (lf 3309875) (lf 483375))) (node (node (lf 4765048839) (lf 3959840795) (lf 1892455) (lf 3252619)) (node (lf 117110136283283) (lf 117111478853765) (lf 130857723298000) (lf 98967321215016)) (node (lf 55528894308389) (lf 14966989007) (lf 3547567) (lf 136353804124246)) (node (lf 11879686309) (lf 53332555767837) (lf 3227973) (lf 11879686309))) (node (node (lf 13490004103) (lf 12685058205) (lf 66527500738601) (lf 3441023)) (node (lf 12282224791) (lf 127007083520135) (lf 2089191) (lf 126455917625396)) (node (lf 56627600613383) (lf 123709085556881) (lf 3293463) (lf 15772467302)) (node (lf 16040468655) (lf 9298154428528259072156) (lf 3260747) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 3557187603) (lf 140202833862815) (lf 3277149)) (node (lf 927837190414786694) (lf 17114325167) (lf 909419) (lf 10469859356)) (node (lf 85837127663781805736230924) (lf 745551) (lf 8389369917) (lf 14228676692)) (node (lf 92919941079177) (lf 120960574849172) (lf 3309863) (lf 92919941079177))) (node (node (lf 13221568645) (lf 103366241058964) (lf 59930162520101) (lf 3506533)) (node (lf 82814444134824463330082835) (lf 1613893) (lf 69826438291503) (lf 1490979)) (node (lf 53328528793617) (lf 5167947789) (lf 3162371) (lf 13422649416)) (node (lf 1532077) (lf 8255152219) (lf 3506485) (lf 1532077))) (node (node (lf 13355786375) (lf 1548349) (lf 13208364209916567371814) (lf 3473785)) (node (lf 14295408773) (lf 7822338331541218279556) (lf 129757943038128) (lf 123156577386536)) (node (lf 125905692598437) (lf 16040714383) (lf 3227913) (lf 126458870415456)) (node (lf 11611185293) (lf 123709890978005) (lf 3227975) (lf 11611185293))) (node (node (lf 13490004101) (lf 16980091037) (lf 16712016103) (lf 86871082516496)) (node (lf 7896026205551422750854) (lf 8486466157489704943750) (lf 1892535) (lf 138550545711156)) (node (lf 127005875314855) (lf 5839167571) (lf 3375389) (lf 16643981419)) (node (lf 12819226767) (lf 69825498701911) (lf 3211601) (lf 12819226767)))) (node (node (node (lf 1597575) (lf 31339638579237) (lf 1843297) (lf 3318163)) (node (lf 82209907356971112272592904) (lf 9371806279240076607646) (lf 1958123) (lf 139648446742556)) (node (lf 52229017165847) (lf 1794253) (lf 16980476092) (lf 15436636262)) (node (lf 128104984289417) (lf 12617969311018801217558) (lf 3162411) (lf 128104984289417))) (node (node (lf 13221798021) (lf 105015642742935) (lf 13134568226422339960868) (lf 3506535)) (node (lf 46731190509587) (lf 46734143692805) (lf 16040911055) (lf 14362001443)) (node (lf 303139) (lf 1695823) (lf 3252619) (lf 139651399532616)) (node (lf 128655344124076) (lf 104576584825608357357961242) (lf 3244349) (lf 128655344124076))) (node (node (lf 1122313) (lf 68723570810925) (lf 1908841) (lf 3219847)) (node (lf 7822230220957683957892) (lf 47834058006599) (lf 811091) (lf 136350717116456)) (node (lf 125906229436549) (lf 12396644407632502292496) (lf 3522833) (lf 138553498501216)) (node (lf 1433647) (lf 139103322218709) (lf 3408201) (lf 1433647))) (node (node (lf 24740957921293) (lf 69823216705567) (lf 128108608430249) (lf 109960827043856)) (node (lf 10067542152) (lf 99135754491495030974873608) (lf 1693419987324829752) (lf 13423263816)) (node (lf 1035927981531652230) (lf 1744981) (lf 3522847) (lf 17046683755)) (node (lf 26941189333009) (lf 52232909938719) (lf 3424597) (lf 26941189333009)))) (node (node (node (lf 1409359877) (lf 31339638464533) (lf 123710025212113) (lf 3162467)) (node (lf 936845489248256140) (lf 1556668) (lf 13429720636300764741676) (lf 109961766567966)) (node (lf 86441664234464075638292494) (lf 1925327) (lf 69827243663455) (lf 16644595832)) (node (lf 1044931881915957384) (lf 66526426882133) (lf 3326251) (lf 1044931881915957384))) (node (node (lf 4764803079) (lf 1531963) (lf 129757943210148) (lf 3342703)) (node (lf 46732801122309) (lf 97926681079912863791333380) (lf 9372022478413690945710) (lf 1925155)) (node (lf 1351717) (lf 7449731143) (lf 3326211) (lf 136353669906516)) (node (lf 7315267629) (lf 68725718605909) (lf 3326271) (lf 7315267629))) (node (node (lf 9740061023700435124228) (lf 12685107381) (lf 66527500755017) (lf 3441021)) (node (lf 1252017190627065862) (lf 56630687883271) (lf 2089209) (lf 13087703092)) (node (lf 1026919682631049348) (lf 123709085573265) (lf 3277077) (lf 15772450916)) (node (lf 7449468967) (lf 139103053717709) (lf 3539273) (lf 7449468967))) (node (node (lf 918828892453707908) (lf 1432213954964602910) (lf 136904835899593) (lf 10469269532)) (node (lf 32437673631771) (lf 128106595147913) (lf 8523833435) (lf 15302312036)) (node (lf 31339370061863) (lf 12544200349672429731860) (lf 3195173) (lf 139654889193596)) (node (lf 11879702673) (lf 105785658228184424664121374) (lf 3359063) (lf 11879702673))))) (node (node (node (node (lf 155653) (lf 1450153) (lf 140202833862871) (lf 3359067)) (node (lf 113811198713999) (lf 12819292319) (lf 9150634525732254580904) (lf 109961632350236)) (node (lf 1286173) (lf 1044949476249731208) (lf 8389615709) (lf 16912924796)) (node (lf 89464347826474012186542088) (lf 14765695124) (lf 3211559) (lf 89464347826474012186542088))) (node (node (lf 9463472261) (lf 11363464594523139899412) (lf 6913040483) (lf 3391845)) (node (lf 3422724115) (lf 811075) (lf 16980484301) (lf 139648580960286)) (node (lf 999903581552427150) (lf 6241787981) (lf 8523817057) (lf 123158724870216)) (node (lf 876603) (lf 66526963769417) (lf 3375413) (lf 876603))) (node (node (lf 9597689991) (lf 94905178124558541550665754) (lf 61029808365639) (lf 3375481)) (node (lf 12147990677) (lf 125907571875973) (lf 130857723297968) (lf 12215189544)) (node (lf 55528088969221) (lf 14966972615) (lf 3383707) (lf 138552827412566)) (node (lf 12685025453) (lf 68725718556749) (lf 3260741) (lf 12685025453))) (node (node (lf 110512261111943) (lf 16980091061) (lf 57731139051561) (lf 3506559)) (node (lf 12282159239) (lf 127008023044231) (lf 2089175) (lf 12080472116)) (node (lf 10847144907794593103878) (lf 15101206729) (lf 3162395) (lf 136354877866086)) (node (lf 12819226791) (lf 1826911) (lf 3293515) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 3959840787) (lf 140202699612319) (lf 3342685)) (node (lf 927837191354310790) (lf 17114325151) (lf 876643) (lf 15771861020)) (node (lf 121508719730837) (lf 12175328519692063703106) (lf 14020088513050138345532) (lf 14362894422)) (node (lf 97318121824393) (lf 1761367) (lf 3326247) (lf 97318121824393))) (node (node (lf 11074117765) (lf 12617949348) (lf 13134568226422340206660) (lf 3359079)) (node (lf 10134659219) (lf 46734412161093) (lf 13503516619794991923246) (lf 1597475)) (node (lf 53328528777233) (lf 7315628109) (lf 3187075) (lf 15772221512)) (node (lf 1925293) (lf 6241869851) (lf 3522869) (lf 1925293))) (node (node (lf 10134610055) (lf 68723570860085) (lf 13208337187768711561254) (lf 3506553)) (node (lf 14295670933) (lf 8412634141899923931268) (lf 1007715) (lf 125355600674856)) (node (lf 99517145063557) (lf 1712209) (lf 3260685) (lf 15033262176)) (node (lf 15906218149) (lf 139103322218715) (lf 3260743) (lf 15906218149))) (node (node (lf 11342585993) (lf 139100905971885) (lf 15638257865) (lf 98965710602256)) (node (lf 10134659209) (lf 1646665) (lf 1761463) (lf 139650057355316)) (node (lf 127004935774343) (lf 6107603027) (lf 3490077) (lf 16644923512)) (node (lf 16040583343) (lf 53332690001951) (lf 3342673) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 31339638579221) (lf 6510338141) (lf 3490145)) (node (lf 82209907429036952849072140) (lf 12819341489) (lf 1941613) (lf 92369580261406)) (node (lf 17044242358287) (lf 1925325) (lf 16980345020) (lf 1925187)) (node (lf 792726454291169416) (lf 12617996333166656798742) (lf 3195179) (lf 792726454291169416))) (node (node (lf 1105927) (lf 12819292311) (lf 130307766132901) (lf 3244397)) (node (lf 46732801122323) (lf 55531042086981) (lf 16040911023) (lf 15033172003)) (node (lf 319523) (lf 5436465223) (lf 3260675) (lf 123159530176596)) (node (lf 1417261) (lf 14967087323) (lf 3309885) (lf 1417261))) (node (node (lf 40133315338247) (lf 68723570810909) (lf 66527500755045) (lf 3309947)) (node (lf 1237015) (lf 56630687899719) (lf 811059) (lf 138549740404776)) (node (lf 810742502202318980) (lf 123709085573321) (lf 3490067) (lf 139653010145376)) (node (lf 3288719399) (lf 123709890928797) (lf 3424585) (lf 3288719399))) (node (node (lf 42333143965709) (lf 69823216607263) (lf 16712016101) (lf 15771762704)) (node (lf 1228936) (lf 99135754527523827993837576) (lf 2040040) (lf 14228570196)) (node (lf 1384489) (lf 51132995510293) (lf 3244321) (lf 17047576702)) (node (lf 26941055115281) (lf 69825364418639) (lf 3473749) (lf 26941055115281)))) (node (node (node (lf 4630585349) (lf 33538661720085) (lf 15101313244) (lf 3228003)) (node (lf 936845489248256136) (lf 1556656) (lf 13429788191944845393964) (lf 117658348077086)) (node (lf 86441664369572614550798358) (lf 1794243) (lf 14093884496544365527102) (lf 16912449603)) (node (lf 1044931881915941000) (lf 53332287348809) (lf 3522863) (lf 1044931881915941000))) (node (node (lf 4764852231) (lf 4094124083) (lf 1062977070777794724) (lf 3482023)) (node (lf 10182836931262867980292) (lf 125907840344261) (lf 16040927409) (lf 16643981347)) (node (lf 29140078370853) (lf 7449862223) (lf 3350935) (lf 138552693194836)) (node (lf 4094009357) (lf 51133398294557) (lf 3350935) (lf 4094009357))) (node (node (lf 9740205138888510980100) (lf 12685107357) (lf 66527500754985) (lf 3506557)) (node (lf 12282159251) (lf 98531217785703672605851654) (lf 2040039) (lf 109963242962996)) (node (lf 1368103) (lf 14027448465) (lf 3293461) (lf 138553766936676)) (node (lf 91277957943850287122137102) (lf 139103053717661) (lf 3162443) (lf 91277957943850287122137102))) (node (node (lf 17043571204103) (lf 12819325111) (lf 128108474212521) (lf 92369446043676)) (node (lf 50029859676187) (lf 114912455598217) (lf 8523833403) (lf 15436529766)) (node (lf 31338833174537) (lf 12544182333624451366932) (lf 3260709) (lf 31338833174537)) (node (lf 1450159) (lf 123710025195735) (lf 3408215) (lf 1450159))))) (node (node (node (node (lf 155655) (lf 1450129) (lf 140202833862863) (lf 3440987)) (node (lf 113810124955783) (lf 17114325175) (lf 1925227) (lf 123155772080156)) (node (lf 85837127537679366701088780) (lf 647245) (lf 68727731888189) (lf 17047142526)) (node (lf 89464347826477860678582280) (lf 14295793812) (lf 3227943) (lf 89464347826477860678582280))) (node (node (lf 10000343173) (lf 11363464596172608667668) (lf 106993846205060452603936802) (lf 3424613)) (node (lf 3422740499) (lf 1614019) (lf 16980484269) (lf 11274616867)) (node (lf 18144022470673) (lf 6241755205) (lf 8389599329) (lf 125357748158536)) (node (lf 10994736881380318609442) (lf 1794139) (lf 3391797) (lf 10994736881380318609442))) (node (node (lf 10134560903) (lf 12819341499) (lf 56631493189671) (lf 3408249)) (node (lf 14295474325) (lf 125908377247941) (lf 130857723101360) (lf 13087604776)) (node (lf 88255274414894044026257412) (lf 16040714439) (lf 3178761) (lf 139652339056726)) (node (lf 15906250925) (lf 68725718556701) (lf 3293509) (lf 15906250925))) (node (node (lf 9731907717) (lf 12684992669) (lf 66527500509225) (lf 3342721)) (node (lf 14429642887) (lf 7896134315035445444742) (lf 2089143) (lf 15772057652)) (node (lf 100617059377319) (lf 15101206673) (lf 3293467) (lf 138553901154406)) (node (lf 11745419407) (lf 53332690034775) (lf 3342667) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 11289668610479358230546) (lf 140202699514015) (lf 3211615)) (node (lf 44531361898505) (lf 105015642808479) (lf 1007723) (lf 136349911810076)) (node (lf 990895282651873428) (lf 1695949) (lf 139104127525053) (lf 15033983072)) (node (lf 97318121808009) (lf 12617996333166656897094) (lf 3506473) (lf 97318121808009))) (node (node (lf 11074183301) (lf 12617949332) (lf 13134568226422340206628) (lf 3408231)) (node (lf 10403094675) (lf 55530505183301) (lf 13503584176538449985582) (lf 13422362659)) (node (lf 1297089471455674396) (lf 14832738501) (lf 3195139) (lf 136352864600136)) (node (lf 1532079) (lf 6376087635) (lf 3440955) (lf 1532079))) (node (node (lf 11208351879) (lf 68723570860061) (lf 13208364209916567142438) (lf 3539321)) (node (lf 99516339626117) (lf 8412670172895966150788) (lf 1007699) (lf 126455112319016)) (node (lf 125906229469349) (lf 53331750363153) (lf 3326223) (lf 15772418144)) (node (lf 12684992653) (lf 139103053766869) (lf 3342663) (lf 12684992653))) (node (node (lf 13490266249) (lf 9298010295745849426076) (lf 15638257833) (lf 12214992912)) (node (lf 10067542152) (lf 40136939708425) (lf 2039929) (lf 1491011)) (node (lf 819750800968704134) (lf 6107619411) (lf 3522845) (lf 16912449643)) (node (lf 16040452239) (lf 69825498701855) (lf 3375445) (lf 16040452239)))) (node (node (node (lf 106662426886276) (lf 33538661834773) (lf 6510338081) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 12752224432) (lf 68726792429645) (lf 98966650126366)) (node (lf 52228882882575) (lf 1695939) (lf 139104060407996) (lf 1925315)) (node (lf 1044931881915957412) (lf 122060220711062) (lf 3244331) (lf 1044931881915957412))) (node (node (lf 1006706695) (lf 104465886920854) (lf 128108474179749) (lf 3342701)) (node (lf 46731190509573) (lf 55531042021381) (lf 17114718415) (lf 15301640227)) (node (lf 417827) (lf 6376005711) (lf 3293443) (lf 126458065109076)) (node (lf 3288703013) (lf 1810525) (lf 3326269) (lf 3288703013))) (node (node (lf 40134925950983) (lf 11658900734477227950124) (lf 57731273498697) (lf 3391869)) (node (lf 47830836371475) (lf 47833655336967) (lf 679987) (lf 139649252048936)) (node (lf 1026915284316102788) (lf 14027448521) (lf 3178773) (lf 126459138850916)) (node (lf 4228259887) (lf 139103322218701) (lf 3457353) (lf 4228259887))) (node (node (lf 42333143932933) (lf 1432179320012783646) (lf 15638241481) (lf 136349106503696)) (node (lf 1212552) (lf 99135754527527676485877768) (lf 8523849851) (lf 14362787926)) (node (lf 26940786663461) (lf 12544200349672429731908) (lf 3326241) (lf 138555109113976)) (node (lf 11879702697) (lf 52232641437727) (lf 3490133) (lf 11879702697)))) (node (node (node (lf 2483200005) (lf 11363464596172608782372) (lf 123709958095056) (lf 3309923)) (node (lf 936845489248239752) (lf 1540272) (lf 16980484325) (lf 15771877406)) (node (lf 86441664369572614550765582) (lf 1925339) (lf 140203706269886) (lf 16913031292)) (node (lf 385069) (lf 66526963769431) (lf 3227955) (lf 385069))) (node (node (lf 2617434119) (lf 8254890043) (lf 127558718357668) (lf 3359091)) (node (lf 12147925139) (lf 112713432342661) (lf 15906709681) (lf 16912449571)) (node (lf 55528357437477) (lf 6375989263) (lf 3416479) (lf 139652204838996)) (node (lf 7315365933) (lf 53332555767885) (lf 3547567) (lf 7315365933))) (node (node (lf 9731907719) (lf 16980091067) (lf 57731273269289) (lf 3359103)) (node (lf 14429642899) (lf 127007486189767) (lf 2040023) (lf 123157382692916)) (node (lf 25841275035655) (lf 123709085556937) (lf 3211543) (lf 139653278580836)) (node (lf 11879702695) (lf 8265136760400524181660) (lf 3195211) (lf 11879702695))) (node (node (lf 25840603766799) (lf 12819325087) (lf 16712016073) (lf 98966515908636)) (node (lf 10404369013426366930962) (lf 1044949476249747652) (lf 114248139091603012690067514) (lf 1491051)) (node (lf 31339370061861) (lf 12544200348022960848916) (lf 3309861) (lf 31339370061861)) (node (lf 11879686313) (lf 140202833862875) (lf 3473751) (lf 11879686313))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 123710025097375) (lf 3178845)) (node (lf 927828394321764486) (lf 12819226783) (lf 893035) (lf 125354795368476)) (node (lf 85837127663781805736280084) (lf 745549) (lf 8389501021) (lf 13423370312)) (node (lf 89464347826477860678565896) (lf 120960574849172) (lf 3260711) (lf 89464347826477860678565896))) (node (node (lf 11074084997) (lf 103915996881045) (lf 1876069) (lf 3457381)) (node (lf 3422773267) (lf 1630403) (lf 69826438291535) (lf 12080021539)) (node (lf 53328528793629) (lf 7315497029) (lf 211114689265760) (lf 126457259802696)) (node (lf 1433773) (lf 6376104027) (lf 3473717) (lf 1433773))) (node (node (lf 11208302727) (lf 12819325083) (lf 13208364209916567371846) (lf 3449251)) (node (lf 12147925125) (lf 125908377182341) (lf 130857454665904) (lf 109962437656616)) (node (lf 99517413531813) (lf 16040845519) (lf 3211529) (lf 125359358771296)) (node (lf 12684992677) (lf 105181121531399715726917660) (lf 3342661) (lf 12684992677))) (node (node (lf 11342520453) (lf 16980091053) (lf 15638257893) (lf 85771570872336)) (node (lf 14429905047) (lf 8486430125394151096454) (lf 1892567) (lf 136351522422836)) (node (lf 127005338443943) (lf 8265082710607389065360) (lf 3326235) (lf 139653412798566)) (node (lf 16040452263) (lf 53332690001999) (lf 3178833) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 1482805) (lf 9371950412022486253726) (lf 3277151)) (node (lf 44532435656713) (lf 140200551768223) (lf 1941739) (lf 138548935098396)) (node (lf 990895282651824268) (lf 1679555) (lf 16980476124) (lf 15302418532)) (node (lf 128104447385737) (lf 12617996333166656897046) (lf 3522857) (lf 128104447385737))) (node (node (lf 13221666949) (lf 12148048020) (lf 13134550210374361710628) (lf 3424615)) (node (lf 1220629) (lf 55531042054213) (lf 17114718439) (lf 14227767331)) (node (lf 1297089471455658000) (lf 15906480325) (lf 3227907) (lf 138551887888456)) (node (lf 1925295) (lf 8255168603) (lf 3178813) (lf 1925295))) (node (node (lf 11208417415) (lf 33538661785629) (lf 1071984270166769830) (lf 3187075)) (node (lf 117110136283269) (lf 1630279) (lf 1007667) (lf 15771959336)) (node (lf 125906229502117) (lf 12396644407632502292552) (lf 3440913) (lf 136354475212896)) (node (lf 15906349229) (lf 123709890928845) (lf 3375433) (lf 15906349229))) (node (node (lf 7379454313395251101828) (lf 1564735) (lf 136904835915977) (lf 13087408144)) (node (lf 1228948) (lf 99135754527527676485877828) (lf 8121032761) (lf 1597622)) (node (lf 1035923583082487942) (lf 5839151123) (lf 3440927) (lf 16913358972)) (node (lf 1450033) (lf 69825364451415) (lf 3391829) (lf 1450033)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 106389051217826615441096736) (lf 3539297)) (node (lf 82209907429036952849055752) (lf 12752224432) (lf 68726792429613) (lf 12215107614)) (node (lf 86440483642843358226989070) (lf 1794255) (lf 2089087) (lf 16643981379)) (node (lf 1044928033423917192) (lf 48934106603593) (lf 3309867) (lf 1044928033423917192))) (node (node (lf 1543577607) (lf 66524279119913) (lf 129757943210180) (lf 3285391)) (node (lf 46732801187861) (lf 97926090784102505085681668) (lf 17114718383) (lf 15435874339)) (node (lf 811043) (lf 6375989319) (lf 3318163) (lf 15772319828)) (node (lf 4094042157) (lf 53332555817045) (lf 3162431) (lf 4094042157))) (node (node (lf 40134926016521) (lf 11658900734477227884572) (lf 57731273498665) (lf 3416479)) (node (lf 47830836371463) (lf 56630687948871) (lf 1666398938913718322) (lf 12215287860)) (node (lf 1026919682362613892) (lf 15101206735) (lf 3227925) (lf 15301697636)) (node (lf 7449485359) (lf 139103322218653) (lf 3490121) (lf 7449485359))) (node (node (lf 9887797121271134789636) (lf 1432213954964701214) (lf 15638241449) (lf 86871887822876)) (node (lf 17044376608787) (lf 99135754527527676485861384) (lf 8389615675) (lf 15033876576)) (node (lf 22542605918217) (lf 102762089264516544363790356) (lf 3178789) (lf 139654620758136)) (node (lf 11879702697) (lf 69825364418591) (lf 3539285) (lf 11879702697)))) (node (node (node (lf 4630683653) (lf 11363464596172608782356) (lf 15101313232) (lf 3342691)) (node (lf 1543675923) (lf 565315) (lf 15906676941) (lf 136350046027806)) (node (lf 855771350710796430) (lf 1053962173398220994) (lf 8523849849) (lf 17046683715)) (node (lf 483373) (lf 66526426882121) (lf 3277107) (lf 483373))) (node (node (lf 4764917767) (lf 4228341787) (lf 129757741613220) (lf 3391859)) (node (lf 14295408787) (lf 125908377215173) (lf 15638077617) (lf 17046683683)) (node (lf 29139809902597) (lf 14027448519) (lf 3514795) (lf 15772336214)) (node (lf 7315234829) (lf 68725987057749) (lf 3178821) (lf 7315234829))) (node (node (lf 11342520455) (lf 12685058221) (lf 66527500738633) (lf 3383707)) (node (lf 10671546503) (lf 113812943986823) (lf 2039991) (lf 125356405981236)) (node (lf 56628003282983) (lf 15101206733) (lf 3277079) (lf 15435915366)) (node (lf 12819243183) (lf 9298167940976811278492) (lf 3244363) (lf 12819243183))) (node (node (lf 9961593105863934074886) (lf 17114325179) (lf 16712016041) (lf 12215091228)) (node (lf 10404369013426501148690) (lf 936859236700815496) (lf 2072701) (lf 1925302)) (node (lf 26940786647049) (lf 121510330671253) (lf 3326245) (lf 26940786647049)) (node (lf 11879686289) (lf 123710025195679) (lf 3490135) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3227ec48d09f9 0xe323bdc2d30736 0x523bec2d707ce 0xe3a02ec05d00ca) (w 0xa240d8477f86d2 0x1a400a427f84fe 0x195c311478180c2 0x1e16130822c8f07)) (q (w 0x173c3c3c65f0bf1 0x195632b86548f13 0x12743c5c02f0595 0x1e3628783810706) (w 0x1e3e20383ff063d 0xde23c8c4d5071d 0x523c9c369072e 0x19723cac0bd018e))) (q (q (w 0xb041c2465d8cbe 0x18dc2c340cf819e 0x1ba424e86de8b0f 0x9f414381b08f2f) (w 0xa1e211844684fb 0x17b23ccc0cb0705 0xddc2fcc5f90cbe 0x144a1bbc369071a)) (q (w 0x17e41bd479b84c6 0x1e761b48399071a 0x150e2a1863d09ad 0x184a31ec6570bdd) (w 0x191c2f846138c2a 0x1e7e2ae80d88be3 0x6c23d0c47d09e5 0x9fc39e47a383fa)))) (q (q (q (w 0x80c14e47a58e6e 0x1ea61b184208f4f 0x1eae36b80cb0de5 0x1eb637380cb0e71) (w 0x15823d7c49d0a29 0x14fc2b545378a6e 0x1bac065873c8a7f 0x165c30885e28ac3)) (q (w 0xa5a2b5c1a50616 0x12dc26147b18406 0x16623dac49d0f67 0x19122ccc1a50a76) (w 0x10ba3dbc5a50cae 0x7040d847b989a6 0x169632b85a48f77 0x17ca3dec7190029))) (q (q (w 0x10bc1bd86270c76 0x1f060b282348f7f 0x1f0e11184d506f9 0x66a3e2c6150be9) (w 0x124c28a47c78406 0xf3c1e4831e8f93 0x18ae32f862a8f97 0x2b408f46218c42)) (q (w 0x47e26a837a815b 0x1f36238816b0331 0xd0c1d9832d063d 0xa6a3e7c41f0842) (w 0x30c07a47d18406 0x38c06d80148fa7 0x120410181988fab 0x1c843ea87048faf))))) (q (q (q (q (w 0x1f6e134829c8fb3 0x10f23eec6470cb1 0x9cc0d247df857e 0x1904297427184e2) (w 0x177a3f0c0070b2a 0x195c2e847e38c82 0x92411647e58bde 0x1fa60a0842e8fcf)) (q (w 0x10aa29cc53b0a71 0x17bc311837509a2 0x18542ff453b8a7a 0xf0405b83788a7b) (w 0x504231842e8bdf 0x1fae13d82988bff 0x9f23f6c6150bad 0x1fbe14e829b04ca))) (q (q (w 0x19623f8c2af06e9 0x14bc00345f18be2 0xd9c260452f8a62 0x1b6c15786de86cf) (w 0x1be415786f08a63 0x163e2a0858e8fe7 0x16aa3fac1670361 0x1f840d245418a82)) (q (w 0x16562ca81a48b57 0x6c22efc5df0615 0x18ec2ea47e184b2 0x14ac29480068bab) (w 0x14ae32785628a53 0xbd22b1c0af01dd 0x79404447f780a2 0x1fe603680f48113)))) (q (q (q (w 0x10b23f0c25f0fc1 0x5523fdc22109a6 0x8ac14e80cd0382 0xa72066c261045a) (w 0xb40aa87fd8382 0x7e43f047ff845a 0x1e4a400c29b0532 0x10cc1154803878a)) (q (w 0x9fa219c4f30a22 0x201614c829d03fe 0x9f20e2c1c50a21 0x8ac14c87ff029e) (w 0x201e1e28378829f 0x202607c80fb0ad5 0xbda405c6470cc1 0x1f7431247e58fca))) (q (q (w 0x70c12d81b08fbb 0x8a2406c29b0532 0xde2407c29d0382 0x1f82408c77f0bf2) (w 0x6c2409c2630ede 0x10fa12dc25b04ca 0x55411548158552 0x1ffc11548178352)) (q (w 0xecc1a1840e8fff 0x129c254856a9033 0x1e263c482f2894f 0xe4240dc04701e5) (w 0xb4c1cb87930bf2 0x9c117479386d2 0xa6a40ec0c701ea 0x1f8413e881f83f6)))))) (q (q (q (q (q (w 0x112a0a7c14f04be 0x174431682f302f6 0xe5c2ff86230cae 0x1f0a0bdc423055e) (w 0x174605b8253078a 0xa6c14e828104b5 0x6c412d87ea8f87 0x1fae3e1820103f6)) (q (w 0x20861ea835d0841 0x142a1d8c0fb0761 0x10b22f8c37d0be2 0x125c09e850b0fba) (w 0x10ce21987fe8fbb 0x1bc2411c2630ffd 0x1bd4169882588fa 0x209e26f84dd09e6))) (q (q (w 0x1a5c1cb83f706ed 0x53c1e287f30de2 0x8bc05787ab08fa 0x97c33f870302aa) (w 0x20743ff80cd1046 0x1bfc38281730dae 0xec425340cd884e 0x88c24a84d5040e)) (q (w 0x18142d384470a16 0x191c31d862d0cb2 0x188c31286270cae 0x15a20a7c4f50846) (w 0xec408386030cbe 0x146a07dc36d01f6 0x191c2cb866104e2 0x111c2f1862f0c22)))) (q (q (q (w 0x49407d84a70616 0x814136866d0472 0x107c1a384c50402 0xf2418f833106ae) (w 0x12541548381079e 0x53c216842f0926 0x1aa437f86ef0fba 0x83c21186fd0dda)) (q (w 0x92427a84ff0282 0x1e2a138c3f70206 0x10841c0838306be 0xe1401482ca86db) (w 0x9c433f437781ea 0x1e3c34b83b50216 0xf2418f8357083e 0x2bc1e786ff0dde))) (q (q (w 0x146c405862e8217 0x10b424a84a7088e 0x8e4092814f01f6 0x94c148866d0fba) (w 0x19fc13781df040a 0x42c1e98299053a 0x1e3c34b8377015e 0xc7c1ab841f07c6)) (q (w 0xdb41da83cf0792 0x11f4378817b0de6 0x1bbc382845109ea 0x1bf437686a90dfe) (w 0x3340a08423084e 0x136426f84dd0dea 0x1bcc1e8836c81f7 0x114423e86f102f6))))) (q (q (q (q (w 0x137c37784dd0dea 0x33407d8703084e 0x1bd426c882709e6 0x1be2066c4df09ba) (w 0x13cc06680fb88e6 0x80413e40cd89be 0x107a085c299053a 0x100420f414f86ae)) (q (w 0xd1c25c417b86ae 0x16aa11cc41f098a 0x3e407b807b00fa 0x1ee092811b023a) (w 0x33403ec4df0df5 0x17cc2d385d0819b 0x46e23484f281f3 0x3ba138c63b0c4d))) (q (q (w 0x3321b6c0f3004a 0x77414d40cd8236 0xa0410081b086ef 0xec614c829d04f6) (w 0x185426985a90445 0xdd431385f50bfe 0x3e41e280b70c76 0x96a07cc141055e)) (q (w 0x190a1e9c7c303f6 0x9ec0d845698f0e 0x174628f87728b2f 0x204c3b586ff09ca) (w 0xa6414d81dd0fc2 0x119422d87268beb 0x180e40e87d48bff 0x1e52302c2010539)))) (q (q (q (w 0x1c6411686239036 0x18960f1876b0fc2 0x78c118804f02d9 0x8c6100827e809f) (w 0x189e37f851f0e0a 0x1442118c2310539 0xa4440b862f893a 0x189c38182310216)) (q (w 0x5b43f08009053a 0x8c60b981e30dfe 0x123c31dc5110edd 0xa740e081b10cb3) (w 0x188a32fc8130456 0xa740e081b10e2a 0x1f82311c22d0456 0x9ec32f86230ba2))) (q (q (w 0x13c3128231050a 0x13e0b985f503c6 0x6c43f087fd0455 0xa0428f865e8463) (w 0x1dac11845d184f6 0x8c22fac28104f6 0x147c39742318ee6 0x189628f87048c47)) (q (w 0x189c14e478b8e06 0x1ffa313c27f04be 0x77c3dd478f8c5e 0x1eee12f880e8f57) (w 0xa6c3e1c1fb0fc1 0x13fc32f47dd8532 0x8c232fc28104f6 0xa0413d84e50ba2))))))) (q (q (q (q (q (q (w 0x174606583848463 0x147c14c82630e39 0x8c411a87d90faa 0x1e3a118c4e5103a) (w 0x5cc381878f84c6 0x984061822c8ffb 0x202e13f881e8fff 0xbfc1d9832d07c1)) (q (w 0x203e1b1841f0842 0x206e1b2836300dd 0x202229cc539000d 0x494083810900e2) (w 0x20261fd839480e3 0x7ec14d81eb0989 0x20a60668700904f 0x1f72415c05705ed))) (q (q (w 0x20a428f87050c4e 0x3ba313c7fd0dfe 0x17d411a46038c06 0x1e543ea80f3008e) (w 0x1c643018719018e 0x8c22fac627019a 0x17d431380cd009e 0x98c32f8298809f)) (q (w 0x17d626f876a8463 0xa7414d82810fc1 0x189e28f876e8c07 0x108c224465f8ee6) (w 0x8d40f281228893 0x77411a428d851a 0x1f76211844a8f2b 0xafc0aa47fd85a6)))) (q (q (q (w 0xc02414c22f070a 0xa6a416c36308d6 0xda4403482f84fa 0xa0440f48318732) (w 0x207e133825d0362 0x20ce02782370dca 0x1baa41ac0470029 0x20cc37484e50a3e)) (q (w 0x6c2419c04f046e 0x1ba241bc26704ba 0x1b941d848398a3e 0x20ce419804f046e) (w 0x20d6079836d1069 0x9b241dc0b7100d 0x20ea41ec1a7035a 0x17e61b4877f0bf2))) (q (q (w 0x108420f8819101d 0xe5c39683630f02 0x1dac1e9868d0bf2 0x36c069838b0e32) (w 0x1a7c1fb851706e2 0x6c21e9c4ff01c2 0xa6c262827b039e 0xa043ca829a8bf3)) (q (w 0x1ec09f82228f2b 0x191c30a856f0b52 0x1d8a03dc5d30bae 0xbc421c82d308ce) (w 0xd2c1af82a90596 0x1cb438c84210702 0x107c1a385f88adf 0x90c25345f986ae))))) (q (q (q (q (w 0x25c04a80730226 0x16a428d822302fa 0x18542a785ad0cc2 0x174c2eb807b0c8e) (w 0x1144233856f0ec6 0xd7c1d282cb0872 0x10841c0840f0696 0x1da42fc87cb0836)) (q (w 0xe2c35d87170e32 0x1dd427a82490a2e 0x1a7c09283f7106e 0x1b9c3b5825b0d1a) (w 0xda4408407b809e 0x1dd40fd8836812b 0x13943bb83d30ed6 0x1b9c11982990536))) (q (q (w 0xe12089c04f1066 0x8ce07a817d8052 0x44c39c42438192 0x20cc38c87d50486) (w 0x73c40d82388227 0x8d413d82930362 0x96c068800f02de 0xf4e1b887950ed6)) (q (w 0x25a2d6c76b0761 0x112c253817900e6 0x153c33086310a36 0x174c2eb86470c2a) (w 0x134c103856f074a 0xd2c1af87cb063e 0x1da411c85f900f6 0x13d435d87170e32)))) (q (q (q (w 0xb4c22e88370eea 0x1ddc1fb87630e5a 0x96c346869f024a 0x73c02786e70ed6) (w 0xa4c0d881b3038e 0x19d4137828304f6 0x20d402e8781046a 0x16b41e98739017e)) (q (w 0x1c643b581730f2a 0x2bc1b684e909ca 0x44c079805101de 0xe3202ec833009e) (w 0xa0c11a407b85a6 0x44e2758740812f 0x15c202ec83300ba 0x137c02e41258b7a))) (q (q (w 0x1b5c11b870080bb 0x13c02e80cd02f3 0x176170882c809f 0xae418587e30b81) (w 0x180c3e183b0819b 0xe9612f86048473 0x1d6a1e9c2630459 0x5522a7c72f055e)) (q (w 0x222015c02b0392 0x124425c4089809a 0xba615382e88393 0xb92173c2a705cd) (w 0xa9416642e5854e 0xb2615282c8859b 0x126a165c2a50595 0x121c24c449b890e)))))) (q (q (q (q (q (w 0x58e09981628933 0xae2106c1350419 0xa8416d42b9853e 0xb6e24484ac8543) (w 0x12aa15bc29f056d 0x122c21244ab8912 0x5160988144884b 0x1ff2031c0630f99)) (q (w 0x9ac0e2445588aa 0x12b615287ce838b 0x129a25cc31b0f19 0x14d400344a78912) (w 0x14b629680068a6b 0x2a2003c533000d 0x16440d240a98aa6 0x6962c981a48a67))) (q (q (w 0x8320edc59b03b5 0x167c10645538b3a 0x8362d0820c8adf 0xc2a2b8c5db0615) (w 0x178418545918bba 0x166e2f1830a8b27 0x1092185c5e50615 0x187c212459d8c36)) (q (w 0x168630e84248b3f 0x135a212c6190849 0x194c27e44d78c7e 0x135e32b84d689fb) (w 0x15b2054c6150151 0x16f42a8456d8b7a 0x76e2de81da8aa3 0x16022d6c64f0b6d)))) (q (q (q (w 0x193c29945818c9e 0x15c632785708a67 0x15e2212c64f0849 0x194429645798ca2) (w 0x69632881a48a5b 0x15222c8c6510b21 0x19042ab45498c82 0x161632085848aaf)) (q (w 0x17222dbc6410b81 0x19042a945bd8c82 0x1676320859c8aa7 0x170a2bdc6370af5) (w 0x18dc2a545c18c6e 0x170e31b85ca8a97 0x164a003c637000d 0x18442ad45938c6e))) (q (q (w 0x159630885648ab7 0x14d22e2c6110b89 0x18442cd45358c22 0x16e62dd85b88b37) (w 0x15fa2a6c5bb0a99 0x16ec2b3457f8b76 0x162e2dd858a8acf 0x15d22dac5bb0b69)) (q (w 0x1c5400a45758b76 0xc5618a80148b77 0x52152c2a50029 0xa9c00a45c98d56) (w 0xc3e1878014854f 0x5218dc31b0029 0x1c3c00a45cb8d8a 0x175e38380148ba7))))) (q (q (q (q (w 0x522edc7090029 0x1c8400a45dd8e3a 0x178e38580148bc3 0x522f2c6ef0029) (w 0x1c3400a45f98e22 0x181636c80148c07 0x52308c66f0029 0x4c18f40158d02)) (q (w 0x36006831e8027 0x167a008c011063d 0x4dc2d0431f826e 0x109609b84248b3f) (w 0x12e22cec1370b39 0x94c07c44b98622 0x16860a087fa81f3 0x87230ac1410861))) (q (q (w 0x17230cc1410f72 0x1184392461b80c2 0x81c2d5461d88ca 0x89410f813f0412) (w 0x11d415f83028c3f 0x1e0c30c463186c6 0x4c3de46198b4a 0x18de3b5800d0022)) (q (w 0x11d41b182c30605 0xff420280108587 0x65c0e081588c7f 0x18e0b5847100c6) (w 0x5ae1b184810601 0x121c0dc83270ad5 0x1b820cbc42d085e 0x130a238c6db05a6)))) (q (q (q (w 0x166a257c46d095e 0x1cc2320c3f507e2 0x1d72323c75d055e 0x1dfa327c73108be) (w 0x117c39746518732 0x36c30246538eb6 0x7fc2cb460581c6 0x165e14e829903f2)) (q (w 0x8aa32bc2810535 0x6c440b8661805a 0xa7414c81c503be 0xac08741c587a6) (w 0x14843bb402b8452 0x18f408f821e821f 0x5842d5411f8b4a 0x98c0e245ab82be))) (q (q (w 0x7fc0fc81b0838b 0x19be1da87c883ff 0x68613b81a104f1 0x9de382828b0d2d) (w 0x9dc14182850d45 0x4e4028818684ef 0xb7e16f82fe84f3 0x1dcc00680110bc1)) (q (w 0x1aae25285108d03 0x126a362c01f0861 0x14e42e341b98372 0xa7e14f801f056e) (w 0x14ea15bc48b0859 0x112229dc4950566 0x192236cc1d703a6 0x108c278842d04e2)))))))) (q (q (q (q (q (q (q (w 0x98c130868e8c93 0x10aa383c2970ddf 0x50c36247098846 0x1b16131822a8287) (w 0x1c2e192832b0861 0x143a386c79b0ed9 0x121c15b470f8926 0x1c4601882a4856f)) (q (w 0x174a252c4a502a9 0x174e00680130022 0x46408e823f01f9 0x8fe13586aa823b) (w 0x4c00680110bc5 0x1eec414426b8e7e 0xdd2355c0cf0182 0xcb4165436b86d6))) (q (q (w 0x30438ac383070a 0x4c340400b8016 0x7ec0d840c18ee6 0x8fc13f46818402) (w 0x1986330822c847f 0x128e25183d90a1d 0x144433084a50455 0xab424a842a894b)) (q (w 0x125619782ca855b 0x26404d802300f1 0x1e606982348047 0xba204dc353083d) (w 0x98c31743438686 0x1a406380f48cc3 0x1c763dd827e8e33 0x143a390c3990129)))) (q (q (q (w 0x3c0374781893a 0xdb407780f301a2 0x1ee640f83b08f1b 0x17c23e1c6c30d9e) (w 0xdf2265c4cb09a2 0x10ac26686290f8a 0x2032266c4cb0a16 0x1b0a2f8c2850f2a)) (q (w 0x147c369462989ca 0x137c36147c98f86 0x1b463e486d10f97 0x1b4636886290da9) (w 0x1f3614e84bd0a21 0xa62032c06501e9 0x1b323e7c3a504fe 0x5523eac6c708b2))) (q (q (w 0x3d23f1c031086a 0xae23fdc0ef008a 0x5523fec5290b7e 0x13a40b7480d8f76) (w 0xa620f2c1e5101f 0xd2c262481184d2 0x9a41ed8512902f 0x12f625e829687b7)) (q (w 0x1efa3ddc7bb0fc5 0xd8c26447bf855e 0x20661b1841e8fc7 0xeb61d383ad06f1) (w 0xa7414c82470f55 0xe0401783828f57 0x207e25b851c9037 0x1472414c3650839))))) (q (q (q (q (w 0x8a2416c4b5080a 0x100404d47ab8f56 0x20ce13485148137 0x1f6a41ac34b0839) (w 0x34c077483f8406 0x144a421c3911083 0xafc1c2484584d2 0x12d4206851c908f)) (q (w 0x212e13385109093 0xe12426c359083d 0x3d2427c383065a 0x1144279485180ce) (w 0x215623984f290a7 0x3ca42bc05f0331 0x1194278485980c2 0x217606583d290b7))) (q (q (w 0x1e9a42fc4031031 0x78c14d486184c6 0xb0a431c1f7032a 0xe6427842c380d2) (w 0x219e02880f290cb 0xbfa434c35f0841 0x11fc279486b80d2 0x21b627a854288ff)) (q (w 0x432241c1730905 0xd8c181410d8186 0x147c272871e90df 0x1bb438987b90e36) (w 0x21ce05f884690e3 0x13c242cc0e310b1 0xed438748758c8a 0xa1411a470f8856)))) (q (q (q (w 0x1bb626f86ec90ef 0x1bb637688710e2d 0x8ba438c3d10701 0x2f411748798196) (w 0x1b4079487b829a 0x8dc3c1887490fb 0x3400985da90eb 0x8aa2edc7370022)) (q (w 0x7d43d1422b829a 0x59c0fb81988f47 0xd1402482e882cf 0xb320fbc2fd0606) (w 0xbca017c02f06fe 0xb3622a82d302ee 0xcae19583a70615 0x14e21a2c03102a5))) (q (q (w 0x40243fc0b30172 0x3840434101848e 0x12e04482350096 0x21e01680250325) (w 0xe12044c1010241 0xccc1504101817e 0x91e35c82388243 0x4dc09982d30895)) (q (w 0x220628f86ba8667 0x4dc09882af085d 0x1af435c87b89107 0x38c06d85c8910b) (w 0x222635c83b0910f 0x18fc009800d0b91 0x13cc35d488b880a 0xccc23e86ac911b)))))) (q (q (q (q (q (w 0x91c354433388a2 0x4400985c8848f 0x32c3fc488f801a 0x8ae12c822a9123) (w 0x1f3c1d2880b0fc1 0x88c12986788f9f 0x4c409a80af018a 0x223233cc2470d4e)) (q (w 0x1ad2277c45109de 0x13bc279842f08e6 0x4dc09883850552 0x13be2d286790f06) (w 0x1afc33cc2850fa1 0x1aa4405c6a50a3e 0x13bc35d888d846e 0x13be12386a70d5e))) (q (q (w 0x87412488890d51 0x1a9c2d2813109de 0x211a277c135048e 0x10dc25081530192) (w 0x118435a82bf0fbe 0x169622882470d4a 0x2fc07888870d51 0x114c35b80630b92)) (q (w 0x18c418186b50582 0x91c2d2806d06c6 0x138435f406388a2 0x1ab422c86b70a3e) (w 0x1acc03186ae81e3 0x1a9a031c0f10a4a 0x222a078c247111a 0x108420f83cf0792)))) (q (q (q (w 0xe7c35f86ad06c6 0x149427886b30a3e 0x1abc35c806301e2 0x13ca031c4ef0c8a) (w 0x18b426d86b70666 0x18e03186bb09de 0x1adc22a86211105 0x11cc23486ad0d6a)) (q (w 0x13cc228813308fa 0x92444440f180c6 0x1a9c0988135043a 0x1afa098c6a9048e) (w 0x168c2a184f509ca 0xda409b81350262 0x202a031c0630d52 0x91c3538063046e))) (q (q (w 0x3c435d40638d52 0xf5c289406380c6 0x4c626f86a881e3 0x1082099c2490531) (w 0x221209ac41b0682 0x223a031c6a900c6 0x92433741378d72 0x91e27186be843b)) (q (w 0x1aec03186b10a46 0xc416443038262 0xd0618186b28667 0x5ec1ea83cb026d) (w 0x18c35883410836 0x11f61ea88688683 0x1acc20083fb026e 0x1ac435e83410606))))) (q (q (q (q (w 0x4c4440413780c6 0x18c3588247026e 0x4c6151859e80c7 0xc7a09bc2a30b39) (w 0xa8c21242478546 0xbe196802e8547 0x59a181c4530fb9 0x984086416788da)) (q (w 0xc7e243832a821b 0x1922195c3cd0971 0xf0c29d434188a6 0x116c2308754884b) (w 0xedc1de830a8973 0x14ee21187e889df 0x14ea2cec5ff0fa9 0xdd22cfc45310ea))) (q (q (w 0xe5c15785a58fca 0x18c3fe45c986d2 0x9c4166842e8bff 0x17b42f9862b0baa) (w 0x108c1cb83690fe2 0xcbe1978514859b 0x32c2e887bb10f1 0xc421a82ca8c5b)) (q (w 0xb4c2234435909e 0x1d1c291875c8c93 0x174e3ac85d28cdf 0x1a9638184e50ef1) (w 0x1b52353c5250ef1 0x2406846a988c2 0x18341fc46ad801e 0xe42358c5910d5f)))) (q (q (q (w 0xee41ba46b385a6 0x18c29c85ff0616 0x14a42aa80ba8d6b 0x6d40a246b780c6) (w 0x19606380648d73 0x1aee06e80bd01dd 0x15a6328856910c9 0x1af6065880d10f1)) (q (w 0xe1a35fc0cb10a1 0xc3c18d82a507be 0xfb41f587448637 0x1a6c1f486a2870f) (w 0x148c3bc4387870e 0xc6a1f6c52507bf 0x149431d431b8196 0x147c3a9463b891e))) (q (q (w 0x1eee43d800a8d37 0x8b23eac51f0ea1 0x63c07a47dd8196 0xc6a3efc0cb031f) (w 0x98413186bf10ae 0x1afe0c680f48637 0x66418d806d0015 0x2e06586bf029a)) (q (w 0x1f7c005818901e9 0x32c11787dd0196 0x19a409586768017 0x49c09486668257) (w 0x4c308412b8256 0x6263398011001a 0xc6e1a984050839 0xd4e02280490729))))))) (q (q (q (q (q (q (w 0x1b421cac5cd0541 0x1c2308c04f10fa 0x18c253407180c6 0x187e031861e894f) (w 0x65a2d5c0630b55 0x18c294419780c6 0x1e03180068a53 0x14e2296c0630a59)) (q (w 0x18c297453980c6 0x14d603185348a5f 0x16522ccc0630b31 0x18c299459580c6) (w 0x69603181a48a67 0xa7a2b5c0630ad5 0x18c43f429f80c6 0x14a6294854480c7))) (q (q (w 0x180a2a2c4230f7d 0x1d34009800d0022 0x19a629c830a8ccf 0x132a339c25b0539) (w 0x150c111c2230852 0xdf42fb85ed0a82 0x88e269822286fb 0x1322214c23710b5)) (q (w 0xcba265c363093a 0x9c0ca432d865a 0x1fd4227432f8332 0xb5403182468cef) (w 0x14b43cf46bf85a6 0x1efe04f86b68f3f 0x1f7e1f383e50bbd 0xb041c4802505fd)))) (q (q (q (w 0x1fa610186ce8fcb 0x123c24883630981 0x202e24785108ffb 0xc4c21b83330871) (w 0x11943f44333891e 0x211e292876e901b 0x61a024c04905c9 0x16f415048578282)) (q (w 0x13c36745bd8bbe 0x80c3a684f110b7 0x20c431e85250c8a 0x32c06187370d16) (w 0x11cc0aa4875815e 0x9ac27586fe90f7 0x1dcc28f865890ff 0x196614986ff050a))) (q (q (w 0x2ae07980ab01e9 0x220606d80e30b75 0x1dac441c4df0dfd 0x8141b346598cb2) (w 0x123c18c83130922 0x1fa622d87e886cf 0x221624782bf086d 0x32c35d87fb0e21)) (q (w 0x1fb417b839f04d6 0x15c02781870b1a 0x7bc39583670666 0xc7418c82050312) (w 0x4e421b82a90626 0x123c260834b0872 0x143c42343338922 0xc64333848f07ba))))) (q (q (q (q (w 0x1f4c1b3c31d0626 0xccc3fe888505f6 0x10dc21c84c1068a 0x1b3c24784910356) (w 0x211a17dc8550ed6 0x199c1b3863b04d2 0xcce18e83130632 0x61c17b81391029)) (q (w 0x1934325858f0fda 0xbde24782370852 0x6bc3ee85251025 0xd341d182f70dca) (w 0x199c199876b00ae 0x1dac18e83190626 0xb4c073826a85ef 0x1bfc154823505e6))) (q (q (w 0x61409c815b087e 0x192c2c787ed030e 0xc6418984f10c9a 0x39e02b848f063a) (w 0x107c1e884030cbd 0xe7c39b826b0842 0xbdc02780e70742 0xbec25f84750e56)) (q (w 0x624367865903de 0xc4c18e8319040a 0x1d6442a876b0fd2 0x9ae27286fe81cf) (w 0x21fa17bc5230ee5 0xbee1898319063a 0xf7428785210edd 0xc7418c83130cce)))) (q (q (q (w 0x12fc2104333891e 0xccc14c826307c2 0xc74189862d0ffe 0x9ac3b9865909e6) (w 0x1dbc409880a8667 0x21d43b7434d835e 0x1af21b3c6c5045e 0xe643958737019e)) (q (w 0x20740aa40cf873e 0x1dac06781ab06ce 0x39c22b84270666 0xa7a067c2fb0d9e) (w 0xe3c169822106de 0xfdc2b483930f22 0x8d406980e10d3a 0x1e1c0c0815b02c2))) (q (q (w 0x1934321858f0a82 0x167c2788341064e 0x1dcc22b865903de 0x39c0a082fb04d6) (w 0x33c37286cf046e 0x39e06480f4819f 0x8d444081ab80d2 0x1cac39b885902de)) (q (w 0x6bc067839f0732 0x17d417d84410cb2 0x113a067c2030dfe 0xe5214fc15b059e) (w 0x80c42d42fb8a72 0x13c43b985230e9a 0xcce067876109c2 0x1cac29187fd0e99)))))) (q (q (q (q (q (w 0x1384228880d0ee6 0xcce06787610666 0xccc1b3c4db0ed5 0x215a199c0cf0ec2) (w 0x119c39585d300ae 0xc64189845108d6 0xa7c17a436f863a 0x1cac4068057030a)) (q (w 0xdbc26087fd0696 0x1b3c027834d0dca 0x1d3410282030312 0x46c3b5851f0a46) (w 0x12440f784e10ee6 0x123c18e83190626 0x19342c780cf0ec2 0x626199864b0fda))) (q (q (w 0x1cda14fc04f0da1 0x1dac15383990192 0xbe423780f50156 0xbe618c82e50e7e) (w 0x1ff2189c0bf01dd 0xb94067876105f2 0xe741b342e58632 0x33c3b082e50e9a)) (q (w 0x1d8427381890e7e 0xe7c1b342e5819e 0x1cfc395818905f3 0x1d8417282e305c2) (w 0x1743a642e1819e 0x18426d876b073a 0x33c3b082f90e56 0x5b4235844e80bb)))) (q (q (q (w 0x6ac2dd80ab00da 0xb840d7849109d2 0x33c3b082f90e56 0x139c39f405d80ba) (w 0x624067876100ba 0x1dac1cc873e80bb 0x1cdc0c484db09ce 0x176067876100ba)) (q (w 0x14ea067c48f0a1d 0x4fc0c34189855e 0x6be294805a8357 0x62e023818b02dd) (w 0x130a170c45d0599 0xb8e247849100ba 0xb9615783b906d5 0xc0a17cc5ab0895))) (q (q (w 0x1472199c16105b2 0xf44067436784de 0xdae2728772819f 0xd321b7c2830535) (w 0xd36441876b0a3e 0xc2a014c0290711 0xeec28d85390672 0xe342678021064a)) (q (w 0x197410f822506f2 0x3542a0863d0f0e 0x1914321811f01ae 0x21941cc85690c9a) (w 0x1c4c24283f706d2 0x47e05b88830ed6 0x47c1c7c4eb0e7d 0xa0c34582490d3a))))) (q (q (q (q (w 0xa6c3ed829d04de 0x1cdc1a686e500ba 0xf5c419411f819e 0x189c08f86fe872b) (w 0x47e441876b0e9a 0x14423b85c90eb1 0x184407984c30e56 0xed41a5809501a6)) (q (w 0xe641fb841b083e 0x1cdc34e840f016e 0xe54067836f0d16 0x123c18e83190922) (w 0x1bfc1c5851700ba 0xd34441876b0dca 0x220c3b58627053e 0x1d3408f86ff071e))) (q (q (w 0x2561a585a480bb 0x17602e826b0ee5 0xb8a067c3650989 0x1daa02ec05d08a2) (w 0x17602e888305ee 0x1bfc02e851706d5 0xe4020818480bb 0xcdc1c8411f8542)) (q (w 0xc0c19c82da84d7 0x6e41a081750892 0x5d636c86350c72 0xb6e2c98609078d) (w 0xa82171c4091051 0xb962e6830b05ca 0x19fa17bc2b306e9 0x1c12181c69109ca)))) (q (q (q (w 0x13a4381431989d2 0x58a19cc765063b 0xd360c1818703a6 0x1dc21b5c0410305) (w 0xe5637e838f89ca 0xe860a2819f0419 0x5140c2819d02c5 0xa720b1c34d0d72)) (q (w 0x25c35043a384c6 0x13f42a143dd8e06 0x160c2be81628813 0x1c0a225c52d0a6a) (w 0x1ae40c2446f8f36 0xf4c3ad44858306 0x6c17685fe891f 0x7660ec81848923))) (q (q (w 0x12fe27484e50ecd 0x139e36b84e50dd5 0xd3227ec5350419 0x69419d8583088e) (w 0x60c0c381d30ad6 0x11ac1b182fc834b 0x2f403085dc8a53 0x153c38c80ef01e6)) (q (w 0x1e6c3a8453b8f36 0x15a4069853a8b1b 0x1ea42984593884e 0x164e21385930dba) (w 0xae06182610055 0xac342459f8606 0x4c27285e48b4b 0xd7431f83fd001a))))))))) (q (q (q (q (q (q (q (q (w 0x1bac18d84210836 0x147c2cf86dd0a62 0xde41da85931062 0x191431e837b084e) (w 0x1741cc836910ca 0x15dc2c281628637 0x58a2c9c5710bbe 0xa8c12385770b16)) (q (w 0x150c1d485928b17 0x164e22580a50b16 0x167e15882d10cd1 0x150c2bf84450909) (w 0xae405283a90b8e 0xfc19285ff019a 0x1b743d486da8b77 0x146c13787070b93))) (q (q (w 0x174e1da83a90776 0x98c40987950e05 0x98c3d745f5853a 0x7bc2fa85c88c4f) (w 0x16ec2e4c021030e 0xed4326858f01a6 0xe3416b82d30ad2 0xe6443286430f0e)) (q (w 0x67413a45bb86d2 0x7bc0c08145033e 0x111422185d30a36 0x171c2a185ad0afe) (w 0x29406a83a90b7e 0x6c24880cd0572 0x163c16982d70b76 0xfc192865d0c9a)))) (q (q (q (w 0x21943218787071a 0x5162b483690732 0x171c2c0857f02c5 0x67e2e482b90b7e) (w 0x67c15882d10b25 0x163c069864306d2 0xc941da88650c9a 0x34c0a28867007e)) (q (w 0x21943218787071a 0x5162b483690732 0x11bc272879b0ef1 0x1bac43b86d6833f) (w 0x1e6c273419f833e 0x5141da82758d4a 0x9843d541458dda 0x17418180c3021a))) (q (q (w 0x1b5c2f8867c821b 0x43602e810d0dd6 0x15a41da80d30a3e 0xdec0a28831028a) (w 0x2194322863d06f2 0x51618d83690732 0x1ffc34488070e19 0xde41da81450dc6)) (q (w 0xe6443286450c7a 0x57c2b5414586d2 0x8f42a142b185ae 0x110e27087648637) (w 0x1bbc289802b0d1d 0x1ba4422867c888b 0xf043ff83028b03 0xefc1da85230b02))))) (q (q (q (q (w 0x18f41bc81450782 0xe641b488650c8a 0x147c0e28750828b 0x17421384e50ea6) (w 0x147c3308750838b 0x7143a384e50ea6 0x1c0a0e2c6dd0dee 0x208c352458189ca)) (q (w 0x5e627281788b27 0x38c00a45ad8dd6 0x1a943308592802b 0x71429285230b5a) (w 0x5162768145009e 0x19c202dc09300b5 0x150a0e2c69905c6 0x712171c48d0916))) (q (q (w 0x21042b441c58f52 0x16ee0a2848b815e 0x12ac28d45c9841e 0x1652255c30909f2) (w 0x147c3b645d383e2 0x13c1e987d48be3 0x83c0a280af0b92 0x4ec0db82248b93)) (q (w 0x1afc27c8542836f 0xda415782ab0b3e 0xabc225463b8166 0x2bc420463f803e) (w 0xd8c23a82fc8cb3 0x197e0de849a85fb 0x199e0a085a1044a 0x9cc28d81d703b1)))) (q (q (q (w 0x4ec2a182070b2a 0x167c1a682470752 0x199c2ff849105a6 0x1e0c32685410b1e) (w 0xde41bd83250cba 0x18d429786450c7a 0xfc29685830a72 0x21943218787071a)) (q (w 0x75e2b483690732 0x76602e87b90df9 0xfc37681d70f3d 0x21943218787071a) (w 0x75e2b483690732 0x1ebc02e83b10df1 0xea6141829884e7 0x50433ec24904e5))) (q (q (w 0x75c1048221043e 0xed427f864d0a82 0x18f41b4839906f2 0x1a2e43281d90c8a) (w 0x4fc15a867d0449 0xdec32685410d16 0xda41cc8379076a 0x19f643286450c7a)) (q (w 0xd340c381b90681 0xe6415980ed00a2 0x18d4432864d0b1e 0x185410e86188373) (w 0x5040dc821d86ea 0x1e0c31e839906d2 0x6e627f88650c8a 0x1a2e02e87b90df1)))))) (q (q (q (q (q (w 0x9ca34ec2fd0d05 0x1a2c34e826907ae 0xb3c154863b04e7 0x1e04345463b816e) (w 0x1af61ba83b50d3b 0x191431e82170c76 0x14b42c181d90372 0x2bc03180b30172)) (q (w 0x190c3c3838d007e 0x34c1b4839910ca 0xb4c1a641d98ad2 0xaa4139863b85da) (w 0x2dc167864d0b1e 0x2e429685830372 0xfc05780630166 0x21943218787071a))) (q (q (w 0x15a406983690732 0x34c0dc81d90d7a 0x18c05786450c7a 0xfc05c852d0b06) (w 0x21943218787071a 0x2cc2b483690732 0x6e62dd86ed0cfa 0x76602e87b90ded)) (q (w 0x172441c41b98372 0x147c0eb42738372 0x1c0c1d486a083af 0x219c0c2467d8a3e) (w 0xa5411a81ef02b6 0xa5638186a10506 0x35410f82490cf9 0xeec12b467d8412)))) (q (q (q (w 0xd34158851f0777 0x165429985850b5e 0x61c10381d3036e 0x6c11082250306) (w 0x19342a0858f027e 0x190c3c3838d007e 0xde41bd83250ad2 0x191431e83690732)) (q (w 0x19f40eb46bd90ca 0x15042b486ed0d7a 0x196443285f10c9a 0x6e60dc82730ad2) (w 0x6e402782370db9 0x16141a641b98b92 0x75e0c185950562 0x9ce3be877b0199))) (q (q (w 0x149a0dcc5230371 0x5042ff859f0772 0x149e29c8665064a 0x18ec28486670bfd) (w 0x18d42c18527044a 0x163c37685390a5a 0xc943c1864d0a82 0x191431e837906f6)) (q (w 0x190c3c3838d007e 0x15a41b4839910ca 0x13943ae4527846e 0x144c14a45c98df2) (w 0x35410f82490a12 0xed406982370412 0x75c2d783ba852b 0x14240db81d30a66))))) (q (q (q (q (w 0x8940c18187040e 0x149c09f801b0442 0xa5401f83250dda 0xdec3218787071a) (w 0xe64322863d06f2 0x19342c7854106d2 0xe5411b856910ca 0x170416882b8852b)) (q (w 0xf1c30386090ae2 0x166c09843bb864a 0xa8a284c2d105a6 0xae406685bf05ae) (w 0xeec28285430a12 0x166c20442d7864a 0x5121ddc2d10a12 0x1cba14ac1b9052a))) (q (q (w 0x9a433f44098f52 0xf0c1dc85de8a4f 0x7ce0f985d28773 0x16be3a383d70d0d) (w 0x170639183d70d05 0x1be22e9c2370915 0x174c14a460989ca 0x74c0d781828ba7)) (q (w 0x1bb4297859503e6 0x1b7c11c86f88b2b 0xbb431f466580ba 0x934285463f85a6) (w 0x122c14a424d89ee 0x1bdc11c86dc852b 0x1742e98295009e 0x16ac2ca8180852b)))) (q (q (q (w 0x13843aa448b8dda 0x16362c686dc8b2b 0x16ae34488450ed9 0x8241dd831b043d) (w 0xc6e1b485090b3e 0xeee3b884e10ebd 0x13bc031831b06f5 0xb441b483b7077a)) (q (w 0x174e32c83788637 0x150437683bb0636 0xfc322863d0c9a 0x1dec2b48399071a) (w 0x8dc43286430f0e 0x6aa18dc52506d2 0x4c20d5c5ff0922 0x8f4171854304e6))) (q (q (w 0x171409d85b504ae 0xae410f82210b8e 0x8f63c380030412 0x81c0e9839503ad) (w 0x4fc0db82210306 0x8f42ff84910356 0x15042c786ed06e6 0x191431e85ef0c9a)) (q (w 0x190c3c3838d007e 0x15a41b4839910ca 0xef41db831b046e 0x16543c084428357) (w 0x1de43c0875c836f 0x1e1c1da877d036e 0xdec03185ab09de 0x17bc37683b50356))))))) (q (q (q (q (q (q (w 0xe3401f86450c7a 0xe6443286430f0e 0x6ae11b856906d2 0x191431e85d30ad1) (w 0x8dc432839906d2 0x14940dc82950356 0x6de2dd81ab852a 0x8f635282771021)) (q (w 0x9ce0bc8661091d 0x9cc18dc3d30dd5 0x2bc0db85250d4a 0x6e427681ab028a) (w 0x16c412b41ab852a 0x6f410482070a5e 0x88411283bf056a 0x1bb41bc837b0b42))) (q (q (w 0x6de0a085ef046e 0xdcc30a865f0c31 0x1bb40318635077a 0xe342b4803f036e) (w 0x150431e86430f0e 0x1e0c1b483990c9a 0x6f611b88650c8a 0x5d60c381750699)) (q (w 0x95e27285270a21 0x17434887eb0e09 0x139412b870284e7 0x4841a0849304e6) (w 0x5d40d78129082e 0x5042c782370f3e 0xfc29685830b9a 0x184c31581b90dda)))) (q (q (q (w 0x1bb403185ef0c96 0xfc0db80b90166 0x190c3c3838d0ad2 0x1fc43c1864d0a82) (w 0xa540de83750566 0x8dc43286450c7a 0x14940d5839906d2 0x19640a2403f852a)) (q (w 0x1de2090c569007e 0x164c0bc41298636 0x6e427684270252 0xfc0a280af0356) (w 0xfe14a85250242 0x1a22090c7810c11 0x167a094c74b07ae 0x10da0a2c2ab05aa))) (q (q (w 0x10fa0bac49d08ea 0x139437841798272 0xe4406b80628357 0xda415581450616) (w 0x6de1fa83f10166 0x20640dcc4e50ded 0xe41b541ab8356 0x18c06b8391037b)) (q (w 0xda41fa83f10616 0xf8c15781aa852b 0x1e0c31e821c8637 0xc6e1b4831b043b) (w 0xccc27284e10df5 0x87415987df0a5e 0x190c315839906d2 0x19143c18141056e))))) (q (q (q (q (w 0xe6418d823710ca 0x8dc43286450dda 0x60a10ec0b30172 0x6f41c8803d006e) (w 0x1c942e08780837b 0x5d4391431b9032 0xaa4155831b0e8e 0xc2c38582f682eb)) (q (w 0x1e04090875c85ef 0xda41bc83b50d4a 0x9cc24e82568243 0x48435280b70b92) (w 0xd5c02581228243 0x107414180e106ca 0x1a7438187510d42 0x6f212bc379076a))) (q (q (w 0x1274185806302f2 0xda434e85af0252 0x5d415480b70dda 0xda434e83b506ea) (w 0x1fac3474129816e 0x95c05b81290e06 0xfa41fb83ef07e6 0x1e1c1f183690242)) (q (w 0x14bc319412180ba 0x1c2c15a82090cce 0x5041bc837b0442 0x9cc10e85808253) (w 0x5040de8129016e 0x190c2c781210f0e 0x191431e8783007e 0x8dc432864d0a82)))) (q (q (q (w 0x5d61b483990dda 0x5d41f783f305ed 0xadc0de812900c6 0xe641b481210282) (w 0x15042c7803f0dda 0x19143c1863d0c9a 0x8dc43286430f0e 0x4a60dc87528243)) (q (w 0x8920bac05505e9 0x14e20bcc13b049e 0x88415a831f0412 0x5041bc837b0b42) (w 0xfd43cf8390843b 0xad41048337049f 0xda41bd8221043a 0x122a10ec1410dda))) (q (q (w 0x147c1ca4257840e 0x167c127830a85ef 0x8242ff853905ee 0x93e376839906d2) (w 0x57c1fc84a70899 0x14e409b860d01aa 0xc2c2ef85910ad6 0x11340bb82f48637)) (q (w 0x18ac2e382470572 0xc7e32587ed0c86 0x5de0bf817703b5 0x16fc151815f0899) (w 0x6840bb82f50572 0xfd418f85b90b32 0xcd419e833b07e6 0xb5c2a183910636)))))) (q (q (q (q (q (w 0x87c09d824b0a0a 0x18ac12782e30442 0xefc41d864b0fda 0xdec1d683790786) (w 0x191432187870c7a 0x8dc432864d0a82 0x5de1b483990dda 0xbd40c281f106a1)) (q (w 0xb5402a85e902ba 0x57606685910ad6 0x7cc13981c50371 0xbd40c282b90b6e) (w 0xfd41c88037007a 0x57419b833507e6 0x4ec376820705ee 0x4c20bfc237037a))) (q (q (w 0xbd422682b90b8a 0xcd419d8037007a 0xb5c0ae85430722 0xb8c10f824b0a0a) (w 0x5dc0de813b02fe 0x20ec32587ed0c56 0xde41e183bf076a 0x1e1c31e837b075a)) (q (w 0x163c2a086450c86 0x1bb411b88650c9a 0x692098c3690732 0x9440e982f703ae) (w 0x60c0c384d3040e 0x4fc00d8221044a 0xeb41e181310002 0x163c376837906f6)))) (q (q (q (w 0x190c315864d0a82 0x2194322863d0732 0xe42098c369046e 0xa542ff879f0c76) (w 0xdcc2858487064e 0x14b42c18215099e 0x2e41b48217037a 0x9aa0aec6ed0166)) (q (w 0x14bc14a83b90f3e 0x2cc05c8369037a 0xbdc0bbc3c30dda 0x163c10b815d06ea) (w 0x190c3c386550c9a 0x2194322863d0732 0x5760988369046e 0x51435f83af0a85))) (q (q (w 0x1bb40db879f0722 0xb8c05980b90f0e 0x6ac139417f86d2 0x5fc29283e30343) (w 0x18f41cc883b0a3e 0x2194321815d0c8a 0x5fe0988369046e 0xebc2858493087d)) (q (w 0x16440db86ae834b 0x210a0dbc0b9019a 0x1bb40db81d3866e 0xda43c382e3015e) (w 0x6dc15581a0836f 0x19541f185c9034a 0xaa4322863d1076 0x6f410d851f0272))))) (q (q (q (q (w 0xe64326858f0f0e 0x190c0ae837302fe 0x484098836910ca 0x484292803f046e) (w 0x68606c839082ff 0xc2c2af833707ea 0x1bb41b48063000e 0xbca003c0b30172)) (q (w 0x45a0d2c2d500aa 0x3f40f881d5025e 0x4dc2a184f70ad6 0x10416c803b030a) (w 0x1e1c06b83910072 0x1bb418585750ace 0x147c1fc403b85c6 0xee42c8860d0076))) (q (q (w 0x4942c786ed0732 0x219432182e30c9a 0xf0c1d383bf06d2 0x5dc09d800703a6) (w 0x5fc1ba83a70786 0x2bc059815d05c6 0x19342c7803f0262 0x48441d86430f0e)) (q (w 0x2194322863d0732 0x95a01dc369046e 0x108c1a08543092e 0xc241d7839105f6) (w 0x5dc003879f0fe2 0x87405c80b3052a 0x50421282b7037a 0x1bb41cc83690076)))) (q (q (q (w 0x19342a0858f007e 0x1e1c32287830c7a 0x48411b88650c86 0x1acc1768162800f) (w 0x14e4052803b8722 0x11bc36b40fd8572 0x4860cf87d909ca 0x17d436e82fd08e1)) (q (w 0xe8c2ee4131859e 0x4ee30280e301b6 0x4ec38183a30dad 0x61c0f786650262) (w 0x166c2c4834d0882 0x4841fb81a10dda 0x16442ae83b50f0e 0x104c0c1815b0dda))) (q (q (w 0x5c00180210036 0x15f42c485bf01fa 0x1bb42cd85710616 0xeb4326858f0f0e) (w 0xde41bd83250552 0xe6443286450c7a 0x161c1a640fd86d2 0x1e7c2af80210036)) (q (w 0xe4422380a501b2 0x3f419b833b07ea 0x18ac3c384d30dda 0x18f41bd864d0b1e) (w 0xe641b488650c8a 0x3f62be83a081b3 0xae419b833502e9 0x6f407e85c50b36)))))))) (q (q (q (q (q (q (q (w 0xc9406c80050002 0x1fb41bc837b075a 0x1914325858f0c7a 0xe641b488650c9a) (w 0xfa06cc7870dda 0x13a43a441318826 0x4c40aec6f70277 0x33429c80a50d66)) (q (w 0xda41d383250616 0x13c01f86ed0732 0x1d1c33086dc814b 0xca408241638ea2) (w 0x14d4106830b0482 0x16cc12a41758a72 0x41c19481bb0b36 0x5d410580a7020a))) (q (q (w 0xf9420a823d0606 0x15b40b183eb07d2 0xda405283790bee 0x1c01f86ed0732) (w 0x8ec08340a5809e 0x4cc08341758482 0xc0c0ba84fd014e 0x104c20a823d04ee)) (q (w 0x15b40b183eb07d2 0xda4052837b0bee 0x1c01f86ed0732 0x4c42c640a5809e) (w 0x29e0278007076a 0x166c07f80750209 0xc0c0ba820d0aca 0xfa41f28415047a)))) (q (q (q (w 0x17dc0b1856d07d6 0x29400180a706f2 0xfc376839906d2 0x4a203ac04f000e) (w 0x58a052c3e707e6 0x952053c04f000e 0x3fc08281070376 0x8342a985650b62)) (q (w 0x15b411e830302ea 0x4c41bc85f7082a 0x29c1f583e907ca 0x13c0528075000a) (w 0xfc1cc836901b2 0x1e0203ac787000e 0x191431e8379076a 0x2963b6839906d2))) (q (q (w 0x219405383e9071d 0xfc3ab86fd014a 0x219409880a6814b 0x1d42f6864306f2) (w 0x1d61cc8369014a 0x29607b80d50151 0x121415c85c50af9 0xe4401b803d05ea)) (q (w 0x2a60008337066a 0x154242803d0721 0x166c066857d05aa 0x48206ac0010152) (w 0x8400d818302b6 0xfe40528539002e 0x1e5c28740178dda 0x8c431386f88037))))) (q (q (q (q (w 0x18f41bc83b50036 0xda443283990c8a 0xf7402681e48037 0x1a8414180e10246) (w 0xfdc00d80218e06 0xc2c16d860d002e 0x3541da83e30b22 0xdec1d68379064a)) (q (w 0x192c3f686450c7a 0x190c3c3807505c6 0x1c432864d0b1e 0xda41cc86ed007e) (w 0x5c1f98274802f 0x191431e8379076a 0xfc1cc836910ca 0xde200bc0a7000e))) (q (q (w 0x2194322863d0826 0xa6200dc39906d2 0x9dc2d6804d84c6 0xfac1f486a50036) (w 0x1c01f84ed002e 0x6e07185dc802f 0xfc41fa80d50cd1 0x15f42c4803a80eb)) (q (w 0x354066803b813e 0xfd400f80750c82 0x18fc1c8407587e2 0x7c37683690f3e) (w 0x3b2053c5ff014b 0x1a8c070822f04f2 0xf4c27340d98e0a 0x3fe05780f78d4a)))) (q (q (q (w 0x3542cd803b0149 0x1bb41b4801f0556 0xee00f86ed019a 0x13f411781390379) (w 0x1bb40d182e30146 0x3ba066c787015e 0x1b5c34a80d581c2 0x2bc1e980af020b)) (q (w 0x1a82083c0ff07ee 0xfdc083870301aa 0x1c01f80af01fe 0xfa42734017802e) (w 0x35413b804c81ab 0xfa435283e907d6 0x3562338436809b 0x41e00f814505f5))) (q (q (w 0x48602e871d0531 0x6c2098c05d04fd 0x174256413380ba 0x56e02e827c828b) (w 0x1f820b1c05d0fdd 0x17412d417580ba 0x42e02e810a82ef 0xec20bfc05d0471)) (q (w 0x174417418380ba 0x68e02e8836833f 0x320d8c05d1001 0x1742cb400d80ba) (w 0x6ee02e8804836f 0x420e9c05d03fd 0x174009401180ba 0x75602e871c8027)))))) (q (q (q (q (q (w 0x1f3a0ebc05d0d01 0x17411f41db80ba 0x7c602e87b883cb 0x1e8a0ffc05d0fd5) (w 0x174339420b80ba 0x85602e8676841b 0x1b6a02ec05d0fe9 0x13fc00b42179032)) (q (w 0x76c3bc421b82e6 0x86c00385250dd2 0x86e0b9803f07d2 0x15ba0aec04f02b9) (w 0x150c05d8499049a 0x6d4151855b0c6a 0x15dc2be857f0af6 0xe4401e8485030a))) (q (q (w 0x6f400282d500aa 0x3f42a140558f0e 0xae42df85c50546 0x6f4002801f00aa) (w 0xebc01d40558f0e 0xda40548055091a 0x5c003803f0732 0x1954326858f02e6)) (q (w 0x1fb432187870c8a 0x1561b988650c96 0xe442a182ed0b15 0xda4052809f0146) (w 0x163c0b980070732 0x219432187870c9a 0xa8c2a140a5803e 0x1ad415c80a30b7e)))) (q (q (q (w 0xda401d83af014a 0x1bb4003803f0732 0x19342c78173002e 0x190c3c386450c7a) (w 0x7c432864b0fda 0x27c3cf403b80aa 0x33437140a58dda 0xec052826a819b)) (q (w 0x3343c3803f00aa 0x190c326858f003e 0xe640b9800710ca 0xdc242403b86d2) (w 0xf61c8803d00ab 0x3f60de86b9023e 0x3f405282a10721 0x183430785790b86))) (q (q (w 0xc1c155851f07f2 0xe641b4803b060a 0x5cc00b8007007e 0x190c3c3864d0b1e) (w 0x8a201dc01f10ca 0x85c36e40fd82ea 0x14cc0e880fd023f 0x6d42ad80bb049a)) (q (w 0x12140c285770afa 0x4e41c880390082 0x57400281bd01ae 0x7cc0494039815e) (w 0x112c297824d035e 0x27c08881150f7e 0xbf437840418dda 0x172413981b909ca))))) (q (q (q (q (w 0xe4416781070162 0xc9c19480390082 0xfc403a83210556 0x33401d83f707ea) (w 0xda41548373003e 0xfc1f186ed0732 0x19342a8858f002e 0x190c3c386450caa)) (q (w 0x574432864b0fda 0x7e0b980070436 0x15c42bd83370079 0x2ec06685550ab2) (w 0x1e1c37680050002 0x142443686b08003 0xe4405183370b7a 0x1e1c37680a50d6e))) (q (q (w 0x14dc19b81a08073 0xd342c185890b22 0xe40018019003a 0xe00087870dda) (w 0xc37e84e90ebd 0x20a4335400382ba 0x28c28185428073 0xd3201dc6ed0d6e)) (q (w 0x4dc01d8019003a 0xfd41ca83b90b0a 0xf0c000800307ee 0x7c1ba83c5074e) (w 0x1914321858f0c7a 0x5c0ae88650c9a 0x1bb4003839906d2 0x610d8173007e)))) (q (q (q (w 0x48414d81e102e9 0x1f9c28540038a3a 0x1954243848d0dc6 0x1ffc34440198c8a) (w 0x13943a9401d878a 0x86c02786f70a3e 0x4e425d843c803f 0x7bc06c81810a3a)) (q (w 0xf8c00386650536 0x2194326858f007e 0x29a01dc27702e6 0x1bb4003803b02c2) (w 0x19342c780af02e6 0x2d405886430f0e 0x18f41e283750552 0xe641b488650c8a))) (q (q (w 0x58402a83908077 0xf62bc852d05b2 0xfc1fc83070075 0x2c405a803d0c1a) (w 0x19342c786430f0e 0x5cc00386ed10ca 0xe4201dc3690732 0xc1419b80a9014a)) (q (w 0x86c01d8000807b 0x18f41e28375007a 0x192c3f680b50c8a 0x19342c786430f0e) (w 0xfc003801f10ca 0x139c1b4839902e6 0x1f62000c173000e 0x6ac07787310e32))))))) (q (q (q (q (q (w 0x1d4155811f0077 0xf8c37680070002 0x86c0578173007e 0x190c3c3864d0b1e) (w 0xf141ba864b0fda 0x7c43286450c7a 0x628f839906d2 0xa01ec7850d21)) (q (w 0x139c001c03d03aa 0xf8c00380010a3e 0x60578173007e 0x4371801d0031) (w 0x5cc003801f10ca 0x60b98017015e 0x4a200cc29f10c9 0x5433f401d8a4a))) (q (q (w 0x43406180c7017a 0x20c41da84e70006 0x2194322863d06f2 0xe641b4801d053e) (w 0x5cc01f83e3000e 0x147c0b980170002 0x14c2000c173002e 0x1fc401d40039032)) (q (w 0x191431e83750006 0xe641b4829f10ca 0xf8c00084270252 0x2bc0b98007007e) (w 0x4a200ac5250a3e 0x18f428f86450032 0xda400a83790a4a 0x1b7200ac1730732)))) (q (q (q (w 0x1fc08b40178b4a 0x74425b8367025e 0x20aa00cc03901fa 0x15342ba8019106a) (w 0xcdc17285bd0d62 0x1404f80a10722 0xf8c376839906d2 0x4941e1803f074e)) (q (w 0x190c3c3863d0c9a 0x9cc057864b0fda 0x4e421584230a3e 0x1e0c1b985070862) (w 0x5c14f88650c8a 0x541da83bf078a 0x5cc0038001084e 0xdc04881c48033))) (q (q (w 0xfd403b812d0722 0x15cc19b8335067a 0x155c0d285710a96 0x2ec35b85550ab2) (w 0x50c218813d0032 0xdcc28f850704e6 0xe9c376839906d2 0x19342a883c3007e)) (q (w 0x190c3c386450f06 0xa7c432864b0fda 0xed41df83c5002e 0x1c0008427002a) (w 0xac341401982e6 0xf8c00b80031032 0x641bd82af007e 0x2194322863d06d2))))) (w 0xefc1e28017053e 0x1c2138015076a 0xe000839902e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4464580495180378578985),(1,37783396452461740366143529),(3,50779349004302458756177961),(5,123159597981865),(6,119860593524869),(8,119860593524871),(9,119860593524883),(13,9297983254904349687932),(16,1135029163163353118),(17,62871669684270893469147278),(20,990909025943101573),(23,125359158239381),(31,50779349004306307181355049),(36,963883583378350217),(37,927845989125062799),(38,558499686483943476),(39,15099961385),(45,370271081356612996638038617247378606964740),(46,1040433780048076967),(49,15089819494550180372486),(50,12147892357),(56,3166850113202627131669033295454382120826470417),(60,104465886920727),(61,103366958029716727928602697),(62,16711991398),(67,792726454291046533),(68,549711270947250233615007760526),(74,4239281126499911338646651638677512),(75,100616455315606),(77,123709488226505),(85,1204360),(86,7010478902823754031246),(96,1144034165945630846),(103,1071986468787191953),(106,129757876101316),(115,14295302277),(120,139103321948317),(123,81372317188148),(124,2535551290943898797158613677056029),(125,136904835514468),(127,69277554475029),(128,14295793811),(130,98965979037726),(133,1540255),(135,1144050653183541345),(137,136351723749462),(141,2040039),(142,47525620721578901624694724067850338318),(146,3547423),(149,711654512695975969),(152,17114325164),(153,12483674284),(154,15101296847),(157,123157584068704),(162,123709018398917),(167,15101313231),(173,12819202207),(177,11812462749),(179,127005338443912),(181,1013420430365892744),(186,12685058222),(187,12685000861),(188,93089354384378223936118804),(189,15101255887),(190,117107921592453),(191,1499317),(193,1540279),(196,881444743842984925567394422825),(197,1035925232752582793),(199,128104447385748),(203,484579372508127609298420768501293839138852),(207,11812569247),(209,16980091054),(216,12752167057),(219,12617965713),(220,17114595424),(221,17114300561),(228,1144045712428351662),(233,12483698833),(235,1523889),(236,16980377696),(237,2089141),(242,140204712648885),(248,2072759),(251,72241878047169870420320452),(255,1499293),(261,12483698857),(262,11812585629),(266,71939646596761015184359593),(273,51177813389013529809865595747207389204),(277,125906632220841),(281,14295400581),(289,1745029),(291,224307217989731),(312,3481957),(313,17046683676),(315,12818825246),(323,13208364209916567396422),(326,999899734335545494),(335,15100870713),(338,108311694327940),(339,109411205955716),(342,107599010100150317097787465),(344,144296839210555928168030771995941166981159),(347,1603340298196131876),(353,125909182521477),(356,954875284611965060),(357,1026932878649892996),(358,2109625644956638050465994297081897),(365,2515281263158786803703400460992540),(367,7674777890300112208007),(368,255046176864326375480163336233),(371,1035941177416278150),(372,1035945575865442438),(380,3991977687542609296293890848450006720660520964),(389,15053020595190753755202),(391,112709740839044),(393,14295416979),(394,113809252466820),(396,17047543934),(398,16913326204),(405,139102919499976),(406,139101979844796),(407,1044931881915957381),(409,108203325431501441642864647),(412,16912449638),(416,36573991003988746660413476),(417,1035950524204638342),(418,887308094182588581),(425,122060220211335),(438,1228933),(439,12282364063),(443,12752117927),(446,170161456236156128327495548679529095905300),(451,1144031963700273247),(458,1032299),(466,1482925),(468,12617965727),(489,16980025492),(493,16980287645),(495,1144052852139696225),(502,139654889152609),(516,1135030815920455752),(532,13872496527367905648681),(537,1139547607540342952),(538,8597142115033665544340),(546,8412706189046654664732),(548,13208364209916567396390),(554,13208332683068834390054),(567,120958494351484),(574,16980385997),(575,2039977),(577,9150634525732254580777),(586,1067478469435760772),(589,1639378441399271468),(593,16980287693),(594,1139536062668251304),(597,945896811412457682159788343342),(599,1148547662855143593),(604,1035953266741813289),(606,130307765813436),(607,12281954406),(613,9335097462319765594288),(614,63140865368410444705342629295335899156),(619,1878068121400131634),(627,12080627764),(659,139100905979932),(660,1040455222471213252),(661,3186971),(662,1769950938648330244),(663,1787965337157812228),(664,8412616116498780954676),(669,68916889100660299409301573),(670,3514711),(671,3514653),(672,3547445),(674,2109625644956490467504556098224148),(676,3252489),(678,3350799),(679,9298185943824139460677),(680,3547409),(688,1143996227424780340),(689,1228821),(692,36573843389496063554945046),(694,3547421),(696,14352044320389790793794),(698,3350817),(704,17114824828),(710,1008927271132332084),(711,3547433),(718,1035937876733272169),(734,2150187984958800258232302042628102),(741,756685010740740136),(744,14295793845),(746,3481929),(747,900800198816596040),(749,981901280825409620),(750,1134987379439861884),(751,14610298737421724516418),(752,1143994578694602878),(753,963850593599782998),(754,100065357119620),(759,102762273731957281459183645),(760,138546988916843),(764,1035908187637710950),(769,1008886589873487968),(776,123708548235321),(777,3514721),(781,127008694149255),(782,1026930674324283433),(783,419245489656327940694835022079390155702278),(784,2941285),(785,1135017065783959624),(786,139650191564921),(788,17114136616),(789,3383655),(790,128107400306856),(791,16980418748),(792,1031448024021803144),(795,1117012568181407864),(798,3416405),(803,9371972920119111884869),(804,108202919607636519910301769),(807,9371972920119112179817),(808,12618117933655130808342),(809,9298185943824139755625),(811,12282364079),(814,3383679),(823,1144039664711049316),(828,17114259625),(837,16980410468),(845,1144037459044016224),(850,16912466044),(851,1144052852273913953),(852,9371702663459204046949),(853,959377233696587923),(854,954862087519248519),(861,14429888659),(872,1376296),(886,67),(900,13134568226422474448964),(901,13134550210374026240036),(903,107603732466633186743132228),(906,1026937826451816580),(908,13490364549),(912,36573474445607390108893204),(957,103366958043230825345597513),(958,103366958043227526810714191),(959,12617996333166656921622),(960,16980418780),(961,3416421),(963,3383639),(964,103669226351078687398985736),(965,139654889652345),(966,64080447947945132453707920),(967,16980025512),(969,31133234447846165530722324),(970,12282355862),(971,1067452076055625780),(972,14765695157),(973,16980345013),(974,36573474423088291454156820),(976,2040009),(978,954868135906754644),(979,1540265),(980,15101296841),(982,1116974629257904180),(984,12752224425),(985,1148547662922252463),(986,9408979015856314253487),(987,3088693),(989,959376683940782227),(990,1116972980930379896),(992,855784546259771542),(993,16979918888),(994,3514709),(995,127554691563656),(996,92367500550184),(997,16711483432),(998,16980451516),(1000,1556649),(1003,110512261349512),(1004,139648111247486),(1005,16979984541),(1006,14295728309),(1009,1062977070509400240),(1010,8117526773515532419205),(1017,1026930678417760325),(1019,99136972084698533870510150),(1020,13490266260),(1021,1212551),(1025,102763306745121808962527252),(1028,1013430327111630998),(1031,824254400596074630),(1035,130857722839121),(1036,15101313225),(1037,14765695109),(1039,140202632265903),(1040,139103322087625),(1041,139103523217576),(1042,136904835514440),(1043,15839396015),(1046,140202833731774),(1052,1135006070667681844),(1053,102763306749625409194074141),(1054,1135011022027219100),(1055,16979927197),(1060,140201625632927),(1061,16980476077),(1062,123709957988497),(1063,14295867540),(1064,11342610565),(1065,2039913),(1068,13490380935),(1070,16980287669),(1071,140202833797321),(1072,16980025513),(1073,127555094257828),(1074,13872496536164938457144),(1076,15101296845),(1077,936859236700815493),(1079,1044958822098567304),(1080,139103322153156),(1081,125908377215123),(1084,14295670948),(1085,9187527981989809660036),(1086,13490266262),(1096,117111478722729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc00185f10729 0x1a9441184e68007 0x1d4441186dc802b 0x1c01f804f009a) (w 0xc000842702e6 0x561f48014802f 0x6fc1a7805b030d 0x20409e8341032e)) (q (w 0x13ec224815f0562 0x108c09684d70a32 0x15242a685750bce 0x177c18585710b7a) (w 0x5407b83f707de 0x28c04f8391066e 0x18ac1bc80af0162 0x154431e87830f0e))) (q (q (w 0x193432286430b1e 0xda4002801710ca 0xfc37680070732 0xad4001842702e6) (w 0x1600082b3055e 0xce200ac4e90ec9 0x14bc199810507a6 0xfdc1f783f30bbe)) (q (w 0xad4159800501ee 0x5cc3768007007e 0x190c31580030002 0x191431e8379015e) (w 0xda41cc801710ca 0x2194322863d06ea 0x161cc8369002e 0xfa41e0844509cd)))) (q (q (q (w 0x1c642ee4017876a 0x1e6c07180db0a9e 0xdea00cc46f0a76 0x18f4273801901fe) (w 0x163414f88650c8a 0x5c1da839906d2 0x42138003000a 0x5e0b9803f000e)) (q (w 0xa6200cc79b0041 0xa0c3ca801d8346 0x1ba436b869501c2 0x1c00b83f70032) (w 0xc0b9803f07c6 0x1792002c005076a 0x17e200bc00d0026 0x6600680130022))) (q (q (w 0x1b8c00084271045 0x143b68173000e 0x80c1b740018006 0x80c13b829a8007) (w 0x9ca002c0010da2 0x43684007816e 0x8612f8130803f 0xa62015c29b053a)) (q (w 0x7d40fe81750262 0xde00f802b8056 0x4c201cc0010c51 0xee14d829d04ca) (w 0xa1414d403d8406 0x19fa01fc2030dee 0x80c10686d7016e 0x80c14d8289050a))))) (q (q (q (q (w 0x10bc108837c8083 0x13626682230a02 0xa1412486d70fe6 0x80c40c829b053a) (w 0x9c4322865b10ca 0x17cc31e87c50a82 0xfc02083790bee 0x109c1f1839906d2)) (q (w 0xdc01c86a507d6 0x5fc3824037800a 0x191c124804c807f 0x80c40c8865053a) (w 0x150413886450cb6 0x17dc2f9863d0f8a 0xfc375800706f2 0xdc36a87790ea6))) (q (q (w 0xf8c000839906d2 0x1e00283eb084e 0xde036848110dd 0xa6414e81fd0261) (w 0x12bc02f81708083 0x128423b819b032a 0x128421d404d8292 0x5d202ac4770292)) (q (w 0x1be202dc14d10c6 0xa141448131009a 0x252026c2030536 0x66c26482a900a2) (w 0x9b40a484a100aa 0x16c122870503fe 0x206414e829b0e62 0x149423b82030ea6)))) (q (q (q (w 0x7c02687790eba 0x1c1f1839906d2 0xb24033819a800f 0x16e12e820a809b) (w 0x1d613181e50f61 0x172a002c3eb0009 0xa6a03bc00d0026 0x99c12e81310416)) (q (w 0x1c00f807f8082 0x2460f887048103 0xa7414c827b0415 0x68c10586568127) (w 0x27e049809584ba 0x204050c6d50e0a 0x207a003c0070002 0x108c2164081851e))) (q (q (w 0x21404481228147 0x1b40b5408581be 0x2961a587f68113 0x1a14000803d0d91) (w 0x29e00383bf078a 0x14364807f0ea1 0x19fa002c001014e 0x1c0a01ec6c3007a)) (q (w 0xed420d40a780fe 0x1600283e3000e 0x1400383c504e5 0x2a643e8730800f) (w 0xdba058c2690125 0x4050405b80b6 0x1600280070ef2 0x1494003c679014d)))))) (q (q (q (q (q (w 0xac36b401f803e 0xe601c802b8cf2 0x2861b18481098d 0x6e200dc01b0e05) (w 0x139401e401f803e 0xe405b803d8002 0x4c40e784ae814f 0x80c169829b0df6)) (q (w 0x184427280410de2 0x34c1c688650da2 0x18f439087870c8a 0xf441d83c50bda) (w 0x14000839906d2 0x7e053801f0072 0x7c00080070c51 0x7e0088076800f))) (q (q (w 0x5a01cc87d0e5d 0x9ec09940178022 0x1c01f86ea807b 0x10641d8272807f) (w 0x18f402080950ef1 0x1dfc2fd87050126 0x436a839906d2 0xb4c274876680ef)) (q (w 0x17ec31e8040814f 0xda438280a7071a 0x1dc06980a90732 0x436a8005007e) (w 0x1e540d14041800e 0x1de438280a78126 0xfc03b80d30082 0x1c00086d5000a)))) (q (q (q (w 0x1b040bf86c2800b 0x16c04940078002 0x10628f8004807f 0x8ac23d820b0335) (w 0x7f40ad405b829a 0x67a03bc299053a 0x1dc133825d0416 0xf6140803c80ef)) (q (w 0x98c054c17f0e05 0x1e00380410f4e 0x64c0cc847702b1 0x2ee0f886d6816b) (w 0x14003851f0dd2 0x3360f886a0800f 0x1d9206cc68b0eb5 0x5a404b403f807e))) (q (q (w 0x7c43a8403f807e 0xfe169803e812f 0xfdc00180410199 0x1dc3814003800a) (w 0xfdc00186970082 0xa0c00e4003800a 0x1b4c36180e1051a 0xfdc00186930082)) (q (w 0xe002800107c6 0x7601f87890719 0xe434182690751 0x3840768051003a) (w 0x9bc3e8401d8ff2 0x10c424d819d0956 0x18e427c84d7048e 0xb4c03182db0c6a))))) (q (q (q (q (w 0x141b482d505a2 0x15a41098219016e 0x198c2fd8783000e 0xfe1cc877f0a7a) (w 0xeac047808d0231 0x182c2a383c700b2 0x2cc37680630a5a 0x472028c0b9016e)) (q (w 0x182c2958575025e 0x4ba02cc3c70c0e 0xd4408c85eb0aea 0xd402c83090756) (w 0xbcc177805100a6 0x2cc3768001007e 0x18040928007016e 0xe643bf85fd0baa))) (q (q (w 0x13a43c08764806b 0x1c2c17780d905a6 0xed402080350646 0x1e0c00385690432) (w 0x1dfc2fe85d50bf6 0x1cba01ac3990006 0x34c01a86830162 0x2dc00e80cd0ff2)) (q (w 0xe6400180af000e 0x76208804106d2 0x29c01ac1ff0d1d 0xe60538038807f) (w 0x1c05b801d007d 0x29c00a401d8082 0x34c01c80d305a6 0x17b43c38651002b)))) (q (q (q (w 0xda400e837b0f3a 0x7602080030732 0x1400e8523012d 0x11b4227401d8082) (w 0x1e7416782d30df6 0x68c0f180b703d6 0xa7414d86f10cfe 0x1c10187a90fb6)) (q (w 0x7438183b50006 0x148c37b40398082 0x1400e8039007f 0xd60f88034803b) (w 0x15414d827b04d9 0xd408180950406 0xaa415780d90126 0xe40f884088073))) (q (q (w 0xed40208007041e 0x20fc3414039803a 0x72c09940518e5e 0x68c14b851504f6) (w 0x12043eb819b02ca 0x19bc157872300da 0x148c3a882030f02 0xed402080050a2e)) (q (w 0x1fca01cc039003a 0x741da82eb0f02 0x14e02080390e06 0x1bc400e82a9006d) (w 0x1c0a00ec03900a6 0x7401f4053907e 0xe3200ec039000a 0x17b43c38651002a))))))) (q (q (q (q (q (q (w 0x104001839906d2 0xde405b8034802b 0x1c00e8041002a 0x85200ac3690732) (w 0xb4c16786fb08da 0x2843c386f1071a 0x68c1bc81eb0bda 0xa6c05b826704ba)) (q (w 0x1bdc101867f053a 0x54381852300a6 0xe641b48041003a 0x1f240018007000a) (w 0x1db2000c0050002 0x1bf41ca851f03e2 0xaf417f40018002 0x1240cc400386ba))) (q (q (w 0x1e2038636800b 0xa7200ac05f0bc1 0x1c3c1ba401d838e 0x40bf8700806b) (w 0xd8c0a2403988fe 0x1b9a01bc0370112 0xe6000803908fe 0xe3416984e90ec5)) (q (w 0xfe41d85ed0f0e 0xd631e87830069 0x106205840d002d 0xd621182af0069) (w 0x1f2029c1410a89 0x11cc3aa405989b6 0x2094279406388d2 0x17ea044c1f100fb)))) (q (q (q (w 0xda4044877b006a 0x149c31786f8806b 0x1641f4803509be 0x149c0784035816e) (w 0xd426f86f70cfe 0x3ec2794035816e 0x2241b486c300a6 0x11fc02c803509be)) (q (w 0x14e26f8704806b 0x1b6a01ac03509b2 0x23613180898f42 0x13ca044c4a50111) (w 0x18bc044408f88f2 0x22601a847f011a 0x1b82046c2630dad 0x1b7c29886c1059a))) (q (q (w 0xed431782eb094a 0x137c04684db0a26 0xd601a847f0112 0x10ca044c1790c3d) (w 0x113a046c26310c2 0x214c01a40938962 0x25625884c6806b 0x10dc21c884b0689)) (q (w 0x99c1964097893a 0x10e401883450592 0x29e24e8467086e 0x1c02058c4e10eed) (w 0xd400080b383e2 0xd601a80b28173 0x1ef2066c8610f1d 0xcb416440d980c2))))) (q (q (q (q (w 0x29c30e40df82a2 0x11843a340ed8d8e 0xd8c24e80f18d92 0x3de22884c70986) (w 0x1f0a07ec2370da1 0xd4317868b08c2 0x148c07b40ff8172 0x9740d181d70966)) (q (w 0x2e41b880ed01fe 0x562076c035041e 0x65419784c3093a 0x9740d1805d0966) (w 0x83c10187a704ce 0x3fe105819881ef 0x2e422880f701d9 0x1f8c291874881db))) (q (q (w 0x1274317825d03ae 0x3de22886cd0972 0x1c9c07b809f0df5 0x3b601a80b901da) (w 0x138407bc6a90eb9 0x1d72082c62f0207 0x12cc23084c3093a 0x75c27081a30daa)) (q (w 0x416082825d08a2 0x66403684e10e61 0x99c12e820b00ba 0x41622881050f4e) (w 0x9740d181d70f65 0x114425c849d0c5e 0x41c03f86cc820f 0x2e407681050ece)))) (q (q (q (w 0x118436040ed806a 0x18bc41181058dbe 0x41e07680350172 0x12740eb84b30985) (w 0x97413181050346 0xd405c8451020e 0x41e3d3810581da 0x17436d806d01fd)) (q (w 0x41c133825d04c6 0x3b405c8451020a 0x41e31784b8820b 0x98c08388610d99) (w 0xd405c81050dc2 0x98c06f40ed81da 0x12740538439086e 0x29e228859d0d96))) (q (q (w 0xbac232845f0f4e 0xcfc00240df86e2 0x68c25984c7042a 0x974133805d0406) (w 0x7ac14d40058716 0x80c0d1849d0986 0x29c06f80050eaa 0x3b4175846508be)) (q (w 0xd405c845106e2 0x29e2728700800b 0x18bc36540b98eee 0x422d84530f4e) (w 0x1e5206fc005006a 0x79c26140ed81c2 0x68c24e810581fe 0x144343820b00da)))))) (q (q (q (q (q (w 0x9a412e84ff0cf6 0x1b2c26586c880a3 0x12743a341078d8e 0x3fc0f380a10986) (w 0x27c378410d80da 0x75c2918107021a 0x9740d1800108a2 0x4229845b01be)) (q (w 0x1b5204fc005006a 0x1be2083c6cb0f6a 0x79c0b284c3093a 0x1cc03840ff81fe) (w 0x1ca434c80738212 0x1ac036812b0ce2 0x15b43c3877d01fe 0xf042f785f70bda))) (q (q (w 0x4229845106d2 0x1cc2035c1d1016e 0x1dc035810d00fe 0x116c22881d7020e) (w 0x9240d1800108a6 0x27c028826904ba 0x116c22880df0dda 0x1401a800108a6)) (q (w 0x68c105810480a3 0x1b6c360879700da 0x98c12e84ff00a2 0x114c22d845101be) (w 0x14600280350002 0xd4035c4590001 0x1a7a002c00500a2 0xb7404940358506)))) (q (q (q (w 0x1de1aa809480a3 0x28a049c06901b1 0x11cc04b409588ae 0x82410382f8812f) (w 0x28e0ee818a813f 0x622028c46b00a1 0x3c04240d988c6 0x21615782e0801f)) (q (w 0x1302007c317001d 0x137c37b40df83ee 0x1f626f807c81ff 0x1a082c005072e) (w 0x7740b6400787fe 0x186c235805100ee 0x1de08280b280a3 0xbe07a802f05fd))) (q (q (w 0x108420d835f000d 0x1b2c22986cc800f 0x116c3b341058972 0xe6400241078daa) (w 0x114c3b3400580ee 0x114c39340778eba 0x11643aa410988be 0x852084c1090e4a)) (q (w 0x6b425981670092 0xf2c1ea85da8093 0xcbc0e58158821b 0x77c0994111832a) (w 0x4400982a4822b 0x21c208bc2c7058a 0x440068013054a 0x108409a832b06be))))) (q (q (q (q (w 0x2ca08cc3d10f52 0x47e3d0811d873a 0x47408f84df0de1 0x18b4279411d8736) (w 0x143440b8416823f 0xaa43844121876a 0x143c1c086f90926 0x1e0c30981210f02)) (q (w 0x12dc27886450c96 0x48e12e81a303ae 0x1be424981410681 0x116c091862f0a22) (w 0x49c03f80fd0d86 0x139434b867f07d6 0x139437d407f87b6 0x1394020407f80fe))) (q (q (w 0x5a020c1a30102 0x10428983cd09ca 0x1fc14588490946 0x10608e80a709c2) (w 0x97403fc1d70535 0x9740ad807e8103 0x148c048407f84ce 0x130c24e81108123)) (q (w 0x2ca02ec46d00ba 0x1b5a020c0410122 0x3f6131809189ca 0x139436b80750949) (w 0x1d602080fd0c5e 0x1baa005c4110015 0x148c020807510ba 0x69c0d4829080eb)))) (q (q (q (w 0x1d442e86e681fb 0x1d626c80418082 0x143c40d84950701 0x20425e85108223) (w 0x2bc2b680728103 0x4841c2866d0c2e 0x7440f582cb06b6 0xa4c0d18243104e)) (q (w 0xed437682490a1a 0xcac00b83310dfa 0x49c3d0811107b2 0x1f341ed84df0cfe) (w 0xe2c1c380810d2e 0x1f32039c4f309be 0x13cc04b807300fe 0x1fe26f86d680e7))) (q (q (w 0x1d4020811d00e5 0x102039c04108fe 0x1cc0058073023e 0x1312005c11903b2) (w 0x68c3d34041868e 0x1ec268864880e7 0x20626f86f280eb 0x1400581f10de5)) (q (w 0x25e26d87348017 0x44604c81cd0045 0x1cc2011c0830045 0x52041c76708b2) (w 0x561b680f3017e 0x5041438621056d 0x75a08ec48908ae 0xe94085819f04b2)))))))) (q (q (q (q (q (q (q (w 0x48e0f183768243 0x3d2092c3cb0835 0x32093c0d100de 0x39406e812702f6) (w 0xf2c1eb83d50f1a 0xf2c1ea8016824f 0x10841af85da8253 0x4ae20d83fb026a)) (q (w 0x4d40f8835f002d 0x4b620d83fb0842 0xd640944127824e 0x107c20080168253) (w 0x4be1e583d503e2 0xdc40f88129024d 0x4a6096812f025a 0x434200884d024d))) (q (q (w 0x4aa086c12907a2 0x1e3c094810d0232 0xb9c4048012821b 0x17435680d101d6) (w 0x69c4308119016a 0x7ac3ed8123035a 0x11f408681f50536 0x1fec06e85e480bb)) (q (w 0x1760f8805d01de 0x48c02e808710a1 0x49202ec10d03ea 0x174039408787f6) (w 0x5a02ec17b021a 0x21c02e88210136 0x14843ba401783e2 0xf2420d405d8016)))) (q (q (q (w 0x3a043c3fb00e7 0xd84060400f880e 0x2244165409b86b2 0x5340a585d1109e) (w 0x1bac39e8561023e 0x34621a8384816b 0x7205ac0b50eed 0x34406481530382)) (q (w 0x55c10784f3011e 0xc41c2401d841e 0x763bb801d0192 0x1dda018c02701e9) (w 0x1cf405a801d08fe 0x23e2758704803b 0x30205ac3cf10d1 0x21e0bd80b5010e))) (q (q (w 0x35200ac01501dd 0x41c2328731057e 0x34636a80f702e6 0x4e405782250ac1) (w 0x18c403085e081bb 0x1a9a075c8730586 0x2142086c7530016 0x1f6400a4119805a)) (q (w 0x1d1200ac73d0232 0x74086c08f021a 0x26c0fc80228233 0xf3c1e4806f0182) (w 0x17843cc815510e6 0x71c0ba8261004e 0x15843ee80f50ff6 0x46439e80150dd6))))) (q (q (q (q (w 0x26e3ec80ee8047 0xe7c075c0eb0e61 0xc404d411f89e2 0x3743db811e8063) (w 0x1a440e5825301a2 0xb4062815702a6 0xa7c011820f0062 0x2c3bc80150232)) (q (w 0x1cf400e808f0e8a 0x41c169809e802b 0x21642748731097e 0x5e409f84d30e0a) (w 0x15043158225043e 0x1c7c3b8864d0c86 0x3aa00ec29f0daa 0xa7c36a811f08ca))) (q (q (w 0xdfc16f80c08047 0x1841b187a90792 0x3dc278839f0e62 0x94c00e8023016a) (w 0x2fc06285e10d22 0x1de414f80af0ac2 0x7604d873d0016 0x1cf400e80870e89)) (q (w 0x8e26f8702803b 0x4ca016c1ed0115 0x132426381cf03d6 0x7ec0bb4031848a) (w 0x352030c1630216 0xd240164087893e 0x22e10280ce805b 0xa2047c0c902f9)))) (q (q (q (w 0x70c08a40298192 0x32418a409b848a 0xf3c31b409f817e 0xa043e040bf8792) (w 0xc604d80308193 0x1d92024c1a70091 0x152067c72f08b2 0x1bea026c149009a)) (q (w 0x1c0a02ac6f108b2 0x34627480050a3e 0x302043c2bb010d 0x34401b805109c2) (w 0x1ea2028c4e9010e 0x144043c8190766 0x401b810680a3 0x1b4c22d87648183))) (q (q (w 0x1400080370a3e 0x30602880c100a2 0x30606083fd1031 0x1d9422d80370da5) (w 0x346002800100a2 0x35615d849f01bd 0xdc0838405003d 0x116c28f881901aa)) (q (w 0xd8c00084510716 0x7e06880c100a2 0x147c00c84050ecd 0x34400f881901aa) (w 0x11441c580510182 0x41200cc3630002 0x7e00c8001006e 0x1463ad84610da5)))))) (q (q (q (q (q (w 0x142060c0370205 0x14060851f006e 0x6600f80190002 0x6427084e500a9) (w 0x147c327401f8002 0x7c00280010ca6 0x13409940518032 0x9141ab835f0092)) (q (w 0x80c14e829b0062 0x147c39884650daa 0x41b8838b08a2 0xc740288019003e) (w 0x147c0674031800a 0x7c01880498106 0x6600080050032 0x1ca00fc4eb0bc9))) (q (q (w 0x514437403187fe 0x8c00c8774809b 0x1d441ef877480a3 0x146011858100a2) (w 0xba200dc0db0035 0x6c381405588d6 0x1ce1e487988037 0xba060c4eb0e05)) (q (w 0x28c11a402f88ea 0xa0c07080f30536 0x2ec41c86ea8147 0x1fe03f86e70122) (w 0x1bd2048c405029d 0x7c437a40bb89ca 0x2ec3a2851f0e86 0x33e0ed807e8177)))) (q (q (q (w 0xf24068c3fd0835 0x3760ba807e81ab 0x1fa066c0cd00fd 0x149439d40df84c6) (w 0x148402840eb8016 0x14439d40f7800a 0x1b402d41038e86 0x21bc02a800280b7)) (q (w 0xaf4186800900d2 0x11ac437400389d6 0x1f941c482e9004a 0x241b1800d0792) (w 0xb7429440258582 0x241a1881880ab 0x21ac160802500aa 0xf82004c3630582))) (q (q (w 0xd8c043842103fe 0x6439e402583e2 0x2401240558e8a 0x103a001c4eb0006) (w 0xa9c29488190146 0x13940088013054a 0x1a60bf807e8013 0x11602380450469)) (q (w 0x6c42c809f01dd 0xdc40f8801d0a3e 0x942728009006e 0x262758003010e) (w 0x6e07180db061d 0x32405084e50391 0x76186820309d2 0xc3440c84e5081d))))) (q (q (q (q (w 0x203c11a40258622 0xa0c00e885901da 0x24275801b004a 0x147c39840038006) (w 0x7c4001872f09ca 0x2600580ba8007 0x6c200dc3630099 0x1fa00ec1bb0042)) (q (w 0xf241c04021845a 0x144018050804b 0x11e130807e806f 0x1fa026c7dd00fd) (w 0x30c03f401d803a 0x136129804c813f 0x1fa050c14700fd 0x96403f40a3845e))) (q (q (w 0x32612f807e8187 0x1fa065c0cb00fd 0x31c03f40bd817a 0x3b6107826c818f) (w 0x1fa082c14d00fd 0x6c403f4107844e 0x456107883c8217 0x1fa08cc3d300fd)) (q (w 0x21e403f411f8d56 0x49635d807e8247 0x1fa032c06500fd 0x83c35641278f76) (w 0x236046807e8253 0x1fa090c12100fd 0x2a403f407380e6 0x16e02d807e8153)))) (q (q (q (w 0xc0203fc0970e71 0xbe1b187a9005e 0x1d0204bc1290ff5 0x142094c0bb09be) (w 0x4ec2928051800a 0x4ae00084590032 0x6409585250ded 0xe5c01f412b80a2)) (q (w 0x1440ff868d06d2 0xfdc2728776807f 0x4ac3808069007e 0xfc0898700807f) (w 0xc5c1f08134807f 0x4a437a4113861a 0x1d0426f86f48253 0x19fc12987028257))) (q (q (w 0x4be005812a825b 0x4ce1f6869b0ea1 0x13209ac1310f61 0x5c004404d8492) (w 0x2400b812e8013 0x1bcc00c86f4826f 0x4ee11987148273 0x3d209ec4dd0e9d)) (q (w 0x9c051413f818e 0x1ce209fc0c7027e 0x51639e81438a3e 0x17820a3c51f0151) (w 0x2a43de80cf0a3e 0x49626e8017024a 0x2a428f80cf0ea5 0x49430180bd0232))))))) (q (q (q (q (q (q (w 0x49409e8129027e 0x1bda08cc129027e 0x1c02092c12909d6 0x189209ec4eb09ba) (w 0x3cc27583530806 0x4f400b80a901ca 0x5e0948119024a 0x33405440e58a4a)) (q (w 0x2a2072c0e5019b 0x148406641198a4a 0x4a426e8777019b 0x5e06780e5002e) (w 0x407880a10269 0x28600b81190e66 0x152072c5250e65 0x3c6380838b0a3e))) (q (q (w 0x47c0678113081d 0x37c00b838b01d2 0x4840438819008e 0x1fe43fd802101de) (w 0x28c013887a8233 0x8406484f301ea 0x5409187a4804f 0x45c1ac8110802b)) (q (w 0x48c0aa8385109e 0x52032c06500e6 0x37c05480c90286 0x1ce00c8700802b) (w 0x42c0f48065002a 0x5c06e801d03a6 0x8406180c9008e 0x33c39e4015804e)))) (q (q (q (w 0x37c0548143003b 0x1ba023c0270042 0x19607a808f0ff6 0x5c0138073008d) (w 0x5608c801500ca 0x28a013c073002d 0x512023c4f3031e 0x6340cf80e9024e)) (q (w 0x372032c0c90716 0x49c078408f90c6 0x2a400b838b01d2 0x64414d815b01be) (w 0x3d40778065011e 0x2a406480170ff6 0x54023802701be 0x5401580210232))) (q (q (w 0x1c1429086f6802b 0x5401080df0152 0x51a00ac069019e 0x33c02a4021826e) (w 0x32c010c38b0042 0x3ea013c017002a 0xf1433f402b810a 0x11fc36886f30056)) (q (w 0x137c279802300fa 0x32c04f8017011a 0x1a4039402b802a 0x5c01587ad008f) (w 0x43a013c027002a 0xbac03e874f019e 0x19600b8051004e 0x5c032845b0001))))) (q (q (q (q (w 0x3ac39940698da2 0x1f403480738f5a 0x9c00a80cb002e 0x1cc00b406985d6) (w 0x5403e80270196 0x147c03b407385d6 0x1403280390142 0x1f1c083807300a2)) (q (w 0x5406580170902 0x16c03680270882 0x334399403980d2 0x7400a80cb004e) (w 0x200ec0150196 0x1f1a02dc7770106 0x4242ce805f020a 0x1cb42eb800108a2))) (q (q (w 0x5405e80c7002e 0xac00e80390882 0x3dc067805a8003 0x5c01c801d0882) (w 0x1ac3a740398056 0x7401580010072 0x1d22000c017004e 0x6402880010a4a)) (q (w 0x1384099401d802e 0x7400b8019000a 0x6602f86d0800b 0x2c200ec047002d) (w 0x1d8c00e874f01ee 0x1600b8001000a 0x1403f8021002d 0x39400080150196)))) (q (q (q (w 0x5c03f800b0152 0x1400a80cb0002 0x19fa000c00100b2 0x3643e5400589be) (w 0x17ec3c180fb08fe 0x1bec1b483f700f6 0x1a5a00ac3970236 0x1bc4382801500c2)) (q (w 0x7fc27984d90002 0x3ca002c7a1000a 0x13cc20f8451014a 0x1ec06983e301fe) (w 0xe5c1b482d30f26 0x18c07c86d0802b 0x175400a84f308fe 0xdc2f685f30f0e))) (q (q (w 0x2dc1b4807d072e 0x1600283c50002 0x1426c852100a5 0x5626e812a800b) (w 0x52002c4ed000a 0x16276800500a2 0x8c27684dd025d 0x160028080802b)) (q (w 0x4ea00bc5210029 0x142798473018a 0xc40078010803b 0x22c336400f816a) (w 0xab40af849300e2 0x9c429f8455012a 0x168c2d385a90c56 0x50408e8697044a)))))) (q (q (q (q (q (w 0x107c1a380fb0846 0x3c008833106ae 0xe0405785e5076a 0xb2c38a80250202) (w 0x1bdc05a829f0486 0x400a86ed0cfe 0xbac00e84df002e 0x11cc228847f0da2)) (q (w 0x137409582d309e6 0x1f402c84ed000a 0x426f801d025a 0x1f4175801509fe) (w 0x1312002c4d900a6 0x1f44368400f8942 0x34401880fc802b 0x7c2f140178792))) (q (q (w 0x1b4200ec5dd0016 0x148c02e401f8902 0x8e10186d08043 0x1b42012c06d0da1) (w 0x5cc0b7402780ce 0xc60b9806e8057 0x179428f84e50bc1 0x143de401d803a)) (q (w 0x10c04c401d803a 0x9c0734037813a 0x3cc071801c804f 0x36c18940398156) (w 0xe4022801c8087 0xe400c801c808b 0x1d3c0f881328033 0x11e37b81b9000a)))) (q (q (q (w 0x2ea01cc0e70071 0x1602028c00b09c6 0x43402380510a4a 0x72023c0470a46) (w 0x3600680110026 0x11a004c009008d 0x120a008c4e30272 0xd5c25a84c7001e)) (q (w 0x5c048800c801f 0xa6c05a824501da 0x8c000803b053a 0x4e0088009008e) (w 0x5e05a80d50019 0x760238011105a 0x4c4100800f002d 0x4402384ed003a))) (q (q (w 0x3e27284e10026 0x4600780090091 0x11c02a851f0205 0x188c39840138012) (w 0x3200ec00f0012 0x2d420d83570792 0x243c5400d883e 0x4a01dc00f0047)) (q (w 0x4e01d800f09d6 0x12602182430089 0x6602180270031 0x34c06b85630c3d) (w 0x18ac03a83930952 0x193432185410f0e 0x1a8400c804f0852 0x12401e82830366))))) (q (q (q (q (w 0x2ec124839f05a6 0x34060818307c6 0xec008801d008e 0x1c6c00787790026) (w 0x4600487650eda 0x13540698563043d 0x15043c3807b0726 0xb4c214864d0c86)) (q (w 0xf8c02780bb073e 0x34026801909d6 0xec00e804704e6 0x4428f87670026) (w 0xc72008c001001e 0xc62004c0110012 0x4400780090a3e 0xbac00180468013))) (q (q (w 0x2442f81390012 0x101400b400f808e 0x3c00480471032 0x3c0018022801f) (w 0xe00482eb008e 0x7c012801b005d 0x3e1b680448013 0x22a008c1ff0e01)) (q (w 0x73c01b8099005a 0xa6c141803d039a 0x2e2009c365036e 0x5e09e87410042) (w 0x6e02180930071 0x1ce400a803f0069 0x2439687010032 0x146a004c0170e9e)))) (q (q (q (w 0x150432e80890952 0xaa417885d90b9e 0xc405780330702 0x124014838304de) (w 0xf8c01f87390072 0x108420d869f0696 0x13c3b48717000e 0x1d0416980170e9e)) (q (w 0x19d402b845d027a 0x1ddc3b187010012 0x1e43c940078e5a 0x1ce404b80b70056) (w 0x2409e87410092 0x1c043b1868d0e5a 0x2fc20c80408013 0x73c01f8739001a))) (q (q (w 0xa0c01e809b0d3e 0x45400383b50012 0x1dd412984f50306 0x1d3c09e87410016) (w 0x1a343bb8701002e 0x81400940078e5a 0x5c3a780070013 0x13a438040078e02)) (q (w 0x1c040ff80a7000e 0x12c056800e800f 0x101c070828301de 0x1d3c00387011032) (w 0x6c380400b802e 0x2cc043840f0226 0x1d3c003800b1032 0x1e008813d002e))))))))) (q (w 0x1d3c00380090e01 0xc00280a7002e 0x2 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h58 h64 h76 h80 h81 h92 h96 h108 h120 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 (R u96 Z1223 96) 120),Z2413,Z3724⟩,⟨(R Z326 u5 5),(R u96 Z1584 96),(R u120 Z2692 120),Z3948⟩,⟨(R Z669 u69 69),(R Z1869 u108 108),(R u64 Z3160 64),(R Z4062 u27 27)⟩,⟨Z1011,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3498,Z1011⟩⟩,⟨⟨(R u1 Z45 1),(R Z1312 u58 58),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3775⟩,⟨(R u1 Z411 1),(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120),Z3979⟩,⟨(R Z772 u80 80),(R u37 Z1906 37),(R u64 Z3267 64),Z4102⟩,⟨(R u21 Z1050 21),Z2237,Z3560,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1464 21),Z2594,Z3854⟩,⟨Z495,Z1753,(R (R u120 Z2906 120) u128 128),Z4017⟩,⟨Z898,(R u101 Z1986 101),Z3339,Z4130⟩,⟨(R u85 Z1103 85),Z2342,Z3635,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u96 Z1538 96),Z2662,Z3883⟩,⟨(R u76 Z544 76),Z1801,(R u123 (R u121 Z3036 121) 123),Z4043⟩,⟨Z946,Z2052,Z3428,Z4149⟩,⟨(R u85 Z1159 85),Z2380,Z3666,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),Z2418,Z3746⟩,⟨(R Z349 u69 69),(R u96 Z1588 96),(R u37 (R u21 Z2716 21) 37),Z3955⟩,⟨Z697,(R u37 Z1879 37),(R u64 Z3174 64),Z4082⟩,⟨Z1018,(R (R Z2169 u108 108) u122 122),Z3505,Z1018⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1335 u89 89) u92 92),Z2548,Z3782⟩,⟨Z429,Z1712,Z2824,(R Z3985 u27 27)⟩,⟨Z786,(R u37 Z1912 37),Z3317,Z4108⟩,⟨(R u85 Z1062 85),(R u37 Z2284 37),Z3569,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1500,(R Z2616 u59 59),Z3862⟩,⟨(R u76 Z500 76),Z1760,(R (R u120 Z2911 120) u128 128),Z4025⟩,⟨Z922,(R u101 Z2000 101),Z3353,Z4134⟩,⟨(R u85 Z1108 85),Z2356,Z3645,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u96 Z1542 96),(R u120 Z2678 120),Z3897⟩,⟨Z564,Z1817,(R u123 (R u121 Z3040 121) 123),Z4048⟩,⟨Z971,(R u57 Z2067 57),Z3451,Z4156⟩,⟨(R u85 Z1169 85),Z2388,Z3690,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1290,Z2435,Z3756⟩,⟨Z375,Z1605,(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨Z731,(R u101 Z1891 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4090⟩,⟨Z1034,(R Z2194 u59 59),Z3517,Z1034⟩⟩,⟨⟨(R u65 Z71 65),Z1384,(R Z2567 u58 58),Z3791⟩,⟨Z466,Z1727,(R u120 Z2838 120),Z3997⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,Z3322,Z4113⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2299,Z3601,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z141,Z1518,Z2647,Z3868⟩,⟨Z510,Z1770,(R u57 Z2926 57),Z4031⟩,⟨Z929,(R Z2035 u56 56),Z3399,Z4139⟩,⟨Z1129,Z2367,Z3653,Z1129⟩⟩,⟨⟨Z261,Z1569,Z2683,Z3906⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1841,(R (R Z3076 u58 58) u59 59),(R Z4053 u27 27)⟩,⟨(R Z988 u81 81),Z2117,Z3467,Z4160⟩,⟨Z1188,Z2395,Z3710,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1302,Z2463,Z3765⟩,⟨(R Z403 u80 80),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R Z2776 u56 56),Z3969⟩,⟨Z746,(R u101 Z1896 101),Z3225,Z4098⟩,⟨(R Z1040 u92 92),Z2226,Z3525,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1447,(R (R Z2589 u113 113) u122 122),Z3825⟩,⟨Z479,Z1735,Z2858,Z4006⟩,⟨Z883,(R u37 Z1970 37),Z3327,Z4121⟩,⟨(R u21 Z1080 21),Z2335,Z3612,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u96 Z1527 96),Z2655,Z3876⟩,⟨(R (R Z533 u12 12) u27 27),Z1785,(R u123 (R u121 Z3026 121) 123),Z4037⟩,⟨(R Z934 u81 81),Z2046,Z3417,Z4143⟩,⟨(R u21 Z1142 21),Z2372,Z3660,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1578 u27 27) u32 32),Z2687,Z3941⟩,⟨Z621,Z1854,(R u57 Z3117 57),(R Z4057 u27 27)⟩,⟨Z994,(R Z2140 u58 58),Z3489,Z4167⟩,⟨(R u96 Z1216 96),Z2406,Z3716,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 (R u96 Z1226 96) 120),Z2414,Z3733⟩,⟨Z336,(R u96 Z1585 96),Z2697,Z3949⟩,⟨Z671,(R Z1870 u108 108),(R u64 Z3161 64),(R Z4063 u27 27)⟩,⟨Z1013,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3500,Z1013⟩⟩,⟨⟨(R u65 Z62 65),(R Z1313 u58 58),(R u57 Z2490 57),Z3776⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1678 1) 37),(R u120 Z2793 120),Z3980⟩,⟨(R Z775 u80 80),(R u37 Z1907 37),(R u64 Z3270 64),Z4105⟩,⟨(R u21 Z1057 21),Z2240,Z3563,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1470,Z2606,Z3858⟩,⟨(R u76 Z497 76),Z1754,(R (R u120 Z2907 120) u128 128),(R Z4018 u27 27)⟩,⟨Z899,(R u101 Z1995 101),Z3341,Z4131⟩,⟨(R u85 Z1104 85),Z2346,Z3637,(R u85 Z1104 85)⟩⟩,⟨⟨Z177,(R u96 Z1539 96),Z2663,Z3885⟩,⟨(R u76 Z546 76),Z1811,(R u123 (R u121 Z3037 121) 123),Z4044⟩,⟨(R Z962 u27 27),(R u120 Z2054 120),Z3441,Z4151⟩,⟨(R u85 Z1166 85),Z2382,Z3668,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1254 57),Z2424,Z3749⟩,⟨(R Z352 u69 69),(R u96 Z1589 96),(R u37 (R u21 Z2719 21) 37),Z3956⟩,⟨Z716,(R u37 (R Z1888 u5 5) 37),(R Z3183 u58 58),Z4084⟩,⟨Z1021,Z2170,Z3506,Z1021⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2562 u58 58),Z3784⟩,⟨(R u65 Z434 65),Z1723,(R Z2829 u56 56),Z3990⟩,⟨Z792,(R u37 Z1913 37),Z3318,Z4109⟩,⟨(R u85 Z1064 85),(R u37 Z2285 37),Z3570,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1507,(R Z2618 u59 59),Z3863⟩,⟨(R u76 Z501 76),Z1761,(R u57 Z2923 57),Z4026⟩,⟨Z923,Z2011,Z3376,Z4135⟩,⟨(R u85 Z1109 85),Z2358,Z3647,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1544,(R u120 Z2679 120),Z3901⟩,⟨(R u76 Z593 76),Z1818,(R u123 (R u121 Z3041 121) 123),Z4049⟩,⟨Z972,(R u57 Z2070 57),Z3456,Z4157⟩,⟨(R u85 Z1170 85),Z2389,Z3696,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1291,(R u64 Z2438 64),Z3762⟩,⟨Z377,(R u96 Z1634 96),Z2753,Z3963⟩,⟨Z735,(R u101 Z1892 101),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4092⟩,⟨(R Z1036 u92 92),(R Z2195 u59 59),Z3519,(R Z1036 u92 92)⟩⟩,⟨⟨Z88,(R u123 Z1386 123),Z2580,Z3813⟩,⟨Z469,Z1729,(R u120 Z2839 120),Z3999⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z3323,Z4115⟩,⟨Z1076,(R u101 Z2304 101),Z3603,Z1076⟩⟩,⟨⟨Z148,Z1519,Z2649,Z3871⟩,⟨Z512,Z1773,(R u57 Z2927 57),Z4032⟩,⟨(R Z930 u81 81),Z2042,Z3408,Z4140⟩,⟨(R u21 Z1130 21),Z2368,Z3654,(R u21 Z1130 21)⟩⟩,⟨⟨Z262,Z1573,(R u120 Z2684 120),Z3913⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z1842,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),(R Z4054 u27 27)⟩,⟨Z989,Z2135,Z3471,Z4161⟩,⟨Z1194,Z2399,Z3712,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1305,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3769⟩,⟨(R Z404 u80 80),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z2777 u56 56),Z3971⟩,⟨Z747,(R u101 Z1898 101),(R Z3237 u59 59),Z4099⟩,⟨(R Z1041 u92 92),Z2228,Z3543,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1452 21),(R Z2590 u113 113),Z3830⟩,⟨(R Z480 u12 12),Z1750,(R u120 Z2892 120),Z4011⟩,⟨Z894,(R u37 Z1972 37),Z3328,Z4122⟩,⟨(R u21 Z1084 21),Z2336,Z3613,(R u21 Z1084 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u96 Z1529 96),Z2656,Z3878⟩,⟨(R u76 Z541 76),Z1788,(R u123 (R u121 Z3027 121) 123),Z4038⟩,⟨Z936,(R u120 Z2047 120),Z3418,Z4146⟩,⟨Z1154,Z2374,Z3661,Z1154⟩⟩,⟨⟨Z305,(R u96 Z1580 96),Z2689,Z3943⟩,⟨Z622,Z1857,(R u57 Z3118 57),(R Z4058 u27 27)⟩,⟨Z997,(R Z2141 u58 58),Z3493,Z997⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2409,Z3718,(R u120 (R u96 Z1217 96) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 (R u96 Z1228 96) 120),Z2416,Z3737⟩,⟨Z344,(R u96 Z1586 96),Z2700,Z3952⟩,⟨Z693,(R u37 Z1873 37),Z3168,(R Z4064 u27 27)⟩,⟨Z1014,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3501,Z1014⟩⟩,⟨⟨(R u65 Z63 65),(R Z1314 u58 58),Z2511,Z3778⟩,⟨(R u1 Z420 1),(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120),Z3981⟩,⟨Z779,(R u37 Z1910 37),(R u64 Z3276 64),Z4106⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2276,Z3564,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1475 85),Z2610,Z3859⟩,⟨(R u76 Z498 76),Z1755,(R (R u120 Z2909 120) u128 128),Z4021⟩,⟨Z908,(R u101 Z1996 101),Z3351,Z4132⟩,⟨(R u85 Z1106 85),Z2348,Z3639,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u96 Z1540 96),Z2667,Z3892⟩,⟨(R u76 Z547 76),Z1813,(R u123 (R u121 Z3038 121) 123),Z4045⟩,⟨Z967,(R u120 Z2057 120),Z3447,Z4152⟩,⟨(R u85 Z1167 85),Z2383,Z3670,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1256 u27 27),Z2428,Z3752⟩,⟨Z360,Z1596,(R u37 (R u21 Z2720 21) 37),Z3958⟩,⟨(R Z720 u80 80),(R u101 Z1889 101),Z3204,Z4086⟩,⟨Z1027,(R Z2191 u59 59),Z3514,Z1027⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2563 u58 58),Z3786⟩,⟨(R u65 Z437 65),Z1724,(R Z2830 u56 56),Z3993⟩,⟨(R (R Z800 u12 12) u32 32),(R u101 Z1936 101),Z3319,Z4111⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3593,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1510,(R Z2619 u59 59),Z3864⟩,⟨Z502,Z1763,(R u57 Z2924 57),Z4027⟩,⟨Z924,Z2029,Z3390,Z4136⟩,⟨(R u85 Z1110 85),Z2361,Z3651,(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z187 76),Z1551,(R u120 Z2680 120),(R Z3902 u27 27)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1822,Z3052,(R Z4051 u27 27)⟩,⟨(R Z983 u81 81),(R u57 Z2076 57),Z3458,Z4158⟩,⟨(R u85 Z1171 85),Z2392,Z3707,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1294,(R u64 Z2445 64),Z3763⟩,⟨Z378,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2770,Z3964⟩,⟨Z742,(R u101 Z1894 101),(R (R Z3210 u122 122) u128 128),Z4094⟩,⟨(R Z1037 u92 92),(R (R Z2218 u105 105) u108 108),Z3521,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1388 u89 89) u92 92),Z2583,Z3817⟩,⟨Z477,Z1732,(R u120 Z2840 120),Z4001⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),Z3325,Z4117⟩,⟨(R u21 Z1077 21),Z2329,Z3604,(R u21 Z1077 21)⟩⟩,⟨⟨Z151,(R Z1522 u32 32),Z2650,Z3874⟩,⟨Z525,Z1774,(R u57 Z2928 57),Z4033⟩,⟨(R Z932 u81 81),(R u120 Z2043 120),Z3412,Z4141⟩,⟨(R u21 Z1131 21),Z2369,Z3656,(R u21 Z1131 21)⟩⟩,⟨⟨Z265,(R (R Z1574 u27 27) u32 32),(R u120 Z2685 120),Z3915⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1843,(R u57 Z3106 57),(R Z4055 u27 27)⟩,⟨Z990,(R Z2138 u58 58),Z3475,Z4165⟩,⟨(R u96 Z1213 96),Z2400,Z3713,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1310 u58 58),(R (R Z2485 u80 80) u128 128),Z3773⟩,⟨(R Z405 u80 80),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u120 Z2790 120),Z3976⟩,⟨Z749,(R u101 Z1901 101),(R (R Z3261 u125 125) u128 128),Z4100⟩,⟨(R u21 Z1044 21),Z2229,Z3557,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1456 21),(R (R Z2591 u113 113) u122 122),Z3833⟩,⟨(R u76 Z488 76),Z1751,(R u120 Z2898 120),Z4013⟩,⟨Z896,(R u37 Z1973 37),Z3331,Z4123⟩,⟨(R u21 Z1085 21),Z2340,Z3620,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u96 Z1530 96),Z2657,Z3880⟩,⟨(R u76 Z542 76),Z1797,(R u123 (R u121 Z3028 121) 123),Z4041⟩,⟨Z942,Z2048,Z3424,Z4147⟩,⟨(R u85 Z1156 85),Z2377,Z3663,(R u85 Z1156 85)⟩⟩,⟨⟨Z308,(R u96 Z1582 96),(R u120 Z2690 120),Z3944⟩,⟨(R Z643 u5 5),(R Z1865 u108 108),Z3129,(R Z4059 u27 27)⟩,⟨Z1000,(R Z2142 u58 58),Z3495,Z1000⟩,⟨(R u96 Z1219 96),Z2411,Z3721,(R u96 Z1219 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),Z2417,Z3742⟩,⟨(R Z348 u69 69),(R u96 Z1587 96),(R u37 (R u21 Z2710 21) 37),Z3953⟩,⟨Z694,(R u37 Z1875 37),(R u64 Z3172 64),Z4080⟩,⟨Z1015,(R (R Z2168 u105 105) u122 122),Z3503,Z1015⟩⟩,⟨⟨(R u65 Z64 65),Z1331,Z2541,Z3780⟩,⟨(R u1 Z423 1),(R u101 (R u65 Z1698 65) 101),Z2823,Z3983⟩,⟨Z781,(R u37 Z1911 37),(R u64 (R (R Z3288 u32 32) u56 56) 64),Z4107⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3568,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),(R Z2615 u59 59),Z3861⟩,⟨(R u76 Z499 76),Z1758,(R (R u120 Z2910 120) u128 128),Z4022⟩,⟨Z920,(R u101 Z1998 101),Z3352,Z4133⟩,⟨(R u85 Z1107 85),Z2353,Z3641,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u96 Z1541 96),(R u120 Z2674 120),Z3896⟩,⟨(R u76 Z548 76),Z1814,(R u123 (R u121 Z3039 121) 123),Z4047⟩,⟨Z969,Z2059,Z3449,Z4153⟩,⟨(R u85 Z1168 85),Z2387,Z3689,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,Z2434,Z3754⟩,⟨Z371,Z1599,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨(R Z723 u80 80),(R u101 Z1890 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4088⟩,⟨Z1031,(R Z2193 u59 59),Z3515,Z1031⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2565 u58 58),Z3787⟩,⟨Z459,Z1726,(R u120 Z2837 120),Z3995⟩,⟨(R (R Z803 u12 12) u32 32),(R u101 Z1937 101),Z3321,Z4112⟩,⟨(R u85 Z1068 85),(R u37 Z2290 37),Z3598,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1517,(R Z2643 u113 113),Z3866⟩,⟨Z505,Z1765,(R u57 Z2925 57),Z4029⟩,⟨Z927,(R Z2032 u56 56),Z3394,Z4138⟩,⟨(R u85 Z1111 85),Z2366,Z3652,(R u85 Z1111 85)⟩⟩,⟨⟨Z190,Z1553,Z2681,Z3905⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z1839,(R u64 Z3070 64),(R Z4052 u27 27)⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),Z3463,Z4159⟩,⟨Z1182,Z2394,Z3708,Z1182⟩⟩⟩,⟨⟨⟨Z35,Z1296,Z2457,Z3764⟩,⟨Z379,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2771,(R Z3965 u27 27)⟩,⟨Z745,(R u101 Z1895 101),Z3211,Z4097⟩,⟨(R Z1039 u92 92),Z2225,Z3524,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z90 1),Z1409,(R (R Z2588 u113 113) u122 122),Z3823⟩,⟨Z478,Z1734,(R u120 Z2841 120),Z4003⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1969 37),Z3326,Z4119⟩,⟨(R u21 Z1078 21),Z2330,Z3606,(R u21 Z1078 21)⟩⟩,⟨⟨Z160,(R Z1524 u32 32),Z2651,Z3875⟩,⟨Z530,Z1782,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4034 u27 27)⟩,⟨(R Z933 u81 81),(R u120 Z2045 120),Z3415,Z4142⟩,⟨(R u21 Z1133 21),Z2371,Z3658,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1576 u27 27) u32 32),(R u120 Z2686 120),Z3940⟩,⟨Z619,Z1844,(R u57 Z3112 57),(R Z4056 u27 27)⟩,⟨Z992,Z2139,Z3488,Z4166⟩,⟨(R u120 Z1215 120),Z2401,Z3715,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1311 u58 58),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3774⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120),Z3978⟩,⟨(R Z771 u80 80),(R u101 (R Z1904 u69 69) 101),(R u64 Z3265 64),Z4101⟩,⟨(R u21 Z1046 21),Z2231,Z3559,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1461 21),(R (R Z2592 u113 113) u122 122),Z3835⟩,⟨(R u76 Z489 76),Z1752,(R u120 Z2904 120),Z4015⟩,⟨Z897,(R u101 Z1985 101),Z3337,Z4128⟩,⟨(R u21 Z1086 21),Z2341,Z3632,(R u21 Z1086 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1537 96),Z2661,Z3881⟩,⟨(R u76 Z543 76),Z1798,(R u123 (R u121 Z3029 121) 123),Z4042⟩,⟨Z943,(R u120 Z2051 120),Z3427,Z4148⟩,⟨(R u85 Z1157 85),Z2379,Z3665,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u96 Z1583 96),(R u120 Z2691 120),(R Z3945 u27 27)⟩,⟨(R Z644 u5 5),(R Z1866 u108 108),Z3158,(R Z4060 u27 27)⟩,⟨Z1001,Z2161,Z3496,Z1001⟩,⟨(R u96 Z1222 96),Z2412,Z3722,(R u96 Z1222 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
