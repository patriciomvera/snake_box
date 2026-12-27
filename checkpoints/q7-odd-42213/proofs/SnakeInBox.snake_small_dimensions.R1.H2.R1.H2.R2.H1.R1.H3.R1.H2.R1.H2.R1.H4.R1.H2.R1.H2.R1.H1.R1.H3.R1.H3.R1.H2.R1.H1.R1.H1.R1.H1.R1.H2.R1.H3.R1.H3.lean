import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2612788 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3440993) (lf 141838207991812) (lf 141838207991812)) (lf 35736342749209) (lf 106115691372703) (lf 15101272225)) (node (node (lf 92918464454789) (lf 1638472) (lf 92918464454789) (lf 92918464454789)) (lf 127005338427527) (lf 963883583378350214) (lf 132507191861423)) (node (lf 29139004497941) (lf 16040452239) (lf 62128917192783) (lf 1157564759124213952)) (node (lf 1261021641035644936) (lf 106115288703129) (lf 15101288661) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 88521357631633) (lf 11806208975238779502624) (lf 1612349146718330950)) (node (lf 86321394720901) (lf 8560118009301034123428) (lf 128107668971721) (lf 13577312605488242360368)) (node (lf 117108525703317) (lf 91882494582086001678942224) (lf 132505178595473) (lf 3514795)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 1008926177527169180) (lf 3244349))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (lf 123708011454617) (lf 9445602264933327044768) (lf 128108608430249)) (node (lf 113810124955783) (lf 7315234853) (lf 7315529805) (lf 2089143)) (node (lf 47830836387863) (lf 132503030800529) (lf 14564368533) (lf 3277079)) (node (lf 981886983818403986) (lf 103916399665309) (lf 52232641437727) (lf 3375433))) (node (node (node (lf 22541666164741) (lf 86871619387416) (lf 22541666164741) (lf 22541666164741)) (lf 810742502202318980) (lf 47834058006599) (lf 139104396091565)) (node (lf 7674638256168252833928) (lf 7449485359) (lf 5302181903) (lf 1720444884026638398)) (node (lf 100615582834823) (lf 1396149973036613654) (lf 123709622509769) (lf 3490079)) (node (lf 12684861581) (lf 35738356211759) (lf 122609976598687) (lf 3375445)))) (node (node (node (node (lf 9798992004) (lf 3539297) (lf 9798992004) (lf 9798992004)) (lf 53330676293663) (lf 140200686117023) (lf 15906709669)) (node (node (lf 110512261111941) (lf 139652204838996) (lf 110512261111941) (lf 110512261111941)) (lf 1035927981128999046) (lf 1646665) (lf 1080995317645164718)) (node (lf 46732801155093) (lf 62125695688745) (lf 53331750395921) (lf 3187075)) (node (lf 119307280507017) (lf 864792845495894168) (lf 14698586269) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (lf 123705863954585) (lf 141300197744829) (lf 1071984270166769830)) (node (lf 918828892453707908) (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 141303419314385)) (node (lf 99516339626117) (lf 132503030849705) (lf 132506252353741) (lf 3178761)) (node (lf 10404369013426501156891) (lf 35738221977629) (lf 1826911) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 29140078370853) (lf 42336097181701) (lf 1080992019110232232)) (node (lf 1187857) (lf 11879686285) (lf 1712333) (lf 2072701)) (node (lf 47832446984211) (lf 1482805) (lf 52232641372183) (lf 3424537)) (node (lf 18143888187405) (lf 139101174472885) (lf 140202833862875) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 30239321546759) (lf 56630687948871) (lf 1957999)) (node (lf 1812127763) (lf 4228243471) (lf 16040730831) (lf 141304359002353)) (node (lf 100615985488007) (lf 1396149973036613654) (lf 123709622493337) (lf 3309861)) (node (lf 86441664369572614550765582) (lf 69823350956063) (lf 9371954918371161129118) (lf 3359063)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 35736342732817) (lf 140200551833759) (lf 15839592612)) (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 10920688686960707141640) (lf 57729259970569) (lf 62129856913489)) (node (lf 83418980840616371454885892) (lf 62125695672361) (lf 62128917192721) (lf 3260675)) (node (lf 101715094446217) (lf 4228341787) (lf 15101239453) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88521223381137) (lf 106115557171377) (lf 57731273269289)) (node (lf 43432789811215) (lf 1532077) (lf 8560262142083443753096) (lf 9445818464107209818288)) (node (lf 6641530511650192507012) (lf 106114751766697) (lf 123709085524113) (lf 3326223)) (node (lf 102815008792731) (lf 68723839311901) (lf 53332690001999) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 99517413531813) (lf 13758963909) (lf 62129722466349)) (node (lf 79724190736521) (lf 15906218149) (lf 15906480325) (lf 17249050813)) (node (lf 84023517438318590189256710) (lf 103915996881045) (lf 1540282755446259734) (lf 3244315)) (node (lf 10478020867438799962132) (lf 103915996946589) (lf 123710025162911) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 117658348077086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540137479) (lf 12027736550504854511622) (lf 69826572574767)) (node (lf 10403111059) (lf 11879702695) (lf 13893165199) (lf 141304358904001)) (node (lf 7896026202252887867526) (lf 855785096552431766) (lf 1008925627905638552) (lf 3457321)) (node (lf 8191210140627843104910) (lf 69823216672815) (lf 193520556818464) (lf 3490135)))) (node (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (lf 53328528744465) (lf 35738356260913) (lf 1892455)) (node (node (lf 7379454317793297612932) (lf 2080894) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331913224) (lf 12101532526851584983048) (lf 13577312605488510992464)) (node (lf 117108525670547) (lf 62126769446953) (lf 132505178595529) (lf 3350935)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 16980287693) (lf 3473719))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 7121298999747529801888) (lf 15638257865)) (node (lf 113809185431687) (lf 3288703013) (lf 1794255) (lf 1024053)) (node (lf 30238247673875) (lf 132504104607917) (lf 8265082710607389065360) (lf 3522835)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 53332689936415) (lf 3227973))) (node (node (node (lf 22541666164743) (lf 86871082516496) (lf 22541666164743) (lf 22541666164743)) (lf 11342749829) (lf 14295867589) (lf 16980517101)) (node (lf 7674566190327676371080) (lf 8707709976289488437388) (lf 15906480269) (lf 69826438225983)) (node (lf 118207768879251) (lf 103366241058964) (lf 999917878962077846) (lf 3391773)) (node (lf 10537361549) (lf 9298023808194401632412) (lf 140202699612375) (lf 3391821))) (node (node (node (lf 92919001325703) (lf 1376296) (lf 92919001325703) (lf 92919001325703)) (lf 127005338443943) (lf 118210990497927) (lf 13503584176538181550126)) (node (lf 46730922074131) (lf 11745419407) (lf 8781650092566125265038) (lf 141304224555201)) (node (lf 18143619751945) (lf 106115288719529) (lf 190221820583962) (lf 3195179)) (node (lf 18144022470681) (lf 106115691405495) (lf 15101321433) (lf 3211615))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (lf 53328528793625) (lf 140200686117047) (lf 141302345441489)) (node (node (lf 110510650499205) (lf 117661971955796) (lf 110510650499205) (lf 110510650499205)) (lf 819750800968704134) (lf 1035941177416278150) (lf 140203773452495)) (node (lf 46731190542357) (lf 8781505959783715618958) (lf 53331750395977) (lf 1157564758318907584)) (node (lf 1261025489527685128) (lf 101716973658265) (lf 16980386011) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 106113677910173) (lf 1441187619047604256) (lf 1612349146718330918)) (node (lf 95117487743109) (lf 8560081976655523119240) (lf 119311039013001) (lf 13577312604388730732592)) (node (lf 99516071190661) (lf 91882494649641645491191824) (lf 123709085556937) (lf 3547567)) (node (lf 17044376608787) (lf 68723839311931) (lf 1135030266031145116) (lf 3277117))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (lf 123708011454609) (lf 9445602263833815416992) (lf 16175145161)) (node (lf 113811198828687) (lf 7315365933) (lf 5436448781) (lf 1892567)) (node (lf 30238247673863) (lf 132504104607889) (lf 14295802005) (lf 3293463)) (node (lf 1286173) (lf 139100906021045) (lf 69825364418591) (lf 3408201))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 1368103) (lf 56630687899719) (lf 16980484301)) (node (lf 1204243) (lf 4228243495) (lf 100949364644900102929432590) (lf 1720444884026638398)) (node (lf 118207768879239) (lf 170428463505446) (lf 123709622509721) (lf 3522847)) (node (lf 6936696433977169445004) (lf 35738356211743) (lf 140202699514015) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 18143888220177) (lf 105015911309471) (lf 15637979301)) (node (node (lf 92919001391241) (lf 1753174) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981531652230) (lf 44535120453701) (lf 1144046262788145326)) (node (lf 29139004465157) (lf 35737416622097) (lf 62128917192777) (lf 3195139)) (node (lf 119309428007063) (lf 1531963) (lf 16980336797) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (lf 106113677910161) (lf 106115691389105) (lf 1908841)) (node (lf 1171471) (lf 385069) (lf 8560226109437932765320) (lf 9445818464107210014928)) (node (lf 117108525670533) (lf 106114751783057) (lf 123709085556881) (lf 3326217)) (node (lf 10404369013426366930962) (lf 68723839311925) (lf 53332690034775) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 29139809902597) (lf 46734143692805) (lf 1941613)) (node (lf 82209907356971112272592904) (lf 15906250925) (lf 15906513101) (lf 208915598770236)) (node (lf 47832447049751) (lf 1387141674136010772) (lf 188022797295686) (lf 3473689)) (node (lf 33537319477269) (lf 106115557073053) (lf 123710025195679) (lf 3539273))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 56630687883271) (lf 69826572574823)) (node (lf 1234000593027235859) (lf 7449600047) (lf 14027448463) (lf 141304359002337)) (node (lf 118208171532423) (lf 1396149973036613654) (lf 119311307448473) (lf 3309863)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 1843297) (lf 3408215)))) (node (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 53328528777233) (lf 140200551768223) (lf 15570862244)) (node (node (lf 6198790635083801870468) (lf 1884262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929636) (lf 57729796874249) (lf 62129856716849)) (node (lf 99516071190675) (lf 35737416605713) (lf 101553901283135817486237712) (lf 3293443)) (node (lf 101715631349897) (lf 1414164371881811994) (lf 16980385997) (lf 3359031))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (lf 106113677893785) (lf 141300197728433) (lf 62129453998121)) (node (lf 9961593105864873598982) (lf 1532079) (lf 181425459019852) (lf 9445818464106941382832)) (node (lf 7822122132367603810436) (lf 97318390276241) (lf 132505178546321) (lf 3457297)) (node (lf 120407194837147) (lf 33538661785629) (lf 69825498701911) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611218085) (lf 14295834821) (lf 1639378441600868396)) (node (lf 97316510998665) (lf 12684992653) (lf 13758931085) (lf 16980484285)) (node (lf 84023517546408279781031942) (lf 103366442524836) (lf 1540282755446259734) (lf 3277083)) (node (lf 10478020867438799912972) (lf 139100905971885) (lf 140202833862863) (lf 3260747))) (node (node (node (lf 84122371432583) (lf 123155906297886) (lf 84122371432583) (lf 84122371432583)) (lf 10847144912193109417990) (lf 118211393167559) (lf 69826438291535)) (node (lf 84672462880915) (lf 12819243183) (lf 16040845519) (lf 141304358772929)) (node (lf 1253401) (lf 106115288719541) (lf 977398781112287384) (lf 3506473)) (node (lf 8191210140627843072142) (lf 69823216672799) (lf 1585320401457250336) (lf 3539287)))) (node (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 53330676293657) (lf 11806208975238779502624) (lf 61029942616135)) (node (lf 24740957921293) (lf 92919941079177) (lf 12101532530700077023240) (lf 13577312605488510992432)) (node (lf 117110136283283) (lf 62125695639569) (lf 114912858284177) (lf 3416479)) (node (lf 7969822190145161576596) (lf 104466222637210) (lf 14295867549) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 123708011454621) (lf 9445602264933595545776) (lf 15638257833)) (node (lf 96217938927759) (lf 4094042157) (lf 14631420108) (lf 696373)) (node (lf 47830433718291) (lf 132503030833297) (lf 8855446076609906966672) (lf 3178773)) (node (lf 120409073901723) (lf 106115557187765) (lf 69825498701855) (lf 3162439))) (node (node (node (lf 40133852209159) (lf 109960827043856) (lf 40133852209159) (lf 40133852209159)) (lf 99517413499013) (lf 14295801989) (lf 16175177933)) (node (lf 7674638247921714299016) (lf 1433647) (lf 1695823) (lf 210015244632158)) (node (lf 87421443301511) (lf 846777897163456660) (lf 123709622509781) (lf 3440925)) (node (lf 12684861595) (lf 1564735) (lf 122610245099679) (lf 3490125))) (node (node (node (lf 110511187370119) (lf 1474612) (lf 110511187370119) (lf 110511187370119)) (lf 100616656707719) (lf 127007083520135) (lf 132507192058063)) (node (lf 29139004465171) (lf 16040452263) (lf 1712209) (lf 141303419248833)) (node (lf 10330320810210796666888) (lf 106115288719513) (lf 1827035) (lf 3244331)) (node (lf 18144022470673) (lf 106115691405471) (lf 17248821471) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 35736342749201) (lf 106115691307167) (lf 9445746397715736690848)) (node (node (lf 92919001325701) (lf 1736788) (lf 92919001325701) (lf 92919001325701)) (lf 1035927981531660455) (lf 1035945575462789254) (lf 131407143362735)) (node (lf 29138736029701) (lf 1450033) (lf 62127843418185) (lf 1157563658807279808)) (node (lf 1261025489527668744) (lf 106115288604825) (lf 15101288605) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 88521357598865) (lf 1441187618913386528) (lf 1612345848116068390)) (node (lf 95118293082253) (lf 8560118005452542083208) (lf 128107668906121) (lf 141303419363505)) (node (lf 117108257235077) (lf 106114751783081) (lf 132505178579145) (lf 3383707)) (node (lf 32437673631771) (lf 33539064504349) (lf 1135030266031079580) (lf 3277119))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 8265006124671624773776) (lf 1613893) (lf 16175145129)) (node (lf 927837190414786694) (lf 11879686309) (lf 7315497029) (lf 1892535)) (node (lf 47830433718279) (lf 8855301943827497320616) (lf 118761551593620) (lf 3375385)) (node (lf 18143888236565) (lf 106115557138605) (lf 105785658228184424664121374) (lf 3424585))) (node (node (node (lf 40134925950981) (lf 1245208) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 47833655336967) (lf 16980484269)) (node (lf 1543675923) (lf 3154436111) (lf 14027448519) (lf 141304358887615)) (node (lf 100615985488019) (lf 170428463505430) (lf 119311441666201) (lf 3178789)) (node (lf 1302559) (lf 69823350956087) (lf 9371954918371161194702) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (lf 35736342732825) (lf 140200551866527) (lf 15906414757)) (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 40136939708425) (lf 1144045712428351662)) (node (lf 46731190509573) (lf 62126769446959) (lf 53331750363153) (lf 3227907)) (node (lf 88520954912905) (lf 4228358203) (lf 15101239501) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (lf 123705863954577) (lf 141300197744825) (lf 62129454243913)) (node (lf 17043571204103) (lf 163831125229612) (lf 8560262138234951729288) (lf 9445818464107210014896)) (node (lf 117110136348821) (lf 132504104607919) (lf 132505178579089) (lf 3326221)) (node (lf 10404369013426501148690) (lf 35738221912093) (lf 69825498701915) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 1315075283132653572) (lf 1459208065542299652) (lf 68727060930637)) (node (lf 82209907429036952849072136) (lf 12684992677) (lf 14027432077) (lf 17249050861)) (node (lf 47832446984199) (lf 103916265447589) (lf 188022797295638) (lf 3490073)) (node (lf 33537050976269) (lf 139101174472877) (lf 123710025162959) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 1277980) (lf 40134926082057) (lf 40134926082057)) (lf 56627600613383) (lf 12027664488512367419398) (lf 62129856897071)) (node (lf 10134659219) (lf 7449468943) (lf 14966972615) (lf 141304359002305)) (node (lf 118209782210711) (lf 105015777091735) (lf 123709622395033) (lf 3375401)) (node (lf 8191075032088930599054) (lf 69823216705591) (lf 193520556818512) (lf 3424599)))) (node (node (node (node (lf 1409392645) (lf 3539303) (lf 1409392645) (lf 1409392645)) (lf 53330676293661) (lf 9371810785588751548590) (lf 15839297700)) (node (node (lf 7379382255801213173892) (lf 1966192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940888539839889416) (lf 12101532530700077023300) (lf 62129722499121)) (node (lf 117108257235091) (lf 62126769446957) (lf 101553901350691461298487312) (lf 3318163)) (node (lf 119309428007049) (lf 12819341499) (lf 15101173917) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 123705863938201) (lf 141300197728417) (lf 1621357445551800392)) (node (lf 87420906365063) (lf 12483674284) (lf 1695949) (lf 9445818463007429755056)) (node (lf 1237015) (lf 132503030833321) (lf 132506252353681) (lf 3522833)) (node (lf 102814874558611) (lf 68723570810909) (lf 53332690001951) (lf 3547567))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 117111478853765) (lf 1639371844329504812)) (node (lf 114910844690577) (lf 15906349229) (lf 1941709) (lf 140754468831420)) (node (lf 87421443301523) (lf 103366442524820) (lf 14967054551) (lf 3326235)) (node (lf 86322065875085) (lf 139100905971869) (lf 123710025097375) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 1294366) (lf 92918464454791) (lf 92918464454791)) (lf 100617059377319) (lf 127007486189767) (lf 69826438291503)) (node (lf 1220629) (lf 16040468655) (lf 14966972559) (lf 141304224686305)) (node (lf 18143619768341) (lf 101717107974313) (lf 1008925627905540248) (lf 3522857)) (node (lf 8191210140077751713934) (lf 69823216607263) (lf 1585320401457250336) (lf 3391835)))) (node (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 53330676293649) (lf 1441187619047702576) (lf 57731273252903)) (node (lf 42333143965709) (lf 97318121808009) (lf 12101532530700077006856) (lf 111225344864161882050265136)) (node (lf 86321931657349) (lf 62126769446929) (lf 132506252353743) (lf 3449251)) (node (lf 7969822186296669536392) (lf 1548349) (lf 16980287645) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 9445602264933595545760) (lf 132506789404873)) (node (lf 113810124972175) (lf 7315267629) (lf 1679437) (lf 2089191)) (node (lf 17044108140551) (lf 106114751733905) (lf 1744981) (lf 3277077)) (node (lf 981871590655615122) (lf 106115557187741) (lf 69825364451415) (lf 3211591))) (node (node (node (lf 40134925950983) (lf 123154966773776) (lf 40134925950983) (lf 40134925950983)) (lf 12148121765) (lf 954875284611965060) (lf 16175177901)) (node (lf 7674638256168252850316) (lf 3288719399) (lf 5436465223) (lf 210015244632126)) (node (lf 100615985504407) (lf 1499191) (lf 119311441764553) (lf 3490077)) (node (lf 12684894365) (lf 35738356244535) (lf 140202699612319) (lf 3359055))) (node (node (node (lf 110512261111943) (lf 1490998) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 118211393151111) (lf 140203907735759)) (node (lf 46731190509587) (lf 12819226767) (lf 53331750412361) (lf 1157564759124345056)) (node (lf 10330320810210796666888) (lf 101717107875993) (lf 1794203) (lf 3260715)) (node (lf 35736342749213) (lf 140200686117051) (lf 141302345490649) (lf 3375457))))) (node (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 53328528793617) (lf 140200686117039) (lf 15906709701)) (node (node (lf 110511187370117) (lf 138552693194836) (lf 110511187370117) (lf 110511187370117)) (lf 1035923583082487942) (lf 1035945575865442438) (lf 140203773255855)) (node (lf 46730922074117) (lf 35737416622121) (lf 62128917192781) (lf 3162371)) (node (lf 101715094462601) (lf 833265998702641304) (lf 16980336853) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (lf 106113677910169) (lf 106115691421881) (lf 13208364209916567142438)) (node (lf 112710479126669) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 141303419347121)) (node (lf 117110136316053) (lf 97318524493969) (lf 114912724066449) (lf 3490055)) (node (lf 50029859676187) (lf 35738221977645) (lf 1135030265628426396) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 1351717) (lf 46734412161093) (lf 15638012073)) (node (lf 927837191354310790) (lf 12685025453) (lf 12249124497688531337228) (lf 1761463)) (node (lf 47832447000599) (lf 8855234388183685070992) (lf 1761367) (lf 3408153)) (node (lf 33537319477275) (lf 106115557138589) (lf 123710025195735) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 86871887822876) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 56629748359175) (lf 1135039063399170220)) (node (lf 1812111379) (lf 7449468967) (lf 14966989007) (lf 1153061708313116862)) (node (lf 118208171532435) (lf 170427993604118) (lf 123709622493385) (lf 3227941)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 8265145767599913156766) (lf 3539285)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (lf 53328528777241) (lf 105015642808479) (lf 15839592644)) (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 57727649128487) (lf 44535120453641) (lf 1974385)) (node (lf 83417800140907063963435012) (lf 35737416605737) (lf 62127843385361) (lf 3252619)) (node (lf 101715631349909) (lf 4094124059) (lf 16980386005) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 123708011454623) (lf 141300197744817) (lf 62129454243881)) (node (lf 25840603766799) (lf 1433773) (lf 8560262142083443769480) (lf 8892402629997261095088)) (node (lf 117110136283269) (lf 132503030849681) (lf 132506252353737) (lf 3211535)) (node (lf 87421711769747) (lf 68723839311917) (lf 53332690034719) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 1315079681447600132) (lf 1459212463857246212) (lf 68727060930605)) (node (lf 82209907429036952849055752) (lf 11611185293) (lf 1679557) (lf 141304224653501)) (node (lf 84022336846697872777953286) (lf 101716973625493) (lf 188022327394326) (lf 3522841)) (node (lf 10477894764999764770828) (lf 139101174472861) (lf 140202833862871) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 116558836432926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540203047) (lf 12027736546106405347334) (lf 69826572574799)) (node (lf 10403094675) (lf 91277957943850287122137102) (lf 16040714439) (lf 141304358904033)) (node (lf 6715326495144419672198) (lf 12819292327) (lf 1008925627905638600) (lf 3424553)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 1585320401457250336) (lf 3473751)))) (node (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (lf 35736342700049) (lf 1581121) (lf 129757942939812)) (node (node (lf 7379454313395251101828) (lf 2064508) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331929608) (lf 12101424440460528091144) (lf 62129454063665)) (node (lf 99516339626131) (lf 35737416572945) (lf 123709085573321) (lf 3326211)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 16980385949) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 106113677893777) (lf 141300197695665) (lf 16175145191)) (node (lf 96216999387271) (lf 1417261) (lf 1794253) (lf 1024085)) (node (lf 17044108140563) (lf 106114751766673) (lf 8855446076609906966728) (lf 3490067)) (node (lf 102815008776339) (lf 68723570745373) (lf 69825498701903) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 85771570872336) (lf 13745036271623) (lf 13745036271623)) (lf 12148088997) (lf 13490495621) (lf 1639378441399271468)) (node (lf 6493974569610265067656) (lf 15906218125) (lf 1679501) (lf 2089087)) (node (lf 100615582834835) (lf 101167217803412) (lf 14967038151) (lf 3375389)) (node (lf 10537361557) (lf 139100905906333) (lf 140202833862815) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 139648580960286) (lf 110510650499207) (lf 110510650499207)) (lf 96218610196615) (lf 113812943986823) (lf 13503521126143398363182)) (node (lf 15944596496403) (lf 12819226791) (lf 16040714383) (lf 141304224686273)) (node (lf 13745439023113) (lf 101717107974297) (lf 1008925627771322520) (lf 3162411)) (node (lf 1318945) (lf 96114251527134608856825886) (lf 193520556703776) (lf 3440987)))) (node (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 88521357631641) (lf 1441187619047702560) (lf 61029808136231)) (node (lf 9887797121270329483268) (lf 6789194545579406164104) (lf 128107132035271) (lf 13577312605488510795824)) (node (lf 99516339658901) (lf 91880723694654925561987088) (lf 123709085573265) (lf 3482023)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 16980222109) (lf 3391803))) (node (node (node (lf 79187223900077411688054791) (lf 3391869) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 123705863905425) (lf 9445602264933595480224) (lf 132506789404841)) (node (lf 96217938911367) (lf 4094009381) (lf 5436448837) (lf 2089175)) (node (lf 30238650343447) (lf 132504104607913) (lf 186922681532436) (lf 3211543)) (node (lf 981886983952629915) (lf 139101174472891) (lf 69825364418639) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 1179664) (lf 13745036271621) (lf 13745036271621)) (lf 12148056197) (lf 1630279) (lf 139104396091597)) (node (lf 7674638256168252850312) (lf 4228259887) (lf 7449747535) (lf 210015244501054)) (node (lf 118208171548823) (lf 34638307581975) (lf 119311441764505) (lf 3522845)) (node (lf 10537312397) (lf 69823350956091) (lf 140202699579599) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 1572928) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360903) (lf 127007486173319) (lf 140203907735727)) (node (lf 15944596496389) (lf 16040583343) (lf 62127843434569) (lf 1157564759124345024)) (node (lf 1261025489527685140) (lf 106115288703145) (lf 14967070875) (lf 3309867)) (node (lf 53328528793629) (lf 106115691372719) (lf 15101272273) (lf 3408225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e0fe83e3083d 0x200244ec4630a95 0x22863a4889f906e 0xf441ad48a38be2) (w 0x1b7a12dc12904b6 0x101c15a48a587e6 0x1fa42a843fd87fa 0x101e0c187450e4a)) (q (w 0x16d42a848a78b6a 0x22ae1c083549153 0x21243f448ad878e 0x1c7c4088624915f) (w 0x9ac2a8871f8fde 0x1e4a458c4630c62 0x22d63a288b39092 0x22e60bf88b786ca))) (q (q (w 0x16ec45248bb8212 0x22fe420883e917b 0x23061f8826506c5 0x1b72461c14702fd) (w 0x95c1ac48c58cd6 0x23264578744918f 0x213436f48cb8a9a 0xd92466c7ed0e3a)) (q (w 0x212442348cf8296 0x6bc08b81e291a3 0x2356466854c91a7 0x156246bc14b0b86) (w 0x151246cc5cd08e6 0x20a246dc12f08aa 0x5044544829917e 0x2376114819e9153)))) (q (q (q (w 0x237e1fd84050569 0x2212470c227033d 0x238e43288810ad6 0x2396448856d1101) (w 0x21043ac48e790ca 0x21d4117887e8eb3 0x21043d548e99122 0x23b61c2887891d7)) (q (w 0x21243fe48ef90fe 0x17d4479c84711e3 0x23de1c1887891eb 0x21fa3c6c8370f19) (w 0x23e644b88990dda 0x183a47dc8410fc5 0x23c43f448fd8cb2 0x201247fc54b11e3))) (q (q (w 0x240e3d88901900e 0x23bc43249058bea 0x242647b887a920f 0x1b7a485c4790ab1) (w 0x21243d4490d87ca 0x53e39f814e921f 0xd8c39fc8b30f51 0x244e10f81ea9223)) (q (w 0x222248ac3310569 0xb941b1491787fa 0x87c0f642e585d2 0x24663c9836285d3) (w 0x221248dc849104d 0x1d0a48ec87b024e 0x1c843ae47158e2a 0x1d7612b83528e87))))) (q (q (q (q (w 0x1f5248fc7fd0be9 0xab4259877f0ff6 0x248e08d83549243 0x10ea270c4e10a95) (w 0x11e40044925867e 0x1c743f2853e924f 0x11020e7c1cf0eb6 0x1e023f2c2270812)) (q (w 0x108a3c0c2ad0e32 0xad2494c5f51206 0x21043c5492b858a 0x24b61ea83548f17) (w 0x9d41b8492f825a 0x243e48788469263 0x1562499c5c71215 0x212440549358ba2))) (q (q (w 0x24de32c86aa9017 0x18123bfc77f0559 0x211a49cc2290bae 0x243c46248479236) (w 0x1c943f4854c9237 0x17d449ec7fd1277 0xf3c221493f8b66 0x1cfc20f49418466)) (q (w 0x251601686129287 0x6624a3c4530a89 0x116c2a24949811a 0xd8639f83609297) (w 0x24624a6c4cb0c1d 0xf941b149198e4a 0xf944a18362929f 0x20fe475883e9287)))) (q (q (q (w 0x25463b788370f59 0x13b44a9c57f0bc9 0x184a4aac1f303d6 0x8544a1495788a6) (w 0x1c843f8854a92b3 0xf942d983630f36 0x2576123861092b7 0x21344afc8370fd9)) (q (w 0x1f124b1c54b12c3 0x259e4008965906e 0x25ae2fa89698936 0x21343cbc8370f2d) (w 0x1b7c4b7c36312db 0x2156035885492e3 0x113a4b9c4450c1d 0x12cc3e687090f6e))) (q (q (w 0x184c168866692eb 0xb4415449778c1e 0xad24bcc6670596 0x20dc3b7497b87a6) (w 0x25ea4bfc82b12fb 0x1fb42a5497b8786 0x7414a471d8e3a 0x260648085f48fdb)) (q (w 0x1c96392879306cd 0x1f0a4c1c5b30a95 0x183a4c2c7e31082 0x198c30849878cc6) (w 0x262e12e83529313 0x10524c6c8f30dbd 0x10560f981ed0732 0x1fc238bc7190e2d)))))) (q (q (q (q (q (w 0x1edc2264719900e 0x12cc3e6844d8e12 0x264608b8354931f 0x17c44c9c903083d) (w 0x23fe47f85f0932b 0x17c24cbc50b0bed 0x1fc42a7499991e2 0x266e1b4879b0e42)) (q (w 0x1fc4390879b06cd 0x1fc60a088a68e43 0x1dcc453c8070f91 0x267e14b849b133b) (w 0x1d3a4d0c3b11285 0x268e0c2874f8e46 0x17da4d2c5110be9 0x1c3400049a789f6))) (q (q (w 0xbc421d470d8e1e 0xbc421f470f85ee 0x228c0c249a985ee 0x26b60d881ee9357) (w 0x19524d7c0670305 0x12cc3e687091032 0x1dbe44f876e8cab 0x1e723bac7230ee9)) (q (w 0x9e415a479d8e46 0x142c319849a913f 0x1e424d9c06d1363 0x259c2fb47918e46) (w 0x1dee3bd82ac936b 0x12ca4dbc06d0931 0xeec15a47d18fa2 0xf441e082b49373)))) (q (q (q (w 0x20b6417882c9377 0x26fe35189bd9006 0x1c8c41949c18bee 0x253a391c7b30d46) (w 0xd524e1c7ad0f2e 0xfcc45d42cd859a 0x20bc3e348bb827e 0xb624e2c74b0f8f)) (q (w 0x27140c249c7814a 0x22ee10188ba9393 0x14fa4e5c39d1285 0x108a38dc71b0fc6) (w 0x27244d849cd8f5a 0x22842fb49c980da 0x18424e8c185139f 0x4fc1b449d38cca))) (q (q (w 0x86c107886893ab 0xda445a818290d3 0x275e47d8746916b 0x1c2638487070001) (w 0x153a4eac3f313a9 0x20bc3b849d98e42 0x1c1a4edc74b0ee3 0x153a226c001089a)) (q (w 0x51c46187079192 0x277e10785f093bb 0x10e24f0c1430305 0x80c3f849e38456) (w 0x1d2641b87488fe3 0x279e0bf89e58f5a 0x260a4f4c3e306d1 0x1f8a4f5c5b31332))))) (q (q (q (q (w 0x18c0c247e391d6 0x27b63fe85f091d7 0x60a4f7c45b0c25 0x27ce21289f193ca) (w 0x3724fac1350a9d 0x23c42fa49f7814a 0x27140c148f18aa2 0x27e619d80dc938b)) (q (w 0x4644fdc1af01e5 0x268e4d1880893fb 0x23c24ffc9030bed 0x1fc06c4a018a16) (w 0x35c26685369407 0x21243b64a0581be 0x235a3c9c793140f 0x3bc0f648d787e6))) (q (q (w 0x282e0508a029413 0x201440387b10849 0xc5c21248058bee 0x26e61e289b8941b) (w 0x108a507c25f06ad 0x8344ee436186c2 0x25fc14b4a118206 0x279e4f384249427)) (q (w 0x28561d8820d0849 0x285e2e183e90dbd 0x1ab250cc14b1335 0x61250dc6b30996) (w 0x18cc14b8a1d93b6 0x1b414b4a1f80da 0x26e2511c6331443 0x2896220843d0656)))) (q (q (q (w 0x1b5421e866507f9 0xcdc1fe4a278792 0x1b52514c43d0886 0x143c24d4a2b8596) (w 0x28be05d80de945b 0x2482518c66b0db5 0x1a820d2c1a5034e 0x20dc4264a33908e)) (q (w 0x26164c2849c946b 0x216a3f4ca070fd1 0x204a42dc06d00ce 0xf2c15a4a07900e) (w 0x281c3e443cb877a 0x19cc33a89208f93 0x28de41b882a940f 0x67a51cc8270d41))) (q (q (w 0x21343714a3b808a 0x1102371c80f106e 0x1b8c3114a3d865a 0x28d651a880e8dc7) (w 0x10f4221833911bd 0x20464178810947f 0x1812520c51d0c09 0x17343024a438ba2)) (q (w 0x2bc0d24a458a3a 0x291e3058544815f 0x29260cf80210335 0x1f12525c11f06b5) (w 0xbc422047c5946e 0xf144dc88df146f 0x110c19b88de949b 0x2ec1814a4f887a))))))) (q (q (q (q (q (q (w 0x26e452688df0656 0xad2526ca4f078a 0x110c1fc83ff0672 0xfe415a4a51887a) (w 0x29560d8839a94a7 0x1b524b0c9610a99 0xbcc4954a578cb2 0x296609385449257)) (q (w 0x2a252dc433145d 0x1c5c0004a5d89b2 0x74c04d81a48e2f 0x1ac20d2c1fb03a2) (w 0x297e196844105fe 0x26e2530c06b0939 0xffc4dc4a63865a 0x266a532c4430882))) (q (q (w 0x118c313499b88c6 0x29a605d81f294cf 0x1ad2535c0b501bd 0x243c3704a6d8c86) (w 0x29be3358421121f 0x19ac35087c50935 0xb341ab47c58a1e 0x170c1f48a6e859b)) (q (w 0x29c6335869a94df 0x1eca539c123141d 0xbe40f947b38f6a 0xdc253ac40f06e2) (w 0x258450b4a7785e2 0x2f427c4a798b86 0x8bc46f844094f7 0x1c001813294fb)))) (q (q (q (w 0x203e41b880e94ff 0x20de1e683bf0569 0x2a061ff8a770881 0x1c72541c0250a89) (w 0x1d8a38ec84d0b86 0x298c52847638f6a 0xce42214a6594ca 0xf241aa4a85878a)) (q (w 0x23662b088d8950f 0x22b2544c55f14b1 0x8c450548ad823e 0x2a2e0a589e89417) (w 0x293a515c3d31455 0x16fc2704a4f8456 0x29361158a4c89c3 0x23e2c62d0f89))) (q (q (w 0x1c2c00047138e26 0x638880008e17 0x3aa01fc727007d 0x1ce407547118e6e) (w 0x1c9e3bb82ac81d7 0xab239bc7790559 0x1e0c17742ad8efa 0xe4e3cf839285df)) (q (w 0x12ca39cc7cd0965 0x1f4c25947778f9e 0x1df63ea84b28ef3 0x131a259c7d70965) (w 0x1f6c26347838fb2 0x138e3ee84e2898f 0x15e23cfc7f50af1 0x212427145798fee))))) (q (q (q (q (w 0xe4e420839289c7 0x1e7a3c1c8410f05 0x20bc399479f9082 0xbbe41782ee8e67) (w 0x1d823a6c8070e99 0x201c01f4761900e 0x1c464038710807f 0x1d7a263c807098d)) (q (w 0x1ed439a475f8f6a 0x3ae3da80ea8e6b 0x1c9a3dac8390f75 0x20e439c47279072) (w 0x1c2e41d870a8e73 0x1dda39bc83b0e6d 0x20d43b347779076 0x1ee641a87b88ecf))) (q (q (w 0xab2000c8210001 0x20843bc42ad9042 0x1c4e3fd87128ef3 0x1cc23bec7fb0ef9) (w 0x1e9c3aa47318f4e 0x1cae3d3872a8eab 0x289a396c7a70e59 0x115c25847a78dda)) (q (w 0x223ddc6430a5e 0x233a3e6c16102ae 0x1e741b247cf87c6 0xd5a3eac8530fa7) (w 0x9541ab47d784ae 0x79c05781e88fb3 0x1a8a057c1e90162 0x144414c80b192fe)))) (q (q (q (w 0x294a0f4c31b00ce 0x110c21e832b066e 0x1f761ff84408fb7 0x265a3fac9510525) (w 0x15742a247f78436 0x1cc639880b28ff7 0x201e17982fd01ad 0x1272410c02d06a5)) (q (w 0x275c29f482f8a16 0x20e60818185106b 0xad241dc9b50939 0x1c32420c3370656) (w 0x16b436f48498272 0x140428384b2919f 0x275e07f818492ff 0x21022d7c5af0be1))) (q (q (w 0xa5a513c43f14aa 0xc642124a8d86be 0x2a463a78832951f 0x6bc549c16701e5) (w 0x1dc0044a95822e 0x217a54cc083152f 0x43a04a9b9082 0x195a0a9c1530e83)) (q (w 0x17c240dc77d1036 0x16b44678a9d91e6 0x2a8609c8364953f 0x17c2551c6c710f9) (w 0x4dc0bf4aa58b5a 0xdcc1a9413781f2 0x17662ec84ba954f 0x1e8e1dc82ad0f45)))))) (q (q (q (q (q (w 0x1892000c0010e79 0x16ec370473d84d6 0x11dc2544aa987e6 0x13542c384ba9557) (w 0x176c25d4aad8daa 0x3dc38945db8bc2 0x2ac61348366955f 0x2ace050808301c1)) (q (w 0x10fa535c07714d5 0xdcc21c4ab58812 0x2ae605280d6956f 0x17da55bc401156d) (w 0xfbc36f4abb8a0e 0x16409e818287df 0x21260a18848827b 0x2af611b822310b1))) (q (q (w 0x242a55fc13f06c9 0x234436f4ac182d6 0xfdc15687a49587 0xf6c21f42ad871a) (w 0x1e962f0855887ef 0x29ae5598a6b0011 0x22562c6bf1131 0x1b720b3c16702d6)) (q (w 0x1b52563c2df05c2 0x1bc455a4ac98dda 0x1ce639c87de956b 0xdcc1aa45138a26) (w 0xbee17d897a8fbf 0x44255ac22b1569 0x41c0c240018002 0xf243ef411180c2)))) (q (q (q (w 0x2b361e486d49597 0x2b3e1b983c906a5 0x126a568c3c906b1 0x137c36d4ad380da) (w 0x107a56ac5b70bea 0x3940004ad787be 0x2b6e036818495b3 0xa524f0c05913c1)) (q (w 0x276c14c4add8032 0x1b52570c18515bf 0x2b8e1e986618cc2 0x14840f681d901b9) (w 0x5ac05a84bb0bc2 0x2f429080dc95cb 0x2ba6412867695cf 0x1dfa56bc3a315ad))) (q (q (w 0xd62575c307061e 0x1ba45714aed87aa 0x2bc64b3849c95df 0xa5a535c22114d5) (w 0x2bd62118af392a2 0x243257bc3b110d9 0x46c4a34af991e6 0x2bf63d9841e95f7)) (q (w 0xa524b4c9690bed 0x1eb420f4aff84c6 0x27940c24b018e92 0x2c0e46886e093cb) (w 0x12ea487c90f0845 0x1562582c59f0b16 0xd92583c1670bb6 0x1f1c24e4b099166))))) (q (q (q (q (w 0x10243734b0b8e96 0xf1c09687de961b 0x2c461358294961f 0x2c4e1a1822b087d) (w 0x2c5628c85250975 0x22f64ea896d1179 0x14842d2822101b1 0x1b7a4b6c4b9017a)) (q (w 0x27942114a9d953a 0x4dc088870c962f 0x1e7440a4137827a 0x16dc2d6877c827b) (w 0x16dc2d687d09633 0x246648c876c9637 0x1ff258ec9510835 0x240c2f84b039606))) (q (q (w 0x1e6c3a6817a963f 0x276e4ed81829643 0x139429b4b23852e 0x289417f89b8964b) (w 0xbfe1158a4f149a 0xce619c832d0569 0x17d2526cae307f9 0x2b8e0c28a4f9142)) (q (w 0x12ea578caf10bd9 0x2c243d44b2788e6 0x2cae08d80089653 0x1a8c596c9bd0be5) (w 0x2cc640485f6965f 0x2732584c3e51611 0x1ea421149cd8e92 0xa5a584c3e51612)))) (q (q (q (w 0x46c2a2476f8ede 0x2cd61358af49667 0xd82410c82106a9 0x246c2114b3787c6) (w 0x17c447986da9673 0xd5259ec66b1677 0x243a59fc12d1376 0x3625a0c5bb07d2)) (q (w 0x16c0c14b4383b2 0x2d1e1f18364968b 0x9bc1b14b49827e 0x13743104b4b87c2) (w 0x7c06e44dd89be 0xc4c21244df81be 0x16e62dc85f48627 0x17b24f4c13f13d1))) (q (q (w 0x12dc2d14b4d8a16 0x14342fa45a38b4e 0x2a25a7c2190b4f 0x7e06e80df003e) (w 0x17ca5a8c2150be1 0x4d41b84b538a12 0x2d5e08f835496ab 0x17545acc5170c09)) (q (w 0x7b417e80c496b7 0x31625c85cb03de 0x9c26b81df0151 0x9e06c80df0592) (w 0x77e04381230341 0xefc41b83390fb9 0x20b434c47dd94a2 0x1f1623187c494a3)))))))) (q (q (q (q (q (q (q (w 0x17c2294c5290975 0x199436a4b5d927a 0x1f7637b87dc96bf 0x22725b0c07f0341) (w 0x14443514b63915e 0xc7428889c096cb 0x2da60ad819e96cf 0x1b825b5c073044a)) (q (w 0x26f42fb4b6d8cd6 0xbd41a34b6f8d42 0x2946528880296e3 0x2a145b9c3fd0879) (w 0x66c02181a096eb 0x111427d84aa96ef 0xbe4362828696f3 0x2df605280e096f7))) (q (q (w 0x18425bfc25d06b5 0x65a5c0c65d04ba 0x283a08ec11d00fe 0x28d43114b83825e) (w 0x2e162318550946b 0x138a5c3c26306e1 0x22bc337846109c2 0x138e423869889c3)) (q (w 0x10e2423c129141d 0x1f125c4c22b1082 0x22bc2a74b8b80d2 0x2e3e17a86e6971b) (w 0xa1a1fcc3f91255 0xfe41a94b9185e2 0x2e4e3e0849a87f3 0x2e561b8804903e5)))) (q (q (q (w 0x2d724c5c3d11315 0x51c2a74b978b56 0x20e610788389733 0x83c41ac83502fd) (w 0x83c2fb4b9b8206 0x2e7e080817e973b 0x108a5d0c21b02fd 0x40c4ee4ba387c6)) (q (w 0x2e9e081853e974b 0x23362d983e51199 0x1fca5d4c5b316a1 0x19fc37347d38fa6) (w 0x1b9c18081f29757 0x16d40ff8b5c975b 0x97c1ac4baf8296 0x19f42e986e69763))) (q (q (w 0x2ed6113819a9767 0xdfc1ad4bb7870a 0x178c3734bb984ae 0xf3436a4bbb8cfa) (w 0x19643084bbd8cca 0x2f0628f8604977f 0x153c5e1c8c902fd 0x86c1f18a9c978b)) (q (w 0x2f261128948978f 0x2e9a2a9cbc30aa5 0x15125e1c7ab11f6 0x2ca420f4bcb899e) (w 0x2f3e10485f0979b 0x108a5e8c2030be1 0xfcc55f4bd3862e 0x2f561f288c4957f))))) (q (q (q (q (w 0x5ac5ebc47d0ab1 0xf8c104842297b3 0x1d863b0879a97b7 0x4fc5a483e303ce) (w 0x2f7603481829693 0x27624adc26b12b5 0x16cc4864bdf84d6 0x2f8e2d98a3097c3)) (q (w 0x1fea5f2c64712ad 0x8644d247fb88a6 0x2fa646f843897cf 0x2d225f5c47b0959) (w 0x1d841b24b498402 0x174456041e783ce 0x148c22884a88ec3 0x2fbe19f86b497db))) (q (q (w 0x2fc60ac811301e5 0x24ce46c89330975 0x1eea5ebc16317ad 0x2fb449947bb810e) (w 0x24ce03d816308f2 0x1b9a5f6c2d70ccd 0x129a5f9c4e709d2 0xf941b24bf588a6)) (q (w 0x1a825fcc14717ef 0x199a5fdc31d0a1e 0x25943d642d585aa 0x2ffe18c86a097fb) (w 0x1892600c82d0d3d 0xf9436e4c039016 0x301e47a86e0980b 0x302629680a701c1)))) (q (q (q (w 0x1ab2605c3d514ad 0x2fd2606c6b509d2 0x2fd623985190c86 0x12a2607c215083d) (w 0x156403d8c1189ce 0x1ec0cc4c1382c6 0x305e2da85f0982b 0x67a60cc115128d)) (q (w 0x30760b08c1b80f6 0x27d260fc125128d 0x44c1ab49f5915e 0x8d40cb4c2184ae) (w 0x308e1678260846b 0x1f5a612c1b70735 0x20c2544c2786ea 0x26ec2068a549853))) (q (q (w 0xcec1978c2b856a 0x44c0918008985b 0x1a2e17a868a985f 0x248248ac3251229) (w 0x29ea618c3ed07e2 0x82442c4a7b8a36 0x3b45044c33843a 0xe661cc81c09413)) (q (w 0x148e28b85230975 0x30d6459814706c9 0xa7a61bc1f9173d 0x7b261cc02d0042) (w 0x81c2fa43998732 0x2342b74c3b8a1a 0x93261ec1970336 0x1c4c3b3814d1562)))))) (q (q (q (q (q (w 0x1a2261fc77f0ef6 0x1532344c30109ee 0x1c642a64c418b66 0x2c040bf4c438f36) (w 0x1b423187f09603 0x311e2858968988b 0x2c5e0338317162d 0x1f62624c5bb0dbd)) (q (w 0x157446d4c4b825e 0x95401082a491b7 0x24de37a8936989b 0x612627c5b30db5) (w 0x1e4c4a74c5180ce 0x1e64408862298a7 0x18441a68a5698ab 0xdfc3ae4c578cb2))) (q (q (w 0x1c86390854c98b3 0x10f262dc25d13a5 0x84c4d24c5d844e 0x23143358a3498bf) (w 0x318e268845c98c3 0x2fa2632c50d0bed 0xeec3ae4be9844e 0x82c0c24c6786fe)) (q (w 0x26e41fe8a3c98d3 0x251a51ecb75150a 0x80c60b4b758ad6 0x31ae392876c982f) (w 0x66c0cb80910add 0x31be3de846e98db 0x3102638c6e914ad 0x31d60a38c73919a)))) (q (q (q (w 0x12b262ec38518b9 0x2140d04c7788be 0x15414a4c79870a 0x31f61e78a5698f7) (w 0x31fe11f85350c09 0x1d8226cc4d917d9 0x1bb45de47618ac2 0x2fb62b58c18977b)) (q (w 0x2ad23ecc3750fb1 0x15b43dd4ab58686 0x302e3748c0a8f77 0x30825fac55d17e9) (w 0x15944994c198706 0x29961b98a649267 0x2d02294c51d0a51 0x1bc451e4b418412))) (q (q (w 0x29363788a4c947b 0x25b258bc217162d 0x16fc270496d896a 0x289e1118a2689c3) (w 0x1382572c22115c9 0xf3c51344e189fe 0x21e4047885e879f 0x21e403e8008944f)) (q (w 0x2abe07f8aae9843 0x215642d885510c5 0x1f5a42dc26b06cd 0x23245cc48638236) (w 0x51c03684630302 0x320609d854e9193 0x232c0bf4c8388c6 0x188e17086229197))))) (q (q (q (q (w 0x602642c4630c41 0x4ec2a64c87828e 0x1ddc3fc85c49913 0x1fe6231854e8b8b) (w 0x2caa645cb8d0ff9 0x87c0e04b2b825e 0xd9a0e0c1f303ea 0xb9c33c4c8d8292)) (q (w 0x1c2439d810e85cf 0x1cee15c824e821f 0x2d82647c765049d 0x44c0cd4b618246) (w 0x9040d04c9182b2 0x16d44474c938ad2 0x16cc43b488f8b76 0x1f5a438c88f10e2))) (q (q (w 0x153243bc381024e 0x219a447c14b0b86 0x215a64ac8590426 0x81e64a81ff040e) (w 0x51c0a4814d021d 0x1a8415e881a992b 0x23d45184c978d32 0xc4e10b831291eb)) (q (w 0xd941b1803902a1 0x13402885589933 0x10c02385589937 0x28ce51986e0993b) (w 0x327e1f9814b06d1 0x1b6a22ac4551851 0x8b40f64c298b7a 0x328e3df846e9943)))) (q (q (q (w 0x32962de85bf1241 0x222a2f3c57b0bcd 0x3122653c8650abe 0x15ec2f44c4987d2) (w 0x2bf657e88529953 0x312610483e91892 0xb4616882c50d5d 0x1c603887090e51)) (q (w 0x232a394c50b0d41 0x32b60818cab828e 0x32be32f85250d55 0x2baa658c7170965) (w 0x32ce20f842507ba 0x21aa11bc237087d 0x1562435c1090202 0x35a65ac6c30906))) (q (q (w 0x32de03f88410146 0x53a65cc38103bd 0x504465414f8e16 0x32f61ba83529977) (w 0x43a4a4c5651291 0x16ac3e8410f81ca 0xb8433b4cbf8b62 0x48c1bb8a0e85c3)) (q (w 0xd9439f889a941f 0x111c658473f87c6 0x9401781a09137 0xdd46254cc188ba) (w 0x330e4be884c9897 0xa5a662c12706a9 0x33261b18cc78f26 0x14fa665c26b06c5))))))) (q (q (q (q (q (q (w 0x1d3c0c04ccd888a 0x33463278920999f 0x328a669c4630929 0x5242a64ca38e2e) (w 0x335e22f854a99ab 0x672026c04d1475 0x2c2251dc159022a 0x1542584c21b028e)) (q (w 0x1ea2466c5b3119a 0x2a406c4ac39586 0xe7c1d3878099b3 0x33765b187a899b7) (w 0x337e1d183af1241 0x101a670c21b0845 0xa62671c2010282 0xf6c5aa4ce580da))) (q (q (w 0x339e3c0882496ab 0x28424b0c961189d 0x1f543704a1188c6 0x33a62d9814707ca) (w 0x25c2675c8af0ff1 0x33a42d988cd0c3e 0x247a466c14707ca 0x257c44e491f8a16)) (q (w 0x313e2d98c4f109a 0x142c674c5b30bd9 0x33be090819a99db 0x1c4a58fcb1f0849) (w 0x1c1c0c14cf193c2 0x33ce4f284248e0f 0x258e23189631461 0x2cd267ac073033d)))) (q (q (q (w 0x268c4cb4b3587ca 0x23146618a2299ef 0x330e18c83e504d6 0x5fa67cc04b0905) (w 0x19cc36d4cfb8272 0x1ce428a4cfd8b6e 0x1ce60b289fc8a2b 0x1b724fec5030bed)) (q (w 0x1b424e4cff87be 0x340e18c841c9a03 0x1c5a42dc14710b5 0x1dea682c13b028a) (w 0x23445184d078ce2 0x342e232870c9a13 0x1dfa686c3db083d 0x2432687c3e707be))) (q (q (w 0x1d0464c4d1191a2 0x326616186a28e83 0x2f4a677c23319dd 0x72c20e4d13843a) (w 0x345e15f877e9a2b 0xa5268cc0670531 0x1cec14b403d807a 0x1234226473b852a)) (q (w 0x2dc421f4d1b8026 0x302c5de83cf0dce 0x88c20483c70dda 0x29b632c8a6c96e3) (w 0x24b608f83771259 0x118c13587ed0899 0x1184658444d9a36 0x15b45e447ed8896))))) (q (q (q (q (w 0xf2437c84429a3b 0x2b760078adc9a3f 0x348600780190531 0x347a691c7690e75) (w 0xa62692c3810482 0x190c2534d27857a 0x10f2694c56d0a5e 0xfb436f4d2b8802)) (q (w 0x34be05a80529a5b 0x1dea1c6c38d0dbd 0x185a698c3110612 0x1852699c6590c86) (w 0xe041ad4d358da6 0x111c23287ec9a6f 0x34e6321860e8fdb 0xdc01e4d3b8cb2))) (q (q (w 0xe401a8294807b 0x1a8a01cc03d0a9e 0xa4611403d898a 0x25fc01e84b29847) (w 0x9241d9834a807b 0x34fe13586269a7b 0x183a024c04916f5 0x4c14a4b7b8c6e)) (q (w 0x35066468717003a 0x1a8a6a1c66504c1 0x84c2fb4d458632 0xa4c160824e9a8f) (w 0x91c18282928583 0x299637d8a649a93 0x7ca5c3cb870529 0x57420083710092)))) (q (q (q (w 0x352e0b483708093 0x1dfa6a6c2670525 0xfac2e24d4f87c2 0x3aa2e2cc311242) (w 0xf141fe40eb8346 0x354e22084431aa3 0xc9419889b916e5 0x4d40cd4b739aa6)) (q (w 0x1bb452689249aa7 0x131434c49258792 0x35566338914949b 0x104c5d54d579a3e) (w 0xd546adc97b1ab3 0x357e20982b49abb 0x56c060839903e5 0xe6605080308183))) (q (q (w 0x1dfa6b0c63b0c25 0x35721cfc39f074e 0x11942a74d638dd2 0x1b9c34481f29acb) (w 0x359e15a86bd081a 0x359a5d6c4131759 0x8a45d6897b16be 0x104c3734d698dd6)) (q (w 0x62c63b854e9ad7 0x2eb46b34c77826a 0x35960a68d649acf 0x215e10f822510ad) (w 0x215c433823110b1 0x216612b8cbc90af 0x358265ecbad12f5 0x1bcc5b94d6d84ae)))))) (q (q (q (q (q (w 0x35be05d80d696e7 0x30da02bc0570305 0x102c15a4c378282 0xbd44bd440b881e) (w 0x32bc36a86b51ae3 0x357232fc65f0a4a 0x132c2554caf8bae 0x23762b688dc8997)) (q (w 0xd8a657c6eb195d 0xb9e33c82e707c2 0x17c2336c66d0d41 0x352a0bac5b302ea) (w 0x102c4984d4b84f6 0xaa26aec3d312f6 0x95c6338647122a 0x325e2458c969ae7))) (q (q (w 0x35d603c815b032d 0x3174221833111bd 0x317648a8a7c8663 0x3072529c3ff14a5) (w 0x15b460a4d778ada 0x226e225889a982b 0x35e607c81070e2d 0xa92498c40f1261)) (q (w 0x23726bdc27d0c76 0x26b415a48dd8122 0x8a40cd49ad8816 0x5940044d7d82ba) (w 0x40c432416582d2 0x13640184d7f90da 0x1a826c0c6170063 0x29e443a49bd937a)))) (q (q (q (w 0x153253cc13502ba 0x5d638c890102ea 0x2186433810310c1 0x28c2433c1ff10e9) (w 0x15346c1c71910a2 0x1c7638e8a169b0b 0x224c44a8b8b10bd 0x1b143228305064e)) (q (w 0x21940998c4d1872 0x9d46138a7901da 0x1c76231871c94f3 0x1b146ae889310ea) (w 0x21644bd83d514f2 0x29e612b8acf10fe 0xbcc61080ed06e1 0x191c62682a1054a))) (q (q (w 0x9d412b8c27051a 0x35763608898989b 0x25ec626888114f2 0x321253cc89710b2) (w 0x1fe433587ef1022 0x1adc29e8a789b0f 0x2164626897a94f3 0x274a626c8971102)) (q (w 0x29e443d4d8984a6 0x362e1ba887a94f3 0x56c0044a7994f2 0x14ac25d4d8d82aa) (w 0x8746324d8f8a3e 0x36462da854c98cb 0x2d726c9c71f1731 0x36560a585b50412))))) (q (q (q (q (w 0x239c11481df1b19 0x365e44085eb10ca 0x23726cccbaf10e9 0x12ea46ec8811b2e) (w 0x6e40624d978baa 0x23760b988dc818b 0xca46cdc6810d61 0x226cec97b0da6)) (q (w 0x177425d4d9f80f2 0x368602280088bbb 0x368e27084611725 0x369632c86450c21) (w 0x292a6d3c7f91125 0xbcc0f94a4b87aa 0x36ae1208d569b53 0x164c22e8d3506a5))) (q (q (w 0x95c29e87d70246 0xbc44bd875c9b5b 0x191c6d7c2a50552 0x226a6d8c2570122) (w 0x22bc29f854f0292 0x16c43ff87fd11f6 0x143447f85f70b56 0x217c07a81f708c6)) (q (w 0x2dac0ce819f1126 0x363401980791af6 0x220460c8a730012 0x15bc6cc82571b62) (w 0x21b46d88dad1122 0x151c43e853d1496 0xf945804a7384ae 0x21fc4368d7f041a)))) (q (q (q (w 0x21941ce83c907aa 0x225c6d6c3531af7 0x21940a382570d6e 0x1b9c18081f49b67) (w 0x3bc1a9897b0826 0x165c1ab813301da 0x36cc44c86eb0bae 0x95c35b88970a7a)) (q (w 0x18ec6c388929b67 0xbc6d28613112a 0x51c12b8d7b06b6 0x118c4ee4d8790ca) (w 0x2eb444981f71b6b 0x35fc1a9897b0d7a 0x226437585d70b2e 0x1400181711b0e))) (q (q (w 0x225c2a3887d1b66 0x220443282570d6e 0xf2439f887e9b0f 0x165c4368353073a) (w 0x1adc44b8d8710ea 0x21f4432814704ae 0x16a417d86e68e7f 0x279c18282a107b6)) (q (w 0x83458086eb195a 0x21fc4368d7f1132 0xe741e483d51af6 0x225c39f86470eba) (w 0x21940a382570d6e 0x95c6d642fb90fa 0x224a39fc865028e 0x2e942318b018d7a))))))))) (q (q (q (q (q (q (q (q (w 0xf241ea886910da 0x95c39f889906a6 0x269c253473f90ca 0x1d3c222845f1012) (w 0x2e845cd8ba5195b 0x21fc434886d1afe 0x191c3ae83c907aa 0x22442b8873f1102)) (q (w 0x29cc432814705f6 0x225c2a3887d0a7a 0xd6a17dca790d6e 0x36ba39fc11f1376) (w 0xbd4314486984ae 0x2e9666787f294e7 0x2fe63f3879d17f1 0x184c308802f18c5))) (q (q (w 0x318e4e688c2805f 0x16c4280846911e1 0x35ee22f8b98999f 0x12ea668c64d19a1) (w 0x21ea6c3c5850b2a 0x18a444942fb85f6 0x27364e681829b5b 0x2bb607a8aed1afd)) (q (w 0x12345cc4daf84ae 0x1d3438c853f0302 0xd943ca879b11f6 0x225c43281471b5e) (w 0x21b450888929b5f 0xf9444c85970d7a 0x224444b88651b5e 0x36be18684229423)))) (q (q (q (w 0x184c10684451069 0x191c2cb886d1afe 0x51c4488a111102 0x284644b825710ca) (w 0x20d43a7848b1661 0x95c5768ba113ba 0x2cc643281470436 0x2e844ee8cad1069)) (q (w 0x2cc4440864715da 0x28442f5821b0ae2 0x51c12b86b7112e 0xdfc43f887d10ca) (w 0x242453c85470a7a 0x60a17dc28d05f6 0x22bc6bd48359616 0x29e63e3849a9423))) (q (q (w 0x1d1217dc2fb10f5 0x14746ce4aed99d6 0x2cc608980089617 0xba656c2571b49) (w 0x220423188930c76 0x17242e984ba99d7 0x17762f185dc8b93 0x1fe26bdccad1129)) (q (w 0x16c0c047d38fa6 0x12c427284869b3b 0x115c30b4487895a 0x226d2c64704b2) (w 0x16fc44d4db3835e 0x115c0188da49b6f 0x1aec17d403184b2 0x36e622b86129b4b))))) (q (q (q (q (w 0x2d9a0aac1550011 0xbc41454b67843a 0x36f65b187fc9b77 0xab2018c0890061) (w 0x16cc4b142ad85c6 0x86428885f685c7 0x370628e84ba9b7f 0x21f46e1c8d710e9)) (q (w 0x27964f2841e9b8b 0x32c26e3c20102fd 0x108a234c46b08d2 0x37a6e4c21d063a) (w 0x24146e44dcb817a 0x22426e6c511043a 0x21fc47c86f90b66 0x1c4c6874dcf8d92))) (q (q (w 0x374e362887c9ba3 0x13ec24784af1101 0x260c2fa805508be 0x1d3c45787ff030a) (w 0x15c43f387e111f6 0x14f40b985470bd6 0x37562c984ba891f 0x160c25d4dd78b06)) (q (w 0x239c2c98b5b1bb3 0x11ac4ec48e79102 0xf746a74b5b84e2 0x219411488e69a9f) (w 0x16cc6ae48e79122 0x1f1618e87c49bb7 0x2f160a2846b1789 0x1a626e3c1411b8d)))) (q (q (q (w 0x237c21e4b2d965a 0x377e0a68b5a9bbb 0x3786134846513b1 0x1052240c04b0901) (w 0x378e34284f309ee 0xff26f2c50d14c1 0x1ac4d84de7977a 0x10f451588de9363)) (q (w 0x20b43944d1f9a3e 0x26be10c89ae9bd3 0x37ae0a082031195 0x2284628c21918a1) (w 0x1c824d2c219134a 0x15326f6c14704d6 0x2e943fc4def974a 0x11041df8840974b))) (q (q (w 0x1f6e200822b0fb6 0x232a56fcadf0301 0x37c60a085c303f2 0x2d726f9c5b51bd5) (w 0x8bc6ee4df58b66 0x37de33d86289bbb 0x325a05fc0bf0569 0x15342a786d90b7e)) (q (w 0x33b264bc44706ca 0x9a439049bf937e 0x1aec43d4df9829a 0x37f643283811bf7) (w 0x36626ffc11f150d 0x10f42218a2b11be 0x89c43a4e018792 0x37fc4368e01175e)))))) (q (q (q (q (q (w 0x21ec701cdd31c03 0x224c6fe88650d76 0x1b1446b887c9c0b 0x1af444c88e710ea) (w 0xfe46ee8dc49c0f 0xf24692843d1456 0x224412086bb10f6 0x219435e88991c0a)) (q (w 0x18a26eecdfd1126 0x974334834705e2 0x192c41686110d42 0x27ac4e0880308be) (w 0x32428882130bda 0x12d466c4e05860a 0x2d40f985e509ce 0xd540778d8d0012))) (q (q (w 0xcdc1cd81bb1042 0x381442f8a9b011a 0x1bb42a388ad10da 0x1be444886f7112a) (w 0x336621786390792 0x21b4702cbaf1ba5 0x224466c8875115a 0x22b44364cd98df2)) (q (w 0x237c43e8875175e 0x336421c48ad94a6 0x52c6e94baf8792 0x7dc1138b5d10ea) (w 0x1be444888ad175e 0x1aec43d863918b6 0x224c4328da51102 0x373c36488f91bfa)))) (q (q (q (w 0xc145464baf9bba 0x67c21c887d00aa 0x1b7c09a83db0d8a 0x1dd445788d10a9a) (w 0xf2467688090ffa 0x21b47028874951b 0x2a3466cc233044e 0x12242b786bb10f6)) (q (w 0x373c44a8891175e 0x377437b86f911f2 0x219444988791bfa 0x1b242a3853d1b4a) (w 0x183c6a18612951b 0x224437c8e06975f 0x377635e88989a87 0x350c701c3811c05))) (q (q (w 0x97c3094d4390ca 0x1a4436d4e0588ae 0x1c643fe88510bda 0x4c29f4e07915e) (w 0x1dd447d82911c13 0xd4c40487ff048e 0x19bc1af85ed1946 0x260c36d86df0d22)) (q (w 0x1a46703854d0292 0x240429f8b790bd9 0x1a44425885111f6 0x24019847b00f6) (w 0x22441aa80f50226 0x18ac44088931c0a 0x22b421c83051ba6 0x1be444883810792))))) (q (q (q (q (w 0x1bdc44a889318b6 0x36c443c46918c56 0x373c4488cd90d22 0x22046a186f911f2) (w 0xe044498a8d0d92 0x1a4643286bb10f6 0x183c12f84cf08b9 0x225432c8611115b)) (q (w 0x2de6244862b0c66 0x21e46d58e031121 0x33661c0853d16f2 0x2ee65dc8257005d) (w 0x1224315863310f2 0x225437b8cd89a87 0x21ec1e486911a86 0x14f443288930d76))) (q (q (w 0x227c1504691951a 0x319c12b8d89122a 0x33664298a30951b 0x38046c4c8e71b85) (w 0x1aec43d8dfd10ca 0x8f438783469b57 0x294c21d843d06e2 0x2b3c09187cd04ba)) (q (w 0x15ec5c74e019596 0x8f421d85a1068e 0x2ef46f38b8f8482 0x226436a84d50f4e) (w 0x37fc700887d1b56 0x295c6fe86bb10f6 0x36ae432853d1b4a 0x38063178a571129)))) (q (q (q (w 0x21e44838db11bf5 0x1a446d58e01120f 0x11326d5c88110ca 0x1ff429f85ed0a0e) (w 0x3d4684876d0fc2 0x1534235814906aa 0x369443c8d831306 0x360e05a8026889b)) (q (w 0x84c27d887510be 0x17b403d81f703fe 0x21b43fe80090be2 0x24b468481230226) (w 0x21ec226887d1596 0x22044328dfd0d76 0x1be444886f7112a 0x11343178906889b))) (q (q (w 0x1bdc47c8dcf112a 0x1b2443288811b56 0x239c43a444d8d22 0x36ae1e48dfa920f) (w 0x2740d2444d889a 0x52c3e9409d83a6 0xf6c46f887d10ea 0x349421e8a2b07f2)) (q (w 0x225417188910482 0x2e3a0d2c38114ae 0x2ef46f38a5709aa 0x69444c86d50f4e) (w 0xe046ff853d051a 0xbec3168d7a834b 0x1aec43d81a510f2 0x36ac432844d0d22))))))) (q (q (q (q (q (q (w 0xfe61718890834b 0x1bdc37c88f9112a 0x113434886c9034a 0x11362d988d4834b) (w 0x32ac2d985c311d1 0xf3c42f469183ee 0x235c6fa88750432 0x35fc1b9887d028e)) (q (w 0x165c44847a782e6 0x5cc6bf87a7171f 0xf6c2268b8e9af7 0x51c0b98d7f1af6) (w 0x21b26bdc37310fa 0x21d4107885f079e 0x16cc6f98cab134a 0x3626fec37310fa))) (q (q (w 0x164c25d80a9017a 0x15442f85310b06 0x51c6558def0416 0x26a45394cab90da) (w 0x3640788a969353 0xd1c05e81f303e2 0x2a423a85171352 0x10fc2c185930976)) (q (w 0x37c443a8cab0b52 0x37f4448859710da 0x22541b9887d051a 0x38146bd8c5b14ae) (w 0x237c6e140f18c72 0x316c6bd869101e2 0x21f444081a50c72 0x1aec43d889306e6)))) (q (q (q (w 0x26a607a8a8681e3 0x69421e86911ba5 0x29ce2cb886c8d23 0x21d46f98df11122) (w 0x18e462d869111be 0x220407889a9034a 0x377435d887b1126 0x316443c40f19126)) (q (w 0x36ac35d887b01e2 0x381c349829881e3 0x1fcc3ba85ed0db6 0x1c6442888af0ffa) (w 0x5e431c86cd12ba 0x5e62a688951bea 0x18e436689730a7d 0x15343f588fb02f2))) (q (q (w 0x37ec1b9887d028e 0x373c4498881034a 0x23e437c88910dee 0xd520bcc6c901e2) (w 0x51c226469181ea 0x2adc1ed887d0d27 0x217c1158a9b1712 0x6c40db81328fd7)) (q (w 0xfec1cd882106aa 0x37ac4d288750fd6 0x1a443f5c1730a7a 0x373c0bc8dfb0d23) (w 0x1be444886f7112a 0x1b2407888f9034a 0x5e61bf8dfa81e3 0x5e435d8a8d10f5))))) (q (q (q (q (w 0x3c2320c8790c82 0x220444986411b56 0x19062cb8d7e81e3 0x19ac4b9cc5506cd) (w 0x51c1358a57112a 0x23a24d2ce01034a 0x1fac21e81f71976 0x295c12e889514a6)) (q (w 0xdcc0d289a9159e 0x21d44748d2a8fd7 0xdcc3f58ddb0b86 0x1fae6fd89a510fa) (w 0x26963608ded10f9 0x22442da8b7110e9 0x2a5e2d48d7f0c82 0x1024373866912e5))) (q (q (w 0x16a40a385b510ea 0x7e43a688c2956f 0x10241b488750f36 0x25cc33486e707b6) (w 0x2adc448859710da 0x5cc4d285a9152e 0x21f413581471c02 0x1fac44c828d0d82)) (q (w 0x21ea3f5c1a51bf6 0x1fac43c86bb18b2 0x26960a38d848fd7 0x269443e83730d21) (w 0x21e40bc875c8d23 0x23e40d28dfb0d22 0x1bdc44a8dcf0d92 0x3c43f586f91122)))) (q (q (q (w 0x5e62978a6c81e3 0x1132078cdab01e1 0x26a40a387a707b6 0x5cc6f78d7f171e) (w 0x2252226c14700da 0x20b428e853f192e 0x12ec47d88b3115e 0x160c3a387450e96)) (q (w 0x19042c986050302 0x16cc2de889111d2 0x1b2422685a90b86 0x151c29e84890ae6) (w 0x3c40368dfb02e6 0x2b82226c1a5028e 0x10ec21e830503ee 0x1b41e4825d14a6))) (q (q (w 0x26a4567824706e6 0x2de4226887d06e6 0x37ec07881a50a7a 0x36943158bb8889b) (w 0x122429e844d10f2 0x11366fd83c901e2 0x153445787fd0bd9 0x224c6e981470d23)) (q (w 0x2254448850b12c6 0x113437b86f91b9e 0x22c2226c0f1034a 0x1af44498ba5152e) (w 0x1b41468173028e 0x249444a475d9bf6 0x21e46d2837f1a86 0xf24360887d0eba)))))) (q (q (q (q (q (w 0x69429e88991bf6 0x37da078c44d01e2 0x11444c341a588ea 0x3c6078887e889b) (w 0x28ba3aec40d0569 0x1a0435547a7865e 0x249663d81968fd7 0x256a206c40d1abd)) (q (w 0x5146db498788c6 0x1fb63f6854f0a96 0x3624d2c6370c21 0x1df468749a98a36) (w 0x108c0888dd0945f 0x29b63a787b30632 0x2a5e0a280591bdd 0x60a3f4c7e90521))) (q (q (w 0x20543104ab780b2 0x18bc09d854914da 0x86c0368ae2959f 0x272610d89c896e3) (w 0x2de6036820d19e5 0x13fc270866f1471 0x28e6186839e89c3 0x1d125c4c80b1a7d)) (q (w 0x26744174b8f986a 0x3482417c00f1a42 0x7f45394ba58eea 0x24142124bb99122) (w 0x30d62f18b04920b 0x21c22b89450331 0x25160398008810f 0x28ea0d2c63d0349)))) (q (q (q (w 0x1bd40bc463d8abe 0x28ee1bf8d7282f3 0x355a5b9c37f16e5 0x3ec0754c5586fe) (w 0x31600380c481d7 0x30262dc3831b61 0xdec02440c1800e 0xdd61ba8c4c8093)) (q (w 0xcc246ec38311b9 0x1a0c6f14331844e 0x2a3631d8a8c8d07 0x368a311c26f0c45) (w 0x1bd458544ff89fe 0x31362eb8d689617 0x31da057c1fb015d 0xf544c84c77830e))) (q (q (w 0xde01b8d1a992f 0x302655c23d196d 0x89c02440c18972 0xcc61c283308093) (w 0xd92546c37f1519 0x1b46434cb787b6 0x111422f84a6990f 0x346e392874499e7)) (q (w 0x34ae3558d710da9 0x2d5a69fc1790a5e 0xf8c50c4b5787aa 0x350e45b88c29433) (w 0x32c2371c66b0dc5 0x6126abc50500ca 0x365a6afc21700d2 0x33cc4f54d698b96))))) (q (q (q (q (w 0x162c58a8cf38a7e 0x314442f4d718c86 0x33cc40485330e9e 0x123c6b8886d1752) (w 0x3c410d85b30c86 0x33ce3628892891f 0x35ce4578d71913a 0x220403681850e8a)) (q (w 0x86c2d9887d091e 0x2cf4449448f81e2 0x86c24788950d8a 0x14f42a388650ae2) (w 0x226444885b310fa 0x34ec44a448f81e2 0x224c44e866b1102 0x22bc29f84450d8a))) (q (q (w 0x2cec3ff87fd11f6 0x24b443682151752 0x3c444c85b31bf6 0x35ee24483748ae3) (w 0x95c6138ceb13d5 0x219410d88990a7a 0x35ec6fd80f10ae2 0x22442b8848f10f2)) (q (w 0x123e43e8dfb0d92 0x21942b8c20d14e5 0x19643218d2a94e7 0x1bd46fd852f02f2) (w 0x2b6c43c4ceb891e 0x35ee4328a731a57 0x18c464187ed0931 0x16f4679806d08c6)))) (q (q (q (w 0x1d2c45787c71ae2 0x3c443c8d7b0e8a 0x2204247887d1132 0x375a3f6c86519d6) (w 0x29da585c8591616 0x147434086b11256 0x160c22e84bb0c2a 0x295c4bd83c30b26)) (q (w 0x1fb41bb8a0f0f9a 0x1bd467586591616 0x123c43e8dfb0a7a 0x1094161869a8d03) (w 0x1ecc536882d0fdb 0x18bc36d8853109e 0x4ec36288930cd6 0x1a0444a83191196))) (q (q (w 0x21e454b889901e2 0x21f4364848906ea 0x26b2427c8651bf6 0x1fb2495c40b14d2) (w 0x205440587b3104e 0xc642a48acf0c42 0x1fb6317866b178a 0x108c26082c3145d)) (q (w 0x20b43d88bff0d36 0x5fc4f3874b0e9a 0xc64335862f0fda 0x213c67985bd0b7e) (w 0x12241ba88790ae2 0x22646fd80f10d92 0x1a0444a848f10fa 0x258c67947ed90ca)))))))) (q (q (q (q (q (q (q (w 0x26b64408899109f 0xafc5ff85051949 0x10941ef83e70db2 0x2b8441687b10846) (w 0x1b4319874b0e9a 0x28be43c8d2b0632 0x28bc6d2862d19e5 0x21f444c80f1135a)) (q (w 0x22044328681112a 0x213c44a47ed8fda 0x220443e88990d02 0x21942b887ec909f) (w 0x2cc22b8c48f01e2 0x8a46be8a49183a 0x1fb62b6837702ba 0x243c4d6c66b19e5))) (q (q (w 0x1b241ba88790632 0xfa42448681112a 0x1fb443a81fd1132 0x15c4496886d091e) (w 0x170c0788dfb10fa 0x22646fd87ed10ea 0x213c2b8848f10fa 0x9742058b948d03)) (q (w 0xd5441081130012 0x8a453a897b06a6 0x16a42e1887502ba 0x123c2b883770d02) (w 0x123e44c8dfb10fa 0x22441f28a731a85 0x219444c814718e6 0x21d22b8c48f01e2)))) (q (q (q (w 0x360c00446818b86 0x2f2429881130246 0x213e114856d011a 0x224c0d2859f0975) (w 0x162c4b8826304d6 0x37ec62d887907ca 0x22642d9848f0ae2 0x2be45d44a2f81e2)) (q (w 0x3c42d98a2f10da 0x3622517c48f1132 0x226451788910dea 0x123c2b881730912) (w 0x167c34184ba945f 0x117c43686290b16 0x224c2a58ba90c72 0x98c135895f1202))) (q (q (w 0x24344b8884d10a2 0x373409a885f044a 0xf9444885b318e6 0x28bc44a88d710ea) (w 0x15c46fd8c5b10f2 0x2264078841706ba 0x3146ea4a49891e 0x21c23a847b0012)) (q (w 0x224c33486390c52 0xd8c46286dd04c6 0x108c3d488b311a2 0xf94427885f0422) (w 0x316c43c88950632 0x165c43682290ada 0x231431c8892810f 0x1e7438c885318ee))))) (q (q (q (q (w 0xd9422b81df0f36 0x8a404381351b1a 0x235c43a8a490ada 0x37ec2b88a2f112a) (w 0x2264078848f07ca 0x18dc45689a4810f 0x4f431245718cb2 0x18c41358363027b)) (q (w 0x21e4427c89308c6 0x14f444a8cad0ae2 0x3c424783e51bf6 0x22b604388811132) (w 0x1c4c14c838f1a2d 0x112c44d848d0f3e 0x257c20e854b0a7e 0x9943d9877511f6))) (q (q (w 0x524429884b109a 0x23546fc890d12e2 0xc64270848f07ca 0x2204456863301e2) (w 0x1e52246c899010e 0x355c24c479f8e36 0x1f0a425c633092a 0x152444d884b0e36)) (q (w 0x6a2486c149029a 0x1c443a981c7071e 0x226c211841d0ef2 0x22cc3cf87a9088e) (w 0x24341b28de10f36 0xc64270848d0b7a 0x22b446b83e50c66 0x21c440848f01e2)))) (q (q (q (w 0x2fe429f41a99132 0x9443488f710ca 0x35b44c4844508ba 0x95c315862d1126) (w 0x22b40d488791b4a 0x3c42478dfb0a7a 0x21e04388811132 0x315c30883511ac5)) (q (w 0x197c2ee865914ae 0x71e374862b0353 0x1b0443e8d9501e1 0x23ec6664351810e) (w 0x9ac54587951a76 0x71c43a86bd1126 0x21c360887d01e2 0x6a20e3c8811bf6))) (q (q (w 0x21d40d4c6e90c86 0x21c44a8351083b 0x241a1a8c8811bf6 0x1072246c14b028e) (w 0x15343f9879d0f9e 0x1ba40788351091a 0x21c44a86c110fa 0x10721a8c8811bf6)) (q (w 0x37ec360887d0296 0x1b9a20ec0871102 0x25cc43a8669081a 0x1b0443e8aef0b6a) (w 0x16a435e88931bf6 0x2202247c0870dd2 0x111469441a98352 0x1d3446188650a7e)))))) (q (q (q (q (q (w 0x1e543cd845f11f6 0x21d45dc8a8b1432 0x107424788910352 0xd4435e889304d6) (w 0x21f40788881038e 0x37ec04388950d82 0x71e3188b008353 0x118c135871f1139)) (q (w 0x21f40e386bd1126 0x295a0e3c0870d82 0x9ac50c88751ab6 0x16a435e889308c6) (w 0x1ba407881a9038e 0x21c44a86c110fa 0x32b443c41a99bf6 0x6a66fd88950352))) (q (q (w 0x21c0e3c6c110f9 0x2244375848c86a3 0x70620981c0883b 0xa5a246c62f1601) (w 0x108c29f835f006e 0x1ffc3d9877511f6 0x85447f85f11012 0x177461a84bd10da)) (q (w 0x123407881490632 0x21c0d4814b10ea 0xeb40088c3e806f 0x2d2c14b829307ba) (w 0x1e743ba8423084a 0x8542f888090f66 0xafc3d1448f84d6 0x10945a5829307ba)))) (q (q (q (w 0x1ecc3ce87750846 0x1c4613585f11012 0x2f428d8b4305d1 0x217c046821f160a) (w 0x123c4368711043a 0x123401b86bd1126 0xc646fd83490d92 0x21d40a4813510f2)) (q (w 0x10740a388650296 0x6a4043888106a2 0x350401e403781e2 0x1dd447d88270a7e) (w 0x2054406880b0f3a 0x1af4449826b0c4a 0x15242d885ab091a 0xd440a6841d006e))) (q (q (w 0x3c443c8319010e 0x47c5d840378352 0x10764368d8d07aa 0x1c84247c26b1601) (w 0x18bc1494711810e 0x1af4449826b0e3f 0x202455d8921057e 0x1d3c1ee83e10ee2)) (q (w 0x2e8463189e70e96 0x2aea15fc3190436 0x1cac4c7806f043a 0xa5c149803d0022) (w 0x1dc441689010a7e 0x1e543cc879b11f6 0x224c135836716b6 0x16ac15f848d0d7a))))) (q (q (q (q (w 0xc6404387110b62 0xdc0d480f110f2 0x8340bf406f86a2 0x239c5a38874891b) (w 0x1fcc3ce874f091a 0xd4401b80f10a9a 0x2244375859710da 0xd9a388c08700de)) (q (w 0x12343a288b3091e 0xdc43c80f111ce 0x1bac2cb886d06a2 0x123e043806f1122) (w 0x1cae43288b71b8d 0x1cdc637475387c6 0xeb4134826b04ca 0x106c545854f0742))) (q (q (w 0x1f843d9879d115e 0xd5a3bcc3e30fce 0x18143048193031a 0x111428b84a70952) (w 0x160c2c9853f0976 0x106c22f839d0daa 0x22cc38c87a90a9e 0x23943bc83650f36)) (q (w 0xf8c2e08bb90ea6 0x1c442d4848f10ea 0x2244375859710da 0xc6401b835100de) (w 0x21c6fd80f110f2 0xdd201bc8810352 0x316c432406f8d92 0x1bc43e8881028e)))) (q (q (q (w 0x187468d418d9bf6 0x224c10d8ba113ba 0x220462d86bd10ca 0x3c46d2806f10fa) (w 0xdc0c68dfb010e 0xd9c30e8b008327 0x12344ee87451166 0x1bc43e88e7041a)) (q (w 0xdc0c680f11b4a 0x2244375859710da 0x64e6fd80870326 0x21d41f18c5b0e55) (w 0x1bc43e818d0326 0x37ec0788881006e 0x1be3608086806f 0x11840c6cce70cf1))) (q (q (w 0x351416183dd07c2 0x108c44e854b0e52 0x1ecc457882d084a 0x17d440487fd1006) (w 0x64e28583190c66 0x29c06885dd05d1 0x1fc00488d3035e 0xf5408f819900e6)) (q (w 0x85410e886d10be 0x26d442540d183ee 0x15242d885ab1136 0x142c2b780d10326) (w 0x1b5c29e85470bd6 0x52409a80f10912 0x21940a58875029a 0x31344484193828e))))))) (q (q (q (q (q (q (w 0x51c43a88650326 0x4d4037887d0296 0x6a434780871bf6 0x16ac15f406f806e) (w 0xafe2858b710b62 0x1e021bac50b0d21 0xf416183dd07c2 0x20b421284230a7e)) (q (w 0x1ffc40187b311f6 0xf62fb89c11012 0xf410a841d01a1 0x16d42d885ab10ea) (w 0x15bc15f886506ea 0x14f42a385eb0a16 0x18cc24480871bf6 0x6a40788319006e))) (q (q (w 0xf61a8887900de 0x21e401b88c91601 0x1842037c08706a2 0x48c12f83590da6) (w 0x313435e8d8d0c92 0x9ac50c40d18912 0x21d435e889308c6 0x2244037886501a2)) (q (w 0x3c443c8351007a 0x6a434780871bf6 0x18b4580403d806e 0x6a401b803d1b4a) (w 0xdec3ee4037810e 0x375c2e98b58807b 0x1be44886eb1102 0x91c1a9818f06b1)))) (q (q (q (w 0x2a2c3cc87710526 0x1af4449826b0c5e 0xc5c43a8a57112a 0x90443f823f10be) (w 0x21e37586c110fa 0xb020c7c26b12b1 0x1da440489c10eea 0xd9c3c982928353)) (q (w 0x19c10b89cc857f 0xafe12382be8583 0x1e8a161cd150845 0x107c183830f071a) (w 0x27aa1a8c21b19c2 0x1c4c57582910c3a 0xdd610d8177028a 0xe36078821b1be9))) (q (q (w 0xdd43898aeb0531 0x224c1c68177028a 0x1dcc07c81070d8a 0xd441f2887d07be) (w 0x40c0ba87b110a2 0x3c408486c90b66 0xf541ac8247006e 0x21946bf810910f6)) (q (w 0x40e43c803701ea 0xfa41f78aeb0841 0x234401d814f0e26 0x1ff44f58b5d0f66) (w 0x2ea410a839d1012 0x21b41aa810d01fa 0x3d41ae8377125a 0x5cc07885b3006e))))) (q (q (q (q (w 0x260c18287e88077 0x69423786af04c6 0x12ec3da84db0d06 0x186431a844d102e) (w 0x190c24486590d1e 0x25bc370414f962a 0x224c135895b0c36 0x23540a68135029e)) (q (w 0x21d410f85b307ca 0x3c420b887d11ae 0x98c4b8414f8b16 0x16cc22684bb034a) (w 0x162c32180f107ca 0x9ac48c829482eb 0x3c0a781751126 0xdc0e1810f0032))) (q (q (w 0x23540a6834902e6 0xec43e85b307ca 0x2bac161401981e2 0x20244ca87b30742) (w 0x4345d482150e26 0x167c22e414f8b66 0x261c44986370c1e 0x14f432c80191102)) (q (w 0x53c087800b10da 0x5341a4817301ca 0x21f41f288d5006e 0x66078803b0b66) (w 0x25540f580531b65 0x2941a282f305e2 0x2f428d80d901be 0x87c046859f0976)))) (q (q (q (w 0x12744ce8d2082eb 0x5d4440850b0c66 0xc646e6858b10be 0x6c0078019112a) (w 0x53c436810f0016 0x4d4072814d10ea 0x21f41f288d511ae 0x5cc6fd83490076)) (q (w 0x16cc07884170206 0x151c43c88911132 0x1542554019806e 0xe241aa403b8306) (w 0x3d46bf83d50d82 0x37ec0788417006e 0x17746b540e58032 0x27fc6e441039856))) (q (q (w 0xb0a087c21d0a22 0x20241d687b31a9e 0x1c4c65f85f1163e 0x1b9a0a7c2150e1a) (w 0xbcc58a81758af6 0x18c435686ab1102 0x5d20d2c67f0c56 0x197c35685a105e6)) (q (w 0x19fc60586590c86 0x5d63748a5712f6 0x1db469a8d490d61 0x17745b184cf0992) (w 0x21d420986e70b52 0x5d444084631432 0x1af4449826b034a 0x295c43e897b0cfe)))))) (q (q (q (q (q (w 0x14f437486c10cb2 0x1af400c417581e2 0x32545d28808834b 0x1db21a2cb5d0be2) (w 0x32542a48d211806 0xafc1ac435184d6 0xd2407a834506a2 0x18bc13583190386)) (q (w 0xafe44a88791126 0x2c1405280bd1351 0x115c12f8398868b 0x104c05d81f31b1a) (w 0x217c04683451856 0xf5461a82bf043a 0x21f46ca8875043e 0xdc07a8dfb0d82))) (q (q (w 0x64c4ec42bf81e2 0x22020c9c26b08c6 0x6944498193057e 0x225407286c110fa) (w 0x646fd887902ea 0x2aec28381a881cb 0x43418c814f0e26 0x18bc6ef821501fa)) (q (w 0x21b435e889304d6 0x2254360887d01ca 0x37ec1a4887902ea 0x224400c803701e2) (w 0x52c6218c9e8033 0x226c42540e58b86 0x9ac2318d92829f 0x64e135899a82eb)))) (q (q (q (w 0x9a413585c11945 0x22bc545854d0a9e 0xe7420d87a91166 0x6a66d48414834b) (w 0x164c6eb8d691481 0x190401b42bf8452 0x62c65e43458032 0x8a42eb8caf0daa)) (q (w 0x25ec2fc8a748317 0xddc50787cd06aa 0x4f44a743518452 0x22641a8887d04d6) (w 0x224c31884630316 0x37ec32c8571057e 0x21e401b80f50a7a 0x17ac47380f10912))) (q (q (w 0x4f61a281730032 0x258a068c0d10031 0x25ec4498a750b52 0xddc0ae83550d8a) (w 0x16f42a4814e8317 0x25946b283650dbe 0x1eb445988af11a2 0x21f41f282c30f52)) (q (w 0x21b407e814f8316 0x34444c84e10b2e 0x225418c86331bf6 0x8a447380f1027a) (w 0x642f5803701ea 0x3461a2817310f2 0x19f435882f30dcd 0x375c4bd85d30a3a))))) (q (q (q (q (w 0x34fa09ec6590daa 0x62e32c88810c86 0xc146eb851d0d61 0xddc1aa839d0836) (w 0x9ac07242bf8cb2 0x188433482bf10fa 0x1fcc3f787b31022 0x224c3188463113a)) (q (w 0xfa40c584890ae2 0x7f409e88990b86 0x3d429e859710da 0xd1443c8019006e) (w 0x3c46fd80d110ea 0x1bc0d2808681cb 0xf8c0a585eb11ca 0x64c580406f90ea))) (q (q (w 0x43407e81fd00de 0x21f4436814b07c6 0x6401b86c10b2e 0x37ec0688875068a) (w 0x21e407288950632 0x29bc679406f81e2 0xd54436839d03fa 0x235c43e8377125a)) (q (w 0x225418c806f1132 0xdc07a80f101ca 0x34443a834510f2 0x20b43cc406f9bf6) (w 0x3462cb8018810f 0x13e431480c30505 0x12ec28b868308ea 0x347460a8009018a)))) (q (q (q (w 0x38142268d8d1ad2 0x3163f682290c72 0x314072c8c51125 0xf9416187a911a2) (w 0xc6407a87ed10fa 0x53a062c87910fe 0x314440863309c2 0x1bac44c80f50452)) (q (w 0x21e437c887f0632 0x6403786f5112a 0x21b407e83451bf6 0x21f2062c03701a2) (w 0x235c0fe890f135a 0x31443a85c307d2 0x1bac44c80d110da 0x21e437c887f0632))) (q (q (w 0x6403786f5112a 0xc5418687808033 0x35fc1ea88c680df 0xa3401b80f511ee) (w 0x3d46fd87d70032 0x152a00cc019006e 0x25fc4c040378c36 0x34609d88ca818b)) (q (w 0x5fa078c9bd0be9 0x1b44d140fd9142 0x4f605d8836821b 0x108a0a7c71712fd) (w 0x62e687841f1472 0x17540c9c0bd03e5 0x7cc27380de834b 0x166425d4283817a)))))))))) (q (q (q (w 0xad2161c587057f 0x29e43a5430d85e6 0xd4618a8d0e868b 0xdd61d083ad0efd) (w 0xd4620f83510849 0x1dfa1c6c5bd0af1 0xe7a1f7c3a50766 0x62e0c583510556)) (q (w 0x24ea1a8c58f1109 0xae4212439f828e 0xe7a1d3c3a70696 0x641a8439f8b66) (w 0x106e2ce886c8827 0x51c0bf841d841e 0x104c4488019110a 0x11341cf8744889b))) (q (q (w 0x374c6ee84131122 0x115e4578c40889b 0x12ea226c44d10c9 0x1194203446f88b2) (w 0x1cd4404448f80b6 0x51455b449d819e 0x123e0a2848e89c3 0x40400c841b1109)) (q (w 0x153e1248c3e8a97 0x21ec226c54b0899 0x15c62d989ec8a97 0x1ff22bcc6331a01) (w 0x5a188ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(12,16979255381),(15,515044718053547161499015979150),(19,7674566192526900969608),(23,1044951675205615765),(24,9298239987572444135557),(27,12618072903707244871767),(28,103374078517964623246032903),(29,5679649156072255238051612384763926),(30,9335137974922383720601),(31,129659876868988179732037639),(36,8191223664071712956569),(38,7969822193993922060423),(43,10330320810210796642311),(55,1842034374364053553),(56,21762140573662811898560516),(67,3023159),(78,5760397464218787458530354980356113),(87,5801001902343641559859117187842065),(88,10957874945921974403120),(95,837764099362381959),(96,67103020661321796974485639),(98,129672347205793216497139744),(104,3468379716618840866835),(114,1720501510016475198),(117,15975119075657098903571),(120,279807698175895012607363776544),(126,1589788262325731348),(129,633902377916684146285315612829),(134,13023730101353877544980),(135,508960088569397265),(136,10330559509787811454981),(142,55616491367525793297211525),(155,119996218156261733401092121),(158,9334921799939635945615),(167,34155733477832071730741252),(169,25993897505195122300600324),(170,716156463525970052),(178,100615985488004),(179,118208171532420),(186,31435871731112846156963865),(188,1139543211977023664),(197,122113314269304000203890720),(198,38085258954455229361668140),(199,314467903397302783790098489373),(201,67103020796430335752716433),(210,68009715161141307633746065),(212,5152281742740121750094793346826382),(224,42373645600374282755757428710665502862),(227,2089014),(231,25692182568136027200978956),(239,65289410679069454651039877),(243,28412044404924499362005014),(244,279807093712985176152765308945),(259,711654512695975969),(282,68008866462291280396451976),(283,77378373754336014173970577),(301,828761848849604741),(321,512564606734553706001419346056),(342,38083524784862568407949342),(351,139102852391118),(352,19647332181198187853430801),(353,16980287694),(358,101167217877140),(360,8892402627796626940069),(362,1135039063399170237),(368,13503521126143398363185),(369,4685981958111478079561),(370,170427993677839),(371,906265805156997957200971833399),(372,67101249760377172994998414),(375,128452426897000134244352014),(381,761165517469425716),(383,9445602261634590695569),(390,105015844151468),(393,11806208974138261053457),(408,9445602263832808644761),(412,132504104681649),(418,10367538587771379171336),(424,16980385876),(432,19647332212727234408218646),(442,1819489987679600669),(454,1891581668591591450),(457,1878035133500973082),(460,59243416400319521383055493),(463,15237582615368918556697),(467,96725429056282854917668884),(485,106115557081245),(487,77380587377136756573053073),(503,1819487788119474205),(507,9445602263833278414911),(508,8264713364303875072073),(510,140200686117036),(515,28412966809682178847457288),(517,105015642783903),(518,140200551743647),(521,16980385879),(522,5152281742740121736583994464714894),(525,16980287516),(526,1139527810222923801),(550,9335092916379678318617),(554,65289853509024612403519621),(555,1860056471602651158),(564,31133160660864922755940356),(567,119861063303365),(576,963883583378350223),(579,574473699433001609407595872390),(582,10330469431197724491796),(583,3468379739159299039239),(590,106690655276233193636855816),(601,224306412503116),(611,15827792847988184350732),(613,71637415024765417651994760),(620,138554573168781),(622,1612345848116158543),(623,7674638256168252850309),(624,10330568516987066195975),(625,14130714927699797540944),(639,38387564205347329960124424),(649,33853243727977340482420752),(650,33853465129440271045066768),(657,123709689569481),(660,132506252427473),(677,9335092931777203462169),(679,51509349549918677013035279974718914564),(681,28412966809682178847457300),(696,1855552871975280672),(700,99136086532888357612363801),(720,1589840493960421398),(721,138553499222172),(723,12986944728737324990481),(727,1585320401255530527),(732,12986944721041146249247),(738,1947346557761733558664032065798188),(740,140202833862860),(748,1148540514956067020),(749,122609976574111),(750,140202699489439),(755,1008928926440472734),(785,13208337187765825708079),(798,7933059319581075726472),(800,1139534410984103957),(810,4132561614353581309996),(816,1153060609002537133),(822,111225344837137533896097839),(832,86869942198359),(833,591805161882311353947127013526),(836,131957436235919),(837,1144046262788145329),(841,4685909891718998056985),(881,38387564205356127059689510),(899,3210048738393241862152),(900,213856219611140),(901,216055242866692),(902,218254266122244),(903,9445602263833815408807),(905,222652312633348),(906,3318039),(907,224851335888900),(908,3514711),(909,229253879201812),(910,4685936913317500559391),(911,89464680079540369936924708),(912,423386197419933718),(913,11843318661460032880688),(914,227052842434582),(915,213858904293420),(916,111225344864159682557190192),(918,3350797),(920,15089787958356128948230),(921,3481873),(922,3547409),(923,216057927548972),(924,959367336615452819),(925,732948758678933967724783665156),(926,13208337187766832390185),(927,6789217066326187810969),(928,6287759921559154397826974975311876),(929,3514653),(932,3449113),(934,3514649),(935,3547417),(938,3350811),(940,3416349),(942,1148522920018280607),(943,3547421),(944,1013428127148531847),(945,3547423),(947,3252517),(951,13023869716791220813832),(952,3481897),(954,3547433),(955,216060075294796),(957,217707194990636),(958,222657145061452),(959,222105241501740),(960,224854020571180),(961,15385070990219155111948),(965,3416373),(966,3449141),(968,3547445),(969,2548009),(971,3449143),(974,3547447),(978,7969961827575153287318),(979,72845455265533977341075592),(985,3547457),(988,3252549),(989,1085491218744549509),(994,314470925933311835586848497672),(995,3481929),(996,2941257),(998,100615582834820),(1000,217709342736460),(1001,3800421132488084480022),(1002,210560637919254),(1003,101167217844372),(1004,824258248953725061),(1005,77380587377133459648798865),(1006,9335137974922451017888),(1007,869298094457921684),(1009,2793793),(1010,77380661164109754017243289),(1013,77380144848956864553672879),(1016,3579060201952221798408),(1018,11843278096073809510436),(1019,12987016787980630630425),(1020,1540287703248609302),(1021,118211795820692),(1026,3579028674007997480992),(1027,7047444454062500708488),(1029,3383655),(1031,3449191),(1032,3481959),(1037,4575283472122610548780),(1040,103366442524805),(1044,3121521),(1046,3481969),(1047,2292169806059954773563903186214917),(1050,257515709381282286892631638024),(1051,139101174472878),(1052,3579051193653321211912),(1053,31435650338658765123092488),(1055,3121473),(1056,106115355779217),(1059,101167217746053),(1060,1787959290313760772),(1063,8485894127210310590505),(1066,900803498021822473),(1067,725163654659670032),(1068,103366375415977),(1069,11437445244293988294681),(1072,5829873772402676318229),(1073,959367887847760019),(1075,86867928424477),(1076,9335097437577800917128),(1077,954848886466486293),(1080,1144031963700273247),(1083,959372835650085017),(1095,1540300897387995167),(1102,1540287703718486089),(1103,1040433780048076967),(1104,2892057),(1105,154487894032416),(1106,1720444882952577055),(1107,3514697),(1108,12618009843414641926169),(1109,869298094323474580),(1111,3383639),(1112,31133308234815862091358230),(1113,3383607),(1114,18740379517029239962648584),(1115,154485544902678),(1116,2287643980713353723924),(1117,38386973823950984403214361),(1118,4685909874125201203225),(1119,3416445),(1120,1396185707164590121),(1121,10330568524683647590420),(1122,1720444884228038718),(1125,3468379716618840883220),(1126,38387195238940657437827097),(1127,1720444883154198590),(1128,3383679),(1131,69824827285535),(1132,1013428127551529110),(1133,968391031363379333),(1134,8301850077621256396872),(1135,106115691282591),(1136,65289115531152180200521864),(1137,119302649348120),(1138,119307280056392),(1140,88517129011230),(1141,10330505461644010881029),(1142,106115288473640),(1143,101715093749800),(1144,29319919505397767626555414),(1145,3137889),(1146,38387564200849228897583136),(1148,141295700901952),(1149,3416405),(1150,139104396050628),(1151,436900846740488224),(1152,3514721),(1153,2892097),(1154,29319919473864323226796064),(1156,101715093651496),(1157,8191327264457543041159),(1160,176475777458214),(1161,57429843203460139597349006),(1162,106115355779241),(1163,7822288786995836600404),(1164,163281637924902),(1165,1445725306958438462),(1166,84122639433780),(1167,15200626076827186176032),(1168,3320765255823988736044),(1169,959370087072440467),(1170,49185168203596018723410627093334376484),(1171,968384434159108228),(1172,29319919473864323361013792),(1173,549700692145356836058130727057),(1174,1139511323186667673),(1175,1139527816062607517),(1176,6789226074075533926550),(1177,1013428127148482695),(1178,8302007728899599098006),(1179,9335137999664684212432),(1180,77380661308242536426627225),(1181,227055460081686),(1182,194070111248406),(1183,4685909891720205828118),(1184,77380587377133459179020441),(1185,4685765761687045324832),(1186,689131017068421252),(1187,118761551634580),(1188,64987179116064012466552977),(1189,118761551200389),(1190,127557376254148),(1191,1396185707835744294),(1192,2629929),(1193,9371954918370892693659),(1194,5152286701149998147341654684778638),(1195,127557644656804),(1198,15839592485),(1199,3449175),(1200,4685968444013859758102),(1201,4685981958111276752969),(1202,3449161),(1203,2892105),(1204,31435650338658765257310216),(1205,257520848090832965900962103304),(1206,623994625845537117522585813128),(1210,3320792278522472734724),(1211,1135039063063625924),(1212,623994324093810174514053849224),(1213,139100905971886),(1214,3449129),(1215,1837530776884428881),(1217,1540300898059345990),(1218,12581147876616525348872),(1219,314467903397401870129397424169),(1221,101167217877149),(1222,194072325898302),(1223,3320765255824928448516),(1224,846777897163399315),(1225,1589806406750928928),(1226,3579091724402914983968),(1227,1585329197751541792),(1228,188572754493472),(1231,257515709381291302889053274120),(1232,38388006751547118584070173),(1234,132506990731428),(1235,193528073035808),(1237,3579091706258489769992),(1239,10330613552982870114321),(1240,99136086609449551411879953),(1241,99136086609449551411879961),(1243,99135754459968184181399577),(1244,106115557138606),(1245,103915996954781),(1247,2576145826757475129042745399255088),(1248,34156139369260888378179616),(1249,1445725303736819750),(1250,1481701871268839432),(1251,71333560125763489279221905),(1252,279803768023161519357078741012),(1253,6973441252752705765408),(1255,154487893917728),(1256,3579028655863706583048),(1257,139103791587492),(1258,11437553313091718209561),(1259,10330320812410021150725),(1260,391851654179504150),(1261,1337586683192983560),(1263,1585320401456832537),(1264,10330424401798990340103),(1265,58337681405931764137058449),(1266,19647332235236435579535368),(1267,19647258394216945212899348),(1268,11437274089914821238809),(1270,226505905651744),(1271,127557644353669),(1272,1445673074249875464),(1273,19647258394216945212899336),(1274,227059285286982),(1275,62870636653085369849487502),(1276,72845455256526777146785932),(1277,716158662482231443),(1278,1585320400316342304),(1279,176478126473248),(1280,279803768798001336046537932822),(1281,62870046267194771252543621),(1282,4868332964281059952614886513688712),(1283,38387490413869084560539692),(1284,8191075032088595030158),(1285,7674552683927042113669),(1286,11806208974137992675345),(1287,100617461899397),(1288,1860096053349900313),(1289,13614165527149926465544),(1290,11806479192864883712025),(1291,1720444882482896927),(1293,9445818464106941358256),(1294,1337586683192967176),(1295,279796513545776008663348224020),(1296,89464347903039054343880729),(1297,89464679944432381115809817),(1298,77378373754333815486283921),(1299,110510112833552),(1300,77380661164111953577377937),(1301,1153060604975915181),(1302,99136086640974748803276808),(1304,1720444884228038750),(1305,314470926191642825358326612016),(1306,1724939137402593318),(1307,77378373754333815083688096),(1309,905329640121639048),(1310,9408924951217289207968),(1311,77380144655277889709932703),(1313,77379554463065167451390111),(1314,77380144799408473029337248),(1315,1049457474728665236),(1317,9334881263145278742681),(1318,111225344864159681416372293),(1319,1265564827913945120),(1320,13023910283277224443984),(1321,106115691372716),(1322,855787295844065437),(1323,140754468872380),(1324,972894630655205529),(1325,5213094309532466471032427897823368),(1326,1067447680156934276),(1327,633898146602546539784750620832),(1328,99135754491495030840434705),(1329,1085473625753428145),(1330,8892344059559316725920),(1331,108202919607636519171989542),(1333,62871559003799304453374097),(1335,2576145825245690521095919175467039),(1336,111225861386506744800010288),(1341,71939277553794800009076881),(1342,77379554359465331444252831),(1343,954848893111279751),(1344,77378373727311667563593878),(1345,972894627433619589),(1346,77380144655275690485457056),(1347,1139516820946329748),(1348,968391031027835033),(1350,1139537712271237289),(1351,11806425149670160670752),(1352,3023129),(1353,968361341395042451),(1354,968373436358566035),(1356,110510717673609),(1357,106115355779088),(1358,572010485298741280),(1359,572010485097414688),(1360,1396149973036507155),(1361,1761334),(1362,1585336894333083680),(1363,869298094457921700),(1364,14093884489946423025695),(1365,65289669037080275546341511),(1366,1153060607123636412),(1367,1823973793681547270),(1368,1396146123806261255),(1369,62871559003799854209179781),(1370,9408924951217557463185),(1372,53199119357155448965939336),(1373,1585329197751574560),(1374,869283249304879120),(1375,1396185707164459033),(1376,8191327264457543114887),(1377,176480139853886),(1378,1761406),(1379,210015244132399),(1380,1148557009039663292),(1381,1139516820879220884),(1382,1153060608667033781),(1384,1139516820744863892),(1385,99135754491495030974652441),(1386,14094897809208430420000),(1387,11806488233050628382752),(1388,25389360799404313821626372),(1389,10330505466592283009044),(1390,10920940888539839766533),(1391,257506036793989630105254789128),(1392,257506036793989633953746812936),(1393,29319919473846178935898120),(1394,4888600521324470866560491344502919),(1395,72845418376549429549342860),(1396,15053047628335000698926),(1397,1819489987478298665),(1398,1265568125979009046),(1400,31435650401713008532815880),(1401,11843278096073809510408),(1402,257511175503540295367743766536),(1403,85770296107069),(1405,972894630990749843),(1406,1724914395572043808),(1407,10921224649951181832200),(1408,2089062),(1409,1589840494832894014),(1410,16980230301),(1411,7969961825925885845636),(1412,38386973832963681350451225),(1414,9445881514501053358239),(1415,959372835784401053),(1416,89464348038150891455676424),(1417,77380144655278989489987729),(1418,132505782591689),(1419,2398355975300804935697),(1420,1824027674583752780),(1421,1783495277937418316),(1422,10957658747848140128288),(1423,3579091724402780667936),(1424,11474018942780788867080),(1425,257506036793998641153001570312),(1426,8855446076609772716231),(1427,981902929958609095),(1428,176475777458198),(1429,117110136283270),(1430,279807698323500492044639010848),(1431,279807093712985205292776423456),(1433,972894630655205523),(1434,2576123542324171682469133957726216),(1435,19647073926779507122102294),(1436,38387564200831634563792928),(1437,572017632325910560),(1438,4685981958111478136864),(1439,959367887847800989),(1440,4685968444011913281567),(1442,10330505461644010897415),(1444,3468280650071825137689),(1446,1585329197751713865),(1447,12986944728737324933137),(1448,1585320401457127453),(1449,12986944728737593425937),(1450,828762947890700311),(1451,1139511872942481561),(1452,77379554490087314904653984),(1454,436900846740176918),(1455,140754468438189),(1456,65288783476248604302254213),(1457,1860043277261791305),(1458,111225344855152483302244369),(1459,4169450606599229415441),(1460,65288783381672462371586183),(1461,7969822189595405721735),(1462,14093884491596093440062),(1463,34156213156237183216386080),(1465,9408852893623049855136),(1466,117111478493332),(1467,7969822190145161560199),(1468,180758892994059742028555821076),(1469,132506990731460),(1470,62870636653085369849487496),(1471,846777897163530388),(1472,132506721886381),(1473,117110337872005),(1474,12618036868861838041110),(1475,6004063715513162776193889242218504),(1476,124825649627337669183201321),(1477,314470925933311835585707712529),(1478,227054990180374),(1479,1265559328208117785),(1480,1035925232349929606),(1481,15200585535083281694728),(1483,436899197472735254),(1484,1540278906014588953),(1485,3579051193653321211926),(1486,1585320400517308441),(1487,10330415389651731947542),(1488,10330613566177009647636),(1489,11806208971389683367967),(1491,1531270607113789465),(1493,9445881516150320775343),(1494,77380661294709194334920854),(1495,9335097444174803566724),(1497,9445881516150522241214),(1498,65289115531152180200521876),(1499,65289115463598185789964436),(1501,9445881516149314142367),(1502,140204712665261),(1503,139104396050596),(1504,77379554490087314904318097),(1505,1445702214193750041),(1507,38386973864488878741905433),(1509,118761551667348),(1510,2398355985748178763798),(1511,1585320401457127455),(1512,1585320401456848921),(1513,11806208975237504303121),(1514,14093884491596093202487),(1515,8191327264457945718919),(1516,8191327264457945768071),(1517,11806353092075787255839),(1518,10330505461644010897425),(1519,3800421130838347161622),(1520,14093884482798926438455),(1521,14093884491596093464663),(1522,117111478624420),(1523,12987016787982039588881),(1524,58337607600936672474423449),(1525,70126220906298579530875015),(1526,117111478493331),(1527,77380144848956864553558185),(1528,968373436022988947),(1529,1153061706366836926),(1530,1085485721992159433),(1531,1396185707835744278),(1533,111225344864159680946511889),(1534,2695489),(1536,15680241429891399680048),(1538,1720444884026400823),(1539,38387453493361538668937248),(1540,72845344589573134576918664),(1542,9445818463007429746864),(1543,11806353092076257116189),(1544,67405584369311056089612424),(1545,534855084371945943980223701127),(1547,1585320400987086873),(1548,99517144965267),(1549,65289410679057909309161607),(1551,972894630990520453),(1552,905303798645293096),(1553,98967322140813),(1554,855787295844065427),(1555,100617462030484),(1556,1720444884026613847),(1557,9408654724793481027741),(1558,77077913146324987896111249),(1559,99516071190662),(1560,38386715538020300621275180),(1561,711647912471830561),(1563,10330568523584068886553),(1564,6789194545579406041221),(1565,12986944728737324982289),(1566,4543789653634645879776375574003857),(1570,31133418915280303409061913),(1571,34155991763769906499420168),(1572,572010483352567839),(1573,959367338091946117),(1575,4685968447312595968073),(1576,10330613552982870097937),(1577,1337638912679927846),(1578,9335065917328211648672),(1580,106115490029737),(1582,633893309312749006788620525727),(1583,12987016787982039621649),(1584,4685981958661636341798),(1586,1585320400047841297),(1587,106115422920873),(1588,10330307299411780313096),(1589,163281168023574),(1590,4543789653634645920312620712378516),(1592,140204713058492),(1594,4685909891719199383577),(1596,65289115463598735545761925),(1597,10921089541962360733732),(1598,1153060609002578077),(1599,77380144799411771630887057),(1600,1540278906014343187),(1601,12618036865012607426579),(1602,13208364209916567281737),(1603,84628017435285879810891796),(1604,1540282755445891091),(1605,194069641347094),(1606,1396163716931960851),(1607,1747425245675167748),(1608,65289927187903518518485139),(1609,68009936535594184767340680),(1611,1139511872942481555),(1612,111225344837124888237309997),(1613,999917878961823879),(1614,999917878961578119),(1616,68010268423848631332905102),(1619,119311306506264),(1620,1144037465621381278),(1621,58337533764408135539343493),(1622,139104395632809),(1624,3320765255821304053764),(1625,122113313990051685577596960),(1626,67103352950438944727810182),(1627,170437120548886),(1628,65289410719601851297374341),(1629,3468379716619243560980),(1631,1783478785128718412),(1632,534854177566896264415896928409),(1633,314470925933248780793347907609),(1634,959370087072440473),(1635,11474343214599618478088),(1636,31434358953969869062979592),(1637,1396172513494884393),(1639,34155954870289456265691158),(1640,37783101318059662709833774),(1641,99135754595085519656919108),(1642,1540282755446136851),(1643,188029843783767),(1644,1945624865596563550),(1645,1842007985816510510),(1646,1445712111543705673),(1647,37782252628212986168188974),(1649,28412966809700321191993352),(1650,89464347903039054343864345),(1652,1585336894333050960),(1654,12987079847173117632585),(1655,65289853441461269392728214),(1656,1002816058657857559997156835332),(1657,1499238),(1658,65288783381669163635449991),(1659,34155733401243940500439048),(1660,1035941177416278159),(1661,10330424396850718212115),(1662,1720444883556900943),(1663,1720444884026400827),(1664,99135754491495030840434713),(1665,11806425149670295044137),(1666,1842020078028251140),(1667,14610393325660497461292),(1668,1860056472676524126),(1669,14647106647829904506884),(1670,1441256888481579040),(1671,1819524072808636460),(1672,1860056471401144375),(1673,11806353092076256960529),(1676,89464347790445215033270289),(1677,154485075001366),(1679,5192923324203904674262835413647519),(1681,1000345016090395721732169203716),(1682,9335065917328211706009),(1683,89464532510089730620424200),(1686,1720444882952609847),(1687,59847953106111429574983815),(1688,1783487578738401321),(1689,1139543210366369956),(1691,7121289988698641997972),(1692,132506990485700),(1693,139104395796676),(1694,11363433064927097757716),(1699,1585320400517308433),(1701,7010591510957722427527),(1702,89464348038147043567673380),(1703,1819489987813892140),(1704,1148524020670898357),(1705,7969822190145161560087),(1706,106115020234921),(1708,9445881516150320652447),(1710,1499262),(1711,10330505479785952739345),(1712,127006747730084),(1715,633902377990552182424838856854),(1716,123710025072799),(1719,53199193144132843315757192),(1721,1860087257726902345),(1722,55616823422433217687486599),(1723,68009493773203469805756551),(1724,1842018978516606982),(1726,68010047175525681025196180),(1727,85772108210197),(1728,623994323909180582197724250245),(1731,15101182109),(1733,101717107875892),(1734,87421443301508),(1735,123709689569425),(1736,1540284404713381910),(1737,31435871731111196889497625),(1738,436896996973273119),(1740,711622073277407261),(1741,77380144848943670346776751),(1742,10330505457795518857223),(1743,761192459464155268),(1744,91819019935876),(1747,1540357522236973078),(1750,1071984267951915110),(1751,11806425149670294937632),(1754,31133049917338538226163732),(1756,127556839047301),(1757,1035927981732978822),(1758,1589827299619561545),(1759,1585329197751148561),(1760,1085491219885859020),(1762,100066162368599),(1763,10330568530181138620436),(1765,62871780364728738858016904),(1769,1892406),(1771,16980385998),(1772,139103322095820),(1773,100611824279639),(1774,1892478),(1778,99135754568056224505733137),(1779,140204712665279),(1780,128452537793668148296753200),(1786,572010484828733462),(1794,127556839186565),(1796,1531270603892400133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612788,get4 s2612788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60a2e0c1411b21 0x9406c45d3949e 0x16f42a640258056 0x1a843288d068baf) (w 0x1f4469885050d46 0x152e2a588648c3b 0x18d6319801b105d 0x194628583191209)) (q (w 0x367a32fc0b501b1 0x534558467d810a 0x1bae1c28d748d23 0x20da388c78115d1) (w 0x1cae220844305ee 0x1c923a9c5e30585 0x346c0bf477984d6 0xd9c1d982ac8f2b))) (q (q (w 0x5e00b824c855b 0x51c10781011195 0x1e7e113803c849b 0xa0c0f5895303e5) (w 0x51c4d747a38176 0x217c03488808f6b 0x39e0738b488f9f 0x126a1a2c3450309)) (q (w 0xce46cd47e1938a 0x22aa3f3c3bf106e 0x178c6ac47e9824e 0x20362048bba8fdb) (w 0x316240bc20b17b9 0x9ac6c9482f8792 0x226e07681309097 0x22ae1f18b8f1b8d)))) (q (q (q (w 0x98c3a28a110c51 0x22b60a388b50306 0x5d2463c5c319c5 0xcb441b41758c62) (w 0x2eec3f6875c9193 0x232e11e803c8ebb 0x234e157832f003d 0x108a46ac3751965)) (q (w 0x23541f088e7860e 0x23de05e801e91ab 0x7a473c3e711cd 0xad2169c0dd05a6) (w 0x83c4614905865e 0x8f41bd84409187 0x107c18a8d4e920f 0x1cc0cb490d884a))) (q (q (w 0x254e0308d04921f 0x234a4acc06113ad 0xc3c21248d38176 0x16cc5b1495b875a) (w 0x1b6c175867692df 0x192c123861485d7 0x29843518299088a 0x1eda33bc31b00d6)) (q (w 0x114c69d49718e12 0x117c2a4803a92e7 0x1e8e19787a28a93 0x1b824c0c027128d) (w 0xbf441b43f587ea 0x8f406f84430882 0x26261c2833d0116 0x24341ba83e11b5d))))) (q (q (q (q (w 0x2fba4cec77d1337 0x191c25849a38dee 0x26a6229856b0122 0x2c324d6c3751219) (w 0x4c22749b58dda 0x32fa4dec49b092a 0x26724e2c9bd0f72 0x51c5cf49cd9576)) (q (w 0x277628d8dca93af 0x27ae32384530955 0x27aa434c64710d1 0x34243fe4a1199ae) (w 0x28be37b8a569433 0x139415f4a398792 0x2444d48587095a 0x183a520c4530ad6))) (q (q (w 0x161c274846f88de 0xcfc37b89a30d5a 0x118c4db44e98cb2 0x26de3358c849347) (w 0x129a524caaf06e9 0x26b2530c4b1008e 0x26b6106848d155e 0x3462534c1f90305)) (q (w 0x23ac3894a6d8636 0x116c30a48eb955e 0x1bdc43f4a7384be 0x1e16393878494eb) (w 0x1f0424c4a778642 0x164235840694f3 0xf946e94a8b828a 0x4f45894a979132)))) (q (q (q (w 0x1ca209ec40103e6 0x8742fa47298c66 0x28fc5318a7c9563 0xbdc51b4a63950a) (w 0x28de363888a85ef 0x13bc3584a7d8826 0x2ade00c888a950b 0xe7441b82db0139)) (q (w 0x15842e68b58959f 0x2bbe27284ba95d3 0x221257cc06b1991 0x163c43d8b0b8d76) (w 0x2e423e8052961b 0x240b1804d00e6 0x2f02026c5631bae 0x1341a3447d8b9a))) (q (q (w 0x10f454382f30246 0xf246488a2b14ae 0x9045868d250702 0x2a2026c6f90ac6) (w 0x1cac403852b1872 0x6841e688371312 0x22c22184411282 0xe1412086f9067a)) (q (w 0xfbc075871285e7 0x1a74419875f013a 0x9bc13886d50c96 0x4d436188930cd6) (w 0x3ae0fd88950ab2 0x224c325866b0d39 0xdaa1a3cd610daa 0x22540758347010e)))))) (q (q (q (q (q (w 0x217c43a889910da 0xf6c2ac813510fa 0x29f443d86130c56 0x165c26d82f318aa) (w 0x1afc27d858f1982 0xc1421e855902be 0x12d402683850886 0x90430284e5148a)) (q (w 0x1be42b18dd70b9a 0x2c63c802d01ea 0x58c02688370012 0x1814272855902b2) (w 0x375c2e682410df2 0xbdc14f40eb8ac6 0x21463c802d064a 0x58c0ac800901d6))) (q (q (w 0x173430284e50ab2 0x90402683851bae 0x375a026c6f90ac6 0x1be4120804d15d2) (w 0x2afc3cb875a809b 0x35fc436885f159e 0x2214432887d10ea 0x22642cb858f14fa)) (q (w 0x12a425786070daa 0x17340fb8243193a 0x148c25d84db15d2 0x13459380090ec2) (w 0x164c37c85610b06 0x5be001816e81d7 0xbce2db866f0dc1 0x1d3c0838e090309)))) (q (q (q (w 0xd1e3ff88fb1012 0x5fa370c62d19a5 0x364a007c183001e 0x2f32235c27108d6) (w 0x1ae444b476187ca 0xf361e688de8f2f 0x27ba1dfc3bf1849 0x143c33b483384be)) (q (w 0x1e0440e86569313 0x2076561841e8caf 0x65a561c3a91891 0xeac6244acf812e) (w 0x1ac58e8298961b 0x14344b54b1d862e 0x28062318a009663 0x12325a1c5bd1139))) (q (q (w 0xa7a576c10115da 0x26925a3c37f1aaa 0x196430a4b498cb2 0x9c423386269697) (w 0x2d6e321895696b3 0x1a622d3c2130b4d 0x13942414b7199a2 0x23145aa8b8c8907)) (q (w 0x2c646874b5591a2 0xc7e3c2831e972b 0x2b823c2c3ed0db9 0x290a5cfc21b0632) (w 0x85c2124ba5845e 0x5b44954ba9863a 0x158c0af89349763 0x3e40838712926b))))) (q (q (q (q (w 0x2f063ce8cd89773 0x3025e2c7d50dbd 0x225a5e4c5d50452 0x6600c8bef8d6e) (w 0x18cc44a4bf9910a 0x25364a6897697ff 0x8d2601c1250a89 0x1dc32f4235823e)) (q (w 0x30560848cba9817 0x30763d588bf0d95 0x834365883f151d 0x874506483f8762) (w 0x276e4ed8298941b 0x35a2e9c06d0ba5 0x1c7a612c0e109d6 0x118c4ec471f8632))) (q (q (w 0x16d450049d984d6 0x16c427e88f0986b 0x9c468d818291e3 0x30442ac4c3980b6) (w 0x13a632284e89823 0x30fe27784f30ab1 0x25da588c06d1621 0x12aa620c59d0b36)) (q (w 0x1b2a621c47b00ee 0xc821dbc3b70c9e 0x1c4c3c3814500ae 0x107c16f877f0e6e) (w 0x12fc2274057884a 0xec410884248643 0x313622d83988f0f 0x32d262bc3c905a9)))) (q (q (q (w 0x8145e94c598ba2 0x12d425c85a497a7 0x14ee273853a98b7 0x1562631c0ed0ff5) (w 0x30743c34c6f89ca 0x31ce26484b0983b 0x231263bc98d0be5 0x2f041b34c8591a2)) (q (w 0x32143fe4bc184d6 0x2b9c3464c958bee 0x14344e78d5e993f 0x329600181309947) (w 0x1a36355832d0d19 0x18c44d987c90c4d 0x26bc2888a4e8c4f 0x4344cb47c98432))) (q (q (w 0xa541af86de821b 0x1a3634686b4852b 0x1a8a4d9ca350db9 0x1f42351c6330622) (w 0x20dc52b4137826e 0x3f42fb4a35865a 0x18c02d870c81fb 0x300e22d8c02949f)) (q (w 0x17c06580150309 0x32e3dc89bc802b 0xb4a3dcc6f71469 0x26f6195822b0176) (w 0x28d62dd82030be9 0x1b7a11bc343046d 0x8845d842eb85d6 0x16dc27e85ec9763))))))) (q (q (q (q (q (q (w 0x32ce1f98c06995f 0x2a0a5e8c5bb17a1 0x26345e74a83824a 0x6dc5494bcf8b76) (w 0x32960038ca49527 0x17c25eec21917b9 0xc8424c4cb59636 0xf9468943218936)) (q (w 0x32f61f28c609977 0x31b2660c3e50845 0x11721c2c385044e 0x2382015c02b09a6) (w 0xb1c186445d82be 0x206432942c7872a 0x1adc442430d8e4e 0x134e4f78008872b))) (q (q (w 0x134e269825f0011 0x194e03689f1151d 0x172e0d985cb1941 0xf4e12e83d306b1) (w 0x294c4dc825d154d 0x45c09480089033 0xae0158614822f 0x217642e820510e5)) (q (w 0x21ce43c8bff1101 0x2212470cab71109 0x49400449f197de 0x1e1a553c115024b) (w 0x14942584bff862e 0x11f6121847c98db 0x8bc1e486f91a3d 0x31a60808c689943)))) (q (q (q (w 0x12de25a84b70bc9 0x33264ac84e10e19 0x18420adc15b121d 0x12ea487c6590c86) (w 0x7c2666c5810b1a 0x1bc44064cd38362 0x32ae1588caa901b 0x1baa0d2c22d0349)) (q (w 0x1ba433046eb844e 0xefe1fd83be8cc3 0x31321ffc3ff1031 0x18c44d148198256) (w 0x26de31689b69347 0x1f9a495c2211255 0x1bec53147e78dee 0x23c623088f094c7))) (q (q (w 0xb02588c6311621 0xec460e42c1862e 0x313610c8ca2983b 0x27261cc1431871) (w 0x18cc30e409d83f6 0x187610a89cc83f7 0x1b6a33bc6330ced 0xebc1894037806e)) (q (w 0x328e28e84f88627 0x32ca66bc6ef1271 0x50c6bc4cb38b76 0x33860c2818319b3) (w 0x16c38b8d7919f5 0x2d72670cce100c6 0x31e2671c21b028e 0x18e46dc4c798246))))) (q (q (q (q (w 0xf9457e8c0499cf 0x13245214ceb841a 0x67c0238c589487 0x57c49a85630452) (w 0x3166527877a926b 0x33023e9c3e50fa5 0x32f267dc217063a 0x341e3178cbd84d6)) (q (w 0xda6511879306d1 0x29c2190c9710641 0x245415047938c5e 0x25c61bf825718ce) (w 0x288e0a385b31781 0xc0a538c31715e9 0x18dc14086290096 0x6fe2be81be8097))) (q (q (w 0x78a140c4d701b9 0x6d60698841036a 0x135e30784d512ed 0x132e22884cb0c1d) (w 0x2bd63868cbf0be1 0x306a5e0c22502b5 0x26aa60dc1630aca 0x254c0c249ab80da)) (q (w 0xc743c3495382fe 0x342613589b28f0f 0x24121d1c3a31799 0xfa45e749058676) (w 0x214c3d98cba979f 0x34566648cbe9a27 0x201268bc7b315ad 0x2f82402c2150762)))) (q (q (q (w 0xf946074d139a26 0x13f4230896a9a33 0x34762d588fe9a37 0x17d24fcc0a513f1) (w 0x159c4a34d1f89fa 0x34a62238d009a43 0x34a2695c1410aa1 0xf843934d298a06)) (q (w 0x193e32786a28e4f 0xa2a351c2d714b9 0x50c6ce428b808a 0x1a8415e831e94bb) (w 0x13c467c431f8d32 0x296e52d89b899f3 0x133429b84e70181 0x2d403980df01ae))) (q (q (w 0x37c26680a88183 0x35e157832b100e 0x28f2266c7e70da9 0x21ea29bc87b0702) (w 0x319c43d48079372 0x34c61e4887a98cf 0x2dfa69ac3e51a11 0x26e620288df1372)) (q (w 0xe4a5bfc6371701 0x178c0f8439387da 0x264c3fb4b81881a 0x237c66949938436) (w 0x176269dc841066e 0x1ec5b445d98bbe 0x223400c88868bbf 0xf243dc8442910f)))))) (q (q (q (q (q (w 0x223608c80088793 0x188c177412b8256 0xfc4172867504de 0x324460d800885cb) (w 0x11dc25342ef83be 0xe14375815496d3 0x159411382ee9a7f 0x13d40f54d418702)) (q (w 0xdcc43d4d4383de 0x14402284a886e7 0x352602784a89a8b 0x3556022804306e1) (w 0x1ad2587cb0f10f5 0x1bdc31b86590f72 0x9fc05b83028d6b 0x9fe0108008816f))) (q (q (w 0x29b24ccc9990aa1 0x1792058c31b0162 0xd622fdc4f30bf6 0x192c4d24a6d8236) (w 0x8341d886529aaf 0x1b2c15e84248ca7 0x1d1c3a688bf0f62 0xf741d14d5b875e)) (q (w 0x35860aa819a8747 0x358e0a684650aa1 0x7ca6b2c8d11809 0xd5443d4d6b8456) (w 0x1e960af87a486ab 0x16ec1f981ff1539 0x28a46a88a249adb 0x2dac5b08d609453)))) (q (q (q (w 0xec46814b6b844a 0x15c61cf85709a07 0x37c06c82c90151 0x354645b88168593) (w 0x2ca4d0c20d1341 0x19bc6034d618e5e 0x35d655d8cb09ae3 0x1eac3a38b451359)) (q (w 0x1ecc68649ad841a 0x2c0e58185f0968b 0x28d2686cd650f51 0x16ec1f9898d931a) (w 0x31444508dbe946b 0x35ee3268c309af3 0xde45788d1006d 0x1c9a38fc26b0e3d))) (q (q (w 0x241426f472787ba 0x360e1e3887a920b 0xf1e1e383fb14a9 0x32ca1fdccc510f5) (w 0x57c5da4a558cd6 0x2dd60908b74976b 0x12ca410c82110f5 0x232421e4cb399b2)) (q (w 0x11cc60948c98882 0x1ddc40f82ea9827 0x4b6096887a998b 0x21ea66cc5b11a3d) (w 0x28e443d411f823e 0xe061c0887a9473 0xe9e1068101074d 0x21ea1e8c3d110f5))))) (q (q (q (q (w 0xd4c43d425184a2 0xd5e1ab887a86a7 0x21ea12dc25b10f5 0xf1443d43bb8776) (w 0x49e093887a878b 0x21ea1acc35910f5 0xd24098435b86b6 0x4a6094887a8263)) (q (w 0x21ea089c11310f5 0x48c43d411b8236 0x4be097887a8247 0x21ea1a7c34f10f5) (w 0xe0c43d437f86fe 0x95612a887a8707 0x21ea1bbc37710f5 0xf0c43d43c18782))) (q (q (w 0x95e12b887a8787 0x21ea12ec25d10f5 0xd241c3425f84be 0x9861a48260870f) (w 0x21ea1a6c34d10f5 0x26ec43d43d587aa 0x296652c887a9377 0x21ea544ca8910f5)) (q (w 0xb3443d4a2b9456 0x25ee4bd887a859b 0x21ea512ca2510f5 0x1f6443d4a95952a) (w 0x2a1e543887a8fb3 0x21ea3ebc7d710f5 0x1f7c43d4acb9596 0x2bee57d887a8fbf)))) (q (q (q (w 0x21ea568cad110f5 0xbfc43d4b3f967e 0x77e0ef887a85ff 0x21ea51eca3d10f5) (w 0x2fc443d498b9316 0x211e423887a97e3 0x21ea617cc2f10f5 0x309c43d48db91b6)) (q (w 0x306660c887a984f 0x21ea616cc2d10f5 0x324443d487790ee 0x2d865b0887a9923) (w 0x21ea431c86310f5 0x32e443d4b2b9656 0x312e625887a9973 0x21ea507ca0f10f5))) (q (q (w 0x24b443d4d259a4a 0x28ee51d887a925b 0x21ea46ec8dd10f5 0x264443d4c2b9856) (w 0x216642c887a9323 0x21ea5b9cb7310f5 0x299443d4c5598aa 0x1cfe39f887a94cb)) (q (w 0x21ea525ca4b10f5 0x24bc43d4cad995a 0x2a36546887a925f 0x21ea5d7c349175d) (w 0x325c43d4b5796ae 0x40e081887a992f 0x21ea6c2ce0510f5 0x20bc43d47e98fd2)))))))) (q (q (q (q (q (q (q (w 0x21a6434887a905f 0x21ea539ca7310f5 0x2d1c43d48339066 0x298e531887a968f) (w 0x226a2a5c3490a95 0x34dc43d489b8692 0x8d611a887a9a6f 0x21ea62bcc5710f5)) (q (w 0x248c43d4b339666 0x308e1a48c229247 0x21ea1ffc3ff10f5 0x134c43d4ca19942) (w 0xf4e1e9887a89a7 0x329208bc11710f5 0x2e0c43d43498692 0x31e663c887a9707))) (q (q (w 0x21ea4b8c97110f5 0xbbc43d43c98792 0x32966a0887a85df 0x21ea52dca5b10f5) (w 0x29b443d49b99372 0x2b36566887a94db 0x21ea5bfcb7f10f5 0x2dac43d4a299452)) (q (w 0xf1e1e3887a96d7 0x6d619583cb0369 0x220c43788d7122d 0x21ee6e288988797) (w 0xb3c1ac48839116 0x2f421588df01ba 0x1a463442cf834a 0x16242cd84ba922f)))) (q (q (q (w 0x1dc22a800898d3 0xf061e0835888ab 0x8e417882f901bd 0x333444242399376) (w 0x2242178c4b50d6e 0x214448082f1169a 0x11ec26942f18dbe 0x12d65998639094e)) (q (w 0x129c258804709a5 0x192c41f4d419666 0x4b41a7886d0c2a 0xdc41b9854510fe) (w 0x148c6a0864710f2 0x221422985670b02 0xd9a6c4c6b90d6e 0x331e0a3826b198e))) (q (q (w 0x3d443a814102f5 0x1eb469084110e92 0x85c59c84231132 0x36241ed83ff10fe) (w 0x224c4458cc710fa 0xc6c432862b096a 0x148c6a0864710f2 0x221422985670b02)) (q (w 0x1512208c6b90d6e 0x12d65998009025e 0x1cf24dec9bd100d 0x89443a4cc79016) (w 0x217c2da8135032e 0x26c444e87f900aa 0x204c45387190936 0x118c316850b0e7a))))) (q (q (q (q (w 0x34860e388989363 0x26c658082e31362 0xcb41138ae7159d 0xad405483d90976) (w 0x3cc1cb81af0372 0x1164054c0091b1a 0x26945bd804b04be 0x1b6c32588930cd2)) (q (w 0x22bc46886cb113a 0x33a43ff87fd117e 0x28f419688990b66 0x26e411383c5100e) (w 0x329c364838110ee 0x15ac35c891d11c6 0xe7435b888510ca 0x1af45f088988097))) (q (q (w 0x34820dcc6c510fa 0x118c31889830e7a 0x6e643c81b91126 0x23440dc83830fad) (w 0x17dc3fe88af1016 0x21b4025887f042a 0x24744718885194e 0x12e35b86b910ca)) (q (w 0x118c0dcc21511fd 0xe0e50787cc865b 0x98c1668a5306e2 0x18c439e862510fa) (w 0xcb443f887710f2 0x1fbc40884631122 0xe5e2048898865b 0x2202312cadb1101)))) (q (q (q (w 0x317a36dc88b0ff6 0x1afc44a88991432 0x217c36186431126 0x11e425484a708aa) (w 0x1ae408d88db0012 0x15742cc84c9112e 0x150c2d4888b1102 0x1545908abe8e7b)) (q (w 0x21d427384a9027e 0x176c25d8b271132 0x3d42a1873d0bb2 0x15ec44588810aba) (w 0x21b436d8543841e 0x15ec26484ba8bb3 0x1cf61208cb88db7 0x369a3f7c26b1285))) (q (q (w 0x17dc3fe88af0d7a 0x37d444c88950a16 0x342408c891042a 0x228c66440d181ee) (w 0x338c0e348ff81a2 0x12ec63188d8934b 0x9fa4dcc58d0b02 0x114c4a384a9193a)) (q (w 0x12ec2918b270b9a 0x26e42c685810ac2 0x21bc430853e84ff 0x14de11e853690c3) (w 0x28a2437c23f16c1 0x6451b49b98702 0x2a6c55c4a1990fa 0x349a158c2b110be)))))) (q (q (q (q (q (w 0x29146eb4a298492 0x114432d8d38947b 0x2b3e37b88c89573 0x185a56dc3a91799) (w 0x12c2590c64704ae 0x28fa5bdc643162a 0xf3637b88c9079a 0x332a464c9111975)) (q (w 0x91c1a94a3f9166 0x32e64e18cba98c7 0x298a65dc62b0551 0x13242d24a63845e) (w 0x19b6184866c9997 0xc6c33585b301e1 0x224c42f886d0426 0x222c43c8891112a))) (q (q (w 0x148c55584ba99c7 0x1ec22985810b1a 0x15ac60f8bed0012 0x2aae28d8aaa9a43) (w 0x332a5f5c63917d5 0x156425482c30af6 0x15ac0b184791826 0x25344d44c1380f6)) (q (w 0x253622986471482 0x127c27282c312ed 0x1e5a24fc4c908a6 0xacc0e049a98586) (w 0x21fa0e0c6c1050a 0x2741ce83a91592 0x192c3af882d0cda 0x17cc59788091006)))) (q (q (q (w 0x276109831b0b6a 0x21d46c681c100a5 0x217c6718899013a 0x146c2738c5b09d6) (w 0x21e44d484b909b6 0x224444a889310da 0x13ec24f84ad0c56 0x2fac4a380f514b2)) (q (w 0x3484609888b00f6 0x15ac60f8bed0012 0x2764a6845316ea 0x26a20e0c5111a8d) (w 0x1ec04e84a908ee 0x114c52c8bed0012 0x2204ec56b183e 0x1e5a03dc4b100f6))) (q (q (w 0x296425d849f8b0e 0x190c03d85190992 0x114c5f6856b183e 0x1964237407b813a) (w 0x146424f809d8b4a 0x114c25384c90a5e 0x161c04e449f8c86 0x2765fa86430b32)) (q (w 0x982258c021128d 0x2743cb4261853a 0x984357409d84fe 0xb4277848705a2) (w 0x1964161844d162a 0x114c3cb8587128e 0x1ec432849f0c86 0x1e5a04ec09d1116))))) (q (q (q (q (w 0x276229809d1a66 0x1ec04e8349128d 0x12ec28c8b68813b 0x984446894684c3) (w 0x190c04e859b0b12 0x12c45bd429d88a6 0x114c04e8589053a 0x2740968946813b)) (q (w 0x2745998008853b 0x149453042d188a6 0x361422982d104c2 0x2b8a130c643013a) (w 0x273c62842d18b66 0x217c43c820f10ca 0x95c43688651122 0x298427d853312ae))) (q (q (w 0x1604004894701ea 0x2ccc14e8d8504c2 0x190c03d8453013a 0x197412e8616813b) (w 0xe6c0dd85a484c3 0xad44038c2b1572 0x98404e85671ab2 0xa7637884530c86)) (q (w 0x312c243c11b0011 0x1f7c43f449f984e 0x22fc365839d0762 0x22642d989df0ffe) (w 0x12c62c4886d0d82 0x1c4c03080370531 0x2a746878c890832 0x1ff445787750b66)))) (q (q (q (w 0x86c404874f09c2 0x1ffc45f86cb075e 0xde123888b1aba 0xdc20ccddb0be1) (w 0x1694587887f0436 0x122447185410962 0x222c2b388910a7a 0x183c32586c90aba)) (q (w 0x21e436288931572 0x190c04e8b5b04ae 0x365443a403788a6 0x22641fe840d10fe) (w 0x12c647183db0d26 0xc0c27c84770511 0x40c35e80c30d4e 0x183c55c85dd0976))) (q (q (w 0x30ac33f85890962 0x2d6c12b8d9510ea 0x2264229864304c2 0x222c01b887d18ea) (w 0x14f424488e30aba 0x40e04e85671122 0x3c2a48c810e25 0x1d3c45788d513c2)) (q (w 0x1b2c422883d0f66 0x26941d8860f0c96 0x31d444c810310da 0x21e447181470436) (w 0xdc43e8b5b04ae 0x157444584530c86 0x14f404e85671122 0xa7444c41038912))))))) (q (q (q (q (q (q (w 0x16a42da85b310ea 0xdc43e84b10d92 0x222c229864304c2 0x2742b388910aba) (w 0xea144c4890a7a 0x2664404845f0e9e 0x190c107803b8be2 0xea14ec88b028e)) (q (w 0x40c43f8289028e 0xdc43e84530c86 0x159c448855d1116 0x27429e848911c6) (w 0x98c1358dac8077 0x17ec27687210607 0x166c25d80bd03e2 0x2ad42c48a6b035e))) (q (q (w 0x217c43a8343046e 0xec0fb82190406 0xa2414e886d1b06 0x238c0a3810310fe) (w 0x2d6c12b88790962 0x190c130803710fa 0x22442ae888b08a6 0x122429e809d0ace)) (q (w 0x202410c89a68077 0x14cc42f89af0e9e 0x2d6c12b88790076 0x222c01b887d028e) (w 0x238c2b388910aba 0xde04e853d0912 0x25ea01dc12d10d9 0x225a04ec6d10fd6)))) (q (q (q (w 0x190c229803711fa 0xdc4b98796806f 0x40e2c8886c806f 0x21fc10d820d1122) (w 0x224211bc07b10ca 0x20c4c042618b22 0x1604291856703ee 0x217c4488ccd017a)) (q (w 0x21b40fc88750416 0xa2603d886504c2 0x1dc0048a09128d 0x35a405e82890592) (w 0x21d442f858d199a 0x98443681f90416 0x22442b385810a46 0xa260fb807b10ca))) (q (q (w 0x12a214ec119128d 0x29ac69d84ed08aa 0xa74634851b017a 0x217c11b81f708a6) (w 0x21b410188750432 0x1ec4328289041e 0x21e45118892853b 0x114c25589eb0c72)) (q (w 0x1ec4328037112a 0xa742ae888b0512 0x1154587887c88ab 0x78c44c8c2301a6) (w 0x6c42ee84ed0c2a 0xcf469d8667077a 0x2f453583371082 0x15042cd859d0a36))))) (q (q (q (q (w 0x7dc01b845318d2 0x21d410c885f046e 0xa24107886d0406 0x34e14e807b10ca) (w 0x34ec44c84ed08a9 0x7dc15880df1702 0x1ce443e81af046e 0x34c63480bd0a36)) (q (w 0x86442f820f10da 0x2194144820310ea 0x1bf421f41e380f6 0x27dc0f088df1702) (w 0x2f40f181b501ba 0x6bc634859d0a36 0x21d443680d30232 0x864101820f10be))) (q (q (w 0x7dc11b82890bd6 0x34e03d8865006e 0x310208cc59d0f2d 0x251c252803708a6) (w 0x7ba0dac119025a 0x7862d485b3072e 0x17c20f1c30907dd 0xa34049822b03c2)) (q (w 0x1540c2874f1012 0x7d20f0c8650202 0x22644da8de70d12 0x14445f382d10b52) (w 0x170443a81e1144e 0xd24098889b01de 0x20243a288af0042 0x1ae444b844d0e9e)))) (q (q (q (w 0x40402a80d3030a 0xdc44a81b510da 0x289a098c07b10ca 0x225403d88651b7e) (w 0x12945d741e1806e 0xa342298005128e 0x2a6442f41e183c2 0x202409881e11b7e)) (q (w 0x61435c88970e9e 0x21b4080805501a6 0x219401b8895036a 0x2ea4513413180f6) (w 0x4c443f83a9151e 0x4040c2874d0f62 0x6d4436805501a6 0xdc44a807b10ca))) (q (q (w 0xe740a389f28263 0xc746108a6d10fa 0x1f40448257093e 0xdc44a8879144e) (w 0x154069807b10ca 0x1ec44808dbe8113 0x73424e8dbe83c3 0x7845d48d790a22)) (q (w 0x2aec57a41e18632 0x1dcc0a2890103eb 0x2e7c14c89db01fe 0x91c36288930c5e) (w 0x21944918a6d0712 0x38c43f8319051a 0x256427081f4846f 0x1eb43d887491202)))))) (q (q (q (q (q (w 0x38c11b839d151e 0x217c04180770012 0x34c43f808903c2 0x21940da886d00aa) (w 0x4c401b889500f6 0xcac05d82808113 0x7861158807137a 0x9a401c86970521)) (q (w 0x29b43ef824710fa 0x17dc60b887503c2 0x1459980930946 0x22540da805508a6) (w 0xa340448131006e 0x1dc43a288af0066 0x1ec43284e10e96 0x36fc42f403981a6))) (q (q (w 0xcc01c80090106 0x22540698abb15ea 0x3fc07b80f5006e 0x1ec43281b510da) (w 0x7865f188988073 0x21f436286c11126 0x1d3c4688183028e 0x225401c88090ffa)) (q (w 0x219402a80d3006e 0x1a5414c403980f6 0x18bc12385f70d96 0xdcc44b889306ae) (w 0x37720facacb0d8a 0x21f442d8893073e 0xe40c287451166 0x34c03d886500aa)))) (q (q (q (w 0x248c1ce81f484d3 0x2e0c6aa80090236 0x202413483ff06e6 0x1d2c3a788bf0ee2) (w 0x34c01c81850e8e 0x225403d886500aa 0xe60448131006e 0x21e432382570c25)) (q (w 0xe622981310072 0x150c2ac84731351 0x2a8c445855d0912 0x21942298b3301da) (w 0x15740da886d00f6 0x22601c888b0ff6 0x1b1c64e85d910f9 0x157401080890012))) (q (q (w 0x122401c888b0ff6 0xe60da807b10ca 0x2261ff837306e1 0x22542c78411112d) (w 0x9fc01b807b00aa 0x11442f80391122 0x8400480770086 0xe44488567128e)) (q (w 0x4c62c7879681db 0x159c22980ed1666 0x2d7201cc0391122 0x2cf2076c5b50282) (w 0x351425a41b58b66 0x22442b385810a46 0x2243608899036a 0x222c362889308a6))))) (q (q (q (q (w 0xdc44a80d30d8e 0x148c6a484b483eb 0xe422985670b02 0x9a4076889084d3) (w 0x222c0fa816510ea 0x1ec4328b830d8e 0x13ec62140ed81a6 0x224c42f8639127e)) (q (w 0x7d62d98a230f92 0x256455d80f715e9 0x9a63a287fd1186 0xa2613582818e4a) (w 0xa760968d8306a9 0x1af4449828910da 0x225422981f51132 0x21f40698865006e))) (q (q (w 0x28ec43c807b01da 0x7d601981350072 0x22641f985bb0dc5 0x18ac13586bf0563) (w 0x5ac256889310ea 0x7d4445855d0d86 0xdc44a8453009e 0x28ec43c80ed10fa)) (q (w 0x236c243404f8072 0x11ac144416b8ff6 0x18e426b41f58c5e 0x34c443681f51126) (w 0x222c0b889231b06 0x114c09a804f02d6 0x34c4328037112a 0x21e403d80ed10fa)))) (q (q (q (w 0x315a027c0391476 0x5c601b892309aa 0x2264436839f04d1 0x132c4bb86bd125e) (w 0x5c4004803308f6 0x114c31c8d850c1e 0x3b443e80d310ca 0xe451d887900f6)) (q (w 0x21b20b8c037112a 0x5c4449829d03ea 0x219401b8895028e 0x1ec076887d01a6) (w 0x5c601c8a3b10f2 0x5ac09685d91215 0x5c444587fb0aba 0x1ec4328489009e))) (q (q (w 0x12d2027c0ed10fa 0x148c2548ccd08ee 0x159c01c84530b02 0x13e027889101db) (w 0x5c63d888090c39 0xd541ce8ddb163d 0x17dc283846883eb 0x16ac4598901191a)) (q (w 0x2a3c58f87a90f62 0x1c7a134c26b0632 0xe741ad824718d6 0x9ac591806104d2) (w 0x51c18c862f1096 0x2c246ee889284d3 0x34c0fa887d04d2 0x2254027887f0632))))))))) (q (q (q (q (q (q (q (q (w 0x21940768891006e 0x1d2468a41f580f6 0x279c3d6864d0276 0xec450a883f163e) (w 0x217c55582c3112e 0x15046bc886d0012 0x3d4096812f0236 0xe4069845303ea)) (q (w 0x1ec43280ed1122 0x2254027887f0632 0x2cdc43a41f5806e 0x9ac2ac8ac1026a) (w 0x21b4449887d0a86 0x4b423c8beb0d8e 0x222c3fd855d02d6 0x114c244831903ea))) (q (q (w 0xe4069807b10ca 0xdc44a80ed1122 0x25e2027c04f10fe 0x191c590886909aa) (w 0xdc229804f10f2 0x95c5f2404f8072 0xbb43b5827283eb 0x2abc3da82910d3e)) (q (w 0x1cd441680cd0c5e 0x2c46bc874f0eea 0x202440180670636 0x13ec28d85f710be) (w 0x2c601984770956 0x8dc3da837310f9 0x217c40480670e9e 0x34c27d851b0bee)))) (q (q (q (w 0x21940fa8879009e 0x2254076889100f6 0x1840a74269806e 0xc1411b89c100b2) (w 0x217c43e80db06e6 0x224c31781e91096 0x117c23a84f11a3a 0x134c07182690956)) (q (w 0x222c43686a30162 0x199c3fd82c30b3a 0x97c12e834f069a 0x22542298957048e) (w 0x34c03d8865006e 0x3b4448804f0072 0x135432581f510f2 0xdcc360870280b3))) (q (q (w 0x18bc22f884b10fa 0x16430740b1912a 0x2aac004405988a6 0x1b0442d887c81b7) (w 0x53e2f888090f3a 0x30c37380b109f1 0x21d42068c2b0d0e 0x22440a785a90b6a)) (q (w 0x225444881b51132 0x30e25089468163 0xa02058c0b118b5 0x21f4135846b028e) (w 0x254a0a7c86510f2 0x12cc3a48cc901ee 0x14043d685ab197e 0x201450a864d163e))))) (q (q (q (q (w 0x21fc18c883f0762 0x31a4436814f06e6 0x34c44b80c30162 0x224c31581f510f2) (w 0x224403d886504ba 0x222c01b889501da 0x18e4027834f0ff6 0x376c44840b180b2)) (q (w 0x1dd46a6877a8187 0x2c7c40483a1075a 0xc6406185f111fe 0x21b40a7837310fe) (w 0x1fec44580b10b3a 0xdc44a8247069e 0x13c069807b10ca 0x7d443c80ed1122))) (q (q (w 0x16431c88930c56 0x4bc2a080da8163 0x1b4c161835914da 0x20fc01d83588187) (w 0x217c061889705aa 0x225432584d516ce 0x114c1b9887f0c2a 0x7d443c804f0072)) (q (w 0x219405880590c56 0xdc076889100f6 0x4b46c183588077 0xec1c4814f10da) (w 0x34c03d8037112a 0x7d40768891009e 0x16431c88930c56 0xac443a403b8162)))) (q (q (q (w 0x17641358ac10d7e 0x5ac363812d10fa 0xec44587fb0aba 0x16431586391126) (w 0x3b444881f510f2 0x219401b88950912 0x4c4448403b80f6 0xea02cc03b009f)) (q (w 0x30e2ce80b18f2e 0x219443c88a312b1 0x17d427d8a1081b7 0x1d143a788af1012) (w 0x3b602c803901a6 0xde419e840113c5 0x4c61ce83a910fe 0xd2c3c7874303a5))) (q (q (w 0x3402f885f0262 0x61443a887d0022 0x4140768c3713ae 0x2194061886d01b6) (w 0x1ec069803b00b2 0x22cc156834a801b 0x1d1c3a282470f16 0x51c46188b90c26)) (q (w 0x226420b86c110fa 0x1d343a781708023 0x17e43f81c71186 0x1d12061c895020a) (w 0x230c43c80db8ef2 0x4443e8647028e 0xdc22980c30d82 0x1134449810501a6)))))) (q (q (q (q (q (w 0x16c403d88650076 0x16cc44c85b50b56 0x106c0588059001a 0x226c608400d8162) (w 0x1574161859d08e6 0x2c006888b0ff6 0xec01c807b08a6 0x2a440bd400d8162)) (q (w 0x19c18d81350d42 0x21e442f85590cd6 0x13ec28d84e71126 0x12a431586390c8e) (w 0x1afc2398899095a 0x1fec2ae80f50586 0x219401b889508a6 0x2c401c80d300f6))) (q (q (w 0x22644da805e8187 0x26642da85b310ea 0x17e080845f09de 0x19a40e981e30d35) (w 0x21d43968a7b013e 0x305c259877d1036 0x20b44048d3d1576 0x1d2c3a787590f16)) (q (w 0x35e40bf885f0e8e 0x27ac25588790c56 0x34364803908a6 0x21b45cb805f0202) (w 0x224c66782c30b3a 0x2c4061888b089a 0x2194069803b00b2 0xe601b889500f6)))) (q (q (q (w 0x40401c84fb01f9 0x164069859d10da 0x1ec43280b10076 0x17e32388788073) (w 0x71a008c26b0022 0x106443e409f828e 0x219401d80d313ae 0x164061888b00f6)) (q (w 0x2c420d87fd0e8a 0x21f436081e081db 0x16d40084105828e 0x1b0443e824d06ce) (w 0x40408284571132 0x34c229859d10da 0x224c01b889500b2 0x2194058803b089a))) (q (q (w 0x22cc061888b00f6 0xe2008c0ed11a2 0x2194061888b013e 0x3143d8409f80f6) (w 0x16cc335818b1852 0x3414389809f1132 0x21fc01c81450276 0x34c07688d10022)) (q (w 0xdc44a8059001a 0x30c445844d1126 0x1ec43280b10076 0x22545188898801b) (w 0x71a008c8d10b52 0x17c4404874f13ae 0x34c008859d10da 0x1134449803700b2))))) (q (q (q (q (w 0x1ec43280b10076 0x342d480c31116 0x16400685a913da 0x84013400d81a6) (w 0x1bbc5d94011817a 0xe612e83588043 0x2b9a02cc50d1561 0x2b6a04fcc2d0142)) (q (w 0x2bf2061c3e30296 0x3462062ca1707d2 0x163c47040d39786 0x2212082cac501db) (w 0x4c64328ab700f6 0x4c6098804d10c9 0x2182002c00502dd 0x1d1447d88b3157e))) (q (q (w 0x111402a817b0e8e 0x191c43584a7095e 0x12ba0a7c173105e 0x53c04984a90c0e) (w 0x8ec00280eb000e 0x11f45d2813503ee 0x11cc28b88d915d2 0x1be41ae86631bb2)) (q (w 0x4c40b981050dae 0x34c2002c56104fe 0x9fc37c86d51616 0x162c788e1000a) (w 0x1e4408b851115 0x224a049c58f1615 0x171c25d40eb8d86 0x28ac09383ca820b)))) (q (q (q (w 0x34946508a87087a 0x1341208ab70702 0x4c60498d310df2 0x3aa0a7c0931471) (w 0x82c18d8b2304d6 0x2194436889510be 0x21cc2ac8855026a 0x2e9462a84e510f2)) (q (w 0x140988093045e 0x12ec23e85cd0b2e 0x1be42c98583029e 0x217c1f98d50829f) (w 0x21b443a88811132 0x21d409f86bf10ca 0x165c098800510ca 0x164c2c184bb08fa))) (q (q (w 0x31520a7c14f0df2 0x5be0a780930c02 0x1a74055866909f1 0x192c287831b019a) (w 0x1b452b86d5112a 0x2194436820b1102 0x28bc44a40ab90be 0x2ac22f849b0a1e)) (q (w 0x20b42fc85ff1bae 0x6143a587330f8e 0x1be42cb886d0416 0x2194036814f1a62) (w 0x5bc42f88791102 0x190400280930262 0x3aa055c13106a2 0x53e44088790c62))))))) (q (q (q (q (q (q (w 0x21d409f88b70301 0x6f20b8c3db11be 0x12e407781330022 0x21d40b382ce8023) (w 0x91c12f8ae103f2 0x21041cd801106b2 0x5c421f843d060a 0x21b46bf8acd0cca)) (q (w 0x34c437c851f0b2e 0x219403683510a7a 0x90c43c88810262 0x24c0b7814f0156) (w 0x160768dd7000a 0x30a008c1470fa5 0x34443d440ab83fa 0x4c62c788908187))) (q (q (w 0x179400484e71415 0x7ac0f981b3035e 0x53e2ce88e08267 0xa45a5416f8a8e) (w 0x2f429080251406 0x151c47082c31022 0x5bc43682250826 0x317a012cd8d026a)) (q (w 0x22014c51114a2 0x26ec0b7c9911042 0x5c66c58d4b1262 0x5c40b281290fb1) (w 0x20403a80088253 0x94445417190f2 0x1454065402582be 0x216443c40cb8fa2)))) (q (q (q (w 0x6f60358a70836b 0x18ec633889f12e1 0x4e40a1870883c3 0x7a64b188e483c7) (w 0x7d60368a1d1621 0x27f403188491969 0x1d34480818502fe 0x8de12b887883f3)) (q (w 0x61430f8de90e95 0x18bc03689c9143e 0x1b7211dc21b0632 0x19ac686424d89c6) (w 0x9ce112819284d3 0x360c1dd81bf17e1 0x157c5da83550012 0x16920dfc1270702))) (q (q (w 0x32742bd83551a62 0x2ddc0ce8cef0482 0x157c093838102c6 0x6fa0ceca89099e) (w 0x222c544819d08b6 0xa06154887884ff 0x34da144cd3117dd 0x27c214ec12304be)) (q (w 0x9fc1c08123150e 0xab6648800884ff 0xac61c082410ac6 0xd6a167c7d710f1) (w 0x44c1aa42d19b06 0x9fc158889085db 0x135452f427f9116 0xbc444a86fb0a52))))) (q (q (q (q (w 0x21f443a889907e6 0x3aa158c8071102 0x143c51982f18cd6 0x21e444a88730636) (w 0x1b0c346432b9102 0x246414c43498c56 0xd4c449824704d6 0xc1426a83490d86)) (q (w 0xcac37d85290886 0x21f443a889907e6 0x21e4039805510be 0x173c2e684bb0562) (w 0x32742d485d10b8e 0x58c0cf86c700f2 0x1342b18c1b112e 0x9fc44883810482))) (q (q (w 0x44c1ab404d9116 0x47c6c18d3684ff 0x30421781f28563 0x1bdc1e440c1816a) (w 0x30611e80c08657 0xd261c08113150d 0x1cc0cf85550181 0x34c414e800902c6)) (q (w 0xe0411e832b0692 0xd461c08354869b 0xb621cbc0911475 0x2fa412886650056) (w 0x201a015cd310702 0x21d4113833105ee 0x21b443e8b471ada 0x226437e86c70cfa)))) (q (q (q (w 0x1b2460c82570562 0x222c02685eb0702 0x21d40ff8a5485ef 0x2454158886d0056) (w 0x2a3463382571126 0x2254440850b10ee 0x225c44c86c710fa 0x222c026839705ee)) (q (w 0xac66b68a188057 0x95c322867d0551 0xac19f82579832 0xac443a402b8702) (w 0xcac4a0822710da 0xe0420b8a750f72 0xac45ab886c8553 0x22643f488850702))) (q (q (w 0x26c32b42b190ea 0x2d9407880cf0ce2 0x142c18d821300d6 0x217c1a682fe8137) (w 0x23444168d2d0136 0x20243fe88030e6a 0x16a42ed85ed097a 0x2a8c36485eb0702)) (q (w 0x26e43688810a16 0x3061c080c105fd 0x11c406687310f7d 0x19bc33586710e6a) (w 0x17dc5b789691012 0x217c18d821300d6 0x17ac436809b0182 0x142c0f281630066)))))) (q (q (q (q (q (w 0x222c6528881112a 0x47c543409b809a 0xac465288730136 0xe041a480090552) (w 0x22640158879009a 0x222c3f48885053a 0x225c3f483948057 0x159460d82ac8137)) (q (w 0xae015809a8183 0x225c1ca819d037d 0x157c1ca409b9a62 0x2d8442f40cf976a) (w 0x33c6b6887481e3 0x21b404d81230702 0xac6988d83112e 0x13444586c710fa))) (q (q (w 0x58c004402b9132 0x1afc015404d82b2 0x8f467a402b9116 0x33e29084ba8137) (w 0x1e9c6168b7d1855 0x12dc6c681f282b3 0xac2a389bd120a 0x201c05d83bb1b06)) (q (w 0x89c1c08a250dfa 0x20cc054419d9a62 0x56c0ce852d0d52 0x1adc442891d00f6) (w 0x2a6c51286fd04ae 0xe0411385eb10be 0x34c444b83bb11be 0x12c6a98b5c8153)))) (q (q (q (w 0x16cc0b988810a1a 0x22025c86d0426 0x15ac57d85df03be 0x89c442891d0096) (w 0x225c6c183810056 0x19dc440404b9a62 0x1dd44b2882d0162 0x144440488011006)) (q (w 0x21dc44a887918be 0x16cc35b88850096 0x360c43688990056 0xf140548d31112e) (w 0x2a603d88808097 0x21f443a8d6d10d9 0x56e44888990163 0x67614c862b0c1d))) (q (q (w 0x2bec0dfcbf90055 0x9045bb873d0012 0x220a0efc56d0702 0x90401585471372) (w 0x25a109c38105fe 0x324c2b48a8316ee 0x95e5fc82410702 0x84e01581df0426)) (q (w 0x77e0ef82570055 0x17f40f9818914b5 0xe045b580bb0c06 0xd4440384290482) (w 0x84c37981df10f6 0x2a0c6cf41df8056 0xe04649856910c6 0x18b40f088928427))))) (q (q (q (q (w 0x221446e889505f6 0x1bcc37d821310f6 0x77c1a883c50056 0xe0462e887a83c3) (w 0xd4401583bb078a 0x77c5b981df03c2 0xa241a841df8482 0x84e01b888483c3)) (q (w 0x286c3598bf30a72 0x201c1fe85370cfe 0x7840ef8351078a 0x95e1a883bb0672) (w 0xd5a144cbf30bcd 0x2eac14486b10c12 0x151c40383fd0cfe 0x77c1a883c50056))) (q (q (w 0xce41c087e504ae 0x19e212bc3510776 0x20945b7800711e2 0x1ec3c088731102) (w 0xedc32680af07d6 0x1d8c45f88af0d96 0x317c40487ff0ffa 0x16d40a585110636)) (q (w 0x21b443a885f112a 0x21dc43c889110fa 0x11040fb823d110a 0xac2a383810fca) (w 0x34c444b8d83073a 0xf141fe86d703be 0x78440382db04ae 0x366443640af86a2)))) (q (q (q (w 0xac6c1889110fa 0x2c02144c35103be 0x1ff403d888116c6 0x21b442f889518be) (w 0x77c6c1802b1122 0x16a41dd884104ae 0x201c05782f50dce 0x168c1a883c507fa)) (q (w 0x77c1a88d311b06 0x12e0258890815f 0x95e05781df06a2 0x77c1a88d8302b5) (w 0x552057c257015e 0x2bc21a8bb718f2 0x55614486eb06a2 0xd440ef86d70095))) (q (q (w 0xc42b7415b8512 0xd4469881551a7e 0xac2a388770512 0x95465d403183be) (w 0x22246c682fb010a 0x21dc1c280310de2 0x77c01585470702 0xa241a880af0866)) (q (w 0x5560f088848063 0x21e400689b11101 0x56c01883810056 0x12c378889502aa) (w 0x2bc1a881df0512 0x552018c1df1122 0xcb44c140a98152 0x1b0444c804b10e2)))))))) (q (q (q (q (q (q (q (w 0x118c6c1886d0a8e 0xd440aa86c51126 0xac05480310702 0xe0c540404b9122) (w 0x9041c08351100e 0x1a02054c0310096 0x66c2fe81e90092 0xac5078c270f9a)) (q (w 0x299444a88930bd6 0xe0436286c11132 0x2a4018804b0482 0xc603c88788057) (w 0xae0158127037d 0x267a024c8430d95 0x1ae4015404b84d6 0x38427580c680f3))) (q (q (w 0x8f415783371956 0xb0c44b40a980fe 0x17a203cc4ed00f2 0x117402984f50b0e) (w 0x90435f86b9112e 0x14e0b1819f0056 0x2254335862d0051 0x1c3c14284e91132)) (q (w 0xd7432586cd0da6 0x220435c88971126 0x29d426640298056 0x23cc62f40af882e) (w 0xa4057889516da 0x225c0298ca909ce 0x1afc44c83f30d72 0x2a8c01585a900f2)))) (q (q (q (w 0x1b0c4498cef10da 0x904448845d10ea 0x58c04d885f033e 0x14e15288788053) (w 0xac0148bd71351 0xc3c3c0402980f6 0x336c20f842507be 0x18b4449407991ce)) (q (w 0x2be07880088137 0x31e43681fd10e9 0x21b4078c21110bd 0x23845f7415580e6) (w 0x5540cb8127123a 0x7dc5e48d77126a 0x556063815d06ee 0x5741bb8c2f032d))) (q (q (w 0xbb416683d882b7 0x2447080f3036e 0x1fc2b18569082e 0x91c2058b86837f) (w 0x217a0efc357059a 0x35f44368211037e 0x5740aa815b185e 0x31e1bb81f7018e)) (q (w 0x5566aa82cd0815 0x24011c02306ad 0x57411a89fb02aa 0x56e063811f06ee) (w 0x2264472871d1125 0x158c2f5888b10ea 0x1b040fb819b0d8a 0x56c063811f06ee))))) (q (q (q (q (w 0x21d410280ae837f 0x5840ab818903ee 0x2be0ad8377037e 0x7dc0578383032d) (w 0x2be1bb80c7023e 0x65a063cc3310b9 0xddc0fb81230046 0x27ec00440238706)) (q (w 0x2bc448415782aa 0x85408f886c82b7 0x56c10a886c82c3 0x103c05d81328313) (w 0x2cfc43a885f02aa 0x65c10e80af0abe 0x56c0b081f70336 0x62436083770706))) (q (q (w 0xddc3638c3c8267 0x5540ab80c682ab 0x5840cb81890266 0x2bc1bb81f702b6) (w 0x2242011c0230706 0x8e05780230412 0x12ec0ea852b0cbd 0xdbc02281a503d6)) (q (w 0x102a057c0b50b0a 0x86c43240c79316 0x361a099c0231122 0x55605d84df0a3e) (w 0x21920abc84702c9 0x55c0adc8750402 0x85c42f41578046 0x21920b0c02310ca)))) (q (q (q (w 0x264400441898046 0x103c20589bb04b6 0x27ec0aa80088337 0xdc409482871722) (w 0x45e08b819b0d8a 0x3554057823906a9 0x172c6c780c706e2 0x80443a8117016a)) (q (w 0x4cc0ab81610312 0x83443240af83ee 0x8c05780c790da 0x45e01180c6815f) (w 0x2b9c6c341298b2e 0x4ce20580a50676 0x2f40b28cd31209 0x16546c38d69034a))) (q (q (w 0x4ce42f81330a6a 0x5560f8836d03d9 0x45c0c482170265 0x164408b413383ee) (w 0x2ec4162835882af 0x7640eb857301ba 0x147c0aa860503b6 0x7dc6c385d5017a)) (q (w 0x1b0437f81170046 0x2bc20b81290266 0x20c004412982ae 0x6bc0ec80d91816) (w 0x14c42ea80bd02aa 0x45c0fb81291b0e 0x62410b885f015e 0x56c0c4821b1122)))))) (q (q (q (q (q (w 0x190c49b40238046 0x32b443c40838a5e 0x3660b9844c815f 0x1b6a08bc5e117b1) (w 0x8c408e412989ce 0x4ce2b282ee823b 0x2e8a0aac62f0cd9 0xc05441578402)) (q (w 0x2a62d88d1a8007 0x26f206bc2fd01ad 0x1b4c04e415b9b06 0x586125854e813b) (w 0x21e20c4c33310f1 0x94443c419b866a 0x7561928878837f 0x21e20ebc33d10f1))) (q (q (w 0x191443c41d9867e 0x7a631d887883c3 0x21e20f6c63f10f1 0xdfc43c41f186f2) (w 0x8161a088788403 0x21e210bc32910f1 0x22c43c4235864e 0x23e04788788117)) (q (w 0x21e2048c09110f1 0x20443c4085810a 0x1d603a88788103 0x21e203ec07d10f1) (w 0xdf443c423984aa 0x92e6c588788483 0x21e2128c27510f1 0x9e443c425584ee)))) (q (q (q (w 0x96e13e887884af 0x21e2129c25310f1 0xa6c43c425984b2 0x9de13d887884eb) (w 0x21e213cc2a110f1 0xa9c43c427b853e 0xa1e151887884fb 0xe22142c28d0509)) (q (w 0xa343244289851a 0x25e14680968537 0xe1a04cc28d0131 0x8dc309428d851a) (w 0xa7e1bb83fa853b 0x7ea150cac714ed 0x3dc3868393071a 0x7ee07f81cb038a))) (q (q (w 0xad2151c5bb178d 0x34aa0cdc19b042e 0xa96440888b08c6 0x185a082c5cd0209) (w 0x28b2153c65b08b2 0xaa6440885f0f9e 0xa64136801d0641 0x257c4be8c831442)) (q (w 0x25944d1806d08c6 0xaa45fe8ba884db 0x4d4495429990be 0x22743fc887d0b52) (w 0x21d2156c4631732 0x594182889914de 0x35541b8827b0d82 0x3643cb42b184ee))))) (q (q (q (q (w 0x10406e40d990ca 0x4b4168404181c2 0xa6018802881c3 0xa1a0cfc08b033d) (w 0x116c54442c5860a 0x7a412c89ee859b 0xbbe67c81f285a3 0x23b401442f78ab2)) (q (w 0x11443218c6c8053 0x48c11c835a85f7 0x8e648482ce8247 0xbf61408dbb00a5) (w 0x6bc0d880bf0011 0x206a05fc1ef03e6 0x18c43c986a10a0a 0x7b413e41af8cd6))) (q (q (w 0xe051800283db 0x28e1878d4f06c5 0x9f61f386750db9 0x250217fc4e51509) (w 0xa02187c1d911da 0x95402282b5037e 0x1eec4998008837f 0xc9612a80948643)) (q (w 0x12ea193c1bf04f1 0x8bc5218581148a 0x2914666422f8ab6 0x62416c43298ab6) (w 0x18420c4c253014a 0x22129c66504a6 0xcae01882d9810a 0xcb613b807504f5)))) (q (q (q (w 0x12ca037c06f0965 0xaec64c433199b6 0xcce60484ba8577 0x85c19382d90501) (w 0x78408f873f0782 0xb6611b890904fe 0x37c05380b90975 0x98c53340418082)) (q (w 0x2e605e84ba814f 0x62219ac5010b71 0x98c16241898cca 0x1f4432686ca858b) (w 0x14c02882fc866f 0x75c047828080a3 0xcfe1078aba867b 0xd060a583e31651))) (q (q (w 0x4da1a4c4d105a9 0x4de55d83350b5e 0x271a01cc3d10071 0xcd61ea825d0cca) (w 0x78c0bb87650e75 0x100c483417795ba 0xd363938c8e83c7 0x1c4c5dc81391741)) (q (w 0x27c03f833286a3 0x8dc0f08286813f 0xd5609f8a688667 0x49631e81250341) (w 0x4920d0c2311811 0x157c0fb82070116 0x157c0938bca824b 0xc3e37b830e840f))))))) (q (q (q (q (q (w 0x88460480b901bd 0xdb604582050173 0xdbe47682270799 0x81460480cf0171) (w 0x946128883686f3 0xdf611988ed0871 0xdfe50383f51241 0x1ca21c0c1b11a85)) (q (w 0x35c21c1c6710612 0x103405f43858b6e 0xde21c3c0a1014a 0x217c02a83798442) (w 0x301a1c4cd5f030a 0xe4e2db84fd0ce6 0x13ec286836d10bd 0x1ff44688cfc86db))) (q (q (w 0xe5e27e85b70bea 0x1ec21ddc5bb1319 0xef610a8d1903f2 0x34621e2c247177d) (w 0xea4363887d04d2 0x3444042699126 0x34621e5c09b0793 0x1842061c3a90186)) (q (w 0x47400443d183d2 0x8c44a4411d9782 0x6261eb81888463 0x67a1ebc59d1615) (w 0x8d46b7419f847e 0x936335824c846b 0x21443a78901026d 0x28d443a413790a6)))) (q (q (q (w 0x217c3e78b3087b3 0x29f443e43e79102 0xfbe3cb83eb800a 0x245c18f43f590fe) (w 0x204c311874f0f0a 0x2dbc404883110a2 0x2218fc99703f2 0x19ac18f43bf877e)) (q (w 0x22042858101041e 0x105c35f8899001a 0x2a8c44a83cb1126 0x22444328b0b10da) (w 0xc7e3cb83d70d86 0x19641fdcc0d0585 0x105c53a81d903c2 0x112c031883887fb))) (q (q (w 0x1e5c1fe8b0a8807 0xdc4128843a881b 0x103418f425183e2 0x1f3c28689d0863f) (w 0x2c2a206c88110be 0x3a462c4411801a 0x3f40c282df0722 0x303c1d381d1084a)) (q (w 0xb7e10d83a90202 0xb7c1c8c11910d9 0x1ecc3a787910ebe 0x225428587f71012) (w 0x2c2c448887f1102 0xb7e432831f0822 0x21fc1d483bd1589 0x104e432886d0202))))) (q (q (q (w 0x303c2f889fd1729 0x1e2c3d88809074e 0x86c3a3874d0e9e 0xf7c15044198752) (w 0x1eac1d38c0f084a 0x1d6c3ac88d10f1a 0x54c07481d10eae 0x12340c2803500c6)) (q (w 0xea410d8ac30832 0x151c5628101189a 0x21b4209887f0d1e 0xb7c4488865063e) (w 0x140c19840359102 0x33042fb8caf05ba 0x20244a788cf083e 0x1d3c45988d10f62))) (w 0xf9410d87450e9a 0x2a7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389360799403214108672004),(1,7121222422059109458053),(2,139103321989175),(3,12618536826695666352150),(6,1745097),(7,1261025489527685125),(8,38387195193896964582727705),(10,693328631907169929454030012421),(11,1315075283132653581),(12,712789),(15,515044718053547161499015979150),(16,1148550411231813822),(17,100609676443681),(18,76470424844374500784545857),(19,7674566192526900969608),(20,65289927318514504312086568),(21,12953264180),(23,1044951675205615765),(24,84121834545192),(26,67707778899176626472788008),(27,16174981321),(28,95118293106740),(29,14295834676),(30,9335137974922383720601),(31,129659876868988179732037639),(32,539804727765020336780639010951),(36,235303877836860),(37,2109625638609076444636702149255176),(38,118207768879236),(39,14294974517),(40,574473698805677192465142054952),(41,8560118003803140194344),(43,29233155003406809704853298819714185436689856610308),(44,12986944728737325260817),(47,15638011944),(55,34155475169369098644045873),(56,21762140573662811898560516),(58,79723788034088),(60,123624471543795897587802144),(61,14295834777),(62,110510113611816),(64,79723788017704),(65,1139543212849635529),(66,84121834528808),(67,3023159),(68,869295344537747508),(69,84122371432488),(71,110510650499112),(72,110511187370024),(73,16980385845),(75,7379346223155702169641),(76,7379382251952721133609),(77,126451421356105),(78,76473450466218299956371508),(79,347128061674731350176105489395230287372340),(81,122112945055167462204842022),(83,108205022563483070654767177),(84,31435650370187261385113608),(85,3210026233041367851037),(87,139104394575912),(88,819742004070047841),(91,71938096854073946101915783),(92,596752993067360545410701729928),(95,549702807765541161659186462852),(96,64987179224154252015337524),(97,38386973864488878742085661),(98,4685864843627962040351),(99,85772108046369),(101,446469076701820563357415001008715495686160),(103,1085487370991141009),(104,3468379716619109343251),(105,2576106205723566224386490624090137),(107,477902587829124472164515381380),(108,127003794268213),(109,1265568123831263254),(112,7859182271294428389428),(114,1720501510016475198),(115,28412155085388391460806675),(117,1761382),(118,16980386006),(120,79169199546397),(126,3579028655863706599444),(129,15101239324),(130,123710025162956),(134,34155733401248888772567060),(135,508960088569397265),(136,10330559509787811454981),(137,84122639949876),(139,972895730904850567),(140,14295474229),(141,117107988783156),(142,455609995051316395033664569489),(143,86321931657268),(145,6936804518167793008680),(146,35727322995574884673058109938993528865),(147,117108257234996),(148,1827025),(149,117108525670534),(150,117108525670452),(151,117107988668468),(152,16980287584),(153,7933005276386017091636),(155,948296225826056582657030217753),(158,42540427911501233245348448159417942161),(167,16980295837),(169,695760689052153627779875119129),(170,13577312601638340780073),(171,11806208971389683359769),(172,5172611198900157805622016743637044),(173,62871669760841433184608308),(176,6287762396230307252567783200038930),(178,100615985488004),(179,118208171532420),(181,968391031362994228),(183,846777895552598068),(184,80274080735272),(186,3800421132487614603289),(187,6003850750833714470338859465105429),(188,1139543211977023664),(196,1139505824017817640),(197,122113314269304000203890720),(198,38085258954455229361668140),(199,314467903397302783790098489373),(201,67103020796430335752716433),(205,132503634845736),(206,89469218397417267832061960),(207,68010047175509187746734120),(208,72845344589571485041041544),(210,8301967182756440096913),(212,5152281742740121750094793346826382),(215,500916748117353100192416018919106418147369),(218,103366374359080),(220,3579091736498079801373),(222,257513593465923039463133675537),(223,574460400068223072287630721064),(224,1585329197751181329),(227,2089014),(231,25692182568136027200978956),(234,106114751782952),(235,106114751537192),(236,132504104607784),(239,49185168260543073919267541683194372104),(240,16175145000),(241,77380661164109204261380241),(243,28412044404924499362005014),(244,15638257704),(246,72846303856302561189494824),(248,106115288719400),(250,255037713018322819097787834388),(252,1062190940680626183650914017300),(253,2574904578716223888891631763320333756726044367420473384966),(256,106115287646248),(258,132503030603816),(259,968391031631585332),(265,16174882900),(267,132503030849576),(279,77380144799407923139190943),(280,64987179102553213584441489),(282,52896408282395678191190056),(283,11073388584),(284,84122572062760),(285,279805582297348167637781389332),(288,101717107744808),(293,101717106917416),(294,38387564223371075929112638),(296,633901771793504323041865416744),(297,139103791587368),(298,96218475716648),(299,127005338427432),(300,11074052136),(301,127004801294376),(302,11611185204),(303,11074052148),(304,14295474272),(308,569517402520061167582533034013),(310,8539151965798574574467002615013401),(313,67103020796429785594249361),(314,91820295004200),(315,100616522227752),(316,8560118009300832780328),(317,6789194543930004275240),(318,1720444883556638767),(319,828752501658509364),(320,8560118009300698333224),(321,512564606734553706001419346056),(322,1035927981531652137),(323,8560081975006121230376),(324,864792845495762985),(325,1035927981531652233),(326,833265996822650921),(330,63476640706440619343634452076992585736),(332,495219541213090810116813848601),(333,1080992019110232105),(334,127556502585384),(335,959370087005102132),(337,4685909879623900192793),(338,103371053684290898756886553),(339,1085495067840979108),(340,99139296554609551874768921),(342,6937009983882979716203756388950041),(344,17357383860976681469490471524473358059279208480800),(349,13577312602188096708653),(351,139102852391118),(352,2398355975300804952081),(353,16980287694),(354,8560027915310200061991),(355,12819341489),(356,515044717463179285298995593348),(358,968391028141760564),(359,101165002293288),(360,127007888285736),(361,515044718533180521813973803150),(362,1135039063399170237),(364,1085453832127152168),(367,8855446079904816734248),(368,13503521126143398363185),(369,4685981958111478079561),(370,1052357243690982083009507156015),(371,906265805156997957200971833399),(372,67101249760377172994998414),(373,115465919361877773749305422),(374,846777895284269108),(375,569519520833857488646804070550),(376,118206023737455),(377,14093884491595690663998),(379,4665503919507254166315983365726358),(381,1085486271211053192),(382,574473698252265853157117050920),(383,9445818463005751959728),(385,8781695123054638997543),(390,4575296993365510701100),(391,9335137974920638832680),(393,11806479192864682352657),(399,8265109725054836842536),(400,8892344071655152361618),(402,495228912380657396922425835560),(403,574460400068223070638363279400),(404,9445818456958974992544),(405,84122438541352),(406,55617340003327623834951720),(409,8892123368331013423144),(410,9334845229949743407156),(411,119697676230356389423857724),(412,132504104681649),(414,70125113998062017532010536),(415,12987016787980898770969),(416,1445703313504264223),(418,257515709381291294091886362632),(419,1589817399853654021),(420,1135039063399112893),(422,19647369106217581253271556),(423,101715899752500),(424,8215069165220513699564082417418244),(425,103366442385460),(426,10330424396301230874632),(427,101166076821556),(428,103365100077108),(429,846777896022474804),(432,19647332212727234408218646),(436,2292093043198753985496359578574870),(438,4888600504397775294395872809918504),(439,9335137974920773050408),(441,106115288719412),(442,1819489987679600669),(443,101717107744820),(444,72845824128356207287140392),(446,58337681405927364815429672),(447,63473212919793457863615164668113682463),(448,62568921770066171340759190),(449,111225861386500695405223977),(450,38387564173818284277743648),(451,631416521322206814367288270989),(452,381156298366783105651239628124114905145364),(454,1891581668591591450),(456,14294622236),(457,38387195238936259928244256),(458,1736829),(459,4685936918815461416992),(460,59243416400319521383055493),(463,15237582615368918556697),(465,4611978784842451255318),(475,1711436585461194781),(477,4685909887870707163161),(478,2576106202096678062557412181876756),(479,9334921798840124227716),(480,842263300809064500),(481,139100906020916),(482,139104396050469),(483,869297543091298356),(484,1744968),(485,126458132308073),(486,9335137974922450829471),(487,77380587377136756573053073),(488,129757875568680),(489,139099831959604),(490,139100905775156),(491,16979828789),(492,5829743137776577470489),(499,495219540881017904787125174297),(501,16980385985),(503,15101075509),(506,15100018741),(507,9445602263833278414911),(508,8264713364303875072073),(509,77380587593334832353681584),(510,1139543211171651624),(511,106115691372596),(513,3579051196402100281349),(515,28412966809682178847457288),(517,105015642783903),(518,7379346201158623633428),(520,1646645),(522,5152281742740121736583994464714894),(524,695760689052153627779740704793),(525,16980287516),(526,1139527810222923801),(555,1860056471602651158),(565,3837386685925652897799),(567,1062977070039736526),(574,77379554463065167384551569),(576,963883583378350223),(577,1035942826683719814),(582,10330469431197724491796),(583,3468379739159299039239),(601,224306412503116),(611,15827792847988184350732),(617,1044952221337305140),(620,138554573168781),(622,1612345848116158543),(623,7674638256168252850309),(639,38387564205347329960124424),(649,33853243727977340482420752),(650,33853465129440271045066768),(669,8855446084306689687696),(677,1139537709519003701),(681,28412966809682178847457300),(696,4685909891718528106521),(700,99136086532888357612363801),(720,1589840493960421398),(721,138553499222172),(723,12986944728737324965905),(727,1585320401255530527),(738,1947346557761733558664032065798188),(740,140202833862860),(745,240188780329932554224498057238),(747,1540300897656692758),(749,122609976574111),(786,10331077423744959062036),(787,2292184663154700393794776561139737),(794,34155733401252737667211269),(807,111225787599515054718165033),(808,279803768797938281253037219872),(809,309519164669266573278274854934),(810,4132561614353581309996),(815,62870046294216368882516103),(816,1148557009375166637),(833,591805161882311353947127013526),(837,1144046262788145329),(840,1396163716931985415),(858,1139543212379734209),(880,99136086636478846428848196),(899,3210048738393241862152),(900,213856219611140),(901,216055242866692),(902,218254266122244),(904,33854018585804027250196524),(905,222652312633348),(906,3318039),(907,224851335888900),(908,3514711),(909,229253879201812),(911,89464680079549716725309476),(913,11843318661460032880688),(916,111225344864155832655675433),(917,77380587377133459179102368),(922,3547409),(923,216057927548972),(924,959367336615452819),(925,732948758678933967724783665156),(928,6287759921559154397826974975311876),(932,3449113),(934,3514649),(935,3547417),(937,1148557008167411871),(938,3350811),(942,9445881516149313994911),(943,3547421),(944,4685765761687045275670),(947,3252517),(951,13023869716791220813832),(952,3481897),(954,3547433),(955,216060075294796),(957,217707194990636),(958,222657145061452),(959,222105241501740),(961,15385070990219155111948),(962,1720444884026351671),(963,11806479219254303629329),(965,3416373),(968,3547445),(969,111225861386506744732450857),(970,2029313002487754702868),(971,2064437),(974,3547447),(975,9335137974922383712409),(977,345766932328836146454681658844254324269192),(978,7969961827575153287321),(979,72845455265533977341075592),(985,3547457),(988,139104395731121),(994,314470925933311835586848497672),(995,3481929),(998,100615582834820),(999,109960826658825),(1000,217709342736460),(1002,210560637919254),(1005,77380587377133459648798865),(1006,9335137974922451017888),(1008,257515709381291294091886379016),(1009,2793793),(1010,77380661164109754017243289),(1011,76473450484232698465886397),(1014,9445881516149314019487),(1015,38387195094810625283792928),(1016,3579060201952221798408),(1018,11843278096073809510436),(1019,12987016787980630630425),(1026,4612122911576070422557),(1027,106115557081140),(1029,3383655),(1030,1148550410023739551),(1031,3449191),(1035,10330505459994743455761),(1036,7859051652060552429701),(1037,4575283472122610548780),(1038,4685896368825488080928),(1044,3121521),(1046,3481969),(1049,127557644099636),(1050,257515709381282286892631638024),(1051,139101174472878),(1052,3579051193653321211912),(1053,31435650338658765123092488),(1056,106115355779217),(1060,1787959290313760772),(1063,8485894127210310590505),(1067,725163654659670032),(1075,86867928424477),(1079,68010047175509187411091508),(1091,138552828133500),(1095,1540300897387995167),(1104,2892057),(1106,1720444882952577055),(1107,3514697),(1108,12618009843414641926169),(1109,3210026233039891406868),(1110,4827787959666002072814074915397640),(1111,3383639),(1112,31133308234815862091358230),(1113,3383607),(1114,18740379517029239962648584),(1117,38386973823950984403214361),(1118,4685909874125201203225),(1119,3416445),(1120,1396185707164590121),(1122,1720444884228038718),(1123,38386604821521011883319304),(1124,314466088827968227580324397073),(1125,9335137974922383663249),(1126,38387195238940657437827097),(1127,1720444883154198590),(1128,3383679),(1129,596749970605233053198351302801),(1130,122113313990048935858929693),(1131,69824827285535),(1135,106115691282591),(1136,16980295892),(1139,11806488200064071442464),(1140,88517129011230),(1141,1002816059321899812604786917382),(1143,101715093749800),(1144,3579060206902842753046),(1146,38387564200849228897583136),(1147,4219253766397522424581977686638737),(1148,141295700901952),(1149,3416405),(1152,3514721),(1153,2892097),(1156,101715093651496),(1158,122113314206227216806109216),(1159,139104395796644),(1160,176475777458214),(1161,57429843203460139597349006),(1165,1445725306958438462),(1167,15200626076827186176032),(1168,3320765255823988736044),(1170,49185168203596018723410627093334376484),(1171,968384434159108228),(1172,29319919473864323361013792),(1173,67102135271649454511538321),(1174,1139511321576022068),(1175,1139527816062410804),(1177,1013428127148482695),(1180,77380661308242536426627225),(1181,227055460081686),(1182,194070111248406),(1183,4685909891720205828118),(1185,4685765761687045324832),(1186,689131017068421252),(1189,118761551200389),(1191,1396185707835744294),(1192,2629929),(1194,5152286701149998147341654684778638),(1196,10330361346456203501573),(1197,11806208965891655467037),(1198,15839592485),(1199,3449175),(1200,4685968444013859758102),(1201,4685981958111276752969),(1202,3449161),(1203,2892105),(1204,31435650338658765257310216),(1205,257520848090832965900962103304),(1206,623994625845537117522585813128),(1207,15237582618668124790857),(1210,3320792278522472734724),(1211,1135039063063625924),(1213,139100905914420),(1214,3449129),(1215,1837530776884428881),(1217,1540300898059345990),(1218,12581147876616525348872),(1219,314467903397401870129397424169),(1220,911223011752229737491532685329),(1223,3320765255824928448516),(1225,34155733401262084925653017),(1226,3579091724402914983968),(1227,1585329197751541792),(1229,122113314206227216470376477),(1230,6490650874821122007319212233850909),(1232,38388006751547118584045593),(1233,99135717629532080812924953),(1237,29319919442325929816432660),(1238,8437762191633267924724018636333078),(1241,4685968447862754230310),(1243,13208440776058034905161),(1247,2576145826757475129042745399255088),(1248,34156139369260888378179616),(1249,1445725303736819750),(1250,54500457437969413382471615938684330054),(1253,6973441252752705765408),(1254,58492522465413235592690020433908727837),(1256,3579028655863706583048),(1257,139103791587492),(1258,11437553313091718209561),(1259,84628017354219986402648089),(1260,3800421132487614603286),(1261,257506036793989633953746829320),(1262,62569327548896197049720968),(1263,1585320401456832537),(1264,10330424401798990340103),(1266,19647332235236435579535368),(1268,11437274089914821238809),(1272,2064596),(1274,227059285286982),(1276,72845455256526777952116878),(1277,716158662482231443),(1278,1585320400316342304),(1279,176478126473248),(1280,279805582297442755326731616278),(1282,4868332964281059952614886513688712),(1286,11806353092076122742801),(1287,100615582687284),(1289,13614165527149926465544),(1290,11806479192864883712025),(1299,110510112833552),(1300,89464532510094128935411720),(1301,1153060604707446836),(1306,4685909887870237401113),(1307,1499222),(1308,139104395730996),(1310,77380587593328783966003360),(1311,1860043275114045481),(1315,1049457474728665236),(1316,19647295278696244109811718),(1317,9334881253798960111668),(1318,111225344864159681416372293),(1319,1787969185918369801),(1321,106115691372716),(1323,140754468872380),(1326,10330505474288394600455),(1329,8892344059559383654452),(1330,8892344059559316553780),(1333,62871559003799304453374097),(1334,959370085729984564),(1337,129756667355188),(1338,141304224686144),(1340,15200585531234789654536),(1341,71939277553794800009076881),(1343,954848893111279751),(1348,968391031027605556),(1349,31133308234798268361678855),(1351,11806425149670160670752),(1353,968376734893375635),(1354,968361341596360756),(1355,139653479407679),(1357,106115355779088),(1358,572010485298741280),(1359,572010485097414688),(1360,1396149973036507155),(1361,1761334),(1362,1585336894333083680),(1363,117108257235078),(1364,14093884489946423025695),(1366,1153060607123636412),(1367,1823973793681547270),(1369,62871559003799854209179781),(1373,1585329197751574560),(1374,869283249304879120),(1377,4685909879623765975069),(1378,1761406),(1379,210015244132399),(1380,1148557009039663292),(1383,9335137974922853679264),(1384,1139516819603882036),(1385,99135754491495030974652441),(1386,14094897809208430420000),(1387,11806488233050628382752),(1388,25389360799404313821626372),(1391,257506036793989630105254789128),(1394,4888600521324470866560491344502919),(1397,1819489987478298665),(1398,255041944922882352690147565590),(1399,119860794851527),(1400,31435650401713008532815880),(1401,11843278096073809510408),(1403,85770296107069),(1404,257513593355211053671976845329),(1407,10921224649951181832200),(1408,2089062),(1409,4685968444013859553312),(1410,16980230301),(1411,7969961825925885845636),(1413,1736757),(1414,4686035998006323879967),(1415,959372835784204340),(1416,89464311009554755215458329),(1417,77380144655278989489987729),(1418,132505782591689),(1419,2398355975300804935697),(1420,1824027674583752780),(1421,1783495277937418316),(1422,2109551357672841624852033526038545),(1426,8855446076609772716231),(1427,981902929958609095),(1429,117107988676660),(1430,279807698323500492044639010848),(1434,2576123542324171682469133957726216),(1436,38387564200831634563792928),(1437,572017632325910560),(1438,4685981958111478136864),(1440,4685968444011913281567),(1441,12618144960200965808201),(1442,1950163646374445088),(1444,139104396042404),(1446,1585329197751713865),(1447,12986944728737324933137),(1448,1585320401457127453),(1449,12986944728737593425937),(1450,8377090783557078043452415968731206),(1451,1139511871331835956),(1452,108202919607636518232317959),(1455,140754468438189),(1457,1860043277261791305),(1461,65288783377165563873861684),(1464,61147023387114284788241597892563255342),(1468,180758892994059742028555821076),(1471,132506654711860),(1473,117110337478708),(1476,124825649627337669183201321),(1477,314470925933311835585707712529),(1478,227054990180374),(1479,1265559328208117785),(1481,15200585535083281694728),(1483,436899197472735254),(1485,3579051193653321211926),(1486,1585320400517308441),(1488,10330613566177009647636),(1491,1531270607113789465),(1494,77380661294709194334920854),(1498,65289927228437564365152404),(1500,1824004580007124998),(1501,9445881516149314142367),(1502,140204712665261),(1503,139104396050596),(1506,572008833883758614),(1508,8301967165713808564359),(1510,2398355985748178763798),(1511,69825498456095),(1512,1585336894332592153),(1513,11806208975237504294929),(1514,14093884491596093202487),(1517,11806353092075787255839),(1518,10330613570575056158737),(1519,3800421130838347161622),(1520,14093884482798926438455),(1527,2064469),(1531,1396185707835744278),(1532,1736791),(1533,111225344864159680946511889),(1535,11806479192864413949969),(1536,15680241429891399680048),(1537,118761551241349),(1538,1720444884026400823),(1543,11806353092076257116189),(1546,28412966877247718599942169),(1550,4612172442924493283345),(1554,7637744768020833730696),(1558,77077913128300693647663156),(1560,38386715538020300621275180),(1562,279805582297411222430007156758),(1564,3800358072195683131399),(1565,12986944728737324982289),(1567,1076479072627450006),(1570,31133418915280303409061913),(1571,34155991763769906499420168),(1572,572010483352567839),(1574,3578997148808256847889),(1575,4685968447312595968073),(1577,1337638912679927846),(1583,12987016787982039621649),(1584,4685981958661636341798),(1585,103366441467941),(1586,1585320400047841297),(1588,14295875741),(1591,8191327264458080379030),(1592,140204713058492),(1593,8560262140434176311432),(1594,4685909891719199383577),(1595,4685909895568496771104),(1597,10921089541962360733732),(1598,1153060609002578077),(1599,77380144799411771630887057),(1602,1860056472676524094),(1603,84628017435285879810891796),(1605,194069641347094),(1610,38387564200849227957911584),(1611,1139511871331786804),(1613,999917878961823879),(1614,999917878961578119),(1615,42207877518690417524345286283314208908),(1617,72846562295392469364818062),(1619,119311306506264),(1623,1585336894332985417),(1624,3320765255821304053764),(1625,222854899623069639660422750229),(1627,170437120548886),(1628,38386973733878991050555409),(1630,38387564205356125113475113),(1632,11806488200064608370720),(1633,314470925933248780793347907609),(1634,945824577541333385855246123084),(1635,15237479035874883067945),(1638,15101239502),(1640,37783101318059662709833774),(1642,1540282755446136851),(1643,77077913344504815265505433),(1644,12986944724889437282336),(1646,1445712111543705673),(1647,37782252628212986168188974),(1648,123622995615123214654767129),(1650,89464347903039054343864345),(1651,127007083233413),(1652,1585336894333050960),(1653,38387453349227657217417241),(1654,12987079847173117632585),(1656,1002816058657857559997156835332),(1657,1499238),(1659,34155733401243940500439048),(1660,126457260597391),(1661,96718751551107551914565649),(1662,1720444883556900943),(1663,1720444884026400827),(1664,99135754491495030840434713),(1665,96718677764131257546252317),(1666,1842020078028251140),(1667,4685981958109330333737),(1668,38387453524891682654838825),(1669,14647106647829904506884),(1671,1819524072808636460),(1673,38386973832963681350393873),(1675,15975452393708987047968),(1676,96718751479049958212427805),(1678,436899197473046560),(1679,12986944728737727979552),(1681,1000345016090395721732169203716),(1684,812120101421570639296444309529),(1686,1720444882952609847),(1687,59847953106111429574983815),(1688,139101174472756),(1690,38387453524891682856165417),(1697,7637807818416556556438),(1703,1819489987813892140),(1706,855785096552194183),(1707,132506654638189),(1709,1265580219130290208),(1710,1499262),(1712,14462598659850004193286),(1713,12617996332615961337863),(1714,1860056472474886199),(1715,633902377990552182424838856854),(1716,123710025072799),(1717,67102504287595721525436558),(1721,1860087257726902345),(1722,7139687984254038376057949189619716),(1724,4169401032363879858193),(1725,2576175538829759688598220207218732),(1726,68010047175525681025196180),(1727,85772108210197),(1728,623994323909180582197724250245),(1729,106115556941876),(1734,87421443301508),(1735,123709689569425),(1737,31435871731111196889497625),(1738,436896996973273119),(1744,91819019935876),(1754,31133049917338538226163732),(1758,1589827299619561545),(1759,1585329197751148561),(1760,1085491219885859020),(1765,62871780364728738858016904),(1769,1892406),(1771,16980385998),(1774,1892478),(1778,99135754568056224505733137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec458d890113f9 0x2f3420f89951092 0x225a150c3e50436 0x162c1c442dd8b3a) (w 0x86c45d815310ea 0x2b1435b88970212 0x224443f8119110a 0xb7c01a8aa31102)) (q (w 0x2c2a01ac865063e 0xb7c01a8109806e 0x340868880806b 0x2194436820f0202) (w 0x46444a80351122 0x5b409e410d9616 0x21fc11583cd051a 0x2f4420c8a7510ea))) (q (q (w 0x1ae44048899112e 0x6142d4874f0d7e 0x2204206806d1356 0x2244107810d006a) (w 0x21b400688650202 0x4364fe8654806b 0xd658581190069 0x4662ad847d1999)) (q (w 0xd63cb80930069 0x21f4468866b1551 0x1b0c36387fd1126 0x1afc44c85bb0be6) (w 0x2ed443a8125112a 0x22146538029154e 0x142c43f81730a8e 0xd447788951102)))) (q (q (q (w 0x1ca2014c8910d76 0x18cc335826b1426 0x4f63d282c2824b 0xf6c09e855705dd) (w 0x1b0c449866b1a12 0x2254319815f044e 0x5cc4428ca71102 0x31da09ec547006a)) (q (w 0x21d42dd83f303fe 0x2244440850b027a 0xe0a09ecaa3112a 0x4f2043c8c1010e) (w 0x21b40148ac50d76 0x31ca014c79710fe 0x1044014413d88a2 0x22441348ac48053))) (q (q (w 0x1b0c014886d112a 0x4f602f813c8053 0x225a0a9c1d704f5 0xa4049c6b90126) (w 0x156409486b08053 0x196402682ff187e 0x166425d8c030f72 0x21fc0148a750b0e)) (q (w 0xd40b98885194e 0x35a0afc7970a8e 0x65c13d8837005a 0x22c3958acf0886) (w 0x57a016c1d9047a 0xf141a540d78d76 0xea468c87ab0f16 0x3ec085874082bf))))) (q (q (q (q (w 0x3ec0f0815e81f7 0x250c3d482711166 0x226456183e51a32 0xd40b985470d7e) (w 0x21b410a83a90052 0xa43f788988053 0xea435c88970d7e 0xa606b886d042a)) (q (w 0x224c01480931121 0x492014c6c31546 0xa201ac06b0636 0xdfa014c79707ae) (w 0x234448088cf16a6 0x2d043d487b10ce6 0x16ec104831717a6 0x20b44c4409387d2))) (q (q (w 0x2004401877512ca 0x1e143bf40d79012 0x57e1078cf681f7 0x55418482671425) (w 0x99c563829682ab 0x8264c2853e82db 0xa0211ec1170011 0x2242133c2790516)) (q (w 0x29c5aa426987de 0x29e231866b1016 0x152c1f583f91125 0xad2138c0291116) (w 0x9c41e4428b8362 0xa444b88e110fe 0x31a138c899112a 0x1ecc38c818b055a)))) (q (q (q (w 0x343c40a8813056e 0xa444588c5136e 0x9641cc428d90ca 0x5a40b2812b08b6) (w 0x24aa095c73902e2 0x217a095c12b0312 0x33fc0378b8b051a 0x170c43a82710cd6)) (q (w 0x22044b185bf0efa 0x152c449889510ca 0x2264014888b112e 0xaa409580c682d3) (w 0x21343d989650316 0x16a4231816910a6 0x23841e5801110fa 0x1df42e1887504e2))) (q (q (w 0x219444089630b7e 0x225c2a58893112a 0x4ae44c80291116 0x28a449589f50ed9) (w 0x6bc3c980c7056e 0x217c3d6882b0316 0x1b418c87c504da 0x16fc2d484630032)) (q (w 0x23841e5801110fa 0x22044b185c310ea 0x225c2a5889310ca 0x1df409580291116) (w 0x22044b185bf04e2 0x225c2a58893112a 0x4644c80291116 0x229c4138a4d0dc1)))))) (q (q (q (q (q (w 0x188428288131016 0xf2c231866b0022 0x152c449888111c2 0x222c44a8899112e) (w 0x225c470800d0052 0x258c1e440118052 0x238444980110b7a 0x226444a88970a96)) (q (w 0xda2008c0291116 0xc240a383f104ca 0x4635c80108257 0x21f443a81f10fb5) (w 0x1d3c45789d71152 0x20243fe87cf00da 0x83c285899712d2 0xf2c436889108c6))) (q (q (w 0x23842ce83eb1126 0x222c44b88f90a96 0x21fc00886d7112a 0x1ae443280291102) (w 0x36444541698822 0x322c3fb418b8052 0x51c449888108c6 0x222c432816910fa)) (q (w 0x340c588950052 0x1ae4014889711c2 0x4602780110d82 0x2fe20b4c7230849) (w 0x46014888b0022 0x6be01485531115 0x16cc44c880d057d 0x161c080820f035e)))) (q (q (q (w 0xfac2ce889110da 0x4443280291116 0x2dc14541af90fe 0x137c0b280091a86) (w 0x2de29080bd13f2 0x224c23181af0f2d 0x6be44080291116 0x7c65ee88a1169d)) (q (w 0x6be585818b035d 0x1e5c0ec8a7504a1 0x21f420081350022 0x21fc43281af028e) (w 0xb0a128c0291116 0x196442f8b130fce 0x83c1a284fb0a1a 0x29d42ce886d0202))) (q (q (w 0x51c43e84010022 0x222c231887f035e 0x18c4432806d0052 0x1e5c440889304a2) (w 0x2c2c43f82690316 0x42608480108317 0x13f4658418b8316 0x17bc0d381a30986)) (q (w 0x225c1da81d103a6 0x5f402d806307fa 0x50443f80110202 0x21d42da88650406) (w 0xe44014888b0316 0x1ff400c8c45110a 0x1fcc457874f0ebe 0x16d44328893054a))))) (q (q (q (q (w 0x2204445818b10ea 0xa444580d90052 0x4460a82128203 0x21d42da88650406) (w 0x404014888b0316 0x441fa88908023 0x16cc6de85f08023 0x51c43e8d5d0436)) (q (w 0x2194440801115da 0x225a008c0291116 0xde43e74101829e 0x1ae4080414f80aa) (w 0x224c448801110da 0xa444580d90052 0x1ae4014889701da 0xa401b88e08023))) (q (q (w 0x46084801081b3 0xa4445893f1131 0x10f2076c8810a16 0x89c20481d5106e) (w 0x2c02084c6ed0fca 0x5f60848875186a 0x21fc00888ef01da 0x2204014888b112e)) (q (w 0x21f44ec8b008317 0xa444588810d82 0x3b60c580ed0347 0x96c0c5c3bf0569) (w 0xb4431489d304ae 0x9d40cb41a783d2 0xb440d386291b1a 0x22520d3c22703d2)))) (q (q (q (w 0x42443a40ed81da 0x6be2d985b51132 0x21b20e8c7cd032d 0x84e2ce810910ce) (w 0x18a408a825b0011 0x45616881e9034e 0x238408a866912c1 0x224c0088897035e)) (q (w 0x2254014888b05c6 0x25542788480834f 0x94c46f81a704a3 0x17ac0f482d11b1a) (w 0x2264171889303ee 0x4444b88e10426 0x220444a80291116 0x4443f80ed11de))) (q (q (w 0x21d40ff841a834f 0xa444b88e1034e 0x1ff467640ed81da 0x69e014888b08ae) (w 0x224c6ee88951102 0xa4445888113b2 0xb8c67940ed81da 0x21f436082599132)) (q (w 0x2254014888b01da 0x225c470800d1102 0xff443f40ed8052 0xfea134c02911c2) (w 0x9c63dc86590c6e 0x238445882759126 0xa2e44080291116 0x21d442f893d1875))))))) (q (q (q (q (q (q (w 0xa2c43e879f1196 0x222c2d980111102 0x68a06cc0d90052 0x9a406c8899006e) (w 0x225c47080ed14ea 0x2c201bc87f0052 0xda06cc2270466 0x2f7c43e40378d72)) (q (w 0x222c44986c108c6 0xd0c0f140ed8052 0x21f43fe8c3b10be 0x118c0038bdf115e) (w 0x222c2da88810022 0x2e4a0d1c6f10052 0x78e231863116c6 0x42443a814b038d))) (q (q (w 0x75441b4109912e 0x11ba145c43d0882 0x1a140f981eb0afe 0x7ae41b86cf0602) (w 0x1a2c27b84f303e5 0x45414581eb0872 0x7a412988df04a2 0x21d408ac22711c2)) (q (w 0x226417188930296 0x225c4458109112a 0xa400885eb026a 0xcac0cb41eb9102) (w 0x224c0f58dd284a3 0x2264440889505c6 0xa444580110212 0x30ec6b987fc83d7)))) (q (q (q (w 0xb40a5885f10fa 0x29d41b7830f10ea 0x21fc44b81af03d6 0x444778037026a) (w 0x1ae4014888b1102 0x35c62f402d8822 0x222c2d988810c66 0xa0c16140d78052)) (q (w 0x6be113889711c2 0x10dc36a864b137d 0x225c0d783050862 0x222c44c86330a16) (w 0x1b520d7c881112a 0x10ac1618c2505ae 0x6bc21688df084e 0x4d443680d710be))) (q (q (w 0x52c43a8227005a 0x21fc01b837b10fa 0x226444b88e10022 0x167444a80291116) (w 0x35e014889711c2 0x6be2a2844515e1 0x35c02a81950322 0x238400888990b66)) (q (w 0x142c014888b112e 0xb444088950c66 0x2ef43a98d6681af 0x4d406b81eb8dda) (w 0x21f40a58875044e 0x4443f803706f6 0xa4445889711c2 0x1ff45b1827481af))))) (q (q (q (q (w 0xa4445889711c2 0x14846e542539102 0xa0e1a188e10586 0x118c5b1844514f1) (w 0xfec44985450c56 0x6540c8865904e2 0x217c1a1828300aa 0x22642d982530b4e)) (q (w 0x222c4408011044e 0x225c470859d10da 0x203416141918052 0x21d406b8a750322) (w 0x21fc1bd887d0296 0x225c47080370022 0x238400680291116 0x64635c8029112e))) (q (q (w 0x656286806b03c5 0x1b7c0cb835f18f5 0x34b40b0834b01ea 0x1e743ba879111a2) (w 0x21c5a688090ffa 0x18cc0c881350b66 0x89c0a4802d1102 0x222c01b814b10ea)) (q (w 0x78e008887f0052 0x89c0f181eb1131 0x44445814b10ea 0x225401b813510fe) (w 0x78e014889711c2 0x220444a82591115 0x1b0412cc02904a7 0x78e35c81e310fa)))) (q (q (q (w 0x89c138c3cd0f2d 0x222c0a588750022 0x18c44b542838052 0x1434679828b88c6) (w 0x232c0fb885f00d6 0x16cc43f88970fba 0x4435c828d9132 0x21f4014888b1102)) (q (w 0xb40c881e30506 0x21f4360887f006e 0xdc43f81e30506 0x2252016c4110322) (w 0xde4408899034e 0x58438980650529 0x20b469682bb0efe 0x200c3ce877511a2))) (q (q (w 0x16cc67688090ffa 0x52404386330a16 0x225401b8087829a 0x222c44c8881005a) (w 0xdec43e88ef0052 0x213a01bc01110fe 0x2c4c29083db0d6a 0x9d20a4c0291116)) (q (w 0xb0c0a4885f032a 0x16cc016839d14ea 0x21d44408019110a 0x23bc1bd887d11ae) (w 0x21fc014888b1132 0x2fa01bc0370022 0xdc3cb40bf91be 0xa422b888a806f)))))) (q (q (q (q (q (w 0x52409a81148293 0x1ff4457888f10ea 0x21fc1718893006e 0x225467680110bd6) (w 0xa444588991102 0xdb467441158f2e 0x22141da886d0b12 0xf6c36f88511202)) (q (w 0x441ae80d90872 0xb41ce887f03b2 0x9a444b85b3006e 0x22644408019022a) (w 0x7b20a4c0291116 0x217c13188930116 0x52c61d836b000e 0x257c480814910ea))) (q (q (w 0x214c42688510f3a 0x36421c83db0dbe 0x441ae811503b2 0x2204016839d10fe) (w 0xa444588990b66 0xf6c54e4007806e 0x29d401e843b03ee 0x21fc0ec85b3112e)) (q (w 0x22c00181d0807b 0x221461d812110be 0x21d442886bb1202 0xf6c2008a530dbe) (w 0xed4436823306fa 0x21f412981d9007a 0xe7443f8011000e 0x22642d98881005a)))) (q (q (q (w 0xe01b80291116 0xb467680870b41 0xc44c80291116 0x89c13888951102) (w 0x21fc00888d710ea 0xdc014888b1132 0x1c12c887c800f 0x1ae41468880807b)) (q (w 0xc003887d007a 0xa44458011006e 0x7ac09a80ec8007 0x238400882270d7a) (w 0xc240c640078052 0x7fc45889c1165a 0x1c43a85b50296 0x84c0be40078c66))) (q (q (w 0x35c00388970212 0x220400888950a16 0x136c4458ac90c96 0x167443683b3074a) (w 0x23e455686c110fa 0x2384016839d0dae 0xc43f88970052 0x224c0a581a2800f)) (q (w 0x203435e826910ea 0x2ab4360887d000e 0x222c44b88f911c2 0xb41ce887f0052) (w 0x104435c80030dae 0x1e2d980c28007 0x222c003810110d9 0x1ae444c80030052))))) (q (q (q (q (w 0x1c129887c800f 0x3374607402d8052 0x2d455340378b66 0x89404580df032e) (w 0x17d4182885f09f6 0x1ea43fe842100b2 0x220444c85b316c6 0x22c5538196807b)) (q (w 0x1ff402c885f044a 0xf6c1b8827716c6 0x5743628893007a 0x2b0c00c8875110a) (w 0x16cc00182150752 0xa444588811132 0x44003887d0482 0x87c39c8250807b))) (q (q (w 0x21e090824102ba 0x21c43a8b0d05b9 0x22640018019110a 0x1c43e80291116) (w 0xf601e886d0022 0x21e035850d0515 0xa4445896f1101 0x3364259408b9132)) (q (w 0x1ff403c89fd154a 0x2832061c2150f52 0x331202cc0591206 0x16cc4fe8aa519b2) (w 0x35e06188d1042a 0x16cc17584611305 0x22bc4688079104a 0x22c06b88090f66)))) (q (q (q (w 0xf4016868f0186 0x226400182151102 0x251203cc0291116 0x25b4634407f80fe) (w 0x30e20787a28117 0x244a045c5eb0115 0x102c15a80b50362 0x22c05080a50012)) (q (w 0x1ce403f80c30b3a 0x215c0ae8019110a 0x312402c887510be 0x21f444c85b30022) (w 0xa44458881000e 0xc01e802d0bd6 0x402003c07910da 0xa400180070756))) (q (q (w 0x21a003c07910da 0x1044003402d843a 0x2eec5a28808800f 0xf637482c318ca) (w 0x10943d889010381 0x1c01e8895063a 0x220400183a9042a 0x9cc16140598f2e)) (q (w 0xf6c4ff841e80f3 0x85444a850b00f2 0x4401285a90752 0x64442805910be) (w 0xa444588810006 0x1e61698660804b 0xb0c3ae8521017a 0x9410286e90b32)))))))) (q (q (q (q (q (q (q (w 0x217c11281c3000e 0x222c00c888500b2 0x23da012c0110052 0x943cb40598a42) (w 0xd2c00b81d2804b 0x1c4c3bd810b0ece 0x358c1f083dd062a 0x2434607842519aa)) (q (w 0x1ecc3c8875f115e 0x142c2fa88090ffa 0x2eea00bc3a9042a 0x1ba4161899507b6) (w 0x5c043c8950f2e 0xea410a8007004a 0xc43e8019110a 0x5e014888b1102))) (q (q (w 0x207c124871f05cd 0x1ca44fe87771036 0x22cc4be882d1202 0x1ebc3d8880502d2) (w 0xc6431987a90f5a 0xea410a850b151e 0x2f419d8078804b 0xb0c112875d0a42)) (q (w 0x1ba42cc803d10be 0x9444a8797110a 0x1b5c00885ab0b62 0xea410a81c3000e) (w 0x222c440887d0032 0x4600180170052 0x5c0088651010d 0x22040038019110a)))) (q (q (q (w 0xea410a80291116 0x4600386c10006 0x4443a80ab038d 0xa44458003000e) (w 0xc1eb886c8007 0x13c585800d0f2e 0xa44458019110a 0x16342c08dc08007)) (q (w 0x12a003c56919ae 0x312006c63108c6 0x172463f401183fa 0x5e37785690b1a) (w 0x25a2012c51b0975 0x9b43d640298a06 0x5042e18406807b 0x29464f86ac8097))) (q (q (w 0x13e157833b0cba 0x126203cc8490ea1 0x21e4ba87d11a16 0x1a603482190309) (w 0x16ec2d789fd06fd 0x1df2045ccfd0406 0x27f45528b191a3e 0x1b2a055c215014b)) (q (w 0x30e2818495098a 0x9206bc5e10325 0x1dc02040258a4e 0x944208ab30012) (w 0x102c1c082b48083 0x1de05e852113f2 0x2ba06cc1e1177d 0x234c20a40af8006))))) (q (q (q (q (w 0xc093823881bf 0xc143fa8bda81db 0x291c42f85210d5e 0xe841ac8093048e) (w 0x9ac4a1839d075a 0xc10a88810c62 0x2cd402e81508127 0x291c357830506c2)) (q (w 0xe741ba83590e2a 0xc1f2863104d6 0x2a4c15a82db1286 0x45c241800901c6) (w 0x8540498875160e 0x224c440826b0a8e 0x21f461f83d310fe 0x1afc4368899009a))) (q (q (w 0xac09381730cb2 0x3b42ce820700f6 0x157c16682c30d86 0xf9459c405d8006) (w 0x21f402e88950632 0x21fc2ce886d042a 0x3b42c788910056 0x1afc44c86c31126)) (q (w 0x17644b86c70006 0x202438887b311cd 0x17c426d83ad0742 0x85416189951606) (w 0x1a3c2d9859d10da 0x1ec440898707ca 0x1540ef409381da 0x8945b181970eda)))) (q (q (q (w 0xddc01b83e910ea 0x217c3188a0f0f9a 0x16cc3628893005a 0x21b41ce80378006) (w 0x24c43e892d053e 0x3b403d81271102 0x85449440938006 0x1674449886d152e)) (q (w 0x225418c850b05c6 0x1b5c076807b1102 0x21d2049c0930b66 0x25ec1618d950fda) (w 0x1b043748c7110fa 0x38e00180931132 0x1c7a080ca731b19 0x1dd4211895b069a))) (q (q (w 0x8542fb88090f66 0x34032859d10da 0x2204076850b0632 0x21f4071889500f6) (w 0xc04988990d82 0x222c04988991602 0x225c02e887f0262 0x12b202ec0030056)) (q (w 0x157402f847900fa 0x196001845302d6 0x1f6698820106a5 0x85c12a80750665) (w 0xc1ac40758006 0xb0c2a081168127 0xc08d812f0012 0x4260018a3881c7)))))) (q (q (q (q (q (w 0x2252085c05d10c9 0x366001823701b2 0x38e00180e306b1 0x21d4071839d1325) (w 0x38e28583e50776 0x38a08ac12f1295 0x21fc363887d046e 0x220444b810b01b2)) (q (w 0x1f4562800300ca 0x4c40018237112e 0x29244a140e3912e 0xc1c1ad824703ea) (w 0x22d40a18631166a 0x1b41f2821b04d6 0x318c0fa41218006 0xc10d812101ea))) (q (q (w 0x34644a881768243 0x21b4090839d077a 0xf9414488b5125e 0x1b402e835d04d6) (w 0x2264085887f0436 0x1b0c44986310d7e 0x38c01d8881112e 0x2742085caa30006)) (q (w 0x486285806d0436 0x42e44b810b0261 0x1db455788d101f5 0x33da07dcb1103ea) (w 0x3ec123835901ea 0x9ac188862708ce 0x5543358d31024a 0x21b403686330a16)))) (q (q (q (w 0x42444a88930b3a 0xec44083eb1122 0x38c085805d10ca 0x224420e8003112e) (w 0x2194363887d07d6 0x1b0c44b810b00ba 0xc9c00440e3958a 0x25ec1e1811b042e)) (q (w 0x6d416781e11706 0xb8c43e88950496 0x8dc01d8881119a 0xe7c48f40fb8006) (w 0x1b145a4887d112a 0x16cc10d80fb1126 0xc11b803b1102 0x222c02e88650262))) (q (q (w 0x66a07dc89701c6 0x1ba463883fb0786 0x42e001865903c2 0x11143fb89670dc1) (w 0xec440850b0a8a 0x51c07e41418006 0x50407a81c70436 0x220408588950a16)) (q (w 0x15d458080030076 0x174432803b0bd6 0x226444b80e31116 0x4c4001887f01f6) (w 0x343c40e40fb912e 0x239c0c288eb1492 0x20243d9874f12b6 0x16cc24780d10be2))))) (q (q (q (q (w 0x2c02085c21b00da 0x1b0443e814182ea 0x21b408581499132 0xc01d88810b3a) (w 0x38c445805d10ca 0x4c407d887f112e 0x83c07e40fb912e 0x21b407a850b028e)) (q (w 0x16741ad889510fa 0x8dc10083fd036a 0x2244698803b1102 0x374a098c00307d6) (w 0xb8c2e98893028e 0x5240a5c50b0b66 0x22542ce886d041e 0xfac44881310212))) (q (q (w 0xec440888b01f6 0x38c02e8865112e 0xf0c52b405d8006 0x90c19240e38006) (w 0x20cc13c82670502 0x7840ec86fb0652 0x3b403282370d86 0x2192032c0030402)) (q (w 0xf0415a40fb81da 0x52601588648263 0x3cc10e807f10bd 0x7740ed87ef0332) (w 0x157c0938359073a 0xec40c7414d8006 0x1aac0948c6e82a3 0x31a40a68a470c1a)))) (q (q (q (w 0x26cc334815110da 0x1b0c449826b0c62 0x1ec0938881009a 0x157c1668a8907ca) (w 0x3aa094c00300ba 0x220444a8633197a 0x3ec445807b0252 0x1b2436b85eb0e02)) (q (w 0x21d2094c87f00ba 0x8440fe885f01be 0x22541d887ef03ee 0x32f44368aef19f2) (w 0x16442c085590c62 0x2244082804d1126 0x81c16686c31102 0x1ec36b835d0abe))) (q (q (w 0x3ec445800300ba 0x33a06fc87f0252 0x6cc3d380cf8342 0x89417484150352) (w 0xc12f8818820b 0x11fc181894e8253 0x18dc1ae8c690d06 0x1fc0948009044a)) (q (w 0x536001812713f6 0x21b40a68ced1129 0x24044c38b511126 0x21d442f81350f3a) (w 0x2f1442988511102 0x16cc1f28be11a26 0x53643f807b11ae 0x328c3f780bd01e1))))))) (q (q (q (q (q (q (w 0x21d46b48bc9090a 0x164443683b10022 0x151c4498d350cd2 0x355a078c5810976) (w 0xc5c58e8c1d048e 0x4020aac3b10422 0x16446984150d4e 0x18140aa885f017a)) (q (w 0x4443a82291ad2 0x2dfc2c8886d0762 0x17436b835d01e2 0x147403d888107ca) (w 0x15a42c685810976 0x3c6001814d1122 0x192c0cc8a73012d 0xc5c3b08c1d026a))) (q (q (w 0x1ec09380c90422 0x25e001805d0762 0x16435381010351 0x181404b885f017a) (w 0x21d41148d691792 0x164443683b10022 0x3c4318889316fe 0x1b5c1ae805d0a3a)) (q (w 0x15a42c685810976 0x1ec440814d1122 0x25c42f40598006 0x35a45e486051b1e) (w 0xec400888750452 0x16437f859110da 0x12ec02e86d70d92 0x22442b4858d0b02)))) (q (q (q (w 0x3ec06f887f029a 0x46001814910ca 0x7a41e883490c25 0xc11b805d0d92) (w 0x9ec0ea880680b3 0xc64e8c9b06a6 0x1cc0678158812f 0x27c6c689fb0012)) (q (w 0x162410f8127185a 0x116c6c040738006 0x32635f888a813f 0x21b2067cd951121) (w 0x5c2c888951a06 0xac43f8bd310be 0x22641f183410006 0x174015887f019e))) (q (q (w 0xc5c00640178006 0x303a067c50d00d6 0x331a06fc26b1222 0x2482078c4630c62) (w 0x20f43e0895b0186 0xf841ee80f10f52 0x6e468e85b101be 0x1cc43683b1042a)) (q (w 0x18c423180cf10be 0xc015887f1132 0x30e001883280e7 0x220402e80731601) (w 0x224400b88751132 0x2c94697407380f6 0xe1c142865f0b36 0x178c63440df975a))))) (q (q (q (q (w 0x36344fd800901be 0x3442f80550252 0x49c1ae8619019e 0x21b410f86c90e0a) (w 0x1ec440850b100a 0x225418c805d1122 0x2c04001802b10fe 0x5c43a889900e6)) (q (w 0x1e1c0358af2801b 0x27a039c3190c66 0x6946c6818704be 0x2f449c84f90dca) (w 0x1cc42f8d8f16d6 0x1864135829b090a 0x1ec440805d0d92 0x35a42b4802b10fe))) (q (q (w 0x2f244368007112a 0x49c2c684bb0b22 0x3458080030b02 0x3242a3801710ea) (w 0x219400880ed1132 0x116c0408398800f 0x13c15a80750012 0x4b454a83c10442)) (q (w 0x3600181e1046e 0x4625980ff0e2d 0x38200bc11b06ad 0xd5a027c0030402) (w 0x452039c0031656 0x6c41d40758006 0x1f3c286806915b2 0x4fc43a800d10be)))) (q (q (q (w 0x30e443686d70a7a 0x1b0c44988810436 0x1ee00180070076 0x2404429808b10e9) (w 0x1e6c3ce83af001a 0xe8c5fb8bcd0f9e 0xec440807b0306 0x17436b86c31126)) (q (w 0x21b41f280070436 0x27f466f407b8006 0xb94040c8cf083e 0x202c46887b11012) (w 0x1d2c3a6874f1166 0xe5c1f2807b0e8a 0x220436188930436 0xc01d800700ba))) (q (q (w 0xc2c39b8d6080f7 0x330456b8313002a 0x301200ac7b30e6a 0x1f2c42984970c36) (w 0x1a456c801b002a 0x3442f87cf0a1a 0x14f409f814310ea 0x224c10d83970dae)) (q (w 0x1c02e88810d86 0xc03d886d0076 0x124c00683d8802b 0xec00388810f9e) (w 0x3600186d70d86 0x1c10d80150305 0x36436807b001a 0x1ec4404827d0101)))))) (q (q (q (q (q (w 0x1d143a6874f11a2 0x3fc1504015872e 0x5400683b1077a 0x105c10d83e50e02) (w 0xec00388810d92 0x17436b86c31126 0x252006c0031122 0xbe40b385db1ad6)) (q (w 0x2c41598405037e 0x99c13c88330502 0x21fc100804f03b2 0x22440b9835d001a) (w 0x784153803b000e 0x3600186c3046e 0x1543e782050665 0x3456240698006))) (q (q (w 0x345c037400d912a 0x231432685ad10a6 0x224c1268b3911ea 0x1b0c28583850136) (w 0x2204006805d07ca 0x1c448821b0076 0x35ea037cac50006 0x33f446286990b5a)) (q (w 0xedc562866b11ea 0x200c45f88d1105a 0x83c5ce87ff0ffa 0x1b0c436809b1126) (w 0x142c037887f009e 0x1c02e8891001a 0xc01d8881046e 0x184432586ca801b)))) (q (q (q (w 0x107c3d588bf00ba 0x31c11b81e107ca 0x21fc1d8800702e6 0x21b402e835d00ca) (w 0x222c44a800d0b22 0x1964458ac50006 0xec400382f119d5 0x2b142c8886d00ba)) (q (w 0x1be032888b001a 0x21d42e8809700e5 0xc100855b027e 0x17440b382f680e7) (w 0xf6c1f9887511d2 0x1f54462407b8bd6 0x1afc44c807300f6 0x1bc43f86c31126))) (q (q (w 0x342ad807500ca 0xec11b80071116 0x18c000400d8006 0x1fc445580e7091e) (w 0x6001821b0b6a 0x443a814f0e0d 0x86c29e886d0b12 0x64488881028e)) (q (w 0x60c0148d5b1241 0x364c131826f00d2 0x86c4788b970746 0x18e4408463028e) (w 0x22fc02b82bd0d95 0x201440487ff0f66 0x2e8424980f7173a 0x86c1d18183001e))))) (q (q (q (q (w 0x1b2a007c3b1028e 0x356c45f8809021a 0x18c00787470e9e 0x224c23180010762) (w 0x31d444c88950d7a 0x86c02e88f1172e 0x2204003800d028e 0x600188910076)) (q (w 0x1f043fe89fd1389 0x224c2318a01171a 0x435e850b0136 0x14f463a821b1132) (w 0xec00681471102 0x60018891000e 0x9e2007c003002d 0x76441982811b42))) (q (q (w 0x8dc100800f03c2 0x293c19b40178006 0x22fc1ad8183073a 0x1ffc07a80f70e9e) (w 0x2e5c47880fd1012 0x5c44a850b132e 0x804027886d041e 0x174448800110fe)) (q (w 0x340a38881046e 0x600180070076 0xf9444c80211999 0x2bdc5e6402187b6) (w 0x31a02bc1470b22 0x8402b80638b22 0x1c006817300ba 0x40c00040218002)))) (q (q (q (w 0x2abc1db877e80af 0x15c4d688bf1b6a 0x11ac2318d9304de 0xec440809b1126) (w 0x17401083a3112a 0xc003800d028e 0xc743348c0080af 0x217c314874b0a1e)) (q (w 0x1540b880470306 0xb2c269825b050e 0x192c268866714da 0x7a41e88059053a) (w 0x8dc02e86c900ae 0x1c01d81471102 0xc0108895001a 0x4003817300c6))) (q (q (w 0xaa402a81528003 0x8043a287c10306 0x364c1318b8d0006 0x220404d889308c6) (w 0x1641a94021828e 0x11e00182370402 0x98c0eb817104f5 0x118c1058d9310be)) (q (w 0x11c04d88930042 0x5c007886d112a 0x443f8201009e 0x8dc01d8881001a) (w 0x5da000c003000e 0x5445a818518a6 0x86c036826b0c62 0x174075800307ca))))))))) (q (q (q (q (q (q (q (w 0xec2c888911102 0x2b1400180070002 0xd0c2cd8ae4801b 0x229c0048de510be) (w 0x2b643b9800b0036 0x1644448853d02ee 0x162454a863104d6 0x56001814310da)) (q (w 0xd8c15c8aa51861 0x1dc4404829713fa 0x1d143a5874f1166 0x1b41cb81f5030a) (w 0x237a00bc63104d6 0x2f429080d713f2 0x5c10c885f18d2 0x21d41118135002a))) (q (q (w 0x1644448826b117a 0x59c05f401590da 0x2f429089f909be 0xd0c2cd8c690bb6) (w 0x5406d8bdd10be 0x224445e88750446 0x2b14135886d0b22 0x4006887f01d6)) (q (w 0xec003886d1102 0x330c562400d8006 0x2254000800701d6 0xc01d8881001a) (w 0x2af41fb89b2802b 0xd433586fd060a 0x1b2436b8125146a 0x360c285863300da)))) (q (q (q (w 0x174562800304d6 0x164444888810002 0x3444a803b000e 0xc436801510fe) (w 0x544562400d81d6 0x27f458d89de802b 0x5dc42487731202 0x83c036818512b2)) (q (w 0x5e001863104d6 0xae428687890645 0x2c4414b85f7014a 0x23443b8880902da) (w 0x1b43a2874b0e9e 0x86318826b041e 0x1b401080170305 0x17400a8ac5041e))) (q (q (w 0xec4408007001a 0x348a00ac0030002 0x119c00d8aaf0eea 0x311c4e8883b1012) (w 0x18c400a850b132e 0x4440806d04d6 0x34003820f0076 0x5644580eb0006)) (q (w 0xfa00bc26b1341 0x1d9438480ad08ce 0x5ec07b80ff0e76 0x1e643cd87710e9a) (w 0x217c0fb813f13aa 0x8bc08c832910ea 0x18c4135806d0df6 0x318444a401b8006))))) (q (q (q (q (w 0x5c43f807b0036 0x18c413586190ab6 0x1c02e8ac51102 0x1d4006803b0002) (w 0x222c00a88910ab6 0x3644580eb0006 0x264022847f0c51 0xd0c29080b8802b)) (q (w 0x21fc43a81f110be 0x51c63a88d70b66 0x19ec06180151bba 0x40ba88930c6e) (w 0x166c2c484bb1102 0xec0038173001a 0x16cc0d740158006 0x17ac2ba812d00da))) (q (q (w 0x142c31981730a8e 0x5444a803b1102 0xc000800d000e 0x340ba88931bba) (w 0xec4408001000e 0x19a46b240158006 0x51c0c188ad0e8a 0x54130401787ca)) (q (w 0x5e1068016802b 0xc0a00dc20f0ae1 0x6dc1b3800908fe 0x1acc21883390736) (w 0x51c666851d0cf6 0x224453186fb0186 0x235c43a88df0036 0x18dc00b887f16fe)))) (q (q (q (w 0x5d4449801510da 0xec440806d001a 0x1d1445980070002 0x56c58940218006) (w 0x8440b885f0a6a 0x6c44886fb028e 0x2dfc46b887511be 0x21b431b801710fe)) (q (w 0x340ba8893002a 0x401d888100da 0x22442c68003000e 0x3400a886d0036) (w 0x2e3c1aa4017800e 0x5c6ee401b87e6 0x1c00681751126 0xc01d88810002))) (q (q (w 0x86107814a802f 0x276a01ac5c506c9 0xadc188866712ba 0x22bc49d85d7006a) (w 0x20d43a285051166 0x13fc09581470306 0x25dc222863300da 0x14142638048807f)) (q (w 0x175c65840458c9a 0x11e45988af0d22 0x1b2c67286951a01 0x11c41e876d0f82) (w 0x3fc0e481cb008a 0x1b427f814701ee 0x141401a40458c66 0x24ec3e385d71a02)))))) (q (q (q (q (q (w 0x1d2c18888b3115e 0x1146438adf0e8a 0x1b427f812b028e 0xb541ac40458c66) (w 0xfc02282470c22 0x16343648977088a 0x225402e80211122 0x3400a886d002e)) (q (w 0x1c000803b1102 0x182c1ac403f8006 0x21d427d815b007e 0x194c43f806d0036) (w 0x20b44c4885f028e 0x1d2c3b887c70c66 0x17401088910b1a 0x544368017112a))) (q (q (w 0x401d8881001a 0x7a022c003000e 0x9744ed801f860a 0x12ec05e8359048e) (w 0x20d427d815b0b02 0x6c474887510fe 0x84448858d0ca6 0x262442f801510da)) (q (w 0x2254319805d105a 0x1d2c3b887c7002e 0x51c000806d0306 0xec4408007001a) (w 0x35ec34c40478006 0x117c27c86690dba 0x234431987e10c9e 0x60c3a5882d0e8a)))) (q (q (q (w 0xc4456f404980da 0x154407f801d006a 0x124282848b12ea 0x16046c784bb017a) (w 0x175c4c4885f008e 0x22bc3b887c7105a 0x60c3a2874b1166 0x13fc09581470a7a)) (q (w 0x21d42c68d690c66 0x84448806d0036 0x21b400b889500ba 0xec440800d002a) (w 0xd600180070002 0x20c434881fb0301 0x229c4b2879d0e9e 0x13fc0a387cb0f86))) (q (q (w 0x1a62023c63300da 0x113c32686cb1052 0x3fc0e587090f6e 0x1e145b8404981ee) (w 0x22bc468882d0bae 0x12464387450e96 0x12ec05e84f90cd2 0x117c23285811b1e)) (q (w 0x51c29e857915a6 0x18cc03684ff0256 0x126105885f1ad2 0x21c2eb895f0719) (w 0x13e07b80ff038a 0x974304801f0339 0x37200fc003048e 0x185426c86670596))))) (q (q (q (q (w 0x160425d80bd003e 0x321c3a580450ee2 0x12427d8505009e 0xd4105885f008e) (w 0x1b2429e858d007e 0x224443a863309fe 0x1b400d802111d2 0x17400b88950ca6)) (q (w 0x51c00a886d0002 0x1c01d800d1102 0x1b642a6401f8006 0xd941f68cd10d32) (w 0x18cc03684ff0256 0x7ca01ac1470bae 0x13ec1648043196e 0x2d42c68d69006a))) (q (q (w 0x1f1c416898910be 0x1d2c45988af0ee2 0x4bc64380090e8a 0x23a400f80f50236) (w 0x6c43a80211122 0x2254329863300da 0x21b4000805d002e 0x344408147002a)) (q (w 0x5600180070076 0x3444081410001 0x5444c80070076 0xc6450a40018006) (w 0x14c1638d54800f 0xc13b824b04f2 0x35540ea827a801b 0x6d411b83ff100e)))) (q (q (q (w 0x47200ac00304ee 0xb4436885f13f6 0xec44085b3006e 0x283c3e686c51126) (w 0x31443a8377059e 0x222c14f839d1132 0x8c09386c10d8e 0x443e802b10fe)) (q (w 0x15a46be40178006 0x31443a80171122 0x226414f839d06ee 0x222c015887f0046) (w 0x21f409386c10d8e 0x5e00188650002 0xa6415882c70659 0x78443f88950046))) (q (q (w 0x118c00680150c56 0x2e0c445839d0012 0x92c36381b5001e 0x224c01d8881046e) (w 0x5c000887d0d8a 0x28dc43e400d8006 0xcbc05b400f8002 0x27ec634840b00ee)) (q (w 0x4d4110812d0072 0x101c1f3866910da 0x18c42d98c4f0216 0x118c3f888750046) (w 0x443e86c51126 0x2204006806d001e 0x5600180170076 0x5444c8001038d))))))) (q (q (q (q (q (q (w 0x18d468287e0802b 0x225418c823b0a16 0x2a401484b3002a 0x34318806d1a3a) (w 0x22040078463002e 0x8c36288930076 0x56001800110fa 0x6ec25d401b84c2)) (q (w 0xc5c01e8bfe803f 0x69400f40218c62 0x7e6b4822d03de 0x145445f84c10d95) (w 0x1f843a385bf0b7a 0xad2016c183080e 0x333200fc40b003e 0xcec1ac82d3017a))) (q (q (w 0x1634469801f04ba 0x8b429a800110fa 0x11244d1401f8006 0x1c4c5a184dd0196) (w 0x2bac457880b0f8e 0xd143a2874b07be 0x3d40c289e516f2 0x4d409d8145003e)) (q (w 0xec4010885f005a 0x231c43a801b10da 0x18c4036805d0a7a 0x3c2318017001a) (w 0x1b14449803b1102 0x2244000887d0046 0x3574001868f002a 0x21b200ac00110fa)))) (q (q (q (w 0x9b43d680070036 0x14f400a88950632 0x2204006863100ba 0x443e86c51126) (w 0xc00b803b001e 0x34400889aa800f 0xe5c68e80291516 0x18c4036820f0b66)) (q (w 0x7dc025401188c6 0xdcc5318a6510ea 0x2bfc04440158006 0x59425f8975003a) (w 0x1f0443a89a315a6 0x29c2de85c30eda 0x5444a896309fe 0x1b429e80111122))) (q (q (w 0x118c00b800d0c62 0x224c01d8881001e 0x2e0c587886d0d8a 0x21f4003887f06e6) (w 0x21f46ae80030002 0x242443240018002 0x21417e40078006 0xb642d1400d8012)) (q (w 0x219400185eb0002 0x35429d400f815e 0xa040b184af0ab2 0x4cc09e800d00a2) (w 0x9fc361805f0122 0x462b28003046e 0x14c12a897b06a5 0x25ea00ac0030062))))) (q (q (q (q (w 0x214091805304ae 0x9fc00a8009001a 0x85464a40158006 0x21b444083e50a16) (w 0x224c43e8899112a 0x292c008801503d2 0x222c0038237112e 0x1e00185eb001e)) (q (w 0x1c007c0010729 0x460f48014800f 0x219444586bf000d 0x5600089f0800f) (w 0x5e08f83d506b1 0x6e10a80ab11a9 0x8c400eccb910bd 0xc487825f009a))) (q (q (w 0x2c9c2be80f2803f 0x14cc17d84af124e 0x743218565011a 0x243c12f834f009a) (w 0x2264361889304d6 0xc00b401d8006 0x1ffc223871a802f 0x2a7c46a801b0efa)) (q (w 0x270c010c3e5042a 0x272c049402381ea 0x21b410a83930046 0x444283e5002e) (w 0x6f200bc88104d6 0x176c0824029843a 0x2403f80b50b3e 0x1345e78875152a)))) (q (q (q (w 0xa442f801704be 0x1b0c449826b0c62 0x21f444c83e51102 0x1e0a014c003082e) (w 0x1ffc0e684470a06 0x841d0877d061a 0x23544ad801b11ce 0xf9410a8a9f1a32)) (q (w 0xa4c05580a28037 0x1ec4459897d1202 0xe4c00d87a90f5a 0x91c014886d042a) (w 0x224c1358631002e 0xf9400e86c31102 0x1b24442887d1132 0x1a3c0038001002a))) (q (q (w 0xc5c3b78c64803b 0x1afc00e402180d6 0x226408f801e803b 0x1afc361889304d6) (w 0xbb4493401f8006 0x234299839d095e 0x17ac0f282451286 0xc0fb8565082e)) (q (w 0x894464885e8053 0x9ac00f802910ea 0x97c1f288930182 0x1afc48788990d86) (w 0xc321800f112e 0xa60018b56803f 0x1eb4112897d1249 0x8c43a885f009a)))))) (q (q (q (q (q (w 0x84123825f0036 0x18c400b8393179e 0x1b24440868f04d6 0x221435f889907ca) (w 0xa443682150002 0x7c00a80eb0006 0x222c003801d10fa 0x341c449401790ca)) (q (w 0x2b1444a86c30037 0x5c445887d000e 0x5e12a8052800f 0x1c432802b10fd) (w 0x45fc40078006 0x2b541704007800e 0x2bac051878504d6 0x76411821b1982))) (q (q (w 0x277401382f50261 0x2c9c0128a7b017a 0x2c142cf81890442 0xc04782370b16) (w 0x330418c801c803f 0xc1e3401d8436 0x2a9467084b28043 0x8dc6c183528047)) (q (w 0x102012c0030402 0x88c54a858b0042 0x2efc44b40278006 0x225411b81e1001e) (w 0x32cc58b40298006 0x295a016c5090582 0x2c9c05e84f90d4a 0x217c2cf8b0514d6)))) (q (q (q (w 0x17dc2d485b7005a 0x22641f28a9f0be2 0x86c00088850d7e 0xc1ea858b162a) (w 0x27841a880a2805b 0x1ecc3ce874f1982 0x9ac0168809068e 0x86c44286c31126)) (q (w 0x1afc44c82a310ea 0x1ec400e402d8002 0x1d143a688b311a2 0x32bc4fe80231632) (w 0x2c6a00ec21b0be2 0x1c341478d2d1a52 0x27841a880a315d6 0x23444b28cc11542))) (q (q (w 0xd1c3d9879d0e9e 0x7440487fd1002 0x22641f2802d1102 0x225c44586bf192e) (w 0x86c144800f0032 0x22540008885082e 0x1c0b9887d0052 0x1bdc63e401d8006)) (q (w 0x225400e887f002a 0x1adc4878896803b 0x22540008885046e 0x18403c40238006) (w 0x34c1c780e9035a 0x12fc0e788391736 0x17dc2db85130986 0x83c54f82a30be2))))) (q (q (q (q (w 0x33c2014c3e5162e 0x1e743a788d51542 0xa440483470f66 0xf9410784890046) (w 0x2fda011c001110a 0x3304563877b1092 0x1e6c42883ad0742 0x100c0fc83bd0f62)) (q (w 0x444280231102 0x640644023841e 0xa644c8001110a 0x42400a40238046) (w 0x21f4011887f112a 0x5cc00e8d7f10da 0x560008885000e 0x2fbc2cf85db003d))) (q (q (w 0xa8c087887510be 0x22141f28c751116 0x267200ec87f0002 0x4c55d8ba70fc6) (w 0x4e40a18071068e 0x4e10d848d030a 0x1d3c3d888091399 0x4e10d80130e9a)) (q (w 0x43c00985010709 0x2a7c00e886d1afe 0x5cc43f821b07ca 0x4e2448001110a) (w 0x23ec5d384450539 0xcf442f8dbf0ffe 0x2214012820110da 0xc02f82370002)))) (q (q (w 0x7e07a8358803b 0x5400e80130051 0x35d2009c00710fa 0x240455082f30222) (w 0xcc45988d10e92 0x5bc3d487ad0f62 0xf941448cc1153e 0x221420b821b0632)) (w 0x1c0b980150002 0xec00310fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,213),(1,53),(2,139103321989175),(3,12214607896),(6,4706088536082561869072449536049192),(7,125),(8,76473081315149747114418216),(9,110513133199400),(10,12214730849),(11,70124486727687721119178792),(12,712789),(13,8486074293185839292457),(14,56826228843865368483602473),(15,103365099290645),(16,106115422740637),(19,76472491095906629052506257),(20,126),(21,12953264180),(23,1044951675205615765),(24,84121834545192),(38,118207768879236),(47,15638011944),(62,1139516819603095592),(65,1139543212849635529),(77,126451421356105),(78,76473450466218299956371508),(99,85772108046369),(108,16979460136),(113,140754468872379),(114,1720501510016475198),(117,1761382),(126,3579028655863706599444),(136,10330559509787811454981),(137,84122639949876),(139,972895730904850567),(144,34155733401262083516080148),(155,948296225826056582657030217753),(171,11806208971389683359769),(175,34155733401242291232997384),(179,118208171532420),(188,1139543211977023664),(196,1139505824017817640),(197,76471679317558651020951684),(207,68010047175509187746734120),(240,16175145000),(243,28412044404924499362005014),(260,31435207616800996093755400),(282,52896408282395678191190056),(283,11073388584),(286,7969961827572535935108),(302,11611185204),(303,11074052148),(319,828752501658509364),(349,13577312602188096708653),(354,8560027915310200061991),(377,14093884491595690663998),(400,8892344071655152361618),(410,9334845229949743407156),(415,12987016787980898770969),(419,1589817399853654021),(425,103366442385460),(428,103365100077108),(429,846777896022474804),(487,77380587377136756573053073),(489,139099831959604),(490,139100905775156),(513,3579051196402100281349),(786,10331077423744959062036),(901,216055242866692),(905,222652312633348),(922,3547409),(932,3449113),(935,3547417),(938,3350811),(954,3547433),(970,2029313002487754702868),(974,3547447),(985,3547457),(1019,12987016787980630630425),(1031,3449191),(1046,3481969),(1060,1787959290313760772),(1079,68010047175509187411091508),(1091,138552828133500),(1106,1720444882952577055),(1128,3383679),(1135,106115691282591),(1136,16980295892),(1141,1002816059321899812604786917382),(1149,3416405),(1152,3514721),(1156,101715093651496),(1158,122113314206227216806109216),(1165,1445725306958438462),(1177,1013428127148482695),(1213,139100905914420),(1215,1837530776884428881),(1223,3320765255824928448516),(1229,122113314206227216470376477),(1256,3579028655863706583048),(1262,62569327548896197049720968),(1264,10330424401798990340103),(1268,11437274089914821238809),(1282,4868332964281059952614886513688712),(1299,110510112833552),(1301,1153060604707446836),(1306,4685909887870237401113),(1310,77380587593328783966003360),(1311,1860043275114045481),(1323,140754468872380),(1326,10330505474288394600455),(1343,954848893111279751),(1354,968361341596360756),(1357,106115355779088),(1359,572010485097414688),(1360,1396149973036507155),(1373,1585329197751574560),(1378,1761406),(1384,1139516819603882036),(1404,257513593355211053671976845329),(1410,16980230301),(1421,1783495277937418316),(1437,572017632325910560),(1438,4685981958111478136864),(1452,108202919607636518232317959),(1455,140754468438189),(1476,124825649627337669183201321),(1491,1531270607113789465),(1500,1824004580007124998),(1514,14093884491596093202487),(1527,2064469),(1532,1736791),(1533,111225344864159680946511889),(1574,3578997148808256847889),(1602,1860056472676524094),(1632,11806488200064608370720),(1651,127007083233413),(1661,96718751551107551914565649),(1686,1720444882952609847),(1688,139101174472756),(1703,1819489987813892140),(1724,4169401032363879858193),(1727,85772108210197),(1759,1585329197751148561),(1771,16980385998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x80c2dd81371149 0x9c6bc885e8047 0x4442802310ea 0x1d540d581e6804b) (w 0x4dc54f897f1a5a 0x80c1f98a350b76 0x93c148402d827e 0x136c05982ab04ca)) (q (w 0x1c2c3b4872f160a 0x1cd44f080cd1772 0x36fc404874f0eea 0x864033831b0a22) (w 0xb443a802710be 0x21fc012810701f2 0x225c44583d5003a 0x21f400088850032))) (q (q (w 0x70c0038013002a 0x96014800f0006 0x444280230051 0x44455d898e8047) (w 0x1d2448082f3174e 0x1eb43d888d111f6 0x330454f87a90f56 0xa418c820f07ca)) (q (w 0x94436848910fe 0x1c43e80150026 0x1ff2013c001110a 0x1ef419f846d1712) (w 0x50c424870b1636 0x2cec3ca85b70272 0x224c335826b0c5e 0x83c244800b19ce)))) (q (q (q (w 0x237c2168b5e8017 0x2cf2016c0031a62 0x1b0c0f788930b52 0x59c00480ef005a) (w 0xd641a98a7f0016 0x217c1158d31041e 0x222c35f88991af2 0x35fc436802310ea)) (q (w 0xc0b98001110a 0x2ec05a818a8017 0x19ac59d85a903e6 0x237c0b386c31126) (w 0x2264005825d04be 0x222c01386bf0456 0x217c1078019112e 0x21b401188751af2))) (q (q (w 0x444280251afe 0x21f400a801302e6 0x221435b8003000e 0x28d4562400b8002) (w 0x2204285887d10ea 0x222c00380150016 0x4e00088850032 0x8d450280a10479)) (q (w 0xe2c18282b50176 0xaec6a783b90846 0x62411087a1121a 0x124409c88490e26) (w 0x297429f885f00aa 0x1a3c62689d102fe 0x142c2f581730aee 0x222c54a81c3112e))))) (q (q (q (q (w 0x86c44283470032 0x20243a787b30002 0x200c41687ff11f6 0x7c00188810fee) (w 0x2c43e83d50026 0x8dc44b8007002a 0x266a009c00310fe 0x4e440487130f66)) (q (w 0x274407e87f700b6 0x4c4368d7f0806 0x1c0b9887f0436 0x142c43e8001110a) (w 0x1f400a800b1102 0x4e0018237112e 0x225c1ea801d1589 0x444280191116))) (q (q (w 0x76001887f0026 0x21fc00e8d7f0241 0x2c4408001110a 0x1c0b98013002a) (w 0x7e3668614803b 0x97c00481171609 0x237c1e7801f0013 0x217c54d8445066a)) (q (w 0x1b44428d790412 0x21d454a80210c66 0x435f8899146a 0x2b4200fc0030a16) (w 0x7c07a80090006 0x21d40b98577152a 0x225c35f8899146a 0x221400c888b0bd6)))) (q (q (q (w 0xc440850b0002 0x21b46bf815e8013 0x4c036801d0012 0x4442800702e6) (w 0x54005888110fa 0xbc1ad4007801e 0x2212004c0030002 0xc089400b8002)) (q (w 0x560018a2a8027 0xf4a00ec00312f5 0xc437401f8006 0x8e001809c8043) (w 0xaa012c003046d 0xc48440278006 0xe001827e8057 0xc02f89330019))) (q (q (w 0x5a016c0250056 0x24006801d0062 0xe012802b0006 0xad2004c0d9112d) (w 0x38c17a8013003e 0x1bd40bc80830642 0x8fc51e400d9122 0x2be2009c5630dea)) (q (w 0x18c4009885f062e 0xf9400688911102 0x2c00c888b04d6 0x21fc0048897000e) (w 0x2644a8865004e 0xa2006cac51115 0x2600586b70012 0x222a003c0071121)))))) (q (q (q (q (w 0x24005801901d6 0x9401580108013 0x375c28e80228017 0x225c0f086f514ae) (w 0xad2008c00f000e 0x20c0bc801505ea 0x1d12009c6f501c6 0x31c0098625147e)) (q (w 0x221444b85971afe 0x3ac1f281730002 0x1c008800f0052 0x238444340098012) (w 0x24008c00f0002 0x21fc0028bee8013 0x1c00088850012 0x2192004c87d112a))) (q (q (w 0x1340cf4013805a 0x209c5fd885f0042 0xc440862b190a 0x2433585630056) (w 0x2c43280131126 0x14432887f07ca 0xe0078007112e 0xc1411689dd1bad)) (q (w 0x33ec6608a2710be 0x1443f8597018e 0x2f5443f400b82e6 0xb12007c897000a) (w 0x33ec0ab89e9144e 0x3c42987b30f3a 0x3e44b800510fe 0x3c43a891b0015)))) (q (q (q (w 0x225c002887f07ca 0x17c44288930d6e 0x1c01280090002 0x394004400b8006) (w 0x225c002887f07ca 0x23ac4cd400f800e 0x2d642cb886d018e 0x1e743a7880f1542)) (q (w 0x3c429884d0f66 0x225c002887f07ca 0x224c335800302e6 0x2400588810136) (w 0x444286b7000e 0x6c00440038d86 0x1443f40038006 0x1b0c0038003112e))) (q (w 0x4400088850d6e 0x44428019001a 0x2fe444586c710fa 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h110 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2612788 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3760,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z783,Z1585,(R u110 Z2474 110)⟩,⟨⟨Z179,(R (R Z4111 u60 60) u124 124),Z179,Z179⟩,Z981,(R Z1813 u97 97),Z2842⟩,⟨Z471,(R u85 Z1171 85),Z2019,(R Z3313 u124 124)⟩,⟨(R (R Z589 u28 28) u44 44),Z1432,(R u110 Z2356 110),Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z805,(R Z1630 u64 64),(R (R Z2615 u49 49) u59 59)⟩,⟨Z284,Z1037,Z1861,(R Z2884 u64 64)⟩,⟨Z498,Z1205,Z2047,Z3337⟩,⟨Z617,Z1503,(R u110 Z2377 110),Z3601⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,Z822,Z1657,Z2683⟩,⟨Z344,(R u21 Z1083 21),(R u37 Z1908 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z519,Z1227,(R u110 Z2156 110),Z3427⟩,⟨(R Z669 u69 69),Z1532,Z2400,Z3652⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,(R Z930 u81 81),Z1770,Z2794⟩,⟨Z405,(R u21 Z1133 21),(R u37 Z1971 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z546,(R (R Z1362 u25 25) u28 28),Z2254,Z3465⟩,⟨(R u110 Z717 110),Z1558,Z2426,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3764,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z787,Z1589,(R u114 Z2580 114)⟩,⟨⟨Z183,Z4123,Z183,Z183⟩,(R Z986 u81 81),Z1818,(R Z2855 u117 117)⟩,⟨Z475,Z1189,Z2026,Z3318⟩,⟨Z600,(R Z1445 u124 124),(R u110 Z2362 110),Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,Z810,Z1636,(R Z2643 u113 113)⟩,⟨(R Z298 u69 69),Z1041,Z1866,Z2902⟩,⟨Z502,Z1215,Z2051,Z3351⟩,⟨(R Z642 u5 5),Z1512,Z2382,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,Z894,Z1725,(R Z2698 u124 124)⟩,⟨Z353,(R u85 Z1105 85),(R u110 (R u101 Z1933 101) 110),Z3158⟩,⟨Z528,Z1288,Z2188,Z3434⟩,⟨Z682,Z1539,Z2411,Z3658⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,Z944,Z1782,Z2806⟩,⟨(R u1 Z417 1),(R u21 Z1143 21),(R u101 Z1987 101),Z3292⟩,⟨Z555,(R (R Z1366 u28 28) u59 59),Z2262,Z3495⟩,⟨Z749,Z1563,Z2432,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,Z791,Z1598,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z187,(R (R Z4138 u60 60) u124 124),Z187,Z187⟩,(R Z1010 u28 28),Z1834,Z2865⟩,⟨Z484,Z1195,Z2031,Z3323⟩,⟨Z605,(R u21 Z1461 21),(R u110 Z2368 110),Z3570⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,Z814,Z1643,Z2657⟩,⟨Z309,(R u85 Z1062 85),Z1870,Z2909⟩,⟨Z506,Z1219,Z2055,Z3390⟩,⟨Z647,Z1516,Z2387,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,Z920,(R u114 Z1750 114),Z2769⟩,⟨Z380,(R u85 Z1109 85),(R u101 Z1937 101),(R u110 Z3200 110)⟩,⟨Z534,Z1331,(R (R Z2195 u44 44) u59 59),Z3445⟩,⟨(R Z694 u46 46),Z1543,Z2415,Z3665⟩⟩,⟨⟨⟨Z164,Z3971,Z164,Z164⟩,Z956,(R Z1791 u33 33),Z2815⟩,⟨(R u65 Z443 65),(R u85 Z1156 85),(R u101 Z1997 101),Z3299⟩,⟨Z562,(R Z1388 u89 89),(R Z2272 u124 124),Z3512⟩,⟨Z774,Z1571,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,Z795,Z1608,Z2594⟩,⟨⟨Z191,(R (R Z4166 u60 60) u124 124),Z191,Z191⟩,(R Z1015 u28 28),(R Z1842 u44 44),(R Z2880 u64 64)⟩,⟨Z492,Z1200,Z2043,Z3328⟩,⟨Z613,(R u85 Z1487 85),(R u110 Z2372 110),Z3577⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,Z1653,(R u114 Z2676 114)⟩,⟨Z333,(R u21 Z1077 21),(R u101 Z1895 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z515,Z1223,Z2059,Z3410⟩,⟨Z657,Z1525,Z2391,Z3635⟩⟩,⟨⟨⟨Z149,Z3897,Z149,Z149⟩,(R u114 Z925 114),(R u114 Z1755 114),(R u114 Z2790 114)⟩,⟨Z401,Z1128,(R u101 Z1941 101),Z3231⟩,⟨Z542,(R (R Z1339 u89 89) u122 122),(R Z2218 u105 105),Z3452⟩,⟨(R u110 Z706 110),Z1550,Z2420,Z3672⟩⟩,⟨⟨⟨Z175,(R (R Z4031 u60 60) u124 124),Z175,Z175⟩,Z969,Z1800,(R Z2832 u53 53)⟩,⟨Z463,(R u85 Z1167 85),Z2009,Z3306⟩,⟨Z576,Z1425,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3519⟩,⟨Z778,Z1580,(R u110 Z2462 110),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,Z784,Z1586,Z2478⟩,⟨⟨Z180,Z4114,Z180,Z180⟩,(R Z983 u81 81),(R Z1814 u97 97),Z2849⟩,⟨Z472,Z1180,Z2022,(R Z3315 u124 124)⟩,⟨(R (R Z590 u28 28) u44 44),Z1434,(R u110 Z2358 110),Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,Z806,(R (R Z1631 u28 28) u64 64),(R (R Z2616 u49 49) u59 59)⟩,⟨Z285,Z1038,Z1862,(R Z2885 u64 64)⟩,⟨Z499,Z1206,Z2048,Z3339⟩,⟨Z619,Z1504,(R u110 Z2378 110),Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,Z823,Z1658,(R u114 Z2685 114)⟩,⟨Z346,(R u21 Z1085 21),(R u37 Z1909 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z520,Z1228,(R u110 Z2161 110),Z3428⟩,⟨Z671,Z1533,Z2401,Z3653⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z936,Z1773,(R u114 Z2796 114)⟩,⟨Z406,(R u21 Z1140 21),Z1983,(R (R Z3237 u59 59) u61 61)⟩,⟨Z547,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2256,Z3467⟩,⟨Z718,Z1559,Z2428,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,Z788,Z1591,(R u114 Z2583 114)⟩,⟨⟨Z184,(R (R Z4130 u60 60) u124 124),Z184,Z184⟩,(R Z988 u81 81),Z1819,(R Z2856 u117 117)⟩,⟨Z476,Z1190,Z2028,Z3319⟩,⟨Z601,Z1447,(R u110 Z2365 110),Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,Z1637,Z2647⟩,⟨Z300,(R u21 Z1044 21),Z1867,Z2906⟩,⟨Z503,Z1216,Z2052,Z3359⟩,⟨(R Z643 u5 5),Z1513,Z2383,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,Z897,Z1727,Z2753⟩,⟨Z375,(R u85 Z1106 85),(R u101 Z1934 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨Z531,(R (R Z1309 u25 25) u28 28),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3436⟩,⟨Z683,Z1540,Z2412,Z3660⟩⟩,⟨⟨⟨Z160,Z3950,Z160,Z160⟩,Z945,Z1785,Z2811⟩,⟨(R (R Z429 u25 25) u41 41),(R u21 Z1144 21),(R u101 Z1988 101),Z3293⟩,⟨Z556,(R (R Z1367 u25 25) u59 59),Z2264,Z3505⟩,⟨Z771,Z1565,Z2435,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,Z792,Z1599,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z188,(R (R Z4151 u60 60) u124 124),Z188,Z188⟩,(R Z1011 u28 28),Z1837,Z2869⟩,⟨Z488,Z1196,Z2034,Z3325⟩,⟨Z608,(R (R Z1470 u25 25) u61 61),(R u110 Z2369 110),Z3572⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,Z815,Z1647,Z2666⟩,⟨(R Z326 u5 5),(R u85 Z1066 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2910⟩,⟨Z507,Z1220,Z2056,Z3395⟩,⟨Z648,Z1517,Z2388,Z3619⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,(R u114 Z922 114),(R u114 Z1752 114),(R (R Z2775 u50 50) u53 53)⟩,⟨Z391,(R u85 Z1110 85),(R u101 Z1938 101),(R u110 Z3204 110)⟩,⟨Z538,(R (R Z1336 u89 89) u122 122),(R (R Z2196 u41 41) u59 59),Z3446⟩,⟨(R Z697 u46 46),Z1544,Z2416,Z3666⟩⟩,⟨⟨⟨Z172,Z3972,Z172,Z172⟩,(R Z962 u17 17),Z1796,Z2823⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1157 85),(R u101 Z1998 101),Z3300⟩,⟨Z565,Z1421,(R Z2273 u124 124),Z3514⟩,⟨Z775,Z1572,(R (R Z2459 u46 46) u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z796,(R Z1627 u28 28),Z2600⟩,⟨Z261,Z1018,(R Z1843 u44 44),(R Z2881 u64 64)⟩,⟨Z495,Z1201,Z2044,Z3331⟩,⟨Z614,(R (R Z1496 u89 89) u125 125),(R u110 Z2373 110),Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,Z819,Z1654,(R u114 Z2677 114)⟩,⟨Z334,(R u21 Z1078 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u58 (R u57 Z2956 57) 58)⟩,⟨Z516,Z1224,Z2061,Z3412⟩,⟨Z660,Z1527,Z2392,Z3642⟩⟩,⟨⟨⟨Z150,Z3906,Z150,Z150⟩,Z926,(R u114 Z1758 114),(R u114 Z2791 114)⟩,⟨Z402,Z1129,Z1958,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z543,(R Z1340 u122 122),Z2250,Z3454⟩,⟨(R u110 Z707 110),Z1553,Z2421,Z3677⟩⟩,⟨⟨⟨Z176,(R (R Z4047 u60 60) u124 124),Z176,Z176⟩,Z970,Z1801,Z2838⟩,⟨Z465,(R u85 Z1168 85),Z2011,Z3310⟩,⟨(R Z586 u28 28),Z1426,(R u110 (R u101 Z2304 101) 110),Z3521⟩,⟨Z779,Z1582,(R u110 Z2464 110),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z785,Z1587,Z2486⟩,⟨⟨Z181,(R (R Z4121 u60 60) u124 124),Z181,Z181⟩,(R Z984 u81 81),(R Z1815 u97 97),Z2851⟩,⟨Z473,Z1182,Z2023,(R Z3316 u124 124)⟩,⟨(R (R Z591 u28 28) u44 44),Z1437,(R u110 Z2359 110),Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z808,(R (R Z1632 u28 28) u64 64),(R (R Z2618 u49 49) u59 59)⟩,⟨Z287,Z1039,Z1864,Z2894⟩,⟨Z500,Z1213,Z2049,Z3341⟩,⟨Z621,Z1506,(R u110 Z2379 110),Z3610⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,Z827,Z1712,(R u114 Z2686 114)⟩,⟨(R Z349 u69 69),(R u85 Z1103 85),(R u37 Z1911 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z521,Z1230,(R (R Z2167 u105 105) u122 122),Z3432⟩,⟨Z672,Z1537,Z2406,Z3654⟩⟩,⟨⟨⟨Z157,(R (R Z3937 u60 60) u124 124),Z157,Z157⟩,Z941,Z1774,(R u114 Z2797 114)⟩,⟨(R u1 Z408 1),(R u21 Z1141 21),(R u101 Z1985 101),Z3246⟩,⟨Z550,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2258,Z3488⟩,⟨Z724,Z1560,Z2429,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,Z789,Z1595,(R u114 Z2586 114)⟩,⟨⟨Z185,Z4131,Z185,Z185⟩,Z989,Z1822,(R Z2858 u117 117)⟩,⟨Z477,Z1191,Z2029,Z3321⟩,⟨Z602,(R u21 Z1449 21),(R u110 Z2366 110),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,Z812,Z1639,Z2653⟩,⟨Z305,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1868,Z2907⟩,⟨Z504,Z1217,Z2053,Z3380⟩,⟨(R Z644 u5 5),Z1514,Z2385,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z906 u17 17) u50 50),(R (R Z1735 u33 33) u50 50),Z2767⟩,⟨Z378,(R u85 Z1107 85),(R u101 Z1935 101),(R u110 Z3198 110)⟩,⟨Z532,Z1325,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3437⟩,⟨Z688,Z1541,Z2413,Z3661⟩⟩,⟨⟨⟨Z161,(R (R Z3958 u60 60) u124 124),Z161,Z161⟩,Z946,(R Z1787 u33 33),Z2813⟩,⟨(R u65 Z434 65),(R u21 Z1145 21),(R u101 Z1995 101),Z3294⟩,⟨Z557,Z1373,Z2267,Z3508⟩,⟨Z772,Z1566,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3792,(R u1 Z40 1),(R u1 Z40 1)⟩,Z793,Z1601,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z189,(R (R Z4162 u60 60) u124 124),Z189,Z189⟩,(R Z1013 u28 28),(R Z1839 u44 44),Z2875⟩,⟨Z489,Z1197,Z2035,Z3326⟩,⟨Z611,(R u85 Z1475 85),(R u110 Z2370 110),Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,Z816,Z1648,(R (R Z2668 u50 50) u60 60)⟩,⟨Z331,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1889 101),Z2911⟩,⟨Z512,Z1221,Z2057,Z3399⟩,⟨Z650,Z1519,Z2389,Z3620⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z923,Z1753,(R (R Z2776 u50 50) u53 53)⟩,⟨Z399,(R u85 Z1111 85),(R u110 (R u101 Z1939 101) 110),(R (R Z3206 u122 122) u125 125)⟩,⟨Z539,(R (R Z1337 u89 89) u122 122),(R u123 Z2202 123),Z3449⟩,⟨Z702,Z1545,Z2417,Z3668⟩⟩,⟨⟨⟨Z173,(R (R Z3978 u60 60) u124 124),Z173,Z173⟩,Z967,Z1797,Z2824⟩,⟨Z459,(R u85 Z1159 85),(R u101 Z1999 101),Z3304⟩,⟨Z566,Z1422,(R Z2274 u124 124),Z3515⟩,⟨Z776,Z1573,(R (R Z2460 u44 44) u64 64),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,Z797,(R (R Z1628 u28 28) u64 64),Z2604⟩,⟨Z262,Z1027,(R Z1844 u44 44),Z2882⟩,⟨Z496,Z1202,Z2045,Z3333⟩,⟨Z615,Z1500,(R u110 Z2374 110),Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,Z1655,Z2679⟩,⟨Z335,(R u21 Z1080 21),Z1905,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z517,Z1225,Z2117,Z3417⟩,⟨(R Z666 u69 69),Z1529,Z2394,Z3644⟩⟩,⟨⟨⟨Z151,Z3909,Z151,Z151⟩,(R u114 Z927 114),(R Z1760 u97 97),(R u114 Z2792 114)⟩,⟨Z403,(R u21 Z1130 21),(R u37 Z1959 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z544,Z1341,Z2251,Z3456⟩,⟨(R u110 Z713 110),Z1554,Z2424,Z3680⟩⟩,⟨⟨⟨Z177,(R (R Z4062 u60 60) u124 124),Z177,Z177⟩,Z972,Z1809,Z2840⟩,⟨Z466,(R u85 Z1169 85),Z2016,(R Z3311 u124 124)⟩,⟨(R Z587 u44 44),Z1428,(R u110 (R u101 Z2311 101) 110),Z3522⟩,⟨Z780,Z1583,Z2467,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z786,Z1588,(R u114 Z2579 114)⟩,⟨⟨Z182,Z4122,Z182,Z182⟩,(R Z985 u81 81),(R Z1817 u97 97),Z2852⟩,⟨Z474,Z1187,Z2025,Z3317⟩,⟨Z599,(R Z1444 u124 124),(R u110 Z2361 110),Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,Z809,Z1633,(R Z2619 u59 59)⟩,⟨Z288,Z1040,Z1865,Z2900⟩,⟨Z501,Z1214,Z2050,Z3347⟩,⟨Z622,Z1511,(R u110 Z2381 110),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,Z883,Z1723,(R u114 Z2689 114)⟩,⟨(R Z352 u69 69),(R u85 Z1104 85),(R Z1931 u46 46),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z522,Z1231,Z2170,Z3433⟩,⟨Z674,Z1538,Z2409,Z3656⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,Z943,Z1775,(R Z2803 u117 117)⟩,⟨(R u1 Z411 1),(R u21 Z1142 21),(R u101 Z1986 101),(R Z3261 u125 125)⟩,⟨Z551,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2260,Z3491⟩,⟨Z747,Z1562,Z2430,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,Z790,Z1596,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z186,Z4132,Z186,Z186⟩,Z996,Z1825,Z2859⟩,⟨Z480,Z1193,Z2030,Z3322⟩,⟨Z603,(R u21 Z1455 21),(R u110 Z2367 110),Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,Z813,Z1641,Z2654⟩,⟨Z308,(R u85 Z1060 85),Z1869,Z2908⟩,⟨Z505,Z1218,Z2054,Z3384⟩,⟨Z645,Z1515,Z2386,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z908 u17 17) u50 50),(R (R Z1737 u33 33) u50 50),Z2768⟩,⟨Z379,(R u85 Z1108 85),(R u110 (R u101 Z1936 101) 110),Z3199⟩,⟨Z533,Z1328,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3439⟩,⟨(R Z693 u46 46),Z1542,Z2414,Z3663⟩⟩,⟨⟨⟨Z163,Z3970,Z163,Z163⟩,Z954,(R Z1788 u33 33),Z2814⟩,⟨(R u65 Z437 65),Z1154,(R u101 Z1996 101),Z3298⟩,⟨Z559,(R u123 Z1385 123),(R Z2270 u124 124),Z3510⟩,⟨Z773,Z1569,(R (R Z2457 u44 44) u46 46),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,Z794,Z1606,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z190,(R (R Z4165 u60 60) u124 124),Z190,Z190⟩,(R Z1014 u28 28),(R Z1840 u44 44),Z2878⟩,⟨Z491,Z1199,Z2042,Z3327⟩,⟨Z612,(R u85 Z1481 85),(R u110 Z2371 110),Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,Z817,Z1650,(R u114 Z2674 114)⟩,⟨Z332,Z1076,(R u101 Z1891 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨Z513,Z1222,Z2058,Z3408⟩,⟨Z656,Z1520,Z2390,Z3632⟩⟩,⟨⟨⟨Z146,Z3896,Z146,Z146⟩,(R u114 Z924 114),(R u114 Z1754 114),(R (R Z2778 u50 50) u53 53)⟩,⟨Z400,(R u85 Z1112 85),(R u110 (R u101 Z1940 101) 110),Z3211⟩,⟨Z541,(R (R Z1338 u89 89) u122 122),(R u123 Z2213 123),Z3451⟩,⟨(R u110 Z704 110),Z1546,Z2418,Z3670⟩⟩,⟨⟨⟨Z174,Z3980,Z174,Z174⟩,Z968,Z1798,(R Z2829 u53 53)⟩,⟨Z460,(R u85 Z1166 85),(R u101 Z2000 101),Z3305⟩,⟨Z567,Z1423,(R Z2275 u124 124),Z3517⟩,⟨Z777,Z1577,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z804,(R (R Z1629 u28 28) u64 64),Z2613⟩,⟨(R Z270 u5 5),Z1036,Z1850,(R Z2883 u64 64)⟩,⟨Z497,Z1203,Z2046,Z3335⟩,⟨Z616,Z1501,(R u110 Z2375 110),Z3591⟩⟩,⟨⟨⟨Z113,Z3874,Z113,Z113⟩,Z821,Z1656,Z2680⟩,⟨Z343,(R u21 Z1081 21),(R u37 Z1906 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z518,Z1226,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3424⟩,⟨(R Z668 u69 69),Z1530,Z2399,Z3651⟩⟩,⟨⟨⟨Z152,(R (R Z3915 u60 60) u124 124),Z152,Z152⟩,(R u114 Z929 114),Z1765,Z2793⟩,⟨Z404,(R u21 Z1131 21),(R u37 Z1961 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z545,Z1358,Z2253,Z3458⟩,⟨(R u110 Z715 110),Z1557,Z2425,Z3689⟩⟩,⟨⟨⟨Z178,(R (R Z4076 u60 60) u124 124),Z178,Z178⟩,Z979,Z1810,Z2841⟩,⟨Z470,(R u85 Z1170 85),Z2017,(R Z3312 u124 124)⟩,⟨(R (R Z588 u28 28) u44 44),Z1431,(R u101 Z2317 101),Z3524⟩,⟨Z781,Z1584,(R u110 Z2472 110),Z3759⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
