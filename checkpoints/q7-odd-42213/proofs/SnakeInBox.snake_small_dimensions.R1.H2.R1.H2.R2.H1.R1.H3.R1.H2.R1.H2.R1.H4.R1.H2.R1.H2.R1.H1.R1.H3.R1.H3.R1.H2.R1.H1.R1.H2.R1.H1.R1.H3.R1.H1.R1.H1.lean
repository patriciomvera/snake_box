import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2595841 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490077) (lf 155655) (lf 155655)) (lf 88521357631633) (lf 47834058006599) (lf 12986944728738600517712)) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (lf 1532079) (lf 15906611405) (lf 68727060930605)) (node (node (lf 83417800140907063963435012) (lf 86871887822876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 14295916691) (lf 958563)) (node (lf 120409073901723) (lf 139101174472877) (lf 68725987057741) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 118211393151111) (lf 1859683)) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 14027448463) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 138552693194836) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 117112082825364) (lf 2023603)) (node (lf 85837127663781805736280084) (lf 4228341791) (lf 139103322218653) (lf 9445881521099733975230))) (node (node (node (lf 13355835527) (lf 3178813) (lf 13355835527) (lf 13355835527)) (lf 11611185285) (lf 114912455614661) (lf 56631493189671)) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 62127843385361) (lf 140203773255855)) (node (lf 87421443301523) (lf 12819341499) (lf 1108007568553853078) (lf 974935)) (node (lf 86441664369572614550765582) (lf 4362575905) (lf 69825498701903) (lf 1157563658807279808))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 110512261111943) (lf 110512261111943)) (lf 1384489) (lf 14631420108) (lf 62129454243881)) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 132505178546321) (lf 13577312604388730732592)) (node (lf 84122707067016) (lf 68723839311901) (lf 104576584825608357357961242) (lf 2072701)) (node (lf 35736342749213) (lf 1153027620096835744) (lf 140202833862863) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3326241) (lf 1204359) (lf 1204359)) (lf 106113677910169) (lf 56629748359175) (lf 12986944728738332016672)) (node (node (lf 86321394720901) (lf 3539287) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 1695823) (lf 16175177933)) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 981902380739747986) (lf 974931)) (node (lf 981886983818403986) (lf 139100905971869) (lf 51132995575837) (lf 14093884496544902398014))) (node (node (node (lf 13221798021) (lf 3440943) (lf 13221798021) (lf 13221798021)) (lf 8264866511433774596240) (lf 1035941177416278150) (lf 15906709701)) (node (node (lf 87420906365063) (lf 3359079) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 16040845519) (lf 69826438291503)) (node (node (lf 7822230220957683957892) (lf 1884262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512784544167936022) (lf 52232775721031) (lf 1859795)) (node (lf 86322065875085) (lf 8523341871) (lf 139103053652125) (lf 141304359002353))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6912548903) (lf 128106595147913) (lf 108203214782563847118569510)) (node (node (lf 82209907429036952849055752) (lf 3539313) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446959) (lf 114912858284177) (lf 1144046262788145326)) (node (lf 118207768879239) (lf 16845889723) (lf 48934106603545) (lf 2056315)) (node (lf 122606352326807) (lf 141300197744829) (lf 69825364418639) (lf 3227907))) (node (node (node (lf 92919001325701) (lf 3293515) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 6241755205) (lf 15638257865)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 8855378520966094717072) (lf 132507057856721)) (node (lf 17044376608787) (lf 68723570745373) (lf 14967070875) (lf 14020088513050138345532)) (node (lf 35736342749201) (lf 1459208065542299652) (lf 122610245099679) (lf 3522835)))) (node (node (node (node (lf 4630683653) (lf 3227943) (lf 4630683653) (lf 4630683653)) (lf 123708011454623) (lf 12027736550504854511622) (lf 141302345490641)) (node (node (lf 95118293049477) (lf 3211615) (lf 95118293049477) (lf 95118293049477)) (lf 7315234829) (lf 7449731143) (lf 16980484301)) (node (node (lf 86321931657349) (lf 139648580960286) (lf 86321931657349) (lf 86321931657349)) (lf 93091568025196665124454420) (lf 102762089264516544363790356) (lf 1007667)) (node (lf 51129505521691) (lf 9298010295745849426076) (lf 123709890977949) (lf 141304358985967))) (node (node (node (lf 2617368583) (lf 3506485) (lf 2617368583) (lf 2617368583)) (lf 1315075283132653572) (lf 57729796874311) (lf 129757943185604)) (node (node (lf 113810124972175) (lf 3506535) (lf 113810124972175) (lf 113810124972175)) (lf 91277957943850287122137102) (lf 1712209) (lf 132507192058063)) (node (lf 2080579607) (lf 532521) (lf 103367511432038939215151126) (lf 8389566549)) (node (lf 6936696433977169445004) (lf 106115691307167) (lf 9298154428528259072156) (lf 141304358904001))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196615) (lf 8560226109437932765320) (lf 9076870068535266394310)) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 123709085556937) (lf 62129856946225)) (node (lf 963857191810515078) (lf 1548349) (lf 53332287332377) (lf 8523833435)) (node (lf 8191075032088930599054) (lf 106115557105825) (lf 105784551419033653416149022) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3490127) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957412) (lf 100344827939109294114897932) (lf 128108608430249)) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 1728595) (lf 9445818464107210014928)) (node (lf 10404224882845128286226) (lf 139101174472891) (lf 53332555817045) (lf 141304224653533)) (node (lf 53328528777241) (lf 14295834821) (lf 140202699579551) (lf 3408153)))) (node (node (node (node (lf 10000343173) (lf 3424553) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 127008023060679) (lf 1153045214564941984)) (node (node (lf 918820095555379332) (lf 3440993) (lf 918820095555379332) (lf 918820095555379332)) (lf 12684992677) (lf 100949364644900102929432590) (lf 1135039063399170220)) (node (node (lf 117108257235077) (lf 1572928) (lf 117108257235077) (lf 117108257235077)) (lf 103366241173668) (lf 102762974726248130400518164) (lf 111830139851395718072385586)) (node (lf 51131384602653) (lf 4362592303) (lf 123709890928845) (lf 141304358887647))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (lf 12148088997) (lf 99135754491495030974873608) (lf 129757942939812)) (node (node (lf 113811198828687) (lf 3211631) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 53331750395977) (lf 132507191861423)) (node (lf 5838659603) (lf 1405158271601672216) (lf 1108007568553951430) (lf 8523800663)) (node (lf 8117414157133615890572) (lf 140200551768223) (lf 69825498701915) (lf 141304224555201))) (node (node (node (lf 92918464454791) (lf 3408201) (lf 92918464454791) (lf 92918464454791)) (lf 95668787273862) (lf 181425459019852) (lf 9076870068535266164902)) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 123709085556881) (lf 13577312605488510992432)) (node (lf 88520954929289) (lf 68723570860085) (lf 6376104027) (lf 16980598971)) (node (lf 8191210140077751713934) (lf 1153027620231151792) (lf 123710025195679) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 483373) (lf 14027432077) (lf 132506789159081)) (node (node (lf 46730922074117) (lf 1179664) (lf 46730922074117) (lf 46730922074117)) (lf 8855234388183685070992) (lf 6107619411) (lf 9445818464106941382832)) (node (lf 102815008792731) (lf 106115557138605) (lf 51133398294557) (lf 1153060609606910140)) (node (lf 53328528744465) (lf 13758931077) (lf 9371954918371161129118) (lf 3293467))))) (node (node (node (node (node (lf 141838207991812) (lf 3522845) (lf 141838207991812) (lf 141838207991812)) (lf 106113677910173) (lf 56630151028807) (lf 106389051217826615441096736)) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (lf 12483674284) (lf 14832738445) (lf 1639371844329504812)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417811) (lf 14698602707) (lf 958547)) (node (lf 837756402579759250) (lf 139101174472861) (lf 53332555702301) (lf 69826438225983))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 127007486173319) (lf 23757373539)) (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488437388) (lf 14966972615) (lf 69826572574799)) (node (node (lf 117110136283269) (lf 1753174) (lf 117110136283269) (lf 117110136283269)) (lf 516135) (lf 990909030104334484) (lf 2056419)) (node (lf 85837127663781805736230924) (lf 8523341883) (lf 139103053717709) (lf 9445881521099197104318))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (lf 12148056197) (lf 110514274869385) (lf 108203214782563847118798918)) (node (node (lf 26940249612297) (lf 3408241) (lf 26940249612297) (lf 26940249612297)) (lf 16040452239) (lf 62128917192721) (lf 1144046262788341966)) (node (lf 118207768879251) (lf 12685107355) (lf 9076798001593970114710) (lf 17114783975)) (node (lf 86441664369572064459407374) (lf 11806208975238779502624) (lf 69825498701855) (lf 3162371))) (node (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (lf 89464347790445215167578120) (lf 1679437) (lf 57731273269289)) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 132506252353681) (lf 132507192107185)) (node (lf 87971199107208) (lf 33538661785629) (lf 14967087323) (lf 14020088513050675347548)) (node (lf 53328528793629) (lf 1613893) (lf 123710025097375) (lf 3326223)))) (node (node (node (node (lf 9798992004) (lf 3227941) (lf 9798992004) (lf 9798992004)) (lf 123705863954585) (lf 56630687948871) (lf 12986944727638820388896)) (node (node (lf 95117487743109) (lf 3391835) (lf 95117487743109) (lf 95117487743109)) (lf 3020201997) (lf 5436465223) (lf 16175177901)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 1744981) (lf 974899)) (node (lf 981886983952621714) (lf 139100905906333) (lf 68725718556701) (lf 14093884496544365527102))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624773776) (lf 1035945575865442438) (lf 15906709669)) (node (node (lf 96216999387271) (lf 3408231) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 14966972559) (lf 13503521126143398363182)) (node (node (lf 1237015) (lf 1966192) (lf 1237015) (lf 1237015)) (lf 532533) (lf 52232641372183) (lf 1859763)) (node (lf 103914386186389) (lf 8523341855) (lf 8265136760400524181660) (lf 141304359002337))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (lf 6912598055) (lf 128107132035269) (lf 128108608643239)) (node (node (lf 114910844690577) (lf 3359091) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688721) (lf 132506252353743) (lf 1144045712428351662)) (node (lf 118208171532435) (lf 12550824091) (lf 53332287348809) (lf 8523849851)) (node (lf 87421577519247) (lf 106115691323553) (lf 52232641437727) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 3342667) (lf 110511187370117) (lf 110511187370117)) (lf 128104447385737) (lf 7315497029) (lf 15638257833)) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 8855446076609906966672) (lf 141303419347121)) (node (lf 32437673631771) (lf 95507501207548606221221916) (lf 14698569883) (lf 114852565098911132447113276)) (node (lf 53328528793617) (lf 1459212463857246212) (lf 140202699612319) (lf 3178773)))) (node (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (lf 88521223381137) (lf 118211393167559) (lf 141302345474257)) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 5302181903) (lf 16980484269)) (node (node (lf 99516339658901) (lf 1376296) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995749) (lf 102762974726248130400632852) (lf 811091)) (node (lf 33537051025429) (lf 1564735) (lf 139103053766869) (lf 141304358985951))) (node (node (node (lf 4764917767) (lf 3522869) (lf 4764917767) (lf 4764917767)) (lf 99517413531813) (lf 57729796874309) (lf 129757943185572)) (node (node (lf 113811198713999) (lf 3178861) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 53331750412361) (lf 132507192058031)) (node (lf 47830836387863) (lf 532505) (lf 103367511405016791359471638) (lf 8389566517)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 9298167940976408625308) (lf 141304358772929))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 40134926016521) (lf 40134926016521)) (lf 127005338443943) (lf 1044945627757707400) (lf 9076870068535266394278)) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 132505178579145) (lf 62129856913489)) (node (lf 1253401) (lf 35738222026781) (lf 48933972287513) (lf 8523833403)) (node (lf 8191210140627843104918) (lf 141300197728433) (lf 105785658228184424664121374) (lf 3391749))) (node (node (node (lf 110512261177481) (lf 3375445) (lf 110512261177481) (lf 110512261177481)) (lf 1044928033423917192) (lf 14027432133) (lf 16175145161)) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607913) (lf 5839167571) (lf 9445818464107210014896)) (node (lf 10404369013426366930962) (lf 103916399665309) (lf 68725987057755) (lf 141304224653501)) (node (lf 35736342732817) (lf 117111478853765) (lf 140202699514015) (lf 3473689)))) (node (node (node (node (lf 11074084997) (lf 3457321) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 118210990497927) (lf 9445746397716005126304)) (node (node (lf 918828891648401540) (lf 3473761) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 14027448519) (lf 1957999)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (lf 103366241173652) (lf 117112149942421) (lf 2056439)) (node (lf 51131384569877) (lf 4362592287) (lf 139103322218709) (lf 140203773386943))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (lf 11342749829) (lf 99135754527523827993837576) (lf 1892455)) (node (node (lf 927828394321764486) (lf 3244399) (lf 927828394321764486) (lf 927828394321764486)) (lf 11745419407) (lf 62128917192781) (lf 140203773452495)) (node (lf 2080563207) (lf 1531963) (lf 999917328870719638) (lf 1040503)) (node (lf 1302559) (lf 864796144299262110) (lf 53332690001999) (lf 141303419248833))) (node (node (node (lf 110510650499207) (lf 3424585) (lf 110510650499207) (lf 110510650499207)) (lf 126455515512999) (lf 1695949) (lf 9076870067985174806694)) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (lf 97318524493969) (lf 132505178579089) (lf 111225344864161882050265136)) (node (lf 88520954912905) (lf 68723570860061) (lf 6376087635) (lf 17114816731)) (node (lf 1318945) (lf 1153027620231151776) (lf 123710025162959) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3490133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 163831125229612) (lf 14832738501) (lf 1080992019110232232)) (node (node (lf 46731190509573) (lf 86871619387416) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497320592) (lf 5839151123) (lf 9445818463007429755056)) (node (lf 120407194837147) (lf 106115557138589) (lf 53332555767885) (lf 1153060609606779068)) (node (lf 53330676293649) (lf 14295801989) (lf 9371950412022486253726) (lf 3326235))))) (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 56630687899719) (lf 12986944728738600517664)) (node (node (lf 9887797121270329483268) (lf 3473751) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 15906480269) (lf 1639378441399271468)) (node (node (lf 86321931657363) (lf 1277980) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 14430134419) (lf 958515)) (node (lf 981871590655615122) (lf 103915996946589) (lf 68725987057693) (lf 14093884496544902529118))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (lf 123708011454609) (lf 127008023044231) (lf 1892579)) (node (node (lf 43432789811215) (lf 3228003) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 16040714439) (lf 69826572574767)) (node (node (lf 6641530511650192507012) (lf 139652339056726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516119) (lf 120960574849172) (lf 2056403)) (node (lf 88521223397525) (lf 69823216705567) (lf 121510330736797) (lf 9445881518900173848766))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (lf 810742502202318980) (lf 128107132035271) (lf 108203214782563847118798886)) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8781505959783715618958) (lf 123709085573321) (lf 1144046262788341934)) (node (lf 87421443301511) (lf 16845873339) (lf 53332287348821) (lf 17114783959)) (node (lf 88521357615255) (lf 106115691421873) (lf 69825364451415) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 3244363) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 5436448837) (lf 62129453998121)) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 8855446076609906966728) (lf 132507192074417)) (node (lf 87971199090824) (lf 68723570810925) (lf 14832853147) (lf 14020088513050675347516)) (node (lf 18144022437905) (lf 46734412161093) (lf 140202833862815) (lf 3522833)))) (node (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (lf 106113677910161) (lf 56630687883271) (lf 141302345490653)) (node (node (lf 95118293082253) (lf 3440987) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 6376005711) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 123155906297886) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 51132995625029) (lf 1007715)) (node (lf 1286173) (lf 7084401006900703232156) (lf 123709890978005) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 1646665) (lf 15637979301)) (node (node (lf 113809185431687) (lf 3424615) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 16040714383) (lf 13503584176538181550126)) (node (node (lf 47830433718291) (lf 2064508) (lf 47830433718291) (lf 47830433718291)) (lf 434217) (lf 103367511432038939215151174) (lf 1728691)) (node (lf 121506572230797) (lf 106115691405471) (lf 9298167940976811344028) (lf 141304359002305))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 40133852209159) (lf 40133852209159)) (lf 6912532487) (lf 1044949476249747652) (lf 131407277777095)) (node (node (lf 6493974569610265067656) (lf 3391859) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 123709085573265) (lf 1974385)) (node (lf 118208171532423) (lf 16845856923) (lf 48934106505241) (lf 8389615707)) (node (lf 105014032031895) (lf 141300197744817) (lf 69825364418591) (lf 3293443))) (node (node (node (lf 110512261111941) (lf 3457357) (lf 110512261111941) (lf 110512261111941)) (lf 128104984289417) (lf 5167947789) (lf 132506789404873)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 8855446076609906933904) (lf 132507057660081)) (node (lf 50029859676187) (lf 106115557187765) (lf 9224371956933029675162) (lf 14020088509751603462204)) (node (lf 53330676293663) (lf 117111747322053) (lf 140202699579599) (lf 3227925)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375401) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677893785) (lf 127007486189767) (lf 1153045214564942032)) (node (node (lf 112711552966797) (lf 3375457) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 7449862223) (lf 15906480301)) (node (node (lf 117108525703317) (lf 1474612) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 102762974708232082422267924) (lf 811059)) (node (lf 51131384569883) (lf 4362592315) (lf 121510733455517) (lf 141304358953199))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (lf 11611218085) (lf 99135754527527676485877828) (lf 127558517031076)) (node (node (lf 96217938911367) (lf 3309933) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 62127843434569) (lf 140203907735759)) (node (lf 5838675991) (lf 335897) (lf 103367511432038939215052822) (lf 7852433461)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 1826911) (lf 141304224686305))) (node (node (node (lf 79790579942186610048679940) (lf 3342663) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127004935774343) (lf 1044949476249747592) (lf 8781695141208057757862)) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 114912724066449) (lf 62129722695761)) (node (lf 84628054144109948558278664) (lf 68723839311931) (lf 53332287234073) (lf 17114833147)) (node (lf 8191210140627843104910) (lf 141300197728417) (lf 123710025195735) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957384) (lf 14832771277) (lf 16175145129)) (node (node (lf 46732801122323) (lf 85771570872336) (lf 46732801122323) (lf 46732801122323)) (lf 132503030800529) (lf 6107603027) (lf 8892402629997261095088)) (node (lf 10404369013426501148690) (lf 139100906021045) (lf 53332555816989) (lf 139104127525053)) (node (lf 53328528777233) (lf 13490495621) (lf 9371954918371161194702) (lf 3522841)))) (node (node (node (node (lf 13221568645) (lf 3522857) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 127007083520135) (lf 1153045214564843680)) (node (node (lf 918828892453732493) (lf 3490145) (lf 918828892453732493) (lf 918828892453732493)) (lf 12684992653) (lf 14966989007) (lf 69826572574823)) (node (node (lf 99516339626117) (lf 1638472) (lf 99516339626117) (lf 99516339626117)) (lf 99517749035156) (lf 120960574963908) (lf 2023651)) (node (lf 51131384569869) (lf 8523358271) (lf 123709890928797) (lf 9445881521099734106334))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (lf 99517413499013) (lf 99135754527527676485877768) (lf 61029942616163)) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 62128917192777) (lf 140203773452463)) (node (lf 5838725143) (lf 4228358203) (lf 1108007568553951382) (lf 7986798679)) (node (lf 86441664234464075638292494) (lf 1144019321196232862) (lf 69825498701911) (lf 1157564759124345056))) (node (node (node (lf 92919001325703) (lf 3457353) (lf 92919001325703) (lf 92919001325703)) (lf 126455112851590) (lf 1794253) (lf 1908841)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849705) (lf 132506252353737) (lf 13577312605488510795824)) (node (lf 720660063086346376) (lf 35738221977629) (lf 8255168603) (lf 17114816699)) (node (lf 18144022470681) (lf 9445602264933595480224) (lf 140202833862871) (lf 3383707))) (node (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 15906480325) (lf 1941613)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 14430150867) (lf 974965)) (node (lf 102815008776339) (lf 139101174472885) (lf 68725987057749) (lf 1139548160517701820)) (node (lf 87046200935750735069642768) (lf 954875284611965060) (lf 1843297) (lf 3391773))))) (node (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (lf 88521357598865) (lf 47833655336967) (lf 12986944728738600452128)) (node (node (lf 9887797121271134814221) (lf 3490135) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4094042157) (lf 8707854109071898083468) (lf 16980517101)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 14698569875) (lf 1007735)) (node (lf 981886983952629915) (lf 139100905971885) (lf 68725718556749) (lf 14093884496544902529086))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (lf 7084274890716363292816) (lf 963883583378350214) (lf 15235326117)) (node (node (lf 9961593105864873598982) (lf 3342691) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719399) (lf 13893165199) (lf 69826438291535)) (node (node (lf 7822122132367603810436) (lf 1835104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228276247) (lf 1761367) (lf 2056371)) (node (lf 103914654638235) (lf 4228243487) (lf 139103053717661) (lf 9408965512754617893054))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 114912455614601) (lf 108203214755541699262988326)) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 132505178595529) (lf 1080995317645164718)) (node (lf 118208171548823) (lf 12819325083) (lf 48934106603593) (lf 16577781975)) (node (lf 105014166282391) (lf 106115691421857) (lf 52232909938719) (lf 3195139))) (node (node (node (lf 110510650499205) (lf 3260747) (lf 110510650499205) (lf 110510650499205)) (lf 97318121808009) (lf 7315529805) (lf 16175145191)) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 8265082710607389065360) (lf 141303419363505)) (node (lf 1269787) (lf 68723570810909) (lf 14967070931) (lf 14020088513050675216444)) (node (lf 53328528793625) (lf 46734143692805) (lf 140202699612375) (lf 3490067)))) (node (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (lf 123705863954577) (lf 12027736546106405347334) (lf 123710025212065)) (node (node (lf 112710479126669) (lf 3490139) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 6375989319) (lf 139104396091565)) (node (node (lf 117110136283283) (lf 1294366) (lf 117110136283283) (lf 117110136283283)) (lf 4094074901) (lf 102762974726248130400632900) (lf 1007699)) (node (lf 33537319477275) (lf 9298023808194401632412) (lf 139103322218715) (lf 115457101795695841518534718))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (lf 1315079681447624741) (lf 44535120453701) (lf 15906414757)) (node (node (lf 96217938927759) (lf 3457383) (lf 96217938927759) (lf 96217938927759)) (lf 7449468943) (lf 8781650092566125265038) (lf 140203907735783)) (node (node (lf 17044108140551) (lf 2080894) (lf 17044108140551) (lf 17044108140551)) (lf 434201) (lf 103366625961301253300994070) (lf 1126035161941164210)) (node (lf 121508719730829) (lf 140200686117051) (lf 9298167940976811278492) (lf 141304358904033))) (node (node (node (lf 40133852209157) (lf 3178821) (lf 40133852209157) (lf 40133852209157)) (lf 10847144907794660253702) (lf 936859236700815496) (lf 131407277777063)) (node (node (lf 7674566190327676371080) (lf 3506547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672337) (lf 132505178595473) (lf 62129856946257)) (node (lf 711652314142883974) (lf 9224227824150620029082) (lf 53332287332425) (lf 8389615675)) (node (lf 7010483411371519295630) (lf 141300197744801) (lf 69825364353055) (lf 3326211))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 7315496973) (lf 132506789404841)) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833297) (lf 8855446076609772716176) (lf 141303419314385)) (node (lf 32437673615379) (lf 106115557187741) (lf 1810525) (lf 141304224768189)) (node (lf 18143888220177) (lf 13758963909) (lf 122609976598687) (lf 3326229)))) (node (node (node (node (lf 9463472261) (lf 3408169) (lf 9463472261) (lf 9463472261)) (lf 123705863938201) (lf 113812943986823) (lf 1013431976714698912)) (node (node (lf 774704907479523460) (lf 3408225) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906250925) (lf 7449731087) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (lf 103915996881045) (lf 102762974726246480931749908) (lf 679987)) (node (lf 33537319477269) (lf 35738356244511) (lf 139103053766813) (lf 141304358953183))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (lf 99517145063557) (lf 99135164195684672269221896) (lf 129757540286628)) (node (node (lf 113810124955783) (lf 3342701) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 62128917192783) (lf 140203907735727)) (node (lf 2080563219) (lf 4362510361) (lf 103367511432038389123694614) (lf 8523800679)) (node (lf 8117414157133615939724) (lf 140200551866527) (lf 53332690034775) (lf 141304224686273))) (node (node (node (lf 84122371432583) (lf 3375433) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 1044949476249731208) (lf 9076843046387410583718)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 13577312605488510992464)) (node (lf 84122774184073) (lf 33539064504349) (lf 1794139) (lf 16980599003)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 140202833862875) (lf 3449251))) (node (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915941000) (lf 15906513101) (lf 15638012073)) (node (node (lf 46731190542357) (lf 86871082516496) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 5704933395) (lf 9445818464107209818288)) (node (lf 87421711769747) (lf 139100906021021) (lf 68725718605909) (lf 1153060609606910172)) (node (lf 53330676293661) (lf 14295867589) (lf 8265145767599913156766) (lf 3277083)))) (node (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (lf 106113677861009) (lf 127008023109831) (lf 1153045214430625952)) (node (node (lf 918828892453707908) (lf 3514795) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 16040730831) (lf 62129856897103)) (node (node (lf 117108525670533) (lf 1736788) (lf 117108525670533) (lf 117108525670533)) (lf 846776247694688404) (lf 120960574963860) (lf 2023635)) (node (lf 85837127537679366701088780) (lf 69823350956063) (lf 139103322218701) (lf 9445881521099734106302))) (node (node (node (lf 11208351879) (lf 3227961) (lf 11208351879) (lf 11208351879)) (lf 12148121765) (lf 99135754527527676485861384) (lf 61029808365607)) (node (node (lf 927837191354310790) (lf 3342703) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226767) (lf 53331750363153) (lf 131407143362735)) (node (lf 5838659591) (lf 8254873627) (lf 1108003719927611542) (lf 974951)) (node (lf 86441664369572614550798358) (lf 1581121) (lf 53332690001951) (lf 1157564758318907584))) (node (node (node (lf 110511187370119) (lf 3490121) (lf 110511187370119) (lf 110511187370119)) (lf 126455515504774) (lf 1794255) (lf 62129454243913)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 123709085524113) (lf 13577312605488242360368)) (node (lf 87971199107220) (lf 35738221912093) (lf 8255135771) (lf 16846119099)) (node (lf 18144022470673) (lf 1153027620231053472) (lf 123710025162911) (lf 3211529))) (node (node (node (lf 15944059559941) (lf 3359063) (lf 15944059559941) (lf 15944059559941)) (lf 1532077) (lf 13758931085) (lf 68727060930637)) (node (node (lf 46732801122309) (lf 1245208) (lf 46732801122309) (lf 46732801122309)) (lf 434227) (lf 14698586323) (lf 1007733)) (node (lf 120407194820755) (lf 106115557073053) (lf 53332555767837) (lf 1153060608667254972)) (node (lf 88521357631641) (lf 1630279) (lf 53332689952801) (lf 3440925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24c6202854b0a59 0x24ce02b80630015 0x47411e83850641 0x47411b8320926b) (w 0x24e63a58788926f 0x14c249dc73b0756 0x1c3c287493d89e6 0xecc141493f8ec6)) (q (w 0x1c3c3c443af875e 0x1ac00549418e12 0x1ecc30f494380be 0x14d4384852e928b) (w 0x14d623f809a8a5f 0x14e24a3c37b0635 0x21fa4a4c7450bda 0x23a441a494b91d2))) (q (q (w 0x253e2e1893a929b 0x225c4a8c8dd11b5 0x18144aac76312a7 0x256616180bc92af) (w 0x256e390872b0ca5 0x1e724aec69d0f0d 0x1dda4afc71f0e4a 0x258e3ab89618d0e)) (q (w 0x6960d280e10305 0x17447c82d11225 0x1c5c29842d180ae 0x175c23049658e16) (w 0x1c9428f49678bc2 0x1d543bb49698eee 0x25b62a3851292d7 0x1d1429e496f89e6)))) (q (q (q (w 0x41c08b800a92e3 0x25d647488e692e7 0x1d9c3c4897791b2 0x25e63a587390b9a) (w 0x25ee0a081450015 0x1d042a3813d0a65 0x1c7c2a0497d89e6 0x176c209853b8a76)) (q (w 0x48c1f985208a83 0x26064a888c292ff 0x1dda4c1c6d70ec6 0x82c0b149858e36) (w 0xeb41d88282930f 0x262e10481629313 0x225c3fec8dd0ff9 0x1d543d6877a931b))) (q (q (w 0x264608d851e931f 0x21fc4c9c8e910e5 0x243c1088918932b 0x234c3ff4997924e) (w 0x1adc1624999905e 0x218a4cdc283075e 0x824486499d91ae 0x73a486c1630446)) (q (w 0x1d543bd499f876a 0x268e1be898e9343 0x239c4d2c8e91129 0x1c624d4c609134f) (w 0x18623eec7dd1196 0x243448b48cb8f66 0x88c1058908921b 0x2462484c163121a))))) (q (q (q (q (w 0x2436496892f0f5a 0x26ae45788c71109 0x11643fb88bd10cd 0x219e46e88748fef) (w 0x225430148bd912e 0x26be33b8630935b 0x180c43fc9a510fd 0x68c4cc83109363)) (q (w 0x26ce43f852c9333 0x22724dac4190cad 0xcfc0ba489d913e 0x106429f41758abe) (w 0x157e4698876867f 0x14b44dbc70f0f09 0x267e104899e9373 0x180a4ddc7d911e1))) (q (q (w 0xfb428e49bd917a 0x26fe192878887db 0x270627985450a21 0x14ea4e1c7550ef1) (w 0xe743c449c58836 0x27264748844938f 0x73a4d0c7ab1341 0x1c8418d49cb83fe)) (q (w 0x273e1728282939b 0x7424e8c2f307c1 0x137430f49d383fe 0x275e33e877c93ab) (w 0x247a4ecc8e91181 0x1dfa4edc9150236 0x1f6440049dd8d0e 0x209444988689003)))) (q (q (q (w 0xa0a4efc27b08b2 0xc1c18d49e18d6e 0x2a4f2c10f13c7 0x125c4dc49e7821e) (w 0xbcc1ec44938926 0x27a620d800a9373 0x1bca4f5c2330641 0x1dea4f6c6870d6e)) (q (w 0x1c0c28c49ef86fa 0xed41ef45118a22 0x1f4441349f18412 0x13f428f482784f6) (w 0x27d6023827293e7 0x24ba4fbc3890ef5 0x1d6414149f98e72 0x181c4d3893a93f7))) (q (q (w 0x114c239845493fb 0x2806149828293ff 0x182a501c68d0efd 0xe2418d4a05917a) (w 0x27264e488e6940f 0x21ea28cca050a31 0x17544e24a09913e 0x28362c684609417)) (q (w 0x22a2507c5df0a75 0x1d443c44a1191d2 0x28563ab856c9427 0x1bca50bc20902b9) (w 0x209413d4a198d0e 0x286e2cd89a0904b 0x1e1c4ecc9d911cd 0x19c412a8274943b)))))) (q (q (q (q (q (w 0x28862d089f6943f 0x1182511c7bb0df1 0x187c251856308f6 0xb043634a258c3a) (w 0x28a63ce87a1144f 0x11844b38a2b8eb6 0x14c2516c4c509a2 0x50c0054a2f9282)) (q (w 0x592519c1491463 0x68a51ac2150226 0xbcc13a4a378b0a 0xe0c1f04a398cf2) (w 0x48c4f34a3b842a 0x28f62c2876693cf 0x181a51fc3f10a41 0x1c40b14a4183ea))) (q (q (w 0x29161fd85209487 0x291e23984770c61 0xf5a524c3f70a39 0x592525c2b90566) (w 0x15a42fa4a4d8222 0x293e0eb81cf0946 0x1cba528c3f10c69 0x168c5244a538ebe)) (q (w 0x11644ce88b89493 0x8b431948b98d56 0x220e469888294ab 0x29662968a5791da) (w 0x226442dc8d310b5 0x182452ec43d14b7 0x29863aa879c94bf 0x962531c8d10f91)))) (q (q (q (w 0xa6c13b4a6584c2 0xa0a533c699052e 0x234c40c4a69870e 0x29a61ba8a6894d7) (w 0x11640018a6310c9 0x25564aa860094c7 0x29b63ea88db0ecd 0x182c537c9530ecd)) (q (w 0x18244d2883494e3 0x7b41cd85bf0652 0x26964688864906b 0x1ce4539c5bd0a59) (w 0x21d446e885894eb 0x15b253cc43514ef 0x18c253dc17b0b2e 0x1a443194a7d8d22))) (q (q (w 0x2a0611f831894ff 0xdde1bb838b0505 0x1f3a1c5c9a70f11 0xc1c07547cf8fa2) (w 0x2a0e02382588fa3 0x170c478889d0c01 0x227c4434a85929e 0x14b241dc83b150f)) (q (w 0x213c1f44a898e82 0x2a2e22c88610f8a 0x1e22546c10b13c5 0x3f42894a8f8e92) (w 0x1d9a548c7350afe 0x254c3054a938e96 0x26ce4d98604952b 0x1d8a54bc8bd0c09))))) (q (q (q (q (w 0x144c43b87d711be 0x2a262798a8890ef 0x181254cc4bd0c15 0xa5c3784a9b94de) (w 0x21fc3024a9d8df2 0x2a863ae8282953f 0x1fd242fc89f10bd 0x19f437947f58fb6)) (q (w 0x2a961bf89889547 0x2a9e10183e107be 0x237a554c4c30c11 0x1d8c2888aab8abe) (w 0x18cc31a867d07c6 0x1c3c2894aad8e62 0x237c43d8aaf8ece 0x20bc41887d70fb2))) (q (q (w 0x1f2c3e480028faf 0x1f5e39887d68f97 0x10de2888a77086d 0x1ce4289899514e5) (w 0xacc1ec47d989e6 0x5e40e9482f8572 0x29ce2818a5290f7 0x1a0a235c46b0ec5)) (q (w 0x116443087c51166 0x2ac6076851090c3 0x20f240ec7db1039 0xc1c005483d8fb6) (w 0x2ad612982829567 0x2ade25e86650879 0x20ca55cc179036d 0x296c30547db8fb6)))) (q (q (q (w 0x208e411827a9067 0x116252dc70f0ec5 0xdb41414abb90ca 0xe141b98282957b) (w 0x2b063878766957f 0x1f5443a88db0a1e 0x231646388c48fab 0x182c3708ac39136)) (q (w 0x17ac0bd856c958b 0xb9c1414ac78eb6 0x2b2614c831a85cf 0x1fcc42ec8c710b9) (w 0x2b2e53b85148fe7 0x1df2566c0890371 0x1a4c3194acf8d26 0x2b4e388878895a3))) (q (q (w 0xa56ac8670fe1 0x1e123e1c7c50f86 0x144a3e2c8871376 0x17ac3d349bb95aa) (w 0xf8c2874ad58eb6 0x2b6610683d695af 0x2a7e2de8a9f14e9 0x29d256dc7550f3d)) (q (w 0x15bc28f4add89e6 0x740054adf81da 0x2b8e1fd863495c3 0x2a572c3ab12f1) (w 0x5dc0da4ae78052 0x2bae388876695d3 0x14bc576c87f0c11 0x2bc61fd852495df))))))) (q (q (q (q (q (q (w 0x1f62579c3f10a39 0x2bd607e87350afe 0x34c066847909c9 0x2be603780d295ef) (w 0x2a4257dc17b0369 0x2bf6279857f140a 0x2a6a57fc0ed02bd 0x2c06399836703c6)) (q (w 0xd2e1a6834b0e5d 0xd3634083650ec9 0x180225cc4b90c01 0x26744484b0390fe) (w 0xaec05e499d88b2 0x2c1e03a8164960b 0x14ca584c2d50785 0x20ee3a083291076))) (q (q (w 0xc7255ec3791579 0xbd457c4b0b8486 0x2c3627e852095f3 0x2c3e2e6839f0f11) (w 0x25bc555caab0ecd 0x1ccc1b380fd0b16 0x1be423b86f29623 0x190c386878e9627)) (q (w 0x10142e6852e962b 0x1c4c3214b178a9a 0x2af258dc5331633 0x2c761ef83db05be) (w 0xeba58fc58b12dd 0xdf43bc83db0d26 0xbac1d74b218eaa 0x18da591c3db07c2)))) (q (q (q (w 0x8fc14b83190e56 0x2c961ed83e1075e 0x1de439382930631 0x130421e4b27852e) (w 0x2cae05c81d49653 0x162c555caab0a25 0x2cbe398874b165b 0x1e12598c0af01a5)) (q (w 0x162c2894b338d3a 0x5ac0b689de966b 0x27664ec86de966f 0x24ac34e8b398f0a) (w 0x2cee3a584b109ba 0x1b2259ec8d311d9 0x6e259fc4c509ba 0x1af41414b41811a))) (q (q (w 0xadc14a82f89687 0x10fa5a2c3df07b6 0x176c29c4b4794ee 0x2d2e40e82629693) (w 0x14e25a6c2430015 0xc825a7c5030baa 0x5525a8c3e10526 0x1d2c4974b538256)) (q (w 0x24ba5aac7b30ece 0x14040054b578b9a 0x24f44ca851296b3 0xdbc1bf828296b7) (w 0x2d7e2f287a096bb 0x5525b0c3e30c6d 0x26ac29949bb9376 0x1fcc0aa4b638c92))))) (q (q (q (q (w 0x16c430a47f3887a 0x2d9e25286c896cb 0x2da635386a913bd 0xc74290824316b1) (w 0x191a5b5c9e707e2 0x17144ef4b6d8e26 0x119c34083a30752 0x1b643c38785091a)) (q (w 0x234c46088ed0dbe 0x192445488ad11d2 0x1a7439b874b0492 0x22a650e86de891b) (w 0x14ca50ec03902c5 0x10142a3896f132a 0xc725b7c4f30e7a 0x2dc608b81650036))) (q (q (w 0x25ea5b9c5cd1275 0xf7a5bac20b16e2 0x22c43234b7785c2 0x1c564438715113e) (w 0x1d9a443c70d0c85 0x1c5441d4b798b16 0x62238ac73d0a66 0x20ee0eb81cf0bb2)) (q (w 0x2dee2cf84d10c3d 0x22b25bec16d0ac1 0x264c4734b3d967a 0x2ce63a58b389327) (w 0xf6c1f082ed1311 0x22be46388ae96ff 0x41c4b980351075 0x177c30e483b8226)))) (q (q (q (w 0x132c2ed861c9703 0x2e160358a4c9707 0x57a5c3c0a3166d 0xc825c4c1630032) (w 0x41c4994b8b8226 0x2e36110816302be 0x26245c7c2b307bd 0x26225c8c379157a)) (q (w 0x2e4e1ed83e105d6 0x262416f80af0589 0x2e4c1bc8abd1722 0x2af417583e09723) (w 0x2e5658e83b3075e 0x2db42994b97844a 0x2e6633986f896db 0x39c5734b9b89ba))) (q (q (w 0xd3a5cec51f0a4a 0x295c49e4b9f82f2 0x6400d83209743 0x2e9619a88fe9747) (w 0x13cc5b989930a25 0x248c48787310b16 0x24b449789db120a 0x10c50e499381da)) (q (w 0x9845258259174f 0x28740054a4b8446 0x2ea608381170446 0x41c5d480430015) (w 0x2b842904ba9822e 0x1ea570c72d060e 0x184c5b5809f01a2 0xc745b88b9d0b32)))))) (q (q (q (q (q (w 0x248a5d5c16515c2 0x2dd4519890f16e6 0x18da5d6c3130036 0x13043708baf8cfa) (w 0x7447c891d0cca 0xc1c00589331286 0x23ac5d6831d0e56 0x2d5446d88dd1186)) (q (w 0x2eac48f858b0e62 0xd44111826102ca 0x24141be892d06f2 0x24bc3dd892b06f6) (w 0xacc02188c38f66 0xf7c0af8abd0576 0x2ea41118abd0566 0xe412c4a4b9496))) (q (q (w 0x28744b94ba982ba 0xae411182611752 0xae40218258943b 0x2ec634387789753) (w 0x9845258ba91439 0x292e11f8320943b 0x2802510c7b91441 0x2e845b94a01856a)) (q (w 0x2ece3a0813d0b9a 0x3b40898b351209 0xec32b4bb58e62 0x2d461bc8b50976f) (w 0xc6c19083051401 0x46c2904bb987c2 0xbe426680ce9777 0x118404f803d0d0e)))) (q (q (q (w 0xad414b815712e6 0xf6c5dc859f0b1e 0x28843bd877907c2 0x2ef611187b906fa) (w 0x1de43438b8d05f1 0x2c9c1418349177a 0x2ee41f08117056a 0x984496837d07b6)) (q (w 0x1ee44964bbd8446 0x26043704bbd977a 0x151c4c949818ec6 0x196a4c9c9db1246) (w 0x24a43a3869b0c4a 0x16d45dfcb390d3a 0x1d844c489930a76 0x24bc47c891d0982))) (q (q (w 0x2f063dd892b0f66 0x1cac04c847f0c6d 0x2f0411f83190546 0x25cc01d8b89079a) (w 0x247426089810cfa 0x23e408381631286 0x44c482858b171a 0x88c0af89db0e62)) (q (w 0x1ecc497874b0616 0x264a04cc7bb1256 0x20ec390872d0a7e 0xde411f80990632) (w 0xec39d876104fe 0x44c0b189730072 0x24bc185822302be 0x196c33d40998f66))))) (q (q (q (q (w 0x1c8439582b70c66 0x2f0e1eb831905f2 0x23741d588eb0f0d 0xb1446d890f0d36) (w 0x2af41e987671076 0x1cec111835106da 0xd43d9892f0e96 0x162c4b980390e62)) (q (w 0xc2c4ed8113120a 0x189c3168654978b 0x118434e84871252 0x176c308860d1672) (w 0x264c29d85b50baa 0xbe414082b71076 0x2f045e283d71786 0xe42608099012e))) (q (q (w 0x44c4b9803b11f2 0x57c0b18b89171a 0x24ac3b082230616 0x1ecc497873b0f76) (w 0x2cec4944099885a 0xf8c229844f0cd2 0x239c47488730a2e 0x13cc2e68b73123a)) (q (w 0x162c48789231326 0x55c4bd8a330e62 0xc2c076811713b6 0x2414497873b0ec2) (w 0xdc1e988c28c1b 0x2aca41dc22302ca 0x185a461c31b1746 0x117c25584c50b62)))) (q (q (q (w 0x50405d8b6b08b6 0xdc4a1807101ca 0x19ec00e86348c2f 0x1cac183865b0016) (w 0x247a59cc31d0e42 0x1954398862d1776 0x64449487670c4a 0x98c0e081c30492)) (q (w 0x173446c8815100e 0x39c474884d0756 0x239c479890f1246 0x2eb45ba8a330016) (w 0x2ce411683130486 0x20ec05082c30c2e 0xdc4618351157a 0x241430681650096))) (q (q (w 0x1eec3b0822304c2 0x4ac3d9892f0e96 0x28d401b88c28323 0x2ea59cc37b0226) (w 0x109c519814700c6 0x230c41d8617094e 0x644022897302ca 0x1d841118a1d1672)) (q (w 0x26433e89808323 0x1cc42c5891d0982 0x25cc02f88f9120a 0x58c5c6811313b6) (w 0xc2c130819102be 0x1d2c3dd892b0446 0x2cc204cc7b3125e 0x60c2b6419187a6)))))))) (q (q (q (q (q (q (q (w 0x131459f84610502 0x1c6c38f86110c26 0x195c32a845513fe 0x41c4b9897b008a) (w 0x58c51a8165022e 0x20ea308c7b30446 0x57c46189470c2e 0x17c4a18973060e)) (q (w 0x24a43128a1d0c22 0x19743328661123a 0x1d84111892b0132 0x265449e40998f76) (w 0x196c391879e8c23 0x11ec2d846138e86 0x187430f844f0ac6 0x1cac18c461789ba))) (q (q (w 0x112c4b3861c9077 0x1c74516444b87de 0x1e8a4cac44f0c6e 0x112c4b386330e46) (w 0x25124cac99507de 0x265434c84d10902 0xebc1ef82b70c26 0x25161bc8abd062e)) (q (w 0xa5c4cac83b0c65 0x2c941d7844b047e 0x185c4a283db07c2 0xebc35e86128897) (w 0x145a309c379157a 0x114c47483e310e6 0x18345b9865d11ce 0x3b43b0844b125e)))) (q (q (q (w 0x24142c587310236 0x25cc0228043146a 0x248c279897b121e 0x276c0b181171466) (w 0x112e185822302ca 0x1e6c1fe84730c39 0x184c32d83db164a 0x2dbc49486250e86)) (q (w 0x248c225891d1326 0x1cc42c58043008a 0x276c4b9897b1466 0x241407681170236) (w 0x58c51a81650256 0x112e3b082230616 0x112a306c4c1087d 0x1cac18e444b8132))) (q (q (w 0x251627e8bba8c2f 0x16c2516c2b70f3d 0x1ba430e861f0ac6 0x11dc30f46e98d12) (w 0x1ba434c8481164b 0x185c31b863515c2 0x1ba600d801d16e2 0x34437b8485013d)) (q (w 0xb045cd807b09c6 0x2cee17083df057e 0x2cda3e7c7cf0005 0x77c0d081a30102) (w 0x11643a68b7c967f 0xc3e488d110ca 0x102c2068b3f01f6 0x1ffc44688850a6e))))) (q (q (q (q (w 0x206440d88d3118e 0x259c124846304c6 0x1d0c3d189290b6a 0x13cc2c587410e36) (w 0x98c12489288f93 0x237431888170cd2 0x1d9c30f88db0902 0x1c8c4b384d107de)) (q (w 0x1f243cf87a50e92 0x1cc42c58ae5125e 0x18943a186528f93 0x1f2432e86611252) (w 0x24bc15283df056e 0xebc398858b15ca 0x1cc42c58ae5125e 0x1c45b588f9123e))) (q (q (w 0x2eca3e4c04b0446 0x126c06848178a8e 0x163404f865508c2 0x2eec28f83f70c5a) (w 0x24a43128817123e 0x23a440a82630492 0xb042e6893911ce 0xb7c4978393057e)) (q (w 0x1ec3328b97163a 0x2cec49587c9123a 0x39c3a0831d045a 0x243c49180d7060e) (w 0x1ba44bd8a330016 0x2d444828351157a 0xdc50e8b391186 0x88c130812b02ae)))) (q (q (q (w 0x112c02580990ec2 0x1f262ea853a81af 0xb841ef82c10ded 0x20662ee853a902b) (w 0x205626b86891029 0x14ec3e485db08c1 0x173409e86109037 0x1846491896f0a8e)) (q (w 0x243c39d88151036 0xf7c4cd8989125e 0xdb41bc8abd05c2 0x199c3a38656902b) (w 0x13d45be48658c4a 0x1aa459f836916d2 0x2234476878f0d4e 0x1aa63a5858b0ffe))) (q (q (w 0x1aa43318a6b04c5 0x118c43289290492 0x1cec29d881b0b6a 0xc6439d822d0c22) (w 0xebc19d8305125e 0xad4176890f0506 0xf6c1f08b7f0726 0xcee2c58731102a)) (q (w 0x16d4497873b177d 0x24ba308c53b1032 0x184e1a88613165e 0xbe411f82970c6d) (w 0x184c1ed83e1056a 0xf8c20289290c4a 0x237442c843f087a 0x13cc4b7854710ea)))))) (q (q (q (q (q (w 0x199426086111246 0xd448e833b1256 0x1cc42c580390076 0x25cc47c89051286) (w 0x3b4089810713b6 0x98406b815f171a 0x12c04c82230616 0x59204ccbbd0896)) (q (w 0x2a06bc9731266 0x59401b81430dd2 0x5440038b3a8677 0xde41bd8abd1312) (w 0xdf41ef833b006e 0x5941f0837906f6 0xb4c47c433b8446 0x2c49580630897))) (q (q (w 0x243a308c0370286 0x2624398858b12f2 0x24144978923123e 0xdec1bc86110726) (w 0xcec1ef83e106a2 0x88c0b28261058e 0x133406846118132 0x16642c6809f08c2)) (q (w 0x2dc418e88f9173a 0x2af457082d3057e 0xde41bd83df1256 0x59401b82c707c2) (w 0xebc30846138446 0xf7c130833b0c26 0xb1c11183e106f2 0x25e4491433b8132)))) (q (q (q (w 0x162c398892f121e 0x247c1d789891466 0x45c08d8393120a 0xde41bd83510676) (w 0xb1c11183df07c2 0x205448e433b8132 0x1cc401d8039006a 0x247c00589430b16)) (q (w 0x2e240b1837b120a 0x57c08d810701da 0x88c1f0833b0446 0x112a308c099058e) (w 0x1844225c92b171a 0x192219dc0990676 0xcec4964611880a 0xb1c11183e106fa))) (q (q (w 0x50c06b433b8132 0x11ec50640d78292 0x2eac290851f0166 0x2af44878817123e) (w 0x504073891d06f2 0xdc49980711186 0x1ecc4978b3902ca 0x35c49187b9125a)) (q (w 0x137c48e40b38446 0x25ec01e899301a6 0x2cc08b815712e6 0xb4c47c8b3901ae) (w 0x1eec3d9892b0896 0xc2c130833b0f72 0x26604c82c70446 0x2c3a059c0a901a5))))) (q (q (q (q (w 0xe7c4bc40d78e72 0xcee140838e81cf 0x1a741e189c90f19 0x184e19889188897) (w 0x107422a40998132 0x1ba6564831c8d53 0x5423ffc5dd12e1 0x112a40ac007000a)) (q (w 0x39a1cfc5cd073e 0x39e1b0858b0e62 0x6e2225c84d1095 0x295c298481b8042) (w 0x1a742028b629097 0x2a843cf48658e72 0x1374336845490eb 0x15242798b2e9187))) (q (q (w 0x153448e48db81ee 0x8444c483de91cf 0x26604c8ba49267 0x25be0048005024d) (w 0x22b24b9c5471279 0x166c28f48ad91a6 0x264e15b8aa091a7 0x266e1c083710505)) (q (w 0x272639a80fd1669 0x283613e82810721 0x2d6a50ec6250ca1 0x742904a6b89e6) (w 0x2b86202852c9593 0x2452403c84d100d 0x26604c8b0f865a 0x2a82461c41d1185)))) (q (q (q (w 0x2ce63d287a10d6e 0x269622c89a510a1 0xf8259dc67f1515 0x18da5adc37905da) (w 0xedc3d04b6b8e46 0xf6a5bacaa10506 0x1e925bec37d1772 0x5423d1c7a30e36)) (q (w 0x12b44ac47a5860e 0x14d6011853492b3 0x251a582c03f1609 0x18450f49478226) (w 0x2b762a28adc943f 0x2572498c73d1261 0x1cec4e34b8d8e6e 0x2c5e0998b16938f))) (q (q (w 0x2c9a59ac7311669 0x15143ec4b27870e 0x2bf62a28afc8fb3 0x124a5c9c20d1725) (w 0x161458044938b92 0x2d8e39e8b629603 0x2c5243bc73110ed 0x1cf41cf4b158e6e)) (q (w 0x219632f8864873f 0x20d25c8c20d1721 0x198424648358e82 0x1f363e68002891b) (w 0x52001c7c70005 0x1f9c06e40158fa6 0x3763f480dc8f8f 0x9ea3e9c81f04f5))))))) (q (q (q (q (q (q (w 0x20a4158427b9042 0x1f9e43184588563 0x11623f4c86908b1 0x21b4238445990d6) (w 0x207e437849888e3 0x158224cc8710931 0x223c2b048219116 0x158644685609053)) (q (w 0x188a431c8a50c45 0x228c3114869914e 0x21ae46687188c47 0x201238cc8cf0e31) (w 0x23a440f480591d2 0x5646e8014903f 0x21aa410c8dd1041 0x231c238486b91ba))) (q (q (w 0x1f1e44f87c688e3 0x20a224cc89f0931 0x21344014829913e 0x1f9642687e49007) (w 0x1f4a06ec84d01b9 0x235c00147d391aa 0x9ee46b827a8007 0x188a3f3c8d70fcd)) (q (w 0x23443f6462391ae 0x202e468880a8fdb 0x20fa408c8d11021 0x2344428483f91a2) (w 0x21464688852909b 0x1fe2429c8d110c5 0x224c3e647f99126 0x1fa644987e88f9b)))) (q (q (q (w 0x1fea3f1c8430fc5 0x210c40947fb9086 0x1fbe42187ee9027 0x20223f0c8430fc1) (w 0x151457a48099086 0x124e39c84929087 0x20d2431c7ad1641 0x17c4614835827a)) (q (w 0x13741fa845690db 0x1a2c1c7486f8ce6 0xc8418e8633060a 0x21c633a82390c2e) (w 0x1bc634484d70de1 0xc6a445c29f0ef5 0x1c9c3ae86e9071e 0x8e4183831c911b))) (q (q (w 0x137433c8454911f 0x1e8416083ba9127 0x1f2a44fc75514c2 0x14c429784fb080e) (w 0x6fc5c381c09147 0x264a452c1c1014a 0x1e84453c7a3052a 0x17c41da83df07b6)) (q (w 0xecc1ef48c38e8a 0x23362a8891e918f 0x29a467c5551531 0x17c448740a78fc6) (w 0xad415f80cc8fc7 0x2356012831891a3 0x235e27b84f514c5 0x146246ec4bd087d))))) (q (q (q (q (w 0x10fa474c57f01ee 0xa5c4fd48339066 0x1e824c9c77f0ef6 0xb7c14149fb8eaa) (w 0xe4c1eb4a9985d6 0x284e2dc8a1295eb 0x2c8625b84bb08b1 0x14fa5c3c7270ef9)) (q (w 0x9c0934b978e4a 0x2eae1828b9e973b 0x1d5c2f4850314f5 0x2eb654c88f894f7) (w 0x22d63f488b50d09 0x284c5dcc9a70c09 0x1812509c5710b72 0x27ea5dec5710b72))) (q (q (w 0x25042894bbf8e8a 0x225c44a886712ea 0x179c2304bc18c0a 0x2b6c5df84a91787) (w 0x2a40eb4bc58e8a 0x17c41da8bbe978f 0x9243234bc98f5a 0xeac2e1878c9797)) (q (w 0x2f3e20b844e979b 0x270c5e284810ef5 0x164c2304bc58eaa 0x1d544e1877b0902) (w 0xfb62d183ec97a3 0x2f4e2f785e908c1 0x19e044806701a9 0x332059c05b0165)))) (q (q (q (w 0x1e225eac0a9011a 0xed44fd43a5874a 0x5344e24bd78f5a 0x23cc40381be97b3) (w 0xdae420836a97b7 0xd6c420c74f0ecd 0x2f763a287a686b7 0x19e03380b30015)) (q (w 0x2f7e0a5814d0015 0x29825f0c7ad1385 0xaf45344be38f52 0xd561aa884097cb) (w 0x1be2420c4950c85 0x10643284be78d5e 0x2fae27e852297d3 0x1aaa5f6c4fd067d))) (q (q (w 0x1d4c3c346ab9176 0x148423d85ae9177 0xe1c34789c297df 0x2fce05680d297e3) (w 0x2fd605884cf01a1 0x2fde3b1867d0df5 0x1e9a033c20100cd 0x43c51f4bf98e46)) (q (w 0x2ff627e854297f7 0x143a52eca5d0c15 0x1c1c3c54bff89ea 0x165c230478b8f1a) (w 0x1d643be45a98b52 0x300659e878a8f1b 0x2ce63d883af1671 0xbb417083af10e9)))))) (q (q (q (q (q (w 0xea441248758f62 0x301625886029807 0x301e336841908a9 0x302626384d308c1) (w 0x24e2605c7590ef1 0x1a3c3bc4bb99772 0x2a6a606c28314d2 0x16e455d4c0f8e96)) (q (w 0xb0455e4c118b82 0x8345c98b91163a 0x2e4e2be86049723 0xa0a609c5850c09) (w 0xeba176c2ed05c2 0x1c9c18e4bf197e2 0x305e1bd8320982b 0x2f2a60cc41308c1))) (q (q (w 0x2b0c3034bcb8e7e 0x307627e897e9837 0x195c32882bd04b1 0x16c270845484b3) (w 0x308645e8510983f 0x308e22a801d0899 0x14823c9c7930e5d 0x22f42894c25821e)) (q (w 0x235418d4c278c0a 0x2efc5138a6091ab 0x2efe282800a944f 0x30a630289a70f09) (w 0x25aa615c74b0f09 0x332616c68d0b46 0x269c49c4c2f8152 0x30ce098890a9863)))) (q (q (q (w 0x2cd261ac49f0d91 0x100c4204c3781ee 0x30e62aa891c9083 0xe4c1cd87e30f4d) (w 0x34c00b80d08fc7 0x30f62f385389877 0x193461fc4a50851 0x3106071818a8c9b)) (q (w 0x16b2621c4bd0c01 0x18222d6c5b308ba 0x27a2d9c1f9097e 0x311606880d3002e) (w 0x281e3908113140d 0x178c623c4c50c39 0x1a743a589829893 0x74415f80bc9307))) (q (q (w 0x117c2ec8c4b83a6 0x313e40a8128989b 0x3146035811702c9 0x2d463d98b51075d) (w 0x1b7a629c8c50dad 0x1abc43a4c55918a 0xd0c0c44c578e86 0x176c01d842898b3)) (q (w 0x2eda62dc53d0a7e 0x1a2437d4bb78072 0x317e1f18bae98bb 0x8b4630c7db0621) (w 0x31964a9860698c7 0x14c2633c70f0a61 0x2f82634c60510fe 0x1adc4cd83d90dc6))))) (q (q (q (q (w 0x1d2c58046e395b6 0x29b44754b018b86 0xd9c49c874b18d7 0x1c3c54d4c6d8b0a) (w 0x219c39a89c906ce 0x31be2be8605112e 0x592638c7ad15b5 0x26fc2984c7380c6)) (q (w 0x1d044a58975137f 0x1d9c187851298eb 0x1d2c63a88d910e6 0x151427987350afa) (w 0x31e626186e098ef 0x2b1263dc05f0015 0x10a263ec2d50986 0x58a63fc53d0946))) (q (q (w 0x15c1038c81828a 0x1a7c20186429907 0x321e34e878a990b 0x322636f8ac30c15) (w 0xf6a645cc531135 0x323e5ad8c8d875e 0x324602b814902c5 0x5924f1c10713c5)) (q (w 0x31a2649c15f006e 0x27c264aca9b0e1e 0x185c31a4c978f62 0x326e25884509933) (w 0x2a543b64c9d87c6 0x327e38e8634952b 0x1e22650c8671521 0x8fc3194ca38ea6)))) (q (q (q (w 0x12c40694ca58d16 0x4f45354ca7815e 0x32ae07e8a6a9953 0x1cb43be862f0a45) (w 0x31d2656c31b0e4e 0x2a7a63ac8950dfe 0x18943194caf880a 0x32ce4a585309963)) (q (w 0x2e4a65ac7391271 0x13f429f4b938aa2 0x32e61f88524996f 0x14ba371cbf10dc5) (w 0x169c4c74cbb880a 0xe2c3024cbd8706 0x32fe35187848717 0x1a8c2008493103d))) (q (q (w 0x190a249c9751296 0x19f462949ab9356 0x1cdc5994c539136 0x330627e851c9667) (w 0x29aa00ac0870029 0xde454040878e72 0x83454c83d69503 0x3316028860c9987)) (q (w 0x2c6e4a58a111635 0x10f2663c2b70f45 0x6540df4cc990ae 0x332e2798864832b) (w 0x16dc666c4f918d1 0x254c3b64ccf8ae6 0x33462c0867f119e 0x144a669c4dd0c39))))))))) (q (q (q (q (q (q (q (q (w 0x147a2acc5590ab6 0x29322adc51d004e 0x7c43054cd580d2 0xc6c1838ae699af) (w 0x15fc2884ae78642 0x1adc3d14cd981ee 0x1e8c16181d699b7 0x2aa60f58aa899bb)) (q (w 0x337e2df81e318d1 0x15a430c4ce1827a 0x138c30d4ce38aca 0x10543284ce58f6a) (w 0xc8220ac7430d76 0x1abc3ce4ce78472 0x17843d14ce98e86 0x33b63a3853e99d7))) (q (q (w 0x1d54677c3830ef5 0x8240af4cf18f5a 0x33d603a816099e7 0x1de219fc747067d) (w 0x33de34987550702 0x1df2118c80b0461 0x133430e480b8d22 0x14f4251853e99f3)) (q (w 0x33f6348877e99f7 0x33fe103806f02b9 0x148266cc55119b1 0x147a680c51f08f6) (w 0x1d2c4e34bef97de 0x340e1c983de938f 0x14f2682c5990a49 0x14ea683c539008a)))) (q (q (q (w 0x342e0a68d098842 0x1b2262cc1a718b1 0x195c32882570952 0x343e34386329a1b) (w 0x261a688c0430a7d 0x16f44e34d1380ba 0x345e02e82749a2b 0xf5a68cc4210a85)) (q (w 0x1744c54d1b9312 0x347e20e84529a3b 0x348638d87251a0d 0x21aa592cb250efd) (w 0x177c5ec4d2385fe 0x34961f7844e97b3 0xbcc37d4d2789a2 0x34ae08d8cb89a53))) (q (q (w 0x41c183850501d5 0x282c2304d2d8286 0xae41ef4a0b8a82 0x1a1c6054d2f84e2) (w 0x34c615a86f69817 0x21ba684c1491a11 0x349c505486f80d6 0x282e02f81490836)) (q (w 0x28fa693c2a10d31 0x189431a4d338a02 0x28562ea8a149a6b 0x1e8a69bc7b913dd) (w 0x1dda69cc49d093e 0x11dc28e8d3b8e4a 0x88c30e4d3d88e6 0xb5426086de9a7f))))) (q (q (q (q (w 0x350e14f86989a83 0xcfa6a2c5031a0d 0x26a43c5433f8a0a 0x136c04780d49a8f) (w 0x352e26386f89a93 0x353637d849f0de5 0x28fa6a7c6b90de5 0x10a429c4d5189fa)) (q (w 0xdec0898ce69aa7 0x27ce08d89f29aab 0x14f2660c3f11981 0x41c4474d578a06) (w 0x356e26e84569ab3 0x58a699c1091a65 0x166c28e4d5d80be 0x166c3d5896a9abf))) (q (q (w 0x358e08d831c9ac3 0x58a6b2c45d0bf1 0x5f41a74d6780ea 0x2eae1db8baa9ad3) (w 0x14ec29e8425177d 0xadc3644bbf8e8e 0x8e418283189ad7 0x273e16c89ce9adb)) (q (w 0x35be12982dd04e9 0x15fc54881e3152d 0x35c63a18650952f 0x19625f6c74717d9) (w 0x277a6b9c6af0e86 0x255a6bac3a30752 0x255e398857d0e96 0x30a26bbc0290489)))) (q (q (q (w 0x3212614c57d0e96 0x8444614c858cbe 0xddc3c648c38f66 0x140c50a43778506) (w 0xd1c0c4478d8b1e 0x13142688460942b 0xa7c1a082829af3 0x9ba6bdc77b0eee)) (q (w 0x9ba6bec021002e 0x30f26bfc0250032 0x74261ec7450a06 0xd9c51e4d81942a) (w 0x7ac3044a3d8e96 0x1a5431b4d83897e 0xb0c25686c69b0b 0x16141b08a9a9b0f))) (q (q (w 0x362625e8a5c9537 0x14c26c5c5c30c09 0x1cb418e49b7936e 0x363e11f8ad09b1b) (w 0x339a6c8c20907b5 0x19dc4ca4d938236 0x18945f449958472 0x365608b832097d3)) (q (w 0xff2600cc010c89 0x3b45564d9788fa 0x366e11183de9b33 0x36763a585bd0f09) (w 0x2fea6cfc4bf0c15 0x82468d4bfb8a02 0x36861b68d6c9a37 0x2d6c55e83af16ed)))))) (q (q (q (q (q (w 0x1ad46a54b77991e 0x352e23b8456991f 0x2ec26d1c7b512c1 0x1c942914da58f52) (w 0x36a635b899a9b4f 0x187a598c2db1661 0x1a40b24dab893a 0xcfe0a1833e9b5b)) (q (w 0x1bea6d7c02907f9 0x2c926d8c68d09ae 0x4645f74b258b3e 0x36d62ce851e9b67) (w 0x33da693c4851a4d 0x11d469e4cf78f5a 0x35be3378d6e9a7b 0x2f324b1c59312c5))) (q (q (w 0x1d544464bcd8e76 0x16ce2aa85b2911b 0x1f5251ec7331479 0x1d1451347d58e62) (w 0x2dde3d88b76944f 0x31da5f8c7b117e1 0xb646974c778b7a 0x332e2a38cca9a5f)) (q (w 0x23a258dc73d1635 0x172424948e983e2 0x26de39c89b68927 0x13b2371c7b10dc5) (w 0x1962276c4ef08b6 0x3672277c6550e3a 0x154447446558e72 0x19663998c6c8aa3)))) (q (q (q (w 0x2a249c4b50925 0x3002474c91300c2 0x15ec22c4c018e6e 0x2da44294c6d8ae2) (w 0xa3c156833d1046 0x23c43b18cb50f0a 0x2a1c4a8886b1042 0x4e406d893d1102)) (q (w 0x13cc398873b0606 0xab419e882281b7 0x1d8c65a8785051e 0x2204543895111e2) (w 0x1f0c203813f0a66 0xc0e39d87eb0fda 0x32d4147833d1805 0x2a1c4a888f10ec6))) (q (q (w 0xa3c41147ed9102 0xea43ee88d90ec6 0x208639d8327067a 0x116408081931051) (w 0x23ac478886b061a 0x101443488210f12 0x1f3c3f6852d0802 0x4fc09a87cb0f9a)) (q (w 0x5c2181c3030e76 0x1a8c3f485610326 0xea43e988b30d06 0x32d43c2828f067a) (w 0x254447887f90ec6 0x220454388830fda 0x1cec06d8303127a 0x151c5d984f30e62))))) (q (q (q (q (w 0x1f7206dc3e507ce 0x4e419387cf10d2 0x14c465a8407080a 0x1cec4a589750a5a) (w 0x1d9c06d851282e3 0xf9c0b888d910e6 0x36e27985470e62 0xa3c38c882710d1)) (q (w 0x1014193833d0752 0x14c465a87630ece 0x252c4ba88e30a5a 0x36c28788731412) (w 0x13cc2a387310e76 0x64e5a3850e81b7 0x1dfa181c7ab14c1 0x43c447430d88fa))) (q (q (w 0x1c6623d8dae864f 0x153427d812d0a65 0x2dba096c73d080a 0xacc17347ed826a) (w 0x8e46b6827304ee 0x1fe6202864285cf 0x4a2410c2b71869 0x174a414c009000a)) (q (w 0x14ca2e9c7e71122 0x4023f3c73d080a 0x31ca080c7c30fd6 0x41c0af47c3822e) (w 0x88c0b247eb8286 0xac33a8d2690d3 0xdf41fd8ae30c6e 0x1a411b83210c2e)))) (q (q (q (w 0x16fc492488f8236 0x16f448848918b86 0x2a12448c8911216 0x1e44397490b897e) (w 0x7d447c47918f2a 0x244635e87a68f2b 0x28ba492c7411245 0x300e09e85cd0756)) (q (w 0xa0c61ac25104dd 0xc1c005805d139e 0xde41b68239063a 0x223e447811b1b26) (w 0x23de47b81f51201 0x23dc0f181eb11e9 0x1d0c5a1865a91eb 0x24066d5861891ef))) (q (q (w 0x1514300887f1279 0x4fc0804b438afa 0x1b7a639c1350272 0x32fa153c2a70556) (w 0x2d7a155c70f0e12 0xa2445a4cbf876a 0x2cca45ac6d70dbe 0xee459549a99352)) (q (w 0x10c023853a9657 0xdc01d853a9b27 0x27664ec878a9b3b 0x2d3e3a38419169d) (w 0x1d463a885c50f09 0x148a6d5c6930eed 0x158c2fb4daf8e52 0x2b4e3858ad29b6f))))))) (q (q (q (q (q (q (w 0x24a26dcc1050015 0x4440054dbb8cd6 0x158c2fc4dbd820a 0x2fa63348be89b7f) (w 0x194a6e0c7cd1049 0x12f44954dc38cd6 0x371633b8675123a 0xa4e14d82930de9)) (q (w 0x1b7a6e3c4bd13b1 0x15c46134dc9897a 0x7dc6094dcb8b6e 0xc3623d830c9827) (w 0x1de43bf87570b55 0x36a66d48c709b9b 0x247a6e7c7270eed 0x88c30f45538aa6))) (q (q (w 0x1c8433886529ba3 0x2ad42774dd38e56 0x3a42b581889bab 0x15ae2a4893c81d3) (w 0x375e5df84290a75 0x18c54c808b0199 0x376e12086389bb3 0x37762dd85b71575)) (q (w 0x298a6efc2a10139 0x9c0b24de187ca 0x113a6f1c3fd003a 0x37961f985250032) (w 0x1ce42e681330a61 0x37a604d81b09bcf 0x194a6f5c03b084d 0x19ac3194ded8cce)))) (q (q (q (w 0x37c63968bba9bdf 0x46c649831b15ce 0x194c02386509be7 0x2aec428840e9beb) (w 0x21464298aba881f 0x37de3a585bd01b5 0x37e60b180df02c9 0x35d24aec74b12b9)) (q (w 0x1a044ef4dfb8cfe 0x326e1ff8c9a9bfb 0x10d26ffc11910d1 0x1d0c3cf4e01880a) (w 0x381601383fc9c07 0x572703c4fb10d5 0x1d0c6384e098222 0x382e04c891298e3))) (q (q (w 0x38360a1810902c1 0x33a707c7430f4d 0x51c0ae4e11813e 0x385611082fa9c27) (w 0x385e0db801f0369 0x2db6206813f16d9 0x38663a685770ec5 0xc6270dc1470a75)) (q (w 0x11c6884e1d8e42 0x387e02384289a23 0x1812710c6a113bd 0xc6a711c57d0a8a) (w 0x16f43004e258236 0x38a625e854b1c4f 0x32ca715c11502bd 0x29645994cb38256))))) (q (q (q (q (w 0x2e245df4a598e6e 0x1fe2716c20b028e 0x29644768713115a 0x101434e87371666) (w 0x38c602b81629c5f 0x1e12719c0410851 0x2ffa353c5c10d4e 0x1f4c4594bff8aee)) (q (w 0x122c155852c9167 0x2fa63a38be88917 0x203a71ac74b1665 0x1ecc3d1427b84f6) (w 0x9ee13d824e9c6f 0x38e634e88871719 0x18e2407c80f049d 0x21a2224c4490886))) (q (q (w 0x12c40c94e3b80d2 0x38fe089815e9c7b 0x2ccc720c70d0c89 0x4ac0af4b338d3a) (w 0x39160348e089c87 0x6d2723c07101a5 0x4fc3e54e498ade 0x2db61268b6c9c97)) (q (w 0x38aa726c01d07f9 0xec2a14e2b842a 0x394610483d69c9f 0x30aa729c0ff0f95) (w 0x39562e4852d0922 0x1b8272bc2470cad 0x13742264e5985aa 0x19a46b94e5b8cda)))) (q (q (q (w 0xf9c2008a629ae7 0xdf43dc83e09cbb 0x15e42c48a629cbf 0xf9422c4e6181f6) (w 0x39961118e5e9cc7 0x1bda1d2c7530749 0xe8c65147538d0e 0x399e34986369947)) (q (w 0x35c2734c0a90091 0x39ae33386af0c4a 0x2146200840510a1 0x39b62c385771575) (w 0x143a737c7750c6d 0x1b041814e639cc6 0xf942038e5c9ce3 0x75c25687a69cbb))) (q (q (w 0x39d614b83d69ce7 0x37b273bc1390a65 0x37b63a186250d5e 0x398273cc7230c61) (w 0x199c3184e6181e6 0x88c5a883da9cf7 0x39ee3128e7a96a3 0xf5a73ec1f50c15)) (q (w 0x1abc6b84e7f858e 0x1f4c1b54e818cd2 0x3a0e35b8abc86d7 0x27420b4c16901b9) (w 0xf62742c37b043a 0xde41d74e839d06 0x3232743c3df07c2 0x3a1c16c82e5157a)))))) (q (q (q (q (q (w 0x1d433c8d5a991b 0x8e433a8c989d0f 0xf8417283ae9933 0x1a2c31c4e8987b6) (w 0xf7a745c675046a 0x339c55e89cf0762 0x12c71e4e8d9b42 0x3a2c13b86fb07c6)) (q (w 0x157442085d29c7b 0x1a413b455d8e1a 0x273c1eb45d387fa 0x11c2745c9891083) (w 0x2fc44dc44718106 0x2fc64e783de9373 0xe041b88e8f875e 0x26e2748c7ad1d12))) (q (q (w 0xf624dcc37d0f5a 0x368467b89cf075e 0x9da749c7ad06fa 0x273a74acd1b046a) (w 0x397e72f8e979b42 0x3a6615b8be504dd 0x227a74dc3b90505 0x75a74ec721060a)) (q (w 0x36060a280b71b02 0x1c9c18289e10f4d 0x34d63358d3493c3 0x224a74fc217160d) (w 0x1a1c31c4ea180ea 0x101c2994ea38cea 0x3a9e1dc89fa9d4b 0xc7453487211d3a)))) (q (q (q (w 0x9ca754c23919ce 0x361c0eb4eab84a2 0xa0c3a183b70f46 0xee466e4ead96ea) (w 0x185c3b9863699bb 0x3abe11c8ce71d52 0x24463a183b91221 0x3a9266eccdd1d59)) (q (w 0x8746464ea5827e 0x8e469a4ead8f66 0x3ace3d98c8c9d63 0x3a3a75ac0e30369) (w 0x1ecc744836f06fe 0x3ade05780cc9d1f 0x3ae616e82e90505 0x114a420c1791081))) (q (q (w 0x7fc71f4ebb8cee 0x3af605a80489c7f 0x35640054ebf84a2 0x5a2760c05d00d2) (w 0x1a446e741698602 0x1a44349809c9b9f 0xba43794ec38056 0x74a762c66f0d5e)) (q (w 0x3a2a763c1d5007a 0x26247634e8b82f2 0x3a2c0da4ec79d16 0x3b2e1eb82e51d93) (w 0xf5c24182f10135 0x3a2c4c48ec90362 0x3a163dd8e849d93 0x398673087cf1cc5))))) (q (q (q (q (w 0x9da731c2470651 0x8e46d08677139e 0x1740a2815c9d9b 0x3ec0798e609d9f) (w 0x3b4617289889cc3 0x24ca6c8cd9107c2 0xe041b88ed3939e 0x9ba76ac7b91b22)) (q (w 0x9d276bc25100ba 0xf9c6f04ed98cea 0x204e409824e9bc3 0x3be07780f90f9d) (w 0x9ba07cc6a50f0d 0x9ca3e7ca69056a 0x3b7612a8edb8cd6 0x3b5276fc075130d))) (q (q (w 0x132c30d4ee18416 0x2d74420461b8f6a 0x1eec1798aa69083 0x3fc3e58e6c9dc7) (w 0x3b9628a850f01ea 0x258433a86871cf1 0x3a7e0898e9e9dcf 0x23fa5b3cb670ca5)) (q (w 0xd3a774c90501ee 0x349c0154eeb81c6 0x1b7a777c6391ddb 0x78c4874ef19586) (w 0xdae147836a9de7 0x1d9c3b1833d055a 0x1d2c2be89391856 0x1f3e18b87ce9deb)))) (q (q (q (w 0x2cb63a583611659 0x1a744ae8b3d0c91 0x3bde6c381d4967b 0x2a1c45788f11665) (w 0x22bc3fc4ef9910a 0x3bee3f3869d110a 0x3bd277ec23515a1 0x23c43b389c7032e)) (q (w 0x31a44408a8712a2 0x16f42be8a6b127a 0x3b2277ac74b09e6 0x27ae1bd893713d6) (w 0x1182764c6b30ca5 0x2eaa266c4cd09b2 0x367a5d5c2831542 0x16fc49e4d9f83f6))) (q (q (w 0xb7413b4eff827a 0x7b46344f018cf2 0xb645d54f038b7e 0xed410183d705ca) (w 0x4f47814bab86f6 0x82c628897a9e0b 0x23fa783c91d11fe 0x3a0c3d14f098666)) (q (w 0x2af2741c7b105e6 0xbc41eb80d3015e 0x3c2e25884c311f2 0x280a786cce1121d) (w 0x1764057846114d2 0x1ed42718af90bc6 0x136404f4a0399ca 0x94c06980cd1afa)))))))) (q (q (q (q (q (q (q (w 0x29a41c380af05b6 0x24747838ede95f3 0x186e2f1861a99cb 0x219c7528e610a29) (w 0x2114423894b0926 0x35f61ce83c309e6 0x3144ef82af1a81 0x21e43f28493118a)) (q (w 0x67428a887d10e6 0x35f40cd835f06a6 0x162427984c105aa 0x8dc4bd40c58af2) (w 0x30d4005419b8642 0x5740838117062e 0xabe0bf8c4c833b 0xc74230826b1b61))) (q (q (w 0x2c1838107055e 0xb740ce806900ba 0x24b43da820b14d2 0x1d5c3468460855f) (w 0x186c157877b0efe 0xabe105892d0f6a 0xaba1a9c15319c9 0xabe105892d1406)) (q (w 0x57a1afc6b90ded 0x174005419b8336 0x67408381170c37 0x17ac230419d82be) (w 0x15fc4fb89049407 0x2e8406b49f78ade 0x125c59b40d78b9a 0x7040df878b059a)))) (q (q (q (w 0x112c40388f10786 0x173449e8889150e 0x23c454741bf83c2 0x24f46348a8713ee) (w 0x27442de839303b6 0xbcc3db892f07b2 0x125e1be84f31372 0x1a94194881318d9)) (q (w 0x1e2c5698c870d46 0xf406988f88f17 0x12c426189cf00ba 0x57c30083050f4a) (w 0x76c44a831b0336 0x29ac634894b01da 0x66e2798527127a 0x66c2de8e93125d))) (q (q (w 0x66e24b892b06fa 0x76c0f389eb121d 0x29ac63480ed1dd2 0x174a24bc8ff09e6) (w 0x2afc319847d05ba 0x44c19086171932 0x174e33a82391d3e 0x3c22409c0390015)) (q (w 0x20dc19449b98ba6 0x1f9c428824f10d6 0x214a127cea50a66 0x2a1c43588f112ba) (w 0x1d2c408824f1102 0x24f452b89c6849f 0xe741278e6d0b92 0x20462bb858709e6))))) (q (q (q (q (w 0x1a415e82b704dd 0x3b3c1dc800b0f4e 0x24a412988f6906f 0x13cc4be87e707fe) (w 0x3b0416d826e90a3 0x2c22429c23911f2 0xca4123885303d2 0x2224225883d0736)) (q (w 0x20da428c851138f 0x24bc428890f0bca 0x1c9c152881110a3 0xdcc1c2872105fa) (w 0xc7430b8351157e 0x3a7c089891d0642 0x8e41308d59042e 0x24ac784858b120a))) (q (q (w 0x142c2c589051372 0x20464938527124a 0x24a42028ea11239 0x9cc76e8533008e) (w 0x2c439805d1296 0x174c4388117176a 0x8e4279850b0cea 0x203a2e9cd590ec2)) (q (w 0xca475287e70c46 0x236441e894b0fba 0x1d2c1ce8a9311ca 0x1c8417e872710a2) (w 0x247418e8617054a 0x44c55f8373070a 0x98427982171d3e 0x174c4958d590472)))) (q (q (q (w 0x39821c2c351077e 0x157c75286238b8a 0xd4c4a5849302e2 0x243c07d88d911be) (w 0x1d2c5d98b2d1526 0x19ac12f417189e6 0x1a414a826f04ee 0xc140058837071e)) (q (w 0xc744468ecf0e42 0x3b723eecd590472 0x2dbc005892900ba 0x17943ee80ed022e) (w 0x356411c820b06a6 0x1f5444087e68fbb 0x19ac1f1891d1252 0xa7c31986370cee))) (q (q (w 0xc7430b8305071e 0xd443b0823909e6 0xb242378b36901f 0x68c0d0876d059a) (w 0x112c40188e30786 0x29ac43e8a090b96 0x78440780ed176a 0x24bc3ee890f0736)) (q (w 0xd441c2890502e2 0x174c495876109e6 0x5c62938925077e 0x19f45b789951239) (w 0x238c76e876d1252 0x2c504836100ba 0x44c08b8bb5120a 0x35640b88ce701da)))))) (q (q (q (q (q (w 0x2044784823909e6 0x1a40054171924e 0x10d2166cecf02ba 0x12542ae8de108ce) (w 0x1db4386874d0ff2 0x14b41b084050ece 0x238c76e8929080a 0x1744a58a1110ba)) (q (w 0x21e4504858b165a 0x2ed4482800b10e6 0xb340768113022e 0x23fc10583531ab2) (w 0x4d409c813f121e 0x249c0b8812b027a 0x8e4293892509e6 0x7fc66a897a82e3))) (q (q (w 0x203c19043859c7e 0xb1c1e144958472 0x37144ef82770732 0xd6c3b6846f0522) (w 0x225c4718a370c16 0x282402e844b1006 0x2ed4005887d10ce 0x16ec24a80ed022e)) (q (w 0xd840fb8ccf18d2 0x8e46ac8385120a 0x15f4781890f077e 0x1f52148cf0909e6) (w 0x182c31b889707c6 0x23e41c784c3053e 0x185c67f892b060a 0x8e44388321063a)))) (q (q (q (w 0x1fda1c2c57d0ec2 0x1db423781750b76 0x28dc0d08c130ece 0x2824401889711c6) (w 0x2ed46e5887d10ce 0xd840fb838501da 0x243c47f8e3f120a 0x4ac09e81350272)) (q (w 0xefc0b8857d0522 0x5c6293892509e6 0x39820bac11313d5 0x237c4a5855f1d4a) (w 0xd445aa8b2f11b2 0x162c2798ce71d1a 0x24a441d8dee8523 0x21dc5b783510cfa))) (q (q (w 0x171414880ed165e 0x24142c580db0b92 0x2ecc487835302ea 0x88c759892f0e96) (w 0x2d0a0bac23909e6 0x25ec2da80691e16 0x2ddc0af88371256 0x1c9c1d989270412)) (q (w 0x25ec08b8b0b0e42 0xed41eb8abd033a 0x241466f890f0412 0x15f477a892f1aaa) (w 0x13cc6ac8175124e 0x5d66d089cf0472 0x130435282cb1151 0x3b320cec74b049e))))) (q (q (q (q (w 0x42c49b826111d2 0x93e11c837b0642 0x3322148c05917a9 0x39b21c2c4930802) (w 0x13cc2c38577033a 0x2ab43f68dba833b 0x13040288385033a 0x93c48e829111f2)) (q (w 0x2c1c9890f1312 0x2ecc076810b05fa 0xc6449b83d70e96 0x24ac49783211076) (w 0x8747428ead06f6 0x36844e7823904c2 0x18dc1838b9c833b 0xd44190883b0632))) (q (q (w 0x142c43b87670cfa 0x144766891c8523 0x8944dd88f90096 0x1d2c4978eb303b6) (w 0x2cd450488e30522 0x6744828ee90b16 0x67647f823909e6 0x225c76688cf1239)) (q (w 0x24ac4dd88670096 0x3ba474181f1166a 0x243c5d583b5120a 0x125c49785b50b7e) (w 0x674493857d1dea 0x2494279817511fe 0x5d60b889190a4e 0x45c0cecd1d0015)))) (q (q (q (w 0x23fc1048d59059a 0x4ac09e8135121e 0x5c60b8891902ea 0x34dc0bac3331231) (w 0xc64089872711fe 0xa462d083890642 0x2be41238ccb1251 0x82c53488f910a6)) (q (w 0x3b0c31b438586a6 0x3040f980c507c6 0xb344bd8069070a 0xa44482820b06a6) (w 0x24ac30b83211ab2 0x8e418e87271b46 0x6fc48740c58ade 0xa946d1892b018a))) (q (q (w 0xc741a88a690e4e 0x16242b7839d0642 0x31611c8291120a 0x24ac45788f11c71) (w 0x10141578885150e 0x6fe1a9897b0fce 0x321c1f18ea31255 0x2a1c43388f10a2a)) (q (w 0x243c2e6893d1102 0x17476e8929037e 0x31407681170016 0x24b411c84f30ade) (w 0x18ca062c39d1ab2 0x144a0dfc6870cea 0x219c49e8ea50c46 0x2114423894b0926))))))) (q (q (q (q (q (q (w 0xe140f982d50786 0xd4c166897b00d2 0xa4448284f30416 0xc841a8839d1ab2) (w 0x8e430b81bf1256 0x17344e3893c855f 0x6fc49582af121e 0x185c1a88a6905fa)) (q (w 0xabe11c8321063a 0x3b741a987e71251 0x21cc02e890f1296 0x29ac289800b0b9a) (w 0x31415780ed022e 0x3564496823909e6 0x11842cf8dce818b 0xc7475485e10bae))) (q (q (w 0x331a157c7ab0472 0x9444b3826f0f9e 0x26843bb8a690d22 0xe663d587550472) (w 0x131420b867708a9 0x167c5b78461123a 0x24a41cc856f0b1e 0x45c005805d1dba)) (q (w 0x31449782af01da 0x8e42938925077e 0x3992062cd59125a 0x2464237cda1139e) (w 0xa0a062c92d018a 0x49c3498d7f0572 0xf6439383070ef2 0x1ee44e783210632)))) (q (q (q (w 0x3c2448c837d1b42 0x8e42858291018a 0xe245c540c5925a 0x143c6e28a048523) (w 0x3abc3b983e30c66 0x15fc19086171d52 0x125611c8291120a 0x26546b686930505)) (q (w 0x101475f891d14d2 0x3b74299892907fe 0x25ec439805d1296 0x3b408b85130016) (w 0x15766ac823909e6 0x16d42de8495125d 0x66c48c81f718d2 0x15fc66f890f0aba))) (q (q (w 0x24942798291120a 0x23e20cdc2390a4e 0x9442d9826f00b2 0x24dc141891d0016) (w 0x1df44828693049e 0x252c2b7857f112a 0x273c47f893d092e 0xc6418387271b42)) (q (w 0x243a127c23906fa 0x16f42df892f17ae 0xdf470e824f0b6a 0x249c0cd8f091232) (w 0x8e42938925018a 0x344c00540c5925a 0x356410582cd022e 0x18dc4338ad68337))))) (q (q (q (q (w 0x31f4305867d112e 0x6fc47c892b0986 0x7dc2bf861719fe 0x93e11c8291120a) (w 0x35b4166cad10505 0x9443238a690c42 0x14ac6e28273048e 0x3b74302860b1252)) (q (w 0x219c02e8a11112e 0x45c289800b10e6 0x13cc0fb824f01da 0x66c493857f1ab2) (w 0x8e414889050256 0x18dc23d83fc849f 0x2b4434986770efa 0xc6468d81170e4e))) (q (q (w 0x36844e783211076 0x23fc127891906fa 0x31409e8135121e 0x142c11c8171125a) (w 0x97a062c527124a 0xa5413782770ce2 0x19e44fa417184fa 0xca2127c0751d42)) (q (w 0x211c4a6895115d6 0xe6c0f083c3108a 0x246412382c706c2 0x19dc766827304ee) (w 0x149c492858b0472 0x247474f890500ea 0x249c1a9890f027a 0x152447f85470a8a)))) (q (q (q (w 0x24bc3d58ada892b 0xad415b8929073e 0xb54139826f0ce2 0x3c0447c80431256) (w 0x29a411087210f4a 0x33d4583831d06a2 0x78403a85270642 0x125e4878e9f120a)) (q (w 0x20ec1738ad105f5 0xacc0058a69049e 0x125c1398277022e 0x246411c8d590cee) (w 0x1d424a892d08de 0x23fc493891d06a6 0x3142a485450a8e 0x91c76d8928818b))) (q (q (w 0x25344a583290fce 0x7cc16a83c3108a 0xd440df892b070a 0x45c03483210c2e) (w 0x13cc0cd812b12f6 0xe7411c8291120a 0x35a127c46f1232 0x2464127890f027a)) (q (w 0x25ec0cd40d788de 0x39bc38e889e8337 0x66c74e831906ea 0xe642cf83fd12ce) (w 0xabc08b800b00ba 0x247406b892f0f56 0x8e429389250a16 0xb3206bc46f1ab2)))))) (q (q (q (q (q (w 0xacc5348d6d1076 0x19dc0cdc27304ee 0x32ba127c23900ea 0x3b740b1892903b6) (w 0xabe005897b00ba 0x59409581db18d1 0xabc08b806902c2 0xabe6ac82390b7a)) (q (w 0x270429981391bc1 0x225c44a88671296 0x26cc30585b70b76 0x3b40ed8405097e) (w 0x5840b1892911f2 0xb402e8edd1906 0xb36279800b12f6 0x71c0e48e990f4d))) (q (q (w 0x5840b2872114d2 0x45c58580690642 0xabc4978755059a 0x93c48e8d5909e6) (w 0x8e414889050afe 0x35c493857f1e1a 0x13cc1488905049e 0x35e11c8527124a)) (q (w 0x23fc0e4c37d02e9 0x49c5108174855f 0xc8418c8727060e 0x1cc4496850b055e) (w 0x3a9a166c8ff0472 0xc8418e8a690e42 0x19ac77d892885cf 0x9c0df86351256)))) (q (q (q (w 0x13cc15783211076 0xe1647f81350472 0x1cc44968701059a 0x178473842cd923a) (w 0x167c34984610506 0x38744d089c30b1e 0x24bc3d581c91ada 0x24b42938925059a)) (q (w 0xb3647f82390e62 0x2c14188e91d55 0x18d45688307004e 0x35b4190883b0632) (w 0xe6633b823904c2 0x24b416684958392 0xf5a166c8ff0e62 0xe4c4e784978432))) (q (q (w 0x16cc3c4891911f2 0x225447881270666 0xc644a58a87060e 0xe142b58d6d0642) (w 0x8e428585bd055e 0x5d2157c8ff026a 0x23fc28581271756 0x233c43f87e6870b)) (q (w 0x19ac0f8857f1252 0x9c49b8635120a 0x8e441d832109e6 0x79c576856a8abb) (w 0x15741c2890f0b7e 0x6fc183892b097a 0x724190883b0632 0x4d411c82af125e))))) (q (q (q (q (w 0x125448e41bf91fe 0x23fc1668927037e 0x1c14293892501ae 0x1cc449687010dfe) (w 0x23fc127891c81af 0x24b406b85490a8e 0x261a062c0c50e62 0x37da06bc05d028a)) (q (w 0x365c31941bf8afa 0x44c55f83208393 0xdf4173889e855f 0xc74390832106ea) (w 0xb9e3a08ce0859b 0x66a1c2c8bd1c51 0x9c6cb419b8472 0xc7424ac6350c66))) (q (q (w 0x1c522aec71d0e42 0x19122b5c40d049a 0x37f22c4c6a10496 0xa641f045b38cfe) (w 0x24522e9c2111266 0x1b043d340c5818a 0x1c16179892a8c47 0x28923e7c71b1761)) (q (w 0x3a1c750822309ba 0x1fde034861a8fbb 0x203e6ac86750336 0x204634483ef0c71) (w 0x24aa41bc5f31405 0x20ec24a4851901e 0x8e470e485399ce 0x21fe35d842690e3)))) (q (q (q (w 0x227e0eb8d870f4d 0x19dc11d83f50c71 0x24de102815e9153 0x2a4a6c32b0189) (w 0xacc12f49958282 0x7360e681b49343 0xd9c59749b99d96 0x59466a80ed120a)) (q (w 0x314279897b00d2 0x24bc5d9890f0446 0x3b1a4e3c9270f66 0x6724e8c2e507a6) (w 0x24147228937020a 0x271c6b3891d1622 0x24bc3a58bb3121e 0x249c48c87b30446))) (q (q (w 0x23fa0cec94d018a 0x271e0628937865e 0xb941e98e8b036d 0x6760ce89c6836f) (w 0x271e2c3857713bd 0x2bd20cec19d1259 0x27ae3b3893906a2 0x2204543895111e2)) (q (w 0x31a449e82f303b6 0x1ce43a585bd0f7a 0x17f439a84f30f02 0x27d6496857d1232) (w 0x24a4178866b04ed 0x7d40128b6f11f2 0x24140b280fd15fa 0x8244bd8cd500d2)))))))))) (w 0x12f45a185bf121e 0x4ac2be80c50e6a 0x13ef 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242866692),(10,567635518703615654761033194116099912826885),(51,62871559003799304453374097),(67,2576153250166027710283027342082068),(76,1843241),(83,15089787958356128948230),(89,62871559003799854343397511),(98,761165517469425716),(107,1013402835562471559),(109,314474553411778489919564587081),(110,130869245464505973024653331),(115,38388006850642804872568861),(116,116010960257179),(119,1842018978516606982),(124,115457101795695841719599151),(128,15717068780756244143063044),(150,12618036865012607426579),(180,1072080858955935917306779172883),(184,60755496084110633514107014),(186,1572889),(200,5213094309532466471032427897823368),(201,19275915537287626663686616996913905672),(202,5801001907481576369783034735730710),(205,1139538261221646472),(206,636377348754789106993695744085),(210,837758051981418645),(219,5213124020092966571279658683441292),(223,4686035998007800537161),(228,70126036420842894237401220),(230,544751350430150354575589302420),(280,1787953244006555652),(295,1139521218791415961),(300,74357498236005667501834374),(317,30829748429675369062522886),(328,1139510222534189209),(329,8892402627796626940069),(339,13577312602188096593959),(341,14093884491595489370191),(343,815247201072816281),(344,126941269622481847775969294),(358,77380661434346622715986068),(360,689126068594417713),(371,29319845722928921511714845),(374,132504104681649),(385,9408979023553500029150),(390,1153060606586691772),(403,117110136447123),(413,9298023808193663434908),(415,1040449724912705683),(421,1108009767241474203),(422,114852565098911132782338093),(425,8301850077621256396872),(426,14020088509750529499195),(429,14020088509750529450013),(431,77380144848943670346776751),(437,32945590042491546430193692),(443,9335115471767049961629),(450,103065612104101949751353417),(453,2576168112700238546999185020272672),(460,1139521219261276329),(463,2576145825245690521095919175467039),(466,14093884494344268242975),(471,140200686117036),(502,1139527817807634633),(519,30830929165428868883472390),(522,9408884439714182586569),(539,1866199586675493380595453123526664),(548,1062960026334036105),(549,3547457),(556,224306412503116),(565,114852565098911131373248581),(567,9335065917328211648665),(568,1052281677784264068520481103889),(581,63477573697286619261994545881039904847),(582,314474553079777626239518769193),(585,124826276857160326758129737),(586,8560307180278673342613),(587,7121298999746992775313),(588,129661352860747545828704270),(604,106389051217826615441072201),(614,123709689569425),(630,1080987069898621072),(631,1071984270166769830),(648,12544200349672429617172),(652,2352999702199755993894608833871892),(663,12617996333166656798742),(666,108313439240333),(669,122060220711062),(672,1013428127551529110),(680,35062427820024499074736153),(681,116554205831193),(684,102762974739760578751537172),(685,120960574963845),(686,9113736524087724253348),(687,3449173),(688,126941712488478997090025498),(693,257522661258232989104866508807),(708,108203214796074646000910383),(724,139103053660317),(726,1135030266232471708),(729,37783101318059662709833774),(745,9445746381770133381279),(774,812122821762932697843544236040),(776,886400735498763035596462563366),(777,1572905),(779,124806717800596),(781,761192459464155268),(785,77078245480477032680243375),(806,1076488417469587590),(810,14093884498193632993367),(812,314474553264218049226603929629),(851,115457101795695841048797263),(852,8560329696077853819015),(853,14610325770565971460142),(881,9408979023553701093557),(884,99517749108884),(888,9445818464106941522125),(898,106114751733872),(906,2109625641027444646751467171266582),(908,995412079304810661),(936,14093884494345342246999),(937,9445872508952139923632),(965,34896808379664130219626954359401509180717482033158),(966,1139534415481462938),(968,9482775003198496850098),(969,77682892857727284460273842),(970,79171347030045),(977,1153061708313116862),(978,7896021713497137275014),(993,815239503753126021),(994,12655038458795557503070),(995,129660319644891343849947155),(996,1013430327111630998),(997,218254266122244),(998,222652312633348),(999,1153060609405624508),(1000,7748447747163028619411),(1001,213858904293420),(1002,126035128795223068785541180),(1003,93394131665628081068408852),(1004,314471832406338143370275766292),(1005,3547445),(1006,77380144799400225215422617),(1008,3350797),(1009,77078245480485829309112383),(1010,3547409),(1011,103366958002694580072947734),(1012,222657145061452),(1013,968373436425642131),(1014,287233222348656069942127566868),(1015,3350805),(1017,17281748995341499459303909360840900616),(1018,3547417),(1019,92919001399433),(1020,886400735498763035597200875593),(1021,3350811),(1022,3416349),(1023,1148541614467727510),(1024,3514653),(1025,3547421),(1026,3383583),(1027,3547423),(1028,3350817),(1029,1139548159443837116),(1031,1139543209023971481),(1032,1085495067304075428),(1033,91819019935876),(1034,117658348609669),(1035,4686035992510108082207),(1036,1148541614467629206),(1037,66497856797758229383905413),(1038,3547433),(1039,124825649582289029129879566),(1040,1144046262788169905),(1041,217707194990636),(1042,222105241501740),(1043,224854020571180),(1044,954862087519248519),(1047,1153027620096827559),(1049,2109610786955935926285395390889992),(1050,240186967199489087705408913439),(1051,140202699489439),(1053,124807187701924),(1054,3547447),(1055,3252537),(1056,477902285560816614956411887771),(1057,38386973832974677473402909),(1061,115759001083088888255889430),(1062,3252549),(1064,1139510222869700720),(1065,70125519857959036698042532),(1069,3449161),(1070,3481929),(1071,3514697),(1072,4132561614353581309996),(1073,1148557006153883808),(1074,2576145825245727513675354702397462),(1075,3416405),(1076,1013416029299310728),(1077,126035018231867610875183154),(1078,8892371098750474723463),(1079,1085491218744549509),(1080,135802303979689),(1082,9408947495607329104049),(1083,309521886043754414385807376404),(1085,67102393593621030745907350),(1087,77077839584549018143350918),(1089,3449175),(1091,108203399286036679835312198),(1093,9445872513899875238061),(1094,9408969986663605567636),(1095,959372835650085017),(1096,1144031963700273247),(1097,8892344063958369771656),(1102,3514721),(1103,42374213577184149730500987348122329238),(1105,8052963399303364421297108674592772),(1106,47521807583999111658370392702410997777),(1107,77380661425339424065429681),(1108,129755862343813),(1110,3449191),(1111,3481959),(1113,200664764760108),(1114,7464233777429770646554098381996108),(1116,33854018585810625662386222),(1117,14093884494345342009403),(1118,2892117),(1121,1148541614467588255),(1122,3481969),(1123,9445881489758954578080),(1125,9408852909568585900192),(1126,116554742833177),(1127,106389641527147772021833753),(1128,7047444454062500708488),(1129,1139534415078768788),(1130,103366241173637),(1131,3136320334185749331972),(1133,38388006850642804537008153),(1134,812122821762973238486863740936),(1139,109957136179225),(1140,905303798645293096),(1146,711654512695975969),(1147,77077544414117043620905126),(1152,1153045214430617760),(1156,5645379301272462032926),(1157,314474552489432276834869043217),(1158,141295700901952),(1160,9408965504507206557855),(1170,1753207),(1176,103366958043230825345597513),(1177,9445746381770133438623),(1178,99517413433477),(1179,1245237),(1180,14093884498194169839678),(1181,1720444885033271327),(1182,103367511432038939215175702),(1183,7708157486397560813708492415868996),(1184,1720444882952806462),(1185,110511187443849),(1186,968391031027835033),(1187,869294245831483545),(1188,1148536116574019782),(1189,3383639),(1190,761165517469425729),(1191,1720444885033295903),(1192,3416445),(1193,3121505),(1194,2535603292888878138225496202870864),(1195,314474552895283167754157989920),(1196,131401304367238),(1197,1071984270166614182),(1198,115457101809206640602046526),(1199,1153061708313116883),(1200,1153060609606951132),(1201,1153060609002791125),(1202,12617996333166656643094),(1203,140202833862860),(1204,9445872506202152935572),(1205,1153061709319864540),(1206,841834288957420180642357387284),(1207,954848893111279751),(1208,1148539965200285846),(1209,103367511432038389325045782),(1210,3383679),(1211,3137917),(1212,314474553190408551085338230815),(1213,87421443301508),(1214,12617964806319058239519),(1215,959382182841196677),(1216,2535603292889062655211326757535792),(1217,2576175539736601708340871393149008),(1218,1153060609405583580),(1219,1013397337601654920),(1220,106115691282591),(1221,869282149525799048),(1222,2892061),(1223,1148557007965921468),(1224,990909030104211609),(1225,9445872497403912134830),(1226,716156463525970052),(1227,88517129011230),(1228,19275672069133640936976286897315938316),(1229,139101174472878),(1230,192970331111500),(1231,77076142159802075190575246),(1232,126455716831366),(1233,1148557007965921461),(1234,178676679950412),(1235,3137889),(1236,2576168111189302646921681460396064),(1237,103669742959008987713650758),(1238,124522938512046053061689376),(1239,1062973770363863209),(1240,103668968123693699798007840),(1241,2393564522011669832017055712854048),(1242,74357498236005668642955430),(1243,945889557857576023181557948438),(1244,4462608014484280892102353475526804),(1245,19275672138467955724088101795205906440),(1246,103064505213886385210654752),(1247,7748727257969705611850781402259538),(1248,102762273749972779681742868),(1249,1153061709319864508),(1250,999917328266346631),(1251,37782363340203724858834988),(1252,102763306749625409194074141),(1253,57429843203460139597349006),(1254,135802303979668),(1255,106115355779241),(1256,5213128971853123712800758279938183),(1257,67101249760377172994998414),(1258,9445818456959310438560),(1259,1139548159443697773),(1260,314470926191642825358326612016),(1261,84122639433780),(1262,1153060609002799292),(1263,3320765255823988736044),(1264,631423777865780787003830722732),(1265,103366240968851),(1266,117110606307475),(1267,117110136283270),(1268,968384434159108228),(1269,4259959594188264345078325225608068285728538716),(1270,77380661434357071499100335),(1271,9445872513898734166197),(1272,9445881489758954447001),(1273,990910129817165977),(1274,349852147304633654397154499070797885644822),(1275,2152251967962792060316842828520805460637032521),(1276,17046626391),(1277,9445881522749001416894),(1278,314474552489441286233616810015),(1279,1044947826982305928),(1280,105015844151461),(1281,1148540514352070815),(1283,1139546507558756505),(1284,3514709),(1285,1013428127148482695),(1286,1135011022027219100),(1287,1013428126947205270),(1288,3383655),(1289,314472436869243447634991497248),(1290,981889732597473426),(1291,7121159368915345899656),(1292,9445872508952140120240),(1293,1148557008301629628),(1294,1108016365787996358),(1295,1040442026653720711),(1297,72846562326919316090921136),(1298,9445746390018014355616),(1299,633902378470248625024578281678),(1300,633902378359595187678180262094),(1301,633902378211994207992644591822),(1302,77380661420849018577494191),(1303,7748727257969557929808502066757654),(1304,968358042658717828),(1305,118207768879236),(1306,869294244422164616),(1308,8892235973167320187016),(1309,9445872482559699689625),(1310,14020097521897922011165),(1311,117112082866324),(1312,106389051217826614903808017),(1313,905311496300576913),(1314,117112082432133),(1315,127558517137613),(1316,139102516822221),(1317,103366241132692),(1318,720662262310830213),(1319,5152286701149998147341654684778638),(1320,1044959372659728548),(1321,9076816018191502762162),(1322,129757943185445),(1324,2576168111189302633407583976308806),(1325,14020088509751603462227),(1326,2109610786955935926285395525107720),(1327,2109610787560398836092710112460808),(1328,9445881522749001547998),(1329,3320765255821304053764),(1330,95668719894569),(1331,76171182140357687318487176),(1332,139100905971886),(1333,2393611563733162676467502080507924),(1334,15385147574505182036028),(1335,13023964333070359429180),(1336,2535603292888472287334577115463712),(1337,9076816018191838306482),(1338,103367843486943064869191750),(1339,2793801),(1340,103064763441275221303672900),(1341,1139531116677685405),(1342,1139538264241840324),(1343,1139538264241840292),(1344,106115020243117),(1345,109413085282471),(1346,38388006895682650980876319),(1347,3514711),(1348,12617996333166656921670),(1349,3320765255824928448516),(1350,103366241001619),(1352,102762273731957281459183645),(1353,14020097521899197399100),(1354,2535588435190149223542019976560672),(1355,240188780625134525140777033757),(1356,106115355779217),(1357,2535603292888472296341775363342365),(1358,9445818464106941382829),(1359,314466089824209518745889587232),(1360,140204578291884),(1361,9445818464106941120621),(1362,869299744127836317),(1363,1153027619291390109),(1364,106389641527148872540086289),(1365,2535603292888287801877792377241620),(1366,4706078626515515369947978233716756),(1367,7708157486397560741648699153154068),(1368,12544457057050414456900),(1369,99517815898244),(1370,1040433780048076967),(1371,812122821504678280811744927752),(1372,66497856896837421320347788),(1373,217709342736460),(1374,106115557138606),(1376,14020088509750529646652),(1377,3023201),(1378,2292179711696774792755625400336416),(1379,9408830389920510238877),(1380,959382179284066437),(1381,99438428704291852191825940),(1382,66497856775238581375606917),(1383,1139548159443697837),(1384,1139538264241578148),(1386,9408947493956786569375),(1388,7121298999746992791697),(1389,9445881522749001547966),(1390,12618144956902162473030),(1391,117112081981461),(1392,846786653983331405525146026057),(1393,1044959372659425413),(1394,38388006981251043833643039),(1395,887312492832915590),(1396,66497856775239681491239059),(1399,240188780625143531241661005846),(1400,120960574455941),(1401,120960574963913),(1403,4868332964281059952614886513688712),(1405,66499000599473590939918484),(1406,29319661241973535297241117),(1407,87971199107093),(1408,38388006895680449608409117),(1409,12654903335411828588624),(1410,113260906021007),(1411,905316444572688532),(1412,96718234826099057001496593),(1413,99517748904069),(1414,118211795779732),(1415,1474601),(1416,37783433260371048564957213),(1417,9445818464106941358256),(1418,7748766872050519959116362566647870),(1419,103367843513964111937658905),(1420,108203214782563847118676038),(1421,1022571721747150195846537592854),(1422,9445602264933125587089),(1423,841837009925958029095454613524),(1424,1837530776884428881),(1425,9445881489759759761553),(1426,9445872500153832145056),(1427,1153060604975915181),(1428,812122821762932697843678453768),(1429,77077212287142677800280218),(1432,62870599741582824055120008),(1433,7748766872050815147554488925798438),(1434,102763306749625409193877524),(1436,9408947495606255362220),(1437,309519165997544756919897989124),(1438,2576175540341064600133235500367910),(1439,47189460025189667374672626098035130385),(1440,66497856833787026402869393),(1441,309520676712115436784521445398),(1442,633897844481704544924962390160),(1443,103064763441275221303656456),(1444,9076811512392852299974),(1445,130870057112246264401264648),(1446,99516876472454),(1447,1040455223679312073),(1448,633902377437019264621860823188),(1449,84630378686068663586553864),(1450,940912111642703345472452132924),(1451,139644352782367),(1452,117112149426308),(1453,9445818439364506919072),(1454,106115557081245),(1455,77380661420849020926410911),(1456,129757540024389),(1457,2231322579062941979623303044972566),(1458,5192920848324896149781944565596316),(1459,5152341178370962201361576002699430),(1460,38387490413869084560539692),(1461,138004548583588),(1462,886468435639809360009666158599),(1463,287233222348656069942127542292),(1464,815249399827603589),(1465,1720444885033213983),(1466,77380661402821424854696095),(1467,1148550409084117152),(1468,114852565098911130903347229),(1469,9445872500153832251552),(1470,9445872482560035258516),(1471,9445818439364976574623),(1472,9445746393866908729503),(1473,9445818456958974943392),(1474,905311496569036933),(1475,1139540462862303411),(1476,87971199107205),(1478,14093884496544566927422),(1479,9445602264932722991264),(1480,1153027619626934417),(1481,106390084249006641368006681),(1482,9445881489759289999505),(1483,1130538760830238870),(1484,9445818464105330712752),(1485,9445818464106471563440),(1487,75564874335441879278280861),(1489,103366240837765),(1490,1245225),(1491,91819959591047),(1492,105014636109975),(1494,106115355779088),(1495,124257968619629),(1496,1153060609606951100),(1497,4686035993059998212127),(1498,841853936252770940526543937618),(1499,9076843046387410083975),(1500,2576175540340474259280834415018016),(1501,959382182505652377),(1502,106390158035981287140532256),(1503,1040453574142902404),(1504,21103847432788343848839105142306635796),(1505,1148540514956067020),(1506,9445881522746920779964),(1507,67102393472023290447011975),(1508,1148557007630377119),(1509,13208337187768711561257),(1510,1720444884026662943),(1511,7674777890300112208007),(1512,9445881522746786693308),(1513,122609976574111),(1516,1013428127148531847),(1517,115758115495227372037423126),(1518,9408965508355497582782),(1519,118208171532420),(1520,1148557009039663292),(1521,9408979023553701462238),(1522,1139542110049312935),(1523,77380661380308928101482672),(1524,130857387614409),(1525,990910129817288852),(1526,1040449725718405270),(1527,76170591758968490734878868),(1528,9445602264933461205152),(1529,62871780364728737918419079),(1530,72845418376549429549342860),(1531,63143522693399263098288543778412068956),(1532,9408947493957323702462),(1533,117111478722707),(1534,9076798001594171441302),(1535,102763306875729497698246724),(1536,314470019275912684102266372134),(1537,115465033918165533286129695),(1538,106393183302011025042898976),(1539,8892371093253386739848),(1540,132505782591689),(1541,1153060609002537147),(1542,77380587633869974691815598),(1543,2576175539736011349473519827648544),(1544,1783495277937418316),(1546,138000857333908),(1547,869294244891959444),(1548,981902929958609095),(1549,13614134027244725207072),(1550,968391031363379333),(1551,8892375589155761168519),(1552,13023815695588877959188),(1553,1044949476249747589),(1554,959382182505652371),(1555,2352999702804366491168061698342932),(1556,2576175540340953888138649257287712),(1557,14093884498194169970782),(1558,9445881522748665798861),(1559,53198639737299335484866695),(1560,13023973341919015845950),(1561,963857187447447575),(1563,102763306749625409193877529),(1564,109957673066521),(1565,7674638256168252850309),(1566,140202431144134),(1567,1076486768202145926),(1568,981886983952621719),(1569,106389641527148872808988745),(1570,515044718053547161499015979150),(1571,9445746397715132653728),(1572,9445746389468392456351),(1573,549707643026093256057979797638),(1575,529902416524121854051689341074),(1576,905323041642455173),(1577,13024468731280420044880),(1578,15680241429891131244592),(1579,1148550411634352305),(1580,981888633421389970),(1581,609136020865038158979241525385),(1582,9445818460806795862192),(1583,124255820685381),(1584,130870499888153826834022420),(1585,130872307921278477994967060),(1586,14056855885013754445856),(1587,103367696007569365969592342),(1588,2393564522011669832017055712542742),(1589,14130768977492932526140),(1590,1837521980522930254),(1591,309514329740854972839673200669),(1592,9408979019154983493822),(1593,3209967671400791711748),(1594,106692389580958586249076818),(1595,4686035998007800537141),(1596,111225344855152483302244369),(1597,905307647540011140),(1599,609136020496080754009288392838),(1600,720663361822457991),(1601,87421443252359),(1602,108203214796074095909396553),(1603,14093884491596093440062),(1604,2292184663456931934276724996833312),(1605,13023910283277224443984),(1606,9445881489759290073248),(1607,77380661380308926490812592),(1608,968361891083722887),(1609,87971199090823),(1610,170160791926406762045179126039182974386198),(1611,9408924951216752156825),(1613,8560194581487600410695),(1614,8560194582587112038469),(1615,135805256892580),(1616,126034095759538893072277533),(1617,1720444884563509307),(1618,1085495068713197741),(1619,53199193144132843315724369),(1620,2393611563733162676467502080581652),(1621,19608465930102068645621777045601361942),(1622,76472675617387814373859476),(1624,129757943226532),(1625,124827162323397161555517522),(1626,14093884498192559169598),(1627,1108003720128938134),(1628,120960574890132),(1629,103366958029716727928528918),(1630,1148557007496159389),(1631,77380661420849020926435487),(1632,120960709206217),(1633,7121298999747663880337),(1634,812122821762932697843544301585),(1635,9445881505702812721327),(1637,314470925933311842184455307286),(1638,2393564522011669845528404686012438),(1640,2535588436701306430498064354770969),(1641,9445818456959444656288),(1642,761196308493181061),(1643,106389051208817216625811481),(1644,12544222866020157857817),(1645,9445881516150320775343),(1646,633902377990552182424838856854),(1649,1153045214363123867),(1651,103366241099924),(1652,9445881521099398504670),(1653,9445881514501254799550),(1654,1040449725517054102),(1655,9445872513898734166173),(1656,1148557007965921437),(1657,869282149525799060),(1659,140204712665261),(1660,9445746397715132317841),(1661,1108003719927685270),(1662,1153060607593390268),(1664,117112082899092),(1665,1153027619291398207),(1666,1013427027905642644),(1667,1108007568553951367),(1668,999917328669024391),(1669,999917328669073543),(1670,5152341178370962201361577613508743),(1671,1139543212446990500),(1672,1108003719927357575),(1674,14093884498192760496193),(1675,8560081976655523029127),(1676,74357129229057803783684231),(1677,7121289985950399848601),(1679,8560329692229227577479),(1680,138003609215111),(1681,126035018231867610875183157),(1682,936861435925414024),(1683,138554573168781),(1684,77380144848956864553558185),(1685,990909029500231833),(1686,968373436022988947),(1687,77379812613877415105822880),(1688,77380144857966262831538351),(1689,117111478493331),(1690,127006747730084),(1692,1153061706366836926),(1693,1153060608667254995),(1694,1153060607123661005),(1695,9445746397715199697049),(1696,111225344864159680946511889),(1697,1135039063399170237),(1698,1108007568822427783),(1699,314470019017617729175188652064),(1700,72845344589573134576918664),(1701,8744801638765309755528),(1702,9445818463007429746864),(1703,77380144848956864486310063),(1704,118211795820692),(1705,609136020754357694537387278470),(1707,1108007568822427798),(1708,99517144965267),(1709,8892375602350102446216),(1710,905311496300576903),(1711,1139534415078768836),(1712,1148557009039925461),(1713,959366238378950809),(1714,9371954918370355814558),(1715,905316444572688534),(1716,75564874335441879278280851),(1717,1144046262788145329),(1719,1085494515534733448),(1720,9408911461862038323398),(1721,9408924972109151125670),(1722,4685878361574743728172),(1723,887308094182588581),(1724,123709689569481),(1725,9445872513898734149806),(1727,792726454291046533),(1728,4503234736435614099234905578946695),(1729,106389051217824415410806801),(1730,1017926228882333860),(1731,131957436235919),(1732,2292169806060655839924442538180616),(1733,106390158035981836895911967),(1734,116010624778388),(1735,1139538264241643693),(1736,77378373745318368485040281),(1737,122060220457095),(1738,846776246755074181),(1740,4706078626516400827190808117182549),(1741,9445746381771072995481),(1742,122060220211335),(1743,106389051208817216156344337),(1744,106115422920873),(1745,1139548160853287132),(1746,1148557009979580604),(1747,1130524467044843668),(1748,77078356160951919358492861),(1749,1153060609606779053),(1750,761196308224704645),(1751,1022438075987951764),(1753,623989487689469876100127727749),(1754,1013427028240867476),(1755,8265145769249180598430),(1756,707149264137011332),(1758,86321931657350),(1759,9371954918371362455710),(1760,2140029502323630850052),(1761,9076870067985174569126),(1763,2576145827361938038853907807453232),(1764,111225344864159682557190192),(1766,633901773380077451713015414940),(1768,9445746396615688069273),(1769,8781690621112601616550),(1770,71939646596761015184359593),(1771,67103316016415098771914884),(1772,477901076598062975933941399685),(1773,1062977068563013765),(1774,1783478785128718412),(1775,1067465272343003277),(1776,27203967239142594794635270),(1777,7822338331541218001049),(1778,8117526773515532419205),(1779,103367843446410118131081241),(1780,4138077076589425978151056727736452),(1781,963883583378350217),(1782,140203907670182),(1784,959374484917608601),(1785,959370086870941849),(1786,9076870068535266394247),(1788,87971199082632),(1789,314474553079804649487087427628),(1791,8301994206003068993669),(1792,812120101642945084477869203524),(1793,9445881521099197178046),(1794,954875284611965077),(1795,1032478869355459468289835941907),(1796,5903665252851260653701),(1797,1843368),(1798,968391028141875336),(1799,9408965508356101619902),(1800,4219246329085289787507094672441476),(1801,7932820615056929751176),(1802,594279228018682811950224908441),(1803,8117414157133615939717),(1804,14020088509751603454037),(1805,999917328065093785),(1806,135802303979684),(1807,1035941177416278183),(1808,279808000370424894123485380652),(1809,106390084249006641502658592),(1810,959370086871089305),(1811,106390158035981836896362576),(1812,106390158108042179981795401),(1813,959372834039341206),(1814,8523409194030191599769),(1815,2576168111189339567431426643779657),(1816,720660063086321799),(1817,1035941177416278159),(1818,14093884498193834369118),(1819,9408911458013143376062),(1821,8301904120816382148741),(1822,1569455793016440002393212236552394054176032803827401506889),(1824,108203399286036679835312166),(1825,87971199090711),(1826,6235720159176139391109),(1827,62871559003799853940744334),(1828,6936696433977169444957),(1829,1787976882365546500),(1830,954875284611965065),(1831,74357129229057799958372487),(1832,7121298999746992791705),(1833,14647097629632178044934),(1834,7748727257969816292311925057536079),(1835,9076843046387410583591),(1836,111225344855152482161532945),(1837,8892371098750475092164),(1838,27204041057644087159070738),(1839,9335065917328211648672),(1841,11437733491713040072726),(1842,9335065917328211706009),(1843,1139534963693428900),(1844,59847953106111429574983815),(1845,140203907670214),(1849,5172633493307947841262007134445718),(1850,8744625990132632494240),(1851,103367511405016791359471635),(1852,138004548878532),(1853,132506990731460),(1854,106389051208817216625811473),(1855,869299194304921649),(1856,9408924972110828871878),(1859,8892344063958235553945),(1860,9445881489759759835296),(1861,477901681024119831346986328219),(1863,9408852893622244475037),(1864,1148557006153785504),(1866,574462515835981351579485937800),(1867,106115020234921),(1869,1148522920823586975),(1880,127006747828393),(1881,9408852893623049855136),(1882,66497856775238581576958099),(1883,53199193144132843315757192),(1884,132503634845865),(1885,905332389907341448),(1886,59848285179034901876375687),(1890,77380661380311127124451497),(1892,74357830281905344559308966),(1894,905329640121639048),(1895,6235720160275651002503),(1896,869299743322611871),(1897,77379554359466430687420575),(1898,76472859994746112152166553),(1899,6494042136800291659911),(1900,1085464278562291848),(1904,9335065917327406260377),(1905,8892344059558377021597),(1906,56494725409288069675770369672351227910),(1907,9445872508950931865769),(1908,85772108210197),(1909,75564874335441879278215315),(1910,623994324093648022934819766405),(1911,623994323909180582197724250245),(1912,13023910283276955811888),(1913,86867928424477),(1915,594283460661206683532781674650),(1916,849265254698484198391960813606),(1918,1139538264241578153),(1919,103367511445549738097287199),(1922,292183169117072673797705310239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595841,get4 s2595841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a41fa8d4b14cd 0x281648e80750cee 0x155c22884a708c1 0xf8c5458677011e) (w 0xbc4069850f01aa 0x220407f88f910ce 0x7ac25884bb096e 0x24f4535890503b6)) (q (w 0x16fc1738c691686 0x1d4502897b121e 0x13cc47f89f7123a 0x24ac496857d0e6a) (w 0x4ac4fa892f0f62 0x3140ce894d1232 0x149c49280c5065e 0x64c02581628aaf))) (q (q (w 0x64e27984bd1cba 0x9cc454803f0015 0xc443b6822d0cfa 0xb644204a058cee) (w 0xd441b383d7120a 0x247403a8841940a 0x59c07080dd0326 0x238c0eb81d30a66)) (q (w 0x16d42db87db1296 0x29ac43e88731412 0x8240af80ed0a26 0x15f439a84f3076a) (w 0x2bfa06ec0c505fe 0x16fc6348a6b03b6 0x1ec449580dd121e 0x1cd427989f5125e)))) (q (q (q (w 0x24b42be8919018a 0x23fc4a68557033a 0x25d447189ea8327 0x3b428988731412) (w 0x27ae3a584f302be 0x76c10a8c6f1209 0x1ef42de82f313d6 0x15f42fe8735125e)) (q (w 0x378421d49eb925a 0x16ec2db852b0096 0x10ee25e860102c6 0x75c0e980e11081) (w 0xfbc64d484181da 0x16d441b852d0c02 0x247403a86771082 0xbfc09c813f0876))) (q (q (w 0x252c42e889711c6 0x21e44338a090fb6 0x3b4289887d10e6 0x13cc1da820902be) (w 0x64c496857d0e6a 0x23fc4f587b11256 0x2464062819d0aae 0x4f4487419d929a)) (q (w 0xcbc0c9819d0877 0x64e2938925018a 0x24c20cec8b30d05 0x3b922abc4bd1606) (w 0x16dc2958de114f2 0x14ae39a84f30b76 0x1d2c32a86cf10ed 0x225c300857d09e6))))) (q (q (q (q (w 0x144c439886712ea 0x26aa32ac57d09e6 0x101449886838e1a 0x210634e85bd1c5e) (w 0x182a32ac5bd0ca9 0x1b22459c1f90986 0x287c24484ef05b2 0x1904494840f0ce2)) (q (w 0x21ac44183290a6e 0x23cc47588ed107a 0x1145b985cd0756 0x2c487802d0086) (w 0x15dc482811112f6 0x247427985870b16 0x24bc3a5812b13f2 0x19dc2318a669357))) (q (q (w 0x157c28b8a8b1152 0x24141b38b5511be 0x243c4bd800d170a 0x13cc2e485c50b9a) (w 0x1d46b387bb0e6a 0x88c48e8b0701da 0x27ae49687b3125e 0xffc494867108a5)) (q (w 0x252c4ba85371c6a 0x24141b38b5511b2 0x2c1c03a8b85004e 0x24bc4fc87bb1256) (w 0x88c6b3812b0f66 0x145c1f18eba93eb 0x1145b988eb10ce 0x25ec005890f140b)))) (q (q (q (w 0xbfc4d589eb13ea 0x2c1c4978df901da 0x1ecc1118d6700ea 0x246447f891d0f76) (w 0x1cd4279892d124e 0x15242a38545018a 0x21ea0c9c94d0326 0xcac48c487b876e)) (q (w 0x34524fac0c513d7 0x243a4bbca9312ee 0x24145538a1f9766 0x38f2510c74b1622) (w 0x241414f858b0cea 0x1cd477189330ba6 0x37aa51bc2f307c2 0x35bc6ea86f90996))) (q (q (w 0x1e3c31f89290cde 0x20f443588f10652 0x24f44448881150e 0xbfc09e827d0582) (w 0x28dc48785cd077a 0x149c4fc892f0e96 0xd04216873509e6 0xbcc1ef839307c2)) (q (w 0x3b145b789288c7f 0xa7c09e80fd0b16 0x3a3c1d7890f120a 0xf841ef863f13e2) (w 0xbcc47f87350446 0x2a4425f89bc8c7f 0x85410f890511f2 0x32ac482486b83b6)))))) (q (q (q (q (q (w 0xecc4928b5d027a 0x16fc43583e107be 0x6fc49789f1121e 0x149c31f89270afa) (w 0xbcc47f873509e6 0x23fc3ee89268c7f 0x85468147dd923a 0x3f441e89050652)) (q (w 0x4f449e8a6b1112 0x243c2df892505fe 0x15f463b892f13e2 0x1d451c82470fba) (w 0x149c179863f123a 0x364231fc8ff0e6a 0x243c4e7890506de 0x1d2c5d98a211622))) (q (q (w 0x1d0c77b49bd8446 0x2dd43d183431443 0xed42f282e5139e 0x28de1118e8913e2) (w 0xb941e28aa10f41 0x1bc30688f8878b 0xca4123826f0096 0x39741e283df0726)) (q (w 0x24a42da85c70e86 0x25f45b7816914d6 0x8b451b890f027a 0x1f6c4a5885d0622) (w 0x21f44398879107a 0xd4407e89c90b16 0x3a3c7448905141a 0x249417f89bd125e)))) (q (q (q (w 0xc2c27985270446 0x18fc49588ff0e6a 0x3140c9892d13ea 0x144c45e8600878b) (w 0x4e409f852b137b 0x13cc67980dd01da 0x12f42be80c50e6a 0x4f45a140dd93ee)) (q (w 0x249406e890f0b7e 0x249c25e81bf125e 0x24ac47f8527078a 0x64c49689f50c7e) (w 0x22a44bd40dd818a 0x26ac43b890f0cfa 0x13cc497874b1766 0x5421e2c0ed123a))) (q (q (w 0x3a245068829146e 0x37e417f83c51d1e 0x249c1118d67160e 0x1cd418585270a16) (w 0x23fc48e8075125a 0x14ae63b892e878b 0x130c4e4c1f515f9 0xbc41b788f9120a)) (q (w 0x27c41048d91139e 0x2d7415f83de86df 0x23e474482f101a6 0x241425884c303b6) (w 0x4f41738b4318d2 0x24941b7890f0b7e 0x1d41e2857d0a56 0x18fc49580dd123a))))) (q (q (q (q (w 0x314279852711fe 0xcbc4fa892d0326 0x288465f40dd818a 0x34e4230875b19c6) (w 0x84430c861d08ea 0xdbe1da85e50f46 0x19dc4548d4b08c1 0xd0c05e81d50bb2)) (q (w 0x24cc1c8898905e2 0x940138a0d02e2 0x31244bd81450222 0x1d40b1830b1b22) (w 0x5420b8c223160e 0x26ac0b8890f140a 0x13cc293892f05fe 0x1f7449680c50e6a))) (q (q (w 0x1d46fc81630326 0x24741118b0701da 0x27d42a289270a8e 0x5c606e854911fe) (w 0x5c41b78e8f189d 0x88c0b18b071bf2 0x247403a89f50fba 0x15142a388ff124e)) (q (w 0x149c28580dd0a92 0x3760c980c50616 0xf820b8cb5d1d11 0x5c20c9c21516ba) (w 0xb641ef4171842a 0x5c610a81710766 0xdbe206840b14c5 0x33544408ca11209)))) (q (q (q (w 0x13cc095897b12e6 0x3b456588dc878b 0xf144c5815f0096 0x103639a84f30412) (w 0x374295c7b913d5 0x99c68d463f818a 0x18c431a87730d26 0xf14206898b07c6)) (q (w 0x99e3db892b0412 0x1e2c203802f0879 0x225447883291c52 0x252c543883d10ba) (w 0xeac4b98889110a 0x19ac133890f027a 0x12f442089290c4a 0x253448c87b71256))) (q (q (w 0x13cc31f89270b7a 0x249448e88ff04c2 0x31406e82ff0a4e 0x99e195890c805f) (w 0x3743b080c5005e 0x23e41788066805f 0x15bc30084b10986 0x25ec0a081111372)) (q (w 0x3bac4e74067842a 0x9d4022800b079a 0x24a43a48dd309de 0x321c3c4869b048e) (w 0xbfc1d58bcd0652 0x24ac033890f102a 0x24144f587b70706 0x219c44a88f11522))))))) (q (q (q (q (q (q (w 0x22044a58a87107a 0x149c095893d1112 0x19dc39c807509e6 0x19e29589270b7a) (w 0x8540af8e451b71 0x165c04d81b6881b 0x272c25585f508ba 0xbc41e689d11d16)) (q (w 0x39141c18e9505ca 0x23c43c5409b842a 0x29ac4448a87107a 0x243c09e83ab127a) (w 0x57c01680ed0136 0x9842938215081a 0x249c2de87390f02 0x3a5204dc7b71256))) (q (q (w 0x23e41788b311336 0x181430081f50962 0x219c48788970412 0x2414548857f152e) (w 0x16f403389eb0136 0x13cc33b852b124e 0x1d406e80c50e6a 0x6de348846080cf)) (q (w 0x3743b0806704cd 0xbe47f802f018a 0x24343dc85bd124d 0xba033c7611232) (w 0x1182017c0c5065e 0x1182133c58f0b3e 0x2d5c487452b893e 0x24641118ed51d22)))) (q (q (q (w 0x163c230459791fe 0x2dec30c8c490c0b 0x109c32d463f923a 0x249c5bd891c9153) (w 0x31242ec846091bb 0x24ac554890e9357 0xbc41798d9111f2 0x241410a8a3b0706)) (q (w 0x252c43388951522 0x13cc4fc893d1102 0xdc44c48bf09373 0x27461048d910702) (w 0x249c47f820b0c7d 0x27d607e89048c7f 0x26aa4fbc3510371 0x82c48e863f11ba))) (q (q (w 0x264a31fc92711fe 0x237651d838305b2 0x2c520cac1990329 0x34d4494869d06de) (w 0x654188822d0026 0x15e41f18ee71256 0x5a4043851508d2 0x13cc46e890501fa)) (q (w 0xeac06282ff0e6a 0x22243ed8807125e 0x2214457888110ce 0x4f449e8a8711e2) (w 0x27e476a890f005e 0x246447f82231d22 0x374493894d0b2e 0x16844fa80868027))))) (q (q (q (q (w 0x24bc09e80130ade 0x88c76a8e91121e 0x249c4a689190b2e 0x23fc06e80c50e6a) (w 0x243c09e89b88027 0x24bc6c885bd06df 0x15e610a81710706 0x243c457c5bf1951)) (q (w 0x241407e857f13a2 0x253448c89250af2 0x1cd429388ff0026 0x4e01780dd018a) (w 0x1a441f78e790eed 0x31419b8012805f 0x314197801281bb 0x1fec0b981c28027))) (q (q (w 0x1e2c63680010062 0xeac1d286a30652 0x1b5a000c571179a 0x1a0c29640319182) (w 0x1ce434e840514b2 0x1b5c561860882e7 0xcde2df8a6a8387 0x1d0409e884b1799)) (q (w 0x3b441ed43a58b7a 0x264a2bcc21107c2 0xcb44894683856a 0x10602084268f17) (w 0x18323fdc09911f9 0xe14289484b80a6 0x33dc1d7438589e6 0x21d24a6c7a111fb)))) (q (q (q (w 0x14c55b46e58dca 0xf7c0ed860290eb 0x1e7c25489fa9357 0x15fc1c249f58eaa) (w 0x1fe2502c73501fa 0x1cd469147f98e7a 0x28de05a82829443 0x263c240856308c1)) (q (w 0x27d435e899b1386 0x33dc1d789fb18e2 0x843b881b894af 0xc32531c6350c62) (w 0xa46bb83fd0702 0x1a1c33386310c66 0x15fc48240298c4a 0x295a435c86b042a))) (q (q (w 0x4c3c54a578e86 0x8540898b7c94cf 0x2624173890e94f3 0xdf41ed83e1164e) (w 0xb9c104890e9517 0x2a3e53c89051516 0x245453c89050afe 0x2a4e47f84f314ce)) (q (w 0x3b444a8cb302bd 0x15bc1c28601157f 0x28ec1ed82b51326 0x281425e89050706) (w 0x1cd443580291256 0x16f44fc84f30616 0x142c2168a57125e 0x12fc4d8893c9327)))))) (q (q (q (q (q (w 0x87c48788f9027a 0x13cc54581db0412 0x29e4482857f0b7a 0x2a4c04c89269363) (w 0x3822545c0131226 0x1a944ef4a9380d6 0x241454b890e9587 0x298a565c2150412)) (q (w 0x572531c3f50222 0x24d4005897b00be 0x3af249ac113151a 0x25ec20e805f04ae) (w 0x298c182800b0506 0xdf44a38a8d126a 0x13ba49ac6690c4a 0x8fc34d82f90566))) (q (q (w 0x19f446286330dbe 0x2a7c562889b07fe 0x30426181f50c02 0x3842060c2c70c4a) (w 0x75c2fa849d08b6 0x3844bd800b0152 0xd3c0c088d50636 0x1c41758759060a)) (q (w 0x241406088f9175a 0x24ac3d68527126a 0xdf43dc89270f6e 0x31a2060c3cd0cd2) (w 0xc145d6813d03d6 0xb9c48248d5928e 0x249c060890f11aa 0x256a060c7390f72)))) (q (q (q (w 0x251c41e82fd1cc6 0x24f434d89051112 0x243c09e83a505ce 0x1ce427983931312) (w 0xdf406083d695a7 0x82421d8c688183 0x13cc56980c103b6 0x363c39c87b9124e)) (q (w 0x195a060c6250cd2 0x2c141841d04ae 0x2a345318721060a 0x15fc4828947042a) (w 0x18943348d8f0182 0x2474533891506fa 0x243449488ff0026 0x1ee449380670ec2))) (q (q (w 0x2afc1c240c19516 0xe1639c84f31c52 0x2afe2798e2918ea 0xa445468c931699) (w 0x2afc2bf89050226 0x15fc1734abf86fa 0x8541048905121e 0x299c48a8abf15af)) (q (w 0x19c49589270182 0x2a2c3db87b9121a 0x3063b084f311fe 0x122c3698751081d) (w 0xdba245c6010976 0xcb4489836f93a2 0x1d462de878111fe 0x252c4ba88970915))))) (q (q (q (q (w 0x21cc43380330917 0x3f4548884314d6 0x16f439c873509e6 0x1b4c00086009087) (w 0x20f4403889511e2 0x22244a58a87074a 0x4ac4bd893d121e 0x13cc0c6809b14c6)) (q (w 0x16f42fe87390cba 0x1d413087b71256 0x210e2bf8842831b 0x1cd417f818d0f15) (w 0x13cc2de8acb123a 0xe0c49488ff0c4a 0x1edc4958843120a 0x382a0c6c0c10ea2))) (q (q (w 0x1d4649387b90fba 0x23723eece0b124d 0x205409488438b42 0x23765838d671bf2) (w 0x88c31f87dd00ea 0x142c0c689270f72 0x247418588ff0a4e 0x243452b892e831b)) (q (w 0x24a43b0818d0c7f 0x16f41b78992831b 0x10b4014436f8f02 0x34bc63188888053) (w 0xd444cd893d01fa 0x28ec1f0813d120a 0x27442cb82f3121e 0x1cd432e82ff0052)))) (q (q (q (w 0x23fc111850b0616 0xc441168d348053 0x29ac28a819507c6 0x219c421890501fa) (w 0x222444088070fb6 0x4f41d582ff127a 0x244c4e88597121e 0x249c014892b0cca)) (q (w 0x1cd447f84f306de 0x17420640298e72 0xbfc000419582c6 0x2a1c41e880711e2) (w 0xf1449e890f1112 0x24141c281950256 0x2b2c3328a051226 0x1ee4033892b124e))) (q (q (w 0x13cc39c80290f6e 0x63431f873511fe 0x649480c10ec2 0x24142bf84f3151d) (w 0x11bc3ee402994f2 0x63647f8029124e 0x249c49a88d5121d 0x2bfc04341958f72)) (q (w 0x90c1838c7a810f 0xdbe190831b02ba 0x144c43988670915 0x4fc1b780ed0fb2) (w 0x249c48e84f3010e 0x90c31a40878e72 0x1b4c3c2438587ea 0x2a1c44a88f10c02)))))))) (q (q (q (q (q (q (q (w 0x1ce427989bf1296 0x270464e8600878b 0x23ac4788867113a 0x2c20e805f078a) (w 0x21c07681070dfe 0xb9c487897b06de 0x18941c2892709e6 0x241432e891d1252)) (q (w 0x13cc56983d7032a 0x1ce43dc892706fa 0x24ac49486251b1e 0x21e32e891d0f6e) (w 0x10740cac0430cad 0x2a34390836f0016 0x15fc48289470226 0x1ee4493837d010e))) (q (q (w 0x24744948625070a 0x13cc56b40878cba 0x24340338927010e 0x3043b0818d0f72) (w 0x21e47f8001122a 0x18c4121830d07f9 0x24ac31286870c66 0x636216865d0cca)) (q (w 0x244c2378029124d 0xa61be850b031a 0x189467382390929 0x10b432e86651226) (w 0x24ac3db8028831b 0x24541be8087031a 0x142c47f89290002 0x131c37d40018182)))) (q (q (q (w 0x1d5c17683ef08c2 0x302c17640298c62 0x3064e78274810f 0x2ec460587230051) (w 0x1af463840298d0e 0x23720c6c8fd1336 0x2ad4138430d8446 0x368411c8efd139e)) (q (w 0x158c66343c58c4a 0x87c1ec85ab05f2 0xa449542f98446 0x249a206c65d0cc2) (w 0x1e042e689b9061a 0x247403a85270a16 0x2744487813d122a 0x3f419b430d91fe))) (q (q (w 0x88c482856f124e 0x24bc7448171131e 0x2744487813d061a 0x93c48a873511fe) (w 0x1cf4545840d1226 0x5c648e88ff0002 0xc3650889751665 0x144c38083251801)) (q (w 0x24142bf830d10e6 0x4ac1b780ed0226 0x243c1048ef90a62 0x1cf42798249074a) (w 0x245400989130d3a 0x24ac48e88ff14ce 0xcde3dc89270f6e 0x241433e856f06ed))))) (q (q (q (q (w 0x225454886dd0c02 0x22144a58867118a 0x2724482436f9102 0xdbc298812b0136) (w 0xb6417288f90986 0x243c74a82c705e2 0x1edc49584f3074a 0x245439a87b9124e)) (q (w 0x19844898075049e 0x24ac34e83370cba 0x5c43db890d00ce 0x1cf43b088ff123a) (w 0x299c48a409b8002 0x26aa0b8c09b06fa 0x219c16084b1112e 0x15fc54886f30df6))) (q (q (w 0xbb43a886870b7a 0x197427986611256 0x4f44dc8926866f 0x173415c83df0446) (w 0x273c03a890f0182 0x1e0419b891313a2 0x30632e891d11fe 0x198449582ed13d9)) (q (w 0x15fc45743378cba 0x3a444878223124e 0x24bc19b891313a2 0x439e81710182) (w 0x3f44cd88ff06e2 0x245439a8383120a 0x329a060c09b06fa 0x225c47c860100e2)))) (q (q (q (w 0x243c613886703ea 0x249c54b857f1522 0x1ee403383d307aa 0x266c07e87350182) (w 0x23fc48e8905122a 0x26c1be838309e6 0x68c0418b3e80cf 0x243c2df886a80e3)) (q (w 0x13cc1118209124e 0xf8432f87048137 0x26c19689130026 0x30647f80670002) (w 0xbb473289b1124d 0x21043ee41719816 0x1cf427981711256 0xbe20b8c66304c2))) (q (q (w 0x33dc47e8bb10902 0x1d544e1898f10c6 0x142c1308171125e 0x197c428417194f2) (w 0x24540b88913018a 0x23fc03380010182 0x24ac1608a188183 0x273c32e865f07be)) (q (w 0x26c58789130026 0xdc41be899b122a 0x23fc03380010182 0x249c32f88408137) (w 0x1edc3dc890d1256 0x1cf43b084f30136 0x195a000c0670002 0xcbc000406796ce)))))) (q (q (q (q (q (w 0x30619a80008137 0x245406083991225 0x245204dc91d0136 0x9861be8171865e) (w 0x270a04dc0010136 0x19cc01442f98d22 0x60b880008053 0xcde37986b31335)) (q (w 0x19741b7c23910a5 0x142c06089130026 0x41be809b085a 0x4e1f78a7c8003) (w 0xa0a000c0011231 0x17c024409b8d1e 0xe661db8e9a8183 0x2b6a1d2c6671961))) (q (q (w 0x2b821dbc9f50d8e 0xd041c6440d8e7a 0x165e34f8e208917 0x36f231fc1111599) (w 0x62a347c1b5028a 0x108c32b418b8ad2 0x2d416188a88847 0x12146ef40b98172)) (q (w 0x1ace3398810890b 0x32fa363c5f31655 0x1cdc4ae46d38f66 0xd36399834c8e0b) (w 0x5a2353c7370d4d 0x1cfc2c440f181e2 0x1626332884a82d3 0x300a3a8c5c31551)))) (q (q (q (w 0x1d045b647858e72 0x21062ef8e2c9023 0x2782425c7b316a1 0x246c048518e42) (w 0x218e1048d9090a7 0xf122b5c13f0ad5 0x1cdc18643c58cd6 0x2e615d80b8861b)) (q (w 0x38ba06dc74b01b5 0x152c2ab486b8cbe 0x5ce32f81728aaf 0x2292454c7411e09) (w 0x169c65648a583be 0x22be1c481210642 0x214a46ac21f1bb1 0x1ee4421485388be))) (q (q (w 0x23762798c269087 0x1dec3bf87590135 0x24d619589148137 0x184c489495d8002) (w 0x66c53f8e4c9327 0x66e31282391d62 0xd3a407c80f11fd 0x93c47f49ab8302)) (q (w 0x264e1df89929363 0xccc40749b98002 0xccc4d8480f9256 0x44dc895d123a) (w 0x197c0cd89289363 0x26c4407842d0cba 0x44ae89b901ba 0x5ec0e940018a16))))) (q (q (q (q (w 0x42a287dc81bb 0x37e46278d668337 0x2464770884302ca 0x249c2858527126a) (w 0x24740cd80750a8a 0x42a488ff0a8e 0x203c11189ea901f 0x23fc2a28927122a)) (q (w 0x23fc12780010a92 0x42a3891d0a92 0x151c48d40018336 0xee4311419b8a8a) (w 0x231441c424f8be6 0x110423983fc8c47 0x203e0c0856c8883 0x263a41ccef10c11))) (q (q (w 0x222c4b54843831a 0x47c0dc488b8eaa 0x2c40eb411f8112 0x75c24e80d29237) (w 0xfdc31b49358162 0x1a0c1f0495d8d22 0x168c230468387b6 0xad414145a38b26)) (q (w 0x26c62688456856b 0x26e61ab83631049 0x1182086c10d15d1 0x13fc2fd49bf96f6) (w 0x27261fb84609383 0x26dc45184910d55 0x2502355c7390a5e 0x1aac4db8531055a)))) (q (q (q (w 0x1ce451746ab8e72 0x252c4ba86aa9147 0x116c22e85f68d57 0x4e394801293a3) (w 0x171427cc4f90a61 0x33e05480ce93c3 0x1a0a055c0ab0199 0x11cc29549ed8f72)) (q (w 0x258c26b8460940b 0x1ed42cd861f1202 0xf8415c899a945f 0x13fc28e4a5787be) (w 0x23f44fa45938b26 0x299e24e86f694c7 0x286251cc0751471 0x14448e4a198cde))) (q (q (w 0x9fc1de4a7991f2 0xebc6d443bd84fa 0x4d447d4a7d8702 0x169c67748fb827a) (w 0x3b9c3ab89c894ff 0x88c5174a8b92c2 0x2a5e392851c951f 0xdc44cd82ed06bd)) (q (w 0x2afe2eb8ce886bf 0xa0a04dc99b0135 0x1d6477e8eb91a9e 0x2b2e33a86870e46) (w 0x2a2a566c3b319d5 0x2a2e2cd89611596 0x2aa438c37d10e1 0x2402055c00b00ae))))))) (q (q (q (q (q (q (w 0x1b045664acb8446 0x8e43938318959b 0x1852569c37d13de 0x34ec6af4ad7898a) (w 0x2b6e2cd89c9036e 0x3112570c2e11335 0xa0a574c0d1053a 0x1c3c0b942e385c6)) (q (w 0x37c4712417390d6 0xfc454b877a90d7 0x2bae08d8522952f 0x103a576c05702b9) (w 0x103e29685310066 0x18dc31c86250cf5 0xf7c15f899a95eb 0x1bc10f80d307c2))) (q (q (w 0x1edc6944af985e2 0x1d433b845695fb 0x4e47254aff87e2 0x10d400783ea9607) (w 0x13ec73b43eb887a 0x3c02a87df0006 0x10144088435087a 0x252c4ba88a28007)) (q (w 0x118400983ec80ab 0x2bfc2c984530936 0x14aa009c3f100ea 0x1bcc4b183ed9a7a) (w 0x1a1c17987b715fa 0x14ae27f8ac689f7 0x113622b803b0899 0x2b623dac7b51515)))) (q (q (q (w 0x18bc18f47df85e2 0x90c1fd86369023 0x108e12a84229147 0x2472545c7b71231) (w 0x20aa563c9270a96 0x177429c482b8fa6 0x2bf627e853895b3 0x147250ec6b11439)) (q (w 0x308c0054b0f9392 0xf641a782ec962b 0x134c36582929657 0x10a2149c27d08b6) (w 0x1b2e29e853f0bde 0x2a0e3298a830ca1 0x2cb638d8721173d 0x2dfc499836d05d9))) (q (q (w 0x2a8c3b54b2f96b6 0x24b42a38a1e8ed7 0xae45c74a1f8002 0xd0c0d381829547) (w 0x1dec0e2c1c501c6 0x11141c2800a9663 0x258c274444597b2 0x163c579845d08be)) (q (w 0x36ac222838c9667 0x355c29d871d0ef6 0x1e34598817f0302 0x186410882050eae) (w 0x2cca102c58f0c2a 0x13a21c6c91f09fe 0x248c10284459b46 0x117422f838d0002))))) (q (q (q (q (w 0x186410786150eae 0x6940b042058b1e 0x14ec223877b0686 0x8143ab878d1662) (w 0x83e2c786190c2a 0x10a21c6c1a70ef5 0x7140c1853b0012 0x1e320c1c77b0686)) (q (w 0x163c3ab8619071a 0x1d1c5988d56838b 0x18643ab845f0306 0x7143c682050b1e) (w 0x5c20c1c0011246 0x1dec0d3822713de 0x137c47f89230f1a 0x185430c87570306))) (q (q (w 0x5c600082050b1e 0x5c4000820f1245 0x117c0b88221088a 0x185430c875708ba) (w 0xd0c0d241718b1e 0x1d5c27f88d30ada 0x1d5c3bd891f0b1e 0x5c4102858f0c32)) (q (w 0x60e2518de482e3 0x2b5a0d2c4130a71 0x154c48e41a78bb6 0x129437b41c58a16) (w 0x6962ed81a4840b 0x196a107c5db188d 0x89e3a385390e52 0x18d464f87290a71)))) (q (q (q (w 0xc0e3a28302871b 0x33e2222c49b08c1 0x35fc04f44478bb6 0x2be452b88d109b2) (w 0x28ec0b283811336 0xbc403783e107be 0x118226cc2230f72 0x20a40ab84290f92)) (q (w 0x397c5478ed91432 0xf7c1608a3b1546 0x88c70587b905b2 0x13a43028dd082af) (w 0x1ee470584d902ae 0x2a8c3918dc282af 0x1ee416c83df0582 0x261462d87770446))) (q (q (w 0x4a40a18df90a0a 0x167c6e88d3d08ee 0xb6451d8e5f02ae 0x55e1118e0b0f72) (w 0x55c0af8c931461 0x35fc6d641578446 0x1ee416c8aa302ae 0x5c20abce0b0446)) (q (w 0x266c59244df8baa 0x55c23082230f72 0x3c20abc7b909be 0x1c44dc87cd09ee) (w 0x19f436d88c91006 0x1a74125824d0ef2 0x4ac12382271252 0x3c60ef892b0a76)))))) (q (q (q (q (q (w 0x24a433e869d0db5 0xca22a9cd350ef2 0xbfc07885530c46 0x243c49789051256) (w 0x14ec095891f11f2 0x24541c6865d0726 0x15bc24484d91cbe 0x24042cd8de30b42)) (q (w 0x51c24f83030962 0xf8416383db0a76 0x126c5c1845b1c16 0x55c2ed82230c3a) (w 0x1cfc49440f18f72 0x3b41a48d3501e2 0x346d68025139e 0x266c00583e107b6))) (q (q (w 0x116c480859b1bc6 0x14ec0a181491c16 0x88c3dc861d0936 0x9ba078c1570bb6) (w 0x36b401282d91546 0x50c00580f100d2 0x187424d853b0292 0x88c70581570bb6)) (q (w 0x137c4df40f18f72 0x1ee411180f1041e 0x55e3a28ad881e3 0x367422a86771c15) (w 0x2c6bc84610bb6 0xd263dc84df1832 0x106c26880371a49 0x136638d8b96871b)))) (q (q (q (w 0x106c1c686910eee 0xd2400587b90b3e 0x53e002814e8693 0xe363b486ff0ed9) (w 0x3802295c5950a55 0x107c6b845538cbe 0xe044c4458f8d76 0x1d641b88d688c0b)) (q (w 0x39ac0238dec8c47 0x90c30b8ae28db7 0xde41b68ed28ed3 0x14e22bcce0b0af2) (w 0x1a123b6c7210e5a 0x5ca342c827116e 0x1c2c630477b8b7a 0x1e3603d815c8e17))) (q (q (w 0x16ca3e4c4bf14bd 0xd6c3b388b78e9a 0x1d3c45b48c98b0a 0x1dee2a5877a916f) (w 0x26fe10e8b5d07b5 0x2c5250cce9704dd 0x10643a3833f1a22 0x12f42a58aee9463)) (q (w 0x1a1c1d24a8f880a 0x17464ce85d095b3 0x18da181c5dd0605 0x1d546d2499d8d22) (w 0x3d607a8e5295f3 0x1cfc12684090c91 0x312c25381d08c93 0x126c21441d18a76))))) (q (q (q (q (w 0x2cc60768164964b 0x2cce3d985dd0c39 0x180216bc82b05ad 0xe8c45d482b9842) (w 0x22ee1d485b28747 0x24fe1f2867f127d 0xe3259bc4810c6d 0x16742924b3f86a2)) (q (w 0x2d461088b809687 0x19f469389f70ec9 0x283e0a38a0e93ef 0x1d9a5aac5f10a85) (w 0x161c49f45778aee 0xf6c50083e08b0f 0x2d5e2be8600927f 0x1fe25b3c135151d))) (q (q (w 0xed41eb47f98d3a 0x178c105885296db 0x232e11188ca8bc7 0x2dd6383870f0a65) (w 0x2dee00087311259 0x154a5c0c6651255 0x13cc2a3850f14ee 0x9f41d9838e9717)) (q (w 0x1eac0b84b8f8682 0x114626a845082e3 0x148226ac3690ec9 0x22b41584b978232) (w 0x16c06742b18c8a 0x1c4438b8aaa80b7 0x33e39887d70622 0x1c46393876f0635)))) (q (q (q (w 0x33238bc41f1439 0x8643b7c0d50942 0x28762f48d568faf 0x2bba555c5bf151d) (w 0x13ea5cec5bb0966 0x166422244fb8cea 0x2e7e30c861d0b1a 0x2e8625284a90a75)) (q (w 0x2d220cac19504b1 0x26aa12cc747083e 0x140461249ab8ebe 0xda4340838c9693) (w 0x2f5608a8db49757 0x2e5a5ebc4191cb5 0x4545a143f387e6 0x2fc61be8d429687))) (q (q (w 0x382a600c5df1bad 0x2d62601c16300ba 0x324c0b2851f003a 0x167610b859d1686) (w 0x1bea5a1c7af17cd 0x16ba5acc6890cea 0x303a605c45b08be 0x12742754c0f8b7a)) (q (w 0x308606f8d509827 0x1e7a612c3f71a09 0x11d422b4b45968a 0x15f439888dc986b) (w 0x29be537860091bb 0x64a622c7310afa 0x31720c9c215118e 0x21a269c67309a6))))))))) (q (q (q (q (q (q (q (q (w 0x1c5a043c2e11336 0x1a2473d47178e8e 0x30f46a28428918f 0x13c02687ca988f) (w 0xfec27e8b969893 0x39ac36d8426972f 0x312e3a38afc884f 0x27f2626c7b119d1)) (q (w 0x100c6f049fd8b86 0x126c4af8948989f 0x165c3214949893e 0x29062618a4098b7) (w 0x298a043c7b7010d 0x2bc5744c618e8a 0x262a574c2df041a 0x1d144a64c6d828e))) (q (q (w 0x1eb4630494d8f5a 0x14e41ff864298c3 0x195a637c4f10e26 0x10643128669057a) (w 0x1b0e36186c90e8e 0x1182638c45b1ac9 0x1d145f140b18162 0x1c5a35ac6b50bda)) (q (w 0x1e6c37b47178cce 0x170425986008f37 0x2f8e14e809e8967 0x313e27b84f5189d) (w 0x143a59cc7451671 0x10946764c759bc2 0x2b2608c8ac8884b 0x14f41ff85b514bd)))) (q (q (q (w 0xbdc06a4a5f8a7e 0x13f45224c7b843e 0x2a645ae8ab8948b 0x1ea46164ab985be) (w 0x35ec1608a60985b 0x1ea463ec7550f42 0x326e6248aba9933 0xad2072c0e50f21)) (q (w 0xb0436442b5868e 0x8c23f83fc8d93 0xff60fb8a9a8047 0x2a23fc50714a5) (w 0x2672283cb4d15c6 0x1e46121846107f2 0xfe612183f90c6d 0x36124cec8e71245))) (q (q (w 0x4740054a53847e 0x8c31b410b8216 0x47611f8e668047 0x247254dc9c90c61) (w 0x248a5a6c9131702 0x327648f8b818002 0x424650c1190015 0xdae19e836a994f)) (q (w 0x17d2223c225088d 0x2b622fac45b08ba 0x1c663438e7b0e32 0xc6a56cc14515d9) (w 0x2ace19082431566 0x30aa576c4290a7d 0x1182654ccb5055a 0x32b62c68cab8b32))))) (q (q (q (q (w 0x2b32657c17903a9 0x175c0b84acd8f66 0x235613f88d482e3 0x3b3a31fc2130c7d) (w 0x48c3b44cb18412 0x2cce1118b328ed3 0x328a1d6c3ad0c45 0x1cec1d146238e76)) (q (w 0x25262f689488747 0xa2651c7311c31 0x1edc04d40298f6e 0x1fe632f87f88137) (w 0x2cba1afc7b706bd 0x151446e4b2f8f76 0x2e762008b9c91bb 0x31ba55cc2191571))) (q (q (w 0x77c03847098e12 0xe39e800280e3 0x7520efc0751d99 0x88c6694c6f8686) (w 0xfbc4634cb38f76 0x194c1598a82918f 0x1d6c55f46f58dea 0x158c4ea4a838f5e)) (q (w 0x1eec4eac2231966 0x2a841598652957f 0x72265fc7430e46 0x7263128eb10472) (w 0x1c5c5a783ef08c1 0x9f419d4bd797ae 0x170c1d58d468677 0x441958c72998f)))) (q (q (q (w 0x31a444b88670a1e 0x15142798e23184e 0x45c6d64c278afa 0x19a41fa863498e7) (w 0x189433489b49993 0x2dac5d849b58e8e 0x341a667c7b70d0e 0x1bd266ac7450bba)) (q (w 0x194412182390882 0x39ec1d286250e8e 0xec60044418cce 0x283c1058b8902c6) (w 0xb043624651828e 0x53421081d7095e 0x14e426884288583 0x1c6c22d86151a42))) (q (q (w 0x28946ad44af8e4a 0x5ec2c8856c89a3 0x13fc2c68af282f7 0x36844e782708adb) (w 0xfbc22845918472 0x1b163d88be688a3 0x46c564801b1b19 0x13d427b8de08deb)) (q (w 0x3572512c5110a26 0x14143ff4ac98292 0x16f42984be78286 0x59237ec7030dfa) (w 0x16f46544c01822a 0x290e10f8a4299bf 0x2e146fc80450015 0xbbc1714ce182c6)))))) (q (q (q (q (q (w 0x6d424181b085c7 0xbbe3878a6c8363 0xb12671c6a50b65 0x161466b4ce58d7a) (w 0x3a1c1224cd7897a 0x1acc1f7886f0526 0x119c3b142458ce6 0x2ca149c5810c02)) (q (w 0x14ba059c2f709c2 0x8ec33d44678266 0x97a318c6310c6e 0x13c21f4ceb8072) (w 0x277c6ba80f8809f 0x1d9414386d8887f 0x1b6622f8a2a850f 0x1b5c36f828905ad))) (q (q (w 0x28ae0798dc085af 0x2af2676c4a71c65 0xc144d541918322 0x127442949ab9986) (w 0x34c066847909ca 0x27a066c0a900ae 0xb7c46880d308f2 0xd7c3bc447984fa)) (q (w 0x13965bb891486bf 0x232a429c6890c6d 0x2af448a4b778bae 0x33be6d089149987) (w 0x11aa67ac37d1229 0x2af4525446988d2 0x3292235c3b11312 0x1e82525c6250cce)))) (q (q (q (w 0x248255ec7430eb6 0x2ae475b49218afe 0xd141414cf796ba 0x2bee2ca8afa99f3) (w 0xb264ef82c910c1 0xaae4a082ab1ae9 0x2a641758989195d 0x2f0e2f68bc29283)) (q (w 0x245267fc1490849 0x1c3c538488d911a 0x219c39883671522 0x340e2be860b112e) (w 0x3202580c5451601 0x34164ca8c8180be 0xdf61be808707c1 0x144a689c5e70db1))) (q (q (w 0xae412f4d158afa 0x34762de88dc8573 0x355a0bdc5d902f5 0x2a2ecc7450bce) (w 0x348e62887eb1592 0x348a692cc930015 0x2b9c5864d298412 0x2fbe2ec8bee961b)) (q (w 0x34d60e984ab039d 0x308a180c3011c0d 0x16c269bc66d0832 0x104c2ed81a715fa) (w 0x382a0d3c45b08be 0xbcc5ac48939126 0x3036606891496b3 0x240a11ec23d1b29))))) (q (q (q (q (w 0x2a481c57d0b0a 0x29dc2884d3b8032 0x11fe23f846094ef 0x2af206ec5eb01b9) (w 0x1cc432a45d78bae 0x29b653688808cab 0x3452268c4dd09a1 0x24b439884f30a8a)) (q (w 0x43c18f4d4b8002 0x16dc27c4d4f860e 0x24540908c1689f3 0x305e4ca815e8243) (w 0x355609f84070a5d 0x355e2b9874d14dd 0x114c2778a0508a9 0xf5c16386dc940b))) (q (q (w 0x25dc1e08c269ab7 0x15f439887410b7a 0x25de10681d68783 0x245a613c1490015) (w 0x324400549178662 0x309e6138bbe9923 0x2efa586cb0d1229 0x34925dfcc270286)) (q (w 0x44c1bd87eb1746 0xe2a51ac215146a 0x1cec2e183ab03c6 0x309e3a08efe8717) (w 0x2452354cbb70d51 0x1f0c60b431b8636 0x308a60bc2071906 0x4d46194c239af2)))) (q (q (q (w 0x10745db84529867 0xdc0218a049abb 0x1cb428d8810940b 0x20463518d468a37) (w 0x357e35d85ed14c1 0x33362db85751999 0x23c43b188bb0f0d 0xe8c3a5873b11c6)) (q (w 0x22ee43989751412 0x35d223fc30908fd 0x127c5b24d658d46 0x1b64514879d08b6) (w 0x2d961f185169453 0x52e282814b0a79 0x143a6b3c4c313f9 0x35a627985450afa))) (q (q (w 0x2c7e0008b1f1259 0x1b626b6c2971bb5 0xb8c61d4d6f8e8a 0x140c2f4880e85c7) (w 0xdee1bd8914901f 0xfaa3c7cb690f1d 0x37cc48a4b698cfe 0x35de34e8cc69877)) (q (w 0x35ee25b85bb0c01 0x28fa6bec14719e5 0x17cc7394d7f822a 0x246e2f9891a9b03) (w 0x2b861ef8ae107b5 0x34c635b8d310f3d 0x2452096c12d1935 0x19fc54a41138226))))))) (q (q (q (q (q (q (w 0x179c6234c9b8976 0xc1c48a4c4788be 0x33f667e8460860f 0x252261dc3671875) (w 0x2fb24a4cb330f66 0x23945574bed8292 0x2452557c73110fa 0x251c48a42338466)) (q (w 0xc6618c8914928f 0x245218ec31d1229 0xde448a436d86da 0x46e08d891486f3) (w 0x245218fc31f1229 0xc2c09243218642 0x4a61858128824b 0x2452083c1071229))) (q (q (w 0x45c48a410f821e 0x48e0918914822f 0xe4211bc2371229 0xc4c48a43918616) (w 0xc5618a89148627 0x2452182c3051229 0xdd448a437386e6 0x8e611c891486eb)) (q (w 0x245211fc23f1229 0xc5c48a42438486 0xe261c48914862f 0x24521c3c3871229) (w 0x2d6c48a49919322 0x2e8e5d1891496b7 0x24525ddcbbb1229 0x2c9c48a4945928a)))) (q (q (q (w 0x1ba63748914964f 0x2452534ca691229 0x2dc448a4bb5976a 0x2c2e585891496e3) (w 0x245258ecb1d1229 0x185c48a483b9076 0x28361858a0c8c2f 0x24525becb7d1229)) (q (w 0x2fec48a47a58f4a 0x25fe4bf891497f7 0x24524d1c9a31229 0x1b8c48a4be597ca) (w 0x2e465c889148dc7 0x2452628cc511229 0x339c48a4d2b9a56 0x2b9e573891499cf))) (q (q (w 0x24524f7c9ef1229 0x358c48a4d2d9a5a 0x1f463e889149ac7 0x245260ecc1d1229) (w 0x356448a49f393e6 0x27364e689149ab3 0x2452447c88f1229 0x1f0c48a47eb8fd6)) (q (w 0xc9e19389148f87 0x20a24f3c9e71229 0x387448a48298616 0x212e42589149b0b) (w 0x2452428c8511229 0xd4c48a4d8f9d9a 0x3646759891486a7 0x2452646cc8d1229))))) (q (q (q (q (w 0x11bc48a4d959cbe 0xabe157891488df 0x24522aec55d1229 0xa4448a42cd859a) (w 0x2a3654689148523 0x2452457c8af1229 0xdbc48a43c5878a 0x281e503891486df)) (q (w 0x24521c2c3851229 0x2b4c48a487190e2 0x122e185848a95a7 0x2452435c86b1229) (w 0x1da448a48a39146 0x15e62bc89148ed3 0x245250cca191229 0x2bac48a4b2f965e))) (q (q (w 0x2fc65f8891495d7 0x2452388c7111229 0x279448a4b499692 0xfe61fc891493cb) (w 0x2452283c5071229 0x1e4448a4a5394a6 0x7260e489148f23 0x2452652cca51229)) (q (w 0x2acc48a410b8216 0x47608e89149567 0x2452122c30b0489 0x31cc48a430b8882) (w 0x16462c889148883 0x245260acc151229 0x1bd448a4c739b1a 0x348e69189148deb)))) (q (q (q (w 0x24521bec37d1229 0x26ac48a4d299a52 0x6460c889149357 0x2452235c46b1229) (w 0x8f448a4d4f9a9e 0x278e4f18914847b 0x24520efc1df1229 0x28d448a4a4b9496)) (q (w 0x2e565ca8914946b 0x245260bcc171229 0x2a0448a451b8a36 0x24bc50f891c922b) (w 0x2a065838e0a943f 0x2c1e3d98c8d1c15 0x1742664c6251991 0x11cc31c45598ab2))) (q (q (w 0x1a622e8c6890df6 0x18cc23e8d431cea 0x1cba6c6c71d193e 0x30da397c75d060a) (w 0xc7a6cbc54909e6 0x61a1b9c30506e6 0x2d3c6b74da18aca 0x177430e8cd31af2)) (q (w 0x2c3e27e8b0e99a7 0x243a574cae91985 0x16fc095815d040e 0x24c43f3804b11f2) (w 0x217c543843d10ea 0x1c0c3808bcb1162 0x1c06202865f097a 0x1cb41898b370a45)))))) (q (q (q (q (q (w 0xf44162487587ee 0xa06140838f171e 0xb841048bf50f19 0xa0c04f838f08c2) (w 0x1f441a1817702fe 0x2b1a04fc00b12f6 0x1c1c720478d8b3a 0x24c63a28bfc8fa3)) (q (w 0x19c41138ba90f4d 0x1c9429d84150d76 0x10643a385390e52 0x1aee2c08c9a844f) (w 0x1182474cba511d1 0x28f25d4c56308ea 0x6525e5c58518ca 0x1d9a0cac6250e86))) (q (q (w 0x34e25fac3610e62 0x222c34884610916 0x286c6b081710c2a 0x464578448b8f56) (w 0x1c0c38783fc9117 0x1184610854087fb 0x286e66085990b1a 0x28fc2278d9d1a75)) (q (w 0x30642ed84fd07e2 0x16642c684611af2 0xc6a50dca1b1982 0xf3c3d34af199ea) (w 0xfe404e4bfd8f3a 0x85410f8379090a 0xfd4190802b0c2e 0x2761218c5100d6)))) (q (q (q (w 0x1e721fcc21f09c9 0x12163a2875b0bce 0x11ec3938e05063d 0x27745d88029199e) (w 0x14e23adccf50f6e 0x449644498892 0x30863618be89833 0xc72632c2210f85)) (q (w 0x151c0b947218e42 0x1cc41b38b789937 0x33060f18d8a96f3 0x116c22f85b11201) (w 0x2ccc23a88ca8b63 0x51c6204ccf8bba 0x2b8269dc34b0a86 0x8e431c4d6f8f6e))) (q (q (w 0x87c1eb4d8b8cee 0xb841ec42df85be 0x18145bf4da38f62 0xa42302c7b715c2) (w 0x20545c44ae18472 0x130c16989d89b4b 0xc6a6d4c6610d3a 0x2d121c4c3890226)) (q (w 0x1a626d5cc150e42 0x44c0b24dad8eea 0x2cbe1088b2e9b63 0x90431b82a10055) (w 0x24b4169848c8483 0xa86491892911f2 0xc7a246caff0f15 0x123412188a31b5a))))) (q (q (q (q (w 0x329c0058cb90482 0x1ca4396845b082e 0x250c22b8673089e 0x582120c3f11a66) (w 0x90421580450236 0x113c22b866909fa 0x1e2c699894307e2 0x11d42d7424195fe)) (q (w 0x10ae23b8698882f 0x26bc22984770889 0x13fc39483f10cee 0x12361208d331286) (w 0x1a742de8c1b0dbd 0x24140fa82d31147 0x249c495892911f2 0x1e2a60dc9231226))) (q (q (w 0x1eb43094dad891a 0x169c60d892f14c2 0x24ba530c9130ade 0x1f040fd879d1146) (w 0x298420b89471232 0x249c491856f0962 0x24ac47c82d31252 0x114c32e86691226)) (q (w 0x127c264849b093a 0x34ac23a8461098e 0x9046bc848d1b5a 0x1cb427f84fd1286) (w 0x34cc1f8871f0e4a 0x35e45e7846083f7 0x2bcc1f8856d0b32 0xfcc699800b00be)))) (q (q (q (w 0x19a468f424183f6 0x58c0658274882f 0x11d4022804709d6 0x4c57f84531816) (w 0x2c120805f0cee 0x35fc57983f31a66 0x2eea009c3f103f6 0x4c1f881fb0f16)) (q (w 0xfcc699800a8027 0x28e44f5404583f6 0x17c22980470f16 0x7ec3398bbb008a) (w 0x24dc009c01307e2 0xe14394897e808b 0xe165d2891283f7 0x1bb413a448d8026))) (q (q (w 0xec023848d1b16 0x2d240fd800b089a 0x11361f88673008a 0x113422980610709) (w 0x2d240fd800b0026 0x7ee1f88673008a 0x2fe2226c4ff08c1 0x43c18e448d8e3a)) (q (w 0x252c4ba89b68993 0x228e33b838489d7 0x18724bfcd430641 0x228a30ec9670f66) (w 0x4c47448a38026 0x23a41978b4891d3 0x228c528801b11d3 0x228e00988ff07e2)))))))) (q (q (q (q (q (q (q (w 0x1ca451f801911d1 0x4c47f83f11146 0x23a63818c949147 0x2a0cac6690329) (w 0x28e66a88c1d021e 0x228c0098d8f0709 0xe1600988ff02ea 0xe343b386cf110d)) (q (w 0x11602283848d9f 0x252c5088b190a59 0x221e2dd869f0816 0x26da451c98d0341) (w 0x26364ba894b0b7a 0x30424dbc3511875 0x162c5fa42318462 0x294625e8b56947f))) (q (q (w 0x572530c4b50dad 0x1f4202bc0570292 0x12bc22242a7854e 0x111639285390c2a) (w 0x2892073c0e71831 0x306207ac73501ea 0x2ac418f43c18782 0x12be009891e863f)) (q (w 0x23fa30ac8ff1702 0x14e230ac61501e2 0x1dfc38d87250c1e 0x137c23045398ef2) (w 0x1c0a7460f8f72 0x53e1978870800f 0x1dc227862908a9 0x2428281a5029e)))) (q (q (q (w 0x111c5a880070692 0x183c20984c50a82 0x18540a987b90d22 0x83c130853880ef) (w 0x1dc30a87b90826 0x167c130877e829f 0x1ee403b814f0c1e 0x2a5a03bcc9d0c2a)) (q (w 0x1dc2cd87b919ea 0x83e2b68ada829f 0x2b5c53f81830249 0x83c39285011af2) (w 0x53c579856d1972 0x18540a980770b36 0x32ec49140778f72 0x2b2c49b4125923a))) (q (q (w 0x32720a7c7b90b36 0x53c47f818381e2 0x3c449b414f865e 0x88c5178c9c841f) (w 0x17542304261926e 0x83e10782608693 0x24dc133822313d9 0x60c49b4261829e)) (q (w 0x234c08480aa8307 0x13a45f1844d1532 0x60c30f888b1a7a 0x9841b883831336) (w 0x83c49b822304ce 0x2ae03b87b9029e 0x53e055846f1c15 0x1ee4055859b15a5))))) (q (q (q (q (w 0x11120c1ce0b123e 0x1c9438d85db04b2 0x9660e288fe841f 0x2ac67a87b919f9) (w 0x137c05589ef041e 0x176c133420f8f72 0xc1c5784261841e 0x37c3e7853c86e3)) (q (w 0x2ac67a850506e2 0x2ec206fc7b904c2 0x33d406f800b1a42 0x37e3dc82610156) (w 0x1c5d080870ea5 0x53c23084cb01be 0x83c2cf87b909be 0x8446ca8e0a800f))) (q (q (w 0x15e2003c0ab000e 0x1db206fc7b90156 0x197418c87f307fe 0x4c4260836f0472) (w 0x24ac47c8a791dd2 0x142c47f890f123a 0x382c6ca81db04b2 0x11842ed844701be)) (q (w 0x83c2d0859f000e 0x2ac67a87b909be 0x1e03b814f0306 0x1e0038b810305) (w 0x35840b88901036d 0x264203bc59b0f56 0x259c63e848b0e3e 0x358403b8691042e)))) (q (q (q (w 0x382a03bc59b0f56 0x2b1c2938c9d0f6a 0x1e3448240ab885a 0x264c335842281bf) (w 0x82c487839f1252 0x2ac4958c9303b6 0x1c03b892f1232 0x222c00587290e3e)) (q (w 0x14042cd854d11fe 0x234c27f8c2508c2 0x149c64e842d158e 0x146c1ae80de80ef) (w 0x1c48c83510efa 0x234c2cd87250a4a 0x37e2938c9d158e 0x23e411084cd17e5))) (q (q (w 0x1dc16382d505a2 0x13fc005846101be 0x24ac4698c250a02 0x222c00389190156) (w 0x2b1c2cd854d11fe 0x1de2938c9d085a 0x246403b832b13b5 0x153456388ff000e)) (q (w 0x33203bc42d0002 0x87c72340ab840e 0x130c6458a4081bf 0x5244e2891c829f) (w 0x60e0df8c1882e3 0x244c03280590015 0x25d43e88b8c836f 0x15da0dfc69d1422)))))) (q (q (q (q (q (w 0x2ad42c8420f8e9a 0x241a108c66b19de 0x195a130c9031242 0x340a168c65310fe) (w 0x130c73e435d83ea 0x55e20c815686df 0x57c08487f71c15 0x350447c439f82c6)) (q (w 0xe7c11182211232 0x1fe438985370256 0x23bc44188ad118a 0x247c4968e3511da) (w 0x101464d865f00ee 0x24a434e89f902e6 0xe7e491892f11fe 0x7fc69a8b051395))) (q (q (w 0x111611c89128847 0x111e22d845f0b55 0x1e22237c4c11cb1 0x3684696448b97b6) (w 0x2b9c005837b06da 0x46c6be894513e6 0x273467a85ae89bf 0xec6ce8cb70ac6)) (q (w 0x324c0b08e2b0446 0x251423d811b0292 0x9dc489447b93e6 0x14e63938b0a8a37) (w 0x14f608b82430641 0x45c4938e3b1c15 0x15363f5800a8a83 0xdec190456d8446)))) (q (q (q (w 0x2ce455e86d88aef 0x15b449345918e8a 0x2f822a0c9230a82 0x120667a89a30902) (w 0x113e23e8477089d 0x1e7c15e82c30091 0x56c66183d5078e 0xf1e3968c730632)) (q (w 0x1e7a2b6cce71225 0x1cac18d459f982a 0x249c1118c028b43 0x150649185410292) (w 0xc6a2d7c6f509bd 0x44c2bb460f8e5a 0x41c183831c8aef 0x8f61bc823c8c2b))) (q (q (w 0x2a406683cd03ad 0x1b661048e12819b 0x2aca1bec7b706f9 0x87c066471b80ae) (w 0xdc60838370819b 0xdc467a853d1921 0x11ec5864753843e 0x33d4014477f8236)) (q (w 0x17c42f381848f1b 0x1f3e39689148f6b 0x8e41d80230545 0x33d468d82330d26) (w 0x218c5518cc28fa3 0x28641c5890f0412 0x1fdc482854f0e96 0x247c497891d0f7a))))) (q (q (q (q (w 0x1d846ac82390aee 0x15040ef85fd111e 0x243c0f18d768fd7 0x273c2bb89050fa2) (w 0xf1467782391252 0x12f4447891f0a9e 0x24b4497892b123a 0xf162a081df0fd6)) (q (w 0x247c2bf8ae11209 0x28d413047d1911e 0x223c49183c50fa2 0x153c1c542618a82) (w 0x1fdc13b43c58afe 0x9de6ac82390cea 0x243a130c26105e6 0x24743a48905078a))) (q (q (w 0xa45d88a3b0412 0xefc545808706fa 0x219c0798c7486fb 0x1c3c44b86a31782) (w 0x33046638a130dfe 0x170c2bf81e3078a 0xeac39d854f097a 0x31c40c58de881e7)) (q (w 0x1cb4182803b0a86 0xe2438d815d047e 0x24140898577140e 0x17f4691891d01e6) (w 0xdc40058149005a 0x247c1be892b0a7a 0x62e487892f0efe 0x1d1c31286691a19)))) (q (q (q (w 0x5c46d489e91252 0x23e407983ab123a 0x62c10a821f120a 0x2c016890f0b86) (w 0xdf4495853d06e2 0x3ce497877f123e 0x32435280810d09 0x7d40298c791072)) (q (w 0x23e2064c4bd05a6 0x231431180c90ea6 0x225444d87e512ea 0x2f4c30084631142) (w 0x247425e87610b6a 0x3345c840c9920a 0x31c0538854819b 0x1a7435287e50822))) (q (q (w 0x322452e88a10d46 0xb4c0fa80530c16 0x15fc06480cd11f2 0x52401685fd120a) (w 0x153c49584bd0376 0x15044918d29123a 0x2f4c2d4880a814f 0x1c4401a81d70bde)) (q (w 0x44c23586d916fa 0x8246948b4d014e 0x2c0a4837d01e6 0x984489854106e2) (w 0x1dfc48f853d125e 0xc1450040a79246 0x15dc4a383e107b6 0xf8c57a40c7842a))))))) (q (q (q (q (q (w 0x3b411f81f50a32 0x2e44235898911f2 0xf144c0890f0cfa 0x247416384bd0a9e) (w 0x348c1f083db169a 0x1dfc48f87310afa 0x31c482892b0e96 0x243c6b388f88193)) (q (w 0x3240ed8209043e 0x24bc2fe892b0f7a 0x1dfc48f892d0afa 0x19cc4a88bf68193) (w 0x27f448e88eb0962 0xf2c48783c5129e 0x1cc42be81db0412 0x2b2448e40f38e96))) (q (q (w 0x243c69683c50016 0x2d6c5bf83e1056a 0x14f4063890501e6 0x31e3a5877f123e) (w 0x243a079cac90a99 0x15c23588f91216 0x8fc345802280af 0x24141e2890f1312)) (q (w 0x24742a780570226 0x31c1e783cd01e6 0x1d2c3bf891f0afa 0x8e29e89e30016) (w 0x198c1248b4b1141 0xc64494860b045a 0xc2c02984bf03ea 0x1bac2a788f9060a)))) (q (q (q (w 0xb1c17b82ed0dce 0x14f407983d7123a 0x115202bc77f123e 0x2474258867313d2) (w 0x56c48783c513fa 0x1d2c2be81db0412 0xf6a063c113120a 0x44c48280c700ae)) (q (w 0x1dfc48f857d0a7a 0x58202bc02313c6 0x24141e2891d00be 0xf5c7288215121e) (w 0x15c18d830505da 0x278c00580230292 0x29c496874b0192 0x248c3bf853d123e))) (q (q (w 0x24bc13089130a82 0x114398891e8047 0x12fc4a8891d0ece 0x23e44a789fd11d6) (w 0x76c104821f121e 0x11ec26f40578e96 0x73c2f48188814f 0x153400480b503ae)) (q (w 0xf144878a331312 0x3cc48e80a7123e 0x1d2c661836d06f2 0xdec482858500ae) (w 0x24bc1a88cf5125a 0x12fc3e188f8816b 0x35f448781e313fa 0x2472063c1170b0a))))) (q (q (q (w 0x2d408b80c7013a 0x24b4482858500ae 0x8c1a88cf506f6 0x8e49785411246) (w 0x52448e89e90a7d 0xc141a740578016 0x1db461f87a6816b 0x1d1404e8b0b0e4e)) (q (w 0xde41d78117000a 0x36741ea8162813b 0x1c94282800b0f42 0x1d1404e8a3312e2) (w 0xb1204ec379075e 0x1e640b18ba7006a 0x2472063c3d307aa 0x207c64283ff0182))) (q (q (w 0xe3438688c9014a 0x22544a88a110ece 0x16142618a41112e 0x29435b892a814b) (w 0xb0c1ef821f11f2 0xa9434d82b7057a 0xec1408162814b 0x136468889e919da)) (q (w 0x31c052879f0e4a 0x28cc005891f0e62 0x330c1a88745014e 0xebc4828cf5125a) (w 0x16d4494873f06f2 0x17c40c38d2d121e 0x2742f3836d06f6 0x14b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,3992298951315386838975489700960858755685351440),(3,16980385985),(9,14295834777),(10,567635518703615654761033194116099912826885),(17,1144020418492547124),(20,1139543210366345404),(23,9445872504003129614537),(24,15200626083974951534672),(32,963883583378350223),(34,1745097),(39,812120101089506725772176596997),(42,124826276771591933837950998),(43,74356870952091433537929288),(45,62871558931741709610090631),(51,628947897750361596845895303334),(56,5760432131980570209328342092644369),(59,139094194315337),(67,139104395731121),(76,1843241),(77,1139543211641413806),(78,631418941461494530138581442612),(79,188590803465250664335174286446756275302491972514644020),(82,5172583966336131331796223774171188),(85,4868332962466785702914012541493383),(88,981896879624298639),(89,72845197092181738700021895),(90,9224227824150619832372),(92,609136323133382041685091147919),(98,761165517469425716),(99,42706621931218948795682941380011933831),(102,2676394353714569780692610905091249452300165172),(103,309512818362206001125912772628),(107,1013402835562471559),(109,38388006882171852031696969),(110,77077101530108795473338518),(111,62871559080369843699064974),(114,77682892826202086195781779),(115,4685864854623413854237),(116,116010960257179),(119,1842018978516606982),(120,1139534415212847257),(121,7933005263191407624244),(122,8052958439684968077836288243703814),(124,115457101795695841719599151),(128,15717068780756244143063044),(131,84122639949876),(133,86321663098932),(134,66498779238544706425299091),(135,117107988783156),(137,86321931657268),(139,84122639835188),(141,117108257234996),(142,1139534963693428788),(143,66498779238544706290983045),(144,959372834509135924),(145,117107988668468),(146,103371053684290898757353494),(148,7822122130718134927413),(150,6936839127301005099447128328183817),(165,1108007568553533587),(167,2292184664666116030829683582148625),(171,9408879932815282159817),(180,13208377720715449483311),(184,999917325044998216),(185,38387564200847579227545673),(186,1572889),(189,9224385467181551575197),(193,572010484829167689),(198,1148557008704118973),(200,5213094309532466403477882791854132),(201,9445881489758954430617),(202,9408879919620001431703),(205,1008916273667170389),(206,4132561606655657492524),(210,9076811512392852299977),(211,633901471517561934779009015964),(216,7564011834922329391252),(219,80274080735272),(223,124826276857169123924754470),(225,2292184664666116030829683314130976),(226,109957136162841),(228,70126220888283629453606964),(230,544751350430150354575589302420),(232,549710363109187388973622886534),(239,905329639316201524),(253,16174981321),(258,77380144848943670346965168),(263,14020088509750462554172),(264,1040437628338774068),(275,9408879931166014693577),(280,314466089934835916350299611140),(281,95119098552372),(283,92919806599220),(284,11342749748),(286,869289846107054132),(287,11611185204),(288,123709353959577),(289,11074052148),(290,628946386224120657592515239989),(295,9408965512752537133215),(300,109961364054101),(307,139103322218702),(315,1085464278562185268),(317,30829748429675369062522886),(323,63145794036039534116643755205296193581),(328,1139500876215558196),(329,7708187196958725059795520710180941),(336,623991300930314551447305895977),(339,7464813136390581461053062255345711),(341,945824577578190843006153228332),(343,783716505653289012),(344,19608344260406572436133050232445648910),(346,105015240130715),(348,126456656355462),(352,345766766297050945559740203866483701432455),(356,269898132273188613892830797868),(358,77380661434346621575004212),(360,5172623585556725316543522345894022),(363,61146779990769586458193985707245371408),(367,7121298999746925633681),(369,72845455315073572302602373),(371,29319845722928921511714845),(374,132504104681649),(375,15385147571205036466236),(380,1153061709319610556),(384,1032478869355459468289835966483),(385,1148557009174143191),(386,12550823988),(387,12013690932),(390,124826276857169123925016614),(393,103915862663220),(394,98417364869172),(395,103914923008052),(396,103366039732276),(397,103366039601204),(398,97867541938228),(399,6896484784499589166412152449826868),(400,103365100077108),(403,117109330960436),(411,5192923329041194570895914067009712),(413,1135012671898640540),(415,1040449724912705683),(420,1013432526134952140),(421,1108009767241474203),(422,14020088513050473570349),(425,8301796028927766495284),(426,14020088509750529499195),(429,14020088509750529450013),(430,309514329519480530407497375761),(431,633901773896662860164956283073),(437,32945590051500394952376348),(438,106115557187636),(439,106389641527147773028442129),(441,842263300809064500),(442,139100906020916),(443,9335115471767049961629),(444,106115557072948),(445,106115556941876),(450,14295834676),(451,139100905906228),(453,38387896215218208723165213),(454,1711436585126035516),(456,9298010295745312423989),(460,140200551743647),(463,628943061493599686444572024856),(465,210015244632123),(466,132506990731428),(470,9334921798841399500947),(471,140200686117036),(475,633902378470275652120437309614),(478,139650795937950),(480,4685909891720541642780),(483,2843685336057616338104393327685832391045210164),(501,6653432566578523140756518742859846),(502,9445872507851286159569),(505,959382182840967301),(508,9408924951215208538164),(510,37782510954694210417598493),(518,103366958029716727928602697),(519,465525886129820185030955788999480819941448),(522,9408884439714182586569),(523,1040442027995627655),(529,470467693448185180483509993616),(530,1040449725516660871),(531,9408924972110023606472),(533,1135039063399211180),(539,1866199586675493380595453123526664),(541,10603913239),(543,63473212966842433759981574576216162348),(544,761196308224581684),(546,11073388584),(547,1008927826794635420),(548,609137834143087116480813498505),(549,3547457),(550,117112150016204),(551,1067465825119158408),(552,8560212598639050236040),(556,224306412503116),(563,103366625961301252495368217),(564,14020088513050675093573),(567,111225344855152481691770897),(568,1052281677784264068520481103889),(572,3914977999496187675971710406951044),(575,9076816011044274528403),(576,1148557006959288372),(578,1153061708313092311),(581,2576168112700127722386565512773654),(582,1148548762098712766),(585,124826276857160326758129737),(586,8560307180278673342613),(587,7121298999746992775313),(588,129661352860747545828704270),(599,13490135124),(601,106390158035981836896297033),(604,106389051217826615441072201),(612,959364588171845684),(614,123709689569425),(616,633898146455049152787792527496),(617,1153054009516957872),(618,114852565098911132446728221),(620,138003139313814),(626,1148550409083945012),(629,124826276843652826478075926),(630,1080987069898621072),(631,1071984270166769830),(636,103367511445551387431854102),(637,1139543211171651753),(643,8560307180824805031988),(648,12544200349672429617172),(652,2352999702199755993894608833871892),(653,1044931881580167208),(661,1148538315798208669),(663,12617996333166656798742),(666,108313439240333),(668,137998642487348),(669,122060220711062),(670,103364361756724),(672,869278847165186100),(680,35062427820024499074736153),(681,812122821726039217393512292420),(683,279805582297442758076450619465),(684,462803294765761748747912408612120056545300),(685,120960574963845),(686,9113736524087724113972),(687,3449173),(688,126941712488478997090025498),(693,31435871735624144177840135),(694,103364025548840),(699,869284898573328436),(700,1153045212618285108),(707,7708157486397560836224291328073801),(708,99136086568917154631327761),(711,9408884439714182652111),(712,633902377326455908614127730860),(713,139102919499972),(715,34156250045217882449068076),(718,1013427024684064916),(719,633902378211985178799264399412),(720,124807187431476),(721,139103053717710),(724,139103053660317),(726,1135030266232471708),(727,64987621986540568326488116),(728,77380550627775895078961308),(729,37783101318059662709833774),(744,9445818460806594298020),(745,9445746381770133381279),(747,9445881510652964200638),(748,140202431144086),(753,8301967165713808564359),(762,1144037465621446861),(770,1139543209829204127),(774,812122821762932697843544236040),(775,116011094409268),(776,886400735498763035596462563366),(777,1572905),(778,90170222338100),(779,124805576818740),(781,761192459464155268),(782,9408852901870930763936),(792,72544257076032713923264645),(799,8117414155484079988869),(804,13208364209916567166983),(806,1076488417469587590),(808,8302003220352303620249),(810,314474553079750605192651513876),(812,314474553264218049226603929629),(833,9445872497404247769248),(839,544750442702763470776633073815),(851,14093884496543895789647),(852,74357498236005668173193351),(853,68623971425745345577512485867504189444),(857,132504910110884),(858,1148557009375387855),(861,309520072839514951176740634656),(865,9372026984761090752713),(866,77077913376038258994585776),(867,9408771818932743168154),(868,1144046262788145343),(869,609136020496080754006604038278),(871,4237628892841830226480252541472067797706653756),(873,9408965512753745240223),(876,7932969233844632977544),(877,140203907670151),(881,9408979023553701093428),(882,9408947495606993559729),(884,97868145918004),(888,9445818464106941522125),(890,959350842464444468),(894,103367843577020005286076438),(896,25424487505719981664157328554005700649),(898,14093884498193834369086),(900,886439425257561279649062641747),(901,130870610820823696716103700),(906,2109625641027444646751467171266582),(907,132506655056079),(908,9335137995815655211208),(912,135800693096500),(919,9408947487359112798260),(936,106390158108042179712901137),(941,9335137985368415305780),(948,127557644099636),(949,517271737904341625835206092883825506615356),(950,122060220711091),(951,7637744768020833730696),(957,4685981958111478079561),(959,7933059324531226910772),(962,14094852773211552800799),(965,1376309),(966,1139543210366345268),(967,519972560624373214339602137887575338598444),(968,9335070434673411792948),(969,77682892857727284460273842),(970,79171347030045),(973,633902378027508749007809142960),(977,1153061708313116862),(978,7896012694752540540980),(986,9408843898516745183378),(993,720660062750679092),(994,12655038458795557503070),(995,129660319644891343849947155),(996,2109610787560398804565860903165960),(997,218254266122244),(998,222652312633348),(999,116011430158388),(1001,213858904293420),(1002,126035128795223068785541180),(1003,62569032400989367489888392),(1004,314471832406338143370275766292),(1005,3547445),(1006,1376352),(1007,7121298999746523029649),(1008,3350797),(1009,77078245480485829309112383),(1011,103366958002694580072947734),(1012,222657145061452),(1014,287233222348656069942127566868),(1015,3350805),(1017,17281748995341499459303909360840900616),(1018,3547417),(1021,83569326497816),(1022,3416349),(1023,1148541614467727510),(1024,3514653),(1025,3547421),(1026,3383583),(1027,3547423),(1028,3350817),(1031,9224362949183750496415),(1032,2576145823432560149684795973550112),(1033,91819019935876),(1034,117658348609669),(1035,4686035992510108082207),(1036,1148541614467629206),(1037,66497856797758229383905413),(1038,3547433),(1040,1144046262788169905),(1041,217707194990636),(1042,222105241501740),(1043,224854020571180),(1044,954848892909838389),(1045,240188780772721990180415242260),(1047,1153027620096827559),(1049,2109610786955935926285395390889992),(1050,240186967199489087705408913439),(1051,140202699489439),(1053,124807187562548),(1054,3547447),(1055,3252537),(1056,1040455223410417817),(1057,1148557008704340161),(1061,77077322904563871630131252),(1062,3252549),(1064,77077913330979720786182196),(1065,1085491768769151140),(1069,3449161),(1070,3481929),(1071,3514697),(1072,4132561614353581309996),(1074,2576145825245727513675354702397462),(1075,3416405),(1076,1013416029299310728),(1077,959374485387157556),(1078,8892371098750474723463),(1079,1085491218744549509),(1082,68312168044543788113362996),(1083,309521886043754414385807376404),(1085,77077212197062438848536726),(1089,3449175),(1091,8376927354313403025639790586028111),(1094,9408969986661927780404),(1095,959372834844647476),(1096,1144031963700273247),(1097,1085491218744918152),(1102,3514721),(1103,42374213577184149730500987348122329238),(1105,106691098052134158999961620),(1106,5801001902343641559859117187842065),(1107,77380661425339424065429681),(1108,29319845722928921511993375),(1110,3449191),(1111,139102516387892),(1113,106389641527147773028409361),(1114,7464233777429770646554098381996108),(1115,4612240023311276949550),(1116,33854018585810625662386222),(1117,6916616149398410117705336598773838),(1118,2892117),(1121,1148541614467588255),(1122,3481969),(1123,132506654974153),(1124,63140865388220205712173265938026971165),(1125,9408852909568585900185),(1126,116554742833177),(1127,106389641527147772021833753),(1128,7047444454062500708488),(1130,7121222419309793493125),(1131,3136320334185749331972),(1133,38388006850642804537008153),(1134,37782510954693660795731988),(1139,109957136179225),(1140,170160791541033551330951187436832890814486),(1146,711654512695975969),(1147,77077544414117043620905126),(1149,86871619854359),(1150,140204712665279),(1152,1153045214430617760),(1153,954848891298914397),(1156,5645379301272462032926),(1158,141295700901952),(1160,9408965504507206557855),(1162,106114818875444),(1163,123158187999273),(1165,77076658808251026444042385),(1170,1753207),(1176,9408839394920943370390),(1177,9445746381770133438623),(1178,512564606734553706001419346056),(1179,1245237),(1180,14093884498194169839678),(1181,1720444885033271327),(1182,103367511432038939215175702),(1183,9445602263833949544608),(1184,549703714644373313368162967694),(1185,110511187443849),(1186,968391031027605556),(1187,869292595154722868),(1188,9408852905719422787737),(1189,3383639),(1190,9408979025751449460929),(1191,1720444885033295903),(1192,3416445),(1193,3121505),(1194,2535603292888878138225496202870864),(1195,314474552895283167754157989920),(1196,131401304367238),(1197,1071984270166614182),(1198,1139534964834541732),(1199,1153061708313116883),(1200,1153060609606951132),(1201,1153060609002791125),(1202,12617996333166656643094),(1203,140202833862860),(1204,9445872506202152935572),(1205,1153061709319864540),(1206,841834288957420180642357387284),(1207,954848893111279751),(1208,1148539965200285846),(1209,103367511432038389325045782),(1210,3383679),(1211,67102504287595721525436558),(1212,314474553190408551085338230815),(1213,87421443301508),(1214,12617964806319058239519),(1215,76171182140342291471171636),(1217,2576175539736601708340871393149008),(1218,1153060609405583580),(1219,1013397337601654920),(1220,106115691282591),(1221,869282149525799048),(1222,124826276843654475745517590),(1223,1148557007965921468),(1224,990909030103982132),(1226,716156463525970052),(1227,88517129011230),(1228,19275672069133640936976286897315938316),(1229,139101174472878),(1230,117661166673945),(1231,77076142159802075190575246),(1232,126455716831366),(1233,1148557007965921332),(1234,178676679950412),(1235,3137889),(1236,2576168111189302646921681460396064),(1237,66195809922900693166989364),(1238,124522938512046053061689376),(1239,1062973770363863209),(1240,8560302672830822645896),(1241,2393564522011669832017055712854048),(1242,127008023060646),(1243,7859033635461676900381),(1244,1819487788119474205),(1245,19275672138467955724088101795205906440),(1246,2352999702804366491168061698736148),(1247,9445746381771072979101),(1248,76775017757273259461165214),(1249,1153061709319864508),(1251,37782363340203724858834988),(1252,119861063303365),(1254,135802303709236),(1255,106115355779241),(1256,1008928926440464542),(1257,67101249760377172994998414),(1258,77380144799410121357140121),(1259,1139548159443697773),(1260,314470926191642825358326612016),(1261,84122639433780),(1262,1153060609002799292),(1263,3320765255823988736044),(1264,103367843581520306378563606),(1265,103364361871412),(1266,117110606028852),(1267,117107988676660),(1268,968384434159108228),(1269,1572917),(1272,9445881489758954447001),(1273,990910129816936500),(1274,9445881522749001294014),(1275,517271073270058844266171789271034418380916),(1276,17046626391),(1277,9445881522749001416894),(1279,1044947826982305928),(1281,1148540514352070815),(1282,70126220915305778919956615),(1284,3514709),(1285,1013428127148482695),(1286,1135011021691519029),(1287,1013428126947205273),(1288,3383655),(1290,981889732597473426),(1291,7121159368915345899656),(1292,7121204412059384610868),(1293,123709488275657),(1294,1108005919286091926),(1295,1144024267118796885),(1296,126035018231857714398117941),(1297,72846562326919316090921136),(1298,6896306495139223013308140112478214),(1299,633902378470248625024578281678),(1300,348491517981192895277601423239033053151388),(1301,210467337800197687965095346180),(1302,77380661420849018577494191),(1304,574474001627545014367587459225),(1305,118207768879236),(1306,968380033294082100),(1307,837764099362381959),(1308,968391031362994228),(1310,14020097521897922011165),(1311,14020088513048594620445),(1312,106389641527148872808505361),(1313,905329638242435217),(1314,118211795386501),(1315,127558517137613),(1316,139102516822221),(1317,132506654711860),(1318,720662262310830213),(1319,5152286701149998147341654684778638),(1320,871547570758171732195859406921),(1321,1017926228882333748),(1322,129757943185445),(1323,9445872482559699771552),(1324,2576168111189302633407583976308806),(1325,14020088509751603462227),(1326,2109610786955935926285395525107720),(1327,334873576312267597876331681330408229961736),(1328,111225344864161882050256969),(1329,9445881522749001294017),(1330,95668719894569),(1331,77380144857966263838302384),(1332,139100905914420),(1333,2393611563733162676467502080507924),(1334,12655029451596168396860),(1335,2535603292888472296343975930495036),(1336,2535603292888472287334577115463712),(1337,9076816018191838306482),(1338,103367843486943064869191750),(1339,12138371980050819481620),(1340,109960826658825),(1341,1139531116677685405),(1342,9408979023553701093565),(1344,1013420427815624852),(1345,1148550411634614491),(1346,38388006895682650980876319),(1347,3514711),(1348,12617996333166656921670),(1349,141304224686144),(1350,103364630306868),(1351,279805582297442755326731616278),(1352,102762273731957281459183645),(1353,7416311779893550694533),(1354,2535588435190149223542019976560672),(1356,106115355779217),(1357,8707908162163903733966),(1358,9445818464106941382829),(1359,314466089824209518745889587232),(1360,140204578291884),(1362,869299744127836317),(1363,1153027619291390109),(1364,106389641527148872540086289),(1365,279805582297411222430007156758),(1366,4706078626515515369947978233716756),(1367,130568600618777928190623764),(1369,103364026220596),(1371,812122821504678280811744927752),(1372,66498041319241612252029068),(1373,217709342736460),(1375,8892344073854175944857),(1376,14020088509750529646652),(1377,314470926228473254314601037868),(1378,2292179711696774792755625400336416),(1379,123158724812887),(1380,968384431541919879),(1382,1148541613930717359),(1383,1139548159443697837),(1384,1139538264241578148),(1386,9408947493956786569375),(1388,5903674260050381250695),(1390,12618144956902162473030),(1391,117112081981461),(1393,1044959372659425413),(1394,38388006981251043833643039),(1396,515044718680813020649050218548),(1397,8117526774614708133940),(1398,609136020496080757307890385030),(1399,240188780625143531241661005846),(1400,1139516820543406132),(1403,4868332964281059952614886513688712),(1404,140204713058492),(1405,66196547783641049131622548),(1406,1108007568553976006),(1408,314474552489409757186122571805),(1409,218258896773124),(1411,1148541612990922804),(1412,96718234826099057001496593),(1413,97866468073524),(1415,990911779219087566),(1416,37783433260371048564957213),(1417,9445818464106941358256),(1418,8560226109437932355718),(1419,103367843513964111937658905),(1421,1022571721747150195846537592854),(1422,9445602264931716177972),(1423,102762974703728482190598164),(1424,1837530776884428881),(1425,9445881489759759761553),(1426,1035942826683719814),(1427,1153060604707446836),(1428,812122821762932697843678453768),(1429,633900866870040557794079686810),(1430,9113547359708362563741),(1431,1085491218207727668),(1432,87971198992405),(1433,9408852905719489896601),(1434,102763306749625409193877524),(1435,1017935025579524260),(1436,9408924967162288283820),(1437,309519165997544756919897989124),(1438,2576175540341064600133235500367910),(1439,1711471770639106140),(1440,66497856833787026402869393),(1441,77077913376038260135559344),(1442,42540468498610616544782824195403022480),(1443,103064763441275221303656456),(1446,131954818482281),(1447,1040455223679312073),(1449,84630378686068663586553864),(1450,77078097766906256881344662),(1452,9445818447612454903977),(1454,106115557081245),(1455,77380661420849020926410911),(1456,129757540024389),(1457,2231322579062941979623303044972566),(1458,102765963206876661428142100),(1459,279805582297442755326731616281),(1460,446504301669681561009203291700883523969094),(1461,138004548583588),(1462,9408708775685859311775),(1463,287233222348656069942127542292),(1464,801728704870916148),(1465,1720444885033213983),(1466,12618126937555850543126),(1467,9408852908469007163545),(1468,14020088513048594522141),(1469,7852449877),(1473,9445818456958974943392),(1474,905311496569036933),(1475,1139540462862303411),(1476,87971199107205),(1477,2353039319605706712966174352154692),(1478,14093884496544566927422),(1479,9408974489714014150812),(1480,1153027618150424628),(1481,106390084249006641368006681),(1482,9445881489757880590388),(1483,118211795427461),(1484,9445818464105330712752),(1485,9445818464106471563440),(1486,29319698144468333557448726),(1487,9445746397715535290528),(1488,131406069620886),(1489,103363288014900),(1490,1245225),(1491,91819959591047),(1492,122610379268302),(1493,14020088508101261893661),(1494,106115355779088),(1495,124257968619629),(1496,1153060609606951100),(1497,4686035993059998212127),(1498,841845473624351578800421224500),(1499,9076843046387410083975),(1500,2576175540340474259280834415018016),(1501,959382182505422900),(1502,106390158035981287140532256),(1503,1040453574142926980),(1505,140202699579596),(1506,9445881522746920779964),(1507,67102393472023290447011975),(1508,1148557007630377119),(1509,314474552489441279634735104029),(1510,1720444884026662943),(1512,9445881522746786693308),(1513,122609976574111),(1514,1013427028240867481),(1515,1085494518890553545),(1516,1013428127148531847),(1518,9408965508355497582782),(1519,118208171532420),(1522,1139542110049198132),(1523,1148541614467260563),(1524,130857387614409),(1525,990910129817288852),(1526,8523364153085175996551),(1527,5172638438418754747518206948327572),(1528,8855504620655411175476),(1533,117111478444084),(1534,77078245480485829779923105),(1535,102763306875729497698246724),(1536,959354692097482888),(1538,106393183302011025042898976),(1539,8892371093253386739848),(1540,132505782591689),(1541,1135030266232430748),(1542,77380587633869974691758132),(1543,2576175539736011340464121482543136),(1545,8855446084306689687696),(1546,137999716352052),(1547,716156463324733492),(1548,8322211925),(1551,8892375589155761168519),(1552,9372026980363044241609),(1553,8560302679977648242821),(1555,12618009843965539033119),(1556,2576175540340953888138649257287712),(1557,14093884498194169970782),(1558,1148557009375371469),(1559,53198639737299335484866695),(1560,13023973341919015845950),(1561,117658347577367),(1562,8560284658432313163912),(1563,102763306749625409193877529),(1564,109957673066521),(1566,140202431144134),(1568,981886983952621719),(1569,106389641527148872808988745),(1570,309521885637935051963451965500),(1571,9408947489558740263112),(1572,1787969185918369801),(1573,1040453574143418566),(1574,9408965510005369061569),(1575,31132976175408137883918342),(1576,905311496300437556),(1577,13024468731280420044880),(1578,15680241429891131244592),(1579,1148550411634352305),(1580,981888633421389970),(1581,487303957835891515062943708280550551142444),(1582,9445818460806795862192),(1583,124255820685381),(1584,1148557007630491841),(1585,130872307921278477994967060),(1586,1013394038529761332),(1587,103367696007569365969592342),(1588,2393564522011669832017055712542742),(1589,14130768977492932526140),(1590,968380033428299912),(1591,67102393602643073474748558),(1593,116009483796532),(1595,4686035998007800537141),(1597,72845455346594921403482248),(1598,9445881522749001416924),(1599,609136020496080754009288392838),(1600,905311496703254663),(1601,87421443252359),(1602,108203214796074095909396553),(1603,14093884491596093440062),(1604,2292184663456931934276724996833312),(1606,9445881489758484693044),(1607,77380661380308926490812592),(1609,87971199090823),(1611,9408924951216752156825),(1612,9408979023553701331164),(1614,16980295892),(1615,135805256892580),(1616,959350843269857414),(1617,1711436585126027349),(1618,1085495068713132084),(1619,117108257235078),(1620,115457101809206639326847023),(1621,1013431426824708302),(1622,123709890928846),(1623,67102393593621030745907342),(1624,7121204408210355814535),(1625,8892344075503443386521),(1626,14093884498192559169598),(1627,1108003720128938134),(1630,1148557007496159389),(1631,77078282337941882249027756),(1633,106115557081140),(1634,812122821762932697843544301585),(1635,38387453493358240133808159),(1636,127007083233413),(1637,314470925933311842184455307286),(1638,292183169080179185646930468886),(1639,9408852905719288570009),(1640,2535588436701306430498064354770969),(1641,9445881507353758081184),(1642,1148541614467727495),(1643,871547570758171728896317431833),(1644,12544222866020157857817),(1645,9445881516150320775343),(1646,633902377990552182424838856854),(1647,115457101809206639528173615),(1648,7416487421928554045576),(1649,314474553079813667132508061754),(1650,77077544251975361669415054),(1651,103365435621428),(1652,9445881521099398504670),(1653,126455515504777),(1654,126457260597391),(1656,1148557007965921437),(1657,869282149525799060),(1658,139101174472756),(1659,4462608014786180301107984052879496),(1660,138001394286764),(1661,1108003719927685270),(1663,1040449725516685447),(1664,117112082899092),(1665,309514329519480530407497400349),(1666,7416311780993062330500),(1667,1108007568553951367),(1668,999917328669024391),(1669,999917328669073543),(1671,1139543212446990500),(1673,77380661402831324217827543),(1674,841837009926003066741801500692),(1675,8560081976655523029127),(1676,74357129229057803783684231),(1677,7121289985950399848601),(1678,38388006895679902000087060),(1680,138003609215111),(1681,968384431541919796),(1682,720660062952112260),(1683,138554573168781),(1686,968358592548855860),(1687,77379812613877415105822880),(1688,633902378359595188228338614447),(1691,8892371093253386739845),(1692,1153061706366836926),(1693,4990032378499494653592716675604633),(1695,9445746397715199697049),(1696,111225344864159680946511889),(1697,1135039063399170237),(1698,1108007568822427783),(1699,314470019017617729175188652064),(1700,72845344589573134576918664),(1701,1531277205459083284),(1702,9445818463007429746864),(1703,959370085729984564),(1705,609136020754357694537387278470),(1706,12617996333166656823303),(1707,309520072249205631669158674492),(1709,7464404636429892000903370294263888),(1710,74357498236005667703390343),(1711,77380661434359820211380431),(1713,959364588171894836),(1714,38387564236874176417751084),(1716,102763306875732796166021188),(1717,1144046262788145329),(1718,1044942877569163397),(1719,1139543209829449888),(1720,9408911461862038323398),(1721,9408924972109151125670),(1722,4685878361574743728172),(1723,314470925933356879830466166815),(1725,106389641527147773028917327),(1726,968380033428299924),(1728,631424986976000288374280937622),(1729,106389051217824415410806801),(1730,135802303840308),(1731,131957436235919),(1732,2292169806060655839924442538180616),(1734,623996439824674958510455554208),(1735,905329639316062260),(1736,9408852893622244474932),(1737,122060220457095),(1739,12544348967910376710169),(1740,4706078626516400827190808117182549),(1741,9445746381771072995481),(1742,122060220211335),(1743,106389051208817216156344337),(1745,9408924951217691918511),(1746,963858291791962245),(1747,1130524467044843668),(1749,348491517737662837941684741775590415269940),(1751,1022438075987951764),(1752,720662262310830132),(1753,623989487689469876100127727749),(1755,8265145769249180598430),(1758,86321931657350),(1759,9371954918371362455710),(1763,2576145827361938038853907807453232),(1764,111225344864159682557190192),(1766,633901773380077451713015414940),(1774,1783478785128718412),(1776,27203967239142594794635270),(1777,7822338331541218001049),(1779,103367843446410118131081241),(1786,9076870068535266394247),(1788,87971199082632),(1789,314474553079804649487087427628),(1791,8301994206003068993669),(1793,9445881521099197178046),(1797,1843368),(1798,968391028141875336),(1799,9408965508356101619902),(1802,594279228018682811950224908441),(1803,8117414157133615939717),(1805,999917328065093785),(1807,1035941177416278183),(1811,106390158035981836896362576),(1812,106390158108042179981795401),(1813,959372834039341206),(1816,720660063086321799),(1818,14093884498193834369118),(1819,9408911458013143376062),(1825,87971199090711),(1828,6936696433977169444957),(1830,954875284611965065),(1831,74357129229057799958372487),(1832,7121298999746992791705),(1834,7748727257969816292311925057536079),(1835,9076843046387410583591),(1844,59847953106111429574983815),(1845,140203907670214),(1855,869299194304921649),(1856,9408924972110828871878),(1882,66497856775238581576958099),(1892,74357830281905344559308966),(1899,6494042136800291659911),(1908,85772108210197),(1910,623994324093648022934819766405),(1911,623994323909180582197724250245),(1913,86867928424477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c0358c7315d9 0x29e08b800502c2 0x2d141e987990589 0x97460a80bb09ca) (w 0x1a400d806302b2 0x141bc83af1986 0xb4c62a40bb822e 0x2904489889b0cc2)) (q (w 0xaf4495826f0986 0x30543cf869b0d6e 0xf4447c82430b0a 0x2ec0b2821f07aa) (w 0x17b40528117014e 0x24a404e85b50be2 0x33d44968cc30e8a 0xde41d7837b120a))) (q (q (w 0xf5429c8e02813b 0x1af41bc83af02ca 0x29608b8cc3013a 0x13b454a867d090d) (w 0x1394398854f097e 0x23e448f85ad123a 0x1ac00e801702b2 0x17f405280630b5e)) (q (w 0x33d4496858506a2 0x17c448781e31786 0x5e002837b120a 0xf5400d8c151c05) (w 0x45c00b8b8902c2 0x27435e8379075e 0x1c9470140179986 0x28cc0058425018e)))) (q (q (q (w 0x179c0c38d2d002e 0xebc1b6837b0be2 0x330c04e86bd06f2 0x1c9c1ea8b70802f) (w 0x5c5df87a70f46 0x330c3a2809d0d7a 0x321200bc379075e 0x225445b801d9422)) (q (w 0x29c43058a950e1a 0x8c00b854080d7 0x33447c40179246 0x16d40f181f5121e) (w 0x17f44158519013b 0x44c48280ed0e62 0x254452d8bb4814b 0x182a053c73110ce))) (q (q (w 0x12f42fe8a51013a 0x24b204ec9051256 0x2ee2b7857d1346 0xebc513823d177d) (w 0x1b8c5e284471786 0x24b448689a30902 0x1dfc3a28781077e 0x2d8405240c1946a)) (q (w 0x8fc34a83211076 0x247c216854f097a 0x2c519892b0efe 0x15a063c9e3047a) (w 0x3265e180c70f9e 0x247c05d80c10e8a 0x8f42a085fd0efe 0x278c4918023075e))))) (q (q (q (q (w 0x31c23040cd802e 0x334063cd0902e2 0x8f4519800b0bb2 0x247c05d80c1075e) (w 0x15042fe80230efe 0x33600b89e31246 0x278c11e80c70015 0x8f451985d90192)) (q (w 0x247c05d80c10e8a 0x248c2fe80230efe 0x31e00b89e30a82 0x924169800f04c5) (w 0x213c494891307d2 0xf8c3e98417135e 0x254428b835b1756 0x225c152881d10ce))) (q (q (w 0x3b452082831142 0x23e432e80b5045a 0x13c439483c702c2 0x27a422789ff0e4a) (w 0x15c079805f1486 0x1cc44828745123a 0x1ed42da85fd0182 0x247c05d8a3513c6)) (q (w 0x118c2a080170efe 0x52400280231786 0x87c718400f9246 0x2942c4856c8193) (w 0x24ac25e854f085a 0x2d343968a5e814b 0x584673831b0096 0xf8c243867d014e)))) (q (q (q (w 0x23e42768097014a 0x225c44c885b0192 0x10b42a784bd013a 0x1d140028149001e) (w 0x30449587610b5a 0x2f0c06380cd0bfa 0x24142f8890f03c6 0x1dfc48f80bb146a)) (q (w 0x248c0118541002e 0x3c29e800a801f 0x2ed2007c01713c6 0x58404bc89710ce) (w 0x13c44f4854f013a 0x25c429d81711b3a 0x28d44f1800f0016 0x17f4060853d1466))) (q (q (w 0x5c3bf891f0176 0x3e49180230a82 0x29629e89e30015 0x2cac22786e50f35) (w 0x30243928bc308aa 0x247402b817113d2 0x1400487b10e8a 0x180a053c1490bb2)) (q (w 0x14fc2da84f1012e 0x2a8459540978a76 0xc5411f83af1b46 0x5242ec81850f62) (w 0x5c0528009146a 0x8c00784e50412 0xf8c42940c79246 0x28644898053086e)))))) (q (q (q (q (q (w 0xffc210804708c2 0x5242a784bf012e 0x1cb4053409781da 0x31c41d809700ae) (w 0x17f4060874502b6 0x141fc88f903b6 0x28d40a485d9030a 0x247c05d80a50012)) (q (w 0x8242a080170efe 0x248c011800f09ca 0xec307853e8013 0x2940a4800902c2) (w 0x248c0118745002e 0x3e2a282e68013 0x165a00bc00909e6 0x383c49440239756))) (q (q (w 0x1b8436e86610d36 0x16c006800a80af 0x67c48e807d010a 0x2c842ff84bd0fc2) (w 0x5f402b84b10976 0x1f7c05a891302ce 0xd4472882c7175a 0x13cc43b838d0e92)) (q (w 0x8241da85b70b6a 0x21f440185bf121e 0x238c5d58879118a 0x225c1b788f91412) (w 0x242a28d4b10ce 0x2c4bd8bc680af 0xa9466189e30a7a 0xdbc47c80570b66)))) (q (q (q (w 0x282444b88e306b6 0x15143988d4b10ce 0xed42dd85b70b6a 0x242df890f0412) (w 0x44c10a8d2480af 0x16e5468ba50a7a 0x189403ec2570cb5 0x101434d89290e86)) (q (w 0x7d46c48c8907fe 0x199402989050b0a 0x14e261805b05a6 0x244c11c82d91dad) (w 0x14f44f1800b00a6 0xebc16f88f90012 0x2ed40ae40539256 0x243c43381450412))) (q (q (w 0x24141b78017112e 0x16c05d84f300be 0x278c489891f0016 0x247429e81df008a) (w 0x368c47c892b00a6 0xa0c00483af05be 0x2eac1ad8a2a80a7 0x51450b40858e62)) (q (w 0x16c48282e7121e 0x14f44f1800b0012 0x241402b892e80b7 0x3b408989bd0caa) (w 0x151427987310afa 0x192c12d40978012 0x39a43cb84510696 0xd3c0eb84610a12))))) (q (q (q (q (w 0x246c05483ff060a 0xa0c55081451356 0x2e5416f890f1512 0xebc00b8057043e) (w 0x130c497894b11f2 0x25c32a890510e6 0x16c0768113176a 0x15f40ef89130a4e)) (q (w 0x11448f854509e6 0x278c005805f0012 0x87c5b640178a7a 0x24bc47c8bad121e) (w 0x25c32a84c305ce 0x15dc190890501da 0x151400b827f047e 0x11448f857d09e6))) (q (q (w 0x10bc48e40178012 0x157c06f8a751ad2 0x236446f84b11296 0x13cc2a28767188a) (w 0x16e3a585bd0e62 0xb8c2fa897b03ad 0xdec004852715d2 0x1ef466180af06da)) (q (w 0x29667a8209163a 0x1bbc2268769013d 0x2b6405284cf09b6 0x16c48f89db0026) (w 0x2c7405787bd04ee 0x24bc2fe88f9175a 0xd444c480090412 0x24142c28cc306da)))) (q (q (q (w 0x16e67a892d06f6 0x303c3818e4318d1 0xd442de85fd158e 0x27e48281f50b0a) (w 0x2fec6408c510015 0x82448f89db013e 0x33d4496837b0012 0x1cc42a28c0e813f)) (q (w 0x27e40fa809f014b 0x161449783510012 0x33d4496837b120a 0x57a02dc37900b6) (w 0x824692409f92f6 0xc6a053c53d13c6 0x15f400740b58e4e 0x30644938905121e))) (q (q (w 0x28b41ec400f89e6 0x2ee11f83af0506 0xc844e680b5060a 0x5c56380528183) (w 0x249c060890d047e 0x1e0400483bf060a 0x14e18d83211096 0x273449587b10175)) (q (w 0xc140298321016a 0xfc443540538636 0xffc03e82828177 0x2bbc11f8ab30d36) (w 0x1dec25e8929198e 0x16f42d089cd00ee 0x4c48e4077827a 0x24140f1807700fb))))))) (q (q (q (q (q (q (w 0xc1448f8927121e 0xc84029892f15e2 0x24ac49680091832 0x30649d890e80ef) (w 0x227471485851209 0x242de80c111e2 0x3c03e891e8183 0x24bc49380090182)) (q (w 0x1de03b80531256 0x1f64f1853d1a49 0xc6a03bc077042a 0x149c649815f0f4a) (w 0x29c03b82230012 0x24142c2838a80ef 0x2ec2060c74b121e 0x24ba063c92d0f6e))) (q (q (w 0x85402989270182 0x1f40048ac70412 0x1f603b80b5018e 0x1f2a066c2150181) (w 0xdac019882301f6 0x36414782ad067a 0x30a40528a9f18d2 0x13cc5dc8d1d12ae)) (q (w 0x251c47a40a58afa 0x37e17682f7060a 0x440cb80330201 0x1d9c49e8add01b2) (w 0x25444418d4b1ad2 0x1e2447588ed10ce 0x29406f83d70726 0xefc5bd857d019a)))) (q (q (q (w 0x12bc3a5800902a6 0x29c493889113f2 0x149c029807700fa 0x46029892f0012) (w 0x242a280bb123d 0x31c03e8011124e 0xc6a008c077016a 0x88c3dd893f060a)) (q (w 0x4619080770022 0x2a02019c5b10bf5 0x1bd430d40538446 0x247a03bc869064e) (w 0x844494407d943e 0xd4c49580c50cbe 0x1eec03b807d123e 0x441bc80090f66))) (q (q (w 0x330a03bce0b00a6 0xc9c03e40a59a5e 0x2624004852702a2 0x8e4052826d07be) (w 0xde4649816502be 0x14c70580770446 0x88c7058d910022 0x3234104800e80a7)) (q (w 0x24029801106f6 0x252c25f89ac80ef 0x87c2df8c2711f2 0x27c41ef890f03b6) (w 0x6c03d40a58012 0x2a6464981651b56 0xebc05283d105c2 0x249c48e89031986))))) (q (q (q (q (w 0x24b41b6837906f6 0x14c0cd801119ea 0x6e03b850b0012 0x27c435e8cbf1c05) (w 0x1974330800f1252 0xebc661837b0012 0x12444d9407786f2 0x2b146448a71116e)) (q (w 0x7d43d185b50a8a 0x23e416382b70986 0x3c4818b9113e2 0x244c03b8927120a) (w 0x330c1d782a503be 0xde41bd83511256 0x24b439884f30a16 0x24293892519ea))) (q (q (w 0x180c2588b9880ef 0x243c613894b112a 0x336c4f881db0b6a 0xebc17684e50d6e) (w 0x249c2a289031986 0xdb41bc837b0012 0x1dc2858cf5125a 0x6e02980110036)) (q (w 0x34e427381fb123d 0xfe435b8b130df2 0x441bc8cc3075e 0xdb4176801b00a6) (w 0x264448f40778022 0x34e46db85f70ace 0x18ac390859e80f7 0x1adc66d807b0dee)))) (q (q (q (w 0x242938cc3075e 0x6c029801106f2 0xdb417689f100ee 0x2e7435640778022) (w 0x247445f8c89024a 0x4c4138b4d158e 0x2eac33f88a50742 0x201c4a8894b071a)) (q (w 0x29044508897112a 0x16fc09e84c305a6 0x243c47c892b0b0a 0x223c4898927120a) (w 0xf7c0ed821f123e 0xd44004852713e2 0x14c67a892d06f6 0x1dc1bc83af0f02))) (q (q (w 0x4400d8cc3054a 0x2b1c47482e680f7 0x161409e8013014b 0x249c482890f11ea) (w 0x33d4496837b06a2 0x247c0048527124a 0x16d41b68a9900a6 0x330c03d82b70f46)) (q (w 0x441bc801b075e 0xe346bd88c88037 0x90c04f40a78b0a 0x2a6403b83d11b56) (w 0xebc03d836d139e 0x6e00d801106f2 0x15f44488c6b1969 0x1de3a587310a4e)))))) (q (q (q (q (q (w 0x4402dc05b124d 0x247a03dc01b00a6 0x1dc563809f808a 0x249c49783ab0182) (w 0xdec1a88009121e 0x14c0088cf5125a 0x249a00dc07b0036 0x114052407780a6)) (q (w 0x3c2c281e3123e 0x243c48285bf027a 0xd440048527124a 0x14c67a892d06f6) (w 0x265203bc0770022 0x6c1ea8cf30882 0x1ee03b8cb10022 0x130c53888b71529))) (q (q (w 0x23e40fa8c690b76 0xa94495812b182e 0x24143d88cc302be 0x13cc398854500b6) (w 0x6c1ea805306a2 0x24293892500ee 0xdec67a892d1206 0x185a052c91f0022)) (q (w 0x2943948bbb0c4e 0x75c07487928177 0x31e3a180b9039e 0x21744a8889b014d) (w 0x1c042028ab710b2 0x57402580c71252 0x114585891d12f6 0xc4c48282a50a4e)))) (q (q (q (w 0x19ea063c91306a2 0x2fc441b86331222 0x30546b1804510ea 0xdec00480bb018e) (w 0xf2467a892d06da 0x294661807b07aa 0x1dc02d87b11256 0x16e00d801100a6)) (q (w 0x57c03dcc511a09 0x14c004805b158e 0x1dc008801b07aa 0xca008c053124e) (w 0x2c1a00dccb313aa 0x287a019c92f0446 0x24ac3dd8b2f0036 0x242938c9d13b6))) (q (q (w 0x88c008811b0226 0x382a00dc0330f02 0x1e0450f805f1b1e 0x45c083800b0066) (w 0x14e00889db0012 0x244c48e84050541 0x149c06b8c811906 0x2c11180530c76)) (q (w 0x46c64e8117020e 0x6c00485270022 0x151432a401b8066 0x14e1048c808067) (w 0x23e45ca8191002d 0x82404b84b10986 0x44c004800f124e 0x41c005805f0036))))) (q (q (q (q (w 0x444ed8011022e 0x16e64e892c801f 0x46c0048527001e 0x276c008400f8022) (w 0x3064019892680ef 0x3c49780770067 0x6c004801101da 0x24bc0fa8d1c801f)) (q (w 0x82405984e511f2 0x252c61380a5921e 0x2c2a28d4b10e6 0x45c0768927120a) (w 0x24ac00881070226 0x3c0048c190036 0x1f62007c01113b6 0x2ee60c87311206))) (q (q (w 0x31e05d84051239 0x139206bc00f1239 0x2c04e890f0412 0x2dbc206812b0b7e) (w 0x252c44b80c7125e 0x352c481887310ce 0x46c089811701da 0x1cc42798011020e)) (q (w 0x3c03b819b1832 0x249c06b801b0012 0x174489400f8036 0x1b5459f80168037) (w 0x44c482858b012e 0x352c50488e31832 0x5e00880ed0012 0x5c49582e70149)))) (q (q (q (w 0x45c00584f301da 0x44c482858b020e 0x242a28c190022 0x363418b83d6802f) (w 0x65432b86c91ad6 0x58c31284c509de 0x88c4368455174e 0x10740ef8017124e)) (q (w 0x1974004800100be 0x4408381170016 0x2d3200bc00f1252 0x287a02ec65d0392) (w 0x241118b2f09ca 0x3c494801700ba 0x1de00881170236 0x2ec2de84310c01))) (q (q (w 0x309c48740a58a8e 0x24bc62b87b113e2 0x17403b8927014a 0x21cc433894b112e) (w 0x5c48e8547163e 0x3b448289290b16 0x4408d8113022e 0x2460c8731001e)) (q (w 0x25ec272809c802f 0x2c613890f0412 0x151c2c58107022e 0x219c44b88731296) (w 0x1cc4076891d163e 0x4408989051832 0xda40ce405d8012 0x21dc3b3829306b6)))))))) (q (q (q (q (q (q (q (w 0x1d2c2de8cdf1c52 0x13cc02e89f9125e 0x21cc4ba85470b16 0x28244718867112e) (w 0x1cc4076891d163e 0x4408989051832 0x338c45d405d8012 0x395443b80db0b8a)) (q (w 0x151c2c584f306b6 0x238c43989751296 0x1d2c3988b1f1412 0x1743ee40779832) (w 0x1760048017018a 0x314111819502c5 0x2c02e841d00be 0x24a40088107022e))) (q (q (w 0x5e0078009002e 0x1d34107818f0ac1 0x12ec25b88dd081e 0x25c02b894b11c6) (w 0x352c4398a090abe 0x3b400b89270a8a 0x24142c5873109e6 0x3c4928c190226)) (q (w 0x10b400485270022 0x1b6c495401780ba 0x41c08b800b002e 0x5e00789290022) (w 0x76c0fa80b311f1 0x249c2a28d1d0182 0x241460c80ed10da 0x2c00789290226)))) (q (q (q (w 0x1740088107022e 0x15e0048017125e 0x23ac20b886716c9 0x88c640890f16e6) (w 0x24bc02b892b0066 0x162c02e805f002e 0x1cc400589051252 0x3b40048c1909e6)) (q (w 0x440838113022e 0x4408d891f001e 0x3e3a58b788013 0x2fa008c5c31795) (w 0xbac46a80d50942 0x5e031821f04fa 0x1ccc3b38adf0621 0x15e08a859c8067))) (q (q (w 0x316a02ec7b116b1 0xd6c3b3816d0e1a 0x254450881a11756 0x228444b88951006) (w 0x17e2c28a410cbe 0x17c495805d0f15 0x118c4e4851d1752 0x2f2c49785d91786)) (q (w 0x76c004873306ce 0x38ac482816101da 0x24a439f8c6d121e 0x249c48e84bf19fe) (w 0x32447c81630446 0x128c1ff85b50292 0x17e545896280bb 0xb1c137862d1a2d))))) (q (q (q (q (w 0x1a7432f891313b2 0xeac02f892b065a 0x241df85e7125e 0x247425f8c6d121e) (w 0x23e40b18223124e 0x18e2da81490192 0x11843d6847d12d5 0x168c28e80630bf2)) (q (w 0x128c023805d125a 0x5240b1822318da 0x164a02eccff1252 0x12425585f900c6) (w 0x24bc5e5892d18da 0x38ac4828cb70e8a 0x88c493891d097e 0x242da80c911f2))) (q (q (w 0x1260a4816303b6 0x94436b899b13ad 0x197c18689131182 0x17c495832d0d3a) (w 0x241df85f91b7e 0x91c49785b5123a 0x1ddc1ea877c80c7 0x197c1868030812f)) (q (w 0x19f4343892b0d3a 0xc6497891d012e 0x24ac34e865f029d 0x20bc12d84fb125e) (w 0x24a433e87710eea 0x12fc4978bcb125a 0x2762b78009123a 0x2961df8a8b06bd)))) (q (q (q (w 0x24ac64389a71481 0xc42b7809d014a 0x1241238063093a 0x24bc1d58bcb125a) (w 0x17465b84d90e8a 0x24140ed80090b6a 0x243c67f89291c56 0x249c48e84bf18da)) (q (w 0x32447c81630446 0x9cc48940498292 0x18a4317824900bb 0x168c28e80970062) (w 0xeac2e18659125a 0x34846c98d09125e 0x1cfc25f804912e2 0x243c47c8927123a))) (q (q (w 0x31b400489051252 0x88c0648e2b19fe 0xc6009814902c6 0x1be2024c33f0015) (w 0x1abc2138c570936 0x18e33387b11cd6 0x17b42c787231899 0x1de43ac82ec812f)) (q (w 0x197c494409d8df6 0x2ce33c8912814b 0x2ee3a2814716a9 0x203a05fc3090759) (w 0x17bc68540c58ebe 0x3266cb8c18818f 0x344a06bc49d1751 0x347460c40d98e8a)))))) (q (q (q (q (q (w 0x37e3a18d5e81b7 0x309a074c745188d 0x17b411340f38a8a 0x53e3988bfe8203) (w 0x83a0a8c3b31b45 0x2c4460c41598e62 0x6165d98c1882b7 0x30620c3c8171831)) (q (w 0x31dc60c418b91b6 0x6562a58b9c831f 0x32a20cbc7551299 0x1cc468a419b8e72) (w 0x67e5808c18833b 0x250200bc005002d 0xafc23c41c98406 0x7ee39e888683bf))) (q (q (w 0xb42107c54f14a1 0xebc2c842118e86 0x8e65da89da844f 0x64211ec7310b0d) (w 0x83467b419187aa 0x8fe05b82c0841b 0x1da121c2890591 0x1d844fb40778e72)) (q (w 0x1ba467c80b48493 0x1cc44b640b58e4e 0x244a12bc4f31832 0xba4489425b85ca) (w 0x8ce119891284bb 0x244a130c2d91225 0xbcc489426385e2 0x9ce33a891284db)))) (q (q (q (w 0x244a13bc66b1225 0x19bc489427f8cee 0xa2633889128503 0x244a147c2f51225) (w 0xb6c489429385ba 0x9a613489128543 0x244a037c06f1225 0x1d4489407380e6)) (q (w 0x1a6034891280eb 0x244a032c0651225 0x184489405980b2 0x8de11b891280c3) (w 0x244a128c2511225 0x954489425384a6 0x8d611a891284ab 0x244a11dc23b1225))) (q (q (w 0x9ac489406d80da 0x996132891284d7 0x244a138c2711225 0x9d4489426f84de) (w 0xab62f8893084eb 0x114a160c4450c69 0x92c15842c580ea 0xb261a083908563)) (q (w 0x10aa168c2730581 0xa4c14142d38dda 0x2a2c4ee42d984ba 0x1c946768d3a85b7) (w 0x227c0eb81d30e46 0x51c3a285f101ba 0xfd477740dd83fe 0x2cc22a41ff8476))))) (q (q (q (q (w 0x176c1a442dd80ea 0x1eec13986fa85bf 0x29e459442e184da 0x130447c42e391f2) (w 0xb8e171891c85cb 0x16d434d83af1c6d 0x2c5c2338b1b125e 0x4ce4a584050266)) (q (w 0xb8626b868905c1 0x342173c69f14c1 0x24ba01ac0d5006a 0x248c48f890f030a) (w 0x4820c2c7b301a3 0x135413d42e9888a 0x7040b582a90b66 0xba448281dd0916))) (q (q (w 0x355438184010652 0x27846f3852f12ca 0x20f440389511106 0x23b45d2832f02e6) (w 0xeac2e688f311d6 0x243c497874b16e6 0x248c48e892d1256 0x54c4ce8c33030a)) (q (w 0x24943d987b90f76 0x9dc52a8032830b 0x1d2c3b2867d0c4a 0x2f5448240338e66) (w 0x1ee44968033136e 0x2411187b3125e 0xffc13b865685d3 0x1c7c27887290a6e)))) (q (q (q (w 0xca404c824705d2 0x20f43ed89511106 0x23cc47588ed073e 0x4f41d585cd05fe) (w 0x24bc004807d16e6 0x2474496892b121e 0x1ecc3dc892311fe 0x1f60c289250f76)) (q (w 0xc20c2c0691bfd 0x1bc0b140318036 0xbae084800a85d3 0x1b0c24f86a91629) (w 0x1d1c5f486690c4a 0x95427742ed8832 0xfec4a242f1883a 0xbd663f8cb685e7))) (q (q (w 0x9dc312823b15c5 0xc2600d890885ef 0x2422185c33f05d9 0x33b40eb430d80ea) (w 0x261218ac53b0627 0x13f46838d090b46 0x17e42548a66862f 0xc5e3438087062e)) (q (w 0x2c2a018c4fd0061 0x8dc190431b822e 0x111418e4237822e 0xbd627e82f4864f) (w 0xcbe01b803b196d 0x172193c307064d 0x146a19ec51b1342 0x197c59e425d84ba))))))) (q (q (q (q (q (q (w 0x5e451b800a8693 0xd2e0e981d702ee 0x5a1a9c28104e9 0x123c29840178116) (w 0x1854005408b8a66 0x9ae00d806904d6 0x8121afc059185d 0x1d1453e42058936)) (q (w 0x29a423a8d3086d7 0x1d5434682f90eee 0x2cc35782f086db 0xa0c119851a85e3) (w 0x5421b8c2510072 0xa438c437d941a 0x199c343833713ba 0xcbc1374337810e))) (q (q (w 0xc140058c0d04a2 0xc8418c81230e4e 0x9b467a8d4f1b0a 0xa041298ec8865f) (w 0x9cc22286388713 0x177466a8d528717 0x282c00543a18e8a 0x1bc21d6cbe710de)) (q (w 0x2a7465f43c58cce 0xa0a1e3c6af1686 0x1d7435e83cb84b6 0xf3e3d087a307ba) (w 0x5a112c2251729 0x13a42eb8227076a 0x2ccc6678bbf08c2 0x2ff200bc5dd1292)))) (q (q (q (w 0x279c5cf8acd016a 0x2bf41d08cd5094a 0x2d62ee874509fa 0x1182113c22307c1) (w 0xe86667894901d2 0x11821b8c37104e1 0x9b43628b130996 0xf463578a830502)) (q (w 0xf4e34982350c65 0x6c1eac0690015 0xa5c14d851a87b3 0x16602c826e852f) (w 0x146a14dc44504dd 0xdcc149837107aa 0x18541398113055e 0x2b42304373888a))) (q (q (w 0xd601a80d3011e 0x1c4c64240ad899a 0xf7664285b287ab 0x31f21f4c14512b1) (w 0x1c9405d426784ce 0x293205dc89f19da 0x11a409643f9842a 0x12f40fd8553087a)) (q (w 0x7fa096c94b080a 0x8cc12e41fb84fe 0xf8c395831e83ff 0x8ce33e86390c66) (w 0xd6c5d584690b2d 0x144438784f50e12 0x3de07b8c370b16 0x67212ec2171b61))))) (q (q (q (q (w 0x15f443389511582 0x103603a825c863f 0x1ee105807b130d 0x103e02e80470679) (w 0x318406c82f908c1 0x98c24b44118f5a 0x98c039851a882f 0xf7c13089be80e7)) (q (w 0x9fc039441d843a 0x1a2c224851a8843 0x179c2818b39046a 0x9b464784d308c2) (w 0x10963a287b10166 0x1d411184d11125 0x17ac11444278166 0x1be45cd846109c2))) (q (q (w 0x2e3c35b8cdb1626 0x1ec464784e51986 0x8a61bd8cf50012 0xa2416283f50091) (w 0x1264da82550832 0x1182162c23b1991 0x1d461e810113fe 0x2a215c4190512)) (q (w 0x20646118505140a 0x55e5a7841902ae 0xbe42f385a90b55 0x37c0c681971086) (w 0x25c23040df8f5a 0x25e35787b1090a 0x1ecc1e8842b002d 0x55e1448156802f)))) (q (q (q (w 0x25fa0c6c7730641 0x18cc31a849508fa 0xbe63128277088a 0x1ea41b6848508c1) (w 0xc1418e436d8d6a 0x11141c484950506 0x10be14086251496 0x2a218c3050631)) (q (w 0x9d221bc06100da 0x1106140829304a6 0x1054141847f0015 0x11144638cc90712) (w 0xa043a186251496 0x2fc419042f185e2 0x18cc31a849508fa 0x10563128277088a))) (q (q (w 0x1abc1408b13012d 0x10da04bc26d0f62 0x1a6448a8297060e 0x1114319863508fa) (w 0x99a223c2890c4a 0x2aa2133c5dd0f56 0x229c1e744498b7e 0x17941da86d313e2)) (q (w 0x4a21e7c7b30e86 0x4a66fc81651b4a 0x165a227c47d1a85 0x2430944638e9e) (w 0x53c62f8ca288cf 0x12520a7c95110ce 0x42c559446b9076 0x11e61828a728217)))))) (q (q (q (q (q (w 0x99a085c37b0215 0x99e3a283031742 0x2992181c0df0821 0x19a43128d5d0d7a) (w 0x1d141f78be9136a 0x75c3a280ba88f7 0x280c66e40bb828e 0x1adc534447f9236)) (q (w 0xdb63a28af906da 0x1ebc54183c508c1 0x53468c43c58d5e 0x121602185428903) (w 0x10a470f803b0535 0x2d63d980b48077 0x2bda10cc21915ed 0x146a01ec03d006e))) (q (q (w 0xa6e036827f0476 0x592214c585119d 0x2faa243ce0d1942 0x1bc243448b9392) (w 0x3402243c1db11ea 0x3172247c4fd0236 0x2c4069449784e6 0x1bc14782011a92)) (q (w 0x34e10486048163 0x346c04a86970545 0x5dc1ec40958706 0x1b7a100c6d9036a) (w 0xa3e1c987831cfe 0x19c14181790845 0x346c4c4826304c2 0x19e312838307a6)))) (q (q (q (w 0x2042151c21507ad 0x108e6a38ac30b82 0x12c425f80b111f1 0x1ae452384608163) (w 0x126e37d86f30e46 0x1d1464c8c2d1785 0x294022891c8947 0x42467f800a894b)) (q (w 0x45428f44ab89fa 0x12de13b8632895f 0x2a06ec3b901b9 0x1d45c28ac91bf2) (w 0x2b4044800a8977 0x2b60db821b0ede 0x2b406a808f08c1 0x2b60db821b099a))) (q (q (w 0x126a10dc22105d1 0xb5a110c9610d0e 0x882028c43d00a2 0x9b44b082730eae) (w 0x9ea04dca8b0136 0x359449c42218552 0x25444ba834d1856 0x1cec3a58897112a)) (q (w 0x224032820c84f7 0x1f22032c203023e 0x22648e88f914f2 0x47e2ea85db161d) (w 0xbaa027c3e7009d 0x13f428f855b0062 0x51c033420d923e 0x36f2033c2770e8e))))) (q (q (q (q (w 0x28cc13a815d04aa 0x85431f806f04c6 0x96c1e6834a8553 0x85411f8461012a) (w 0xdda11fca7b028e 0x1a4404a825b04c2 0x7240d4835e812b 0x8fc25084ed13a6)) (q (w 0x33c404a8bd308c2 0x51c10a83830d06 0x2566de811114f6 0xd2c1bb869117a5) (w 0x8d468d898904c2 0x51c1008111012a 0x15fc48282150706 0x2464493856f041a))) (q (q (w 0x2bda04ac9370656 0x122420184990142 0x23e4462806f116a 0x7ac47788f1058e) (w 0xeac6bb8bcd1b8e 0x170c495869d097a 0x29404a890f124e 0x15ec2b8892b1252)) (q (w 0x85425d891d0a9e 0x15fc4828cf1125e 0x24644968937041a 0x256493856f0656) (w 0x91c0af812b0651 0x1a6c6fa86531b7a 0x7ac4508cc7107a 0x243c47c83ab0ea2)))) (q (q (q (w 0x9dc31280670552 0x24bc39d80950e8e 0x153c17f838319e2 0x85425d891d097a) (w 0x24b4106857f120a 0x15bc49b832b1232 0x28ca033c9271256 0xcb4033409580d2)) (q (w 0x27245198cfa80cf 0x15fc48f855b0a3a 0x26143928757120a 0xb6c34389610706) (w 0x19c54589190ade 0x249c1958937125a 0x25604a815e80cf 0x12ba050c93702ca))) (q (q (w 0x161448f890509fa 0x15bc49380670afa 0x6141754067926e 0x6c0b141a98062) (w 0x24140888dbd1466 0x2840d4891f0b16 0x19c078892d0446 0x2641958919126e)) (q (w 0xa9c4ef406780ce 0x28444628c850b2e 0x1c343a6874f0d02 0x2a5444a889b0e0e) (w 0x12f44678cd114e2 0x168a050c91d1872 0x26c13986871a9a 0x26e1df8a8b04da))))))))) (q (q (q (q (q (q (q (q (w 0x1182014c3510051 0x128a0d4c5a50b2a 0x21820e4c6b50b46 0x182c5de84650b82) (w 0x228428887631726 0x1fc43fa886712a2 0x29dc02742018e96 0x35b434c404f87ce)) (q (w 0x8fe13f829b0c72 0x146a0fdc06d03f5 0x2f32153c6391c9a 0x24a44ba82a98d3a) (w 0x33ec3038747112a 0x29144978a330b86 0x121c27e892b18c2 0x168c6538d7d121e))) (q (q (w 0x19c48f820d0062 0x24ac48e84bd1232 0x8c415542d7926e 0xbfc18881a30516) (w 0xaac2e0843e8463 0x13d4118836306ae 0x219c4ba85130e1e 0x225c44a87db1006)) (q (w 0x182c1f383e51142 0x3f439a84bd0a32 0xae2118c73b0a9e 0x9bc28d828b84ee) (w 0xaae1eb8d1b046a 0xec4057893515ed 0x51c05582ab1336 0x23e4487806f04c6)))) (q (q (q (w 0x8c40ed81f503c6 0x24ac482893700ce 0x1c2057c91d124e 0x284447c851307aa) (w 0x225410f880310ce 0x1cfc1ef88a1112e 0xa9413081e30c06 0x243c2da892906a2)) (q (w 0x23f406f8303076e 0x24343a28bc9032e 0x12f403380af125e 0x1cd428587611256) (w 0xb5c2a7890501fa 0x246448e8937124e 0x4241ec40af865a 0x37e0a3898b1afa))) (q (q (w 0xbd40748db31465 0x2fba0cbc74509fa 0x65c17b8a330956 0x44497819789fa) (w 0xc406f890f090e 0x247425e8905126e 0x8c64958927125a 0x1e043de828b07bd)) (q (w 0x9bc28d8d0303b6 0x19c1b380cf045a 0x98c49b806f01fa 0x12f42a7835d11f2) (w 0xa2e493892d1256 0x3841a18ad50311 0x2ec0e983d70c9e 0xa2c4978745076a))))) (q (q (q (q (w 0x1b6405581470b6a 0x243c107851b04de 0x225c116806f04c6 0x33c47c81db03c6) (w 0x153c1ae8d03063e 0x19c118891f01fa 0x247425e8919126e 0x24b448283670e66)) (q (w 0x2ae4958927015e 0x2aa008c1e30021 0xfcc00540ab865a 0x13f40188e0d015f) (w 0x24a205dc075123e 0x31b448780490552 0x181c44a897500ea 0x31b448785c300ce))) (q (q (w 0x28ca0c4c93700ea 0x290c06a8165003e 0x130c47c821f04c6 0xba00fc0750962) (w 0x1184017c3ef186a 0x10ac06c827f18c2 0x7c0c4892f121a 0x1d4636890f03c6)) (q (w 0x2464493892b120a 0xcb43b089370156 0x170c70d890e81ab 0x2e2400541898b6a) (w 0x14e0a3820900a6 0x28cc005850512e1 0x10b40b8833d0476 0x103a0b8c27f00ea)))) (q (q (q (w 0x181c4ff88a118c6 0xbfc0b885b51786 0x7c03a806704fe 0x247c07e89371256) (w 0x78c008892f008a 0x1d400f8c6d121e 0xd9c39989371232 0x5c6482832d1256)) (q (w 0x14c4978011121d 0x2464495842b003e 0x24da008c937067e 0x11ec230401f8616) (w 0x4400f8101187a 0x35449681710832 0xcac49389050156 0x7e13f802e8023))) (q (q (w 0x243c50781470625 0x38d41c985b50756 0x1d9c46c89750e0a 0x24a41d0892f0e96) (w 0x24b4399822300ce 0x9ba017c93701e2 0x1c412388f904c6 0x4ac07e80250652)) (q (w 0x1a45c4891f02ca 0x16d42e78bbf030a 0xeac39d893b01f2 0x2104487822305fe) (w 0x25d44728803107a 0x24bc3a5876711b2 0xd9c033892b002e 0x24dc078892d0e66)))))) (q (q (q (q (q (w 0xd9c495802f002f 0x24dc48c80f1125a 0x2414008832b0132 0x1c141d5890e805f) (w 0x236403a897518da 0x246449b800f065a 0x1c63d98cd280a7 0x14c4948099002d)) (q (w 0x88c4968071125e 0x24dc495891901e2 0xbc1958a1b123e 0x24da008c9050022) (w 0x1bda00bc01101a6 0x25a45d0853b01ae 0x1a1c6538a33040a 0x5c18b8b97010e))) (q (q (w 0x2a2c02f8a4908c2 0x13f43c089190022 0x37a00bc937123e 0x25d44a7890f065a) (w 0x5c4968a3d11b2 0x24644828937123e 0x1c3c3c74017924e 0x5b40b5846d0102)) (q (w 0x6840d185111522 0x2254401886712ea 0x12fc30188a1112e 0x170c0f1854f01fa) (w 0x266c01281de805f 0x35bc1f0815d04de 0x9b410f806f14ae 0x373423a809c80a7)))) (q (q (q (w 0xd44139868705b6 0x17e545850b1232 0x9bc4cd802111a1 0x295c6b783e11466) (w 0x9b410f806f00a6 0x23e402f802e8043 0x34c48783ab0042 0x246400880671516)) (q (w 0x24dc49389050e7e 0x1bc1ae88f8805f 0x9cc323851b0866 0x2894389824d0812) (w 0x157c25985111522 0x237c44b88ab045a 0xd9c51e831f019e 0x19c136802f125a))) (q (q (w 0x1cfc48c8011126e 0x153c48280fd0e6a 0x247400b832d124e 0xc40cb40179252) (w 0x24dc00881c91232 0xbe1968017125e 0x97a018c36b15f1 0x14e138851b0036)) (q (w 0x2f0c44e8c05092d 0xc4459c88310b6a 0x9cc029822d046a 0x1ec417f893700ce) (w 0x24b41be836704da 0x27c448781e30062 0x443d8893704da 0x241407e87351232))))) (q (q (q (q (w 0xbc48f832d0a9e 0x249c48e8017125e 0x1be406b8c4a802f 0x8342d186b1083e) (w 0xbe140826d123e 0x2a2c017850b066d 0xbe48c8011126e 0x5f44c48bd303b1)) (q (w 0x1a2c34480bd0506 0xb4129806f07b2 0x9c428d87170c72 0x13dc27a83e31bc2) (w 0x67428884b3045a 0x247c07e854f019e 0x253c487814701be 0x238c4ba855f113a))) (q (q (w 0xd9c51e88d911be 0xa04497802f125a 0x24dc033826d012e 0x249c48c8011120a) (w 0x5e48e8017065a 0x194411383bd0591 0x2e0c078826d07be 0x264017c7bb0446)) (q (w 0x24dc00b83a10022 0x25c01740319232 0x246400b80310132 0x5e1958011126e) (w 0x20a441282a504bd 0x4dc0b581610f9a 0x22940d0812b0276 0x20c03f88051002)))) (q (q (q (w 0x266441688310102 0x23e401482ff0622 0x8428580fd0e6a 0x196449687b70176) (w 0x8b413a80670756 0x44059826d0a36 0x24a439b890503c6 0x31b4487892f0b86)) (q (w 0x109449b801700ea 0xcb448c80170022 0x301a010c32b124e 0x51c50e8c091286) (w 0x2ba014c33f0e8e 0xcdc19f8bed09fa 0xeac32c892d0f6e 0xa448789050e76))) (q (q (w 0x249c20c892f0312 0x4400b80211232 0x28c2014c32b126e 0x35cc61e87291812) (w 0x19b420c80291d02 0x24dc00b80110042 0x2e0c12284608043 0x441118abf0f76)) (q (w 0x27ac00b8021126e 0x840088937075a 0x34dc0054029802e 0x1374014833f10da) (w 0x24dc00880170042 0x5e4c483da8023 0x58c0af810507b1 0x28cc1ec83f88043))))))) (q (q (q (q (q (q (w 0x246410a80210286 0xcac19689370022 0x1a9c4d384b28023 0xbe3d881928053) (w 0xc6263841305b9 0x6ac1a5825b0545 0x19e618820e80bf 0x266c4c4826107bd)) (q (w 0x5a038c6830702 0x5e553820304b6 0x1024097804d0fe5 0x1fe5a38510809b) (w 0x47a040c6930731 0x33ea043c5db1956 0xc5204bc00b0292 0x2760a385df0416))) (q (q (w 0x2ae1388ceb0a35 0x2be00b8aa50839 0x23e453c81ef02a9 0x24b40228c9c8177) (w 0x172452c40bd8022 0x7c405040d58816 0x28648e865f0b0a 0x22647c81f90111)) (q (w 0x12da06bc26304e9 0x2b447c40df8c4a 0x2b649582c705aa 0x3c61018b5d07ad) (w 0x1bea05cc72b0171 0x3e64b186f307da 0xed4130899b07b5 0x4063d689f10412)))) (q (q (q (w 0x210c3a18a630b45 0x2fc00541059252 0x2b4412982550506 0x9dc17b862509de) (w 0x4464e822d017f 0x25ec132815c823f 0x9dc17b80bf09de 0xc4407680bf8412)) (q (w 0x1a6c3c2890f023e 0x25d427589650dfa 0x228444a87db1296 0x24a4577860907fe) (w 0x24dc497877b0b7a 0x12f42fe8ac7193a 0x247400889231256 0x243c5558104823f))) (q (q (w 0x24dc08f87ad0202 0x44491892d193a 0x2464196892b123a 0x24bc080890e820b) (w 0x241208fc5bd0b7e 0x4be65e81011de6 0x42409bc2550015 0xbdc13b80bf09de)) (q (w 0x19f43b98d5a817f 0x1bfc3e286fc8277 0x4ec319822d0622 0x2304714856f00e2) (w 0x1a6c4c6882d112a 0x18941e98989017e 0x47c25e8c9d04ee 0x1dec4948937125a))))) (q (q (q (q (w 0x1c649580111246 0x73c0fa81771209 0x6c037895911f2 0xf4c0ae898907b2) (w 0xbdc31280bf12f6 0x4464e893704ee 0x10209dc0ed03b6 0x1c2020ca4f094e)) (q (w 0xf4c4c480410276 0x9dc17b862512f6 0x27e40ed85fd158e 0x4bc497877b1252) (w 0x248c49b892d193a 0xbfc48e892b0022 0xf2038c919020a 0x38c620800b08be))) (q (q (w 0x98c20b815d068e 0x169c0da806f0c7e 0x241447c81150706 0x1c448781e303d6) (w 0x327448c85fd126e 0x4140ed8011125a 0x4644bd4071865a 0x38e104898b02ca)) (q (w 0x24b464e804500e1 0x26c48c40718022 0x4160088c9d0137 0x24b4038813b865a) (w 0x33610480cc80e3 0x161451e89531885 0x91c13b80d68287 0x20f43a8832911f2)))) (q (q (q (w 0xeac2c088f304f6 0x25ec4878a851276 0x1ccc6ab873902ba 0x4543bd892905ee) (w 0x311448f8143120a 0x16f448e84bd0e96 0x248c56380cd05fe 0x35e49b85fd0022)) (q (w 0x5c0b5c26116b9 0x269c6c14017954e 0x35c03788f91276 0x17f4563891d126e) (w 0x243c00889230b7a 0x1ef40a18905002e 0x2b1c3b087810b7a 0x24742fe80111246))) (q (q (w 0x31bc1c840d79256 0x5c1ed8d8704b6 0xed410487a313e2 0x11842b281d482db) (w 0x123460584831b0e 0xac69386311b5e 0x24dc08c823b07f6 0xdba08cc7610bfa)) (q (w 0x2a447c81f51146 0x3b408481670016 0x25ec0ae81d303ae 0x24dc48285850232) (w 0x444918ac71256 0xd3c14140a98bfa 0x36bc12781af035a 0x18c4230871d0e56)))))) (q (q (q (q (q (w 0x349c048809316d6 0x14ac11d83fb0056 0x2a408a815d12f6 0x243c2da8761126e) (w 0xae00889230b7e 0x5dc35080a71209 0x74c4a88b1b1136 0x50442c885710ba)) (q (w 0x24dc02583d9087a 0x12f42fe8ac70e66 0x24740088923080a 0x24a4252802b0123) (w 0x16fc48785b51256 0x3392015c0111246 0x3c2053c26104a6 0x72c0bc80a70796))) (q (q (w 0x38c49b40a7876a 0x4449185bf121e 0x1d2453840f19232 0x24143d3858503ea) (w 0x74c0eb817712b2 0x6c037814111f2 0x466399893707b2 0x2b1c015874301e2)) (q (w 0x24ac48e84bd0bfa 0x243c1da82090b6a 0x24bc00889230b7e 0x2464038893701ae) (w 0x2dbc0488b308057 0x24dc4918929014a 0x15f4008891d0e66 0x98c47c4091923e)))) (q (q (q (w 0x94482851b06ba 0x5944bd81451b7a 0x1d0c13b811902c6 0x17f4563891f0122) (w 0x8242da891d097a 0x16fc48783b5126e 0x24ac01580111246 0x246403880d7125e)) (q (w 0x2da434f89a4804b 0x25ea015c6e10dbe 0x1b0401e406580ca 0x1c7c280800b0f4e) (w 0xd201ecda70a46 0x1404005844d093a 0xf44e8852309fe 0x19400882a316ba))) (q (q (w 0xd649b811502ba 0xf61e48b41075d 0x19401e88150069 0xb1c061819311f2) (w 0x241408a815d0056 0x12c2b785810b0a 0x154c21e860107c6 0x252c42e88c5112a)) (q (w 0x101409281db110a 0x24dc49484a5151e 0x2b1c6ab80d7125e 0x24ac48e84bd0bfa) (w 0x142c39980111246 0x252c63387668057 0x310c44b889512a2 0x24c3638460806b))))) (q (q (q (q (w 0x25ec70b81b316ba 0x3aa01ec209014e 0x5dc5ae899f0172 0x5741ec8501021a) (w 0x44104852b007a 0xf649b81150e86 0x35c412a80e50015 0x13c413b86250cae)) (q (w 0x2bbc4a583ff0a62 0x12f46c181eb112a 0x9d2048c92b0e86 0x105c5ae825304ee) (w 0x5ac1ed409384c6 0x24c47c809107be 0x241410a811502ba 0x24ac49280350b0a))) (q (q (w 0x24dc00889230e66 0x23404888f88127 0x2d7412d81b90326 0x205404983b3075e) (w 0x85408a856f02ba 0x249401a8585120a 0x4449187331256 0x18ca048c90f126e)) (q (w 0x9dc312821104ca 0x252c298870f0492 0x360c44b889512a2 0x24400d806f11f2) (w 0x45401e8215121e 0xd42b78585120a 0x1ccc49b802b124a 0x248c563891d1256)))) (q (q (q (w 0x35c49785fd0022 0x311438380348057 0x94015891f0afa 0x17f448e8ac7097a) (w 0x24ac03887331232 0x23e2012c0111246 0x225c116836f0842 0x1ccc07e831f019e)) (q (w 0x15f400889230a8a 0x17a015c045123e 0x1d40ae81d31526 0x4440fd40358412) (w 0xed42da803512f6 0x1d842fe80170f7a 0x24ac012802b120a 0x17e48c8071126e))) (q (q (w 0x5641c68d7b1675 0x252c4a887d5112a 0x24f4048c0ff1102 0x1ccc492805f14d6) (w 0x444918545085a 0x94022891f0afa 0x29aa02fc0711256 0x1ccc49280f30122)) (q (w 0x248c2df857d0a8a 0x247c02f890f0022 0x24ac012842d008a 0x12e445c402580e2) (w 0x14bc4f0819b0922 0x25d44c6889d024a 0x28f446c88e31296 0x17f4563891d0b0a)))))))) (q (q (q (q (w 0x248c49785bd13f2 0x18f4180405f8022 0x2134188810307d6 0x116455d828d0fde) (w 0x32d461586a71aea 0x254442e88f10eca 0x22044428a870fb6 0x54c20281251112)) (q (w 0x2b1c48e8733126e 0x4449185bd0bfa 0x206a048c2ff0e96 0xa04220851b16ba) (w 0x23e425f80911252 0x15bc2b9858100ca 0x248c4fc892f123a 0x25ec006850b0022))) (q (q (w 0x17c482811502ba 0x824366826d192e 0x4943554065926e 0x1943b388d91296) (w 0x1ccc0ae897b001a 0x8242fe8ac7123a 0x1d2c00889230b7a 0x17c4828115125e)) (q (w 0x24dc366826d192e 0x6cc1bf853480cb 0x5dc280810d0a46 0x2442b78a6e8123) (w 0xf6403788f9097e 0x2474399811500ca 0x16f410485fd158e 0x24bc3a580111246)))) (q (q (q (w 0x9b464b805f120a 0x247a032c6cd126e 0x24bc03280938306 0x24dc0088923192e) (w 0xeba032c91d04da 0x2c8c63d83df053a 0x12c425f88f9043e 0x4944a588950c06)) (q (w 0x247413680631252 0x1ec42fe8923158e 0xa04357876a80c7 0x49429889290e1e) (w 0x225c44a89511296 0x23e449284bf0c06 0x17c3d8806300de 0x1ccc49b858503c6))) (q (q (w 0x2b1c48e826d0d9a 0x19448785bf0bfa 0x253a02fc0111246 0x2a031ca8711e2) (w 0x20545ae82551d6a 0x24a4140844104ea 0x2b1c1368063024a 0x57448785bf0bfa)) (w 0x18e4918215022a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,3992298951315386838975489700960858755685351440),(3,16980385985),(4,12953264180),(7,14020097521897116704797),(8,1761333),(9,14295834777),(10,567635518703615654761033194116099912826885),(11,1153027618150522920),(13,84121834545192),(14,124825944815775247061606473),(15,9445872489158447005736),(16,720662262310944808),(17,63140865380791960792167736689537007645),(18,72539128133491415193026582),(20,314473646016451014945669767241),(21,4077242212972251175999481399541789),(23,9408924951216752140441),(24,8892299031260832145448),(25,517280377683428228098999205542726774177832),(26,4503192642244144832299329226194984),(29,69520835587228884573519912),(30,42373828147020636949705493454264901672),(32,5152286701150035081378691491815574),(34,1745097),(36,1040449724912705576),(38,17282053251294710593791146310045433863),(39,2109598406346506572403572081852421),(40,275400254543046532986263072742333291913340228204822553),(41,70126183832651601462632488),(42,124826276771591933837950998),(43,123709353599129),(44,6494001601653591040040),(45,14363033724),(46,1044926384022028328),(47,40047050332823958680270315831012073494),(48,110510113611816),(49,1477490344489105513284587406729872068567834350646571892758),(50,40047050332834235582921345342107877398),(51,2576175540341064568603091313172542),(52,84121834528808),(53,11419297443524188041315924698968887328905338667040),(54,110510113595432),(55,84122371432488),(56,4575229414632222793750),(57,8560194579840212541480),(58,110511187370024),(59,38387564128785036380184596),(61,8301940144115842875444),(62,9482639881464035418270),(63,2109598406346506572403574967533576),(64,1148557009106755743),(66,63140865380786217730234581425758191620),(67,1013432526336352469),(68,495219540881017904788333445145),(69,103367511405016791359545366),(72,4462657533596677535933609393938576),(73,954832946501181513),(74,7932820611758059233320),(75,74356870952121120821756036),(76,1843241),(77,1139543211170594856),(78,69521536631058230643253401),(79,1646676),(80,4056791440803173626767171423281177),(82,126451421356105),(84,12806758908034773534135749471604300298135068167378714304618536),(85,8560325174884228694056),(86,594279228977823416390229827624),(87,9445746381768992464936),(88,4888600504397775294395872809918504),(89,132506789158952),(90,631418941572175005576693555252),(93,693306873603852311342400847892),(94,13489897525),(95,5132038959005897745808581429764136),(96,5829873758661465874520),(98,990912328974688415),(99,118211392823431),(100,1531271707766267929),(102,58336611337118162520645720),(103,309512818362206001125912772628),(104,1144031967324651608),(105,1139543209829195929),(106,314473646385412915818534682703),(108,9445881515601102069975),(109,4685909891720541372436),(110,5172608729671200569247516723486873),(111,129757875568680),(113,959372834173558920),(115,4685864854623413854237),(116,1148544363515273416),(119,1842018978516606982),(122,8052958439684968077836288243703814),(123,2329661140579920357033556186126790982607147466774095831065),(124,77380587593334832353681584),(128,9408978994411139702824),(130,1139543201171284008),(131,84122639949876),(133,106113409269812),(134,66498779238544706425299091),(135,117107988783156),(137,86321931657268),(139,84122639835188),(140,190836126833238005856584713415089165658734387762995240),(141,117108257234996),(142,1139534963693428788),(143,76471679222941822864777256),(144,959372834509135924),(145,117107988668468),(146,103371053684290898757353494),(148,529902415786252091103441387573),(150,2531967013231185022415244140421908428951263145270694191129),(151,631425892452816819741354426401),(153,562183858605702728714578569311379840557081),(155,1040423332942479400),(157,139104394674229),(161,2576175538829316984760347916673053),(165,1108007568553533587),(167,126038855361805472653574229),(168,1148550409084174511),(171,9408879932815282085928),(172,1711436583985127484),(173,4501397413886855389213),(180,13208377720715449483311),(182,348491517981168131640448187718890099744808),(185,38387564200847579227545673),(186,1572889),(189,9224385467181551575197),(193,572010484829167689),(194,8301994206003068969000),(195,572004987136712735),(197,4685864854623078293529),(198,9482765994895569223732),(199,572010484829167669),(200,636364051456599902217600827444),(201,9445881489758954430617),(202,3579060206902842753046),(205,14093884498192559169583),(207,38386973832974676332371997),(210,9076811512392852299977),(211,633901471517561934779009015964),(212,121510330744989),(216,7564011834922329391252),(219,80274080735272),(223,124826276857169123924754470),(225,2292184664666116030829683314130976),(226,109957136162841),(230,544751350430150354575589302420),(232,549710363109187388973622886534),(255,8892375573758436868136),(256,25669038773104548733799879189683754800947319218196),(263,106390084321065885277790281),(268,39881383643390443759082513017571754120),(269,1013394038865403944),(272,30829748420665970717220870),(274,9445881507352281227316),(275,9445746381770938777753),(276,631422266376370301448219918388),(281,6896593726245360905476309399543860),(283,846760851511083048),(284,102764340042035104834011188),(285,11074052136),(286,940937193163751225972681711689),(287,623994322876185449661385973800),(288,123709353959577),(289,32946549349754469469339697),(295,9408965512752537133215),(296,96218475716648),(297,127005338427432),(298,127004801294376),(299,12544200349122673844244),(300,109961364054101),(301,106114751766568),(302,1013396238089912372),(304,106114751782952),(305,106114751537192),(307,1148557008301645974),(308,128104984256552),(309,1049422835011190824),(310,132504104607784),(311,792724804889280552),(312,1044931881714614312),(313,16175145000),(314,1044931881714384936),(315,15638257704),(319,15638011944),(323,63145794036039534116643755205296193581),(324,128108608430120),(327,61148402776673451416036473782552625215),(328,1139500876215558196),(329,132503030849576),(331,1067480666646577192),(333,110512730841128),(336,97318524297256),(337,7121298999746992775321),(339,584377824062575469784328339496),(342,9408807868623033196694),(343,783716505653289012),(344,2393596711475411674332647733452814),(346,105015240130715),(348,126456656355462),(352,1044959371517657128),(354,127007082979368),(358,77380661434346621575004212),(360,1085491768163991592),(361,1135037412252459180),(364,132503634845736),(367,123710025162956),(368,1085491219013312552),(369,812149117375361448959315329049),(370,79172421165129),(371,111225344855152483705151561),(374,9372026980363044200594),(375,15385147571205036466236),(376,9408924972109149929512),(377,968391028141760564),(379,127007888285736),(380,76171182113325094168592424),(385,631425893449080645402697932988),(386,12550823988),(387,12013690932),(388,46246947231520409346441246),(390,60754167814914396110782494),(396,103366039732276),(397,97866803617844),(398,97867541938228),(399,1032479775975951629076266450964),(400,103365100077108),(403,81373725884456),(407,5192923329040419722055532677595176),(413,1135012671898640540),(414,8560325168284608544808),(420,2576175540341064595613143198580774),(421,549702807765541161659186462852),(425,8892371071810090893352),(426,14020088509750529499195),(429,14020088509750529450013),(438,1148557009375387700),(440,70124560519167615516966952),(441,1085453832127152168),(442,139100906020916),(444,106115557072948),(445,106115556941876),(450,14295834676),(451,139100905906228),(452,9076883578784056729640),(453,1085497265722130472),(454,1711436585126035516),(456,9298010295745312423989),(460,140200551743647),(463,628943061493599686444572024856),(465,210015244632123),(466,132506990731428),(471,140200686117036),(478,139650795937950),(480,4685909891720541642780),(482,1148550411634614478),(483,633902378396466153429483135184),(487,631419243803530800902375153704),(488,77380661380308377942892584),(489,1139538264241578024),(490,108203214796074094902763593),(492,84122438541352),(494,487305121011822159616871220975587396370478),(500,8818259823696691724431),(508,869281050014056581),(510,37782510954694210417598493),(518,8301940143016330559528),(519,8560325187527941095464),(520,77078356133924275756736700),(522,72544072527512889412976680),(523,7121298999745717608488),(526,9445746381771072839720),(529,1416251143855339051923658162835572540028846112),(531,77380144799400225215291432),(532,871547570758171720647228760089),(535,74357830277391297825636392),(536,103366643712052),(539,110510717607976),(541,10603913239),(546,11073388584),(547,76171182113319046384877608),(548,106389641527145573938094097),(549,3547457),(551,1135039063399112893),(552,8560212598639050236040),(556,224306412503116),(561,309522188459762335419789312044),(563,10268082217),(564,14020088513050675093573),(565,70125519857959035557027892),(567,111225344855152481691770897),(568,1052281677784264068520481103889),(572,9076816018191838306356),(575,42540468473839120193200265634677702801),(576,74357129229057803783757959),(578,74357129229057803179843719),(581,8117549295362765340820),(582,1148548762098712766),(583,968391031631585332),(585,124826276857160326758129737),(586,8560307180278673342613),(612,959364588171845684),(614,123709689569425),(631,1071984270166769830),(636,103367511445551387431854102),(643,8560307180824805031988),(648,12544200349672429617172),(653,1044931881580167208),(661,1148538315798208669),(663,12617996333166656798742),(669,122060220711062),(680,35062427820024499074736153),(681,812122821726039217393512292420),(683,279805582297442758076450619465),(684,462803294765761748747912408612120056545300),(686,9113736524087724113972),(687,3449173),(693,31435871735624144177840135),(700,1153045212618285108),(715,34156250045217882449068076),(721,139103053717710),(724,139103053660317),(726,1135030266232471708),(729,37783101318059662709833774),(744,9445818460806594298020),(745,9445746381770133381279),(753,8301967165713808564359),(774,812122821762932697843544236040),(776,886400735498763035596462563366),(777,1572905),(778,90170222338100),(779,124805576818740),(782,9408852901870930763936),(804,13208364209916567166983),(806,1076488417469587590),(808,8302003220352303620249),(810,314474553079750605192651513876),(839,544750442702763470776633073815),(851,14093884496543895789647),(857,132504910110884),(861,309520072839514951176740634656),(869,609136020496080754006604038278),(871,4237628892841830226480252541472067797706653756),(898,14093884498193834369086),(901,130870610820823696716103700),(906,2109625641027444646751467171266582),(907,132506655056079),(912,135800693096500),(919,9408947487359112798260),(936,106390158108042179712901137),(941,9335137985368415305780),(948,127557644099636),(950,122060220711091),(957,4685981958111478079561),(962,14094852773211552800799),(966,1139543210366345268),(968,9335070434673411792948),(970,79171347030045),(993,720660062750679092),(995,129660319644891343849947155),(1002,126035128795223068785541180),(1003,62569032400989367489888392),(1005,3547445),(1008,3350797),(1009,77078245480485829309112383),(1011,103366958002694580072947734),(1012,222657145061452),(1014,287233222348656069942127566868),(1017,17281748995341499459303909360840900616),(1018,3547417),(1021,83569326497816),(1022,3416349),(1023,1148541614467727510),(1027,3547423),(1028,3350817),(1033,91819019935876),(1040,1144046262788169905),(1045,240188780772721990180415242260),(1049,2109610786955935926285395390889992),(1050,240186967199489087705408913439),(1051,140202699489439),(1053,124807187562548),(1054,3547447),(1055,3252537),(1064,77077913330979720786182196),(1069,3449161),(1070,3481929),(1071,3514697),(1074,2576145825245727513675354702397462),(1075,3416405),(1076,1013416029299310728),(1085,77077212197062438848536726),(1089,3449175),(1094,9408969986661927780404),(1102,3514721),(1103,42374213577184149730500987348122329238),(1106,5801001902343641559859117187842065),(1108,29319845722928921511993375),(1110,3449191),(1111,139102516387892),(1113,106389641527147773028409361),(1116,33854018585810625662386222),(1118,2892117),(1121,1148541614467588255),(1122,3481969),(1125,9408852909568585900185),(1126,116554742833177),(1127,106389641527147772021833753),(1131,3136320334185749331972),(1139,109957136179225),(1147,77077544414117043620905126),(1149,86871619854359),(1152,1153045214430617760),(1153,954848891298914397),(1158,141295700901952),(1163,123158187999273),(1170,1753207),(1177,9445746381770133438623),(1179,1245237),(1182,103367511432038939215175702),(1189,3383639),(1192,3416445),(1194,2535603292888878138225496202870864),(1197,1071984270166614182),(1198,1139534964834541732),(1199,1153061708313116883),(1203,140202833862860),(1207,954848893111279751),(1209,103367511432038389325045782),(1210,3383679),(1211,67102504287595721525436558),(1212,314474553190408551085338230815),(1213,87421443301508),(1214,12617964806319058239519),(1217,2576175539736601708340871393149008),(1219,1013397337601654920),(1220,106115691282591),(1221,869282149525799048),(1222,124826276843654475745517590),(1223,1148557007965921468),(1224,990909030103982132),(1227,88517129011230),(1229,139101174472878),(1230,117661166673945),(1234,178676679950412),(1236,2576168111189302646921681460396064),(1240,8560302672830822645896),(1241,2393564522011669832017055712854048),(1244,1819487788119474205),(1245,19275672138467955724088101795205906440),(1246,2352999702804366491168061698736148),(1248,76775017757273259461165214),(1249,1153061709319864508),(1251,37782363340203724858834988),(1252,119861063303365),(1263,3320765255823988736044),(1266,117110606028852),(1273,990910129816936500),(1274,9445881522749001294014),(1276,17046626391),(1277,9445881522749001416894),(1279,1044947826982305928),(1284,3514709),(1285,1013428127148482695),(1286,1135011021691519029),(1288,3383655),(1290,981889732597473426),(1295,1144024267118796885),(1296,126035018231857714398117941),(1297,72846562326919316090921136),(1298,6896306495139223013308140112478214),(1300,348491517981192895277601423239033053151388),(1305,118207768879236),(1308,968391031362994228),(1311,14020088513048594620445),(1314,118211795386501),(1317,132506654711860),(1321,1017926228882333748),(1326,2109610786955935926285395525107720),(1332,139100905914420),(1333,2393611563733162676467502080507924),(1334,12655029451596168396860),(1336,2535603292888472287334577115463712),(1340,109960826658825),(1346,38388006895682650980876319),(1350,103364630306868),(1351,279805582297442755326731616278),(1352,102762273731957281459183645),(1354,2535588435190149223542019976560672),(1357,8707908162163903733966),(1360,140204578291884),(1365,279805582297411222430007156758),(1366,4706078626515515369947978233716756),(1367,130568600618777928190623764),(1372,66498041319241612252029068),(1373,217709342736460),(1378,2292179711696774792755625400336416),(1379,123158724812887),(1383,1139548159443697837),(1394,38388006981251043833643039),(1397,8117526774614708133940),(1399,240188780625143531241661005846),(1404,140204713058492),(1405,66196547783641049131622548),(1409,218258896773124),(1412,96718234826099057001496593),(1413,97866468073524),(1426,1035942826683719814),(1427,1153060604707446836),(1430,9113547359708362563741),(1431,1085491218207727668),(1434,102763306749625409193877524),(1435,1017935025579524260),(1449,84630378686068663586553864),(1455,77380661420849020926410911),(1457,2231322579062941979623303044972566),(1459,279805582297442755326731616281),(1460,446504301669681561009203291700883523969094),(1463,287233222348656069942127542292),(1465,1720444885033213983),(1466,12618126937555850543126),(1467,9408852908469007163545),(1469,7852449877),(1475,1139540462862303411),(1477,2353039319605706712966174352154692),(1478,14093884496544566927422),(1480,1153027618150424628),(1489,103363288014900),(1490,1245225),(1491,91819959591047),(1493,14020088508101261893661),(1495,124257968619629),(1499,9076843046387410083975),(1500,2576175540340474259280834415018016),(1501,959382182505422900),(1505,140202699579596),(1512,9445881522746786693308),(1513,122609976574111),(1515,1085494518890553545),(1516,1013428127148531847),(1518,9408965508355497582782),(1519,118208171532420),(1522,1139542110049198132),(1523,1148541614467260563),(1528,8855504620655411175476),(1536,959354692097482888),(1543,2576175539736011340464121482543136),(1545,8855446084306689687696),(1546,137999716352052),(1548,8322211925),(1551,8892375589155761168519),(1552,9372026980363044241609),(1564,109957673066521),(1568,981886983952621719),(1569,106389641527148872808988745),(1572,1787969185918369801),(1575,31132976175408137883918342),(1576,905311496300437556),(1577,13024468731280420044880),(1580,981888633421389970),(1583,124255820685381),(1586,1013394038529761332),(1593,116009483796532),(1600,905311496703254663),(1601,87421443252359),(1602,108203214796074095909396553),(1603,14093884491596093440062),(1604,2292184663456931934276724996833312),(1609,87971199090823),(1611,9408924951216752156825),(1614,16980295892),(1615,135805256892580),(1618,1085495068713132084),(1619,117108257235078),(1622,123709890928846),(1623,67102393593621030745907342),(1626,14093884498192559169598),(1630,1148557007496159389),(1633,106115557081140),(1634,812122821762932697843544301585),(1637,314470925933311842184455307286),(1638,292183169080179185646930468886),(1643,871547570758171728896317431833),(1644,12544222866020157857817),(1645,9445881516150320775343),(1648,7416487421928554045576),(1652,9445881521099398504670),(1654,126457260597391),(1658,139101174472756),(1667,1108007568553951367),(1671,1139543212446990500),(1681,968384431541919796),(1692,1153061706366836926),(1695,9445746397715199697049),(1696,111225344864159680946511889),(1698,1108007568822427783),(1699,314470019017617729175188652064),(1701,1531277205459083284),(1703,959370085729984564),(1707,309520072249205631669158674492),(1717,1144046262788145329),(1718,1044942877569163397),(1723,314470925933356879830466166815),(1728,631424986976000288374280937622),(1729,106389051217824415410806801),(1730,135802303840308),(1737,122060220457095),(1740,4706078626516400827190808117182549),(1741,9445746381771072995481),(1742,122060220211335),(1743,106389051208817216156344337),(1758,86321931657350),(1764,111225344864159682557190192),(1774,1783478785128718412),(1776,27203967239142594794635270),(1777,7822338331541218001049),(1789,314474553079804649487087427628),(1802,594279228018682811950224908441),(1811,106390158035981836896362576),(1812,106390158108042179981795401),(1818,14093884498193834369118),(1828,6936696433977169444957),(1831,74357129229057799958372487),(1835,9076843046387410583591),(1908,85772108210197),(1910,623994324093648022934819766405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e415181af0fad 0x303c4bc81eb0726 0x9b4031856f0352 0x243c2fe8923158e) (w 0xbe136802e80c7 0x25d44c6819b1171 0x2bbc44a8581080a 0x360c6ab8a71032a)) (q (w 0x1d2c2df84bf03d6 0x1bc0318092814f 0xbc49780a711f2 0x194487805f120a) (w 0x44491891d158e 0x1b3439985fd126e 0x18e071891e80bf 0x15142be8a6d1279))) (q (q (w 0x16f43a5806300cb 0x24e64b892f13f2 0x24bc482819f013d 0x247a04fc0111246) (w 0x27c10a8c0100ca 0x16fc49789f90e96 0x17c03a8093121e 0x248c49b873304da)) (q (w 0x1c2c53540658022 0x151454880fd10fa 0x1614022891f09e6 0x16fc032802f120a) (w 0x146c1168093121e 0x9b402f80750166 0x24dc0088923004a 0xcb403887331232)))) (q (q (q (w 0x24b4080843a804b 0xf7c130899a80bf 0x15a454d406587b6 0xb0c35f81d7039e) (w 0x1c6312899b0ee6 0x35ac25684a903ad 0x2fc032807107ae 0x9dc1e989890082)) (q (w 0x1061048c9d0c4a 0x1dec494813d121e 0x248c02f892b125e 0x24dc2fe812b125a) (w 0x572032c91d0022 0x34c21d407187b2 0x9448c892d00ca 0x1960088923126e))) (q (q (w 0x16f40a180171209 0x1d842fe892f0f7a 0x24e00889231256 0x297204fcde11715) (w 0x29e025806f0f2a 0x161404f891f0152 0x24dc1048733120a 0x2b1c04983b5097a)) (q (w 0x101449580a50bfa 0x16dc2da891d1252 0x8400889230b76 0x225a04fc9370412) (w 0x12f4300855705de 0xf6403780908153 0x247c482811502ba 0x8242b7857d0b0a))))) (q (q (q (q (w 0x27c0544091926e 0x17f4563891d1252 0x248c49580910e66 0x4644c5409f8022) (w 0x824012812b0b6a 0x1d0c1da892b097a 0x248c56380650126 0x24dc48e85fd0022)) (q (w 0x5fc0e940a99232 0x3454d800b0bd6 0x3d45818255123e 0x189413b8abb0cae) (w 0x360429683ff0802 0x1d24387867d0cfe 0x25444a58767071a 0x180444b889510ce))) (q (q (w 0x27c3a180a91aae 0x24ac25e8093076a 0x1ccc2fe8ac7123a 0x24dc03280910412) (w 0x4e449289190256 0x444918025027e 0x25d41928cb4801b 0x16f43a5876711b2)) (q (w 0x341368c97125e 0x24439980111246 0x94095893700ca 0x44491843b1232) (w 0xfbc41b400d804a 0xed413f80350c72 0xe3409e867d121e 0x24bc504822d11c6)))) (q (q (q (w 0x3b432a8d4b019e 0x15142be821502ba 0x114015891f120a 0x1d409580111246) (w 0x33a015c0bd126e 0x2440ae854501da 0x44491820900c6 0x146c116843b126e)) (q (w 0xac495826d0166 0x248c0068075017a 0x4ac48c89370022 0x2252006c32d004a) (w 0x15d430487e90926 0x16f40cc89b90b06 0x26241a54025897a 0x15d41d484228057))) (q (q (w 0xd8c01281990b06 0x9625e85bd06ae 0x454086897b00e1 0x117c10c4035926e) (w 0xd1c1418c41057e 0x98c20b808d02ba 0x1d42032c21500de 0x4f402a88f9112a)) (q (w 0xd448783ab00ca 0x4540dc81b505ee 0x15bc0128905042a 0x341a88919126e) (w 0x247c2de85fd158e 0x24ac3bd89290306 0x247449780111246 0x1a6c1ff80be804b)))))) (q (q (q (q (q (w 0x247c49b898d0a5e 0x24ac3bd89290306 0x1e1448785bd123a 0x248c2fe8ac712ea) (w 0x10201ac94b0022 0x1e1448780350256 0x22544a58ac712ea 0x17f448c877b1252)) (q (w 0x24ac0128e29126e 0x44491892f123a 0x4547248a84804b 0x241448783bd056a) (w 0x33404983db07c2 0x9449687bd06ce 0x246449b892b097a 0x17f4563800d06a2))) (q (q (w 0x248c48e8183123e 0x242012c92f0022 0x2c4713856f039a 0xd9c482811515f6) (w 0x32d4478889d123e 0x2b1c06683d70726 0x246413689370bfa 0x24b42de800d06a2)) (q (w 0x24740c18025020a 0xd60088923125e 0x91c494806f06a5 0x360c194812511f2) (w 0x227401a890f027a 0x23b4478883d1106 0xf5c1c98cb511e6 0x9b4082892d019a)))) (q (q (q (w 0x246449b82ff004a 0x2b1c48e800d06a2 0x24bc2de89f90bfa 0x9619680111246) (w 0xe4c19482210381 0x1d0c41e880713ea 0x181c20389291142 0x47c4878aef151e)) (q (w 0x24b4080805f025e 0x24dc495832d097a 0x15bc2fe8ac7123a 0xd8c1ab8923131e) (w 0xbfc4928cbd120a 0xd443c0890d17a2 0x24b40088c9d001a 0x24b409d80251232))) (q (q (w 0x15bc3478090806b 0xd9c482821506a2 0x10649b8919001a 0x21ec3d383e9195d) (w 0x24a40d4803c80ab 0x248c4b98125123e 0x8201ec91d0022 0x22544a5803d0256)) (q (w 0x1542da85f31886 0x5e459689250082 0x98412d8aa10506 0xd441da83d7082e) (w 0x942fe8ac7123a 0xd41b38905042a 0x444918919001a 0x28c0de403d926e))))) (q (q (q (q (w 0x65445089df100e 0x19447c81eb0892 0x4540da81b902ce 0x15f42b98581123e) (w 0x17f4563891d0ade 0x243c2df892b042a 0x189472b83288083 0x16cc02fc3a704ee)) (q (w 0xffc20087430ec6 0x14c429789290e1e 0x25444a5812509f2 0x228444b8895107a) (w 0xbfc09e80411886 0x24741a88919124a 0x1ccc01285fd158e 0xd9c482836506b2))) (q (q (w 0x16fc49b800d006a 0x248c495803d121e 0xba01ec32d0022 0x241401e802f865a) (w 0x24dc012803506ce 0x152012c00d1232 0x2a841418905165a 0x98c130825b06ce)) (q (w 0xd4408083d7125a 0x24641da89370412 0x16fc487832d006b 0x4449185bd125e) (w 0x9201ec00d0b6a 0x444968c9d008a 0x1ef419680168083 0x24143b089190bfa)))) (q (q (q (w 0x116006804106ce 0x26f40bc80ed0361 0x15142be82830986 0x98412d88f909e6) (w 0xa8c20b8063106e 0x941a88075006a 0xf400889231256 0x241439989370412)) (q (w 0xed4006804106ce 0xd61968919008a 0x249409e830f14d5 0x1ccc01a890f007a) (w 0x15f400889230a8a 0x9403a8c01123e 0x341b38905042a 0xcb402089371232))) (q (q (w 0x30040c7891e806b 0x241410a802500ea 0x24dc48c800d06ce 0xcb402080111246) (w 0xd9c482802f125e 0x246400680350082 0x26ca006c32b126e 0x960fb858507fa)) (q (w 0x25ec1848ca702bd 0x249c0c282230376 0x2704019402f9232 0x1f6c4a886191202) (w 0xe7c47988eb0ade 0x24bc2e68b7315ca 0xbfc0a980111246 0x1c49687330446))))))) (q (q (q (q (q (q (w 0x243c49b800d124e 0xf645d3826e8067 0xac201ac109194e 0x1d0c49480a50b2e) (w 0x16cc3ce80a30596 0xe343a4870d0cfe 0x183201ec35b0ece 0x9c432e84390a52)) (q (w 0x20f442d8329048e 0xf8c01e88e511be 0xd443485210096 0xa1412d82270532) (w 0x257c47c8393075e 0x12c424f84cd1a72 0x34fc2b7858d195a 0x16d42e385cb1196))) (q (q (w 0x1ccc11182ff124a 0xcc491890f027a 0xbc48e801100fa 0x1c4968367126e) (w 0x10648c800d124e 0x1ca431b82691535 0xa641d740458a3a 0x88c6cd8227006a)) (q (w 0x11dc2928045006b 0x2ddc480896708e6 0x2464111861f0c32 0x11649b800d124e) (w 0xf63b3874d0079 0x201c452867f08e1 0xf8c01e88e511c2 0xa1412d80350a42)))) (q (q (q (w 0x257c47c8393075e 0x12c424f84cd1a72 0x166424485e10c3a 0x1142b7858d195a) (w 0x247403e80330082 0x24ac3998223124a 0x2464003892d06ce 0xbc487813d124e)) (q (w 0x444918937001a 0x3449389370482 0x35b416984568067 0xf8c13f829b0c72) (w 0xc4428b897b045a 0x1f6c2af8075061a 0x243c47288df123a 0xbfc572800f00ee))) (q (q (w 0x13cc1b38733126e 0x162c07e80111246 0x249c48c8007125a 0x17940b6400f801a) (w 0xd63d98223079e 0x24a42d9874300bd 0x25f45b7808b07fe 0x20f44a588e3071a)) (q (w 0x1d343a788731412 0x151c0ad8257155e 0xd9c39982ff124a 0x4f42c580fd09e6) (w 0x4a201ec0111246 0x243c01e891d00ea 0x247c007892f006a 0x88c00889050066))))) (q (q (q (q (w 0x2464003892d126e 0x3e495800d124e 0x24a2019c057124d 0x9bc13b824710ca) (w 0x1a41fc40358a36 0x2464111802112f6 0x3c0068927126e 0xf612d83ae8043)) (q (w 0x1f4020c193083a 0x208413a4045943e 0x24a414484ef08aa 0x220c19485370c82) (w 0x23ac476883d1442 0x2dcc1d585cd11e6 0xbfc492892f0e96 0x4f42798007125a))) (q (q (w 0x36f45d38ce1121e 0x247c022807502ca 0x3c01980211246 0x249c48c82230022) (w 0x102010c937001a 0x249c00780210f66 0x3e49b8919001a 0xbc1708273054d)) (q (w 0xa6414f8427077a 0x1c6cd83410722 0x3c3dd826d044e 0x24640068927126e) (w 0xf4413980528043 0x28341c882990042 0x89c6cd8341000e 0x24dc00787bb04da)))) (q (q (q (w 0x8648c800d124e 0xcc00b8045123d 0x3c3dd84270042 0x24dc00889231232) (w 0x3e195800d124e 0x2c2434083970b2d 0x460f4846f1a82 0xfd411d89b1047d)) (q (w 0x264007401784fe 0x762006c00d124e 0x96c34c400f8576 0x1c12010c51b0c66) (w 0x28444ba86110646 0x2692017c69d0e7a 0x154c36b8b6908d2 0x197c202869d0e96))) (q (q (w 0x23640b985c90b8a 0x2aa019c8c110ae 0x1062e9893304fa 0x23ea022c02d0015) (w 0x1a6c30840418082 0x1561368a2280a7 0x308417685050349 0xf1c674405f8e8e)) (q (w 0x1962ea808680c7 0xf1426585e100c5 0x185c68740638f5e 0x1c6006844504e6) (w 0x11141938721012d 0x3417984fd0236 0x27cc2d1846700ef 0x256a03ec92d001a)))))) (q (q (q (q (q (w 0x24a434d827704a6 0x16f43bd839d1a8e 0x9ba043c4bd0a96 0x2f9415b863304d6) (w 0x20dc4fd87a70ee6 0x29a41c384450732 0x23dc494408b801a 0x2bbc547824707fe)) (q (w 0x243c09e85bf106a 0x12f4043892f0116 0xc1417e854b03ee 0xa444828a69070e) (w 0x2642043c00d088a 0x24ac04389270b36 0x185c60a895d123a 0x31cc18e83210e42))) (q (q (w 0x4c08d844500e2 0x24644918331001a 0x34004892d00fa 0x1f6006847880e3) (w 0x9fc20d806108a5 0x21e00683f11472 0xa0a045c7b7065d 0x2edc02e408d84c2)) (q (w 0x31c2d1409184aa 0x3408781230016 0x22e006808a8127 0x9bc2da80371c9d) (w 0x19f413082510386 0x36145678b870506 0x33d418c83050e4e 0x291201bc00d088a)))) (q (q (q (w 0x2044e140978246 0x24c487408193f6 0x24bc34e8d77006e 0x13f449480a50822) (w 0x2474045892b097a 0xc84091800b010e 0x342228cf51a9e 0x3e41ba82d8806f)) (q (w 0x1a1c13987a915f2 0xdc48c4087801a 0xe1461c8333066a 0x24b4457890503e2) (w 0xde006807111fe 0xdc48c8007124d 0x24b403888ff0666 0xccc19a809a806f))) (q (q (w 0x22e496807111fe 0xe1448e877b1256 0x3431d80371246 0x26e00381748127) (w 0x23fc049809f924e 0x2a049c92d00e2 0x2fc44f28d850122 0xccc045895d1232)) (q (w 0x111413b80df05ee 0x1c447f8625174a 0x202045c00d125a 0x24644868cf51b0a) (w 0xccc006892f125a 0x2d9c2da85bf121e 0x247422280871256 0x248c4948093125e))))) (q (q (q (q (w 0x24b4457890503e2 0x1c4045803711fe 0x2e9404f800d070a 0xde03888ff125a) (w 0x118400585631a89 0x27cc17987210c2a 0x34222811b00ee 0xe3a038c00d091e)) (q (w 0x341398373194a 0x9bc021816080ef 0xfec14a800b0036 0x18545dd8305071e) (w 0xc84639831d00ae 0x111401b87610236 0x20ec3194057801a 0x37c22786348103))) (q (q (w 0x111401b876104ee 0x1dec4944087801a 0x1dc043891d1256 0xc744918927060a) (w 0x1c402b86170642 0x240098613088a 0x3401b87610236 0x9bc1308cc28117)) (q (w 0x341c6ce8d931b0a 0x1960328091801a 0x2baa045c08b11fd 0xabc12789c90352) (w 0x305463987210a56 0x2aaa049c00d0236 0x14a04fc13d03da 0x2254123879d1422)))) (q (q (q (w 0xa54305826f0b6a 0x7dc2c280a7004a 0x243c0498905071e 0x29425e8405013e) (w 0x2464497892b1252 0x1dc3e08087123a 0x24944938ac7060a 0x305419087210c2e)) (q (w 0x1c402b8923063a 0x240098613088a 0x22c01b87610236 0x1322009c8ff001a) (w 0x340904025860e 0x15e006809680a7 0x1c1436b85b91bf5 0x1d2c34e89a90d4e))) (q (q (w 0x33b44bb82e280e3 0xed42f882ad07fe 0x2940958131121e 0x340124077923a) (w 0x146c4098270804b 0x94139826d0ed2 0x82045c00d088a 0x141c23e8d85176e)) (q (w 0x9dc06f80870582 0x9401b87610c4a 0x2a010c00d088a 0x249c02bc05700ca) (w 0x24641c2891d0aaa 0xcd422280250666 0x19600684fd0026 0xb3c4ba88c500e1)))))))) (q (q (q (q (q (q (q (w 0x322444a889b11f2 0x30425e84291722 0x249c3de81f10b0a 0x1a743c089050ec2) (w 0x15c038c00d1256 0x14c01b84fd00ca 0x24ac0528445004a 0x844948385123a)) (q (w 0xcd419989190116 0xf5a02bc00d0026 0xd2425883930322 0x9bc38182470066) (w 0x98c0db8b91006a 0x1734171890f132e 0x10143bd817310ae 0x248c4ce8135005e))) (q (q (w 0x9401b850b00ae 0x247449580a5088a 0x84494873f070a 0xcd419989190116) (w 0x18da019c00d0026 0x3b4190861717e2 0x34419815507c6 0xecc15e8bdc806b)) (q (w 0x341908c151986 0x2c023848480af 0x98c13780570246 0x2f0c01a804b14f2) (w 0x1d1427e80a5004a 0x22843fa84bd0b0a 0x10a444c885b00ee 0x241405a892703e2)))) (q (q (q (w 0xdc48e844500a6 0x22c495802100ca 0x24bc19a83331232 0x3400983850066) (w 0x185c59b848a806b 0x341fb845d08b6 0x1cbc5298282808f 0x9bc1288cc31076)) (q (w 0x2ec005804b04c6 0x11c076812302aa 0x216c03b803507ee 0x10a445088990fea) (w 0x1943a2892703e2 0x247401b84fd016a 0x24ac0128021070a 0x111402989050116))) (q (q (w 0x24bc19a83331232 0x9600680130066 0x1f9c5ba87030259 0x22644a8894b10b6) (w 0x33342148897112a 0xde41904035880a 0x1fcc42b80ed0266 0x23e453c82e30982)) (q (w 0x1ecc2bc8225121e 0x24742028035124e 0x1ecc1124035801a 0x23e44938047801a) (w 0x4d401a81ef03e2 0x24bc0128923133a 0x24a4482873f0066 0x84029892b014a))))) (q (q (q (q (w 0x247448c84450116 0x4c1998335070a 0x1182009c00d006e 0x75c0e980b70302) (w 0x2c08388fe8043 0xdd4013829306e2 0xe2c41d861714d2 0x9cc22286871a1e)) (q (w 0x3141154025801a 0x118460f82d9174e 0x103c28d805d067a 0xc402480750d66) (w 0x341b98273088a 0x24742a7891e8063 0x1254394853e8067 0xb64182831d006b))) (q (q (w 0x6c0a4851b081e 0x9cc222855d085e 0xefc1b985ad0062 0xde00680130bfa) (w 0x14e00580690679 0xc42ae842f006e 0x4c1b986150b5a 0x17f41df8273088a)) (q (w 0x248c01288ff001a 0xde0658c128063 0x146c0a484550a76 0x348c00f8053081e) (w 0x1854024827f00ea 0xcc00fc00d088a 0xa0a02bc5fd0026 0x2c9c1288a690862)))) (q (q (q (w 0x3400d851b00ba 0x1741298a6880cb 0x2c0298069046e 0x196006861500ca) (w 0x22541378247037d 0x7dc644860b058e 0x1a741ce84bd0afe 0x24bc4958905123a)) (q (w 0x9dc1358929123e 0x15c00f80650cba 0x1114009892d0522 0xefc01887bf1246) (w 0xda00fc00d0bfa 0x103c6c9845513fe 0x348c029851b00ba 0x1854024827f00ea))) (q (q (w 0xcc01bc00d088a 0x29c2019c5fd0026 0x1d2c25e836103ee 0x24bc49589050e62) (w 0xabc481891d123e 0x14c00d805d04a2 0x1d8417c84450c2a 0x3722024c00d0026)) (q (w 0x254446283550486 0x19c47588ef0b72 0x19fc014869d171a 0x1cec3a584bd1306) (w 0x24a4398857d073a 0x247c497892b123a 0xcc17c80490cba 0xdc009801f0ec2)))))) (q (q (q (q (q (w 0x342fe89230062 0x1a043a68462803f 0x2a5435d8a711912 0xabc482836103ee) (w 0x146c02e82c704a2 0x3449480530036 0x243c0f6806a8053 0xc8415280dd06a2)) (q (w 0x24ac25e8113055e 0xce0068929123a 0x1d3c508816907b9 0x29c444a870d0e9a) (w 0xd840fb8a950c16 0x29439f8033120a 0xbe4398857d1252 0x24ac25e8445125a))) (q (q (w 0x4c48f891d0a9e 0x29a41194033801a 0x1741638251158a 0x1854029801b0a36) (w 0x182c44b8867088a 0x185c3c84049801a 0x1e9c08b85ed0bce 0x9bc12882b90016)) (q (w 0x1b5c370869b058e 0x1d543a284450c2a 0x179c3c84057801a 0x2c3d386210bda) (w 0x94415e82b90c8a 0xb1c368826f048e 0x343aa8745088a 0xf0c34d87e280cf)))) (q (q (q (w 0x29a402b80671912 0x1d543a2861506a2 0x225450888a10896 0x1cfc305889b118a) (w 0x7dc024826b1252 0x111414889050afe 0x19e0068013123e 0x18dc141867d00ad)) (q (w 0x3b428883e3023a 0xc6441d8321060a 0x294024826b00ce 0x226c462889710ce) (w 0x24142bf81f70c16 0x247c2a784450522 0x12600684bd0026 0x37c24a818d00c9))) (q (q (w 0xcc024862504ee 0xdc00f892b123a 0xc422285fd0026 0x184c47f800d1246) (w 0x114512401f877e 0x340768117020e 0xce128805c8063 0xde47f80091231)) (q (w 0x2ee200fc00d003e 0x16f41ce83c103ee 0x11660c857d0a8a 0x76418c818118b1) (w 0xb6401f88510042 0x17441b81450732 0x1acc02981ff0a36 0x185413982f100ea))))) (q (q (q (q (w 0x367a010c00d088a 0x58447c8239117a 0x14c00d81451906 0x8448e855d085e) (w 0x23fc22282730c2a 0x151427988a9121e 0x1144978c190afa 0x149c4928013123e)) (q (w 0xefc309800d003e 0xfe16281368043 0x146c14a82970101 0x11fa024c00d088a) (w 0xe6417d820708a2 0x14c20781450092 0x146c02e82b3007e 0x111430a827f00ea))) (q (q (w 0x71c3d0403f801a 0x58460a872102ca 0x9ac5818b6f01da 0xf9c1f285b51bba) (w 0x2945c585570052 0x247417c84bd1252 0x2dec2228615007e 0x151427988a9121e)) (q (w 0x1144978c190afa 0x1f044958925123e 0xefc0098527193a 0x84309800d0bfa) (w 0xdc00f83bf11fe 0x2e8c005401f801a 0x86006837b151a 0xc1428d80490119)))) (q (q (q (w 0xdec085831900c2 0xa6006827f088a 0xde190883b1b31 0x146c01080610929) (w 0xdec13683211076 0x3413984450026 0xfe49581750043 0xfa01bc00d006d)) (q (w 0xfe00f8153174a 0x248a022c0ef1449 0x247c60c892d06da 0x1e3202bc00d0026) (w 0x3840074067801a 0x10dc15c825f17be 0x2f4c312861700c2 0x2ab428d82710536))) (q (q (w 0x247c222826d0d66 0x19c49686730026 0xda418f400f801a 0x7c42bf87f10402) (w 0x2e9400740618e62 0x19c49680c10e96 0x24642bf892b119a 0x7c406d89230666)) (q (w 0x54c01f8ee9120a 0x3e009891f003e 0x4c3ad83350889 0x2d4c3654067801a) (w 0x1ca4312804b0072 0x2ab428d82710aba 0x4c222827304da 0x1d2c0308ba5001a))))))) (q (q (q (q (q (q (w 0x3c033892d0182 0x24ac46680db1246 0xccc48c81f10afe 0x54c009891f1dd2) (w 0x3e00f803f120a 0x9b4055822902a1 0x34339844505e2 0x54c1998919174a)) (q (w 0x24ac007892f003e 0x336c5e1892280c3 0x24a405582b90fda 0x9c42ae8039085e) (w 0x9cc13685d10a36 0x15c39887b1088a 0x3448e8013123e 0x3c4978061174a))) (q (q (w 0xccc48c857f1256 0x54c009891f1dd2 0x3e00f803f120a 0xd4467a838d1259) (w 0xb0431c883b0cfa 0x219c4a88cd907c6 0x15fc47c88b3112e 0x2334014890500e6)) (q (w 0x9fc2228013123e 0x3c00f8175001a 0xfe00f8153174a 0xec044808f1571) (w 0x16d45e985a907fe 0x53468380c70a7e 0x306449188cd0216 0x10540528d85123e)))) (q (q (q (w 0x1cb448e80130d9a 0x11144968cf50632 0x79c6bb4057801a 0x233c629863680c3) (w 0x49c2bf81f1004e 0x1844878057120a 0x29449783070d3a 0xc8441d83191252)) (q (w 0x246467a84150606 0x54c2fe84450666 0x12f4366801f119a 0x24b4007803f123a) (w 0x4c48f8c191246 0x7c0a98ba5001a 0x1c4c00e88d6804f 0x20ac4de889507ca))) (q (q (w 0x248c04885b5041e 0x1cb407687ed009e 0x42c18c8321005a 0x1cc425e88cd06f6) (w 0x247c19989190afa 0x3439f84450026 0x16d433e8954803b 0x2cd407b86370e1e)) (q (w 0x219c4a88a111076 0xf8c1a889230e8a 0x1fb44978897112a 0x1c466b85510142) (w 0x29400e89051dd2 0x2e9417c84451252 0x1cc42be83331232 0x247425e80270ec2))))) (q (q (q (q (w 0x247c00786cd007e 0x4c00f8153119a 0x2a007c00d0bfa 0x44c1098c930f86) (w 0x11ac190401d801a 0x9e1a88036803f 0x7e0068013003d 0x3b401883d51669)) (q (w 0x4c48f402d8e62 0xde00683388063 0xc7201fc00d0631 0x34190404f801a) (w 0x186006810680af 0xc12033c00d022d 0x34117406b801a 0x1ce0068cc280e3))) (q (q (w 0x8e203bc00d14d1 0x345854081801a 0x226006883a810f 0x2232045c00d0c2d) (w 0x34628408d801a 0x2460068d84811f 0x1572049c00d055d 0x341664097801a)) (q (w 0x2860068578813f 0x31ca051c00d1829 0x3452540a7801a 0x2c600681128153) (w 0x2cba059c00d06f5 0x3463240b5801a 0x2e60068720816f 0x2205dc00d0889)))) (q (q (q (w 0x3430a4009801a 0x2fe0068372817b 0x1032060c00d046d 0x3412e40c3801a) (w 0x1ee006807a818b 0xc6a063c00d05a1 0x3417c40cb801a 0x33e0068414819b)) (q (w 0x10ba01dc00d0075 0x3408540d3801a 0x36006844681af 0x2f413f8a0b00a5) (w 0x6c01940db8176 0x2f400f805300ee 0x9449540338176 0x243094025925a))) (q (q (w 0x9400787fb004a 0x36c04b8034804b 0x174021840f0026 0x2ec05e80530036) (w 0x39c4c3890e806b 0x37626e845480ef 0x24745af843b16dd 0x24bc3d780dd012e)) (q (w 0x241448c858b00ee 0x3b449380351246 0xfc0278341068a 0x103c16c804300d6) (w 0x14c00d851b00ba 0x4c00480bf017a 0x2ec398863b001e 0xc401288ff04e6)))))) (q (q (q (q (q (w 0x6c00789168037 0x1fec00d80990012 0x6e495800f0036 0x25ec005806102bd) (w 0x249a012cc81011e 0x4c0694035801e 0x24a45eb87470132 0x82c0128de28087)) (q (w 0x241434480e7121e 0x2ec05f80c7074a 0x18c49786250026 0x10c49180990cce) (w 0xd400d89290062 0x6e47f80091232 0x9dc0328773003d 0x24aa00fc0bb01be))) (q (q (w 0x1f4230401b8036 0xe241d282830d12 0x189405487170e8e 0x6a012c0bb1252) (w 0xaf413840438666 0x13e13680550156 0x1e43b68019010d 0xe426e84e3164a)) (q (w 0x9c428d82df009e 0x9413682e10c76 0x54c05d82731232 0xcd401a80430036) (w 0x7744dd40198036 0x96487804b0b16 0x13745bd88e709e6 0x10428d89051dd2)))) (q (q (q (w 0x13c491891f016a 0x2ec139826d0042 0x1c49687bb02a6 0x3ba401240398026) (w 0x8405a851b120a 0x1cc40a980bb04da 0xcd4491854909e6 0x24b43398923026a)) (q (w 0x4c48f8919000e 0xe404b80d28043 0xcd400980bb04e6 0x10c00c89190042) (w 0x66495801b006a 0x2a00dc05f003d 0x14ec3b681490196 0x16d4386864307fe))) (q (q (w 0x7e34e8c870f0e 0x7a010c0db11fd 0x86a00fca1112ea 0x350447c80b71466) (w 0x247432e801f1182 0x1a7405d8033017a 0x23fc01089290032 0x23fc48c839d0036)) (q (w 0x64366892d000e 0x6e01a873b0f02 0x19f41a880890c65 0x860108034804b) (w 0x3504482801d11f1 0x7c46c88c1147e 0x24741ce869d014a 0x2f448f89191252))))) (q (q (q (q (w 0x2ec39d80130012 0x6401088ff0e96 0x17c066401d8036 0x4c00d8761003a) (w 0xd43c080190d9a 0x7604d892c8037 0x52c29d8443193d 0xcf4036843717be)) (q (w 0xeac2da890f17b2 0x9fc00e87051c6a 0x6400d89290176 0x943b1401f806a) (w 0x7c47589510ece 0x246401489050b16 0x743a587310666 0x2ec009827f123e))) (q (q (w 0x22200fc01b006a 0x25440ac814f06a2 0xd400e801a8043 0x10d43108c5e803b) (w 0x12d42018c8505ce 0x231447688ad10b6 0x96c015402591de 0x35c1eb8005029a)) (q (w 0x98c17240058166 0x1d9c1a883d7051e 0x21e450488c511c6 0x142015c3930e96) (w 0x22c4508885f1182 0x156425a8403190a 0x2cd4288871307ca 0x2414774858b0056)))) (q (q (q (w 0x16d44878997000a 0x38d41c983ab0752 0x1cec00783a30f0e 0x1cc43a5869d0a4e) (w 0x29400e83331232 0x4c48f82590032 0x24a400f891d02a6 0x16cc143402b8036)) (q (w 0x1f1a019c731138e 0xe628a8de102de 0x235c6248cc50029 0x1c401c84f70a1a) (w 0xca4125803304f2 0x1fa44068abb0262 0x1142c580ef0fc2 0x219c4a8823d08b2))) (q (q (w 0xf3401d40158e62 0x53400284810a7e 0x35c10e85df015e 0x2cc01f872d0122) (w 0xeac00a40058176 0xfc17e8005121e 0x1142c589050166 0x231411e864908b2)) (q (w 0x2544010885b115a 0x23c4012883d10ce 0x23cc47588ed11de 0x1cc419989190056) (w 0x1a74052801d0e96 0x247c494891d04b2 0x1cec00c8013003e 0x6c0a980350176))))))))) (q (q (q (q (q (q (w 0x743b080cc800b 0x1b34009800500be 0x26401a87810032 0x1d403d4005806a) (w 0x241200ac8ff121e 0x24061891901ce 0xc448e88ff002a 0x62a00ac0991246)) (q (w 0x1d2c482858b004e 0x16c2a4827f0052 0xccc018891d1232 0x2ec0098923002a) (w 0x5600280350132 0x5ec1a880ad0785 0x28c02b890503fa 0xe7451f8d41014e))) (q (q (w 0x23fc01b80bd0102 0x3440c380bb001e 0x2304422869d0f02 0x11644048abb107e) (w 0xbc46c8873047a 0x3540b985c5014a 0x24a42a3874b09e6 0x1b3421680cd123e)) (q (w 0x6400a8c9d125a 0x1404c89230026 0x91c02c401b806a 0x332c131890501ae) (w 0x4d417180c91232 0x215c439801b0666 0x151c4948405005e 0x24b406680a5123e)))) (q (q (q (w 0x1b340098923193a 0x5421680050032 0x1601a80990176 0x24bc47f815701b5) (w 0x3c4938923123a 0x85c04a80c4802b 0x19c519401b8162 0x17743d58267013e)) (q (w 0x107401e83e0803b 0x2eba00fc0b3043a 0xb41c683e30116 0x284443389510faa) (w 0x862c58845108e 0x5646a080830b2d 0x23140d18bab06aa 0x211c42487fd12a2))) (q (q (w 0x23e40538b0901da 0xd842c5821b0ffe 0x2448c801b120a 0xeec5ee40258e62) (w 0xcec035876d0c9a 0x3040438053011a 0x94519814900ce 0x247c0dd839b03c2)) (q (w 0x2448c8be70bba 0x294496801b120a 0x23fc00e80cd1252 0x3c4938923125e) (w 0x1b3400a842d0176 0x9600980050032 0x285410d85e303a1 0x2740a3820b0ca2))))) (q (q (q (q (w 0x3340748025121e 0x10b45f3801b003a 0x64366801511fe 0x4c49785dd0176) (w 0x3c00289271246 0x1c8c1f78634802b 0x69c06c8a2908c2 0x4c0ab827f0052)) (q (w 0x17743a280bb0d9a 0x1ecc00f401b8f66 0x1fc62787f2803b 0x3ba42c589bb009a) (w 0x294494801d120a 0x7140678a790982 0x4c40f2801b123a 0x24b448788f90e62))) (q (q (w 0x246400388c3008e 0x24bc00a81530666 0x1b340078923124e 0x4c002891f0032) (w 0xacc70a8ba6800f 0x146c024805d0016 0x247413f8075002e 0x3c49380190d9a)) (q (w 0x2ec47f80bd0012 0x1bc150826e8017 0x231411e801111f2 0x112c4338951029e) (w 0x22244408885048e 0x4f41cd897d0e2a 0x2448c8c1909e6 0x24a420280a50a8e)))) (q (q (q (w 0x64366842d019a 0x22c04980010016 0x23fc058805706a2 0x2ec009891f000e) (w 0x25ec034826e8023 0x1e9c44f82bd056e 0x4448785e50772 0x85c04980a30172)) (q (w 0x24bc49380bb0162 0x2c21680cd11fe 0x247c0038001001e 0x4c00c86cd000a) (w 0x92c4a880848023 0x15ac38a888101f6 0x4f41cd897d16de 0x162c202854709e6))) (q (q (w 0x7cc58440159832 0x238c3678002802f 0x28244a58a1110ba 0x10143a0887310f2) (w 0x18dc776897a8007 0x143c045815d07c6 0x23e403780030102 0x2dec60c84f30176)) (q (w 0x33449480a50a8e 0x4c3668001085a 0x8a001c8ff0416 0x22042468951029e) (w 0xf945b187e70d36 0xe4c1ca8323064a 0xc26080171716 0x8400a890f0bca)))))) (q (q (q (w 0x44482858b06c2 0x3340528929080a 0x2464005842d0a8e 0x6436688ff0012) (w 0x306427987410176 0x24bc4938b7b0002 0x4c007891f000e 0x1cc02b4003800a)) (q (w 0x146c19e826112de 0x12c53c827f001a 0x243c0f2858b1376 0x28447c89051dd2) (w 0x24643d98047003a 0x54c19981350a92 0x2dec493892f0006 0x1c2798c190002))) (q (w 0x1b340078013123e 0x26405d80050032 0x6a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h60 h64 h91 h108 h114 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2595841 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R u1 Z9 1),(R u1 Z9 1)⟩,Z805,Z1770,(R Z2456 u64 64)⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,(R u85 Z1066 85),(R u101 Z1939 101),Z2768⟩,⟨⟨Z480,Z3940,Z480,Z480⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R u57 Z2916 57)⟩,⟨Z660,Z1541,Z2343,Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,Z1809,Z2488⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2813⟩,⟨⟨Z504,Z4122,Z504,Z504⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2167 u108 108) u122 122),(R u121 Z2938 121)⟩,⟨Z694,(R u27 Z1565 27),Z2371,Z3260⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u114 Z928 114),Z1845,Z2610⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,(R u85 Z1170 85),Z2030,Z2852⟩,⟨Z539,(R u85 Z1475 85),(R Z2221 u108 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨Z749,(R u28 Z1618 28),Z2390,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z177,Z3661,Z177,Z177⟩,Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2654⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,Z2056,(R Z2885 u64 64)⟩,⟨(R (R Z615 u92 92) u108 108),Z1516,Z2299,Z3158⟩,⟨Z780,(R Z1658 u92 92),Z2416,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3475,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,Z1775,(R Z2460 u64 64)⟩,⟨⟨Z284,Z3724,Z284,Z284⟩,(R u21 Z1080 21),Z1958,(R u114 Z2791 114)⟩,⟨⟨Z489,Z3966,Z489,Z489⟩,(R u121 Z1280 121),(R Z2112 u97 97),(R u57 Z2921 57)⟩,⟨(R Z669 u69 69),Z1545,Z2347,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3539,(R u65 Z71 65),(R u65 Z71 65)⟩,Z825,(R Z1814 u97 97),(R u114 Z2579 114)⟩,⟨⟨Z331,Z3784,Z331,Z331⟩,(R u21 Z1141 21),(R u101 Z1998 101),Z2824⟩,⟨⟨Z510,(R (R Z4151 u60 60) u124 124),Z510,Z510⟩,(R u27 Z1367 27),Z2175,(R u121 Z2942 121)⟩,⟨Z702,(R u27 Z1571 27),Z2375,Z3292⟩⟩,⟨⟨⟨Z139,Z3617,Z139,Z139⟩,(R u27 Z945 27),Z1854,Z2619⟩,⟨⟨Z379,Z3832,Z379,Z379⟩,Z1191,Z2044,(R Z2856 u117 117)⟩,⟨Z547,(R u85 Z1488 85),Z2227,Z3105⟩,⟨Z757,Z1636,Z2399,Z3321⟩⟩,⟨⟨⟨Z181,Z3668,Z181,Z181⟩,Z1028,(R u37 Z1910 37),(R u114 Z2676 114)⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,Z2060,Z2897⟩,⟨Z619,Z1520,(R u101 Z2317 101),(R Z3182 u64 64)⟩,⟨Z785,(R (R Z1735 u33 33) u50 50),Z2421,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3501,(R u1 Z44 1),(R u1 Z44 1)⟩,Z813,(R Z1791 u33 33),Z2469⟩,⟨⟨Z290,Z3752,Z290,Z290⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R u114 Z2796 114)⟩,⟨⟨Z496,Z3980,Z496,Z496⟩,Z1313,Z2139,(R u57 Z2925 57)⟩,⟨Z675,Z1551,Z2359,Z3239⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z906 u17 17) u50 50),Z1824,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z335,Z3791,Z335,Z335⟩,Z1154,Z2011,Z2838⟩,⟨(R u27 Z518 27),(R u28 (R u27 Z1399 27) 28),Z2193,(R u57 Z2952 57)⟩,⟨Z718,Z1587,Z2380,Z3299⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,Z968,Z1867,Z2641⟩,⟨⟨Z403,Z3854,Z403,Z403⟩,Z1199,Z2048,Z2863⟩,⟨(R Z564 u91 91),Z1500,Z2236,(R u57 Z3117 57)⟩,⟨Z772,Z1646,Z2404,Z3328⟩⟩,⟨⟨⟨Z185,Z3686,Z185,Z185⟩,(R Z1037 u92 92),Z1931,Z2683⟩,⟨⟨Z465,Z3885,Z465,Z465⟩,Z1225,Z2064,Z2906⟩,⟨(R Z639 u5 5),Z1530,Z2330,Z3198⟩,⟨Z790,(R u114 Z1752 114),Z2427,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3510,(R u65 Z63 65),(R u65 Z63 65)⟩,Z817,Z1799,(R Z2484 u108 108)⟩,⟨⟨(R Z295 u69 69),Z3760,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1107 85),Z1983,(R Z2803 u117 117)⟩,⟨⟨Z500,(R (R Z4076 u60 60) u124 124),Z500,Z500⟩,(R (R Z1336 u92 92) u122 122),Z2143,(R u57 Z2929 57)⟩,⟨Z687,(R u27 Z1558 27),Z2366,Z3245⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u114 Z924 114),Z1841,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z346,Z3820,Z346,Z346⟩,(R u85 Z1166 85),Z2022,Z2842⟩,⟨(R u27 Z528 27),(R (R u28 Z1420 28) u60 60),(R Z2217 u108 108),(R u57 Z3011 57)⟩,⟨Z723,Z1599,Z2385,Z3306⟩⟩,⟨⟨⟨Z173,Z3653,Z173,Z173⟩,(R (R Z983 u81 81) u91 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2645⟩,⟨⟨(R u1 Z408 1),Z3873,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,Z2052,(R Z2881 u64 64)⟩,⟨Z596,Z1507,(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨Z776,(R Z1654 u92 92),Z2412,Z3337⟩⟩,⟨⟨⟨Z189,Z3712,Z189,Z189⟩,(R u21 Z1046 21),(R u101 Z1935 101),Z2692⟩,⟨⟨Z474,(R (R Z3915 u60 60) u124 124),Z474,Z474⟩,Z1231,(R u57 Z2076 57),Z2910⟩,⟨Z647,Z1537,Z2336,(R Z3206 u122 122)⟩,⟨Z795,(R u114 Z1757 114),Z2432,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3458,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z806,Z1771,Z2457⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1940 101),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z481,Z3950,Z481,Z481⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2102 121),(R u57 Z2917 57)⟩,⟨(R Z665 u69 69),Z1542,Z2344,Z3231⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,Z822,Z1810,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z308,Z3767,Z308,Z308⟩,Z1128,(R u101 Z1995 101),Z2814⟩,⟨⟨Z505,(R (R Z4130 u60 60) u124 124),Z505,Z505⟩,(R u28 (R u27 Z1346 27) 28),(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨Z697,(R u27 Z1566 27),Z2372,Z3261⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u114 Z929 114),Z1848,Z2615⟩,⟨⟨Z370,Z3827,Z370,Z370⟩,(R u85 Z1171 85),Z2031,(R Z2853 u117 117)⟩,⟨Z542,(R u85 Z1481 85),Z2222,(R u121 Z3036 121)⟩,⟨Z750,(R Z1630 u64 64),Z2392,Z3317⟩⟩,⟨⟨⟨Z178,Z3663,Z178,Z178⟩,Z1012,Z1905,Z2657⟩,⟨⟨(R u65 Z443 65),Z3878,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2057,Z2889⟩,⟨(R (R Z616 u92 92) u108 108),Z1517,(R u101 Z2304 101),(R Z3179 u64 64)⟩,⟨Z781,Z1712,Z2417,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3491,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z810,Z1782,(R Z2461 u64 64)⟩,⟨⟨Z285,Z3735,Z285,Z285⟩,(R u21 Z1082 21),(R u37 Z1959 37),(R u114 Z2792 114)⟩,⟨⟨Z491,Z3971,Z491,Z491⟩,Z1288,Z2117,(R u57 Z2922 57)⟩,⟨(R Z670 u69 69),Z1546,Z2348,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z87,Z3545,Z87,Z87⟩,Z827,(R Z1817 u97 97),(R u114 Z2580 114)⟩,⟨⟨Z332,Z3786,Z332,Z332⟩,(R u21 Z1142 21),(R u101 Z1999 101),(R Z2829 u53 53)⟩,⟨⟨Z512,(R (R Z4162 u60 60) u124 124),Z512,Z512⟩,(R u28 (R u27 Z1395 27) 28),Z2188,(R u121 Z2943 121)⟩,⟨Z703,(R u27 Z1572 27),Z2377,Z3293⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,(R u27 Z954 27),Z1856,Z2624⟩,⟨⟨Z399,Z3833,Z399,Z399⟩,Z1192,Z2045,(R Z2858 u117 117)⟩,⟨Z551,(R u85 Z1490 85),Z2228,(R u57 Z3106 57)⟩,⟨Z761,Z1640,Z2400,Z3322⟩⟩,⟨⟨⟨Z182,Z3670,Z182,Z182⟩,Z1031,(R u37 Z1911 37),(R u114 Z2677 114)⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,Z1222,Z2061,Z2900⟩,⟨Z621,Z1521,(R u101 Z2320 101),Z3183⟩,⟨Z786,(R (R Z1737 u33 33) u50 50),Z2424,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,Z814,Z1796,Z2475⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R u114 Z2797 114)⟩,⟨⟨Z497,(R (R Z4031 u60 60) u124 124),Z497,Z497⟩,Z1319,Z2140,(R u57 Z2926 57)⟩,⟨Z677,Z1553,Z2361,Z3240⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R u1 Z103 1),(R u1 Z103 1)⟩,Z920,Z1830,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z336,Z3810,Z336,Z336⟩,(R u85 Z1156 85),Z2016,Z2839⟩,⟨Z519,(R u28 (R u27 Z1400 27) 28),Z2194,(R u57 Z2953 57)⟩,⟨Z719,Z1588,Z2381,Z3300⟩⟩,⟨⟨⟨Z160,Z3645,Z160,Z160⟩,Z969,(R Z1868 u108 108),Z2642⟩,⟨⟨Z404,Z3861,Z404,Z404⟩,Z1201,Z2049,Z2865⟩,⟨Z565,Z1503,Z2238,(R u57 Z3118 57)⟩,⟨Z773,Z1647,Z2406,Z3330⟩⟩,⟨⟨⟨Z186,Z3707,Z186,Z186⟩,(R Z1039 u92 92),(R u101 Z1932 101),(R u114 Z2685 114)⟩,⟨⟨Z466,Z3886,Z466,Z466⟩,Z1226,(R u57 Z2067 57),Z2907⟩,⟨(R Z643 u5 5),Z1532,Z2332,Z3199⟩,⟨Z791,Z1753,Z2428,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3512,(R u65 Z64 65),(R u65 Z64 65)⟩,Z818,Z1800,Z2485⟩,⟨⟨(R Z296 u69 69),Z3761,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2806⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,(R (R Z1337 u92 92) u122 122),Z2152,(R u121 Z2935 121)⟩,⟨Z690,(R u27 Z1559 27),Z2367,Z3257⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u114 Z925 114),Z1842,Z2594⟩,⟨⟨(R Z348 u69 69),Z3821,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1167 85),Z2025,Z2849⟩,⟨(R u27 Z529 27),Z1447,(R Z2218 u108 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨Z724,(R Z1600 u91 91),Z2387,Z3310⟩⟩,⟨⟨⟨Z174,Z3654,Z174,Z174⟩,(R (R Z984 u81 81) u91 91),(R u101 Z1889 101),Z2646⟩,⟨⟨(R u1 Z411 1),Z3874,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1214,Z2053,Z2882⟩,⟨Z602,Z1510,(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨Z777,(R Z1655 u92 92),Z2413,Z3339⟩⟩,⟨⟨⟨Z190,Z3713,Z190,Z190⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1936 101),(R Z2698 u124 124)⟩,⟨⟨Z477,Z3919,Z477,Z477⟩,Z1232,(R u57 Z2080 57),Z2911⟩,⟨Z648,Z1538,Z2340,(R Z3207 u122 122)⟩,⟨Z797,(R u114 Z1758 114),Z2434,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,Z1773,(R Z2458 u64 64)⟩,⟨⟨(R Z270 u5 5),Z3721,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R u101 Z1941 101),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z486,(R (R Z3958 u60 60) u124 124),Z486,Z486⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u57 Z2918 57)⟩,⟨(R Z666 u69 69),Z1543,Z2345,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,Z823,Z1811,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z309,Z3769,Z309,Z309⟩,Z1129,(R u101 Z1996 101),Z2815⟩,⟨⟨Z506,Z4132,Z506,Z506⟩,(R u28 (R u27 Z1347 27) 28),(R (R Z2169 u108 108) u122 122),(R u121 Z2940 121)⟩,⟨Z698,Z1569,Z2373,Z3262⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z930 u81 81),Z1850,Z2616⟩,⟨⟨Z377,Z3829,Z377,Z377⟩,Z1180,Z2042,(R Z2854 u117 117)⟩,⟨Z543,(R u85 Z1482 85),Z2224,(R u121 Z3037 121)⟩,⟨Z751,Z1634,Z2394,Z3318⟩⟩,⟨⟨⟨Z179,Z3665,Z179,Z179⟩,Z1018,(R u37 Z1906 37),Z2666⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1219,Z2058,Z2892⟩,⟨(R (R Z617 u92 92) u108 108),Z1518,(R u101 Z2311 101),(R Z3180 u64 64)⟩,⟨Z782,Z1723,Z2418,Z3399⟩⟩⟩,⟨⟨⟨⟨Z35,Z3495,Z35,Z35⟩,Z811,Z1785,Z2464⟩,⟨⟨Z287,Z3737,Z287,Z287⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2793⟩,⟨⟨Z492,Z3972,Z492,Z492⟩,Z1294,Z2122,(R u57 Z2923 57)⟩,⟨Z671,Z1547,Z2356,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,Z883,Z1818,(R u114 Z2583 114)⟩,⟨⟨Z333,Z3787,Z333,Z333⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R Z2832 u53 53)⟩,⟨⟨Z516,(R (R Z4165 u60 60) u124 124),Z516,Z516⟩,(R u28 (R u27 Z1396 27) 28),Z2191,(R u121 Z2944 121)⟩,⟨Z706,Z1582,Z2378,Z3294⟩⟩,⟨⟨⟨Z150,Z3620,Z150,Z150⟩,(R u27 Z956 27),(R Z1865 u108 108),Z2626⟩,⟨⟨Z400,Z3835,Z400,Z400⟩,Z1197,Z2046,Z2859⟩,⟨Z556,(R u85 Z1493 85),Z2232,(R u57 Z3111 57)⟩,⟨Z762,Z1641,Z2401,Z3325⟩⟩,⟨⟨⟨Z183,Z3675,Z183,Z183⟩,Z1034,(R u37 Z1912 37),Z2679⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,Z1223,Z2062,Z2901⟩,⟨Z622,Z1527,Z2325,(R Z3184 u64 64)⟩,⟨Z787,Z1749,Z2425,Z3415⟩⟩⟩,⟨⟨⟨⟨Z61,Z3508,Z61,Z61⟩,Z815,Z1797,(R Z2482 u108 108)⟩,⟨⟨Z293,Z3758,Z293,Z293⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u114 Z2798 114)⟩,⟨⟨Z498,(R (R Z4047 u60 60) u124 124),Z498,Z498⟩,Z1322,Z2141,(R u57 Z2927 57)⟩,⟨Z681,(R u27 Z1554 27),Z2362,Z3242⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u114 Z922 114),Z1839,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z343,Z3816,Z343,Z343⟩,(R u85 Z1157 85),Z2017,Z2840⟩,⟨(R u27 Z522 27),(R u28 (R u27 Z1402 27) 28),Z2195,(R u57 Z2956 57)⟩,⟨Z720,Z1589,Z2382,Z3304⟩⟩,⟨⟨⟨Z162,Z3651,Z162,Z162⟩,Z972,(R Z1869 u108 108),Z2643⟩,⟨⟨Z405,Z3866,Z405,Z405⟩,Z1202,Z2050,Z2871⟩,⟨Z587,Z1504,Z2241,(R u121 Z3132 121)⟩,⟨Z774,Z1648,Z2409,Z3331⟩⟩,⟨⟨⟨Z187,Z3708,Z187,Z187⟩,(R Z1040 u92 92),(R u101 Z1933 101),(R u114 Z2686 114)⟩,⟨⟨Z469,Z3896,Z469,Z469⟩,Z1227,(R u57 Z2070 57),Z2908⟩,⟨(R Z644 u5 5),Z1533,Z2333,Z3204⟩,⟨Z792,(R u114 Z1754 114),Z2429,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3515,(R u65 Z65 65),(R u65 Z65 65)⟩,Z819,Z1801,(R Z2486 u108 108)⟩,⟨⟨(R Z297 u69 69),Z3762,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2811⟩,⟨⟨Z502,(R (R Z4111 u60 60) u124 124),Z502,Z502⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2164 u108 108) u122 122),(R u121 Z2936 121)⟩,⟨Z691,(R u27 Z1560 27),Z2368,Z3258⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,Z926,Z1843,Z2595⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2028,Z2850⟩,⟨(R u27 Z531 27),(R u21 Z1449 21),(R Z2219 u108 108),(R u57 Z3013 57)⟩,⟨Z746,(R Z1605 u91 91),Z2388,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z175,Z3656,Z175,Z175⟩,(R (R Z986 u81 81) u91 91),(R u101 Z1891 101),Z2647⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,Z1215,Z2054,(R Z2883 u64 64)⟩,⟨(R Z612 u92 92),Z1512,(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨Z778,Z1656,Z2414,Z3341⟩⟩,⟨⟨⟨Z247,Z3715,Z247,Z247⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z2753⟩,⟨⟨Z478,Z3931,Z478,Z478⟩,Z1235,(R u121 Z2093 121),(R u57 Z2914 57)⟩,⟨Z656,Z1539,Z2341,(R Z3209 u122 122)⟩,⟨Z799,(R Z1760 u97 97),Z2435,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,Z1774,(R Z2459 u64 64)⟩,⟨⟨(R Z271 u5 5),Z3722,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1078 21),Z1957,(R u114 Z2790 114)⟩,⟨⟨Z488,Z3959,Z488,Z488⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨(R Z668 u69 69),Z1544,Z2346,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,Z824,(R Z1813 u97 97),(R u114 Z2577 114)⟩,⟨⟨(R Z326 u5 5),Z3774,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1997 101),Z2823⟩,⟨⟨Z507,(R (R Z4138 u60 60) u124 124),Z507,Z507⟩,(R u27 Z1353 27),Z2170,(R u121 Z2941 121)⟩,⟨Z700,(R u27 Z1570 27),Z2374,Z3263⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,Z1851,Z2618⟩,⟨⟨Z378,Z3830,Z378,Z378⟩,Z1182,Z2043,(R Z2855 u117 117)⟩,⟨Z545,(R u85 Z1487 85),Z2225,(R u121 Z3039 121)⟩,⟨Z756,Z1635,Z2395,Z3319⟩⟩,⟨⟨⟨Z180,Z3666,Z180,Z180⟩,Z1027,(R u37 Z1908 37),(R u114 Z2674 114)⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,Z2059,Z2894⟩,⟨Z618,Z1519,(R u101 Z2313 101),(R Z3181 u64 64)⟩,⟨Z784,Z1727,Z2420,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,Z812,(R Z1788 u33 33),Z2465⟩,⟨⟨Z288,Z3739,Z288,Z288⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z2794⟩,⟨⟨Z495,(R (R Z3978 u60 60) u124 124),Z495,Z495⟩,(R u28 Z1300 28),Z2138,(R u57 Z2924 57)⟩,⟨Z674,Z1550,Z2358,Z3237⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z905 u17 17) u50 50),Z1819,(R u114 Z2586 114)⟩,⟨⟨Z334,Z3789,Z334,Z334⟩,(R u21 Z1145 21),Z2009,Z2837⟩,⟨⟨Z517,(R (R Z4166 u60 60) u124 124),Z517,Z517⟩,(R u28 (R u27 Z1397 27) 28),Z2192,(R (R u121 Z2945 121) u122 122)⟩,⟨Z717,Z1583,Z2379,Z3298⟩⟩,⟨⟨⟨Z156,Z3632,Z156,Z156⟩,(R Z959 u17 17),(R Z1866 u108 108),Z2627⟩,⟨⟨Z401,Z3840,Z401,Z401⟩,Z1198,Z2047,Z2862⟩,⟨(R Z559 u91 91),Z1496,Z2234,(R u57 Z3112 57)⟩,⟨Z771,Z1642,Z2402,Z3327⟩⟩,⟨⟨⟨Z184,Z3680,Z184,Z184⟩,(R Z1036 u92 92),(R u37 Z1915 37),Z2680⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,Z1224,Z2063,Z2902⟩,⟨Z630,Z1529,Z2329,Z3188⟩,⟨Z788,(R u114 Z1750 114),Z2426,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3509,(R u65 Z62 65),(R u65 Z62 65)⟩,Z816,Z1798,(R Z2483 u108 108)⟩,⟨⟨(R Z294 u69 69),Z3759,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1974 37),Z2799⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,Z1331,Z2142,(R u57 Z2928 57)⟩,⟨Z683,Z1556,Z2365,Z3243⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,Z923,Z1840,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z344,Z3817,Z344,Z344⟩,(R u85 Z1159 85),Z2019,Z2841⟩,⟨(R u27 Z524 27),(R u28 Z1406 28),Z2196,(R u57 Z3010 57)⟩,⟨Z721,Z1595,Z2383,Z3305⟩⟩,⟨⟨⟨Z172,Z3652,Z172,Z172⟩,Z981,(R Z1870 u108 108),Z2644⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,Z1203,Z2051,(R Z2880 u64 64)⟩,⟨Z593,Z1506,Z2276,(R u121 Z3137 121)⟩,⟨Z775,(R Z1653 u92 92),Z2411,Z3333⟩⟩,⟨⟨⟨Z188,Z3710,Z188,Z188⟩,(R Z1041 u92 92),(R u101 Z1934 101),(R u114 Z2689 114)⟩,⟨⟨Z472,Z3897,Z472,Z472⟩,Z1228,(R u57 Z2074 57),Z2909⟩,⟨Z645,Z1536,Z2335,(R Z3205 u122 122)⟩,⟨Z793,(R u114 Z1755 114),Z2430,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,Z820,Z1808,(R Z2487 u108 108)⟩,⟨⟨(R Z298 u69 69),Z3763,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2812⟩,⟨⟨Z503,(R (R Z4121 u60 60) u124 124),Z503,Z503⟩,(R Z1339 u122 122),(R (R Z2166 u108 108) u122 122),(R u121 Z2937 121)⟩,⟨Z693,Z1563,Z2369,Z3259⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3583,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u114 Z927 114),Z1844,Z2607⟩,⟨⟨(R Z352 u69 69),Z3825,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1169 85),Z2029,Z2851⟩,⟨(R u27 Z532 27),(R u21 Z1467 21),(R Z2220 u108 108),(R u57 (R u27 Z3014 27) 57)⟩,⟨Z747,Z1606,Z2389,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z176,Z3658,Z176,Z176⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1895 101),Z2653⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2055,(R Z2884 u64 64)⟩,⟨(R (R Z614 u92 92) u108 108),Z1514,(R u37 Z2296 37),(R u121 Z3150 121)⟩,⟨Z779,(R Z1657 u92 92),Z2415,Z3352⟩⟩,⟨⟨⟨Z258,Z3716,Z258,Z258⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2767⟩,⟨⟨Z479,(R (R Z3937 u60 60) u124 124),Z479,Z479⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2096 121),(R u57 Z2915 57)⟩,⟨Z657,Z1540,Z2342,(R Z3210 u122 122)⟩,⟨Z804,Z1765,Z2444,Z3454⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
