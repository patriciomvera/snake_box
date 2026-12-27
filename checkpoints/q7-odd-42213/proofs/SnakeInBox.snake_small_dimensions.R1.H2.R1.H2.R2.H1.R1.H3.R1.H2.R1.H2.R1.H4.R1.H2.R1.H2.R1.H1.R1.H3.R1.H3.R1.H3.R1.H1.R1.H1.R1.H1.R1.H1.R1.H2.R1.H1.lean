import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2512983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 57349) (lf 57349)) (node (lf 483375) (lf 1925283) (lf 483375) (lf 483375)) (lf 119310502125765) (lf 9445746397716005191888)) (node (node (lf 110511187435657) (lf 3309863) (lf 110511187435657) (lf 110511187435657)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (lf 8781650092566125265038) (lf 132506789404841)) (node (node (lf 117110136348821) (lf 3539287) (lf 117110136348821) (lf 117110136348821)) (lf 16845889723) (lf 1761367) (lf 140203907735759)) (node (node (lf 18144022470673) (lf 3408255) (lf 18144022470673) (lf 18144022470673)) (lf 17248559265) (lf 121510733455517) (lf 16712114389))) (node (node (node (lf 4630585349) (lf 141303956250849) (lf 4630585349) (lf 4630585349)) (node (lf 11879686309) (lf 1925288) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063703106) (lf 55531981545509)) (node (node (lf 25840603766799) (lf 3408183) (lf 25840603766799) (lf 25840603766799)) (node (lf 1387137825643986964) (lf 126458870415456) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 132505178595529) (lf 9150634525732254580904)) (node (node (lf 118207768879239) (lf 3309923) (lf 118207768879239) (lf 118207768879239)) (lf 139100906021045) (lf 119311441764553) (lf 62129856716849)) (node (node (lf 123708011454617) (lf 12080840756) (lf 123708011454617) (lf 123708011454617)) (lf 55531042021381) (lf 69825498701915) (lf 16577781943))) (node (node (node (lf 2617319431) (lf 3326211) (lf 2617319431) (lf 2617319431)) (node (lf 7449600047) (lf 12214689846) (lf 7449600047) (lf 7449600047)) (lf 100344827939109294114897932) (lf 61029942616103)) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 12819292311) (lf 16644964464) (lf 12819292311) (lf 12819292311)) (lf 8855378520966094717072) (lf 68726792429613)) (node (node (lf 32437673631771) (lf 3309929) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211743) (lf 123709622395033) (lf 141303419314353)) (node (node (lf 125906229502117) (lf 17046896766) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172895966150788) (lf 123710025195735) (lf 16980598971))) (node (node (node (lf 7305658333200028598407) (lf 3244315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605713) (lf 14362894422) (lf 35737416605713) (lf 35737416605713)) (lf 6375989319) (lf 9076843046387410583718)) (node (node (lf 46732801187861) (lf 3293515) (lf 46732801187861) (lf 46732801187861)) (lf 16711688361) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 121506840682651) (lf 3424627) (lf 121506840682651) (lf 121506840682651)) (lf 864796144299327662) (lf 68725987057755) (lf 2007267)) (node (node (lf 127004935774343) (lf 12885426206) (lf 127004935774343) (lf 127004935774343)) (lf 127008023060679) (lf 53332555735073) (lf 9445872513899808129212)))) (node (node (node (node (lf 1335429) (lf 141304359002305) (lf 1335429) (lf 1335429)) (node (lf 1925293) (lf 12080971828) (lf 1925293) (lf 1925293)) (lf 114912455614601) (lf 9445746397715736690848)) (node (node (lf 7379454317793297612932) (lf 3260715) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550840499) (lf 131955623329876) (lf 12550840499) (lf 12550840499)) (lf 62128917192783) (lf 136905372803301)) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738222026805) (lf 1540278906820018198) (lf 140203773452463)) (node (node (lf 53330676293663) (lf 3539327) (lf 53330676293663) (lf 53330676293663)) (lf 811075) (lf 123709890928797) (lf 16980549813))) (node (node (node (lf 10000343173) (lf 9482770506747171700928) (lf 10000343173) (lf 10000343173)) (node (lf 11611185293) (lf 17047027838) (lf 11611185293) (lf 11611185293)) (lf 1695939) (lf 13134550210374361710628)) (node (node (lf 113259362508934) (lf 3522871) (lf 113259362508934) (lf 113259362508934)) (node (lf 12685058197) (lf 15301697636) (lf 12685058197) (lf 12685058197)) (lf 132505178595473) (lf 1007723)) (node (node (lf 819738705199775878) (lf 3424613) (lf 819738705199775878) (lf 819738705199775878)) (lf 139100905971885) (lf 136904298930391) (lf 62129454063665)) (node (node (lf 811043) (lf 1597592) (lf 811043) (lf 811043)) (lf 112713432342661) (lf 53332690001951) (lf 17249018089))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 11879702671) (lf 139650191573046) (lf 11879702671) (lf 11879702671)) (lf 14027432077) (lf 13208364209916567371846)) (node (node (lf 10403094675) (lf 3293511) (lf 10403094675) (lf 10403094675)) (node (lf 16711606453) (lf 17047683198) (lf 16711606453) (lf 16711606453)) (lf 6107603027) (lf 139104396091621)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956063) (lf 1794139) (lf 9445818464107209818288)) (node (node (lf 8412526037914533249156) (lf 100066027552796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 56630687899719) (lf 140202833862863) (lf 2072701))) (node (node (node (lf 92918464454791) (lf 3359007) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318524493969) (lf 2031683) (lf 97318524493969) (lf 97318524493969)) (lf 7449731087) (lf 62129454243941)) (node (node (lf 86321931657363) (lf 3277139) (lf 86321931657363) (lf 86321931657363)) (lf 1116998272919437480) (lf 1531274456545771588) (lf 62129856897071)) (node (node (lf 121506840682637) (lf 3187075) (lf 121506840682637) (lf 121506840682637)) (lf 1581121) (lf 68725987057749) (lf 2023651)) (node (node (lf 8486322024707295297670) (lf 15033171998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 118211393151111) (lf 12986944728738600452128) (lf 1720444884832075870)))) (node (node (node (node (lf 1597575) (lf 141304358904033) (lf 1597575) (lf 1597575)) (node (lf 1925307) (lf 1597608) (lf 1925307) (lf 1925307)) (lf 8560262142083443769540) (lf 106993846205060452603936802)) (node (node (lf 86321394720901) (lf 3211569) (lf 86321394720901) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 125358687682646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 44535388905489) (lf 136904835899561)) (node (node (lf 47832446984211) (lf 3408225) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977629) (lf 135804653068439) (lf 9372026984762366017710)) (node (node (lf 53330676293649) (lf 117657408552976) (lf 53330676293649) (lf 53330676293649)) (lf 1859779) (lf 139103053717709) (lf 17114800375))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 15906218125) (lf 16644472884) (lf 15906218125) (lf 15906218125)) (lf 1053962173398220994) (lf 128108474179749)) (node (node (lf 82209907429036952849072136) (lf 3375425) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 15435915366) (lf 34638307581975) (lf 34638307581975)) (lf 132506252353741) (lf 2056427)) (node (node (lf 10805780631) (lf 3359079) (lf 10805780631) (lf 10805780631)) (lf 9298023808194401697964) (lf 136903762043033) (lf 13577312605488242360368)) (node (node (lf 1859747) (lf 15033630816) (lf 1859747) (lf 1859747)) (lf 125908377247941) (lf 69825364451415) (lf 8523849851))) (node (node (node (lf 11208302727) (lf 3211529) (lf 11208302727) (lf 11208302727)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (lf 15906611405) (lf 131407277777095)) (node (node (lf 12013723795) (lf 3424585) (lf 12013723795) (lf 12013723795)) (lf 12282306713) (lf 102157552558725185994768402) (lf 139104396091565)) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (lf 69823216672815) (lf 14832853203) (lf 1007699)) (node (node (lf 56628540203047) (lf 123155772080156) (lf 56628540203047) (lf 56628540203047)) (lf 47834057990151) (lf 1144037465621479638) (lf 14020088513050138345532))) (node (node (node (lf 110512261111943) (lf 3178785) (lf 110512261111943) (lf 110512261111943)) (node (lf 132503030833321) (lf 117661166649416) (lf 132503030833321) (lf 132503030833321)) (lf 16040730831) (lf 1621357445551800420)) (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (lf 4094124083) (lf 1531274456545656852) (lf 69826438291503)) (node (node (lf 8117414157133615890572) (lf 3391869) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221944865) (lf 68725718556701) (lf 2056403)) (node (node (lf 15637749927) (lf 16912449566) (lf 15637749927) (lf 15637749927)) (lf 8486430125394151096454) (lf 141302345490653) (lf 14093884496544365527102)))) (node (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (node (lf 3288702989) (lf 15033761888) (lf 3288702989) (lf 3288702989)) (lf 8560262142083443769480) (lf 59930430972003)) (node (node (lf 112710479093893) (lf 3473717) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (lf 53331750363153) (lf 132506789159081)) (node (node (lf 47832446984199) (lf 3514795) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810925) (lf 9076770979996205891734) (lf 1974385)) (node (node (lf 123705863938201) (lf 1245214) (lf 123705863938201) (lf 123705863938201)) (lf 55531042054213) (lf 9298167940976811278492) (lf 17114783975))) (node (node (node (lf 13221798021) (lf 3227907) (lf 13221798021) (lf 13221798021)) (node (lf 3288719375) (lf 117659958689846) (lf 3288719375) (lf 3288719375)) (lf 5436448781) (lf 8707908163813707907236)) (node (node (lf 7674638256168252850316) (lf 3506497) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1396149973036613654) (lf 139653412798566) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 123709085524113) (lf 62129722662957)) (node (node (lf 10268876937) (lf 3506535) (lf 10268876937) (lf 10268876937)) (lf 1564735) (lf 136903762026697) (lf 141303419363537)) (node (node (lf 10773348923200854310916) (lf 1925272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8412670172896167502018) (lf 52232641437727) (lf 8523833403))) (node (node (node (lf 13355835527) (lf 3178773) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 138551351017536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 29139004465171) (lf 3162443) (lf 29139004465171) (lf 29139004465171)) (lf 12148088985) (lf 14698602707) (lf 130307497500845)) (node (node (lf 85837127663781805736280084) (lf 3482023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117047) (lf 14967070875) (lf 679987)) (node (node (lf 100617059377319) (lf 138548935098396) (lf 100617059377319) (lf 100617059377319)) (lf 98531217821735768159698950) (lf 1843297) (lf 141304224653533))) (node (node (node (lf 92919001325701) (lf 3309861) (lf 92919001325701) (lf 92919001325701)) (node (lf 7084346957107568115856) (lf 131954818023496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13893165199) (lf 128108608659657)) (node (node (lf 99516071190661) (lf 3408215) (lf 99516071190661) (lf 99516071190661)) (lf 12685107379) (lf 9003002018649834406036) (lf 110621361574202983892762670)) (node (node (lf 86441664369572614550798358) (lf 3506557) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 123709890978005) (lf 1728691)) (node (node (lf 11879653513) (lf 1597603) (lf 11879653513) (lf 11879653513)) (lf 12101532526851584983048) (lf 141302345490593) (lf 9445881521099734106302))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304359002361) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736881380318609442) (lf 2031651) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 110512261177481) (lf 3162411) (lf 110512261177481) (lf 110512261177481)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (lf 1712209) (lf 136904835915977)) (node (node (lf 117110136283269) (lf 3178845) (lf 117110136283269) (lf 117110136283269)) (lf 12550824091) (lf 52232641470487) (lf 140203907735727)) (node (node (lf 35736342749213) (lf 3441023) (lf 35736342749213) (lf 35736342749213)) (lf 565315) (lf 139103053766813) (lf 16712114357))) (node (node (node (lf 2483200005) (lf 141303956250817) (lf 2483200005) (lf 2483200005)) (node (lf 12685025453) (lf 16107503728) (lf 12685025453) (lf 12685025453)) (lf 1695949) (lf 59930162274341)) (node (node (lf 43432789811215) (lf 3424567) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363464594523139899412) (lf 16644833376) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 114912858284177) (lf 893035)) (node (node (lf 118209782161559) (lf 3342691) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021021) (lf 136903762043093) (lf 62129722695761)) (node (node (lf 864779649611399312) (lf 12215058486) (lf 864779649611399312) (lf 864779649611399312)) (lf 97926681079912863791333380) (lf 53332690034719) (lf 16577650871))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 7449468943) (lf 131953610063926) (lf 7449468943) (lf 7449468943)) (lf 14027432133) (lf 57731273252903)) (node (node (lf 5570207763) (lf 3260741) (lf 5570207763) (lf 5570207763)) (node (lf 12282290327) (lf 138554572243056) (lf 12282290327) (lf 12282290327)) (lf 8855446076609906966672) (lf 110016382146554406048989228)) (node (node (lf 50029859676187) (lf 3342697) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956087) (lf 136904298930329) (lf 9445818464107210014928)) (node (node (lf 125906229436549) (lf 10469228572) (lf 125906229436549) (lf 125906229436549)) (lf 1630279) (lf 140202833862875) (lf 17114816731))) (node (node (node (lf 1122313) (lf 3293467) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 15435874371) (lf 62126769446957) (lf 62126769446957)) (lf 7449731143) (lf 9076870068535266164902)) (node (node (lf 46732801122309) (lf 3342667) (lf 46732801122309) (lf 46732801122309)) (lf 16711688345) (lf 51132995624981) (lf 1957999)) (node (node (lf 86322065875085) (lf 3539315) (lf 86322065875085) (lf 86322065875085)) (lf 1144019871287689398) (lf 68725718605909) (lf 2007251)) (node (node (lf 127005875364007) (lf 13422362654) (lf 127005875364007) (lf 127005875364007)) (lf 118210990497927) (lf 1585320401457348688) (lf 9335178535360133824700)))) (node (node (node (node (lf 1597573) (lf 141304358969585) (lf 1597573) (lf 1597573)) (node (lf 1532079) (lf 12215189558) (lf 1532079) (lf 1532079)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 15944059559941) (lf 3309867) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148170899) (lf 16644735060) (lf 12148170899) (lf 12148170899)) (lf 53331750412305) (lf 132506789388489)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 1540282755446259734) (lf 131407143362735)) (node (node (lf 35736342732817) (lf 10201726992) (lf 35736342732817) (lf 35736342732817)) (lf 1614019) (lf 139103322218701) (lf 16443547861))) (node (node (node (lf 11074084997) (lf 9482770506746634698944) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 1794255) (lf 13134568226422339960868)) (node (node (lf 113261375783055) (lf 3391803) (lf 113261375783055) (lf 113261375783055)) (node (lf 12148056213) (lf 16644866148) (lf 12148056213) (lf 12148056213)) (lf 123709085556937) (lf 1941739)) (node (node (lf 7896026202252887867526) (lf 3457381) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139100905971869) (lf 123709622509721) (lf 13577312605488510992464)) (node (node (lf 1351843) (lf 13423018056) (lf 1351843) (lf 1351843)) (lf 125908377215173) (lf 69825498701903) (lf 17249018073))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 13208364209916567371814)) (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (node (lf 12953510057) (lf 139654889193596) (lf 12953510057) (lf 12953510057)) (lf 5704933395) (lf 132507057823949)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148511) (lf 6376104027) (lf 9445818464106941382832)) (node (node (lf 8412526040113556504708) (lf 105563585773596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 47833655336967) (lf 140202699612375) (lf 1711436586065690716))) (node (node (node (lf 110510650499207) (lf 3440927) (lf 110510650499207) (lf 110510650499207)) (node (lf 132503030849705) (lf 2031811) (lf 132503030849705) (lf 132503030849705)) (lf 100949364644900102929432590) (lf 57731273498697)) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (lf 1116998272919437464) (lf 1531274456545771540) (lf 69826572574799)) (node (node (lf 121508719763613) (lf 3219847) (lf 121508719763613) (lf 121508719763613)) (lf 35738356260913) (lf 53332555767837) (lf 2023635)) (node (node (lf 11342766245) (lf 15435874334) (lf 11342766245) (lf 11342766245)) (lf 127007486173319) (lf 1585320401457250336) (lf 1720444884832075838)))) (node (node (node (node (lf 1335443) (lf 141304358904001) (lf 1335443) (lf 1335443)) (node (lf 1053944579064430754) (lf 13423149128) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 7969930299079227113608) (lf 15504023779)) (node (node (lf 95117487743109) (lf 3375413) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 62128917192781) (lf 128108474212521)) (node (node (lf 30238650327047) (lf 3440993) (lf 30238650327047) (lf 30238650327047)) (lf 68723839311925) (lf 9076798002144061571270) (lf 8855513644349823500462)) (node (node (lf 10625756950164884652048) (lf 126453501706256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1613893) (lf 121510330736797) (lf 16712130791))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 130307497435301)) (node (node (lf 6493974569610265067656) (lf 3408193) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1396149973036711974) (lf 131956831289446) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 123709085556881) (lf 1941613)) (node (node (lf 10268893321) (lf 3408231) (lf 10268893321) (lf 10268893321)) (lf 9298023808194401697948) (lf 123709622493385) (lf 13577312604388730732592)) (node (node (lf 1351717) (lf 15302066276) (lf 1351717) (lf 1351717)) (lf 117111747289221) (lf 52232909938719) (lf 8389615707))) (node (node (node (lf 13355786375) (lf 3293449) (lf 13355786375) (lf 13355786375)) (node (lf 12819226767) (lf 126456722931776) (lf 12819226767) (lf 12819226767)) (lf 15906480269) (lf 128108608413863)) (node (node (lf 12013756563) (lf 3457353) (lf 12013756563) (lf 12013756563)) (lf 16711606441) (lf 14430150867) (lf 132507057627309)) (node (node (lf 51129237069845) (lf 3375473) (lf 51129237069845) (lf 51129237069845)) (lf 69823216672799) (lf 16846135515) (lf 1007667)) (node (node (lf 56628540137479) (lf 125354795368476) (lf 56628540137479) (lf 56628540137479)) (lf 56630687883271) (lf 1144037465621479630) (lf 1711436585126035516))) (node (node (node (lf 84122371432581) (lf 3244321) (lf 84122371432581) (lf 84122371432581)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (lf 14027448463) (lf 1621357445551800392)) (node (node (lf 86321931657349) (lf 3490133) (lf 86321931657349) (lf 86321931657349)) (lf 4228341787) (lf 121510330671253) (lf 69826438094895)) (node (node (lf 52229017165847) (lf 3416479) (lf 52229017165847) (lf 52229017165847)) (lf 11806208975238779502624) (lf 68725718491165) (lf 2056371)) (node (node (lf 11879653541) (lf 17046683678) (lf 11879653541) (lf 11879653541)) (lf 8486466157489704943750) (lf 123710025212065) (lf 141304358887615)))) (node (node (node (node (lf 872488965) (lf 141304224751809) (lf 872488965) (lf 872488965)) (node (lf 7315267629) (lf 15302197348) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443753096) (lf 57731139264549)) (node (node (lf 112711552966797) (lf 3506485) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661720085) (lf 16644751446) (lf 33538661720085) (lf 33538661720085)) (lf 62127843385361) (lf 136904835670185)) (node (node (lf 10256632915856606773254) (lf 3539297) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 68723570810909) (lf 9076798002144061472918) (lf 62129856946257)) (node (node (lf 123705863938193) (lf 1245219) (lf 123705863938193) (lf 123705863938193)) (lf 46734143692805) (lf 9298154428528259072156) (lf 17114783959))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (lf 6241755205) (lf 9003056068993060733092)) (node (node (lf 7674638256168252850312) (lf 3522881) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437260579116744491030) (lf 16107044971) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132505178546321) (lf 68727060930637)) (node (node (lf 7969714099905612644488) (lf 3539303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356244535) (lf 119311307448473) (lf 132507057856721)) (node (node (lf 125905692598437) (lf 16107372656) (lf 125905692598437) (lf 125905692598437)) (lf 7822338331541218279556) (lf 69825364418591) (lf 114248139091603012690067514))) (node (node (node (lf 11208417415) (lf 3293461) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (lf 6376005711) (lf 9076870068535266394310)) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (lf 16711590057) (lf 14430134419) (lf 139104127393965)) (node (node (lf 85837127663781805736230924) (lf 3539313) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117039) (lf 9224371956933029675162) (lf 1666398938913718322)) (node (node (lf 96218610196615) (lf 139648446742556) (lf 96218610196615) (lf 96218610196615)) (lf 118211393167559) (lf 53332690051153) (lf 9445872513900345131228))) (node (node (node (lf 110511187370117) (lf 3326245) (lf 110511187370117) (lf 110511187370117)) (node (lf 8855301943827497320616) (lf 16644636744) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16040845519) (lf 128108608659625)) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (lf 12685107355) (lf 9002984002601856041108) (lf 140203907735783)) (node (node (lf 86441664369572614550798350) (lf 3539325) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1441187619047604256) (lf 139103322218715) (lf 9224480056518695862450)) (node (node (lf 15637815465) (lf 14228414548) (lf 15637815465) (lf 15637815465)) (lf 12101532530700077023240) (lf 123709890961569) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 1106053) (lf 1106053)) (node (lf 1433773) (lf 2031779) (lf 1433773) (lf 1433773)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (lf 53331750412361) (lf 136904835915945)) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9224227824150620029082) (lf 1540282755446358086) (lf 132507191861423)) (node (node (lf 53328528793629) (lf 3473791) (lf 53328528793629) (lf 53328528793629)) (lf 581699) (lf 123709890928845) (lf 16980549861))) (node (node (node (lf 4630683653) (lf 141303956119745) (lf 4630683653) (lf 4630683653)) (node (lf 15906250925) (lf 2031784) (lf 15906250925) (lf 15906250925)) (lf 1679555) (lf 13134568226422340206660)) (node (node (lf 96216999387271) (lf 3473719) (lf 96216999387271) (lf 96216999387271)) (node (lf 1387141674136010772) (lf 138553498501216) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 132506252353743) (lf 909419)) (node (node (lf 118209782145171) (lf 3375461) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472877) (lf 119311441764505) (lf 62129722695729)) (node (node (lf 303139) (lf 12886147136) (lf 303139) (lf 303139)) (lf 117111747322053) (lf 53332690001999) (lf 16712130777))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 11879702695) (lf 16644489270) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 56631493189671)) (node (node (lf 1812127763) (lf 3211591) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 139654083887216) (lf 105015642742935) (lf 105015642742935)) (lf 1728595) (lf 110016824881924623630434348)) (node (node (lf 10404369013426366930962) (lf 3178861) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738356146207) (lf 136903761928345) (lf 9445818464107210014896)) (node (node (lf 6641602578041397330052) (lf 11275567132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47834058006599) (lf 123710025162959) (lf 17114816699))) (node (node (node (lf 1188959098322862084) (lf 3326235) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62126769446929) (lf 15436636262) (lf 62126769446929) (lf 62126769446929)) (lf 5302181903) (lf 9076870067985174806694)) (node (node (lf 10182836931262867980292) (lf 3391821) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711491737) (lf 46734814781461) (lf 69826572574823)) (node (node (lf 88521223348365) (lf 3252619) (lf 88521223348365) (lf 88521223348365)) (lf 1144019871287689390) (lf 68725718605853) (lf 2007219)) (node (node (lf 127005338427527) (lf 14227767326) (lf 127005338427527) (lf 127005338427527)) (lf 127007083520135) (lf 12986944728738600452128) (lf 9445872510601273245884)))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 1204359) (lf 1204359)) (node (lf 1925295) (lf 12886278208) (lf 1925295) (lf 1925295)) (lf 128107132035269) (lf 1859683)) (node (node (lf 24740957921293) (lf 3326251) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550856883) (lf 138552693194836) (lf 12550856883) (lf 12550856883)) (lf 53331750395977) (lf 132506789388457)) (node (node (lf 30238650327059) (lf 3342687) (lf 30238650327059) (lf 30238650327059)) (lf 68723570860085) (lf 12617996332616565440534) (lf 140203773255855)) (node (node (lf 53328528777233) (lf 11275468816) (lf 53328528777233) (lf 53328528777233)) (lf 1630403) (lf 123709890863261) (lf 16443547829))) (node (node (node (lf 13221568645) (lf 9482770504547611443392) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 126455917625396) (lf 12684992653) (lf 12684992653)) (lf 1925327) (lf 130307766132963)) (node (node (lf 113261375774854) (lf 3277117) (lf 113261375774854) (lf 113261375774854)) (node (lf 9002857884217955877012) (lf 138553766936676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 132505178579145) (lf 1958123)) (node (node (lf 963870386017198214) (lf 3506533) (lf 963870386017198214) (lf 963870386017198214)) (lf 139100905906333) (lf 136903762043081) (lf 13577312605488510992432)) (node (node (lf 1368227) (lf 14228324436) (lf 1368227) (lf 1368227)) (lf 117111478853765) (lf 53332689936415) (lf 9445854497302812360920))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (lf 15906480325) (lf 13208337187768711561254)) (node (node (lf 14161191059) (lf 3375433) (lf 14161191059) (lf 14161191059)) (lf 12953510041) (lf 6107619411) (lf 132507057823917)) (node (node (lf 102265051635858) (lf 3285391) (lf 102265051635858) (lf 102265051635858)) (lf 69823216705591) (lf 6376087635) (lf 9445818463007429755056)) (node (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (lf 56629748359175) (lf 140202699579599) (lf 1711436586065690684))) (node (node (node (lf 92919001325703) (lf 3490079) (lf 92919001325703) (lf 92919001325703)) (node (lf 132504104607919) (lf 16913031292) (lf 132504104607919) (lf 132504104607919)) (lf 14027448519) (lf 62129454243913)) (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (lf 1116998272919339160) (lf 1531270608053633044) (lf 69826572574767)) (node (node (lf 8117288054694580748428) (lf 3277179) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356260897) (lf 68725987057693) (lf 2023603)) (node (node (lf 11879653543) (lf 16107044894) (lf 11879653543) (lf 11879653543)) (lf 127008023044231) (lf 1585320401323032608) (lf 1720444884831944766)))) (node (node (node (node (lf 1597587) (lf 141304358772929) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 14228455508) (lf 3288703013) (lf 3288703013)) (lf 8560226109437932765320) (lf 8634112179769926238370)) (node (node (lf 95118293082253) (lf 3391797) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538661834789) (lf 14362173526) (lf 33538661834789) (lf 33538661834789)) (lf 53331750395921) (lf 136905372803273)) (node (node (lf 47830836371463) (lf 3473761) (lf 47830836371463) (lf 47830836371463)) (lf 68723839311917) (lf 8191327264458147414166) (lf 9372026984762365821102)) (node (node (lf 88521223381137) (lf 16644177936) (lf 88521223381137) (lf 88521223381137)) (lf 46734412161093) (lf 139103053717661) (lf 16712130775))) (node (node (node (lf 11074183301) (lf 3195139) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 9003074085041039229124)) (node (node (lf 7674566190327676371080) (lf 3440961) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1396149973036711958) (lf 16644882534) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 132505178579089) (lf 68727060930661)) (node (node (lf 14563877015) (lf 3424615) (lf 14563877015) (lf 14563877015)) (lf 9298023808194401632412) (lf 136904298930389) (lf 141303419363565)) (node (node (lf 55528894341157) (lf 15436284006) (lf 55528894341157) (lf 55528894341157)) (lf 125907840311429) (lf 69825364451359) (lf 8389615675))) (node (node (node (lf 10134610055) (lf 3326217) (lf 10134610055) (lf 10134610055)) (node (lf 16040583343) (lf 12885778496) (lf 16040583343) (lf 16040583343)) (lf 8707854109071898083468) (lf 131407143526599)) (node (node (lf 7748434236364146507923) (lf 3490121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711606425) (lf 14698586323) (lf 139104127590605)) (node (node (lf 51129505521685) (lf 3408241) (lf 51129505521685) (lf 51129505521685)) (lf 69823216607263) (lf 14967070931) (lf 811091)) (node (node (lf 10846928735012479320070) (lf 126454307012636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 98530627489893313900199942) (lf 1144037465621446862) (lf 141304224768237))) (node (node (node (lf 92918464454789) (lf 3178789) (lf 92918464454789) (lf 92918464454789)) (node (lf 132504104607913) (lf 126457259802696) (lf 132504104607913) (lf 132504104607913)) (lf 14966972615) (lf 132506789404901)) (node (node (lf 99516339658901) (lf 3539285) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124558541550665754) (lf 9003002018649834406084) (lf 110620845065368920025317422)) (node (node (lf 34636696870935) (lf 3441021) (lf 34636696870935) (lf 34636696870935)) (lf 1441187619047702576) (lf 105181121531399715726917660) (lf 1859795)) (node (node (lf 11342749833) (lf 1376291) (lf 11342749833) (lf 11342749833)) (lf 1646665) (lf 141302345490641) (lf 140203773386943)))) (node (node (node (node (lf 1409359877) (lf 141304224686305) (lf 1409359877) (lf 1409359877)) (node (lf 7315234853) (lf 15436415078) (lf 7315234853) (lf 7315234853)) (lf 647245) (lf 59930162520133)) (node (node (lf 918828892453707908) (lf 3522869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1387141674136125476) (lf 138552827412566) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 62128917192721) (lf 9150666052579048063144)) (node (node (lf 10256777031044682629126) (lf 3195235) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 95509714816837451367415836) (lf 9076798001593970114710) (lf 62129856946225)) (node (node (lf 123708011454621) (lf 1335448) (lf 123708011454621) (lf 123708011454621)) (lf 55530236715013) (lf 1826911) (lf 17114783927))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (lf 7315497029) (lf 9003074085041038983332)) (node (node (lf 7674638256168252833928) (lf 3547567) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388647) (lf 2031723) (lf 12282388647) (lf 12282388647)) (lf 132506252353681) (lf 68727060930605)) (node (node (lf 1269787) (lf 3211625) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 136903762026649) (lf 141303419347153)) (node (node (lf 125906229469349) (lf 2031768) (lf 125906229469349) (lf 125906229469349)) (lf 8412634141899923931268) (lf 69825364353055) (lf 17114833147))) (node (node (node (lf 13355901063) (lf 3211543) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622097) (lf 13422362691) (lf 35737416622097) (lf 35737416622097)) (lf 7449747535) (lf 9076870068535266394278)) (node (node (lf 29139004465157) (lf 3244363) (lf 29139004465157) (lf 29139004465157)) (lf 16711590041) (lf 14698569875) (lf 8855504637150434525356)) (node (node (lf 88521223397525) (lf 3359091) (lf 88521223397525) (lf 88521223397525)) (lf 140200551866551) (lf 1810525) (lf 2023669)) (node (node (lf 127005338443943) (lf 1376286) (lf 127005338443943) (lf 127005338443943)) (lf 127007486189767) (lf 53332690051105) (lf 9445872513900345131196))) (node (node (node (lf 110512261111941) (lf 3211559) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (lf 14966972559) (lf 136905372803303)) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (lf 12819325107) (lf 9003002017000365523092) (lf 132507192058063)) (node (node (lf 86441664369572614550765582) (lf 3359103) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1441187618913386528) (lf 123709890977949) (lf 16980582645)) (node (node (lf 8560081976655523119240) (lf 14362632278) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077006856) (lf 123709890896033) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 1204357) (lf 1204357)) (node (lf 1532077) (lf 16912769148) (lf 1532077) (lf 1532077)) (lf 128107132035271) (lf 9445746397716005126304)) (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691405331) (lf 15772319828) (lf 3691405331) (lf 3691405331)) (lf 62127843434569) (lf 128108608430249)) (node (node (lf 7822230218758660702340) (lf 3342685) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1548349) (lf 1540282755446358038) (lf 140203773452495)) (node (node (lf 35736342749201) (lf 3506559) (lf 35736342749201) (lf 35736342749201)) (lf 680003) (lf 139103322218709) (lf 16980549845))) (node (node (node (lf 4630814725) (lf 141303419248833) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 16912810108) (lf 12684992677) (lf 12684992677)) (lf 1794253) (lf 13134568226422340206628)) (node (node (lf 113809185431687) (lf 3506487) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685058213) (lf 139653010145376) (lf 12685058213) (lf 12685058213)) (lf 123709085573265) (lf 876643)) (node (node (lf 118209782145159) (lf 3391845) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472861) (lf 123709622509769) (lf 62129722499121)) (node (node (lf 319523) (lf 1245251) (lf 319523) (lf 319523)) (lf 125907840344261) (lf 69825498701911) (lf 17249018101))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 12819243183) (lf 138550679928886) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 61029808136231)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 16913465468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5839167571) (lf 110016824868412175078228012)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956079) (lf 8265118743802991411352) (lf 8892402629997261095088)) (node (node (lf 8412490009117514285188) (lf 98966515908636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630151028807) (lf 140202833862871) (lf 16846119099))) (node (node (node (lf 1188989884648439812) (lf 3490077) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11216124826914795126800) (lf 16107044931) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449862223) (lf 1908841)) (node (node (lf 10182981046450943836164) (lf 3359055) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 864791196094234776) (lf 51132995510293) (lf 62129856897103)) (node (node (lf 103914654638229) (lf 3449251) (lf 103914654638229) (lf 103914654638229)) (lf 1144019871287656622) (lf 53332555767885) (lf 2056439)) (node (node (lf 6715398561535624495238) (lf 14362001438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023109831) (lf 1585320401457348640) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 1335431) (lf 1335431)) (node (lf 1532067) (lf 1376323) (lf 1532067) (lf 1532067)) (lf 128106595131529) (lf 6913040483)) (node (node (lf 42333143965709) (lf 3178801) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550824083) (lf 139652204838996) (lf 12550824083) (lf 12550824083)) (lf 62127843418185) (lf 136904835899593)) (node (node (lf 47830836371475) (lf 3375457) (lf 47830836371475) (lf 47830836371475)) (lf 35738221977645) (lf 122610110881991) (lf 9372026984762366017742)) (node (node (lf 53330676293661) (lf 100065222246416) (lf 53330676293661) (lf 53330676293661)) (lf 1728707) (lf 139103322218653) (lf 16443416757))) (node (node (node (lf 10000375941) (lf 9482761497348356702400) (lf 10000375941) (lf 10000375941)) (node (lf 15906349229) (lf 12080472116) (lf 15906349229) (lf 15906349229)) (lf 1794243) (lf 130307766132933)) (node (node (lf 82209907429036952849072140) (lf 3350935) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (lf 114912724066449) (lf 1925347)) (node (node (lf 10268893333) (lf 3539301) (lf 10268893333) (lf 10268893333)) (lf 7084401006900703232156) (lf 119311441666201) (lf 13577312605488510795824)) (node (node (lf 1466531) (lf 14362542166) (lf 1466531) (lf 1466531)) (lf 125907571875973) (lf 69825498701855) (lf 2056315))) (node (node (node (lf 10134560903) (lf 3178761) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 117660629778496) (lf 11745419407) (lf 11745419407)) (lf 13758931085) (lf 13208364209916567142438)) (node (node (lf 10403111059) (lf 3408201) (lf 10403111059) (lf 10403111059)) (lf 16711688375) (lf 5839151123) (lf 139104396091597)) (node (node (lf 119859250946194) (lf 3309935) (lf 119859250946194) (lf 119859250946194)) (lf 69823216705567) (lf 14967087323) (lf 1007715)) (node (node (lf 30239724199943) (lf 117658213859356) (lf 30239724199943) (lf 30239724199943)) (lf 56630687948871) (lf 1008928926708973774) (lf 1711436586065559612))) (node (node (node (lf 110511187370119) (lf 3522847) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390276241) (lf 116561655005256) (lf 97318390276241) (lf 97318390276241)) (lf 14966989007) (lf 62129454227529)) (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (lf 4228358203) (lf 12544200348022960848916) (lf 69826438291535)) (node (node (lf 8117414155484147122316) (lf 3375485) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356162593) (lf 68725718556749) (lf 2056419)) (node (node (lf 11342766217) (lf 2031646) (lf 11342766217) (lf 11342766217)) (lf 7896134315035445444742) (lf 123710025212121) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094042157) (lf 14362673238) (lf 4094042157) (lf 4094042157)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 112710479126669) (lf 3424565) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834773) (lf 15772336214) (lf 33538661834773) (lf 33538661834773)) (lf 62128917192777) (lf 136905372803241)) (node (node (lf 47832447049751) (lf 3490145) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311901) (lf 9076798002144061571222) (lf 9372022478413690945710)) (node (node (lf 106113677893785) (lf 10470227996) (lf 106113677893785) (lf 106113677893785)) (lf 55530505183301) (lf 139103053652125) (lf 16712130743))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (lf 7315529805) (lf 9003074085041039229092)) (node (node (lf 7674638247921714299016) (lf 3473729) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1396146124410372118) (lf 138553901154406) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 132506252353737) (lf 62129722662989)) (node (node (lf 10805780629) (lf 3457383) (lf 10805780629) (lf 10805780629)) (lf 9298023808193998979228) (lf 123709622493337) (lf 132507192107217)) (node (node (lf 55528894275589) (lf 1245291) (lf 55528894275589) (lf 55528894275589)) (lf 125908377182341) (lf 69825364418639) (lf 8523833435))) (node (node (node (lf 11208351879) (lf 3457297) (lf 11208351879) (lf 11208351879)) (node (lf 16040452239) (lf 16644571200) (lf 16040452239) (lf 16040452239)) (lf 1695823) (lf 127008828350631)) (node (node (lf 1220629) (lf 3539273) (lf 1220629) (lf 1220629)) (lf 16711688373) (lf 14295916691) (lf 139104127590573)) (node (node (lf 51131384569877) (lf 3457393) (lf 51131384569877) (lf 51131384569877)) (lf 140200686117051) (lf 16846151899) (lf 811059)) (node (node (lf 10847144907794593103878) (lf 16644276252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 98531217785703672605851654) (lf 1144036915530088654) (lf 141304224768221))) (node (node (node (lf 110510650499205) (lf 3227941) (lf 110510650499205) (lf 110510650499205)) (node (lf 132503030800529) (lf 13422649416) (lf 132503030800529) (lf 132503030800529)) (lf 16040714439) (lf 136904835916005)) (node (node (lf 117108525703317) (lf 3359063) (lf 117108525703317) (lf 117108525703317)) (lf 12819341499) (lf 8117540287063797563540) (lf 110621361578709332567638062)) (node (node (lf 52228882882575) (lf 3473789) (lf 52228882882575) (lf 52228882882575)) (lf 1441187619047702560) (lf 105181121517887267174711324) (lf 1859763)) (node (node (lf 15637749925) (lf 1376419) (lf 15637749925) (lf 15637749925)) (lf 12101532530700077023300) (lf 123710025113761) (lf 9445881521099734106334)))) (node (node (node (node (lf 2483101701) (lf 141304224555201) (lf 2483101701) (lf 2483101701)) (node (lf 7315365933) (lf 1376363) (lf 7315365933) (lf 7315365933)) (lf 745551) (lf 59930162520101)) (node (node (lf 1171471) (lf 3359031) (lf 1171471) (lf 1171471)) (node (lf 1387141674136125460) (lf 139652339056726) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 123709085573321) (lf 8855486620552901755048)) (node (node (lf 118207768879251) (lf 3228003) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472891) (lf 123709622509781) (lf 62129856913457)) (node (node (lf 123705863905425) (lf 1376408) (lf 123705863905425) (lf 123705863905425)) (lf 55531042086981) (lf 53332690034775) (lf 16577781975))) (node (node (node (lf 1543577607) (lf 3293443) (lf 1543577607) (lf 1543577607)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (lf 7315628109) (lf 1892455)) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 12819292327) (lf 2031851) (lf 12819292327) (lf 12819292327)) (lf 8855446076609906966728) (lf 68726792429645)) (node (node (lf 17044376608787) (lf 3228009) (lf 17044376608787) (lf 17044376608787)) (lf 35738356211759) (lf 136904298930377) (lf 132507057660081)) (node (node (lf 125905424130181) (lf 16912679036) (lf 125905424130181) (lf 125905424130181)) (lf 8412670170696942895236) (lf 105785658228184424664121374) (lf 16980599003))) (node (node (node (lf 13356032135) (lf 3277079) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 14228676692) (lf 62126769446959) (lf 62126769446959)) (lf 5436465167) (lf 8781695141208057757862)) (node (node (lf 46731190509573) (lf 3260747) (lf 46731190509573) (lf 46731190509573)) (lf 12953395353) (lf 8043744303020015894674) (lf 9298240007368015970476)) (node (node (lf 103914654638235) (lf 3391859) (lf 103914654638235) (lf 103914654638235)) (lf 140200551833775) (lf 53332555817045) (lf 2056437)) (node (node (lf 127005875314855) (lf 12214255646) (lf 127005875314855) (lf 127005875314855)) (lf 113812943986823) (lf 53332689952801) (lf 9445872513900345000124))) (node (node (node (lf 92919001391241) (lf 3227943) (lf 92919001391241) (lf 92919001391241)) (node (lf 3691421747) (lf 117661971955796) (lf 3691421747) (lf 3691421747)) (lf 16040714383) (lf 132506789404873)) (node (node (lf 117108525670533) (lf 3490135) (lf 117108525670533) (lf 117108525670533)) (lf 12819325083) (lf 9003002018649834291348) (lf 132507192058031)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 12953559201) (lf 139103053766869) (lf 16712114405)) (node (node (lf 385069) (lf 15436374118) (lf 385069) (lf 385069)) (lf 114912455614661) (lf 141302345474209) (lf 9445881518900173848766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdda3ddc6a90f75 0x1412566c1830682 0x16942824acf8792 0x4640014ad1879e) (w 0x1ec43f64ad38222 0x141a56bc35315ab 0xd6c1094ad9898e 0x1d443f6435786ae)) (q (w 0x1bc03d801686b7 0x2b7640a860a95b7 0x255456fc973124d 0x1f943af87e095c3) (w 0x1e6c2e685128fc3 0x2b8e4bf88f68fcb 0x25fc44f4ae5919a 0x2ba62d78ad695cf))) (q (q (w 0x2444575c97312e1 0x5ba577c7cb15db 0x18f2578c44f0896 0x6e231cc6390ec2) (w 0xc418883310ea 0x1db43bb865c8c7b 0x2bd637287ea95e7 0x10c404e80a7016d)) (q (w 0x1dac3b887f695ef 0x1b2401b83bc95f3 0x1efc3ed84f509f2 0x53257dc4d50f0e) (w 0x53a0aec15d0192 0x53e0b6817105f6 0x1fb457ec7530569 0x21244c188a715ff)))) (q (q (q (w 0x2c0647d88ff108e 0x5a581c7590a0d 0x13d427c803701de 0x17242e18430960b) (w 0x13fc3b184f6960f 0x1f6c3b884f889ef 0x9fc15a44ff8f0e 0x1f6a585c1171613)) (q (w 0x2c3e3c38b0d8f7a 0x145a588c4c709d5 0x25fc4be4b138f36 0x142258bc96f162b) (w 0x141a58cc4c7022e 0x131c08b85bb1602 0x14543b5851a9637 0x146e2e283db0a2b))) (q (q (w 0x40c58ec3ad09f5 0x2c865758954963f 0x7a612682bf03d1 0x2c8e52b82e51419) (w 0x2c363be88031619 0x294640d881914a1 0x2944552882514b1 0x29463b387da904b)) (q (w 0x29ba592c60f0c91 0x2a2a593c53d0a8a 0x2c9e5938a7b0a76 0x26f44d585391359) (w 0x150c5394b27964e 0x150453d4a738a8a 0x26c2539ca731546 0x29cc4de89ab0a7e))))) (q (q (q (q (w 0x1ef440487de94e7 0x2cae07e84f89653 0x2cb647b897f11d5 0x2576426895d0eb5) (w 0x2c8a597c9731165 0x200c52c4b3185c6 0x206c52d4b33901e 0x2892599cb331596)) (q (w 0x2c8e5918b3105be 0x2cd650a85371431 0x243a59bc7bd0fbd 0x2cee4be8b3992fe) (w 0x1df43d64b3d8bd6 0x2d063c087ac967f 0xb645a1c2dd1449 0x2d1e40187ac968b))) (q (q (w 0x17a25a4c967112d 0x245c2f54b4b9222 0x2d3e45c8b4d9092 0x1cc25a8c3e300c1) (w 0x256447e4b5392a6 0x2b9c4494b55926e 0x2d663aa862896af 0x24445adc97311d9)) (q (w 0x26cc34789bc96bb 0x1a4c31a4b5f9356 0x2d8e59c88f696c3 0x2d9642289110bd9) (w 0x23b25b3c89f0565 0x23dc2824b6596ca 0x2d8c2824b69909a 0x21344be87ee96d7)))) (q (q (q (w 0xf843304b6d921e 0x245e48c891696df 0x2cbc44a4b719172 0x17a25bac37316e7) (w 0x2de64c38b77922e 0x26f25bdc3e10a31 0x2c8c4cf89a505c2 0x2dfe3d887e896fb)) (q (w 0xa825c0c96711dd 0x2e0e47988491136 0x2e1628287510fd1 0x2d9a5c3c1bd0c75) (w 0x2e264878b67909a 0x13d25c5cb3d0fd9 0xb945184b8d874a 0x1f725c7cb451412))) (q (q (w 0x1e3c5954b918f7a 0x2e4e1f185149657 0x1ec45cac3430fd9 0x2e662e38b92972f) (w 0x2cda5cdc97f1161 0x22c41bd4b9d900e 0x46a5cfc97d109a 0x2b9c458411b90ba)) (q (w 0x275c17289c49743 0x2e961d284f69747 0x2a7a5d3c4b70c15 0x28225d4c7910f2a) (w 0x254a5d5ca1501fa 0x2ebe4988bad92fe 0x219a5d8c6c90fc1 0x1e1c54548679092)))))) (q (q (q (q (q (w 0x242c4704bb38efa 0x2ed610184211116 0x5a5dbc0cb002d 0x11a45c24bb981e2) (w 0xf8c00b446588ca 0x2eee18387de970b 0x223610188431119 0x14125dec35b09dd)) (q (w 0x1e243ef4bbf86b6 0x1b943f74bc18656 0x16543c384f89787 0x16042c98430978b) (w 0x105c2218418978f 0x2f2e4b988949793 0x29ae5028a6b002d 0x2f3616882e51489))) (q (q (w 0x1f825e7c2d51415 0x2f4e2cb8bd18d9e 0x2f5650982e514f5 0x2f5e47989191135) (w 0x9fc5c1cb8309d9 0x14bc2a28a9a97b3 0x29ec2988a7097b7 0x25644784bdb97b6)) (q (w 0x18a42768bdd9256 0x164c07784f697bf 0xd741094be1874a 0x2f9635a89b297c7) (w 0x1fba5cdcb9b12f9 0x2d942784b9f973e 0x2fa648c88f297cf 0x1f7a5c2c38d1709)))) (q (q (q (w 0x6644f44beb8bf2 0x2fbe2e08b9297db 0x24c25f8c1990275 0xb94514493192fe) (w 0x2fd63db87ec97e7 0x18025fbc7bf0ab5 0x160c2184bf98b16 0x2ff63ac84ec97f7)) (q (w 0x2a8a445c88b0405 0x25f25ffca1905ca 0xf742184bad975a 0x1a1c20d84190896) (w 0x300e23b87169803 0x10c2602c44d0e85 0x11d4603c54f0896 0x1f6a604c6090c16))) (q (q (w 0x5242ad4c0b8eca 0xd6c283414989ba 0x30362b6815a89bb 0xb5c0f3820b0521) (w 0xdda607c1ad05c2 0x2d244ba4c119742 0x2f1e5e38b049693 0x1f3a609c96712e9)) (q (w 0x40c5dc4c159692 0x305e2b687ce9773 0xcd420d802b0559 0xe9427b8591088a) (w 0x135426b8431002e 0x154c3bd47798ef2 0xe9400b84310516 0x1de427d84f9075a))))) (q (q (q (q (w 0x3fc27b428b9772 0x5c2c983a50ef3 0x2f1c26a84d70862 0x30662c98ba49773) (w 0x13da60dc4d50862 0x2b6c1d2841b088a 0x2b6e26a84d70862 0x200437087471055)) (q (w 0x10c42a7857f0aa6 0x13e41d283ab07fe 0x2b6e1c68adb09f6 0x307607d80ed002d) (w 0xa7a56dc38d15b6 0x20409d4c1f96e6 0x96c0bf837c9843 0x13ec60384f89847))) (q (q (w 0x25ba60ecc1d180f 0x307428b4c2595ce 0x30941594c1d89a6 0x309e3d883430f9e) (w 0x30a64e0880b1375 0x30ae4d082c91345 0x30ac16a82dd1455 0x26b416a8a369457)) (q (w 0xa443eb877a9857 0x3074097811f09f2 0xd0c1594c1d89a6 0x30be4588376985b) (w 0xd0c618cc110565 0x30d631b89b29867 0x266261bc6b30d6a 0x25c442288b3159a)))) (q (q (q (w 0x26ec2b68c370fa6 0x2704401880b137e 0x63c188827f1866 0x7ac4cb89a31342) (w 0x267c5e381df05b6 0x134c0e681ad1372 0x25c261cc78116fa 0x30f61bb8c3b965e)) (q (w 0x13e261fc313184d 0x2402620c77b0fae 0x310e454850d1096 0x17c0d683dd15b5) (w 0xdf256dc6590ca6 0x9940c880d7183e 0x31161d5863a983f 0x10c400b844d0ef1))) (q (q (w 0x165426a84d70fc6 0x26fc4cb87c1178e 0x26e418383130622 0x311e169899e8ef3) (w 0x26ea624c84b12f5 0x12b44c584f7183e 0xe9420d84af088a 0x2f1c0808c1a983f)) (q (w 0x79c102820b0516 0x306e60a829c8517 0x2df44cf81ef183d 0x268413f85390636) (w 0x312e0c78c32983f 0x200c4d289c10622 0x9fc60f89bf1036 0x270260fc9a1039a))))))) (q (q (q (q (q (q (w 0x313e2d38c4d9002 0xb5c16d82c90515 0xa2e3c08539035a 0x307c628cc471345) (w 0x307e3c085390f5a 0x1414629c759053d 0x213442388f7112e 0x169c3e7896f12ea)) (q (w 0x270418d856d01ae 0x154c3e189bf09f2 0x315626a87af0f7e 0x270440083391861) (w 0xc6c5be818f184e 0x13e42ae857f137e 0x268429c89b9180e 0x13543c0877b04fa))) (q (q (w 0x153c6198c4c980f 0xbf43bc84f5031e 0x303c14883ad134a 0x268c60380cb002e) (w 0x31543bd827d057a 0x268460f843109aa 0x26bc5dc89970516 0xe341f083dd0a72)) (q (w 0x7340d687930786 0x195c32c865300be 0x2702145c7811372 0x206c40189a51896) (w 0x13e401b8bb68ef3 0x268c3bc859909ea 0x17643bd827d057a 0x5443c081cd035a)))) (q (q (q (w 0x141419c8c4e857b 0x2ede44f88f70566 0x6cc3d88c371851 0x25bc14e87cf0fa6) (w 0x15b45db884d1126 0x9fc3d68779137e 0xaf42628c471346 0x17c0e683c3071a)) (q (w 0x26fa15ec7810f5a 0xc4418d89a51036 0x6cc44a82a48ef3 0xef44888637108a) (w 0x169c24b80370bd6 0x26ec06b84f5031e 0x1f543eb89a51382 0x206c40188171882))) (q (q (w 0x1e043d687791356 0x26623eac7730ee2 0x2ede28287d78b52 0x23dc44b829f0eb2) (w 0x25bc4ba884d108e 0x15b427c87cf01ae 0x1ebc3ea89bf0b32 0x10ac23a82bd0ee2)) (q (w 0xf0c1c6850107de 0x1de40a8805f0bb2 0x30e215ec7810f5a 0xe3415e89af07ce) (w 0xa2c32b865900be 0x194c3c987810f5a 0x30e41f742bd9342 0x17c1c682bd0846))))) (q (q (q (q (w 0x1e4c3d6828b0cae 0x266215ec7810ca6 0x227c15987798682 0xc4c3e7896f109a) (w 0x7344d1827f16fa 0x1f564d089bf0f5e 0x1f525dcc1891331 0x2c142ae8595188e)) (q (w 0x17c0d6838d0ee2 0x1f5615e89970f02 0xe341f784d3178d 0x2efa582c05f035a) (w 0x211c424898311fe 0x169c15988a3114e 0x2ec4c54bbf8686 0xdd41bb826502fe))) (q (q (w 0xacc44f884d1162 0x26fc4dd83390626 0x2704401880b1002 0x7b44d1827f177e) (w 0x2df44cf81ef03be 0x11b41f38475135e 0x265c3ea8b0508f2 0x7341e189a1057a)) (q (w 0x1eb414589b90cb2 0xaf632987930f02 0x260c3eac96711f5 0x2e545e3c505160b) (w 0x169c5df87530eb2 0x301e16d899e977f 0xd241bd42bd857a 0x259c4684c0f8312)))) (q (q (q (w 0xfec60fc91311a3 0x2efc6284c318bd6 0x1f32620c1cd1873 0x30dc624c8a91892) (w 0xc4c13f89bb0566 0x7b40f589a10e96 0x26fc4d181e705b6 0x1ef419c82bf049a)) (q (w 0x27043fb87ff0f5e 0x7340d687931882 0x31063de87f6986f 0x228e4c189671145) (w 0x2662625c7ed0566 0x30dc5be4c4d822e 0x259441c4c378f56 0x31560018887189f))) (q (q (w 0x26ca5f2c63517c9 0x2ba44cc4c578c6a 0x18ec11586de98b3 0xca41094c5b8c6a) (w 0x313c46e43218642 0x178a194c4210006 0x25c43e74aef95de 0x2bb43e74c4f908a)) (q (w 0x2ce659c889e98bb 0x268c62fc1df133d 0x318e13f829c98c3 0x189a632c96511b9) (w 0x11d461b4c678e9e 0x148c4d783ef08da 0xe343c0828b057a 0x1964329805f0786)))))) (q (q (q (q (q (w 0x1ad4614428b8cae 0xaf63e787d30f62 0x2704614c5a70a09 0xaf418989a5101e) (w 0x213442388f712ea 0xe6427488eb11de 0x26fc4d089b30ad2 0x131c3be87830efe)) (q (w 0xe643598c56986f 0x25bc27487cb0726 0x141447b884d11d6 0x15a426385a70f62) (w 0x262c0c885ec98af 0x89442280b71222 0x13a431b88ed0dbe 0xeec019802d0072))) (q (q (w 0x15a44dc8c5b0726 0x233a634c9ad137e 0xfdc635c8ed12e6 0x26cc1cc866f09d2) (w 0x26944dd849718d2 0x315c4e0880f1016 0xfd41c689bf0ad2 0xf0c4d68c37098e)) (q (w 0x269461c89c0986f 0x11b461b881b1006 0x14041f7842308f2 0x17c0e683c3071a) (w 0xfd414586570ca6 0x30e62d78998986f 0xd0c5dc8b890bd6 0x9f44cf81df1346)))) (q (q (q (w 0x10c426c87bf0ef6 0x195c0e68793071a 0x30dc4d783e71372 0x270440d89a50efa) (w 0x205c4dd84971006 0x2e2636a863484fb 0x315e1c983991366 0x26cc634c6d50c6d)) (q (w 0x213446683f70cde 0xd0c13f82b3113e 0xb6c0f589a31342 0x7341e1899f03be) (w 0x31b63be86570ca6 0xaca637c7570565 0x315c6364c7184fe 0x26b432b865304fa))) (q (q (w 0x206c4d2877d0516 0x26ec24b88031382 0xcb4109427d902e 0x165c5fd4c578646) (w 0x93e12780ac97f7 0x2e2a636cb3b0fd9 0x21025c5c3490b5e 0x2e1c4d948419086)) (q (w 0x1dea421c3930732 0x81c41582910f86 0x27025c3c6df05c2 0x208c40589a5187e) (w 0x1c5c34c3f84fe 0x10c462d84d90776 0x7ac31d4b8785b6 0xe345c3844d18e7))))) (q (q (q (q (w 0x18da5c3c1ad0bb2 0x268461f8b8703d6 0x15a44dc81cd05b6 0x2e1e4d189ad137e) (w 0x30fc63ac2db1341 0x2e1c4d9866f1376 0x26fc2b483f5039a 0x26ea63bc9a3135a)) (q (w 0x26844d98c3f0cde 0x26ca63cc7830efe 0x31ce1c9839918e6 0x15a40e68c7918ed) (w 0x31de4d189ad137e 0x1f2c35a8b871365 0x23b44b884e90ea2 0x31cc1fb88cf108a))) (q (q (w 0x15a41fa83c31376 0xaca5c3c9ad137e 0x227c47684e90eb2 0x2334467884d108a) (w 0x26841a1884307ee 0x202c61f89a51382 0x7341e18b871046 0x268c4d689bf0ad2)) (q (w 0x13a43aa8624970f 0x249e42288ed124e 0x26ec1fb86b5119e 0x26844d98c3f0732) (w 0x31dc5c387830efe 0x26fc2b481cd0786 0xde25c3c9a3135a 0x411d80e5062e)))) (q (q (q (w 0x21744a5811d0dea 0x236c419883710b2 0x132c21082bb11b2 0x13c42d085df0eb2) (w 0x2ba456a87eb09d2 0x227c4be88b311de 0x25d44268845108e 0x1acc3e5896f12e2)) (q (w 0xd0c3d887831086 0x26944e089a10e8e 0x208c4058c3f04ee 0x125c24c89bb1316) (w 0x2e1c241848d090a 0x1e4c31f81df1346 0x195c32c8653039a 0x26bc1f389a7136e))) (q (q (w 0xa2c4d689bf0ad2 0xabc1898a2a8003 0x1f1c146877a86f3 0x44cf428d89b2) (w 0x25ba000cc3704fa 0xaf4282827d95c6 0x26944e083130b4e 0x2eda2efc8231016)) (q (w 0xaf44b7884d11ee 0x26cc2b489a50626 0x26fc3c189a10efe 0x1f2a15ec4c70efa) (w 0x169c3d8850504fa 0x1ad415e880f1382 0x26cc2b485df1376 0x1e0c3bf89bf1342)))))))) (q (q (q (q (q (q (q (w 0x1fa213ec4c70efa 0x260c2f187cb0e36 0x2134423890f12de 0x15a428288f711f6) (w 0x27044df85a70f62 0xaf6263880f1036 0x23fa2efc6b317c9 0x20de453880f9232)) (q (w 0xdb44d182b30a0a 0x1f2c3e9875306f2 0x13a42f383930bbe 0xf0c475890f12de) (w 0x131c5b48569098e 0xf0c15e89a504fa 0xe7c62d89b284fb 0x20ec46e84210866))) (q (q (w 0x268c2848ad31072 0x13ac1c9802518be 0x211c47b88ef09d2 0xf0c4b78975109a) (w 0x266c4dc86570ca6 0x15a426389a7136e 0x169414589ad137e 0x26ac1f089af0b3e)) (q (w 0x26fc3eb827c86f3 0x26ec32b8653039a 0x44d583e1135e 0x2efa13ec28b135a) (w 0x200c4e08c610786 0x26ec15e89a504fa 0x26ac1f089af039a 0xf0c14589ad0002)))) (q (q (q (w 0x1f3c1b68ad484fb 0x243c4b789830bce 0x23dc47d884d108e 0x1ec42b482bd8a0a) (w 0x26944e089bf0b4e 0x9f4411880b102e 0x26ac1f089af098e 0xa2c4d683c30002)) (q (w 0x1ec426382bc8003 0xd0c638427d8ad2 0xdb631d89b2857b 0x1dea411cc071341) (w 0x38427548438f7e 0x1b6c109485d8ad6 0x1f7c3df87c10862 0x23ee5fd8c570fc2))) (q (q (w 0x9fc15983531331 0x6b447d81e31346 0x26ea569c9b9039a 0x1f2c35985df0e86) (w 0x2b4c4df85690f62 0x151c1ee8401080a 0x17643c9838d0f5a 0x432b86590ca6)) (q (w 0x2124453896f0a02 0x23ac42e899711fe 0x169c28288f7109a 0xa2c4d684c70786) (w 0xa5c30e875a8bbf 0x1f3c3e584eb09d2 0x26fc4d985690f62 0x23ac2ef877d0efe))))) (q (q (q (q (w 0x257c47b884d12de 0x169c28288f9108a 0xa2c4d684c70786 0x28ac5df89a4852f) (w 0xf0c14b89a105ae 0xe641b64297839a 0x265a1b6c4e90726 0xc4c18889bf11f6)) (q (w 0x15a461345df9372 0x63c4cb88fb137e 0xb9c0ee85df1866 0x26e40e681ad06d2) (w 0x177e13f82af0526 0x2df230ec7b10f9d 0x26bc1f3838d0bbe 0x27044118001052e))) (q (q (w 0x17b22efc28b135a 0x177c630482395da 0x7346138c608bbf 0x23bc27487590626) (w 0xc4c3e78975108e 0x31644d148fb8f62 0x21344be899f03be 0x177c3be89bf12de)) (q (w 0xb3c0f3497d9382 0x26ec3a2824504ea 0x6b43e586b30d6a 0x1964329805f12fa) (w 0x23ec4d287b10002 0x26bc1f089ab0732 0x1dfc4d98569052e 0x1df44df87831342)))) (q (q (q (w 0xa2c4d689c10bbe 0xc4c0c48c2e84eb 0xacc44f8b7d109a 0xce44cc82bf1346) (w 0x1d7c3c187f91342 0x25bc3e74297839a 0x2df44d0884d0626 0x79c15982db113e)) (q (w 0xce412682bf1346 0xa5c3d6850f0ffe 0x1d443ac84c7135e 0x15a402f81cd035a) (w 0x211c477836c8bbf 0x1fdc3d787cf12ea 0xdb61f0850f1356 0x213447b83790a09))) (q (q (w 0x26ec35a87d312de 0x101431d874b1366 0x26bc2a383f50802 0x2df44d0831306da) (w 0xf0c16d81eb03da 0x15a43e486570bb2 0xa2c4d682750bbe 0x194c3c987ad0cb2)) (q (w 0x31c21b6c99f0002 0x141447f8849114e 0x9fc14b43798672 0x1e0c4d081df1346) (w 0x413a879306da 0x2dc41bb42978cb2 0xa5c4cf436d8bce 0x131c1bc8c74852f)))))) (q (q (q (q (q (w 0x9344d789a303ce 0x1fe428782bf0b3a 0x1df43de87ad0fee 0x17c0e681ad0786) (w 0x100414b89be8803 0xa2c4d6800104ea 0x632c86530f26 0x31c213acb6b0bcd)) (q (w 0x23ac426889f0672 0xa5e3bf87ac8517 0x1412200c2e1142d 0x30f43e74405898e) (w 0x227e5b983768bbf 0x1b4c21848fb853e 0xe343a5874508da 0x25f662e85e68da7))) (q (q (w 0x28ae3a582250e85 0x1eb2569cb630bcd 0x1fe42878ae98ebe 0x148c3d64b698ffe) (w 0x20dc2854b6b8f02 0x1d0c51586e0970f 0x9140f681e69457 0x2ede3e28212848b)) (q (w 0xdf45f2cc3b0f99 0x20dc15b4bfb8626 0x30de35e87cc980f 0x1f3246ac91911a9) (w 0x16a44f94c3f8e3a 0x317e24e85ea98b3 0x25d2630c39909d1 0x1d442754c739702)))) (q (q (q (w 0x21244ba88f30f9e 0x212644b889b108e 0x20e641d88390005 0x1d6442388ef09d5) (w 0x21243e7829f12ea 0x211e3bf86349077 0x1d143a584470dc1 0x23be5df8a16912f)) (q (w 0x1f2a479c0390389 0x212c4544bbf887a 0x84a63ac2b31153 0x212c44e4c7783ba) (w 0x315662a820298f3 0xa7a63dcc1f0bd9 0x31fe3a98c7d9092 0x13aa443c8870405))) (q (q (w 0x1d3c3124c8198e6 0x237646e84209907 0x1f3a642cc3b0fa5 0x23b44b884e90ea2) (w 0x25644ab4c87908a 0xfda644c91512af 0x19bc645c5ed183e 0xfda646c4970732)) (q (w 0x2aba647c3990cde 0x2b0a648caad1006 0x2b12561c8031016 0x2b0e5618acb102e) (w 0xd82562cb671199 0x15ac5f34b67840e 0x325656f88ce9927 0x22ec399884b12b5))))) (q (q (q (q (w 0x325e2d789dc9097 0xa42469c95911a5 0xd0c56240d381a6 0x2b1624b8c8f04fe) (w 0x2e5264ccc6b09d9 0x2440b84c9b8ea6 0x327e36b8636993b 0x13a2650c7530fd9)) (q (w 0x20c40014ca38ace 0x2b8c44948319066 0x301e60385089067 0x142a13ec5a704f9) (w 0x1ac45db4ca58216 0x213447b8508976f 0x30a2426c4eb11d6 0x285a569c5a715a6))) (q (q (w 0x1ef43fc4ca785b6 0x9160d682449953 0x23b2655c4c71851 0x14e41f748ed965e) (w 0x35c2ae84f8965f 0x32be1a489de995b 0x177a658c3b70c75 0x31c2659c7b10686)) (q (w 0x1d4c3e74c119822 0x22544b88cb5853e 0x22cc1bb4845908a 0x25c61898c10912b) (w 0x30462858b630bd5 0x28a265bc3b709ed 0x2cba65cca170b4e 0x1e041c687ad16d6)))) (q (q (q (w 0x32ee3a9829e965f 0x32f64bc889b1969 0x2cc05d8097097d 0x2dc42f64cbf832a) (w 0x33065c7800096e3 0x323a661c4971821 0x6244ee4cc5919a 0x332616a8000998f)) (q (w 0x1b5463488f30c69 0x7141dd863a91e7 0x1efc3bd8291000e 0x12fa665c8f30862) (w 0x333605d80b30892 0x23cc66584d90861 0x28a45628a1a91e7 0x2f545058a0d1446))) (q (q (w 0x83460e88f3142a 0x200c0f382050416 0x1eb417282e3102e 0x6b40e6853107ce) (w 0x17c1c683c30f26 0xa4c00086570ca6 0x282a479ccc91982 0xb9400048ef91de)) (q (w 0x2f5640b874a958b 0xf0c0e68ac511dd 0x13e260ec8f31992 0xd4c58d4ccb8b2a) (w 0x460e8b30999f 0x200c5628a28983b 0x2b146208bf2958b 0x23cc1f78475183a))))))) (q (q (q (q (q (q (w 0x196402f838d0f26 0xf0c47748f38002 0x1eb417288031452 0xf8432987930a8a) (w 0x7340008cc911e6 0xadc08b89e091df 0x32ac47f8919114e 0x293c5198a4d04fe)) (q (w 0x93456d8a2911de 0x200c0f38205041a 0x1eb417282e3048a 0x73447983e10a8a) (w 0x17c1e18793035a 0x330400085d90ca6 0xb94513420d9992 0x83610688ef8002))) (q (q (w 0x131c2b58b6510b9 0x8343be88ee91e7 0xc6c0708c7c841b 0x28ce1a08c7091df) (w 0x1f2a44fc89f0539 0x15141f74ac58d6a 0x3076269851695b7 0x31f635e83190f99)) (q (w 0xcc25b1cb630bc5 0xb540f34cab85f6 0x20dc2844cc985ca 0x215dc2bb19a3) (w 0xb944ee4cd39662 0x6244b84cd58002 0x8340e68cd50682 0xb94505420d99a6)))) (q (q (q (w 0x6000820d05aa 0x3302106c11713c9 0x25e456240018002 0x31662d38c589983) (w 0xcce1998207066d 0xcde3f48bad0e59 0x1eb2669c53d1681 0x1ffc3af847515b6)) (q (w 0x2b6e1c68b690ff2 0x2fcc56d824d1991 0x286256dc05f035a 0x11d43d683ef0a7e) (w 0x2da43fc87ff0ebe 0x6b40f3824d16d3 0x31c2664c05f071a 0x268c4d083131892))) (q (q (w 0x312266ac6b51893 0x33544d986370d66 0x11d43ff8339134a 0xe344d8853f07de) (w 0x1b4c4dd89bf0f5a 0x1ebc3e187bd176e 0x6b40e686b10ebe 0x1df44df4c4980be)) (q (w 0x13b4476837a99ab 0x290c4c784c704ca 0x131c1bc48ed946e 0xde619c88ed135a) (w 0x994276875117f5 0x28e44c8828b0d6a 0x26841bc8a7f1532 0x1dfc4d289b319aa))))) (q (q (q (q (w 0xde65ab829e8517 0x23b61bd8ba10571 0x2dc06a80d70515 0xea4227817f002e) (w 0x300420d860b0726 0xbfc44b8b070956 0x1df43bf82070422 0xd8405687630eca)) (q (w 0x14fc2e187ad025a 0x1fe41e181ad039a 0x11d41f78b2f0b3a 0x7bc0f58c490fee) (w 0x332416d81dd05c2 0x194c32b8001048a 0x17c1c686590f26 0x1fda096c0011362))) (q (q (w 0x26c42e3852915d2 0x19643298793025a 0xafc5b4412d8002 0xe343c9812d03be) (w 0x432c865300be 0x194c32c8adb1382 0x2fcc4e0412d8f26 0x9161c984f68423)) (q (w 0x13a2145c46d0c05 0xe643e982bf98e6 0x194e26984fa85ff 0x23ba32bcbff1361) (w 0x432b46598ae2 0x4b60968211101a 0xdda3b2c97f1249 0xd243f6489782fe)))) (q (q (q (w 0x15c441d48ef8b76 0x1d5c313498f8636 0x259c44e89290542 0x22764bd8975117a) (w 0x15c45888c730f9d 0x1d1256dc31b01c2 0x1fc2574c74b088e 0x19223f8c6490e9e)) (q (w 0x1fa2583c5090eaa 0x15c42754b578dca 0x5040a18bb496d3 0x2fce5d687308287) (w 0x104c20b84b70d39 0x259c4c1469d8a4e 0x814103836497ff 0x19dc309866086cb))) (q (q (w 0x1c241094c018f26 0x304e60989289893 0x33563158cc98f9a 0x144a66bc5c50a25) (w 0x146266cc4d90b82 0x1e8c0928cdb89b6 0x337e347841899bb 0x1c52640cc810f9d)) (q (w 0x1bc45da4ce188ee 0x1d543264ce38dde 0x339e57283f899cb 0x2132674c6130cb9) (w 0x1cb2426c4c70792 0x24e43264ceb95c2 0x23fe47f87571232 0xaea676c74f0c91)))))) (q (q (q (q (q (w 0x182a15dc50911fe 0x1f4247fc58b0956 0xe7c35f84ef18e6 0x24a64b389288fa3) (w 0x24d25eecbdd0c49 0x256449b4bff97fe 0x12942e28608926f 0x12c42c6860a99df)) (q (w 0x17042be860499e3 0x286050814299e7 0x335267ac6b50f99 0x24aa66ac3990d6a) (w 0x3394284492b92b2 0x33e628f8c1c99ef 0x934162805b03cd 0xb1636487dc849b))) (q (q (w 0x33ee54284c71525 0x1424314876511ed 0x1d9630783c90732 0x13ea47bc0530cc1) (w 0x26043f54cfd81fa 0x34063b787f899ff 0x1d2a681c4470c15 0x272682c68b096e)) (q (w 0x21040014d0788a6 0x56c04681429083 0x1452046c18102b2 0x171c28a41438b82) (w 0xd7e1af8be29a13 0x2c4a5f1c60f0c95 0x22f445d4d0b8b8e 0x343624d87329177)))) (q (q (q (w 0x1932687c4bd0179 0x141a688c3c90c1e 0x1ec42dd88ef160a 0x34565db87f89a27) (w 0x345e25b867f0831 0x24d268ccbff0fdd 0x161c27c493592ce 0xc9418f82129a37)) (q (w 0x2da60708b68863f 0x1f6a437c8bd10dd 0xf9468b48bd8c5e 0x34763d888ee9a2f) (w 0x1ffc3fd8703176d 0x108463288c0976f 0x1ad435d88c18746 0x1ff43b387fe98cb))) (q (q (w 0x15e02b824e8ffb 0xa42126c1ad0499 0x1ab438b424f835e 0x1c3e356870e8523) (w 0x1c4a1f9c38d07e5 0x1ab438847138d5a 0xfc61c683f08e23 0xfba30ac3910c29)) (q (w 0xe2c1dc43ef871a 0x137e1c784de8773 0xeea1e0c38b0781 0xe2c1de43bb8716) (w 0xefe1c583be877b 0x79a28dc5270a35 0x1ab438a41e7835a 0x1b7635586dc8e2b))))) (q (q (q (q (w 0x1b8236fc6ab0dbd 0x6ac0e346ab8d56 0x7160d581c4838f 0x72a0e4c1ab0391) (w 0x6b40f441cb8356 0x1b863568c0283d3 0x34a38bc79516d5 0x1ab467040d38606)) (q (w 0x1b1e35186c68607 0x1b0a362c6a30d89 0x69c0ea46c38d46 0x69e0d381d683ab) (w 0xe8a0ebc38709a1 0xe141ea43a38706 0xf661c283d887ab 0x1bda1ebc38507ad))) (q (q (w 0x1a9437c44d18d4a 0x1bd635286f48def 0x6e2308c6a70c21 0x149c5cc41b9834a) (w 0x1ffe3c28c688df3 0x327a5b5c78b1889 0x1e2c6584b998f0a 0x31163c78cfc9807)) (q (w 0x3022634c66b1a21 0x8243694c098716 0x1b4e070898e8413 0x2bea3e8c56f0fa1) (w 0x16dc232498f885e 0x2bee3378cd488cb 0x338a632c6a318c9 0x4457b4c9f8d4a)))) (q (q (q (w 0x6960d2863c95ef 0xa31ec83f0005 0x20f40014835906a 0x20f644182028007) (w 0x80a41fc8850405 0x22ac17a42039112 0x220e46c842085eb 0x1082442c8db0841)) (q (w 0x2384210488991be 0x108647184209157 0x11aa220c8e50881 0x23a40eb446b91ce) (w 0x236648f861083af 0x184246dc9230c21 0x248430848df923a 0x23864af875a8c23))) (q (q (w 0x1d6a471c9610eb5 0x25b43dd475b92c6 0x21a64bf88688f77 0xbd2235c97f08d5) (w 0x25cc22042f592e6 0x23864b988e08883 0x238a42bc95910ad 0x246443648e392ce)) (q (w 0x20f64b4883c90db 0x20d2441c9691105 0x25ac41f483592d6 0x22164b58884907f) (w 0x21da46fc96b11bd 0x259443f487792ca 0x231e4b288c690ff 0x2362472c965127d))))))))) (q (q (q (q (q (q (q (q (w 0x253446148d992ca 0xe4a680029187 0x2222101c94d0405 0x242c4294889929a) (w 0x216e485885a90a7 0x2322431c90b10c5 0x242c31e48c99216 0x22ae48588aa8c7b)) (q (w 0x219243dc8af10f5 0x22bc42a4865915e 0x10a6214801690ab 0x5a1c7c38f002d) (w 0xe3400b438b8716 0xe461c88016871b 0x5a212c425002d 0x284400b442f885e))) (q (q (w 0x239e52f8016915f 0x5a474ca6d002d 0x299400b490b94c2 0x5e4d480169233) (w 0x10c200ac0150861 0x2c218491d93f2 0x4600884308017 0x1852218ca011239)) (q (w 0x6bc06946158362 0xe460d8839081a7 0x184246dc1a911b5 0x6a446f46118352) (w 0x6a60d488d891bf 0x239a457c9f7115d 0x281c47448d993f6 0x23a64fe890a91cf)))) (q (q (q (w 0x5a485c9ff1231 0x109c4c74017933a 0x24760c48b8a9233 0x2bda48fc38318c9) (w 0x19ac3b24921800a 0x2c2c5d083728ecb 0x1bc68b49238682 0xc4418989d8927f)) (q (w 0xa0c1408c54929b 0x1a2c1d5841a92b3 0x54535495f896e 0x258655f800b0022) (w 0x258e1a081170569 0x26244b2c8a90569 0x170c2e4801092cf 0x25ae11787de92d3))) (q (q (w 0x11343b8896d8dba 0x1e1c27c84f712e7 0x22ba4bfc58709fe 0x34324c7c0ed01f6) (w 0x10624d4c2650d6a 0xd824fcc4b70d32 0x1ef462087fb04aa 0x133c1e5883893f7)) (q (w 0x11024fec5070a16 0x15cc1cb808f0922 0x16cc45544418d7e 0xd0452444918b72) (w 0x9fc4b14a018692 0xc4c18b89c6940f 0x25b64b687da938f 0x1724508c4a50c01))))) (q (q (q (q (w 0x13d4226896c94bf 0x1e1c58787bd14c3 0x2840be4a658b0e 0x2860be80a302f2) (w 0x2c2a051c3111245 0xd041bcc27f06f2 0x29b65808ad89247 0x2f257bc3111599)) (q (w 0x13241944b8b8906 0x125c1fe43298996 0x319663d83fc98ab 0x2f2c5ad8bfd053d) (w 0x20ee63f883a98f7 0x2fd263fc7bd0ff5 0x124c2104bf58b42 0x1adc3954cb18912))) (q (q (w 0x33863b8851899ab 0x1fda671c5a30bcd 0x179a67ec6e30b3a 0x157c2d08bf51676) (w 0xa1e14382b49a1b 0x31fa688c55f09d1 0x157c6714d178f36 0x347e22886dc99c7)) (q (w 0x2d6c58a835b09d5 0x34862f38911121e 0x22b2691c5cb12c1 0x272101c31d0406) (w 0x16bc3f7431d889e 0xf7c20948ad86a6 0x349e22887de9a4b 0x2e32694c3db0fc9)))) (q (q (q (w 0x1b943244d2b8b22 0x159c5da4d2d8c1e 0x1fb42f186eb0f72 0x2f2697cbf50fde) (w 0x24403b800b0946 0x34ce2d789ee9a63 0x243c4548b1515fd 0x1ec467a4aff9236)) (q (w 0x34de35487ca9a6b 0x2c7a69cc7b50f9d 0x8ec3f54b1f8f1e 0x8ec3f74d3b846e) (w 0x25143624d3d846e 0x310269fc6a31106 0x201468b4d41900a 0x34de3518d369a87))) (q (q (w 0x34e210bc2170fa5 0x1243264d458616 0x183c3124d47808e 0x352e0a2817a9a93) (w 0x18ae21d843f0c55 0x353615687730fbd 0x353e19e87b90fd9 0x35326a8c43f0c49)) (q (w 0xf8432d4d4d8f12 0x351a6a9c6fb0cfe 0x12ec20a4d558c1e 0x356635987da9aaf) (w 0xe2a6adcc830f99 0x8e46a54d5d8072 0x85e10d82169a97 0x357e269852116f5)))))) (q (q (q (q (q (w 0x14526aec1ab1ab9 0xdea6b0c3c30b3a 0x1a9c3124345868a 0x1ee43f54d638d46) (w 0x13ec22585989acb 0x35a63808c409acf 0xe326b5c805166d 0x251c3614d6d802a)) (q (w 0x78c32e4d6f9156 0x444744d718dfe 0x23a654b80150016 0x2a5e2f58c1f07f9) (w 0x1e8c1f181270a31 0x307e6a78bb4824f 0x25826a7c4c909d1 0x1f8a6b9c5970b06))) (q (q (w 0x326c15a4d758f82 0x345264dcae7162a 0x204c139826d06ae 0x9ce58a87ec84db) (w 0x84a68acc130c49 0x1f04330865b04a2 0x1f843ef86d10ede 0x19fc1f084189aef)) (q (w 0x128425689609af3 0x13ec22583bc9af7 0x30f430e4d7d89f2 0x35fe37f8662987b) (w 0x16bc6c0c7b112f9 0x36160088d5c9b07 0x112c6c3c00b0779 0x19726c4c4f909f6)))) (q (q (q (w 0x202c37d87f70ede 0x1dbc32d4d8b8cfa 0x362c37d80010fee 0x24ea6c5c80b0cfa) (w 0xc5c2ef4d8d9152 0x2f941bb45df8ada 0x16ac2d088aa97cb 0x16ac2d088dc9b1f)) (q (w 0x34462648d109b23 0x364e269852309f1 0x1fba6cac80b0e2d 0x200c5c84d979312) (w 0x366623684be9723 0x19826cdc56d0bcd 0x291a28ec51d0eea 0x1ad44934d9d8ad2))) (q (q (w 0xf8c6b649278ad2 0x2b9c15a4d6d87b6 0x32141be4d9f9162 0x1452642c3150d7a) (w 0xf0420b4da187c2 0xd0c64d4da39792 0x196c12881e69937 0x2bfc2f541e78cc2)) (q (w 0x2d742784da58216 0x10645e484c29b4f 0x130c23784188987 0x185635786148987) (w 0x1abe20c802d0821 0x13ea6d4c3c10821 0x2d742754dab81e2 0x9543894dad8bce))))) (q (q (q (q (w 0x345e68b8c411b5f 0x104a693cd271721 0x136c1c74db1809e 0x179c59d87e89b67) (w 0x36de1e084129b6b 0x2c3a6dcc7011455 0x2e7a6ddc6cf0b22 0x1eb26dec5af0692)) (q (w 0x1c526dfc7911016 0x11842f54dc188e2 0xd126e1c48507ee 0xd044f7425d84ba) (w 0xe5c35f8624868b 0x37162d689ee8d7f 0xf526e3c44d0779 0x7441594dc98096))) (q (q (w 0x74c15b4dcb867e 0x373e56689ee9b9b 0x374622e84590c91 0x2972268c94b09a1) (w 0x252e1c2838307ee 0x144a6e9c5ad0bd5 0x19fc32d4dd58b96 0x1e6c6a94dd78df6)) (q (w 0x196c096865c9aa7 0x1f32096c7910fce 0x11dc1f84dd98626 0x178a328c6511bb7) (w 0x16a44ee4ddd892e 0x37861d581c69bbf 0x26026f1c49f0c11 0x1ec419b4de591c2)))) (q (q (q (w 0x2bac67a43378dca 0x82c1b34de79302 0x11d41f9436386c6 0x37a63c084fa86cf) (w 0x32a26f5c06f115d 0x17cc5f54ded8f3a 0x37be40e87da97d7 0x1f6a6f8c58709ed)) (q (w 0x18bc4b64df38d92 0x37de4ab87309beb 0x9b63cc86fb04d9 0x23da6fcc6510fed) (w 0x1b2c3a648f780a2 0x37f607089c49bf7 0x141a6ffc4991319 0x380e4878e0195c6))) (q (q (w 0x141a576caed0bd1 0x34543e94e058ea2 0x179a68ac3130d6a 0x48c5054e039c06) (w 0x382609185169c0f 0x382e3d88c4f1301 0x38362b6831b15aa 0x1cca707c8091951)) (q (w 0x1bc1c74e11893a 0x16a41e48c109c27 0x11d41f84e15892e 0x136c28c8e178a2e) (w 0xf1c3244e198f2a 0x16bc5e14e1b8dce 0x1d447014e1d8692 0xeb46f04e1f92fa))))))) (q (q (q (q (q (q (w 0x208e41187d29bc3 0x23ca672cce5159d 0x3cc45748f3831e 0x432e4e2181d2) (w 0x16a42f540018cb6 0x184c4234e238312 0x134c28c4e258cee 0x38a62968a129c4f)) (q (w 0x378629c8de109ed 0x38ae08180f1115d 0x247448787511c01 0x125c3994e018bd6) (w 0xc9c2ca8b289c5b 0x31b663685e69c5f 0x1e4c33b86130001 0x34fe10e8d3e9c63))) (q (q (w 0x1bac1e2846508d5 0x1922232cb1515c6 0x2eb4395446b96aa 0x13d25aac6e516ae) (w 0x1e4463f4e3389a6 0x38de1d584f49c6b 0x24c45834e398a66 0x161c3f04b0795c6)) (q (w 0x38f625b874c9c77 0x13b271fcbff0fd5 0x167456c4e4197ba 0x39161cc84f09c87) (w 0x391e30786690c4d 0x85e18a821706f9 0xe0630083810c05 0x1822724c5c5093e)))) (q (q (q (w 0x39362938e4b896e 0x393e3bf86130ef5 0xa7a728c2e5141d 0xdc27c4e5384fe) (w 0x395e3c08e5589ea 0x39662d383431601 0x1faa4d3ce51134d 0x25bc61fc375187e)) (q (w 0x23844ae88b31302 0xe241c3827f0626 0xa7a728c3430f62 0x149c3004e5b97ae) (w 0xeb427b4e5d896e 0xf7432d4e5f81fe 0x1fda730c7990e0e 0xa2a731c7990df6))) (q (q (w 0x2640a7428b8b8a 0x171424f86028133 0x399e5ad84e89ccb 0xa7a734c3af0825) (w 0x1e7c28c4e6b81c2 0x39be11581c49cdb 0x2dea738c3270fc1 0xc9c3ef4b7b8f3e)) (q (w 0x39d631984fc9ce7 0x105a73bc3ab09f5 0x16543f14e7987c2 0x1abc6d44e7b8f0e) (w 0x39f643b81b89b53 0x346a73fc9651201 0x31e414f4e818f0e 0x1c8639087ee9d07))))) (q (q (q (q (w 0x18224d3c9a714d1 0x31e44974e85894e 0x145c23a85189d0f 0x1e5429185169d13) (w 0x3a3634a8dbe9d17 0x38d2747c5911b25 0x1e4c3d64e359006 0x3a3e3be8e8e9d23)) (q (w 0x3a4e3be85351a35 0x3a5627c844b09f5 0x1f926b3cd6709f1 0x17347454e9787ce) (w 0x3a6e6cf83769d33 0x6242f34e9d8626 0xf843418bc89d3f 0x3a8e46983f89d43))) (q (q (w 0x3a963c9867d0f59 0x145a753c6771d21 0x1b7202ec51300ba 0xfa428a4ea9889a) (w 0xd040c4837a87d3 0x134c291805c9d57 0x21b44534ead8f2a 0x11bc26c80109d5f)) (q (w 0x10645e485190a2a 0x14402d87950a5a 0x14a441087ac9d63 0x16c28c4eb38f2a) (w 0x3ade0cc86049d6b 0x2b863128ae10e55 0x18da36cc6d90389 0x18bc3d64eb9854e)))) (q (q (q (w 0x37c627f8df10ed6 0x3aee36486cf0779 0x3af63fb8daf0ff5 0x169c5cb4ebf8f22) (w 0x3b0e06b829e9d83 0x34aa73bc78b1ced 0x134c2908d2b8f0e 0x1e1c07b8cca9d8b)) (q (w 0x3b1e26985251997 0x105a764c4a10835 0x1e146f94ecb87ca 0x1d9c3b8805c9be7) (w 0x5e475782b49d9b 0x3b3e68187e09d5f 0x3b4640f81a10c09 0x180a769c27f11c1))) (q (q (w 0xe9c2094ed58956 0x2fbc0084ed78956 0x171c3004bef8a36 0x3b6e26b84f89db3) (w 0xfa276ec2470e91 0x3b7e2e283e98242 0x4841f18ed717dd 0x8c436f4bef80de)) (q (w 0x3b8626b8e769daf 0xb12771c5c117ed 0x396c27642c58f0a 0x38be3c38e2e9cb7) (w 0x3b962e187c30ab5 0x13d4773c7710fb5 0x3ba63c38443088e 0x198a775c07b0825)))))) (q (q (q (q (q (w 0x23ea776c79f07c2 0xc5461b4eef8622 0x3bc61a182b4986f 0x126c3984ef384fe) (w 0x136402e4ef584ca 0x24e446a894a9def 0x1cba46ac66d0c92 0x22a46cb493992ae)) (q (w 0x365e26d8b7a9297 0x1e540f38eb10cc1 0x2352758c68307c2 0x29741c483850dca) (w 0x297659e87ee91ab 0x2f259ec6131d61 0x12d625a8ef9812e 0x1a2c77dc3ab0821))) (q (q (w 0x18e277ec3db0942 0xf7420c4eff8366 0x3c0e0c783769e03 0x1454037846f0825) (w 0xfc42894f058242 0x3c260c483769e0f 0x30be188818f185d 0x145a719c3ab1c65)) (q (w 0x1dd431a4f0b89b2 0x18ec73786349e1b 0x106a787c7630eea 0x3b47704f11896e) (w 0x3c4e3d182c69dc3 0x1ef436488050fb5 0x15746ac4f158f0a 0xa644704d598c4a)))) (q (q (q (w 0x161c3c384f49e2f 0x161c4038b0e9e33 0x3c7617b87e09e37 0x307278fc4270ba5) (w 0x17246b44c1d8f46 0x8a611481c49ad3 0x104a790c31306ed 0x11341e0407780ee)) (q (w 0x36e2791c4110d5e 0x36e64088423094a 0x44005801511b1 0xfb46d948d9950e) (w 0x2a1e3cf85150a2e 0x30cc61385dd1895 0x1c526d9c3430f62 0x9ac3a24f258496))) (q (q (w 0x3c9e3f08c570dfe 0x106c23b805307e5 0x1e6432d4f298822 0x197c3cf83ee9e57) (w 0x152c2104f2d8cba 0x1e7c6af4f2f887e 0x1bec3cc86629abf 0xd341a88bb49e63)) (q (w 0x2d0629a8b409e67 0x89c79ac0390389 0x1f6c3b78637108e 0x3cde40b86c91762) (w 0x1924326823f03a9 0x15a43d88db483ab 0x36d63368e1a8c9b 0x35d61098c571ae9))))) (q (q (q (q (w 0x386e06d80e31081 0x5a79cc569190d 0x26e40058011002a 0x15ec26c8ee29e77) (w 0x127c25580109dc7 0x37b61af8dec9e7b 0x1f6c11782f70425 0x256414f4f3f8fbe)) (q (w 0x38ce3c58e3292b3 0x37563cd84d91ba9 0x305e3d8831b182d 0x3d06091852b0a29) (w 0x221a5c6c5851719 0x8743e94e7d9cfa 0x2bac5e58319053a 0x81410583309e87))) (q (q (w 0xd0c2d384dc9e8b 0x229c4078ad89e8f 0x3d2e58581171e93 0x1d924fac2e513e9) (w 0xc5c4be4765898e 0x59405b4f4d8ada 0x171c7a041658176 0x3d3e0c183769e83)) (q (w 0x2e620f1c1e319d1 0x148473b41c18382 0x1dd45b54ce989a6 0x1bec3cc8ca89ea3) (w 0x75e44481d69ea7 0x1faa68ccd190c95 0x169c3f44f559146 0x15a45884f578f62)))) (q (q (q (w 0x3d6624c85ec9623 0x3cb26bfc1dd1afd 0x178a796c65f08da 0xfba7adc4970ada) (w 0x3d7e32e8f5d88ee 0x18d27b0c4470835 0x1bec0964f63888e 0x3d9e29f87ac9ecb)) (q (w 0x1b725d3c541174d 0x266a7b4c4530462 0x163c3ef499b93ea 0x3dae2ca87de93eb) (w 0x182a7b6c0850275 0x1edc4704f6f88de 0x15de21a85769ee3 0x3dce25b85330c15))) (q (q (w 0x280a0f1c7a103c5 0x19f47b2499b9336 0x38f4611860a9407 0x3d961e184169847) (w 0xeea6cbc11f1b2d 0x1b443f04f758072 0x1b3c258874c9eef 0x3b3e2c58ece9ef3)) (q (w 0x3dee0cf84bd0c11 0x134c3c3851f1a35 0x3df607d8d669a37 0x6a2308c3890c21) (w 0xe2446d41a98712 0xe261c488de91b7 0x2e42229c4531dad 0x1e046c948df8efa)))))))) (q (q (q (q (q (q (q (w 0x364e2698e8a9723 0x38ca745c8051ea5 0x14ec7704e338a42 0x365e2978d969daf) (w 0x24fa4afc53312bd 0x204452f493f8a82 0x362e3cc8d8a94bf 0x3a62000c7930001)) (q (w 0x1e2c71c4e9989a6 0x3a862968ea09c73 0x3992770c4451dd1 0x1e4c7274e658a4e) (w 0x3ba62908efc9c9f 0x35fa77ec6a31e5d 0x15fc48c4d7f8d02 0x34b63348d2c9233))) (q (q (w 0x26a2051c1830145 0x3470c49a98cde 0x349e3de8d269c33 0x2fba12ec18704b9) (w 0x149c7244bef8a5e 0x10b62168db89c93 0x177a532c80714c9 0x1e6c68b45df831e)) (q (w 0x36e60c48dbc9a2f 0x32126dec77f1e6d 0x16dc2324c8584c6 0x38062d38e0088cb) (w 0x1752793c6811e4d 0x198a2e8c5d10856 0x349a2eac65f0ed2 0x1a246de465f9006)))) (q (q (q (w 0x119624384648cc7 0x349e20b80371b45 0x36f651280831329 0x108266dc0c719b5) (w 0x39d2797c55f0ace 0x1f7c3f08d4d0ee2 0x39d6080832b0b2a 0x1d2c38280151b09)) (q (w 0xef40fb81f30816 0xe422681c70dba 0x8ac27c84fd0426 0x1dc43e087bf0356) (w 0x2f046a687e10d62 0x1e1c2ca81010656 0x7de78b84ec838f 0x1f84205cf6902e1))) (q (q (w 0x1c1c2e487f68d63 0xa82382c75f0eba 0x201c6204bc1836e 0x361622687e09a9b) (w 0x3cba78bc4b90c15 0x266c63084ed1c36 0xa8474386289e6f 0x31be637864a9d0f)) (q (w 0x3a5401c86310779 0x3dfe1e486489ea7 0x14cc3004f818c1e 0x14ac7bd4f83896e) (w 0x140844f858b8e 0x24242df4109801a 0xf242844909910a 0xe5c35b86249f0f))))) (q (q (q (q (w 0x363415b4f898eaa 0x2efc2744d8d98d2 0x2efe5758b5b0ade 0x3927c5c23f0ded) (w 0x3964cd883110b2 0xf14202845b07f5 0x16bc2d48a9e9f1b 0x279c2d389f2953f)) (q (w 0x1c242ea49e7953e 0x3e3e6338cf4953f 0x312212cc6e304b1 0x1ab63cc86650d5a) (w 0x18a4312821d0d89 0xc4c6d94c498eaa 0x3dbc3024db384fe 0x3e464018c409edf))) (q (q (w 0x396088811901c9 0x3e4e11a823f0e61 0xdd27cac51f1e31 0x367e1a1827f1b3e) (w 0xad415980470239 0x16c02f8514823b 0x13c02985149f2f 0x2fce5f987ee9f33)) (q (w 0x3e6e3cf83e119b1 0x36da03bc3ad00ed 0xf5a6dbc00500d6 0x16dc5da4f9d9196) (w 0xdd27cfc99b0b62 0x1f6a7d0c97b1176 0x13f27d1c96d0dae 0x179a7d2c7610eea)))) (q (q (q (w 0x2cfa7d3c5eb086a 0x23259fc795102e 0x266c64f408d9336 0x34be4cd8d2e993f) (w 0xa418c99b1061 0x266c41a40039336 0xca64cd8328906b 0x20e2420c99b1081)) (q (w 0x266c31e48399336 0x222e4cd888a8c7b 0x2232050c99b0141 0x266c443488d9336) (w 0x20f64cd883c910f 0x27f241fc99b107d 0x266c60f49fd9336 0x2ed64cd8bb4983f))) (q (q (w 0x3cca101c99b0405 0x266c4ac4f339336 0x386e4cd8e1a92b3 0x22ba4cdc99b1cf9) (w 0x149454d4e7d81de 0x14f44d74fa9937a 0x26b27d4cfa90a46 0x29aa7d5ca7f0a62)) (q (w 0x23ea7d6c0e901e6 0xd242d78ca10312 0x18f444081a69f5f 0x5ec02288409f63) (w 0x3740a980d902f2 0x5e4022817a9f67 0x36c70d8145008b 0x21944818fb30aee)))))) (q (q (q (q (q (w 0x3e9c22e84211106 0x21a435285e70bd6 0x117645c89171162 0x6e22bbc63d1115) (w 0x3ea47d5487590ea 0xddc4d3845c9f4f 0x2fd43f687b91f5e 0xd243f7818915aa)) (q (w 0x386c210445d8b5e 0x262445d83769f57 0x11760c4834908ba 0x88611582210e8d) (w 0x20e444588611a95 0x1e447c848618c7a 0x3e4624b8bf29a97 0x36b27d7c4970e61))) (q (q (w 0x2ae27d9c59f0abe 0x10827dac7910f26 0x160c79d4fb79082 0xf141fb4fb98b2e) (w 0x63c6cd4fbb890a 0x268c58589989b37 0x31c27dec33906b2 0x74437883511eaa)) (q (w 0x36162258d849eab 0xa47dfc4450825 0x3f061d28e951caa 0x1962605c7731815) (w 0x5c256dcadb0ea6 0x31da117c231045e 0x3f0e2ea8c77835a 0x3f160908f990275)))) (q (q (q (w 0x4847cb8f9916a1 0x30760918c1c96a3 0x3e5e54383f10a29 0xa7414f80230349) (w 0xfc437d84c09f8f 0x20d408d4fc988da 0x814105832e8237 0x7841f686609f97)) (q (w 0x14bc6104fcd8f3e 0x16942cf88dc9843 0x1bd611d86f49f9f 0x2f2c2b880e11969) (w 0xd7c4004cb595d6 0xad45d08acc9fa3 0xc447354fd38682 0x3f5e1ca8fb69fab))) (q (q (w 0x13da7ecc5691d3d 0x3f6e1d680fb0a76 0xeb427b80290825 0x1dbc3bb83049fbb) (w 0x44408c8fb6860b 0x3f863d88af49fbf 0x3c1a7f1c24f0ef5 0x3f963ca8ead09a6)) (q (w 0x3dfa7f3c6bd1769 0xf241fb4fe98eae 0x3e764208f9c9fd7 0x329616383c31949) (w 0x18d27f6c1b30c6d 0x141a79ac6371e6a 0x1e647074fef8222 0x259608589649c1f))))) (q (q (q (q (w 0x396274802501c9 0x32601b80c90719 0x4ec07980e90719 0x134c7ca4ff1832a) (w 0x1e1c2698e549f2b 0x7cc31b4ff38b0e 0x26e617289b883e7 0x3fd6184830f1119)) (q (w 0x2b8c58a835b159d 0x2dce5b983749fef 0x1bbc77ece1b1df9 0xa7c3e6861d03a6) (w 0x2bac63887eb172a 0x22cc5738b151796 0xd0c13f83751162 0x2afa7fcc3130f62))) (q (q (w 0x20420c49b99372 0x3fee02e8f06957f 0x339255fc52f157d 0x46467b4ce58792) (w 0x26e45104cf787a6 0x1ecc2b187ca9373 0x3ad602f8eb49443 0x3396571893119c9)) (q (w 0x2ed27fec53313f1 0x3047e346e98dd2 0x74c13f829f056a 0xc4c15e8c3719ea) (w 0x262463c88a90f62 0xd0c7f0898115d6 0x2b3c3aa8f7e986f 0x3d5c4c187d5126a)))) (q (q (q (w 0x379c3f54f578b4e 0x178a6f3c6e50f62 0x2bd27ffc4970b4e 0x261467a872d06d6) (w 0x24c449b8aeb12a6 0x1ec437286b51266 0x189464a83f686d7 0x37a407b8598992b)) (q (w 0x1adc5da500189ea 0x2c0c4b350038d72 0x31ce6398c6092cf 0x2f1c5ab50058f96) (w 0x1d5449a8f7e978f 0x1b945ab8bc71306 0x3e8467a4bc78792 0x401e02c83f09f43))) (q (q (w 0x1fa2804c39909d9 0x353a805c5ab0dde 0x15da6a7c3990ac6 0x2512806c0230182) (w 0x16dc46e500f907a 0x12e430150118b62 0x40562678838a027 0x405e3da830d0f99)) (q (w 0xdd280cc7b116ad 0x407618a901b84c6 0x21f280fc5670bd9 0x11841fb5021907e) (w 0x40840d3445b88b6 0xd1c19e888aa043 0x33b66768af4a047 0x131c5df50258dca))))))) (q (q (q (q (q (q (w 0x409e07f8cb6977f 0x192a814c7630a2d 0x2c0c4b1502b8e9e 0x20e2581c5a9022e) (w 0xcec443502d8232 0x33de0e98cf6a05f 0xe08e800310bd 0x47612e848b1769)) (q (w 0x217212ec39916b1 0x3db242fcfd50eb2 0x2d6c42f4b598a5e 0x72c0fe485f98f2) (w 0x40ce0718838a063 0x13a281ac80718fd 0x15d26a8c39f1aa2 0x15d281bc889120a))) (q (q (w 0x353c1eb5039883e 0xf5e42088cb0842 0x13a2465c6c10f99 0x1cac55d4d4f873e) (w 0x40f61a187eaa077 0x16dc3d88bbf0841 0x6d4152503f8b62 0xc544655041861e)) (q (w 0xe6c1e28fb6862b 0x1aa4353895c9197 0x3cc633f8f30a087 0x116622c84630e55) (w 0x236a822c6ed0fdd 0xe8a823c84107ae 0x241444188c3078a 0x220e21d85751206)))) (q (q (q (w 0x1b1a461c199174d 0x158c46e4903887e 0x107481c49058ade 0xe541e588caa073) (w 0x142408a8e1a9197 0x131c1ca88cb0842 0xc4114504981b6 0x8a614a895c8063)) (q (w 0x2a8214ac1110a11 0x1e643ef89d50b1e 0x412e3de87fb0eba 0x15d6315854b0ae9) (w 0x18ae3cc87091a99 0xa1a33ac6750c69 0x1b5c0e242878222 0x55c0aa8376a09b))) (q (q (w 0x19d6309867482af 0x84a1abc9b906ad 0x26e449042139372 0x30264dc8c089243) (w 0x316a62bc9b918ad 0x26e45154c5b9372 0xd7e4dc835e9457 0xc8218fc9b9063d)) (q (w 0x26e400543219372 0x464dc80108017 0x25a200ac9b90029 0x26e46bb49699372) (w 0x36264dc8d889aef 0x361a698c9b91a61 0x26e41364d879372 0x35b64dc8d6c84db))))) (q (q (q (q (w 0x3cfa5f7c9b917dd 0x26e47584f3f9372 0x37b64dc8dec9d63 0x2cf2793c9b91e4d) (w 0x26e479e4b3d9372 0x35d64dc8d749e7b 0x3f0a7e8c9b91fa1 0x26e463b4fc39372)) (q (w 0x31de142895c9373 0x46e4d380c10235 0x242263bc7b518ed 0xcfc445504f88c2) (w 0x2ed41a58908a0a3 0x54473434b9e66 0x54008890a9e67 0x2cb47c3490b8016))) (q (q (w 0x21434c8f10965b 0x2c00a88aea0a7 0x353439b86b0a0ab 0x1f7c3f0875d0f0a) (w 0x752358c6070f7a 0x24401d41d59a8e 0x416618987d2a0af 0x3cca82dc7530539)) (q (w 0x3db2799c00b0022 0x8541ba4f6d8a82 0x222a82ec29d1f8e 0x271282fc309061e) (w 0x416c3e75061862e 0x150404289f8a0c7 0x3cfc2c58f3aa0cb 0x353463f87090e0e)))) (q (q (q (w 0x201c3de899d0f32 0x41a61b78732a0cf 0x414a835c3cb0a11 0x183c31450538a82) (w 0x265c07089a0a0db 0x4d47b28508a0df 0x46483541358216 0x41c634c8e3c9ecb)) (q (w 0x1ac64038c570d61 0x41ce13582710425 0x10ec4868e1b09d9 0x10ee2a589090b7e) (w 0x41aa2dfc5412025 0x16fc509490d822a 0x38c08d506b931a 0x41de23b87f6a0eb))) (q (q (w 0x173a83cc3f308ea 0x41ee63f8ca908f6 0x1f7a62fc19118bd 0x1d2a3c4c7890642) (w 0xa7283ec4b70d32 0x1ac283fc30f036a 0xcfc63846b18c56 0x1ac27c5c6f71f16)) (q (w 0x3bd40c946b18b1e 0x415600890548327 0x2772840c3a11f6d 0x8f40d350838b76) (w 0x3f5e1cd8fd6a10b 0xfe2843c6ed0fd5 0x183c6a85089807e 0xdd2845cadf16b6)))))) (q (q (q (q (q (w 0xdd2846c7eb0dea 0x1bb43964d3b9a76 0x38c41c8904a11f 0x424627684e901b6) (w 0x3db27cec4591f39 0x3d7c33050938332 0xc0c32e4f5f8d0a 0x18e4229803aa12b)) (q (w 0x32266448730a12f 0x380a84cc5a913dd 0xd244f7509b8312 0x427e2dd89eea13b) (w 0x2cda850cfd709d9 0x20644fa4b379006 0x428e00c863c93eb 0x19725ccc1bb1731))) (q (q (w 0x15f44b050a58dfe 0x129c2598960a14f 0x3d660c88f58a153 0x27bc84dc5a92135) (w 0x426a855c569098e 0x42be4f790ad822e 0x42c640e84bd0c15 0x2d92859c39f206d)) (q (w 0x2b625b2cc61092e 0x27ea85ac5a71cb2 0x45c4f750b7840e 0x37ca855d0ab2173) (w 0x1a3431b50bb903a 0x1b5c10950bd8d92 0x1a1c1f28d26a17f 0x31ce63987cea183)))) (q (q (q (w 0x4b2641cc831589 0x278a861c6850e12 0x63c5b250c58b52 0x175c3004b658ad6) (w 0x1f6c2118427088e 0x22ec4ad50c792da 0x197c36e88dea193 0x43365ae8ffea197)) (q (w 0x433e24b86b51929 0x3ec2868c8a10569 0x85439650d38dda 0xf4c0e982baa1ab) (w 0xa146f28d648577 0x2c6c4f450d78f72 0x1aec7f349e98686 0x15f42c680149fcf))) (q (q (w 0x2f765ee84e8a1b3 0x2f745f4874f1981 0xdea660c6b509d2 0x23347dd50dba192) (w 0x356427450dd88ca 0x437e7c98fb09ab3 0x438616d8b8f1379 0x344e2638d1313dd)) (q (w 0x339e7b283cb19cd 0x438e3c8880d0f59 0x2682872c3bb18b5 0x438687090e7971e) (w 0x203c49b89870fe1 0x16dc377850511fa 0x1e646a647f1879e 0x163485350e98e0e))))) (q (q (q (q (w 0x1b2c1d38638a14f 0x170c2e48960a1d7 0x2f761cc8bdca1db 0x22a449b8fe90569) (w 0x3fa67c3890111fa 0x1d9447c8b5b03ed 0x183c1cc84c71f0e 0x13b414c862883ef)) (q (w 0xa665ad8adf11c2 0x2d6c4078f652121 0x29b445088a70b6e 0x1d9613f8343056a) (w 0x344e4088d131591 0x20e470d81b717b1 0x158c2b789050842 0x2e5c5828404a1df))) (q (q (w 0x43bc202c5b7078a 0x1d92582c1110232 0x131c5824765898e 0xd1c69d4b058732) (w 0x41040db8959068f 0x260447a8c79054a 0x2f344de4d3b9166 0x31cc6898b0521e3)) (q (w 0xc4c53484c714f6 0x344e4088ac90f62 0xd0c1e18cd10569 0x26f45e6906504fe) (w 0x396a668d0e1098e 0x3db413f839301ae 0x43ce5e690530332 0x34ee2768c7b1a75)))) (q (q (q (w 0x42c87ad0f31379 0x131c36989d719a2 0x204456487b10626 0x1b4e55590e11a26) (w 0x11641e580db208d 0x255c28484ed0c4a 0x25dc5718b811252 0x7dc0db896f12ea)) (q (w 0x15bc1cc8afb19ea 0x7de26386b505fe 0x142422c83cb07ad 0x2b8c5f489551f0e) (w 0x38c492892d15be 0x1d3c720862501b6 0xe6417f856f03ee 0x41620fbc6b5098e))) (q (q (w 0x2da42b88be912f2 0x36c0718f9c87af 0xa7c284860f0096 0x2b8c4ae8957056e) (w 0x25bc4bb88a918f2 0x1ad42638cf512f6 0x11641a54afb84fe 0x41fc2848ad9067e)) (q (w 0x2b8c4aa834b856a 0x249456f88a918f2 0x3454312856f125e 0x1d3c13f86b5098e) (w 0xc4c0fb8afb0f66 0x2b8c4ab834a99a3 0x25bc4bb88a918f2 0xd2e13f84c712f6)))))))))) (q (q (q (q (q (q (w 0x142456c84591211 0x224c44c8ae312ae 0x41642738923053e 0x1ecc668839f0696) (w 0xc4c26381f715f6 0x1921a5c27f0d6a 0x29ec4288f8d1352 0x424c41a8cc121de)) (q (w 0xa7406b80e30c42 0x25744688957053e 0x25d44bb8c7915c6 0x29a467a897b12de) (w 0x1ad41eb89d70626 0xf5e870827f098e 0x17645e690b90695 0x26f487087e714d2))) (q (q (w 0x1b4c560882908b3 0x18861b48ac71556 0x1412369c25f211d 0x25647cf8bb507a2) (w 0xf4614f82810da6 0x2c1483a83cb2111 0x131c1cc81f718e6 0x34744ba89a711a2)) (q (w 0xc4c67a896f162a 0x30dc08c8fb083ef 0x7dc13f8afb185a 0x269c06d80e31346) (w 0x255c369897b1152 0xc4c3d88cf512ee 0xf420fbc6b521c2 0x22748208563036e)))) (q (q (q (w 0x255c0fb883b0fa2 0x25bc4bb8c7915c6 0x131c3d88cf512f6 0x1ad44d390e10626) (w 0xb944dd89c103ef 0xf46410880d05a6 0x291c1a18b1b13e1 0x106c23683f28da7)) (q (w 0x1b8c2ea47d1882e 0x24261e48d2c913b 0x13b45ef822911d5 0x2bee17289be8453) (w 0x37621e8c62107a2 0xb944d94b1b8e3a 0x25821e8c62107a2 0xb444de46218956))) (q (q (w 0x23747c381a897bf 0x16dc2d888e1101e 0x29b445088a7072a 0x9fc26382b50eca) (w 0x41723b2c3430f62 0x2f2c40788b1121a 0x36c45088a715ce 0x131c49189630682)) (q (w 0xcfc4cd4cc184fe 0x3d0c15a829d1a8a 0x23e44548c7915d6 0x334613f83131202) (w 0x344e45d8c7920b9 0x424430e85631fad 0x101468988f512f6 0xd0c3b281190222))))) (q (q (q (q (w 0x101613f8313098e 0x185c53d8cc113dd 0x4384522831314d2 0x184467b8e1a8ecb) (w 0x24dc40788ab053e 0x2f2c81f88e1177e 0x229445385b70b62 0xd0c15a8a6d1142)) (q (w 0x9fc18984c70f62 0x124443c81b88c23 0x22c414e8ad9203a 0x229c5738bcb101e) (w 0x27bc4b183411142 0xc4c534861701c6 0x2b04085827f158e 0x14248278ad88923))) (q (q (w 0x248c14f889315c6 0x131c2b785630922 0x9fc563831314d2 0xe4c15f4a6d8216) (w 0x334435d813520b2 0x26f40718491010a 0x20445608a6d1076 0x131c08586111592)) (q (w 0xc4c53486170bb2 0x1d9434990e1148a 0x4d61e88ac717be 0x131c3f390f51051) (w 0x19644eb831306d2 0x1d948708a4504fe 0x4d41e88ac717be 0x2b64230843a857f)))) (q (q (q (w 0xf45718be90a12 0xa7c53588931136 0x3cc07489231076 0x131c0cc8f6d01ae) (w 0x275c1898a690bb2 0x42e44de827f0cb2 0x29143b28135057e 0xf448708ac717be)) (q (w 0xafe17289c0826b 0x269c30b86111345 0x386c46d875a88c3 0xd0c61b81191a26) (w 0x131c06d89a304fe 0x1d963d889a70626 0x25ec4c488b3187d 0x44414f8d131796))) (q (q (w 0xc4c13f83430232 0x1d944d188db8f62 0x185c17289bb08c2 0xb4c15f89a721c2) (w 0x4d4410880d07a2 0x2b2c16986d287a3 0x4d609a880d07a2 0x35c070909313ad)) (q (w 0x1d743b4863a87a3 0xb448578a4488c3 0x2a8c2b489bd0da7 0x30fe09a84c7158e) (w 0x3306342869b14e9 0x238414e861f0f99 0x31ca668cbcb15d6 0x16a474f4b05960a)))))) (q (q (q (w 0x3e364678c8e9edb 0x2f8a7cec2e5187d 0x4d44d84be39c7e 0x2f5c7ea4e3f9f3a) (w 0x2b9657283f697af 0x26627cec2d3187d 0xb944d84f9f85ca 0x268c8568998a07f)) (q (w 0x38fc823c56905ca 0x30fe61f84c71f3a 0x16a471fc3411e95 0x3e7452389f1209f) (w 0x438461f8135154a 0x3f545a49058826b 0x1bac5da4aa58ae2 0x15bc2b18bb4987f))) (q (q (w 0x4d609a8b7c9f3b 0x2b3a361d00f0d85 0x11aa5b1c49716c6 0x2f1c1e48acf0e9e) (w 0x403e37285a708d7 0x184415a8cd11141 0x9fc3d88313098e 0x2c1420246118686)) (q (w 0x10163d88313098e 0x43cc56083d711b5 0x4642028a7b07a2 0x275c308810b0222) (w 0xb44522827f0cb2 0xc4c53484c70f62 0xf5e55190e1158e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9187550532977523703905),(1,51509329287318229683920250671667920900),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,83572682702980),(24,98967322140813),(34,86441664369572614550798343),(43,13825794191),(46,9076798002144061571207),(59,65289853509024612403519621),(70,3166850113202627131669033295454382120826470417),(76,544759511306622050728527675525),(80,3189150858733424164177580376726053472253952017),(81,26296534901074886576562205),(100,7342691439533838475398),(105,100067639189659),(114,462799306899207946952516221462738133770261),(132,954862087519248519),(141,1992383480595245744132),(142,3568263527607189246879915393821370851401130001),(147,7969961829224622252167),(150,9408961004756541432034),(154,77682781830419692210806869),(161,8302021240249378193558),(164,9224371956933029240979),(167,66498963579883003948712076),(171,11806335077677747380245),(174,102265387180181),(178,62870636581021727692275848),(201,500943498607654338646406914401270019375132),(210,30225580658762184805892100),(211,1324114368627269638),(212,218259904036963),(220,1315106069726666756),(224,9335097462319832539309),(226,810742502202318980),(227,9445872501803636400285),(228,1026919682362613892),(229,1026919682631049348),(234,886453928013460644046087569431),(235,2150158273189152981948456065581074),(241,8781695141208258961583),(243,609136625549358428175966994566),(244,126456656355462),(249,73753182904656193364828329),(251,2029597869204233355733282838289155736409382977),(257,307041168527758110209454997532),(260,633898146676441616215547707565),(262,954810955395948567),(264,17047691390),(265,102266259734690),(267,114859759342597481028755488),(272,8892402627796626940069),(276,20272836556412256590050347215369969684),(279,8744747577974843482260),(290,990910679572709445),(294,105014636109975),(295,837769598330101906),(300,7010555477762455486575),(302,107598235323379625314820132),(310,9408924972108614082722),(313,1860056473280430142),(314,29319919527919614859722784),(318,38388006895679902000398401),(323,1396163717401862163),(325,68010194893611054185111712),(326,74357940935341591244529847),(328,1144045712428351662),(330,12617964804669589348371),(331,9445854497302007029976),(332,8458066893528130193255825274339381),(349,257522661221316971963724513287),(350,11437553318590417379366),(351,139654688219262),(354,9445872513900143747260),(378,126035017979635242799349786),(383,309517654545131344502293340220),(385,1144046262788087982),(386,1022421581635739802),(394,14020088513049668362285),(398,887303695062114436),(399,1139516821281816738),(400,1139514621721690274),(404,262468981064678267941168398340),(409,1135012671898681500),(411,314474553079800153585719427120),(418,136343804436535),(419,115464222261428487545389103),(421,94295812869169257460771973905884981439025342050639894),(427,1148524020670759074),(429,1720444882952806462),(431,1148522920622260386),(433,139650863194294),(434,139650863194285),(435,1035950524204638342),(437,888879336213870784220666568769),(438,29319919527907518889558048),(444,26296424243129542303277076),(448,8302034753247350751425),(452,216060880781411),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(465,11953940561512800755716),(476,1026937276964864197),(477,954875284611965060),(478,1026932878649892996),(479,1026937276696404100),(480,1026937276964839556),(488,5030594715478050810527864846721045),(490,12027664488512367419398),(491,343045835352281374619601201256542012874817),(492,12027736550504854511622),(500,8191327264457945718919),(503,963883583378350214),(504,1035941177416278150),(505,1035945575865442438),(512,136903560536150),(517,594282856124500891624589729940),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,77078319244940828349309135),(535,986377388634980484),(536,119860593524899),(541,31058314884524870678572741831332925412393342976006),(544,126035128835749417312296977),(553,138554573168781),(556,2843682610308605439694501692021814579744645185),(557,12101532538946816909380),(558,4685909879624235917343),(560,1112516666678870180),(562,15237582624165011775561),(565,2576145827361938065875506511364169),(584,23021416407075463217364174423052360622343918624789),(602,72845344589573134576918664),(609,4868352776762703437359035465203848),(616,14462814868921438027822),(622,115465033918152339079282710),(623,981902380739747986),(635,990910679573102740),(639,77380587570808037050065044),(650,999917878962077846),(653,1013428127551529110),(654,609136625549340423124380074134),(698,59157704398011392666285937046048768028),(699,262463237744553761983627837444),(735,68010268698594047796912273),(744,139653010940118),(746,1071984270166769830),(751,4612235510912603635741),(776,172884213733463814562429666980271185371158),(778,15436906723),(782,1711437685778513980),(784,9150598490336890831049),(789,9408979015306290380975),(796,1062977070777794724),(798,1823994134176776196),(806,38388006954232195318456352),(808,1076488417469587590),(809,9002984003701568995476),(811,1835104),(812,562996686222671901),(815,9408979025203169960124),(817,76473745654667421699965096),(826,9003096605238333579460),(846,41210733388109899868707539066578862216),(853,1135037413527748780),(854,631419243840446821342454792354),(855,8560262142083443769477),(856,5172640916414822477991840629104788),(863,107599010100150317097787465),(865,277331515939669825596911108140),(866,13429788193594314162220),(867,13429788191944442740780),(873,614069342246567920734948704321),(876,71637304344289428509073540),(878,1080994217999302828),(879,1135039063399170220),(880,1144045712428294318),(884,18777597050402363529304283675741339692),(890,13503521126143398363185),(891,13503584176538181550126),(892,9408852905719019782279),(898,9445881518349948297423),(903,1144046262788341966),(904,1144046262788341934),(905,1080995317645164718),(906,1144046262788145326),(907,1153058409375523029),(912,115457101755150248786247729),(941,1945622115810689074),(946,2029574725849404650556207269825868288521068565),(956,83567246303287),(964,77380587633858429484122274),(989,14757962780698666025018),(1000,574473699433001609407595872390),(1002,3449175),(1003,83569394049111),(1008,1153060608667254972),(1010,9408812373322977894598),(1016,38387232159450403762200638),(1022,1153061708313116862),(1023,9335097462319832735908),(1031,3514711),(1041,37782916796576829731733536),(1042,1157562001754161216),(1048,1751936540138848260),(1049,2810165),(1050,1769950938648330244),(1051,2810167),(1052,1787965337157812228),(1053,4612100396326377136148),(1054,1751958533056086060),(1055,1769972931565568044),(1056,1842008532686258180),(1057,76473634987712128990462130),(1058,15385147558008749203476),(1059,9187541525778134745284),(1060,11400650838089163833364),(1061,11843318661460032880688),(1062,31133234447846165530722324),(1065,3318025),(1066,3350793),(1067,3481873),(1069,3318037),(1070,12544222866021097578525),(1071,130881604994736979389620253),(1072,1753254225954763819422961832527388271059811970501207703556),(1073,3318043),(1074,3350811),(1075,3514653),(1076,3383583),(1078,3514655),(1079,3547423),(1082,1747451633954234372),(1083,3252517),(1085,3350821),(1087,3252519),(1089,1382790498649770401601173323471359296974061572),(1090,14499618272979467206722),(1091,1783483730447679532),(1092,14794766178158820032578),(1093,1819512527466643500),(1094,1842030525603495980),(1098,1873533183275270176),(1099,1441240395807178812),(1102,1044962120431878255),(1103,19647332235247982129479712),(1105,3137847),(1108,3547447),(1109,14942340130748496445506),(1110,14093884489946423025695),(1111,92368775725188),(1117,3547457),(1118,633901773896676369315980345541),(1120,2150183033198643116711202311913476),(1121,77380144799410671112659097),(1123,3252551),(1124,3318087),(1125,2150158273491421285300415744196626),(1128,3449161),(1129,3481929),(1130,7379269648765816537155),(1132,981901280825409620),(1133,172884213875430778266976096121804468445204),(1134,14610298737421724516418),(1135,1148557009912430780),(1136,1878068121400131634),(1137,1896082519909613618),(1138,3252585),(1139,1134987379439861884),(1140,981902380337037398),(1142,19647332212727234408218646),(1143,14093884496542821785631),(1145,29319661241973536102719517),(1147,9076843046387410083975),(1149,19647332235247982129446932),(1151,77380587521266241387438240),(1153,13429788191944442880044),(1154,119688268305299409180672066),(1156,108203546837467422882717769),(1157,1035947774888738918),(1158,12617964804669790478343),(1163,3514721),(1164,77380587593325485431103688),(1166,4686022487208448499743),(1167,309519165997544756919897989124),(1168,4422080338314117699579800034803847),(1169,26296534923593984560586772),(1171,1032479775865302696979031826500),(1172,3449189),(1173,3481957),(1176,3383655),(1178,3449191),(1179,3481959),(1180,15680241429891399680048),(1183,8892371098750474723463),(1189,1400689310483333182),(1190,1134992872366907445),(1195,3481969),(1196,51177427936563469212387987540404125700),(1198,1860053722890649650),(1199,8892362091552025682056),(1200,136354073264332),(1201,11437373174605322534943),(1202,1950141655940522034),(1203,115767265224433358701256726),(1204,1148541615004549255),(1205,77380587633871627382128813),(1206,633901773896676373164203933900),(1208,37781330218940160975093792),(1209,5192923329948036532075826305982661),(1214,37783433305411993916112928),(1215,633901773527669425848832401556),(1223,959359089875525766),(1229,32040223829836485148057604),(1235,67),(1236,111225787599526599590420497),(1244,1040433780048076967),(1251,810733703222796349),(1267,139652338819167),(1268,67704531803807354697818167),(1274,76473782584192612810850461),(1276,72846082639502610793832584),(1277,633902378470275642222282490038),(1278,983027757818548728225922727940),(1280,1144014365272825887),(1281,1148554810352263394),(1283,11437373174605322559519),(1288,77380144799411771899838671),(1296,1711436585126027349),(1301,633901471333153050184327495884),(1305,11437274089915827929119),(1320,9445872512251077689564),(1326,38387453493361538668937248),(1327,9408924968811891458255),(1328,348491185633614272747359012979740235178194),(1330,631425893449098665299034153170),(1333,136349240836228),(1334,188591443206762194677053012110764637763505194204061749),(1337,14563409992),(1347,69823657410009289765077124),(1355,257520848090832965900827885576),(1359,9408884439712303276198),(1362,37782916742518788984291357),(1375,70125630574459423940616337),(1377,1157562001888608368),(1378,14020088513050473963612),(1382,11806208974138932191261),(1383,12618036868861838114889),(1384,12618036870511105556559),(1385,38386973855493775927328800),(1386,1720444885033271358),(1387,14093884498192558907423),(1388,1540282755446382614),(1389,562997787881807901),(1390,77077323026176458423279776),(1391,3416421),(1392,279807698323500494243930701892),(1393,3383639),(1394,12654934852911363571780),(1395,3383607),(1396,9445818464106941358256),(1397,3416445),(1398,14056855885013754445856),(1399,37783433354953239219109968),(1400,7564052382712138514580),(1401,1071984270166614182),(1402,14093884496544566927422),(1403,11806208971390018904093),(1404,1153061708313116883),(1405,138555176591484),(1406,1396183508611162134),(1407,13023973324872827199510),(1408,12655038443398636167190),(1409,103374594995273491332653087),(1411,124825649627337670324174870),(1412,1396149973036736534),(1413,11437373172956055117855),(1414,1148557009912430812),(1415,9445881522748330311893),(1416,12544348973408069525524),(1417,9408839395470833500310),(1418,3383679),(1419,3137917),(1420,12617964806318856790047),(1421,940872213290266487855325290545),(1422,73752444949314405024301189),(1423,7969952822025367494789),(1424,3121521),(1425,1253440),(1426,13208364209916567396422),(1427,14563311688),(1428,9408979022452780179644),(1429,8117540287063797440665),(1430,12581143376865792696342),(1431,633900564823228747904940826758),(1432,16711360576),(1433,1157562001888608320),(1434,977373488384573524),(1435,9408979025203170083004),(1436,2892087),(1437,3137889),(1438,75264155698215245596508328),(1439,9335174030110970544343),(1440,9445854497302006997205),(1441,12148080793),(1442,1482905),(1443,77078356174465470442569944),(1444,3121461),(1445,15348127970173423058976),(1446,1932097572764778528),(1447,1445708813008764960),(1448,67103352950436192794558599),(1449,15200626083974682902576),(1450,314473646385435442613838397520),(1451,14093884496544566927454),(1452,64987179156600257604927636),(1453,3416405),(1454,2892117),(1455,128103306002504),(1456,73753182891143743537709225),(1457,279805582297442758076450619465),(1458,279804977834492412866719129629),(1459,864796144030826669),(1460,12544348966810663952413),(1461,8560320698775009566884),(1462,1589840494832894014),(1463,74357498236005668642955430),(1464,1445708812874547232),(1465,1391648023146627120),(1466,11400380605617169367072),(1467,15827743316089871400992),(1468,14130642861308592652320),(1469,8523368657784919367830),(1470,64),(1471,1720444885033402462),(1472,3449173),(1473,25692699239112873404039188),(1474,7933005284632488460420),(1475,1400671166997774358),(1476,76473561146694288360972484),(1477,6493974569610130817105),(1478,73752777004220180550230217),(1479,1253428),(1480,1121517267924459668),(1481,8191327264457543041159),(1482,14093884496543291547703),(1483,14093884498192558989367),(1484,9335097462319832473769),(1485,3137857),(1486,9408979022453115945148),(1487,38387453479834795660148768),(1488,2629943),(1489,10470236188),(1490,8117540287063462060180),(1491,77380144799410671112683673),(1492,136905774579798),(1493,756688860037677108),(1494,3137905),(1495,3023207),(1496,9445872508951536042172),(1497,16980549716),(1498,262470492037476332793191841836),(1499,633902378211998707192077582498),(1500,83569393803297),(1501,9445872513900344999997),(1502,7748722306208515335563014614532116),(1503,15385147574503235821645),(1504,11363649242107861958661),(1505,14093884491596093440062),(1506,9335025395928627650708),(1507,314473646385417427664969064521),(1508,8560262140434176327816),(1509,3416373),(1510,11342651446),(1511,136900473200694),(1512,9445872508950931939516),(1513,9445872508949925167261),(1514,76473745654672370307825840),(1515,12581062299975925776413),(1516,25692699239113973116993556),(1517,119307279974472),(1518,267426484283635825972804730953),(1519,16644497577),(1520,7969952819276588228755),(1521,314473646274736963223181312038),(1522,37783433354935644885319712),(1523,29319845709414273399390228),(1524,3514709),(1525,76473782561664169179316385),(1526,725165861937872926),(1527,8449622213886123122823),(1528,68010047053911997807755400),(1529,314470926191642825358326612016),(1530,1720444883154198590),(1531,9335052421375286984858),(1532,77380587521269540660576461),(1533,37783433354935644281241632),(1534,1531270607113969684),(1535,3137895),(1536,1121523316177813670),(1537,8560320698775009263749),(1538,77380144857964063808397509),(1539,26297162157928486757777430),(1540,77379554463061318557016224),(1541,1153060608667254963),(1542,703187724824897537175839735820),(1543,11806488217657465503775),(1544,29319919505397767626555414),(1545,3121509),(1546,1391681012522254396),(1547,14020097521897922011165),(1548,7969952819276588228756),(1549,37783433282875301464260644),(1550,8191327264458348617881),(1551,519972560299795235629690440237428496515116),(1552,64987179116064012466552977),(1553,3568467720956407339791542307979041972538581052),(1554,3121463),(1555,314474552304843223513463930918),(1556,12618144956902162448454),(1557,136903425425462),(1558,11437553318590417354790),(1559,15200554001638814556189),(1560,257520848090832965900962103304),(1561,38385793119740276106379296),(1562,73753182904654539936432228),(1563,314474553079777614694311190581),(1564,83571407331423),(1565,3121473),(1566,38388006873149807692054560),(1567,21103786620225480697436294949256937516),(1568,9445881522749001547998),(1569,11474298200046573240342),(1570,7969952822025031950489),(1571,16711606424),(1572,7383678546518012172228435154403396),(1573,38387896201690914952200230),(1574,83568722632727),(1575,1878069772278267964),(1576,16711352374),(1577,1387154318989631508),(1578,99136086640987943144554504),(1579,1139514621251829917),(1580,139644487065687),(1581,623995533130310267332200071364),(1582,1589839396126556220),(1583,12987016787982039916561),(1584,12544240884268099321929),(1585,1387141674270367780),(1586,257520848017045989605989679112),(1587,13134635782615975370788),(1588,13208332683068834390054),(1589,2793801),(1590,38387896215219308503482400),(1591,886458763938104537795170590758),(1592,1396149973036736550),(1593,309521885785499995704404811836),(1594,1950092727203282982),(1595,15237573608719084118071),(1596,3547445),(1597,15384967400829514850324),(1598,14020088513050473570349),(1599,9445881522749001416894),(1600,37783433282889047305846804),(1601,7708197100478707265419444872773700),(1602,4612194975767178092576),(1603,15385147558010427047996),(1604,13023910283276955811888),(1605,257520848017045989606124191776),(1606,279804977834523939713378205728),(1607,99136086627470547662479430),(1608,9482747975546707083364),(1609,29319587432472643843104788),(1610,267426484283635819374929559620),(1611,92367500353631),(1612,1481731012152557588),(1613,15237582613718174720022),(1614,66497856775238581375606917),(1615,314470321470415540720478142508),(1616,1720444882952634419),(1617,12544222866021097775172),(1618,6937193211099269804917620864696407),(1619,136903560437846),(1620,9445881522749001547966),(1621,9298023808193998979227),(1622,9002984002601855197205),(1623,819724955532386358),(1624,123314603042287727034376258),(1625,38388006873149807557795872),(1626,15385147554160458506269),(1627,8449599696438547349637),(1628,1144031964371361887),(1629,1387176309222187028),(1630,15790975927630359339028),(1631,39881383643390443131807643919503704200),(1632,1121524411662123080),(1633,279803768798001336046537932822),(1634,124523528839377760331309126),(1635,92365486825505),(1636,1607853794636169276),(1637,9335025395928627650713),(1638,4868332964281059952614886513688712),(1639,572004987136565279),(1641,9445854497302006898841),(1642,111225344864159682825683021),(1643,74357239914028594649227462),(1644,9076811514592278274246),(1645,9076770979995400183955),(1646,972895730301067411),(1647,75264081852688307311919240),(1648,9261373529272213880982),(1649,12986944727088862855199),(1650,124825428261900238379884582),(1651,257517825333530543611818606599),(1652,1031442526463664276),(1653,13171484235866900856880),(1654,7748766872050630666602952947974206),(1655,77380144799408473029337248),(1656,77380144799408472357863581),(1657,77379554476576516559077533),(1658,14020088513050473963580),(1659,108211478896886720403791879),(1660,9076811516241478590614),(1661,1035945576267300947),(1662,9445881521099733065823),(1663,1873567272162672702),(1664,9445881518900173889726),(1665,77379997225458082443272352),(1666,77380144857962415681773744),(1667,1067447680156934276),(1668,9408852906269715513494),(1669,9408852906269715611798),(1670,4685909893919564873760),(1671,72846082459336082153635976),(1672,1531277205727518788),(1673,71946493676246669305866396131615981574),(1674,2535581006341135292622127065735221),(1675,633902378470248625024578281678),(1676,314470019275912684102266372134),(1677,1139534415213011092),(1678,14093884498192089227295),(1679,1080994217999442092),(1680,314466089898014508338383159316),(1681,9408956492909435797708),(1682,65289669037080275546341511),(1683,574473094970082794893888102536),(1684,9408812373322977894601),(1685,9335025395928628043977),(1686,13208440776058035019846),(1687,34897276695312468453238693811207806528288683573292),(1688,539803519761609985081052635269),(1689,136347965464671),(1690,14020097521898996146236),(1691,208915598762076),(1692,1711436584052031547),(1693,11602029736067659083385934140875356967766721724422),(1694,1720444882952527919),(1695,307042983687519092713074475045),(1696,9408979023553701462238),(1697,9408979020803647135934),(1698,1711436584052072507),(1699,13208337187768711176199),(1700,13134568226422474448964),(1701,1148557009912447198),(1702,9408979023553500029150),(1703,12544240884268099321933),(1704,881516070503235683983752314957),(1705,9408924972110828986569),(1706,13208337187768912502791),(1707,72846340826363998915141768),(1708,3969995471897891329294467802600914741323513924),(1709,940942028867007175288410374204),(1710,108312969494662),(1711,1040449725718405270),(1712,972895727079120967),(1713,1603340298196131908),(1714,1720444884026376251),(1715,5111771402567281864138860839272596),(1716,77380661434359820882550991),(1717,9408979022454189686972),(1718,65894390187793823386845316),(1719,2271899778577775274351287710793772),(1720,74357830281905344559374511),(1721,1139547059999326365),(1722,626471413061253001856599474333),(1723,348491185552484634634799332257669102141602),(1724,72846304000439192561197192),(1725,1117025213370474697),(1726,604183655912936430039030988932),(1727,9076883578782177681577),(1728,38388006895683750760775712),(1729,38388006895682649101434911),(1730,1153060606586691772),(1731,8412697195593711812805),(1732,4949472509843348838667799039115412),(1733,9408961006405741690977),(1734,255046176679795867854066466838),(1735,122408425186410819356295234),(1736,119688342092277903713206338),(1737,1121518367436087446),(1738,9408961006405808742613),(1739,1040449724912705683),(1740,8855446076609772716231),(1741,12987070831177568362525),(1742,9297978721614351212598),(1743,38385793119740276307787798),(1744,8523395679932774949014),(1745,574473094970082794893887996036),(1746,373896278838049340145084588064),(1747,1589821251701473300),(1748,574473094970082798742581878982),(1749,73752444949314404689027219),(1750,29319919527918515347783700),(1751,1080995317645164735),(1752,65289669010057028514799751),(1753,38388006895667805359087654),(1754,13208377720165357969481),(1755,4624924243810295344893577338691719),(1756,4685968444011913281567),(1757,9445881522748665798861),(1758,136352931848208),(1759,9408961008055680303320),(1760,1144046262788169902),(1761,871608923411475773052359835680),(1762,136345952182351),(1763,1067478469435760772),(1764,12027664488512367419431),(1765,11437445232199360462895),(1766,11437445226701466550279),(1767,11807033135619855802397),(1768,13208337187768711651407),(1769,12986944721041146249247),(1770,1148538315999994054),(1771,77078097884011393944461510),(1772,14020088513050138124341),(1773,1076486768202145926),(1774,12987016787982040137801),(1775,92365487071319),(1776,616560638343416474999018791060),(1777,77379554490087314904653984),(1778,1724945734069534770),(1779,38388006967746293205024828),(1780,9187451443338951557268),(1781,7416347806491076534404),(1782,77380661434355418943291554),(1783,76473782561672966145056988),(1784,348491185613331859818718580726797480648852),(1785,9445872513900143747292),(1786,42540427933790804778730351012907417797),(1787,15680241429891131244592),(1788,5192928283521803745930055792517254),(1789,77380144830940816776732848),(1790,756690505009897493),(1791,756683908745666633),(1792,314466089639706037113791438870),(1793,29319919527919614859411478),(1794,1540298698834763798),(1795,968366289130283062),(1796,74357129233564152391721113),(1797,1724948484660625468),(1798,38388006895683748747452445),(1799,9408979019154983493822),(1800,111225344855152483302244369),(1801,63778253305456582278062212),(1802,279805582297411222430007156758),(1803,4990042280206309504225034221305990),(1804,75264118746180302954217619),(1805,15089819494550180372486),(1806,115457101755155197662339103),(1807,309514329740872988338164072470),(1808,756691059329900678),(1809,12986944724889504325663),(1810,1121526065091354820),(1811,9076770979996407218326),(1812,1121515618656649288),(1813,959366237707739270),(1814,111225344855152483302449200),(1815,1148557007496159389),(1816,1121527164602982497),(1817,1031445275377049801),(1818,1148557009912316094),(1819,73752924596188818204934345),(1820,8449622216635707965641),(1821,9445872506202488479932),(1822,77380144848956865694474416),(1823,28412966877254317213392927),(1824,267426484283635822124312592404),(1825,1540353673946374166),(1826,12544240884268099248148),(1827,13134590746619634556964),(1828,8302025743298712903873),(1829,77380144799411771631280288),(1830,77380144799411771564171424),(1831,9224493560170953719986),(1832,38388006967726499579748405),(1833,1387141674270367764),(1834,9003002018649834406021),(1835,9187469459386929922181),(1836,103670074941846170930438166),(1837,25692699239116721896177684),(1838,77380144799411771899830473),(1839,8117540287063193264261),(1840,9408884439714182586569),(1841,9445881521099398504670),(1842,8302025743298712903840),(1843,1878051627853299780),(1844,69218973103236599478550661),(1845,11363577188362316300317),(1846,8523368657784919343254),(1847,1067452079008948356),(1848,9445872506202152771741),(1849,77380587633871626241056925),(1850,77380587606841781669765277),(1851,8449581680390569533588),(1852,70126220906306276448305288),(1853,9335178530960543547549),(1854,7859069666459330330756),(1855,1544768760739938326),(1856,9335065929974743187604),(1857,1950091627557437460),(1858,77379554490087314904318097),(1859,257522057164172478927826354196),(1860,9076770979996205965462),(1861,1148557009375518910),(1862,9408961008055680172233),(1863,9335174015816044224660),(1864,9445854496202495418584),(1865,9335174021313602404500),(1866,9002984002601856114836),(1867,9408879927867479834831),(1868,9408960992110882447510),(1869,19647332235249081641074710),(1870,309504657153557798708773650454),(1871,12986944728738600329247),(1872,9187518998432538239112),(1873,15680200877151237996552),(1874,9445854496203099398360),(1875,9445854496202428293336),(1876,1080994217999245484),(1877,11806353092075787255839),(1878,1121518367436087431),(1879,232751467765222564116929134614),(1880,75264155684704446714396840),(1881,9187577559523157352663),(1882,9076770979996205637767),(1883,77379554490089514531528857),(1884,73753182904656193364926645),(1885,9335137999112780685444),(1886,633902378359595187678180262094),(1887,633902378359608698477062373582),(1888,115457101809195093984813111),(1889,1387190602873348146),(1890,1139528917520589001),(1891,1139528917520195737),(1892,72846340893922941463986312),(1893,70126220906298579530875015),(1894,1130525566757953671),(1895,77380587521266241387331744),(1896,76472860125378542650794137),(1897,15385134050509878386741),(1898,68010268698602297154412704),(1899,1031441426146336915),(1900,77380661308244735987212496),(1901,9003002018649833898131),(1902,77380144857966262831538351),(1903,8302007728900203028615),(1904,9445872495206566863053),(1905,1139534415481462938),(1906,9408852908469007302810),(1907,9445872510601273245907),(1908,8892362086054467592393),(1909,65289669010057028514816133),(1910,8781695141207319584934),(1911,19647332203721134262427668),(1912,11437553318590417354774),(1913,11437553318590417379350),(1914,111225344864159680946511889),(1915,9076798003793396162695),(1916,62871706577752443885592712),(1917,70126147119328882568274118),(1918,2211017883516157902312198535028742),(1919,1062977070777794597),(1920,70126220906302428560302216),(1921,11806353092076257116189),(1922,534855084371945943980223701127),(1923,4990042282019735149658621567631494),(1924,11806353092076257116191),(1925,9076798003793396162710),(1926,9003074085041039106244),(1927,70126147096801536703266948),(1928,72846340934460285912645768),(1929,7932955736241568268438),(1930,1148557009375502556),(1931,77379554481080115246923921),(1932,9335065929974743187652),(1933,1148557009039925461),(1934,9445872506202152755387),(1935,1144037465621381325),(1936,11806479192865823432736),(1937,586853704731496090487578239174),(1938,1144046262788145329),(1939,5192923329041194566386265514852509),(1940,591805464962424588981524570308),(1941,9408911461862038323398),(1942,589329584920792349826102902918),(1943,123314344747336099095494722),(1944,9408924972109151125670),(1945,1135026966690889852),(1946,604186074354943536044875022504),(1947,3791270980257251462960290220463081835398078470),(1948,15385147560759206117436),(1949,119860593524888),(1950,1013429776953188487),(1951,633901773896676362166604251298),(1952,9408852905718818726041),(1953,15385147558008279416877),(1954,1135012671898681519),(1955,945889557857517472536567668758),(1956,1400671166997897238),(1957,28412966877252667945951263),(1958,37783433305411992103944221),(1959,11806208975238779363357),(1960,8560320691628049768612),(1961,4949484888639168088682494141178004),(1962,4686022490505305563183),(1963,314474552969101674194794111049),(1964,12986944727637813633041),(1965,106390084321065885277691933),(1966,1076477972109123718),(1967,5050929127632399317604550258770054),(1968,71637415074307212777652360),(1969,73753035317191154398240964),(1970,12617964804669790674951),(1971,77380440041904638860730569),(1972,131957302001805),(1973,77380587633871625771253917),(1974,12986944727638753157151),(1975,9445746396616225054880),(1976,15385156568508619440178),(1977,77380144799410671918325920),(1978,954875284611965093),(1979,9445872508950931800237),(1980,77380587593332632860598448),(1981,77380144799411771630887057),(1982,41875631329831173031025547995321147525),(1983,108202919607636519910301769),(1984,108202919607636520111628361),(1985,77380144799411771899814089),(1986,77380661380305078736593041),(1987,12618036865013211799574),(1988,107598567378292547061915721),(1989,7424129475846127265390361259204661),(1990,125732454658992389506015302),(1991,7708197100478707265419444872511524),(1992,2576145827361938038853907807453232),(1993,13577312602188096593959),(1994,1139534415213011140),(1995,4503229787095005882048728666259588),(1996,999917878961578119),(1997,8523409192380991725769),(1998,2535563671855448907461402672087084),(1999,16711491614),(2000,309521886228262374873621823536),(2001,633901773896676373163666931885),(2002,1022438075987951764),(2003,136903760986196),(2004,14564368470),(2005,2150158272886700134584118252052486),(2006,1116979029519540358),(2007,111225344864159682557190192),(2008,30830043577577798159613956),(2009,29319808824936074953621524),(2010,136905774579814),(2011,262470492037476332790507159556),(2012,1139532215585317016),(2013,99135754568063921825587268),(2014,93701159728911094555271221),(2015,66801121450496542247518344),(2016,604180029024783608161655898245),(2017,71939646596761015184359593),(2018,67103352950413652806238343),(2019,6247229765882061438279230744051718),(2020,631421661064923781390836826246),(2021,864795044384989340),(2022,8560329705974398263431),(2023,119687567288493311217205314),(2024,631424986976139917556459077794),(2025,19647258425752038611853334),(2026,11363577191111095369757),(2027,2150158272886700121074969509773318),(2028,106390084249006641368277023),(2029,990909029500002437),(2030,66498890031625530464845957),(2031,2150158273491163044391432973639684),(2032,14093884498193834369086),(2033,5071211541165059883753948109504658),(2034,616563660990074482535658275016),(2035,2535581007852476998544656895000622),(2036,2231322579062905063612209149960214),(2037,99135754595085519656919108),(2038,9003074085041039228965),(2039,12617996332616565317651),(2040,4381493223491685054086858595696774),(2041,9335065929974877429893),(2042,15089914069593136472110),(2043,124826276812127629019258942),(2044,2576175535806559587752570792615984),(2045,609136020754362200886062203080),(2046,72846082625991811911721096),(2047,106390158108042179981795401),(2048,343046003027137383000660290911573294743705),(2049,2292182188181463838263381710028846),(2050,309521886043794948981476966473),(2051,1035941177416278159),(2052,12544240880419607224340),(2053,14093884496543895789647),(2054,2150098843603384418180325745795078),(2055,314470925970277394523921989705),(2056,119688342092276803664707650),(2057,68010268698602296885641361),(2058,14647106653327127003140),(2059,1711436585125765173),(2060,14093884498193834369118),(2061,11806425149670295044141),(2062,11806479219254303899693),(2063,12986944723789992796192),(2064,32040297616812779986280454),(2065,14905541226988472623148),(2066,945894393560867997995703517246),(2067,8449599696438547423365),(2068,9076901588234093125782),(2069,13208422760010325221414),(2070,119989097627488584571437060),(2071,119687567144360528807575596),(2072,4706083583113257583045430704406660),(2073,119989023840511190087385094),(2074,9408979023552627589310),(2075,2515281263158786803703400460992540),(2076,12839492374438441771036),(2077,111230030337156604477898832),(2078,14093884496544365289527),(2079,136904231428192),(2080,11363649248705133256724),(2081,227056332455986),(2082,14093884491595489198127),(2083,5050770652565293815616437186347073),(2084,3813571723627890767800320986483685151341797397),(2085,5192928284427612473252007362953244),(2086,76473302878739515617616004),(2087,29319661241965289094422559),(2088,122105418783589787358388268),(2089,8892344063958235553945),(2090,119860593524904),(2091,59243416400319521383055493),(2092,14020088505352482988085),(2093,1387176309222187044),(2095,14905446628856040955950),(2096,756690507694350397),(2097,114859316620739711664037924),(2098,8892344063958369771673),(2099,631425893596686128687995371672),(2100,911158025053409133867278262305),(2101,557140121178733820764601516048),(2102,13134550211474074664996),(2103,810733705034899477),(2104,77380144848953015792959657),(2105,1085469776657326242),(2107,77380661420849020725223623),(2108,633902378359595182179548192902),(2109,633902378470275643323539177662),(2110,77380144857960215047700649),(2111,11363649248705133297709),(2112,17614319690375003757757909580850020358),(2113,92367500337239),(2114,1324114369768120326),(2115,14093884496544566591535),(2117,126034354081518715711144013),(2118,520012275326686678888104799910442517905468),(2120,56494725384528362084999568864028565510),(2122,5152341178370962201361576002699430),(2123,5111761501465224958596606862622853),(2124,136345952182359),(2125,29319845718422571964424214),(2126,136347965202495),(2127,136347965448279),(2128,462801633109047799366691617327193744621574),(2129,1824030971037630470),(2130,74357830281905344559308966),(2131,1117016417478754461),(2132,1117016417277452433),(2133,74958012939022434535219255),(2136,76473450434699700238286993),(2137,168797668312490710580357389383408701423644),(2138,38386973832974677137874966),(2139,633902378470275642222282457261),(2140,136345280765975),(2141,9335178533710396661980),(2142,76473561187226685007012004),(2143,9335119980315284979874),(2144,4685801184391266585330841166086279),(2145,9408961000907847622825),(2146,900773258164101192),(2147,348491351847975831162306061872583793115350),(2148,3023169),(2149,631425893781212124466986320044),(2150,103065612104101949751353417),(2151,2535581006341135292624876180389956),(2152,1873531533537984534),(2153,2576145827664095567139441553227780),(2154,111225344864161882049978405),(2155,38387453497858540018556983),(2156,1013431426018943123),(2157,1661864000788758560),(2158,314470925970250367428062683204),(2159,61146779975913701523868611845883478020),(2160,1384500),(2161,9408961008055076266200),(2162,41875631369449486008200261808541991044),(2163,1474612),(2164,9408979015306290381007),(2165,8892375604549394178212),(2166,1148554259522642124),(2168,16644382774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512983,get4 s2512983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203c824890d2121 0x229c2dc85b316b6 0xd045858f4b1142 0x101618984c71246) (w 0x29a4870890d93de 0x2c165228a57158e 0x2da613f8bd716d1 0x12dc8328c0920a5)) (q (w 0x2c2c612905897af 0x12444f786bb0682 0x11645558a6d1076 0x29cc53d8bd71582) (w 0x2b241898135160a 0x2da44eb819907ae 0x2b1c52b8bdf148a 0x26f455184c721c2))) (q (q (w 0x1166534890c87af 0x2b1c52b8bdf148a 0x248c4f74491a1c2 0xf5c2488a7b07a2) (w 0xc4c5518bdf148a 0x26f48708ac714ae 0x187458b8ec087a3 0x15a426386d287af)) (q (w 0x295c4de83d1158e 0x13ac5ae85e287a3 0x1b4e1b48b7c8923 0x12c430543d187a2) (w 0x29b62e18960921b 0xf42582c58d1e75 0x45c3084b5d85a6 0x269c4d189a51332)))) (q (q (q (w 0xb948708b5d1382 0x14fc7254b6987a2 0x26ac4078e4317af 0x258c08b8405114e) (w 0x26645ae89a304fe 0x4d487089a7134a 0x396a612c3d105ca 0x3c8c71e4cd18732)) (q (w 0xdcc1e1825b1c87 0x203c458877f0a12 0x229c57384b71b7e 0xd0408b89ab14e6) (w 0x9fc4cc840512c6 0x26945ae83131346 0x438426384e1134e 0xb9434b85d9026a))) (q (q (w 0x2da4612817f07a2 0x30965e58fd496d3 0xf441728b69137d 0x392e17283d096d3) (w 0x268c30881f70ec9 0x269c87089bb1382 0x18440fb88da8ecb 0x26ec4e089a30eca)) (q (w 0x7de4d390e11c96 0x269c2ec8c4d0695 0x10144cc434b8fce 0x1a443bf87ad14e6) (w 0x176409a834b1366 0x26ec1e88791134e 0x248c4cc4135a1c2 0x392c09a89a28697))))) (q (q (q (q (w 0x2da45ae8b7d03ee 0x2c6441b8962826b 0xf4409a8afa83ef 0x101617289aa826b) (w 0x1eb2308c2e51345 0x2704348877f0f22 0x40fa3b2c9b30a8e 0x4d41e884c7208e)) (q (w 0x26fa09acb7d16ba 0x2aca09ac1351c96 0x3d7a41bc6970d0a 0xb8409a48db8f26) (w 0xf3c7db413587a2 0x2ffc5e143d187a6 0x22761e1889c9633 0x3eec64783cb1e6d))) (q (q (w 0x64e0c9837a96bb 0x20c412f86ed10e2 0xaf41438f651f62 0x22ec4548ae312ae) (w 0x23d447588f10622 0x2f642768e5b036e 0xd0c13f8399098e 0x333c4f74871999e)) (q (w 0x4d44038b699592 0x413c4f74e4b9546 0x326664c8c549e97 0x69400fc01f07f1) (w 0x396c478830f11a6 0x69613f8bd909da 0x3f5c2d887b7178d 0x3fa408c8111034a)))) (q (q (q (w 0x131c1e486e50fe2 0x1041fd41a58686 0x1fc661288a08083 0x1fbc22f8243183d) (w 0x203c437898702fa 0x426c56c84351202 0x34342d384c71c02 0xa7a121c3490312)) (q (w 0xcec18482bb1c36 0x238421088890f76 0x1f242638bcb2116 0x183c870827f026a) (w 0x10d67a489628577 0xaec868445f8b52 0xdea15dd0e104fe 0x22260c887bb84ca))) (q (q (w 0x27bc22fc11708bd 0x212e425837491c3 0x255c12f86ed0325 0x26244c28fb11176) (w 0x21cc1a18b951896 0x392c5e641939072 0x234c0204873937a 0x3d941e588fd180e)) (q (w 0x2df447088728083 0x43844de8bcd04fe 0x13b485984ea90e7 0x23865e58b5b1faa) (w 0x220a5ecc39f2101 0x13b42758509004e 0x2d6c4078fd50542 0xad445088a71796)))))) (q (q (q (q (q (w 0x2602441c27f098e 0x9a41094c1f9ee2 0x39fc56c4c2584de 0x6445a788889c97) (w 0x8a469d4e7f893a 0xa0c5ec87570ea6 0x10ec1a082ba8453 0x131c630854b2072)) (q (w 0x2cb409a87c921c2 0x131c56486b1156a 0x16745028a69026a 0x367a141c9d71546) (w 0xa6c032908d04ca 0x35442ba83fd0e9e 0x234c458898918c2 0x22a45ad8adf2116))) (q (q (w 0xad445088a515ce 0x16dc2d883430842 0x241c4a8884f0506 0x9fc0208e1b1062) (w 0x120c1cc82d1148a 0x664302860714e6 0x38407189d70b1e 0x438426380d701b6)) (q (w 0x21cc53481350f92 0x106551859d137a 0x16c41a188e121a1 0xa0e13f84c70b6e) (w 0xad47c383392095 0x23ac18388a915c6 0xe642768e5b11ea 0x163c0cc860514e6)))) (q (q (q (w 0xaee13f84c702a2 0xc4421dcfd313dd 0xa0c56482bb13ae 0x1045ef8a4504fe) (w 0x29a409a87c921c2 0x2a8c2ce89bd10e6 0x15ec2c589608083 0x15d685c8a448507)) (q (w 0x2f7c2ba48e185a2 0x301a020cb7d0082 0x1022bac1d307a6 0x9fc21a4041a132) (w 0x43844f782d1148a 0x23fa020c041137a 0x10d65518a7b14e6 0x392a15dc2bb13ad))) (q (q (w 0x2df2483c27f068a 0x1064de88e10082 0x90e22e830f0485 0x41424a8c2651c21) (w 0x7dc4f74b2d8676 0x2b243588ab50792 0x2914539827f213e 0x163c0cc82d10c0a)) (q (w 0x438406b80e113ae 0x26f44398a05026a 0x220a439c59d1546 0x27bc441c5b30682) (w 0x163c62b8b9c97b3 0x21cc5ec90f097bf 0x10453487c921c2 0x1064de88e1026a))))) (q (q (q (q (w 0x241a439c3491785 0x438402090f12172 0x3d2c878404196fa 0x1065be804121c2) (w 0x27a441248e185a6 0x20644018aa70f92 0x10440c88e11476 0x200c62c4825826a)) (q (w 0x238609a8041104a 0x10440b824313d9 0x43844d38825026a 0x38043908c0e8487) (w 0x102390c1890692 0x1c844cc890785ca 0x240445d88250486 0x238456c880f130e))) (q (q (w 0x1c861e583f68487 0x90c470c2e51349 0x90e09a80411036 0x36e24f4c2e51375) (w 0x18f444586ed04be 0x117408a830f0612 0xb9416989a297b3 0x178a62cc041180f)) (q (w 0x31341214b399672 0x27ca121c90718b2 0x9fc1218b3308be 0x200c3e490e118b2) (w 0x90e4128041026a 0x2d6c23289a72141 0x125c2f58911121e 0x35da412c4c71f66)))) (q (q (q (w 0x3e7a483cd7f18ae 0x40da599c0410b76 0x150c304448f891e 0x1db63b680d49a77) (w 0xd0c72581171f3d 0x104169861104fe 0x11aa308cb3321c2 0x1c8479b446b8dca)) (q (w 0x23e447e8b5b11a6 0x2662390c399098e 0xf02599c27f08be 0x7d40fc90bd1ef2) (w 0x12dc4fc86af0822 0x35de17289b49aa3 0x3562660ccc11d22 0x2d6c56f82990f5e))) (q (q (w 0x323c38d8b248533 0x390414c88cf1266 0x27aa14cc3990c1e 0x315c3ef471b8b52) (w 0x41bc4ce8bde9ab3 0x167471f4d7f9362 0x35fc3158e119332 0x35fe3be82931362)) (q (w 0x419c315857b1e7d 0x18ae4ce87bd18fe 0x1f7c4cc83071245 0x35fc4d8862b0bde) (w 0xb944da86850f5a 0x1df47da82bf0f7a 0xb9434d89aa8bdf 0x35fe53987ad0c57))))))) (q (q (q (q (q (q (w 0x35fc1e481f71f3d 0x1df42f782bf0f22 0x117c7cf4e4184fe 0x10412186111c82) (w 0x438462c827f026a 0x90e08c8574826b 0x1e4c34185450f59 0x3cbc4888ffe8aeb)) (q (w 0xf2c79b8e1b16b6 0x125c86e87211852 0x13aa308c399098e 0x267a62cc4c7219a) (w 0x15145094e4185c6 0x3cde5e7899e9cb7 0x1ef43fc847b18fd 0x3d2617e877a98ff))) (q (q (w 0x3d9a7aecf5d03cd 0xe0c7eb4f5f8d06 0x16ec1a98e4a9ecb 0x3d9e3478f669ee3) (w 0xb8c7bcc2e1133d 0x3ed636883569f67 0x267a7dbc7bf0fbd 0x45c7b84e5b9cb6)) (q (w 0x2ed27ddc27f1ee3 0x413431d4fd78dda 0x3eec4f74fe98c6a 0x3fa63c28fe89fff) (w 0x1bec7458fb50e89 0x19bc560426d84da 0x70c31d4fb59556 0x16c33041c3875e)))) (q (q (q (w 0x40e67dd899880b7 0x411e4ee8fbb1415 0x1972707c7091c1d 0x40e44d050498e12) (w 0x413648885e2a097 0x2360ad808f0119 0x383a047d0950cc1 0xc7e18f832506ae)) (q (w 0x2aaa192c0350391 0x26e482443578f0a 0x2e22707c7990426 0x1c48604b89874e) (w 0x413e2c187dea093 0x1bfc37e84310425 0x1dbc3df87c10002 0x84a828c6cf0da2))) (q (q (w 0x52c2ad50538da2 0x37b282ec7630ebe 0x419662b832d0e06 0xddc5cdcb9b1941) (w 0x1f8a833c3431866 0x1eb283ac7bf0b06 0x205c3cb90819cb6 0x422650986950efa)) (q (w 0x117e13f845f13b9 0x2df4844908b9416 0x411c51450899412 0x14fc3d68dbf0f2e) (w 0x1a5440b877d1412 0x42348448a18a11b 0x151a844ca251426 0x42363cb87ad05aa))))) (q (q (q (q (w 0x1fb43f4833d193d 0x3a442a182e6867b 0x36147ba508f8cfa 0xb143b788470c6e) (w 0x1a2436488170efa 0x424616a899e9eeb 0x2df2849c7bf20a9 0x424422fca0b08be)) (q (w 0xf240fb89dca12b 0x425450c908f143a 0xda48488a0b04fe 0x282440b877d16fa) (w 0x32a2844ca252112 0x340c4b6508f8e26 0x33ac7234d038fb6 0x267c16a908a99d7))) (q (q (w 0x426e0cc899ea133 0x1df43de896d11fe 0x3d7a84fc58f0a7e 0x3eec79b4f5f8f26) (w 0x427e84f8a2913ba 0xb54505892313b9 0x2df4850c311133e 0x425450c909f138a)) (q (w 0x424c4b6509f9426 0x6642c788ff1ede 0x271416a845f1432 0x427c070899f1cb6) (w 0x117e3be90891426 0x30fa47fc63d20bd 0x426450c4c3f8dda 0x117e5be845f1032)))) (q (q (q (w 0x1f6a72dc7c1217d 0x4202849c6d50b2e 0x28a434788030f22 0x420622f877d1426) (w 0x1b8c3728e311369 0x411e3cb9046a133 0x1eb284fca0113bd 0x284c3be868f208e)) (q (w 0x420422f909514e6 0x206484a8a1888bf 0x2b9222fca0908be 0x2d8c1e48acf09ce) (w 0x2772572c497098e 0xe645ae50479c46 0x2d6c24b84c70cde 0x2d7648988d11222))) (q (q (w 0x1c2482a8c57209d 0x286c71890930e0e 0x287c3be904716ba 0x27143de8a0f13ee) (w 0x411e5be849711e6 0x98c37382811769 0x1ccc395829f0466 0x255c359830718ae)) (q (w 0x23f43ed87df18f2 0x15742b3855f1202 0x2d8c567866d15ca 0x1df42639047143a) (w 0x1ef450789f7143e 0x2df424b88f3138a 0x23ce5118a291bbe 0x182a572c44712d9)))))) (q (q (q (q (q (w 0x1f826efc5430332 0x396e62b87df1cb6 0x170c00a84df1fc5 0x438c7b789fb0c5a) (w 0x1e442a182d50332 0x27d4191858f0fb6 0x137e3be87bd2126 0xcba316cc7f211d)) (q (w 0x248c5054fe385ee 0x1c2418389dd1bda 0x1df45ef89f5040a 0x33425efc7bd13ee) (w 0x3a9c5058a1b04fe 0xc444cf854305aa 0x1df42638bdf138a 0x267a5efca1916fa))) (q (q (w 0xda428084e109be 0x2712668ca1916fa 0xa6450d8cd12142 0x2f7c50e83c90cda) (w 0x288c3be8b7d098e 0x1f6a5efca2911e6 0x137c6814ae595ca 0x27142a181990b1e)) (q (w 0x1ef45ef80e1133e 0x13844798a291432 0x1df45be83690a02 0x23ce3d78bba89bf) (w 0x1c5ddc3bb1fd1 0x334613f8fd497bf 0xf1424384651989 0x31e45e08064878b)))) (q (q (q (w 0xfc47a88550452 0x13b462f8f2f15b2 0x2d741e287211932 0x169c263866f0732) (w 0x8a662c855f092e 0x286c33b908d2115 0x138450c8229078b 0x283c50f83f50a02)) (q (w 0x21c450d42299446 0x3a447538a0b0cce 0x8a42ec854305aa 0x283c3be863f133e) (w 0x8a65be84df1446 0x19b414c81a51e6d 0x131c1148a1d0792 0x288c5078a1f0efa))) (q (q (w 0x18420d2cb7d09be 0x138450c83c50cde 0x283c50f83f50a02 0xfc67342299446) (w 0x16740c983991c96 0x9fc7dd83430f5e 0x431c30286671436 0x6647488ea71416)) (q (w 0x17642a182d50b1e 0x131c280863f0452 0x288c50787e70efa 0x267c06d80e316fa) (w 0x3ada0c9c0e1138a 0x28642ce85430b1e 0x2874336900f08d6 0x3844cf89c50326))))) (q (q (q (q (w 0x131c26f8a23034a 0x69612f905e8327 0x380408781151049 0x169c50f89dd0312) (w 0x125c4018a2916fa 0x288c0c988191432 0x6245ec8e00821f 0x43c07180db13ba)) (q (w 0x288c5148a19092e 0x20644018a1f141e 0x396a087cb7d0326 0x43c50441938b1e) (w 0x78a087d08908be 0x1b9c37441e38e12 0x12bc04b84548453 0xa6636a83a70b2e))) (q (q (w 0x32721e2ca6d0c09 0x3eb409d445f81e6 0x137e5cd88fa88cb 0x27ba308c10f1449) (w 0x328414f46e98312 0x22c44598b151796 0x2dcc14f472186ea 0xc72412c27f0686)) (q (w 0x1df432f431d8066 0x21562938f9a8cbf 0x3fca438c5251839 0x1a2c8754a6d8a3e) (w 0x2d763bf8ea695b3 0x3e125b9c8071ad1 0x19bc7c44b9b9022 0x30763c68e7497b3)))) (q (q (q (w 0x16fa5a8c52f16a1 0x1df44fa45bf833e 0x31663bf8f6693eb 0x70a5ebc82117ad) (w 0x1e846b841c38f1a 0x317e3c290928f1b 0xdaa194c3870651 0x1e747e8436b8cd2)) (q (w 0x32762918fe49933 0x432a28ec79f0a39 0x204c1364ca18efa 0x204e33e905084db) (w 0x396a662c80520c9 0x1e140c94ce78f0a 0xe0e1c188c08327 0x3f9a460c3851195))) (q (q (w 0x1a8c80148cb8d46 0xe161c283d09ad3 0x2f1a114c6a50451 0x19b423543d18cda) (w 0x2f1e1a690d688d7 0x282675c66919d5 0x1a0448340a18302 0x354640e8d50920f)) (q (w 0x3e020e3cc1d038d 0xc6c65a4c1d8cd6 0x354634c8d50996b 0x35c63be88191ebd) (w 0x17b26f6c2dd133d 0x43a700c18f0ad6 0x16745eb410f9bda 0x1d5c63a4e4b82fe)))))))) (q (q (q (q (q (q (q (w 0x1b945e18d191312 0x31d625390548eaf 0x26c268ccc07021d 0x34645be89a11666) (w 0x396e08782e51667 0x20644e087911afd 0x1df41728e5b0bb2 0x1f048294d7f821e)) (q (w 0x396e62b87df0fc2 0x39d613f8f711f3d 0x34660878d7f1a32 0x43c68c82e51341) (w 0x4d268cc10f05b6 0x17ba6b1c6671ac6 0x1eb433585470bb2 0x26dc3c88803026a))) (q (q (w 0x140427089c11342 0x151e1fa8b7d0efa 0x43c68c8c0705ca 0x4024478892b1ac6) (w 0x43c5be84c70732 0x7dc4cc4d639a32 0x1d942ec85ef0792 0x27044d0880304fe)) (q (w 0xfd428084e105ca 0x34646038b7d0bdf 0x412a3b2cd63021e 0x43c3b28c0705ca) (w 0x28a23b2c10f05b6 0x2d7c8714d19a1c6 0x16ec4394b5f9382 0x1efc2bd90c69ac7)))) (q (q (q (w 0x2c2c4518d629aff 0x3a9e1718a0c9ac7 0x1f6a6b1c3431ac5 0x1d944de4eb78896) (w 0x3eec3088bcd1ecf 0x1d9451889ef1592 0x16a471f8bcc9ee3 0x27bc5188f671546)) (q (w 0x3e063b28b7d0c22 0xc442ce82bb1105 0x2f3449181171c7e 0x3dc47c085d9100e) (w 0x28c43088f6713de 0x1d945348abd0f92 0x127c00542bb96fa 0xb644de46118956))) (q (q (w 0xaee3b28a250576 0x26523b2cb451379 0x3dbc1e24883830e 0x2d162e48de2878b) (w 0x29ec21a83c50506 0xdda1e2caa3100e 0x63c4cb443589be 0xebc347841689bf)) (q (w 0x12745b888889ecf 0x1cc09d4b718322 0x43e0878a249ee3 0x184c33b87070259) (w 0x18b417b83609f03 0x15640b64f859f96 0x3e6e3768b9e9f13 0x372a6b4cd690c49))))) (q (q (q (q (w 0x252e1a186f11296 0x2d1a7cfc8171d49 0x27027ddc77d0f22 0x1df429f90e32072) (w 0x40e42a34fd19342 0x268c7e889ab1342 0x26dc09a866705a6 0x151e599810f16fa)) (q (w 0x268c7e885ef1355 0x26dc09a866705a6 0x151c599810f16fa 0x268416989a32072) (w 0x37943f54547821e 0x17be35486a50d4e 0xb6c08782e50a8d 0x3d2c5be4547821e))) (q (q (w 0x35d2353c10f179a 0x1a9c5514b338dba 0x1a9e2a38a31137a 0x1a9c3b2c5470ec9) (w 0x98c12f888c8d4f 0x29cc1e28b689bcb 0x3844eb81990bb2 0x26f40878bcd0d4e)) (q (w 0x2f325b4c5470576 0x151c4de810f1ffe 0x2ad42ce86b09e97 0x2aac4f7866b1c7e) (w 0x2df450280d72176 0x163c0cc8abd0082 0x2f3435380e113ae 0x2da415d89bd021e)))) (q (q (q (w 0x151c7a58ac90f7a 0x3e8c1058e0e8d63 0x1e1462f8ce70c26 0x19bc3368aab156a) (w 0x1ef440386b11582 0x28145b48f4b1592 0x2af408780410cce 0xaec07089d70b1e)) (q (w 0x151c51886a70a8e 0xd0c50540418eca 0xaee1f2838c821f 0x82683982091c1d) (w 0x1b8c16383390fdd 0x42c33085d50eee 0x2c5461485070786 0x151e2d387a115c6))) (q (q (w 0x68a353c0e311fd 0x2c1c846b18106 0x1f7a3b2c011002a 0x3bca3bbc76f0ec2) (w 0x14e43d648ff8216 0x408c7cd888a96d3 0x27727a5c309061e 0x6dc4ac4f9b8692)) (q (w 0x3d2a7e8d041054a 0x20645a04f4b834a 0x3f9e3df896c9fcb 0x8ac3ec80351bc1) (w 0x2dac5b488471fd2 0x164482a4de18756 0x32242f54ff38afe 0x3bc26b8bc49913)))))) (q (q (q (q (q (w 0x39c62ca8e709fff 0x13da18fc31f1651 0xedc6018b29806a 0x1ef44b58b0ea007) (w 0x3dac4cb496b8f0e 0x15fc2c88f3a9ed7 0xddc0d2837aa01f 0x3c5a81cd023034b)) (q (w 0x19e45b54f178a66 0x16444b050478c26 0x91c109504b8afe 0x204e40987dea09f) (w 0x408a828c3490869 0x6fc601505384c6 0x2bcc65250658c26 0x1fa419c86e30baa))) (q (q (w 0x169c2a3875106b6 0x151e58a8ae30f42 0xdf23d0d05f1fa1 0x417a579c37720a6) (w 0x2bce81c8af303fe 0x23be47785bb1c09 0x26f2652ce231331 0x106a7e8c99f180e)) (q (w 0x1a0c5b450398972 0x1e4c50a8a1320a7 0x414e3c99052a103 0x9fc844c9631331) (w 0x27042d38b94a117 0x4222846c7af0f7a 0x98c412508f9152 0x31fc8075093861e)))) (q (q (q (w 0x267a7decfbd063e 0x1044d68fe50d0a 0x20cc614500f8f26 0x17547d883c31782) (w 0xa1c08c81cd047e 0x269c31f8ef3057a 0x20ce371834304fe 0x3dae18383111ed5)) (q (w 0x20cc4508bcb053e 0x1fbc3718e311366 0x169c13f908d06b6 0x1044d687870686) (w 0x22a4845508d8d0a 0x269484689892117 0x26f480789b1133e 0x18f2846cfd11342))) (q (q (w 0x2f047a381190222 0x22844538bcb101e 0x424c44589b31066 0x1fbc3dc86ed2132) (w 0x26dc4d38b9506b6 0x1a141a185a704fe 0x20cc84789889067 0x26ec4d289b104fe)) (q (w 0x26848468817133e 0x3de47e889bd201e 0x1e1c7b54833937a 0x1e1c2ca8d589e8f) (w 0x224c57390889ab3 0x9fc4d28f47053e 0x26b440187bd1342 0x3f4441989c10082))))) (q (q (q (q (w 0x20ce4de8f79137a 0x2f1427b897309fd 0xe2a4b9c5950f0e 0x2f162188011002a) (w 0x13f27b5c3b70762 0x2c6c38015071e 0x151a7bcc4310022 0xb2c51241df83be)) (q (w 0xef40028b2e8597 0x1b245ea8fa508da 0x151e13590a50d9e 0x206429a8b5d12fd) (w 0x1354218838c965f 0xf941d683a509ae 0x106420d84f907ba 0xe3a7d2c6830a72))) (q (q (w 0x135c33088f7035a 0x13dc01684030eea 0x1a0c29c8fa509f2 0x246c2f544038f26) (w 0x396445184dc91ef 0x39662d383431de6 0x3c9c48381dd0a8d 0x3e7c29c867d0f26)) (q (w 0x205c2ca8e5b0dfe 0x204c73845478efa 0x205c3be8595064e 0x29341708a149027) (w 0x14d47cf8b2e920f 0x52400a4b2f8efa 0x3c9e6628bd29ce3 0x151e409854705cd)))) (q (q (q (w 0x204e52d82e11451 0x296e21184270b9d 0x35644dc800f11b5 0x184c718870905ce) (w 0xc8c4b58e2f20a6 0x1df440185950fbe 0xb4c50a48db8f7a 0x20c442c80e69c5f)) (q (w 0x133c7f74859934e 0x26944878ca49f4b 0x125c34282e103be 0x1044d68b2f1362) (w 0x46c267850683bf 0x77c4cf411b90b2 0x26f44e089bb01ae 0x227461441df9066))) (q (q (w 0x30b41ad87ef039a 0x169c5738ae3162a 0x313472c45078686 0x270417089a5113b) (w 0x1044d68b2f1362 0x77c4cf89a301ae 0x77e4de89a11066 0x2276623889d1345)) (q (w 0x26ac829881b134a 0x26c43c389a103be 0x1044d689bd165e 0x77e4e0883301ae) (w 0x30ba614cc471379 0x2df413f83430a0e 0x30a44d18547132e 0x26744d081df0cfa))))))) (q (q (q (q (q (q (w 0x26b44de8b2f1362 0x270441980d70082 0x26744048fbc83bf 0x1e6402089ad0f0e) (w 0x25b452d89fa8a0f 0x16546ac88db0416 0x200c3cc87bd0f0e 0x20e408c89fc9013)) (q (w 0xcec19f8263110e 0x22ec571837706fa 0x63c2f5891b121e 0x20244cb80dd01b2) (w 0x269c28083691e8e 0x268c3de89b7133a 0x125c4d087d7188e 0x35c59789b11376))) (q (q (w 0x200c82989ab1066 0x26b43c389bd03be 0x157459c48098082 0x20244d2831f0a0e) (w 0x26744d089bb092e 0x35c59789b10fae 0x200c82989ab1066 0x26b43c389bd03be)) (q (w 0x3f2c79f431f8082 0x63c1b6855d0fbe 0xce44cb89a50622 0x19f4745854704da) (w 0x1ef43c3899d063e 0x26c43eb8c471006 0x26f441980d7165e 0x268402089ad03be)))) (q (q (q (w 0x9b60c189dc83bf 0x263218fc2d11449 0x151e511850784ca 0xfac332847f00c1) (w 0x1f5e260860287d7 0x10c41c7838b1e31 0x12c4008800b002a 0x2e9c3058f6f1232)) (q (w 0x202640e85370b0e 0x3c6218fc31f1489 0x3b843b88833877a 0x4dc33b860b218e) (w 0x161c40c8d7101f6 0x3e7c3c98b2f1fca 0x39da46dc7870a7a 0x1b241d5868b1e1a))) (q (q (w 0x135427a49a18f0e 0x296e3c3857f13fb 0x2ce618380d71ca5 0xd4c08b8b871615) (w 0x45c5c38962974f 0x2b8c5814b8784fe 0x13543bd4b0395ce 0x6be0d781b10862)) (q (w 0x444fd838f1e91 0x6bc2e780150016 0x6be83d87bd0f0e 0x277450983c9170d) (w 0x1a5434b8a1d1d4e 0x167450486971416 0x18540d787011a96 0x1a5c34a86891232))))) (q (q (q (q (w 0x14f46698f9f05aa 0x1e442ec87870a02 0x8145b341af9b76 0x173e7f18ca08363) (w 0x441c7810509f9 0x3dac21880150016 0x13d227ec7870daa 0x1e1c3ed8e571b8e)) (q (w 0x30be34a8b6896cf 0x311e3c385951ce5 0x1d9c3b587a516cd 0x2d9e5c7899e8f4b) (w 0x2c3c4b6844d09ed 0x412587c7bd0f0e 0x6844044c4d802a 0x3de40058c4c9ce7))) (q (q (w 0x182c7b789190962 0x1e1c193837f1ee6 0x13d2626ce730b0e 0x170c7314f0d8ee2) (w 0xc7618e80b69e93 0x3de25d3c5bb174d 0x24643c384ff0d9e 0x1e1c72a88329ef3)) (q (w 0x310c77948338b0e 0x14ec6954c43822e 0x14dc0d08adc9f7b 0x14dc07e8b0e95bb) (w 0xe3c78c4fef8b0e 0x3dac218800b002a 0x14dc76885c312d2 0x25a678d86d50b0e)))) (q (q (q (w 0x10c4008838b09e9 0x1dc407d80ed1dc2 0x431c4bf860b1afe 0x161c3c385370342) (w 0x14dc0d08f6e9e37 0x2b744b48ae4a01f 0x25a63de85870f0e 0x2b76299849f0c01)) (q (w 0x3c6a844c0c70209 0x196a78dc587201e 0x12ac300508d88e2 0x6c42e7508f8a66) (w 0x1e4463f82dd05aa 0x198c3b78eb8a12b 0x1a243648df31762 0x2ec61838ec28cc7))) (q (q (w 0x236c09b87bd1a05 0x14d44bf85870f0e 0x340e3b8883291b7 0x313471d87df0d9e) (w 0x182a626c5870f0e 0x1f7c5728eb986fe 0x3b8475c8d849d87 0x3b0c3b8883309ea)) (q (w 0x31362c38787189a 0x371c75cc7711e31 0xaa40818e3b0fbe 0x28a462189dc8207) (w 0x287450983c91412 0x12945b986010b3a 0x4dc7498f79098a 0x1e9415782e71012)))))) (q (q (q (q (q (w 0x14d47cf83690b0e 0x1e1c0814c438f0e 0x3b8468141038b0e 0x3b0e2c3878715ca) (w 0x3a4a7bcc7671fc9 0x14d42c387871be2 0x1efc45e8a5a9be3 0x18bc75c48bd8f0e)) (q (w 0x161c3c38e3b0fbe 0x13f47738f189d73 0x13f62c387871ed6 0x44773c431071d) (w 0x3ffc813877118be 0x161c7b584fd1e32 0x1f7c75c8f7889fb 0x3ae629a85870f0e))) (q (q (w 0x288c509866d1439 0x3f8c7e5862c9e33 0x1e1c5ce896b02ce 0x17248744b9d8b0e) (w 0x9fc4b189dc9ef3 0x2c044b384dc9fcb 0x3f9226ec353022e 0x243c7b649679152)) (q (w 0x63c4e14b019606 0x216284cc1891fcb 0x1d442354fa59f4a 0x14ec27a43d187a2) (w 0x3c343ef446b8756 0x14ec73b4f0d8f0e 0x42b61a089dca143 0xdf41bb82631659)))) (q (q (q (w 0x16542058e7aa15f 0x1b9c1e78b248817 0x42ce07b84f6879f 0x42e625784a320a9) (w 0x21621aac3550fdd 0x6144f050bb8046 0x214349841aa17b 0x40b285fc3ab0a76)) (q (w 0x3074558502d8222 0x1a9481d50c18d4a 0x8fc268503b8d46 0x430460e8c69110a) (w 0x20d4267829489a3 0xfec010806510a2 0x269c1e48cf707ee 0x33de2518f00852b))) (q (q (w 0x42ba780c7751711 0x18f2857c8ab20be 0xeac20a50c19782 0x1a4c5b544158d26) (w 0xeac15d8416a197 0x419429d80851dae 0x85610a8fc68577 0x6ae82381ab0575)) (q (w 0xfcc0088f011f79 0x42fc52d841708da 0xeac3c3853b010a 0x3c06005838e8577) (w 0x28244e28af713b9 0x3ef629d90b295ef 0x3c3a823c19f0c05 0x2e74305506581f6))))) (q (q (q (q (w 0x2c3c7f78ae50ed6 0x1e1c3de880714ca 0x14c2084a658b0e 0x25a478d4b9d8836) (w 0x25a62c3881f201e 0x3d3a26ec5bb09b9 0x12b40054f1b8622 0x66c8094f4f8942)) (q (w 0x403e0fa841a9fdf 0x2162809c2ab03f9 0x92c0fe50b38182 0x434629e8fbaa19b) (w 0xdb286bcea71449 0x27140c783430622 0x437650c8cb91452 0x4386188818f113d))) (q (q (w 0x1574504850121b9 0x334c3b587a51996 0x435c512853d21a2 0x288c1e88a28a1a3) (w 0x140450c8a1d1972 0x289440188171426 0x2f3c51250d1a1a2 0x6bc50c50d1a1a2)) (q (w 0x4344350869f102e 0x2fd20d7d0d706d2 0x3f7a60fc4cd183e 0x41540db839708ae) (w 0x1acc36786271a92 0x43727efc60f143e 0x4376280855d0b2a 0x43743f08bb109fd)))) (q (q (q (w 0x224c4928c1f1fbe 0x183c1a18e591fee 0x287465c8a1b1452 0x269c13f85011432) (w 0x14f448c86671412 0x4344350869f102e 0x282c50981af21ae 0x267c86886a105aa)) (q (w 0x99c41e888e835f 0x28346218bce8d43 0x267c739881d144a 0x20cc21185d6911f) (w 0x35fc86386010ee2 0x14dc2c387871d86 0x175c40c8a248baf 0x140429b896914ca))) (q (q (w 0x14d43d287ac8baf 0x1a7c2eb89bd1032 0x6bc2c38787111e 0x175e6f68a24835f) (w 0x23cc5ca41af835e 0x243c45d8b1506ee 0x77a3d2c3431236 0x1e4c669888f8bae)) (q (w 0x289440b81af0cfa 0x223e44781ae91e7 0x109c07b85cf20f5 0x14044b5896d161e) (w 0xb7447983690f0e 0x6bc51287930a7a 0x42547f945cf8f7a 0x23cc2e783690b2a))))))))) (q (q (q (q (q (q (q (q (w 0x3dc4b945cf944a 0x223c2e78a2892d3 0x77c29e89688b9f 0x1e942f5488f838e) (w 0x282c24b818f21ba 0x42045048a23138a 0x1e1c02081df05aa 0x2894479888f0fce)) (q (w 0x175c2e785a7035e 0x43c51445cf9432 0x175e22e89dc821f 0x223e51487a58622) (w 0x26344b4c3491cfd 0x25ce4e2819513ba 0x102c532c3070bad 0x3dc665877112e6))) (q (q (w 0x28a465c888f138a 0x200c2808a091446 0x28644cf82dd0a7a 0x102e51285cf11e6) (w 0x102c0ef82d71419 0x289475381af144a 0x236c0ef42d78816 0x14d45978ea50206)) (q (w 0x6bc3c385011032 0x1fb2081ca2505ae 0xa720d7c7b9069a 0x21f40db883f0612) (w 0x46483f81a71f62 0x31e46388287056a 0x249a0d3c27f1152 0x198216bc66f0732)))) (q (q (q (w 0x40ea205c3e10d0e 0x287a2e7cabb092e 0xb043fd47ed85a6 0x438a447c7a30b8e) (w 0x147c28948db8a52 0x376452a48f389a6 0x1fb455e4927945e 0x25ce3b185128fdb)) (q (w 0xe2a504cb171bb1 0x314c2754a2f8d5e 0x1fb63f68a4094ab 0x25f2520c6830cb5) (w 0x882587c56d0636 0x81421184ad0522 0x27c44a6845c8443 0x282a52cca591586))) (q (q (w 0x2b0e0c483770682 0x2162597c5ad0bd1 0x20e446e89050aca 0x2c6c3f54565934e) (w 0x224c63c8b1512f6 0x1ec413f829f104a 0x227c3098fec9637 0x33d40aa86b31436)) (q (w 0x2ec63d8861d1bb2 0x421c60fc0471f61 0x22a458a8ef3057a 0x3745d8897b12de) (w 0x30dc50e8b1b01b2 0x20845148a230f62 0x289c4e28a19101a 0x1ea43d382e5134e))))) (q (q (q (q (w 0x2ec65c7827f129a 0x310e08790e31431 0x32e627b906509e9 0x1eac1728c431761) (w 0x282c16a87a90f4e 0x285a5d8c2d505ca 0x10ac64e89dd12c6 0xeac27c8d670a9e)) (q (w 0x18dc31c87750c26 0x1f4c0d980d70d66 0x2f2c575829d053e 0xdf445888b315ce) (w 0x9fc2ec894d031e 0x273a621c2e51746 0x35c5738b9112c6 0x62456188fb1162))) (q (q (w 0x15742b689c30682 0x8c4cd496384fe 0x177c87088fb0f6a 0x27144ee818f0682) (w 0x310c131825f143e 0x253416a82e512c6 0xb94511861704fe 0x2e3c50587ab144e)) (q (w 0xb943d387a905aa 0x2bac3e9499b9762 0x2bdc50d88b30d6a 0x266c5138a2312c6) (w 0xb54505894d05ba 0x258e5d88b8f05ca 0x2bdc50a8cb51165 0xb5450582dd1746)))) (q (q (q (w 0x266e4b18b8f05ca 0x63c1a080e111f5 0x266c4ec89f1151a 0x282c13f894d12c6) (w 0x2e3c17282d51762 0x15b46598a2892c7 0x11744ed499b831e 0x202c52c899b1386)) (q (w 0xb8c50589630e32 0x2e3c4a682d505ca 0x6442f5494d9762 0x266e2d489e492c7) (w 0x29661a881d117c5 0x2b0e3ae876918b5 0x53257bc8071a2d 0x2f8e06782fb02be))) (q (q (w 0x8c4115815d0075 0xffc204838d040e 0x1e14289805d0dba 0x2f8c3ef87e10eba) (w 0x2464260403b819e 0x2b92621c4270856 0x1efc62184b71c72 0x2ecc621c4d50af6)) (q (w 0x43243974c9d9516 0x9941a1837b196b 0x26445498a390dca 0x1e5c5d48a4f1532) (w 0x12dc5728c590f2a 0x1f6c35984831ebe 0x1e1c62149918efa 0x83e107814c9533)))))) (q (q (q (q (q (w 0xcba01dc0cf0076 0x3e8c17d863b054e 0xffc20387df15ca 0x145c28a875d0ed2) (w 0x109c26c8ee30076 0x66430084b70f7e 0xfc201dc57b0c0a 0x2f8c0a68515001a)) (q (w 0x1741f842a785f6 0x1f7c3ae8ffa9753 0x6b410942a7854e 0x4a41f88f2d0f1a) (w 0x1cdc785851300ba 0x1f843ae86d10e76 0x52c0af87770fbe 0x181421584d91dc6))) (q (q (w 0x15ec3df81490c02 0x1cdc161865c8da3 0x4a43bb87e10e76 0x3c2c02e80cf17c6) (w 0x136477182a70f3e 0x67430087bf0856 0x12f40d1857b0c0a 0x1f8410387850dba)) (q (w 0x33c5f1814d0fbe 0x10ac153879f1e16 0x180430287bf084e 0x67677184d90af6) (w 0x6740cd86d10981 0x180430284270856 0x1044d7819d8af6 0x26441bf87de8587)))) (q (q (q (w 0x1b4625c817f0efa 0x18143df82c3137a 0xb0e020857b0c02 0x1efc368803b1535) (w 0x3b4402086010c0a 0x285a01dc57b0586 0x3bca368ca9b05ca 0x1e36522827f0fe2)) (q (w 0x1e7c3f8c1311e15 0x1b4426c8ee3054e 0x10416181990076 0x15ec30287bf0856) (w 0x2f8c5d987de8077 0x664153879f1e16 0x10ac26c8ee3033a 0xec2bd86050f7e))) (q (q (w 0x156c17d815c833b 0x15ec3df84d51d02 0x2b943488a1482bb 0x1f6c30087ad0e76) (w 0x261c1ad850c854f 0x5e4435886d0faa 0xd4c2dd81170792 0x2a3c51b8a85027a)) (q (w 0x1e443cb87930ab6 0x29bc54582a70ed6 0x1f7c0ae89e514fe 0x5fc3df819d1766) (w 0x57601d857b0c0a 0x68c19782d91429 0x156c17d815f06fe 0xec25c8a990c0a))))) (q (q (q (q (w 0x57425b84271f46 0x1efc2bd87df0c02 0x1dac62c8c9c82bf 0x12e43df8ae502be) (w 0x15ec300815d096e 0xee01d8bb30076 0x2eca0aec013041d 0xb2a0afca9b0082)) (q (w 0x207c6264179859e 0x83e1ed8512833b 0x147c53681051d01 0x2b7c6a442a789a6) (w 0xb2e1cc8d488587 0x285a167c4770e91 0x149c10742d98082 0x17146f1420f8b8a))) (q (q (w 0xb6450a437f8a4e 0x23a402088d885b3 0x144c3ba86648e77 0x1dd4289481f8f3e) (w 0x21ae3c2863b08c2 0xfc24c8c79b1a99 0x2c8a54cc46d0022 0x12cc82a4be386d2)) (q (w 0x31362e28e849887 0xea528c75d14a1 0x1d744b94c9d8b82 0x334e3ca89bc92e7) (w 0x4a2670c76719c1 0x15542e94d17800a 0x1fba6bfc5150a32 0x18e26f1c5ab0dd6)))) (q (q (q (w 0x3faa739c3ab0d26 0xf9c7954e858cda 0x1ad47e34ea78e0e 0x35144434ed18d7a) (w 0x1e6c2e390349e5b 0x1f8c3de882c9ebf 0xb40fe4fa38fc2 0x46a7e3c1bf0c76)) (q (w 0xb94457411b9f4a 0xd0c3d88fa09f4b 0x22344a486c69f43 0x33562498cd48d8f) (w 0x22c27efc5a707a1 0xc4422e427384e6 0x3fb633b863a9fd7 0xdb27fbc31308b9))) (q (q (w 0x3fee0c185a90ada 0x232a81ac18913c9 0x330a81dc7b50f66 0x33f42854cc38792) (w 0x28ba583cae3160e 0x365c29784111d6a 0x3a92517c3e10f3e 0x39bc4234cfd9042)) (q (w 0x39be344877f0c76 0x3e92832c8c7110d 0x3e00780090026 0x11c06080231f61) (w 0x41ee18983749f63 0x41fe3c888030c59 0x3e502800f1339 0x26424cec52b0c11))))))) (q (q (q (q (q (q (w 0x15743e949918b8e 0x42061c9862309ee 0x37466e883c707ed 0xb163de88050589) (w 0xa76ac58d1da9 0x425613f80db01c6 0x40ca5accb5905d1 0xf34327503381b6)) (q (w 0x11b41f8464f83a6 0x20542e3899ca18f 0x3ebe86d8fae933b 0x125c2b482d72099) (w 0x369e6d385e2a193 0x36e2868c34d1ac9 0x372432450d78dca 0x162427b464b8c96))) (q (q (w 0x436e2e38cf89b93 0x300432e90e30605 0xc0e3c9877f0cee 0x3c3286ec4450c09) (w 0x182c0b38e3b1b8e 0x161c4bf8ec3020a 0x17042bc8604a1d3 0x43be27387d2a1d7)) (q (w 0x10c2205c79f0815 0x43a2878c5850af2 0x14a428950f38a3e 0x3e944b050f58f2a) (w 0x158e2b187ce9f4b 0x43de296869b1f75 0x3a7287cc8030e2d 0x15a442c4e9d84fe)))) (q (q (q (w 0x10947d28f3aa1f7 0x3e96007842f0852 0x198432d82510e29 0x43fe2918de8a1fb) (w 0x178a880c78f09e9 0x171c87a51038ad2 0x441e34181e6a20b 0x44263c0858909e9)) (q (w 0x31f418c81b520b5 0x416e334813498fb 0x13d2883c793220d 0xb5c7c6510b8a72) (w 0xb9400b42d7892e 0x1e0429e90009f1b 0x3e367c688aea003 0x1726e4c5371b91))) (q (q (w 0x170402e510d8b8a 0x1f141048f2aa21f 0x1bec340876f0f86 0x3a12104c8111cc6) (w 0x31ae26384e918d6 0x316a731c8070075 0x222a795c4111ec6 0x2f727b1d023208a)) (q (w 0x13ea5eec7510e9e 0x2f743e5502381f6 0xa7c07181b88f97 0x41161848281053a) (w 0x2f2c7ea80e117f9 0x2c7c64bfd96b6 0x170c2558f3d002a 0x20343028f6f0c16))))) (q (q (q (q (w 0xf746d44f8d8a7e 0x1d6464043dd8d06 0xa8e42482a30ea6 0x21265e58aeb20c5) (w 0x25fe29a8df112fd 0x1dc42268df50f59 0x13e427b84ff0ed6 0x97427444ff8f0e)) (q (w 0x13ea12ecb5b15be 0x18c40e44c819ea6 0xeac0e446318072 0x13da6fac4f51caa) (w 0xc96318868f064a 0x3c3a318c0391651 0x37d41928b298756 0x72631881c90f02))) (q (q (w 0xc9605e84730165 0x227a239cb291ced 0x1d4c67a46318626 0x31e44bb829d0ea7) (w 0x1ad4723892f1256 0x37d626990fe9653 0x2a625a6cb4d1259 0x181430485790b0a)) (q (w 0x153c23a8f6a9c8f 0x1e7c2698a870a32 0x196c23d85129ea7 0x11ec28a50638f3e) (w 0x16c0f350ff88ee 0x164c2c0800a80b7 0x1e7c1f38cd6a223 0x36ae3c78daa99af)))) (q (q (q (w 0x36aa889c5851219 0x32ac0b84dab89ae 0x38648744cab82da 0x206438b86970d0a) (w 0xbae53682eb05ce 0x2dc16381ef0111 0x88c1b2800d015a 0xcbc1538fcb0346)) (q (w 0x302c60487c102ce 0x161c3c387db0fc2 0x108c5368dc71d02 0x3e54419844f0886) (w 0x67417587a30a32 0x121c247408989a6 0xb1e2e08f0a833b 0xbae25288210c01))) (q (q (w 0xcbe3bf86131fd9 0x13e2247c3ad2045 0x1dd431d48338b02 0x14e41d5868f1cee) (w 0x372607b8dc89b8f 0x1e3c26b80f109f1 0x246c42f891081e3 0x14b434a8b3e8f1f)) (q (w 0xd5e3be835690bf 0x15945cb84670fd5 0x8c06c8047162a 0x23ec74d85731162) (w 0x30cc65983770c62 0xc5c1a187b104fe 0x1d8c4478d0a88cf 0x1462447c8db0ebe)))))) (q (q (q (q (q (w 0x10ac2cc4fed823e 0x1a3c77d50238846 0x36062d38d809df7 0x35b66b683db0015) (w 0x43f4211847107b9 0x1ca45cf43dd9482 0x382c5cb472994ba 0x11b428a49c7938e)) (q (w 0x17147b786010262 0x109c2c680989483 0x382e079813a8133 0x146a88ac2570159) (w 0x2f288bc37f0262 0x24a41655119805e 0xd2461e511b92ea 0x2f765ee9004a23b))) (q (q (w 0x1ec456b8b171589 0x212e1a0884aa00b 0x17a24fec78113f9 0x1a6c5b4511f95fe) (w 0x448e29882e6a243 0x19a424b8b4d0595 0x36443db8b56969b 0x231e46288c7110a)) (q (w 0x412892c817185d 0x42246be5127800a 0x22a449a8c6ea253 0x2b7c624900898df) (w 0x3bc8444c4996b6 0x29b4044897f21e6 0x280a044c5291032 0x3af2501cea50ec2)))) (q (q (q (w 0x25cc3af83db07c2 0x149c40685c711b6 0x194488250f38f2a 0x3522895c7711d9a) (w 0x44be35a912d8cd2 0x36b62b484c71b59 0x262ecc5d0bc5 0x30ba680c7911a02)) (q (w 0x14b47464c2f8f02 0x414e3c09052a263 0x1fac4c48c6f1305 0x231e463864a98df) (w 0x3523e5d11b0f95 0x155c3bd40d5851e 0x32e06380cb0a2e 0x3d4c068c0d10ef5))) (q (q (w 0x32c27c84fb0aa6 0x184c3cf878b09a6 0x19d636586748aaf 0x3bde6ea8ef707e1) (w 0x144a7a9c47f2229 0x382288ac4d30a4a 0x2be43f24e098f46 0x44ce238846d2237)) (q (w 0x1e5429184d30a25 0x24c458a8ceca26b 0x351c6e64ced8dca 0x1f8c39a87de9a8f) (w 0x44de3a8903c9b9b 0x104289cc0250705 0x148476283ab1ada 0x44f66b68514a277))))) (q (q (q (q (w 0x184c33c82510cc1 0x1c3c38a879f07c2 0x44fe03784128e1f 0x2bda57ecafd2079) (w 0x1ec7094af78b8e 0x3c7e2118f1e9c27 0x17346a0c79b1a81 0xe5465151418e02)) (q (w 0x276116809c9947 0x8b6309867b1f99 0x75a1a9c35314b9 0x39b2061c54d0186) (w 0xf7c20a41d787da 0x405446e441580e2 0x15362d386ef159e 0x26a435a82c312a9))) (q (q (w 0x3dc5f842c38cd6 0x364c063838c92ab 0x222a5f8d1351d5a 0x348934e6d847e) (w 0x13d4064855a9f9b 0x40563e18ebc8193 0x36ea885c7812215 0x9546204dbb900a)) (q (w 0x3cfe3de87fb1e7e 0x148c72b8bf11721 0x66c301512789a6 0x45162428dd2a287) (w 0x451e3c388051e7d 0x2c3a129c2530159 0x314c42e4b0f8f62 0x2d6c48d8c7901c2)))) (q (q (q (w 0x3ea427c485d9222 0x18140cd8fc898a7 0x1fce3fa87f30c02 0x1fd656f8aeb1ab5) (w 0x2626adc66f1de9 0x3f260cc800701e6 0x2e66309867b1731 0x4526019844f0775)) (q (w 0x2ffe4398bff1a59 0x41ca57dcafb144d 0x41ce3a587f70f8a 0x88e17b8223209d) (w 0x3d32268c63f09a1 0x35542a64f4d831e 0x2b3c285839d099a 0x1f5449a86bf0c52))) (q (q (w 0x169c4c0898315be 0x19ac7ab83c90c1e 0x15341ce801e9aab 0x142c35f8047099a) (w 0x19ac6348acf183a 0x2b7c2d383c91aaa 0x24d446887d51302 0x75200fc60f1306)) (q (w 0x2b8c28585050eaa 0x162478b454d9262 0x1d547434c1d8336 0x3556276875918d3) (w 0x2892421c4d91085 0x2e7a33dc67b0cee 0x1044d745bb8b76 0x3dac31a4f17935a)))))))) (q (q (q (q (q (q (q (w 0x2b1c32c89d69eaf 0x2892518ca8b1462 0x1e2c7ab504f85aa 0x452e0c48fae9eaf) (w 0x2a6a168c2d1209d 0x267a827ca8b0082 0xb44614514d85a2 0x13d42c08fcc9853)) (q (w 0xcba8a7c4d509f6 0x184c7b58f570db2 0x3ec21446d98cee 0x161482a515181da) (w 0x10dc5da51538af2 0xdf41bb87d3046e 0x436a10bc2171a8a 0x421415b44378f36))) (q (q (w 0x1df40af5085856a 0x3e7e3be8f9e82bf 0x398a501c80b1405 0x65422f4e638b86) (w 0x2e263c28b8888bf 0x423a5b4c78116d1 0x20646f8508f8b0a 0x3ae640c8eb89be3)) (q (w 0x6aa235c78b08d5 0x14cc5c641ab8d26 0x6860d0899c971b 0x44224cec4d9221d) (w 0x20644bf50db8a6a 0x3bee29c8efa92ff 0x44827f6c4db1fd9 0x1e046e351098f02)))) (q (q (q (w 0x443e3be91249b8f 0x2552890c5cd2265 0x394461b49558a6e 0x100e3c08402986f) (w 0x198a45ec57f1179 0x1a8c36346638efe 0x72629c81c88d8f 0x418a04cc0070131)) (q (w 0x14ac5204e5187ce 0x418e2e6911a9483 0xaea1e2ca730789 0x184c18141ab8356) (w 0x6b60d68a2e8577 0x26f212ec39904b9 0x1e2c65c430396be 0x2d7e18b8ffa945f))) (q (q (w 0xcca65cc77f1bc1 0x60404643339f0a 0x6063c983dc811b 0x85a1eec9a72129) (w 0x92405642179a6e 0x3bfa124c0bd016a 0x139c82c88490d66 0x37861898aeb0726)) (q (w 0xc4655822702e1 0x114c1178caa8063 0x13ac69b9138844f 0x1a8c493422f89d2) (w 0x249e1d3867488a7 0x34de40887c31e91 0x27c25dbc35f176d 0x2eda4f8ca4709ba))))) (q (q (q (q (w 0x30145154bb78f3a 0x3bfe0058fa4980b 0x1f3a1a9c5af06a5 0x3cfa7a4c7b30a96) (w 0x3e162e3880712e6 0x32627fdc48d203d 0x1c4e103820b0e26 0xad2562c7b11589)) (q (w 0x2dba177c2f105de 0xbc63cf86130cf2 0x2dbe2e388070c09 0x32663cd85c700b9) (w 0x3b6a71dc81d1c75 0x1a247594edb81de 0x42561708a4aa03f 0x182c88dc4b31215))) (q (q (w 0x66c2948cf3189a 0x13f645e84fca24b 0x2d0427e90b121d1 0x30747b782e70f2e) (w 0x14d476d80f701fe 0x44945498041150a 0x66c2c788190efa 0x43a640c8ab489fb)) (q (w 0x66c0208a9319e6 0x446e253911aa24b 0x449488d90e90c15 0x1caa874c19b0b1e) (w 0x14a455a51258d8e 0x43a60208a9321d2 0x44ce25385c50c05 0x309403481db03f9)))) (q (q (q (w 0x1f6c19184fd0c66 0x3ae40c988bd188e 0x3fc3df8a5b085e 0x3b6c27f911b1d86) (w 0x182c60e81c72162 0x1e1c55a88190a6a 0x27fc0cd90e9150a 0x35c82844fd8b1e)) (q (w 0x3a4c5298307030e 0x311c3ef8ab913d6 0x16743df8e630aaa 0x163c7b786051216) (w 0x14d40af84fd1326 0x2ad440c81c7145a 0x15565498041150a 0x3b0c4bf81671d71))) (q (q (w 0xec485849f094a 0x206477085550bee 0x1045428ab50a6a 0x442450e45559526) (w 0x3ae46c28767077a 0x3fc0b389f51e1a 0x163c40c85550c16 0x1045428ab50a6a)) (q (w 0x20dc5a043bd9526 0x1dac38c910f0206 0xef427c897f1be2 0x2ad40af88190a6a) (w 0x163c5498041150a 0xef60cc89b482bf 0x28b413283490e41 0xc9c1958ab314a6)))))) (q (q (q (q (q (w 0x3b3c25889eb060e 0x2dbc485859d1572 0xef43058f6f0c0a 0x13f44c9858f01ae) (w 0x57c2948819193a 0x5b40678e18864f 0x5b629485f7029e 0xcae76683f121e9)) (q (w 0x12ac3ed877102da 0x1df42c784470892 0x108c2948819193a 0x163c6ef89b482db) (w 0x29044da43bd9032 0x163c1de816d1216 0x57c2948819193a 0x12ac1f8415f864e))) (q (q (w 0x108c3008ecd0a26 0x2ad20b6c7710ece 0x315c73d415f82be 0x81c105827a864f) (w 0xef61a485ba84f7 0xa4227ec2dd21cd 0x41c423d86ab040a 0x3ff477d81f91456)) (q (w 0x2e3425b85351d4a 0x1a5c5a0876b0f02 0x16ee34a8eb28aab 0xcaa41bd1210c11) (w 0x14a4447432b8ee2 0x1114304488f901a 0x2ea44b948bd8c0a 0xb4c1f0812a9217)))) (q (q (q (w 0x41c01b8029082e 0x2bf201bc0c72092 0x24ec49b88a9130a 0x25944c441078686) (w 0x1d44262903d0a32 0x23ea095c3430eb2 0x1a5c759496584fe 0x28b603d8e0a9327)) (q (w 0x2906208844b1b51 0x397a549cc091e21 0x3b546b64afd8b12 0x13542bc8e389753) (w 0x30962978da0983b 0x34020f3c3ef03cd 0x13421f7c80b0df6 0x1346571893115a2))) (q (q (w 0x32aa623cafb158d 0x389431b91490376 0x32ae309877f044e 0x239a680c2db21cd) (w 0x9e2473c121023e 0x18bc3554247848e 0x13ec12387490e96 0x3dec3fe8af90362)) (q (w 0x14dc40885c90e02 0x132c7b24247894a 0x9e627884eb0992 0x14ac08f84db1a15) (w 0x18be1ef841889f7 0x31526d0c2291efd 0xecc27b4df180c6 0x3c440fc90708767))))) (q (q (q (q (w 0x407a705c44b08a2 0x1d8c4854e7b8efe 0x3a962b88cb29217 0x3b560c485af18d9) (w 0x3b526fcc7a91bf1 0x44c31e4ed58692 0xf8c0408ff09dc3 0x3d427b2c5151df7)) (q (w 0x2daa0e4d10b0392 0x3d463ba8f0f0056 0x9d44888751189d 0x322a627c5a91eda) (w 0x9d2645c485078e 0x3522266c59f099a 0xcf436083151826 0x19ac3d885a7003e))) (q (q (w 0xc562978f64803f 0x17b219ec0f31ee1 0x85e2b68317042e 0x85a609c33f1079) (w 0xd044444d49831e 0x8c61188d069ecb 0x401a683c42b2029 0x10c46b64f7188f2)) (q (w 0x401e3c08c529eff 0x111c474c46d11d1 0xc445ba829ea02b 0x425bac0e104fe) (w 0x43aa80fc99d221a 0xd3417a50498a3e 0x2a32142c7b9050a 0x20745fc42f58ad6)))) (q (q (q (w 0x4340898858869b 0x18c447d8e9b0046 0xba25fcc34104fe 0x40ba828c13b00fe) (w 0x216c0738287067e 0x8c0dc887910ee 0x2ed412f8d6e81cf 0x216e2e68d22867f)) (q (w 0x3a0453680ed1f49 0x4840eb487989a6 0x35be2e58d069a47 0x3a063bf868f0f59) (w 0x40be07f80ef1f49 0x39ba838c2d9188d 0xeac73b8b6b006a 0x3c42858c5390d2a))) (q (q (w 0x12dc604836700a6 0x28e67298a389813 0x15da874c5a71b59 0xc6418682410092) (w 0x380c06d80e318da 0x2b4c3d88d810c9a 0x15a426385a721d2 0x172c0a48b848483)) (q (w 0x3ecc56041498f86 0x46e011811a8c9b 0x2b4e3cd85cb1e15 0x305618d85711829) (w 0x10425d2c5851749 0x2b4c6b343df87be 0x360622886aa98db 0x12061ed85c50901))))))) (q (q (q (q (q (q (w 0x380e304854f0c15 0x49466e82c71ad9 0x3972092c7a30a4e 0x14cc5d24cdd8b82) (w 0x15a42b689cc974b 0x43a60148428939b 0x75a875c58320a9 0x376202dc3ed00b6)) (q (w 0x282a87ad07b1876 0x81479a5109980e 0x32d41be4f358e2a 0x27047fb8998996b) (w 0x44e61699090a237 0x39e28a4c531133d 0x44e48844e798a5a 0x20642948c9ca2ab))) (q (q (w 0x439600590e4a2af 0x393a8accb491bb1 0x2a7a2a8c7c70aa2 0x19bc5ee47c783ba) (w 0x363c5794a9f8d6a 0x1674262851297bb 0xb5c8648a9f0786 0x3b6c7d242d78ad2)) (q (w 0xeb47d24a9f9cbe 0x365c0908133082e 0x14f43418d5f07c2 0x1c1c1f39062a193) (w 0x4576259860aa2b7 0x144c28c81330985 0x1e4c75883e10eea 0xb2487344c38a62)))) (q (q (q (w 0x182c2598f3a8593 0x2e428afc19b189a 0xf840c051618b2a 0x237a0c0c6830a5a) (w 0x2d3c60748df8d66 0x9748264b4f8b5e 0x6360c68b0ea09b 0x1ad456f8aeb1f1d)) (q (w 0x28ec1698a18961f 0x16342be800a9477 0x2d265a4861c9f1f 0x308a549c4b71525) (w 0x18746ec855d0d66 0x2f2c63c88b312f6 0x308e18987b1096e 0x458e3be8eb31e2d))) (q (q (w 0x45962ea81ed15d1 0x17528b3c45d1331 0x27728b4c6fd07ce 0x3fdc4ee4d839b06) (w 0x42160859084a2d7 0x14420c87391b81 0xabc600910704a2 0x311a028c61322aa)) (q (w 0x3a42128c0411622 0x429239cc77d1032 0x3d2410b4dc183ba 0xbce1798bb4842f) (w 0x1ad456f8aeb1905 0x134c29184f49907 0x44441d94f498f02 0xc4c72943b38016))))) (q (q (q (q (w 0x2c0c4878e22a14b 0x269458089989607 0x2c062b482e122aa 0x2d7c5fc4e2385ca) (w 0x439c18989991772 0xb6c5be82e50672 0x1a1471189e907de 0x69c07343efa2aa)) (q (w 0x269c131836f04be 0x1aec19f40e79152 0x98c3e98d450d6a 0x15843d98c5c867f) (w 0xb8484589a486df 0x176c2824b5fa2aa 0x1ad467a87d30ea2 0x10641d583c31366))) (q (q (w 0x26ac4c580830836 0x120c24b849d164e 0x246c4bd8ca5135a 0x439c1898b5f1202) (w 0x1a1417089a505b6 0xa7c08c811a96bf 0x31e43ea8ef3053a 0x38344c489831152)) (q (w 0x169c1a18ec108ba 0x455413f83ef0422 0x2df416d90e70626 0x280c8b3821087df) (w 0x2df418983ef1f4e 0xfbe38c82db21ce 0x2bec7cf81df1f51 0xfbe16d89ad07de)))) (q (q (q (w 0x45847ff80ff1f49 0x1b8c45188ac98bb 0x42c2ea8999056a 0x31740eb8eb507da) (w 0xd0c8b38311132e 0x3e9c26990f90422 0x26b43c981df135e 0x77e8aa90e704fe)) (q (w 0x3296189818917f1 0x2b4a706d1551332 0x35c7e98d670216 0x176413f834111f6) (w 0x63c0a884d30626 0x1c5c4158e0d1332 0x1e048aa89af1f4e 0x77c57d85d9135a))) (q (q (w 0x1a1417283ef05c2 0x2d7c5be82db21ce 0xfbc4dd81df15f6 0xb9416d8b7d0d0a) (w 0x1974371903c83bf 0x309c4b781cd162a 0xa721f7c7b10c3a 0xddc1ba815701ce)) (q (w 0x39e13f88bb18f2 0x2e5c0d486bb2021 0x26243ad8d350f9a 0x1dd41f780e712f6) (w 0x9fc4d3863f098a 0xc4c1a18b1b0f62 0x25742818ef281cf 0x25ec4b7860d1152)))))) (w 0x162430e83ef138e 0x9fc07384f90aba 0xd0c58d80d70f62 0x73d0e70626)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9187550532977523703905),(1,51509329287318229683920250671667920900),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,83572682702980),(15,11602063187185789510875291182893100761777040801857),(24,5111711971772587440219856609452180),(27,2776758597639648514548546803660219113064816789),(29,9445872500154973249752),(32,16979255381),(34,86441664369572614550798343),(40,349852481234502708293579104501910333866152),(43,13825794191),(45,40878466961410820707946165641032302727),(46,9076798002144061571207),(59,65289853509024612403519621),(68,345768926677954448288465823401838571323544),(70,386578382959305066761281567924922548912145),(71,628947897750361596845895303334),(76,8301958159064376705157),(78,918838238302544004),(80,389300641935232441916208542080267184160785),(81,26296534901074886576562205),(97,2150170652589545835751205056823317),(100,2787925302296982284059550938786404027631575174),(101,4990076945549871644891738849583251),(104,75566940623001156504969363),(105,100067639189659),(106,7748474768760792842387),(114,462799306899207946952516221462738133770261),(115,12354832104512986278485402672420581309592108812067286521749559),(120,990910679572979859),(129,9335079439123485098071),(131,13245334262553636167702),(132,954862087519248519),(135,1144014372185055295),(141,6936816843473492732753889496047622),(142,3568263527607189246879915393821370851401130001),(146,68010010372119423368839315),(147,7969961829224622252167),(149,4990007617582350495526918747070519),(150,9408961004756541432034),(154,6235476935654773530689),(161,8302021240249378193558),(164,5172559208745083154613084496306308),(167,66498963579883003948712076),(174,10940022939),(175,1139537164662710374),(178,62870636581021727692275848),(182,5192918373956085552022920585994445),(188,1581239),(192,5152348606011161006644280170283209),(198,38388006895683748143276049),(201,77380587539285585618550941),(206,20605326109423714648438051064108302364),(208,9408852905719489896601),(210,1000352269977598010409617891360),(211,589386673847065438610858665177499052711982),(213,626467786025512740781800366233),(214,574474001627545014367587459225),(215,1720444882952609847),(216,105565935550637),(220,1315106069726666756),(224,9335097462319832539309),(225,8560320698774204096645),(226,810742502202318980),(227,1153060607123431581),(228,5050894464706615051717605921816744),(229,1026919682631049348),(234,886453928013460644046087569431),(235,8523368657784918950023),(239,1121523312150454356),(241,9408884439714383716527),(243,40878466961410820634118651451989622918),(244,126456656355462),(249,73753182904656193364828329),(251,26297272838398426908868639),(257,307041168527758110209454997532),(260,77077913371531361771659426),(262,954810955395948567),(263,9076811512392852299977),(264,17047691390),(265,102266259734690),(266,51177306242105847302383461005325910022),(267,4237620758465098451034516765774698018983116829),(272,628946386297930151885490462885),(273,105016045478050),(275,5111761502976050173715964948095124),(276,279808000370424893023302664236),(278,1040457422433755271),(279,517285692445196139661858342065528107532360),(280,130302598029444),(288,2576175536713696768907899732140064),(289,3800421137435417001991),(290,990910679572709445),(291,23295492571011917789665607300642677175980041379988),(292,62871743399174749788635270),(294,105014636109975),(295,837769598330101906),(296,1531277205459083284),(297,113262516625542),(300,7010555477762455486575),(302,126034354072506568654004260),(310,92363339079709),(313,1445725307562344510),(314,29319919527919614859722784),(316,841831266642862133021270769670),(317,1080969476235993256),(318,38388006895679902000398401),(321,1139547060267884750),(322,15385156547615750807578),(323,1396163717401862163),(325,68010194893611054185111712),(326,74357940935341591244529847),(328,1144045712428351662),(330,59489890207579535826670932936966463504),(331,9445854497302007029976),(332,9335083938325132976273),(337,37782326446705681499455508),(339,626465669888815059372287918226),(349,616566683636723464728281989286),(350,11437553318590417379366),(351,139654688219262),(353,309519165776233364882236907537),(354,1148557009375502524),(355,9076811514592278274198),(356,16711606324),(357,107598382910852910686052425),(359,77380144848943670346965168),(360,1499289),(363,4990007617579657207836815506710601),(364,139102583947432),(373,75264524615086170844102863),(375,1396149423549374486),(376,1040457422434017446),(377,2150158270771006118244576347389979),(378,9298113844446847803421),(383,309517654545131344502293340220),(385,73752777004186639807578184),(386,1022421581635739802),(394,549710364621833915466157047953),(398,515042602433362833698198765704),(399,16644251702),(400,1139514621721690274),(402,7637744768020833730696),(403,76473782525628771802038429),(404,32039670540121858879045636),(405,5091501374177670058379885642629320),(407,1121523316177797284),(409,42540468488705282472830974429813440668),(411,314474553079800153585719427120),(414,65287897924442826694860933),(415,517249969199435360084425400192720490168369),(418,136343804436535),(419,115464222261428487545389103),(421,45942391171591698920153108),(422,76473450434700799750308045),(425,38387453493353840409575455),(426,14093884489946221633567),(427,16980549732),(429,1720444882952806462),(431,1148522920622260386),(433,139650863194294),(434,139650863194285),(435,1035950524204638342),(437,108505778346419773397311553),(438,29319919527907518889558048),(439,4612122919274396909628),(444,26296424243129542303277076),(447,9445746393866841956512),(448,8302034753247350751425),(449,262473514794756239832910438404),(450,262474421489161483201370275844),(452,216060880781411),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(465,11953940561512800755716),(473,65894427121817113412665477),(476,1026937276964864197),(477,954875284611965060),(478,38387453448309597328900127),(479,1026937276696404100),(480,1026937276964839556),(482,9408979024647776108616),(487,108203030288100962368938063),(488,4685981958111276752969),(490,12027664488512367419398),(491,314474552489432276284576596023),(492,12027736550504854511622),(494,6287759928510736227634059071889414),(495,70125667467950870096281735),(500,8191327264457945718919),(501,609136323133350497794323972231),(503,334876401347877416337574557083485059080242),(504,1035941177416278150),(505,1035945575865442438),(512,136903560536150),(513,75264155657681749908463764),(514,136902620815432),(517,8523413693780588830886),(522,69218862422775455957721223),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,77078319244940828349309135),(535,986377388634980484),(536,119860593524899),(538,314465182133603519358027694100),(539,1148541614467752086),(541,74955799163082808641167382),(544,126035128835749417312296977),(553,14020390286112150470763),(556,5030347098755179946310246555115573),(557,12101532538946816909380),(558,4685909879624235917343),(559,8117414155484079988869),(560,1112516666678870180),(562,614083547383473059176660402310),(563,314474552821352054828417941533),(565,8449599694789079015577),(569,4706086069875033720009534223843460),(576,71939388270291888180371598),(583,73752444949314405024342149),(584,29319919527918515348176916),(602,72845344589573134576918664),(609,338961118999219281138824510951136068575376),(614,3579082731498989207584),(616,4605275404420783110983917414389259480458666050),(622,69824827285535),(623,702645111263600673),(635,990910679573102740),(637,1148541614467260563),(638,16711360564),(639,633901773859764859622353707156),(643,756683909819277361),(650,999917878962077846),(653,1013428127551529110),(654,70126220933327874010955926),(675,1080956279209861169),(678,1022627332334852472087108960310),(680,75264155698218545339392178),(682,348491351827690944771328031130307094167721),(683,4685803661178187157829537433280644),(689,14020088513048997437500),(690,2535563671855190644012429787316228),(698,9445854496202428063897),(699,262463237744553761983627837444),(733,9187577559522687508681),(735,8302034753246343667857),(743,13577884560991651110985),(744,139653010940118),(746,1071984270166769830),(747,6198678019249761910837),(751,4612235510912603635741),(759,572015982051573810),(776,1013429776953188485),(778,15436906723),(782,1711437685778513980),(784,9150598490336890831049),(789,136904835407944),(790,633902378470275652120437309614),(791,70125667467950870095790215),(792,37781330218939061262123040),(796,1062977070777794724),(798,1823994134176776196),(805,7261909808262209505806627541467208),(806,16107708528),(807,108202919607636518232317959),(808,1076488417469587590),(809,9002984003701568995476),(811,1835104),(812,562996686222671901),(815,1148557009912176828),(817,77380587629366377950445736),(826,9003096602489420095684),(829,15638257893),(846,41210733388109899868707539066578862216),(848,33853833920188962826453008),(851,17613995112394178188941906138840055814),(853,1135037413527748780),(854,631419243840446821342454792354),(855,8560262142083443769477),(856,60755606746556278678683785),(863,107599010100150317097787465),(865,277331515939669825596911108140),(866,13429788193594314162220),(867,37480722248663321169739820),(872,14362550358),(873,193),(876,41376907172466382389112919395623305348),(878,1080994217999302828),(879,1135039063399170220),(880,1144045712428294318),(884,136345951936545),(890,13503521126143398363185),(891,13503584176538181550126),(892,9408852905719019782279),(898,9445881518349948297423),(903,76775645059170552631640265),(904,1144046262788341934),(905,5172633491494854327308035040927906),(906,1144046262788145326),(907,1153058409375523029),(909,1035883995898568791),(912,314465182133603519358027825172),(916,2576145827361974932342054689685536),(924,9335174025163101184216),(925,9335034403677772824780),(937,14020088508101865996339),(939,314470925970277392872976605222),(941,1945622115810689074),(946,124809201172684),(950,9113637413006729183379),(955,1153060608063275196),(956,83567246303287),(964,77380587633858429484122274),(966,614073270296196918405652258838),(967,13023838211936405069853),(976,67132261031769992436841700808414363654),(978,6198678019249761853469),(989,11806425149670294814737),(995,9408884439712303276201),(997,309517654655861357337215934537),(1000,574473699433001609407595872390),(1002,3449175),(1003,39881403965420174145668540129143423120),(1008,1153060608667254972),(1010,9408812373322977894598),(1014,876598),(1016,74357129247075501365010585),(1017,347127729509818226822777945126805236326534),(1018,126035128867289459990233148),(1022,1153061708313116862),(1023,9335097462319832735908),(1028,9335137992516583030937),(1031,3514711),(1033,139654687866944),(1039,71939609662750368669941926),(1041,37782916796576829731733536),(1042,38385793119740276307787796),(1048,1751936540138848260),(1049,73752555643291296035217556),(1050,1769950938648330244),(1051,633902377437149884406499500192),(1052,1787965337157812228),(1053,4612100396326377136148),(1054,1751958533056086060),(1055,1769972931565568044),(1056,1842008532686258180),(1057,76473634987712128990503090),(1058,15385147558008749203476),(1059,9187541525778134745284),(1060,15385147558008749203492),(1061,2292179711696147481844534496067615),(1062,31133234447846165530722324),(1065,3318025),(1066,1040455223679312073),(1067,3481873),(1068,3099179116718851145732),(1069,1148554259388358860),(1070,13023838211936069525533),(1071,1139547611097391305),(1072,1753254225954763819422961832527388271059811970501207703556),(1073,3318043),(1074,3350811),(1075,3514653),(1076,3383583),(1077,5132024103121295533908185363021988),(1078,3514655),(1079,3547423),(1080,999917329071923353),(1081,115457101755155197461012511),(1082,1747451633954234372),(1083,3252517),(1084,76472860098354195905847430),(1085,3350821),(1087,3252519),(1089,1116971876787429407),(1090,14499618272979467206722),(1091,1783483730447679532),(1092,11806425167262682431505),(1093,1819512527466643500),(1094,1842030525603495980),(1095,9408961001457536655543),(1098,1873533183275270176),(1099,1441240395807178812),(1102,75261240653219558658154549),(1103,19647332235247982129479712),(1105,3137847),(1108,3547447),(1109,14942340130748496445506),(1110,14093884489946423025695),(1111,92368775725188),(1117,3547457),(1118,9445746397715736666272),(1120,262470492369558262365773406226),(1121,77380144799410671112659097),(1123,2341921085449123768912464039332733233478656735290516373570),(1124,3318087),(1125,309519165997544756919495245870),(1128,3449161),(1129,3481929),(1130,7379269648765816537155),(1132,981901280825409620),(1133,9408961008055076266199),(1134,14610298737421724516418),(1135,1148557009912037485),(1136,136902083944512),(1137,1896082519909613618),(1138,3252585),(1139,9298127371192272715900),(1140,8043744301370278731862),(1142,19647332212727234408218646),(1143,115465033918148489311936534),(1145,9076811516241478590662),(1147,1945608371646890016),(1149,19647332235247982129446932),(1151,11437661439067005837365),(1153,13429788191944442880044),(1154,119688268305299409180672066),(1155,136903425425472),(1156,108203546837467422882717769),(1157,609140554521360683072675758280),(1158,77380144799410672119685280),(1163,3514721),(1164,77380587593325485431103688),(1166,4686022487208448499743),(1167,309519165997544756919897989124),(1168,4422080338314117699579800034803847),(1169,26296534923593984560586772),(1171,9003096602489420095689),(1172,3449189),(1173,3481957),(1176,3383655),(1178,3449191),(1179,3481959),(1180,15680241429891399680048),(1183,8892371098750474723463),(1189,38387195225417763256680495),(1190,9482761497892474789953),(1192,111225344855152483302383633),(1194,8301994186211859808392),(1195,3481969),(1196,51177427936563469212387987540404125700),(1199,8892362091552025682056),(1200,136354073264332),(1201,12986944728737795022865),(1202,19647332235249081842401300),(1203,15975637020402988277813),(1204,38387564173825979919360017),(1205,9445881522747256512685),(1206,633901773896676373164203933900),(1208,37781330218940160975093792),(1209,1103503968993730758),(1214,37783433305411993916112928),(1215,9335174029560744943764),(1223,959359089875525766),(1224,1148557009174143191),(1225,9187577559522687508649),(1229,954816453692547156),(1230,9076811514592278274183),(1232,76473450452711899523522708),(1235,67),(1236,111225787599526599590420497),(1244,1040433780048076967),(1254,954848891298914397),(1267,139652338819167),(1268,136905305170032),(1272,1135007170179334231),(1274,9335178538108174434461),(1276,72846082639502610793832584),(1277,633902378470275642222282490038),(1278,9187469461036398715076),(1280,1144014365272825887),(1281,1148554810352263384),(1283,11437373174605322559519),(1284,14130768977492395434037),(1288,77380144799411771899838671),(1296,1711436585126027349),(1301,633901471333153050184327495884),(1302,65289410570969868984828037),(1303,4706086071084070274140598082797721),(1304,9298276022417515315250),(1305,11437274089915827929119),(1308,93095184136492409348857876),(1309,136904230830134),(1312,574473095154568256077478568134),(1320,1153060609405583580),(1322,102770058275970783923052564),(1324,314473646274736963223181254703),(1325,1139531116745236676),(1326,38387453493361538668937248),(1327,9408924968811891458255),(1328,348491185633614272747359012979740235178194),(1330,6973625934425107210293),(1333,136349240836228),(1334,1139534415213011077),(1337,14563409992),(1347,69823657410009289765077124),(1353,5192893615759762727192692924874888),(1355,257520848090832965900827885576),(1356,8486484173537817460935),(1359,73752592536779442850340998),(1362,37782916742518788984291357),(1375,70125630574459423940616337),(1377,76171440408285519812329668),(1378,14020097521898996146268),(1382,11806208974138932191261),(1383,12618036868861838114889),(1384,12618036870511105556559),(1385,1148538315999994006),(1386,1720444885033271358),(1387,14093884498192558907423),(1388,1085493418036633764),(1389,562997787881807901),(1390,77379554490089514330611913),(1391,3416421),(1392,279807698323500494243930701892),(1393,3383639),(1394,633901773896676373164203933905),(1395,3383607),(1396,9445818464106941358256),(1397,3416445),(1398,14056855885013754445856),(1399,37783433354953239219109968),(1400,7564052382712138514580),(1401,1000352270494138392211066626080),(1402,14093884496544566927422),(1403,77078356133924276428005582),(1404,1153061708313116883),(1405,16913473660),(1406,8302007727800288780421),(1407,13023973324872827199510),(1408,75261867955123449301229653),(1409,3579060207452061884447),(1410,8302030248547540246680),(1411,68626588210679803741823939762308300822),(1412,1396149973036736534),(1413,11437373172956055117855),(1414,1148557009912430812),(1415,126035128889807458127020068),(1416,12544348973408069525524),(1417,9408839395470833500310),(1418,3383679),(1419,3137917),(1420,13245334264205454065726),(1421,2576175538828136249009048058765332),(1422,73752444949314405024301189),(1423,7969952822025367494789),(1424,3121521),(1425,1253440),(1426,13208364209916567396422),(1427,14563311688),(1428,37783101291044111051563044),(1429,8117540287063797440665),(1430,14905446628856175190060),(1431,106389051208812818512216095),(1432,16711360576),(1433,42041784868921391234353129650459525277),(1434,977373488384573524),(1435,9408979025203170083004),(1436,1387212599078608949),(1437,3137889),(1438,75264155698215245596508328),(1439,9335174030110970544343),(1440,9445854497302006997205),(1441,12148080793),(1442,77380661308242536359862432),(1443,77078356174465470442569944),(1444,1391682112235208764),(1445,15348127970173423058976),(1446,2292179711394690934325854790557728),(1447,38386973801438483488964639),(1448,8191322753158112985223),(1449,15200626083974682902576),(1450,314473646385435442613838397520),(1451,14093884496544566927454),(1452,41210429085107108116649118971953594516),(1453,3416405),(1454,1153058409308528856),(1456,73753182891143743537709225),(1457,279805582297442758076450619465),(1458,279804977834492412866719129629),(1459,1376308),(1460,9445854497302006898889),(1461,8560320698775009566884),(1462,1589840494832894014),(1463,77078356066364783855329440),(1464,4169401060404111065105),(1465,9408979023553701355727),(1466,210469454010727376716709494813),(1467,15827743316089871400992),(1468,14130642861308592652320),(1469,8523368657784919367830),(1470,64),(1471,1720444885033402462),(1472,3449173),(1473,25692699239112873404039188),(1474,7933005284632488460420),(1475,28412966809700322802835487),(1476,9335097462319832735945),(1477,6493974569610130817105),(1478,9003024534998502449353),(1479,1253428),(1480,1121517267924459668),(1481,8191327264457543041159),(1482,14093884496543291547703),(1483,14093884498192558989367),(1484,1139537714687090857),(1485,9408924968811555397777),(1486,8560262142083443753095),(1487,38387453479834795660148768),(1488,2629943),(1489,10470236188),(1490,1013427027905683604),(1491,4685864846376405737503),(1492,37389040616189916651943964324111057053),(1493,756688860037677108),(1494,3137905),(1495,3023207),(1496,77682782190735153479548993),(1497,16980549716),(1498,262470492037476332793191841836),(1499,77380661380303427321823394),(1500,83569393803297),(1501,42041541452770861791971978035911262340),(1502,7748722306208515335563014614532116),(1503,15385147574503235821645),(1504,11363649242107861958661),(1505,14093884491596093440062),(1506,981897982156251268),(1507,4685968444562810036279),(1508,8560262140434176327816),(1509,3416373),(1510,11342651446),(1511,136900473200694),(1512,9445872508950931939516),(1513,9445872508949925167261),(1514,76473745654672370307825840),(1515,9187564039927510933664),(1516,13134590742770001485897),(1517,119307279974472),(1518,435582533445409076593525453312685498605600),(1519,42041541452770861791971978035911262355),(1520,7969952819276588228755),(1521,1581209),(1522,37783433354935644885319712),(1523,29319845709414273399390228),(1524,3514709),(1525,76473782561664169179316385),(1526,725165861937872926),(1527,8449622213886123122823),(1528,75263823593770421912248452),(1529,314470926191642825358326612016),(1530,1720444883154198590),(1531,9335052421375286984858),(1532,2535509194030317172633277410041884),(1533,37783433354935644281241632),(1534,15384967400829850394653),(1535,314470925933374897526839713823),(1536,1121523316177813670),(1537,8560320698775009263749),(1538,633901471333153050184327495877),(1539,16711491638),(1540,348489191426502555652731212554983773364384),(1541,1153060608667254963),(1542,703187724824897537175839735820),(1543,11806488217657465503775),(1544,29319919505397767626555414),(1545,117571946960034927953240108),(1546,11400650854581838192669),(1547,14020097521897922011165),(1548,7969952819276588228756),(1549,37783433282875301464260644),(1550,1031448024424554697),(1551,30830043577577798495256580),(1552,64987179116064012466552977),(1553,420631545698780244816992177286521316450357),(1554,8523395679382079217814),(1555,314474552304843223513463930918),(1556,183),(1557,136903425425462),(1558,11437553318590417354790),(1559,9445854497302610878665),(1560,257520848090832965900962103304),(1561,38385793119740276106379296),(1562,73753182904654539936432228),(1563,38388006967746290789048373),(1564,83571407331423),(1565,3121473),(1566,38388006873149807692054560),(1567,2576145827664243249198766473297964),(1568,9445881522749001547998),(1569,8302016732800855900305),(1570,7969952822025031950489),(1571,2064508),(1572,567651470413229691586530961299471235317780),(1573,38387896201690914952200230),(1574,77379554463065167384281233),(1575,2535541388632584066659745391706143),(1576,16711352374),(1577,9003002017000365129814),(1578,99136086640987943144554504),(1579,1139514621251829917),(1580,9445854497301805670601),(1581,623995533130310267332200071364),(1582,76473745542069733964357766),(1583,9445872513899338244253),(1584,12544240884268099321929),(1585,1387141674270367780),(1586,257520848017045989605989679112),(1587,13134635782615975370788),(1588,257522056610770156716539805716),(1589,279805582112943788293202976836),(1590,347129889890687063301173321832936890351764),(1591,314473646274736963220564008998),(1592,1396149973036736550),(1593,309521885785499995704404811836),(1594,8302016732800721682577),(1595,15237573608719084118071),(1596,3547445),(1597,15384967400829514850324),(1598,114859316620751259287593005),(1599,9445881522749001294014),(1600,604185167070210948325499510932),(1601,126035128889807458127282244),(1602,4612194975767178092576),(1603,15385147558010427047996),(1604,279807698175895012607363776544),(1605,257522661590296898781246423072),(1606,279804977834523939713378205728),(1607,99136086627470547662479430),(1608,9482747975546707083364),(1609,29319587432472643843104788),(1610,267426484283635819374929559620),(1611,92367500353631),(1612,9408852906269715611783),(1613,15237582613718174720022),(1614,9445872500154771898583),(1615,314470321470415540720478142508),(1616,77078356174462170833584300),(1617,12544222866021097775177),(1618,309514329371816492081378222108),(1619,136903560437846),(1620,9445881522749001547966),(1621,1544941851038667772241983729060698915061015881085256704148),(1622,9002984002601855197205),(1623,819724955532386358),(1624,123314603042287727034376258),(1625,38388006873149807557795872),(1626,279807698323392388059114111008),(1627,8449599696438547349637),(1628,42041886295825899222089921275677278376),(1629,1387176309222187028),(1630,15790975927630359339028),(1631,39881383643390443131807643919503704200),(1632,77380440032882042214334536),(1633,279805582297442755326731616278),(1634,77078356138405333248000157),(1635,92365486825505),(1636,1607853794636169276),(1637,9335025395928627650713),(1638,4868332964281059952614886513688712),(1639,572004987136565279),(1640,11363577191111229612061),(1641,16577650840),(1642,111225344864159682825822285),(1643,8523409190731657134287),(1644,9076811514592278274246),(1645,9076770979995400183955),(1646,77380144799410672321093833),(1647,75264081852688307311919240),(1648,1130522268155822230),(1649,12986944727088862855199),(1650,124825428261900238379884582),(1651,77380587539282836839481501),(1652,1031442526463664276),(1653,34156213174254881670037540),(1654,124826276857169123924820030),(1655,77380144799408473029337248),(1656,77380144799408472357863581),(1657,77379554476576516559077533),(1658,14020088513050473963580),(1659,70126220906301878401376392),(1660,9076811516241478590614),(1661,1035945576267300947),(1662,9187577559523090243800),(1663,1873567272162672702),(1664,16711491636),(1665,626473528386311963368935227592),(1666,77380144857962415681773744),(1667,77380661402831324217852123),(1668,9408852906269715513494),(1669,9408852906269715611798),(1670,4685909893919564873760),(1671,72846082459336082153635976),(1672,1531277205727518788),(1673,71946493676246669305866396131615981574),(1674,2535581006341135292622127065735221),(1675,819738705199775877),(1676,75264635327077459491618942),(1677,1139534415213011092),(1678,14093884498192089227295),(1679,1080994217999442092),(1680,314466089898014508338383159316),(1681,8523368657784918974599),(1682,65289669037080275546341511),(1683,574473094970082794893888102536),(1684,9408812373322977894601),(1685,9335025395928628043977),(1686,13208440776058035019846),(1687,34897276695312468453238693811207806528288683573292),(1688,539803519761609985081052635269),(1689,136347965464671),(1690,14020097521898996146236),(1691,1148550411634614491),(1692,1711436584052031547),(1693,77380439947316950446899353),(1694,1720444882952527919),(1695,307042983687519092713074475045),(1696,9408979020804720935127),(1697,9408979020803647135934),(1698,1711436584052072507),(1699,886458763716739102561779728391),(1700,63145470000283397004500115044417675293),(1701,1148557009912447198),(1702,9408979023553500029150),(1703,12544240884268099321933),(1704,42041784871396667034535587710961762473),(1705,9408924972110828986569),(1706,841830662511993713534555160596),(1707,72846340826363998915141768),(1708,77380587633854580723564701),(1709,111225344864158031679070225),(1710,108312969494662),(1711,1040449725718405270),(1712,972895727079120967),(1713,314470925933311831188131192863),(1714,1720444884026376251),(1715,5111771402567281864138860839272596),(1716,484580867950477526198262923973449409314862),(1717,9408979022454189686972),(1718,8043748802220925706402),(1719,77380661402831324217827543),(1720,1139547610426384585),(1721,1139547059999326365),(1722,626471413061253001856599474333),(1723,136904634081382),(1724,72846304000439192561197192),(1725,1117025213370474697),(1726,604183655912936430039030988932),(1727,628947897159993720095716720790),(1728,1135037413527888044),(1729,50779570459812433473536032),(1730,1153060606586691772),(1731,8412697195593711812805),(1732,4949472509843348838667799039115412),(1733,9408961006405741690977),(1734,255046176679795867854066466838),(1735,122408425186410819356295234),(1736,119688342092277903713206338),(1737,1121518367436087446),(1738,9408961006405808742613),(1739,1040449724912705683),(1740,8855446076609772716231),(1741,12987070831177568362525),(1742,9297978721614351212598),(1743,38385793119740276307787798),(1744,3991987215448883082576913226881419789734461484),(1745,574473094970082794893887996036),(1746,373896278838049340145084588064),(1747,29319919527918515213860884),(1748,574473094970082798742581878982),(1749,972894630655205523),(1750,37782510954693660795731988),(1751,1080995317645164735),(1752,65289669010057028514799751),(1753,38388006895667805359087654),(1754,13208377720165357969481),(1755,4624924243810295344893577338691719),(1756,4685968444011913281567),(1757,1148557009375371469),(1758,136352931848208),(1759,9408961008055680303320),(1760,74357830281905344559308969),(1761,871608923411475773052359835680),(1762,136345952182351),(1763,9187509990133503131796),(1764,1013427027301343385),(1765,11437445232199360462895),(1766,76473782561672966346342588),(1767,11807033135619855802397),(1768,886464203882927368394676707396),(1769,12986944721041146249247),(1770,1148538315999994054),(1771,77078097884011393944461510),(1772,14020088513050138124341),(1773,1076486768202145926),(1774,12987016787982040137801),(1775,77380439947315850935247001),(1776,8458339278116590225033410459901973),(1777,14093884491595690663998),(1778,15089945617330784911409),(1779,38388006967746293205024828),(1780,9187451443338951557268),(1781,7416347806491076534404),(1782,16711590056),(1783,76473782561672966145056988),(1784,99136972125239727750717508),(1785,9445872513900143747292),(1786,1121514519011033236),(1787,15680241429891131244592),(1788,5172633494215527766799702256312454),(1789,77380144830940816776732848),(1790,756690505009897493),(1791,756683908745666633),(1792,12986944723789992697885),(1793,9445746396066469249184),(1794,1540298698834763798),(1795,968366289130283062),(1796,8191327264458147291289),(1797,5192893615759762749718937801924777),(1799,631419546256495266526410383522),(1800,67403222645573885381500981),(1801,7785431311701242953865),(1802,279805582297411222430007156758),(1803,4990042280206309504225034221305990),(1804,75264118746180302954217619),(1805,15089819494550180372486),(1806,115457101755155197662339103),(1807,309514329740872988338164072470),(1808,756691059329900678),(1810,1121526065091354820),(1811,9076770979996407218326),(1812,1121515618656649288),(1813,959366237707739270),(1814,111225344855152483302449200),(1815,136903426236500),(1816,1121527164602982497),(1817,1031445275377049801),(1818,1148557009912316094),(1819,73752924596188818204934345),(1820,8449622216635707965641),(1821,9335137998564702724284),(1822,77380144848956865694474416),(1823,28412966877254317213392927),(1824,16711688360),(1825,348489191426497603892315798599155198771376),(1826,12544240884268099248148),(1827,5192866378963167584043198968291488),(1828,8302025743298712903873),(1829,9187564039926100779041),(1830,77380144799411771564171424),(1831,9224493560170953719986),(1832,70126220951342823417462991),(1833,1387141674270367764),(1834,9003002018649834406021),(1835,9187469459386929922181),(1836,38386973832963681350492182),(1837,633901773675301922482066571421),(1838,77380144799411771899830473),(1839,8117540287063193264261),(1840,9408884439714182586569),(1841,1148557008301678808),(1842,8302025743298712903840),(1843,1878051627853299780),(1844,69218973103236599478550661),(1845,11363577188362316300317),(1846,14905469169393964777511),(1847,616566985794377865346520776836),(1848,75566055071188231870718099),(1849,8707894644217054830756),(1850,75261867842512567090470965),(1851,8449581680390569533588),(1852,75264192600710592270467208),(1853,1121528813736173783),(1854,7859069666459330330756),(1855,4169401061503622692881),(1856,9445854497301805596873),(1857,1950091627557437460),(1858,99136086636478846428848196),(1859,257522057164172478927826354196),(1860,9076770979996205965462),(1861,1148557009375518910),(1862,9408961008055680172233),(1863,9335174015816044224660),(1864,9445854496202495418584),(1865,9335174021313602404500),(1866,9002984002601856114836),(1867,9408879927867479834831),(1868,9408960992110882447510),(1869,19647332235249081641074710),(1870,37781330218940160975044630),(1871,12986944728738600329247),(1872,9187518998432538239112),(1873,15680200877151237996552),(1874,314474552046588806481530060829),(1875,9408884439714182652111),(1876,1080994217999245484),(1877,11806353092075787255839),(1878,1121518367436087431),(1879,232751467765222564116929134614),(1880,75264155684704446714396840),(1881,9187577559523157352663),(1883,77380587633871627314897093),(1884,9335174023513430991036),(1885,9335137999112780685444),(1886,633902378359595187678180262094),(1887,633902378359608698477062373582),(1888,115457101809195093984813111),(1889,5192923328738667936553635034046664),(1890,1139528917520589001),(1891,1139528917520195737),(1892,72846340893922941463986312),(1893,70126220906298579530875015),(1894,1130525566757953671),(1895,77380587521266241387331744),(1896,51177813418727112107920468847133605894),(1897,15385134050509878386741),(1898,4686022487209253806111),(1899,1031441426146336915),(1900,77380661308244735987212496),(1901,9003002018649833971859),(1902,77380144857966262831538351),(1903,8302007728900203028615),(1904,122406174453913957079072772),(1905,1139534415481462938),(1906,9408852908469007302810),(1907,65894242622850078675615876),(1908,8892362086054467592393),(1909,65289669010057028514816133),(1910,8781695141207319584934),(1911,19647332203721134262427668),(1912,11437553318590417354774),(1913,11437553318590417379350),(1914,111225344864159680946511889),(1915,5172623584951930333818784113606856),(1916,62871706577752443885592712),(1917,4381532849361518494536726897410193),(1918,2211017883516157902312198535028742),(1919,981897982155833478),(1920,65894242622850079749456006),(1921,11806353092076257116189),(1922,534855084371945943980223701127),(1923,4990042282019735149658621567631494),(1924,11806353092076257116191),(1925,9076798003793396162710),(1926,77380587498748243787415740),(1927,70126147096801536703266948),(1928,72846340934460285912645768),(1929,7932955736241568268438),(1930,1148557009375502556),(1931,139102583947416),(1932,1080990367829262441),(1933,11806208975238309601309),(1934,9445872506202152755387),(1935,139653010940109),(1936,11806479192865823432736),(1937,586853704731496090487578239174),(1938,1144046262788145329),(1939,633902378470253114877692625053),(1940,591805464962424588981524570308),(1941,41875631369449486008200264007363903684),(1942,980563363679048018061489979436),(1943,123314344747336099095494722),(1944,9408924972109151125670),(1945,1135026966690889852),(1946,345767431113915030363275158746652990668968),(1947,16711483446),(1948,15385147560759206117436),(1949,119860593524888),(1950,1013429776953188487),(1951,633902378470275654318923940002),(1952,9408852905718818726041),(1953,15385147558008279416877),(1954,1135012671898681519),(1955,633901773896536713186303778869),(1956,1121517267924459716),(1957,8194407950801318875095517702299680),(1958,4612235510914549817373),(1959,1085487370991116421),(1960,4706086068968265568331064403099785),(1961,16040190086),(1962,4686022490505305563183),(1963,71335183677961896652873934),(1964,12986944727637813633041),(1965,106390084321065885277691933),(1966,40878608940755437874414784485063458950),(1967,1148557008301646014),(1968,71637415074307212777652360),(1969,8195039304452853096163089016373292),(1970,96718234970215894009241617),(1971,75264081852684458819387525),(1972,131957302001805),(1973,1031444175731146949),(1974,12986944727638753157151),(1975,9445746396616225054880),(1976,126457260597391),(1977,77380144799410671918325920),(1978,76473745654667421163258044),(1979,9445872508950931800237),(1980,1148557008704381135),(1981,77380144799411771630887057),(1982,41875631329831173031025547995321147525),(1983,8043748803320638677191),(1984,1148554809681158351),(1985,77380144799411771899814089),(1986,5172640920948294292569191284785314),(1987,12618036865013211799574),(1988,67405731997284298554245260),(1989,7424129475846127265390361259204661),(1990,9408960997608910299296),(1991,1013431426018943109),(1992,2576145827361938038853907807453232),(1993,13577312602188096593959),(1994,1139534415213011140),(1995,4503229787095005882048728666259588),(1996,999917878961578119),(1997,92367500091455),(1998,2535563671855448907461402672087084),(1999,1139547611097522392),(2000,314474553079768606944965091376),(2001,5132063721736688662495436910100668),(2002,9798992004),(2003,136903760986196),(2004,14564368470),(2005,2150158272886700134584118252052486),(2006,1116979029519540358),(2007,2292184663456931848695686485114912),(2008,30830043577577799434821653),(2009,2040001),(2010,1117024664284897353),(2011,9445872510600199495868),(2012,1139532215585317016),(2013,1148557009912398040),(2014,8117526769666905841817),(2015,66801121450496542247518344),(2016,604180029024783608161655898245),(2017,71939646596761015184359593),(2018,67103352950413652806238343),(2019,604184865318429918686031954053),(2020,1013422626637553797),(2021,864795044384989340),(2022,810733705035423879),(2023,119687567288493311217205314),(2024,1245238),(2025,19647258425752038611853334),(2026,11363577191111095369757),(2027,21103786620225480697445307646606786604),(2028,106390084249006641368277023),(2029,990909029500002437),(2030,66498890031625530464845957),(2031,4685981958111478079561),(2032,14093884498193834369086),(2033,7084410015749225414812),(2034,702614872546091038),(2035,633901773675297423283573186764),(2036,626467786025566774630070681732),(2037,4685909879623765975069),(2038,9076770979995400216723),(2039,68010268698602296885616785),(2040,4381493223491685054086858595696774),(2041,1139532216055480488),(2042,15089914069593136472110),(2043,4686035998006323879967),(2044,2576175535806559587752570792615984),(2045,12986944723789791436832),(2046,72846082625991811911721096),(2047,1139529467276009619),(2048,5111783781967674704429161278636185),(2049,70126147164368727669645445),(2050,314474553079768622890031177759),(2051,9187469457737460645974),(2052,12544240880419607224340),(2053,14093884496543895789647),(2054,2150098843603384418180325745795078),(2055,70125667467947571225632933),(2057,70124376051729629281689736),(2058,8744738593318865789014),(2059,1711436585125765173),(2060,14093884498193834369118),(2061,11806425149670295044141),(2062,11806479219254303899693),(2063,74357239914028594649202823),(2064,32040297616812779986280454),(2065,1135030266232430748),(2066,945894393560867997995703517246),(2067,8449599696438547423365),(2068,9076901588234093125782),(2069,13208422760010325221414),(2070,14647106643980540108804),(2071,117108525670534),(2072,4706083583113257583045430704406660),(2073,14647097636781151133702),(2074,954816452954169377),(2075,2515281263158786803703400460992540),(2076,70125999545369695016329352),(2077,37783470270965980770877486),(2078,14093884496544365289527),(2079,136904231428192),(2080,11363649248705133256724),(2081,227056332455986),(2082,762659319474357773715938648108),(2083,68010268698602297355346065),(2084,9445746396066402181280),(2085,1139547059999383758),(2086,2109620691987628898824558970740772),(2087,139104865665236),(2088,41210449345230768672756609262206222481),(2089,1153058409308397769),(2090,119860593524904),(2091,59243416400319521383055493),(2092,14020088505352482988085),(2093,418457889344036316109309911105),(2094,9039904516195933970589),(2095,14905446628856040955950),(2096,756690507694350397),(2097,77380661366789332052598982),(2098,1472735356159115308),(2099,38386863053417298511839264),(2100,911158025053409133867278262305),(2101,557140121178733820764601516048),(2102,13134550211474074664996),(2103,810733705034899477),(2104,117661972627580),(2105,42540468488705584999613945395241361570),(2106,9335151509363181977757),(2107,77380661420849020725223623),(2108,633902378359595182179548192902),(2109,11806479192865823432752),(2110,77380144857960215047700649),(2111,77078356174462170967818414),(2112,7707850503865366739109016880250917),(2113,92367500337239),(2114,93702598385748724773437446),(2115,14093884496544566591535),(2116,6641530511650326749316),(2118,74357498236005668240351430),(2119,9445746397715535339721),(2120,16711606440),(2121,38387564029689350561570836),(2122,1121506269720019008),(2123,5111761501465224958596606862622853),(2124,85768417058849),(2125,123706333733021),(2126,136347965202495),(2127,1144014365272825910),(2128,8449568167941815607444),(2129,1824030971037630470),(2130,11363757335096324431892),(2131,1117016417478754461),(2132,1117016417277452433),(2133,74958012939022434535219255),(2134,92363339325495),(2135,3568273057008844520987282489614878585668354080),(2136,5050916747627543549496386758541480),(2137,3099179117818564100100),(2138,38386973832974677137874966),(2139,633902378470275642222282457261),(2140,981899631222128785),(2141,3099219652963989602310),(2142,864744459064320029),(2143,8449568166842304110745),(2144,8215138491070938470153360337158150),(2145,9408961000907847622825),(2146,900773258164101192),(2147,1035942826683719814),(2148,9187518998433075110041),(2149,8449626716386238996644),(2150,72241877799447149084442760),(2151,2535581006341135292624876180389956),(2152,1720444884026351671),(2153,2576145827664095567139441553227780),(2154,111225344864161882049978405),(2155,38387564200849226951163935),(2156,1013431426018943123),(2157,9187491975735597891741),(2158,77379554490087315038904480),(2159,61146779975913701523868611845883478020),(2160,29318849481636657039179805),(2161,9408961008055076266200),(2162,343045172178530189379176571761572204609736),(2163,1474612),(2164,7637681711578803675270),(2165,9335047910078071242909),(2166,1148554259522642124),(2167,114852565035843692616187925),(2168,1013431426489106595),(2169,77078208559972786263220425),(2170,37783433354935644885262384),(2171,9408979025201223770281),(2172,9408979025202364735701),(2173,309514329703691233527890755588),(2174,628947897750361596845895565510),(2175,1076479072627450006),(2176,8117540287063797563573),(2177,12987070831177568526416),(2178,9408960997608574828742),(2180,16711598134),(2181,9187469457737461080260),(2182,74357239914028594649227399),(2183,9335174032860353568969),(2184,995412629462950021),(2185,77380144799408472895103136),(2186,9076798001594171441305),(2187,9445746393866841956505),(2188,62870636594532526574338181),(2189,9371630605313799364661),(2190,38388006873149807557607455),(2191,2576106208444534829790038247866390),(2192,9445881502405955821775),(2193,75263639126318141287071912),(2194,500916249433740747871159991840370332123180),(2195,9187478468785342161058),(2196,332153477494243710764112797055557597061252),(2197,42374233867021091497122782124558704840),(2198,13134590746619634556996),(2199,13134644792563942072388),(2200,9408961008055680164041),(2201,68010194893611054184792209),(2202,1121518367436087494),(2203,14093884489945483583543),(2204,2039991),(2205,5132024103121147955450897218740386),(2206,549711271869839665271319838870),(2207,65289669010057028514816135),(2208,1148557009375387855),(2209,68010268698602297355378833),(2210,12986944720490987782175),(2211,631425893670518139329705582754),(2212,136903762043048),(2213,2292184663456931848695686485114911),(2214,1499304),(2215,604180935829842289425464361095),(2216,7859245309593845407878),(2217,1013431426489106600),(2218,2039862),(2219,1139547610023682263),(2220,11400650854583381794869),(2221,9445881510652360188111),(2222,77379554481080115515359377),(2223,5192853998051469881770670457815185),(2224,9335174015816043831444),(2225,76473745654669071303213208),(2226,633898146676441623362776121513),(2227,5608382208891056259125),(2228,8892375605649576943782),(2229,6198678034645072224309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4474a85791e75 0x39c4d784d319ae 0xc4c1a18b1b01ae 0x20344dd8afb0422) (w 0x14d467e8b411032 0x439c3c081df1362 0xb9416d89b7135a 0x1a148aa879316fa)) (q (w 0x55e17289ae81cf 0x22cc4c08347034d 0x9fc4d38ed30eb6 0xd0c3d88313098e) (w 0x18648ac8c628353 0xc4c3d881a90c36 0x77e70882088353 0x3b4c2db8981172d))) (q (q (w 0x23941f78389120a 0x26cc3388613127a 0x77c10887b10352 0x26944dd81350626) (w 0x1e4c31f82e5136e 0x9fc0078685134e 0x131c8aa82db21ce 0x40fc170815701ce)) (q (w 0xd040bf8e9a83bf 0xf2c7d54347822e 0x7dc49185b30b72 0xe2613f89a71c7e) (w 0x3a6a1e5c57d1609 0x2662281c1170682 0xf2c7c68347868e 0x29cc66089ab0e0a)))) (q (q (q (w 0xb944db81350cde 0x39c8aa863f101a 0x17bc0d481348797 0x131c1e582110686) (w 0x455413f80e70c7e 0x265a09ad0e70626 0x55c09a81a985ca 0x40fc07386b5154a)) (q (w 0x439c8aa827f03be 0x84473a9154826b 0xf2e0ab80e721ce 0x439c189834b22a9) (w 0x1634872434b85ca 0xd1c65545ef8afa 0x6a41a580d70bde 0x184c7c08c590cb2))) (q (q (w 0x203417289b30efe 0xc4c09a81570796 0x45543c990e704fe 0xb8407384e10d0a) (w 0x77c81f87190f92 0x3c5a09acb7d05b6 0x138409a8afb05ca 0x11c1ee413581ce)) (q (w 0x3bcc15e82a102af 0x9fc1a188a918f2 0x77e1878c3e8353 0x2d6c85a80e51621) (w 0x3b041eb89810626 0x3962b484c7134e 0x138478b8b01137d 0xb944d7813501ce))))) (q (q (q (q (w 0x1fbc4518ef2826b 0x144c28c859d0216 0x19543d583478686 0x1dd487391550f26) (w 0xf2e2ee87ee8697 0x233445d8b1506ee 0xf5e1e183f711ae 0x774342834b0baa)) (q (w 0x22ca1a5d1550686 0xdd43dc84e31da6 0x1bac38e8bb5104a 0x84411983430696) (w 0x1f8c401830718ae 0x439c4d3876f0fb6 0x157c2b3855d22aa 0xd2e35984970efa))) (q (q (w 0x315c0ee83d70cc1 0x12486f43d7860e 0xaf40db84cb191e 0x3b4c46889571de6) (w 0x260c4c288a90352 0x247481e89891302 0xd0c1eb87e30f5e 0x157400789a70c7e)) (q (w 0xf7633784970732 0x1e4c00086e307ad 0xf5e8aa83430d0a 0x26221a5c60d0695) (w 0x187c48e903d0352 0x1b8c3f183dd0f5e 0x8441a5800107ae 0x1e4c35986b9161a)))) (q (q (q (w 0x26dc8aa85010d0a 0xe6424b866f0efa 0x15a44df856b132e 0xb6c07390e70aba) (w 0x40f21a5c135001e 0x1cac3a78953162a 0x12477943d795c2 0x325449783d91152)) (q (w 0x221430688c50c4a 0xf5c37186eb0002 0x125c8aa89a70c7e 0x1f1c62b43d78cde) (w 0x3eec79f87df0a1e 0x1a143c988030f7a 0xd2c1eb43d98efa 0x439c28086850732))) (q (q (w 0x157c2b389b705b6 0x15ac4cb83d90422 0x15740738569137e 0xd1a1a5c135001e) (w 0x102c7e187750dc6 0x315c191832d03ba 0x156479d43d787c2 0xdc237844702de)) (q (w 0x2dec2898f231ed2 0x6043b787750fc6 0x26ac1f0852d07ae 0x45543c987190696) (w 0xb6c87384e10d0a 0x265c1ec82110efa 0x39c2b489bf0ad6 0x185c09a800f0aba)))))) (q (q (q (q (q (w 0x1ddc1839166806f 0x1e4c40b8e5b1b82 0xf64108877d0d0a 0xd4a1a5c135001e) (w 0x26ac24b89991772 0xf5e37189bb0e1e 0x22c44c483cb15e5 0x73415e8ae71152)) (q (w 0x115c1f388ab1802 0x26cc71886e307ae 0xd0c1a589bb006e 0x26fc4cb83d90422) (w 0x15a42b585670abe 0x3c09a80e7134e 0x26dc8aa82db21ce 0x183461a40378aba))) (q (q (w 0x2bac76982271a6a 0xaf461988a102fe 0x9fc1b481cd03d6 0x26ec58d80d70f62) (w 0x7ae87383130686 0x17e47cb810b1d35 0x1c2c6558fc702fe 0xaec178865d0496)) (q (w 0xda43c98613045a 0xd0c39c90e704fe 0x14a4748899322aa 0x307c15e42278d0a) (w 0x25ec12f88a91de6 0x89c4d98cf51f42 0x36c07184e303d6 0x264c4dd8b1b01ae)))) (q (q (q (w 0x39c27089a70c7e 0x14a439c855d001e 0x439c1898685026a 0x7ae8aa83430f62) (w 0x36c0718235183d 0x31ec1ba8ef3057a 0x26244c088bb1152 0x1b8c4d5903d0732)) (q (w 0x269c31f865d0816 0x20844dd42278686 0x167457586051a6a 0x30cc62588a102fe) (w 0x26cc11381cd057a 0xd0c0f587610efe 0xc4c2ae87930f62 0x1ce457d8659132e))) (q (q (w 0x26c434281350a52 0x439c13f80e7006e 0x5ba0f5d15505b6 0x51c063844905ee) (w 0x43cc86187f306c2 0x1fec02e8b130252 0x1d8c4b987f70c02 0x171c501875f0ec2)) (q (w 0x7ac108880d11b6 0x1ce457d8659132e 0x1e4c01b89b10a52 0x4d40738685055e) (w 0xb6c873827f06d2 0x345201bc55d22aa 0xe6417f866f0eaa 0x43cc4d986b51356))))) (q (q (q (q (w 0x20345018b5d1376 0xc4c01b80e70d0a 0x4d429482db21ce 0x40f438f8d1483d7) (w 0x2c544dd84e506ea 0x33f447189b31176 0x184c4bd896f12ea 0xfbc30e87610c1a)) (q (w 0x7ac10887b10686 0x4d434287930a52 0xc4c073883b04fe 0xdc8aa82db21ce) (w 0x22a40ab8ef283d7 0x36cc22e861d12f6 0xaca113c3130686 0x55e13f82b502ae))) (q (q (w 0x22a41bb82bb8312 0x26c44bd82ff9176 0xdc189883b03d6 0x4d428082db21ce) (w 0x280a1e5d15501ce 0x31844dd89ab0a5a 0xe4c71289b30d6a 0x1d4417f88f509d2)) (q (w 0xf2c82c87cf0d66 0x7ac4d882270422 0x439c01b83131076 0x39c09a850105b6) (w 0x7ae8aa877922aa 0x172c42182fd1c69 0x112c71242278efa 0x89c79d86d5161a)))) (q (q (q (w 0x1a143c98f811c1e 0x89e5cc8613026a 0xa3e3e0828f1c9d 0xa7415081130d4d) (w 0x22a463c81a91de6 0x13a20d4c27f134e 0x6a447a8989226e 0x84c32e82330dc6)) (q (w 0x2fc26d828f1372 0x38940d983931aba 0x45543c986d50ffe 0xb6c87385010d0a) (w 0x184c01b89b701ce 0x8445cc8135045a 0x3c0f589bf044e 0x1fbc61c89b085fb))) (q (q (w 0x6a479d898922ae 0x1974119870b0dc6 0x136c14789b90426 0x6cc0df8017017e) (w 0x140407386850f26 0x8b430989b721ce 0x8441a18b99026a 0xf2e8aa800f044e)) (q (w 0xeec14789b905e1 0xa3e5cc800709b6 0x26e410990cd0cb9 0x1b8c71889b087af) (w 0x1d4462b903d13ea 0x2ff44c484e9132e 0xaf445088a916b6 0x82c3e0808f039a))))))) (q (q (q (q (q (q (w 0xa3c00b802d07ae 0xbf41e5832f0726 0x8b45cc82270422 0x138434287930c26) (w 0x439c073800f026a 0x26fc01b915505b6 0x14a439c401783d6 0x137c3c785ec811f)) (q (w 0x1c1c6a54227932e 0x89c1ec8fb90b9a 0x39c87b89ab092e 0xdc16d90e7001e) (w 0x7ac4df808f1362 0x3912113c685026a 0x6244548b5b02ae 0x323c64688d7119e))) (q (q (w 0xbfc48d422d892e 0x41342f18da70536 0x73428e428f8732 0xbf677982bd0216) (w 0x6dc62a80430651 0x9744698c6117b2 0x22844528b5b15be 0xa3c2ce85ab05fa)) (q (w 0x19bc24b822d0786 0x8b61a185010732 0x146417ec0071a2d 0x14b404187751b46) (w 0x8b44d583e10302 0x8441a18b711316 0x1c6400b89b3044e 0x39c27082af0f26)))) (q (q (q (w 0x26dc8aa82db21ce 0x26fc04789b1006e 0x5e342813503d6 0x12a448b8f591315) (w 0x7b415e8bd5114e 0x45548b486fd039a 0x26ac01b82db21ce 0x26c400b89bb10be)) (q (w 0x4d40f589bf011e 0x3ee41a540378d0a 0x1a1409a808f1362 0x137c8378eee8303) (w 0xd0c01b8181132e 0xb6c87380e704fe 0x26fc04789b122aa 0x26ec342813503d6))) (q (q (w 0x459479d4037802e 0x362c8a0850f0b96 0x3e7c01b82110df6 0x26c400b89bb102e) (w 0x1a140f589bf011e 0x5e5be82e5026a 0x390201bc1211f49 0x5c50c408f802e)) (q (w 0x4d600b899e81cf 0x1edc37686eb1ad1 0x2e543f781af0e9e 0x2b7c4588b15134e) (w 0x437469d41819166 0x42b450641eb8a86 0x89e047801722aa 0x22842b783951ccd))))) (q (q (q (q (w 0x8b62638a070712 0x2f2c50a8fd51389 0x141c4bf837b1166 0x5fc0cf8199026e) (w 0x9b447d432f84fe 0x9b6188827f01c2 0xd2e2c38ec30c15 0x604183850706e9)) (q (w 0x41542ce8ecf0966 0x163c6ef8f6f0c0a 0xe6413691571746 0x284c50d8a1505b2) (w 0xcbc1a588190a86 0x3e7c6b882111446 0x13f439c866716ba 0xcbe8aa85431032))) (q (q (w 0x2c00880151f49 0xb621e5c58b0713 0x171c305813712fe 0x1df41e58f3f15ca) (w 0x1e4c40c8b5d1f3e 0x150c73187bd1ef2 0x259c50b432f865e 0x41545cb85c11312)) (q (w 0x3dbc30284b10b3a 0x15745d181991bbe 0x1d8450a83ef0ae2 0x280c67e8b410422) (w 0xc4c511867d1042 0x150c8aa879304fe 0x89c073832f15f6 0xf5e00b800f026a)))) (q (q (q (w 0x288a01bc037150d 0xf5c873878319fa 0x5c09a80e70a86 0x2ec40cc803087af) (w 0x184c33b8b5d0c6e 0x1acc2ae8a1b0efe 0x150c6ec87cf1a6a 0xb7487383130f62)) (q (w 0x421c7d8403195f6 0x2c5477982bd053a 0x25ec4b788a918f2 0xc4c58d80d70062) (w 0x1ec416e90e704fe 0xf5c8aa89a70c7e 0x89c073832f15f6 0x5c047800f026a))) (q (q (w 0x3e3c6fe8a148063 0x313430288af22a6 0x35c2e384fb1f8a 0x31e40d3829f142e) (w 0x25ec283825f02fe 0x269c67a90f517ca 0x1ad450f831304fe 0x97c023900c834f)) (q (w 0x31c415a829d053e 0x22a463c8375203a 0xc4c13f89a71176 0x3dbc2e18c4287b3) (w 0xf760cf86050c16 0x28540cc8aa51389 0x26a450990531f1a 0x41642ae83dd131a)))))) (q (q (q (q (q (w 0x1ed41ec895b12f6 0x287c50d86b5034e 0x439c13f8b5d0c7e 0x45542a1880d05ba) (w 0x2bec1eb80310422 0x5c113800f065e 0x23c506813501ce 0x348c1c54031802e)) (q (w 0x2e447a48e5701da 0x20473c408f89a6 0x455415786830986 0x39e01885d9002e) (w 0xde01b811f150d 0x3a843ba81330a31 0xabc3c98eb107c2 0x2832099c53122aa))) (q (q (w 0x5c4ee41a7802e 0xcbe00b8a16844f 0x69a1ebc0171445 0x42c74441a785c6) (w 0xf760058bba87b3 0x39447b580cb0715 0x3d245c8900300b6 0xabc3c98fa909a6)) (q (w 0x184c3bf801722aa 0x69c4cf43ef8cee 0x135441941a7802e 0x1fd48408b0e8817) (w 0x286a224caeb0d6a 0x3d74096444b802e 0x4b68aa82af0f26 0x3b52254c2dd0269)))) (q (q (q (w 0x3dc4e2450f8f62 0x15be6338dd88a3b 0x3a6a2f7cb2d0569 0x27741a08189022e) (w 0x2c0a2fcc27f0626 0x12a4873460d892e 0xc40d3832f0bf2 0x4162197d155002e)) (q (w 0x2f2c13f89a71da2 0xc4c1bb88b315d6 0x18642b690fa8c33 0x18c401180c10226) (w 0x9fc189834111f6 0xd048738e9d0312 0x69c113818922aa 0x5c4cf82dd0062))) (q (q (w 0x280a113c0171446 0x5c8aa82af2246 0x89c19781a706d2 0x89c2eb8210844f) (w 0x5c25490e70626 0x2bea113c1a70062 0x112c33b832f9f76 0xcba254c2270a62)) (q (w 0x3ada2ebc677044e 0xb745dd8fe90daa 0x311c00287bd1006 0x175c2a2853d025a) (w 0x5c3bf86130cee 0x40c541412d844e 0x32443be80410aea 0x12a40968aad1522))))) (q (q (q (q (w 0x4b63f38227002e 0x197c14485511e75 0x70419087890426 0x1ef4401870905ce) (w 0x184c33b8e311f02 0xabc09689b3137e 0x3c018801722aa 0x4b611381a706d2)) (q (w 0x125c4ee818906a5 0x8448aa80171426 0x1b8c01881a7025a 0x70600b86fd1446) (w 0x5c0e08e311435 0x6245a741c18062 0x1f6422890008513 0xfbc7b58f5709a6))) (q (q (w 0x184c00780310bb2 0x14c45ae85010cee 0xfbe7cf8f348643 0xc8446c8a8d0daa) (w 0x89c00b853105ba 0x1dfc0e08135025a 0x112c71886770c26 0x89c83843218062)) (q (w 0xb7436c4451802e 0x79c002801108a2 0x455415787930642 0x184c0e08135002e) (w 0xfba190c44b0cee 0x19dc309877f05ba 0xc84270845087df 0x12a636a83ee88a3)))) (q (q (q (w 0xed44738f1f150d 0x5c254882b0cea 0x89c1b4800f0bb2 0x38c43bf81a7025a) (w 0x4d42988b5d0062 0xed41ee8f32876b 0xc84270845105ba 0x70422586130cee)) (q (w 0x70609a8227002e 0xc867998cb90e75 0xc845c489271055 0x2cf45ae805108ee) (w 0x1e4c3bf86131c62 0x176400b9155055e 0x89c0d383690062 0x151416e8a1b0d06))) (q (q (w 0x5c09681c1026a 0x32e48588c5a80a3 0x1dfc21383ab09aa 0x184c33b82dd20e2) (w 0x4d4113879300a2 0x393a0e0c44b002e 0x1c5426a820b049e 0xabc7cf87bf1776)) (q (w 0x184c213842b22aa 0x89c16e8a270cee 0xc47188135025a 0x7040f38005001a) (w 0x10ac22586130cee 0x4554157801700a2 0x14f483841c18f26 0x89c00b81c103cf)))))))) (q (q (q (q (q (q (q (w 0x2f7c12741c1826a 0x1c543ec820b011e 0x1e4c7cf83ef1086 0x109c215812d001e) (w 0x38c4309877f00a2 0x45541578b3d0062 0x2d7433b82dd002e 0x112c09a81c10a62)) (q (w 0x35742ab83ba8643 0x1cd431b8e250072 0x2d7402d83211056 0x7042988b3d09b2) (w 0x1dfc30986771c62 0x4d402884270896 0x45541578793025a 0x3c01885d9002e))) (q (q (w 0x289a01cc1a706d2 0x2c32028c227002e 0x2c248aa405b8b2e 0x8442d78180825b) (w 0x42c09684fc8383 0x2b9c8aa81a70682 0x79435643219162 0x197c62b832d0646)) (q (w 0xfb40eb80110eea 0x38b450941e595a6 0x542cb8b0d0d66 0x2b4c2e681e51f4a) (w 0xdc2ce81810422 0x5c0d3800f0062 0x22dc4ab805122aa 0x370c37b41818072)))) (q (q (q (w 0x11741198a132296 0x22d4468830718ae 0x6241bd88b9122e 0x456c005432d8682) (w 0x7044018ad30cbe 0x44c31e894f065a 0x60400c812d021a 0x2b9c19082dd21ce)) (q (w 0xd040c4837b1162 0x3c01889a70c7e 0xe48aa8017034e 0x165c0a7412d80a2) (w 0x5c09689dc8303 0x15740218c8c825b 0x22bc00c845f00ca 0x18c09d8121023e))) (q (q (w 0x16b47974063832a 0x214c0318a9718ca 0xc1c184905f111a 0x18e0c48497143e) (w 0xc844688df10275 0x439c0318377116a 0x277416e83410312 0x9940ca8a13142a)) (q (w 0x4b4283826304be 0x5c0d38031134e 0x2852031c03922aa 0x3cfa096ca130732) (w 0x4b401c41c19006 0x284a031c063002e 0xe400b80630cde 0x1447cf80171446))))) (q (q (q (q (w 0x1447cf83d680c7 0x22a444090848643 0x37c48d863d0a32 0x131426583c30086) (w 0x2f9c63285ed0eb2 0x63c2b58b65191a 0x19bc50a89c5025a 0x269c3c9863f092e)) (q (w 0xc8401c9155002e 0x284c0d3803100c6 0x303c7f24063802e 0x2dc2a340df86f6) (w 0x326c45880df04b6 0x1674237847d0686 0x3a2489a82110216 0x361c01683e71d2e))) (q (q (w 0x332c6be80330afe 0x134c329808f1d1e 0x3c018879300c6 0x185c8aa8017034e) (w 0x1447cf877d0072 0x3cc0f28fa4805b 0x456c097800f01d2 0x1e3c70040639006)) (q (w 0x5c0318b8f138a 0x324a031c1a70062 0x3e4c697408f831e 0x2c544ab8911057a) (w 0x23ac4788b5b1152 0x75c26284ed11ea 0x22bc849859d0242 0x3a407990e7006e)))) (q (q (q (w 0x43c04789c501ea 0x125c33780630422 0x287c5098a15025a 0x5c8aa82af134e) (w 0x35c0288039001e 0x69c0188321005a 0x3b46918fa480c7 0x18c26980fb011f)) (q (w 0x40c50b402d805a 0x5c01682d90c2e 0x273a016c0510072 0x14c40f340638b2a) (w 0x267c1138017005a 0x11c4000402d802e 0x1dd41d284030022 0x3ef407b840b153e))) (q (q (w 0x1a0c01885951996 0x4d401685390f02 0x18f40d78f628003 0x3644588047162a) (w 0x30cc74d81b7036a 0xc44870843506ee 0x287c00089c5031e 0xd0c00b8031134e)) (q (w 0x69c82988030422 0xb74873915504fe 0x288c01c802d026a 0x443c00b80310b4e) (w 0xb482988030422 0x432450b40018f26 0xb400b81350002 0x61138017144e)))))) (q (q (q (q (q (w 0xc42ec84c305b1 0xabc1738f9f0002 0x69c1b4801722aa 0x14401686830526) (w 0x349c1f28ff081bf 0x3e2209ac081025e 0x415401985130b06 0x4cc07387751b46)) (q (w 0x4d416c8eb107c2 0xe430b800f032a 0x20467b8f9f0002 0x1e4c02882e701be) (w 0xda400b9155055e 0xb43418293034e 0xc43d289c48073 0x3eec10881a7002e))) (q (q (w 0xe4028802d0d06 0x15142968f168063 0xe40188b668073 0x5c016800100a2) (w 0x3e3c86c838c8003 0xb630886ae802f 0x3c9438a82570171 0x127c79e8f008063)) (q (w 0x2c77340398956 0x37e8308a2680a3 0x2832073c60d13b9 0x4477f413381be) (w 0x1dcc64082ac826b 0x4d20d3c7f715f2 0x4d62c690d90afa 0xe220f2c19b22b9)))) (q (q (q (w 0x66c0f28cf3189a 0x89e259914283cf 0x2374156c6eb14b9 0x173462043219b22) (w 0x1ecc577432d8e0e 0x1421dac59f0ac2 0x38a450b40518022 0xf5e65390e68777)) (q (w 0xf7629c852314e1 0xfbe54a852d14ed 0xf74537852d14fd 0x100e5b685e687bb) (w 0x8fe11a823f1f5d 0x112e2c185970711 0xca2228cc691705 0x6dc22844a997b2))) (q (q (w 0x130e18488fa88a3 0x132e2bf85910711 0xc82276d0210579 0x1f9c2e843219962) (w 0x154625583888a8f 0x31e4495897b0add 0x155e189829d1132 0x222a2b7c3411d39)) (q (w 0x405c39587330476 0x2f2c575895718fa 0x8ee35a88a1114a 0x18147b785c30711) (w 0x9dc818457583ca 0x68c0d880070106 0x1fec00b812903d2 0x39341f18d0b1cba))))) (q (q (q (q (w 0x1d8c3af85c712e6 0xf040029078802f 0x18047948a411c16 0x14320f4c4b720e6) (w 0x3b4c40787b3070a 0x36c07188a1114e 0x45c4918a070866 0x16742e189991e76)) (q (w 0x5c4d781e9098e 0x26cc21683130c1e 0x36fc74089bf0ebe 0x2df44db89ad22c6) (w 0x268c539800f1356 0x176400082d3136a 0xb6c8738b4105ca 0x5e7d9880d0f22))) (q (q (w 0x26dc4dd905b1365 0x316487989af136a 0x1e4400082e5002e 0x2d044d68405101a) (w 0x5e406879105ca 0x20347c68b450269 0x5c4d241e98a7e 0x5e31582e105ca)) (q (w 0x1e443fd912b0ff9 0x14362e38529101a 0x1d7c4b990771215 0x34d22e8c5c70b23) (w 0x184680c85d7962e 0x119c30e8155053d 0x2e5a0aac31704fe 0x43bc14f45d78bae)))) (q (q (q (w 0x18665e58aeb0fea 0x175e18985d7057d 0x14fc557877f0605 0x301c5be8d010bae) (w 0x5c2ce8afb13d2 0x30dc4da430385ca 0x2df468082e50606 0x301c4f48afb0002)) (q (w 0x175e61b8d008607 0x453a861b980e 0x2bec00b830314fa 0xc0e181909513d2) (w 0x161c71c8d2b12d9 0x1e544d78041135a 0xb943d687670ed6 0x2064202869b0a7e))) (q (q (w 0x3ff2181c3030efa 0x59c7e683670d62 0x161c27c87df1ee6 0x3c4436783c08c3f) (w 0x140388def1be6 0x11d460483f30be6 0x1da43b5861f1aa2 0x1df459f87ad0ece)) (q (w 0xb6c34b82e50002 0x2fea2f9c8210a7e 0x96c4d289c10f62 0xb94359863303fa) (w 0xb6c87385f315f6 0x27e402f86971e22 0x3ecc00b853f00e2 0x7cc3a6461f8606))))))) (q (q (q (q (q (q (w 0x1da425b83c10c3e 0x3c4400288210f5a 0xc0c34b853f00e2 0x1d3412586e083e7) (w 0x7cc1d3844d180a 0x40388f1113f2 0x12dc29f88210d2e 0x5c1818fb30be6)) (q (w 0xf0600b82be83e7 0xf043d88a090fd1 0x2bec16d90e70b3a 0x26941818fb30be6) (w 0x41f471e86e30d66 0x7cc1b389f903f2 0x3acc7d982e50002 0x14fc18186971042))) (q (q (w 0x27e40fc8d0483e7 0x108c23a847b1b52 0x382c5e243c1896e 0x182c70184110d5e) (w 0x3acc0f9817f1812 0x14fc1e084b70002 0x7ce18186971042 0x29042188d6d1811)) (q (w 0x12dc3058e031c16 0x1aac71e461f8782 0x1b84312c24b040a 0x18ae25b8da91456) (w 0x1ec45f28343213d 0xb4c17283131382 0x5c7d985f315f6 0x187c0bf82db21ce)))) (q (q (q (w 0x208429f81f30efe 0x269400083030d2e 0x1b841258e3d0d66 0x5c4108fb305ca) (w 0x187e18186970002 0x1d2c60281f91e21 0x187c7214653896e 0x1dfc32982910496)) (q (w 0x1a5c00083c103e6 0x17cc25b853f1042 0x7ce00b83031f66 0x257c32986250521) (w 0xd9c23a8b8d00e2 0x2da438b85550ed6 0x14fc2f981f30f02 0x208434b80170002))) (q (q (w 0xb944d583031f66 0x18240cc859a83e7 0xc0e21584230c02 0xd9e000861b1aed) (w 0xb948478add1e75 0x2bec40c85870076 0x101429f81f306ce 0x1eb43ca8f1686cf)) (q (w 0xf063be881905ca 0x301c00085d71369 0x14fc1b383c115f6 0x2df417284050d36) (w 0x2bec1898c3c86cf 0x119c4cb43c18782 0xf042c3858915f6 0x180487383430aba))))) (q (q (q (q (w 0x12dc16d817f180e 0x26dc4dd882117ae 0x7cc1b388e105ca 0x101434d853f05c2) (w 0x183c3348d1483e7 0x5c0f982be85b7 0x7ce2c48eda802f 0x1ad457587530c31)) (q (w 0xb861a18e9c857f 0xd9e3be88190f59 0xf0613f834311f5 0x11d61c48f3d0c5d) (w 0x12b41d3900f15b1 0x106c1c9912c8aab 0x2d544c0848315be 0x1ad43d886692032))) (q (q (w 0x1ae40da8cea8baf 0x335446345f384c6 0x24c458a89571bc6 0x183c37288931132) (w 0x262486846198cd2 0x40cc0ab88871152 0x1e5426c83468c37 0x131c2b484e88c3f)) (q (w 0x189668c8a1889d3 0x27145038bed03d1 0x9fc15f8aa51142 0x316450d86b50626) (w 0x18be3c88a19101a 0x454a329c19903d1 0x19564068f8d168a 0x67c28380a313b9)))) (q (q (q (w 0x27143178a150caa 0x4152317ca190ca6 0x171c6b79117211e 0x18bc5528a17142a) (w 0xa4c1738653138a 0x9fc15783690e32 0x203462c8a1b0d6a 0x304a317c7911432)) (q (w 0x14239433b8676 0x37a470982dd0fa2 0xeac34785450002 0x1e5466c42dd9dae) (w 0x27740fb8b308a8b 0x9fc0008a1d0792 0x7920fbcb8f179e 0x313467990550b1a))) (q (q (w 0x165472f41e58a52 0x12ac2e090548ca7 0xdfc293860b0c0a 0x19663cd8d068cab) (w 0x15fc3c380c909f1 0x3bcc5c7465f8f7e 0x277445689891152 0x1b944cf81231416)) (q (w 0x28345148a231432 0x206c40188171032 0x42c0008a1d144e 0x262449d90248ceb) (w 0x19f62e590548cef 0x1a0e3ca90290f59 0x454c342cf6b09e9 0x472391348d4f)))))) (q (q (q (q (q (w 0x134c10746ab8a52 0x109c7f346ad8f2a 0x1e442e18d068d5f 0xf4450946b18002) (w 0x1b664548c7087a3 0x1b861d081b71d0d 0x3d22357c57f0d5d 0x25b237ec4cb1ed6)) (q (w 0x11dc62047059c6e 0x1c263cd85cd0fca 0x263c22283e3227d 0xe942698d6709ea) (w 0x1c3e07b8c188e17 0x182430585c922a5 0x41542e186048e3b 0x444c38e84a522a6))) (q (q (w 0x1c7e33f8eec8e3b 0x189a399c3db1e09 0x39f235cc6b921aa 0x36ec33e473581fe) (w 0x1e6c4fb9141228e 0x1ce60008a248cfb 0x14fc512473b943a 0x1d6e2058c748ea7)) (q (w 0x3dc59a83b10c06 0x27144cf8dc90b12 0x5fc0c38183131a 0x1dbe50a878b1432) (w 0x28ba2a6c3c90a99 0x22ba3b9c53b0756 0x134c74a8fc119b6 0x13d40278fbe8eef)))) (q (q (q (w 0x415471383a50eee 0x134c2908d290f36 0xf523bbc5211baa 0x20fc7f988c508ae) (w 0x287c56286b9144e 0x13c71543d58aba 0xeac3478ce9082e 0x190c5e383d51436)) (q (w 0xae4025864503a2 0x254c87389891152 0x4ac5e1896f124a 0xfd41a18c9b068e) (w 0x16742698501141a 0x1e54713810b226a 0x28a437286d30a42 0x450e87810eee))) (q (q (w 0x267a025c3c3144a 0x14843ca8e270246 0x2cac4cf42b9944a 0x282c1a3804b21ce) (w 0x1ddc51486e50572 0x43c08795143a 0x1b4c50683c3144a 0x3a92025c4d30a42)) (q (w 0x1f2450689c50266 0x1894123869e8573 0x22bc65983b71452 0x3a244e2811f0306) (w 0x454c2c480df203e 0x37a45068e950aba 0x1b4c3c08795200e 0x176428082af144a))))) (q (q (q (q (w 0x27743e484d30a56 0x91e0c1846681bf 0x91c1dbc6d31419 0x3dc64c89c51452) (w 0x287c06f8bab131e 0x277426984e10a56 0x20840f2898c81bf 0x288c4e2817f030e)) (q (w 0xc4c61b82470782 0x28340008a1d143e 0x60c15c43d58da6 0x267a15cca0d138a) (w 0xf5487382b901ea 0x1b4c06b8ccf142e 0x2eac18983c087ab 0x267a321c0d7133e))) (q (q (w 0x285432181830a3a 0xf54512451d876e 0x3d48738ff71432 0x1b4c50682b9133e) (w 0x25945c742b98a3a 0x1f244e281330306 0x1b4c506834101ae 0x34ec0f58a9887ab)) (q (w 0x171c40686f91a12 0x48456980010332 0x3c2450c451d8a62 0x285c5e588b30a3a) (w 0x9fc1898379053e 0xf5407a8e2121ce 0xd0451480d7144a 0x267c15c86d3141a)))) (q (q (q (w 0x40608090e68573 0x28343e481330626 0x394c5a190e687ab 0x14761bb88b31796) (w 0x20a437280011439 0x1472321ca291446 0x79228ec99f0682 0x162c48641e58336)) (q (w 0xbaa322ccef20aa 0x16e421046f98b8a 0x74c05088410b66 0x3634130844110da) (w 0x37406c88a1114e 0x281c1a081170146 0x27744c689c51246 0x284c0cf81991436))) (q (q (w 0x2d04617871d0d12 0x450e8a1f141e 0x1b4c50683130f22 0xb545058b8f04fe) (w 0x28e258834c8143 0x9863818edd0ff1 0xdb4085859d0d05 0x9fc0c483411d36)) (q (w 0x267c16a8a0b13ba 0x1a543c190e70626 0x1b4c506852d2262 0x3a7a1a6c5691016) (w 0x16444ee89110b3a 0x267c09685311e72 0x1dfc8738a1b0626 0x1b4c50680010f06))))))))) (q (q (q (q (q (q (q (q (w 0x110650a85690f2a 0xca421087b318e5 0x24cc6a38dd11082 0x183c79c88a1119e) (w 0x1a2413f8a1b025a 0x36c3d68a0b0cce 0x20ec29882d501c6 0x287c5078313133e)) (q (w 0x1b4c5068001143a 0x284c50a85690f2a 0x1c0e6f690e68653 0x28541a684410652) (w 0xca2220c80b0653 0x3cda194c80b0866 0x3a544ee871d8572 0xca43c0852309a6))) (q (q (w 0x1b4c8b58a0c8653 0xca651383291452 0x1c0a3bcced513b9 0x1ec43bc43298652) (w 0x1c8c7d7891e8e07 0xcfc01285ed0452 0x3ce448b8d450fa6 0x22e42d685a315d6)) (q (w 0x14741bb836d1166 0x450e8a1f141e 0xd042b48189190a 0x2e3a012c6d3141a) (w 0x2834012833f8626 0x2f3c4cf8a270da6 0x2774012c99f142a 0xdb621983291446)))) (q (q (q (w 0x2dda391c669057d 0x63c5098cbd092e 0x2714385859d0ada 0x2eac4c780f71d5a) (w 0x288c21385d9141a 0xf5406b84e10652 0x148c3c084d31d2a 0x267c513836d0da6)) (q (w 0xdb629c8c188653 0xbca266c5610999 0x8dc2cf85a50432 0xdf46cd8c0d02b2) (w 0x22cc488886706ee 0xc4c2b68845197a 0x277428e8bce846f 0x267c3698a0d0626))) (q (q (w 0x6546ff8c1085e7 0x27740a780c10b52 0x113c01e83c910b2 0xdb427b88af1426) (w 0x28740a885930766 0x138421384230002 0x1e0406b8e9509ae 0x19a01ec99f0a7a)) (q (w 0x3f3c42782750792 0x3522033c8391062 0x2b8c45d8aeb121e 0x14242d2890111f2) (w 0xf4c01f84cd04ea 0x27142b680d900ce 0x7474a84c5007a 0x287c50782f301ae))))) (q (q (q (q (w 0x287421986d3141a 0x267c29e87810002 0xc4c62789dc807b 0x3d32033c6d3141a) (w 0x19c1c287b30b3e 0x287c2b680d901ba 0x1b4c5068001143a 0xfe426888cc80cf)) (q (w 0x183c33590cf003e 0xec41e48a1b099a 0xdb427b8a130726 0x131403389c50b26) (w 0x287c50780d71d2a 0x287421986d3141a 0x267c29e87810002 0x331c50b82f3007a))) (q (q (w 0x1b4c5068a2716ce 0x331c506401f8652 0x90c819403d8da6 0x25f43d9838480cf) (w 0x38c4ee85a9189e 0x2e3c189883b01b6 0x10cc3698a0d143e 0x289c2b48001143a)) (q (w 0xca450b801f142a 0x20ea00fc99f007a 0x85c6cd414f8626 0x3d44e28133031e) (w 0x25e4568814f21ce 0x2fa445d8ae31222 0x94447a88eb16b6 0x289c50784c70ad2)))) (q (q (q (w 0x1b4c5068001143a 0x10e40ad421781ae 0x32f448888670bda 0x15b40c78237108a) (w 0x2eac1ea80f7138a 0x287c5078217142a 0x35c3698a0d144e 0x172c8b58a28842f)) (q (w 0x1740908e8920aa 0x28545d584d3131e 0x63c2b48d82846f 0x9d63698a0d138a) (w 0x2b4c82a85cd07d1 0x22bc09082751452 0x3e407a80eb0266 0x8dc2b4814f21ce))) (q (q (w 0x85c50b87950a62 0x7c3698a0d144e 0x208a075c99f01ae 0xd3451184930d76) (w 0x2e3c189845d1452 0x15a43698a0d13ba 0x3ce207aca27133e 0xe547fd8911067e)) (q (w 0x28344cf80f51426 0x288a07aca270da6 0x3d45138441004a 0x143c5148a15007a) (w 0x15a43698a0d13ba 0x22ba012ca15144e 0xf8c3e18ad301a2 0xeb43bb861520aa)))))) (q (q (q (q (q (w 0x3462698ce91a52 0x3d621585cb1ded 0x27745058ca5171d 0x3a640a8899f0246) (w 0x34407a90551ace 0x1b4c5068001144e 0x13843ca801f0bb2 0x37d426985230f02)) (q (w 0x289a00fc0eb004a 0x15743698a0d0e06 0x28a407580251722 0x17e45e7401f803e) (w 0x1b4c5068b67133e 0x3465ad8ca2804b 0x289c00f8025142d 0x68440a9120804b))) (q (q (w 0x3e6149824e81d7 0x41207ec0fd21cd 0xaa487341058526 0x85e15590e68343) (w 0x439a11bc78321cd 0xa4c17341bd837a 0x9d614982e8849f 0x72a0e2c2930389)) (q (w 0xa4c19841cb8526 0x34e14980d28553 0x439a155cc4521cd 0x38ac87342e7963e) (w 0xbce1498f4485d3 0x439a194c2931e1d 0xa4c08441c7838e 0xcc61498fca8213)))) (q (q (q (w 0x439a19fc29320dd 0xa4c19941c38386 0xd361498fe28667 0x42221b6c2931cdd) (w 0xa4c153437d8526 0xe161498b58854f 0x439a078c0f121cd 0x36ac87343b1a202)) (q (w 0xfe6149912887a7 0x28c2044c2930111 0xa4c22944398526 0x113e149914e8883) (w 0x722229c2931f99 0xa4c7a841c98526 0x13461499050899b 0x439a239c29308e5))) (q (q (w 0xa4c3b941a7834e 0x142680990e68527 0x15ba287c52b01e9 0x9fc735451d822e) (w 0x183c372864a8ac3 0x192e07990568bf3 0x1c0e2c085930711 0x1c2e132849b17e5)) (q (w 0x29aa3b9c17f0781 0x22ca03bc06b00ee 0x127c2a847798892 0x2ed41cf8c828aa3) (w 0x1ad45758a211f3a 0x38418d8378873f 0x154442a865886f3 0x19662e386091c9a))))) (q (q (q (q (w 0x429c67986210c15 0x1a12310c37f0a4e 0x2a2c28f84d30f16 0x108c3e7855d0ae2) (w 0x3d6c5514685884e 0x261c48b87b10d0a 0x26045758d351556 0x934400468595aa)) (q (w 0x39843838687103e 0x144c3ba87710a2a 0x2ca2126c3e10f3e 0x305a3c1c319036a) (w 0x34a23c4c56d15da 0x32da3c9c4d30a42 0x33642a847a581f6 0x26f23d5c5271fba))) (q (q (w 0xe945d2910b01da 0x4962698013024a 0x442c5358fdb1379 0x149c2698127074a) (w 0x1c4c41447c3824a 0x106c0d180b70e82 0x18123a0c6010c06 0x12e438981a31052)) (q (w 0x82c0568741096e 0x156c014802f029a 0x2c3af84f70b82 0x3f6c72a83ad14da) (w 0x49c0048e5715fa 0x134c3d1820f0a4e 0x263e1812502f2 0x3e92017c7810b75)))) (q (q (q (w 0x149c26981270012 0x21541c44009824a 0x1e8c10787c30012 0x449c55a400989a6) (w 0x49642a85c113fe 0x149c3568cd71569 0x4941c4412789a6 0x442c55a4125824e)) (q (w 0x49e2698125074a 0x31c209804f1f49 0x49c6af83e10f56 0xe945d28b8d0eba) (w 0x134c29381250956 0xf8c6d88e26824b 0x3b40078424824f 0x442c4de41799fb6))) (q (q (w 0x2e343ae812702f2 0x149c25583a509a6 0x32400a4127974a 0x41428d85150026) (w 0x1d743b38e5506fa 0x4e09384d30a4e 0xf8c7cc89f905d9 0x26f2064c8270a4e)) (q (w 0x5e62ce800f224e 0x4a41638f7f0a31 0xbb6293820f203e 0x57421885c10ab5) (w 0x1d9c094838b0a36 0x50c008415d85da 0x10c61f185270a36 0x32600480c91f05))))))) (q (q (q (q (q (q (w 0x180430284b90345 0x175c56344ab9052 0x19342068aab1592 0x3aa43f184ab0702) (w 0x5360a6820705f6 0x92c4908e490345 0x39942408711040a 0x5342ad83890aa2)) (q (w 0x144402780550192 0x395427a815d0862 0x1d743b387950f36 0x38cc269852705da) (w 0x49c092863f0012 0x4c78540c982f2 0x31c28d80150b82 0x49c293800d01e2))) (q (q (w 0x407c7d240138192 0x3f6c09384d30a4e 0x48421840c781da 0x31c3ae84f50716) (w 0x149c7ed80ed001e 0x334c063c12709a6 0x31c00980ef05da 0x26093800909a6)) (q (w 0x13dc1d68b9114d5 0x2427c875d203e 0x4e293812709a6 0x170478580cf0ab5) (w 0x1d7c1078013002a 0x49c00484f90eba 0x2892004c4d30a4e 0x47c4de401393f2)))) (q (q (q (w 0x15e400a86ad0a36 0x419200ac0090b0a 0x255c2fc90d10d72 0x25dc4988b151252) (w 0x2b1452c896f12ea 0x1ec4372860f0cd2 0x1dc8a88086818f 0x104c3498f990052)) (q (w 0x2aac1d58e771e56 0x2b045648ac7018e 0xfd42808abd148a 0x1e4c22b800f09a6) (w 0x3e64874407792e6 0x2ad2063c4f30826 0x83c3b487a300ee 0x35b435685c519ae))) (q (q (w 0x149c00783890aa2 0x15e42c3855d09a6 0x1de00a80090b0a 0x54094804f0025) (w 0xf6c28d8077005e 0x134c10787a30a4e 0x31c58e84288027 0x3c1ed897309a6)) (q (w 0x149c2e2801307d2 0x1dc25b80150012 0x104434c91528027 0x43c4005838d0716) (w 0x1dc25b80130022 0x242bc8585002a 0x162c6b640098a4e 0x3aec7ca40138af6))))) (q (q (q (q (w 0x560048e3b14da 0x20da017c041188d 0x2d6c52a40778b8e 0xb3452240c79796) (w 0xadc0ba8c708193 0xa0c30540cf84fe 0x1a2c31a40f199de 0x2cda092c3a70d96)) (q (w 0xbbc10141278efa 0x22ec45483771de6 0xc4474d414d8686 0x8ac0e2415d84fe) (w 0x11844238de9006a 0x2a720bac7690ed6 0x18e189831100c6 0x285c63c82d31471))) (q (q (w 0x293c031905912f6 0x15743ec8a9d0802 0x1dd43d686b309ea 0xf745b584610c72) (w 0xeac347878107ea 0x1114474406394fe 0x1f4420d8417089e 0x285c00082e503ea)) (q (w 0x18c53f83ab02f3 0x4054423420381ae 0x7d43ba841b082e 0x80c0e489fd2216) (w 0x29fc1d580d700c6 0x371c0bc84f680c7 0xf5c53f83ab00c6 0x1a4c0de863880c7)))) (q (q (q (w 0x1a2c7a7841a82f3 0x72649b902a837b 0xaf437288a518de 0x2e8451942038686) (w 0x1ad43e5420f959a 0xcec43a422b8cda 0x31e417f8c63056f 0x15a411542cd81c6)) (q (w 0x322c1e684a88457 0xb4e1cc8c8d18c2 0x22b2176c1850f11 0x1d12177c5e31676) (w 0x3ce217dcca90446 0x15a40a783131bc2 0x7260e488a4829f 0x289219dc0f72141))) (q (q (w 0xe2e20d83818d1e 0x3b5c70990bf0756 0x16621d6c00f0a76 0xe0414943cd888a) (w 0x13541d68039079a 0x1b7a01cc00f1dae 0x2d840dd8d7b088e 0xeac3c590cb05ca)) (q (w 0xa4e1d684d50eea 0x3dc16ec2dd1449 0xa4c269800f0072 0xa4e236800a8073) (w 0xf5e18d856d1089 0x105c223846d00a1 0xeac3c5869316c2 0x384c26a87750a76)))))) (q (q (q (q (q (w 0xf761d68ed7001e 0x105c1948b890525 0xeac01c83810eea 0x3c1d68e130a76) (w 0xe61ee8ed709aa 0xf7401c80fd05b9 0xe2201cc00f09a6 0x30742c28f3d1a4a)) (q (w 0x3e94037846b0756 0x14ec01c848f1dae 0x128c69242938f16 0xeb633c8eca85bb) (w 0x104c265854f0799 0x4841f187330a2a 0x2b221eec06f0a76 0x2ad45638d07186e))) (q (q (w 0x295c4178bcd1582 0x2b0c2a782df05ca 0x6ac85f8445079a 0x1bc1d682ab0d26) (w 0x3b5c7d2829307ba 0x11ac3c5853b091e 0x6ae1d580390676 0x27bc56489e705d9)) (q (w 0x341c55189d7158e 0x16a45a542df9d02 0x2b1c4f783d7030a 0x28320c2caa313ae) (w 0x61417182ed929a 0x153c36880d705be 0x11b426583891586 0x157473b82ab080e)))) (q (q (q (w 0xa4c1ee806f075a 0x14ec2478ed71f4a 0x6ac1d5833b0f16 0xe423584450906) (w 0xa4c1c084168527 0x123c76b8fa500de 0xeac01c878b0a76 0x1bc0d5838b0356)) (q (w 0x123c1d58ed71f4a 0x6ae01c853b0f16 0x106c208806f0719 0x105c042836c8527) (w 0x3c1c68a6b0722 0x123c1d582ab1dae 0x1a2c3c5853b0072 0xbb43d642df8356))) (q (q (w 0xaac7d982e502ea 0x1114008857f0676 0x1e2c24782930942 0xe4235800f1dae) (w 0xeac0d5868b0a76 0x15fc1f186d1030a 0xb7c0378011082e 0x39dc06b833b0556)) (q (w 0x11ac22284830aba 0x1a2c14984a1096e 0x14ec3c58039091e 0x6ac00783ab1dae) (w 0x6164598acc8073 0x16643b286c91ead 0x1a2c0fa8b6a8357 0x26542d3818c8527))))) (q (q (q (q (w 0x30bc5648ac713ae 0x12ec39b873d0fee 0x6340fa8e72831b 0x13840318a9a831b) (w 0x6344d840638f16 0x12dc345803900c6 0xdf428a82930ed2 0x154c73b8029010e)) (q (w 0x6ac26a854f0afe 0x111425b84bb0942 0xe41d584170822 0x296c0d540638d16) (w 0x3ba434583ab1d8a 0xa42668e76831b 0x26f2149c3ab00fa 0x106c31c873d0e2e))) (q (q (w 0xe41d58029006a 0x26f2014cce90d16 0xe4007802917e2 0x15540e2402999d2) (w 0x2b643458e8d0442 0x2b6420d802b137a 0xa42a78599079a 0x1e2c00483e1031a)) (q (w 0x18c34580390756 0xd601c89bc8053 0x5c4108175185d 0x5d634583ab07ea) (w 0x408c36488170e85 0xfcc204847702ea 0xa401a80010fa2 0xa634583ab00c6)))) (q (q (q (w 0x1c4092895f0b31 0x39dc4d084730eea 0xa40028453089e 0x1a2c01c83ab0f16) (w 0x135c80181048053 0xa427a84f70eea 0x1a2c01c83ab0f16 0x1c476480108053)) (q (w 0x1354194838f024a 0x13d48138edb0eea 0x1a2c1d5878b001e 0x128420a40638052) (w 0x135c0288329071e 0x49634583ab001e 0x5d600884a107bd 0x2dac25d81f5010d))) (q (q (w 0xe341c884170822 0x3c0928e7701de 0x164c2c081750072 0xeac345802900c6) (w 0x21c14981bc810f 0xeac01480630b02 0x70c21440298d16 0x102c3ba805102ea)) (q (w 0x3c0808c191cee 0xa41e9868b0f16 0x12dc0d540518756 0x10a41c784110762) (w 0x1a2c007838d084a 0x1441d5802907a6 0x5d42568b9c80a3 0x70c3ba82e680c7)))))))) (q (q (q (q (w 0xeac0318050810f 0x1463458029010e 0x1eb439e82170c71 0x5e439f850880c7) (w 0x18c029805f144a 0x21c2178b9d0ed2 0x135473b83d3001e 0xeac345802900a2)) (q (w 0x1c44cf405f8f16 0x10bc01c805f082e 0xf4c007808700a2 0x17e1d5868b0052) (w 0x18e1f18f99082d 0x39dc02f821716d5 0x1a2c014805109aa 0x13841fa8b268053))) (q (q (w 0xd7c3fc40298052 0x17e26e89ee80a3 0x3fba035c06b05b9 0x9451240878a66) (w 0x4152080ca1901df 0x49628f8cef2226 0x258a0bac0431081 0x45047f941798932)) (q (w 0x2e3c094418d8cfa 0x1c7f581ab8592 0x36246be89c51d12 0x1b4c506878122c2) (w 0x1a244ee879509a6 0x148c40b8919167e 0x3fac4e241bd944a 0x1b4c506873505d2)))) (q (q (q (w 0x7165bc88728387 0x6f42ae8a23092e 0x6242d781c31722 0x1b4c5068001143a) (w 0x6f650989dd144a 0x263c457837d1c31 0x3a4c536873505d2 0x289429184d30002)) (q (w 0x88638486fc842f 0x200c07a90f90d3e 0x28640de8a29031a 0x148c2698001042e) (w 0x1aba0deca250f2a 0x1ddc4018d6d1d02 0x1e54887878113ee 0x134c51285231a56))) (q (w 0x2ffc73b8a1a842f 0x85c51485af0386 0x245118a190096 0x450e81bd221e) (w 0x148c26986d3141a 0x6f64ee8a250f2a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,51509329287318229683920250671667920900),(4,123709488275657),(5,119860593524869),(7,163),(8,119860593524871),(9,76472860120872193237770402),(10,9335137992516717682876),(11,136904298537032),(15,1135044009724805217),(18,138555176583265),(20,132506520821961),(22,70125999554385140944257157),(23,8322211925),(24,628946084324630586615332479116),(26,136354811519177),(27,69823657410009289765101700),(28,125908377215129),(29,9445872500154973249752),(30,11275083809),(32,16979255381),(34,86441664369572614550798343),(37,7933059328927930916935),(40,633902378359595186575514108066),(43,13825794191),(45,9408979025202633089181),(46,9076798002144061571207),(47,136347965382711),(49,70125888864912949676376199),(51,65965028594442885849791366539604541461),(53,7969925795479465107591),(59,77380661308242536896782496),(67,68010268698600647618175121),(68,345768926677954448288465823401838571094069),(70,386578382959305066761281567924922548912145),(71,571993588077164210853556428932),(76,8301958159064376705157),(78,918838238302544004),(80,348491517920323377198193201837367511457879),(81,9335137992517187469517),(97,2150170652589545835751205056823317),(99,15384998935372755279892),(100,136352395108406),(101,4990076945549871644891738849583251),(103,11437229052819035906075),(104,15385021453372368724041),(105,100067571884085),(106,7748474768760792842387),(111,4665511346845184636705585530642487),(114,314474552489409757186928074780),(115,50779053824872081206550583),(117,77077323008161510090875033),(119,16912810081),(120,5192923331156999191128809966010528),(122,77078097834465200302645448),(124,837769598262722613),(126,117108257234996),(128,16913268904),(129,9335079439123485098071),(130,5756068780064155664437),(131,13245334262553636167702),(132,954848892909838389),(135,1144014372185055295),(141,6936816843473492732753889496047622),(142,3568263527607189246879915393821370851401130001),(146,633898146196763218255988195488),(147,1148557009912299708),(149,4990007617582350495526918747070519),(150,954873083440439365),(153,1135012670489198653),(154,123709890871453),(161,8302021240249378193558),(164,5172559208745083154613084496306308),(166,589390163516779758046256718972248668733462),(167,1032512118910716586802417246261),(170,7708078258839841491549495354630173),(171,767548819398283230912360726549),(174,19647332212729982784610326),(175,1139537164662710374),(178,62870636581021727692275848),(182,5192918373956085552022920585994445),(186,15089756444153048276996),(188,12986944728737325260817),(192,626463553899457148871869874316),(194,15347983836291166101533),(198,9408979020803177357480),(201,77380587539285585618550941),(206,20605326109423714648438051064108302364),(208,12684795956),(210,1000352269977598010409617891360),(211,23386869877185654677574823940381960344780334596148),(212,589390163151646873623953309622167633428498),(213,1121479330142142516),(214,574474001627545014367587459225),(215,1720444882952609847),(216,105565935550637),(220,1315106069726666756),(222,1139528917520285830),(224,631425893781221133864861925538),(226,21103786600415720133422095515993243679),(227,1153060607123234868),(228,11474428817081627369510),(229,1026915284114505781),(234,886453928013460644046087569431),(235,8523368657784918950023),(239,172882219992887137873398128228162129575989),(241,9408884439714383716527),(242,77380439947313099471822993),(243,77379554481080116186423441),(244,9408960997607634895005),(245,77380439947316950245572761),(249,9003024536647970824339),(251,9187235237563233640521),(257,314470925970277376929588224038),(260,77077913371531361771659426),(262,954810955395948567),(263,19647258425753688349073437),(264,17047691390),(265,102266259734690),(266,51177306242105847302383461005325910022),(267,9408979006509391880360),(272,42540468506039163069144051482558636242),(273,105016045478050),(275,68010268698602297154052241),(276,279808000370424893023302664236),(277,37783101291044113534853193),(278,20771337584984556794027304154340696095),(279,517285692445196139661858342065528107532360),(280,130302598029444),(283,16712114228),(285,8194863516362811662362238727618613),(287,2292169806059954760060801288298528),(288,2576175536713696768907899732140064),(289,3800421137435417001991),(290,990910679572709445),(291,314474552821352054828417933341),(292,62871743399174749788635270),(294,77077544396112542662516937),(295,864791195288797237),(296,1531277205459083284),(297,113262516625542),(300,7010555477762455486575),(302,126034354072506568654004260),(304,633902378359595188228338614447),(310,50778020663075020292399133),(313,1445725307562344510),(314,1116998272919339061),(316,841831266642862133021270769670),(317,1080969476235993256),(318,38388006895679902000398401),(321,1139547060267884750),(322,15385156547615750807578),(323,1396163717401862163),(324,4685909887870908629023),(325,68010194893611054185111712),(326,74357940935341591244529847),(327,9500886962328573425261830467060814858108319227957),(328,1144045712428351662),(330,59489890207579535826670932936966463504),(331,9445854497302007029976),(332,9335083938325132976273),(337,37782326446705681499455508),(339,626465669888815046177879900213),(340,9298023808194401632309),(342,314470925711982435748956061728),(347,262473513872351470606270898180),(348,756686659403571231),(349,51509552443348423116161847621115453461),(350,11437553318590417379366),(351,1032479775865302696978226315317),(353,309519165776233364882236907537),(354,1148557009375502524),(355,9076811514592278274198),(357,107598382910852910686052425),(358,4828255631822771942045372929289826425268174869),(359,77380144848943670346965168),(360,1499289),(361,32522202711121584364800029177627485836237991051268),(363,4990007617579657207836815506710601),(364,139102583947432),(365,309519165776233375327597371445),(368,38388006751547119590703126),(373,75264524615086170844102863),(375,314470019017617731374211850271),(376,1040457422434017446),(377,1135012671898640437),(378,9298113844446847803421),(381,42540468506038256817591281268511187106),(382,100065759912069),(383,71946432878541504662057883921839202325),(385,5192920848324896140774745310879897),(386,1022421581635739802),(394,549710364621833915466157047953),(398,515042602433362833698198765704),(399,16644251702),(400,555406622176908751860690031065282831171616),(402,7637744768020833730696),(403,76473782525628771802038429),(405,5091501374177670058379885642629320),(406,77380661434359820211380431),(407,1148554809748160636),(408,864795044049289269),(409,42540468488705282472830974429813243957),(411,314474553079800153585719427120),(414,65287897924442826694860933),(415,702645110458195989),(418,136343804436535),(419,40878142403238244656329596767354413109),(421,5192923328738667936553635033972896),(422,7084410015748688412725),(425,38387453493353840409575455),(426,14093884489946221633567),(427,16980549732),(429,1720444882952806462),(431,1148522920622260386),(433,139650863194294),(434,139650863194285),(435,9335174032859749687512),(437,108505778346419773397311553),(439,4612122919274396909628),(444,309511307094147432856978448413),(446,5756068781163868618805),(447,9445746393866841956512),(449,262473514794756239832910438404),(450,41210429085107108116559043130914144309),(452,14631420108),(455,950348591616016516),(456,124804368744580),(463,4649875533854591027643909413584288548213080108),(465,11953940561512800755716),(473,65894427121817113412665477),(474,4612172460519565484112),(475,1376320),(476,1026937276964864197),(477,1121515615501860936),(478,38387453448309597328900127),(479,1026937276696404100),(480,38385793119740276307656724),(482,9408979024647776108616),(485,1139534415615705294),(487,108203030288100962368938063),(488,60452489658759507140657239),(490,7859177758897701101629),(492,9076770979996205965335),(500,8191327264457945718919),(501,609136323133350497794323972231),(503,1121515611408220232),(504,1035941177416278150),(508,332153477494243710764112688966967449649205),(513,38387453493361539474243616),(514,136902620815432),(517,9002997515050206601364),(528,15053020595190753755202),(534,77078319244940828349309135),(536,8302003219252859027591),(538,314465182133603519358027694100),(539,1148541614467752086),(540,9298276022415903858738),(541,74955799163082808641167382),(544,14020390255875379257397),(548,8458299659200478544801664596746300),(549,139103053660317),(552,257522056684557133011377881093),(553,702645114753835061),(556,5030347098755179946310246555115573),(557,12101532538946816909380),(558,4685909879624235917343),(559,8117414155484079988869),(562,614083547383473059176660402310),(563,314474552821352054828417941533),(570,574472188349523076264823423111),(584,29319919527918515348176916),(602,72845344589573134576918664),(609,19647332230744382502076436),(613,139103053717710),(616,41210449345230767934855319467030880309),(622,69824827285535),(623,702645111263600673),(628,12544348973408069525572),(630,421971238626584757636342782444356638179334),(635,990910679573102740),(637,1148541614467260563),(638,16711360564),(639,633901773859764859622353707156),(641,26296534923593984359268383),(643,756683909819277361),(646,77078208528443739909718206),(647,631423777459965944126303174809),(650,999917878962077846),(653,1013428127551529110),(654,37782141889190203077427231),(674,9187491979034535583942),(675,123160269340799),(678,1022627332334852472087108984886),(680,123709689569481),(683,309517654655852330344134361124),(688,11363577188362450542621),(689,14020088513048997437500),(690,2535563671855190644012429787316228),(695,37781330187413862662529046),(698,633902377437140877203553362065),(699,262463237744553761983627837444),(712,5192928282312841019316481390469320),(735,8302034753246343667857),(743,13577884560991651110985),(744,5192928282312841019318130657910984),(746,1071984270166769830),(751,4612235510912603635741),(759,1000349247404609903721661693974),(761,34156213151735781605679149),(764,59489565191376701727280969474342764616),(774,34155733464316877956636703),(776,38388006967746293205286972),(778,15436906723),(780,420610109300887786014747155523103734906942),(781,95042731471617848091569129998354697651034540340322310),(782,1711437685778513980),(783,41376663751363790299525075092980031541),(784,77380403053824954267336861),(786,75264635327072508467724384),(789,2854841154172281938008480652315249655596810441),(790,633902378470275652120437309614),(791,23295459100834153121782243303500685505354092961845),(792,37781330218939061262123040),(796,1062977070777794724),(798,1823994134176776196),(801,77682855991268429306069103),(802,5192923329040788679467652812701856),(805,59243416400322270162124933),(807,108202919607636518232317959),(808,1076488417469587590),(809,9335025395928023670917),(810,77379554481079565491175584),(811,1835104),(812,77380661308242536896733344),(815,5131999341297973902823682334802054),(817,77380587629366377950445736),(826,9482747968402700296316),(827,130568674500338612504674366),(829,15638257893),(833,77380439978842148375814294),(834,337595835146166118671424074382391367925789),(846,41210733388109899868707539066578862216),(848,33853833920188962826453008),(851,4949474987839121394242693149343912),(853,633900564048420461912847351968),(855,77380587606847829990662357),(856,9445881520549575532763),(863,107599010100150317097787465),(865,277331515939669825596911108140),(866,13429788193594314162220),(867,37480722248663321169739820),(872,14362550358),(873,193),(876,1950092727203307558),(878,1080994217999302828),(880,257522057164249040121491521541),(884,136345951936545),(890,13503521126143398363185),(891,13503584176538181550126),(892,75264524615085071064031439),(894,76473745600618178522292430),(897,121510330744989),(898,348491185633614272746731769634189888553161),(900,77380661434343326463181007),(901,2576145827361938025331563516379153),(903,7969952819276588228761),(906,1144046262788145326),(909,1035883995898568791),(910,1121488676192231455),(911,8892402627247341117606),(912,314465182133603519358027825172),(913,1032479775865298193378598944821),(916,2576145827361974932342054689685536),(924,1892520),(925,1376358),(937,123709622395048),(939,314470925970277392872976605222),(941,40546017948455235732248110734154825873),(950,9113637413006729183379),(951,567043639574231178337482711071),(953,48663950005250511327371284),(956,6511188337249918184102728473288764),(961,4612194981816908029997),(966,614073270296196918405652258838),(967,13023838211936405069853),(969,1148536116775346377),(976,67132261031769992436841700808414363654),(978,8449599696438547390597),(989,11806425149670294814737),(1002,3449175),(1003,39881403965420174145668540129143423120),(1008,1153060608667254972),(1014,876598),(1016,74357129247075501365010585),(1022,1153061708313116862),(1023,9335097462319832735908),(1028,9335137992516583030937),(1031,3514711),(1033,139654687866944),(1039,71939609662750368669941926),(1042,38385793119740276307787796),(1048,1751936540138848260),(1050,1769950938648330244),(1052,1787965337157812228),(1054,1751958533056086060),(1055,1769972931565568044),(1056,1842008532686258180),(1057,76473634987712128990503090),(1058,15385147558008749203476),(1059,9187541525778134745284),(1060,15385147558008749203492),(1061,2292179711696147481844534496067615),(1062,31133234447846165530722324),(1066,1040455223679312073),(1067,3481873),(1069,1148554259388358860),(1070,13023838211936069525533),(1071,1139547611097391305),(1072,1753254225954763819422961832527388271059811970501207703556),(1073,3318043),(1074,3350811),(1075,3514653),(1076,3383583),(1077,5132024103121295533908185363021988),(1079,3547423),(1080,999917329071923353),(1081,115457101755155197461012511),(1083,3252517),(1084,76472860098354195905847430),(1085,3350821),(1087,3252519),(1089,1116971876787429407),(1091,1783483730447679532),(1092,11806425167262682431505),(1093,1819512527466643500),(1095,9408961001457536655543),(1098,1873533183275270176),(1099,1441240395807178812),(1102,75261240653219558658154549),(1103,19647332235247982129479712),(1108,3547447),(1109,14942340130748496445506),(1111,92368775725188),(1117,3547457),(1118,9445746397715736666272),(1120,262470492369558262365773406226),(1121,77380144799410671112659097),(1124,3318087),(1125,309519165997544756919495245870),(1128,3449161),(1129,3481929),(1130,7379269648765816537155),(1134,14610298737421724516418),(1135,1148557009912037485),(1137,1896082519909613618),(1142,19647332212727234408218646),(1143,115465033918148489311936534),(1145,9076811516241478590662),(1147,1945608371646890016),(1149,19647332235247982129446932),(1151,11437661439067005837365),(1153,13429788191944442880044),(1154,119688268305299409180672066),(1155,136903425425472),(1156,108203546837467422882717769),(1163,3514721),(1164,77380587593325485431103688),(1168,4422080338314117699579800034803847),(1169,26296534923593984560586772),(1172,3449189),(1176,3383655),(1178,3449191),(1179,3481959),(1180,15680241429891399680048),(1183,8892371098750474723463),(1189,38387195225417763256680495),(1192,111225344855152483302383633),(1194,8301994186211859808392),(1195,3481969),(1196,51177427936563469212387987540404125700),(1200,136354073264332),(1202,19647332235249081842401300),(1204,38387564173825979919360017),(1205,9445881522747256512685),(1208,37781330218940160975093792),(1209,1103503968993730758),(1215,9335174029560744943764),(1224,1148557009174143191),(1225,9187577559522687508649),(1229,954816453692547156),(1230,9076811514592278274183),(1235,67),(1254,954848891298914397),(1267,139652338819167),(1272,1135007170179334231),(1277,633902378470275642222282490038),(1280,1144014365272825887),(1283,11437373174605322559519),(1288,77380144799411771899838671),(1301,633901471333153050184327495884),(1302,65289410570969868984828037),(1305,11437274089915827929119),(1309,136904230830134),(1312,574473095154568256077478568134),(1320,1153060609405583580),(1325,1139531116745236676),(1326,38387453493361538668937248),(1327,9408924968811891458255),(1328,348491185633614272747359012979740235178194),(1330,6973625934425107210293),(1333,136349240836228),(1334,1139534415213011077),(1337,14563409992),(1347,69823657410009289765077124),(1353,5192893615759762727192692924874888),(1356,8486484173537817460935),(1362,37782916742518788984291357),(1375,70125630574459423940616337),(1382,11806208974138932191261),(1383,12618036868861838114889),(1385,1148538315999994006),(1386,1720444885033271358),(1387,14093884498192558907423),(1389,562997787881807901),(1391,3416421),(1392,279807698323500494243930701892),(1393,3383639),(1395,3383607),(1396,9445818464106941358256),(1397,3416445),(1400,7564052382712138514580),(1401,1000352270494138392211066626080),(1402,14093884496544566927422),(1403,77078356133924276428005582),(1405,16913473660),(1407,13023973324872827199510),(1411,68626588210679803741823939762308300822),(1413,11437373172956055117855),(1414,1148557009912430812),(1418,3383679),(1420,13245334264205454065726),(1421,2576175538828136249009048058765332),(1424,3121521),(1425,1253440),(1426,13208364209916567396422),(1427,14563311688),(1431,106389051208812818512216095),(1433,42041784868921391234353129650459525277),(1436,1387212599078608949),(1439,9335174030110970544343),(1440,9445854497302006997205),(1443,77078356174465470442569944),(1444,1391682112235208764),(1446,2292179711394690934325854790557728),(1448,8191322753158112985223),(1449,15200626083974682902576),(1451,14093884496544566927454),(1453,3416405),(1457,279805582297442758076450619465),(1459,1376308),(1460,9445854497302006898889),(1463,77078356066364783855329440),(1464,4169401060404111065105),(1465,9408979023553701355727),(1466,210469454010727376716709494813),(1470,64),(1471,1720444885033402462),(1472,3449173),(1474,7933005284632488460420),(1475,28412966809700322802835487),(1477,6493974569610130817105),(1478,9003024534998502449353),(1479,1253428),(1480,1121517267924459668),(1481,8191327264457543041159),(1482,14093884496543291547703),(1483,14093884498192558989367),(1485,9408924968811555397777),(1487,38387453479834795660148768),(1488,2629943),(1489,10470236188),(1491,4685864846376405737503),(1492,37389040616189916651943964324111057053),(1494,3137905),(1495,3023207),(1496,77682782190735153479548993),(1497,16980549716),(1498,262470492037476332793191841836),(1499,77380661380303427321823394),(1500,83569393803297),(1502,7748722306208515335563014614532116),(1503,15385147574503235821645),(1504,11363649242107861958661),(1505,14093884491596093440062),(1507,4685968444562810036279),(1508,8560262140434176327816),(1509,3416373),(1511,136900473200694),(1512,9445872508950931939516),(1513,9445872508949925167261),(1517,119307279974472),(1518,435582533445409076593525453312685498605600),(1520,7969952819276588228755),(1521,1581209),(1522,37783433354935644885319712),(1523,29319845709414273399390228),(1524,3514709),(1525,76473782561664169179316385),(1527,8449622213886123122823),(1529,314470926191642825358326612016),(1530,1720444883154198590),(1531,9335052421375286984858),(1532,2535509194030317172633277410041884),(1535,314470925933374897526839713823),(1537,8560320698775009263749),(1541,1153060608667254963),(1543,11806488217657465503775),(1546,11400650854581838192669),(1549,37783433282875301464260644),(1552,64987179116064012466552977),(1553,420631545698780244816992177286521316450357),(1554,8523395679382079217814),(1555,314474552304843223513463930918),(1556,183),(1557,136903425425462),(1558,11437553318590417354790),(1560,257520848090832965900962103304),(1561,38385793119740276106379296),(1563,38388006967746290789048373),(1565,3121473),(1566,38388006873149807692054560),(1568,9445881522749001547998),(1572,567651470413229691586530961299471235317780),(1573,38387896201690914952200230),(1576,16711352374),(1577,9003002017000365129814),(1578,99136086640987943144554504),(1579,1139514621251829917),(1580,9445854497301805670601),(1582,76473745542069733964357766),(1583,9445872513899338244253),(1585,1387141674270367780),(1589,279805582112943788293202976836),(1590,347129889890687063301173321832936890351764),(1592,1396149973036736550),(1594,8302016732800721682577),(1595,15237573608719084118071),(1596,3547445),(1597,15384967400829514850324),(1599,9445881522749001294014),(1602,4612194975767178092576),(1603,15385147558010427047996),(1604,279807698175895012607363776544),(1610,267426484283635819374929559620),(1611,92367500353631),(1612,9408852906269715611783),(1613,15237582613718174720022),(1614,9445872500154771898583),(1615,314470321470415540720478142508),(1616,77078356174462170833584300),(1617,12544222866021097775177),(1618,309514329371816492081378222108),(1622,9002984002601855197205),(1623,819724955532386358),(1624,123314603042287727034376258),(1625,38388006873149807557795872),(1626,279807698323392388059114111008),(1629,1387176309222187028),(1630,15790975927630359339028),(1631,39881383643390443131807643919503704200),(1633,279805582297442755326731616278),(1634,77078356138405333248000157),(1635,92365486825505),(1636,1607853794636169276),(1637,9335025395928627650713),(1638,4868332964281059952614886513688712),(1640,11363577191111229612061),(1643,8523409190731657134287),(1646,77380144799410672321093833),(1647,75264081852688307311919240),(1648,1130522268155822230),(1649,12986944727088862855199),(1650,124825428261900238379884582),(1651,77380587539282836839481501),(1652,1031442526463664276),(1654,124826276857169123924820030),(1655,77380144799408473029337248),(1656,77380144799408472357863581),(1658,14020088513050473963580),(1660,9076811516241478590614),(1661,1035945576267300947),(1663,1873567272162672702),(1664,16711491636),(1665,626473528386311963368935227592),(1667,77380661402831324217852123),(1669,9408852906269715611798),(1670,4685909893919564873760),(1671,72846082459336082153635976),(1672,1531277205727518788),(1673,71946493676246669305866396131615981574),(1677,1139534415213011092),(1678,14093884498192089227295),(1679,1080994217999442092),(1680,314466089898014508338383159316),(1681,8523368657784918974599),(1683,574473094970082794893888102536),(1684,9408812373322977894601),(1685,9335025395928628043977),(1686,13208440776058035019846),(1687,34897276695312468453238693811207806528288683573292),(1688,539803519761609985081052635269),(1689,136347965464671),(1691,1148550411634614491),(1692,1711436584052031547),(1694,1720444882952527919),(1695,307042983687519092713074475045),(1696,9408979020804720935127),(1697,9408979020803647135934),(1698,1711436584052072507),(1699,886458763716739102561779728391),(1701,1148557009912447198),(1702,9408979023553500029150),(1703,12544240884268099321933),(1705,9408924972110828986569),(1706,841830662511993713534555160596),(1707,72846340826363998915141768),(1708,77380587633854580723564701),(1709,111225344864158031679070225),(1712,972895727079120967),(1713,314470925933311831188131192863),(1714,1720444884026376251),(1715,5111771402567281864138860839272596),(1717,9408979022454189686972),(1718,8043748802220925706402),(1719,77380661402831324217827543),(1721,1139547059999326365),(1722,626471413061253001856599474333),(1724,72846304000439192561197192),(1725,1117025213370474697),(1726,604183655912936430039030988932),(1727,628947897159993720095716720790),(1728,1135037413527888044),(1730,1153060606586691772),(1732,4949472509843348838667799039115412),(1735,122408425186410819356295234),(1737,1121518367436087446),(1738,9408961006405808742613),(1739,1040449724912705683),(1740,8855446076609772716231),(1742,9297978721614351212598),(1743,38385793119740276307787798),(1744,3991987215448883082576913226881419789734461484),(1745,574473094970082794893887996036),(1746,373896278838049340145084588064),(1750,37782510954693660795731988),(1751,1080995317645164735),(1753,38388006895667805359087654),(1754,13208377720165357969481),(1755,4624924243810295344893577338691719),(1756,4685968444011913281567),(1757,1148557009375371469),(1758,136352931848208),(1759,9408961008055680303320),(1762,136345952182351),(1764,1013427027301343385),(1765,11437445232199360462895),(1766,76473782561672966346342588),(1767,11807033135619855802397),(1768,886464203882927368394676707396),(1769,12986944721041146249247),(1770,1148538315999994054),(1771,77078097884011393944461510),(1773,1076486768202145926),(1774,12987016787982040137801),(1777,14093884491595690663998),(1778,15089945617330784911409),(1779,38388006967746293205024828),(1780,9187451443338951557268),(1781,7416347806491076534404),(1783,76473782561672966145056988),(1786,1121514519011033236),(1787,15680241429891131244592),(1788,5172633494215527766799702256312454),(1789,77380144830940816776732848),(1794,1540298698834763798),(1795,968366289130283062),(1796,8191327264458147291289),(1801,7785431311701242953865),(1802,279805582297411222430007156758),(1803,4990042280206309504225034221305990),(1805,15089819494550180372486),(1806,115457101755155197662339103),(1807,309514329740872988338164072470),(1808,756691059329900678),(1811,9076770979996407218326),(1815,136903426236500),(1817,1031445275377049801),(1818,1148557009912316094),(1823,28412966877254317213392927),(1826,12544240884268099248148),(1829,9187564039926100779041),(1830,77380144799411771564171424),(1833,1387141674270367764),(1834,9003002018649834406021),(1835,9187469459386929922181),(1836,38386973832963681350492182),(1837,633901773675301922482066571421),(1838,77380144799411771899830473),(1839,8117540287063193264261),(1841,1148557008301678808),(1842,8302025743298712903840),(1844,69218973103236599478550661),(1846,14905469169393964777511),(1848,75566055071188231870718099),(1853,1121528813736173783),(1855,4169401061503622692881),(1856,9445854497301805596873),(1857,1950091627557437460),(1858,99136086636478846428848196),(1860,9076770979996205965462),(1861,1148557009375518910),(1862,9408961008055680172233),(1865,9335174021313602404500),(1867,9408879927867479834831),(1869,19647332235249081641074710),(1870,37781330218940160975044630),(1873,15680200877151237996552),(1875,9408884439714182652111),(1876,1080994217999245484),(1877,11806353092075787255839),(1879,232751467765222564116929134614),(1881,9187577559523157352663),(1884,9335174023513430991036),(1886,633902378359595187678180262094),(1887,633902378359608698477062373582),(1890,1139528917520589001),(1891,1139528917520195737),(1894,1130525566757953671),(1897,15385134050509878386741),(1898,4686022487209253806111),(1900,77380661308244735987212496),(1901,9003002018649833971859),(1903,8302007728900203028615),(1904,122406174453913957079072772),(1905,1139534415481462938),(1906,9408852908469007302810),(1909,65289669010057028514816133),(1912,11437553318590417354774),(1913,11437553318590417379350),(1914,111225344864159680946511889),(1916,62871706577752443885592712),(1917,4381532849361518494536726897410193),(1918,2211017883516157902312198535028742),(1921,11806353092076257116189),(1923,4990042282019735149658621567631494),(1926,77380587498748243787415740),(1928,72846340934460285912645768),(1929,7932955736241568268438),(1930,1148557009375502556),(1931,139102583947416),(1932,1080990367829262441),(1933,11806208975238309601309),(1934,9445872506202152755387),(1935,139653010940109),(1936,11806479192865823432736),(1939,633902378470253114877692625053),(1941,41875631369449486008200264007363903684),(1942,980563363679048018061489979436),(1943,123314344747336099095494722),(1944,9408924972109151125670),(1947,16711483446),(1948,15385147560759206117436),(1951,633902378470275654318923940002),(1952,9408852905718818726041),(1953,15385147558008279416877),(1955,633901773896536713186303778869),(1956,1121517267924459716),(1957,8194407950801318875095517702299680),(1959,1085487370991116421),(1961,16040190086),(1962,4686022490505305563183),(1967,1148557008301646014),(1968,71637415074307212777652360),(1970,96718234970215894009241617),(1971,75264081852684458819387525),(1972,131957302001805),(1973,1031444175731146949),(1974,12986944727638753157151),(1975,9445746396616225054880),(1976,126457260597391),(1977,77380144799410671918325920),(1978,76473745654667421163258044),(1979,9445872508950931800237),(1981,77380144799411771630887057),(1982,41875631329831173031025547995321147525),(1986,5172640920948294292569191284785314),(1987,12618036865013211799574),(1989,7424129475846127265390361259204661),(1992,2576145827361938038853907807453232),(1996,999917878961578119),(1997,92367500091455),(2001,5132063721736688662495436910100668),(2002,9798992004),(2003,136903760986196),(2004,14564368470),(2006,1116979029519540358),(2007,2292184663456931848695686485114912),(2009,2040001),(2010,1117024664284897353),(2011,9445872510600199495868),(2012,1139532215585317016),(2013,1148557009912398040),(2020,1013422626637553797),(2023,119687567288493311217205314),(2024,1245238),(2025,19647258425752038611853334),(2026,11363577191111095369757),(2027,21103786620225480697445307646606786604),(2028,106390084249006641368277023),(2031,4685981958111478079561),(2032,14093884498193834369086),(2037,4685909879623765975069),(2038,9076770979995400216723),(2039,68010268698602296885616785),(2041,1139532216055480488),(2042,15089914069593136472110),(2043,4686035998006323879967),(2044,2576175535806559587752570792615984),(2045,12986944723789791436832),(2047,1139529467276009619),(2050,314474553079768622890031177759),(2052,12544240880419607224340),(2053,14093884496543895789647),(2061,11806425149670295044141),(2070,14647106643980540108804),(2071,117108525670534),(2073,14647097636781151133702),(2074,954816452954169377),(2075,2515281263158786803703400460992540),(2076,70125999545369695016329352),(2077,37783470270965980770877486),(2078,14093884496544365289527),(2080,11363649248705133256724),(2081,227056332455986),(2082,762659319474357773715938648108),(2083,68010268698602297355346065),(2084,9445746396066402181280),(2085,1139547059999383758),(2087,139104865665236),(2090,119860593524904),(2092,14020088505352482988085),(2094,9039904516195933970589),(2095,14905446628856040955950),(2097,77380661366789332052598982),(2099,38386863053417298511839264),(2100,911158025053409133867278262305),(2101,557140121178733820764601516048),(2102,13134550211474074664996),(2106,9335151509363181977757),(2109,11806479192865823432752),(2111,77078356174462170967818414),(2113,92367500337239),(2118,74357498236005668240351430),(2120,16711606440),(2121,38387564029689350561570836),(2123,5111761501465224958596606862622853),(2124,85768417058849),(2125,123706333733021),(2126,136347965202495),(2129,1824030971037630470),(2130,11363757335096324431892),(2131,1117016417478754461),(2132,1117016417277452433),(2133,74958012939022434535219255),(2135,3568273057008844520987282489614878585668354080),(2137,3099179117818564100100),(2139,633902378470275642222282457261),(2140,981899631222128785),(2141,3099219652963989602310),(2142,864744459064320029),(2144,8215138491070938470153360337158150),(2146,900773258164101192),(2147,1035942826683719814),(2153,2576145827664095567139441553227780),(2155,38387564200849226951163935),(2157,9187491975735597891741),(2160,29318849481636657039179805),(2161,9408961008055076266200),(2165,9335047910078071242909),(2166,1148554259522642124),(2169,77078208559972786263220425),(2172,9408979025202364735701),(2174,628947897750361596845895565510),(2175,1076479072627450006),(2177,12987070831177568526416),(2178,9408960997608574828742),(2180,16711598134),(2182,74357239914028594649227399),(2183,9335174032860353568969),(2184,995412629462950021),(2185,77380144799408472895103136),(2186,9076798001594171441305),(2188,62870636594532526574338181),(2189,9371630605313799364661),(2190,38388006873149807557607455),(2191,2576106208444534829790038247866390),(2192,9445881502405955821775),(2194,500916249433740747871159991840370332123180),(2195,9187478468785342161058),(2199,13134644792563942072388),(2201,68010194893611054184792209),(2202,1121518367436087494),(2204,2039991),(2205,5132024103121147955450897218740386),(2206,549711271869839665271319838870),(2208,1148557009375387855),(2210,12986944720490987782175),(2211,631425893670518139329705582754),(2212,136903762043048),(2214,1499304),(2217,1013431426489106600),(2218,2039862),(2219,1139547610023682263),(2223,5192853998051469881770670457815185),(2227,5608382208891056259125),(2228,8892375605649576943782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2512983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38cc1d5806b1fe5 0x2ffc6dc8a1b0a0e 0x2864514804b0dca 0x443c00482171446) (w 0x1b4c5068001143a 0x6f402e859d13ba 0x134c51287950a46 0x1ae24b8a5c8097)) (q (w 0x12c1a48a130312 0x450e8a230dca 0x148c0de805d0b3a 0x1b4c50684d30f2a) (w 0x1a9a0e1c9dd144a 0x70c50c9157221a 0x1e5429184d30f02 0x267a0e1c1bd144a))) (q (q (w 0xf0c28c82178242 0x288c0e18a1b17fe 0x1b4c5068001143a 0x6f402e859d13ba) (w 0x134c51287950a46 0x174c10b8e888387 0x1e540de805d0bb2 0x205c48c87e709a6)) (q (w 0x70c0258a250a46 0x4dc0b382a6842f 0x286400a86450342 0x1a2448c8d7d042e) (w 0x1e040e18817167e 0x34512852309a6 0x3602581bd000a 0x43e42e686fd0d3d)))) (q (q (q (w 0x34514818d01ea 0x40de805d0096 0x28943ca852309a6 0xcd415c81a6801b) (w 0x282c4ee81b1049e 0xb042c481310602 0x449c35586511bf2 0x441440684370a1a)) (q (w 0x28a43128c990b8e 0x134c369878113ee 0x2451387950a46 0x2894006801f1432) (w 0x12e88e89dc802b 0x267c43880df1415 0x28640048a270002 0x37e512800d003e))) (q (q (w 0x208445d88970249 0x2b5434f83d51312 0xd242e086a71b12 0x37c2ce85c513ba) (w 0x134c3698a0d0f02 0x28640048a270a46 0x400a800d003e 0xf546f340df944a)) (q (w 0x1a9c6c483491436 0x28742e285c113ba 0x134c3698a0d0002 0x540048a270a46) (w 0x286406f8eb31446 0x28943c0800d003e 0x16245d8899e802b 0x37c5a08015224e))))) (q (q (q (q (w 0x1e54006801f1432 0x28943698a0d13ee 0x564068a28801b 0x57206fc5510c01) (w 0x2f3c092c341022e 0x267c5c78199138a 0x285c3698a0d02fe 0x6364ee8a25001a)) (q (w 0xf5409984b30eb5 0x1e041de83770a0e 0x262445d83490a6a 0x289c0068a171a3a) (w 0x69e51286d3141a 0x267c50d890920d5 0x24d40d3876f030e 0x28a45118d1d1306))) (q (q (w 0x20344108643144e 0x63430186051032 0x28340008a1d09c2 0x17640068a170da6) (w 0x6364ee8a250a6a 0x2e3c16a851d1415 0x3450b86d3141a 0x27140c1899f144a)) (q (w 0x6342c38589144e 0x6363698a0d13ba 0x282c0d3c12513b9 0x285c4cf82d5171e) (w 0x1b4c506818f001a 0x6f6512818d1432 0x443c3b58ccb049d 0x71c33181030a72)))) (q (q (q (w 0x27720e1c595102e 0x13fc4018a291ac6 0x287429e80f7171e 0x282c2ca8a0d0002) (w 0x6f44e281c31446 0x285c0c68a19004a 0x63651286d3001a 0x267a0dec7910381)) (q (w 0x6365129091031a 0x2da01cc039133d 0xd9c23e8507081e 0x89482a86e5173e) (w 0x43c3b38ea91ed2 0x1f847868d851452 0x93c0d0812717d6 0x1544305817f026e))) (q (q (w 0x20642c3897f0d5e 0x28340008a1d0f02 0x1c640c6859d0da6 0x68601c8a250a72) (w 0x6840c6800d0a8d 0x27140c781a68383 0x285c3698a0d0b2a 0xd3483f41a7801a)) (q (w 0x25ac27f80f70662 0x2d9c12781a7024e 0x28640e08a291006 0x1b4c0008a0b0342) (w 0x453451285390e32 0x3ae459c8b8e8343 0x19dc50c8c7912fe 0x2834514810f1fbe)))))) (q (q (q (q (q (w 0x1c6478c81030da6 0x285c0d08a130792 0x28940008a1d001a 0xcca0d3d14d1416) (w 0x44bf8eb901ee 0x28620e0c8030f22 0x69c5c781c101ce 0x1c6451286d3141a)) (q (w 0x285c0d081031426 0x267c8a68a0b001a 0x11bc23d874281cf 0x1a2436486631fe6) (w 0x39c5118817031a 0x6bc44341a1944a 0x8c0da8b15205a 0x43840ae88fb1162))) (q (q (w 0x9fc188818f1e06 0x202409b8e92834f 0x9fc4a581a71432 0x70c4cf89c5171e) (w 0x1e5c514810f1416 0x14e48878e8d0ed6 0x288c0d08a1b0206 0x1e045078a1f01ce)) (q (w 0x3450b86d3141a 0x16745128001143a 0x55408d40e7831a 0x1f545858e53053a) (w 0x74c4548c7915d6 0x312c4c489811306 0x28a408787b115aa 0x3450b84e1143e)))) (q (q (q (w 0x450e818d0b3a 0x28943698a0d0626 0x282c13f80e7144e 0x199c317869e8207) (w 0x40c05090e31446 0x416a8b8f1416 0x285c3698a0d0f02 0x286429a8a27001a)) (q (w 0x267c51280e7004a 0x22a41438d128143 0x2e5c625898903a6 0x282c087831304fe) (w 0x267c16a8103971e 0x28745078a290f62 0x28943698a0d0002 0x6342ce800d142e))) (q (q (w 0x28430b80e7144e 0x3dac38e84f68237 0x17242e189dd22a6 0x289c0c680a10236) (w 0x39c0128a190a6a 0xf5412240a1944a 0x17c429a8611225e 0x2dfc4c08adf1446)) (q (w 0x28a441086d30c86 0x9450c80a1101a 0x39c513818d0b3a 0x46e5128001143a) (w 0x46c50d803907a1 0x20344108a291446 0x39c0128a190142 0x3450b818d0b3a))))) (q (q (q (q (w 0x365128001143a 0xe65c78c37179d 0xc4c5b340a1933e 0x28340508a2481cf) (w 0x21cc4ee40a18da6 0x1cb410f83748237 0x303c4ee413784c6 0x25247fa8b8e82ab)) (q (w 0xdc439385e91206 0x1f8440c8a1902aa 0x289c30b8a1f0d66 0x41520aac307026e) (w 0x42bc1ed83a70a92 0x2045c78abf0836 0x125c2448a130d1e 0x14c45078a1f0926))) (q (q (w 0x67c30540818906 0xdc40408a191032 0x1cac39684830a0e 0x285c2988a2702aa) (w 0x2060068a15005e 0x2e3c0f38cd11389 0x14c40068a151032 0x2e3c1668e5282ab)) (q (w 0xdd428381551432 0x185c50f899f0102 0x28540178a17144e 0x22ec09b8c79001a) (w 0x282c087875703a2 0x261c4ab8917229a 0x1f9c08d8989130a 0x1b4c5068a250dca)))) (q (q (q (w 0x42e455f40818142 0x42c4e28efb0c3e 0x22247798cd1131a 0x262445d88a918f2) (w 0x2e3c505810f1786 0xd9c50c899f05aa 0x2043338f190a5a 0x1b4c5068a250f2a)) (q (w 0x2840178a27142e 0x28544fb87190dca 0x2063f3863f001a 0x285a050c8170cc5) (w 0x286473d82d50206 0x28451380250f62 0x288c3f38617141e 0x2064cf8a250102))) (q (q (w 0x7e73d801f1431 0x4152040c081076d 0x2c342e685cb0daa 0x1dfc01281bd05b2) (w 0x28a400689f7144a 0x415208dc0810207 0x18048908ebd02da 0x1e6c73d85291ade)) (q (w 0x18fc51281378b8e 0x6364068a2482ab 0x28640408a2902aa 0x7dc51241558236) (w 0x267c0cfc00d142a 0x203462c81a19426 0x285c51281a78f22 0x28a408d8a1902aa))))))) (q (q (q (q (q (q (w 0x125c88140818102 0x13640a58bf68237 0x206040873a82ab 0x38220e0c4870e55) (w 0x331c2f641c38a56 0x85e2de89dc838f 0x3fea10fcc971431 0x14ac823403d807a)) (q (w 0x15144ce83f0844b 0x1802122c7950a52 0x10cc40c915718ea 0x16d44658bb5144e) (w 0x1cac4c6821b13ba 0x283c50f8ef50e62 0x283450c85290b3a 0xc1c44b421b8da6))) (q (q (w 0x1ebc40c87df0c0a 0x1b947f087eb144e 0x256c45d86d3141a 0x14a47cd8953162a) (w 0x267a127c6d3141a 0x26342418225844a 0x85c1278ef50436 0x2894369877f141a)) (q (w 0x2042ce8c971432 0x1ce450e86e50cda 0x20640998376842f 0x180c300817f0336) (w 0x415210dc6d3141a 0x86c25984a7048a 0x14a45068ef5131a 0x22ec4ab8a250da6)))) (q (q (q (w 0xfd46b28989130a 0x86e50e86e50cda 0x87c10d834f13b9 0x8944c6421b8b3a) (w 0x28642ce84830936 0x1cc210fc081192e 0x1dfc506824f04be 0x286410f8a250da6)) (q (w 0x1b9410d8217192e 0x2874040859d0cda 0x28400f42178e72 0xe5424683f6803f) (w 0x18040b68a988143 0x28920b6c7710a26 0x85e10b8a23003e 0x86e3ca86750a2d))) (q (q (w 0x145c1c8811f133d 0x87e3ca877500ba 0x1b4c5068c371e6d 0x87c00381ab044b) (w 0x1dd428b805d0436 0x1ce450e80810b3a 0xeec740801f1446 0x1e5410b8a130a02)) (q (w 0x8945b34007944a 0x2874040859d0436 0x3a0400f8a230e72 0x85c50985010776) (w 0x28620d5ca250f2a 0xe9c4ee84750b5e 0x18e2ce80631f32 0x3d9c795802b10d5))))) (q (q (q (q (w 0x87e1d7868f0efe 0x18ec6b6802b1ec1 0xe3c1d78847043e 0x6ac26d84d900c6) (w 0x7c1dd868f000e 0x85c5098a250efe 0x1404040859d13ee 0x4da00fc103000f)) (q (w 0x1c5148739101a 0x1e512801f1432 0x9450c81a7142d 0x3400382d9144a) (w 0x7c8418a28803f 0x1e0408007142e 0xb54505826d09f9 0xd244e2800d142a))) (q (q (w 0x7e4ee86d3141a 0x285c5c78adb005d 0xae0068a151cf6 0x67c82a8077142d) (w 0x1e4440681eb1a0e 0x150c015801f1452 0x7e00089c51426 0x18e000842b0489)) (q (w 0x267a00fc01f133d 0x7dc4cf402b8056 0x3450a8081942e 0x289c0998c3c8207) (w 0x28a41e583490306 0x40c2e385c513ba 0x2714003855d0a9e 0xcaa081c6d3141a)))) (q (q (q (w 0x12c51441338002 0x166c21181331d7e 0x157400687c9062e 0x43698a0d138a) (w 0xc441e0404b80c6 0x2e3c50580e10267 0x28544cf813785aa 0x27143698a0d001a)) (q (w 0x3e6449041a782fe 0x4a40d181b104f6 0x136c09882c106c2 0x264438490ff04aa) (w 0xf2c0d38a290a1a 0x1eb40258a270b16 0x5fc369879500c6 0x2042fd85fd0bfe))) (q (q (w 0xac509800d142a 0x1c3bf8103003e 0x7e51289c51426 0x39ec50e80391445) (w 0x163c5138a250002 0x1da015c01f000e 0x16342be9055031a 0x28a40cc852b000e)) (q (w 0x7c0cf8a170056 0x31c200fc99f1426 0xeda015c351039e 0x1f24077401f803e) (w 0x350a025c01f1432 0x125c7818a230672 0x179c2f688b30b3a 0x384188878f018e)))))) (q (q (q (q (q (w 0x28340068a15031e 0x15740e340818da6 0x40e24b86d3141a 0x9543958c5711bd) (w 0x38d46a58f190dc6 0x24544ab8a250002 0x450451184970206 0x160c2cb90550b9a)) (q (w 0x27dc5b38081138a 0x7c50c80070aba 0xbc50b8a271426 0x2060068a150096) (w 0x28745068e1d13b9 0x2c5451280010da6 0x325c2f14103921e 0x28642ae84970206))) (q (q (w 0x2045148a13003e 0x40cc13c4103800e 0x3dd45328a0c8253 0x40c5118a250da6) (w 0x289c006801f1432 0x7e0408a290096 0x2e3a025c3431e05 0xba00fc99f003e)) (q (w 0x3d9c13a408181ca 0x1e541c240e580f6 0x3944578fed023e 0x1db2072c01f0a5e) (w 0x40e26d8fed023e 0x14bc03d8f671449 0x337c13a4131803e 0x63603783e908de)))) (q (q (q (w 0x584081419f8a5e 0x1c0cf80e5115e 0x3882072c01f0a5e 0x7c29780e5031a) (w 0x165c2258d6d0262 0x28940128b8f0b06 0x45345058081142e 0x3450a89f702a2)) (q (w 0x267c1b4801f000e 0x3409b8a148103 0x2044e2818f144a 0xeec7404081933e) (w 0x9440187910082 0x28540408a29144a 0xedc00f83f5001a 0x2bac073861c8103))) (q (q (w 0x1c2ae8b571302 0x450e86d3141a 0x1d4c34786250f62 0x2864512877f003e) (w 0x3450a802f0102 0x2bac5df822e81cb 0x39e01784c716b6 0x260457a9091021d)) (q (w 0x1c2ae861701ce 0x438c3698a0d07ea 0x450e802f0f62 0x189407285b70b62) (w 0x1dfc00f87530d1e 0x28640068a15144a 0x74c68940e58102 0x394c613897b01b6))))) (q (q (q (q (w 0xc4c13f8c230c3a 0x1e5c505810f16ce 0x394511882118b2 0x287450690e30c4a) (w 0x4369877f0d1e 0x283c0178753144a 0x157430b800d142a 0x20450c801f000e)) (q (w 0x1a3c3ca836681cb 0x15f482a40e78a4e 0x20450c80070b1a 0x3a045d88a0c8207) (w 0x149c369879501ce 0x286400f80e5142e 0x3baa073c99f0102 0x146c08f88af075e))) (q (q (w 0x39c5124131893e 0x40c6b6813081cf 0x2fbc073858d0afa 0x39450b8527133e) (w 0x1c00f80811432 0x1ea4512400793ee 0x127c1bf8a41003f 0x16342be90551ada)) (q (w 0x14bc003800d13ee 0x151451240818332 0x3962e0860307fe 0x39e42a85450d39) (w 0x86c3d38c370c49 0x101c5128b8f1646 0x12dc51180e501ce 0x215426c8603143a)))) (q (q (q (w 0x1ec04c90550b82 0x47c09188af1416 0x39942ec852f000e 0x38840cc80810caa) (w 0x289c61b8a0a80f7 0x206416a8b231446 0x289450e8b8f1042 0x365c27d8a290caa)) (q (w 0x14bc03d8a2d115e 0x368a03dc0810332 0x141f1806f003e 0x664040865500f6) (w 0x162978007001a 0x347f68deb1b45 0x212200fc52f000e 0xc4c82c8f390c46))) (q (q (w 0x315a037caeb0ad2 0x12b43678bd304c2 0x30844a8898c80f7 0x35c17f810b12b6) (w 0xd040c488fb1d36 0xc1c50589dd04fe 0x49c5c782d50d66 0x14040068a15161a)) (q (w 0x288c33486d3141a 0x450e802510be 0xa7a040c0071436 0x80c30c81d30c36) (w 0x8cc505810f04fe 0xc1c62b845d05aa 0x9450789f7143e 0x28a437285f30cd2)))))))) (q (q (q (q (q (q (q (w 0x1b4c5068001143a 0x1c50d800d142a 0x33843d487de8133 0x3cc1f18121003e) (w 0x3da404c81711c42 0x14bc1fa8501000e 0x217c511877d0f2a 0x28645128081004a)) (q (w 0xd1c703401f800a 0x24d469683c30a32 0x86c2ce8b571306 0x1f8c3f087710f5e) (w 0x28343ca80071436 0x1b943be87c90da6 0x299404cc001143a 0x1b4c506852f003e))) (q (q (w 0x28a4012885f1446 0x1450c8a250102 0x212c505401f971e 0x49c16a86b3060e) (w 0x127486b8a29161a 0x217c51186690a0e 0x286c0008025143a 0x2834512898d000e)) (q (w 0x7c0cb819513ba 0x9200fc0051432 0x42da040ca2510be 0xb544018ca10b9a) (w 0x287422590d71452 0x289400080250f2a 0x28340408a230a0e 0x65c0ca816b13ba)))) (q (q (q (w 0x7c0028a19000e 0x6c462b8ca081cb 0x418c16a8c7f0e1a 0x14bc00389f71006) (w 0x9422583db0f2a 0x39e00f80051432 0x42e46988db7115d 0x28a486b825b0a0e)) (q (w 0x165c1ed8fed01ce 0x1e5450e844b0b06 0x1c0068001004a 0x7c0028a190a5e) (w 0x28941b48a2301ca 0x286404083b713ba 0x418a002c99f000a 0x1cea00fcd6d0e02))) (q (q (w 0x288c0038a1b0cd2 0x39624b819c8103 0x214422d817900c9 0x36c819883511ba) (w 0x31542b383f70086 0x52021c4971a22 0x267c4c681e50072 0x14a41b38a270586)) (q (w 0x286c006812d1426 0x434f8a1d0f2a 0x283400280070e32 0x34ba00aca250da6) (w 0xf0448889810bba 0xc1c22e861b18f6 0x283c50f855d0132 0x1b942f980250a02))))) (q (q (q (q (w 0x1b4c5068001143a 0x1c50d800d142a 0x13145e34039933e 0x16ac2d0821b176a) (w 0x74c01c828f0b3a 0x282c087820303a2 0x283c50f899f05aa 0x28342f9822b0a02)) (q (w 0x2b8435b86b30da6 0x3450a8a290dca 0x19bc0008a1d0c1e 0x1eb40038a1b092e) (w 0x14c4012877d0f2a 0x45247dd4039933e 0x5450c80250072 0x2894000869f16ce))) (q (q (w 0x140968a130e32 0x560038a1b001a 0xe66b58bd321d5 0x172c82a86cf00b5) (w 0xe41918cc513f6 0x202c01291410efa 0x1e6c00a8a2313ee 0x6a2012ca250da6)) (q (w 0xb54505827f1b96 0x287c6aa80db133e 0x22a43698a0d0a02 0x18a44968be9125e) (w 0x286c0008a1d0c1e 0x2d9c0068a15000e 0x286c335800d025a 0x28740028a13000e)))) (q (q (q (w 0x945148a250002 0x260417f8c7a8073 0x3fd441e81af1312 0x25244a38d8f1296) (w 0x16e13f86c5128a 0x159c2468c97051d 0xb54505810f00b6 0x14045078a1f133e)) (q (w 0x28343e4800d142a 0x1c50d866b0da6 0x1965148001143a 0x328c1e186470255) (w 0x386c3d040998142 0x351c04c84211156 0x282c13f8dcb057a 0x283c50f853105aa))) (q (q (w 0x28343ca800d142a 0x2874335860f0da6 0x267c0038a1b0002 0x24c45f48dd11a22) (w 0x249449688a918f2 0x6d403282cb125e 0x2854096803916ce 0x183c00a80ef001a)) (q (w 0x284c0038a1b0cd6 0x28940008a1d000a 0x16a01cc0251452 0xb54505810f007a) (w 0x41b410e8b67133e 0x234c56f89150596 0x28343358039119e 0x289400086d3143a)))))) (q (q (q (q (q (w 0x9451480ef0f92 0x140450a8a0f143e 0x34002812d1426 0x9600a80071436) (w 0x20846778cf120a9 0x1403180151446 0x426c0128a190a52 0x1651280251432)) (q (w 0x208434a842d0c55 0x170c30040158002 0x12dc213857d0c56 0x3400a9054804b) (w 0x230c4cf4015800e 0x1a5401280150b1a 0x416c80070ea6 0x140068a251042))) (q (q (w 0x140d08a16802b 0x98c185839e804b 0x18441e7898104be 0xdac3728b7f066e) (w 0x28a4841802f0d6a 0x2044cf819903d2 0x283401280151446 0x289400086d3143a)) (q (w 0x1c50d8a0f143e 0x3450a8005142e 0x3400282d90202 0x27745e58184800b) (w 0x285427e83110ac2 0x283400289c5001a 0x164cf8bcf0da6 0x1d643a88c151fa9)))) (q (q (q (w 0x1e65e8be909de 0x171c4038e6301bd 0x14512400d8a4e 0x562c58bd0800b) (w 0x2a6c012c05f1591 0xf62028a128073 0x16e77180d31085 0x1202fc5c112c1)) (q (w 0x26b2032c77d1326 0x36146814081867e 0x1e1c2c38f0d0fbe 0x286372870a8133) (w 0x27411887bf0fc5 0x2ec05984b32152 0x34e0c18124813b 0x1ef431683310fbd))) (q (q (w 0x29ec5ed8b9281bf 0x1f7a073c1210a02 0x29aa077c7dd1a3e 0x2cc002807500d2) (w 0x109c260410184b6 0x6ec00241038856 0x4ae3468004821f 0x1f3a096cba90a29)) (q (w 0x1ecc2b14131995a 0x171c1048004826f 0x5ae33582ca82c3 0xff41fb801d02e9) (w 0x5d62b58996803b 0x33420bccd9d146d 0xbd44ec418598f2 0x1fc002418d939a))))) (q (q (q (q (w 0x65e680800480ff 0x1a0cec6d1135d 0x1a04002400781c2 0x68634c8004833f) (w 0x120d3c3110869 0x1a44002406d80da 0x6ee0f080048357 0x2aa0e3c77507d5)) (q (w 0x1841f5866504ae 0x47c0908a6a8157 0x7760ee800483c3 0x35020f2c4e9005d) (w 0x266c54041e990b6 0x7de01a8aaa83d7 0x12104ce2f1515 0x5c002421785ca))) (q (q (w 0x86e53087da802f 0x2f2c57581311ca5 0x87e34d80048263 0x3e92112c1a1082d) (w 0x197c6b6422f9b2e 0x8c61f184d31d8a 0x2b02075c52b01d5 0x42ca035cac900d6)) (q (w 0x19b455a42458046 0x9b65dc89b0849f 0x26c213ac4df1361 0x207400a427b8322) (w 0x172c2e68388802b 0x2ed46588dd2850f 0xa3e0c4830f1fea 0x3cbc5da887b2089)))) (q (q (q (w 0x602149c55f0ace 0x204476c4181884e 0x7f60fe8004853b 0x12153c3f5002d) (w 0xae659f82ab8d2e 0x2bea02ac05504a5 0x203435842538efa 0x9ee13d898a8583)) (q (w 0xf3a13ec27d005d 0x1aa422042c38cd2 0xb2e0ca833c8593 0xcb207fc0ff0765) (w 0x1e6c07a42d98f32 0x89e2c6822681eb 0x932043c589010d 0x1cc325424d8b9a))) (q (q (w 0xb76293865880e7 0x3afa0dec77d0379 0x36b401742df8002 0xb9e29b887885cb) (w 0xda174c79b0a1d 0x1e740284037801e 0xbb635186c280a3 0x44ea065c0cd0195)) (q (w 0x1e6c7c240cd801e 0x30e1c380c285eb 0x15d2180c52f1df5 0x1d742c8430b8336) (w 0xca63cd85d0862f 0xba195c0e30dc1 0xc4c58d432d86f2 0x906120802e8667))))))) (q (q (q (q (q (q (w 0xbea11ec23d047d 0x1e1c10d423f900a 0x22600480888437 0x5b2116c22d005d) (w 0x19a42fc416d8ece 0x1e18d800685f7 0x12137c26f0009 0x1a4c002427184e2)) (q (w 0xcd634380048637 0x1213bc2770009 0x9ac00241f983f2 0x9a6134800484d7) (w 0x120fdc1fb0009 0x20c00241ed83da 0x21604280048107 0x1203cc0790009))) (q (q (w 0x1a4002407580ea 0x1c6038800480d3 0x120f8c1f10009 0x76c00241d983b2) (w 0x6fe0df800483b7 0x1203ec07d0009 0x7d400241ef83de 0x14bc0428416800b)) (q (w 0x6840418d5683eb 0x8960428224866f 0x32ca19dc7991bad 0x66c687433d8626) (w 0x2ac21a7c09104ee 0x3cba1a8cabd0002 0xdae2f685eb0b56 0x44da82e314a5)))) (q (q (q (w 0x9c4135821286db 0x1cc0c083b886f3 0x6540f0811f0122 0x29ec5ed913c86ff) (w 0x10ac2118501140a 0xe1e2b490588703 0x2b2414c885b0629 0x387456389950216)) (q (w 0x2c547908889056a 0x256c4a988bb1152 0xd0413f8189140a 0x6cc81982a08717) (w 0x7340e981fd110e 0x28cc12d82630612 0x31e475583771b96 0x9fc0c488bb1152))) (q (q (w 0xebc039438d8682 0x216c18a81e1037e 0x38745638ac90532 0xe344bd8989070e) (w 0x2af450280850636 0x2b9c519407394d2 0x222439788b10c82 0x265424e826512a2)) (q (w 0x1ce1a0838b00e6 0xe8a14cc489165d 0x425a18ac6bb0d6a 0x10621c5c1bf075e) (w 0x17a1c7c0850342 0x2014793405f8b8a 0x182472690c68723 0x25cc08582e102fe))))) (q (q (q (q (w 0x2e5c2ce805d0d06 0x3acc3b1823704a6 0x20843ca80010556 0x14a437c405d8a52) (w 0x70637381c0846f 0x13605e804d0171 0x9654d80251489 0x35d205cc30f2035)) (q (w 0x1e1436a87ff021e 0xe7e846860284a7 0x5221d1d1111cbd 0x1e4c1d18dd50b02) (w 0x3560a380d48293 0x36fa1d3c34112c9 0x1c47d243ad8556 0x2f2426d807180fa))) (q (q (w 0x9b42b743b18a32 0x88626982208767 0x33d406b8cbb01f9 0x175207ecaeb0892) (w 0x389a1dbc3e50376 0x6fc60143b99c2e 0x33b21ddc67b0c26 0xef658a8bc31ac2)) (q (w 0x348c1f681c71afd 0x2c6469641c78f3e 0x389c6c983c30b3a 0x6cc0fe43cb8f2a) (w 0x9dc25a43cd839a 0x5940b48b90879f 0xee20b2c0bb016e 0x14c713416989a6)))) (q (q (q (w 0x6d4313404f809e 0xc643608cc90d82 0xb3e23682ce80a7 0x160c4fd905d1e7d) (w 0x34fa18cc79b0b96 0x183c0b5906d1ba2 0x68437d83b682d7 0x1c04890874a876f)) (q (w 0x6c417b80ee8773 0x39a47d240ef86c2 0xbde26d8b511c26 0xd862c5857b0711) (w 0x3c721e8c5c51421 0x180400589fb088e 0x2f8c01b81c3193a 0x3cfc3b18f5f0a56))) (q (q (w 0x3c3cd82d906c2 0xbdc077400b8b8e 0x9543de80eb1e82 0xd8423f87092242) (w 0x149c2e389731322 0x3d7c007800d0026 0x4e7bb8bb6801b 0x9e2075c3790e91)) (q (w 0x9c43a6427983a6 0xc0a138c12b0d9a 0x326478342d9894a 0x166a17bc79b0b8e) (w 0x2e1478883a90fe2 0x171c0d0838f010a 0x13ec25b85270f36 0x11dc17b43038332)))))) (q (q (q (q (q (w 0x134c28f88f30ffa 0x444c1c443d38b8e 0xf5628f8cef2092 0x1e1436b810f0c6d) (w 0x1b403c8fa487af 0xf762e78a7680f3 0x10a1efcde50841 0x139c00e404389ce)) (q (w 0x8c15b401d81b6 0x3b346ed8512856f 0x1e6c3fd87fd0ee2 0x5ae688816a87cb) (w 0x26442c784710c0d 0xfae2e3880715ee 0x2ec04b80a70711 0x129c1c4404d809a))) (q (q (w 0xe22026c04d0966 0x1b3c1c443f18146 0xe221fbc31907e7 0xba416c8199117a) (w 0xff62e388110a56 0x450418c807b0711 0x1ee3cd87bd100a 0x4a1ffc4891ba5)) (q (w 0x33141c485cb0b06 0x4e40291410722 0xd82006c8070019 0xc0c3044361a282) (w 0x39741b08527096e 0xe2a181c5c71022 0x1aec3e943618636 0x4de482813711ba)))) (q (q (q (w 0x16342be801f0711 0x204472e8527001e 0x15c0fe401f8b8e 0x19841f68f528717) (w 0x2a02bc0570cba 0xebc117400b900e 0x6ec1f0833503ea 0x2f241c441f585e2)) (q (w 0x2142978dd5049a 0x3d3a126c3e1066a 0x14bc0d6822f1baa 0x1bec38f83b7033e) (w 0x8be6a9877507c2 0x26ca178c4b10711 0xb5e4d589bb05ae 0x1cb4395825b1715))) (q (q (w 0xebe11491248723 0x256202bc057197d 0x2b4c09643b7a066 0x4514455412d8b8e) (w 0xbb2200cce31ff6 0xec1f842ed887a 0x171c3cd881116e6 0x3ce46a282ec8077)) (q (w 0xc4c5758569070e 0xc361868d3885db 0x44521f8c3131835 0x1e6c76282870462) (w 0x3e92118c525001e 0xe22034c06900ea 0x45048a384058afe 0x2ca203c79b1b76))))) (q (q (q (q (w 0x115c1c440b384de 0x2e145f08d6c8813 0x1e4c29083a30292 0xbf41fc4149801e) (w 0x4ac6c081b117c6 0x1f141bc83b9059e 0x1c0452f87f70b12 0x134c17b831707a6)) (q (w 0x147c21b8009080e 0x3c408879b11e6 0x5860078160859f 0xfe40498075016d) (w 0x21c41bc82710346 0xb3c1ae835f06b2 0xf4c18b83d5086e 0x32648638f711022))) (q (q (w 0x297c2c4879b11e6 0x24269816105ee 0x272a03ac00f0a3e 0x37ea049d099217a) (w 0x3140a240b78256 0x27c062c17d02f6 0x5162b489e4813f 0x1fb20bac1751359)) (q (w 0x5f635486a5207a 0x18e2138c3d71ae9 0xd545da41bf837e 0xb444de42cf993e) (w 0xa0614084c285fb 0x317c0c48b4d1479 0x1acc2ce828713be 0x6f440187bd147e)))) (q (q (q (w 0x29245218001161a 0x3c2ae8c29148a 0x2b1c89c8a46862f 0x298a18bc569062e) (w 0x16ac156435591aa 0xa9431186c6855b 0x98c12f872b18f6 0x3e4463c895706e2)) (q (w 0x1bac4c48981130a 0x3fd21acc4971bc6 0xf7c7c887210dda 0x159c2af83591e5e) (w 0x85c4dd43598bba 0x2e7c24483de86bb 0x37dc45b435f94ba 0x16ac2ed8bdd07be))) (q (q (w 0x10d40ef835e8747 0x85c4cc41df8502 0xf1c59283ae8773 0xc240938ab90452) (w 0xddc12f88ab060e 0x255c1bd80b9034a 0x243c48a88bb1262 0xebe00087c91236)) (q (w 0x372c140828f11f5 0x2b9c4688ab9003a 0x3cbc45888b5037a 0x17ac1ff81a50b3a) (w 0xee40c483af0802 0x125c2b3855f0aba 0xebe007800104fe 0xee21e3c217136d))))))))) (q (q (q (q (q (q (q (q (w 0xebe1e383af0682 0x2344021c9170085 0x22cc45a88b916b6 0xebc4f743d381c6) (w 0x27a1fcc9a7062e 0x246c4318cbf10de 0x222c22b85ad00fe 0x97c1ef8995051e)) (q (w 0x5442ec825b04ca 0x27e1878189157a 0x10041ff894f1f15 0x22e41148ae7122e) (w 0x27c7558faf1162 0xfd414088fb061e 0x8a60c48abd04fe 0xddc04fc309013d))) (q (q (w 0x62411483d306f6 0x2af42b3855f07f2 0xfd418b83af137a 0xc5c1d78345134e) (w 0x1bb47d7428f934e 0x5f218bc3df176a 0x29720bec5cf175a 0x1b944ef85af0312)) (q (w 0xc5a1a2c001147e 0x2bcc1e982812126 0x159c2af82ad1156 0x3a0c4c44317892e) (w 0x9fc1ac81af0612 0x234c02141af8bba 0x228445288a716b6 0xc5c0d782bb01c6)))) (q (q (q (w 0x10c1a28a448087 0x10e2808497134e 0x10c0d7c343195d 0x30a43e4828f02fa) (w 0x5f61ae8ac08087 0x14b45a340438086 0x29243ca821f0efa 0x842147ca45146a)) (q (w 0xf410f852d1f76 0x221c81990c08423 0xc240e9810d1556 0xddc51982b50636) (w 0x22a463c838d034a 0x246c131825f1176 0x1b9c2d683ff1912 0x62455e827f0912))) (q (q (w 0x40cc47d42bb8682 0x28cc6e581d31fea 0x23740d288b115ce 0x159c2af8f2f1156) (w 0xc5e1a0818904fe 0x9344f78ab50576 0x2af453d89bd010a 0x269c14782111592)) (q (w 0x77a021c0431852 0x159c2af82810746 0x9e01383828423 0x8448198e1b0641) (w 0x26d410186e503a6 0x42b3855f042e 0xbfc14f42038686 0x2fcc4c4837118f2))))) (q (q (q (q (w 0x85c4da86e51786 0xf1c10185e10bba 0x4884827f0686 0x3f5a101c9a70a02) (w 0xa040ef82110b56 0xd0c2b3855f2126 0x1174184835e83bf 0x84655e89ef0b5e)) (q (w 0x210474d80471865 0x1bb43758f2f1fea 0x77c06d80e30422 0x9fc55e85670abe) (w 0x80c52286e90686 0x10e61489a70086 0x252c5cf848b0d41 0x77e1a185ab14ba))) (q (q (w 0x2c32021c04302f9 0x3c40b914107ee 0x2f4c2048bb482fb 0x80e7db8307061e) (w 0x8cc14083c1060e 0x84600783431cb6 0x11741bb8ba102ad 0xc2410141578686)) (q (w 0x3c72d8233060e 0x80c0ab82108407 0x26dc10191668423 0x1df440b8b3f0a62) (w 0x44e44d3817d1382 0xda41558b3f0a62 0xaee1d08450851f 0x2e7c4c482350db1)))) (q (q (q (w 0xd0c2d586f30fde 0x22a401f84ec846b 0x118c48d8aff1862 0x121452e836b193e) (w 0x3fd482f8bb51b1e 0xf0418783430502 0x7440e48f548637 0x72613f8c9f1b96)) (q (w 0x67c364861304e1 0x4344f74271801e 0x2292190ca691072 0xac01f80491d46) (w 0xaec1cc83210093 0x312445042bb84fe 0x1f241cc82bb056a 0xaee1a1827f0e32))) (q (q (w 0xaec555835704e1 0x23744a381c9156a 0xc6c11982351156 0x2af41e08281061e) (w 0x159c021828f14d2 0x9c61a1855d0abe 0x6a4242891b06d5 0xc241878ff5176a)) (q (w 0x742ed8d3c8353 0x22a447688d31312 0xac0e78049114a 0x6a411a8f2f1c36) (w 0x36c27381570536 0x29a455e850104e2 0x157c2b38043051e 0x77a00ec3430aba)))))) (q (q (q (q (q (w 0x1e7c6bf402b993e 0x120c6d2404987c2 0xac55a8d790092 0x417c5da8d8f08ae) (w 0x29a455e87190bb2 0x2141a187e704fe 0x156428941cf861e 0x35ec01984d902de)) (q (w 0x35e41128da31a4e 0x6843cf83e103ea 0xf341504033810a 0x96c4548c79057a) (w 0x363c3f78b9f1312 0x2ad464f81c920be 0xa04183830f0066 0x9fc5348abd0782))) (q (q (w 0x77e04281a10686 0xcc0e781c91569 0x55c183830f0612 0x745ed8a7b03be) (w 0x138428089bd0dd2 0x159c021828f14d2 0x23da00ec55d0abe 0xd041d3859d05fe)) (q (w 0x27bc4fd84830312 0xc1c62b832304c2 0xc644b086cf17a6 0x1e6c3de88052282) (w 0x1404522801d1592 0x159c021828f06d2 0x76007855d0abe 0x312019c45d13dd)))) (q (q (q (w 0x2e7c4c4823910de 0x10e0ff86f1059e 0x16ac24286ef14b9 0x76614801c818b) (w 0x31ec1529041004d 0x2ed47fa88951796 0xa042b3855f1e5e 0x44e40be89c0804f)) (q (w 0xda41558b3f0a62 0x8fc37f8ab482fb 0x1b3c5e9866b18ae 0x450418c8aab12c2) (w 0x199c3cd8f15100a 0xd6c80441c9801e 0x24444878b5b162a 0x121401585eb0ce2))) (q (q (w 0x417c5da89431b1e 0xf04140830f1fea 0xd0c13f8a69157a 0x55c14d81a8839f) (w 0x29a455e81cf01b6 0xd4c37a82888353 0x3e940a38304839f 0x11fc23c80a70cb6)) (q (w 0x84c0e5838b0cce 0x117c05e80bb012a 0x265413b807f032a 0x1e7c0e784830932) (w 0x10c3388ab50c2e 0xda44f783630b5e 0xd0c38c866702a2 0x253c4a082010466))))) (q (q (q (q (w 0x291456482351156 0x21940078abd14d2 0x8cc11a8c571e5e 0x157c28089bd0352) (w 0x1c645348abd0ace 0x740e48ac90dd2 0x3c522855d06d2 0x3fd40ab40439852)) (q (w 0x9e1a18f2f004e 0x19ca04ac1570781 0x3fd45da89430056 0x29a455e85670abe) (w 0xc24187827f0e32 0x252a015c501012a 0x22ac4a086731a66 0x9fc564802b046a))) (q (q (w 0x159c2af8a4500f6 0x1ba438c8a69157a 0x10c53d8369003a 0x32d2015cc29001e) (w 0x2f2c1498263043a 0x253c459889f0dee 0x3cbc45590af1fea 0x10e13f85670abe)) (q (w 0xddc1bd809f13dd 0x29a42f5891b1176 0x37145608a7b092e 0x159c2af8043137a) (w 0x19bc3368a69157a 0xac5608a7b092e 0xbf45224043803a 0xe22021c043013f)))) (q (q (q (w 0x78c1298213051a 0x3a9c1eb879f0f0a 0x10a053c00f0c26 0x27bc0538a450682) (w 0x3ed4333855d1592 0x2b0400e8a7b049e 0x34cc03540438056 0x1974371909d0fce)) (q (w 0x1f9c4168ce703ba 0x17641b4855d0086 0x1e7c7da86130cce 0x2b0400e8a7b049e) (w 0xe22021c00f0056 0x20b442d8ea702aa 0xf5c67382530426 0x3332035c00f0c26))) (q (q (w 0x95c4ca89bd00fe 0x5fc0c883e70496 0x77402186610cba 0x184c3cf806b0466) (w 0x157453d8fb5049e 0x7433385d906d2 0xffa021c02b1582 0x26f4042838d1236)) (q (w 0x29a455e8667062e 0xac560801d0086 0x9344de406b93de 0x27c021806b156a) (w 0x2ed465882ac8087 0xd0c2b3855f1fea 0x24e2035c309061e 0xdec5cf88b70bb6))))))) (q (q (q (q (q (q (w 0x1acc035825f0dda 0xd0c04a83070fc2 0x27c5348abd0aba 0x14040218ac9105a) (w 0xac56085d906d2 0x3dd4554402b8dd2 0xd441f783070cd6 0x1df42708211012a)) (q (w 0x11744ef4043902e 0x5f402187ed0406 0x1df459f885f0a02 0x199c89c89a7102e) (w 0x176459f853104da 0x85c4da40438cce 0xf4000866d00d7 0x74015804306ba))) (q (q (w 0x2562ae855f0ace 0x9c4588ae71b95 0x159c39485ab17ba 0x9e372834304fe) (w 0x9a053c0831315 0x26d428083f5078e 0x27044d182170002 0x269c7dd82171376)) (q (w 0x199c04a91390a5a 0x159c00e802b0086 0xee200ec55d0abe 0x76015801d0312) (w 0x1e6c8a38dbb10b5 0x3b1c4de4027801e 0x1eb2015c01d1516 0x140440b82ab1f4e)))) (q (q (q (w 0xac3ca801d1766 0x25610b89ac8087 0x26ea05dc01d0056 0x2c3478f41559d8e) (w 0x27020abc5d9089a 0x449c7a48157050e 0x1f9c78f4157801e 0x262c12d816482fb)) (q (w 0x2845f98f711b32 0x44e44d18343068e 0x26ac372849702fa 0x134c00085d9136a) (w 0x148c3ca804f0b3a 0x82c59940a19d8e 0xe2442180f9040e 0xf8c30a841908de))) (q (q (w 0x3b147199139043e 0x13c0aa81570142 0x449c2918c5d1db6 0x45d980bb1d8e) (w 0x7401580430f2a 0x26aa050c00f0aba 0x3b1c05dc9b50cda 0x82c36e832682af)) (q (w 0x1efc42180f9040e 0x185420c846f0712 0x55c7628e3307c6 0x3b6c89c804f02aa) (w 0x254893852318ba 0x1e5402180a10cce 0x745d9802b0002 0x27ba00ec00f0aba))))) (q (q (q (q (w 0x10e564802b9fd6 0x3ea2027c9d7004e 0xb4407c40a18a02 0x18547d1877b05f2) (w 0x25847b58d23089a 0x3b45698e891f4a 0x39543de879b03c2 0x3b626984f509f2)) (q (w 0xda456480a1137a 0x275c015804f0bb2 0x29ea027ca8b1766 0x2ad4127866903ee) (w 0x23e269808e8143 0x15744eb856b009d 0x172c1f9404f803a 0x3c8a08b0d037a))) (q (q (w 0x55610b817481f3 0xa1c06f86db0699 0x2c340de81271006 0x3c3be87950002) (w 0x49e89c89c881bf 0x55600e8155009d 0x32a06fc0f901bd 0x38cc065c3890c2a)) (q (w 0x4140b48e891d8a 0x85c269837d08a6 0x134c2918b911cae 0x43ca877d02aa) (w 0x762ae801d009e 0x27c027c31317f1 0x2b1c4f7818902ab 0x74563856d0ad2)))) (q (q (q (w 0x7b41488ae882af 0x59678981d903e2 0x3c820bacff713dd 0x29144f783410312) (w 0x3ed422488b305a2 0x3dc629878b1556 0xc4c28089bd1f52 0x31420becac109a6)) (q (w 0x26620c8cb9101ee 0x9b40d4c313074e 0x3dc06b81910bb2 0xe9c09341919722) (w 0x6441b480931386 0x24e1898b9101ae 0x2da41d282871055 0x24a093c795043e))) (q (q (w 0x24e57d855d0ada 0x544104804f02f1 0x24c0c68569206a 0x5120bcc01d02ae) (w 0x740ab81790126 0x760ab801d15f6 0x1ee007801300f5 0xa1a049c1951841)) (q (w 0x1ef40de880318be 0x5164e089b3001e 0x6f20abc15f1541 0x3374031415f8b8e) (w 0x63617881799042 0x1544890816d05bd 0x203416085c70c02 0x26c429882b882db)))))) (q (q (q (q (q (w 0x23fc1de406580ca 0x40da0c8c34315ce 0x85c4d841cf887e 0x6444a941d9803a) (w 0x262c4d189ab1ab6 0xd9c33386e51366 0x57a0eec7950a52 0x26ec0ee89c1001e)) (q (w 0x85c89c81ab043e 0x14a440c836703ce 0x15740ab806503b2 0x1963ca8001003a) (w 0x6bc0abc27306ed 0x5fc4e083130f62 0xa74300860b0b3a 0x5e41c491390962))) (q (q (w 0x57e29482371042 0x5e64dd8c3718a1 0x6be0af8001136a 0x5b6294800102d9) (w 0x57e0af81af1382 0x31e476984e32149 0x57a0d7c9891302 0x19457d81d9042e)) (q (w 0xe9406540658aba 0x4140b48e891c66 0x395c3c0845306fa 0x134c7a485231722) (w 0x32e4d687950002 0x37c55383c11475 0x9d42b8831115f6 0xcfc1b4855d13a2)))) (q (q (q (w 0x1804175818c81bf 0x14a440685c702da 0x6444498cd0820b 0x26d44dd89971346) (w 0xae489c86671382 0x1e540008afb06ce 0x157406f81050a52 0x27240d7805c82bf)) (q (w 0x39ec4e991390c1e 0x276c3d8800113aa 0x5e42ae81050ae2 0x57c2b889d513b6) (w 0x157406580df020a 0x85c0328001003a 0x26540cd8ef880cb 0x154412d82651b7a))) (q (q (w 0x16742e0805f173e 0x1340488fa48197 0x1a406fc19b064a 0x2f404b8388820b) (w 0x1a40cd90a9020a 0x57e03289bc820b 0x5b64ca818702ad 0x3fc0f0895500fe)) (q (w 0x14ac2ce85c50b82 0xd247638ac70f62 0x26540c382e081ff 0x33e425e8a450216) (w 0x2b2407f860310e2 0x314c40883130eba 0x3b1c07b83d5158e 0x664295850109a6))))) (q (q (q (q (w 0x12c402f40ff93de 0x3c640e80f10c0a 0xd240b6807f079d 0x171c02f8ac90f62) (w 0xc4c4f781990b3a 0x11c2de8efc82db 0x30cc1708be502ae 0x70c522827f0782)) (q (w 0x1ec41a484d9030e 0x12f45648961132a 0x180c40884a50962 0x2b1c189816d0c0a) (w 0x29a407f8a8b01e2 0x57c4f781990a56 0x1942ae801d1546 0x1b1c3078ed281ff))) (q (q (w 0x3941c884c90f6e 0x6445f9898112a6 0x93c37288731296 0x17541848a7b156a) (w 0x1c84849827f157e 0x96c0fd81ed00b2 0x2d412480d7148a 0x1fc09d82d1017a)) (q (w 0xc43e48ec71516 0x79c85480971052 0x5445348abd06d2 0x17142ce81990a56) (w 0x27bc1a484330b82 0x3fc56085c71592 0x157402f8fc903c2 0x1940af801d1546)))) (q (q (q (w 0x1edc56b90368063 0x22c43758b15172a 0xb44522837b173e 0xc44ca818704ca) (w 0x17c56484330692 0x29a455e859d0b8e 0x2a8c0af89ef02a2 0x19407f8ac1003a)) (q (w 0x58c0808b528063 0x134402c86e50322 0x3e9455a824f0a2a 0x2b041b4803703c2) (w 0x185c0dc4059948a 0x221c0d9887706fe 0x98c5e5828518c6 0x3bcc6cf82331142))) (q (q (w 0x117c085830718ae 0x16400c80f30596 0xb44738813d148a 0x12cc53d87bf1dc6) (w 0x2af47f791332152 0x3b1c30184831582 0x18141b487e71052 0x66007852b0332)) (q (w 0x1cbc2a585bd039d 0x130202cc6e510e6 0x2ad401b8c251f92 0x42c28a828b00b2) (w 0x2b9c58a89571de6 0x9941bd88b1116e 0x1f2400c8995030e 0xda43f383491052)))))))) (q (q (q (q (q (w 0x27bc0a88a69157a 0x120c30280ff1582 0x29142ae80310c06 0x2a8c295819905a2) (w 0x166032815f003a 0xbcc15480ad0165 0x52c01b845f0122 0x136477280f5133a)) (q (w 0x180c7f791332152 0x14ac0cc8b6f0f36 0x3a72056c4fb00f2 0xe9c06b813b0216) (w 0xc4c0568995030e 0x13ec5b78079158e 0x291402c83411592 0x6644f7803105a2))) (q (q (w 0xda42ae815f0a56 0xc600e80651546 0xe2202cc3650699 0x20740518c9d07a2) (w 0x1f0414880ea8147 0x346c5368def011e 0x171440e8a8b1766 0x17c36780f10bee)) (q (w 0x2ce007852b0146 0x1d2405ac25b16e9 0x3960b28291148a 0x1d3412d8b75063d) (w 0x1b3c60580e5033e 0x42c091878c81cb 0x16405980e501d7 0x27bc00a83490662)))) (q (q (q (w 0x171402f817f0bee 0xda405180f1103a 0x563f3852b13ae 0xd240c1859d034d) (w 0x346c545405993de 0x2652051c0d701c2 0x3bd40bf825b013a 0x22c44a9837706ea)) (q (w 0xd0c0c88f710dca 0x291428a8ab50142 0x29ec0908f991a46 0x24173887114da) (w 0xc445458bb309a6 0x28c02c8ac10a56 0xc7a04ec9d7002a 0x431a059c3110782))) (q (q (w 0x70c3cf84d10212 0x12e485484d9058e 0x5fc0c58603132a 0x138407585150166) (w 0x15740518059013a 0x14ac01889d706d2 0x740328aa302be 0x1fbc23485648147)) (q (w 0x21a458a817b008a 0x36406e81531162 0x60c1a484351e36 0xc4455e859d13de) (w 0x275c0518ac70ae6 0x2652022c0650062 0x5fc0c58603097a 0x1144388a4508ce))))) (q (q (w 0x57c2958abd0aba 0x15c4545801d1546 0xc44eb80a3158e 0xd24342404580ca) (w 0xc442ce805f13de 0x2ce560800914f6 0x1814522817f08cd 0x11441480b310e2)) (q (w 0x28c56385711516 0x2af41b4855d0fce 0x57c295803113ae 0x11600e80651546) (w 0x12c41c48d3701e9 0x28e14e8a5f096e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,51509329287318229683920250671667920900),(2,1351817),(3,37782326446710080351412253),(4,123709488275657),(5,9408979015306290323609),(6,77078356133921526977732761),(7,163),(8,119860593524871),(9,77078356138419626899161245),(10,344406966280476911413578995436773035221045),(11,16711950408),(12,2765619113079081991616726343023598069053136949),(14,968327252440260661),(15,9408924968811555791005),(18,139654621479094),(19,77078356169959120425378005),(20,132506520821961),(21,9150157071043290112029),(22,70125999554385140944257157),(23,8322211925),(24,968360237789093941),(25,9150157071043290169397),(26,136354811519177),(27,8523395679932774555780),(28,139654621478967),(29,9408979020803848470743),(30,16711745608),(32,16979255381),(33,9372062935482716561437),(34,968343745114677301),(36,628943363688170165236311597206),(37,96718751479049958212427805),(38,557138910629564697202163515527),(39,309510399661881432638402846748),(40,77380661420844620061180066),(41,37783433336941040000999469),(42,113262516691087),(43,184100979336862749389185471932730836523010329660235912),(44,74961628635956773652766740),(45,5132058769976014962597928430387253),(46,945861454538645612339241951287),(47,1117016417613045964),(49,1121520016971981000),(50,1121514510956896309),(51,65965028594442885849791366539604541461),(52,9799082121),(53,16711991398),(54,10268778631),(55,126035128835760413234176053),(56,13490077833),(57,1520406954324105211446044291508565273824577156245828837407),(58,77077913344508114270593077),(59,77380661308242536896782496),(60,10268852361),(61,77078356138419628107366557),(62,13490004101),(63,10268844169),(64,954848893110493205),(65,13490069641),(66,13490135177),(67,8302034749398053003409),(68,42208120932367486363338113208231854133),(70,386578382959305066761281567924922548912145),(71,69823436044575705507471492),(73,64987179102553213584441489),(74,16711843924),(76,633901773084934052332917293244),(78,344406965955945976841425411006788408975413),(79,2031670),(80,1117019165720191081),(81,9408924968811891458263),(83,110511120261136),(85,4990044759108075236537775745466503),(86,347129224891318437822623715363209119670325),(90,438256465979047411183517958173),(91,9445818459157528420528),(92,11806425149670294986797),(93,1035937875659464809),(97,262472003489934794403223273493),(98,38387195238936259928244256),(99,15384998935372755279892),(100,136352395108406),(101,2765598695804617712436211986414562544649224224),(102,626467786025530756280627101897),(103,11437229052819035906075),(104,15385021453372368724041),(105,3210026233041367851037),(106,7748474770410060284051),(111,557138911773334887366260826248),(115,9150584977884982599752),(117,5030569942169491067630837442191389),(118,23295503726829533690473995492459220077122558304309),(119,42540427933790804778689796074326376622),(120,626472622171562600512727212192),(122,9408875425917187055816),(124,9408979025202968756439),(126,69292256797301142506046975168415047740),(129,1080984321119551632),(130,74961702832821664457310353),(131,13245334262553636167702),(135,15369347237),(141,106390084321065885277790281),(142,3568263527607189246879915393821370851401130001),(146,26296534901074885502820381),(147,41875732781495086193502684355587776704),(148,65969835572562788519445135619644628998),(149,16175145189),(150,5172571587238781643684520507187350),(152,69290958723086510902068671892070785077),(153,38385793097221177249865748),(154,123709890871453),(155,8032775075259019681438149892390972),(161,8302021240249378193558),(162,626472923628209182439034044516),(164,9408807868623234850973),(166,589390163516779758046256718972248668733462),(167,1032512118910716586802417246261),(170,614056041516757341009864810524),(171,38387896201692564689485856),(174,19647332212729982784610326),(175,968357489010024501),(176,1148550411634614487),(180,609136020532996767301737037958),(181,2194800036406959707798771093296697823175289127664232202306),(182,41210956487187295338261930394979409973),(186,9150157086438600482869),(190,337599989288106994633207666692157369491509),(192,76472121976357778191696012),(194,15975263209538617516061),(200,68625776815223275156389486424987459637),(201,77380587539285585618550941),(203,2039860),(206,1753174),(207,16175145191),(208,16175145161),(210,1000352269977598010409617891360),(212,45943793124138551932616724),(213,16712016101),(214,574474001627545014367587459225),(216,105565935550637),(220,1315106069726666756),(221,15503515783),(222,9408979025201693687970),(223,1062977070777794693),(224,111225344855152483705151561),(226,21103786600415720133422095515993243679),(227,42207674657451950027520992465147461767),(228,347130056125358266000525544457598904639561),(229,1026915284114505781),(234,886453928013460644046087569431),(235,8523368657784918950023),(237,11745419399),(240,1117010915356762244),(242,1531277205459083332),(243,77379554481080116186423441),(244,77078356169959121633337548),(245,1008922871139590228),(247,1368201),(248,1908903),(249,9003024536647970824339),(250,1040457422434017433),(252,1450121),(253,1908913),(254,1044931881714614408),(262,954810955395948567),(263,19647258425753688349073437),(265,102266259734690),(266,51177306242105847302383461005325910022),(267,2039961),(269,5192923331761425220960975106777298),(271,16712016073),(272,5192928284428608773088873471992021),(273,105016045478050),(275,8302034751047588880529),(276,6847341239009991616172887013648647899998600975695399396829485222389342228),(277,37783101291044113534853193),(278,2150150845246279905318837460312095),(279,9408924972110090674329),(280,9408979006509391880345),(285,8194863516362811662362238727618613),(286,279805884528803071295477833760),(288,314468810091766587698415312928),(289,3800421137435417001991),(290,3099219652964123844614),(291,314474552821352054828417933341),(294,1148544913002537113),(295,1117019159009239113),(296,1531277205459083284),(300,7010555477762455486575),(302,126034354072506568654004260),(304,633902378359595188228338614447),(308,11879702673),(309,16174686383),(310,123155503390753),(311,11879686289),(315,16174686353),(316,56494340011320368198414025008213188628),(317,1008889889078911009),(318,4685909891720541683777),(321,1139547060267884750),(323,140202699579596),(330,59489890207579535826670932936966463504),(331,9445854497302007029976),(332,106389641527147772424486943),(337,37782326446705681499455508),(339,16711950537),(341,16712081641),(347,262473513872351470606270898197),(348,1139547611097399511),(351,1032479775865302696978226315317),(353,13208377720165559361615),(354,1148557009375502524),(355,9076811514592278274198),(356,1711473419906539573),(358,4828255631822771942045372929289826425268174869),(360,1499289),(361,32522202711121584364800029177627485836237991051268),(363,40878629213256987334087164965218426965),(364,5192920853160710126721501322928281),(365,309519165776233375327597371445),(366,9445881507353758081184),(370,3579091736499086163988),(371,9335065929424986906758),(372,77077507516136843392909465),(374,69288544858817991858380675735959748652),(375,314470019017617731374211850271),(378,631425892895660309342859083938),(379,631418941572179510276503748808),(381,7261909813400476280563777573339208),(384,532374972757682964120619630737),(385,631422266118178945257235038361),(389,77380661308244735986737297),(390,1711436584052023349),(394,97927603583770076648087556),(396,5192928284427501905379760182411421),(398,515042602433362833698198765704),(399,16644251702),(402,7637744768020833730696),(404,633902378175055681099770028232),(405,31435797993682744155455493),(406,26297272802364132197392413),(407,1148554809748160636),(409,314474553079606475708776751124),(410,15638257865),(411,1085478024404041873),(413,9408924972110828871878),(414,38388006873149807222235168),(415,702645110458195989),(419,40878142403238244656329596767354413109),(421,5192923328738667936553635033972896),(422,7084410015748688412725),(423,8892344039765556920453),(426,8486403063658440163395),(427,16980549732),(429,1720444882952806462),(430,16712073328),(432,76171182104311844110925957),(433,139650863194294),(435,9335174032859749687512),(438,16710942784),(439,4612122919274396909628),(444,132503634845858),(448,74961592138863465479716936),(450,41210429085107108116559043130914144309),(451,114852565035850290759737397),(454,39554475131842974876793087944241811842620927156255),(455,8892303535410215698585),(456,7464322918785112699623181562773608),(463,334876401347877445959836382535974789890208),(467,19647258425753687946420244),(470,1148554810553671896),(472,609136624995906570218345382038),(473,554643081392974501706740260886),(474,4612172460519565484112),(475,540419576098433886984191124404908700254212),(476,2039838),(477,127008962683013),(479,1026937276696404100),(480,38385793119740276307656724),(482,9408979024647776108616),(485,41376602901658493032145805962541572158),(492,9076770979996205965335),(494,13577884612119143186529),(498,633902377621617325143594959038),(500,8191327264457945718919),(501,631425893449107672498221351069),(504,37783433282878050243330084),(510,42374254129620934141940042083522027673),(513,38387453493361539474243616),(514,1139532216055480524),(517,9002997515050206601364),(528,15053020595190753755202),(536,8302003219252859027591),(539,1148541614467752086),(540,9298276022415903858738),(541,74955799163082808641167382),(548,8458299659200478544801664596746300),(549,139103053660317),(556,5030347098755179946310246555115573),(558,4685909879624235917343),(559,8117414155484079988869),(562,614083547383473059176660402310),(563,314474552821352054828417941533),(584,29319919527918515348176916),(613,139103053717710),(616,41210449345230767934855319467030880309),(622,69824827285535),(623,702645111263600673),(637,1148541614467260563),(641,26296534923593984359268383),(653,1013428127551529110),(654,37782141889190203077427231),(678,1022627332334852472087108984886),(680,123709689569481),(683,309517654655852330344134361124),(688,11363577188362450542621),(699,262463237744553761983627837444),(735,8302034753246343667857),(751,4612235510912603635741),(759,1000349247404609903721661693974),(774,34155733464316877956636703),(782,1711437685778513980),(784,77380403053824954267336861),(792,37781330218939061262123040),(796,1062977070777794724),(798,1823994134176776196),(807,108202919607636518232317959),(809,9335025395928023670917),(811,1835104),(829,15638257893),(863,107599010100150317097787465),(873,193),(884,136345951936545),(897,121510330744989),(898,348491185633614272746731769634189888553161),(900,77380661434343326463181007),(903,7969952819276588228761),(906,1144046262788145326),(909,1035883995898568791),(913,1032479775865298193378598944821),(953,48663950005250511327371284),(956,6511188337249918184102728473288764),(961,4612194981816908029997),(969,1148536116775346377),(978,8449599696438547390597),(989,11806425149670294814737),(1003,39881403965420174145668540129143423120),(1023,9335097462319832735908),(1028,9335137992516583030937),(1031,3514711),(1033,139654687866944),(1039,71939609662750368669941926),(1042,38385793119740276307787796),(1048,1751936540138848260),(1050,1769950938648330244),(1052,1787965337157812228),(1055,1769972931565568044),(1056,1842008532686258180),(1058,15385147558008749203476),(1060,15385147558008749203492),(1062,31133234447846165530722324),(1066,1040455223679312073),(1067,3481873),(1070,13023838211936069525533),(1071,1139547611097391305),(1072,1753254225954763819422961832527388271059811970501207703556),(1075,3514653),(1079,3547423),(1080,999917329071923353),(1083,3252517),(1087,3252519),(1089,1116971876787429407),(1091,1783483730447679532),(1092,11806425167262682431505),(1095,9408961001457536655543),(1102,75261240653219558658154549),(1103,19647332235247982129479712),(1108,3547447),(1109,14942340130748496445506),(1117,3547457),(1120,262470492369558262365773406226),(1124,3318087),(1128,3449161),(1134,14610298737421724516418),(1137,1896082519909613618),(1143,115465033918148489311936534),(1149,19647332235247982129446932),(1154,119688268305299409180672066),(1155,136903425425472),(1163,3514721),(1169,26296534923593984560586772),(1172,3449189),(1176,3383655),(1178,3449191),(1179,3481959),(1183,8892371098750474723463),(1189,38387195225417763256680495),(1194,8301994186211859808392),(1195,3481969),(1196,51177427936563469212387987540404125700),(1200,136354073264332),(1204,38387564173825979919360017),(1205,9445881522747256512685),(1208,37781330218940160975093792),(1215,9335174029560744943764),(1224,1148557009174143191),(1235,67),(1267,139652338819167),(1272,1135007170179334231),(1277,633902378470275642222282490038),(1280,1144014365272825887),(1283,11437373174605322559519),(1301,633901471333153050184327495884),(1302,65289410570969868984828037),(1305,11437274089915827929119),(1320,1153060609405583580),(1325,1139531116745236676),(1333,136349240836228),(1337,14563409992),(1347,69823657410009289765077124),(1353,5192893615759762727192692924874888),(1362,37782916742518788984291357),(1382,11806208974138932191261),(1383,12618036868861838114889),(1385,1148538315999994006),(1386,1720444885033271358),(1391,3416421),(1393,3383639),(1395,3383607),(1396,9445818464106941358256),(1397,3416445),(1400,7564052382712138514580),(1405,16913473660),(1407,13023973324872827199510),(1411,68626588210679803741823939762308300822),(1414,1148557009912430812),(1418,3383679),(1424,3121521),(1425,1253440),(1427,14563311688),(1440,9445854497302006997205),(1444,1391682112235208764),(1453,3416405),(1457,279805582297442758076450619465),(1460,9445854497302006898889),(1464,4169401060404111065105),(1466,210469454010727376716709494813),(1470,64),(1472,3449173),(1474,7933005284632488460420),(1475,28412966809700322802835487),(1478,9003024534998502449353),(1479,1253428),(1483,14093884498192558989367),(1485,9408924968811555397777),(1489,10470236188),(1491,4685864846376405737503),(1495,3023207),(1497,16980549716),(1498,262470492037476332793191841836),(1500,83569393803297),(1502,7748722306208515335563014614532116),(1504,11363649242107861958661),(1508,8560262140434176327816),(1509,3416373),(1513,9445872508949925167261),(1523,29319845709414273399390228),(1524,3514709),(1529,314470926191642825358326612016),(1530,1720444883154198590),(1553,420631545698780244816992177286521316450357),(1555,314474552304843223513463930918),(1556,183),(1557,136903425425462),(1558,11437553318590417354790),(1560,257520848090832965900962103304),(1561,38385793119740276106379296),(1563,38388006967746290789048373),(1565,3121473),(1568,9445881522749001547998),(1576,16711352374),(1579,1139514621251829917),(1583,9445872513899338244253),(1585,1387141674270367780),(1589,279805582112943788293202976836),(1590,347129889890687063301173321832936890351764),(1595,15237573608719084118071),(1596,3547445),(1599,9445881522749001294014),(1602,4612194975767178092576),(1603,15385147558010427047996),(1610,267426484283635819374929559620),(1613,15237582613718174720022),(1618,309514329371816492081378222108),(1630,15790975927630359339028),(1633,279805582297442755326731616278),(1640,11363577191111229612061),(1643,8523409190731657134287),(1650,124825428261900238379884582),(1651,77380587539282836839481501),(1652,1031442526463664276),(1661,1035945576267300947),(1663,1873567272162672702),(1669,9408852906269715611798),(1670,4685909893919564873760),(1673,71946493676246669305866396131615981574),(1678,14093884498192089227295),(1680,314466089898014508338383159316),(1681,8523368657784918974599),(1684,9408812373322977894601),(1685,9335025395928628043977),(1686,13208440776058035019846),(1689,136347965464671),(1697,9408979020803647135934),(1699,886458763716739102561779728391),(1701,1148557009912447198),(1702,9408979023553500029150),(1703,12544240884268099321933),(1708,77380587633854580723564701),(1709,111225344864158031679070225),(1713,314470925933311831188131192863),(1715,5111771402567281864138860839272596),(1717,9408979022454189686972),(1718,8043748802220925706402),(1721,1139547059999326365),(1722,626471413061253001856599474333),(1725,1117025213370474697),(1738,9408961006405808742613),(1739,1040449724912705683),(1743,38385793119740276307787798),(1744,3991987215448883082576913226881419789734461484),(1745,574473094970082794893887996036),(1751,1080995317645164735),(1753,38388006895667805359087654),(1754,13208377720165357969481),(1756,4685968444011913281567),(1757,1148557009375371469),(1759,9408961008055680303320),(1764,1013427027301343385),(1765,11437445232199360462895),(1766,76473782561672966346342588),(1767,11807033135619855802397),(1770,1148538315999994054),(1774,12987016787982040137801),(1780,9187451443338951557268),(1786,1121514519011033236),(1794,1540298698834763798),(1802,279805582297411222430007156758),(1805,15089819494550180372486),(1806,115457101755155197662339103),(1807,309514329740872988338164072470),(1815,136903426236500),(1817,1031445275377049801),(1823,28412966877254317213392927),(1826,12544240884268099248148),(1829,9187564039926100779041),(1836,38386973832963681350492182),(1846,14905469169393964777511),(1853,1121528813736173783),(1855,4169401061503622692881),(1858,99136086636478846428848196),(1861,1148557009375518910),(1862,9408961008055680172233),(1865,9335174021313602404500),(1867,9408879927867479834831),(1869,19647332235249081641074710),(1870,37781330218940160975044630),(1875,9408884439714182652111),(1877,11806353092075787255839),(1879,232751467765222564116929134614),(1884,9335174023513430991036),(1891,1139528917520195737),(1898,4686022487209253806111),(1903,8302007728900203028615),(1904,122406174453913957079072772),(1912,11437553318590417354774),(1913,11437553318590417379350),(1914,111225344864159680946511889),(1928,72846340934460285912645768),(1930,1148557009375502556),(1931,139102583947416),(1936,11806479192865823432736),(1942,980563363679048018061489979436),(1944,9408924972109151125670),(1948,15385147560759206117436),(1951,633902378470275654318923940002),(1953,15385147558008279416877),(1955,633901773896536713186303778869),(1957,8194407950801318875095517702299680),(1962,4686022490505305563183),(1967,1148557008301646014),(1970,96718234970215894009241617),(1972,131957302001805),(1974,12986944727638753157151),(1975,9445746396616225054880),(1977,77380144799410671918325920),(1978,76473745654667421163258044),(1981,77380144799411771630887057),(1982,41875631329831173031025547995321147525),(1987,12618036865013211799574),(2001,5132063721736688662495436910100668),(2002,9798992004),(2003,136903760986196),(2004,14564368470),(2006,1116979029519540358),(2009,2040001),(2010,1117024664284897353),(2012,1139532215585317016),(2013,1148557009912398040),(2020,1013422626637553797),(2023,119687567288493311217205314),(2024,1245238),(2025,19647258425752038611853334),(2028,106390084249006641368277023),(2031,4685981958111478079561),(2032,14093884498193834369086),(2037,4685909879623765975069),(2039,68010268698602296885616785),(2043,4686035998006323879967),(2044,2576175535806559587752570792615984),(2047,1139529467276009619),(2050,314474553079768622890031177759),(2053,14093884496543895789647),(2070,14647106643980540108804),(2071,117108525670534),(2073,14647097636781151133702),(2076,70125999545369695016329352),(2077,37783470270965980770877486),(2081,227056332455986),(2085,1139547059999383758),(2087,139104865665236),(2092,14020088505352482988085),(2099,38386863053417298511839264),(2100,911158025053409133867278262305),(2106,9335151509363181977757),(2109,11806479192865823432752),(2129,1824030971037630470),(2130,11363757335096324431892),(2131,1117016417478754461),(2132,1117016417277452433),(2133,74958012939022434535219255),(2135,3568273057008844520987282489614878585668354080),(2141,3099219652963989602310),(2146,900773258164101192),(2153,2576145827664095567139441553227780),(2157,9187491975735597891741),(2160,29318849481636657039179805),(2161,9408961008055076266200),(2166,1148554259522642124),(2169,77078208559972786263220425),(2174,628947897750361596845895565510),(2180,16711598134),(2188,62870636594532526574338181),(2189,9371630605313799364661),(2190,38388006873149807557607455),(2191,2576106208444534829790038247866390),(2202,1121518367436087494),(2204,2039991),(2208,1148557009375387855),(2218,2039862),(2223,5192853998051469881770670457815185),(2228,8892375605649576943782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2512983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd400584771b5d 0x171c3cd8d4d1ebe 0x2ce007852b0146 0x3c845558fb50ef1) (w 0x3ec3d281830682 0x29ec0f089ef148a 0x2a2c004843710e2 0x2b040598ac70ae2)) (q (w 0x11456485c70146 0x275c188815f0a56 0x740328aa30062 0x3ecc4d2401d8aba) (w 0x2a12022c01d0063 0x26f2032cab70ad2 0x6ec0e34045808a 0x3cc7d681e100da))) (q (q (w 0x7459180448167 0x11605b8aaa803b 0x9e8a0904b004d 0xd8205bc3a713dd) (w 0x3c109407d80fa 0x3ee0078c5681cb 0x2a1a07fc00f1ad9 0x3c6ba4101801e)) (q (w 0x52e00781928213 0x35620a9c00f19cd 0x3c79f415f801e 0x596007822282c7) (w 0x1420bcc00f0601 0x3c0de4051801e 0x6360078b8482f7 0x4a0c9c00f0605)))) (q (q (q (w 0x3c1bc4013801e 0x69e00783188337 0x1d2007c00f0259 0xb6a096cac90b8e) (w 0x2c8c4de41af8726 0x86c38484ca8367 0x3d47be81e0837b 0x14047d484d302d2)) (q (w 0x23c63641698f36 0x1e2c0b483bb03c2 0x23e2808fa909a6 0x3ea42f6885d1515) (w 0x63c0b4c01d0a02 0x22c402541c38622 0x70a0e3c3110322 0xf647e941c3892e))) (q (q (w 0x134c07689ef0996 0xda44de8a8b1766 0x73e13f879b0622 0x73c0ecc85d0bd9) (w 0x125c188818f003a 0xc7c5608aa30386 0x29ec0158ac9137a 0x1ed42bb41c39546)) (q (w 0x74c11e810d01ba 0x83c7e983a70bbe 0x9fc188818f0682 0x2af400e8c8513de) (w 0x2ad44eb818f14d2 0x70c18f8ac7049e 0x29ec0d989d7137a 0x132a0e1caa31582))))) (q (q (q (q (w 0x2ecc26980ed1d2e 0x1122076c9bd1516 0x2aac7da88b301ae 0x27bc0478acd074e) (w 0x3b42698ac71a46 0x2b240b481d91516 0xda44de801d0056 0x6cc4eb8311031e)) (q (w 0x2a8c5608a7b092e 0xae4de831f0386 0x1ad45668c3b20b1 0x2b241188ac713de) (w 0xd40508aab038e 0x14bc1888ac1003a 0x2da047cab5137a 0x63c0478a8b01c2))) (q (q (w 0x17341c0408f8622 0xac047831e8143 0x26f44eb8aa30366 0x26f41268042811f) (w 0x2a8c0d9802b011e 0x161c04e402b93ae 0x2b1c4498cd11516 0x2b044eb8c370322)) (q (w 0x10e4de802b0a56 0x23e21b810b0875 0x33445e588b31b9d 0xc4404780b79516) (w 0x10c56481b304fe 0x2ad44eb802b0366 0x27c5608a7b049e 0x2b1c0c1833c8087)))) (q (q (q (w 0x134c69182e713de 0x5a64de852b003a 0x13448549119006d 0x96c4ca805900fe) (w 0x2094163817f0316 0x2a2c07080eb0782 0xda44de852b02d2 0x166522879f0622)) (q (w 0x1acc555867b037d 0x1c55283930732 0xdc563808f1516 0x16456485c70016) (w 0x29ec4de852b003a 0x6cc522827f0622 0xac4de804305a2 0x2405b404393ae))) (q (q (w 0xac02181b30622 0xaca015c09f13ae 0x22842428be904f2 0x158406385e51136) (w 0x10e070827f10ba 0xa02cc18f0265 0xe13f80d901ba 0x22c40e98ae700b2)) (q (w 0x3fac1a1804b1866 0x29a428080271592 0x63c13f83110056 0x3d0c2bb405993ae) (w 0x74445980dd0f6a 0xe9c2ef8113021a 0xd047e9820f159a 0x29a455e801d13de)))))) (q (q (q (q (q (w 0x23e0c7827f0622 0x275c0478059158d 0xd042ce804280b3 0x43c1a689ef1a86) (w 0x2af416286c90c72 0x12c564818f06d2 0xe4c18880c71166 0x3914555812b09e2)) (q (w 0x29ec668889b17d2 0x16454580e1003a 0x10e01589d70366 0x10c047c27f0871) (w 0x2b22021c1b300b2 0xac01d8587013a 0x27627089bd0a56 0x22a463c80032149))) (q (q (w 0x309c0c1897b03a6 0xc441a184670c3a 0x2b1c096800384fe 0x2af400e8501013a) (w 0x2de01589d714d2 0x3dec4ca808d13dd 0x5414184570b8a 0x7440e803b1592)) (q (w 0xc440158a69157a 0xee4de852b13ae 0x13bc12d83990089 0x62c25884c516ea) (w 0x26542cd82f70672 0xba405182d907ca 0x2b242e388111736 0x372c01d8ac70006)))) (q (q (q (w 0x226c573886717d2 0x2a2c0708cd11126 0x2af400e8501016e 0x29ec01589d714d2) (w 0x2a8c29581b304fe 0xc7c4de8ab50086 0xcc5644003937a 0xce405a8ae88067)) (q (w 0x1bec7458a8b03d2 0xac0198805004e 0x2a8c0c780030622 0x359a013c1b313ae) (w 0x734569865d0ec2 0x35c74d820f0216 0x134c4f78341074e 0x1e7c18889bd0a4a))) (q (q (w 0x119c56486fb04fe 0x2a8c0c78abd158e 0x9c047802b13ae 0x67c18f80030366) (w 0x9e001802b137a 0x274563824713dd 0x29140d989d7157a 0x58456489bd05a2)) (q (w 0xce01580270006 0x45a400ac2830029 0x30b430e81cd158e 0x224c63c8ae712f6) (w 0x9fc0198a8b19a2 0x67c0b08a451592 0x26f400e800305a2 0x275c0d983110056))))) (q (q (q (q (w 0x22c1334003804e 0x20fc44388911072 0x4fc0e983730432 0xc4406783410282) (w 0x56c013c27f1b96 0x2b9c43388b302b2 0x3344449889b1796 0x7402c8a8b01c2)) (q (w 0xac38c8abd14d2 0xc7c4eb818f0622 0x6cc55a89bd13de 0x3fac0d940339546) (w 0x27bc55189d71592 0x1dd46bd81ac8077 0xec19d8f311baa 0xac019867f07c2))) (q (q (w 0xce4de80030a5e 0x3ac28d80150055 0x2454589d7137a 0x1a00ac0030066) (w 0x6840428f110726 0x26f4297802b003a 0xcc0048a8b13ae 0x295c00a8ac70006)) (q (w 0x26f40c98ac90da6 0xc01980090056 0x27bc2d782ee8007 0x2a8c53d8497003a) (w 0x2ad45608ac90dca 0x1e52b89bd0192 0x560c485af0389 0x74564800713de)))) (q (q (q (w 0x2a8c5608497156a 0x107c114400794f6 0x221c0949033083a 0xddc6e581d30612) (w 0x9fc1a08a330172 0x22ec3368abd14d2 0x24445ad891b1152 0x2b0424b81890bda)) (q (w 0x554563402b863e 0x5444de8a8b1d8e 0xac019c1890006 0xc4de801d13de) (w 0x1c3f38a7b156a 0x2ed2003caa30366 0x1d4448886f101a2 0x100c1878309018a))) (q (q (w 0xd2476a8d0d0bce 0xae0c485af08ba 0x2b1a01dca8b13de 0xc4de8ec702ea) (w 0x29a400e803b0087 0x2ad45648a7b157a 0x23440b5403b8366 0x244c5ad8adf1262)) (q (w 0x16742f28911121e 0xc8c13089fb0906 0x2f4c367839901f6 0x3c544b08aab0866) (w 0x4c6b981a70392 0x2b1c3de9141100a 0x4e3cd871914d2 0x7447a1806f05d9))))))) (q (q (q (q (q (q (w 0xd041bb89711166 0x116189818904fe 0x27ba009c013063e 0x62400981b30066) (w 0xc4de801d13de 0xda438c8a7b156a 0x2a8c003803b0366 0x1cc17d8aaa800f)) (q (w 0x122439388c9126a 0x546dc8f4b1306 0x6242d7845d1c3a 0x2b1c7638a8b13de) (w 0x14041688a45186e 0xc4de8abd003a 0x2b240d986e507ea 0x2102009cac11546))) (q (q (w 0x2c405784210036 0x74c08681770b46 0x28cc15a82990bd2 0x22e45738857122e) (w 0x222424e88b1116e 0xd040c4827f04ca 0xec40fd80bc8037 0x6540bc84af012e)) (q (w 0x2584219801b132a 0x29a400e80a115a6 0x2143cd83f5157a 0xb44522852f0366) (w 0x2b1a00dc9bd0006 0x117c1928d731d3a 0x96c4ca81950122 0xc1c4588eab1112)))) (q (q (q (w 0x78415a8e9b15ce 0x6241a0801b0216 0x6cc522827f13de 0x26f4001808505a2) (w 0x2a8c55a80131582 0x1b2483a4013800e 0x368c6bd87850037 0x3a4079818d071e)) (q (w 0x3b1c04281a10a5e 0x12841ed838e8067 0x43441c403b8a5e 0x125408e40598226) (w 0x2bfc64d85e91162 0x1ce2d783430312 0x6e55583570035 0x226c58a8be91779))) (q (q (w 0x6c5e083a11126 0x1cc08980592066 0x9fc55e8a690a92 0xc3c18385af0686) (w 0x3fdc563845d0612 0x1d743b38dcc8037 0x136c0cd85170e8e 0xea45788a6b028e)) (q (w 0x174c20d86cf01ce 0x265400d8d7b12c2 0x14bc1fa801d0126 0xcc7638a8b148a) (w 0xec6b9845d060e 0xb444f78ff7158e 0x6844de80850006 0x47200dcaa31592))))) (q (q (q (q (w 0x26244ca849517ea 0x53422f85e91162 0x42c0f08aff1936 0x2b1c4438d730036) (w 0x252c183830f0612 0xd0c2d7845d1fee 0x2af4534801d1592 0x624522827f02a2)) (q (w 0x2a8c00182d113de 0x3cb200dc9bd0076 0x22cc02c8aeb1e86 0x3c8447d802303a2) (w 0xc4c31889711d3a 0x6c1a0807b158e 0x291413f89ef0312 0x2af4534801d05a2))) (q (q (w 0xda45518003137a 0x2ad400380130366 0x11543c283be800f 0x9bc13486b30212) (w 0x3f2404b80bd0722 0x640f3805f0bea 0x3b1c77a899500fe 0x64456389530b1e)) (q (w 0x29140d986e5186e 0x1c0cc852b05a2 0x2b043368003137a 0x2652009ca7b156a) (w 0xfa40088187044e 0x6cc06b8fad074e 0x26f429582d1148a 0x96c83d40118006)))) (q (q (q (w 0x25844ca88b101be 0xad47e4818715ce 0x4ec08581e11d3a 0xc4c4f783410022) (w 0x171c1f58079158e 0x4c56482e909f6 0xb4452281b304fe 0x26f400381990a56)) (q (w 0x14ac76f40118006 0xc4c5a490a48027 0x4c85380f1158e 0x7409d80d71f5a) (w 0x26f400181990a56 0x6e2c780f08027 0x1fc1a781e10025 0x7419e8187132a))) (q (q (w 0x2b1c0d982d1148a 0x26f429581990036 0x1d41fe40138006 0x2b1c0b680131592) (w 0x6cc00889ef0036 0xc00381990a56 0x1344ca4011937a 0x2f2406581fb030e)) (q (w 0x63421880e70286 0x28b41c280e91f5a 0x664042836907ea 0xb4452283410a56) (w 0xc003801113de 0x2b0437281b3137a 0x61c3dd401b956a 0x17c45885bf132a)))))) (q (q (q (q (q (w 0x7847788fc915ce 0x20a42c7801b0216 0x6641b486211592 0xb44522834104fe) (w 0xc003801113de 0x6e56081b3137a 0x1f445087231555 0x7840978313056a)) (q (w 0x340078ac70216 0x245458ac10036 0x2ad413f852b0332 0x27bc1688a450682) (w 0x26f400180070022 0x4c56440098366 0x27bc004801f001b 0x1e00180070022))) (q (q (w 0x27bc4ca85af12d1 0xd0c5b84009832a 0x1fc1688995148a 0x3b82007c9bd003a) (w 0x2bfc7a580e301b6 0x16bc22e85ed1a42 0x27bc5228a010312 0x125c55e8a6905a2)) (q (w 0x26f42928a8b14f6 0x2b040d98ac9003a 0x2cc09d40119546 0x2b240088009001e) (w 0x2b040038003137a 0x15a004caa30366 0x1e7c309867b1d4e 0x391414d825c801f)))) (q (q (q (w 0x26540078aab1f6a 0x3aac5b8837704b6 0x22ec1688a450682 0x17b44888b5b1236) (w 0x149454589ef0312 0x244de8003000e 0x2a8c56084970366 0x2912007c01d14f6)) (q (w 0x1fc16889951eca 0x17b448d88bb001e 0x125c00e89ef0312 0x2a8c56081b3137a) (w 0x13140eb400f94f6 0x4606b8fad09d6 0x22ec1688eab1489 0x26f400e85ed1236))) (q (q (w 0x1c0c0be40138312 0x3b42698ac71d2e 0x2a8c00380031516 0x4409d401b86d2) (w 0x26545ad807f032a 0x4c2f682651222 0x3c4f781890036 0xc4de801d0012)) (q (w 0x29ec5608497000e 0x12fa004caa30366 0x2b1c05e83250302 0x2447558f2104b6) (w 0x462d7911e801f 0x265445d8195001d 0xd042f68b711236 0x1e45228fad0312))))) (q (q (q (q (w 0x48c09081e113de 0x125c0d98009023e 0xc4de801d1582 0x3aaa004caa314f6) (w 0x44c45d886f10c2 0xc2448d80e301b6 0x179c6908aff061e 0x2b242d7845d1a1a)) (q (w 0xd040c48abd14d2 0x2f4c0b28ae8801f 0x1bec745880503d2 0x1bc0a78aaa8027) (w 0x2a2c00789ee8037 0x54400e8ac90086 0xb4452281b30006 0x6c122400f937a))) (q (q (w 0x227c4598e9d0226 0x6241a088fb06ee 0x4c56389ef0626 0x67c0018151001e) (w 0x291455181b304fe 0x1c4de800905a2 0x44c12290a48013 0x22844bd82b518f2)) (q (w 0x9fc1a087d30aae 0x3ed452286b50892 0xc4c3c582d11556 0x134c56384f913de) (w 0x2a2c763858901ee 0x14ac53d8151003a 0x26f40048ac10006 0xf9c2e2839e801f)))) (q (q (q (w 0x1423240138f3e 0xfb47e487ff03c2 0x16c00990fd12c2 0x2aac1ab86130cf6) (w 0x66429582d10f3e 0x26f400580030b1e 0x44c15a401b800e 0x18744bd88a91a26)) (q (w 0x8e189834104fe 0x3f24019c0ad0fad 0x171c7538037214e 0x184c33d80231592) (w 0x2914534801d1556 0xda429582d113de 0x26f40018199000e 0x7c440f40238012))) (q (q (w 0x1dd4301801308e2 0x14ac66b83e70b8a 0x41405540138332 0xfb40dd825b0eea) (w 0x3eb409c882503ae 0xb4452280d701d2 0x14ac003879f058e 0x434a021c9bd0006)) (q (w 0x2fcc61980e30226 0x126c0c388251b3e 0x1e44ca80bf04ca 0x29a4021813b09a2) (w 0x9fc00783690c7e 0x6641688a450682 0x19bc0058ac913de 0x16745608a7b0036)))))))) (q (q (q (q (q (q (q (w 0xb1c4b08fc90202 0x6cc2c780130f3e 0x26f4004852b0006 0x29438a4043800e) (w 0x1843ba86650156 0x4e40eb83ed0376 0x2fca026c79f1f5a 0x99424d80e504b2)) (q (w 0x2a404d84db01aa 0x1b40fc81ef132a 0x4ec268817100f2 0x16740218307009a) (w 0xb1c4b08fc90202 0x27bc52283410f3e 0xb4400583631592 0x19bc1b481990a56))) (q (q (w 0x4c5608a7b0036 0x1c00481b30b1e 0x180a00dc9bd0006 0x17c4b080190206) (w 0x4c00d81e11f92 0x1c2c7800b1592 0x26f400181990a56 0x3bca005c0090366)) (q (w 0x8c454900502e6 0xcf430e80db12f6 0x3c560801d0666 0x26f41688a450682) (w 0x2c563831313de 0x7c4332400b8366 0x1c1c1f387750cb6 0xca007c79f19ae)))) (q (q (q (w 0xdc7e4800f214e 0x1c0058ac90b8e 0x26f400181990a56 0x2e00481b306d2) (w 0x27bc00381610019 0x368a004c0090016 0x3b1c089810d2146 0x62456380111e96)) (q (w 0x746998ff708ba 0x120c0018abd14d2 0xf844de852f0832 0xe1a18009000e) (w 0xc55188550aa1 0x10645648a4513de 0x7d412682d10366 0x26f42978335010a))) (q (q (w 0x2b04003800907c2 0x120c08580108007 0x291450081890092 0x6cc01d838f1592) (w 0x14bc00e822f05a2 0x1c00189ef07c2 0x2e55189bd0012 0x215449f802d14d5)) (q (w 0xf84001867f0016 0x1c004852f1b2e 0x544f24003937a 0x2a145448a6f092e) (w 0xc2918001003a 0x260158998800f 0x125c1aa89b7136a 0x27b2005c9ab0002))))) (q (q (q (q (w 0x299c55d8a790056 0x74003800b1566 0x14a44d880030002 0xc01889c10006) (w 0x36d46e590ae800f 0x1d643aa84c91346 0x2d6c49884eb1852 0x244448788bb1152)) (q (w 0x2f9c2f683951236 0x269c00e8fb3134a 0xc00089b5136e 0x2692005c9bb092e) (w 0x2c006cfb31772 0x193c31e400b8006 0x268c19c86e3034a 0xa1c6148c7f1882))) (q (q (w 0x26cc0a28c5f0896 0x26dc4d387e70f2a 0x26ec00089b50cda 0xb4c00188030f7a) (w 0x22ec5ad8adf1262 0x17b448d8911121e 0x26dc00e8fb3134a 0xc00089b50cda)) (q (w 0x2692007c9bb092e 0x24440d58fb3029e 0x26fc11585ed1366 0x44da801d001e) (w 0x3e4dd84970006 0x20406d80e3001a 0x148c2808fa70016 0xa003c0070006)))) (q (q (q (w 0x1c4d540119f66 0x1c29489b0800f 0x6ac14b40078006 0x269400a89988027) (w 0x26ec4e084970022 0x740018001136a 0x1ef426981bc8023 0x38c007833e8033)) (q (w 0x644d6800b01b6 0x1e54401800d0026 0x2e00880070006 0x211442482b706ed) (w 0x17b448d89111176 0x268c5dc8313190a 0x7430b8c2916fa 0x2c4df8497136e))) (q (q (w 0x4294628400d9376 0x25ec6f48c7901ae 0x269416d90590726 0x1ad44d684d31f66) (w 0x26fc00689b305ae 0x744da89bb0016 0x1c00187950002 0x3640182208017)) (q (w 0x40ea005c00b1355 0x41c696400f88ae 0xd1c1e583c30216 0x1b9426987950686) (w 0xd9c0d580888023 0x6200dc9b10f2a 0x6c07a8803001a 0x163c8af400d8002)))))) (q (q (q (q (q (w 0x33446ad89971316 0x268c0c8889312a6 0x1b940d58c291366 0x26b403183671032) (w 0x26c44d289c10176 0x1e547d98001136a 0xc003800b001a 0x660c288f4801b)) (q (w 0x3d7c4c8825501dd 0x4c89c89b10f7a 0x3ecc4dd800d1006 0x1c00187950efa) (w 0xd247f0400d8016 0x18744b78b151332 0x27047d989a50626 0x26ec57d8001136a))) (q (q (w 0x5fc19c8e9c8037 0x42c03b83e51346 0xbdc2e3880d2272 0x44d889a5086e) (w 0x6c7d984d315f6 0x74003800b001a 0x30dc4d1401b8006 0x26d44e0913916fa)) (q (w 0xc0068afb0002 0xe6416d40239376 0x4c7d989b3134a 0x26d44d889ad101a) (w 0x8c4dd87950002 0x740068afb0036 0xf400580070006 0x85c00140078006)))) (q (q (q (w 0xc440254007800e 0x3fc23791348017 0x38cc52d84cb019a 0x14b42698d2b0756) (w 0xc00089b4801b 0x4400689b28037 0x29c1c6400d8a5a 0x387400a8989093a)) (q (w 0x87c4d689b71332 0x87c00e800d134e 0x6c4e080070006 0x364d880030062) (w 0x26d44e08c37137d 0xc018800d0002 0x40e2006c00318a2 0xa9c00640118106))) (q (q (w 0x364dd80070006 0x1c0c89a812709e9 0xc400140158292 0x3eec87980148037) (w 0x1e4c7d9852d043e 0x26ca00ac78109a6 0x35c6748df5035e 0x137c4da89bf0352)) (q (w 0x87c7dd80150002 0x87c87989b10a5a 0x1c947558998802b 0x1420b83c30c92) (w 0x1b9c27783930c72 0x40ec359874f0ea2 0x25ec6e590590f9e 0x22cc450893317d2))))) (q (q (q (q (w 0x42944228cbd18f2 0x1618989a704fe 0x246c4bd8299026d 0xc4c4d38c85059a) (w 0x26641d980591772 0x140430b800501c6 0x43cc4d889b7134e 0x14b410f8fbb137e)) (q (w 0x44da8015135a 0x139463b8886800b 0x351c63c90a5076e 0x24cc4bd896f1b96) (w 0xafc19590591142 0x183c35a82db0f06 0xc4c00289b30cd2 0x26dc4da89bf135a))) (q (q (w 0x14b410f8fbb0002 0x6c00a89a704fe 0xc003800d003a 0x85c4dd800318a2) (w 0xca46df40058006 0x3bcc06090a4800f 0x25ec4508c791a26 0xd0c30e81d30262)) (q (w 0xc4c6d987b104fe 0xae489c8afb1346 0x1dfc30b84d30a46 0x26c400089b5134e) (w 0x244d6400d9cf6 0x27044d8800d0013 0x269c4db89b51356 0x30a006ce7b0002)))) (q (q (q (w 0xd6c4ac900b0d7e 0x260463c8929036e 0x25d41f888e303a6 0x36cc7aa813112f6) (w 0x1874029827f0686 0x2bec4d183130f62 0x148c3c082b92272 0x269c28084e109a6)) (q (w 0x26d4335860f136e 0x26dc4d380090002 0x264d58001136a 0x25bc4d18b1500b9) (w 0x2bec189861d2272 0x244d8852906ce 0x1e5415589c11366 0x14001801d001a))) (q (q (w 0xaac6ca40098036 0x42948006801b 0x9c4cc40079016 0x226c433815b02b2) (w 0x31c14f88b31142 0xc1c04084df132e 0x450407c8f751f72 0x26d44db89a70e32)) (q (w 0x9fc00689ad0002 0x266200ad1391346 0x544df8023808a 0x26d438c91391346) (w 0x5600689ad0002 0x2044cb80191c89 0x3e489c8fb91346 0x8a00cc9ad2282))))))) (q (q (q (q (q (q (w 0x644df8c510e32 0x44da80151366 0x3600689ad1356 0x344d882ab000d) (w 0xc00e801b0012 0x446c4df4007800a 0x267d989a510be 0xd2488e8e4b15a9)) (q (w 0x2c5400489b11332 0x1ec418987cf12de 0x744d289c1137e 0x140038fb310be) (w 0xc7400840098006 0x1540d8808304ee 0x223c68587fb0346 0x7c25b85c705ba))) (q (q (w 0x1a544058fb30f2a 0x3a343b18d290ebe 0x1147e8400d8a5a 0x26d44d289bf135a) (w 0x365400689991362 0x217c34a8fb30012 0xc000801d000e 0xc10b80050e32)) (q (w 0x27ba002c0390007 0x4144ca40078a3a 0x26560825b04ca 0x2bac5718e050f9d) (w 0x366ee8911121e 0x1fba008c60d13dd 0x1ee458a863d1cda 0x6dc0da80d9008e)))) (q (q (q (w 0x419c0ae81571162 0xc4400590e10266 0x2e1a1827f031e 0x27a002c005013d) (w 0x2a6c0d989ef01a6 0x4452240158006 0xc54d8a7b0366 0x464de82d11582)) (q (w 0x35ac183850313dd 0x1048278bb30b2a 0x1c54d40199536 0x6456381b30006) (w 0x4400a89d7000a 0x6cc522827f0006 0x26f416881b30dd2 0x3e8c7b4816e800f))) (q (q (w 0xc1c09e8bb30b2a 0x3a6c7578ac701ee 0xd0408b851d13ae 0x26f44f785a901a6) (w 0xc54d83690bb2 0x13840d98a4504fe 0x2b1a003c007006a 0x34c28e89d70032)) (q (w 0x2a6c002800713de 0x6cc522827f0006 0xba002c1b30dd2 0x29140028a8b2156) (w 0xb440018a9b0366 0x22fc18a4005937a 0x2bac6438831070e 0x244406d80e3022a))))) (q (q (q (q (w 0x6247ec82e51c3e 0x1e01783130ad2 0x275c008c0d313dd 0xc0d98a451536) (w 0x660018024802b 0x1814305844321d9 0x7cc20580088037 0x2aac7da80fc8013)) (q (w 0xc4c83d80090f16 0x22c400d8807158e 0xd044508ae71796 0x3dc00c89ef140e) (w 0x2a6c29b85891b92 0xc0d98ac1148a 0x1455180150332 0xba004ca7b137a))) (q (q (w 0x2400cca8b08b2 0x291454d8abd14f6 0x1472004c0030366 0x43b456380871106) (w 0x6640018a9b078a 0x26f42a0870f07ea 0x2b2200ec0051546 0x203c4c4801d11de)) (q (w 0x27bc50388a71152 0x2a6c54589550216 0xc0028aa3137a 0x416400787ce803b) (w 0x43b47f7855d026a 0x97c56480bd012e 0x41ec68e84b904b6 0x2bac4588989132a)))) (q (q (q (w 0x228457388a9030e 0x27bc50383410a3a 0x21400e802f0626 0x540cc80090a82) (w 0xc54d8a691582 0x6cc0028aa3137a 0x4454d4009948a 0x3e52281b30006)) (q (w 0x347456488110035 0x27bc50388a91312 0x16246e48809158e 0x14dc00789d70332) (w 0x2a8c4de80031536 0x240d98a45000a 0x2af453d8019001f 0x29140d980031536))) (q (q (w 0x6644088a928023 0xcb468e89d71592 0x26240078a8b005e 0x27bc50383411152) (w 0x12dc04281a1071e 0x6cc00480110a82 0x26f40018a9b148a 0x26f416880051546)) (q (w 0x2616a8a48800b 0x12007c2170009 0xc0ce4011a272 0x6600789aa802b) (w 0x1d9c3b58d2b0e09 0xcba00dc77d16d2 0x4035401d843e 0x9610b8f16803f)))))) (q (q (q (q (q (w 0x1488480d30771 0x44001819d16fa 0x6e10f801a8023 0x460088ba3132d) (w 0x6ac0a9826903f9 0x16540bd89f2804f 0xad435990688057 0x27cc4548957161a)) (q (w 0x330c285890111fa 0x9fc306802b0b3a 0x3f7c33683c90b2a 0x1674015402d892e) (w 0xc67ef8e151986 0x1cac371805113bd 0x2c1c4b586b312a6 0x1e443de8803161a))) (q (q (w 0xb4018818913e6 0xf243368fdf092e 0x39fc14a402d8b2a 0x24c467288d10562) (w 0x19b4487891315c6 0x85c1364031892e 0x167401885eb0067 0x125c7ef860d0056)) (q (w 0x16a40154031805a 0x8441a402b8b3a 0x2b3c43e8e85099e 0x244c571854d11a2) (w 0x30c42f5803f121e 0xcc24b866d0792 0x3f7c01680310056 0x358c4cc4021934e)))) (q (q (q (w 0x44e488482171382 0x845938019003a 0x440ce801f005e 0x2df40018657000a) (w 0x3c5a00cc00515f6 0x6740178a8d001e 0x141ae80190006 0x2640b3834a8033)) (q (w 0x18cc0348026803b 0x182c62f90db0982 0x1d9c3b58a511ede 0x52c009816703b6) (w 0x163c00d801d1d72 0x40bc29a8fff1032 0x2bec0128afb12fe 0x4400280030032))) (q (q (w 0xb2459083dc8027 0xb0c5d781c08033 0xb8c4f0401b8cda 0xb8c525401d9332) (w 0xee400240219356 0x946529108804b 0x544002913916fa 0x195c00984e10022)) (q (w 0x262c0c3851c804f 0x2704406830b1332 0x26d42c48535186e 0x67410b8c510002) (w 0x44002800316fa 0x141ae80270026 0x40b4033884c804f 0x72015c4c704fe))))) (q (q (q (q (w 0x15a42638b630b52 0x674010890706da 0x4c00280030cae 0x438d4021804e) (w 0x2b8c4608504805b 0x244448780c11e72 0x46c006836f0922 0x33ec53a8497005a)) (q (w 0x45588065150a 0xc4c01387c9000a 0x67432b80130042 0x1af41c3400d8006) (w 0xa8c5f481b912f2 0xb62b4831304a2 0xc3435e874f1b41 0x2bac49b83870f9e))) (q (q (w 0x19b418988f911fa 0x167c24b8c6b072a 0xc62b484c716c6 0x24c43e7874f03a9) (w 0xfec46788cd15d6 0x386c0188f87007e 0x21dc43f802b005a 0x167c2d28fcf0842)) (q (w 0x31ac5b183950736 0x6404a84c70ad2 0xda433683c9092e 0x278a015c9a70626) (w 0xac53790c5000e 0x4c0108027000a 0xc0ce8657134e 0x1e0c2f7402b801a)))) (q (q (q (w 0x22ac13f902d0476 0xe741cb8a3711ba 0x6c64a83b51c5e 0x141e484970456) (w 0x6430786b5004e 0x6600983690cd2 0x25e448b8f6d13c5 0x645378569070e)) (q (w 0x9c006802b0d6a 0x195c4d380130042 0x2792006c003033a 0x147178a37194a) (w 0x4c013801102a2 0x942d480068023 0xc32b819d0022 0x341fa8b7d134e))) (q (q (w 0x1c00789ba800f 0x9c04a8004800f 0x461168998801b 0xb2200cc2170626) (w 0x9fc00c904312de 0x348aa84c706d2 0x140098b7d002a 0x1e0038005002e)) (q (w 0x9ac0ed81cb03f9 0x57c0388fa5040a 0x3601486531ffe 0x352c0b187010809) (w 0x4e6dd87910f02 0x318a00ac00313cd 0x5e13f829f2176 0x741e48ba722a9))))))))) (q (q (q (q (q (w 0xc0ce836d1026 0x137451f4019800a 0x26d455c89eb05aa 0x85c44e401b8002) (w 0x760028003033a 0x27cc16a8b871491 0x6c1e4801d1382 0x67400c89e7000a)) (q (w 0x244e040198006 0x16745c389988013 0x202c001819d0026 0x13a009c005000e) (w 0x26fc5dc8999024a 0x7c1e491550026 0x85c5be8003033a 0x2792009c0050032))) (q (q (w 0x4c61581eb170e 0x145be801f0792 0x4e2ec8003033a 0x664d580291365) (w 0x344cb401b842e 0x27043d6800b0ece 0x85c40b89b71356 0x1e0400382ab134e)) (q (w 0x27c4565400d800a 0x6745be82af001a 0x14003801b0006 0x5a006c00522aa) (w 0x44408c898918f2 0x640058e59172e 0x269c00389b71382 0xc4c001819d0026)))) (q (q (q (w 0x345be8005042e 0x2e0098b27002a 0x31447fb82d513bd 0x54006800b0012) (w 0x4c0028b2716fa 0x30ac1068e588013 0x3ecc0048a8f149a 0x26001819d000a)) (q (w 0x85c6df87811359 0x1c00282ab0012 0x2662004c013164e 0x1e5c4e089a3174e) (w 0x26d45a090e30792 0x67400082170556 0x14d43c080071042 0x2400280030cae))) (q (q (w 0x3dcc06b87728017 0x20842c38f471d26 0x33fa006c007000a 0xc4c3d886e30262) (w 0x2e340068afb1456 0x12dc1a187670ed6 0x26944e08b410052 0x208410b82ab1356)) (q (w 0x3ecc32b85350f02 0x2c0048005000e 0x195c29a8781075a 0x455400280070012) (w 0x260028095000a 0x1410b89b70021 0x240178b7d0626 0x85c6288003033a))))) (q (q (q (q (w 0xe4c0f2400b800a 0x9ec4ba83371702 0x9f4120861d0786 0x26dc4d386570ad2) (w 0x3ecc4d283131356 0xbc00280070016 0x36001819d0012 0x3fe406d82430429)) (q (w 0x268c8528c6304fe 0x208429f91391846 0x26d426389a7001a 0xc4c4d586950002) (w 0x1c0058fb3134a 0x674004802f000a 0x8c4d1400d8006 0x3a3453991390ad2))) (q (q (w 0x24017800d1382 0x44da8003033a 0x26ac38c8fb3134a 0x26cc3bf80070016) (w 0x353c46e4007800a 0x22848198b5b120a 0x281c49185b30b72 0x9fc12189991c7e)) (q (w 0x131c4d391391346 0xc4c4db8001136a 0xbc0028fb3134a 0x1c001819d0012) (w 0xe5c78001801e 0xc4de8001032d 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h44 h58 h59 h64 h79 h92 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2512983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1050 21),Z4008,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1846,Z2482⟩,⟨⟨Z185,Z3505,Z185,Z185⟩,⟨(R u57 Z1242 57),Z4115,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2009,Z2680⟩,⟨⟨Z504,Z3724,Z504,Z504⟩,(R u85 Z1488 85),Z2170,Z2840⟩,⟨⟨Z779,Z3882,Z779,Z779⟩,(R u92 Z1651 92),Z2362,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3307,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1103 85),(R Z4029 u20 20),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2551⟩,⟨⟨Z308,Z3574,Z308,Z308⟩,⟨(R (R Z1312 u28 28) u58 58),Z4134,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2043,Z2697⟩,⟨⟨Z547,Z3773,Z547,Z547⟩,Z1533,Z2251,Z2869⟩,⟨⟨Z822,(R Z3923 u12 12),Z822,Z822⟩,Z1732,Z2385,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1144 21),Z4059,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z1931,Z2601⟩,⟨⟨(R u1 Z408 1),Z3635,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1373 92),(R Z4162 u60 60),(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2060,Z2771⟩,⟨⟨Z621,Z3799,Z621,Z621⟩,Z1559,Z2267,Z2903⟩,⟨⟨Z927,(R Z3939 u12 12),Z927,Z927⟩,Z1763,Z2409,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z139,Z3445,Z139,Z139⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,(R u37 Z1969 37),Z2644⟩,⟨⟨Z478,Z3668,Z478,Z478⟩,(R u92 Z1438 92),Z2117,Z2804⟩,⟨⟨Z701,Z3837,Z701,Z701⟩,(R Z1600 u79 79),Z2332,(R u121 Z2932 121)⟩,⟨⟨Z972,(R Z3966 u79 79),Z972,Z972⟩,Z1799,Z2450,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1064 85),(R Z4017 u20 20),(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1851,Z2486⟩,⟨⟨Z191,Z3522,Z191,Z191⟩,⟨(R u121 Z1268 121),Z4120,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2019,Z2684⟩,⟨⟨Z510,Z3752,Z510,Z510⟩,Z1501,(R (R Z2194 u44 44) u59 59),Z2850⟩,⟨⟨Z787,Z3886,Z787,Z787⟩,(R u37 (R u1 Z1678 1) 37),Z2368,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3312,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1108 85),(R Z4033 u20 20),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1894 101),(R Z2565 u58 58)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3579,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨(R u92 Z1326 92),Z4142,(R u92 Z1326 92),(R u92 Z1326 92)⟩,Z2047,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z559 u79 79),Z3778,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1544,Z2255,Z2878⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z3927 u12 12),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1751,Z2389,(R u92 Z3096 92)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3337,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1158 85),Z4064,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1935 101),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z437 65),Z3649,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1424 92),(R Z4166 u60 60),(R u92 Z1424 92),(R u92 Z1424 92)⟩,(R u57 Z2070 57),Z2790⟩,⟨⟨Z651,Z3817,Z651,Z651⟩,Z1563,Z2276,Z2909⟩,⟨⟨Z933,Z3945,Z933,Z933⟩,Z1773,Z2416,Z3158⟩⟩,⟨⟨⟨Z173,Z3460,Z173,Z173⟩,⟨Z1214,(R Z4097 u60 60),Z1214,Z1214⟩,(R u37 Z1974 37),Z2648⟩,⟨⟨Z486,Z3703,Z486,Z486⟩,(R u92 Z1442 92),(R (R Z2138 u44 44) u58 58),Z2813⟩,⟨⟨Z712,Z3866,Z712,Z712⟩,Z1606,Z2341,(R u121 Z2936 121)⟩,⟨⟨Z988,(R Z3972 u79 79),Z988,Z988⟩,Z1809,(R Z2459 u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3298,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1073 85),(R Z4021 u20 20),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1865,Z2511⟩,⟨⟨Z284,Z3546,Z284,Z284⟩,⟨Z1282,Z4125,Z1282,Z1282⟩,Z2024,Z2688⟩,⟨⟨Z528,Z3759,Z528,Z528⟩,Z1512,Z2215,Z2854⟩,⟨⟨Z797,Z3908,Z797,Z797⟩,(R u101 (R u65 Z1704 65) 101),Z2372,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1112 85),(R Z4047 u60 60),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2583⟩,⟨⟨Z378,Z3614,Z378,Z378⟩,⟨Z1358,Z4148,Z1358,Z1358⟩,Z2051,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u92 Z597 92),Z3784,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1548,Z2259,(R Z2884 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z3931 u12 12),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1755,Z2394,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1168 85),Z4070,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1939 101),Z2626⟩,⟨⟨(R u65 Z446 65),Z3654,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1428 92),Z2086,Z2794⟩,⟨⟨Z671,Z3825,Z671,Z671⟩,Z1571,(R u101 Z2307 101),(R u57 Z2924 57)⟩,⟨⟨Z954,Z3952,Z954,Z954⟩,Z1783,(R Z2431 u79 79),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z177,Z3469,Z177,Z177⟩,⟨Z1221,Z4104,Z1221,Z1221⟩,(R u101 Z1987 101),(R (R Z2669 u20 20) u60 60)⟩,⟨⟨Z495,Z3712,Z495,Z495⟩,(R u21 Z1452 21),(R (R Z2143 u44 44) u58 58),Z2824⟩,⟨⟨Z723,Z3874,Z723,Z723⟩,Z1620,Z2348,(R u121 Z2940 121)⟩,⟨⟨(R u92 Z1024 92),(R Z3979 u79 79),(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1814,Z2464,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3302,Z35,Z35⟩,⟨(R u21 Z1079 21),(R Z4025 u20 20),(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1869,Z2542⟩,⟨⟨Z291,Z3568,Z291,Z291⟩,⟨Z1296,Z4129,Z1296,Z1296⟩,Z2029,Z2692⟩,⟨⟨Z532,Z3763,Z532,Z532⟩,Z1518,Z2220,Z2859⟩,⟨⟨Z816,(R (R Z3919 u12 12) u79 79),Z816,Z816⟩,Z1726,Z2379,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1132 21),Z4055,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u37 Z1909 37),Z2590⟩,⟨⟨Z403,Z3618,Z403,Z403⟩,⟨(R (R Z1366 u28 28) u59 59),Z4153,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,Z2055,Z2766⟩,⟨⟨(R u92 Z605 92),Z3791,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1553,Z2263,Z2893⟩,⟨⟨(R Z906 u20 20),(R Z3935 u12 12),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1759,Z2400,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,Z4077,Z1180,Z1180⟩,(R u37 Z1959 37),Z2639⟩,⟨⟨Z465,Z3661,Z465,Z465⟩,(R u92 Z1434 92),(R u121 Z2102 121),Z2798⟩,⟨⟨Z694,Z3830,Z694,Z694⟩,Z1586,(R u101 Z2317 101),(R u57 Z2928 57)⟩,⟨⟨Z967,Z3959,Z967,Z967⟩,Z1791,Z2435,Z3198⟩⟩,⟨⟨⟨Z181,Z3495,Z181,Z181⟩,⟨Z1229,Z4110,Z1229,Z1229⟩,(R u101 Z1997 101),Z2676⟩,⟨⟨Z499,Z3718,Z499,Z499⟩,(R u85 Z1478 85),Z2166,Z2832⟩,⟨⟨Z747,Z3878,Z747,Z747⟩,(R Z1630 u64 64),Z2356,(R u121 Z2944 121)⟩,⟨⟨(R u92 Z1032 92),Z3992,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R Z1842 u44 44),Z2471,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3291,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4011 u60 60),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1848,Z2483⟩,⟨⟨Z186,Z3517,Z186,Z186⟩,⟨(R u57 Z1245 57),Z4116,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2011,Z2681⟩,⟨⟨Z505,Z3742,Z505,Z505⟩,(R u85 Z1490 85),Z2183,Z2841⟩,⟨⟨Z780,Z3883,Z780,Z780⟩,(R u37 (R u1 Z1666 1) 37),Z2365,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3308,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1104 85),(R Z4030 u20 20),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1889 101),Z2560⟩,⟨⟨Z309,Z3575,Z309,Z309⟩,⟨(R Z1313 u58 58),(R Z4138 u60 60),(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2044,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z548,Z3774,Z548,Z548⟩,Z1536,Z2252,Z2871⟩,⟨⟨(R Z824 u79 79),(R Z3924 u12 12),(R Z824 u79 79),(R Z824 u79 79)⟩,Z1735,Z2386,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1145 21),Z4061,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u101 Z1932 101),Z2604⟩,⟨⟨(R u1 Z415 1),Z3637,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1375 92),Z4163,(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2061,Z2776⟩,⟨⟨Z622,Z3800,Z622,Z622⟩,Z1560,Z2268,Z2906⟩,⟨⟨Z929,(R Z3940 u79 79),Z929,Z929⟩,Z1765,Z2411,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z141,Z3447,Z141,Z141⟩,⟨Z1197,Z4089,Z1197,Z1197⟩,(R u37 Z1970 37),Z2645⟩,⟨⟨Z479,Z3670,Z479,Z479⟩,(R u92 Z1439 92),Z2124,Z2806⟩,⟨⟨Z702,Z3841,Z702,Z702⟩,(R Z1602 u79 79),Z2335,(R u121 Z2933 121)⟩,⟨⟨Z980,(R Z3969 u79 79),Z980,Z980⟩,Z1800,(R (R Z2456 u44 44) u64 64),Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3295,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1066 85),(R Z4018 u20 20),(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1855,Z2487⟩,⟨⟨Z258,Z3524,Z258,Z258⟩,⟨(R u121 Z1271 121),(R Z4121 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2020,Z2685⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,Z1504,(R (R Z2195 u44 44) u59 59),Z2851⟩,⟨⟨Z791,(R Z3895 u12 12),Z791,Z791⟩,(R u101 (R u65 Z1692 65) 101),Z2369,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3314,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1109 85),Z4034,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1895 101),(R Z2567 u58 58)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3591,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,⟨(R u92 Z1328 92),(R Z4145 u60 60),(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2048,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z562,Z3780,Z562,Z562⟩,Z1545,Z2256,(R Z2880 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z3928 u12 12),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1752,Z2390,(R u92 Z3097 92)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1159 85),Z4067,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1936 101),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z440 65),Z3651,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1425 92),Z4167,(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R u57 Z2074 57),Z2791⟩,⟨⟨Z654,Z3820,Z654,Z654⟩,Z1565,(R u37 Z2278 37),Z2910⟩,⟨⟨Z934,Z3946,Z934,Z934⟩,Z1774,Z2420,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z174,Z3463,Z174,Z174⟩,⟨Z1215,(R Z4098 u60 60),Z1215,Z1215⟩,Z1983,Z2650⟩,⟨⟨Z488,Z3707,Z488,Z488⟩,(R u92 Z1443 92),(R (R Z2140 u44 44) u58 58),Z2814⟩,⟨⟨Z713,Z3868,Z713,Z713⟩,Z1608,Z2342,(R u121 Z2937 121)⟩,⟨⟨(R u92 Z1017 92),(R Z3974 u79 79),(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1810,(R (R Z2460 u44 44) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3299,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4022 u20 20),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1866,(R u121 Z2516 121)⟩,⟨⟨Z285,Z3563,Z285,Z285⟩,⟨Z1288,Z4126,Z1288,Z1288⟩,Z2025,Z2689⟩,⟨⟨Z529,Z3760,Z529,Z529⟩,Z1513,Z2217,Z2855⟩,⟨⟨(R Z799 u12 12),Z3911,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1712,Z2373,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z4050,Z1129,Z1129⟩,Z1905,Z2586⟩,⟨⟨Z400,Z3615,Z400,Z400⟩,⟨(R (R Z1363 u28 28) u59 59),Z4150,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,Z2052,Z2753⟩,⟨⟨(R u92 Z599 92),Z3786,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1549,Z2260,(R Z2885 u64 64)⟩,⟨⟨Z883,(R Z3932 u12 12),Z883,Z883⟩,Z1756,Z2395,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1169 85),Z4072,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z1941 101),Z2630⟩,⟨⟨(R u65 Z449 65),Z3656,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1429 92),(R u121 Z2093 121),Z2795⟩,⟨⟨Z678,Z3826,Z678,Z678⟩,Z1572,(R u101 Z2310 101),(R u57 Z2925 57)⟩,⟨⟨Z956,Z3953,Z956,Z956⟩,Z1785,(R Z2432 u79 79),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z178,Z3471,Z178,Z178⟩,⟨Z1223,Z4105,Z1223,Z1223⟩,(R u101 Z1988 101),(R (R Z2672 u20 20) u60 60)⟩,⟨⟨Z496,Z3713,Z496,Z496⟩,(R u21 Z1461 21),Z2161,Z2826⟩,⟨⟨Z731,Z3875,Z731,Z731⟩,(R Z1627 u28 28),Z2349,(R u121 Z2941 121)⟩,⟨⟨(R u92 Z1026 92),(R Z3980 u79 79),(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1817,Z2465,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3303,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1080 21),(R Z4026 u20 20),(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1870,Z2545⟩,⟨⟨Z293,Z3569,Z293,Z293⟩,⟨Z1305,(R Z4130 u60 60),Z1305,Z1305⟩,Z2030,Z2693⟩,⟨⟨(R Z533 u12 12),Z3764,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1519,Z2221,Z2862⟩,⟨⟨Z818,(R Z3920 u12 12),Z818,Z818⟩,Z1727,Z2380,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z87,Z3322,Z87,Z87⟩,⟨(R u21 Z1133 21),Z4056,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1910 37),Z2591⟩,⟨⟨Z404,Z3619,Z404,Z404⟩,⟨(R Z1367 u59 59),Z4154,(R Z1367 u59 59),(R Z1367 u59 59)⟩,Z2056,Z2767⟩,⟨⟨Z613,Z3792,Z613,Z613⟩,Z1554,Z2264,Z2897⟩,⟨⟨Z922,(R Z3936 u12 12),Z922,Z922⟩,Z1760,Z2401,Z3129⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1182,Z4078,Z1182,Z1182⟩,(R u37 Z1960 37),Z2641⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,(R u92 Z1435 92),(R u121 Z2106 121),Z2799⟩,⟨⟨Z697,Z3832,Z697,Z697⟩,Z1588,Z2325,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z968,Z3960,Z968,Z968⟩,Z1796,Z2437,Z3205⟩⟩,⟨⟨⟨Z182,Z3496,Z182,Z182⟩,⟨Z1230,(R Z4111 u60 60),Z1230,Z1230⟩,(R u101 Z1998 101),Z2677⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,(R u85 Z1481 85),Z2167,Z2837⟩,⟨⟨Z748,Z3879,Z748,Z748⟩,(R (R Z1631 u28 28) u64 64),Z2358,(R u121 Z2945 121)⟩,⟨⟨(R u92 Z1033 92),Z3996,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R Z1843 u44 44),Z2474,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1060 85),(R Z4012 u60 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1849,Z2484⟩,⟨⟨Z187,Z3519,Z187,Z187⟩,⟨(R u57 Z1248 57),Z4117,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2016,Z2682⟩,⟨⟨Z506,Z3746,Z506,Z506⟩,Z1496,(R (R Z2191 u44 44) u59 59),Z2842⟩,⟨⟨Z781,Z3884,Z781,Z781⟩,(R u37 (R u1 Z1672 1) 37),Z2366,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3309,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1106 85),(R (R Z4031 u20 20) u60 60),(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1890 101),(R Z2562 u58 58)⟩,⟨⟨Z332,Z3577,Z332,Z332⟩,⟨(R (R Z1314 u28 28) u58 58),Z4139,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,Z2045,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,Z1541,Z2253,Z2872⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z3925 u12 12),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1749,Z2387,(R u92 Z3088 92)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3331,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1156 85),(R Z4062 u60 60),(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1933 101),Z2610⟩,⟨⟨(R u1 Z417 1),Z3644,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1384,Z4164,Z1384,Z1384⟩,Z2064,Z2777⟩,⟨⟨(R Z643 u5 5),Z3810,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1561,Z2269,Z2907⟩,⟨⟨Z930,(R Z3943 u20 20),Z930,Z930⟩,Z1770,Z2413,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3449,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1202,Z4090,Z1202,Z1202⟩,(R u37 Z1971 37),Z2646⟩,⟨⟨(R Z480 u12 12),Z3672,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1440 92),Z2126,Z2811⟩,⟨⟨Z708,Z3854,Z708,Z708⟩,(R Z1603 u79 79),Z2339,(R u121 Z2934 121)⟩,⟨⟨Z981,(R Z3970 u79 79),Z981,Z981⟩,Z1801,(R Z2457 u44 44),Z3210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1068 85),(R Z4019 u20 20),(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1856,Z2488⟩,⟨⟨Z261,Z3525,Z261,Z261⟩,⟨(R u121 Z1274 121),Z4122,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2022,Z2686⟩,⟨⟨Z524,Z3757,Z524,Z524⟩,Z1507,(R Z2196 u59 59),Z2852⟩,⟨⟨Z792,(R Z3900 u20 20),Z792,Z792⟩,(R u101 (R u65 Z1698 65) 101),Z2370,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3315,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1110 85),Z4043,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1896 101),Z2568⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3602,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨Z1339,Z4146,Z1339,Z1339⟩,Z2049,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z563 u79 79),Z3782,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1546,Z2257,(R Z2881 u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z3929 u12 12),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1753,Z2391,Z3099⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3341,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1166 85),Z4068,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1937 101),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z441 65),Z3652,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1426 92),(R u57 Z2076 57),Z2792⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z3823,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1566,(R u37 Z2287 37),Z2911⟩,⟨⟨Z936,Z3950,Z936,Z936⟩,Z1775,Z2425,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z175,Z3465,Z175,Z175⟩,⟨Z1217,Z4100,Z1217,Z1217⟩,(R u101 Z1985 101),Z2653⟩,⟨⟨Z489,Z3708,Z489,Z489⟩,(R u92 Z1445 92),(R (R Z2141 u44 44) u58 58),Z2815⟩,⟨⟨Z719,Z3870,Z719,Z719⟩,Z1609,Z2345,(R u121 Z2938 121)⟩,⟨⟨(R u92 Z1020 92),(R Z3977 u79 79),(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1811,(R (R Z2461 u44 44) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3300,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1077 21),(R Z4023 u20 20),(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1867,Z2537⟩,⟨⟨Z287,Z3564,Z287,Z287⟩,⟨Z1293,Z4127,Z1293,Z1293⟩,Z2026,Z2690⟩,⟨⟨Z530,Z3761,Z530,Z530⟩,Z1515,Z2218,Z2856⟩,⟨⟨Z814,(R Z3915 u60 60),Z814,Z814⟩,Z1723,Z2374,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1130 21),Z4053,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1907 37),Z2588⟩,⟨⟨Z401,Z3616,Z401,Z401⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z4151 u60 60),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z2053,Z2764⟩,⟨⟨(R u92 Z601 92),Z3787,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1550,Z2261,Z2887⟩,⟨⟨Z901,(R Z3933 u12 12),Z901,Z901⟩,Z1757,Z2398,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1170 85),Z4073,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1957,Z2632⟩,⟨⟨Z455,Z3658,Z455,Z455⟩,(R u92 Z1430 92),(R u121 Z2096 121),Z2796⟩,⟨⟨Z684,Z3827,Z684,Z684⟩,Z1573,(R u101 Z2313 101),(R u57 Z2926 57)⟩,⟨⟨(R Z957 u20 20),Z3954,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1787,(R Z2433 u79 79),Z3186⟩⟩,⟨⟨⟨Z179,Z3488,Z179,Z179⟩,⟨Z1226,Z4107,Z1226,Z1226⟩,(R u101 Z1995 101),Z2674⟩,⟨⟨Z497,Z3715,Z497,Z497⟩,Z1470,Z2164,Z2829⟩,⟨⟨Z736,Z3876,Z736,Z736⟩,(R (R Z1628 u28 28) u64 64),Z2353,(R u121 Z2942 121)⟩,⟨⟨(R u92 Z1029 92),(R Z3981 u20 20),(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1818,Z2469,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3304,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1083 21),(R Z4027 u20 20),(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1873 37),Z2547⟩,⟨⟨(R Z298 u69 69),Z3570,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1310 u28 28) u58 58),Z4131,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,Z2031,Z2695⟩,⟨⟨(R Z534 u12 12),Z3767,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1525,Z2222,Z2863⟩,⟨⟨Z819,(R Z3921 u12 12),Z819,Z819⟩,Z1728,Z2382,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R u21 Z1140 21),Z4057,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1911 37),Z2593⟩,⟨⟨Z405,Z3620,Z405,Z405⟩,⟨(R u92 Z1369 92),(R Z4156 u60 60),(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2057,Z2768⟩,⟨⟨Z618,Z3794,Z618,Z618⟩,Z1557,Z2265,Z2899⟩,⟨⟨Z924,(R (R Z3937 u12 12) u60 60),Z924,Z924⟩,Z1761,Z2402,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3424,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,Z4079,Z1190,Z1190⟩,(R u37 Z1961 37),Z2642⟩,⟨⟨Z476,Z3665,Z476,Z476⟩,(R u92 Z1436 92),(R u121 Z2109 121),Z2802⟩,⟨⟨Z698,Z3833,Z698,Z698⟩,Z1592,Z2329,(R u121 Z2930 121)⟩,⟨⟨Z969,(R (R Z3963 u20 20) u79 79),Z969,Z969⟩,Z1797,Z2439,Z3206⟩⟩,⟨⟨⟨Z183,Z3500,Z183,Z183⟩,⟨Z1235,Z4113,Z1235,Z1235⟩,(R u101 Z1999 101),Z2678⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,(R u85 Z1484 85),Z2168,Z2838⟩,⟨⟨Z749,Z3880,Z749,Z749⟩,(R (R Z1632 u28 28) u64 64),Z2359,(R u121 Z2973 121)⟩,⟨⟨Z1038,Z3998,Z1038,Z1038⟩,(R Z1844 u44 44),Z2476,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3293,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1062 85),Z4014,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1850,Z2485⟩,⟨⟨Z188,Z3521,Z188,Z188⟩,⟨(R u57 Z1251 57),Z4119,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2017,Z2683⟩,⟨⟨Z509,Z3749,Z509,Z509⟩,Z1500,(R (R Z2193 u44 44) u59 59),Z2849⟩,⟨⟨Z785,Z3885,Z785,Z785⟩,(R u37 (R u1 Z1677 1) 37),Z2367,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3310,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1107 85),(R Z4032 u20 20),(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1891 101),(R Z2563 u58 58)⟩,⟨⟨Z333,Z3578,Z333,Z333⟩,⟨(R u92 Z1325 92),Z4140,(R u92 Z1325 92),(R u92 Z1325 92)⟩,Z2046,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z558,Z3776,Z558,Z558⟩,Z1542,Z2254,Z2875⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z3926 u12 12),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1750,Z2388,(R u92 Z3091 92)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1157 85),Z4063,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1934 101),Z2613⟩,⟨⟨(R u65 Z434 65),Z3645,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z4165 u60 60),Z1393,Z1393⟩,(R u57 Z2067 57),Z2778⟩,⟨⟨Z650,Z3816,Z650,Z650⟩,Z1562,Z2271,Z2908⟩,⟨⟨Z932,Z3944,Z932,Z932⟩,Z1771,Z2414,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3456,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1205 u20 20),Z4095,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u37 Z1972 37),Z2647⟩,⟨⟨(R Z481 u12 12),Z3680,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 Z1441 92),Z2135,Z2812⟩,⟨⟨Z709,Z3861,Z709,Z709⟩,(R Z1604 u79 79),Z2340,(R u121 Z2935 121)⟩,⟨⟨Z983,(R Z3971 u79 79),Z983,Z983⟩,Z1808,(R (R Z2458 u44 44) u64 64),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1069 85),(R Z4020 u20 20),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1860,(R u57 Z2490 57)⟩,⟨⟨Z262,Z3545,Z262,Z262⟩,⟨(R u121 Z1280 121),Z4123,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2023,Z2687⟩,⟨⟨Z525,Z3758,Z525,Z525⟩,Z1511,Z2201,Z2853⟩,⟨⟨Z793,Z3902,Z793,Z793⟩,(R u101 (R u65 Z1703 65) 101),Z2371,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1111 85),Z4044,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1898 101),Z2579⟩,⟨⟨Z377,Z3613,Z377,Z377⟩,⟨Z1341,Z4147,Z1341,Z1341⟩,Z2050,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u92 Z594 92),Z3783,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1547,Z2258,(R Z2883 u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z3930 u12 12),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1754,Z2392,Z3105⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1167 85),Z4069,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1938 101),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z443 65),Z3653,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1427 92),(R u57 Z2080 57),Z2793⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z3824,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1569,(R u101 Z2304 101),(R u57 Z2923 57)⟩,⟨⟨Z953,Z3951,Z953,Z953⟩,Z1782,(R Z2430 u79 79),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z176,Z3467,Z176,Z176⟩,⟨Z1220,Z4103,Z1220,Z1220⟩,(R u101 Z1986 101),Z2659⟩,⟨⟨Z492,Z3710,Z492,Z492⟩,(R u21 Z1449 21),(R Z2142 u58 58),Z2823⟩,⟨⟨Z722,Z3873,Z722,Z722⟩,Z1614,Z2346,(R u121 Z2939 121)⟩,⟨⟨(R u92 Z1023 92),(R (R Z3978 u60 60) u79 79),(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1813,Z2462,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3301,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1078 21),(R Z4024 u20 20),(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1868,Z2541⟩,⟨⟨Z288,Z3566,Z288,Z288⟩,⟨Z1294,Z4128,Z1294,Z1294⟩,Z2028,Z2691⟩,⟨⟨Z531,Z3762,Z531,Z531⟩,Z1516,Z2219,Z2858⟩,⟨⟨Z815,(R Z3918 u12 12),Z815,Z815⟩,Z1724,Z2375,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1131 21),Z4054,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1908 37),Z2589⟩,⟨⟨Z402,Z3617,Z402,Z402⟩,⟨(R (R Z1365 u28 28) u59 59),Z4152,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,Z2054,Z2765⟩,⟨⟨(R u92 Z603 92),Z3789,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1552,Z2262,Z2888⟩,⟨⟨Z903,(R Z3934 u12 12),Z903,Z903⟩,Z1758,Z2399,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1171 85),(R Z4076 u60 60),(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z1958,Z2636⟩,⟨⟨Z459,Z3660,Z459,Z459⟩,(R u92 Z1433 92),(R u121 Z2100 121),Z2797⟩,⟨⟨Z690,Z3829,Z690,Z690⟩,Z1583,(R u101 Z2316 101),(R u57 Z2927 57)⟩,⟨⟨(R Z959 u20 20),(R Z3958 u60 60),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1788,(R Z2434 u79 79),Z3187⟩⟩,⟨⟨⟨Z180,Z3491,Z180,Z180⟩,⟨Z1227,Z4108,Z1227,Z1227⟩,(R u101 Z1996 101),Z2675⟩,⟨⟨Z498,Z3716,Z498,Z498⟩,(R u85 Z1475 85),Z2165,Z2830⟩,⟨⟨Z742,Z3877,Z742,Z742⟩,(R (R Z1629 u28 28) u64 64),Z2354,(R u121 Z2943 121)⟩,⟨⟨(R u92 Z1030 92),(R Z3982 u20 20),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R Z1839 u44 44),Z2470,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1085 21),(R Z4028 u20 20),(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1879 37),Z2548⟩,⟨⟨Z300,Z3572,Z300,Z300⟩,⟨(R (R Z1311 u28 28) u58 58),Z4132,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,Z2042,Z2696⟩,⟨⟨Z542,Z3769,Z542,Z542⟩,Z1530,Z2250,Z2866⟩,⟨⟨Z821,(R (R Z3922 u12 12) u20 20),Z821,Z821⟩,Z1729,Z2383,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1142 21),Z4058,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1913 37),Z2594⟩,⟨⟨Z406,Z3632,Z406,Z406⟩,⟨(R u92 Z1372 92),(R Z4157 u60 60),(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2058,Z2770⟩,⟨⟨Z619,Z3795,Z619,Z619⟩,Z1558,Z2266,Z2901⟩,⟨⟨Z925,(R Z3938 u12 12),Z925,Z925⟩,Z1762,Z2406,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3427,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z4082,Z1191,Z1191⟩,(R u37 Z1962 37),Z2643⟩,⟨⟨Z477,Z3666,Z477,Z477⟩,(R u92 Z1437 92),Z2112,Z2803⟩,⟨⟨Z700,Z3835,Z700,Z700⟩,Z1597,Z2330,(R u121 Z2931 121)⟩,⟨⟨Z971,(R Z3965 u79 79),Z971,Z971⟩,Z1798,Z2444,Z3207⟩⟩,⟨⟨⟨Z184,Z3501,Z184,Z184⟩,⟨(R u57 Z1239 57),Z4114,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u101 Z2000 101),Z2679⟩,⟨⟨Z503,Z3722,Z503,Z503⟩,(R u85 Z1487 85),Z2169,Z2839⟩,⟨⟨Z777,Z3881,Z777,Z777⟩,(R u92 Z1644 92),Z2361,(R u121 Z2974 121)⟩,⟨⟨(R u21 Z1044 21),Z4004,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1845,Z2477,Z3262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
