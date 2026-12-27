import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115557073053) (lf 136904835915977) (lf 116558836432926)) (node (lf 46732801122323) (lf 44535120453701) (lf 1876149) (lf 46732801122323)) (node (lf 1318945) (lf 5839151123) (lf 3309863) (lf 1318945)) (node (lf 11879702695) (lf 52232909938719) (lf 3457393) (lf 11879702695))) (node (node (lf 13221601413) (lf 140200686117039) (lf 68727060930605) (lf 1884262)) (node (lf 117108257235077) (lf 1794255) (lf 69827243663423) (lf 117108257235077)) (node (lf 106113677861009) (lf 122060220711062) (lf 3227973) (lf 106113677861009)) (node (lf 12953460911) (lf 140202699579599) (lf 3416479) (lf 12953460911))) (node (node (lf 13356032135) (lf 55531042054213) (lf 13503584176538181550126) (lf 117661166649416)) (node (lf 711652314142883974) (lf 5302181903) (lf 141304224751809) (lf 711652314142883974)) (node (lf 11879637129) (lf 136904298930329) (lf 3391829) (lf 11879637129)) (node (lf 3557072917) (lf 13134568226422340206660) (lf 131951059927056) (lf 3557072917))) (node (node (lf 918828892453707908) (lf 47833655336967) (lf 9445818464107210014896) (lf 136353804124246)) (node (lf 1286173) (lf 53331750363153) (lf 3350935) (lf 1286173)) (node (lf 7315365933) (lf 8389402653) (lf 3514795) (lf 7315365933)) (node (lf 68723570860085) (lf 130857387475110) (lf 86871887822876) (lf 68723570860085)))) (node (node (node (lf 1106053) (lf 139100905906333) (lf 16175145189) (lf 109963242962996)) (node (lf 46731190509573) (lf 12101532530700077023240) (lf 140754200363224) (lf 46731190509573)) (node (lf 88521357631641) (lf 5704818709) (lf 3309867) (lf 88521357631641)) (node (lf 11745419407) (lf 105784551419033653416149022) (lf 3252619) (lf 11745419407))) (node (node (lf 1105927) (lf 1581121) (lf 132507057823917) (lf 2080894)) (node (lf 7822230220957683957892) (lf 630853) (lf 1720444884026638398) (lf 7822230220957683957892)) (node (lf 55528894341157) (lf 123709622509721) (lf 3424585) (lf 55528894341157)) (node (lf 12953460909) (lf 6510223393) (lf 3539325) (lf 12953460909))) (node (node (lf 9739988966106397196292) (lf 11953940561512800755716) (lf 1144046262788341934) (lf 131954818023496)) (node (lf 7969714099905612644488) (lf 14027448519) (lf 141303956250849) (lf 7969714099905612644488)) (node (lf 127554490237064) (lf 9150562459341049888920) (lf 3359063) (lf 127554490237064)) (node (lf 4362510361) (lf 1062977070777794724) (lf 1245208) (lf 4362510361))) (node (node (lf 44533509398543) (lf 12027736550504854511622) (lf 1007699) (lf 136354475212896)) (node (lf 720662262378037388) (lf 123709085573321) (lf 3178773) (lf 720662262378037388)) (node (lf 12684992677) (lf 8389238813) (lf 3424613) (lf 12684992677)) (node (lf 35738221912093) (lf 57731273498697) (lf 109961632350236) (lf 35738221912093)))) (node (node (node (lf 1089541) (lf 69823350956079) (lf 136905372803273) (lf 126455917625396)) (node (lf 86321931657363) (lf 128106595147913) (lf 8523833403) (lf 86321931657363)) (node (lf 106113677910169) (lf 1540282755446358086) (lf 3522869) (lf 106113677910169)) (node (lf 16040452239) (lf 123710025195679) (lf 3449251) (lf 16040452239))) (node (node (lf 4764917767) (lf 141300197744829) (lf 1957999) (lf 123158187999296)) (node (lf 47830836371463) (lf 15906513101) (lf 141304359002361) (lf 47830836371463)) (node (lf 15369347237) (lf 123709622493385) (lf 3244363) (lf 15369347237)) (node (lf 16174817457) (lf 1153045214564909216) (lf 3441023) (lf 16174817457))) (node (node (lf 10268778629) (lf 117111747289221) (lf 62129722695729) (lf 125358553464916)) (node (lf 972865490711117960) (lf 13893165199) (lf 9482770506747171700960) (lf 972865490711117960)) (node (lf 1433773) (lf 8389402715) (lf 3490135) (lf 1433773)) (node (lf 4228358203) (lf 13208364209916567371814) (lf 117657945423896) (lf 4228358203))) (node (node (lf 1543675923) (lf 127007083520135) (lf 2072825) (lf 131956697071716)) (node (lf 34636831121431) (lf 132506252353741) (lf 3277079) (lf 34636831121431)) (node (lf 15906218125) (lf 1826911) (lf 3424615) (lf 15906218125)) (node (lf 106115557187765) (lf 66528037642341) (lf 126454307012636) (lf 106115557187765)))) (node (node (node (lf 4630814725) (lf 11732417495893935505438) (lf 68727060930661) (lf 1736788)) (node (lf 86321931657349) (lf 8560262142083443753096) (lf 1711436586065690684) (lf 86321931657349)) (node (lf 123705863938201) (lf 122060287959238) (lf 3350935) (lf 123705863938201)) (node (lf 35737416605713) (lf 140202833862863) (lf 3187075) (lf 35737416605713))) (node (node (lf 13355786375) (lf 1153027620231053472) (lf 69826572574767) (lf 136352327729216)) (node (lf 87421443301511) (lf 5436465223) (lf 141304358904033) (lf 87421443301511)) (node (lf 1026919682631049348) (lf 119311307448473) (lf 3359055) (lf 1026919682631049348)) (node (lf 1378133375302656018) (lf 6913040483) (lf 1179664) (lf 1378133375302656018))) (node (node (lf 13490135177) (lf 1630279) (lf 13577312605488242360368) (lf 138552693194836)) (node (lf 102815008792731) (lf 62128917192783) (lf 3227907) (lf 102815008792731)) (node (lf 3288703013) (lf 6510256205) (lf 3211615) (lf 3288703013)) (node (lf 12685107355) (lf 130857454854310) (lf 131951596797976) (lf 12685107355))) (node (node (lf 10403094675) (lf 127008023044231) (lf 2072805) (lf 138554572243056)) (node (lf 8191075032088930599054) (lf 8855446076609906933904) (lf 3522847) (lf 8191075032088930599054)) (node (lf 7449485359) (lf 53332690001951) (lf 3309935) (lf 7449485359)) (node (lf 139100906021021) (lf 128108608659657) (lf 139648446742556) (lf 139100906021021))))) (node (node (node (node (lf 155653) (lf 139101174472877) (lf 16712016103) (lf 123155906297886)) (node (lf 46731190542357) (lf 12101532530700077023300) (lf 1745077) (lf 46731190542357)) (node (lf 35736342749213) (lf 1744981) (lf 3326247) (lf 35736342749213)) (node (lf 12819243183) (lf 69825364418639) (lf 3482023) (lf 12819243183))) (node (node (lf 11074183301) (lf 140200686117023) (lf 68726792429613) (lf 1966192)) (node (lf 117110136316053) (lf 14631420108) (lf 1720444884832075870) (lf 117110136316053)) (node (lf 123705863905425) (lf 119311441764505) (lf 3211591) (lf 123705863905425)) (node (lf 16174686383) (lf 1843297) (lf 3441021) (lf 16174686383))) (node (node (lf 1122313) (lf 46734143692805) (lf 140203907735783) (lf 123158724870216)) (node (lf 963857191810515078) (lf 7449862223) (lf 141304224686305) (lf 963857191810515078)) (node (lf 11879620745) (lf 136903761928345) (lf 3424597) (lf 11879620745)) (node (lf 33538661720085) (lf 13134568226422340206628) (lf 85772107743256) (lf 33538661720085))) (node (node (lf 96217938911367) (lf 56630687948871) (lf 9445818464106941382832) (lf 125359358771296)) (node (lf 88521223397525) (lf 62127843385361) (lf 3547567) (lf 88521223397525)) (node (lf 11879686309) (lf 8389304397) (lf 3309923) (lf 11879686309)) (node (lf 68723570860061) (lf 1908841) (lf 98966515908636) (lf 68723570860061)))) (node (node (node (lf 1204357) (lf 9298010295745849426076) (lf 136904835899593) (lf 117659824472116)) (node (lf 46732801187861) (lf 12101532530700077006856) (lf 8523849851) (lf 46732801187861)) (node (lf 88521357631633) (lf 1531270608053633044) (lf 3326251) (lf 88521357631633)) (node (lf 16040452263) (lf 105785658228184424664121374) (lf 3375481) (lf 16040452263))) (node (node (lf 1543577607) (lf 35738356260913) (lf 1080994217999302828) (lf 109964048269376)) (node (lf 1237015) (lf 7315497029) (lf 140754603065566) (lf 1237015)) (node (lf 55528894275589) (lf 136903762043081) (lf 3490121) (lf 55528894275589)) (node (lf 106114751766673) (lf 1585320401457250336) (lf 3359103) (lf 106114751766673))) (node (node (lf 84122371432583) (lf 11953940565911115702276) (lf 1080995317645164718) (lf 136352864600136)) (node (lf 972865490711134356) (lf 16040730831) (lf 141303956250817) (lf 972865490711134356)) (node (lf 127555161342088) (lf 778331) (lf 3408215) (lf 127555161342088)) (node (lf 8120705077) (lf 1892455) (lf 105563317338136) (lf 8120705077))) (node (node (lf 6493974569610265067656) (lf 127007486189767) (lf 1007667) (lf 138553498501216)) (node (lf 846764701413228692) (lf 132506252353743) (lf 3326229) (lf 846764701413228692)) (node (lf 15906218149) (lf 12839366270349736509468) (lf 3457381) (lf 15906218149)) (node (lf 68723570810925) (lf 66528037642343) (lf 116558702215196) (lf 68723570810925)))) (node (node (node (lf 1409359877) (lf 69823350956063) (lf 16712081641) (lf 131953475846196)) (node (lf 99516071190675) (lf 8560262142083443769540) (lf 2072701) (lf 99516071190675)) (node (lf 123705863954585) (lf 1540282755446358038) (lf 3522875) (lf 123705863954585)) (node (lf 8781505959783715618958) (lf 123710025162959) (lf 3473785) (lf 8781505959783715618958))) (node (node (lf 4765048839) (lf 869299194305052832) (lf 69826572574823) (lf 125357211287616)) (node (lf 10256524826167014998022) (lf 13758931085) (lf 141304359002305) (lf 10256524826167014998022)) (node (lf 12148056197) (lf 136904298930389) (lf 3260747) (lf 12148056197)) (node (lf 16174686353) (lf 1153045214564843680) (lf 3473791) (lf 16174686353))) (node (node (lf 110511187370117) (lf 954875284611965060) (lf 62129722499121) (lf 126458065109076)) (node (lf 10404368998033204142098) (lf 8781650092566125265038) (lf 3162371) (lf 10404368998033204142098)) (node (lf 1532077) (lf 8389353557) (lf 3178845) (lf 1532077)) (node (lf 4228341811) (lf 13208337187768711561254) (lf 123155503644696) (lf 4228341811))) (node (node (lf 3422724115) (lf 127008023109831) (lf 2040037) (lf 136354743648356)) (node (lf 86441664369572614550798350) (lf 123709085556881) (lf 3326231) (lf 86441664369572614550798350)) (node (lf 1433647) (lf 69825498701915) (lf 3457383) (lf 1433647)) (node (lf 106115557187741) (lf 62129454227529) (lf 131951865233436) (lf 106115557187741)))) (node (node (node (lf 10000343173) (lf 106115691405471) (lf 62129722662989) (lf 1753174)) (node (lf 99516339658901) (lf 181425459019852) (lf 140754468831420) (lf 99516339658901)) (node (lf 106113677893777) (lf 999917878962077846) (lf 3522881) (lf 106113677893777)) (node (lf 62126769446957) (lf 123710025097375) (lf 3219847) (lf 62126769446957))) (node (node (lf 10134610055) (lf 1153027620096835744) (lf 69826438291535) (lf 138551351017536)) (node (lf 118208171548823) (lf 6376005711) (lf 141304358904001) (lf 118208171548823)) (node (lf 161631296610310) (lf 136903762026649) (lf 3178833) (lf 161631296610310)) (node (lf 1482805) (lf 194620404039779) (lf 109960827043856) (lf 1482805))) (node (node (lf 95118293082253) (lf 47834058006599) (lf 13577312604388730732592) (lf 139652204838996)) (node (lf 120407194837147) (lf 62127843418185) (lf 3252619) (lf 120407194837147)) (node (lf 4094042157) (lf 8389402709) (lf 3318163) (lf 4094042157)) (node (lf 12819325083) (lf 1071984270166769830) (lf 136349643374616) (lf 12819325083))) (node (node (lf 10403111059) (lf 963883583378350214) (lf 2072789) (lf 138555109113976)) (node (lf 8191210140627843104918) (lf 8855446076609772716176) (lf 3326245) (lf 8191210140627843104918)) (node (lf 4228243495) (lf 69825498701903) (lf 3375473) (lf 4228243495)) (node (lf 106115557138605) (lf 15638257893) (lf 98966650126366) (lf 106115557138605))))) (node (node (node (node (lf 155655) (lf 139101174472861) (lf 15638257865) (lf 1474612)) (node (lf 46730922074117) (lf 99135754491495030974873608) (lf 2039929) (lf 46730922074117)) (node (lf 53328528793617) (lf 5704933445) (lf 3162411) (lf 53328528793617)) (node (lf 16040468655) (lf 52232641437727) (lf 3359091) (lf 16040468655))) (node (node (lf 13221666949) (lf 864796144299262110) (lf 13429788191944442740780) (lf 2031736)) (node (lf 99516339626117) (lf 1679437) (lf 1720444884832075838) (lf 99516339626117)) (node (lf 123708011454617) (lf 123709622509769) (lf 3227975) (lf 123708011454617)) (node (lf 106114751783057) (lf 6510338129) (lf 3473789) (lf 106114751783057))) (node (node (lf 40133315338245) (lf 55531042086981) (lf 132507192058031) (lf 125357748158536)) (node (lf 1253401) (lf 7449731087) (lf 141304224686273) (lf 1253401)) (node (lf 96768164659336) (lf 9150593986187843240136) (lf 3473749) (lf 96768164659336)) (node (lf 11363464594523139899412) (lf 13134550210374361710628) (lf 86871619387416) (lf 11363464594523139899412))) (node (node (lf 113810124955783) (lf 12027664488512367419398) (lf 9445818463007429755056) (lf 126458870415456)) (node (lf 103914654638235) (lf 62128917192721) (lf 3383707) (lf 103914654638235)) (node (lf 12685025453) (lf 5704884253) (lf 3375461) (lf 12685025453)) (node (lf 35738221977629) (lf 62129454243941) (lf 1277980) (lf 35738221977629)))) (node (node (node (lf 1204359) (lf 1564735) (lf 16712016101) (lf 123157382692916)) (node (lf 46732801122309) (lf 114912455614661) (lf 8389615675) (lf 46732801122309)) (node (lf 106113677910173) (lf 118761551593620) (lf 3178801) (lf 106113677910173)) (node (lf 12819226767) (lf 123710025195735) (lf 3408249) (lf 12819226767))) (node (node (lf 4764803079) (lf 4362592305) (lf 1135039063399170220) (lf 116561118134336)) (node (lf 47830836387863) (lf 893005) (lf 140754602934462) (lf 47830836387863)) (node (lf 1315106069726666756) (lf 119311441666201) (lf 3162443) (lf 1315106069726666756)) (node (lf 132504104607917) (lf 1153045214564909264) (lf 3383707) (lf 132504104607917))) (node (node (lf 10268778631) (lf 117111747322053) (lf 1144046262788145326) (lf 138551887888456)) (node (lf 972861642219094152) (lf 14966972615) (lf 141303956119745) (lf 972861642219094152)) (node (lf 127555161325704) (lf 14899962010) (lf 3424599) (lf 127555161325704)) (node (lf 8120606745) (lf 61029808365639) (lf 109961363914776) (lf 8120606745))) (node (node (lf 7674638256168252850312) (lf 127008023060679) (lf 811091) (lf 139653010145376)) (node (lf 846764701413179532) (lf 123709085556937) (lf 3211543) (lf 846764701413179532)) (node (lf 12684992653) (lf 12839492374438240419868) (lf 3359079) (lf 12684992653)) (node (lf 68723570810909) (lf 62129454243913) (lf 123155772080156) (lf 68723570810909)))) (node (node (node (lf 4630585349) (lf 69823216705567) (lf 16175145161) (lf 1572928)) (node (lf 117108257235091) (lf 8560262138234951729288) (lf 8389615725) (lf 117108257235091)) (node (lf 123708011454623) (lf 1540278906820018198) (lf 3211583) (lf 123708011454623)) (node (lf 1450033) (lf 140202833862871) (lf 3506553) (lf 1450033))) (node (node (lf 10134560903) (lf 1153027620231151792) (lf 62129856897103) (lf 126456722931776)) (node (lf 87421443301523) (lf 15906480269) (lf 141304358969569) (lf 87421443301523)) (node (lf 15369412773) (lf 123709622493337) (lf 3293515) (lf 15369412773)) (node (lf 3959857203) (lf 9445746397715736690848) (lf 3506559) (lf 3959857203))) (node (node (lf 13490004101) (lf 1026932878649892996) (lf 13577312605488510992464) (lf 131955623329876)) (node (lf 10404369013426366930962) (lf 1712209) (lf 3187075) (lf 10404369013426366930962)) (node (lf 1532079) (lf 6107602973) (lf 3277149) (lf 1532079)) (node (lf 94905178124558541550665754) (lf 13208364209916567142438) (lf 125354526933016) (lf 94905178124558541550665754))) (node (node (lf 3422740499) (lf 118211393151111) (lf 2040021) (lf 131956831289446)) (node (lf 88521357615255) (lf 132506252353737) (lf 3277083) (lf 88521357615255)) (node (lf 3288719399) (lf 53332690001999) (lf 3309933) (lf 3288719399)) (node (lf 139101174472891) (lf 66527500738633) (lf 136349911810076) (lf 139101174472891)))) (node (node (node (lf 11074084997) (lf 140200686117051) (lf 62129722662957) (lf 1835104)) (node (lf 117108525703317) (lf 1695949) (lf 2089087) (lf 117108525703317)) (node (lf 123705863938193) (lf 122060287959190) (lf 3547567) (lf 123705863938193)) (node (lf 62126769446929) (lf 140202699612375) (lf 3375485) (lf 62126769446929))) (node (node (lf 11208417415) (lf 1613893) (lf 69826438291503) (lf 139650862661696)) (node (lf 118207768879239) (lf 6375989319) (lf 141304358772929) (lf 118207768879239)) (node (lf 15503581351) (lf 136904298930377) (lf 3211601) (lf 15503581351)) (node (lf 29140480991253) (lf 1876069) (lf 116557896908816) (lf 29140480991253))) (node (node (lf 95118293049477) (lf 56630151028807) (lf 132507192107217) (lf 123159664394326)) (node (lf 102814874558611) (lf 62128917192781) (lf 3260675) (lf 102814874558611)) (node (lf 7315267629) (lf 6510256157) (lf 3440993) (lf 7315267629)) (node (lf 104466222637210) (lf 127558852591782) (lf 138548666662936) (lf 104466222637210))) (node (node (lf 1220629) (lf 1035941177416278150) (lf 2072757) (lf 139654620758136)) (node (lf 8191210140627843104910) (lf 5839167571) (lf 3211559) (lf 8191210140627843104910)) (node (lf 7449468967) (lf 69825498701855) (lf 3408241) (lf 7449468967)) (node (lf 106115557138589) (lf 136905372803303) (lf 1294366) (lf 106115557138589))))) (node (node (node (node (lf 141838207991812) (lf 103915996946589) (lf 132506789388489) (lf 105565196386356)) (node (lf 46732801155093) (lf 12101532526851584983048) (lf 25233924200) (lf 46732801155093)) (node (lf 53330676293663) (lf 5704933397) (lf 3244331) (lf 53330676293663)) (node (lf 12819226791) (lf 69825364418591) (lf 3391859) (lf 12819226791))) (node (node (lf 7231862348606289805445) (lf 1144019321196232862) (lf 139104396091621) (lf 2064508)) (node (lf 117108525670533) (lf 663629) (lf 1720444884831944766) (lf 117108525670533)) (node (lf 1351717) (lf 136904298930391) (lf 3408201) (lf 1351717)) (node (lf 132504104607919) (lf 6510338081) (lf 3506557) (lf 132504104607919))) (node (node (lf 40133852274697) (lf 11953868503918762827780) (lf 140203773452463) (lf 126457259802696)) (node (lf 720660063086346376) (lf 100949364644900102929432590) (lf 141304224555201) (lf 720660063086346376)) (node (lf 127555161342116) (lf 8265118743802991411352) (lf 3490133) (lf 127555161342116)) (node (lf 103366241058964) (lf 13134568226422339960868) (lf 98966247473176) (lf 103366241058964))) (node (node (lf 113811198828687) (lf 12027736546106405347334) (lf 1007715) (lf 131956428636256)) (node (lf 86322065875085) (lf 101553901283135817486237712) (lf 3211529) (lf 86322065875085)) (node (lf 15906250925) (lf 8389304349) (lf 3391845) (lf 15906250925)) (node (lf 68723839311925) (lf 66527500755045) (lf 105563585773596) (lf 68723839311925)))) (node (node (node (lf 9798992004) (lf 69823350956091) (lf 15638241481) (lf 125356405981236)) (node (lf 83417800140907063963435012) (lf 114912455614601) (lf 8523833435) (lf 83417800140907063963435012)) (node (lf 123705863954589) (lf 1761367) (lf 3309875) (lf 123705863954589)) (node (lf 16040583343) (lf 140202833862875) (lf 3424633) (lf 16040583343))) (node (node (lf 2617434119) (lf 11806208975238779502624) (lf 1135037413527748780) (lf 117660629778496)) (node (lf 47830836371475) (lf 14027432133) (lf 1153061708313116862) (lf 47830836371475)) (node (lf 12148121765) (lf 136903762043033) (lf 3195211) (lf 12148121765)) (node (lf 12953460881) (lf 1013431976446263456) (lf 3408255) (lf 12953460881))) (node (node (lf 13490004103) (lf 125907571875973) (lf 1974385) (lf 123159530176596)) (node (lf 972865490711134344) (lf 16040714439) (lf 141303419248833) (lf 972865490711134344)) (node (lf 163831125229612) (lf 6510305365) (lf 3473751) (lf 163831125229612)) (node (lf 8120705049) (lf 13208364209916567371846) (lf 116558433779736) (lf 8120705049))) (node (node (lf 1204243) (lf 118210990497927) (lf 1666398938913718322) (lf 126459138850916)) (node (lf 1302559) (lf 132505178579145) (lf 3227927) (lf 1302559)) (node (lf 15906349229) (lf 12839492371139302883356) (lf 3408231) (lf 15906349229)) (node (lf 68723570745373) (lf 66527500755017) (lf 125354795368476) (lf 68723570745373)))) (node (node (node (lf 2483200005) (lf 69823216607263) (lf 16712016073) (lf 1638472)) (node (lf 99516339626131) (lf 8560262142083443769480) (lf 8389500989) (lf 99516339626131)) (node (lf 106113677893785) (lf 1540282755446259734) (lf 3309887) (lf 106113677893785)) (node (lf 62126769446959) (lf 123710025162911) (lf 3539321) (lf 62126769446959))) (node (node (lf 11208302727) (lf 1153027620231151776) (lf 69826572574799) (lf 131954281152576)) (node (lf 118207768879251) (lf 1695823) (lf 141304358969537) (lf 118207768879251)) (node (lf 15369281669) (lf 136903762026697) (lf 3342667) (lf 15369281669)) (node (lf 3557187603) (lf 1153045214162190496) (lf 85771570872336) (lf 3557187603))) (node (node (lf 10268844169) (lf 1026937276964839556) (lf 13577312605488510992432) (lf 136353669906516)) (node (lf 87421711769747) (lf 62127843434569) (lf 3195139) (lf 87421711769747)) (node (lf 12483674284) (lf 8389353501) (lf 3342685) (lf 12483674284)) (node (lf 12819341499) (lf 130857454854342) (lf 126454038577176) (lf 12819341499))) (node (node (lf 10134659219) (lf 127007486173319) (lf 2039989) (lf 136355548954736)) (node (lf 7010483411371519295630) (lf 8855378520966094717072) (lf 3326235) (lf 7010483411371519295630)) (node (lf 4228259887) (lf 69825498701911) (lf 3285391) (lf 4228259887)) (node (lf 103916399665309) (lf 66528037642313) (lf 138548935098396) (lf 103916399665309)))) (node (node (node (lf 13221568645) (lf 106115691307167) (lf 68727060930637) (lf 1867876)) (node (lf 99516071190661) (lf 1794253) (lf 69827243663455) (lf 99516071190661)) (node (lf 123708011454621) (lf 118761685827734) (lf 3178821) (lf 123708011454621)) (node (lf 11215908654132681342992) (lf 122610245099679) (lf 3391869) (lf 11215908654132681342992))) (node (node (lf 13355901063) (lf 46734412161093) (lf 13503521126143398363182) (lf 116561655005256)) (node (lf 118208171532423) (lf 7449731143) (lf 141304224751841) (lf 118208171532423)) (node (lf 15503515783) (lf 123709622395033) (lf 3375445) (lf 15503515783)) (node (lf 4094074917) (lf 59930162520133) (lf 126453501706256) (lf 4094074917))) (node (node (lf 918828891648401540) (lf 56630687899719) (lf 9445818464107210014928) (lf 125358687682646)) (node (lf 837756402579759250) (lf 62128917192777) (lf 3326211) (lf 837756402579759250)) (node (lf 4094009381) (lf 8389402701) (lf 3490145) (lf 4094009381)) (node (lf 1548349) (lf 1071984270166769830) (lf 139648178307096) (lf 1548349))) (node (node (lf 46731190509587) (lf 1646665) (lf 1876181) (lf 139654889193596)) (node (lf 8191210140627843072142) (lf 6107619411) (lf 3227943) (lf 8191210140627843072142)) (node (lf 7449600047) (lf 69825364451415) (lf 3441009) (lf 7449600047)) (node (lf 139101174472885) (lf 16175145191) (lf 105563719991326) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188a340c25f0621 0x71a341c62107d6 0x129a342c0a50266 0xbf418946878916) (w 0x87411081568d13 0x159e2d08566843b 0xe8418c468b8afa 0x1a3e2d685488d1b)) (q (w 0x12922cfc5a10b3d 0x1e406f46918866 0x16b42d5407981c6 0x3a349c59d01c7) (w 0x1a5e05a86958172 0x18c234cc59f0af9 0x18ea34dc4c1097e 0x19ae34d866b099a))) (q (q (w 0x87e10d821f02ad 0xf3a34dc111019d 0xd0c31f469d8772 0xd04321433b8676) (w 0xcfc325469f8686 0x174a34fc69f0cd2 0x1a7c2ed85cd067a 0x16ac2d6858a8b9b)) (q (w 0x15242d6853e8d43 0x13942c2846e8a7f 0x12dc258863a89cb 0x19fc260863c8963) (w 0x166c29744b18962 0x49408886028b0b 0xc2a351c0cf0cff 0x12f41d8453f8a7e)))) (q (q (q (w 0x1a8e35186308d4b 0x1a8c09281130bfd 0x12cc31c46a3819e 0x12c6258867b0cfa) (w 0x153e2b985830a9d 0x185c31cc4170911 0x16842a0467b8c4a 0x1a9e13683dc8cfb)) (q (w 0xc7a2afc5610abd 0x122c25146a984da 0x150e2c885428d57 0x128a1cbc3970639) (w 0x1782234c31108d2 0x13b405946ad822e 0x1abe208848889db 0x8ea358c1a902ad))) (q (q (w 0x42407c46b38362 0x1ade17a83b68d6b 0x1ae62f4833f0bd9 0x15b435dc5ad0af5) (w 0x11c423d86568d7b 0x14242ad85348d7f 0x11a2360c14f0536 0x8d2160c2c1058a)) (q (w 0x9bc00742358362 0xb1609781c684df 0x11a60a784e10a15 0x12a2277c58909dd) (w 0xabc14b450b8866 0x138427942af852a 0x1b0e0b1815689e7 0x1b1619683430cc1))))) (q (q (q (q (w 0x1b14325832f0c81 0x15ac2c185448c83 0x17641f885d48d8b 0x151e2b085468d8f) (w 0x181e30681250c0d 0x197632e81250c5d 0x18c2364c1b10299 0x180a365c119022e)) (q (w 0x163a366c1190212 0x16b42b646cf8b22 0x1b4624784a68adb 0x53a369c42708c1) (w 0x1aec2d545098a12 0x75c0c382268b57 0x1b562d584a48d77 0x1b5e202813f0295))) (q (q (w 0x2f436cc0b7001d 0x10540d8814a8db7 0x45c102823a8dbb 0x1b862c885a28dbf) (w 0x264371c091001d 0x1b9e04c80d08dcb 0x1532073c0e700d5 0xc442a6c5b10b22)) (q (w 0x1bae2c484d88dd3 0x10b40b3816b0299 0x1c3758530885b 0x162429846eb8536) (w 0x1bbe23383c28ddb 0x15062a085a10a4d 0x55a06dc0db0699 0x137a0fcc1f90412)))) (q (q (q (w 0x11b41e0420989c2 0x13862b0855089bf 0x154631982410c55 0x1bc630f84190c45) (w 0x59e231816708bd 0x10ba379c4750c31 0x1bca0b3c45f02ce 0x1584295445f86b6)) (q (w 0x8e4100821e8a57 0xeaa2b0c10d0476 0x20c2f142e585ca 0x136c26c80068107) (w 0x118c158842e89b3 0x90430b442f88c2 0x72430244db8c3e 0x1bde09e81568deb))) (q (q (w 0x53a271c4e30a21 0x119c1e045078a0e 0x14c6298829a8a23 0x55a0f8c1f102ad) (w 0x160237cc20703ee 0xfcc14145818b06 0x1bd430a46fb8482 0x20e04380828deb)) (q (w 0x129a2a0c5410615 0x134c00346fd88d6 0x11dc37a44d389aa 0x1bfe22f862689ab) (w 0x17f2380c35d0bc9 0x11c437f4703815a 0x1c161a184888dff 0x17aa383c4710c4d)))))) (q (q (q (q (q (w 0xd6c30c470986c2 0x10840f584988e17 0x2ac02180c68e1b 0xa6c2c285588e1f) (w 0x1c4602c80d08b0b 0x7ec0f847138686 0x1c261ad870883e3 0x1c5625185ab08ad)) (q (w 0x159238bc6ff0c39 0x84c25347198b5a 0x1b5422b471b870e 0x1c7623683ce8dab) (w 0x16c238fc4330945 0x16c07647218b22 0x1c8e223815680b7 0xf1c24c86e10ad1))) (q (q (w 0x1c961c683188dc3 0x58e11d8163038d 0x1c9e0f9820102ad 0x71a394c11f0475) (w 0x10f4360472b824e 0x16442bf472d8876 0xde01b80ce8aff 0xeda397c1a70471)) (q (w 0x16442b4473185da 0x1b1636283c08ad3 0x87a390c7210ae1 0x1cce11b823b035a) (w 0xed22b9c5830ae5 0xe4c1da473585d6 0xe341d8473785d6 0x14e02986e68e73)))) (q (q (q (w 0x1b8239dc4190931 0x15aa370c2410832 0x6c065456b8b06 0xff42444583819e) (w 0x15fc294473d8992 0x6060c082388a53 0xc5c39fc68f0b15 0x121a3a0c25f090e)) (q (w 0x1cfc18946a18d42 0x1d0e17e873f890e 0x1a1a3a2c0d903b9 0x1f439547478d42) (w 0x195421986528e57 0x1d2e1c387468e93 0xc541e287190a91 0x15261dc825f0482))) (q (q (w 0xa2a361c1830d85 0xac41db471985c6 0x82610480068563 0x1d360ef820d046d) (w 0x87c314874b0bf9 0xf423a5c20d043a 0x15fc2c7474f8772 0x163e1ca831c8aff)) (q (w 0x2e00580090185 0x146a061c541050d 0xb8c22d451b8a3a 0x1c6c2a683128a83) (w 0x170a2a6c48b070e 0x1d4e0fe875186ce 0x1d5608a821f0471 0x55a2b8c5910ae1))))) (q (q (q (q (w 0x1b822c8c20303ea 0x147427c47578916 0x1abe19e86ae89f3 0x14823acc48b0e35) (w 0x924376c29b0dda 0x7ec0d6823a8493 0x1d761c386868eb7 0x1b5a357c4c90d5d)) (q (w 0xfcc3ab404f809e 0xb061c182c08daf 0x1a370c3f30dc1 0x137400344d789ae) (w 0x53e282814e800f 0x7520dcc50f0371 0x14b414d41d58a26 0x1416297829a89bb))) (q (q (w 0xa6a287c5330535 0x14dc14d45138a6a 0xb1e29c82c68537 0x11ba1ddc5630775) (w 0x16b4163446f8b0e 0x11be2d0846e858f 0x53a0eac51d03a9 0x166426e414f8b32)) (q (w 0x135e2cd84d689bb 0x13fa282c59b0a09 0x162429044ff8b12 0x14862c485248a3b) (w 0x143a003c577000d 0x156c289450f8aee 0x13ee28c84fa8a27 0x140a27bc51909ed)))) (q (q (q (w 0x146427545038a32 0x14661f7874089d7 0x17da292c3e90a91 0x15020f2c1e503ce) (w 0xa5a296c19d0832 0x1812297c2f5082a 0x98426c45338396 0xc0618983170602)) (q (w 0xe061c283810a25 0x14d630983f10c1d 0x14de30f83f10c45 0x14e61f883f70c89) (w 0x150630f83f50c2d 0x152632883f50c7d 0x156e1f383f10ce9 0xb8c243857f08b5))) (q (q (w 0x88411c456387ee 0x60c0c6806a8aef 0x91e28f824680d7 0x6960d581a502ad) (w 0x12aa0d5c41b08a9 0x36a20dc43106e2 0x15d421240db873e 0x88c2fe439f8a26)) (q (w 0xefc27242238c52 0x1096294828a877f 0x14a61dc8433079d 0x1cea2bac215094d) (w 0x8412a457f8916 0x5e425240218566 0x137429d417782ee 0x9b418c425585ce))))))) (q (q (q (q (q (q (w 0x14ee01883d28567 0x5e60bc81750e9d 0xf02017c02f0a75 0x1314311453b8772) (w 0x129a2c3c6270c2a 0xf02107c20f0922 0x56c24c4589855a 0x144424c415b8846)) (q (w 0x108c377815a8a23 0x16661be874682b7 0xf1a2cdc44307bd 0x124425245a1824e) (w 0x10fe2bc843e8b5b 0xf7a307c26d052d 0xdcc28943df888a 0xdcc298461386f6))) (q (q (w 0x69c0ab46ef86f6 0xd6c31341ad835a 0xabc12b82948e83 0xa5c00f8292855f) (w 0x95e12b8292803f 0x12b4255818f0895 0x99601982648897 0x12b62ae86cf090d)) (q (w 0x157620884cb0911 0x1c52367c2e90769 0x1cea38ac4330916 0x1b523abc5af0b3e) (w 0x58a36ac4190916 0x58e25e821d03f6 0x109617184250a59 0x12223afc4190a21)))) (q (q (q (w 0x9f23b0c341099a 0xc7c1c987638072 0xbc41db4765863a 0xca405d83968ecf) (w 0x1da61648318872f 0xeaa3afc1e70ebd 0xde439f476b895a 0x1db61fb84868e7f)) (q (w 0x1dae1fb82df0ed5 0xc7c18e82cd04f9 0x1dc605c80ce8edf 0x97621a825d079d) (w 0x1dce109837d0a15 0x1d6c3bac21d046d 0x32c01a80d08eef 0x1a0420d83ce8ef3))) (q (q (w 0xb04163441b84be 0x38c347843704b6 0xb1e2a783ce8583 0x1c622a7c5ab08a9) (w 0x1b141854047808e 0xee41f283c28b57 0x8dc0ed86c28d8b 0x13341d846c38476)) (q (w 0x144373477b824a 0x1dee1a0877a8efb 0xeb2172c10505c9 0x71a3bfc2f5064a) (w 0x81424d4781826a 0x1e160d886de8f07 0x71a3c3c0590199 0x7c12b46c38d86))))) (q (q (q (q (w 0xc74166831e803f 0xd0409280ca84af 0xc6401f831c859b 0xf0434584548f13) (w 0x14ac2ca84868d17 0x1e36026814a8f17 0x9c6138813f07b9 0xec2158c2b10935)) (q (w 0x1e46263878f824a 0x1e4e0a381870471 0x13923cac38d0699 0x104c24447978916) (w 0xc623cdc4c90f33 0x26c075479d84fa 0xfd4243479f822e 0x1e8e17a82988f43))) (q (q (w 0x33a0dec1bd08dd 0x1e9e19f87a580b2 0x113206ec0dd03b9 0x6843584185830a) (w 0x11140d184608d63 0x52a3d4c49b03f2 0x4ea0d1c13d0346 0xf4e1e783d302fa)) (q (w 0x172212ec3ed04b9 0x23410447ab8392 0xfdc33a47ad8102 0x75c0ab47af87de) (w 0x8c00d81448f63 0xb8408283aa8037 0x41617e85248047 0x71a292c111046d)))) (q (q (q (w 0x49411c47b3813e 0x122c1bb84a28f6b 0xf7e09e83de8f6f 0x1d6c0f8821d0e5d) (w 0xcfc35b472f8eee 0x1c4619f87108eef 0x32c06380590689 0x1ee602880d0868b)) (q (w 0x82354c0b70d51 0x77c076830d08fe 0x1c86390871e8043 0x68a354c32d0d51) (w 0x7f43cf41a387fe 0xf7e1ff83de8f3f 0x14b2294c3e50a51 0x343b7452d87e6))) (q (q (w 0x1cbe25d872e801b 0x56a3b7c1a10f25 0xfcc212415982b2 0xb061c182c082b7) (w 0xbe2212c3ff0f51 0xb0217cc2fb053a 0x9415742c185ae 0xd6414d4025852a)) (q (w 0x6f418542fb869e 0x15bc2a5841a8f27 0x1ea612f83ce8837 0xe2e28285590715) (w 0x23a2acc25f0629 0x32a269c4d309d2 0x342274c0b70126 0x19223ddc335024a)))))) (q (q (q (q (q (w 0x1ef629c867107ea 0xf823dfc44707b5 0x5f422c47238e46 0x5741cf417d82ea) (w 0x1ec20aec45508b2 0x3a4075818d02da 0xc6a074c0fb0d6a 0x1b0201ac0350072)) (q (w 0xf141e182ab083a 0xaae136872482db 0xc6e1bf83830d81 0x189a1cfc2a70755) (w 0x15c2dc441d88f6 0x187c1f386208d6b 0x1f0628785548f63 0xe7c12a81990d81))) (q (q (w 0x1bfc31242558756 0x141c27f813a8dff 0x1f1616f84588f87 0x1ca23e3c04d019d) (w 0x740a347298e4e 0xca41db401d8296 0x5bc07647c9824a 0x1bdc1ed47cb82e2)) (q (w 0x2f401a80c88f9b 0x128c15d8454806b 0x16042c580e3086e 0x96c18840c98b26) (w 0x135c27647cf8706 0x1f4603884d289db 0x9ea3e9c23f0dd5 0x1041eb40398072)))) (q (q (q (w 0x1484133404187b2 0x1dc06847d58a62 0x122c34847d7819e 0x1b5621986d48fb3) (w 0x1eea210c4210d81 0x97c14147db8142 0xde01e80368fbb 0xf605b80950199)) (q (w 0x57e0af81610785 0x1b520b0c0bb018d 0x1e243ce46d587ca 0x1f7e24584988f3b) (w 0x10cc24587570949 0x115c11586908eaf 0x167c2bd85b30e76 0x10642b7856d0ae6))) (q (q (w 0x32a115c48b0866 0x1ba438f4573813a 0x1ba616d845a8af7 0x16c423685710f51) (w 0x97c219871f0af6 0x12e02580ce8af7 0x128a3d4c2410615 0xc423f0c37b0876)) (q (w 0x1f8e12f82ff06fe 0x1f9624681e10931 0x116a3f3c48b0e3d 0xa9c22a47e9854e) (w 0x1fae2c98581083e 0xf823f6c41908a9 0x131c3c147ef84f6 0x1fc6281813a8f07))))) (q (q (q (q (w 0xf423f9c09b0689 0x10cc38f87f588ce 0x5ec0bf83d08fef 0x1e1e19687868ff3) (w 0x15ca3fdc32d0f49 0xd542824573822e 0xb0c15d84588ffb 0x91612285888587)) (q (w 0xdb6287855506d9 0xe7c15c834f0a61 0xe7e17e83ab0622 0x155610483530535) (w 0x12620dcc1d30371 0x47c301448d891a 0x11f43134589821a 0x3de06c80f68c07))) (q (q (w 0xdfc1c183630535 0x90c12d86ea8fff 0x13cc00180b29003 0xd3c15482fb0492) (w 0xd541b286ea8007 0xafc22a40898112 0x12442ba42498572 0x123c15f836c86cb)) (q (w 0xa4a2bac4a70952 0xa4e19f82f5080e 0x128c0dc82bf0a25 0x129a0dcc46b0dfa) (w 0xeea203c49103a2 0x11ae12d825f0a26 0x1852248c3bb09c9 0x14c2375c5e5040a)))) (q (q (q (w 0x18aa37ec36306a6 0x172c31b86330526 0x98440042938c62 0x44c2f0423f847e) (w 0xdb415687e89003 0xc52161c2c30696 0x13c415e83850166 0xbf43d680070536)) (q (w 0x1812003c081011a 0x10cc24844f18c06 0x130c3114491893e 0x1fc044449f8c3a) (w 0x4940b1823680ff 0x58e03884ec8113 0x1f5423587970715 0x134c18a8073057a))) (q (q (w 0x1712039c68f02c6 0x134e33f85d3022a 0x19fe08b81250bd9 0xefa3cbc1950465) (w 0x1fc18543bf892a 0x7f408f86b280ff 0x6c43ad87548f5b 0x7ec10e475b899e)) (q (w 0x1dd20fdc2390476 0x7ec0d081a903e2 0x16420a87a283e3 0x17b408a85e083f7) (w 0x6a410e45898b12 0xf222f0c2370476 0x10a620481310852 0x53612980510299)))))))) (q (q (q (q (q (q (q (w 0x13c2129c1cd0b91 0x1fa612987a38926 0x87c401c6b10465 0x201e0e687a2900b) (w 0x202610e86b10471 0x12cc2f0820303ea 0x1ab608886ac9017 0x21c2e4480d9016)) (q (w 0x21c2fd480f8c0a 0x73c2e445fb8b8a 0xbe01783d29023 0x1832409c1190e21) (w 0x14ba306c5d3010e 0xf22297c33f00b2 0x7ea204c409084e 0xee41e241fb867e))) (q (q (w 0x170c04585c6902b 0x17400740838106 0x3ac06c80d702ae 0x20042f6405d81da) (w 0xd6c30146cd8d9a 0x12f408f81f09003 0x205e30e88110c2a 0x179240cc8110b95)) (q (w 0xd9c3134817902e 0x200423e88171037 0xc543878288902f 0x162c2ca868f0a56) (w 0x185c24382bd0576 0x26c1b187110716 0xbf423e85e50c4e 0x18742fe81130696)))) (q (q (q (w 0x180a15dc801102e 0x1b0a15dc2bb06ce 0x26c3cf81fd097a 0x1c3e400861c8717) (w 0x71c30f86f10b41 0x1bdc39145a18f02 0xa042d081f7040e 0x46404d87110c2e)) (q (w 0x136c2d0472384b2 0x1fb430f45a18f02 0x5cc3df844107f6 0x7dc10386f90dee) (w 0x1c4431187230b42 0x188412c81190136 0x3ac0ed822482e7 0xf7c22186f9095e))) (q (q (w 0x96431081730972 0xbf405583150ab2 0x159c04d87110c2e 0x16042c5868f0b1a) (w 0x4641c584870b26 0xb5425c83b282e7 0x136c296828b0c46 0x15c2dc84810c3e)) (q (w 0x16040b980c70086 0x121c2ca85930a56 0xe2c38886150c2e 0x5ce2f2809b0232) (w 0x7c20edc419078d 0x15e40b941f1897a 0xdc41b383630702 0xaec1c280ef102e))))) (q (q (q (q (w 0x17da0b9c6030e1e 0xcfc06641f788fa 0x804404420780b2 0x89625e85e103e6) (w 0x18720b9c1730c09 0x94c0b942bb86b6 0x1760fc805c8703 0x20340fcc1cb0c29)) (q (w 0x4242ff43858c4e 0xaec1c2438b8d5a 0x5cc1bc835d0702 0xf7e0ce82c2870b) (w 0x8921c2c3850c39 0x4542fe4441823e 0x17941128614895f 0xe8c2f286cb044b))) (q (q (w 0x72c1c083850af3 0x49430a45a182e6 0x72c1c083850d5b 0x202c313438182e6) (w 0x16841b383858c2a 0x18a40b981cb0702 0xe0606c880282e7 0x94c2d0c8010c09)) (q (w 0x58e04681628d97 0xd12167c2cf0955 0x45c2f244ab8202 0xd7430a86271016) (w 0xe7a365c6cb06b6 0x2340b184d9020e 0xbf4188803100e2 0x1b2c0e585a0820f)))) (q (q (q (w 0x185408f82248d97 0x1d0a112c0e10c3a 0x2b4257470f82e6 0x172430a860503e2) (w 0x12be365870f0c3a 0x1854302812503e1 0x35c07441f18c3a 0x1b2c0f884ae8e1f)) (q (w 0x50423141f19022 0x31c1ff84430b36 0xa2c08c862105aa 0x96430b85e504be) (w 0x1ad20a0c4b9040e 0x46431180c705c6 0x185c2f281410516 0xc243e88013040e))) (q (q (w 0xd9c01880c500fa 0xfec1eb40138156 0x1e0431086f9088e 0x185c26d85e504be) (w 0x17920a0c259040e 0x4c18581410136 0x18741b380ab05fa 0x1654295858d0cfa)) (q (w 0x121c2c5868f0622 0x3a009c74305fa 0x35e028804d01ae 0x1812074c0c701d2) (w 0x120426d40138026 0xbd420a84628283 0x1b2c009860285c7 0x1fa009c1f102e6)))))) (q (q (q (q (q (w 0xd5417e825b047e 0x4e009860480ff 0x17920b9c6cb0c39 0x94c00941f1844a) (w 0x5cc1b38578844b 0x1ab41c2425b844a 0x5ce112817304b6 0x89608c81230b6d)) (q (w 0x5ca12dc7a70c99 0x17e2009c0130396 0x4c314417386ba 0x49c18481da8027) (w 0x1f43c081c70baa 0x134c3ad85d90ea6 0x16342b385d30b8a 0x1d2c1c04385890e))) (q (q (w 0x3ac09783818bfa 0x16242f281fd038e 0x12be0098367070e 0x1d2c07e803b01f5) (w 0x51201dc5fd0702 0xf8413b804f0072 0x12943108431027e 0x6a4119820d0fb2)) (q (w 0x1d6c311803b025e 0xc3c30e85fd001e 0x7f4245838706e2 0x162c0718097014a) (w 0x4c1c38589090e 0xd9c2d084af0bca 0x25e06c88048077 0x3aa01dc03b0c29)))) (q (q (q (w 0xec3024097812e 0x1bf201dc6050c06 0xe1404280a589b2 0xafc3a1803100e2) (w 0xc4424580e30946 0x4c243858b0d1e 0x2b42e4408585fa 0x16843018743010a)) (q (w 0xf341dd40858076 0x12340e983bf09ca 0x122c07184a3080e 0x13941e687d481f7) (w 0x86405781b9047e 0x144c28b817f0062 0xc4407184a3057e 0x144c07d82fd0d1e))) (q (q (w 0xc2c18884a3057e 0x19f42cf868f01c6 0x16342c5836306a6 0x122c3a384870e86) (w 0x180c07ec01305fa 0x185401d80850373 0x133c3d640858c0a 0x9de23584e483a7)) (q (w 0xe0602680b9018d 0x179a1c2c0b50e1d 0x6a410f43bf86ce 0x1d521e6c5250476) (w 0xf3410181f50d62 0x45c38043cd898e 0xf8604281250c3a 0xd7405587f303ed))))) (q (q (q (q (w 0xc0c1d1835b0e86 0x8ca0fbc485061e 0x10fa203c1c70286 0xc2412f85130e32) (w 0xd9c35c85b706a6 0xafc0bf840703fa 0xc44355804300ae 0x38c29580c70196)) (q (w 0x165405583630d1e 0x121c3a1820d0b16 0x4c17e874701fa 0x21401d83e103ee) (w 0x1f40dc40858c06 0x181430a803b010a 0x21612187d28077 0x185a07ec8110075))) (q (q (w 0x1bc20dcc61d0e22 0x1be41de84990346 0x144342807303be 0xe041c2800f0022) (w 0xdc42fe85e50c42 0x156413086cd018a 0x1a3c2cf83150372 0xe1c366837f0916)) (q (w 0x4047401186ee 0xd9c00880710166 0xd8c1c3858b05fa 0x3143ff84f309d6) (w 0x4c243858d01fa 0x6e413f81408003 0x418583670d9a 0x121c2c6867d05fa)))) (q (q (q (w 0x3f4009838706ee 0xc5401582868003 0x14ac2c5868f04c2 0x430140118b2a) (w 0xae1b385e48003 0x1ce09f83fb0291 0xf5434882110275 0x97c1e9843308ce)) (q (w 0x102431180730c42 0x3c09a8029009a 0x15b413f84db0c4e 0x27c049858b01c6) (w 0xbf403e830b047a 0x1ce243858d0cfa 0x44c02c833f0ee1 0x18742fe8617001e))) (q (q (w 0x144c280802b00e6 0x24c04f830b0552 0xbf4000807d0136 0xec243858d0cfa) (w 0xe0c1bf838706ee 0x1e92000c0fd0026 0x23e36685e90d72 0x1d6405984ef0df9)) (q (w 0xbf4188803101c6 0x1d0c243858b0d1e 0x1d0c03886030026 0x162c34782fd0f9e) (w 0x40628013090e 0xd4c13b41418076 0x3a0fbc2fd0916 0x31c1c0827780a2))))))) (q (q (q (q (q (q (w 0x13b403785fd0226 0x15d2037c0c50156 0x1d6410980af00fe 0x1be018861d00de) (w 0x1bc1d184ab0755 0xc2c15482430502 0x121418783030282 0x157c071858d0cfa)) (q (w 0x1a3c17e83110b2a 0x1d0c05584870b16 0x1be009803b0002 0x1cc2f287fd09f9) (w 0x162c34787cf0056 0x1f418582a90136 0x121c2c6867d05fa 0x1be01d806f0026))) (q (q (w 0x185a039c6cd0371 0x1fe055861d040e 0x506000874300de 0x8bc0ef87810c3d) (w 0x3cc1e28069040f 0x84c06a82e708ce 0x13dc29e87730e36 0xbec28287d50166)) (q (w 0xeac1cf82b909de 0x1f441848101002e 0xd741ac834f068a 0xc0c03881410746) (w 0x13e428d8485061e 0x157c2c685670b2e 0x2ac071820f0b2a 0x1a3c17e83110062)))) (q (q (q (w 0x43a184870b16 0x1bc06280130076 0x9540af822e802f 0xee4254843d0e5a) (w 0x1c609d874e80d3 0x1a206ac2110942 0xee423780d50a16 0x159c059800300ea)) (q (w 0x81a001c34f0552 0x12a4034843d04aa 0x1f5400187730426 0xe7c15c84ef09fe) (w 0xd3c1a281010756 0xc2c154807f0746 0x12141878303002e 0x159c33e85970a36))) (q (q (w 0x16542af856d0b1a 0xc405580e3041e 0x162c34782fd0622 0xec0008743090e) (w 0xe03780c50026 0x44c00bc7a70c2d 0x96a034c61d0bfa 0x14bc2e0407588fa)) (q (w 0x96403a81230b76 0x7a411781990c3a 0x40c3ea850b0e5a 0x123c2548575057e) (w 0x1a43ac871b0426 0x38c10785970a36 0xbf418880310156 0x1d0c243858b0d1e))))) (q (q (q (q (w 0xc2c38082a90026 0x1bc001807d0136 0xbf4000858d0cfa 0x607e803b090e) (w 0x98c38f848f06d9 0x600086048007 0x130c2e583df0bb1 0x17741458049098e)) (q (w 0xd8c15384e70762 0x17ec00384d7021e 0x22c04680830c1a 0x160418580870102) (w 0x4433e868f0a56 0x16342c585950b26 0x40dd82fd090e 0xdfc1c3837706e2))) (q (q (w 0x121418783490026 0x17201dc30304fe 0xf6a02ec13d027e 0xecc1ff842508ba) (w 0x1a630e849f0c46 0x674037c3cd0c29 0x12402e80690586 0xa2c27382590c42)) (q (w 0x135c18a85590c4e 0x58c1b182a70bca 0x1f4040808b011a 0x14ac2c0830b000e) (w 0x164c008867d0d1e 0x121c2c6858b0b2a 0xdfc1b8800105fa 0xddc30e8113018a)))) (q (q (q (w 0x4c1c3803b0bfa 0x460e58000800f 0x19f4185807d0371 0x187408984870b1a) (w 0xbf400385fd04a6 0x4c1c383770002 0x8fc0db81f6800f 0x6c42b0403b8482)) (q (w 0x5d418d4049899e 0x78424b845707aa 0x13940e284910776 0x3c0148085036e) (w 0x4b407480990122 0x2ac02486230e1a 0x72c30a803b062a 0x44c1b882430482))) (q (q (w 0xddc30e83870bfa 0x1a3c2cf859709c6 0x164c2c0858b0ada 0xe0c24583630a26) (w 0x17943ff84fb06fe 0x4c243858d06ce 0x1c18482fd0002 0x1dc04c8694800f)) (q (w 0x1c30b81b90f4e 0x18741c385fd0226 0x4c1b385e506ee 0x44089806e800f) (w 0x17f430e80070c4e 0x1e009838706ee 0x94a008c43908ad 0x292003c001000e)))))) (q (q (q (q (q (w 0x1261858081011a 0x172433f80170c39 0x2b424c84230526 0x142410c87e703d6) (w 0x145407d82670396 0x1414289803b0a42 0x2ac1a986fd06b6 0xd9c24583630b3e)) (q (w 0x12411e817f04b2 0xc407186ab057e 0xbf433e868f0622 0x121c3a1858d0b16) (w 0x1c00080130e8e 0xad43e5805e802f 0x1854375878301da 0x31c0e5805100ae))) (q (q (w 0x1f404585e50232 0x1634055867d0616 0x417e84870e86 0xee00b8627000e) (w 0x1f430a81170689 0x1a3c2af830b020e 0x162c2ca80ab0cfa 0x121c3a185e50b1a)) (q (w 0x31401d861d06ba 0x121417e830f0606 0x412980070002 0x12626287848077) (w 0x18ac32686490bd2 0x9fc23c84da80bb 0x17e00b86270076 0x14c2034c7c7001d)))) (q (q (q (w 0xd543fc813b09fe 0xc28587f70772 0x103c310861f04c6 0x9640188295080a) (w 0x1a3c2b680e30622 0x188c24387430b16 0xbf41d1833f03f6 0x8f400b80070026)) (q (w 0x185c02c803b0552 0x1e14311400380be 0x1be30a86270b0e 0x4fc15b818507b5) (w 0x18843ea8405009e 0x1fc2027c2590c2e 0x142c3fb82fb02f6 0x1bc227804f04c6))) (q (q (w 0xd1404c8091001e 0xc40e58615022e 0x1a3c2b680e30622 0x1d0c2f2858b0156) (w 0x18741a7835d090e 0xc3c181805f0006 0x4c24e848505fa 0xaa400b80070002)) (q (w 0x600082530076 0xe22c820d0f2d 0x204a003c2a70505 0xcf431c40138136) (w 0x4641a080ca802f 0xee25a80168063 0x17d2027c6990e75 0xb1404b405f86ce))))) (q (q (q (q (w 0x4312406f83fa 0x1de22283d880eb 0x17b203fc11b0465 0x134007408386ce) (w 0x38c3ec408580a2 0x11dc03a40978b3a 0x460bb8010814b 0x5a059c41f0841)) (q (w 0x29430240d5897e 0x3a6233816c814b 0x19da076c3410f35 0x49435b40f38362) (w 0x3f61a1863881f7 0x4142a5867d0f25 0xee412082fd0ab2 0x98404085548207))) (q (q (w 0x160418a830b0492 0x168c2d2868f0a86 0x1b8439d812b0b3a 0xbf420c83630482) (w 0x9241308554820b 0x159c347857d062a 0xf04040808d0aca 0xd8c08284670b56)) (q (w 0x20620c82fd0482 0x18a2039c3a300e5 0x70437080730e36 0x1674071836700fa) (w 0x34a039c1e70e76 0x1f540da81d5000a 0x65c11684330636 0xb5422d84550336)))) (q (q (q (w 0xdc428783af09ea 0xbf418a86890492 0x23c02686e2800b 0x2ac06785830196) (w 0xe8c3ac86cd000a 0x18a4052836703ce 0xd8c18583530482 0xbf420c834100e6)) (q (w 0x1674071868f0b52 0x16942c085a30a86 0x188c05281e70e76 0x142458628800b) (w 0x1ce01f800e800b 0x103c09b824f0791 0x2d43be800e811b 0x1eac08783410172))) (q (q (w 0x15342fe83670bca 0x18a405580a505fa 0x24404c8068811f 0xd9c2f280310232) (w 0x23c05287ab0682 0xaec3138075096a 0x133430a40698c4e 0x1a603480750c3a)) (q (w 0xd9410b84370d81 0x16d4386875d0946 0x13841b183530b3e 0x122c1c386890a96) (w 0x2d60dd86f4811f 0x18ea047c0ad011d 0xd6c03440ad86b6 0x1a0423382c680d3))))))))) (q (q (q (q (q (q (q (q (w 0x10cc1bb857b04be 0x1a603486268173 0x90408184950781 0x15642a585670772) (w 0x173407d40d385fa 0x3ee32585db0cd2 0x1d407686f50b91 0x1222081c0a50376)) (q (w 0xee420d41058806 0x15ac2d3875f0cea 0xc2c2a2867d0a8e 0x187a083c2fd0482) (w 0xd04244840d000a 0x162e4807500d2 0x17cc06980ab0061 0xc6045807d0cea))) (q (q (w 0x32c021815b0449 0xc404080ab019a 0x1f41a081e70482 0x29430f86170116) (w 0x185c083861e8063 0x5c24484030062 0x1d4034834108e6 0x185400285c9014a)) (q (w 0x29405a86270206 0xc6239861e800b 0x1631380050575 0x1ac410f81f30e89) (w 0x1722040c5610352 0x10ba045c4030ec2 0x1c9c2f040b5831e 0x1884045861c819b)))) (q (q (q (w 0x1f402180c28117 0xd0409282cd019e 0x97c12082fd0b92 0x187404580d30156) (w 0x22e09486c080fb 0x403e85cd0cf5 0x1d40028069014a 0x45c393823a80fb)) (q (w 0x33608b80cc8187 0x33411081a10471 0x1f61ad807c819b 0x1ca411c81510169) (w 0x12241a3802b023e 0xc3c18184130362 0x2d613f80c5077a 0x34e03a84030c41))) (q (q (w 0xef41dc86f10b55 0x40e04382fd0482 0x86c2fe808f0c45 0x4e2047c1f3046e) (w 0x5440c3876f003a 0x23c35887290472 0x23e01581bb023e 0x23c314836703e1)) (q (w 0x40c0698489068e 0xc3c181827f016a 0x1d4002822900d2 0x29403e80c5077a) (w 0x185c00b861c800b 0x1403a806900fb 0xd9c2f7400586b6 0x14018807480d3))))) (q (q (q (q (w 0x23e00b8616800b 0x332002c0050c4d 0xd742fa40b5822e 0x34e23c8672819b) (w 0x14081c47100e9 0x185c205861e800b 0x187419e8616820f 0x46e08b80cc821f)) (q (w 0x129c21c843701d1 0x1892074c3650952 0x1c0430e412988e2 0x6c436f823b024a) (w 0x118421381388257 0x1bdc2228147003a 0x4ac10181f50b22 0x14da00ec1bb0362))) (q (q (w 0x172400e812b88f2 0x7608183e30252 0x1882096c6b10295 0xfc4331401d803a) (w 0x111c1ec41378cce 0x178c1ae86068277 0x6c42e386df0476 0x14d20a0c01d08fa)) (q (w 0x4a40a0847d08f2 0x4b20a0c103003a 0x1bdc2e3860900b2 0x50410181f503fe) (w 0x50600e810307c6 0x740a0847d0c21 0x5063808662803b 0x175436f823b024a)))) (q (q (q (w 0x56e31181b108f2 0x9ea0b1c3f707ea 0x109c16485d50f1a 0x111423184610f9a) (w 0x80c37b81b10b22 0x1884187862303ea 0x9fc1fb83f502c6 0x4a408183e3003a)) (q (w 0x4a4262812a803b 0x33200ec103003a 0x176c07d81b10dbe 0x34e1f280d2819b) (w 0x7403a80cd0cee 0x34c03a40cd88e2 0x11c406684c50cee 0x11e433840cd803a))) (q (q (w 0xfac1f3815b098a 0x34e00e80cd0002 0x109c096818b08c1 0x17bc35880590b22) (w 0x7d424985f300ba 0x109c331405d840a 0x4b40c582e308c2 0x6b41ae861700b2)) (q (w 0x1644341800107c6 0x172402e800103ea 0xfac1f180d30796 0x74066800107ce) (w 0x33400083eb0b0e 0x19a202ec01d0926 0x3ca066c1250236 0x33403a823b07da)))))) (q (q (q (q (q (w 0x11c42ed805d003a 0x19dc0c786d281a7 0xfa41f682390ce6 0x33403a86b107c6) (w 0x7406981f50b22 0x1d623885db00ba 0x19dc33483ed0171 0x1d426284c70962)) (q (w 0x74238849305fa 0xfbc000407580ba 0x7402e80750173 0x17623c861e803b) (w 0x7600e88070251 0x1d633883eb0cdd 0x4ea00ec01d0c29 0x1fba066c1570dee))) (q (q (w 0x18e03380630322 0xe2a033c3250555 0xc8c01e40d381c2 0x3ce1f2822a807b) (w 0x22207dc37d05c9 0x6240314089897a 0x40e048838480c7 0x1c12037c10d00dd)) (q (w 0xfcc002410d8822 0x185408387608237 0x4a4299801c820f 0xf9c323401d88fa) (w 0xfbc337412987ea 0x1f32094c1290c8a 0x55422281a30072 0x1d62ad80748257)))) (q (q (q (w 0x4ee2ec80590c91 0x56e32483eb0c8d 0x18b20b1c18302ad 0xfdc22a416d8396) (w 0x5ee28f824a82eb 0x60e1bf82ff0625 0x2c626c80b10601 0x16420c2c01d0c31)) (q (w 0x62611c823b030e 0x89a0c8c0590db9 0x18e20cbc15102a6 0x1ebc0ad4199866e) (w 0x18ac1f6863482b7 0x69c2c8419b8c6e 0x6b60928776833b 0x2be18080af0161))) (q (q (w 0x1642058c7c106dd 0x8ec11c818d831a 0x6bc02b812100da 0xa0c00a824a836b) (w 0xfdc30b41b98512 0xe1c28c41c18c46 0x3a636880e8838b 0x6020eac40107ad)) (q (w 0x39406f4181830e 0x37e07a807b03b2 0x5c40b58079004d 0xa34147800f02a6) (w 0x11e418c87890856 0x1ec07a80df0936 0x1e5407a831c804f 0xec435f801d0cc2))))) (q (q (q (q (w 0x73c316407988e2 0x37e00e847b0b9e 0xc7431781cf0ba1 0x1e406f834d01ea) (w 0x1e61d881150226 0xa7c3ca80270639 0x9e1d883ad05ea 0x7423e81cb0c15)) (q (w 0x9c32e40df804e 0x182a072c3b10746 0x94c30240f5839a 0x37c07287e8822b) (w 0x154414140df803a 0x165429585330c56 0x96423e8541090e 0x11e43c882d50632))) (q (q (w 0x7430d80df075a 0x1e2403d80c081bf 0x1744060c795063a 0x39606f801d00f2) (w 0x3d403cc0790181 0x37c00e847d01ca 0x1e423886608183 0x198203cc0c1003a)) (q (w 0x30400e8471004e 0x37e0768660804f 0x37c3ce873d0c49 0x1e4091802705ee) (w 0xa7c150801d0182 0x1862013c3ad0762 0x9e013807988f6 0x1852060c1cd0b9d)))) (q (q (q (w 0x159c29d40df839e 0x3d6120853a81cb 0x54e19283930d9d 0x1ac179801b00c1) (w 0x80c2c881b50312 0x8ec11c86df01a2 0x49426381af00ae 0x1ae17b87c880c3)) (q (w 0x186426d878b0509 0xf641f186250c2e 0xc7c3b2825908f2 0x2a405b87d70086) (w 0x11c43e482d508f6 0x1b7c0c0832908fa 0x131c0d08239031e 0x1de436c4043824a))) (q (q (w 0x49419480430196 0x10c00d87b88087 0x49426381a10302 0xe34013401b8652) (w 0xca42c882b0804f 0x1aa021c125098e 0x10c2c8823b0362 0x18409284c70036)) (q (w 0x1da41da401b8652 0xca400d8393024a 0x1cc4151401b898e 0x6c0a98329004e) (w 0x12a200dc4c7024a 0x1f72013c37b086e 0x80c10f404387da 0x1ae0c2861a80c3))))))) (q (q (q (q (q (q (w 0x173a0a9c2dd0355 0x1c9c11b416b8392 0xc9c3cd4171823e 0x1e15480068303) (w 0x61620c84530371 0xc320c3c5850711 0xaf43604189847a 0x436265810c8357)) (q (w 0xf3a0dac6a10d55 0x5a0ecc3d104ca 0x13c22b4017899a 0x10641f284330916) (w 0x7861938318809f 0x11320f4c2810781 0x62e1ee83d70316 0x14420f5c32b0c71))) (q (q (w 0x167c3d483c70386 0x70e120867d0ace 0x78c0f780110d81 0x1e220f1c36906ae) (w 0x49435241f1871a 0x2cc0f7849883e7 0x78c39d41ef88d2 0x167c20c848b0192)) (q (w 0x16042c580e30b1a 0x9ac00f41e38b26 0x424081401f8802 0xbac26483ac8207) (w 0xa64176842c8213 0x7a046c24f011a 0x7540c5829d0596 0x13c3a686d4803f)))) (q (q (q (w 0x83404b8498809f 0x65411d823903be 0x13e2458419009e 0x14a204bc1d7044d) (w 0x1b6c18e41d581e6 0x7de04e82ae83eb 0x1c7a0fdc18f02ad 0x148428286ef091e)) (q (w 0x5bc0fd42038a46 0x5be0eb846508c6 0x15b42b481e90d39 0x7a61dc859d0b46) (w 0x14ea0fdc0bb0641 0x83e20c820787ca 0x30e08b85770185 0x1e620ecc20303b1))) (q (q (w 0xb2434642038996 0x85e05d869a8423 0x9a2019c0330f85 0xb6141828b005a) (w 0x8a10cc0bd0ff5 0x11341ed421f895a 0x89e13c831e844b 0x15f2115c0510db5)) (q (w 0x1af422a40e581ca 0x159c2cf8510845b 0xf940728456845f 0x137c3d440e58866) (w 0x159c33e82410832 0x75c0b28162847f 0xc7c148876282c7 0x86c07b416584ae))))) (q (q (q (q (w 0xba07bc10b034a 0x1a3c18b831108da 0xbbc14c402f8ada 0x14ac003410b849a) (w 0x1aaa003c4870b2a 0x6b20bfc68702fe 0xfc424341a5899e 0x58e0b1816e835b)) (q (w 0x7a2095c1510255 0x154046415187d2 0x2361f881e280ab 0xa5a0b7c4510309) (w 0x15020c2c059067e 0xaa0f1c6050902 0x78c31386050026 0x20440e58001003a))) (q (q (w 0x1b1c0e987508027 0x120400e85dd0002 0xaa0f1c0130b96 0x189c000853703a6) (w 0x78c06f8481003a 0x4c30a40df822a 0x15040d285368027 0x4c40a68428822b)) (q (w 0x185c1f786208263 0x4c40ab812b029b 0x58c0eb82eb05e2 0x133c0d882390476) (w 0x70408a83e3024a 0x55417482248263 0xfc09681850d06 0x2a40078441006e)))) (q (q (q (w 0x1e9c02a84810fae 0x69402c833f0e22 0x4c09281150262 0x74181830f01be) (w 0xdaa009c00107c6 0x154c14d848b03de 0x87411a403f89ba 0x2f400740558976)) (q (w 0x37e1fc86a68153 0x3fc169818f0891 0xec205fc0bf04ea 0x14fc2ac40ff8722) (w 0xd7432c411585fa 0xca405b858e825b 0x55604e80d08263 0x159c211815f0fbd))) (q (q (w 0x1374123415f8b3e 0x14c3eb807282c7 0x9441864073819e 0x74e25d80b4831f) (w 0x14ac37d82590641 0xe6439a41e38b2a 0x7be397860483d3 0x181210dc38f03e5)) (q (w 0x7fc30242258902 0x89e05e822683ff 0x1a7c11ac01d0e81 0x91e24286410676) (w 0x92e12382030c91 0x199c08b83610be5 0x3f42608679099a 0x7da126c24b021a)))))) (q (q (q (q (q (w 0xd842f9805300e6 0xef420b813b0e26 0x19e42668667018a 0x93412380fd0982) (w 0x19c209dc24b021a 0x92c086813b08e6 0x4ee23b8604821b 0x132c0cc870b00f9)) (q (w 0x6640f5806a80fb 0x185c03e86270996 0x864007407d8c46 0x24c05b87868333) (w 0x8661c6877e83ef 0x193a123c7e50d81 0x117c30e424b8002 0xd9c39485e4849b))) (q (q (w 0x186408d861a84a3 0xe8c1998327021e 0x188c239861f0e2e 0x46e385861c821f) (w 0x41431384cd0499 0xc2a082c10f08e2 0x1352126c80f09b6 0x1cc0154255820a)) (q (w 0x38c3ac85fd0226 0x79c30d857f0b3a 0x7c302862904da 0x11dc02c803b0c32) (w 0x189c12a85c908ea 0x11cc30f840308e2 0x41430a810f0c46 0x1df42f2401f8e2e)))) (q (q (q (w 0x1f5c09f800f06ce 0x93402b81230292 0xf04296846d0b72 0x16942a185690b02) (w 0x136c2bf81270b46 0x106431481e70dae 0x189c25a86050c32 0x1224238847708ea)) (q (w 0x187c30b83f30806 0x185438b801f08e6 0x7e311810f020a 0x11a01dc2f3076d) (w 0x153c3db40478a4e 0x1874357801e820b 0xbac0958250821f 0x111412841138362))) (q (q (w 0x1bd40d8811308c6 0x43c23881810c4e 0xff426484750c32 0x43e23b861d003e) (w 0x187408780ed0b91 0x179200fc45f003e 0x7c383410f86c2 0x44e0c782a2803f)) (q (w 0x91a091c35b0ca9 0x2d42f6412b8e1a 0x8fc18381c28303 0x8ba0c7c3f30832) (w 0x18120e1c4190482 0x62411741e78906 0x47401d41898832 0xb5c12482828077))))) (q (q (q (q (w 0x1caa08ec57d0a4e 0x70c11f81db03be 0x70e1f982410ace 0x5ea0edc2ed0545) (w 0x12d4047417b89ba 0xc64167879c811f 0x640b141df872a 0x1f9c349857e8033)) (q (w 0x8be00b861482c7 0x91e3ce82c90759 0xa5416a823d0d15 0x75412c8059030a) (w 0x10cc1dc841907ca 0x189c19e84170062 0x7c31041858c2e 0x11c42e4818503ab))) (q (q (w 0x5c1df862c830b 0xcf420b84890cd6 0x11cc012423d8746 0x8f408c80730e26) (w 0x185c19e841700b2 0x5c0c285cb08ea 0x3b431140258c2e 0x1cc3cd85d880e7)) (q (w 0x18a430b833d004a 0x6fc39d4025811e 0x15bc2b3859f0d8a 0x181418c82590a52) (w 0xf94002862f08ee 0x7c31a848b0832 0xcf43cd80170c6e 0x92002c0d50c4e)))) (q (q (q (w 0x5e30b801709aa 0x5c31880ad0c59 0x13043a0408f88e2 0x23c31c80170c3a) (w 0xe9411681d8815b 0xee43f387e106be 0x35620c848b07ca 0x115c12481790255)) (q (w 0x16041a8852902a6 0x16c42d9859f0ae2 0x11dc30280d50b5e 0x194c1f280170c9e) (w 0x35620c848b003e 0x81c36283510031 0x16bc16e82d90ace 0x106406a87b7020a))) (q (q (w 0x1d24327865907ca 0x5c00f80ad0ca6 0x18e4260855d00fa 0x66239861f011e) (w 0x6e203ec1fd0c09 0x8da047c419083e 0x1812056c239033a 0x5dc22c409b8136)) (q (w 0xb6c14540d58872 0x4bc30241058552 0x28e0518604825f 0x18120a9c1c70c09) (w 0x27c30240938126 0x4ce0998604813f 0x18120bbc1bb0415 0x6ec09c4135826a)))))))) (q (q (q (q (q (q (q (w 0x6163c086048273 0x18120cec6c30c09 0x13a430241b98f3e 0x22604486048377) (w 0x1812037c06f0c09 0x7dc30241bf8f66 0x70e0e18604838f 0x76632b801f0ca5)) (q (w 0xfc407482450115 0x129c233858d0ace 0x38c2548439086e 0x44095408b8b16) (w 0x122c20c80c906a6 0x162c071858d0b3e 0xfc41b185930b02 0x32617481da8023))) (q (q (w 0x3a074c3250c1d 0x11ec03541db812a 0x7600e862680d7 0x2b20fbc39503e5) (w 0x18439941fd898a 0x342030c4c5015a 0x7b431340ad8136 0x1c7418842078bca)) (q (w 0x10d4131868f0ada 0xdf41b2420b86ea 0x5d616f8174845b 0xc9c39281f104f9) (w 0x3540be87f483e3 0x162c071856d0866 0x7c206ac5930b02 0x15220bec01f0542)))) (q (q (q (w 0x4cc0a941f1844a 0x8e63908528846f 0x1d420dfc133037d 0x3d211ec04f023e) (w 0x37406640f587d2 0x1d0430c40cd843a 0x1c2409685f681bb 0x9163f28508825b)) (q (w 0x186a124c7010c31 0x187430c824d8026 0xca409287b884a3 0x27c0ff823684ab) (w 0x96e03e808284af 0x193c12b8627037e 0x186c04f825503ce 0x4940dd800e837f))) (q (q (w 0x1f40a941bb8652 0x6fc0dd861c84ab 0xd9c33f41bb8c36 0x79c278864f037f) (w 0x98602680c684af 0x26c2f687a31035 0x95c05e864f04c2 0x95e30d81e70376)) (q (w 0x69e26781a70475 0x95c09283290f8d 0x6ee30d81bb017a 0x58212ac09b04a9) (w 0x1ec05441618222 0x1ac40a181dd018e 0x8dc097821d0466 0x26c03e811704aa))))) (q (q (q (q (w 0x2a611287bc80f7 0x1e8c313807b0e11 0x9bc157407b83ce 0x105436482250266) (w 0x4ce0e3832d00b2 0x1ee0dd807b0c35 0x16620a1c09b00dd 0x7c43008233041a)) (q (w 0x1f408b81430cb6 0x1e8c313812d06b6 0x79c30d81b10266 0x6e2099c07b0376) (w 0x1f40a1c117033a 0xe8c268812d0136 0x18fc1ae85e8833b 0x79c3d1819c8373))) (q (q (w 0x1d243e2419d890a 0x6720e3c65b0caa 0x1ee0dd807b0266 0x79c09d85a10cad) (w 0x12a03dc1bb00f6 0x79c32b404b8242 0x676096864e8267 0x674000812d026d)) (q (w 0x2ac236873e833b 0x1bc1a283c30c02 0x10641ad858d0ace 0xc3c09381ad07e2) (w 0x3a037c11700f6 0x4bc11b80cd04e2 0x41f180750f7a 0x1bc12540758ca2)))) (q (q (q (w 0x199a037c07b07e2 0x7bc03a806f0246 0x4ec0a98089022e 0x8943d1862703ce) (w 0x4bc02a406f80f6 0x67202ac12d0cce 0x1ec0378055089e 0x1e8c0f381530112)) (q (w 0x8d43344055844a 0x4ec03d808900df 0x1d409d813280eb 0x1bc099405580aa) (w 0x67203ac07b0276 0x13c4249807503ce 0x134203ac18500f6 0x1d40a180550276))) (q (q (w 0xc3c12840558f46 0x79c03d86250746 0x15602a80758276 0x13c430e81e70e15) (w 0x49426786b28113 0x193a02ac0550112 0x7fc313807d0e12 0x1d412d808983ce)) (q (w 0xd6c02a81ff0c4e 0x1d40ff86270112 0xe1c0b1405580aa 0x9fc086806e8113) (w 0x4b2037c07b00ea 0x26c066c64f0f46 0x48e02a80750146 0x48c03787b10149)))))) (q (q (q (q (q (w 0x1be11283cb00f6 0x1ea093c3eb0001 0x4ec339412f814a 0x1ec093812f07ca) (w 0x26c066806f044a 0x1be03a80550146 0x4a402681350d91 0x3c00083e302b6)) (q (w 0x24c04f807b0c96 0x48c03783cb00aa 0x8d4091406f8276 0x2e433440cd80f6) (w 0x48c09d806f019a 0x19ba037c07b00ea 0x1b240a58135027e 0x2a4026806f0362))) (q (q (w 0x27c13f83f5001e 0x1d61f180550126 0x15404d82250281 0x188c1f8807b0026) (w 0x26c38486648153 0x7403780550146 0x642037c07b0026 0x1be054806f027e)) (q (w 0x26c03781b90c85 0x4c03a80550146 0x24c04f800f00f6 0x15404d805f00aa) (w 0x1ec052807b003a 0x4ec02a80a30c32 0xd9c05a85f080ab 0x190a02fc01f096e)))) (q (q (q (w 0x12dc062802501fa 0x2d42f7406f86b6 0x60203ac4b708e6 0x17ca03dc4b70ef6) (w 0x1d40768241041e 0x159c25b8181016a 0x1ec1b886810a96 0xbf402f835b06ce)) (q (w 0x1f9c039405f80de 0xe1c34084e10b6a 0x1be00f862105fa 0x18a403780810bf9) (w 0x1be2f2805f0c2e 0x17c42fc804f0bdd 0x1884027810680e7 0x1bc13f810d0c52))) (q (q (w 0x187402f801f0452 0xaea02fc35b0cfe 0x17e1b3805f099a 0x190a037c36700e5) (w 0xc0c00c807386b6 0xd6c3364019802e 0x6403980fd096e 0x186c1978229002e)) (q (w 0x5943eb401780be 0xcbc1014019816e 0x19b2039c05f0c36 0x1f1a03ac4cd096e) (w 0x1ee3be800f0db6 0x4941b380190bf2 0x1d4244801f0cda 0x17c30d832f06b6))))) (q (q (q (q (w 0x77c05a80828033 0x9fc197801f0032 0x186c1ad8075002e 0xbc43e4401980be) (w 0x7c05b800c80eb 0x2f43e3400d865e 0x3c3be806e8107 0x7c09284cd0106)) (q (w 0x3400c849d065e 0xef402f861b04fe 0x188c1ad861d002e 0x11cc337401980e6) (w 0x1df4034406f803e 0xcbc2398083001e 0x6400b827f001a 0xd6c0df805f0c36))) (q (q (w 0x187a00bc6190e0e 0x11d400b401988fe 0x53410f8616802f 0x189430e85fd0b72) (w 0x1e2418f837104de 0x89c067804b024a 0xf400b800f017a 0x1aa4007403d842e)) (q (w 0x17e0e885ac8097 0x65a034c1cf1031 0xcd4092821b01fe 0x13c4062825280e7) (w 0x20e30c862506b6 0x1cc2049c0a70225 0xca40fb409f8662 0x29e00f844a8147)))) (q (q (q (w 0x2fa054c41f02dd 0x12540de40b580ca 0x45405283b901ea 0x15642a58567102a) (w 0x90400e83e905fa 0xcb402c8294803b 0x67c20f86e8814b 0x53c2ab850d06d6)) (q (w 0x167c01f40b988d2 0xd5c1b48215086e 0x1db43a381b50b1a 0x1f6a01fc38707ee) (w 0xfc2f240bf80a2 0x1dac30e83350ae6 0x186412980ab01e2 0x1d741c3817f0002))) (q (q (w 0x38c187806b0c4e 0xfe1fb84870b16 0x4140f680450171 0x2cc36087df06be) (w 0x122c38683f70396 0x185401f8182808b 0x1c3428380af008a 0x1ac313848b02fe)) (q (w 0xb04295858106ca 0x164c2cf868f01c6 0x42c6858b0b2a 0x72c18783f7090e) (w 0x62fe8617070e 0x1a8a01ec04d0079 0x7b40b1403f809a 0x26004803c808b))))))) (q (q (q (q (q (q (w 0x52c0a481a90271 0x1aac3fc81aa807b 0xee439684a50d3a 0x5a409c404d8916) (w 0xffc09e8076815f 0x2ce092823a80ef 0x5dc03981e90545 0x2cc3da876703ae)) (q (w 0xcd402a81250186 0xcd43c740558362 0x3fc1cd82a280e7 0x1ce403a82a28173) (w 0x1ed203ac1250e6e 0x6c405981470d76 0x1cc3b380b907fe 0xec2039c125066a))) (q (q (w 0xe3c15140b98662 0x27e04f80b90732 0x46401a827701a1 0x1dd201ac3290136) (w 0x30c10281170352 0x28c12940b98966 0x47c03e85e0819b 0x346278802b097a)) (q (w 0x5c2078c1170dcd 0x30c0d481a1043a 0x1f5c0cc40c3897a 0x464056405380a6) (w 0x1fe0d7807e815b 0x1014052824f0095 0x12e06f813f04da 0x922052c2f10545)))) (q (q (q (w 0x7e42e486270172 0x46c30e84850106 0x20c066824c8107 0x2e6278808383f2) (w 0x4c401a40cd8576 0x18540158069072a 0x186c05c80cd0106 0x33406880cd0026)) (q (w 0x107401ac6190106 0x11ec08786268107 0xc8c0fa805101e2 0x94c0fc861d006a) (w 0x14405181f880a3 0x14601a81e704a6 0x1b62050c0a1001d 0xd842f285730126))) (q (q (w 0xe5430e839d0742 0x2401a832300a2 0x20c01a85c90646 0xd40f381cd03f2) (w 0x105402c810a80a3 0x24e1be85fc8107 0x1443b580db0c52 0x158430040a38c46)) (q (w 0x196c0e3837d032a 0x164c2c0876b06b6 0x121424984d1090e 0x14431440b98746) (w 0x1440b9865a819b 0x1bec23c85ee81a3 0x186409682df06ba 0x24c05d832104b2))))) (q (q (q (q (w 0x1dac2ca83710a56 0x28c31180d1090e 0x171406d85c28147 0x17643b5837d06ba) (w 0x14405185cf0bbe 0x10cc0f1815c8147 0xb7c2ff86350176 0x1daa068c5930b02)) (q (w 0x39c07c40db8126 0x2d403282f901ee 0x2140b08099001e 0x34406d80bb0206) (w 0xd6c1ac81cb01a6 0xd2c1b882b70746 0x1dac24380cd06fa 0x2e4316406580a2))) (q (q (w 0x5d415681cb0162 0x160406680650e92 0x121c3b585930696 0x19607082b700a2) (w 0x3341b881fb0125 0x94c03282730ed6 0x28c15182490c46 0x572032c1cd0c2e)) (q (w 0x15b421980d500e2 0x1c62c985810b16 0x1b9401482df0c42 0x121c15280d102c2) (w 0x1b92049c103010a 0x6dc06382090052 0x90c182815d0922 0x24c1e5802d03c6)))) (q (q (q (w 0x36c05d8103010a 0xdc42c5830f01a6 0x72c2c9858106fa 0x1bbc29084ff0c26) (w 0xdcc14d82df06b6 0x14ac3b5837b054a 0x33412984870b2a 0x185c311861900ca)) (q (w 0x12431340658492 0x94c1ad81cb0c2a 0x182049c61900ca 0x24c38040618222) (w 0x7f40c6823a8133 0x1b609084c500da 0xdf4300806102d9 0x14432d83610cb2))) (q (q (w 0x1b431640618bd6 0x16f402b81b30396 0x1841d582d505c2 0xd8432c85950abe) (w 0x26406085eb090e 0x24c0dc809300ca 0x834045805c80c3 0x3ec11685b900fe)) (q (w 0x17f431386eb0c46 0x162c07180e10c2a 0xd6c24385950abe 0x17603083a7069e) (w 0x5741fd84310081 0x1884016824109b6 0x14ac187802900e2 0xa62c985810b2a)))))) (q (q (q (q (w 0xb60b080d701d5 0x14c428185210051 0xd641a7835b05f6 0x9c21b80028053) (w 0x188c01686e50052 0x38430a86270dd6 0x164c2c0858b01c6 0x40402e835b090e)) (q (w 0x18406683a90396 0x185402480dc8007 0x172400181cb004f 0x92430c81cd0c2e) (w 0xc01381c08007 0x9240e681cb0b92 0x9e08b82328007 0x294264821902f9))) (q (q (w 0xeb410880a68053 0x1872016c4b5072a 0xc9c01640418dfe 0x12602c8052805b) (w 0x464024800d00f5 0x3602083270f56 0xa2024c47502d5 0xe5401683ad0212)) (q (w 0x1c1a014c327096a 0xae00680490056 0x58c12e8213030d 0x941dc80f30eae) (w 0x17c42fc85f30bde 0x7941b3835306c6 0x3b423984710c4e 0x314379861d0052)))) (w 0xc3c00f800d0056 0x6c6250dfe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,60452120723882431667167285),(1,7933054824775393484853),(2,616562149832732361868750528576),(3,544992734684454982),(4,7969961830873352577159),(5,117658348609669),(6,118205553582133),(8,933445177628180507861721980981),(9,123703179010133),(11,16711688345),(12,1744996),(13,1139534415212847257),(14,3800484190580992712726),(15,2040039),(16,65289853472973272644747325),(17,12986944728737324982289),(18,136904297742360),(19,7121298999746992775321),(20,140204444491991),(23,124832438029156795909070918),(24,2039908),(25,319787462467878951),(26,17114497145),(27,972869339471618183),(28,963883583378350217),(29,9445746394416463192209),(30,70126110122232100363993141),(31,65287639638490698140352542),(32,1835128),(33,99136086636478846428848196),(34,314474553079777633937710817309),(35,125732454672496590512660497),(37,1040457422434017433),(38,520010942184180883266804128604303265316908),(39,633883636688441236072824627301),(40,17114521721),(42,633902378433359637727403319449),(45,6936754982421794029713),(47,1720444884026368059),(49,8523359642336978264207),(51,1040455223679312073),(52,105563317805121),(53,2072790),(55,16710942820),(57,5192925804921088642680633773293721),(58,77380144799408473029222553),(59,16175128751),(60,2072660),(62,106115556941876),(63,869299194304897169),(64,140750441668765),(65,8892303538159263228057),(66,10268852361),(68,314474553079777633937241112607),(70,113945944534690003401089053),(71,54504919637412299927881258994663759942),(75,1144019321397559454),(77,86321931657268),(79,9445881507353623863456),(80,959350843269857414),(84,6653432572926306143529196893814833),(86,8302007697010741805108),(87,1026924629963341877),(89,9445746381770938777753),(95,1013427027099984005),(97,1148541612990898329),(100,123709689569481),(102,14429438073),(110,16913170529),(113,3383679),(114,38387564223370526038982704),(116,70126220946838673564442760),(120,7969862720892540354693),(135,10470006881),(142,125732454690528032190963780),(149,63140865403075486146672815893079564334),(155,8855464099249048592480),(156,1026915284114505781),(157,2039860),(166,126457259958377),(168,115154243088435036375621705),(170,7969952794534623781000),(172,114861087508177387602190381),(175,126035202730826948493983789),(179,633901471333153050184327495884),(188,13208337187768912715823),(189,30226466282644251840389124),(190,1121520016971981000),(196,8458299659200478544801664596746300),(197,9372026980913873797318),(199,126035128889805807785943093),(205,8855473093258928529472),(209,132506654728328),(210,1085491218744877209),(211,8892344059559652221088),(218,4686036011203483730014),(224,131954818097257),(225,126035128889805807785943092),(226,38387859348748909282582550),(233,1148550409083920537),(234,2039910),(236,116556286443604),(237,959350843269759108),(240,1121520017173307590),(243,1744948),(245,140754200223945),(249,9408852909568317464729),(252,12885893173),(259,138548934582325),(261,124825760307802113252712527),(270,140200686117036),(273,106115690905630),(274,1876020),(277,118207768879241),(279,136904298799168),(282,6510272597),(284,38387896287281850947977286),(286,348486532179303863010143132755383070400536),(287,1032479775865302696978226421780),(290,122115527869582896510910508),(291,633894821650777292974157529287),(292,14228357217),(296,117661972242528),(343,574473094970082794893887996036),(345,1040453574210543817),(459,123709487833241),(526,1745020),(642,216060075294796),(649,222657145061452),(652,4464575988282216226838),(654,3252549),(661,3514697),(664,217709342736460),(667,131956697145449),(668,1026930674324349033),(672,125357748330601),(680,8412616123095850721344),(687,3514721),(689,4464621031974131597329),(691,3416421),(694,3383655),(696,3449191),(703,14020097521898996146236),(704,3481969),(719,3416445),(837,279807698323500494243930701892),(839,3383639),(843,87421443301508),(876,968358042658717828),(886,178676679950412),(888,131956697178221),(889,2039892),(897,86867257270295),(899,2039932),(902,14020088513050473570349),(906,314474553079800153585719427120),(915,106115557081245),(916,9445746381770133455005),(931,4686036011203080994878),(935,13208364209916567396390),(950,206716307120201),(973,136905372737752),(976,206716307021897),(977,2072628),(986,9445746381771072995481),(989,8301994206003069091976),(1009,12618144960200965808201),(1010,1711436585125765173),(1011,14093884498193834369118),(1013,13909408043660213026893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x782015c1790065 0xb6193801f048e 0x195432880450bd5 0x17a2019c65b03b2) (w 0x17bc3f385af031e 0xd9c2f985f90be2 0x13c32840338066 0x11632d81d90caa)) (q (w 0x16fc11f8241008d 0x11e00f867500de 0x18a430f804f0c45 0x11e2398087008e) (w 0x177c2ec823d0ba9 0x11c30b40498bae 0xec08f80450092 0xdc41c982a30066))) (q (q (w 0x189c0be83e3005a 0x11d423981eb0912 0xc9c00f84cd08e2 0xb602086250052) (w 0x4aa019c7070c49 0x1a2c2b7817902a2 0x10640c780e5023a 0x11cc31985510772)) (q (w 0x18dc219862b0336 0x18f4245801f0c6a 0x18b41b183530052 0x14319403b88ea) (w 0x11d4316803b08e6 0xaa002c0290c7a 0x8e43a787150fca 0x11cc31983e50832)))) (q (q (q (w 0x16c42cf85710e1a 0x141b887e70b5e 0x18dc21980330916 0x34016863d0c6a) (w 0x1043128029003e 0x10431283270f36 0x7e11580ca800b 0xca400480bf03b5)) (q (w 0xca426780748053 0x189400b86148057 0x212002c00d000a 0x244042400d812a) (w 0x1bb2016c0cf0196 0x116c22c808f086a 0x10602d821c8077 0x5140a583fb0271))) (q (q (w 0x1fc3938201027a 0xce40aa4045835e 0x12604a80a0808f 0x51201fc03f0196) (w 0x2540248085006e 0x13e1b881f2806f 0x2cc01b81690439 0xde19a81250f6a)) (q (w 0x186a029c4bd013d 0x1bcc3124005800a 0x1761b3861880b7 0xce312803308ea) (w 0x1792030c4750c49 0x8d430c40338066 0x18630e800500c2 0x204381801d0061))))) (q (q (q (q (w 0x1840ea8615099a 0x16c00286250066 0x185400b85c88063 0x8bc30b80310c4a) (w 0x5e0e480610c4a 0x11cc055801d0c3d 0x17241a08119005a 0x1400b805b03aa)) (q (w 0x94312803300c2 0x160308625002e 0x1200bc5c9039a 0x564122401d8396) (w 0x5ec28e81790152 0x5429885130076 0x56021835f0512 0x189a012c0cd0c35))) (q (q (w 0x324074403180d6 0x196a01dc0670067 0x440024043806a 0x1ed404b80b28023) (w 0x18541cb81b1099e 0x140288017003a 0x186c30e862300ee 0x16401d40518c42)) (q (w 0x5c29c81370cbe 0x141f8844f07c6 0x214078800e8077 0x3e01680b7017a) (w 0xec30d804b0381 0x5c0028051089e 0x2bc039402d8c42 0x6c426780bf0166)))) (q (q (q (w 0x7e401580168077 0x6c30a402b800a 0x1014019401b8c4e 0xac311403380b2) (w 0xca015c61d0c36 0xa4010403380ce 0x167c2f286190afe 0x121c2c6808d0022)) (q (w 0x7e400d861f024a 0xca4015802d0066 0x74002861b002e 0x187400280250c42) (w 0xd9c00785e48023 0x185400d8619024a 0x5a010c0170652 0x74010400f801e))) (q (q (w 0x187430d801108fe 0x187401d86148023 0x9443118017093a 0x14008830f003a) (w 0xa629b80048043 0x49405f8697007d 0x5c19a86150bfa 0x12409f803c8057)) (q (w 0x101430a80bf0f76 0xac077800100b2 0x7400b861d000a 0xc3c12880210022) (w 0x59a010c0050022 0x12e422182f50106 0xcd400286290a82 0xa601483ff002e)))))) (q (q (q (q (q (w 0x185431484bd00a9 0xb60028043002e 0x6540d785630b71 0x1e842c68189006e) (w 0x1bc402982070c2e 0x187c09280c3097a 0x188c30a80310c52 0x11ec1878029005a)) (q (w 0x4c0108043066a 0x5c008861d000a 0x4940294013803a 0x4e23f80128043) (w 0x5c065800d019d 0xc3c0098250801b 0x4631080050022 0x1852009c117008d))) (q (q (w 0x74c3144029803a 0x364075402d802e 0x6840d481570bfa 0x5c08b8223004e) (w 0x16e4020807e804f 0x5c08b86170046 0x157c1e5801106f2 0x188c3b68595004e)) (q (w 0x27401686290c2e 0x9e0148005002e 0x4f411080630325 0x31a019c4470342) (w 0x16e402b80450016 0xcc2fe83790046 0x188c3b685950abe 0x4418782210c2e)))) (q (q (q (w 0x45c04e80050796 0x9c3938629002e 0x440878029005a 0x4c087400b8796) (w 0x2c02c86150047 0xf2c0088017003a 0x14012847b0c4e 0x1d1c23f85408017)) (q (w 0xddc0028233041a 0x6c41e580110016 0x960148017022e 0xb240c9823108c5) (w 0x4f41ed803905a2 0x9439381a3088a 0x6c41ff830f0bca 0x20400040258052))) (q (q (w 0x134400285e50c46 0x12741d18485004a 0x44005800508f6 0x441b080290796) (w 0x16401140018796 0x5c1e580110002 0x623d86270052 0x186a005c117001d)) (q (w 0x2c2f240018002 0x4007c32306c2 0x7430a83cb0022 0x1864000c41d002e) (w 0xf2c11a8010803b 0x92200ec61b003a 0x9b4157802901e2 0xcb40258059080a))))) (q (q (q (q (w 0x44000801d0006 0x600b80050796 0x7600b81d3021d 0xd4416f820b0029) (w 0x188412f801d0c46 0x16342cf85670002 0x1654295858b0ada 0x1424385930b02)) (q (w 0x2ac0278518802b 0x18740928335001a 0x5343148617002a 0x1418180010c42) (w 0x5601880170052 0x179401083610c39 0x16400980170c52 0xc400b8029002a))) (q (q (w 0x1f8c28240158c36 0x1c017868f09fa 0x6d412f858b0876 0x18840a68617090e) (w 0x6000800506ee 0x2ac30b81c50055 0x18740928335001a 0x1400a80010022)) (q (w 0xc400b80290452 0x6410380888003 0x18740d286230056 0x8a4009810f0022) (w 0x16423d80150052 0x186c01880170002 0x94424980dd0003 0x60188001000a)))) (q (q (q (w 0x1e000800b002d 0x1c2f2835d00f1 0x400b8029065a 0x2c23d80028017) (w 0x43a005c0050002 0x5c014832d000e 0x4600586270002 0x189c008800f0005)) (q (w 0x400b80290016 0x1b640064003800a 0xa40928009017e 0x4001861d0652) (w 0x1c2f2805d002e 0xc30e83290036 0x400b80290452 0x4ea001c2250003))) (q (q (w 0x43d140058002 0x2600081e6800f 0x1f2005c0010135 0x40e1400d8002) (w 0x7c00080ac801f 0x6194800b0232 0x189a005c0090c31 0x2c1ad8011800e)) (q (w 0xc30f40138c3a 0x340d387288007 0x360d884cf023e 0x3400080690c49) (w 0x4c00686150026 0x17941b3800a8003 0x186c00380010c4e 0x1892000c623000a))))))) (q (q (q (w 0xc3c1d1800904a2 0x600280130002 0x9b415983930315 0x4227849d080a) (w 0x2a003c013064a 0x17c026400d801e 0x15b4071857f06a6 0x162c3f5859f02be)) (q (w 0xfac21984870b1a 0x4400583b90002 0x1c310400b8006 0x342c640078016) (w 0xc00386170eda 0x1892000c0010022 0x630d8001000a 0xc3c1d1800904a1))) (q (w 0x1431280130002 0x2401a40018c52 0x286250002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h46 h58 h59 h64 h91 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1540,Z2681,Z3970⟩,⟨Z469,Z1819,(R u122 (R u121 Z2981 121) 122),Z469⟩,⟨Z777,(R u57 Z2080 57),Z3505,Z777⟩,⟨(R u85 Z1156 85),Z2395,Z3829,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1588,Z2768,(R (R Z4058 u27 27) u91 91)⟩,⟨Z500,(R u101 Z1895 101),Z3226,Z500⟩,⟨Z820,(R (R Z2222 u105 105) u123 123),Z3635,Z820⟩,⟨(R u84 Z1213 84),Z2425,Z3875,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1726,(R Z2832 u53 53),Z4104⟩,⟨(R Z559 u91 91),(R u37 Z1971 37),Z3303,(R Z559 u91 91)⟩,⟨(R u84 Z1021 84),Z2268,Z3708,(R u84 Z1021 84)⟩,⟨(R u28 Z1302 28),(R Z2562 u58 58),Z3914,(R u28 Z1302 28)⟩⟩,⟨⟨(R Z298 u69 69),Z1774,Z2907,Z4130⟩,⟨Z671,Z2029,Z3328,Z671⟩,⟨(R u21 Z1085 21),(R u46 Z2345 46),Z3763,(R u21 Z1085 21)⟩,⟨Z1507,(R (R Z2646 u113 113) u123 123),Z3940,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1546,(R u84 Z2686 84),Z4038⟩,⟨Z477,(R Z1843 u44 44),(R (R Z3103 u92 92) u123 123),Z477⟩,⟨Z804,(R u46 Z2135 46),Z3524,Z804⟩,⟨(R u85 Z1167 85),Z2404,Z3854,(R u85 Z1167 85)⟩⟩,⟨⟨Z88,Z1606,Z2792,(R (R Z4064 u27 27) u91 91)⟩,⟨Z510,(R u46 (R u37 Z1910 37) 46),(R (R Z3236 u59 59) u64 64),Z510⟩,⟨Z901,Z2256,Z3654,Z901⟩,⟨(R u84 Z1219 84),(R u46 Z2450 46),Z3879,(R u84 Z1219 84)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1735 u33 33),(R Z2854 u117 117),Z4110⟩,⟨Z613,(R u101 Z1985 101),Z3307,Z613⟩,⟨(R (R u84 Z1039 84) u92 92),Z2273,Z3716,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u28 Z1406 28),(R Z2590 u113 113),(R (R Z3924 u27 27) u91 91),(R u28 Z1406 28)⟩⟩,⟨⟨Z363,(R Z1791 u33 33),(R u57 Z2924 57),Z4138⟩,⟨(R Z719 u110 110),Z2042,Z3412,(R Z719 u110 110)⟩,⟨(R u85 Z1107 85),(R u46 Z2349 46),Z3778,(R u85 Z1107 85)⟩,⟨Z1514,Z2650,Z3949,Z1514⟩⟩⟩,⟨⟨⟨Z35,Z1562,Z2690,Z4043⟩,⟨Z486,Z1854,(R u57 Z3118 57),Z486⟩,⟨Z809,(R (R Z2191 u44 44) u59 59),Z3570,Z809⟩,⟨(R u85 Z1171 85),Z2412,Z3861,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1636,Z2806,Z4070⟩,⟨Z530,(R u101 Z1934 101),Z3291,Z530⟩,⟨(R u84 Z922 84),Z2260,Z3665,(R u84 Z922 84)⟩,⟨(R u84 Z1226 84),(R Z2484 u110 110),Z3883,(R u84 Z1226 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1756,Z2872,Z4116⟩,⟨(R Z617 u92 92),(R u101 Z1997 101),Z3311,(R Z617 u92 92)⟩,⟨(R u85 Z1060 85),(R u46 Z2332 46),Z3722,(R u85 Z1060 85)⟩,⟨(R u21 Z1449 21),(R Z2616 u59 59),Z3930,(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1801,(R u122 (R u121 Z2973 121) 122),Z4144⟩,⟨Z730,Z2051,Z3427,Z730⟩,⟨(R u85 Z1112 85),Z2382,Z3787,(R u85 Z1112 85)⟩,⟨Z1527,Z2658,Z3954,Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1574 u27 27),Z2764,(R (R Z4054 u27 27) u91 91)⟩,⟨Z496,Z1870,(R (R Z3180 u58 58) u64 64),Z496⟩,⟨Z816,(R (R Z2217 u105 105) u123 123),Z3613,Z816⟩,⟨Z1196,Z2416,Z3866,Z1196⟩⟩,⟨⟨(R u65 Z118 65),(R Z1657 u92 92),Z2815,Z4076⟩,⟨Z543,(R u37 Z1959 37),Z3298,Z543⟩,⟨(R Z934 u81 81),Z2264,Z3680,(R Z934 u81 81)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u57 Z2490 57),(R (R Z3902 u27 27) u91 91),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u84 Z187 84),Z1765,(R Z2884 u64 64),Z4122⟩,⟨Z647,Z2019,Z3321,Z647⟩,⟨(R u21 Z1077 21),(R u46 Z2340 46),Z3752,(R u21 Z1077 21)⟩,⟨(R u85 Z1481 85),(R (R Z2642 u113 113) u123 123),Z3936,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1811,(R u122 (R u121 Z2977 121) 122),Z4163⟩,⟨Z772,Z2062,Z3467,Z772⟩,⟨(R u21 Z1133 21),Z2389,Z3824,(R u21 Z1133 21)⟩,⟨Z1536,Z2676,Z3960,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1541,(R u84 Z2682 84),Z3972⟩,⟨Z472,(R Z1839 u44 44),(R u122 (R u121 Z2982 121) 122),Z472⟩,⟨Z780,Z2117,Z3506,Z780⟩,⟨(R u85 Z1157 85),Z2399,Z3830,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1589,Z2771,(R (R Z4061 u27 27) u91 91)⟩,⟨Z501,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3232 u59 59) u64 64),Z501⟩,⟨Z821,Z2253,Z3644,Z821⟩,⟨(R u84 Z1215 84),Z2435,Z3876,(R u84 Z1215 84)⟩⟩,⟨⟨Z141,Z1727,Z2837,Z4105⟩,⟨(R Z564 u91 91),(R u37 Z1972 37),Z3304,(R Z564 u91 91)⟩,⟨(R u84 Z1027 84),Z2269,Z3710,(R u84 Z1027 84)⟩,⟨Z1305,(R Z2563 u58 58),Z3918,Z1305⟩⟩,⟨⟨Z343,Z1782,Z2910,Z4133⟩,⟨Z698,Z2030,Z3339,Z698⟩,⟨(R u85 Z1103 85),(R u46 Z2346 46),Z3773,(R u85 Z1103 85)⟩,⟨Z1510,Z2647,Z3944,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1551,Z2687,Z4040⟩,⟨Z478,(R Z1844 u44 44),(R u57 Z3106 57),Z478⟩,⟨Z805,(R (R Z2141 u44 44) u58 58),Z3525,Z805⟩,⟨(R u85 Z1168 85),Z2406,Z3858,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1608,(R Z2802 u117 117),Z4067⟩,⟨Z512,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125),Z512⟩,⟨Z903,Z2257,Z3658,Z903⟩,⟨Z1222,(R (R Z2460 u44 44) u64 64),Z3880,Z1222⟩⟩,⟨⟨Z172,(R Z1737 u33 33),(R Z2855 u117 117),Z4111⟩,⟨(R Z614 u92 92),(R u101 Z1987 101),Z3308,(R Z614 u92 92)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u46 (R u37 Z2278 37) 46),Z3718,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u28 Z1407 28),Z2594,Z3925,(R u28 Z1407 28)⟩⟩,⟨⟨Z400,Z1797,(R u57 Z2925 57),Z4139⟩,⟨(R Z720 u110 110),Z2045,Z3420,(R Z720 u110 110)⟩,⟨(R u85 Z1109 85),(R u46 Z2351 46),Z3780,(R u85 Z1109 85)⟩,⟨Z1518,Z2652,Z3950,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1563,(R u84 Z2691 84),Z4046⟩,⟨Z488,Z1865,Z3158,Z488⟩,⟨Z810,(R (R Z2193 u44 44) u59 59),Z3596,Z810⟩,⟨Z1180,Z2413,Z3862,Z1180⟩⟩,⟨⟨(R u1 Z104 1),(R Z1653 u92 92),Z2811,Z4071⟩,⟨(R Z533 u27 27),(R u101 Z1938 101),Z3294,(R Z533 u27 27)⟩,⟨(R u84 Z923 84),Z2261,Z3666,(R u84 Z923 84)⟩,⟨(R u84 Z1227 84),(R Z2485 u110 110),Z3884,(R u84 Z1227 84)⟩⟩,⟨⟨Z182,(R Z1760 u97 97),Z2875,Z4117⟩,⟨(R Z640 u5 5),Z2009,Z3317,(R Z640 u5 5)⟩,⟨(R u85 Z1062 85),(R u46 Z2335 46),Z3742,(R u85 Z1062 85)⟩,⟨(R u21 Z1458 21),(R Z2618 u59 59),Z3931,(R u21 Z1458 21)⟩⟩,⟨⟨(R u1 Z414 1),Z1808,(R u122 (R u121 Z2974 121) 122),Z4145⟩,⟨Z748,Z2052,Z3430,Z748⟩,⟨Z1129,Z2385,Z3789,Z1129⟩,⟨Z1529,Z2659,Z3957,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1582,Z2765,(R (R Z4055 u27 27) u91 91)⟩,⟨Z497,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3208 u110 110) u125 125),Z497⟩,⟨Z817,(R Z2218 u105 105),Z3619,Z817⟩,⟨Z1197,Z2417,Z3868,Z1197⟩⟩,⟨⟨(R u65 Z125 65),(R Z1658 u92 92),Z2823,Z4077⟩,⟨Z545,(R u37 Z1960 37),Z3299,Z545⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2265,Z3689,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨Z1288,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3906,Z1288⟩⟩,⟨⟨Z287,Z1770,(R Z2885 u64 64),Z4123⟩,⟨Z648,Z2023,Z3322,Z648⟩,⟨(R u21 Z1078 21),(R u46 Z2341 46),Z3756,(R u21 Z1078 21)⟩,⟨(R u85 Z1487 85),(R Z2643 u113 113),Z3937,(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1813 u97 97),(R u122 (R u121 Z2978 121) 122),Z4165⟩,⟨Z773,Z2063,Z3496,Z773⟩,⟨(R u21 Z1140 21),Z2390,Z3826,(R u21 Z1140 21)⟩,⟨Z1537,(R u84 Z2677 84),Z3964,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1542,(R u84 Z2683 84),(R (R Z4034 u27 27) u91 91)⟩,⟨Z474,Z1841,Z3052,Z474⟩,⟨Z786,(R u46 Z2122 46),Z3517,Z786⟩,⟨(R u85 Z1159 85),Z2400,Z3833,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1600 u91 91),(R Z2778 u53 53),(R (R Z4062 u27 27) u91 91)⟩,⟨Z502,Z1905,(R (R Z3233 u59 59) u64 64),Z502⟩,⟨Z822,Z2254,Z3645,Z822⟩,⟨Z1216,(R u46 Z2437 46),Z3877,Z1216⟩⟩,⟨⟨Z154,Z1729,Z2839,Z4106⟩,⟨Z565,(R u37 Z1974 37),Z3305,Z565⟩,⟨(R (R u84 Z1036 84) u92 92),Z2270,Z3712,(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1313 u58 58),(R Z2565 u58 58),Z3919,(R Z1313 u58 58)⟩⟩,⟨⟨Z344,(R Z1787 u33 33),Z2911,Z4134⟩,⟨Z700,Z2031,Z3341,Z700⟩,⟨(R u85 Z1104 85),(R u46 Z2347 46),Z3775,(R u85 Z1104 85)⟩,⟨Z1512,Z2648,(R (R Z3945 u27 27) u91 91),Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,(R u84 Z2688 84),Z4041⟩,⟨Z479,Z1845,(R u57 Z3112 57),Z479⟩,⟨Z806,(R (R Z2165 u105 105) u110 110),Z3545,Z806⟩,⟨(R u85 Z1169 85),Z2409,Z3859,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u28 Z1611 28),(R Z2803 u117 117),Z4068⟩,⟨Z519,(R u46 (R u37 Z1913 37) 46),(R (R Z3260 u123 123) u125 125),Z519⟩,⟨(R (R Z906 u17 17) u20 20),Z2258,Z3661,(R (R Z906 u17 17) u20 20)⟩,⟨Z1223,(R Z2482 u110 110),Z3881,Z1223⟩⟩,⟨⟨(R u84 Z175 84),Z1749,(R Z2856 u117 117),Z4112⟩,⟨(R Z615 u92 92),(R u101 Z1995 101),Z3309,(R Z615 u92 92)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3719,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u28 Z1410 28),Z2606,Z3928,(R u28 Z1410 28)⟩⟩,⟨⟨Z404,Z1799,(R u57 Z2926 57),Z4140⟩,⟨(R Z723 u110 110),Z2048,Z3424,(R Z723 u110 110)⟩,⟨(R u85 Z1110 85),(R u46 Z2353 46),Z3784,(R u85 Z1110 85)⟩,⟨Z1519,Z2653,Z3952,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1569,(R u84 Z2692 84),(R (R Z4050 u27 27) u91 91)⟩,⟨Z489,Z1868,(R u46 Z3166 46),Z489⟩,⟨Z813,(R (R Z2194 u44 44) u59 59),Z3608,Z813⟩,⟨Z1182,Z2414,Z3863,Z1182⟩⟩,⟨⟨(R u65 Z116 65),(R Z1654 u92 92),Z2812,Z4072⟩,⟨Z539,(R u101 Z1941 101),Z3296,Z539⟩,⟨(R u84 Z924 84),Z2262,Z3668,(R u84 Z924 84)⟩,⟨(R u57 Z1242 57),Z2486,Z3885,(R u57 Z1242 57)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1761 u97 97),(R Z2880 u64 64),Z4120⟩,⟨(R Z643 u5 5),Z2011,Z3318,(R Z643 u5 5)⟩,⟨(R u85 Z1066 85),(R u46 Z2336 46),Z3746,(R u85 Z1066 85)⟩,⟨Z1470,(R Z2619 u59 59),Z3932,Z1470⟩⟩,⟨⟨(R u1 Z420 1),Z1809,(R u122 (R u121 Z2975 121) 122),Z4150⟩,⟨Z751,Z2054,Z3446,Z751⟩,⟨(R u21 Z1130 21),Z2387,Z3816,(R u21 Z1130 21)⟩,⟨Z1530,Z2661,Z3958,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1583,Z2766,(R (R Z4056 u27 27) u91 91)⟩,⟨Z498,(R u101 Z1889 101),Z3211,Z498⟩,⟨Z818,(R (R Z2219 u105 105) u123 123),Z3620,Z818⟩,⟨Z1202,Z2420,Z3873,Z1202⟩⟩,⟨⟨(R u65 Z128 65),Z1712,Z2824,Z4078⟩,⟨Z547,(R u37 Z1969 37),Z3300,Z547⟩,⟨(R u84 Z969 84),Z2266,Z3690,(R u84 Z969 84)⟩,⟨Z1296,Z2541,Z3907,Z1296⟩⟩,⟨⟨Z290,Z1771,Z2888,Z4124⟩,⟨Z650,Z2025,Z3323,Z650⟩,⟨(R u21 Z1080 21),(R u46 Z2342 46),Z3760,(R u21 Z1080 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3938,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z459,(R Z1814 u97 97),(R u122 (R u121 Z2979 121) 122),Z4166⟩,⟨Z774,(R u57 Z2067 57),Z3500,Z774⟩,⟨(R u21 Z1142 21),Z2392,Z3827,(R u21 Z1142 21)⟩,⟨Z1538,Z2678,(R (R Z3965 u27 27) u91 91),Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1543,Z2685,Z4035⟩,⟨Z475,(R Z1842 u44 44),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z475⟩,⟨Z787,(R u46 Z2124 46),Z3521,Z787⟩,⟨(R u85 Z1166 85),Z2401,Z3835,(R u85 Z1166 85)⟩⟩,⟨⟨Z87,(R Z1605 u91 91),Z2790,(R (R Z4063 u27 27) u91 91)⟩,⟨Z503,(R u46 (R u37 Z1907 37) 46),(R (R Z3234 u59 59) u64 64),Z503⟩,⟨Z883,Z2255,Z3653,Z883⟩,⟨Z1217,(R u46 Z2439 46),Z3878,Z1217⟩⟩,⟨⟨Z159,(R Z1734 u33 33),Z2850,Z4107⟩,⟨(R Z612 u92 92),Z1983,Z3306,(R Z612 u92 92)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2271,Z3713,(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1335 u89 89) u92 92),(R Z2567 u58 58),Z3923,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z346,(R Z1788 u33 33),(R u57 Z2923 57),Z4137⟩,⟨Z702,Z2034,Z3352,Z702⟩,⟨(R u85 Z1106 85),(R u46 Z2348 46),Z3776,(R u85 Z1106 85)⟩,⟨Z1513,Z2649,Z3946,Z1513⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1557,(R u84 Z2689 84),Z4042⟩,⟨Z480,Z1851,(R u57 Z3117 57),Z480⟩,⟨Z807,Z2170,Z3560,Z807⟩,⟨(R u85 Z1170 85),Z2411,Z3860,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1630 u64 64),(R Z2804 u117 117),Z4069⟩,⟨Z525,(R u101 Z1932 101),(R Z3261 u125 125),Z525⟩,⟨(R u84 Z920 84),Z2259,Z3663,(R u84 Z920 84)⟩,⟨(R u84 Z1225 84),(R Z2483 u110 110),Z3882,(R u84 Z1225 84)⟩⟩,⟨⟨(R u84 Z177 84),Z1754,Z2859,Z4115⟩,⟨(R Z616 u92 92),(R u101 Z1996 101),Z3310,(R Z616 u92 92)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u46 Z2330 46),Z3721,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u28 Z1413 28),(R Z2615 u59 59),Z3929,(R u28 Z1413 28)⟩⟩,⟨⟨Z406,Z1800,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4141⟩,⟨Z724,Z2049,Z3425,Z724⟩,⟨(R u85 Z1111 85),(R u46 Z2354 46),Z3786,(R u85 Z1111 85)⟩,⟨Z1520,Z2655,Z3953,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1573,(R u84 Z2693 84),(R (R Z4053 u27 27) u91 91)⟩,⟨Z491,Z1869,(R u46 Z3178 46),Z491⟩,⟨Z815,(R (R Z2195 u44 44) u59 59),Z3611,Z815⟩,⟨Z1191,Z2415,Z3864,Z1191⟩⟩,⟨⟨(R u65 Z117 65),(R Z1655 u92 92),Z2814,Z4075⟩,⟨Z542,Z1958,Z3297,Z542⟩,⟨(R u84 Z925 84),Z2263,Z3670,(R u84 Z925 84)⟩,⟨(R u57 Z1245 57),(R Z2487 u110 110),Z3896,(R u57 Z1245 57)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1763 u97 97),(R Z2881 u64 64),Z4121⟩,⟨Z645,Z2017,Z3319,Z645⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u46 Z2339 46),Z3749,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1475 85),(R (R Z2641 u113 113) u123 123),Z3933,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1810,(R u122 (R u121 Z2976 121) 122),Z4162⟩,⟨Z771,Z2060,Z3449,Z771⟩,⟨(R u21 Z1131 21),Z2388,Z3823,(R u21 Z1131 21)⟩,⟨Z1532,Z2664,Z3959,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1587,Z2767,(R (R Z4057 u27 27) u91 91)⟩,⟨Z499,(R u101 Z1891 101),Z3225,Z499⟩,⟨Z819,(R (R Z2220 u105 105) u123 123),Z3632,Z819⟩,⟨(R Z1203 u20 20),Z2421,Z3874,(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1723,(R Z2829 u53 53),Z4103⟩,⟨Z556,(R u37 Z1970 37),Z3302,Z556⟩,⟨(R u84 Z972 84),Z2267,Z3707,(R u84 Z972 84)⟩,⟨(R u28 Z1299 28),Z2547,Z3911,(R u28 Z1299 28)⟩⟩,⟨⟨(R Z296 u69 69),Z1773,Z2906,Z4125⟩,⟨(R Z665 u69 69),Z2028,Z3327,(R Z665 u69 69)⟩,⟨(R u21 Z1081 21),(R u46 Z2343 46),Z3762,(R u21 Z1081 21)⟩,⟨Z1500,(R Z2645 u123 123),Z3939,Z1500⟩⟩,⟨⟨Z466,Z1818,(R u122 (R u121 Z2980 121) 122),Z4167⟩,⟨Z775,(R u57 Z2076 57),Z3501,Z775⟩,⟨(R u21 Z1144 21),Z2394,Z3828,(R u21 Z1144 21)⟩,⟨Z1539,(R u84 Z2680 84),Z3966,Z1539⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
