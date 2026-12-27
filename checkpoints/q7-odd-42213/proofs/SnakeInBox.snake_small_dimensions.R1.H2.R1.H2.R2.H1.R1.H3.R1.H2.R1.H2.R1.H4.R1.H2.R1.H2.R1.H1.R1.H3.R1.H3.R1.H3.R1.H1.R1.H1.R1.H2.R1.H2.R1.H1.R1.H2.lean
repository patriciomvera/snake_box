import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2717823 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683683) (lf 57349) (lf 57349)) (lf 7084274890716363292816) (lf 7969930299079227113608) (lf 140754468831420)) (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 132505178595473) (lf 3178801)) (node (node (lf 47830433718291) (lf 2064619) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 86322065875085) (lf 35738356162593) (lf 1941739) (lf 10469531676))) (node (node (node (lf 1409359877) (lf 2064552) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 1053962173398220994) (lf 141304358904001)) (node (node (lf 113810124972175) (lf 14228717640) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 118761551593620) (lf 3547567)) (node (lf 100615582834823) (lf 106115557187741) (lf 9371950412022486253726) (lf 85771570872336)) (node (lf 105014166282383) (lf 1614019) (lf 62129856897071) (lf 12080889886))) (node (node (node (lf 4764803079) (lf 17047126142) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 6376005711) (lf 3293443)) (node (node (lf 1812111379) (lf 16107864176) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 119311441764553) (lf 3342667)) (node (lf 18143619768329) (lf 9298023808194401632412) (lf 130307497435301) (lf 9664552976)) (node (lf 35736342749201) (lf 56630151028807) (lf 62129856946257) (lf 1376291))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (lf 1433763) (lf 62128917192783) (lf 3424537)) (node (node (lf 86321931657349) (lf 16913268832) (lf 86321931657349) (lf 86321931657349)) (lf 12148048020) (lf 53332555816989) (lf 3359079)) (node (lf 120407194837147) (lf 140200686117051) (lf 62129454243913) (lf 117657945423896)) (node (lf 123705863954589) (lf 8486466154191170060422) (lf 141303419314353) (lf 14362001443)))) (node (node (node (node (lf 1106053) (lf 12886278208) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 8560262142083443753096) (lf 2089087)) (node (node (lf 86321394720901) (lf 1867843) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 123709085556881) (lf 3424567)) (node (node (lf 30238247673863) (lf 139654083887216) (lf 30238247673863) (lf 30238247673863)) (lf 1405158271937331224) (lf 123710025195679) (lf 3473785)) (node (lf 6936696433977169445004) (lf 11806208974138999439392) (lf 139104396091621) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 1474627) (lf 10000343173) (lf 10000343173)) (lf 56628540137479) (lf 6241755205) (lf 141304224555201)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 52232641372183) (lf 3227975)) (node (lf 118209782145171) (lf 139100906021021) (lf 1585320401457348640) (lf 11275468816)) (node (lf 122608365592731) (lf 117111747322053) (lf 110621361578709332567638062) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 109963377180726) (lf 10134560903) (lf 10134560903)) (lf 128104984289445) (lf 7449862223) (lf 3514795)) (node (node (lf 10403111059) (lf 15302574166) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 119311441666201) (lf 3473751)) (node (lf 10330428900450345582600) (lf 35738356211759) (lf 129757741613220) (lf 85772107743256)) (node (lf 35736342732825) (lf 56630687948871) (lf 62129454063665) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 123158187999296) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 53331750395921) (lf 3522845)) (node (node (lf 117108257235077) (lf 1925348) (lf 117108257235077) (lf 117108257235077)) (lf 34638441930791) (lf 1826911) (lf 3178861)) (node (lf 837756402579759250) (lf 106115691307167) (lf 128108608659657) (lf 10201423896)) (node (lf 106113677910161) (lf 44535120453641) (lf 9445818464107209818288) (lf 1867811)))) (node (node (node (node (lf 1204359) (lf 1736872) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 1679555) (lf 210015244501054)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 132505178546321) (lf 3309881)) (node (lf 47832447049751) (lf 12685107355) (lf 140202833862863) (lf 3219847)) (node (lf 846763051944411276) (lf 1153027620231151792) (lf 139104127590605) (lf 10469859356))) (node (node (node (lf 13221601413) (lf 14362771542) (lf 13221601413) (lf 13221601413)) (lf 96218610196615) (lf 15906513101) (lf 1157564758318907584)) (node (node (lf 6493974569610265067656) (lf 16913072200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 1540282755446259734) (lf 3424585)) (node (lf 118209782145159) (lf 106115557073053) (lf 141302345441489) (lf 9664225296)) (node (lf 8191210140627843104910) (lf 125907571875973) (lf 132507191861423) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 15302311990) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 14027448463) (lf 3211529)) (node (node (lf 15944596496389) (lf 131955757547606) (lf 15944596496389) (lf 15944596496389)) (lf 106114751733905) (lf 123709622395033) (lf 3277149)) (node (lf 972865490711134356) (lf 69823350956063) (lf 61029808136231) (lf 11275534360)) (node (lf 53330676293661) (lf 118211393167559) (lf 13577312605488242360368) (lf 548899))) (node (node (node (lf 110512261111943) (lf 15772155968) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 62128917192721) (lf 3227943)) (node (node (lf 117110136348821) (lf 15435915366) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835849238) (lf 69825498701911) (lf 3244399)) (node (lf 981886983952621714) (lf 140200551866527) (lf 132506789388489) (lf 139648178307096)) (node (lf 106113677893785) (lf 12101424440460528091144) (lf 2089175) (lf 876579)))) (node (node (node (node (lf 1597587) (lf 15436415078) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 1794255) (lf 141304359002353)) (node (node (lf 87420906365063) (lf 2064451) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 8855446076609906966672) (lf 3440961)) (node (lf 118207768879251) (lf 35738222026781) (lf 140202699612319) (lf 3473791)) (node (lf 86441664369572614550798358) (lf 1153027620096835744) (lf 9298226494919463764140) (lf 139648446742556))) (node (node (node (lf 7231862348606289805445) (lf 1474667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 15906480269) (lf 3195139)) (node (node (lf 7674638256168252850312) (lf 1867988) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 14564384919) (lf 3195211)) (node (lf 7896026205551422750854) (lf 139100905971885) (lf 1153045214564843680) (lf 117657408552976)) (node (lf 35736342749213) (lf 7822338331541218279556) (lf 8855513644349823500462) (lf 15771877406))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 16040714383) (lf 3293455)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497320616) (lf 1794139) (lf 3440993)) (node (lf 1269787) (lf 69823216672799) (lf 13208364209916567142438) (lf 10201096216)) (node (lf 53330676293649) (lf 118211393151111) (lf 141303419347153) (lf 13422362659))) (node (node (node (lf 92919001325701) (lf 13422362691) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 132505178595529) (lf 3195179)) (node (node (lf 7822230220957683957892) (lf 139653412798566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579666835849238) (lf 69825364451415) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 7084410014100092207262) (lf 1080992019110461640) (lf 11275567132)) (node (lf 106113677861009) (lf 114912455614661) (lf 1761463) (lf 16107044899))))) (node (node (node (node (node (lf 155655) (lf 17046986878) (lf 155655) (lf 155655)) (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 17181941948)) (node (node (lf 110512261177481) (lf 14362894422) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 123709085556937) (lf 3211569)) (node (node (lf 17044108140551) (lf 17046683755) (lf 17044108140551) (lf 17044108140551)) (lf 4362543159) (lf 105785658223678075989245982) (lf 3375481)) (node (lf 103914386186389) (lf 11806208975238779568176) (lf 1958123) (lf 13087506460))) (node (node (node (lf 4630585349) (lf 17047027838) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 1679437) (lf 141304358772929)) (node (node (lf 96217938911367) (lf 117661166649416) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 14295793812) (lf 3178821)) (node (lf 118207768879239) (lf 139101174472891) (lf 1843297) (lf 86871082516496)) (node (lf 87421577519247) (lf 1630403) (lf 69826572574799) (lf 100066161770526))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 7449747535) (lf 3326211)) (node (node (lf 1812127763) (lf 2064596) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 119311441764505) (lf 3178833)) (node (lf 10330428900450345598996) (lf 1564735) (lf 129757943210180) (lf 15771762704)) (node (lf 53328528793617) (lf 56630687899719) (lf 62129856913489) (lf 1376419))) (node (node (node (lf 9739988966106397196292) (lf 109964048269376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532079) (lf 53331750395977) (lf 3490073)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 53332555702301) (lf 3424615)) (node (lf 102815008776339) (lf 106115691372719) (lf 7047274569) (lf 123155503644696)) (node (lf 88521357598865) (lf 8486466157489704943750) (lf 9445818464107210014928) (lf 14362632278)))) (node (node (node (node (lf 1204357) (lf 1376323) (lf 1204357) (lf 1204357)) (lf 319523) (lf 647235) (lf 69826438225983)) (node (node (lf 95118293082253) (lf 1867971) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 132505178579089) (lf 3473719)) (node (node (lf 47830433718279) (lf 17047715966) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 123710025162959) (lf 3506553)) (node (lf 720662262378037388) (lf 106115557105825) (lf 132507057823917) (lf 123155772080156))) (node (node (node (lf 11074084997) (lf 1597620) (lf 11074084997) (lf 11074084997)) (lf 10846928735012479320070) (lf 7315497029) (lf 141303419248833)) (node (node (lf 44533509398543) (lf 13422649416) (lf 44533509398543) (lf 44533509398543)) (lf 1450033) (lf 188022797295686) (lf 3293511)) (node (lf 100615985488007) (lf 106115557138605) (lf 1585320401457250336) (lf 12080775184)) (node (lf 7010483411371519295630) (lf 125907840344261) (lf 132507192058031) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 14228570166) (lf 11208302727) (lf 11208302727)) (lf 128104984289417) (lf 14027448519) (lf 3547567)) (node (node (lf 84672462880915) (lf 126458199326806) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766673) (lf 123709622493385) (lf 3490135)) (node (lf 84122774184073) (lf 35738356211743) (lf 1062977070777794724) (lf 86871619387416)) (node (lf 53328528777241) (lf 56630687883271) (lf 13577312605488510992464) (lf 12215148598))) (node (node (node (lf 110510650499207) (lf 15302393920) (lf 110510650499207) (lf 110510650499207)) (lf 1053944579064430754) (lf 62128917192777) (lf 3522847)) (node (node (lf 117110136316053) (lf 16107995248) (lf 117110136316053) (lf 117110136316053)) (lf 34638441930775) (lf 53332690034775) (lf 3309933)) (node (lf 981871590655615122) (lf 140200686117039) (lf 128108608659625) (lf 15771828248)) (node (lf 123705863954577) (lf 57729259986953) (lf 9445818464106941382832) (lf 1867939)))) (node (node (node (node (lf 1335431) (lf 14362673238) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 1794253) (lf 1720444884026638398)) (node (node (lf 918828892453707908) (lf 1925315) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 132506252353681) (lf 3277117)) (node (lf 47832446984199) (lf 12819325083) (lf 123710025097375) (lf 3359103)) (node (lf 846764701413179532) (lf 1153027620231151776) (lf 139104127590573) (lf 15771861020))) (node (node (node (lf 11074183301) (lf 15033860192) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 14027432077) (lf 1157563658807279808)) (node (node (lf 7674566190327676371080) (lf 139651399532616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 122610110881943) (lf 3457353)) (node (lf 6715326495144419672198) (lf 139101174472877) (lf 1153045214564909264) (lf 13087408144)) (node (lf 8191210140627843072142) (lf 125908377247941) (lf 140203773452463) (lf 15302115358))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 1044928033423917192) (lf 14966972615) (lf 3227913)) (node (node (lf 1243008891726479364) (lf 16913186902) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 132504104607913) (lf 1008925627905638552) (lf 3211615)) (node (lf 972861642219094152) (lf 69823216705591) (lf 1612349146718330950) (lf 12080840728)) (node (lf 35736342700049) (lf 113812943986823) (lf 13577312604388730732592) (lf 1597475))) (node (node (node (lf 84122371432581) (lf 131954281152576) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 101553310987325458780586000) (lf 3309863)) (node (node (lf 117110136283269) (lf 15772467302) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973103861798) (lf 53332690001951) (lf 3285391)) (node (lf 1286173) (lf 105015642808479) (lf 132506789388457) (lf 86871887822876)) (node (lf 123705863938201) (lf 12101532526851584983048) (lf 2089143) (lf 1925155)))) (node (node (node (node (lf 873787397950718084) (lf 1376363) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 1925327) (lf 141304359002337)) (node (node (lf 96216999387271) (lf 2064579) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 119311307415701) (lf 3473729)) (node (lf 87421443301511) (lf 35738221912093) (lf 122609976598687) (lf 3506559)) (node (lf 86441664369572614550798350) (lf 1597507) (lf 1957999) (lf 10603487262))) (node (node (node (lf 1105927) (lf 1925300) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 1062963875027648652) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 15436775526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 14967038103) (lf 3244363)) (node (lf 1253401) (lf 139100905971869) (lf 9445746397715736690848) (lf 123154966773776)) (node (lf 53328528793629) (lf 8412634141899923931268) (lf 9372026984762365821102) (lf 131951999451166))) (node (node (node (lf 40133852209159) (lf 16912924726) (lf 40133852209159) (lf 40133852209159)) (lf 1433773) (lf 8781650092566125265038) (lf 3227925)) (node (node (lf 99516339626131) (lf 15033262176) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320592) (lf 6376104027) (lf 3473761)) (node (lf 10404369013426501148690) (lf 69823216607263) (lf 1071984270166769830) (lf 13087473688)) (node (lf 88521357631641) (lf 8486466157489772093634) (lf 141303419347121) (lf 13423108168))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 114912858284177) (lf 3260715)) (node (node (lf 1237015) (lf 16107044971) (lf 1237015) (lf 1237015)) (lf 12819292327) (lf 52232909938719) (lf 3457393)) (node (lf 85837127663781805736280076) (lf 9371810785588751548590) (lf 1925227) (lf 12080873500)) (node (lf 123705863905425) (lf 128107132035271) (lf 25233784888) (lf 16107462768))))) (node (node (node (node (node (lf 548871) (lf 1474728) (lf 548871) (lf 548871)) (lf 8265006124671624773776) (lf 8560262138234951729288) (lf 16980476092)) (node (node (lf 110512261243017) (lf 15033172035) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 114912724066449) (lf 3309873)) (node (node (lf 30238650343447) (lf 17047576702) (lf 30238650343447) (lf 30238650343447)) (lf 3825655833) (lf 123710025195735) (lf 3424633)) (node (lf 103914654638229) (lf 11806208975238779568160) (lf 1941613) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 12215287862) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 6241787981) (lf 141304224686305)) (node (node (lf 113810124955783) (lf 123158724870216) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 118761551593620) (lf 3227973)) (node (lf 100615985488019) (lf 103916399665309) (lf 53332690051153) (lf 9663963152)) (node (lf 105014032031895) (lf 1613893) (lf 69826572574767) (lf 105563719991326))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 97318121824393) (lf 6375989319) (lf 3350935)) (node (node (lf 10134659219) (lf 17047388286) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 123709622509769) (lf 3359063)) (node (lf 10330428896601853558792) (lf 35738356244535) (lf 129757943210148) (lf 131951059927056)) (node (lf 53330676293663) (lf 47833655336967) (lf 62129856913457) (lf 1474595))) (node (node (node (lf 9740205138888510980100) (lf 14228652096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1925295) (lf 62127843418185) (lf 3522841)) (node (node (lf 117108525703317) (lf 15436906598) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 12839366271999406604316) (lf 3457383)) (node (lf 120407194820755) (lf 106115691372703) (lf 7584161865) (lf 15302066200)) (node (lf 106113677910169) (lf 1646665) (lf 9445818464107210014896) (lf 15033172003)))) (node (node (node (node (lf 1335429) (lf 1597608) (lf 1335429) (lf 1335429)) (lf 1351843) (lf 12175328519692063703106) (lf 210015244632158)) (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 132506252353737) (lf 3506487)) (node (lf 47832447000599) (lf 4228341787) (lf 140202833862871) (lf 3539321)) (node (lf 846764701413228692) (lf 141300197728433) (lf 139104396091597) (lf 15302098972))) (node (node (node (lf 13221568645) (lf 13423247432) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 7315628109) (lf 1157564759124345056)) (node (node (lf 44533509398537) (lf 15772221512) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446959) (lf 188022797295638) (lf 3342663)) (node (lf 118208171532423) (lf 106115557138589) (lf 1585320401323032608) (lf 100065222246416)) (node (lf 8191075032088930599054) (lf 125908377215173) (lf 140203907735759) (lf 14228373534))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 14966989007) (lf 3383707)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 123709622493337) (lf 3539287)) (node (lf 720660063086346376) (lf 69823350956087) (lf 1892455) (lf 10200834072)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 13577312605488510992432) (lf 12885426211))) (node (node (node (lf 92919001325703) (lf 126456722931776) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 53331750363153) (lf 3162407)) (node (node (lf 99516339626117) (lf 2064612) (lf 99516339626117) (lf 99516339626117)) (lf 31339772698647) (lf 69825498701915) (lf 3342701)) (node (lf 981886983952629915) (lf 140200686117023) (lf 132506789404841) (lf 131951596797976)) (node (lf 123708011454623) (lf 57729796874249) (lf 9445818463007429755056) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 15033761888) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 1925325) (lf 141304358756543)) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 8855446076609906966728) (lf 3350935)) (node (lf 87421443301523) (lf 104466222637210) (lf 140202833862815) (lf 3383707)) (node (lf 1302559) (lf 9445602264933595480224) (lf 8855504637150434525356) (lf 131951865233436))) (node (node (node (lf 13221666949) (lf 1867956) (lf 13221666949) (lf 13221666949)) (lf 100616656707719) (lf 15906480325) (lf 3162371)) (node (node (lf 7674638247921714299016) (lf 14363033686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215908654132681342992) (lf 14564384967) (lf 3490121)) (node (lf 7895918115861830975622) (lf 139101174472861) (lf 1013431976446263456) (lf 109960827043856)) (node (lf 1318945) (lf 117111747289221) (lf 140203773255855) (lf 126454441230366))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957384) (lf 13893165199) (lf 3326217)) (node (node (lf 86321931657363) (lf 139652339056726) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 977398781112287384) (lf 3318163)) (node (lf 972865490711134344) (lf 69823216705567) (lf 1612349146718330918) (lf 100065759117336)) (node (lf 53328528744465) (lf 118210990497927) (lf 132507192107217) (lf 1335363))) (node (node (node (lf 92918464454789) (lf 16913006656) (lf 92918464454789) (lf 92918464454789)) (lf 11879686309) (lf 101553901283135817486237712) (lf 3326247)) (node (node (lf 6641530511650192507012) (lf 131956831289446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973103861782) (lf 69825498701903) (lf 3309935)) (node (lf 51131384569877) (lf 140200551833759) (lf 128108474212521) (lf 10469269532)) (node (lf 106113677893777) (lf 12101532530700077023240) (lf 1892567) (lf 1335403)))) (node (node (node (node (lf 1089541) (lf 1925288) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 1794243) (lf 141304359002305)) (node (node (lf 113809185431687) (lf 17046683715) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 14497259716) (lf 3506497)) (node (lf 100615985504407) (lf 1423171021246398492) (lf 140202699514015) (lf 3539327)) (node (lf 88521357615255) (lf 565315) (lf 69826572574823) (lf 10940039198))) (node (node (node (lf 1543577607) (lf 16107602032) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 1695823) (lf 3252619)) (node (node (lf 1204243) (lf 1736811) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 999917878962077846) (lf 3260747)) (node (lf 18143619768341) (lf 139100905906333) (lf 1153045214162190496) (lf 15302000656)) (node (lf 35736342749209) (lf 1630279) (lf 9372022478413690945710) (lf 16912728094))) (node (node (node (lf 13745036271621) (lf 139650191573046) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 1712209) (lf 3277077)) (node (node (lf 117108525670547) (lf 15772418144) (lf 117108525670547) (lf 117108525670547)) (lf 12617949348) (lf 14967070875) (lf 3490145)) (node (lf 87421711769747) (lf 106115691405495) (lf 1908841) (lf 109961363914776)) (node (lf 88521357631633) (lf 7896134315035445444742) (lf 132507057660081) (lf 1736739))) (node (node (node (lf 110512261111941) (lf 1736771) (lf 110512261111941) (lf 110512261111941)) (lf 11611185293) (lf 132506252353743) (lf 3309867)) (node (node (lf 17044108140563) (lf 16108052592) (lf 17044108140563) (lf 17044108140563)) (lf 12282290327) (lf 69825364418639) (lf 3482023)) (node (lf 88521223397525) (lf 1581121) (lf 893035) (lf 100066027552796)) (node (lf 123708011454617) (lf 128106595131529) (lf 141304224653501) (lf 2064419))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12215189558) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671490523280) (lf 8560262142083443769480) (lf 140754468831420)) (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 132506252353741) (lf 3359031)) (node (node (lf 47830836387863) (lf 16913399920) (lf 47830836387863) (lf 47830836387863)) (lf 4362543129) (lf 140202833862875) (lf 3449251)) (node (lf 103914386137229) (lf 11806208975238511067168) (lf 1639370194860736556) (lf 14228357148))) (node (node (node (lf 9463472261) (lf 12886376512) (lf 9463472261) (lf 9463472261)) (lf 56628540203047) (lf 7315529805) (lf 141304224686273)) (node (node (lf 927837190414786694) (lf 15302459464) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 1761367) (lf 3293509)) (node (lf 118208171532435) (lf 139100906021045) (lf 53332689952801) (lf 10939924496)) (node (lf 105014032031887) (lf 1459208065340948484) (lf 110620845065368920025317422) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (lf 128104984289447) (lf 7449731143) (lf 3449251)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 123709622509721) (lf 3424599)) (node (lf 10330428900450345598984) (lf 69823350956091) (lf 127558718357668) (lf 139647641436176)) (node (lf 18143888220177) (lf 56629748359175) (lf 62129856716849) (lf 1474723))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 62128917192781) (lf 3293467)) (node (node (lf 99516071190661) (lf 1867883) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 1567303803656044572) (lf 3506535)) (node (lf 120409073901723) (lf 140200686117047) (lf 132506789404901) (lf 126454038577176)) (node (lf 123705863954585) (lf 57729796874311) (lf 8892402629997261095088) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 13423149128) (lf 1597573) (lf 1597573)) (lf 1368227) (lf 1695949) (lf 210015244632126)) (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 123709085524113) (lf 3522871)) (node (lf 47832446984211) (lf 12819341499) (lf 123710025162911) (lf 3187075)) (node (lf 846764701413228684) (lf 869299194305052832) (lf 139104396091565) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 1736884) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 14027432133) (lf 1157564759124213952)) (node (node (lf 114910844690577) (lf 131954818023496) (lf 114910844690577) (lf 114910844690577)) (lf 35737416605713) (lf 188022327394326) (lf 3375433)) (node (lf 118209782210711) (lf 139101174472885) (lf 141302345490649) (lf 105562780467216)) (node (lf 8191210140627843104918) (lf 117111478853765) (lf 140203907735727) (lf 117658348077086))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957412) (lf 16040730831) (lf 3178761)) (node (node (lf 15944596496403) (lf 15772336214) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 119311307448473) (lf 3178845)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 61029942616103) (lf 10939990040)) (node (lf 53328528777233) (lf 98531217821735768159698950) (lf 13577312605488510795824) (lf 12886237248))) (node (node (node (lf 110511187370119) (lf 12885778496) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 62127843385361) (lf 3211559)) (node (node (lf 117108525670533) (lf 17047519358) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 53332690001999) (lf 3211631)) (node (lf 981886983818403986) (lf 105015911309471) (lf 128108608430249) (lf 16912678936)) (node (lf 88521223381137) (lf 12101532530700077023300) (lf 2089191) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 1867944) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 1695939) (lf 1153061708313116862)) (node (node (lf 9961593105863934074886) (lf 16107724912) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819243183) (lf 8855378520966094717072) (lf 3375425)) (node (lf 100615582834835) (lf 1548349) (lf 122610245099679) (lf 3441023)) (node (lf 86441664234464075638292494) (lf 1153027620231053472) (lf 9298240007368015970476) (lf 16912711708))) (node (node (node (lf 13221798021) (lf 15436513382) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 13758931085) (lf 3187075)) (node (node (lf 7674638256168252850316) (lf 15034122336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11216124826914795126800) (lf 119311441649815) (lf 3162443)) (node (lf 7896026202252887867526) (lf 103915996946589) (lf 1153045214564909216) (lf 14228258832)) (node (lf 18144022470681) (lf 125908377182341) (lf 9372026984762366017710) (lf 10604077086))) (node (node (node (lf 7305658333200028598407) (lf 15772074038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915941000) (lf 16040845519) (lf 3178765)) (node (node (lf 99516071190675) (lf 15302656096) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 1008925627905540248) (lf 3375457)) (node (lf 972865490711117960) (lf 69823216672815) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 53330676293657) (lf 127007083520135) (lf 141303419347177) (lf 1597603))) (node (node (node (lf 110510650499205) (lf 139650862661696) (lf 110510650499205) (lf 110510650499205)) (lf 12685025453) (lf 123709085573321) (lf 3162411)) (node (node (lf 7822122132367603810436) (lf 16913317990) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396146674501730326) (lf 69825498701855) (lf 3342703)) (node (lf 85835946946058649289785356) (lf 140200551768223) (lf 132506789159081) (lf 10940022812)) (node (lf 123705863938193) (lf 12101532530700077006856) (lf 1892535) (lf 1925283)))) (node (node (node (node (lf 872488965) (lf 16107503728) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 1925339) (lf 141304358904033)) (node (node (lf 96217938927759) (lf 17047249022) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 14497259668) (lf 3522881)) (node (lf 118208171548823) (lf 106115557187765) (lf 9371954918371161194702) (lf 83572547584016)) (node (lf 122606352326811) (lf 581699) (lf 62129856897103) (lf 11275583518))) (node (node (node (lf 2617319431) (lf 2064564) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 5436465223) (lf 3260675)) (node (node (lf 1543675923) (lf 1925332) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 123709622509781) (lf 3293515)) (node (lf 13745439023113) (lf 7084401006900703232156) (lf 130307766132933) (lf 126453501706256)) (node (lf 53328528793625) (lf 47834058006599) (lf 1974385) (lf 139648580960286))) (node (node (node (lf 40133852209157) (lf 12885450816) (lf 40133852209157) (lf 40133852209157)) (lf 1925293) (lf 53331750412361) (lf 3375385)) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 12617949332) (lf 14899962010) (lf 3514795)) (node (lf 102815008792731) (lf 106115691405471) (lf 7584161895) (lf 14228324376)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 141303419314385) (lf 1736867))) (node (node (node (lf 92919001391241) (lf 1736899) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 123709085573265) (lf 3326251)) (node (node (lf 30238247673875) (lf 2064491) (lf 30238247673875) (lf 30238247673875)) (lf 104465886920854) (lf 69825364418591) (lf 3539313)) (node (lf 103914654638235) (lf 35738356228145) (lf 909419) (lf 105563585773596)) (node (lf 123708011454609) (lf 128107668971721) (lf 17181941996) (lf 2064547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe121ffc3ff0929 0x201a486c1b90696 0xf0c255490f8606 0x214c2af88589223) (w 0x245618b86049227 0x245e076821505c9 0x9aa48cc3590c21 0x116a1b0c36106d6)) (q (w 0x5c428981b300a6 0x14e13182970536 0x12c2311c6230a79 0x1c54362491b89e6) (w 0x1a1a357c6af123b 0xbd432f891f8e2a 0x248e08681429243 0x2d2492c59d0c1d))) (q (q (w 0x2762108093013a 0xde630b85f306f1 0x127c2c480350775 0x5a2493c5ff093a) (w 0x197a0bec17d018e 0x51c2568929923a 0x191c38b86109257 0x44417a46478d8e)) (q (w 0x24be38a8712925b 0x12b2498c111095d 0x44427f89338c8e 0x142c1e884bc926b) (w 0x3cc1d784a0926f 0x246e083891a9273 0x20f441f85891069 0x230c2c488b89277)))) (q (q (q (w 0x7b43de493d9182 0x55249fc8e110ea 0xda4135494183ce 0x7940aa435f86be) (w 0x251610b82529287 0x251e1d682170a95 0x252641684cf105d 0x252e38987150e05)) (q (w 0x127a4a6c61d0c05 0x16242ff494f81d6 0x21d4439886b12a3 0x25564a8881692a7) (w 0x20524abc7110d71 0x25324acc811099a 0x1c5436b495b865e 0x14ac389c71312bb))) (q (q (w 0x229426788b692bf 0x134426688a092c3 0x153c2fd496192c2 0x17c4420454f8c1e) (w 0x25962af85d092c7 0x259e37286fd0d91 0x25a643184cf10c9 0x12aa4aec95d0d89)) (q (w 0x25b6326896b8d8a 0x1b724aec95d0955 0x192438d46dd8dbe 0xea61d4849c92df) (w 0x84410b88e904d5 0xf5425e4971841a 0x2124267884a92e7 0x25de1a6861092eb))))) (q (q (q (q (w 0x180a4bcc30305e5 0x247c34b497b8c36 0x1dec075878692fb 0x2606162826a92ff) (w 0x14f24c1c1db0359 0x16143024985891a 0x20440758804930f 0x2284075882c9313)) (q (w 0x2094075884a9317 0x263e2c48606931b 0x23124aec95d0a55 0xb724c8c84101d6) (w 0x3ac4604993842e 0x1b5435f4995907a 0x265e12c840d0cfa 0xe424ccc0df05bd))) (q (q (w 0x844172499b85a6 0x267e1978602933b 0xe5a4d0c1e50365 0x180a4d1c1e506da) (w 0x191433f49a5862e 0x8d417f467f84b2 0x15a4d4c365134f 0xcec30149ab846a)) (q (w 0x38c072882e935b 0x9aa4bfc97f135f 0x163430349b184ea 0x26d60ae801a9367) (w 0x3c44dbc33b05bd 0x26ee11782fe9373 0x209a4dec21705c5 0x95a4dfc83303fa)))) (q (q (q (w 0x94a4e0c21705a6 0x1c124e1c20d041e 0x271634c87058e0e 0xe624e3c50512e5) (w 0x12f24e4c2d30c4e 0x1c5437049cb8a1e 0x1c562c485e48dc3 0x95233ec67d04b1)) (q (w 0x12b24e6c56f0472 0x1b5c362c64d0d8a 0x6a4e8c52b139f 0x6a3d4c79d0f52) (w 0x27424e9c121022e 0xb4c12a49d589e2 0x274c42e49d78aee 0xcd41cc49d3913e))) (q (q (w 0x25f41c241f183e2 0x276e040814e93b3 0xbca178c97d05e1 0x2764179497d869a) (w 0x3840ab49d9869a 0x277e26e851e93bb 0x1d2a4f0c3ad0a8d 0x1c1c36349e3838a)) (q (w 0x12ac4f2c7170d8f 0x1ac638386b093cf 0x1a2638b87070d11 0x25aa4f4c61105e6) (w 0xce4135496b89e2 0x13c425549eb864e 0x27be0b084de93db 0x9aa4f8c5910a89)))))) (q (q (q (q (q (w 0xdea194c329067a 0xcf60d981ad0626 0x1b2a321c6450c85 0x36c16f46458dbe) (w 0x27d6235852c93e7 0x1b2c324868d05ed 0x1ad636f86b48c93 0xd7a332c64b0cc9)) (q (w 0x77c1cc83970662 0x27e6238852a93ef 0x18ee31e863b000d 0x17942f584310b31) (w 0x18f60af81ae8b33 0x9aa325c64b0d1d 0xb441c7468f8466 0x27f623583ee93f7))) (q (q (w 0x9aa35dc6bb0819 0xc9413549ff863e 0x1bf437d4337866e 0x27ba36dc6db0df7) (w 0xcc16f4a018a32 0x281613d82de9407 0x281e41383011049 0x64a359c6fd0d65)) (q (w 0x1843944a098112 0x28362c985449417 0x283e0eb81cb0efd 0x18d631b8635000d) (w 0x12ba31bc365071d 0x24a42574a118c92 0x25bc30649299246 0x1c1c33046cb8d96)))) (q (q (q (w 0x1e8a330c1430d32 0x17c0a4496f820e 0x2856066849e9427 0x14ac36b864d12d5) (w 0x285e1db854692d7 0x1936326868705ed 0x2da343c15d0319 0x2244da4a198116)) (q (w 0x126e24d8193031a 0x208a4dac3b70949 0x32a50dc81309e2 0x287e06e8a1d82ba) (w 0x2c405c808d0929 0x1cc0594a2183de 0x289603f80b89447 0x6b249ac3591269))) (q (q (w 0x255c3694a27818e 0x140e28186d3881a 0x288a4abc29f0161 0x2140ab4a238112) (w 0x27fe19589fe9453 0x2892515c27b0681 0xbc41c34a2585aa 0x28b6225853485e3)) (q (w 0xe22517c5850b99 0xd4430846618cc2 0x10c42f24a3189fe 0x164c1b04a338bd6) (w 0x28d619786010726 0x2e251bc2790c01 0x16743064a39813e 0x28f638387169477))))) (q (q (q (q (w 0x27fa501ca0305b9 0x9aa51fc32f1202 0xb72190c3210662 0xfca520c25d0442) (w 0xb041cb46af8d5e 0x29162cd85589487 0x1b8a523c4830a79 0x1bf43724a3d947a)) (q (w 0xb7c1878a2a8dcb 0x38c17246fd85c2 0x292614a83969457 0xd741b182cd04d5) (w 0x1c0a525c3930732 0x293e2568a4d923a 0xc52528c35d04d5 0x2794256431582be))) (q (q (w 0x29560af818c94a7 0x295e460859d1175 0x6ca4d8c2971361 0x3ac2504a598146) (w 0x297623783f694b7 0x17aa52fc4310a79 0x1a530c571091a 0x141425e46438c86)) (q (w 0x299604f81b294c7 0xb82533c0990171 0x28141704a69843a 0x2c0048138940b) (w 0x29b62ce85cc94d7 0x6ca34fc6a10d3d 0xa7e1b982ff053e 0x28c2537c3c30aad)))) (q (q (q (w 0x116a529c4ff14a6 0xd7c1cb4a718142 0x1c1c3714a7383da 0x1c1e237871e8dc7) (w 0x29d6199832304d5 0xbfa53bc4ff0f41 0x29ee1128a7986ca 0x17fa335c6a10cd5)) (q (w 0x13344a7453f8a7e 0x29fe2c085fe94fb 0x2a0619582cd0731 0x16f2541c32f05bd) (w 0xe8c1f145bd8b06 0x16e62c185b887c7 0xf6a2dbc5830b6d 0xe8c1ef43db8746))) (q (q (w 0xf761d183dc87bf 0xeea1dcc3a10771 0x131449b43bb8742 0x90e1078242926f) (w 0xf82120c20f0481 0x160c2dd43e18746 0x16562c085948b77 0x8822cbc5810b2d)) (q (w 0x83410f4221841a 0x88e1068222843f 0x26c2542c4c314b5 0x15f42c349b1841a) (w 0x8ae105822a8b0f 0xe9a116c20b0459 0xe7c1e743a7873a 0xf361cf83cc879f))))))) (q (q (q (q (q (q (w 0x169a2d4c57f0b51 0x4ac4d445a78afe 0x273603889cc9353 0x288a4e9c80313a5) (w 0xce451b4a2383de 0x29061338a40946f 0x14a493c41d124d 0xe8424d40538532)) (q (w 0x27600a809c8533 0x1a24dc641000d 0x18fc00346398c72 0x18fe33b8258800f) (w 0x962320c67904b1 0x1adc20642598cf6 0x19e635c840c8cef 0x103233dc6bd0819))) (q (q (w 0x1b0420646b78d7e 0x198e36f8662881b 0x19b2334c6a10cd1 0x1c3c31f466d8e1e) (w 0x19de38786768c7f 0x190231cc7110c71 0x1c4433c46418e22 0x194e38086528cf3)) (q (w 0x19c232dc7010cb5 0x1c0435246718e02 0x1a9638086a88d43 0x962003c6f3000d) (w 0x1bcc33d42598de6 0x196636a86588cf7 0x1a9a333c6d50ccd 0x1b5435546a78daa)))) (q (q (q (w 0x126e36a849a8d53 0x19d2355c6d50d6d 0x1a5432a46758d2a 0x1a56449801a8cab) (w 0x6a20bc4170035 0x1f4c00d43a18742 0xe6e1cd801a8d6f 0x6a1d1c3a30035)) (q (w 0x107400d44118822 0x1ae6406801a883b 0x6a35ec88b0035 0x21fc00d46bf90f6) (w 0x1b56430801a8d83 0x6a36fc89b0035 0x225c00d46f3913e 0x1c3e441801a8e03))) (q (q (w 0x6a388c8470035 0x1d6c00d47d3911e 0x2036443801a8eb7 0x6a415c82b0035) (w 0x1e0c00d47338e66 0x6600c84208037 0x10823c1c7d70841 0x54210400f801e)) (q (w 0x10863fb8782802b 0x1ada34ac7f70d29 0x1f541cd46b78412 0x1ae63e186b88737) (w 0x1afa35ec7eb0d79 0x1f7c36046bf8fb6 0x1b563e786d48d83 0x1bca36fc7ff0dbd))))) (q (q (q (q (w 0x1fec38046f39006 0x1c3e3f1870e8e03 0x1f4a388c7cb0e21 0x1d3c3ad47838fde) (w 0x1f4e3f3880c8eb7 0x1cca3ebc7c71055 0x1ddc00d47278e4e 0x1cce20989268037)) (q (w 0xa62029c01100a5 0x187451a429983ba 0x276004809c8fef 0xb84502802b0441) (w 0x48408b83a08443 0x20ae1a5892c901b 0x1c74423c64b05e9 0x21ee10b82e090c3))) (q (q (w 0x165443fc2830c05 0x94c13a82229107 0x9d611c856f139a 0x101a443c9c50709) (w 0x2092445c48d0aee 0xf0c41b488f8606 0x167441b4893905a 0x8541704897907a)) (q (w 0x227e2b288a69137 0x14ca441c8830bfd 0x28d6288892788fa 0x17fc24e84351105) (w 0x48408b86b8950f 0x2a2e1b183969513 0x27d2546c3a50945 0x130425049f583ae)))) (q (q (q (w 0xa5c15180b0951f 0x290401982dc9523 0x2a4e23583f69483 0x18ea520ca4105bd) (w 0x13b43084a9581fe 0x1184233840c952f 0x2a6e06d86c09533 0x174a54ec0d10291)) (q (w 0x15fc2e64987930e 0x145c4f74a9f8afa 0x57409380ca9543 0x1bac2c34aa381b6) (w 0x3fc17a46eb8d56 0x2a9e2768528954b 0x2aa642e836d0f45 0x2aa41b283670f7d))) (q (q (w 0xc7412c869286cf 0x1e003865c84b3 0x24a18ec4e1154d 0x7743bf465d886e) (w 0x16742aa46938e5e 0x37c079839a954f 0x2aae078849e9553 0x1b52556c0cf0935)) (q (w 0x2abe00780150032 0x241400780150de5 0x22403b80ba9563 0x299e0358a6680ef) (w 0x2ace04c808b0161 0x172a1aac3550c21 0x2a5255ac57d0afe 0x4b44b94a958212)))))) (q (q (q (q (q (w 0x2ade497861092e7 0x10dc55cc0310775 0x2aee07881930946 0x183a55ec4c1093d) (w 0x184a55fc28b051a 0x1b0a560c28b051a 0x11d623a86c38cee 0x155a003c00701a5)) (q (w 0xa242aa4ac3808a 0x11242a94ac5851a 0xcb43cb4ac7888a 0x10c5614ac9865e) (w 0x2b2e332870c9587 0xb72566c45f0d75 0x189c42c4acf865e 0x139a568c85b1086))) (q (q (w 0x19ec31d86d1019e 0x189c42f4ad38d76 0x183256ac899112a 0xd1c3084ad78afe) (w 0x186430e887295b3 0x21dc313890895b7 0x18844854add95b6 0x2b7656e890710ea)) (q (w 0x183256fcacb0bf5 0x2b8627a852b0886 0xe82571c0bf000d 0x11b41fb4ae5806e) (w 0x2ba606f86bc95cf 0x3c00c80150d79 0x2bb607986de95d7 0x28fa577c6b50e15)))) (q (q (q (w 0x128a578c32f0ffe 0x8345724af381e2 0xe244e285fa95cb 0x2abe4388aae938b) (w 0x180257ac4f50c21 0x2be619c8af78b1e 0x2bee0508481016d 0xe8a57ec6190c05)) (q (w 0x1bdc2d34aff8032 0x3c00a870e9603 0xe42581c8cf0032 0x247c17a4b0586c6) (w 0xcb407882de960f 0x3ec1de84bc9613 0x2c3606f849e9617 0x2bde13589eb15ed))) (q (q (w 0xeea587c33b0f25 0x13b43554b11801e 0x13b435d4b1389ea 0x645584b1589ea) (w 0xb041354ab1920a 0x83416e42cd859a 0x2c6657c8360962f 0xb8258dc2cd0721)) (q (w 0x3cc00d4b1d81ee 0xf5457f4b1f81e2 0x543804aff87a2 0x2c7a590c8fd0032) (w 0xd345834b1f81be 0x1ac2488406960f 0x2c1c34b83869647 0x1c4c3064b25869a))))) (q (q (q (q (w 0x16342ff47138a52 0xb0c04f80b6964f 0x3c419b82de9653 0x2cb604c80b09657) (w 0x2b9a520ca411635 0x11142954ae780c2 0x51a58dc45f07de 0x3c41714b2f80b6)) (q (w 0x2cce338822c9663 0x2cd6082834b05e9 0x14aa59bc4350775 0x1641284ac7958e) (w 0x110c21f85529673 0x1b52563cac70887 0x2e405d80990112 0x1a403a86d49677))) (q (q (w 0x2cfe1de83ee967b 0xe7c1ce83ef10f1 0x2d0e15783889683 0x1c2a5a2c5f11045) (w 0x4442564b478dba 0x2d2e26784a09693 0x2d3e4c48b4d875a 0x203c5a8c8171022)) (q (w 0x201c2fb88191222 0x1b1c08381110ea2 0x155453d879e96a7 0x1b8c25680fb16a6) (w 0x129c2f98a1b0d8e 0x14aa53dc5f71032 0x24a5a9c1d508da 0x2d5605b80b9004e)))) (q (q (q (w 0x14ea5abc0fb05fd 0x11541f1453b88ee 0x1ec073815696b3 0x2d6e497892480f7) (w 0x12b25aec6250bfd 0x17dc40c4b5f89fe 0x2d8e53e881096c3 0xc8c53a82cd1515)) (q (w 0x2d8c4024a4b9496 0x2d962f9880696c7 0x20624e8c46b13a1 0x1b8c2aa4b679222) (w 0x14aa5b4c6130e2e 0x8ec17f4b6b968e 0x292e3138a4a96db 0x18425b7c91d1221))) (q (q (w 0x247449784ad05d6 0x2a265348a8896e3 0x78c5b9c11b02a9 0x16743094b7580ce) (w 0x2a041b0839296ef 0x203c2b1881896f3 0x544024815696f7 0x2dfe2f98a1a96fb)) (q (w 0x2a0a5c0c55f103d 0x208a5c1c8051312 0x2e0c4104b858c3a 0x2e1e19788209707) (w 0x162e2c5821b0a89 0x207a5c4cb710dad 0x4443624b8b8aca 0x2e3e2fc8b7e971b)))))))) (q (q (q (q (q (q (q (w 0x14aa5c4cb890a55 0xbfa5c8c1c509e6 0x205c11283431512 0x1b9438d85570c22) (w 0xf0c48886c90c8a 0x17cc40c88230ac6 0x26242538b7f0bee 0x2d8c40a890f100a)) (q (w 0x2e0c4048b51101e 0x204c2fc890e9513 0x243e5c188091512 0x1d42544c0fb0959) (w 0x25325a8c90f060e 0xc145b24b63866a 0x18325bfc90f0ea2 0x157c2ce8a7b0e2e))) (q (q (w 0x17e42fb88131032 0x20243018627103e 0x201c5bf882316a2 0x20844878751060a) (w 0x2d444048805170e 0x2d4608684ac94f7 0x190a5bfc3350c05 0x103425681010216)) (q (w 0x2e4e2fb88069707 0x2e564978a3b1031 0x20225cbc9670aad 0xd4c3074b99860e) (w 0xc145c7880686a7 0x2e3e487875114f6 0x132c5cdc3ad0939 0x2e7e25f849e973b)))) (q (q (q (w 0x12ba52ec06114b9 0xf0c2574ba1923a 0x14d422e85d09747 0x2e1c3018820974b) (w 0x2e9e3148820970f 0x2e1e5c78815170e 0x183a4f2c9e51475 0x2e1c4024b8f947a)) (q (w 0x243e48787511732 0x12ba5c3c20b05e5 0x1843984b99821a 0xe7c22e849307e2) (w 0x2c145284ba9873a 0x247c3814a518722 0x2eae1a6889c960b 0x2eb624e8035093d))) (q (q (w 0x1e9a4eec07913b9 0x50a5d7c78102c2 0x127a5d8c30103ae 0x2eac42f4bb39552) (w 0x2ede1808386976b 0x191a5dcc0c70735 0x2e625ddc4f1069a 0x211c3664bbd873e)) (q (w 0x2efe2d78616908f 0x2f0630b82a70365 0x22525dcc0e91771 0x16440588891382) (w 0xfbc1f8855d0aca 0x21f21f8c39d073e 0x15944fe49c1899a 0xb7a4fec39d073e))))) (q (q (q (q (w 0x2264197887d1552 0x2e643ac4bc39052 0x21e426084cf1102 0x1c2c48e86b513fa) (w 0x21e25e2c39f0e06 0x17ec2b28889075a 0x2f1624f84a3178a 0x2f14554caa91051)) (q (w 0xe125e3c30310fa 0x17fc18b86191756 0x16244444bab8c0a 0x7140e88bae9793) (w 0x153c2fa888c975f 0xd344f689791102 0x247c48e892f0e0a 0x186434b8699113a))) (q (q (w 0xc0c1cf85ff1756 0x2ebc5d5cbc90a9f 0x2ebe44c8bc7112a 0x2f1e3128bc90bfd) (w 0x2ece43e8bb31051 0x29365cc8a4d0bf5 0x21e43ac88810aca 0x20a45ce8a7d097e)) (q (w 0x22545d9888910fa 0x2264181839f178e 0x21e25d7cbaf110a 0x1594444887d173a) (w 0x124c29c4bcb8bf6 0x123443c4bcd8c4a 0x217c5d78844979f 0xe7c4984baf9786)))) (q (q (q (w 0x2f465e288949263 0xc0c5e28bab1129 0x18645df8af697a7 0x202a5eac8910faa) (w 0x20a44448bd790f6 0x13c43234bb99772 0x21f25ecc39f13da 0x19643424bb99772)) (q (w 0x2ac2e48097056e 0x14ac2fd826f0512 0xe141c389790336 0x192c33586d70e06) (w 0x102c366891d0d3e 0x7141a58303000a 0x25e2858a2c800b 0x2ae28584770a69))) (q (q (w 0x185a0cdc39f095d 0x1fc405440b8a22 0x11b439881f9029a 0xcd430345c987e2) (w 0x1a1604281528cb3 0x1282516caef0bf5 0x145430b44a1875a 0x16b428e861697b7)) (q (w 0x1c0c48e8b9897bb 0x164c199860097bf 0x2f8e188860297c3 0x26da5d4cba9179d) (w 0xddc5ea4bcf818e 0x2f5644887d515ee 0x2e6448e87031795 0x22025e5c305073e)))))) (q (q (q (q (q (w 0x2f5444a8bcb0be2 0x21f25f2c61b0a2a 0x2e3c2a94be7897e 0x17d4446855f0b3a) (w 0x2e3e1cf8bcb1102 0x211a5d9cbe71765 0x2ecc4408b99021a 0x58c5f2889d069a)) (q (w 0xb7a0b1c305073e 0x21140b1816d0622 0x2ee45e78759018e 0x2ebc5e1885f1132) (w 0x2ebe10b89e082c7 0x31c5e94bb390f2 0x2f962c4854497a7 0x58c4428bd310f9))) (q (q (w 0x1d645e787810392 0x2f0c42f88451772 0x22220b1c8291132 0xe6c55484a3076e) (w 0x2ef20b1c16310fa 0x276a1cdc10d108e 0x1fc0a6484783c6 0x72c49449db83c6)) (q (w 0x179a494c10d073e 0x1a5c4864aa98b56 0x2f0e1a689249773 0x14ca5e7c4350b29) (w 0x6ca5e9c45d09d2 0x1840a34be98236 0x217c398830117d7 0x2fb60da81ed03d6)))) (q (q (q (w 0x2f625f7c3ad0a85 0x13c44bb4bf1869a 0x2fd630e889897e7 0x1c2c2fd830310be) (w 0x2fde4fe85650d6a 0x2fdc44a86191131 0x1b412a4bf790f2 0x27f45f88ad497f3)) (q (w 0x22744f686c90d66 0x2fde1cf887917ee 0x46c4a184cf10f9 0x2fec48c87a697f7) (w 0xc1453d875900e2 0x191438d84f110be 0x25125fdc39f13da 0x2234405823900e2))) (q (q (w 0x2b5444488290b3a 0x2fec2fd855d0c1a 0x247432287030e36 0x25161cf84f113da) (w 0x217c4a28bf51139 0x133c52d494597ee 0x2ec40668bd697eb 0x4345cc86cd0cca)) (q (w 0x20a41d68bf50eb2 0x25141cf888910fa 0x2516422816317ee 0x2272547c3ad151d) (w 0x15945164bd78be2 0x146c00a4a2d93fa 0x2fde260849c97eb 0x28b443c8bfb875a))))) (q (q (q (q (w 0xc1456a888910fa 0x2ffe26083a897fb 0x1f541af8a5904d5 0x16242a74a599122) (w 0x75c5d586308a9f 0xdf429186090c5e 0x2514440875917fa 0x25144408bd7108a)) (q (w 0x2eae072849e8c5f 0x130c5ebc94f1051 0x30064408bfd90fa 0x5aa601c4c31755) (w 0x2ffc25e84dd17ea 0x253a5fac01107aa 0xd7c1c74c058986 0x2514600862e980f))) (q (q (w 0x25165f1816e8c5f 0x21f2600c01109ba 0x3ac0a64c0997ae 0x217c414806d03ca) (w 0x302e08d83031016 0x3004300831117a9 0x227444a89ad0b12 0x217a5eacbf1145a)) (q (w 0x20a40758bd51506 0x21e460588991112 0x300643e8c09099e 0xd64197894d1139) (w 0x302e17a88991052 0x2e2606c4cf093d 0x11b4169873103f2 0xfc444a804f08ba)))) (q (q (q (w 0x303443c89fd0b92 0x29ec414806d01d6 0x192c359885f1816 0x24c436686c9000a) (w 0x30043d3811109e6 0x5645fe888110fa 0x16317884502c6 0x26f20acc7030bf5)) (q (w 0xfc644c8889065e 0x22622e4cbf71101 0x2fd24fec829133e 0x28b443c887d0982) (w 0x4b42ff8bc9112a 0x2244301831102d2 0x1d6444c83050022 0x58c422862f000a))) (q (q (w 0x60c5e48bd094f7 0x29ec43e86030bfe 0x18bc0028759060a 0x2eca0c1c899108a) (w 0x1e9c2ae880b17aa 0x21f4414882b0bf6 0x247432587031112 0x60c4408bbd0d9a)) (q (w 0xc144fe885f1132 0x58c31780050eb2 0x2f2c44a4005908a 0xcfc53e8759178e) (w 0x180c2ff83110506 0x13345eb418386fa 0xe6c3ac8005110a 0x60c30d889d069a))))))) (q (q (q (q (q (q (w 0x1444288450606 0x18a44cf88288307 0x22140c1885f0c5f 0x2eaa0c1c87d000a) (w 0x22140c1887d099a 0x2ed41cd49fd800a 0xe6e18286290c36 0x1d641cd89ad1051)) (q (w 0x2214422818313fa 0x18a45bf4183800a 0x1374287816a93fb 0x1376314894482d7) (w 0x59c52c83330c05 0x59e314812d03da 0x13740b38be302d1 0x27f4008816b0c52))) (q (q (w 0xd345c7889482cf 0x217c2f8889d178e 0x180a0b3c75902ce 0x59c440416b82fe) (w 0x58c00288850306 0x297c3034163908a 0x18a40fe853682cf 0x58c2638c0889bb)) (q (w 0x1444281831102 0x58e2878972800b 0x2ea45a085651129 0x21f20c1c87908ba) (w 0x1444c494581d6 0x120c1d58400800b 0x29665f384d493fb 0xe1252fc4cb10f9)))) (q (q (q (w 0x14e253dc34b037a 0xe6c5f6889d0a2a 0xbd444c87a7069a 0x192c0868305166a) (w 0xe7c5cc86cd0cca 0x2e6436486b30306 0x21e41cf84bf1102 0x297c422813b14b2)) (q (w 0xe6e16985ec8307 0x2262359c629133d 0x60e0c1885f0c5e 0x60e0c189c10eb1) (w 0x85c2a285891131 0x3ac250462f9016 0x18bc2b9880a9383 0x24dc4e380148c5f))) (q (q (w 0x18be3178888938f 0x2966127829d072d 0x48c1ea89fd138d 0xa142cb49c780de) (w 0x27f610e85468b2f 0x297e0c18b9b10f9 0x22225a0c50509bd 0x127c43e4a5f94be)) (q (w 0xd345c741838306 0xe625c7c5f1113a 0x18a40ff8ba985a2 0x1cc45c7885f065e) (w 0x2e641f9888100c2 0x1c0c385891d0d6a 0xc1444c85fb1016 0xe741cf80eb0eb2))))) (q (q (q (q (w 0x60c43e88790aca 0x2114317889514be 0xe761a683828307 0x185a52fc50709bd) (w 0x20a25c7c44d089e 0x10bc24e41838306 0x14860f38520885f 0x2ece159846f0ba1)) (q (w 0x184a5dac34d0c1d 0x3ec17a4bbd92be 0x8860428220978f 0x17ea5e4c4790bd5) (w 0x18bc4144bcb8aba 0x22545e2887c8c5f 0x221442283050c5e 0x24a42e44bc58306))) (q (q (w 0x2f1406680f10f02 0x21e443e8829075a 0xc143178895145a 0x22240c18885108a) (w 0x18be26789c08b93 0xca40c680e510f9 0x1f540ed81af06ee 0x17243ac80051122)) (q (w 0x1e9c4f6889d1132 0x13a40cd80fb1262 0x22141cf88450956 0x153c44a419b8306) (w 0x21f43178879145a 0x1d6442281d11112 0x217c0c188850b92 0x153e414889912b6)))) (q (q (q (w 0x1cc43d384711721 0x22540f781db0dae 0x66c57e818d123a 0x1d64002833b01c6) (w 0x217c0c188850b92 0x16414889912b6 0x16002854f0f01 0x2b543178a2d10f1)) (q (w 0x7941c9888910fa 0xd0c1ac832f0f4e 0x22745f88bd910be 0x1d644228829000a) (w 0x60c44288990b92 0x17244a28758800b 0x217c41483f11052 0x211400283031016))) (q (q (w 0x17245fe8758800b 0x21ea002c0051102 0x364250418381ae 0xfc603781548337) (w 0x18944c7454f8242 0x1cc630c85fe8b93 0x17cc44e47818b12 0x21420447a7800a)) (q (w 0x21e630d85fe908b 0x85c442c0eb05c1 0x20a4444880b112b 0x24a60758a82913b) (w 0x21f2498c08502a9 0x8840a9489d913a 0x3c00c86c08443 0xc524a2c8bf002a)))))) (q (q (q (q (q (w 0x39c36049c186e2 0xa6c2dd4a2d81ae 0x260615c898095ab 0x2f1611982bd04a9) (w 0x2f462ad85f507b9 0x150c13d8037043d 0x2f5619d877e806f 0x154c2ab82910455)) (q (w 0x29c623d8a7097af 0x5061fa81410a55 0x2f660ec81c50e45 0x18124f1c1d713c5) (w 0x643ad4be38652 0x2f9e3b5800f002a 0x5ba513c0c5144d 0x159447a4bed8626))) (q (q (w 0x43417a4bf18ac6 0xc3c1354bf5923e 0x180c2ff828317ef 0x23f40078b2097fb) (w 0xbc013824c9643 0xcc014824c804f 0xce5f681ac805f 0x2fb604284cf02ad)) (q (w 0x300623681c30a55 0xa9e15384590b71 0x12b222cc43f0799 0x19145cc45b989e2) (w 0x1c9403f87c09813 0x24bc5184c0b8566 0x9de13b824c981f 0x1fb2537c20b14dd)))) (q (q (q (w 0x15ac2b987f9154e 0x1b842ae820b0f82 0x3cc44d4aa78e06 0x24e626089389823) (w 0x2b3c609c2170fd1 0x1fa260bc7fd182b 0x1a43924c198ae6 0x8c415582b3049a)) (q (w 0x27ac35b8307138a 0xb7406f874d062e 0x1fa410b887b110a 0x26e4608877503a2) (w 0x1ff42ae87f30412 0x30643fc8c170f9a 0x294260bc7c10fba 0x1fcc10482110492))) (q (q (w 0x305c3f28629065e 0x29463e087fd159e 0x1fa455385f31001 0x39c44d4aa79796) (w 0x306643d87e8982f 0x3ac3ee4c1b8f82 0xc1c3a68c1b183b 0x294652887cd154e)) (q (w 0x2a9e06b80e70d6d 0xa610a802904a5 0x1adc0248c1304a5 0x294406282fd0052) (w 0x8244f587fc8053 0x93a17ec2dd0fe6 0xbf411782ff052e 0x294a014c02914a2))))) (q (q (q (q (w 0x304c01442fd820e 0xef402b40299832 0x1a9635286f08d6f 0x1fa2014c0290f81) (w 0x2f92528c7fd0b12 0x304e2ae87e9042e 0x82c4be85f11001 0x15543f64c198606)) (q (w 0x1a2c37285549837 0x307e4a787dc8d17 0x8e44f58aa705bd 0x1fe2610c2530466) (w 0x1f72611c5651826 0x56260fcc1f099a 0xc14612c97d123e 0x27843ee4c278416))) (q (q (w 0x15943ec87e9042e 0x20043e08c270aba 0x18a430d87f90f9a 0x1d3401487c90c4a) (w 0x4343f04c27983e 0xc141058c1905ee 0x1f045d787e89833 0x30a62ae8baf8fba)) (q (w 0x1f64611cc230f81 0x1c0c614c5fb1852 0xc1460ccc19123e 0xa43e48c1f0e9a) (w 0x1f34613899e983f 0x264c3e04c1f983e 0x1b9e60486e6984f 0xe4a10dc21b1419)))) (q (q (q (w 0x7643924c0983ca 0x30ae22e84910a56 0x15dc6158a510bc5 0x29bc2cd84a90fb2) (w 0x1b8410585550aae 0x304c38586dd0e06 0x1f942f887e10f82 0x192c17b8801183e)) (q (w 0x82c01487c90e1a 0x263c1698a408fc3 0x1fcc104832f0722 0x1fa44a387dc9483) (w 0x308c52887c10fb2 0x1f844a3c5fb0aba 0x29023f0c7cd0606 0x29463f982091632))) (q (q (w 0x29be4a38b05170d 0x1f244008a510fc1 0x17bc3f647e18052 0x25f23f0c8010fc2) (w 0x26f2528c20b0606 0x1d343ee87e901d6 0xa43e487c1060a 0x1c0c4a347dd865e)) (q (w 0x1f745374b05923e 0xa43e48a410686 0xc0c5828a509483 0x1f243f08a410f9a) (w 0x2ebc3ec47e18052 0x21410b8c209483 0x1f643e087ed0fd2 0x8242ae8c230abe))))))))) (q (q (q (q (q (q (q (q (w 0x1f663f087f90fe6 0x1c941188aa713b5 0xaac60582b3049a 0xcec3ba81d1138a) (w 0x1fcc104831713d6 0x1f843fc8c1f0fca 0x1f6410582f701f6 0x1e6c3e087e9042e)) (q (w 0x1c343258b870696 0x1f6601487c91852 0x1f043ec8c1d1379 0xcbc4c947d98fd2) (w 0x1fa43ec87cd0fc3 0x30543e047d98f82 0x294460c87cc94a3 0xa43e487d90e9a))) (q (q (w 0xc0c3ee87cc8e9b 0x1d3601487c90e9a 0x174c4e285851229 0x1f66159847103b2) (w 0x306a3eecc270fd1 0x1fa6105859b0b66 0x12a426d84e30a05 0x2b1c2e3852b0a5a)) (q (w 0x8cc3f685550aae 0xd0c04f87e90552 0x24341c282f70f36 0x1b8436e87c10e4a) (w 0xaac159869f0c96 0x271438687030e16 0x82c30483030bf6 0x18c40e887f10fa2)))) (q (q (q (w 0xc5c4f5833b0eea 0x82452887cd0fba 0x1f9401487c90fe6 0x8262df874d183e) (w 0x1f3440083031849 0x8243fc86270c32 0x1d3401487c90416 0x307c4a386308413)) (q (w 0x25f448f87030e9a 0xa43e4837d0416 0x39c172420b9002 0x1f24181820a8a07) (w 0x159452040298052 0x1f3401486190ff2 0x1d34104855d14a2 0x826344860e8053))) (q (q (w 0x10d41dc420b869a 0x1a260f28c068aab 0x290a18fc31f1325 0x2de454089ff06c2) (w 0xa601487fc8e4b 0x1d36090806d0299 0x2f223bac3ad0945 0x13444c2479b8b5a)) (q (w 0x10e414285948f83 0x1f362688a288f93 0x1f4603286551531 0x4343eecbbb0b71) (w 0x1fa615d8a388fcb 0x113429e47ed80fe 0x1fce1a883848fe3 0x14f23fcc42509cd))))) (q (q (q (q (w 0x14aa3fec48d0996 0x1e40ab480188ba 0xa601487c4928f 0x165a3acc89d0eb1) (w 0x13140b145978872 0x1f1630e8be082c7 0x66a44ec0eb1459 0x187c51a419b899e)) (q (w 0x2ae26280aa8c3f 0x127a4c2c56d1789 0xc0459a49ff8996 0x28b61808a7a9453) (w 0x14a4e3c4c9138d 0x2b744a940538832 0x9d60048274946b 0x1baa51cc61b150d))) (q (q (w 0x188439246eb8afa 0x29063108b188e4b 0x2cea521c2b914b1 0x1c413a4a5183ba) (w 0x29661088ace84eb 0x29be01480d11559 0x181a3e4c7c90325 0x4042574435886a)) (q (w 0xbca53dc3c30c0f 0xf0c2a9430b8616 0x2a1e4b687029503 0x2a9e182810d0289) (w 0x14ca556c8e915d5 0x12b2563c48d0996 0x10c42ca4aeb8202 0x4400480f8960b)))) (q (q (q (w 0x2cd608782f69633 0x2cee08c80d702a1 0x128a5bcc32f11d9 0x13cc46a4b878776) (w 0x13c43df4baf89ee 0x23aa5d7cbaf0f5e 0x21ec5bc4bc5913e 0x2de607582df01d6)) (q (w 0x1dca5afc11116bd 0x1c825e4c723039e 0x2f265e481bb0386 0x2f86238846d115d) (w 0x12723f8c7f10a6d 0x257c51d4c07897e 0x2d0e0e98b4292bf 0x634151828117ed))) (q (q (w 0x2fde0d789830316 0x302e024804d0979 0x6b2609c4f90c19 0x13ec2564c1583d6) (w 0x13f44cb44fb820e 0x3a60cc02909f2 0x17fa60dc48908fe 0x17ea60ec8830b26)) (q (w 0x10942944c1f8aca 0xa431a4c218a56 0x18e601486388c6b 0x18ea321c0290c85) (w 0xa424d463b8052 0x19f6014867c8937 0x18fa33fc0290cfd 0xa4320463f8052)))))) (q (q (q (q (q (w 0x265e01489968c83 0x2b4a12cc02904b1 0xa40034ad38052 0x2b8e0148ae2800f) (w 0x2e0a54ac0291529 0x19cc11640298052 0x19ec3684b838936 0x662368c7f90cf7)) (q (w 0x265a0ccc0bf0182 0x1fe623a82af855e 0x193a611c07f0499 0x174231ac0650c6a) (w 0x190c2064c2588d6 0x6440cf8192984f 0x954015824e8323 0x1db4383875c833f))) (q (q (w 0x7f4263853c8e0f 0xa1414181929853 0xa16107868e8507 0x1b3c272468f8ab6) (w 0xf7c25e44e58cee 0xefc25546cf8bea 0x13ac35d43bf89fa 0xa342d34c2b89de)) (q (w 0x29a60738a68985b 0x2d2e1d780e91695 0xf72617c5810c01 0x38c3b54c31809a) (w 0x30d607588be9867 0x30de0aa80c502ad 0x30e608b81210d29 0x240441d832f0c01)))) (q (q (q (w 0x1b0c2394c3b8b02 0x304c27884fd084e 0x167453684ad0ba2 0x30ba213c8910af6) (w 0x11ce132890115e2 0x30ba361c11b0d29 0x9944808af10c3a 0x16041c68604987b)) (q (w 0x22fa1c6c9011876 0xf0c1f74c3f96f2 0x310e086864c9883 0xb942a480350771) (w 0x2ab2622c581082a 0x106c20f881d0ad6 0x3840a64c47882a 0x312e08784ac9893))) (q (q (w 0x1a52626c3bd0955 0x5ba627c0d701ce 0x24020b7c0e301ae 0x314e2c08c518c0a) (w 0xd601a80c70745 0x2c960eb810d1649 0x2eee2788bbb0961 0x31561c38ab70d2d)) (q (w 0x99447489710a89 0xbca62bc58104d2 0x20ea62cc70d0c96 0x317640e8c5b98ae) (w 0x30cc3c94c47988e 0xb5449288fc9867 0x24944794c5f8e86 0xe7418b8c5098c3))))) (q (q (q (q (w 0x21c415585810606 0xe76386869f071a 0x24bc6238c5f11e5 0x317e08e82fe98a3) (w 0xaac5d083c3084d 0x23cc2af892f123a 0x47c0a64427988e 0x17c44824c6381c6)) (q (w 0x215a633c34d18cb 0x94a634c3030be6 0x12ba635c079042a 0xe1a636c3cb0226) (w 0x7446194c6f83ae 0x31c62ba88e89867 0x233a639cc5d103a 0x185c2f884e91222))) (q (q (w 0x247462388f30b06 0x240263ac5fb0e06 0xd0c1c18317185e 0x17ec386869f18ea) (w 0xaac6348c73115a 0x31742ae838d10e2 0x2dd44ee869498e7 0x4544ed49dd986e)) (q (w 0x18544c14c7581aa 0x2cc0a681810356 0x62a30ac0990236 0x22407089db0346) (w 0x31d430a86951446 0x1ee43c989dd07fe 0x75c0e281d10ed6 0x21c420d8415036a)))) (q (q (q (w 0x24544e243ff8a46 0x17cc42b83010c66 0x21c415585810ed6 0x92c1ff85230aba) (w 0x97c13282db05b2 0x317463985e1071a 0x311407582e48c2b 0x31a44e2883b062e)) (q (w 0x311c43882ab0af2 0x92c1ff82490aba 0x97c13282db05b2 0xe3462e8c730bc2) (w 0x178416c8c710c2a 0xe34132825f18e6 0x153c34a424b98ba 0x22fa1ffc0d701ce))) (q (q (w 0x186c4804615899a 0x2402125c24b11ba 0x1ee2125c24b14fe 0x17cc28a88570696) (w 0x260e2c183430c2e 0x20ec3b58885117d 0x92648783070492 0x17ec125839d1209)) (q (w 0x21c41818c5d0aba 0x17e442b439d871a 0x31721cec39d13bb 0x9261c688710492) (w 0x2d5a511c0890165 0x31443814c458686 0xb6c05482d90bf6 0x31742ae825f04ca))))))) (q (q (q (q (q (q (w 0x92c482838d0492 0x20742b988e8988f 0x2d5c42b4c5198ba 0x2a41a1834d084e) (w 0x314447e82db188e 0x17ec38187090df6 0x21c42ae826504be 0x233c1258905071a)) (q (w 0x92662e8249073a 0x90602582450481 0x92440e824718b5 0x233c1e188ac848b) (w 0x2072123c4c709a2 0x16844cb424998ae 0xb6e0eb8c328497 0x12c21c6c4f1119d))) (q (q (w 0x11ac1e185610282 0x13c4235895e8283 0xd344308612873b 0x2e8a213c4f1021a) (w 0x1b845404b57923a 0x2eec2a889e89867 0xd34180842709e2 0x279c51d4bbb821a)) (q (w 0xf7a628c3c3188f 0x17c54a4c5780a2 0x960128ae298bb 0x2b8e28784bf0a69) (w 0x14b2634c125143d 0x31c623183f70852 0x31ce474857318b5 0x183a63bc81d11fa)))) (q (q (q (w 0xcec3024c79868e 0x19fc54c4c7b8b02 0x1e4c19a860498fb 0x16040eb81cb10e2) (w 0x233c5a8885698ff 0x190a5a8c5f10be6 0x23ca080c1010216 0x320e51d8c818bee)) (q (w 0x1c0c642c92f18ee 0x215c3b583070bf6 0x157c6404c87869a 0xd3442b8c871903) (w 0x186c4c14c8798ee 0x20ea4c1cc87120a 0x321e0e4879318f6 0x30ee43886291875))) (q (q (w 0x31da4eecc6713b9 0x2f2c62d4c819902 0x2fd464288569797 0xc1c40e8bcb0e06) (w 0x2d444824c858ed6 0x1c0c48e8983190a 0x1dac40e83071796 0x1c0a4c1c9011876)) (q (w 0x20745e58b51956e 0x24144ee876b060e 0x260c4678c3b0be2 0x320a4c1c90111ba) (w 0x32042fd8703125e 0x9c42e549dd98ee 0x17e44674bcb8ba2 0x32062f989049877))))) (q (q (q (q (w 0x25c456749dd93ba 0x25c618388711076 0x2074134826513ba 0x17ea4eec9010ed6) (w 0x4341828a4f949e 0x316a642c76b1907 0x28ea62dc81d0aba 0x322e3818c89925e)) (q (w 0x2eb40494c8d8bf6 0x7a419a84c10176 0x1d0c30288ad0106 0x14ac4fc845d08d6) (w 0xd643dc88bf18fe 0x319c43885f1120a 0x321438588cf0dba 0x215c1828c5b0bf6))) (q (q (w 0x160420a825f13ba 0x260c63b881d048a 0x320212fc9010ed6 0x215c2fb88f316ee) (w 0x24bc12f88cf190a 0x260e63b85fb0e06 0x31944eecb510bf5 0x316c4b8825f1306)) (q (w 0x207413482651202 0x10942e8425f8ed6 0x15ec0e4838109ca 0xe0663b876b1122) (w 0x3064212842d0b95 0xd1c1c083890562 0x22442bd860b069e 0x1bec386869f18ee)))) (q (q (q (w 0x13e427e85fb0e12 0x321c1c2438184be 0x1c3434f8381084b 0x17cc482876b0bf6) (w 0x21c42c08605062e 0x23744808a7f0c52 0x21c4643876a8703 0xeea272ca7f0c52)) (q (w 0x21ec24f84a30996 0x30c0ad44fd9822 0x13f406681790286 0x199c41d8c7b0f26) (w 0x13941c482b10cfa 0x15ec20a834f068e 0x199434f881d18ee 0x1dac2fd870d0cd2))) (q (q (w 0x17cc48284ff09f2 0x1604302831704be 0x109453f862910e2 0x18a418b88710702) (w 0x160445f8a7f0c0a 0x1c3434f88dd1202 0x1092061c76b0bf6 0xc5c4828871069a)) (q (w 0x29fc302861b0c52 0x1c3434f80c310ae 0x24043b585810bf6 0x1a459640c391ba) (w 0x1d0c0c380dd0d2a 0x7240e987b90f26 0x1dac12281b5037a 0x2f0c479415b903a)))))) (q (q (q (q (q (w 0xe1434b892f0bea 0x56c2fc8857069a 0x2eb424f831710e2 0x29fc25f86050c52) (w 0x233c2f88905117e 0x240463b85810186 0x13c464040c391ba 0x43401f82f682b7)) (q (w 0x2b4c4fa8064807f 0x22442bd8c2b0ca6 0x13ac2778c770ed6 0x18120bcc02104be) (w 0x119c29684e3161e 0xfc0bc41878b02 0x21c40a181470fb2 0x241442b8c3d021a))) (q (q (w 0x192c12f84f102b6 0x1c2437d870d0cca 0x1c2c36e8c7f030e 0x2404061876b0bf6) (w 0x17c4318415b98ee 0x319c1c28317185e 0x31dc29185bf06fa 0x18120bcc76b18fe)) (q (w 0x215c0bc887115e2 0x9940ad88cf0bf2 0x17ec386869f0b02 0x30e41d80c31202) (w 0x24142fc838d11b9 0x20ec2398c3d0c52 0xc1c182887110ae 0x56e480825f0ed6)))) (q (q (q (w 0x30e0ad8c5b0185 0x14e429b848f09a9 0x5e6320866e82b7 0x97e220844507dd) (w 0x19f20bcc1790459 0xe5a1a3c34f068e 0x313c0a8438186ca 0xf0c12388ad0a9e)) (q (w 0x1b840ac42478186 0x23f21c6c59d0ab2 0x233c123838d16ba 0x17dc2fc822511e6) (w 0x1ee408e81e705fe 0x30c2c0834306a2 0x24bc2fb8c60848f 0x1c0a1c6c5fb0e06))) (q (q (w 0xe3220ac5fb181e 0x7341c2438d848e 0x30bc24983170e86 0xe3447e86250bd2) (w 0x160c2fd870d0d3e 0x31ec3c982450b02 0x11ca123c871048e 0xe0a1c6c9010c52)) (q (w 0x2502212c581122a 0x2f1c061807f0c2a 0x1094159881d0e86 0x21c4480869f0c96) (w 0x1c342fd4425871a 0x109449687b888e7 0x215c1a684730c96 0xe344388901048e))))) (q (q (q (q (w 0x23f43128a7e848f 0x22fa123c901048e 0x30c12388cf180a 0x53403680a6848f) (w 0x30c20d826513b6 0x107c19e81af02de 0x994134837b0186 0x5be61a80c2814f)) (q (w 0x1962132c59d1501 0x3bc4da44258c52 0x2374123883a88e7 0x139630a80c2848f) (w 0x5440aa806d189d 0x32c34a44f98186 0x7cc036807902da 0x9a427c815303ce))) (q (q (w 0x22fa0b6c0c3083e 0x9a60618c391822 0x9a4272816f02d9 0x243c438830310ae) (w 0x2374123883b071a 0x240430d8a7e82db 0x5b60b6890511ba 0x20ec0b6855d0491)) (q (w 0x30c26788be82db 0x9261978c52848f 0x15c412383ff0441 0x1d0a123c0c3023a) (w 0x1174248852b03b2 0x22b412385e702da 0x9142c085831222 0x1c2c36e8703123a)))) (q (q (q (w 0x23cc64688fd0bf6 0x5b448284f10bee 0x179c2bb88ac848f 0x14ac3a1845d08da) (w 0x1ee412381b503c6 0x23cc64688fd082a 0x9142c085830bee 0x17ec38586dd09e2)) (q (w 0x30c40e816d120a 0x31541578742848b 0x6d40f184471842 0x2a5c053829113da) (w 0x3ec3dc8c590c26 0x215c5838b5f069a 0x15ec1be8ad9048a 0x148c28f80c31122))) (q (q (w 0x13c4253841f0836 0x1b74381892f123a 0x5b448285fb0e16 0x30fc43840a7903a) (w 0x20ec061881d014e 0x92431885fe814f 0x24042df85230b02 0x243a122c83b02da)) (q (w 0x91447e80a718e6 0x3122122c5f3014f 0x245c361424780f2 0x1e4c4ed833b18ea) (w 0x30c0b681d105b6 0x18142708b0e8493 0x14ac2948461132e 0x61c44885810af6)))))))) (q (q (q (q (q (q (q (w 0x13ac4cb426982da 0xac41a2826909de 0x15ec4e283850516 0x61c386869f1122) (w 0xc0c2fd870b0dba 0x24540b6824510ae 0x1f6440e87430492 0x1c2437d883b0b02)) (q (w 0x1c34325882b0f72 0x91442b83030bf6 0x21c447e890102da 0x24042c08730830f) (w 0x20ec61e80a7030e 0x221c2fd40a7814e 0x9160538c3a830f 0x1d0c03f8c631075))) (q (q (w 0x7440ec87b90f26 0x30c0c381b5038a 0x29c4678c6702da 0x91442b881d0606) (w 0x30fc40e40a790e2 0x29e41d80a70186 0xc5c0b789bd11d1 0x316c41d881d014e)) (q (w 0x112422085d0814f 0x5b618d83468187 0x5be3c789ad11ed 0x91625584470c19) (w 0x2f52124c4590955 0x18a43014269865e 0xb6e2e588fa855f 0xe3642185f310ed)))) (q (q (q (w 0xbe21ffc33b12f5 0xacc2e944158aa2 0x17dc2f988f88837 0x11062f98840883f) (w 0xffc3b74449904a 0x1d4c3b187710e92 0x21242f988b288b3 0x13e62f9884889cb)) (q (w 0x13f62c485710bd9 0xe6228fc0e3136d 0x1dc22bdc32f0c52 0x16063a9876f12b6) (w 0x160e0f381fb0e45 0x15a2f4c1fd0af5 0xcd442146158132 0x1e0441e46538efa))) (q (q (w 0x2104333c835107e 0x1b0e2f988588d2b 0x18a4471473192a2 0x187430d88688e87) (w 0x1dac3a188768ed7 0x1e4e2f988428e87 0x20ca3dcc10f095d 0x238440ec869159e)) (q (w 0x215e2b385429077 0x21da087c10f05e9 0x164c10f48719506 0x21c64388840910f) (w 0x20dc49d88571079 0x29c1b04857906a 0x9ae053826a86c3 0xd7a04ec0a70139))))) (q (q (q (q (w 0x29c4fb435f814e 0x166605385989123 0xcda194c0a70651 0x29c1904337814e) (w 0x1fde05387f68643 0x29ca456c0a71361 0x29c53a48bf814e 0x237605389ea919f)) (q (w 0x52007c0a7001d 0x29c00c4015814e 0x23a60538af68033 0x2caa479c0a71621) (w 0x29c16648fd814e 0x1c960538724859b 0x292a480c0a71481 0x29c57f4905814e))) (q (q (w 0x24b605389c6922b 0x26024b8c0a717f9 0x29c5f14981814e 0x26c60538c1a9307) (w 0x1a224dac0a717ed 0x29c3474689814e 0x29e05382848d1f 0x2104142c5ef106d)) (q (w 0x27ae00787d6938f 0x1e624fbc12b05fd 0x19f2520c77d0be6 0xa0c2ca4a4b8692) (w 0x64c57e86050872 0x543c142838676 0x1c8221cc00f0032 0x1a4e34981e903be)))) (q (q (q (w 0x29ce10b85730a8d 0x27aa53ac22f147d 0xd824f5c019002a 0x29fe1c98399058a) (w 0x93a57bc20d05c1 0x26041c74aff8ae6 0xc8c4c04b0f86be 0x7944d18a7f1623)) (q (w 0x268e30e87c70f42 0x1ae2480c9011335 0xe5a595c00f0032 0xc8c1b08b2d9302) (w 0x29fe30e8a7f0666 0xcbc58b861d1201 0x1a2410982569203 0xe4c1ae89808d13))) (q (q (w 0x26045454b518732 0x2a2e5a88323119e 0x23745bbc377177d 0x6ca5eac2df178f) (w 0x46c05280338066 0x2b0e5618bd6814b 0x1af25ebc56b0a8d 0x2144454be3824a)) (q (w 0x16242a5488b89a2 0x18645ea4bf78ae6 0x185c15381b297ab 0x2ff613585ef06e2) (w 0x1c425e0c3771781 0x1c42607c017001a 0x57c0ae826b011e 0x303e6078193031a)))))) (q (q (q (q (q (w 0x1c825e0cbc117f9 0x1c8a5fec1db03c6 0x2ff65fe877303de 0x306600b800d0f51) (w 0x306e18383030ea9 0x2f1e30c8bc715f9 0x952617c317030d 0x2f5a61ac2d50aee)) (q (w 0x13440a94c39842e 0xaec0584c3b810a 0x62c0c981a30652 0xca43014c3d8112) (w 0x31262fb8892987f 0x9aa4d3c121134d 0x303a164c2bd0592 0x9aa607c7cb0652))) (q (q (w 0x6340458c4f82be 0x21b2629c3290326 0xdbc1354c5b8bee 0x17dc47c436f86e6) (w 0xe06588838098c3 0x1d5a588c37311b9 0x147c4024c638b02 0x15a633c77918cb)) (q (w 0x6a639c2310146 0x14740078019002a 0x18645938bc70a32 0x7644fc4c758eee) (w 0x64c15d832898ef 0x2ee242808d0176 0x31ee419887b11ad 0xfda4dac15d1369)))) (q (q (q (w 0x60c3934c7f88ba 0x1b403f80790e7a 0x12342bb85ea9903 0x10042ba8b04990b) (w 0x2c1604284d1080a 0x2caa643c0490499 0xd741354b2b802a 0xca452a826a86bb)) (q (w 0x43c147822c94ab 0x57c5874c8f966a 0xb14648c18d161f 0x2b3c3ff4c93871e) (w 0x49436a4c95841a 0x8bc1b982ff0256 0x1f3c44d82df11ba 0x27de11a89f6992f))) (q (q (w 0x1b5406280c7035d 0x280c108836f13ee 0x2d42501c7cf05ba 0xe0631481ed0702) (w 0xc7c2ba898104ad 0x46c0a64b51842e 0x4544da4c9980da 0x280c58889a6936b)) (q (w 0x35c07386d50f9e 0x8bc11b82409407 0x47462f838f029a 0xb141af424186ca) (w 0x22fa588cc090732 0x2c4419983231302 0xd8c1ae48bf8c52 0x9542b9822286bb))))) (q (q (q (q (w 0x15cc2f24c09849a 0x326e41e88351276 0x1f4a64ec4d10a9d 0x1d6a64fc1250256) (w 0xdbc4fb89bb024a 0x226c16f8a0511ba 0x32863a5874f0ede 0x26d2651c5a50c1d)) (q (w 0xdbc62f49b5802e 0xb74108836e98bf 0x329e1b989ba994b 0x2372652c8dd1949) (w 0x144c4f54ca99376 0x8e46074cab8a12 0x17542ad4c0f8466 0x32be45f8842995b))) (q (q (w 0x14e245fc1e7117d 0x9aa658c62508fa 0x32ba31ec36f0c7a 0x1732657c1e70f96) (w 0x1abc2554cb38b4a 0x29e460c46af8786 0x1d9253cc013041e 0x30663b7876d12a2)) (q (w 0x54265ac06d0d7d 0x32e608e8cb783ce 0xe24b3c9671745 0x174201cc54b0b2e) (w 0x9dc16e454b8db6 0x321c09a42778422 0x2409080f6826b 0x237437e40c5818a)))) (q (q (q (w 0x76c3a6459785be 0x1b6e4f38a3083b7 0x283237ec59d16d1 0x20c61a474d8426) (w 0xcb44ce8c9093cf 0x27064e0826a933b 0x28362bb82bd04ad 0x9525b4cb971731)) (q (w 0x32c25cbc2bd0462 0x10c429c4c358a26 0x186c28a88830bfe 0x2ace0348ab2990f) (w 0x151265dc62512a1 0x28aa65ec5890ae6 0x4445294a2b8676 0xa5446e899294a7))) (q (q (w 0x15d465fc25304ae 0x1c42660c217010a 0x4543d94cc3822a 0x15542a24cc58d7a) (w 0x38c19b82e48aab 0x331e02a824285cb 0x10c429e85210a65 0x220c2ff840f0826)) (q (w 0x1bfe34f86fe8a43 0x32fe10b89c3197d 0x183c02f85a51705 0x2ace1638ab29993) (w 0xe1a665c0090445 0xcd441346ff8dfe 0xab41c34ccd8ef6 0x16562088594999f))))))) (q (q (q (q (q (q (w 0x32f264acc950f9d 0xa7430b4cd1842e 0x237416485af04aa 0x1c02669c2df064e) (w 0xab46594cd580da 0x335e02d81449967 0x174a66cc59b0ab5 0x330a2e9c45d0556)) (q (w 0xa541214cc38236 0x49409586de99b7 0x324c0d2818c99bb 0x117415585d0834b) (w 0x754238852c9927 0x33860de814299bf 0x338e08b81210d7d 0x3396106820f049d))) (q (q (w 0xf261e583c9184d 0x932613c3bd19b1 0x1fc62f8213058e 0x76415983868427) (w 0xb1c15d826a98bf 0x18de1688636858f 0x2cb2525c3451495 0x2c44199832306be)) (q (w 0xc5c0c94b1183ca 0x33662c885fe965b 0xb4c2c7835d0721 0x33a6041825699cf) (w 0x30f2675c11b0de5 0x1fc3e58cc301c2 0xacc2a58c76987b 0x46c36a454b88e2)))) (q (q (q (w 0x41c6704c77822a 0x83465e87fa99c3 0x192632484ac997b 0xd7a3e2c7c506c1) (w 0x15ee2bd8393146e 0xd7a51bc0830fd1 0x33b630083910b1e 0x151e2a188870a8d)) (q (w 0x1832443c3b113f9 0x2144e149fd8b86 0x29c1274cef8fb6 0xc7c10b874d1302) (w 0x33ce677874e99e3 0x112c3b28bf907b9 0x17ac2f2868f0b12 0xb4c67288cf0b56))) (q (q (w 0x2fe61918333014e 0x2f5e1d8821917ad 0xbda67ac98f0f65 0x29641ae468b8d16) (w 0x13f624684fc99ef 0x6400780150d7d 0x157c5c9881899f3 0x157c4724cfb903e)) (q (w 0x33043ab4cfd91d6 0x179a660c8090f9e 0xa542f24cff857a 0xc5618a826a852b) (w 0x309a14ac2a10529 0x159c2a24d01844a 0x11dc28985329a07 0x164c1b783149a0b))))) (q (q (q (q (w 0x147467c43158c0a 0x291c6554cf98a32 0x146421c4d078a6e 0x342621888828873) (w 0x17fa685c30f067d 0x7bc0a64d099a12 0x343e30585d09a1b 0x10ea125c59f0495)) (q (w 0x16441d58485011a 0x3860708a088757 0x2eb221dc0310cb9 0x474661459f897e) (w 0x28260f08ae28cbb 0x29b227ec62509f9 0xcdc4e04a6d8abe 0x2c961808b249383))) (q (q (w 0x325a657ccaf100d 0x440524c979506 0x2c164458b04814b 0x339a1e4c39f0791) (w 0x15ac6784cc38c4e 0x92e2bf824a99cf 0x2c3a213c301084d 0x2bdc2cb4b0f83be)) (q (w 0xe0018c8e8b2f 0x303a05dc0830175 0x77c6484237846e 0x6960ef81a4981f) (w 0x325a61ec1dd1879 0x7745594a039406 0x29620c80a49567 0x26d2120c1e50481)))) (q (q (q (w 0x77c4ce40d581aa 0x26d608e8c3c933b 0x2f9a18ac3290629 0xdc44744c3d8a32) (w 0x23a6284853286e3 0x27b2647c20f11b9 0x522648c7170d8e 0x16ea678c1d300c2)) (q (w 0x31cc203855b08a2 0x15e1eb823900ae 0x11461b78a650c79 0x23722ddc6a50b4d) (w 0x121c21a85e30b56 0x340c2a1821d0772 0x8762c486250ace 0x50a2f1c515178d))) (q (q (w 0x78429c463d8392 0x299623f85388d4b 0x28da688c03f028d 0x8bc12a4a378922) (w 0xb7c19388dd0592 0xac4156867e9a27 0x345e46e82de9a2b 0x184a5c5cb8b101d)) (q (w 0x13c44f68c591a02 0x3406381892f123a 0x3402474c8e91559 0xdc6814d19869a) (w 0x346e1eb83a2806f 0x1bca5c1c2911705 0x2b2c0a14d1d8256 0xb9c60b89d29597)))))) (q (q (q (q (q (w 0x2144c28d1693a7 0x348646e86029a3f 0x348e453856311c9 0x1a3a692c5ef1005) (w 0x98c2d589851862 0x20f42af88369a4f 0x1db404288ae9a53 0x22bc2af88a89a57)) (q (w 0xfac1f6896a9a5b 0x1aa4124496b89e2 0x92408584ac8493 0x1aa623f85348493) (w 0x17aa4e3c4f1138d 0x2b7c0a44d2f8b56 0x21fe43f85fe95bf 0x215c41783ad1059))) (q (q (w 0xfa44f64857906a 0x30fc16083949a63 0x17043064d33866a 0x22407781928b83) (w 0x144c05081b29a6b 0x34e62b489e09a6f 0x2840d9844d0171 0x16441d985489a77)) (q (w 0x341e2658d068a93 0x93c0cf827f0445 0x88e03a80b0833f 0xe240a482ab1671) (w 0x2ce6158834684ff 0x34ba50bc219142d 0x189461f82d50926 0xc6418d867c9a7b)))) (q (q (q (w 0xe1459c83889a7f 0x35062f7885c9673 0x18526a1c5f71049 0x33245534d4580d2) (w 0x24bc1e282f9021e 0x1c0c5ef864b0cca 0xb9c0028c1f0e1a 0x2fd2087c305021a)) (q (w 0x34f439542f9860a 0x1f1c31e8cf10ef6 0x197c5d888330ada 0xd34087883d05f2) (w 0xc14086854d104e 0x33262f78840878b 0x123c20443c5878a 0x20d439584cb075a))) (q (q (w 0x2ec402c81d31066 0xbe432f8aa70286 0x209c416834d0ade 0x3324182810d105e) (w 0x4da1e2cd43078a 0x24c0d9800b0012 0x1fa405884891956 0xcd419988cf013e)) (q (w 0x18a416887c70c06 0x20cc4e384ac826f 0x1cac17c8343026e 0x16403081b50f42) (w 0x2474553814316be 0x129c38687030cca 0xf14182810d05ce 0x180a09bc54d1a86))))) (q (q (q (q (w 0x351e2d58d3d919e 0x20f431382d31936 0x332264dc7c7183e 0x350c1828c9b026e) (w 0x18a46834137878a 0x341e06e87d6878b 0x1dec2ad83d70eea 0x50c30681cb0b36)) (q (w 0x191411286650e36 0x271c25686490d9a 0x20d45eb8b9d1066 0x15bc4178305021a) (w 0x4dc2a68d43105a 0x1a1a09bc8051992 0x11fc4a2464981ba 0x1b1608686c48d0f))) (q (q (w 0x1b12366c5ef1189 0x17bc41149c789e2 0x2fce5f9877097af 0x1824318856d1a31) (w 0xbdc02384b09a93 0x4dc3a942f78226 0x944618855a826f 0x14e465885dd0baa)) (q (w 0x332c1ee45dd8ada 0x14e46568cb10bba 0x15942e543dd8ada 0x128626584a08bbb) (w 0xe825e6c1eb1799 0xecc21080150032 0x23cc2514c31876e 0x32b60eb818691e7)))) (q (q (q (w 0x127a665c39f0955 0xe9a6a5c52309ae 0x57436046a38d46 0x35360c681930112) (w 0x2dae60f846b16d5 0x16e2400c6d71001 0x2c1c3814d4f821a 0x17ea6a8c10d183e)) (q (w 0x34042138b250b8a 0x27fc4194427869a 0x3544416856f084e 0x20f4402882f019a) (w 0x353c65d8832884f 0x20d417a868d0c8a 0x209c213834d021a 0x350c1738137140e))) (q (q (w 0x281e5fa8702884f 0x307c41684a11069 0x281e1828a06964b 0x11742ee85850bfd) (w 0x20b4274860b0a72 0x1b140f683c5140e 0x247437d8b5f0f42 0x18a459287030e12)) (q (w 0x20f4182882f019a 0x20b43ba8834878b 0x271c38145dd983e 0x20f41e288330bba) (w 0xf16182882f019a 0x29c5ae8cbb07b9 0x7b430183330646 0x2d7c27487a1158e)))))))))) (q (q (q (q (q (q (w 0x189c253891d0d8a 0x326c42b43dd905e 0xf7441945dd8a9a 0x16fc2ee8703138e) (w 0x109c4028305078a 0x27b209bc1371a86 0x17dc6a0439f873e 0xf762f78798878b)) (q (w 0x28ba213ca8d07e5 0xddc15445dd8526 0x16cc11982bb013e 0x18d22d9c1dd18a6) (w 0x1b160028807007e 0x33223bac10d12dd 0x2d1c4fa4137826e 0xc4419f496f983e))) (q (q (w 0xc401680b2867f 0x77462949f58776 0x14ac18e8acc940f 0x4dc3a94a2f9842) (w 0x89461389ec959b 0x2474497897d0c26 0x25f61a684f1123e 0x1e92613c2b30e51)) (q (w 0x13a426e887709fe 0x12941db88349937 0x2ca664c0e9076f 0x15bc02b40b38132) (w 0x24ce088893280af 0x1b44024d0186b2 0x3a43eb84cd02aa 0x1e840f38acd01b2)))) (q (q (q (w 0x20944208acd14a6 0x8f403386b69aa3 0x125c32384b10136 0x2e741ac8111119e) (w 0x32ac29087a10c06 0x14f43f8842f09d2 0x209c4df862909ba 0x36407487d71aa2)) (q (w 0x1f1c56684cd094e 0x26e2fb88251082 0x24745af8cb70f41 0x209404d8b250e06) (w 0x13342fb8841107a 0x33243eb409b959a 0x294c3d081150236 0xafc1cb423d899a))) (q (q (w 0x24c0a584971522 0x127c5d58b9d119e 0x14845358603183a 0x14f43f8842f1956) (w 0x209c4df862909ba 0x1f1c4208825047a 0x2b3425384cd0136 0x290a04dc8330bee)) (q (w 0x17fc24e856b0a82 0x18a415788cf0a42 0x13344478827137e 0x26c48787c71066) (w 0x26e56684a70bee 0x6421083a10939 0x1ccc2438015001e 0x13343e0853d0fe2))))) (q (q (q (q (w 0x19fc580423d8c4a 0x1e845298d42855f 0x26fc566823d03ce 0x26c4208833047a) (w 0x1486417809b959a 0xe5c1cc829d119d 0x17b42c7835c8a83 0x1c54428458f8722)) (q (w 0x159c01b45ed8aba 0x16240cf46478b12 0x67e2b680a70bca 0x34ec0d589df0365) (w 0x1e0441a46b7813e 0x263c41a4715865e 0x240440b47c18e2a 0x1c5638a898f0f82))) (q (q (w 0x3343e0c9bd11dd 0xc145fa865f0286 0x2de44cd87710686 0x6ec088832f1046) (w 0x26fe42089ad0f32 0x2dda4efc5ef10d9 0x1f1c4f5826b0a32 0x2f7419783330646)) (q (w 0xc8e593894d06da 0xc8e191895b1079 0x33b2521c21105b9 0x208c535c32f05a6) (w 0xc8e19188411006 0x272580c91f1055 0x3d42514b25809a 0x16446188019001e)))) (q (q (q (w 0x25c61bb897097eb 0x3d2655c5ef1031 0x7f411e4cb78032 0x32de0078cb69993) (w 0x163a676c51d16ed 0x11e6169857708f2 0x2faa205c36b0815 0x834567458f838e)) (q (w 0x354618388269a77 0x127c2838185196d 0x2e1a0c2cb2712f6 0x297c0b4800b01be) (w 0x26b459385e3155a 0x2e4778d2104c6 0x2c64285af11dd 0x1b52005cd21057a))) (q (q (w 0x32de1b78b8793ee 0xf82378c6710de1 0x804151845b164a 0x14442f186171962) (w 0x16c423e8419081e 0x15b44778af91a42 0x348415e85b10bd6 0x116a2d8c47d094e)) (q (w 0xde465881a107c2 0x16b428886170bde 0x4c13082671006 0x20d44d68a7d0b62) (w 0x8020d0c47d094e 0xaf416a86030652 0x114c4018c851116 0x2b1c30f8d0508ae)))))) (q (w 0x6860d084cb0ffa 0x9862518ab90315 0xde626681fd0c45 0x12721f0c95b1069) (w 0x137428384539862 0x457899a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096762224659),(2,1491011),(3,2435096330065307287556),(5,348491185451032967698879480624385304576126),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,2545947935142031040518),(19,792726454290980997),(20,56826646987983072070380302455355416580),(23,792726454291046533),(25,549711269803552101045015560334),(26,7342691439533838475398),(27,596758434119240263244606505128),(28,5111761501465224958596606862622853),(31,93694961005834403882016775),(41,557135889458790364289495687303),(43,42207857216469542926054811872546324615),(59,62871559003799854209179781),(61,7969898762884168753285),(75,8302007728900203405472),(77,76776124638478873618284631),(78,4422080338314117699579800034803847),(82,67103020661321796974485639),(83,1040433780048076967),(85,1013428127551529120),(89,62870046294216368882516103),(93,5131957245894737787974504175272081),(97,13577312602189103489072),(98,7822243731756700311687),(106,8191075032089131950227),(112,6936696433977102311557),(128,15089828501747556081668),(135,2576145824943459102222158882086932),(154,4340871461158526861009240978546834),(155,9335092931777203462169),(160,58492969210743569005132254251194064921),(172,27649703992),(173,633893310382786279245698236561),(177,1013428127148531847),(179,77380587521266241387331744),(181,1153060603633574043),(182,122106193731489567728967709),(183,1153047960591581212),(188,32040297616812779986280454),(190,837758051981418645),(193,1031423831812808851),(194,2854842515467903103902172376971099351297564824),(195,3837215535396253270048),(200,8228094621026117386380),(204,86441664369572614550757395),(205,1031441426146336915),(207,42540427911506070350592978073182109865),(208,348491185451032967698879485134032245604439),(210,477901680913407841157447344276),(237,55314591963024861254811783),(248,9445872482559699689625),(260,170982581846078),(261,1400689310483095607),(265,567031852584698718711627063441),(269,1139538264442970285),(270,5132046386646723875508227581321378),(271,810742502202318980),(272,68916741616796746657218708),(273,53198971783196262018416773),(277,1324087980348203014),(278,1324114368627269638),(283,5132021609105300274847721683320886),(286,9335137992516583030937),(288,58337607596429223683891348),(289,1035927981531652230),(290,14094852773211955454031),(291,6235720159176139391109),(292,1002834798742294250698641571865),(293,279808000370424893023302664236),(300,3910984495092619116572),(303,12101532538946816909380),(304,564565040741200274327992483988),(306,108203546837467972772749385),(308,1139514621720789020),(309,102266259734690),(314,8523422693281852891271),(315,815246651652620424),(319,3568500386566891169756032749393540665980428308),(321,77078356079854138502127764),(322,17114234982),(330,9445818463007429484711),(332,4401810305995681375456423547379846),(335,8191178623676855869590),(339,131957436235919),(343,277332120402588641210264829996),(355,837766848812695697),(356,1085469776657326242),(358,1085473625552068770),(365,111230030337156604477898832),(370,6678505071188846551193),(376,160950945523586523114898718742),(379,103374594981762691846561799),(380,1860034479021023257),(382,572004985794191385),(389,11437256077716543168550),(394,76473007523665454468161693),(398,12987079838376621506589),(399,1031430430090764457),(400,869298643609600157),(401,77380587593311187954024560),(404,1139514621251829917),(411,851279847053607069),(414,5152281742740121736583994464714894),(415,7084401003601631346843),(419,14905541226988472623148),(425,1720444884026351671),(426,1720444882952609823),(430,869299743725289634),(431,869299742987010207),(432,1148524020670759074),(435,869299739899117598),(439,860288145685758111),(440,5192928284428313454026564494966943),(444,9408852904619978268825),(448,76472859994753809337565343),(454,105561572507702),(461,77380144848956864553558185),(462,38387564200849228427763744),(463,1540300898059345987),(464,887298196832829572),(465,896305396087570564),(467,178125984538628),(468,118761551667401),(469,9335083938325132976273),(475,972894629581193349),(476,954875284611965060),(477,1026932878649892996),(479,1540300897388191817),(482,15503179830),(484,262474421489161483201370275844),(486,12027736546106405347334),(487,12027736550504854511622),(493,1035945575865450695),(494,127004063023132),(495,1035941177416278150),(496,140204712952001),(497,1035945575865442438),(504,7969898751338826875015),(511,1148557008301367453),(517,77380661366794279317938351),(518,15053020595190753755202),(520,923326993851793540),(522,767556375848779145243385061398),(523,932334193106534532),(525,111225344855152482161532945),(526,986377388634980484),(527,12281954406),(528,119860593524899),(530,1139540463197888669),(531,99139776187964916949893128),(535,118761551700173),(538,1153060606586691772),(540,77077507507122496574054502),(541,108313439338637),(544,12282396798),(545,1612345848116158543),(548,12080627766),(552,4503148070054836992469201363058833),(553,1031444175932530894),(555,631425893043256778280800886937),(556,684616419035545624),(569,1031443076219117701),(570,2271892346101135253292025345753104),(572,42540427911496700068717849870412882082),(589,1823994134176776196),(592,1031448024021803156),(622,9335065933273479258265),(626,109959619084342),(636,140201154904118),(637,1540281106178498585),(638,9335137994716411928752),(641,846776246755074181),(655,139100368904345),(656,9372085527155850346583),(669,77379554490087314904653984),(671,1153060608466002117),(672,77380587377129060528570528),(675,76473118411307575420452996),(676,1139536614101983396),(677,34156213156237184156049425),(679,7969898763983680381063),(682,70126147101307336494710916),(701,5192923324203904674261184871137439),(704,106113073659928),(705,1013398437112299536),(707,200118431744044),(709,1085495068914524333),(711,84627500849876327553220625),(714,594282856124284704547885072516),(715,7084410011350776119444),(716,633901471333153050184327233708),(719,123709488275589),(723,13503521126143398363182),(724,13503584177088541343790),(729,5172640916412756172437958048252049),(731,1144046262788341934),(732,1540300898059345942),(733,12064675088394053337134),(734,1144045712428351662),(736,14093884491596496093265),(740,1139543212245655740),(745,13577744987886713667688),(750,111229919670200759126196271),(756,9335065917328211706009),(758,633901773564607926350339973174),(771,1540278906014343187),(778,59847953106111429574983815),(791,1031441426146566297),(794,21763099804354644795244548),(795,58337607596429223751049361),(796,1769950938648330244),(797,1787965337157812228),(798,84627205701971148200394772),(799,1751958533056086060),(800,1769972931565568044),(801,1842008532686258180),(802,3514711),(803,76473450461726243993059496),(804,7859159740101816459411),(805,3547447),(806,1860017436120891414),(809,9334903781686459678748),(810,3350793),(812,1153060608667033757),(813,3252501),(814,716156463525953590),(816,160950341060645181805954252820),(817,3514649),(818,3547417),(819,17114234992),(820,3547421),(821,3547423),(822,3186983),(824,3252519),(826,3350823),(827,14352044320389790793794),(828,14499618272979467206722),(829,12876304794493026664514),(830,1819512527466643500),(831,1842030525603495980),(834,7969898756286629200020),(835,8302016734450324963473),(836,38552257027463477718431273704848826504),(837,33249297426071185527193622),(839,71939646596761015184359593),(841,725166955476254736),(842,12080627824),(847,3547457),(848,3252549),(849,213310356627460),(850,9445746397715199418525),(851,3318085),(852,8302034751047723122833),(853,14942340130748496445506),(855,31435871762645741338132488),(856,3449161),(857,139103321989301),(858,3514697),(859,345764107516461582118808967110381446242440),(860,92368775725188),(861,14610298737421724516418),(862,125354124558468),(863,900800198816596040),(864,116558031536260),(865,140203839586358),(866,421980378326528038273740263216452600930308),(867,3449175),(869,188574767890526),(870,15503884414),(871,67103352950438944727810182),(872,262471399174585426130516852764),(873,12950091770787864870978),(874,864771401797632064),(877,4685896380920652898335),(878,3514721),(879,138548264091780),(880,3383655),(881,3449191),(882,3481959),(883,1616840099679887385),(885,4021795574921199894572),(888,3006759),(889,1143994578694602878),(893,3481969),(894,38387564205356127059689510),(895,13613989894462047125536),(896,1080944183911415920),(898,3449209),(899,8855337958878606925848),(903,963850593599782998),(904,819735405523927094),(905,4685968444013859799072),(906,1153061709319905473),(914,9408924951217087725728),(915,657604719426961424),(920,9445881522747859664950),(921,77380587593325485431103688),(929,1157564200911634496),(934,1139538264442904745),(940,548888),(941,684627416702812184),(949,1157565308946088000),(954,819741999438700567),(960,140204713058533),(961,1035908187637710950),(969,140200617967670),(973,77380661380308926490812592),(979,1032259),(980,711649014467035166),(988,1540278906014588947),(992,9371792765691542798462),(994,9408979014204631015586),(996,72544293960492768682025108),(998,8301940149613870915732),(1000,153825244086824920865449173164300229984260),(1001,1008886589873487968),(1003,98965845491844),(1004,911200337641563095971337273361),(1006,4685909891719199383574),(1008,1139536612759609513),(1010,4685909891719199383577),(1012,62870599741582824055120008),(1014,62870599741582824055185553),(1016,1153045214162182304),(1017,96718751334932021088878623),(1019,77078356084364336608592032),(1020,1248986025796747394734326425294449235749904430),(1022,9445818456958840676512),(1024,1855597951952076832),(1030,7268841412844082880644),(1038,1139533862033686592),(1045,11437373174605389684767),(1053,123156308951104),(1058,70125667467947571225632921),(1059,65289410566464070132859025),(1067,98963563528264),(1072,1724912745901907990),(1080,1144053403506163776),(1084,140204713017569),(1085,125906229469332),(1087,17181941933),(1089,1153060608935755980),(1090,117110136406169),(1091,1044961021121699973),(1095,100067638255673),(1096,9445602257235269116061),(1097,1035937877538299975),(1098,1031441424804290713),(1099,1080990366486749295),(1101,99517144924293),(1102,99516071190662),(1103,125357748265065),(1110,105015844151461),(1119,76472859994746112286384281),(1127,1139516821281816738),(1134,1139514621721690274),(1140,633894217187840459663155495071),(1145,68916815457829984342179988),(1150,959366238110498973),(1152,9408979020801700700329),(1154,9335137974922383736992),(1158,96716463916146683877253149),(1159,1376313),(1160,1540287703718486089),(1161,1080990366620786742),(1162,65894390187793823386845316),(1163,846776247090651269),(1164,1720444882952577055),(1165,12618009843414641926169),(1166,3383639),(1167,3383607),(1168,1265545583910117398),(1169,84628017358724685541613588),(1170,1720444884228038718),(1171,9445818456959444779215),(1172,1139527816666587289),(1173,28412966746631784064270344),(1174,8449622213886123122823),(1175,3383679),(1176,7969898756287098986646),(1177,4685896380920115945503),(1178,69824827285535),(1179,1013428127551529110),(1180,968391031363379333),(1181,15906275440),(1182,15906537584),(1183,1134995623226376222),(1184,8302007698110253547656),(1185,7969862721992052097160),(1186,119860996194508),(1187,7969754636150751002757),(1188,119309092462664),(1189,3137913),(1190,140204712665276),(1191,118761551470745),(1192,140754468872421),(1193,140750374174784),(1194,140754468872360),(1195,53199193175658590463164552),(1196,119308287156320),(1197,140204712665269),(1198,3579091736498750930976),(1199,38387564200849228897583136),(1200,119307280056392),(1201,14429880446),(1202,13577312605488175251504),(1203,1616848896913907734),(1204,977386682523910208),(1205,38387269025916952812716041),(1206,227055460081734),(1207,34155733486834876093497369),(1208,9445881522745309937823),(1209,8191327264457543114887),(1210,977381184965771318),(1211,1720444882952658999),(1212,1396151622773956646),(1213,140204712927420),(1214,8377209640306520294174322013438007),(1215,10268876828),(1216,869296994543542434),(1217,1139540459775082653),(1218,1085494515534733448),(1219,111230510303786040438685744),(1220,11275542677),(1221,109961431654472),(1222,100065827004470),(1223,1153060609002873020),(1224,139648245604478),(1225,125906699329705),(1226,131951664210032),(1227,262470492037476332793191841836),(1228,117110606307475),(1229,9445818439365111021737),(1230,58337349278957948676317332),(1231,140754468479157),(1232,67102504287595721726804110),(1233,77078355922227602392293406),(1234,17181941821),(1235,855784545856987271),(1236,869295344739147911),(1237,59848580340445931772117127),(1238,140754468380829),(1239,10537345173),(1240,1013429776952729733),(1241,1153060609002676412),(1242,626448742861052901885496926262),(1243,139100368904340),(1244,139102516584605),(1245,855784546259771542),(1246,1031427680908943508),(1247,348491351847953538870689369633791144288287),(1248,77075699505508196780597405),(1249,127554691555464),(1250,3837215534296473141280),(1251,15237582615368918556697),(1252,9335137974922719338656),(1253,8302007728899599098006),(1254,1040442026653720711),(1255,194070111248406),(1256,34155733495849772466307094),(1257,76773541869104381845233790),(1258,4685909891720205828118),(1259,8892235973167320187016),(1260,38385793119740826197737504),(1261,6235715653377287422097),(1262,572014333589438520),(1263,140200618278976),(1264,1044961021927170212),(1265,711652310518341665),(1266,1544804498760589406),(1267,1085478022457639057),(1268,4685896367175817945126),(1269,119860593524916),(1270,1540300898059345990),(1271,122060488827037),(1272,1139538264443166884),(1273,103366241001619),(1274,564563529583925776382690467982),(1275,855784545857036423),(1276,12987016787982039646225),(1277,7121298999746523037841),(1278,14093884491596227657809),(1279,123709353959572),(1280,140202430685341),(1281,42041338537054265271732960408642986048),(1282,12148121748),(1283,76470978287233507569860753),(1284,8302003224201131188381),(1285,756683907134595081),(1286,8892235963271715520648),(1287,864776896871931929),(1288,3210048751589394792470),(1289,84627500849877976820645893),(1290,14497259541),(1291,1044961021926908037),(1292,62870636653085369849487502),(1293,1144031964371361887),(1294,716158662482231443),(1295,959354142341644435),(1296,39881383643390443131807643919503704200),(1297,62870046285209169761992837),(1298,72845455238512379174199438),(1299,8191075032088595030158),(1300,1396151622303997977),(1301,1139510222534189209),(1302,11806208974138932191257),(1303,65803925514002631188525785215066701853),(1304,1720444882482896927),(1305,9445818464106941358256),(1306,105561572900928),(1307,72845197011121893276901521),(1308,77078356133923176916386005),(1309,1720444884228038750),(1310,3137895),(1311,869298644079460514),(1312,85770363125788),(1313,103366241132713),(1314,13208945174268497936422),(1315,9445746394416463552672),(1316,9445602264932722991264),(1317,14905446628856175190060),(1318,3837314618985833488409),(1319,468426044131966998),(1320,4219216619733235869011128433573952),(1321,572004985794387999),(1322,626450254497965287935378170004),(1323,1080990368634232943),(1324,1139516820744937641),(1325,972894630655205529),(1326,99136086640974748669124625),(1327,140202833830042),(1328,77380144857962415681773744),(1329,8302021240249378193558),(1330,9445746397715132317841),(1331,62871559003799854343397511),(1332,125906229338245),(1333,633901773564405263816883191967),(1334,13577375657532561612848),(1335,14942159953224739758086),(1336,71939277553794800009076881),(1337,1085493417432490153),(1338,58337644489923968843964578),(1339,810734802868887639),(1340,869295344336420894),(1341,12618036865012607426579),(1342,123709353795737),(1343,9408978994411810865312),(1344,13208364209916567281737),(1345,139101174407316),(1346,968391031027835033),(1347,207264250781766),(1348,188026622558295),(1349,77380587377132908953485472),(1350,14295400517),(1351,1031442526463664276),(1352,7047444454062500708488),(1353,99136086640987943144554504),(1354,14647012062339038109700),(1355,1720444883154198590),(1356,123314603042287727034376258),(1357,7822234725107067043972),(1358,84626873552491430371459077),(1359,1657386792460812336),(1360,120410952949917),(1361,968373436358566035),(1362,11437260579666835742739),(1363,10330568524683177787400),(1364,72846488539946319787458735),(1365,118761551470749),(1366,125358956986572),(1367,981897982156210240),(1368,1144034165945630846),(1369,6383334645262242160775),(1370,1657386792460812368),(1371,227057674731582),(1373,68916630931832554942365853),(1374,118211795820692),(1375,210015244132399),(1376,1720444882952527919),(1377,108209708009455643145977879),(1378,1612345848115896367),(1379,9445818456959444754633),(1380,106115557138460),(1381,13909097250749998612500),(1382,1139537711398584407),(1383,139101174407332),(1384,1157525167309062198),(1385,17614157431096058850378155918396276740),(1386,1144046262788145329),(1387,210015244607582),(1388,1720444882952659003),(1389,1157565308946219072),(1390,141295700803648),(1391,3837174986504583413768),(1392,14094897809208430420000),(1393,8302003224201131196575),(1394,108312969494662),(1395,99135754568056224505602065),(1396,8412674663847988084868),(1397,1540282755445891091),(1398,9298118379386046660742),(1399,3088713),(1400,106115557138606),(1401,117111143178397),(1402,1720444883154100286),(1403,12148039828),(1404,1153060609002479789),(1405,72845418376549429549342860),(1406,140204713058492),(1407,8892362064611037724836),(1408,15237402453789557317663),(1409,981902380337037398),(1410,586851588115106511314404843673),(1411,15237582597774652137494),(1412,117110941851805),(1413,999917878961037335),(1414,118761551470739),(1415,477901681024119832446497955995),(1416,77380587377125211902304409),(1417,122408425186410819356295234),(1418,119688342092277903713206338),(1419,12617949347),(1420,954862087519248519),(1421,871608923411475773052359835680),(1422,64079746899606140114583684),(1423,959366236432547868),(1424,1080983771162443888),(1425,72846340893919642727358599),(1427,140754468872397),(1428,72845455265533977341075596),(1429,119860593524904),(1430,720662261975318589),(1431,84627500849877976820662279),(1432,959370086870974621),(1433,1787985130246430726),(1434,11437373169657520111635),(1435,1067478469435760772),(1436,8194885799887981708993058270806048),(1437,7969961813278951940243),(1438,7084310912915574169664),(1439,12101960385859286540356),(1440,123709756727450),(1441,96716463916146683206115345),(1442,14429782142),(1443,3088737),(1444,1540282755446136863),(1445,117111478493317),(1446,1031441426146336916),(1447,1031441426146459801),(1448,69218419633349396719222920),(1449,12986944728737324933137),(1450,515044718053547161499015979150),(1451,1860043276791914518),(1452,1035945575395221638),(1453,1860056472676524094),(1454,139104396083425),(1455,1540300897387995167),(1456,12282298470),(1457,140204712665245),(1458,17114136630),(1459,12618608866696914198601),(1460,31435871731111196889497625),(1461,4169401061504159514656),(1462,855784546259615879),(1463,1860043277261791305),(1464,15237582613719651131447),(1465,7969714103204348756103),(1466,972864940955279495),(1467,9445881516150320652447),(1468,959372835650085017),(1469,126457260343401),(1470,972865490711117959),(1471,140754468479133),(1472,131952670482535),(1473,33551454927356013437829124),(1474,1157564205408518270),(1475,475426405814287247182757134400),(1476,314466089897991987591131881504),(1477,131954818482281),(1478,1860038328989442079),(1479,1153061706366836926),(1480,12986944724889504325663),(1481,15503523894),(1482,15238046525165885333598),(1483,8892375574860163776647),(1484,1540278906014588953),(1485,125908578640073),(1486,125909182619849),(1487,123709488275604),(1488,227054990180374),(1489,1540287703248609302),(1490,7464483874264845839826124970721328),(1491,141302345244840),(1492,9445602263832808652945),(1493,118761551274137),(1494,14497259653),(1495,1144031963700273247),(1496,84628386334138555909193748),(1497,111225344864159680946511889),(1498,1720444884026400823),(1499,96716463925153332906426393),(1500,124521757767283154895495197),(1501,38387195238940657437827097),(1502,38387453493361538668937248),(1503,9445881516150320775343),(1504,5192928280498603478425379494158486),(1505,14093884491596093202487),(1506,131956697792617),(1507,77078356138423475055640735),(1508,711654512695975969),(1509,13577312605488242360365),(1510,9335137992517187002513),(1511,1080994217999245484),(1512,71939646596765414170345606),(1513,1153045214161264721),(1514,631425893485965107655808901268),(1515,15503523966),(1516,711647912471830561),(1517,9445881514501254660255),(1518,9445881516149314142367),(1519,1697904892972556313),(1520,1080973868241920017),(1521,8412539543764673282180),(1522,1139543212447015076),(1523,981897982155882520),(1524,67102393472023290648313991),(1525,84627500849877976820662289),(1526,7859218291844841676948),(1527,1062977070777934025),(1528,131956831232073),(1529,945862962411823154380201713688),(1530,5132036482521540800242596785127576),(1531,9335137994714465509540),(1532,348491185451042873032619359561676326510616),(1533,125908511531209),(1534,725163654659670032),(1535,118211795853513),(1536,12986944728737324982289),(1537,118211795460249),(1538,118211795656857),(1539,123709488275652),(1540,596741507091464576815783280772),(1541,999917878961578119),(1542,117111478493332),(1543,477901681024119832446497955988),(1544,117110136447109),(1545,1720444884026613847),(1546,68010268423848631332905102),(1547,99517144965253),(1548,140747689820184),(1549,100065759207481),(1550,1153060608935559341),(1551,206715769921592),(1552,1585320401457225760),(1553,6494015113553259995281),(1554,111225344864159682557190192),(1555,756683909819277361),(1556,9445746393866908999833),(1557,119687567288493311217205314),(1558,13503521126143398363185),(1559,6973337669961746153504),(1560,1031444175731146949),(1561,15237506058024617959497),(1562,9335137992516180377759),(1563,972865490711109768),(1564,1040457421158785193),(1565,8301940149613401129108),(1566,77077249176143168443449368),(1567,1153060604506030237),(1568,99135754595085519656919108),(1569,15237402448841687744537),(1570,100616454529047),(1571,4685981958111276752966),(1572,900820542868348999),(1573,1540282755446136851),(1574,188029843783767),(1575,6420241645857945133211),(1576,4685981958111276752969),(1577,626450254129021398712042291345),(1578,38386863053418398090657824),(1579,1035941177416278159),(1580,1697891148137685030),(1581,105565398024256),(1582,119988581118654520838250505),(1583,96718234970215894479208465),(1584,139650258681958),(1585,83571339952152),(1586,139099496489113),(1587,139099496456220),(1588,959367336615452819),(1589,8560104494653659881605),(1590,1540287703248461831),(1591,96717644530288698027540505),(1592,871608923411475771952847912968),(1593,59848285192545700758487175),(1594,77078356138400933590827036),(1595,7084265880767993774144),(1596,1720444884026400827),(1597,123156644921440),(1598,2292174757820739162940200808988716),(1599,12102005421855090442248),(1600,815244451555385360),(1601,468426044131958809),(1603,77078356133923176915927199),(1604,1860056472676524126),(1605,1697926886091186270),(1606,4685981958661636603960),(1607,1139514621721690279),(1608,1724948482781536326),(1609,13577744987886713684072),(1610,12148039744),(1611,76471310414200724954185792),(1612,6235720160275651002503),(1613,5152358504997449748517294527144000),(1614,8301940157310452310151),(1615,8264965591174996852832),(1616,55315034729915877442175000),(1617,1720444884227702831),(1618,626455392838612595821153370271),(1619,824254950418931862),(1620,626455090828527632095919751318),(1621,17114136678),(1622,31435650271098722861907993),(1623,76472859945201018222411830),(1625,111225861386506744799698991),(1626,60452526669359389095264328),(1627,3894675781945545143175014274596928),(1628,8302007711304795758740),(1629,139104396026081),(1630,1139536611148849264),(1631,9335097462316812542088),(1632,76473007604740144639770648),(1633,626470506403660189539518193826),(1634,8412404431376664789022),(1635,1035937327917416615),(1636,9335137992516583301273),(1637,188022797295683),(1638,1139514621653680156),(1639,96718234826099056733184032),(1640,1139543212245295273),(1641,348491518001453017728641284673004371083400),(1642,72541784865505680842326128),(1643,84627500849874128328622087),(1644,140754468774093),(1645,1035927981732978822),(1646,1135007722082852996),(1647,12987016787981905371153),(1648,84628017399257631876653076),(1649,7379521872338403491912),(1650,127555161366691),(1651,76473081517817778801025186),(1652,8560194570494699405457),(1653,76772656299278158145814654),(1654,9445881516149314019487),(1655,1044928033222500424),(1656,84627500890423567606513681),(1657,1044928033221836824),(1658,9445872508948784070686),(1659,76471679394125893476884642),(1660,9408843892472384053320),(1661,131952670482486),(1662,131956832239721),(1663,72846562344937562890952873),(1664,572008835561480223),(1665,1085497268072390820),(1666,9445746394416597770399),(1667,7859123709654858776708),(1668,1153060608935755985),(1669,7084410015749225414812),(1670,5792966772361092276360),(1671,911162256478245234053829091376),(1672,6288240249850220504047604797194247),(1673,5132046386947258031775077941543048),(1674,15089945617330784911409),(1675,1139510223205318804),(1676,7647042894575060158912220967141431),(1677,8523301094991194112132),(1678,76773541770015293968515198),(1679,5132046386645690659658074191765652),(1680,1153060604975890594),(1681,126459139653737),(1682,15503483006),(1683,4888635188481643205678709427503273),(1684,131956831846505),(1685,8855198339041673674776),(1686,1080990367828746312),(1687,77380144830941916288123055),(1688,103367843486942514710650889),(1689,633901773564405268764215738525),(1690,7859159740101682143365),(1691,68009715161141307633746065),(1692,1040457422299799716),(1693,139101174407331),(1694,1153060605781196962),(1695,14905446628856040898589),(1696,127005807853622),(1697,15503622198),(1698,59848063818106017361830023),(1699,77380587593336481553850530),(1700,4204040318582219300380643935137684414576132151),(1701,7896165840229682544737),(1702,524943402074197386377844367494),(1703,12618144956902162227225),(1704,105565196328985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717823,get4 s2717823 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717823 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa2d6c95b1009 0x25ec52f8a7d1756 0x7f43f8433f899a 0x102e2da840a8b63) (w 0x7cc5c78a7d1a15 0x144426687f10a66 0xde422b8d088a23 0x115e304858086f3)) (q (w 0x185c2cd86e70aa5 0x17bc1b088371126 0x11244ad887f0f8e 0x34b22c0c95b0c12) (w 0x16042f785e397e2 0x2fd42838b9d08ae 0x2d8c4ad837907c2 0x1f1c467437990f2))) (q (q (w 0x25ec4ad840b07c3 0x115e23b85328817 0x212a1d4c4cb0751 0x25c430b45818be6) (w 0x188e28c8aac8c3f 0x10e2373c5ef0f69 0x1fbc41b8bc70a3a 0x26fc3df4439964e)) (q (w 0x1d9a191c5bf0646 0x1df228ec78f0396 0xa44599488b8396 0x184c62c8a2f1222) (w 0x2c1c1a681d10226 0x206c4118a1b0ef2 0x1c0c497891d094e 0x34fa4b8c70b0dba)))) (q (q (q (w 0x138c29649bf850e 0x271255cc46314bf 0x256c4a94b259a7e 0x72c3bb4b338b7e) (w 0x33b41b84bab8e9e 0x16ec1e6437197ba 0x27b42a88291088e 0xd34089861305e6)) (q (w 0x2d0a179c4f10b72 0x2b8423a89970636 0x111e0728c0c879b 0x75c0e887650f1a) (w 0xdc43118bc688eb 0x2c045dc45b98fd6 0x17cc42885b90f66 0xbca2ddcafd062e))) (q (q (w 0x188e48f891d125e 0x14ac610831d0799 0x1c34385869f0dba 0xf36278892f15b2) (w 0x263a5a1c32f1009 0x24a44024bb9865e 0x2dc1408b549253 0x248e0e5892297bb)) (q (w 0x2fd642c8b5f0f75 0x32163b689f90e3d 0x32c63a481cf0e3d 0x133c0408c4d0801) (w 0x10061e18a868103 0x17cc4cb8345100d 0x207c41182b108ce 0xa2e145880b1036))))) (q (q (q (q (w 0x2ce42e38c130d55 0x26b44024ced8712 0x1732685c1d10ef2 0x2d0c40445cd8526) (w 0x34b62f7878e9687 0x2f72666c2691999 0x153c3d44495892a 0x133c0cd8b4b03f2)) (q (w 0x1e8c3d587230e96 0xafc0fc839697bb 0x2f24329874906ba 0xcd40ca81bb037e) (w 0x2026a9c8cf0666 0x35564318081875a 0x312c4fc80210d89 0x247436e81471246))) (q (q (w 0x1c0c385864b0cca 0x43417384f10e1a 0x1c6c4fe89d48d8b 0x1b142fd84ad0c8a) (w 0x13c440f8b6b021a 0xeb4267849c8d8b 0x27f65a1860293ab 0x207a5a1cb170f8d)) (q (w 0x11740404d5792aa 0x2065b5852b101e 0x243c5b5862f101d 0x78c2c884949ab3) (w 0x271461385ff0c5e 0x2e04153829b0b6a 0x17bc1bb88190c2e 0x356427484f30f3e)))) (q (q (q (w 0x255440289ad11ba 0xc5c4fe890f102e 0xa9e41187c31aae 0x248c258804714dd) (w 0x1c0c332891d0c9a 0x17ec1588a4b0e1a 0x11e08689c5030e 0x2d9224acb811955)) (q (w 0x26b43bc8495008e 0x202c18b890f100a 0x297a023c7511036 0xd1438589970dba) (w 0x61c2fd82b10516 0x1de41438495138a 0x201c40289ad11ba 0x11c27784eb0be6))) (q (q (w 0x1f0c40d8823054e 0x27f448789551016 0x203a023cd57062e 0x13c45b5828b969e) (w 0xac463e42a7921e 0xe2456c852b063a 0x1c2c34f892f0dba 0x2d8224ac70d0e06)) (q (w 0x201c24a85fb1702 0x23743bc82870d8a 0xa9c3a88805135a 0x1f0c40d804709e2) (w 0x243c40b89551016 0x342c6ab831713fa 0x2e4a023c60313fa 0x2052153c6d712fa)))))) (q (q (q (q (q (w 0xac45254047808e 0x261a24ac389070a 0x125418b8d3f055a 0x13bc27585b58d56) (w 0x203c2358b6b1572 0x74440d880b181a 0x27140b68c6e8c9b 0x2a74014416d83a2)) (q (w 0x2b0463740299a62 0x2b8401483cd069e 0x286c18e8c210a56 0x129c2df86191046) (w 0x199434f881b1016 0x1c0c497891d0e1a 0x25560e8870b0dba 0xc5c69f85dd0c09))) (q (q (w 0x17760e889c518de 0x3440a4801f02ed 0x261a00fc6690cca 0x177418b86ab08ce) (w 0x21a0bbc1d1138a 0x21e186817b003e 0x2e20bdc46714bd 0x23403380150902)) (q (w 0x64c32481610d72 0x386072818d01c2 0x77403b8a670d71 0x1ac11d861480ef) (w 0x34d413c86b905b2 0xaac4e283170c0a 0x7744038a1f00ee 0x1e7c1de80fb021a)))) (q (q (q (w 0x1b4427d84ab095a 0x14ac407845d08c2 0x202c5b58c210a52 0xdf440f87791036) (w 0x3c4141407783ae 0x9e633d84e68477 0x303216ccd43106d 0x1812233c8b31322)) (q (w 0xbdc32144e78f92 0x312c665870d0c96 0x2b8217bc703123a 0x1c2c36e8703125e) (w 0x2344fa84a28c2b 0x3946298b29013e 0x1e6440187bf0e8e 0x122c24088f28cf7))) (q (q (w 0x76460687470cf6 0x3945c8852b036a 0x303441647c98f32 0x27d656b890291e7) (w 0x104c0b08c0d04c1 0x14ac3e487bf036a 0x9863cc80e51722 0x32423e4c2c31551)) (q (w 0x13c42958ae1087e 0x2474497824493fb 0x91627889fd0dae 0x1c3434f84e102ed) (w 0x5de2fd87090df6 0x1b144038c8916c1 0x27e439480810ea2 0x1c0c385891d0dba))))) (q (q (q (q (w 0x286c41188170bf6 0x189c40f84a70c3a 0x20629180471012 0xeb43178b4b0a8d) (w 0x1d443628cfa8a8f 0x208c040855d0a8e 0x187450d8b6b101e 0x2024313881f094e)) (q (w 0x20640b8523008e 0x2043bc89b91009 0x18be6aa872e8103 0x281c05c829b14e1) (w 0x12bc0668059077a 0x1c343328143028e 0x1b160508703123a 0x1b124fec0e50949))) (q (q (w 0x151c5c546c588f6 0x24a440445478aba 0x292e313881e9253 0x2b32533c523008e) (w 0x5043bc88191612 0x129c3a88a1b0396 0x1b7435a8703123a 0x11c30e8a670e16)) (q (w 0x148c49485fb0102 0x292c40441419012 0x292e29180471253 0x11ee242847b1561) (w 0x299e40b81410515 0x27f61d684cf13f9 0x2ca54ec8b30f32 0x72c3a845d38ba6)))) (q (q (q (w 0x148c5c280469553 0x3c45668b9495c3 0x2b841d687790946 0x504554880f1496) (w 0x17ec3818a67102e 0x15a42db4a4b8102 0x2e42018a71057e 0x1bcc050806b07a6)) (q (w 0x11ec1d58d351562 0xcd44f787470c92 0x2ebc3b8879903aa 0xeb452584e909e2) (w 0x18743138aa9101e 0x205c2918047094e 0x299c0a08081036a 0x2bcc3bc41419012))) (q (q (w 0xeb43a88acd0396 0x2e045c585471032 0x202429180470c4e 0x20640b80810282) (w 0x2dac40b8781103d 0xafe56184b08283 0x25c4403891116c1 0x4ec3ac8703123a)) (q (w 0x17ec0b980810282 0x201c4c4864c8283 0x1a7c040881f0be6 0x1bec38586dd0e1a) (w 0x205c3c085fb0e12 0x50625381411436 0xf4e27584e10a51 0x203a23dc6eb0b99))))))) (q (q (q (q (q (q (w 0x11ec69f41418282 0x27540a0447b8636 0x159c3e44141902e 0x1d1c47c80e5140e) (w 0x16243cc88030f7e 0x5060a08c668b9b 0xfbc326c3c31955 0x111c3ca46eb8852)) (q (w 0x1c845ba801a8f93 0x2d2c25280e50ee6 0x25c60cd84cf075a 0x17ec40f89550ea1) (w 0x2040a08523008e 0x12c40208ad292ab 0x7c080863d028e 0x34fc4cb8cad061a))) (q (q (w 0x1aac2ee82ad0562 0x1a7c40d87511532 0x1c2437d870d0cca 0x2474665817b07a6) (w 0x14ac23085290e06 0x7e2fd870b0dba 0x17cc69f8495100d 0x1a7c2968177055a)) (q (w 0x202c40d86ab0e1a 0x17ec38586dd02f6 0x265c0438cac8203 0x19a415682b11a7e) (w 0x19dc32b86ab0e1a 0x17ec38586dd02f6 0x271423d8c6e810f 0x1aac0808525010e)))) (q (q (q (w 0x1a7c405881b0ea2 0x1b743ec817b0e1a 0x17ec38486fb0e16 0x16fc318801f09de) (w 0x148c02383d312aa 0x1c2c36e808106fa 0x156a00fc1410bf6 0x1ae440c8567047e)) (q (w 0x135c40784731222 0x150a043c523094e 0x287c04383ad0ae2 0x12ac2cd80fb077a) (w 0x1e7c4038c13095a 0x91417e8d4f0da2 0x1de430c85891046 0x11c40d8751103e))) (q (q (w 0x24bc04088170a46 0x7c0a0891d1996 0x14ac29487031842 0x21e2fd870b0dba) (w 0x2043a880770e51 0x7c0a08703123a 0x14ac04384710b7e 0x1de2fd870b0dba)) (q (w 0x4340d98375100d 0x2cac05086c501f6 0x27bc3e185fb0756 0x9e2043c1dd09d2) (w 0x203c4b7846b0dd6 0x207c3ec8729010e 0x286c3bc879f0c32 0x129c405881b0ea2))))) (q (q (q (q (w 0x20440b8523008e 0x1c2437d870b0d6a 0x13bc00f81410bf6 0x7e03b84f309d6) (w 0x38419d864716cd 0x1c0c48e88170586 0x6d4606880f0bf6 0x1f0c0728a07013e)) (q (w 0x7143cf81d10ef2 0x20400f81d90e52 0x18c43268a8680ef 0x394606880f00ee) (w 0xdf429180470ef2 0x20400f81d10bf6 0x122c2408ab080ef 0x1d42043c5cd0e8e))) (q (q (w 0x20400f81d700ee 0x2e42ef854280ef 0xfd41f78059074a 0x281c1e1809f0586) (w 0x1d1c4f780e5010e 0x2ebc54e87991006 0x13a425386190b12 0x3ec5d1408789e2)) (q (w 0xddc2f781b31032 0x1e7c3948a07013e 0x24743bc80e50f86 0x21c31884e90e06) (w 0x7440ec80770a4e 0x1ad400f81b5038a 0xdf440b85fb0e16 0x1de29180470102)))) (q (q (q (w 0x205c03b8971101d 0x2040ec81d1038a 0x7c0eb8751003e 0x294c5c9401f8102) (w 0x8945e840778f3e 0x201c05889d900ce 0x27c16185ab0902 0x10ec46e8b290bee)) (q (w 0x340c18b827b006e 0x18140f185890a86 0x14ac23687290b12 0xf945bd8077054e) (w 0x205c00f87c30aba 0x148c02386191046 0xa2c040877903a2 0x205c2a38c65102e))) (q (q (w 0x4345c94037803e 0xf944b58b7b1256 0x2fbc407407783ae 0x2043a8882300ee) (w 0x186401b801f0aba 0x205c2c48523008e 0x2e046558630806f 0x148c023803700ef)) (q (w 0xde00f808106fa 0xdc03b86191435 0x129c040837d003e 0x7e4878523008e) (w 0x14ac22e8d470bd5 0x1c5419140378c4e 0x2dac41e40478c4e 0x2a6203bc01f16f2)))))) (q (q (q (q (q (w 0x206295852909c2 0x1e82043c0e919d5 0x46c00d40e19622 0x7c5bc88348203) (w 0x21442fb88e48283 0x9ee467838e847f 0xe641cb82a3119d 0xb4403f81f90172)) (q (w 0x2c4454587a28517 0xa8e0da837d1aa6 0x2c441518ba91791 0x1adc13d42a3836a) (w 0xd9413dc2d100fe 0x73c3dd8745023a 0x1e543fd8ad10376 0xa9e0da837d0a46))) (q (q (w 0x1e8c0aa80e90cb9 0x25d40dd808517da 0xb0e0da877d1092 0x1efa186cb0112a5) (w 0x17bc21c43238dce 0x11ee0f187e888e7 0x200c3a38d2100fe 0xc3419184731082)) (q (w 0x1c0c00f846d16de 0x14ac22e85bf0282 0xc8e2fd870b0dba 0x1e843d584cf129d) (w 0x1f6c67c8bc68903 0x31342034547905a 0x133c2b8c0850aee 0x1c0c48e8b270a8e)))) (q (q (q (w 0xc8c186848108ce 0x16fc0a08703003e 0x1c2c36e852b08ba 0x186447743238bf6) (w 0x117433d43238646 0x21dc0e881d904c2 0x26b43b94261836a 0x12063d287a103a2)) (q (w 0x11ca2e6cb33104d 0xc3413084810802 0x17ec38586dd0e06 0xf9419185bf0282) (w 0x2b7458082608803 0x1c0c1f284010c32 0x5042fd870b0dba 0x314a130c3230b7e))) (q (q (w 0x1e643a380e5146e 0x2c040e881d90f7e 0x186456e88031166 0x151a200c1b50b7e) (w 0x17340e8897f17da 0x12040da801f164e 0x984200830d08ce 0x17ec381801f0646)) (q (w 0x314a130c5bf0282 0x1cbc186c0e50fda 0x25dc3e787a50efe 0x3ac4ed432397fa) (w 0x1e94413872f18ee 0x184c1488d3e8803 0x10041a6818718b2 0x103435582f7003a))))) (q (q (q (q (w 0x7c2368323063a 0x2b5c0a0813b0eb2 0x18546808703125e 0x1b74295845d1842) (w 0x15c200ec5fb0e16 0x74311886312d2 0x247400f852b08ba 0x16fc0a0870b0dba)) (q (w 0x762fd870304c2 0xefc11686f10b4d 0x184c08982911222 0x21ac1a68b0718b2) (w 0x17ec381892f123a 0x44e13085bf0282 0xebc1d080d91819 0x124451284090132))) (q (q (w 0x111c3bf81cf0e5e 0x218c4b480850aee 0x44c31187cf0f4a 0x984680801d036a) (w 0x5042fd8703003e 0x504435401d8b7e 0x26444e989da8227 0x98642e87471082)) (q (w 0x1c0c11fcb6f047d 0x2122148c01d0bf6 0x16bc2f985eb0aee 0x88217bc2bd0c32) (w 0x217445989d3099e 0x3ac57b8d1705ee 0x1b74295845d0892 0x2fb427242218e16)))) (q (q (q (w 0x8840da81d112fe 0x5042fd801f071a 0x344a110c291003a 0x2142bb82f781d6) (w 0x1f3c4318843104e 0x20dc1de82be8647 0x2142bb85f7080e 0x24744168949104a)) (q (w 0x1fe459242bf8dc2 0x3ac57b8d17050e 0x1aec3558671057e 0x16fc09d8759063a) (w 0x1174610861515ae 0x2b6438586dd0a56 0x50400e82910646 0x17ec381892f003e))) (q (q (w 0x3ec4dd42bf8442 0x345c25683430efa 0x23cc54b8af71372 0x308415f897f04f2) (w 0x1d6400f86150a52 0x1c2c36e891d0276 0x88456b8291003a 0x8862fd8703125e)) (q (w 0x153c61b80e90da9 0x25a4421808517da 0x111c3b942bf90c6 0x111c42443238f56) (w 0x3944ed43bf8efa 0x24c2233c7350f0a 0xefc08e8467099e 0x7440ec8323077f)))))))) (q (q (q (q (q (q (q (w 0x6d415f8467838a 0x7c00e82910442 0x265468b401d8282 0x1fa4110c7fb107a) (w 0xa4603f87bb03c6 0x11b443987451602 0x504381801f16d6 0x1b74295845d003a)) (q (w 0x22ba239c5fb0e16 0xc343c244818f92 0x1252186c7db0e6a 0x1aac2a3cd17137e) (w 0x1e743d0846101d6 0x4ec3ac87bb0f6e 0x22bc4ca8c0c8ae3 0x1fc3f48d168b9b))) (q (q (w 0x2fb43ed8735105a 0x34fc1a48cce8bbb 0x20e42efc6ab092a 0x118423885dd01d6) (w 0x117409d87590b9a 0x1aac57b85468c2b 0x11c4395874101d6 0x18540f185cd08c2)) (q (w 0x1d6400f83d30ae2 0x151e610852b0276 0x12042388bfd0bb9 0x2c042a3897f0646) (w 0x1a7c00f84730226 0x117400e87030e1a 0x17ec38586dd0a56 0x1206544814c88e7)))) (q (q (q (w 0x15c63ca80e503de 0x177600e8b6b11d5 0x133c0428a8902a5 0x1c0c48e88a70c2b) (w 0x191e2fd801f0bba 0x61c1c38ac51a7d 0x269c13a8343106e 0x262c41c87d70d56)) (q (w 0x3ac07480d9131a 0xf4c2e684610c8e 0x1c3434f813b0eb2 0x21ac61087030dc2) (w 0x1b7429584730bba 0x17ec0a0801d0e16 0x20340a945cd803e 0x2d2c0728647894a))) (q (q (w 0x34ac4578795099e 0x193609d87fb10b2 0x1cd43c2807f1a19 0x195c26786848caf) (w 0x11c44bf84ad01f6 0x14ac381891d0c9a 0x19362fd870b0dba 0x1eac334c11d13b5)) (q (w 0x185630a88490e6a 0x11cc2ee85cd0c99 0x21aa00ec01d003e 0x11ce00e8141038a) (w 0x209c0758a8913b5 0x7440e787a50e5e 0x17362fd8703123a 0x224c2d989771081))))) (q (q (q (q (w 0x1f1c3d0877b0e56 0x10cc01380928bbb 0x8cc03f80b10172 0x1e3c12d809f0576) (w 0x26dc68b87210ee6 0x2a1c1e185dd15ee 0x173438181b5125e 0x7c0a083e508e6)) (q (w 0x7408981d90bf6 0x9c0758834804f 0x10ce0e8886a804f 0x4741238a1f0da9) (w 0x1dfc42180e503b6 0x19a43b941db8f4a 0x12022e6c77d0e42 0x1c0c48e8bd900fe))) (q (q (w 0x26d44ed4481836a 0x1cb42fb873e8bbb 0x7642e684810bba 0x120600f8a870786) (w 0x8d40908c4d1a89 0x6c3be87210ee6 0x120407480d901ca 0x9c21981db03b2)) (q (w 0x1c0c48e801f08e6 0x740da81410bf6 0x218c5448846804f 0x76c075882683b7) (w 0x73c4b487a50e5e 0x1c0c48e81d10376 0x111c3bf41db8bf6 0x2a240a7443390c6)))) (q (q (q (w 0x7c45384cf010a 0x1c0c48e81db12fe 0x740da81410bf6 0x11c03b401d804e) (w 0x2dac5808d01146a 0x506313839a804f 0x15cc2c48cd1104e 0x1c2c36e852b08ba)) (q (w 0x53c03b8872829f 0x17ec00e801f16d6 0x1fa405085bc80ef 0x179c0f1807f144a) (w 0x210416a8d49029f 0x1e044a887a10e56 0x148c2b9858919a2 0x1d121cdc37d0bf6))) (q (q (w 0x9c03b839b0522 0x14ac5b5845d08da 0x1c2c36e8703003e 0x382013c01d0bf6) (w 0x16fc65e8cd10c4e 0x209c03bc01f003a 0x74400e801f19a2 0x233a070c0270376)) (q (w 0xa4634482550466 0x210462888370ad6 0x1cac4d182d100fe 0x2de441e87a10f8e) (w 0x73c0dd801d003e 0x1002070c0e1004e 0x73c07088271822 0x7c01381d10376)))))) (q (q (q (q (q (w 0x34040238a3481c3 0x1f5a1cdc5bf038a 0x32640d28649048e 0x2d0c413877b0f42) (w 0x6d44bf8ccd137a 0x740708027171a 0x69600f85fb0e06 0x91e54383c311e9)) (q (w 0x10063ca89b71079 0x11ce03f856b197d 0x1206390877b0f1e 0x16cc2b58d191081) (w 0x1f1c3d0872b1126 0x2a1c1e18481136e 0x2e340d281d912fe 0x1c0c00f80e1004e))) (q (q (w 0x9e1f2801d0bf6 0x1c0c48e891105b1 0x7400f8cd10bf6 0x17dc47a40e1804e) (w 0x24745b588591222 0xa9a0d2c5fb0e06 0x32f443982a30be6 0x314416c42a390b2)) (q (w 0x2de44d187a104c2 0x22544134261803e 0x73c1518261054f 0x3840d281d10376) (w 0x7400f84a702e6 0x177439f41a5804e 0x1d1403f857084c3 0xa8e2958b6b08da)))) (q (q (q (w 0x17ec42c85f7048d 0x1e3a123c0e1004e 0x17cc3cc8c510bee 0x316c42145718efa) (w 0x1936630885c8bcf 0x4e611c80c90271 0x1fc2b5855b029a 0xd72338c72d10a6)) (q (w 0xb44045838f0fde 0x70c33885f70e7e 0x1cb21aec1b5032a 0x1ed2338c7a30bba) (w 0x156a120c5f70482 0x1e8c429856b046e 0x18342cd835d0482 0xcd40c9818d0c9a))) (q (q (w 0xef41e185e716c6 0x91c2b880e5150e 0x6d400e892f094e 0x9c0d280e10546) (w 0x1c0c48e870b0dba 0x6a120c01f0bf6 0x84c07480d9046a 0x1ddc3b987210b9a)) (q (w 0xa9435b42138efa 0x281c4da855b0576 0x15ac11b85b300fe 0x1f2c3d188530e5a) (w 0x9843da423781ca 0xef41e182370bee 0x76410980e5150e 0xa8c0da8241038a))))) (q (q (q (q (w 0x129c01381a501c2 0x1c0c48e801f0a46 0x742fd870b0dba 0x25a41d68844804f) (w 0x15cc2c4814110c6 0x6962ba840881c3 0x34ac45783ad099e 0x2de441642378276)) (q (w 0x1174381891d0c5e 0x17ec38586dd0a56 0x90600f8027003a 0xeb426780850349) (w 0x8dc2388240834b 0x11740d2802701c2 0x17ec38586dd0a56 0x22ca11bc01f003a))) (q (q (w 0x9062df878105e6 0x69411b8b010a8e 0x1a7c00f852b08ba 0x24bc48e870d0c96) (w 0x17ec38586dd0e06 0x1f5a11bc027003a 0x1cac0cd8b4b16ea 0x91e41689490f42)) (q (w 0x9861c78343156d 0x73c0ed8b79048d 0x7400f82370376 0x90407041db804e) (w 0x1eaa070c01f034a 0x1cd40f7830d1692 0x6943c280e117c2 0x38600f852b08ba)))) (q (q (q (w 0x10cc17987811539 0x3842df839b00ee 0x1b7400e802703b6 0x1c0c48e892f0e16) (w 0x1de2fd870d0c96 0x2145a581011285 0x4063c284cf0336 0x1f6c587808f0d7d)) (q (w 0x32640c9818d0c92 0x4040728335169a 0x27543c2408f8646 0x46c1188d448203) (w 0x112c04480d5082e 0xaec51080b1089a 0x1cd403f8a07013e 0x3945a687db061a))) (q (q (w 0x23c21981d90202 0x6d403b8b490646 0x7c29181db01c2 0x24bc48e870d0c96) (w 0x17ec38586dd0e06 0x20b203bc027003a 0x3864c580d590f6 0x1b74295845d034a)) (q (w 0x17ec00e80270e16 0x9ec39341db803e 0x26a407480d914f2 0x2f7430a8365023a) (w 0xafc2f9813b094e 0x5cc0dd81cf0586 0x338a11bc1b50a46 0x64c42487350112))))))) (q (q (q (q (q (q (w 0x39419a8b4d0cae 0x8dc04781c30202 0x6d423381b5057e 0x74013807703b6) (w 0x7c2fd8703123a 0x20f43138b10803b 0x9e5bc87a10f8e 0x20d403bcb7910d5)) (q (w 0x7400f8303011f 0x83c611872683b7 0x5c0068013041a 0x2a0451885a8846f) (w 0x1b2432286e50e36 0x261437788e51222 0x239c64082870cf2 0x20d40758af71a2e))) (q (q (w 0x44c09d8759003e 0x11b422f846b1842 0x26e43c642418a56 0x138413dc835048f) (w 0x2142120c5290482 0x3ac39e87b30cd2 0x11b44758241106a 0x76c00f852b08d6)) (q (w 0x90411f86d68483 0x1774395423f83b6 0x1734120c9b90f42 0x7140e881d912fe) (w 0x7c11f81db0226 0x2474400814083b7 0x16246688b49104e 0x74181801f0ae6)))) (q (q (q (w 0x21cc5bc883c847f 0x7c088823f13a2 0x8fe00e830303b6 0x16fc6688027104d) (w 0x11ac5c488408547 0x7c5bc80271346 0x21b42f78876857f 0x14ac36b8b6f16e2)) (q (w 0xa8c15f887308d6 0x7400f8303047e 0x189c4a8423f83b6 0x7c6688827057f) (w 0x31244b642f383b6 0x11ac29588250dae 0xf9400f8b79107a 0x7c17982a7047e))) (q (q (w 0x1b6c34a42f383b6 0x16fc668888f1892 0x265443d430d87ca 0x31244474323907a) (w 0x1b5c48e84ab112a 0xd76191846b0a56 0x7400f82f3061a 0x53a186c1db07ca)) (q (w 0x1174236872b05aa 0x1e045b786d70a56 0x223c3d082d90bee 0xd742b9858919a2) (w 0x7c11f830d05e6 0x53e0ed83e5003a 0x5c402784191441 0xe3c06483130fae))))) (q (q (q (q (w 0x1fc1688627029a 0x1cac5bf818d1a6a 0x33344de88270ef6 0x6540dd81c312fe) (w 0x21ca0b8c1b50a46 0xb44148423f804e 0x1dea148c56b00fe 0x73c4bf8ccd181e)) (q (w 0x15ac3a682910e56 0x268c4208c51106e 0x8fc3d088270f8e 0x22541f281710546) (w 0xa8e00f8303047f 0xf9400f81c502e1 0x7a0b8c1db029e 0x8fe0ed814f047e))) (q (q (w 0x7644bf82410425 0xa8c0b8823f03a2 0x7400f81db029e 0x20b45bc8862829f) (w 0x11741de895c82e3 0x2142ba81a5080a 0x23c0b883ad099e 0x53c00e801f0606)) (q (w 0x2145a5864683b7 0x229c42880eb099e 0x53c00f88350fd6 0x275407041db83b6) (w 0x3860a7801f03b6 0x1f5c0dd811b0f41 0x30dc07580e912fe 0x133c0428bed02aa)))) (q (q (q (w 0x76e0da830302e2 0x153c00d81bb0f51 0x3a4072865d0586 0x2145f68155186e) (w 0x1eaa109c1b5099e 0x7140e881d9077e 0x76c1098171036a 0x7c00e814f01c2)) (q (w 0x2de44d18840803b 0x15f42bf82da81c3 0x1e740758d16829f 0x16e441a41db8f42) (w 0xd0c30b85af03b6 0x2c9c57e8317070a 0x13c427488ef0c32 0x1c3434f801d09e6))) (q (q (w 0x84e08983030bf6 0x1aac11fcd3f0929 0xa1c3b98ab90483 0x1edc3dd81db1372) (w 0xa8e09d87590f42 0xb0e2358ab90b69 0x239c41a88eb048e 0x13ac277813b0eb2)) (q (w 0x1b74386869f003a 0x17ec38486fb0e16 0x84e10981130606 0xfd41f78023074d) (w 0xb6e5a385fa85b3 0xbce66887811081 0x1f1c39585b31125 0xfbc1e18481136e)))))) (q (q (q (q (q (w 0xb0c4bf82790852 0x14b41f2813b0eb2 0x1ad419187d9156a 0x1b7415187090df6) (w 0x1c3434f82f30e16 0x38415383030bf6 0x13ac27984f10426 0xb0e00f801d09de)) (q (w 0x8843a28c8108f5 0x1174235846d107a 0x21044c8887a8443 0xa8c11082c3061b) (w 0x1c34385869f0dba 0xbcc15383030bf6 0x13c400f821301c2 0x7427984eb09de))) (q (q (w 0x8862f987a28427 0x23bc10985f310a1 0x30aa151c01d09e2 0xfbc21482d90d42) (w 0x20944c6887a8587 0xa8c109801f0be6 0x13c400f82a3061a 0x29fc3d24213803a)) (q (w 0x26e43b942a38f3a 0x6d415187a103a2 0x44c0e8827a8547 0x1ee431c427b8426) (w 0xfd401180630ca2 0x1d641e18c6d07de 0x1cac2d988368047 0x8c24089b70f8e)))) (q (q (q (w 0x1c0c385891d0d6a 0x764181897f0bf6 0x38415382a303a2 0x13c409d801f04f6) (w 0x74109852709e6 0x26e40e8879880c7 0x18c070884110ee 0x7427984f1003e)) (q (w 0x110433840638426 0x7644bf85cd1372 0x18c070838d03a2 0x13cc278801f0426) (w 0x33040474063803a 0x7c0b880e1104e 0x7427984f10276 0x3ac669408f80c6))) (q (q (w 0x1e743d080850aee 0x2f52070c6190f56 0x84e3ed882d1316 0x175420383bd0aa5) (w 0xe141a186170b36 0x186457e85ff062e 0x84c0428577099e 0x18642f780e10872)) (q (w 0x84e0bd824081c3 0x1eec4dc82870ee6 0x1d643db87a103b6 0xa1c10941db8276) (w 0x262c4dc8d170f0a 0x22ac3ed88af105a 0x1c02109c13b0eb2 0x54c08a811b1822))))) (q (q (q (q (w 0x2fb2120c83d132a 0x20e43a080eb03c6 0xa8e0bd85de84f7 0xa8c4bf8bfd17d9) (w 0x21412087d904f6 0x3840ed8213099e 0x13a409d8759003e 0x7427984eb09de)) (q (w 0x1b84386869f00c6 0x1bec38586dd0e06 0x23c18185fb0e12 0x20b44dc878481c3) (w 0x6d40e8897f17da 0x18c00f808f01c2 0x30dc0438bec811f 0x21426781e51286))) (q (q (w 0x242410a8a0c810f 0x45408d82a30de6 0x345c0a9869f0dba 0x26442fd870d0e16) (w 0x1e640e883031082 0x2140438877088e 0x240c4598803099e 0x7c253808f175e)) (q (w 0x13bc278813b0eb2 0x23e031801d09d6 0x26343eb8375134d 0x38607580e901b2) (w 0x4741d78a5b1049 0x21407081530cba 0x7c11084f9099e 0x23c031801d09e6)))) (q (q (q (w 0x4744c8815281c3 0x22cc42e84cf010a 0x18c04780e1175e 0x7c253801d09e2) (w 0x72c5b18772803b 0x2f7a031c74b0f4a 0x4345d1408f8786 0x172c216827881c3)) (q (w 0x14ac1f484b083b7 0x21bc54188388427 0x2ae461582128483 0x10fc2708ad284f3) (w 0x14ac2948c210962 0x30ac2348a5e84f7 0x194413c806504f6 0x84067863b0c72))) (q (q (w 0x172c2a889de84f3 0x2bf44a6842d10e6 0x1dea13dc52d15a6 0x1a4a153ca8316c6) (w 0x26f456d84e719be 0x1dfc41389ad15fa 0x9ec29282a70f4a 0x12bc27784eb09e6)) (q (w 0x33340038c4b166a 0x8401f824104f2 0x140a18147019a 0x1c82120c10d05ce) (w 0x18745b1839505a2 0x26f4141427b86da 0x1dfc41380f10507 0x754666806304f6))))))))) (q (q (q (q (q (q (q (q (w 0x9040da81cb037e 0x199448e86dd0df6 0x1c0c38587090c96 0x318c18285fb0e1a) (w 0x18e304801d003e 0x2c9c5e383711879 0xa8a120c74f0c32 0x9ee173800507a6)) (q (w 0x3c419d81dd0505 0x1c7c13d87490507 0x1db4238846104f7 0x1a7c00f852b0482) (w 0x1da438586dd0e1a 0x17ec3818b010e96 0x1d4c17380631836 0x1d3c5e34241803a))) (q (q (w 0x1db43ec827a854f 0x90427484ef054e 0x7c3b4874b0ea6 0x1c0c580870d0d3e) (w 0x1c2437d870b0dba 0xb9c0318c1b0bf6 0x2b44e24241803a 0x84c003863502ea)) (q (w 0x14625852b0a52 0x1b74381891d05ce 0x2b601085fb0e16 0x9e447d878111cd) (w 0x1c2c36e8703123a 0x17ec3868665028e 0x1dcc30c89ac82eb 0x1dea109c7a10f76)))) (q (q (q (w 0x31d213dc7c7187e 0x18645bb827b135a 0xcec4de88ea84f7 0x84c13d883d0f2a) (w 0x334580800502ea 0x192c01f80ad09d2 0x19945d881470e06 0x90408685fb0e1a)) (q (w 0x18c00e82e71836 0x11ac55a4175803e 0x247406782790c6a 0x1bec38586dd0e06) (w 0x261a13dc0210e12 0x19543208a990562 0x135c1f280650ca2 0x1edc3b9833b1556))) (q (q (w 0xa9e29184a70f42 0x77436280bb13d5 0x1dec449872b13de 0x24742578acd0f8e) (w 0x154469640bb8e06 0x1b740ed852c85e7 0x76e38486fb0e16 0xbcc0ed846b0fa1)) (q (w 0xac44b241db8f22 0xc3208a990aa2 0x19540ee866d0e82 0x19427386510c9e) (w 0x2aac26b83e5137a 0xa9c05d81db0676 0x2a94257828f068a 0x1f6413d8007166a))))) (q (q (q (q (w 0x13bc27581750b7e 0xfc01080ad09d2 0x4345d88147019a 0x7c29184a70482) (w 0x1c34332864b000a 0x1bec3818b01123a 0x18c60d85fb0e12 0x26f2001c01d05ce)) (q (w 0x1d2411d80f10676 0x6d40eb81d10ea6 0x7400f80630006 0x18e3138a6a8007) (w 0x32140f482d104c1 0x1b743a9832f00c6 0x3404381870b0e96 0x1d3c3ab801f0bf6))) (q (q (w 0x74001877109e2 0x1d2c1a1893280cb 0x1d3c31380631336 0x1bf43b340ad865e) (w 0x1d9417582ed19ce 0x1d4c278874f095a 0x20c5a840bb8eda 0x3214235875d0eca)) (q (w 0x2ec48e86d70a56 0x1943a980ad0eda 0x1d5c3a7877109e2 0x196001801d003e) (w 0x9e43cc899d1081 0x2ebc481880310ee 0x33401f84ad09e2 0x247436e8143028e)))) (q (q (q (w 0x1c0c385864b0cca 0xc1408685fb0e1a 0x1400f84a700ca 0xd7a032c00305ce) (w 0xb443a5838f1486 0x26e43a48cb10376 0x1d5c3a78753065e 0x1940da801d003e)) (q (w 0x2104078899c815b 0x1efc40188770f32 0x5d664180ac8177 0x6fc0ba84f10175) (w 0x7c03280ad0396 0xc5f940658006 0x306c2fd8703125e 0x2b600e82e700ca))) (q (q (w 0x1e64420833b0f81 0x334481803f04f2 0x4345d88d4f028e 0x247436e80ad03ae) (w 0x1c0c385864b0cca 0x19460d85fb0e1a 0x7c17380050006 0x264c3b24003803a)) (q (w 0x7c3ab8753065e 0xeb4201403f803a 0x15d465f40658aea 0x742f98754815b) (w 0x37c3ad40bb8006 0x164357875c82eb 0x2fdc65f83a5075a 0x1d4c3b282170ae6)))))) (q (q (q (q (q (w 0x76e00e876d003e 0x76c11dc5f70ecd 0x76e00e80030eaa 0x1c7c04180ad0ec9) (w 0x31442ce875d0a96 0x2ec3b881db0476 0x743aa801f0ea6 0x1d4a01fc03f0006)) (q (w 0x27dc0ba40bb803a 0xdd405d8c111942 0x13c427987710e96 0x743aa801f007e) (w 0x1824224403f8006 0xafc41a40bb8006 0x311c1de806482eb 0x117439588350106))) (q (q (w 0x322436b852b13f2 0x5d441e839d105a 0x7c05d8841104e 0x76e00e8acd106e) (w 0x1f6038807d0e01 0xf343558ac102d9 0x24bc386869f07a6 0x3084381891d1996)) (q (w 0x9142fd870b0dba 0x33fc18a416d860e 0x20f43e388351276 0x1dec3688c130b36) (w 0x117441e857702da 0x91441285290a56 0x20b417e87a1125e 0x1c2c36e8c2116de)))) (q (q (q (w 0x17ec381891d1996 0x27d44208c8b060e 0x24bc001801f0176 0x76c18385fb0e06) (w 0x745668837007e 0x13c400184488177 0x240442c40bb8176 0x16ea0edc5f31086)) (q (w 0x84a11dc619060e 0x1e044d6823b18ea 0x2ec0ed8619164e 0xfc083801f0006) (w 0x1c0c48e84ad0d86 0x2ec0ed83070bf6 0x76e01f801f0006 0x2142109c99310d5))) (q (q (w 0x256c05d423b96a2 0x8ac1de85588483 0x21442e382ad00ca 0x1b8404081770cea) (w 0x118422e85290e06 0x1f6439680830a56 0x1c2c36e87090df6 0xc1c5b588490bf6)) (q (w 0x5dc141877c82ef 0x1bec3ec87750e5a 0x12b408581db0e12 0xc1c2fd8703123a) (w 0x2ec00182410f26 0x5de2f9803f003e 0xc0bb85f310a9 0x210c568899e82ef))))) (q (q (q (q (w 0x266a0edc0bb0006 0x9061978cf70c4e 0x8bc435821715fd 0x90419388dd0592) (w 0x32541208213192a 0x23aa109c01f0176 0x21cc19782619326 0x2ec0ed801f0426)) (q (w 0x1cb4041823a83b7 0x212442187cb13f2 0x322436b4213873a 0xc00f885d0426) (w 0x84e0bb81db0176 0x8ee25689e511dd 0xbfc30282350b29 0x264c06f823b01f6))) (q (q (w 0xcbc5418a5919ee 0x2ec60885bf02ee 0x2b4435423b803e 0x8ec431872f0106) (w 0x76c295846b08e2 0x2ec1098c95003e 0xcbc4c988ee815b 0x2b436b8c8910ee)) (q (w 0x5dc05d801f03b6 0xcec4de8850815b 0x2dbc0b6877d01e2 0x24bc4fa800310ba) (w 0x2b418385fb0e06 0xfc00f80bb02ee 0x26ec64782fe83b7 0xc1c18b8cad0686)))) (q (q (q (w 0x8d44c986bc8427 0x18c42eb85db04aa 0x524301860500b2 0x84c16f80cd01be) (w 0x19941be85231822 0x8ee18385fb0e1a 0x8ec42e8a3b03b5 0x1c0c4978a4f01f6)) (q (w 0x5dc05683070bf6 0x2ec01f8003003e 0xdd406f8b86815b 0x256c4218c11192e) (w 0x37c37941778442 0x21dc6088c971352 0x5de0bb8baf10ba 0x76e001878110a1))) (q (q (w 0x25ba110c57513c1 0x1ad423583c30586 0x9e618385fb0e16 0x85c13c82211091) (w 0x21540ed885910a2 0x2b427884f302ee 0x129c00f80030176 0x34720edc5f3007e)) (q (w 0xdbc4fb4279824a 0x304413c823a84f7 0x5dc0ed8baf10ba 0x129c05684f109e6) (w 0x2ec01f8003003e 0x217c3f08888815b 0x1e9a0bbc5fb060e 0x5dc381891d073e))))))) (q (q (q (q (q (q (w 0x2ec01f801f015a 0x5de6a08852815b 0x76e30480ad0006 0x2ec00f8ce710a1) (w 0x2b400188530f96 0xf4c014816c8477 0x24743868665048a 0x1b74610852b0e06)) (q (w 0xa618385fb0e16 0x169c1f282490de9 0x2a5c6098d4b0526 0xa43be86d101e2) (w 0x215405d801d094e 0x24bc48e8245015a 0x3084294852b0e06 0xc1c2fd870b0dba))) (q (q (w 0x76c42e823b1086 0x34fa0b6c03f0006 0x26b42e0877d1966 0x11ac67686310492) (w 0x14ac610816d0b7e 0x247449786dd0df6 0x1c0c38587090d3e 0xc1c12285fb0e1a)) (q (w 0x76c42e823b1086 0x2b405d803f0a46 0x5da0b6c00310aa 0xc0b684f1015a) (w 0xcbc4c988e482db 0x7c05d80ad10da 0xa447c41778bee 0x17cc4fa85f70f1e)))) (q (q (q (w 0xc1c2fd8703125e 0x3ec10986028053 0x16fc2f98631149e 0x5dc1be83070052) (w 0x26e4056803f0a46 0xa600f80bb02da 0x5b401484f1083d 0x17dc4464029815a)) (q (w 0xa60568029000a 0x1c44559835f071d 0x1cb469a864905a2 0x210c3be86530f46) (w 0x6d4001801f0f96 0x7540df81cb03ae 0x17cc056c03f0052 0x2eac48287948177))) (q (q (w 0x18dc3a2416d836a 0x5b419a89c90f76 0x2444431416d836a 0x260a0bbc1b5146e) (w 0x37459e8a510bb2 0x24740bb8c53187e 0x21cc2fd82d50e06 0x1f3c3bf87a50e5e)) (q (w 0x7400f816d1aa2 0x6fc0e581d7036a 0x2b401f802903aa 0x1d1c1b389fa81bb) (w 0x1e8431b872a82db 0x323443b4177999a 0x2ec06e81771aa2 0x72c0eb81b5003e))))) (q (q (q (q (w 0xfc01481d5037e 0xcd40b640bb815a 0x13c42f9879910ee 0xcd431b40dd836a) (w 0x1474436873f0f6a 0x7c56680dd0176 0x75c0da8003003a 0xa40ea81bf0396)) (q (w 0x2c7a001c0ad007e 0xb7c50787731352 0x2b400182691372 0xa40eb81cb037e) (w 0x20f2001c01f007e 0xc2af8adb0e2a 0x10141508cc6803b 0x17b41d6808513ae))) (q (q (w 0x1574428884912ea 0xb4c31385630a9a 0x21414a89d68053 0x33d43d58589119e) (w 0x2c440148d010f66 0xc2b1855d003e 0x157c3138c190c4e 0xc2b1855d19e6)) (q (w 0xfe00e8841003e 0x218a056c55f1079 0x1d5c4b4886b1736 0xc2b180ad007e) (w 0x209c00e8840807f 0x1c5200ec03f09e2 0x2e3c24c403f8c3a 0x6943e284cf085e)))) (q (q (q (w 0x7e430e8cfd0bc6 0x7c29185ef14fe 0x1d9a056c03f0006 0x159467940bb959a) (w 0x157400f883d015a 0xfc00e80bb0006 0x1ed468088f8815b 0x2d7c01340dd90a6)) (q (w 0x2fe44c74027803e 0x189c2ae83e510a2 0x2144c28d3c82db 0x2104013816d1092) (w 0x37401b86d7123a 0x189c6728b11175e 0x157425385bf05a6 0x9e00f80bb0006))) (q (q (w 0x5b600e80ad107a 0x250c225811b07c5 0x133c04281a5080a 0x33f42f180dd075a) (w 0x331206ec55d094e 0x7944a18bed01d2 0x133c0428d010f66 0x101208dcbc504ea)) (q (w 0x2140cd83ad1a36 0x5c40bbca17099e 0x159400f855d0236 0x5dc424411b8006) (w 0x210406e811b10a2 0x7c0b6856519e6 0x9c05d80030aba 0x22ca06ec01d015a)))))) (q (q (q (q (q (w 0x2ebc48480870aca 0x2b401380dd09e2 0x2ec001801f094e 0x5dc431401d803a) (w 0x1f3c2ae856510d6 0x7600e8826804f 0x4dc00181751a51 0x76413801d0276)) (q (w 0x21e001855f0ccd 0x2b642c85651091 0x37669c820d02ed 0x20f40bb85651059) (w 0x46e41b87c7106a 0x692043c0870509 0x20b427886231002 0x7c41288351082))) (q (q (w 0x158c2af801d111e 0x5b604387530006 0x14ac36383e713d9 0x25f44bb86d70e2e) (w 0x210441b84f110ae 0xc2ae85bf104a 0x5b4043801d111e 0x7c0b680bb0236)) (q (w 0x20b200ec0030aba 0x157441a893b17de 0x20f400185630b7e 0x4ec09b88370abe) (w 0x2cca00ec003003a 0x1dc3b240878c32 0x16ec3c6407799a2 0x26b400f80770177)))) (q (q (q (w 0x331208dc619164e 0x23bc10a84f11a02 0x46c0a98a0d172e 0xc0c26780851a2e) (w 0x1fac4288d2301d6 0x7c03b8cd10eca 0x46e001854d0aba 0x189c2788d0119e9)) (q (w 0x23bc0b6c32f00c6 0x22ca0b8c86b0fd6 0x2fdc1d6886302da 0x7c0b88217197a) (w 0x2b445dc416d8b7e 0x21c0b6884310a2 0x5c600185630b7e 0x2c9c4d683070175))) (q (q (w 0x46c00f8cd10c32 0x1f7447740bb82e2 0x2eec4594175821a 0x5d410b8bf7075a) (w 0x5c40018563003e 0x2ee00e80bb0236 0x212410b83ad17ed 0x7c2b180bb10a2)) (q (w 0x21b205dc01d0006 0x347a08dc76716f2 0x7a0bac0eb19de 0x1ed20bbc01d00ee) (w 0x23e403184f11a02 0x5b20cdc86d0fde 0x1b5c0a3852b07da 0xc27889c70cbe))))) (q (q (q (q (w 0x21da0b6c10d060a 0xda023c16d008e 0xb4c2788775139e 0x210c42e885300c6) (w 0x21c0bb80470f96 0x74001855d003e 0xf940ba40378176 0x33442f788e4808f)) (q (w 0x3344472416d803e 0x9542368c8082eb 0x27a436b82250a56 0xaac3b288a712fa) (w 0x23bc278834d18aa 0x1d920bbc3030aba 0x157400f8177008e 0x5b40ba8cd10006))) (q (q (w 0xdc05d801d003e 0x5b66688850808f 0x11e00e801f008e 0x23ba0bac175003d) (w 0x5d42f787e519a2 0xdc023816d003e 0xde00e801f0176 0x33f42f182170441)) (q (w 0x21ca05dc54d008f 0x5b65bc8027804e 0x1d3c3ab8ce70ec9 0x2ee05d811b02da) (w 0x1b2a08dc95b10d5 0x14ac47584ad0b86 0x23bc27889c70dae 0xc05d810d0236)))) (q (q (q (w 0x1fec67340bb803e 0x1f6c673411b90e6 0x34e408d856510c6 0x214208dc047042e) (w 0xc00f811b0176 0xe8a05dc037003a 0x156c10283d7022a 0x31ac12a829b0576)) (q (w 0x26e468b81530466 0x3ac267808517da 0x1f942f788ee82a7 0x2f143f581530eca) (w 0x157400f852319fa 0x1db20a9c37d0006 0x178a0b6c7670abe 0x54c10b80030442))) (q (q (w 0x335465f4175803e 0x32fa0bbc76d0306 0x15943ae8183196a 0x24220bbc55d02ee) (w 0x17bc45941a58bde 0x5dc3f281a50aca 0x85c0ba8a171a72 0xc2ae801f02a6)) (q (w 0x15941d6884882a7 0x244c42c88511872 0x7401b80bb02a6 0x20b200ec003003e) (w 0x2fbc00180378ac6 0x1624001855d106e 0x5c40cd40bb906a 0x21e00f80bb010e)))))))) (q (q (q (q (w 0x16243aa86591115 0x2b4442988510052 0xc00f80871086 0xe62014c5bf003a) (w 0x209c169862717f2 0x1574253883501ba 0x7403b8acd036a 0x1de014801f0006)) (q (w 0x1ecc43587eb00c5 0x4ec09b81bf19a2 0x7400f802900ee 0x101c0288b588053) (w 0x133c0428491144a 0x157469187650e7a 0x4044fe882c80c7 0x74441b85630ea6))) (q (q (w 0x6d40eb81d900c6 0x129c00f8003003a 0x129c0318cd10052 0x75c0da8003003e) (w 0x18e00e802903b2 0x1a3c1de8c9112ed 0x13c44c182630b56 0x32f43a688410ef6)) (q (w 0x7c41a85ef0b12 0x7442df80030aba 0x18c00e8029104a 0x18c668824680c7) (w 0x7400f802903a2 0x7c0238d288053 0x18e01480478006 0x2b343b281cb048d)))) (q (q (w 0x1de031801d0226 0x1fec3a282910f75 0x1cd414887aa810f 0x73c04385650fb6) (w 0x15943ca40878376 0x4e412a41018f0a 0xb444e1814d0d12 0x18142c8809100fe)) (q (w 0x39419a8193031a 0x37401380870202 0x46c50b8acd0e9a 0x7c253806300ee) (w 0x740da80030aba 0x278052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139527810693210199),(2,1491011),(3,2435096330065307287556),(5,348491185451032967698879480624385304576126),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,9335011868079731433504),(15,1139527814988177495),(17,56831149707677812535844777337190285328),(18,2545947935142031040518),(19,9335011868079731433536),(20,9335137985917432373335),(23,792726454291046533),(25,549711269803552101045015560334),(26,7342691439533838475398),(27,109963243233383),(28,5111761501465224958596606862622853),(31,140204713058497),(35,9335133491665734213719),(41,557135889458790364289495687303),(43,42207857216469542926054811872546324615),(50,69218862422772157221511304),(61,7969898762884168753285),(62,8855342471824217809008),(64,8276094662233603991441753449431069),(71,13909308950172276285465),(75,8302007728900203405472),(77,76776124638478873618284631),(78,4422080338314117699579800034803847),(82,67103020661321796974485639),(83,1040433780048076967),(85,1013428127551529120),(86,1080973873946370102),(89,62870046294216368882516103),(93,76473450457213847668006999),(97,13577312602189103489072),(98,7822243731756700311687),(106,1031434277173231688),(110,70126220964851972092272793),(112,12618036865012607672345),(128,1080973872201539612),(135,2576145824943459102222158882086932),(141,626470203877147448846188355648),(154,4340871461158526861009240978546834),(155,9335092931777203462169),(160,76473450484245892672528553),(167,1657456611449176144),(172,27649703992),(173,633893310382786279245698236561),(177,1013428127148531847),(179,77380587521266241387331744),(181,1153060603633574043),(182,1080990364607520792),(183,1153047960591581212),(187,5132043910161112285602060373401624),(188,32040297616812779986280454),(189,12987016787980898795549),(190,837758051981418645),(193,1031423831812808851),(194,2854842515467903103902172376971099351297564824),(195,3837215535396253270048),(200,8228094621026117386380),(204,86441664369572614550757395),(207,42540427911506070350592978073182109865),(208,348491185451032967698879485134032245604439),(248,9445872482559699689625),(260,170982581846078),(261,1400689310483095607),(269,1139538264442970285),(270,5132046386646723875508227581321378),(271,810742502202318980),(272,1031441426146468004),(273,53198971783196262018416773),(277,1324087980348203014),(278,1324114368627269638),(283,792726454089752592),(286,9335137992516583030937),(287,67132504438017907927222610865932206109),(288,76473450290564168848580770),(289,1035927981531652230),(293,279808000370424893023302664236),(300,3910984495092619116572),(303,12101532538946816909380),(304,1080967276810018928),(306,108203546837467972772749385),(309,102266259734690),(315,815246651652620424),(317,6752283043033209102471),(319,3568500386566891169756032749393540665980428308),(325,633901772346920148354513182865),(332,4401810305995681375456423547379846),(335,8191178623676855869590),(337,32156604294336873187008631993215293213108999553053),(343,277332120402588641210264829996),(351,139104396026049),(355,837766848812695697),(356,1085469776657326242),(358,1085473625552068770),(364,99143871166977702927867974),(365,23690281016),(370,6678505071188846551193),(376,160950945523586523114898718742),(379,42041724001881004813789571555527958664),(380,1860034479021023257),(382,572004985794191385),(389,11437256077716543168550),(398,12987079838376621506589),(399,1031430430090764457),(400,869298643609600157),(401,1080989815992950896),(404,1139514621251829917),(411,851279847053607069),(414,5152281742740121736583994464714894),(415,631425892895655804092420554905),(419,14905541226988472623148),(425,1720444884026351671),(426,1720444882952609823),(431,869299742987010207),(432,1148524020670759074),(439,860288145685758111),(444,5192928284428276713678398740242519),(448,76472859994753809337565343),(464,887298196832829572),(468,123709353992393),(469,9335083938325132976273),(475,972894629581193349),(476,954875284611965060),(477,1026932878649892996),(482,15503179830),(484,262474421489161483201370275844),(487,12027736550504854511622),(493,1035945575865450695),(494,127004063023132),(495,1035941177416278150),(496,1139516821281865902),(504,7969898751338826875015),(511,1148557008301367453),(512,1139542657053098012),(517,9445881522747592007873),(518,15053020595190753755202),(520,923326993851793540),(522,767556375848779145243385061398),(523,932334193106534532),(525,111225344855152482161532945),(526,986377388634980484),(528,119860593524899),(530,1139540463197888669),(531,99139776187964916949893128),(535,118761551700173),(538,1153060606586691772),(541,108313439338637),(545,1612345848116158543),(548,12080627766),(552,4503148070054836992469201363058833),(553,1031444175932530894),(555,9445746397715736682697),(556,684616419035545624),(569,76473081517811180925821073),(570,8412674674839614136353),(572,42540427911496700068717849870412882082),(589,1823994134176776196),(592,1031448024021803156),(622,9335065933273479258265),(626,109959619084342),(637,1540281106178498585),(638,9335137994716411928752),(641,846776246755074181),(648,5192928275964799771119674895728793),(655,139100368904345),(656,9372085527155850346583),(669,77379554490087314904653984),(671,1153060608466002117),(672,77380587377129060528570528),(676,1139536614101983396),(682,70126147101307336494710916),(701,5192923324203904674261184871137439),(704,17114497078),(705,1013398437112299536),(707,200118431744044),(709,1085495068914524333),(711,84627500849876327553220625),(715,7084410011350776119444),(716,633901471333153050184327233708),(719,123709488275589),(726,140204712665256),(728,9445746394416597704857),(731,1144046262788341934),(734,1144045712428351662),(740,1139543212245655740),(742,418470887030793752442518601744),(745,500925056522607404827262099564469836152936),(751,3568273057008844520987282489614879135558271005),(753,131956832010345),(756,9335065917328211706009),(771,1540278906014343187),(783,77380661434355421560455327),(794,21763099804354644795244548),(796,1769950938648330244),(797,1787965337157812228),(798,84627205701971148200394772),(799,1751958533056086060),(800,1769972931565568044),(801,1842008532686258180),(802,3514711),(804,7859159740101816459411),(805,3547447),(813,3252501),(816,160950341060645181805954252820),(817,3514649),(818,3547417),(821,3547423),(826,3350823),(827,14352044320389790793794),(830,1819512527466643500),(831,1842030525603495980),(835,8302016734450324963473),(837,33249297426071185527193622),(839,71939646596761015184359593),(847,3547457),(849,213310356627460),(850,9445746397715199418525),(851,3318085),(852,8302034751047723122833),(853,14942340130748496445506),(856,3449161),(857,139103321989301),(858,3514697),(860,92368775725188),(861,14610298737421724516418),(862,125354124558468),(863,900800198816596040),(864,116558031536260),(870,15503884414),(871,67103352950438944727810182),(872,262471399174585426130516852764),(873,12950091770787864870978),(874,864771401797632064),(878,3514721),(879,138548264091780),(880,3383655),(881,3449191),(882,3481959),(889,1143994578694602878),(893,3481969),(895,13613989894462047125536),(896,1080944183911415920),(898,3449209),(899,8855337958878606925848),(903,963850593599782998),(904,819735405523927094),(905,4685968444013859799072),(914,9408924951217087725728),(920,9445881522747859664950),(921,77380587593325485431103688),(929,1157564200911634496),(934,1139538264442904745),(941,684627416702812184),(949,1157565308946088000),(954,819741999438700567),(960,140204713058533),(961,1035908187637710950),(973,77380661380308926490812592),(980,711649014467035166),(998,8301940149613870915732),(1001,1008886589873487968),(1003,98965845491844),(1008,1139536612759609513),(1010,4685909891719199383577),(1016,1153045214162182304),(1017,96718751334932021088878623),(1019,77078356084364336608592032),(1022,9445818456958840676512),(1038,1139533862033686592),(1045,11437373174605389684767),(1053,123156308951104),(1072,1724912745901907990),(1080,1144053403506163776),(1084,140204713017569),(1085,125906229469332),(1087,17181941933),(1089,1153060608935755980),(1090,117110136406169),(1091,1044961021121699973),(1095,100067638255673),(1096,9445602257235269116061),(1099,1080990366486749295),(1101,99517144924293),(1102,99516071190662),(1103,125357748265065),(1110,105015844151461),(1119,76472859994746112286384281),(1127,1139516821281816738),(1134,1139514621721690274),(1140,633894217187840459663155495071),(1145,959365686945284168),(1150,959366238110498973),(1152,9408979020801700700329),(1158,96716463916146683877253149),(1159,1376313),(1162,65894390187793823386845316),(1163,846776247090651269),(1164,1720444882952577055),(1165,12618009843414641926169),(1166,3383639),(1167,3383607),(1168,1265545583910117398),(1169,693275741660924309344107044884),(1170,1720444884228038718),(1171,9445818456959444779215),(1172,1157564203730337856),(1174,8449622213886123122823),(1175,3383679),(1178,69824827285535),(1179,1013428127551529110),(1180,968391031363379333),(1181,15906275440),(1182,15906537584),(1183,1134995623226376222),(1184,8302007698110253547656),(1186,119860996194508),(1187,7969754636150751002757),(1189,3137913),(1192,140754468872421),(1195,53199193175658590463164552),(1196,119308287156320),(1197,140204712665269),(1199,38387564200849228897583136),(1200,119307280056392),(1201,14429880446),(1203,1616848896913907734),(1207,34155733486834876093497369),(1209,8191327264457543114887),(1212,1396151622773956646),(1213,140204712927420),(1215,10268876828),(1216,869296994543542434),(1223,1153060609002873020),(1224,139648245604478),(1225,125906699329705),(1227,262470492037476332793191841836),(1228,117110606307475),(1231,140754468479157),(1232,67102504287595721726804110),(1234,17181941821),(1237,59848580340445931772117127),(1238,140754468380829),(1239,10537345173),(1240,1013429776952729733),(1241,1153060609002676412),(1243,139100368904340),(1244,139102516584605),(1245,855784546259771542),(1248,77075699505508196780597405),(1250,3837215534296473141280),(1251,15237582615368918556697),(1253,8302007728899599098006),(1254,1040442026653720711),(1258,125908377215129),(1259,8892235973167320187016),(1261,6235715653377287422097),(1262,572014333589438520),(1264,1044961021927170212),(1265,711652310518341665),(1267,1085478022457639057),(1269,119860593524916),(1271,122060488827037),(1272,1139538264443166884),(1273,103366241001619),(1275,855784545857036423),(1279,123709353959572),(1280,140202430685341),(1281,42041338537054265271732960408642986048),(1282,12148121748),(1283,76470978287233507569860753),(1284,8302003224201131188381),(1285,756683907134595081),(1287,864776896871931929),(1288,3210048751589394792470),(1289,84627500849877976820645893),(1290,14497259541),(1291,1044961021926908037),(1292,62870636653085369849487502),(1293,1144031964371361887),(1294,716158662482231443),(1297,62870046285209169761992837),(1299,8191075032088595030158),(1300,1396151622303997977),(1301,1139510222534189209),(1302,11806208974138932191257),(1303,65803925514002631188525785215066701853),(1305,9445818464106941358256),(1308,77078356133923176916386005),(1309,1720444884228038750),(1310,3137895),(1311,869298644079460514),(1312,85770363125788),(1314,13208945174268497936422),(1315,9445746394416463552672),(1316,9445602264932722991264),(1318,3837314618985833488409),(1321,572004985794387999),(1322,626450254497965287935378170004),(1323,1080990368634232943),(1326,99136086640974748669124625),(1328,77380144857962415681773744),(1329,8302021240249378193558),(1330,9445746397715132317841),(1332,125906229338245),(1333,633901773564405263816883191967),(1334,13577375657532561612848),(1335,14942159953224739758086),(1337,1085493417432490153),(1338,58337644489923968843964578),(1339,810734802868887639),(1341,12618036865012607426579),(1342,123709353795737),(1344,13208364209916567281737),(1346,968391031027835033),(1350,14295400517),(1351,1031442526463664276),(1352,7047444454062500708488),(1353,99136086640987943144554504),(1354,14647012062339038109700),(1355,1720444883154198590),(1357,7822234725107067043972),(1359,1657386792460812336),(1360,120410952949917),(1361,968373436358566035),(1362,11437260579666835742739),(1363,10330568524683177787400),(1365,118761551470749),(1366,125358956986572),(1367,981897982156210240),(1369,6383334645262242160775),(1372,12986944719391476154397),(1373,68916630931832554942365853),(1374,118211795820692),(1375,210015244132399),(1376,1720444882952527919),(1379,9445818456959444754633),(1380,106115557138460),(1381,13909097250749998612500),(1382,1139537711398584407),(1383,139101174407332),(1385,17614157431096058850378155918396276740),(1386,1144046262788145329),(1391,3837174986504583413768),(1393,8302003224201131196575),(1394,108312969494662),(1395,99135754568056224505602065),(1396,8412674663847988084868),(1397,1540282755445891091),(1398,9298118379386046660742),(1399,3088713),(1400,106115557138606),(1401,117111143178397),(1402,1720444883154100286),(1404,1153060609002479789),(1405,72845418376549429549342860),(1409,981902380337037398),(1410,586851588115106511314404843673),(1411,15237582597774652137494),(1413,999917878961037335),(1414,118761551470739),(1417,122408425186410819356295234),(1418,119688342092277903713206338),(1419,12617949347),(1420,954862087519248519),(1421,871608923411475773052359835680),(1422,64079746899606140114583684),(1423,959366236432547868),(1424,1080983771162443888),(1425,72846340893919642727358599),(1428,72845455265533977341075596),(1429,119860593524904),(1430,720662261975318589),(1431,84627500849877976820662279),(1432,959370086870974621),(1434,11437373169657520111635),(1435,1067478469435760772),(1436,8194885799887981708993058270806048),(1437,7969961813278951940243),(1439,12101960385859286540356),(1440,123709756727450),(1441,1540259),(1442,14429782142),(1445,117111478493317),(1448,69218419633349396719222920),(1449,12986944728737324933137),(1450,515044718053547161499015979150),(1451,1860043276791914518),(1453,1860056472676524094),(1454,139104396083425),(1455,1540300897387995167),(1458,17114136630),(1460,31435871731111196889497625),(1461,4169401061504159514656),(1462,855784546259615879),(1463,1860043277261791305),(1465,7969714103204348756103),(1467,9445881516150320652447),(1468,959372835650085017),(1469,126457260343401),(1470,972865490711117959),(1473,33551454927356013437829124),(1477,131954818482281),(1481,15503523894),(1484,1540278906014588953),(1485,125908578640073),(1486,125909182619849),(1487,123709488275604),(1488,227054990180374),(1489,1540287703248609302),(1490,7464483874264845839826124970721328),(1491,141302345244840),(1494,14497259653),(1496,84628386334138555909193748),(1497,111225344864159680946511889),(1498,1720444884026400823),(1499,96716463925153332906426393),(1501,38387195238940657437827097),(1502,38387453493361538668937248),(1503,9445881516150320775343),(1504,5192928280498603478425379494158486),(1505,14093884491596093202487),(1506,131956697792617),(1509,13577312605488242360365),(1510,9335137992517187002513),(1511,1080994217999245484),(1513,1153045214161264721),(1515,15503523966),(1516,711647912471830561),(1517,9445881514501254660255),(1519,1697904892972556313),(1521,8412539543764673282180),(1522,1139543212447015076),(1523,981897982155882520),(1524,67102393472023290648313991),(1525,84627500849877976820662289),(1527,1062977070777934025),(1528,131956831232073),(1530,103372012833948177145921623),(1531,9335137994714465509540),(1533,125908511531209),(1535,118211795853513),(1536,12986944728737324982289),(1537,118211795460249),(1538,118211795656857),(1539,123709488275652),(1540,596741507091464576815783280772),(1541,999917878961578119),(1544,117110136447109),(1546,68010268423848631332905102),(1547,99517144965253),(1549,100065759207481),(1550,1153060608935559341),(1551,206715769921592),(1552,1585320401457225760),(1554,111225344864159682557190192),(1556,9445746393866908999833),(1557,119687567288493311217205314),(1558,13503521126143398363185),(1559,6973337669961746153504),(1560,1031444175731146949),(1561,15237506058024617959497),(1562,9335137992516180377759),(1564,1040457421158785193),(1565,8301940149613401129108),(1568,99135754595085519656919108),(1569,15237402448841687744537),(1570,100616454529047),(1575,6420241645857945133211),(1576,4685981958111276752969),(1578,38386863053418398090657824),(1579,1035941177416278159),(1582,119988581118654520838250505),(1583,96718234970215894479208465),(1588,959367336615452819),(1590,1540287703248461831),(1592,871608923411475771952847912968),(1593,59848285192545700758487175),(1596,1720444884026400827),(1597,123156644921440),(1599,12102005421855090442248),(1600,815244451555385360),(1603,77078356133923176915927199),(1604,1860056472676524126),(1605,1697926886091186270),(1609,13577744987886713684072),(1610,12148039744),(1613,5152358504997449748517294527144000),(1614,8301940157310452310151),(1615,8264965591174996852832),(1617,1720444884227702831),(1618,626455392838612595821153370271),(1619,824254950418931862),(1620,626455090828527632095919751318),(1622,31435650271098722861907993),(1623,76472859945201018222411830),(1627,3894675781945545143175014274596928),(1628,8302007711304795758740),(1629,139104396026081),(1630,1139536611148849264),(1631,9335097462316812542088),(1633,626470506403660189539518193826),(1636,9335137992516583301273),(1640,1139543212245295273),(1643,84627500849874128328622087),(1644,140754468774093),(1645,1035927981732978822),(1646,1135007722082852996),(1648,84628017399257631876653076),(1651,76473081517817778801025186),(1652,8560194570494699405457),(1656,84627500890423567606513681),(1662,131956832239721),(1665,1085497268072390820),(1666,9445746394416597770399),(1667,7859123709654858776708),(1668,1153060608935755985),(1671,911162256478245234053829091376),(1672,6288240249850220504047604797194247),(1674,15089945617330784911409),(1675,1139510223205318804),(1680,1153060604975890594),(1681,126459139653737),(1682,15503483006),(1683,4888635188481643205678709427503273),(1685,8855198339041673674776),(1687,77380144830941916288123055),(1689,633901773564405268764215738525),(1690,7859159740101682143365),(1691,68009715161141307633746065),(1692,1040457422299799716),(1693,139101174407331),(1694,1153060605781196962),(1695,14905446628856040898589),(1702,524943402074197386377844367494),(1703,12618144956902162227225),(1704,105565196328985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2717823 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33f42f189d502d9 0x1de23a8bc480c7 0x394200856511e5 0x285c06e81770202) (w 0x18c0e8855d00ee 0xa400e802703ae 0x5da03bc01f0006 0x1d9410b8a171a72)) (q (w 0x75c0318077159a 0x7c00e8029004e 0x179200ec0030aba 0x233c66184790b7a) (w 0xb4c313803f045e 0x1fac435808513ae 0x7c001855d1a46 0x158c4314027803a))) (q (q (w 0x275415f802990da 0x20d2013c003004e 0x7c3f5886b0482 0x30c42a1403f803a) (w 0x1794399844f00ef 0x162416986270282 0x157426b8029010f 0x9c01f858917de)) (q (w 0x157400f8523094e 0xaf469740278006 0x17dc01340299a42 0xbdc41a4027803a) (w 0x742ae801f010a 0xfe00187eb1a46 0x26ec048c9f717c5 0x39657c8d2106de)))) (q (q (q (w 0x345c4dd81a9053d 0x32e06f81250196 0x27dc038827706dd 0x279c10380cb0d7a) (w 0x345a065c9b91822 0x3044117823515d2 0xbf43d980cb0227 0x1d9441a85f311de)) (q (w 0x148c69187eb007e 0xdf400e8003003e 0xdc41b4027804e 0xb24117824e806f) (w 0x85c4c9832711ba 0x7c0138cbd0176 0x16fc00e80030aba 0xe023801d0bee))) (q (q (w 0xe00185f70039 0x34e406e82171599 0x7e0018814803b 0x7a013c34d030d) (w 0xfe40b858916ba 0x2aba023c2651045 0x21fc2c88511067e 0x14e205dc87912f6)) (q (w 0x2f7c5b240cb83d6 0x1c0c370881f008e 0x29f43a840478786 0x203c48785fb008e) (w 0x7c01f8b8b100a 0x2e7440b403f9032 0xfe01f8003102a 0x1bec6458bd30ba1))))) (q (q (q (q (w 0x1d5a023c59d0e12 0x3762d680bb8176 0x235a09cc9910ee1 0x29f441a41418006) (w 0x1f1a0a9c1410eca 0x2e840ac416d9a76 0x50a0acc10d060a 0x20d20b8c10d060a)) (q (w 0x5d643581410d66 0x2e31281a10015 0x444583419b906a 0x2f7c20a860e834b) (w 0x192c183810d069a 0x6a6381892f0e1a 0x1f4c4dd80df1a2d 0x1f9c60889f7193e))) (q (q (w 0x7961b98ca483b7 0x200a0edc7e703b6 0x66a0fcc7cb0be6 0x5d40a0837d0fd6) (w 0x49435f419b807e 0x304469089f71376 0xdbc42487db0f56 0x49642487db0f56)) (q (w 0xea42468d0511d1 0x392102c6250996 0x214441a87eb1822 0x66c17e81a90f66) (w 0xfc2fd81410c4a 0x3960ba8153060e 0x23bc0d0800b0309 0x1ff410287b305fa)))) (q (q (q (w 0x1fac31284cb158e 0xc07288d71a46 0x4ec0ba837d007e 0x29bc11f40e582a6) (w 0x31b40c2c1c90c7a 0xa1c428819b821a 0x26b469085f30f1a 0x23ac477861b106a)) (q (w 0x235c44487eb11ce 0x1c34332869f0006 0x33f42fd8703123a 0x5d40a9830701ca) (w 0x84413d87008343 0xc5c16f82dd01be 0x26e43ca81c9030e 0x216441e87bb1822))) (q (q (w 0xbfa102c3070ff6 0x304408981e50122 0x1fac3d98851106a 0x17ec0d082fd0352) (w 0x54c18380e519fa 0xde2048c03f02ea 0x2ee05d80e58816 0x1334288833f08a5)) (q (w 0x21e42c9897b0c36 0x2e8417785588227 0x21cc45f8bf48343 0x1b840d041e58ff6) (w 0x1f6c45f87aa8343 0x16740d0420790c6 0x275410383c303ca 0xb9c01f80911976)))))) (q (q (q (q (q (w 0x1d8a0f2c91d06b2 0x158c65d88a513aa 0x3ac63d406380c6 0xc01f87631066) (w 0x2ec09c8870840f 0x2ee65d80030e86 0xba417589670aad 0x2ec0f287030bf6)) (q (w 0x2440018063040e 0x1acc43941e58786 0x28f45404213907a 0x16740f2860f0477) (w 0x81c05d8cbb0426 0x796048800300c6 0x90641686b310c5 0x79c6578a03104d))) (q (q (w 0x7942748c9b09ba 0x1824109824118a2 0x81c2668cbb0176 0x2ee01f809113aa) (w 0x4e62668139093d 0x30ca0f2ca7d1059 0xdfc5d242138b3a 0x1c0c5d985fb0b06)) (q (w 0x13a42ce82130df2 0x2492120cc5109fe 0xc8c2ce82410476 0xdf4089813903ca) (w 0x18c26689d50176 0x2441038cbb0006 0x32c38340bb807e 0x185c2cd85cb08ba)))) (q (q (q (w 0x24343a583770a2a 0x1c34384869f0df6 0xc5c3b683e5183e 0x186c4bd85851a42) (w 0xc3b8845910f2 0x84c18187530e9e 0x1db418185fb0e06 0x13fc13d874a8197)) (q (w 0x17cc3ad877118a2 0x30444c980df0672 0x1d74065875510f6 0x1d4c3598757173a) (w 0x32ec05d874f0eda 0xfc0018063040e 0x85c41d40638122 0x293205dc0031066))) (q (q (w 0x2292065c3c3060e 0x17cc42780cb0442 0xc41982170176 0x1ec40ed884e8197) (w 0x238c17e81a90273 0xc1c2fd88330196 0x20ca05dc0030176 0x22941d68bf7042e)) (q (w 0x2ec2af856311be 0xf0c0ac40bb8006 0x39435988408197 0x32c43141db9976) (w 0x21dc2f98b9d1086 0x2ec001874303b6 0x76e01f809100c6 0x2094628838114ed))))) (q (q (q (q (w 0x7960b686b3107a 0x37c19c8cb70f49 0x21ec608899309fe 0x21cc413884318a2) (w 0xf0c0ac81e50f9e 0x218a0f2c0bb1976 0x2e744164207973a 0x76c0f282070d66)) (q (w 0xfc04880630176 0x7965ce85e283b7 0x18c05d8cbb03b6 0x1cc20edc03f0122) (w 0x382110c9090c36 0x29bc50940e1923a 0x8ee33786730c72 0x8ac156828f070d))) (q (q (w 0x199434f81c90476 0x8ee4dc8a408457 0xe141a181f91951 0x187a0fcc993062e) (w 0x8ac30d8515148a 0x143e5885d0eea 0x42c11d81c903f2 0x8842248b5701f6)) (q (w 0x32ec1e18a7b01c2 0x2474386869f0176 0xc1c2fd87030dc2 0x8865ce88ae83f3) (w 0x2a7c06782b30c69 0x66c31e80d1028e 0x14636810d0392 0xffc3c2422b85ce)))) (q (q (q (w 0x8ee5ce882d1166 0x1a7c34582270456 0x1bec381891d0cca 0x43465d82210e12) (w 0xc1c2fd870d03f2 0x66c11d42278176 0x14113857f0b42 0x1c34332869f05ce)) (q (w 0xc1c2fd8703123a 0x2ec65d81f90442 0x35625080d48337 0x7e40cd8b9d09c9) (w 0x27dc380419b8176 0xd0c608887b01be 0x81442c87bb107a 0x1cac247806483f3))) (q (q (w 0x2e743c24065905a 0x1640e9806501e2 0x18f40a28143077a 0x3222032c0cd1742) (w 0x35403285530952 0x6a40fc859d0426 0x1994370819b05fa 0x32ec2fd870d0e06)) (q (w 0xc1c01f80910176 0x32ec0f2806303b6 0xfc04880630176 0x20da032c8e500c7) (w 0x18c46c876714fa 0x9ec3c140918006 0x345c16e80df0422 0x214c6088ca711ba))))))) (q (q (q (q (q (q (w 0x2ee3f780fb021a 0x35631e80cd13fd 0x18c46c86b3106d 0x34440c2419b8006) (w 0x214c143810d0353 0x5bc2f988dd0392 0x23e430d897b106e 0x23d43f788f1111a)) (q (w 0xc46c80651976 0x1c34332864b0d3e 0x66c43683070bf6 0x21ea0b7c09100c6) (w 0x76e183863d019a 0x2ec0ed89b90f1d 0x5bc17e87b5106e 0xc1c2fd870d0cca))) (q (q (w 0x244032819b10da 0x79201fc063007e 0x236401f80651976 0xbe201fc00300c6) (w 0x17bc01f4063869a 0x284c24d40658a42 0x5c45c9409194de 0x33433287790392)) (q (w 0xf7205dc75101e2 0x5be086863d160e 0x205c692899f0015 0x5043128835007e) (w 0x66e69d87ce8017 0x15bc312848d0051 0xa423e8d2683b7 0x29f43a780299a42)))) (q (q (q (w 0x7963128af90ada 0x189457c856d0051 0x7e62fb87ca8053 0x17ec38180630052) (w 0x129c00581e5060e 0x205c41a8141007e 0x816475800b82ea 0x6a2110c5ef0f7d)) (q (w 0x43448187990392 0x17bc0d4c2e7000a 0x321c3cc42278692 0x89c0c381b50392) (w 0xc5c19d8a2d0442 0x1c34332864b0d3e 0x23ba110c3070bf6 0xfc102822112f6))) (q (q (w 0x5d400588350282 0x17ec381806302a6 0x2e0a98175060e 0x2c0a9c5f710a1) (w 0x2b544e6400b807e 0x101c2ad84771472 0x76c1eb823900e2 0x37c079874f0eb6)) (q (w 0x132c2b789ff01d6 0x8860fc81da840b 0x35403880fb00ad 0x132c3d187110efa) (w 0xfc4ff80cd19c2 0x8842fb8609060e 0x3cc078816f078a 0x19944ff80cd01be))))) (q (q (q (q (w 0xc1c2fd870d0e06 0x205c0ba800b040a 0x2e0a0803f106a 0x79401f800300c9) (w 0x2f140a0803f094e 0xa202bc00b102e 0x15c09d81370fd6 0xfc2538bc5102e)) (q (w 0x76a005c00b0282 0x2c41a88170fd6 0x23ba014c03f0282 0x5c432f80631472) (w 0x21ac0e480cd0996 0x3c4014878d0d66 0x2c40b820513fe 0x54c01f8141106a))) (q (q (w 0x339c419400b807e 0x1f9c005803f10d2 0xc41940298006 0x32fc03687d280af) (w 0x18c09c40658306 0x1c0c2f788e305fa 0x1943b183070bf6 0x15c66888df0aca)) (q (w 0x7c2b58a170052 0xfc0058003114a 0x4ec3b580dc8053 0xfc0018acd0136) (w 0x1acc40440578016 0x26a02bc02900ae 0xfc0018acd0226 0x9c5eb40658016)))) (q (q (q (w 0x1de40e4890f1716 0xfc53e89b90ea2 0xa402b837d00ca 0xa400583171976) (w 0xdf403282df004f 0xfa06ac02900ae 0x35606a80dd9726 0x2e2c2fd80bb0e19)) (q (w 0x29f448780270b92 0x19406a803f0016 0x374014805706fa 0x19430e80e4804f) (w 0x32ec01f80030136 0x31fa001c0290016 0x174c128405780b2 0x5c43978059036a))) (q (q (w 0x199437d858f154e 0xd6438687090f4a 0xc14086810f183e 0x10ec11c85f71086) (w 0x37c07886d50efe 0x17bc43b887b019a 0x1534439811b0eae 0x30e43a68a171976)) (q (w 0x85c2a285850d66 0x9c0018a7d0ad6 0x19601f800b0052 0x27c12a805716a9) (w 0x7341c1871f0556 0x1d2c34f86b5036a 0x294c386870b030e 0x1dc43a485fb069a)))))) (q (q (q (q (q (w 0x15e19d831702ee 0x1a7c32586650351 0x26e4848c1f0e1a 0xe142fd81c90201) (w 0xd3403186970e06 0x30e41d280570136 0xc9c053833b062e 0x15e143856b0e9a)) (q (w 0x2ce4537810b165d 0x1c3434f866504fe 0x216442e81c9183e 0x15c3aa877d10aa) (w 0xc9c19d88dd014e 0x85c2b5874d062e 0xa02bcc1b000a 0x26e005802710f6))) (q (q (w 0x17bc4c985f700ad 0x85c2a48a171976 0x9c0018a7d0ad6 0x19401f800b0052) (w 0x1c0c0318d2480af 0x7e42b283070bf6 0x19402b8cbd0e9e 0xa4013800314fa)) (q (w 0x198202bc03f0016 0x494127810d0556 0x72406683170bfa 0x8e44c980f10f0a) (w 0xbf404d80df0d7e 0x81c2f783071166 0x151453e80570eba 0x1d3400182170d66)))) (q (q (q (w 0xa4013856b142e 0x7a001c03f0016 0xfc0018569003a 0x2c0018b9d0016) (w 0xaec4ab824c8007 0x34044821505ca 0x53a005c07f03de 0x215200ec8fb08d6)) (q (w 0x1aa200fc8cd0bf2 0xb3c13540278a26 0xfe0ec852a8053 0x5a202bc29d1491) (w 0x674064831102fe 0x1064399849680cb 0x2e74684409b8826 0x30e2053c09b091a))) (q (q (w 0x22ec408868f07f2 0x173c2ae855f0b36 0x1c1437d83270bf6 0xe2434c869b105e) (w 0x180c6848c1d062e 0x17fc2c288c108ba 0x2ee24688c10566 0x125c064ccbb1171)) (q (w 0x219439b83070176 0x104c20c80030ebe 0x125c04d80c88177 0x35620984190137) (w 0x376299853703d6 0xfec6848887105d 0x5940ce841d097a 0x1f7c45a8b4102c6))))) (q (q (q (q (w 0x7b40f381eb0176 0x3742468537036a 0x14cc0f580a70a66 0x99c0b440dd8a6e) (w 0x12f400883de81cb 0x180c188806502d2 0x14dc0b58b408203 0x10642fa81008217)) (q (w 0x42c5a080dd0a6e 0x10640fd809a8203 0x26e29985370826 0x42e432800310cd) (w 0x20c426f832702f9 0x1602087c003093e 0x61c46281138696 0x230418382fd0aca))) (q (q (w 0x1eb43af88b51142 0x124c3018317021e 0x26c06a81ff0216 0x14dc29981b501ba) (w 0xc440be409b8202 0x80461d881081ab 0x43e4cf882e8203 0x1940bf80d50202)) (q (w 0x29c06e853709be 0x180c299809b091e 0x26e4d6882e80cb 0x103407e81030c85) (w 0x35606488c0814f 0x254446040dd8abe 0x40645088b90aca 0x26c00184bf1061)))) (q (q (q (w 0x232204dc065135a 0x1594468811b9976 0x71c0ad8736824b 0x20ba09bc75f036a) (w 0x50641881398006 0xdbc4dd819d09bd 0x54e0318696829f 0x596183834d070a)) (q (w 0xa8414d857504a9 0x23145bb861f1106 0x20440a7884b02ca 0xce418b841300b2) (w 0xc30187df11ba 0x22ec06e85fa82d7 0x231433185ef0e16 0xc0868165028e))) (q (q (w 0x53c4084165860e 0xc5c0b581651096 0xc3ef88dd0672 0x44c0c341658c06) (w 0x23142f788bb01ba 0x376183800305fa 0x59429c815b0175 0x135409b80dd0f5a)) (q (w 0x194001875f0f0e 0xc5c359810b0136 0x125a05dc1410c06 0x132c20984190236) (w 0x61442640dd80ca 0x51c154805b045e 0x3ec155859b1026 0x1bec0d983890b96)))))))) (q (q (q (q (q (q (q (w 0x1c241a1869f0cca 0x234460f81870e1a 0x117406e8bcd013e 0x161430183170a72) (w 0x72446688810bfe 0x228c0928287060e 0x213206ec0650996 0x2ddc0a788d5069a)) (q (w 0xe2415988d11026 0x17ec0c3870d0d3e 0x3740f587390fc6 0x1f8c46e8339062e) (w 0x49418381c90c06 0x37603284cb1146 0xd4442685f311a9 0x3743d781870696))) (q (q (w 0x72418388a3024a 0x22d43c487610996 0x42c30183170176 0x26c03281410d66) (w 0xd342fc884a8177 0x4040c385f1118a 0x219206ec9a5060e 0x37606e810f821e)) (q (w 0x1e1c06e81c9021d 0x2ec26284bf0ebe 0x43a04dc0650136 0x2ee032809b099a) (w 0x8c06ec5ef1175 0x106406484970152 0x4ec29189610826 0x1c2c35a8703123a)))) (q (q (q (w 0x22d405d83030bf6 0x13442668101098e 0x79c29c845d00ca 0x11cc4ac40c98136) (w 0x125c45d85211a12 0x104c20c85bf0426 0x22d4291896109a2 0x13344628703098e)) (q (w 0x79c29c80c901aa 0x40405d83030bf6 0x19404d84d1099a 0x23145d180dc8193) (w 0x3243d68a530222 0xc0c2fd8703123a 0x1344080852312c2 0x26c26384cd116a))) (q (q (w 0x22ea064c0bb00ca 0x22e449e8c3918a2 0x61c4878c170772 0x20bc4d687870372) (w 0xd4430185ff062e 0x356462810109fe 0x474301829f11b9 0x3543d681e7105e)) (q (w 0x2ec064884b0be6 0x13444b087df116a 0x104c04d84cd098e 0xdea04dc0650a46) (w 0xc1442140bb854a 0x5c07240c9860e 0x376001881081ab 0x22e2072c0030d81))))) (q (q (q (q (w 0x1f8409c41018006 0x43e00188110202 0x44e08785f91025 0x20c208dc50b08ad) (w 0x44c08785f90fc2 0x44c08788c88227 0x282c407410f8bf2 0x1314285853a8227)) (q (w 0x4e65238b2b026f 0x301a0a7c49d1289 0x5400c84210742 0x56e24489b1128a) (w 0x204411e842f092d 0x14dc3f8850502b6 0x131c0fe86291852 0x1224017809282cb))) (q (q (w 0x233c14585411522 0x8dc0f881570666 0xb4403f8399072e 0x2a60fe86290152) (w 0x52c1ef8a630031 0x30240cf8b1901f2 0x96c35984c71992 0xa940f8805704c6)) (q (w 0x59431482b9072e 0x125c614414b83fa 0x59426380a90296 0x10c42ff40a98c52) (w 0x2a631480a91852 0x2df408cc1190fad 0x1acc26380a902a2 0xbc4a340a983fa)))) (q (q (q (w 0x18a415c80570152 0xbe0b284c703fa 0x59a054c50500c9 0x1acc31484c707c2) (w 0x2a401789eb03fa 0x16c426386b30c52 0x932017c629098e 0x15c59580850572)) (q (w 0x4dc26380a9148e 0x15e31481fd005e 0x131c0548139005d 0x109209cc1fd0c52) (w 0x1acc16280f9160a 0x233c1cc81390f9a 0x10841d0849d122a 0x291c00780150032))) (q (q (w 0xbc09b84c70152 0x3e209cc62903fa 0x1f3435982b903e2 0xe4a07cc1fd0c52) (w 0x87c2f4832f115a 0x96c131805701f2 0x10841d0849d0272 0x2a400780150032)) (q (w 0x18a40178a47026e 0x53a017c4c703fa 0x105c31484c50152 0x46c00a40578742) (w 0x18a426280a900ae 0x24dc0f6813280af 0x15c0098421026e 0x1314054802f021e)))))) (q (q (q (q (q (w 0x1acc417402f8c52 0xbe0178bff00af 0x3e627a85a30c25 0x50a09cc5611881) (w 0x2da20a5c1470042 0x2e7a0a7c2290796 0xa244bc416581e2 0xd342f886f282d7)) (q (w 0x26e284809a82df 0x5d633f86ed0b0d 0xb7a0bbc003116d 0x1624681417d947e) (w 0x3942fa870e82ff 0x67661883ba8307 0x67e3f180e50ffd 0x22120d4c6d30a01))) (q (q (w 0xf041f741db841a 0x76c3e341e58886 0x4c00680170d82 0xf1c2ac41db8e9e) (w 0xc1c65641ef8452 0x7e637f8c2483e3 0x18cc07285f10e1d 0x166c30588030c2e)) (q (w 0x13a40098017001a 0x17c440141fd8686 0x5c00680e50e1e 0x2c4c1a341ff8026) (w 0x1ffa102c7f50faa 0xac4216820503fe 0x16fc0fe8c250b96 0x75c5b5846b0a46)))) (q (q (q (w 0x17ec38486fb12de 0x15941be81db060e 0x61c18b8b4283fb 0x76c0eb8565060e) (w 0x4c58f82e083ff 0x7fa102c7c7041a 0x32543eb41fd83fa 0x3400b801303fa)) (q (w 0x7fe1968b3083fb 0x81e32086830569 0x7f43ed8bfb0d79 0x1c3c009800d002e) (w 0x4c00b800d01ca 0xc1c0b687ce83fb 0x7f60fe87de82db 0x1ffa10fcacb0bf5))) (q (q (w 0x5b44e241fd83fa 0x11c2fd422183b6 0x3dc25f85f11006 0x834110831705c6) (w 0x39438781fd0fce 0x76c0e4816d0276 0x5c006855f0036 0x14fc2bc40478026)) (q (w 0x301c126824f07fa 0x394387820f041a 0x2c740098017001a 0x153402382ab0f86) (w 0x7f43f3820d0b7e 0x3400b81db0276 0x3de0b78186808f 0x4c00b800d0305))))) (q (q (q (q (w 0x11c2fa87ee82df 0x5c00680e50e1e 0x1c42023c19b0026 0x39438785f901ee) (w 0x5b40098017001a 0x5bc3c1855f062e 0x1b540ed81c9162e 0x7f43f380470c52)) (q (w 0x3400b80130036 0x74c1c440478ffe 0x5943ef40f78566 0x67c02381fd0fce) (w 0x1f5c0098017001a 0x11e00b800d0026 0x272a097c12f08a1 0x1e0a0b6c4c7023e))) (q (q (w 0x1f5a0b7c9250bea 0x264c35c4183950a 0x1e0c2af85fa8337 0xbd20fec3070bea) (w 0x24bc0b7420f860e 0x1bcc1a681fd0e06 0x17e4388416f8be2 0x60c360416f82de)) (q (w 0x10440b78be70742 0x5be023841d082e 0x5bc557832f0dbd 0x11c208841d082e) (w 0x5bc0cd8aac82df 0x11c20e84170822 0x22c0c4416f8fae 0x2c0c07286de8307)))) (q (q (q (w 0x107420b841102de 0x79c05240e5808e 0x940a440a58a26 0xdac1a04025828e) (w 0x9320b7c30f04b6 0x186c0324189846a 0x3ac43d88c880cb 0xc1c3b08831116a)) (q (w 0x1ac059419b921e 0x49c09686f280d7 0x886265853483fb 0x137a113c27d0875) (w 0x8a624f8505018e 0x3d2115c50f0d9d 0x12fc24f8bad0452 0x8de22684988453))) (q (q (w 0x8ee48a83d1001d 0x8f6244847f13d5 0x3d208cc1230231 0x7dc29e40f58012) (w 0x91643086108483 0x20fa123c16113d5 0x17d401b42498282 0x98e41a8bfb006f)) (q (w 0x209a132cac1132d 0x1ccc31383170fe6 0x1c3434f883f0c0a 0x127c4bf81bb0bf6) (w 0x18140e88c2e84cf 0x300c65d877b1066 0x21041a6883f04c6 0x9a62fc88250be2))))))) (q (q (q (q (q (q (w 0x21e4138087107d 0xeb440284c304d2 0x9a4447808684d3 0x130c40283ad0bf2) (w 0x18ea043c5bf1276 0x14b2134c05f00b6 0x17e4412427585b6 0x145c28d89ea84ef)) (q (w 0x49e09387d684f3 0x5060a08bfb105d 0x9ee27b81bb0e25 0x9f627b81bf0a55) (w 0x20d213fc6271a79 0x19c05941418282 0xfdc02083ce8507 0x774097428587de))) (q (q (w 0x24e1408092825f 0xda140c3591049 0x18ec517403787ca 0xd5454b82648513) (w 0x7c4381826f125e 0xc1c1a88c550bf6 0x1b420f8c4f7037e 0x51c05f864301a2)) (q (w 0x3022132c40d0292 0x99402c8805046a 0xd644cb882504da 0x20e441489dd06b6) (w 0x199401d8009107a 0x1c0c49783550e1a 0x189c69940098bf6 0x1dec41f834303ea)))) (q (q (q (w 0x24bc00484e1152e 0x6fc3e385fb0e06 0x7c441382d709ee 0x20f4414883908be) (w 0xc1413b400988d6 0x14a401b80090077 0x300439581bf1842 0x20fa004c27d09ee)) (q (w 0x20fa01bc7c704fe 0xeda132c82d0282 0x3a608c80e90986 0x18443138351104d) (w 0x1b5c44b892f12a2 0x4660dd852904f6 0xd441ac86910611 0x1ac40f286110d56))) (q (q (w 0x1b5c36c86e1125e 0x21c2b9890e83cb 0x794295846b107a 0x20dc09d88391052) (w 0x50441684d9074a 0x1e8408c84e30376 0x17d427483b304f2 0x20cc13185f11082)) (q (w 0x130c24e8c310a0a 0x20fc601877b106a 0x20f449d82668233 0x20d424e8c3116d6) (w 0x46441f8141105a 0x9e441987a10376 0x210413184e90a0a 0xecc601877b0be2))))) (q (q (q (q (w 0x130c41a849d1862 0x20142b980868233 0x20dc1318553112e 0x17ea043c8350bea) (w 0x25443138827111e 0x1e820f2c83f106a 0x209c1a183591342 0x225c133cbc30c1e)) (q (w 0x1c0c38c81e5107a 0x14404386e10dca 0x17e425e8825077a 0x127406c87d70232) (w 0x3a42618bad093e 0x20dc2f8884104c6 0x6ec4af41198bea 0x146c41987a108d6))) (q (q (w 0x99a0ddc4e90a16 0x11542a986e50e32 0x225c0dd84bd077a 0x20120ddc837107a) (w 0x162404385430ae6 0x792043c835107e 0xef404386e10e06 0x17e441281bb097a)) (q (w 0x20b4601877b0232 0x21042fa883f0282 0x130c07482630be2 0x18444a581e4810f) (w 0x13a428d87a106b2 0x17e441281bb010e 0x300c416877b0232 0x130c41f85f50282)))) (q (q (q (w 0x17c4420826301d2 0x3a60778d06810f 0x17ea077c12d024d 0x46604387530076) (w 0x1274093c3b31069 0xee01d87528377 0x27bc4f541e5810e 0x4b425e83d904cf)) (q (w 0x99400487a104f2 0x1b740dd849f01d2 0x1d4c0f285fb0e16 0x3d2136c263010e) (w 0x2a5435d40118022 0x20b455c805f01eb 0x20a44f5823b087a 0x8ee0e587c71072))) (q (q (w 0x8ec24e803509bd 0x1f1c25e85f9104a 0x1c2c36e831d0376 0x17ec38686650292) (w 0x1dec0e5821f01f6 0x79406682630ea6 0x21c24f826d0022 0x20b402f82888023)) (q (w 0x1e8441f80fd0282 0xf400884e904f2 0x1dec0e5821f0292 0x1c2c33286dd04da) (w 0x20a40f285fb0e1a 0x98c04387531072 0x460dd849f019a 0xd6282850b13d5)))))) (q (q (q (q (q (w 0x1d4c01ec10504ed 0x43c41f40fd810e 0x87c6a88305104a 0x98c3a981b701fa) (w 0x2b8a0a0c087019a 0x6d40e3872b047a 0x3340438753043e 0x7ac04b41b784c6)) (q (w 0xca04bc0610e56 0x25c0a481b5144e 0x12f449b8455105a 0x1c3433281b701f6) (w 0x17e441283050bf6 0x21c3a981410f42 0x27ac0b980cd04c6 0x444198035093e))) (q (q (w 0x21c0b982290376 0x87a019c0111066 0x14d43d081b501fa 0x98c04387531412) (w 0x3f659f84bc812f 0x20f43d083591249 0x1cac25e8493025a 0xfdc1f78061077a)) (q (w 0x1c0c385892f0d6a 0xc1404b845d0bf6 0x127441b8825074a 0x3a413285f50bf2) (w 0x20cc01a80330ef6 0x127c06681bb0022 0x46043875304c6 0x2acc6398c4f0359)))) (q (q (q (w 0xce0ee812d0132 0x6ca01ac34d1959 0x209c190809f06d2 0x128c14c8317006a) (w 0x20cc04387530f8e 0x20940088263097e 0x25e07481dd0bf2 0x62c16881a30161)) (q (w 0x3bc5d88089104e 0x21c3a9809701f6 0x20cc2fd870d0cca 0x20940088263097e) (w 0xcc07481dd0bf2 0x9f43d080338f8e 0x164573872b0dba 0x20141f783bd07ee))) (q (q (w 0x20cc2fd870b0d6a 0x21c3a98263097e 0x3be00884c1105a 0x87c55c8b1b01e9) (w 0x3bc3bd81cb063a 0xfdc02f85f9104a 0x130441688391052 0x17ec38586dd0d6a)) (q (w 0x20cc043875304c6 0x9da077c011097e 0x50602f80f5952a 0x2ae40a4852b162a) (w 0x20e441481cb043e 0x1c3433284c1105a 0x98c2fd870b0dba 0x12fc41980870ea6))))) (q (q (q (q (w 0x2a34077418b8022 0xf6412381ac81df 0x3a4019812d0132 0x18439581dd01de) (w 0x1e84260882d00b2 0x17ec38586dd04fa 0x20cc043875304c6 0x62c3bd8011097e)) (q (w 0x22c11187d681df 0x6cc0ae835f1566 0x27bc4f580a1035a 0x3ec413872b05a2) (w 0x5140da81d703aa 0x19943e380ef0292 0x1b7413e87a10e1a 0x1d4c13185fb0e16))) (q (q (w 0x4425f8833010e 0x3be402818b0ef6 0xb341af808b15f5 0x6cc22d815f0176) (w 0x17e425c84b5035a 0xa205dc0a103ba 0x1f1c05d40299652 0x117413380110c12)) (q (w 0x11b4395846b107a 0x20b425f883301de 0x1aea0c5c0110982 0xc7410f81490282) (w 0x20a40c5877b0396 0x199404387531072 0x17ec38586dd0e1a 0x3bc22f846304c6)))) (q (q (q (w 0x130441684bf1066 0xf410f40ef8022 0x3bc3d0803d837e 0x20cc13180870ea6) (w 0x3be0f28011097e 0x83a0a0c4b90021 0x17ec386864b069a 0x68e0ea8bea8317)) (q (w 0x6cc0d780a1048d 0x22c1988192835f 0x1e843bd81af06be 0x75c0df81cb104e) (w 0x32b20dbc7c7036a 0x4bc413808b165a 0xd0c552882506ca 0x1dec32587c7035e))) (q (q (w 0x51c02d8829000e 0x68c39581b70296 0x3340a084c1105a 0x20cc2fd870d0cca) (w 0x1d4c0088263097e 0x4be07781e5010e 0x1f5c22e80951445 0x13dc004827d032e)) (q (w 0x1b74335812f0f42 0x2f43bd80590e16 0x16c41480070182 0x1cac0db814b028e) (w 0x504260882d0346 0x17ec3868665019a 0x4413184bf1066 0x3bc0f280870ea6))))))))) (q (q (q (q (q (q (q (q (w 0x13dc1a88198812b 0x7740fa87a1104e 0x20a43bd8007012a 0x51c02d814b0cd6) (w 0x5040d1872b036e 0x17ec3868665019a 0x12fc41980ef03ca 0x44260882d04c6)) (q (w 0x28ba04ac0870ea6 0x2ae431d80bd962a 0x51c02d8095019e 0x68c39581b70296) (w 0x21c3a988391052 0x199406684c1105a 0x17ec38586dd0e1a 0x12fc41980ef03ca))) (q (q (w 0x16e0a0801104c6 0x20e441480f51629 0x16c09e813f18e2 0x1ad436e80870ea6) (w 0x3bc0f285fb0e16 0x20b413184bf1066 0x109a04ac0110982 0x20a4517863b008a)) (q (w 0x98c260882d1072 0x25400884bf1066 0x4fc05f80cd01a2 0x21c3a9805b027a) (w 0x17ec38586b50dba 0x25613180ef03ca 0x2b9c1fa80450049 0x2a5c35d40c188da)))) (q (q (q (w 0x7740d7845f0686 0x34c3d083f50cb6 0x20a40008103008a 0x1dec05f813f1072) (w 0x1e8405d82668003 0x20f42fc8825020a 0x941fb8a9308ba 0x1dec060872b0002)) (q (w 0x4fc09e8c71012a 0x1ad436e814100b6 0x1c0c3858665125e 0x3bc0f285fb0e1a) (w 0x21c3a987c71052 0x98c260882d0c12 0x600884bf1066 0x406681270945))) (q (q (w 0x209c19a883e804b 0x51c0da81d70326 0x2342fd870d0cca 0x1d4c0f28ade808b) (w 0x9a402dc263010e 0x1d4c41c8829162a 0x20cc260882d010e 0x42118011097e)) (q (w 0x1b643828118812b 0x9a451780bb84c6 0x20b441c8829012a 0x20cc0e5805b0982) (w 0x21c3a98011097e 0x3fc13b4095804a 0x72c04a81e5043e 0x20cc13180870ea6))))) (q (q (q (q (w 0x2560128011097e 0x1e840f282db0011 0x130441680870ea6 0x4425f883304c6) (w 0x57c16388048013 0x240ee80b1035a 0x17d41ef8051009a 0x4426087c7096e)) (q (w 0x2543bd808d081e 0x249441e40098002 0xa405b4051906e 0x57c1a180510916) (w 0x4b404c81ad0366 0xa60ee808d0f8e 0x11402c80331009 0xa4074809701f6))) (q (q (w 0xc142fd8703125e 0x21c3a985f9104a 0x4425f883304c6 0x404a877b004a) (w 0x79401e40018012 0x98c04387530f42 0x9400884bf1066 0x242fa80008013)) (q (w 0x1ad45468ae68003 0x3340f285fb0e16 0x1cac0ea806100b6 0x20b404387530002) (w 0x12fc41982630982 0xd8c01b40018022 0x34f44dd88048013 0x209c00487c70c4e)))) (q (q (q (w 0x20f4414883903e2 0x6fc610845f16d6 0x2774140883f04fa 0x12cc05d803b0ea6) (w 0x20cc131800109d2 0x44260882d097e 0x2ca41904009810e 0x1f1c074808d0322)) (q (w 0x26405b402583d2 0x15cc03b4025804a 0x201441f858d106a 0x11ac41e851b0a2e) (w 0x20b400487a104f2 0x12fc41980010982 0xb5c01240298022 0x20da012c08d0916))) (q (q (w 0x9441e8a3b0bea 0x75c0e588270ef6 0x9e4014852b036a 0x1c0c49780090f42) (w 0x2d4c395803b0bf6 0x98c00084e90176 0x130425f882d1066 0x258c04387530022)) (q (w 0x261a68bb68003 0x4601884370771 0x9609081170d81 0x512014c48500d5) (w 0x5fc3fd40318226 0x1c02019c20d008e 0x11c3fd403781ca 0x5842848c148077)))))) (q (q (q (q (q (w 0x204c0018820807b 0x36c0768036808b 0x28423f80b4808f 0x1cec0e087b080a3) (w 0x22e427e821c80b7 0x1860e480090556 0x78461a89b31289 0x18404d87870676)) (q (w 0x1f7c17e81530f5a 0x4ec56686250006 0x4ec3598acc80c3 0x21e49a87ac80ef) (w 0x1dc43280610d99 0x18a42bd40618006 0x67a03bc1ed065e 0x4c00680170be2))) (q (q (w 0x141c032409586c2 0x25e1b189ba80cb 0x34da019c03319cd 0x131408d40b183d6) (w 0x2fe23f815a8177 0xaba060c57d02e9 0xec5e040d38afe 0x3be2b0821281d3)) (q (w 0x5aa07ac1dd1a99 0x744151410386ae 0x46618081848227 0x46e458856311ed) (w 0x49e483855f11ed 0x241a097c5090d49 0xda09ec8b10aca 0x85c2aa413f801e)))) (q (q (q (w 0xcec0c941419872 0xa60468028828b 0xd7c190808b031d 0x134115415386d2) (w 0x5b426381e702aa 0xc45d404d823e 0x56e2fc8852823f 0x16da060c0c10b95)) (q (w 0xf640d9845b054a 0x2240a2416b825a 0x7dc5518037008e 0x11fc28585348113) (w 0x37606e882082db 0x5d60e982b30011 0x85c18f8981049d 0x23b410b883e82ff))) (q (q (w 0x47c00186cc830b 0x242c2f788f68323 0x6460868ba30322 0x64e410887b11d9) (w 0x2020cbcaf105b9 0x1c31d86431856 0x64e07581928103 0x230a0ccc4f116dd)) (q (w 0x13241f841938326 0x1240c4419f8246 0x33a20c4c0970dbe 0x3fc10f41a3842e) (w 0x3e408941ad94de 0x1a0456f805d056e 0x34fc31f849b14de 0x1b740048a970206))))) (q (q (q (q (w 0x3fc34f864b125e 0x1c2c18c831b0212 0xd40c5870d0e06 0xd3418381d70bf6) (w 0x6144f088c280bb 0x234c2fa88f681f3 0x17ec381891d1a9e 0x1402e40ff860e)) (q (w 0x18c4301405d85ce 0x19d437b8c2d0b7e 0xc2c63c8af5045a 0xdf429180ff04b2) (w 0x1c0c49783170c12 0x40c0c5810904de 0xd34325869f0012 0xc1c01a85fb0e1a))) (q (q (w 0x129201ac05d03ae 0x124c29a40ff876a 0x62e22f852a8227 0x641780010491) (w 0x41c575814b0791 0x41e27981bf1236 0x8820d7c10919ad 0x81a0dbc51503c2)) (q (w 0x6ee2e585d104e2 0x315a0eacc430e05 0x1c9400041e588aa 0x7c651f800083d3) (w 0x101a0fac32f0001 0x37c09a41f79926 0x304466e82b9045e 0x216c0cb887b012e)))) (q (q (q (w 0x23b4183830510ea 0x25e0c9876f030a 0x30440cb80df0311 0x1ffc18f898110f6) (w 0x5f44cc8aec826b 0x5fa0c4c7ff147e 0xc3ff88ed0aea 0x4d4526885a832f)) (q (w 0x129c4768185012e 0xf0c08d81930ede 0xc47b81971162 0x25c2b5817e812f) (w 0x62209ac0030ffe 0x23dc0c2c2390466 0x4d41128a110786 0x64c3b78305021a))) (q (q (w 0xc47641978006 0x61409a88ec840f 0x15d407c41358006 0xc10381971162) (w 0x8bc11a818881f3 0x4d404b80f910b6 0x37c57640978006 0x4d62b3858a81f3)) (q (w 0x2e20c2c6250a65 0x307a029c47f00a6 0x1bc5b94189860e 0x1bc08a803680df) (w 0x2ffc05d8b2080df 0x27ba05dc6290152 0x59c59041158a12 0x4de26280a9026e))))))) (q (q (q (q (q (q (w 0xda0b3c0031181 0x65e03d8b3b033e 0x4da0cfc167120d 0x2344483832f0c52) (w 0x4de4578001033e 0x23b20cfc19f11a1 0x241a106cb9d12b6 0x242449a88d10176)) (q (w 0x40f687bb041a 0x2ee45781371182 0x22bc05d84cb1181 0x145c5ff8b208177) (w 0x24e401b89730a36 0x23040008b0d0002 0x230209bc8af033e 0x67c45781370982))) (q (q (w 0x65e2648196826f 0x8364608a8f11d5 0x23ac48387f71211 0x84e01d892106b2) (w 0x84c0a180cd0419 0x65c3b68105060a 0x9120e1c8df0386 0x414182835909ee)) (q (w 0xb442ba81a2841b 0x1eec0e18745103e 0x405d819f026e 0x23aa0cfc8eb115e) (w 0x22bc01d808316a2 0x3c446041a38002 0xdc12a823102fa 0xcb448b89f300fa)))) (q (q (q (w 0x1f601d813b0406 0x34ac5bc8b511171 0x22bc01d807d0eda 0x40cf81370176) (w 0x15d4475407d8346 0x98203ec8af00fa 0x67c000807d0716 0x29d40bf407d903e)) (q (w 0x207c4c985750177 0x216400088eb0076 0x116a03ec8af00fa 0xbfa09bc3d10a16) (w 0x267a0bec04b0092 0x22c4000817f8c4e 0x2ec4c9419f80fa 0x230c04b88208177))) (q (q (w 0x2ec476409791a6 0x1f441087ff0aee 0x1dba05dc001033e 0x5fc05d419f8326) (w 0x232a05dc07d0002 0x5dc463411f823e 0x5fe08088c882ef 0x39669a864901c9)) (q (w 0x3b63c380ed1535 0x20d1c1ff0001 0x78c14141c385be 0x27c1bb81b083c7) (w 0x270419b8182813f 0x27e06d815d013e 0x36e00c8015027d 0x24209fc5a31779))))) (q (q (q (q (w 0xe82084cd3f0212 0x12745d684df018e 0x57624180da818f 0x20220c1c6770d45) (w 0x20ffc79f037a 0x17c44094213865a 0x208c4108003043b 0x37440942219022)) (q (w 0x8a62fc88068447 0x3744098bfb102d 0x8b660280008457 0x3445698a95165d) (w 0x2b7c62e821e8477 0x9d458a82290476 0x206c40581cb02f6 0x199423585bf1716))) (q (q (w 0x307c38586dd0e1a 0x13d4487822b101e 0x8843048a1b09da 0x8ee2fa8b7a8443) (w 0x208411ec9b90001 0x1c0c4978bb4848b 0x5960b28000848f 0x612078c0f10001)) (q (w 0x17e41bd4185890e 0x1742124c4d50be2 0xe1a12ac5a5157e 0x1bec386869f1a1e) (w 0xc45e42598e12 0xcc06e426191fe 0x98e001882f1172 0x2d7c29080770f59)))) (q (q (q (w 0x5dc36687df0c12 0x231203bc003094e 0x44808a6b010e 0x562043c7df0c4e) (w 0x5da132c3c30ac6 0x17ec38189c700ae 0x75202bc4a7060a 0x15c4328bb50aa2)) (q (w 0x17ec0ac8703125e 0x202bc8bb060a 0x13f4164898f064e 0x129c5dd81770c4a) (w 0x564043886482b3 0x157c40888c102fe 0x1f7c25388bb00ae 0x24744e3807680af))) (q (q (w 0x22e4019881080ef 0xce09d8057159a 0x8cc3c3804714a9 0x3740da81c90472) (w 0x230411285c505e2 0xef42cd80610ab6 0x353c5cc8bb502ee 0x192c322871d0436)) (q (w 0xd3417a88b90d1a 0x129c2ae803310ca 0x24d43d6810d0fbe 0x4ec02b8acd060a) (w 0x17ec03187028067 0x1dc0854061860a 0xcc2fd870300c2 0xce253830500ae)))))) (q (q (q (q (q (w 0x26cc0468b290651 0x189461a812f128a 0x15e0f587df0926 0xb2c50c81a702a5) (w 0xcc425406186be 0x25fc1b7875f09aa 0xcec0c7818d0116 0x22d430d88c50002)) (q (w 0x5cc0b08aa1025e 0x92203bc7df03d6 0x57c03580b7052e 0x63c023897f034e) (w 0x184000833b028a 0x2343ef81eb02e6 0x22c035804680c3 0x212c1b9836f140e))) (q (q (w 0x13443af88b50066 0x21e0f587df098a 0x63407a806700a5 0x7ac3ef80e3140e) (w 0x5aa029c0a10676 0x14c26a80890bea 0x1844a280a1010e 0x14c429788c50002)) (q (w 0x6cc029c1eb0c36 0x22429c8099025a 0x7ac2878aa1017e 0x2fa426a406180ae) (w 0x122434340898a5e 0x2340f184d48143 0x2de050851301b6 0x2dc29c80530111)))) (q (q (q (w 0x18402b81eb0142 0x1da029c0990002 0x5844d681b10a62 0x7ac04c80530a12) (w 0x11c07a40538002 0x2c401e80da808f 0x21c019884b0256 0x123c26880290ebe)) (q (w 0x22d4023809900a6 0xcec4bd88c500c2 0xa602b81eb0002 0x22e201ec9ef0141) (w 0x7ac01380db0756 0x14e014850900ae 0x19942fb8aa71095 0x1d7c02c81890e1a))) (q (q (w 0x11c066897f0166 0x22ec290833b028a 0x219402988a118a2 0x22d4120808d0c52) (w 0x143c46280a101b6 0x148c27485150a12 0xa401380571182 0x14d2013c1eb02e6)) (q (w 0x9c0f58029007a 0xa61088000804f 0x201ec2dd0001 0xcac000404785c2) (w 0x15e075800080a7 0x2030c2e30001 0x37c000407781ae 0x2260738000810f))))) (q (q (q (q (w 0x2046c0f30001 0xc9400040b7842a 0x35e10b8000817f 0x206fc33b0001) (w 0x26b400040e3936e 0x3ae502800081cf 0x2079c8dd0001 0x226c00040f59556)) (q (w 0x51643d8000825f 0x20a9cacf0001 0x2c3400041599576 0x5864ad800082bf) (w 0x20b5cac90001 0x2c7c000418991fa 0x1ee03d8000831b 0x20c7c6b30001))) (q (q (w 0x24e400041a7913a 0x6ce44280008363 0x20eaca690001 0x30e400041e38a3e) (w 0x85653980008423 0x210bc9c10001 0x264c000421b8b2e 0x90664080008473)) (q (w 0x2124c2e50001 0x334400042679456 0x2e005800084db 0x20a0c1410001) (w 0x2bcc00041938326 0x9de281800084e3 0x20cbc1970001 0x25c000419f833e)))) (q (q (q (w 0x3e607c8000812f 0x2076c0ed0001 0x27c0004135826a 0x27e23b815c8003) (w 0x23920aec4bf08a5 0xf213cc5f517f6 0x178405a8093044e 0x302c25e8b23009e)) (q (w 0x24e24684c507aa 0x108205ac59d048d 0xe8449b80d51682 0x298c00a40d58266) (w 0x4ce1ea84c5126e 0x14d431580930401 0x2eb41d4848d158e 0x23b2049c4c5093a))) (q (q (w 0x9741888bcf0c0a 0xbc476416982d2 0x96c14d809d0402 0x27c05581370b6e) (w 0x24c0b484df01b6 0x4cc25d8049009e 0x17c45d6849d01aa 0x15342fc8bfb098a)) (q (w 0x57a017c3a904f2 0x189407c4049898a 0x13145d68037158e 0x124017850f02c6) (w 0xe840918132805f 0x2d2c06c81db093a 0x1261d484c50276 0x127c0248165005d)))))))) (q (q (q (q (q (q (w 0xd34366402f898a 0x12413188648093 0x7d411c88b88093 0x24e2b185fa809f) (w 0xc425810f0215 0x17e442d409d894e 0x42a06ac8d30157 0x67206cc10f0bf2)) (q (w 0x18a405487f1086a 0xbc2cf81ed119e 0x1f2c42184bf180e 0x364425884d0f46) (w 0x231c2fc884e81b3 0x25a06ac0d501b2 0x27443a80d9894e 0xd3c1ad835701aa))) (q (q (w 0xb041c8409d850e 0x15c0a240d58c42 0x26bc0ab410f9026 0x43e08788b48267) (w 0x1165cd84c10089 0x11602283ad0429 0x21d209bc17711c1 0x33c0404097812e)) (q (w 0x41e27d81068103 0x44a0a2c02f0475 0x44e0a18031036a 0x23407f415f942a) (w 0x201c09881290d72 0x208c3cf8b2b1232 0x13a4286850f0a16 0x17ec381892f097e)))) (q (q (q (w 0x44a046c90f028a 0x285425f802f121e 0x17ec386866501f6 0x8b43a8890f028a) (w 0x57a046c08d097e 0x12fc07d808d0a0a 0x5142fd870d0cca 0xbc1168751121e)) (q (w 0x3fe0f58534811b 0x414505845d0f3e 0xe9408983f307de 0x243c24f849d019a) (w 0xef42fc8807101e 0x1c3433284bf097a 0x5142fd870b0d6a 0xbc1168751121e))) (q (q (w 0x2464403408d811a 0x143c3cf81138bf2 0x17c4411808d09d2 0x5142fd8703125e) (w 0x24bc089408d921e 0x243c0a285fb0e06 0x4a608282288227 0x6d40ff8ba70a6d)) (q (w 0x44c27481290286 0x1c3433284bf032a 0x1d4448781450bf6 0x3f2089c0cd045a) (w 0x127406383a5025a 0x2b8c22e848901b6 0x1f0c0a18031036a 0xbc40784bf121e))))) (q (q (q (q (w 0x3fa018c50f019a 0x29741f7872908ba 0x12f41de849d074a 0x12fc287803101f6) (w 0xc640f802f101e 0xc43cf81131689 0x1c2c35a870d0cca 0x1d4448781450bf6)) (q (w 0x12fc24f808d045a 0x50c094879e8063 0x1ca40b681b503d6 0x33460383a514ba) (w 0x23440f8031173e 0x1c3438586650d6a 0x8b43a881450bf6 0x243c01784bf101e))) (q (q (w 0x10432140318446 0xfe236803e8083 0x2362fd8aef15cd 0x31e06e823b1025) (w 0xdf440f8929131d 0x2daa06dc82103ea 0x72c407890f0442 0xc440a82450ef2)) (q (w 0x87206dc81701b6 0x17411440fd81ba 0x204c12287791036 0x36c40480c701ba) (w 0xc440a80fd1046 0xc411687508063 0x204411580dd1026 0x1c0c49782548063)))) (q (q (q (w 0xc2063c7090df6 0x144c53240db8572 0x3f6143833c81bb 0x35c0a082770ebd) (w 0x17bc07fc8c500c6 0x15ac0248383062e 0x1c3434f87030006 0x63c08583030bf6)) (q (w 0x18042c980e88227 0x3a6462861b0a2a 0x3ec2e488c116b6 0x1a7c1c18ba3062e) (w 0x44c08f882b0f5a 0x24741f2817f0062 0x17ec386864b0e06 0xc0c7810b0606))) (q (q (w 0x166c30d8bda8253 0xd0c1a681a1118a 0x20ac3d68129025b 0x192c089811f0786) (w 0xf942fd870d0e06 0x42c181800302fe 0x59a094c031031e 0x2512098c5651976)) (q (w 0x44016809b00a2 0x8440a087ad13e2 0x17bc46281a501ae 0x254446082b30e6e) (w 0x42c18180030ad6 0x69a008c2ab031e 0x276c05080b90132 0x230415987370482)))))) (q (q (w 0x3ec3af809b04da 0x20ac5d18bdf0f5a 0xf94008811f0786 0xaac381891d0006) (w 0x1c3432581b50252 0x5fc01881310bf6 0x1460c7810b0606 0x35c108802d04ad)) (q (w 0x3bc08f856b0282 0x189430d88c1118a 0x6d409482ab00a2 0x17ec381800307ca) (w 0xc0c0bf80310262 0x16c18f0216 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,631416521395998295361735254161),(1,16980287575),(2,1491011),(3,2435096330065307287556),(4,96718751334929271772938265),(5,761194658957238405),(7,119860593524869),(8,4605452374681821890074668301515492060656230449),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,13577884560991651110985),(15,7181353014),(17,56831149707677812535844777337190285328),(18,954863736585379972),(19,9335065927772095619217),(20,11611218085),(22,76472860089276618510884897),(23,123709488275657),(24,168),(25,76472380415405898078806041),(26,314468810350088565321762267161),(27,131951194325124),(28,5111761501465224958596606862622853),(29,1966243),(30,1540260),(31,12986944728737325260817),(32,15089756444153048276996),(34,132506520821961),(35,1343636),(36,9335092949365027233847),(38,8302003220352303620249),(39,139102449574057),(41,12953559213),(43,14295441557),(45,8264852992934283845665),(46,314468810350066029730768068633),(48,12617810068),(49,15237582609869884022809),(50,1148557008301678808),(53,62871558931741709610090631),(55,594276508267553502920076091524),(59,10268876947),(61,972888031169290373),(62,131954348261448),(64,32154296157679423409373186053393873841960045821956),(67,14295408787),(68,10268876933),(70,31435650307130818147065873),(71,13909308950172276285465),(72,67297846542059583611342566561849425926),(73,206715098832952),(74,140200686117036),(75,16913186880),(77,1153060607929049247),(78,69825431330863),(79,1080987620258488521),(82,8301967165713808564359),(83,2150158270771006118226982751887364),(84,9445872500154771898583),(85,16913195062),(86,1080973873946370102),(88,8301967182756440096913),(89,62870046294216368882516103),(90,13909417050858997686327),(91,11342749829),(93,106115153920072),(94,65803925514002631188444720421774032925),(95,12685107357),(96,7464206541841990534454105090670636),(97,13577312602189103489072),(98,7822243731756700311687),(99,13909417050859064918063),(100,105565330546713),(101,3837386685926861103129),(105,33854018585804027250196524),(106,9408924951217691918511),(107,15369314469),(108,16913014871),(109,12953460911),(110,9445746389465640984721),(111,16980091037),(112,15237474523479364001817),(113,16979828884),(114,527419282152768146927441199217),(115,17181941917),(116,42041703712047388773808386370947956862),(117,1417364),(118,116558232862748),(119,15237582624166085582921),(120,14295474325),(121,139100905914530),(122,14497259677),(123,96718234826097957221376017),(124,138552760508550),(126,5152281742740121673533049321668655),(127,4605449648933663033627626902669514269061029943),(128,16980410455),(129,11437553318590417346607),(131,56830176156968597781772357289642287129),(132,209530557990172604677963060854804173387077892601733138),(133,139102583783488),(135,125908443930710),(137,344404141427596951409586956535102311948336),(138,123709756268701),(140,3568500366793346693032449944603238202729480198),(141,138553901777001),(143,139103657705574),(146,9335065928867982786633),(147,138554573111401),(150,4605448286640735314435252202436096603554570295),(151,11342610565),(152,9335083949313806229577),(153,972865490979594376),(154,132506655170733),(155,15034138720),(156,99136086636478846428848196),(158,138554572865641),(159,314470925711982435748956061728),(165,10330428900450345598981),(167,3837386685925652897799),(169,16980123812),(172,8412674674295966007453),(173,126458266435638),(174,8449622215536330580174),(176,17114833089),(178,123709488275613),(181,12953559068),(183,9408974489714014150812),(184,10330568524683647590420),(186,96718751551107551914565649),(187,139103255052384),(188,32040297616812779986280454),(189,12987016787980898795549),(190,104465886683271),(191,16980410582),(193,32039854985043497856811012),(194,9335137992517187469517),(195,3837215535396253270048),(196,117109666627741),(197,12986944728737727979552),(198,117107988676636),(199,16980385985),(200,12618140447804037193753),(201,2064537),(203,1080982121559097497),(204,15237582618668124790857),(205,117653516066873),(207,2064408),(209,117110941712541),(211,10268876934),(212,2150173131189928875084353894891550),(214,67294276820635158015910103276679487494),(215,84627500849890621204365319),(216,118211795820677),(217,14295531673),(219,77077322994646862515134621),(221,61146779990770191806619569453269368848),(225,1540244),(234,15369183365),(237,1335320),(241,16979828889),(242,126457260597391),(244,1148550409083961504),(247,108202919607636518232317959),(248,106115557081250),(250,16980123837),(251,61149193859985030140541259505046765672),(252,18777576763039185704515063686598361120),(254,9371914350785645805694),(258,14295523356),(259,15302565975),(260,170982581846078),(261,1400689310483095607),(262,572010482681241625),(263,11437274093764252737558),(265,12953559197),(267,9408623198495906717853),(269,864796143493808276),(271,3837174986504583430164),(278,14430150809),(283,8855446084306689687696),(284,15369470121),(286,16980287645),(287,67132504438017907927222610865932206109),(289,1035927981531652230),(291,1697926885889548343),(292,783716505988866201),(293,279808000370424893023302664236),(300,62642445447189708727783369215259836448),(303,12101532538946816909380),(304,876631),(306,463918595274367001),(307,139099228053657),(308,14647043593583743614985),(309,102266259734690),(310,139104396026025),(312,14295793821),(314,3837359667078345719840),(322,6653437518339196800118881595760708),(364,99143871166977702927867974),(376,160950945523586523114898718742),(398,12987079838376621506589),(425,1720444884026351671),(431,869299742987010207),(439,860288145685758111),(493,1035945575865450695),(518,15053020595190753755202),(525,111225344855152482161532945),(704,17114497078),(707,200118431744044),(716,633901471333153050184327233708),(719,123709488275589),(740,1139543212245655740),(742,418470887030793752442518601744),(751,3568273057008844520987282489614879135558271005),(753,131956832010345),(771,1540278906014343187),(798,84627205701971148200394772),(799,1751958533056086060),(800,1769972931565568044),(802,3514711),(804,7859159740101816459411),(805,3547447),(817,3514649),(818,3547417),(830,1819512527466643500),(847,3547457),(851,3318085),(853,14942340130748496445506),(858,3514697),(862,125354124558468),(878,3514721),(879,138548264091780),(880,3383655),(881,3449191),(893,3481969),(960,140204713058533),(973,77380661380308926490812592),(980,711649014467035166),(1001,1008886589873487968),(1010,4685909891719199383577),(1038,1139533862033686592),(1045,11437373174605389684767),(1084,140204713017569),(1096,9445602257235269116061),(1103,125357748265065),(1166,3383639),(1167,3383607),(1168,1265545583910117398),(1169,693275741660924309344107044884),(1170,1720444884228038718),(1171,9445818456959444779215),(1174,8449622213886123122823),(1175,3383679),(1183,1134995623226376222),(1184,8302007698110253547656),(1207,34155733486834876093497369),(1209,8191327264457543114887),(1212,1396151622773956646),(1213,140204712927420),(1215,10268876828),(1237,59848580340445931772117127),(1239,10537345173),(1250,3837215534296473141280),(1258,125908377215129),(1261,6235715653377287422097),(1264,1044961021927170212),(1265,711652310518341665),(1280,140202430685341),(1283,76470978287233507569860753),(1287,864776896871931929),(1290,14497259541),(1294,716158662482231443),(1300,1396151622303997977),(1305,9445818464106941358256),(1309,1720444884228038750),(1323,1080990368634232943),(1326,99136086640974748669124625),(1328,77380144857962415681773744),(1334,13577375657532561612848),(1351,1031442526463664276),(1354,14647012062339038109700),(1362,11437260579666835742739),(1363,10330568524683177787400),(1369,6383334645262242160775),(1372,12986944719391476154397),(1374,118211795820692),(1391,3837174986504583413768),(1393,8302003224201131196575),(1394,108312969494662),(1402,1720444883154100286),(1413,999917878961037335),(1417,122408425186410819356295234),(1434,11437373169657520111635),(1435,1067478469435760772),(1436,8194885799887981708993058270806048),(1454,139104396083425),(1461,4169401061504159514656),(1462,855784546259615879),(1470,972865490711117959),(1473,33551454927356013437829124),(1484,1540278906014588953),(1487,123709488275604),(1489,1540287703248609302),(1497,111225344864159680946511889),(1498,1720444884026400823),(1502,38387453493361538668937248),(1503,9445881516150320775343),(1505,14093884491596093202487),(1506,131956697792617),(1509,13577312605488242360365),(1516,711647912471830561),(1519,1697904892972556313),(1522,1139543212447015076),(1528,131956831232073),(1533,125908511531209),(1535,118211795853513),(1539,123709488275652),(1549,100065759207481),(1551,206715769921592),(1552,1585320401457225760),(1560,1031444175731146949),(1570,100616454529047),(1583,96718234970215894479208465),(1588,959367336615452819),(1590,1540287703248461831),(1605,1697926886091186270),(1614,8301940157310452310151),(1617,1720444884227702831),(1628,8302007711304795758740),(1644,140754468774093),(1645,1035927981732978822),(1656,84627500890423567606513681),(1674,15089945617330784911409),(1681,126459139653737),(1692,1040457422299799716),(1695,14905446628856040898589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2717823 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe1430d831701fd 0x15ac02481130022 0x1c3434f87030006 0x63c08583030bf6) (w 0x1c0c001812c8023 0x63c08583030bf6 0x230407780e88093 0x3ec3af85c903ce)) (q (w 0xe145d18bdf062e 0xf0c41587ad0092 0x24740168011023e 0x1c34381869f0c96) (w 0xc0c01881310bf6 0xf940c780030216 0x276c018401182fe 0x1d5c2fc8c1a805b))) (q (q (w 0x146001876e8093 0x3a63b080a18ebe 0x1443b040498092 0xc2028c75f0bf2) (w 0x8e401840ef8ae6 0xfbc010804081ff 0x1fc018402187ee 0x17c54a80bc8083)) (q (w 0x1b740a481431572 0x82417a407f8cc6 0x4a6237841a8227 0xc2096c5770061) (w 0x95c01840b7816e 0xa601480308263 0xc2036c06d0061 0x1dc02340d781ae)))) (q (q (q (w 0x50e12680308283 0x2520a2c2330061 0x13cc3d640958052 0x7d40c94149916e) (w 0x1ec037415f8386 0x15c027819280df 0xc2027c03102be 0x274651407b84a6)) (q (w 0x1dcc00587a8813b 0x7340dc87228017 0x1ec40de876282bf 0x6e43d4416393c6) (w 0x1de04480770036 0x13343c381b90f59 0x734039872282cf 0x1c820b4c7730f52))) (q (q (w 0x6e40e0801b00e6 0x2df40ab811702d2 0x1e1a00dc1b502a2 0x3140aa806702be) (w 0x59c00d805700ee 0x73439b401b836a 0xdcc10d80570f0e 0x6c1be806702fa)) (q (w 0x2644d5803080cf 0x15c3c381cd0e6e 0x1341ed8067029a 0x6d405285f7193a) (w 0x1cda026c01b023a 0x13343c381cd005a 0x47402681a71972 0x3ac1b7401b8036))))) (q (q (q (q (w 0xac023404d82fa 0x19e0f181928057 0x7143d4401b8036 0x2f6402d40738fa6) (w 0x714097881480b7 0x48408b80730112 0x1e7a039c01b023a 0x1cc3d881d10016)) (q (w 0x474090811700b6 0xac0a6400b8036 0xae00581b50112 0x5340268a1d0fa5) (w 0x13609d81db135e 0x1e2c0e6802d0e75 0x6d4005802b009a 0x15c45b402b8036))) (q (q (w 0xae00d87b10056 0xc2016c1d112fd 0x7640e882e70b9a 0xae033802b005a) (w 0x1e2c4d780410299 0x6540dc81c500b6 0x6d400d800b0056 0x1d840b2875e8017)) (q (w 0x2c0ca81630142 0x8f43d6401b837a 0x2db200dc01b0f7a 0x11c1b98ae50256) (w 0x8140c48c690946 0x230a015c17301e2 0xb600d802b01c6 0x2ca026c12b01d9)))) (q (q (q (w 0x6ac00a81810912 0x45417d804b0162 0x2acc01840578132 0x1cdc02b82ff06de) (w 0x3b4074801303a6 0x17e4015802d009a 0x6c0b9800b036a 0x3a40eb81368037)) (q (w 0x6e00d800b0bf2 0x1e1a015c2350061 0x17e4016c7890006 0x1440e4801b0f2e) (w 0x9b435e400b8016 0x2134001884a8037 0x1461288030809b 0x1b7c01b801b0061))) (q (q (w 0x15e246809e8037 0x35202dc18d01d9 0x7ac06e406786d6 0xce001803280e7) (w 0x203bc1dd01c9 0xb140184001802e 0x2961698030813f 0xc2058c56b0061)) (q (w 0xaec01840b38aea 0x20e0418030818b 0xc2042c0850061 0x1d4018407980f2) (w 0x1a6034803080eb 0xc2038c0710061 0x8c401840d5845e 0x38e10c803081bb)))))) (q (q (q (q (q (w 0x2192018c24f0061 0x396435886313aa 0x3a6253801102ed 0xbfa04bc307012d) (w 0xe2075c0d5052e 0x1eb201cc0e30762 0x2282071c8b50a1e 0x1040aa40ed8006)) (q (w 0x4562fa886c8083 0xc141ac81050225 0x44e06b8046820b 0x18208bc0d70365) (w 0x1ea044c089016e 0x46a05bc13119b6 0x6a08ec8ed008a 0x3e00780150032))) (q (q (w 0x219200ac50b124d 0x35c5f24019831e 0x74455412181de 0x4ae1838048803b) (w 0x92a097cd150819 0x27142758273068a 0x4a45d98c5f0856 0x4e40ec82b3007e)) (q (w 0x11ac2f888b50046 0x1bec45088bb1182 0x1a7c48e86b50dba 0x1c34381870b0e12) (w 0x142f183030bf6 0x219409d858105ce 0x64445a4023916e 0x1c0c48e86090be2)))) (q (q (q (w 0x306c450875f0bf6 0x8c2c082e70bc6 0x2c3aa402390ca 0x1e0445c403f83ae) (w 0x8e01181299186 0x230c45a80110b01 0x4601188a10be2 0x5c00680130035)) (q (w 0x27c06d8216801b 0x4e1b681df071e 0x212a00bc0191185 0x1d7c2b185f30196) (w 0x17c445088bb116a 0x4ca008c011009e 0x31410b401983e6 0x1ac04c808b0172))) (q (q (w 0x37405b40238106 0x17cc042824900f6 0x4445c80b301ae 0x7dc028406b8fbe) (w 0x181c11283bd0aa2 0x51c0038059166a 0x43463681710296 0x247438686650c96)) (q (w 0x17ec38486fb0e06 0x160406b80b30abe 0x75c45c817310fa 0x1ac269875f0256) (w 0x22d44328011116e 0x1ae45d88c10be2 0x6626880850031 0xe24045c31700c1))))) (q (q (q (q (w 0x2cd411280510556 0x51c066800700b2 0x192c34f81710296 0x43406b870d0cca) (w 0x17ec381891d18da 0xe401b40078abe 0x8c28a805b0002 0x1eb42478083004e)) (q (w 0x6d40e981bd0e6e 0x643af81730fbe 0x1c2c040018166 0x230443e80b30002) (w 0x22e400c875f02e6 0x4403580190256 0x22ec2f888b510ca 0x271418b803c8003))) (q (q (w 0x4c442582ab0606 0x157c05980d70be6 0x4404288bb1182 0x43c388b703a2) (w 0xc0c2ef400790ca 0x1e00388b88047 0x101c02b80651185 0x35c03d80b700aa)) (q (w 0x4426880850166 0x79c0378940804f 0x9c45c403989a2 0x83a003c5f3000e) (w 0x43463681190692 0x199448e8581004f 0x1c34381869f0c96 0x1c3af812b0bf6)))) (q (q (q (w 0x23042af80010f0e 0x22ec43e88bd10ca 0x2da000c5f1116a 0x2003c07b00aa) (w 0x84c00940018252 0x6fc61081068027 0x22dc45e87ad0292 0x5ec0a5808080a3)) (q (w 0x4c3c381cb1246 0x22d4086814f00a2 0x199448e86dd0be2 0x17ec38687030e16) (w 0x21f445e803b116e 0xf9403e88bb0abe 0x13c3af83050022 0xdf442580170002))) (q (q (w 0x72c0bd40138002 0x4e2f980128077 0x4c401880710485 0x254052812d00ce) (w 0x2ec31080a50722 0x80a028c3e50b7e 0x298400784910a32 0x2efc2cc8a330bd6)) (q (w 0x7a40f8816f0b5e 0x7d402786210f36 0x29402880530426 0x440008013025a) (w 0x302000c5ef001a 0x164443c40118496 0x14602787648027 0xde0348075006d))))))) (q (q (q (q (q (q (w 0x7a029c1ad0121 0x4fa02ac57f176a 0x2f2c008405989ea 0x16e14680d28023) (w 0x3a032c517001d 0x18940c280a9002a 0x1060fd8040802b 0x19e1348a95028d)) (q (w 0x1a6282850b02b9 0xd7a035c00d04d5 0x34448406f801a 0x1d600680f280e3) (w 0x52006c00d140d 0xe4a00ac4bf00d2 0x10c0bc407d80de 0x77c04f807c8103))) (q (q (w 0x15c0db407180e2 0x140e5807e80af 0x84356407d85ce 0x47c47b4021850a) (w 0x1e5c001878880ff 0x2462fa815a8107 0x23fc5da818f10dd 0x2562bf801f1206)) (q (w 0x27204cc18f10cd 0x234a04ec703125e 0x17c442e40998132 0x2cdc5ae409f909a) (w 0x494603859f002a 0x17c4469401587ca 0x17c43df40a99216 0x17c443340bb8f5e)))) (q (q (q (w 0x17c448140c190ee 0x13442d40cb919a 0x2c4c0c586aa809b 0x744069cab9063a) (w 0x29e05381a881b7 0x22da04cc099118d 0x17c446440f3802e 0x17c4484410791de)) (q (w 0x280402b411991a2 0x7e130801e80af 0x236a08fc2611199 0xc00b4095812a) (w 0x228a04cc1770132 0x47409340ed81da 0x19628d8064823b 0x49645185f11165))) (q (q (w 0x4a63cc85f10f11 0x34a096c0011189 0x49c02e40d3839e 0x17e43cb85f510b6) (w 0x1dbc0228a8f01e2 0x234c05488ff022e 0x158c0458186824f 0x1dbc0eb837d0256)) (q (w 0xd3409388b1022e 0x1e5a045c0d70152 0x23dc02e808b01e2 0x45c3b785f50236) (w 0x49c05488d311fe 0xd2045c8d30156 0x1c0a01ac34d124a 0x1fc45880930332))))) (q (q (q (q (w 0x322c483411b894e 0x46c08e80450bf6 0x1f9402685f700fe 0x1dbc1be812b09e2) (w 0x46e04584a7022e 0x24e1e18bdf0125 0x24c093c5ef00fd 0x1dbc1be812b0127)) (q (w 0x242c04584a7022e 0x4ce02288b10236 0x4cc09bc5f30099 0x46c485808b094e) (w 0x4e605989e08267 0x157c2fd808f1162 0xdf409989070256 0x35c08b876f0116))) (q (q (w 0x4f450a821e811f 0x23c03f8d3909ae 0x148c1be812b01ae 0x43409984a703ae) (w 0x4dc08b876f0116 0x22c253811b1216 0x83c55281088117 0x192c33280090206)) (q (w 0x17ec0c3870d0d3e 0x472047c34d0392 0x23c05541098bea 0xbc3cb88b10212) (w 0x1dbc46980a902ca 0x45c09588ff1132 0x46e04588e106fa 0x1ac03080bf0105)))) (q (q (q (w 0x51c0a280cd0392 0xef41f5855b154e 0x82c322859b1732 0x1c0c17a85fb0d1a) (w 0x99403f813500c6 0x129c02280ef1162 0x4ac1a6892101ae 0x1dbc08d810d06fa)) (q (w 0x91c2fd406b822e 0x4362af80bf8b3a 0x18c4588703183d 0x241c086807f1a72) (w 0x129c1be812b00d6 0x35c08b876f0236 0x11404988b080c7 0x46c253837d0256))) (q (q (w 0x18c48581170ede 0x20c02b88b0808b 0x28a401380e10f7a 0x1a7c3258665123a) (w 0x157c2fd870d0e06 0x129c47088ff1132 0x11448381271216 0x4ac3b780631216)) (q (w 0x129c045837d022e 0xac62240278236 0x33407c8385043e 0x2c07f8113062e) (w 0x4742fd870d0d3e 0x129c013804d0bee 0x1dbc08d837d0256 0x3e40234027822e)))))) (q (q (q (q (q (w 0x29401881310096 0x4e2015c0d701de 0x31c008403181ae 0x72c235831d0076) (w 0x1c2437d870b0dba 0x117457140118b3a 0x161a023cbcb008b 0xad40dd8a6d08ca)) (q (w 0x14c34186e9038e 0x11c33e86410c7e 0x44470893f013a 0x4140f783530f7a) (w 0x23fc44c876f0b3a 0x199408487970152 0x1c0c49786e10e1a 0x22c460f87090df6))) (q (q (w 0x234c06b81a30062 0x9c43a802b120e 0x17d447b80ab022e 0x9c43a80d911a6) (w 0x25c18280aa8023 0x4608b876f0022 0x1b8c17a8b0b0aa5 0x9e38e87170c96)) (q (w 0x1d5c05a85f50ecd 0xc3b085f10ee2 0x6ea015c76d183e 0xd4c5e5867d01a6) (w 0x1c0c497859d018e 0x1c2437d870b0dba 0x54c015404788d6 0x2fec3ae80d70242)))) (q (q (q (w 0x45c00880030ec2 0xac2fc87548057 0x4400181170ec2 0x12e09080108057) (w 0x17d42f180bf1151 0x2fec4578003024a 0x15c0a9886280af 0x2fec06b80110096)) (q (w 0x39c01a879480af 0x1541be85230c62 0xc2fd8703125e 0x18c4073878a80c7) (w 0x17d405a878e80d7 0x18c03581650f2a 0x1c0c4978055011e 0x142f880030bf6))) (q (q (w 0x2fc2031c37d05ce 0x1a9c11f406b8bea 0x30c22282ad05b2 0x4a401d80238046) (w 0x2dac31884db01ce 0x148c0eb896f08d6 0x1c3434f82e7000a 0x1bec38586dd0d6a)) (q (w 0x32c1be85fb0e12 0x3f2041c0030232 0x1d1c0f2823f03d6 0x33c425e81c900a6) (w 0x3340fe8129035e 0x59425f85f50a1e 0x20c4718b9f0b3e 0x32c08c8a290176))))) (q (q (q (q (w 0x17c4001837d00c6 0x1a7c173800517f6 0x17ec38686650c96 0x15c008812100d6) (w 0x60c01040538056 0x2dac06880cf09ea 0xec03e8047063a 0x11ac073877f141e)) (q (w 0x1400188730c62 0x1c2c36e86b505ce 0x740a985230bf6 0x1bec5fd85f101ae) (w 0x8603585fb0e12 0x6ea01dc0d71039 0x2743d281eb008a 0x297408283530e5e))) (q (q (w 0x45443983a50b3a 0x25401d818f180e 0x24bc2f880030042 0x1bec38586b50e06) (w 0x48403585fb0e12 0x14c01580570022 0x840a980c08043 0x35c008800300a6)) (q (w 0x36c69f8b388043 0x39c12c877d055a 0x11ac01f86310a56 0x1a7c42c80050a46) (w 0xdf438586dd0e1a 0x119426c80a68077 0x28ec1f78c3104be 0x24402f83bd07b2)))) (q (q (q (w 0x72407d8adf097a 0x1df41d2863d0036 0x301c066808700d2 0x2e7c2cf8165097e) (w 0x142f8803b109e 0x1c343328003013e 0x1c2c35a8703125e 0x210a01fc859183e)) (q (w 0x2124056803f02a6 0x8400f81210bf2 0x35c008811717f6 0x4e4076401f8056) (w 0x86008801f01ae 0x3d43c4817b0045 0x75c26b852b09b6 0x2204291846b12de))) (q (q (w 0x1a7c2b283e50006 0x1c2c36e86b50e1a 0x8e60f87090df6 0x14c406280a30171) (w 0x192403b80f5006e 0x37c073800d03c2 0x5d4016873901e2 0x1a7c2b28881011e)) (q (w 0xc4688c1f0e1a 0x3c0398738801b 0x4c18b809b01ee 0x3446a897b0c36) (w 0x28a43d78023118e 0x307c386864b0d3e 0x2352006c00311a2 0x1e24066807d02c2)))))))) (q (q (q (q (q (q (w 0x2640fa823d00c2 0x307c385800d0216 0x45c010804b11a2 0xac06b80110006) (w 0x87a006c01f023e 0x158c007c187188a 0x2c06a803101da 0x42c18b8075019a)) (q (w 0x54c07f811300fe 0x7c006804d0bee 0x3600880d70056 0x124009c1f501fd) (w 0x7e0068011022e 0x35c2fc81530191 0x7e008800d003e 0x7c0cd80130215))) (q (q (w 0xe0088003001a 0x2da006c10f0ec1 0x67a008c01b00f2 0x2bc11b401f8242) (w 0x4c40918407097a 0x65c66c8011000e 0x5042fa80b3010a 0xf2003c4c901ae)) (q (w 0x1b403d80dd00ea 0x1ec0a280748043 0x6c00880790112 0x4ba010c1410042) (w 0x61c27684e30632 0x2ef402c827503f2 0x11ac181834d03a2 0x2304425878714ae)))) (q (q (q (w 0x8e00288bd1142 0x2c400188c50006 0x99c00380210aba 0x18c400680d7033e) (w 0x1e291837d003e 0x1a00fc0b10041 0xc3af800d0be2 0xc0278864800f)) (q (w 0x1d7a003c007001b 0x1c3af402b8006 0x48446140078006 0x2cc011402d8006) (w 0x84133855d0162 0x231406b80031186 0x28401680030002 0x340154007800e))) (q (q (w 0x1f944624007800e 0x22ea006c84b0002 0x1e1c02e855f0bea 0x148c1be863101ce) (w 0x231446188c1117a 0xc45a80030002 0xc006802d1096 0x4c4614001800e)) (q (w 0x1e00188650006 0x24b400840018002 0x3606b81410166 0x22da008c0d7003d) (w 0x2302009c0030002 0x1cda00fc003005a 0xbd45d980fb0082 0x1c7438c864b0df6))))) (q (q (q (q (w 0x178c52b88a11786 0x131c2df88bb001a 0xc0c1a6801f0026 0x1d7c00b80110006) (w 0x360cf80130006 0x4145e180e3004d 0xc14253859d0abe 0x3cc26288bb069a)) (q (w 0x4001801f0026 0xc1405f4011801a 0x40794017803e 0x16fc2f180170006) (w 0x22ec0068011003e 0x392006c5f50006 0x46001875f009e 0x89408881b905e1))) (q (q (w 0x4c403d87ad0556 0x2141a687870072 0x35c3af80110032 0xc45080b3116a) (w 0x5c01988c2802f 0x16fc00188b51142 0x4e0068013003e 0x4c18283030021)) (q (w 0xc00688b48023 0x3407488c2801b 0x600880010006 0x600080030259) (w 0x600080031095 0x35c0ea81410035 0x1b40758142801b 0xc0ea800d004a)))) (q (q (q (w 0x3600080d501ae 0x343af812b001d 0xc5c03a80d50abe 0x7c08980cd01fe) (w 0x17dc45d800b06fa 0xc46180030002 0xe4768001800e 0x1e000822d0ec9)) (q (w 0x445c80011192 0x410688508017 0x3e00087b2801b 0x4008c00d0f65) (w 0x4e00088d70016 0x6c426089730035 0x2af45ff808700ca 0x229c046873c802f))) (q (q (w 0x17d469140198002 0x41d280170032 0x37c138815903ba 0x1e3200cc001002e) (w 0x1c0c497805500ba 0xbd200dc0010bf6 0xd3408189790102 0x1c7457a805a803f)) (q (w 0xc6400f864b0416 0x75c004838504de 0x2600088e7069a 0x2ed406880431705) (w 0x1f4552897905ea 0x1a5c34e891f125e 0x153447388a70012 0x6400d8d230f1a)))))) (q (q (q (q (w 0x41a680170006 0x400280c910a2 0x34403380bc8013 0x6636e807d1572) (w 0x22e400980090015 0x2600088c90002 0x2e03e80cf0031 0x235c000800910d5)) (q (w 0x446485f90002 0x400b88a68013 0x216a006c00d001e 0x24bc02a80350076) (w 0x3460f85650e06 0x1824003813b0192 0x445c80090b7e 0x446b80011192))) (q (q (w 0x1c000886a800f 0x1e00088c90bf2 0x84c0ef806f071d 0x29431383908013) (w 0xa4037400d83ea 0x142006c153001a 0x17e4008400f8002 0x29400440118002)) (q (w 0x68c03880290c5a 0x1e32004c16b0f2e 0x26004823d0002 0x740058001114d) (w 0x1c2c38486650df6 0x345e285fb0e1a 0x5c00481cb0006 0x17e40028609060a)))) (q (q (q (w 0x4003800f0022 0x22e400085f910a2 0x232400088d70002 0x410340058002) (w 0x40808002800f 0x22e2002c0050007 0x23a004c001045a 0xbc3c688a7002a)) (q (w 0x1894473888901ce 0x63c43583031192 0x1d9445c8001000a 0x446488eb0012) (w 0x42fc88508017 0x4476800b1192 0x40bf400b8006 0x67c00087650012))) (q (q (w 0x1401788b88013 0x18c45c400d8002 0x23b4006889f114e 0x400585bf10a2) (w 0x446485f90012 0x21aa004c009060e 0x1400088ed031e 0x41c001c0030012)) (w 0xc09680070002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h44 h58 h60 h64 h92 h110 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2717823 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4015,(R u1 Z3 1),(R u1 Z3 1)⟩,Z824,Z1866,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z185,Z4083,Z185,Z185⟩,(R u85 Z1110 85),Z2047,Z3545⟩,⟨⟨Z516,(R Z4159 u62 62),Z516,Z516⟩,Z1400,Z2404,Z3854⟩,⟨Z702,Z1614,(R u101 (R u85 Z2736 85) 101),Z3947⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4032 u20 20) u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,(R u101 (R Z1904 u69 69) 101),Z3299⟩,⟨⟨Z335,(R Z4103 u42 42),Z335,Z335⟩,(R u85 Z1168 85),(R (R Z2167 u105 105) u122 122),Z3620⟩,⟨Z546,Z1529,Z2434,Z3896⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),Z2813,(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4049 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,Z985,(R u37 Z1960 37),Z3325⟩,⟨⟨(R u1 Z411 1),(R Z4120 u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,Z2251,Z3670⟩,⟨Z570,Z1550,Z2586,Z3912⟩,⟨Z785,Z1771,Z2862,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,(R u85 Z1065 85),Z2019,Z3434⟩,⟨⟨Z496,(R Z4139 u62 62),Z496,Z496⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2333,Z3784⟩,⟨Z648,Z1583,Z2653,Z3930⟩,⟨Z807,Z1815,Z2903,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4019 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z830,Z1870,Z3211⟩,⟨⟨Z284,(R Z4087 u50 50),Z284,Z284⟩,(R u21 Z1130 21),Z2052,Z3575⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,(R (R Z1415 u20 20) u26 26),Z2412,Z3862⟩,⟨Z718,(R Z1632 u64 64),Z2790,Z3951⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4036 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,(R u37 Z1910 37),Z3306⟩,⟨⟨Z353,Z4107,Z353,Z353⟩,Z1180,Z2188,Z3645⟩,⟨Z554,Z1536,(R (R Z2458 u44 44) u64 64),(R Z3900 u20 20)⟩,⟨Z766,Z1749,Z2830,Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4053,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1028,(R u37 Z1972 37),Z3337⟩,⟨⟨(R u65 Z443 65),(R Z4125 u50 50),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1221,Z2258,Z3721⟩,⟨(R Z591 u44 44),Z1558,(R (R Z2592 u113 113) u122 122),Z3918⟩,⟨Z789,Z1782,Z2878,Z3985⟩⟩,⟨⟨⟨Z173,Z4070,Z173,Z173⟩,(R u85 Z1073 85),Z2026,Z3458⟩,⟨⟨Z500,(R Z4143 u50 50),Z500,Z500⟩,Z1346,Z2382,Z3810⟩,⟨(R Z665 u69 69),Z1587,Z2676,Z3934⟩,⟨Z811,Z1825,Z2909,(R Z4001 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4023 u20 20) u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,(R u101 Z1890 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),Z2056,Z3586⟩,⟨Z531,(R u85 Z1481 85),Z2416,Z3868⟩,⟨(R Z722 u110 110),(R Z1654 u92 92),Z2796,Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4040 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,(R u101 Z1934 101),(R Z3315 u124 124)⟩,⟨⟨Z400,(R Z4112 u62 62),Z400,Z400⟩,Z1197,(R (R Z2195 u44 44) u59 59),Z3654⟩,⟨Z558,Z1540,Z2478,Z3904⟩,⟨Z774,Z1754,Z2842,Z3972⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4057 u50 50),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u101 Z1988 101),Z3352⟩,⟨⟨Z470,Z4129,Z470,Z470⟩,Z1225,Z2267,Z3746⟩,⟨(R Z614 u92 92),Z1563,Z2613,(R Z3922 u20 20)⟩,⟨Z793,Z1796,(R Z2884 u64 64),Z3989⟩⟩,⟨⟨⟨Z177,Z4074,Z177,Z177⟩,(R u21 Z1080 21),Z2031,Z3501⟩,⟨⟨Z504,Z4148,Z504,Z504⟩,(R Z1362 u25 25),Z2388,Z3821⟩,⟨(R Z670 u69 69),Z1595,Z2685,Z3939⟩,⟨Z815,(R Z1840 u44 44),(R u123 (R u121 Z3037 121) 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4027 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,(R u101 Z1895 101),Z3292⟩,⟨⟨Z331,(R Z4099 u62 62),Z331,Z331⟩,(R u85 Z1158 85),Z2061,Z3616⟩,⟨Z542,Z1503,Z2424,Z3884⟩,⟨Z747,(R Z1658 u92 92),Z2804,Z3960⟩⟩,⟨⟨⟨Z87,(R Z4044 u26 26),Z87,Z87⟩,Z972,(R u101 Z1941 101),Z3319⟩,⟨⟨Z404,(R (R Z4116 u42 42) u50 50),Z404,Z404⟩,Z1213,(R u123 Z2206 123),Z3663⟩,⟨Z564,Z1544,(R Z2485 u110 110),Z3908⟩,⟨Z780,Z1760,Z2855,Z3976⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z3388⟩,⟨⟨Z489,Z4134,Z489,Z489⟩,Z1230,Z2276,Z3760⟩,⟨Z618,Z1572,(R Z2619 u59 59),Z3926⟩,⟨Z797,Z1809,Z2899,Z3993⟩⟩,⟨⟨⟨Z181,Z4079,Z181,Z181⟩,(R u85 Z1106 85),Z2043,Z3519⟩,⟨⟨Z510,Z4153,Z510,Z510⟩,(R Z1366 u59 59),Z2394,Z3826⟩,⟨Z694,Z1600,(R Z2694 u124 124),(R Z3943 u20 20)⟩,⟨Z820,Z1845,(R u123 (R u121 Z3041 121) 123),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,Z825,Z1867,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z186,Z4084,Z186,Z186⟩,(R u85 Z1111 85),Z2048,Z3546⟩,⟨⟨Z517,Z4160,Z517,Z517⟩,(R u60 Z1401 60),Z2408,Z3858⟩,⟨Z703,(R Z1628 u64 64),(R u101 (R u85 Z2742 85) 101),Z3948⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4033 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,Z1905,Z3300⟩,⟨⟨Z343,Z4104,Z343,Z343⟩,(R u85 Z1169 85),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3632⟩,⟨Z547,Z1530,Z2435,Z3897⟩,⟨Z761,(R u101 (R u65 Z1698 65) 101),Z2814,Z3965⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,(R u37 Z1961 37),Z3327⟩,⟨⟨(R u1 Z417 1),(R (R Z4122 u42 42) u62 62),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,Z2253,Z3689⟩,⟨(R Z588 u44 44),Z1553,(R (R Z2588 u113 113) u122 122),Z3913⟩,⟨Z786,Z1773,Z2865,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4067,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1066 85),Z2022,Z3437⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R (R Z1339 u89 89) u122 122),Z2344,Z3787⟩,⟨Z656,Z1584,(R u60 Z2655 60),Z3931⟩,⟨Z808,Z1817,Z2906,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1878 37),Z3231⟩,⟨⟨Z287,(R Z4088 u50 50),Z287,Z287⟩,(R u21 Z1131 21),Z2053,Z3577⟩,⟨⟨Z521,(R Z4167 u62 62),Z521,Z521⟩,(R u21 Z1449 21),Z2413,Z3863⟩,⟨(R Z719 u110 110),Z1646,Z2792,Z3952⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4037 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z957 u20 20),(R u37 Z1911 37),Z3310⟩,⟨⟨Z363,Z4108,Z363,Z363⟩,Z1182,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3649⟩,⟨Z555,Z1537,(R (R Z2460 u44 44) u64 64),(R Z3901 u26 26)⟩,⟨Z771,Z1750,Z2839,Z3969⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4054 u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1034,(R u101 Z1985 101),Z3339⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4126,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1222,Z2260,Z3722⟩,⟨Z593,Z1559,(R Z2593 u122 122),Z3919⟩,⟨Z790,Z1785,(R Z2880 u64 64),Z3986⟩⟩,⟨⟨⟨Z174,(R Z4071 u50 50),Z174,Z174⟩,(R u85 (R Z1075 u69 69) 85),Z2028,Z3467⟩,⟨⟨Z501,(R Z4144 u50 50),Z501,Z501⟩,Z1347,Z2383,Z3816⟩,⟨(R Z666 u69 69),Z1588,Z2677,Z3935⟩,⟨Z812,Z1828,Z2910,(R Z4002 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u101 Z1891 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4094,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),Z2057,Z3602⟩,⟨Z532,(R u85 Z1487 85),Z2417,Z3880⟩,⟨(R Z723 u110 110),(R Z1655 u92 92),Z2797,Z3956⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4041 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u101 Z1935 101),(R Z3316 u124 124)⟩,⟨⟨Z401,Z4113,Z401,Z401⟩,Z1202,Z2203,Z3656⟩,⟨Z559,Z1541,(R Z2482 u110 110),Z3905⟩,⟨Z775,Z1755,Z2850,(R Z3973 u50 50)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u92 92),(R u101 Z1995 101),Z3353⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4131 u62 62),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,Z1226,(R Z2272 u124 124),Z3752⟩,⟨(R Z615 u92 92),Z1566,(R (R Z2615 u49 49) u59 59),(R Z3923 u26 26)⟩,⟨Z794,Z1798,(R Z2885 u64 64),Z3990⟩⟩,⟨⟨⟨Z178,Z4075,Z178,Z178⟩,(R u21 Z1085 21),Z2033,Z3505⟩,⟨⟨Z505,Z4149,Z505,Z505⟩,(R (R Z1363 u25 25) u59 59),Z2389,Z3823⟩,⟨Z671,Z1596,Z2686,Z3940⟩,⟨Z816,(R Z1842 u44 44),(R u123 (R u121 Z3038 121) 123),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4028 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z927,(R u101 Z1896 101),Z3293⟩,⟨⟨Z332,(R Z4100 u62 62),Z332,Z332⟩,(R u85 Z1159 85),Z2158,Z3617⟩,⟨Z543,Z1514,Z2426,Z3885⟩,⟨Z748,Z1659,Z2806,Z3961⟩⟩,⟨⟨⟨Z88,(R Z4045 u26 26),Z88,Z88⟩,Z979,(R Z1957 u110 110),Z3321⟩,⟨⟨Z405,(R Z4117 u42 42),Z405,Z405⟩,Z1214,(R u123 Z2215 123),Z3665⟩,⟨Z565,Z1545,Z2486,Z3909⟩,⟨Z781,Z1761,Z2856,Z3977⟩⟩,⟨⟨⟨Z150,(R Z4063 u62 62),Z150,Z150⟩,(R u85 Z1060 85),Z2009,Z3415⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,Z1232,(R u37 Z2278 37),Z3761⟩,⟨(R Z644 u5 5),Z1573,(R Z2643 u113 113),Z3927⟩,⟨Z804,Z1812,Z2900,Z3994⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,(R u85 Z1107 85),Z2044,Z3522⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,(R u123 Z1385 123),Z2395,Z3829⟩,⟨Z695,Z1601,Z2700,(R Z3944 u26 26)⟩,⟨Z821,Z1850,(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4017 u20 20) u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,Z827,Z1868,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z187,Z4085,Z187,Z187⟩,(R u85 Z1112 85),Z2050,Z3550⟩,⟨⟨Z518,Z4161,Z518,Z518⟩,(R u60 Z1404 60),Z2409,Z3860⟩,⟨Z709,(R Z1629 u64 64),Z2753,Z3949⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4034 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,(R u37 Z1907 37),Z3304⟩,⟨⟨Z344,Z4105,Z344,Z344⟩,(R u85 Z1170 85),(R (R Z2169 u110 110) u122 122),Z3635⟩,⟨Z550,Z1532,Z2437,Z3898⟩,⟨Z762,Z1712,Z2815,Z3966⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,(R u37 Z1969 37),Z3328⟩,⟨⟨(R u65 Z434 65),(R Z4123 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,Z2254,Z3716⟩,⟨(R Z589 u44 44),Z1554,(R (R Z2589 u113 113) u122 122),Z3914⟩,⟨Z787,Z1774,Z2866,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4068 u42 42),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1068 85),Z2023,Z3439⟩,⟨⟨Z498,(R Z4141 u50 50),Z498,Z498⟩,(R (R Z1340 u92 92) u122 122),(R Z2351 u42 42),Z3789⟩,⟨Z657,Z1585,(R u60 Z2664 60),(R Z3932 u50 50)⟩,⟨Z809,Z1818,Z2907,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4021 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z288,Z4089,Z288,Z288⟩,(R u21 Z1133 21),Z2054,Z3578⟩,⟨Z522,(R u21 Z1461 21),Z2414,Z3864⟩,⟨(R Z720 u110 110),Z1647,Z2793,(R Z3953 u50 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4038 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z959 u20 20),(R u37 Z1913 37),(R Z3311 u124 124)⟩,⟨⟨Z372,Z4109,Z372,Z372⟩,Z1191,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3651⟩,⟨Z556,Z1538,(R (R Z2461 u44 44) u64 64),Z3902⟩,⟨Z772,Z1752,Z2840,(R Z3970 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R u101 Z1986 101),Z3341⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1223,Z2262,Z3724⟩,⟨(R Z612 u92 92),Z1560,Z2594,Z3920⟩,⟨Z791,Z1788,(R Z2881 u64 64),Z3987⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,Z1076,Z2029,Z3498⟩,⟨⟨Z502,(R (R Z4146 u50 50) u62 62),Z502,Z502⟩,Z1349,Z2385,Z3817⟩,⟨(R Z668 u69 69),Z1589,Z2680,Z3936⟩,⟨Z813,Z1837,Z2911,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4025 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,(R u101 Z1892 101),Z3247⟩,⟨⟨Z300,Z4095,Z300,Z300⟩,(R u85 Z1156 85),Z2058,Z3613⟩,⟨Z539,(R (R Z1496 u89 89) u125 125),Z2418,Z3881⟩,⟨Z724,Z1656,Z2802,Z3957⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4042 u26 26) u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R u101 Z1937 101),Z3317⟩,⟨⟨Z402,(R Z4114 u42 42),Z402,Z402⟩,(R Z1203 u20 20),(R u123 Z2204 123),Z3658⟩,⟨Z560,Z1542,(R Z2483 u110 110),Z3906⟩,⟨Z777,Z1756,Z2852,Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u92 92),(R u101 Z1997 101),Z3359⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,Z1227,(R Z2273 u124 124),Z3756⟩,⟨(R Z616 u92 92),Z1569,(R (R Z2616 u49 49) u59 59),Z3924⟩,⟨Z795,Z1800,Z2888,Z3991⟩⟩,⟨⟨⟨Z179,(R Z4077 u62 62),Z179,Z179⟩,(R u85 Z1103 85),Z2034,Z3506⟩,⟨⟨Z506,Z4150,Z506,Z506⟩,(R (R Z1364 u25 25) u59 59),Z2390,Z3824⟩,⟨Z690,Z1598,Z2689,Z3941⟩,⟨Z817,(R Z1843 u44 44),(R u123 (R u121 Z3039 121) 123),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4029 u20 20),Z35,Z35⟩,Z929,(R u101 Z1898 101),Z3294⟩,⟨⟨Z333,Z4101,Z333,Z333⟩,(R u85 Z1166 85),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3618⟩,⟨Z544,(R (R Z1525 u26 26) u62 62),Z2428,Z3886⟩,⟨Z751,(R u37 (R u1 Z1666 1) 37),Z2811,Z3962⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4046 u26 26),(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,Z1958,Z3322⟩,⟨⟨Z406,(R Z4118 u42 42),Z406,Z406⟩,Z1215,(R Z2218 u105 105),Z3666⟩,⟨Z566,Z1546,(R Z2487 u110 110),(R Z3910 u50 50)⟩,⟨Z783,Z1765,Z2858,(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z152,Z4064,Z152,Z152⟩,(R u85 Z1062 85),Z2011,Z3417⟩,⟨⟨Z492,Z4136,Z492,Z492⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2317 101),Z3762⟩,⟨Z645,Z1580,Z2647,Z3928⟩,⟨Z805,Z1813,Z2901,(R Z3995 u42 42)⟩⟩,⟨⟨⟨Z183,(R Z4081 u42 42),Z183,Z183⟩,(R u85 Z1108 85),Z2045,Z3524⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,(R u123 Z1387 123),Z2399,Z3830⟩,⟨Z698,Z1606,(R u37 (R u21 Z2710 21) 37),Z3945⟩,⟨Z822,Z1860,Z3199,(R Z4013 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4018 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z829,Z1869,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2051,Z3572⟩,⟨⟨Z519,(R Z4163 u62 62),Z519,Z519⟩,(R u60 Z1413 60),Z2411,Z3861⟩,⟨Z714,(R Z1631 u64 64),(R (R Z2778 u50 50) u62 62),(R Z3950 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4035 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z954,(R u37 Z1908 37),Z3305⟩,⟨⟨(R Z349 u69 69),(R Z4106 u50 50),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),Z2170,Z3639⟩,⟨Z551,Z1533,Z2444,Z3899⟩,⟨Z764,(R (R Z1737 u42 42) u50 50),Z2829,Z3967⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1022,(R u37 Z1970 37),Z3333⟩,⟨⟨(R u65 Z437 65),Z4124,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,Z2256,Z3719⟩,⟨(R Z590 u44 44),Z1557,(R (R Z2591 u113 113) u122 122),Z3917⟩,⟨Z788,Z1775,Z2869,(R Z3984 u26 26)⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,(R u85 Z1069 85),Z2025,Z3447⟩,⟨⟨Z499,(R Z4142 u50 50),Z499,Z499⟩,Z1341,(R (R Z2354 u42 42) u62 62),Z3791⟩,⟨Z660,Z1586,Z2674,Z3933⟩,⟨Z810,Z1824,Z2908,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4022 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,(R u21 Z1140 21),Z2055,Z3579⟩,⟨Z528,(R u85 Z1475 85),Z2415,Z3866⟩,⟨(R Z721 u110 110),(R Z1653 u92 92),Z2794,Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4039 u26 26) u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,(R u101 Z1932 101),(R Z3313 u124 124)⟩,⟨⟨Z399,Z4110,Z399,Z399⟩,Z1196,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3652⟩,⟨Z557,Z1539,Z2467,Z3903⟩,⟨Z773,Z1753,Z2841,Z3971⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1037 u92 92),(R u101 Z1987 101),Z3351⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1224,Z2264,Z3742⟩,⟨Z613,Z1562,Z2601,Z3921⟩,⟨Z792,Z1791,(R Z2883 u64 64),Z3988⟩⟩,⟨⟨⟨Z176,Z4073,Z176,Z176⟩,(R u21 Z1078 21),Z2030,Z3500⟩,⟨⟨Z503,(R Z4147 u50 50),Z503,Z503⟩,Z1358,Z2387,Z3820⟩,⟨(R Z669 u69 69),Z1591,Z2683,(R Z3938 u62 62)⟩,⟨Z814,(R Z1839 u44 44),(R u123 (R u121 Z3036 121) 123),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4026 u20 20) u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u101 Z1894 101),(R Z3261 u125 125)⟩,⟨⟨(R Z323 u5 5),Z4096,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1157 85),Z2060,Z3614⟩,⟨Z541,Z1500,Z2421,Z3883⟩,⟨Z746,(R Z1657 u92 92),Z2803,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4043 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R u101 Z1938 101),Z3318⟩,⟨⟨Z403,(R Z4115 u42 42),Z403,Z403⟩,(R Z1205 u20 20),Z2205,Z3661⟩,⟨Z562,Z1543,(R Z2484 u110 110),(R Z3907 u42 42)⟩,⟨Z778,Z1758,Z2854,Z3975⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,(R Z1041 u92 92),(R u101 Z1998 101),Z3372⟩,⟨⟨Z488,(R Z4133 u50 50),Z488,Z488⟩,Z1228,(R Z2274 u124 124),Z3758⟩,⟨(R Z617 u92 92),Z1571,(R (R Z2618 u49 49) u59 59),Z3925⟩,⟨Z796,Z1801,Z2896,Z3992⟩⟩,⟨⟨⟨Z180,Z4078,Z180,Z180⟩,(R u85 Z1104 85),Z2042,Z3517⟩,⟨⟨Z507,(R Z4152 u62 62),Z507,Z507⟩,(R (R Z1365 u25 25) u59 59),Z2392,Z3825⟩,⟨Z692,Z1599,Z2692,Z3942⟩,⟨Z818,(R Z1844 u44 44),(R u123 (R u121 Z3040 121) 123),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4030 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,Z930,(R u101 Z1901 101),Z3298⟩,⟨⟨Z334,Z4102,Z334,Z334⟩,(R u85 Z1167 85),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3619⟩,⟨Z545,Z1527,Z2429,Z3895⟩,⟨Z754,(R u37 (R u1 Z1672 1) 37),Z2812,(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4048 u26 26) u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,(R u37 Z1959 37),Z3323⟩,⟨⟨(R u1 Z408 1),(R Z4119 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2250,Z3668⟩,⟨Z567,Z1547,Z2579,Z3911⟩,⟨Z784,Z1770,Z2859,Z3980⟩⟩,⟨⟨⟨Z156,Z4065,Z156,Z156⟩,(R u85 Z1064 85),Z2016,Z3432⟩,⟨⟨Z495,Z4137,Z495,Z495⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3763⟩,⟨Z647,Z1582,(R u60 Z2652 60),(R Z3929 u42 42)⟩,⟨Z806,Z1814,Z2902,(R Z3996 u42 42)⟩⟩,⟨⟨⟨Z184,(R Z4082 u42 42),Z184,Z184⟩,(R u85 Z1109 85),Z2046,Z3525⟩,⟨⟨Z515,(R Z4158 u62 62),Z515,Z515⟩,(R (R Z1388 u89 89) u92 92),Z2401,Z3832⟩,⟨Z700,Z1611,(R u37 (R u21 Z2716 21) 37),Z3946⟩,⟨Z823,Z1861,(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4014 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
