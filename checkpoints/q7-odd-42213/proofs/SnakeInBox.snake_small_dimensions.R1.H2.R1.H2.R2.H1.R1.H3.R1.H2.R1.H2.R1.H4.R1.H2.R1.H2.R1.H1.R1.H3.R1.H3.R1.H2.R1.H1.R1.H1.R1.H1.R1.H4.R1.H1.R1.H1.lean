import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2543340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 8117414157133615939724) (lf 13087604776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288604825) (lf 1540282755446259734)) (node (node (lf 79790579942186610048679940) (lf 3473717) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 123708011454609) (lf 136352864600136) (lf 123708011454609) (lf 123708011454609)) (lf 864796144299262110) (lf 69825498701911)) (node (node (lf 7674638256168252833928) (lf 3408241) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532077) (lf 44535120437257) (lf 893035)) (node (node (lf 118207768879239) (lf 86871887822876) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607919) (lf 16040714439) (lf 1859795))) (node (node (node (lf 4630585349) (lf 3293449) (lf 4630585349) (lf 4630585349)) (node (lf 122606352326799) (lf 116560312827956) (lf 122606352326799) (lf 122606352326799)) (lf 9224227824150620029082) (lf 16846151899)) (node (node (lf 110512261177481) (lf 3227975) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595545776) (lf 1008928926708908190)) (node (node (lf 29139004465171) (lf 3391869) (lf 29139004465171) (lf 29139004465171)) (lf 11879686285) (lf 647245) (lf 132507057627309)) (node (node (lf 1261025489527668744) (lf 10470015004) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482931) (lf 53331750363153) (lf 17181909176))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 35736342749201) (lf 12885778496) (lf 35736342749201) (lf 35736342749201)) (lf 103916399665309) (lf 53332555702301)) (node (node (lf 112710479093893) (lf 3293521) (lf 112710479093893) (lf 112710479093893)) (node (lf 127004935774343) (lf 16107044971) (lf 127004935774343) (lf 127004935774343)) (lf 117111747322053) (lf 1013431976714698912)) (node (node (lf 99516339626131) (lf 98965710602256) (lf 99516339626131) (lf 99516339626131)) (lf 4228243471) (lf 7315529805) (lf 110621361574202983892762670)) (node (node (lf 87421711769747) (lf 10604232734) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 132505178579089) (lf 141304224768189))) (node (node (node (lf 11208417415) (lf 3326247) (lf 11208417415) (lf 11208417415)) (node (lf 123705863954589) (lf 1597547) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 123709890928797)) (node (node (lf 927837190414786694) (lf 3375457) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716168335525) (lf 98531217785703672605851654) (lf 130857387704518)) (node (node (lf 7822230220957885309060) (lf 92369177608216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416622097) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 85837127537679366701088780) (lf 15033720928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 104465954128022) (lf 51132995510293) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 18144022454295) (lf 123156577386536) (lf 18144022454295) (lf 18144022454295)) (lf 9150449853405299277976) (lf 122060220809366)) (node (node (lf 110510650499207) (lf 3211583) (lf 110510650499207) (lf 110510650499207)) (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 1441187619047702576) (lf 69825498701855)) (node (node (lf 10134659219) (lf 3506545) (lf 10134659219) (lf 10134659219)) (lf 1532067) (lf 12101532526851584983048) (lf 1925347)) (node (node (lf 14429642899) (lf 98966515908636) (lf 14429642899) (lf 14429642899)) (lf 132503030833321) (lf 16040714383) (lf 1040505))) (node (node (node (lf 2483200005) (lf 3293453) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 12080472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 9224371956933029675162)) (node (node (lf 7379454317793297612932) (lf 3424585) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12148088997) (lf 126458870415456) (lf 12148088997) (lf 12148088997)) (lf 9445602263833815416992) (lf 53332690051105)) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 876635) (lf 139104127393965)) (node (node (lf 6789122479188201341064) (lf 98966650126366) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466515) (lf 101553901350691461298487312) (lf 16846119099))) (node (node (node (lf 4764803079) (lf 3277083) (lf 4764803079) (lf 4764803079)) (node (lf 53328528777241) (lf 138551351017536) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 68725718556701)) (node (node (lf 918828892453732493) (lf 3473749) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503515783) (lf 16912449643) (lf 15503515783) (lf 15503515783)) (lf 117111478853765) (lf 1153045214430625952)) (node (node (lf 117108525703317) (lf 117657408552976) (lf 117108525703317) (lf 117108525703317)) (lf 11879702671) (lf 5167947789) (lf 131407143362735)) (node (node (lf 120407060603027) (lf 12080930868) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 132506252353681) (lf 141304224653501))) (node (node (node (lf 1122313) (lf 3506473) (lf 1122313) (lf 1122313)) (node (lf 106113677910161) (lf 16644595832) (lf 106113677910161) (lf 106113677910161)) (lf 69823350956079) (lf 139103053717709)) (node (node (lf 44533509398537) (lf 3490145) (lf 44533509398537) (lf 44533509398537)) (lf 101716168319113) (lf 113812943986823) (lf 1071983720075411622)) (node (node (lf 17044108140551) (lf 13087473688) (lf 17044108140551) (lf 17044108140551)) (lf 35737416605713) (lf 6376005711) (lf 132507192107185)) (node (node (lf 103914654638235) (lf 1335403) (lf 103914654638235) (lf 103914654638235)) (lf 12953526453) (lf 186922681532436) (lf 141303956250817)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 34636696838159) (lf 131952670539816) (lf 34636696838159) (lf 34636696838159)) (lf 12819341499) (lf 1794139)) (node (node (lf 84122371432581) (lf 3408193) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368227) (lf 131955623329876) (lf 1368227) (lf 1368227)) (lf 106115691421857) (lf 123710025195735)) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (lf 4094042157) (lf 110514274869385) (lf 68727060930605)) (node (node (lf 14429642887) (lf 116558702215196) (lf 14429642887) (lf 14429642887)) (lf 106114751733905) (lf 62127843434569) (lf 1040471))) (node (node (node (lf 10000343173) (lf 3178773) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 53332555816989)) (node (node (lf 9887797121270329483268) (lf 3162443) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148056197) (lf 136354475212896) (lf 12148056197) (lf 12148056197)) (lf 1630403) (lf 1585320401457348640)) (node (node (lf 29139004465157) (lf 3408255) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 1794253) (lf 62129856897103)) (node (node (lf 828750302635278472) (lf 116558836432926) (lf 828750302635278472) (lf 828750302635278472)) (lf 169328817643556) (lf 132506252353743) (lf 208915598770268))) (node (node (node (lf 4765048839) (lf 3490077) (lf 4765048839) (lf 4765048839)) (node (lf 35736342700049) (lf 14227767363) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472861) (lf 123709890978005)) (node (node (lf 25840603766799) (lf 3359067) (lf 25840603766799) (lf 25840603766799)) (node (lf 57727649128485) (lf 136355548954736) (lf 57727649128485) (lf 57727649128485)) (lf 13758931077) (lf 15839543460)) (node (node (lf 117108525670533) (lf 131951059927056) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 14832771277) (lf 1076488969238724782)) (node (node (lf 981871590655615122) (lf 1597603) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416606359) (lf 14430150867) (lf 1153060609606779068))) (node (node (node (lf 40134925950983) (lf 3244331) (lf 40134925950983) (lf 40134925950983)) (node (lf 106113677893785) (lf 1597566) (lf 106113677893785) (lf 106113677893785)) (lf 11732696719070832476190) (lf 9298167940976811344076)) (node (node (lf 97316511015053) (lf 3178861) (lf 97316511015053) (lf 97316511015053)) (lf 828755251310133384) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 10256777031044682629126) (lf 123155503644696) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 62125695639569) (lf 7449862223) (lf 1153054011731837104)) (node (node (lf 103914386186381) (lf 16643981347) (lf 103914386186381) (lf 103914386186381)) (lf 12953526425) (lf 121510330671253) (lf 1157563659344281792)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 86441664369572614550798350) (lf 105565196386356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819325083) (lf 14967087323)) (node (node (lf 110511187370117) (lf 3522881) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (lf 106115557105825) (lf 123710025097375)) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3020201997) (lf 936859236700815496) (lf 16175177933)) (node (node (lf 10330320810210796666888) (lf 10469859356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7084346957107568115856) (lf 62127843418185) (lf 2097401))) (node (node (node (lf 11074117765) (lf 3293463) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 116561118134336) (lf 53328528793629) (lf 53328528793629)) (lf 68723570810909) (lf 53332555767885)) (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745435815) (lf 131956831289446) (lf 11745435815) (lf 11745435815)) (lf 46734412161093) (lf 123710025212065)) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719375) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 50029859676187) (lf 10604077086) (lf 50029859676187) (lf 50029859676187)) (lf 1387141674136010772) (lf 132505178579145) (lf 1711436585126035516))) (node (node (node (lf 13355786375) (lf 3293473) (lf 13355786375) (lf 13355786375)) (node (lf 87046201075363972919820304) (lf 15033983072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905906333) (lf 121510733455517)) (node (node (lf 113810124972175) (lf 3293533) (lf 113810124972175) (lf 113810124972175)) (node (lf 10920940892388331929636) (lf 16644030584) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 47834058006599) (lf 1892455)) (node (node (lf 7822122132367603810436) (lf 85772107743256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715618958) (lf 15906480325) (lf 62129722499121)) (node (node (lf 1286173) (lf 14228414548) (lf 1286173) (lf 1286173)) (lf 12819259543) (lf 14430134419) (lf 1720444884026638398))) (node (node (node (lf 22541666230281) (lf 3178801) (lf 22541666230281) (lf 22541666230281)) (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (lf 12953575583) (lf 53332690034775)) (node (node (lf 7674566190327676371080) (lf 3285391) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483375) (lf 8486430125394151096454) (lf 66528037642281)) (node (node (lf 87421443301511) (lf 131951596797976) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783081) (lf 14966989007) (lf 1153054011597390000)) (node (node (lf 121506572181645) (lf 1032227) (lf 121506572181645) (lf 121506572181645)) (lf 16711622809) (lf 990909030104334484) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 8117414155484147122316) (lf 109962437656616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184553) (lf 122609976631495)) (node (node (lf 79791760605864921497911300) (lf 3506485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7084274890716363292816) (lf 138551887888456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1581121) (lf 53332690001951)) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (lf 1925293) (lf 57729259970569) (lf 909419)) (node (node (lf 14429659287) (lf 10469269532) (lf 14429659287) (lf 14429659287)) (lf 132503030849681) (lf 13893165199) (lf 1859763))) (node (node (node (lf 1409392645) (lf 3326217) (lf 1409392645) (lf 1409392645)) (node (lf 122608365592719) (lf 117659824472116) (lf 122608365592719) (lf 122608365592719)) (lf 1548349) (lf 14967070875)) (node (node (lf 110512261243017) (lf 3293511) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119098552453) (lf 136353804124246) (lf 95119098552453) (lf 95119098552453)) (lf 9445602264933595545760) (lf 1004422578034032798)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 876621) (lf 16980484301)) (node (node (lf 101715631349911) (lf 10603487262) (lf 101715631349911) (lf 101715631349911)) (lf 12550840499) (lf 62127843385361) (lf 17181909176))) (node (node (node (lf 7231862348606289805445) (lf 3473689) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293663) (lf 15772155968) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021045) (lf 68725987057693)) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745419399) (lf 16108052592) (lf 11745419399) (lf 11745419399)) (lf 13758963909) (lf 1153045214564941984)) (node (node (lf 117108525670547) (lf 105562780467216) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 5436448781) (lf 132507192058063)) (node (node (lf 102815008792731) (lf 11274616867) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 132506252353737) (lf 139105067180253))) (node (node (node (lf 13355901063) (lf 3408169) (lf 13355901063) (lf 13355901063)) (node (lf 88521357598865) (lf 16107044931) (lf 88521357598865) (lf 88521357598865)) (lf 35738356244511) (lf 139103322218701)) (node (node (lf 927837191354310790) (lf 3408225) (lf 927837191354310790) (lf 927837191354310790)) (lf 92919941079177) (lf 98531217821735768159698950) (lf 130857387704486)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 8707854109071898083468) (lf 13577312604388730732592)) (node (node (lf 85837127663781805736280084) (lf 15435874339) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101167016493206) (lf 186923151433796) (lf 141304224686273)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 34636831121431) (lf 126455112319016) (lf 34636831121431) (lf 34636831121431)) (lf 1531963) (lf 118211594469526)) (node (node (lf 92919001325703) (lf 3277119) (lf 92919001325703) (lf 92919001325703)) (node (lf 303139) (lf 126458065109076) (lf 303139) (lf 303139)) (lf 1441187619047702560) (lf 69825364353055)) (node (node (lf 10403094675) (lf 3539313) (lf 10403094675) (lf 10403094675)) (lf 1053944579064430754) (lf 12101532530700077023240) (lf 2056427)) (node (node (lf 10671546503) (lf 105563585773596) (lf 10671546503) (lf 10671546503)) (lf 106114751766673) (lf 8781650092566125265038) (lf 991335))) (node (node (node (lf 4630683653) (lf 3326221) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843104910) (lf 15772057652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221977645) (lf 1810525)) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 11342749829) (lf 15033262176) (lf 11342749829) (lf 11342749829)) (lf 565315) (lf 53332689952801)) (node (node (lf 29138736029701) (lf 3539325) (lf 29138736029701) (lf 29138736029701)) (lf 12684992653) (lf 12175328519692063703106) (lf 9298240007368015970476)) (node (node (lf 720660063086346376) (lf 105563719991326) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824083) (lf 123709085573321) (lf 1135045110511911098))) (node (node (node (lf 1543626759) (lf 3326235) (lf 1543626759) (lf 1543626759)) (node (lf 35736342732817) (lf 12885934144) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472885) (lf 68725718491165)) (node (node (lf 918828892453707908) (lf 3490133) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486285992611741450374) (lf 16913358972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13490495621) (lf 1892579)) (node (node (lf 117108257235077) (lf 123154966773776) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 7315628109) (lf 1080995317913796814)) (node (node (lf 120409073885339) (lf 12885426211) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 8855446076609906966728) (lf 139104127525053))) (node (node (node (lf 13745036271623) (lf 3522857) (lf 13745036271623) (lf 13745036271623)) (node (lf 123705863954577) (lf 16912449603) (lf 123705863954577) (lf 123705863954577)) (lf 69823350956063) (lf 121510330736797)) (node (node (lf 82209907356971112272592904) (lf 3514795) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 6789194545579406164104) (lf 127008023060679) (lf 66528037642343)) (node (node (lf 47830836387863) (lf 109961363914776) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446957) (lf 7449747535) (lf 141303419347153)) (node (node (lf 121506840682651) (lf 1925283) (lf 121506840682651) (lf 121506840682651)) (lf 12416622761) (lf 1531274456545656852) (lf 141303956119745)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 52228882882575) (lf 136350717116456) (lf 52228882882575) (lf 52228882882575)) (lf 12685107355) (lf 6376104027)) (node (node (lf 92918464454789) (lf 3440961) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466531) (lf 136353669906516) (lf 1466531) (lf 1466531)) (lf 141300197744801) (lf 123710025195679)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (lf 3288702989) (lf 114912455614601) (lf 13429734148749316948012)) (node (node (lf 1253401) (lf 117658213859356) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 62128917192783) (lf 843863))) (node (node (node (lf 11074084997) (lf 3277077) (lf 11074084997) (lf 11074084997)) (node (lf 18144022470681) (lf 12080627764) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311901) (lf 68725718605909)) (node (node (lf 9887797121271134789636) (lf 3195211) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 6641602578041397330052) (lf 138553498501216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1728707) (lf 12986944728738600452128)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 1695939) (lf 62129856897071)) (node (node (lf 828750302635262088) (lf 117658348077086) (lf 828750302635262088) (lf 828750302635262088)) (lf 169328817643540) (lf 123709085573265) (lf 208915598770236))) (node (node (node (lf 9597689991) (lf 3522845) (lf 9597689991) (lf 9597689991)) (node (lf 53328528744465) (lf 14228676692) (lf 53328528744465) (lf 53328528744465)) (lf 103915996946589) (lf 139103322218715)) (node (node (lf 87420906365063) (lf 3391835) (lf 87420906365063) (lf 87420906365063)) (node (lf 57727112224777) (lf 138554572243056) (lf 57727112224777) (lf 57727112224777)) (lf 14295801989) (lf 15168209060)) (node (node (lf 117110136348821) (lf 136349106503696) (lf 117110136348821) (lf 117110136348821)) (lf 12819226767) (lf 15906513101) (lf 1974385)) (node (node (lf 981886983952629915) (lf 13422362659) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819308711) (lf 14698586323) (lf 1139548160517701820))) (node (node (node (lf 13745036271621) (lf 3260715) (lf 13745036271621) (lf 13745036271621)) (node (lf 123705863938201) (lf 116561655005256) (lf 123705863938201) (lf 123705863938201)) (lf 12953575611) (lf 8265136760400524181660)) (node (node (lf 114910844559503) (lf 3244397) (lf 114910844559503) (lf 114910844559503)) (lf 828759099802173576) (lf 118211393151111) (lf 66527500754985)) (node (node (lf 87421443301523) (lf 126454038577176) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446929) (lf 7449731087) (lf 1085498367919390896)) (node (node (lf 103914654638229) (lf 16644333688) (lf 103914654638229) (lf 103914654638229)) (lf 16711688377) (lf 120960574963908) (lf 1157563659344150720)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 86441664369572614550765582) (lf 12080144436) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16845889723) (lf 16846135515)) (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (node (lf 29139809902597) (lf 126458199326806) (lf 29139809902597) (lf 29139809902597)) (lf 141300197695665) (lf 122610245099679)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 7315365933) (lf 110514207752328) (lf 16175177901)) (node (node (lf 1261025489527685140) (lf 131951865233436) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8855301943827497320616) (lf 62128917192781) (lf 17181909176))) (node (node (node (lf 13221601413) (lf 3326231) (lf 13221601413) (lf 13221601413)) (node (lf 18144022437905) (lf 117660629778496) (lf 18144022437905) (lf 18144022437905)) (lf 106115557187765) (lf 68725987057749)) (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 46734143692805) (lf 123710025113761)) (node (node (lf 86321931657363) (lf 83572547584016) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 1679437) (lf 69826438291503)) (node (node (lf 50031738724379) (lf 131951999451166) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 114912724066449) (lf 1711436585126035516))) (node (node (node (lf 10134610055) (lf 3227941) (lf 10134610055) (lf 10134610055)) (node (lf 88521357631641) (lf 15435874371) (lf 88521357631641) (lf 88521357631641)) (lf 7084401006900703232156) (lf 139103053766813)) (node (node (lf 96217938911367) (lf 3342685) (lf 96217938911367) (lf 96217938911367)) (node (lf 10920940888539839889416) (lf 16912466044) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 7822230220957885309074) (lf 86871619387416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1450033) (lf 13758931085) (lf 13577312605488510992464)) (node (node (lf 51129237069845) (lf 14362001443) (lf 51129237069845) (lf 51129237069845)) (lf 12013854871) (lf 14698569875) (lf 141304224751857))) (node (node (node (lf 40133852274697) (lf 3211569) (lf 40133852274697) (lf 40133852274697)) (node (lf 106113677861009) (lf 13422649416) (lf 106113677861009) (lf 106113677861009)) (lf 106115691307167) (lf 69825498701915)) (node (node (lf 7674638247921714299016) (lf 3309935) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 876591) (lf 8486466157489704943750) (lf 62129453998121)) (node (node (lf 10671562903) (lf 136349643374616) (lf 10671562903) (lf 10671562903)) (lf 97318524493969) (lf 16040730831) (lf 2056419)) (node (node (lf 6936696433977169445004) (lf 1335422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184565) (lf 120960574849172) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8117414157133615890572) (lf 116559507521576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184537) (lf 122609976533143)) (node (node (lf 84122371432583) (lf 3522869) (lf 84122371432583) (lf 84122371432583)) (node (lf 8264866511433774596240) (lf 13422805064) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221944865) (lf 69825498701903)) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (lf 1433763) (lf 12101532530700077023300) (lf 1941739)) (node (node (lf 10671546515) (lf 10940022812) (lf 10671546515) (lf 10671546515)) (lf 106114751766697) (lf 16040845519) (lf 1728691))) (node (node (node (lf 2483134469) (lf 3178765) (lf 2483134469) (lf 2483134469)) (node (lf 7010483411371519295630) (lf 123157382692916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738222026805) (lf 14698569883)) (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611218085) (lf 138552827412566) (lf 11611218085) (lf 11611218085)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 15944596496389) (lf 3441021) (lf 15944596496389) (lf 15944596496389)) (lf 12684992677) (lf 745551) (lf 16980484269)) (node (node (lf 101715631349909) (lf 10940039198) (lf 101715631349909) (lf 101715631349909)) (lf 12148170899) (lf 62128917192721) (lf 16980599003))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 18143888220177) (lf 131954281152576) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021021) (lf 68725718556749)) (node (node (lf 774704907479523460) (lf 3391829) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503581351) (lf 16643981419) (lf 15503581351) (lf 15503581351)) (lf 112713432342661) (lf 9445746397716005126304)) (node (node (lf 117110136283283) (lf 109960827043856) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 6241755205) (lf 132507192058031)) (node (node (lf 120407194837147) (lf 11275624488) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 123709085524113) (lf 139105067180221))) (node (node (node (lf 13356032135) (lf 3424553) (lf 13356032135) (lf 13356032135)) (node (lf 106113677910169) (lf 16107724912) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 123709890863261)) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (lf 101716705222823) (lf 118211393167559) (lf 127008761233574)) (node (node (lf 17044108140563) (lf 105563317338136) (lf 17044108140563) (lf 17044108140563)) (lf 35737416605737) (lf 1695823) (lf 141303419363565)) (node (node (lf 85837127663781805736230924) (lf 15436374118) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 104465954029718) (lf 1531274456545656852) (lf 141304224555201)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 52229017165847) (lf 11275165736) (lf 52229017165847) (lf 52229017165847)) (lf 4228341787) (lf 122060220711062)) (node (node (lf 110511187370119) (lf 3350935) (lf 110511187370119) (lf 110511187370119)) (node (lf 319523) (lf 14227955796) (lf 319523) (lf 319523)) (lf 1441187619047604256) (lf 105784551419033653416149022)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 1417261) (lf 12101532530700077006856) (lf 1941613)) (node (node (lf 118208171532423) (lf 13087506460) (lf 118208171532423) (lf 118208171532423)) (lf 132504104607917) (lf 1712209) (lf 991319))) (node (node (node (lf 4630814725) (lf 3457297) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140627843072142) (lf 131953475846196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977629) (lf 53332555817045)) (node (node (lf 15944059559941) (lf 3490121) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148121765) (lf 15772418144) (lf 12148121765) (lf 12148121765)) (lf 581699) (lf 1585320401457348688)) (node (node (lf 46730922074117) (lf 3359103) (lf 46730922074117) (lf 46730922074117)) (lf 15906349229) (lf 1695949) (lf 1957999)) (node (node (lf 828750302635278484) (lf 13087522846) (lf 828750302635278484) (lf 828750302635278484)) (lf 1482805) (lf 132505178595529) (lf 2072701))) (node (node (node (lf 2617434119) (lf 3391773) (lf 2617434119) (lf 2617434119)) (node (lf 53328528777233) (lf 13422362691) (lf 53328528777233) (lf 53328528777233)) (lf 106115557073053) (lf 105181121531399715726917660)) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 1384489) (lf 1032299) (lf 1384489) (lf 1384489)) (lf 14295867589) (lf 15906660549)) (node (node (lf 117110136316053) (lf 126453501706256) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 7315496973) (lf 1080995317913796782)) (node (node (lf 102815008776339) (lf 12886237248) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 8855378520966094717072) (lf 1153060609606910172))) (node (node (node (lf 22541666164743) (lf 3162411) (lf 22541666164743) (lf 22541666164743)) (node (lf 123708011454623) (lf 16913031292) (lf 123708011454623) (lf 123708011454623)) (lf 69823216607263) (lf 139103053717661)) (node (node (lf 82209907429036952849072136) (lf 3539297) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 828759099802173604) (lf 118210990497927) (lf 62129454243913)) (node (node (lf 47830433718279) (lf 116558433779736) (lf 47830433718279) (lf 47830433718279)) (lf 35737416572945) (lf 5436465167) (lf 141303419347121)) (node (node (lf 103914386186389) (lf 16107044899) (lf 103914386186389) (lf 103914386186389)) (lf 16711622837) (lf 1531274456545656852) (lf 141303419248833)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 52231030431767) (lf 138549740404776) (lf 52231030431767) (lf 52231030431767)) (lf 16845873339) (lf 6241869851)) (node (node (lf 110510650499205) (lf 3473729) (lf 110510650499205) (lf 110510650499205)) (node (lf 1859747) (lf 138552693194836) (lf 1859747) (lf 1859747)) (lf 106115557171361) (lf 123710025162959)) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (lf 7315267629) (lf 114362699792580) (lf 13429788191944845393964)) (node (node (lf 18143619751945) (lf 123155772080156) (lf 18143619751945) (lf 18143619751945)) (lf 132503030800529) (lf 53331750412305) (lf 2039929))) (node (node (node (lf 13221568645) (lf 3211543) (lf 13221568645) (lf 13221568645)) (node (lf 18144022470673) (lf 13087801408) (lf 18144022470673) (lf 18144022470673)) (lf 33538661785629) (lf 51133398294557)) (node (node (lf 86321394720901) (lf 3244363) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368103) (lf 15033417824) (lf 1368103) (lf 1368103)) (lf 1859779) (lf 1585320401457250336)) (node (node (lf 46732801122309) (lf 3473791) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 1794255) (lf 69826572574799)) (node (node (lf 17044376608787) (lf 123155906297886) (lf 17044376608787) (lf 17044376608787)) (lf 169328347742228) (lf 132505178595473) (lf 208915598639164))) (node (node (node (lf 10134560903) (lf 3359007) (lf 10134560903) (lf 10134560903)) (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971885) (lf 123709890977949)) (node (node (lf 96216999387271) (lf 3178845) (lf 96216999387271) (lf 96216999387271)) (node (lf 57727649128457) (lf 16107159664) (lf 57727649128457) (lf 57727649128457)) (lf 7822338331541218279556) (lf 129757540286628)) (node (node (lf 117110136283269) (lf 138548129792016) (lf 117110136283269) (lf 117110136283269)) (lf 16040583343) (lf 14027432077) (lf 62129856946281)) (node (node (lf 981886983818403986) (lf 13423108168) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416508055) (lf 14295916691) (lf 1153060608667254972))) (node (node (node (lf 22541666164741) (lf 3309867) (lf 22541666164741) (lf 22541666164741)) (node (lf 106113677893777) (lf 117661166649416) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405471) (lf 9298167940976811278492)) (node (node (lf 97317584773261) (lf 3309933) (lf 97317584773261) (lf 97317584773261)) (lf 828759099802157192) (lf 127008023044231) (lf 57731273269289)) (node (node (lf 10268893331) (lf 10201423896) (lf 10268893331) (lf 10268893331)) (lf 91882494582086001678942224) (lf 100949364644900102929432590) (lf 9445818464107209818288)) (node (node (lf 121506840682645) (lf 16912449571) (lf 121506840682645) (lf 121506840682645)) (lf 12416524441) (lf 120960574963860) (lf 1157563658807279808)))) (node (node (node (node (lf 872488965) (lf 3178761) (lf 872488965) (lf 872488965)) (node (lf 88521357615255) (lf 13087703092) (lf 88521357615255) (lf 88521357615255)) (lf 12550824091) (lf 14832853147)) (node (node (lf 92919001391241) (lf 3178821) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140078338053) (lf 14362173526) (lf 29140078338053) (lf 29140078338053)) (lf 141300197695649) (lf 122609976598687)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 114362699792520) (lf 139104396091597)) (node (node (lf 1261021641035644936) (lf 136349911810076) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8855234388183685070992) (lf 53331750395921) (lf 17181909176))) (node (node (node (lf 11074183301) (lf 3375385) (lf 11074183301) (lf 11074183301)) (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 53332555767837)) (node (node (lf 112711552868493) (lf 3359055) (lf 112711552868493) (lf 112711552868493)) (node (lf 11342766215) (lf 138553901154406) (lf 11342766215) (lf 11342766215)) (lf 11953832472922519257092) (lf 141302345490593)) (node (node (lf 99516071190675) (lf 86871082516496) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 5436448837) (lf 69826438094895)) (node (node (lf 10404369013426366930962) (lf 136350046027806) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 99517816152213) (lf 132506252353741) (lf 141304224768237))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (node (lf 88521357631633) (lf 15436636262) (lf 88521357631633) (lf 88521357631633)) (lf 9298023808194401697964) (lf 123709890928845)) (node (node (lf 113810124955783) (lf 3211615) (lf 113810124955783) (lf 113810124955783)) (lf 10920940892388331929608) (lf 47833655336967) (lf 127008828350631)) (node (node (lf 7822230218758660702340) (lf 10200834072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737416622121) (lf 15906611405) (lf 13577312605488510992432)) (node (node (lf 33537050976269) (lf 14362632278) (lf 33537050976269) (lf 33537050976269)) (lf 12819161239) (lf 8043744303020015894674) (lf 141304224751841))) (node (node (node (lf 40134926016521) (lf 3391797) (lf 40134926016521) (lf 40134926016521)) (node (lf 123705863905425) (lf 15772221512) (lf 123705863905425) (lf 123705863905425)) (lf 12819325087) (lf 53332690034719)) (node (node (lf 7674638256168252850316) (lf 3342703) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 10994736881380318609442) (lf 1646665) (lf 66527500509225)) (node (node (lf 118208171548823) (lf 138548666662936) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 14027448463) (lf 2056403)) (node (node (lf 8117288054694580748428) (lf 98967321215016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614280873) (lf 1761367) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3260675) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 122060220809414)) (node (node (lf 92918464454791) (lf 3391803) (lf 92918464454791) (lf 92918464454791)) (node (lf 8265006124671490523280) (lf 117661971955796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11806208975238779502624) (lf 53332689936415)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (lf 1532079) (lf 12101424440460528091144) (lf 1958123)) (node (node (lf 118208171532435) (lf 92369446043676) (lf 118208171532435) (lf 118208171532435)) (lf 97318390276241) (lf 14966972559) (lf 137454121795762))) (node (node (node (lf 4630618117) (lf 3244301) (lf 4630618117) (lf 4630618117)) (node (lf 8191075032088930599054) (lf 126455917625396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311931) (lf 16846119067)) (node (node (lf 7379454313395251101828) (lf 3408201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517145063557) (lf 14362329174) (lf 99517145063557) (lf 99517145063557)) (lf 9445602264933327044768) (lf 53332690051153)) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (lf 11611185293) (lf 876623) (lf 15906480301)) (node (node (lf 101715094446217) (lf 92369580261406) (lf 101715094446217) (lf 101715094446217)) (lf 1532083) (lf 101553901283135817486237712) (lf 16980598971))) (node (node (node (lf 1543577607) (lf 3522841) (lf 1543577607) (lf 1543577607)) (node (lf 35736342732825) (lf 136352327729216) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138605) (lf 51132995575837)) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127005338427527) (lf 16644923512) (lf 127005338427527) (lf 127005338427527)) (lf 14295834821) (lf 1153045214564843680)) (node (node (lf 86321931657349) (lf 116557896908816) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 7315497029) (lf 132507191861423)) (node (node (lf 102814874558611) (lf 12080021539) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 132505178546321) (lf 141304224653533))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863954585) (lf 16643981379) (lf 123705863954585) (lf 123705863954585)) (lf 35738356146207) (lf 139103322218653)) (node (node (lf 26939175837705) (lf 3473761) (lf 26939175837705) (lf 26939175837705)) (lf 101716168335497) (lf 127007486189767) (lf 130857387475110)) (node (node (lf 47830433718291) (lf 10201096216) (lf 47830433718291) (lf 47830433718291)) (lf 62125695672361) (lf 5436465223) (lf 132507192107217)) (node (node (lf 88521223397525) (lf 1925155) (lf 88521223397525) (lf 88521223397525)) (lf 104465551376534) (lf 186923151433748) (lf 141303956250849)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 34636696870935) (lf 15771959336) (lf 34636696870935) (lf 34636696870935)) (lf 1414164371881811994) (lf 999917328870719638)) (node (node (lf 110512261111943) (lf 3375425) (lf 110512261111943) (lf 110512261111943)) (node (lf 1351843) (lf 15772319828) (lf 1351843) (lf 1351843)) (lf 1441187618913386528) (lf 105785658223678075989245982)) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (lf 3288703013) (lf 114912455614661) (lf 68727060930637)) (node (node (lf 14429708439) (lf 109961632350236) (lf 14429708439) (lf 14429708439)) (lf 132503030833297) (lf 53331750412361) (lf 1040487))) (node (node (node (lf 9463472261) (lf 3522833) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 136351522422836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723839311925) (lf 68725987057755)) (node (node (lf 42333143965709) (lf 3539273) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185285) (lf 131956428636256) (lf 11611185285) (lf 11611185285)) (lf 1614019) (lf 12986944728738600452128)) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (lf 15906218125) (lf 1679555) (lf 69826572574823)) (node (node (lf 828746454143238280) (lf 109961766567966) (lf 828746454143238280) (lf 828746454143238280)) (lf 33538661720085) (lf 114912858284177) (lf 68726792364093))) (node (node (node (lf 4764917767) (lf 3440925) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293661) (lf 13423370312) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 105181121517887267174711324)) (node (node (lf 17043571204103) (lf 3359063) (lf 17043571204103) (lf 17043571204103)) (node (lf 26940786647049) (lf 1925246) (lf 26940786647049) (lf 26940786647049)) (lf 117111747289221) (lf 15839543492)) (node (node (lf 99516339626117) (lf 9664552976) (lf 99516339626117) (lf 99516339626117)) (lf 11745419407) (lf 14027432133) (lf 1080995317913600174)) (node (node (lf 837756402579759250) (lf 1597475) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606375) (lf 8855446076609906966672) (lf 1153060609606910140))) (node (node (node (lf 40133852209159) (lf 3195179) (lf 40133852209159) (lf 40133852209159)) (node (lf 88521223381137) (lf 1032259) (lf 88521223381137) (lf 88521223381137)) (lf 11732417495893935505438) (lf 139103053652125)) (node (node (lf 82209907429036952849055752) (lf 3342697) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 792726454291169416) (lf 127007083520135) (lf 62129454243881)) (node (node (lf 10256777027746147745798) (lf 117657945423896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 62126769446953) (lf 6375989319) (lf 1153054011731837136)) (node (node (lf 121506572230805) (lf 16107462768) (lf 121506572230805) (lf 121506572230805)) (lf 12953526441) (lf 117112149942421) (lf 1157563659344281824)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 86441664369572614550798358) (lf 11275321384) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325107) (lf 1558297154291458074)) (node (node (lf 92919001325701) (lf 3506497) (lf 92919001325701) (lf 92919001325701)) (node (lf 1351717) (lf 14228111444) (lf 1351717) (lf 1351717)) (lf 141300197728441) (lf 123710025162911)) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (lf 4094009381) (lf 936859236700815496) (lf 16980517101)) (node (node (lf 10330320810210796666888) (lf 126454307012636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132504104607889) (lf 53331750395977) (lf 25233924200))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 35736342749213) (lf 109964048269376) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810925) (lf 68725718605853)) (node (node (lf 95117487743109) (lf 3260747) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144907794593103878) (lf 15435915366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 1794243) (lf 69826572574767)) (node (node (lf 32437673631771) (lf 126454441230366) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136010772) (lf 123709085556937) (lf 1711436585126035516))) (node (node (node (lf 11208302727) (lf 3522847) (lf 11208302727) (lf 11208302727)) (node (lf 53330676293649) (lf 14362894422) (lf 53330676293649) (lf 53330676293649)) (lf 139100905971869) (lf 139103053766869)) (node (node (lf 96217938927759) (lf 3277149) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920688686960707141640) (lf 138555109113976) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630279) (lf 15839297700)) (node (node (lf 6641530511650192507012) (lf 9664708624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452239) (lf 14832738501) (lf 62129856946225)) (node (node (lf 981886983952621714) (lf 14227767331) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819259559) (lf 14698602707) (lf 69826438225983))) (node (node (node (lf 40133852209157) (lf 3326251) (lf 40133852209157) (lf 40133852209157)) (node (lf 123705863938193) (lf 123158724870216) (lf 123705863938193) (lf 123705863938193)) (lf 12953575599) (lf 1826911)) (node (node (lf 6493974569610265067656) (lf 3211631) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 385069) (lf 7896134315035445444742) (lf 66528037642313)) (node (node (lf 118207768879251) (lf 15771828248) (lf 118207768879251) (lf 118207768879251)) (lf 91882494649641645491191824) (lf 14027448519) (lf 1153054011731607728)) (node (node (lf 121506840682637) (lf 16912769148) (lf 121506840682637) (lf 121506840682637)) (lf 16711622825) (lf 117112082825364) (lf 1157561459784024256)))) (node (node (node (node (lf 1409359877) (lf 3211529) (lf 1409359877) (lf 1409359877)) (node (lf 105014166282395) (lf 109963242962996) (lf 105014166282395) (lf 105014166282395)) (lf 16845856923) (lf 14967070931)) (node (node (lf 110511187435657) (lf 3227973) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773096719422698307588) (lf 15772336214) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7121298999747529801888) (lf 1008928926708973774)) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 114362699776136) (lf 139104396091565)) (node (node (lf 1261025489527685128) (lf 138548935098396) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8855301943827497320592) (lf 62128917192777) (lf 2039992))) (node (node (node (lf 13221666949) (lf 3408153) (lf 13221666949) (lf 13221666949)) (node (lf 53328528793625) (lf 126456722931776) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 68725987057741)) (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503532199) (lf 15436071014) (lf 15503532199) (lf 15503532199)) (lf 11953868503918561476612) (lf 1153045214564942032)) (node (node (lf 117108257235091) (lf 92368640737296) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 6241787981) (lf 110620845065368920025317422)) (node (node (lf 10404369013426501148690) (lf 138549069316126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916265447589) (lf 123709085556881) (lf 141304224768221))) (node (node (node (lf 13355835527) (lf 3227943) (lf 13355835527) (lf 13355835527)) (node (lf 106113677910173) (lf 876611) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 139103322218709)) (node (node (lf 927828394321764486) (lf 3318163) (lf 927828394321764486) (lf 927828394321764486)) (lf 10920940892388331913224) (lf 47834057990151) (lf 131407143297191)) (node (node (lf 7822230220957683957892) (lf 10939990040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695688745) (lf 14832738445) (lf 13577312605488510795824)) (node (node (lf 51131384569869) (lf 15033172003) (lf 51131384569869) (lf 51131384569869)) (lf 104465954128038) (lf 1744981) (lf 141304224751809))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 123708011454617) (lf 131954818023496) (lf 123708011454617) (lf 123708011454617)) (lf 12819226783) (lf 53332690001999)) (node (node (lf 7674638256168252850312) (lf 3375473) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433773) (lf 44535120453701) (lf 108807751488355205487591464)) (node (node (lf 10268893319) (lf 10201579544) (lf 10268893319) (lf 10268893319)) (lf 106114751783057) (lf 14966972615) (lf 2056371)) (node (node (lf 8117414157133615939732) (lf 105564391079976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 52232641372183) (lf 3195139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b76420891311c9 0xe841f04adf8d62 0xc9419381fa95c3 0x206c467860095c7) (w 0x1a0c572c19f107a 0x2ba6341860095cf 0x233a575c12f0765 0x248c4904aed925e)) (q (w 0x1ec4578c8e315df 0x1257ac6b115e7 0x38257bc06d00ea 0x1e0c3714af986ae) (w 0x2bf638b87cc95f7 0x42c0e74aff8f4a 0x104c0eb41e783ce 0x14e2580c1fd040a))) (q (q (w 0x62581c6990d26 0x17cc2fa803f0286 0x2c1e497892c960b 0x2c2634a84e50c19) (w 0x554585c4c90bed 0x2c3e09383b2961b 0x28c2574c16b15d1 0x28f2588ca2d0e2e)) (q (w 0x2922589c7df0fba 0x2c565898ab30fd6 0x2c5e23a847b0615 0x213258cc2650361) (w 0x5342fa484d9246 0x2a4c1ff87a29637 0x9b452343ff9636 0x213a3d1cab1137a)))) (q (q (q (w 0x2242427c87f1226 0x1f7c5254b1b9246 0x24744594b1d95b6 0x2c8649788e0963f) (w 0x21fa591c6b5125a 0x2c7456c4b259226 0x2ca649188c4964f 0xfd44ff4b2b91c6)) (q (w 0xfbc4b24b2d87e2 0x233a596cb2d12c2 0xafc3724b219642 0x2cc627586e4965f) (w 0x225c599c8eb11d1 0x21f259bc6b5166b 0x2cee2438b399636 0xed259ec8e30d65))) (q (q (w 0x2d064088b3f90fa 0x231a5a1c4eb0c15 0x1a5c3044b459226 0x2d2626085f2968f) (w 0x223a5a5c4ed0c19 0xe141854b4d925e 0x2d4626085fa969f 0x23fa5a9c25b044d)) (q (w 0x1c5c3ea4b55925e 0x202e405883896af 0x214241cc77f0f9d 0x53454b4851902e) (w 0x237c45c4b599466 0x2d6e17e852b10ea 0xf1a5aec2bd07c5 0x13b400c4b5f874a))))) (q (q (q (q (w 0xbf4407887696c3 0x2d8e2e885f490ef 0x2b625b2c3a907c1 0x1e9c1854b678f22) (w 0x2dae230848c96d3 0x14e25b6c66d0be9 0x26f25b7c6590cd6 0x2cd42464b7184b6)) (q (w 0x84610982110d6a 0x84e28d854f0a39 0xc2a41dc80f1075 0x248c43e4b73863a) (w 0x27cc534801896eb 0x19bc38e87d494d3 0x2de6475888296ef 0x17a41da8b7b9196))) (q (q (w 0x2dfe59586b696fb 0xf925c0c457078d 0x2d344964b838572 0x2e165bf85ec969b) (w 0x2d825c3c8eb1195 0x1af43e84b618962 0xa3c14882f08d7b 0x2e2e38687d49713)) (q (w 0x224c488c9131221 0x2e3e34b860c971b 0xf8a5c8c7170edd 0x1e943144b938f0a) (w 0x2e5e0858224972b 0x14e25ccc6630d7d 0x21d417e4b9b8cb6 0x24b65aa892c90eb)))) (q (q (q (w 0x14e25aac5810ea1 0x18a25cec6190aae 0x625cfc5db0392 0xf8a4d2c9a5135a) (w 0x2e024d6c2910526 0xe4c1794b818742 0x13c42738a749743 0x2e9626980189747)) (q (w 0x14e430d87870226 0xa442fa85f70aae 0xf43694ba794fa 0x2e9c0848019007e) (w 0x2e9e2e882910c12 0xecc592cb251249 0x10e45d5c7b51753 0x2ebe0938bad8c86))) (q (q (w 0x1ed25b7cb6f1609 0x2ece1dc8bb1964a 0x14e42ae85570d9d 0x14e25daca7d0c32) (w 0x4343c38621099a 0x17d42f9803f0032 0x29cc2e88ba7176a 0xa442588a7d09ee)) (q (w 0x1ed25d3c6dd00ca 0x1f7c51d4bb58c86 0x2ede21c842d154a 0x17ec2e9855d0a71) (w 0xca4159803d0bee 0x131c36786d305c2 0x2ee63cf8a9f0522 0x2ee25ddc61b0f0d)))))) (q (q (q (q (q (w 0x17ea5dcc79f07da 0x6433584c102a2 0x2dbc2e985d50a72 0x2efe3358b50977b) (w 0x17da5e0c7730fe9 0x2ce41d94bc3898e 0x2f1e04f81aa978b 0x2f2614b870d0da1)) (q (w 0x17da5e5c09f0361 0x2e742fa4bcd89a6 0x154c3674b9d8bee 0x172c5e8c54f179f) (w 0xfe41f6896297a7 0x163438c877297ab 0x238c24786b306b6 0x14e449088111122))) (q (q (w 0x19dc31087b50fea 0x18243c3824f0c86 0x10bc1ea83cf12b2 0xfe44bb897d16de) (w 0x120c14886a50ba2 0xfe44b64bd797aa 0x2f6e3df878697b3 0x2f2616c8bc90ec5)) (q (w 0x14e45eec4cd0be5 0xafc4b04bdf8f7e 0x2f8e58d892097c3 0x2c941d84be58916) (w 0x2194489889297cf 0x15fc311869e97d3 0x123a5f5c22d044a 0x131c3694bed978a)))) (q (q (q (w 0x2fc62e9853897df 0x2fce2fd803d17dd 0xec25fac7a90f0d 0x10e43218bf79762) (w 0x2fee0198bee97f3 0x25fa5fec3ed0f3d 0xf3c3c34bff8f22 0x13ac5ff896e9803)) (q (w 0xa5c43e83b89807 0x46c5d44c059022 0x30262fa8c078f6a 0x182401f81090031) (w 0x186c31085f30bea 0x14e46008c0b8ba2 0x2ffc4b784f10ba2 0x1b7403282910962))) (q (q (w 0x2f72600c79f12ee 0xfcc4b28bd70cd2 0x174429687990f3e 0x12c4600852d09ee) (w 0x300c36e86df00ca 0x3006121895a97af 0x12c427b85d116dd 0x1b42606c0650522)) (q (w 0x10b42474c0f852e 0x8b412e823112b2 0x304e235848c9823 0x30444ad8c158486) (w 0x21944828bc89823 0x224c44a8813102a 0x306648988a8982f 0x30762858c1b91ca))))) (q (q (q (q (w 0x95c03e8c1f8d6a 0x308e03e893a9843 0x14438890d1005 0x1c3425b86ce984b) (w 0x30a63d88505184f 0x1b3c36983290e55 0xc8c19482f49857 0x11541854c2d8e56)) (q (w 0x30c64898864985f 0x30ba619c62b0bf1 0x1e444b74c2f8886 0x30de38687b2986b) (w 0x1ed2579caf30d59 0x1ed261cc8111242 0x30f635b8c3b95e2 0xec261fc4d31855))) (q (q (w 0xe841e44c41885e 0x311638686ce9887 0x311e4628923114d 0xe844b18c171821) (w 0xdbc15a83d707b6 0xf6e2cf86dd17c2 0x18f431481c512b1 0x204c47286b70c56)) (q (w 0x142c34488a912b6 0xafc4b0807d1842 0x135c1ed893b04ae 0x1f7c4b28bd712da) (w 0x1f6c4bc859f12fe 0x14e42eb87a50f0e 0x25bc258897709e2 0x18a21edc6dd17fe)))) (q (q (q (w 0x2f82608c1c50cb6 0x1f6c4bc83db0df6 0x1414613876287b7 0xafc4b086fb06de) (w 0x2054454890517c3 0x135c47288e71026 0x25e42cf89650dba 0x312639186ce982f)) (q (w 0x21a45e44c4b896e 0x22b440988171206 0x1bec1b785051152 0x313639186d09793) (w 0x1e7c5e4896105c2 0x2f2636e82b509ae 0x313e1d587a70f0d 0x1b741ed8c4b1791))) (q (q (w 0x25e42cf87df12ca 0x116418543db8fb6 0x1a945e94bc9888a 0x19bc5cd4c4b89fa) (w 0x1ca401f85629737 0x42c29c830b0032 0x81410081c50386 0x2e7a628cb9b1792)) (q (w 0x2d429c80190f4a 0x2e7e5cd8c510176 0x18f41278c170d6d 0x305e4bc859f12ca) (w 0x2564629c25d173d 0x3840718c4b182e 0xa4425883db069e 0x25b44bb86dd00ca))))))) (q (q (q (q (q (q (w 0x2ffc4b784f117ae 0xcc21edc7db0fbe 0xc2c00c8c17807a 0x81410087a70216) (w 0x154c2aa80f30fa6 0x38c5e48b9f0b96 0x2e6c148834f01c2 0x2e7e27e8bd281e7)) (q (w 0x462406c80f1019 0x23142f1480f874a 0xc941854c4b9022 0x2b841e483c708fa) (w 0x50400c4c558742 0xe841e3814f18af 0x10cc4b18bd512b2 0x1e1a62cc423085e))) (q (q (w 0x175c3d48c5b874e 0x1c6c29c830b18bb 0x25dc25b86cf0e32 0x249440988c70bc6) (w 0x12c462fcc590f6a 0x13c436e80650522 0x2f5c4b6863b12de 0x25f43f4896517fe)) (q (w 0x1e7a630c2c507b6 0x1a943fa8c6387e6 0x12f21edc3db18c2 0x22c4630c7fd113a) (w 0x1a943fa4c658a56 0x300e601896a98cf 0x5045af43db87b6 0x31a60a08b8096bf)))) (q (q (q (w 0x2e02635c3a70615 0xb1462f4b81829e 0x25f431d879112de 0x1fa43ed896512fe) (w 0x1b7403282910962 0xf6c2bf8bd712da 0x258437d8c2898bf 0x1b7426b897d057e)) (q (w 0x22a447188111242 0x167c35688e51026 0xf6c33b8c5f12f2 0x1f7c5f089649853) (w 0x205445489051852 0x1ab447288e71026 0x19dc36e84d70b3e 0x300c62f897907b6))) (q (q (w 0x300e14b86d297c3 0x2e7c6284c298762 0x1a8449d80bb04ba 0x1bec3d28c210a72) (w 0xb141e789610f0e 0x25ac3cf859f057e 0x135c25884eb0c06 0x19dc4bb80650522)) (q (w 0x256462f89790afe 0x25f43ef89650c7a 0x1b741ed8be10c76 0x24ee5eb896d0d4a) (w 0x1e943c383cf0f3d 0x25f449d869f0c3e 0xf6c2bf8be10c76 0x2f5c4b686dd0d4a))))) (q (q (q (q (w 0x24ee3d2878687b7 0x25de31e81330bcd 0x1e9c29c87290615 0x2f243ea87d10f4a) (w 0x12dc3694b9b9736 0x2f5e3918538973f 0x1e625f0c2970769 0x11cc25143db87b6)) (q (w 0x2cae59586b09843 0x231c40989250f61 0x2f943da48c78bce 0x317e59c848a97cb) (w 0x4bc2f34c6d8766 0x31c62cf86b698df 0x1ac2639cc3b0d61 0x8fc5748c759642))) (q (q (w 0x248462287b298ef 0x1eca622c8911022 0x10bc2478c7997c6 0x31f63c88ad498f7) (w 0x20fa573c16b15cd 0x31fe0d087bb15de 0x21a4640c8eb1159 0x167c16e850b1907)) (q (w 0x211a642c36f0df6 0x321e0d088479032 0x12a4253844d162d 0x169435a4c8984be) (w 0x323609489889917 0x17945a2cb451249 0x1b4c38684b70f62 0x2ec45754c8f8da2)))) (q (q (q (w 0x324e5258c91885e 0x325640288030009 0x2eaa64bc297191d 0xfcc3cd4c99885e) (w 0x1ec461385ec9937 0x204c40b89251196 0x325c1da887f1106 0x20fc0d045ed825e)) (q (w 0x18ec36e85ec984f 0xd1425045ed87b6 0xd142524c97869a 0x2b7c0d04c9d869a) (w 0x327e1f6879a95bf 0x1352650c1c30451 0x1b443b980410a9e 0x2fd62eb8bf49947))) (q (q (w 0x1c6c38c830b0a72 0x328c3674ca58e0a 0xb141e78ca51947 0xaca653c5df0522) (w 0x1b3c1f6831d0082 0xa44653876d0da2 0x1a943d684830fea 0x329e0b1819a8edb)) (q (w 0x1b7436f84b10ed9 0xafc3cc84f109d6 0x32a62a387b08edb 0x22c43fe88f10e25) (w 0x1fc4c74cab8a56 0x31ac1f04cad930e 0x3292635c291058a 0xa441628c6b07ae)))))) (q (q (q (q (q (w 0xf121ebc7050e36 0x20644354caf8742 0x32c61d2801890d7 0x14223b6c76d0f3d) (w 0x1bec2854cb38df6 0x32de03f8cb58b3e 0xed265cc1c30401 0x20644424cbb825e)) (q (w 0x309661282fc9033 0x329416b835b1945 0x27fc16283cf00fe 0x218c1f987f5146e) (w 0xa5c1708b3f1022 0xad4148812f191e 0x286265ec5df0f5a 0x12c43cf8cbd07e6))) (q (q (w 0xf6c36e86df0d4a 0x18ec27884eb0f32 0xab4657476d8eda 0x310e1f68c42997b) (w 0x1ada3b6cbfd0ed9 0x4bc59f4cbf9836 0x28646428a2c9983 0xa5c5cf4cc380fe)) (q (w 0x4bc4628cc10bca 0x204446285e69983 0x1412663c8e3198b 0x21c417e4cc98b3e) (w 0x332e45a852a90e3 0xc2a21dc43b0615 0x32c2220c4530882 0xa9e1e683c7054e)))) (q (q (q (w 0x24121e6cbe30f75 0x32c64738905920e 0x1412666c6b70ec6 0x1f6c56a4ccf9836) (w 0x7143144cd195b6 0x321603f8c8499a7 0x4bc51983fd054d 0x176462742a78236)) (q (w 0xaac15280190616 0x268431e8b8487fb 0xec3c3841d0406 0x14e426a85d7007e) (w 0x1c8c25b82a70616 0x1f243e387bd0e4a 0xaec1fe86d10da6 0x2a142cf8c85142e))) (q (q (w 0x2c746688255159e 0xad414884d70962 0x13c427586dd00ca 0x292a153c5df15b6) (w 0x248c41f43fd87e6 0x32ec0d08c4f90fa 0xa9c3cc4cd5825e 0x22bc43582da854f)) (q (w 0x291403f86fb196a 0x330a66bca3713fe 0x238a661c07f19aa 0x167c09786b51682) (w 0x330e6618a1113fa 0x25144c7825d0201 0x6842478079085a 0x2cfc408883f1122))))) (q (q (q (q (w 0x29fc50f836f025e 0x2a42a78cc31406 0x19dc35082af0d9e 0xc2c304831d064e) (w 0x1a9416283ed07aa 0x95436e80650522 0x13ac14b82e119ae 0x14e41ed84d7056a)) (q (w 0x1e943d384b109e2 0xf3c36e87870e16 0xb863cc87df0fb6 0x176400c80410d9d) (w 0x19414884b105c2 0x175c5eb42e18dba 0xb8438287bd0f0e 0x13c436e84b1079e))) (q (q (w 0xf41e342e18f32 0x330e01980a897af 0x1e7a58dcb1b167d 0x1f043c342e185c2) (w 0x167c5cf85068f83 0x241c4554cd5946e 0x335466bc8431157 0x4bc6464cd58342)) (q (w 0x107420b822e991b 0x1b4220bc7a70f0e 0x68266cc7870f7a 0x313429c4cdb99ae) (w 0x337e60d86b499bb 0x24fa670cb9f1709 0x81249fc22d04ba 0x4a46704ce3816a)))) (q (q (q (w 0x95464289870c7a 0xfb46574ce18b3e 0x339e39287d299cb 0x3372674c8930919) (w 0x283c2588ceb8bae 0x1e7c5cd83cf19b2 0x13c414884b1058a 0x321450786dd19c2)) (q (w 0x402507c4d7056a 0x135401a803b0b96 0xd6c4a186d3189a 0x335416e823104a6) (w 0x177c35284b1025e 0x205c43486fb0ea6 0x27fc03f8cb5115a 0x2ff450c486989ae))) (q (q (w 0x1b7415a8a0f10d2 0xb841ed84f109d6 0x336c65a4869857e 0x1f7c64d48ad80fe) (w 0x1ada434c869141f 0x2b825cdc1a115ba 0x1c943684cd587da 0xb14670c30b19b7)) (q (w 0x33ac53e8291082e 0xb8427886dd0962 0x105e43484eb14fa 0xd3c070825d01e5) (w 0x22444918cc081e7 0x263c31e842d091e 0x105c66a8a1f01e6 0x1b7403286a50962)))))))) (q (q (q (q (q (q (q (w 0x95453e875309e2 0xf6c5078a3706de 0xafc27588691406 0xd3423e8ce081e7) (w 0x337220bca7d0522 0x63c20b80f30d36 0xb8427886dd0962 0x3ce275886914fa)) (q (w 0x1b4c20bc4b70bd1 0x339253eca1f025e 0x18f44c78a7d08ae 0x205c46288e90d62) (w 0x123444888971022 0x3cc4d7846b0d12 0x283c51b825506de 0x13ac36e88691406))) (q (q (w 0xb841ed876d054e 0x2b0c66e40f3857e 0x12c42eb87990fb6 0x1e7c1e78cd8854f) (w 0x13c436e82a70f32 0x954124898a854f 0xb8407982a690d3 0xa9e594883e81e7)) (q (w 0x1fec00242e18bd2 0x32943684a7d8ffa 0x4bc2588b3f052e 0x4bc0d0883f1022) (w 0xa441f683cf1462 0xb1450a879f00fe 0x13c436e8255057e 0x2cfe56984eb1506)))) (q (q (q (w 0x292466cc7e91935 0x292259fcad3167e 0x28546428cdd98c6 0x3cc5418b3f057e) (w 0xad426b84eb0eda 0x224424740f387b6 0xf1c01e8c568edb 0xe841f6844119ca)) (q (w 0x2cfe48388668883 0x31843fd4c579086 0x59c31c87fb800a 0x17a403f806d00ea) (w 0x232c0d0819b0bce 0x220c4088817107e 0x29ac4fa8cbb10fa 0x1fea40bc255025e))) (q (q (w 0x205c52448cb82ce 0x205e15f83f3142a 0x9743c386210451 0x644cf85db0392) (w 0x139c265842d0a72 0xb3c5418955091e 0x6844df807f00f2 0x233c41f889115d2)) (q (w 0x230c462881b1022 0x1b4425b85590bd2 0xf4c1e78a150da6 0x12c412a82bf07aa) (w 0x1b74032829109ae 0x205c14b812f1596 0x3cc5528bfd1462 0xfcc524481787b6))))) (q (q (q (q (w 0x1e4458e4817902e 0x1b403a88ca98c3 0x230c0d0819b0bd2 0x18e412a812f107a) (w 0x205e40b879e9197 0x122c0b1846119a9 0x204441f88910336 0x31da670c5e7118a)) (q (w 0x10cc6704c778d06 0xb1422089a10252 0x12c412a8acf1466 0x338631d80650522) (w 0x33ae2f382a70335 0x9240948ced82c6 0x110423c89a119aa 0x2b3c5258a331382))) (q (q (w 0xa9c2f34cef8c76 0xa441628cee99e3 0x31dc03284b119c2 0x33863c884d70c76) (w 0x1e7a677c28b1975 0x18ec64883fd87fa 0x288a670cce10f22 0x205c67085ed17fa)) (q (w 0x11022f6c3db01e6 0x11064c98291058a 0x3cc51d87ad18c1 0x264a40bc5ed0fbe) (w 0x16344d9894918a6 0x85403c8bb70cee 0x123c24686b10d6e 0x2244471819b0342)))) (q (q (q (w 0x2e8c6608811107e 0xb14503836f190a 0xa4426b84b1057e 0x95436e8065056a) (w 0x1f6c5508a9f025e 0x314c4d04bb78f22 0x19dc2c684e712ae 0x1adc5428079085a)) (q (w 0x32140d0848f0d62 0x20fc44888e306de 0xafc1628811142e 0x31dc2f389c1118a) (w 0x2edc5538cd1159e 0xad414884d70962 0x4bc12a87ad00ca 0x19fc2c98574976f))) (q (q (w 0x334238852b0686 0x20145f58889116a 0x1ffc401825d1002 0x10942308af712ae) (w 0x12340b1816700f2 0x22440cd81a1091e 0x95435284d7107e 0xdbc53789f9159a)) (q (w 0x300c65d4c539382 0x21f446285e9096e 0x233c5748c531022 0x3214465881b117a) (w 0x29bc4d082bf142e 0x1b7415a8cd113f2 0x18b431c863d0f5a 0x1e4426b812f176e)))))) (q (q (q (q (q (w 0x227425e85e89197 0x10ac17e886d0ffa 0x1234247846508d2 0xdbc097888f1186) (w 0x71429c44bd80ea 0x314410085bb0ffb 0x210244ecbc904ba 0x314e4498c519226)) (q (w 0x33062468c618336 0x22744d9846b02ca 0x2a7c0818019016a 0x66c1088170913b) (w 0x1ad447288131082 0x1a1439a85930aea 0x201441a88b50a56 0x2bdc3ff88031002))) (q (q (w 0x12f440d88bd113a 0x12c403680791292 0x29544ed8a9d025e 0x321453a836f04aa) (w 0xe9c210421189ae 0x14e418581c5097b 0x1b446268cdb0f7a 0x118423582971366)) (q (w 0x224c433848d05ae 0x21044218813102a 0xdbc5d182110342 0xb145038bc9190a) (w 0x2a9c5508993057e 0x18e431688cb153e 0x4bc5db862b0c7a 0xad414884d70962)))) (q (q (q (w 0x9543ed86dd00ca 0x15d63c88a328423 0x2e0400c48019446 0x1e444d0480398d2) (w 0x12c41f68803100b 0x84440080650522 0xf6c07985ed102e 0x11541568ce49007)) (q (w 0x58c66a847d0616 0x2b3c4e082c519d6 0x18f40948c770f22 0x95414884d71006) (w 0x17b440b82111002 0x224222ac3db01e6 0x11841b7848d198a 0x95415f8cd5140e))) (q (q (w 0x2a8440b82111002 0x17b43ed80f308aa 0x33b41ed81290c7a 0x4a431e881704aa) (w 0x115454f844107b6 0x12c440b82111002 0xf6c07985ed00ca 0x18f4595897681e7)) (q (w 0x2a9c57489c08423 0x3ce07987988883 0x32d222ac3f31475 0x2a5a2f6c59f19be) (w 0x1e4454348038f22 0x28146428a7309d6 0x2a5c15a84d7057e 0x1f7c51c87db1522))))) (q (q (q (q (w 0x20561ed80f30f32 0x32145d18bb914e9 0x12c451d8aa1140e 0x205e36e82b509ae) (w 0x205c41ac5d10c11 0x219e15f879f07aa 0x2a845038c8514e9 0x1e945ef489d9476)) (q (w 0x15fc30187870e16 0x12c43c88867113a 0x1f7c36e82b509ae 0xf6c3cc88150fb6) (w 0x180e3cf83cf057e 0x1e943df8b490a71 0x219e5f887bf8f0e 0x180c2758791102d))) (q (q (w 0x20543ed87df057e 0x28ea301c3db0f32 0x2fcc00c48178f22 0x219c2ea86690982) (w 0x139c3cf83cf0f7e 0xafc50b8c85150a 0x180c58e8cd1159e 0xad414884d70962)) (q (w 0x1eb41ed86dd00ca 0x285a301c8150f32 0x134c36947bf8f22 0x219e629819e902b) (w 0x281244ecbe905ad 0x3cc40148b5857e 0x232e1b78c7a917b 0x28e2574c12b0341)))) (q (q (q (w 0x29cc26b8c8518c6 0x2e062588ca295ef 0x58c1eb83cf1949 0x2484408883f033e) (w 0x1fc148870d0f66 0xb143f48a39085e 0x219460782d687af 0xd6c24788931026)) (q (w 0x95421783d71702 0x2bdc54887e91472 0x1b7c15a84b100fe 0x2ff451083db0dba) (w 0x13c43018a950f32 0x22f454384eb14e6 0xf5e07988b501e6 0x22d65218b6f1315))) (q (q (w 0x13da45ec1c103fd 0x19414884b1177a 0x2dbe05c80fc95ef 0x2e06408887d0765) (w 0x2bde57b84eb1819 0x2de64228b790765 0x2c863008b210d69 0x3f25dbccd7033d)) (q (w 0x1e445254bb9871e 0x2f7e6318a3b177b 0x10e40d08c39107d 0x1fc43481270c86) (w 0x174451b8af7116a 0x27fc5ef84eb09e2 0xa442588c631486 0xafc1eb83db00ca))))))) (q (q (q (q (q (q (w 0x17ea45ac60319ba 0x1e446684bdf89a6 0x139c5418c8517e3 0xf6c45a82b509ae) (w 0x180c55282bf142a 0x3036263851e97e7 0x123c4488c0517dd 0x10b40938bf106de)) (q (w 0x2fcc57b84f7133e 0x1b7403284b1154a 0xf6c45a825507ae 0x180c15f8a151596) (w 0xee42668c0297e3 0x20fc29c881110fa 0x49c3c381a11816 0x1fc4cf83cf085a))) (q (q (w 0x17445418af70f3e 0x28545f884eb09e2 0x19414884b11596 0xafc1eb86030dba) (w 0x2b2e1ed88b504aa 0x14e4639862b17b9 0x1e1c33b870b1816 0x1e7c1ea83cf0c12)) (q (w 0xa4425884f10ba2 0x9541eb86dd00ca 0x22d4565842f07b6 0x15fc310869e97bb) (w 0x1a44088c268d3f 0x46c3da851f1242 0x17cc2fb862b0aa2 0x17ca5f8c77d0982)))) (q (q (q (w 0x14e430d8bf3898e 0x19425884f717e2 0x1df4385842f04aa 0x42c117898097e3) (w 0xfc03f801915ce 0x17d44c9898f130e 0xa4426b84b1160a 0x24fc4d34ae780ca)) (q (w 0xee410a80e9059e 0x684245848f0d6e 0x2244471887f0336 0x24944088813107e) (w 0x19d43da8c731242 0x10bc12a86a50c56 0x24fc57385f2927f 0x9543cf83d507a6))) (q (q (w 0x14b4352869f0efa 0x2fc427385830a6a 0xafc45a8acb17ba 0x1a7e1ed860307ae) (w 0x224c247835b1781 0x120c35288411026 0x3d40ff484184aa 0x10541cc8cad0406)) (q (w 0x1dcc3d58301083e 0x1c34420819f18ce 0x120c3da87b30c56 0x3d60b1870b04aa) (w 0x21064d7807f134d 0x2106420846b0881 0x30a249fc2970761 0x21040c2801909a6))))) (q (q (q (q (w 0x224443f819f0916 0x204440988cf107e 0x247c49089251036 0x135c258816301ea) (w 0x6207ac42f04aa 0x1eac269841f0232 0x17dc3bf877d0e16 0x139c34f811b01ea)) (q (w 0x1df45f885350aee 0x1b7c03282910962 0xafc1eb86030dba 0x22d456583db058a) (w 0x21f461440f597ba 0x11ac24588911022 0x10bc12a86dd1366 0x135c46784410f22))) (q (q (w 0xd6c61b87728d3f 0x2046447891f091e 0x95436f869f1036 0x204234fc577085e) (w 0x9744ab4811885e 0x123c230836d045a 0x10bc62248138916 0x3fc01780189037)) (q (w 0x204c12e818501fa 0x123c1b6895706b6 0x49c3218c7e9027 0x1dcc38688131342) (w 0x1fc40d848f06b6 0xa4450b8a850882 0x204449788cf085e 0x58c116444184aa)))) (q (q (q (w 0x264c03f825d033e 0x2ebc34f8a751292 0x13c42c1857f06da 0x20fc1ed825509ce) (w 0x1c343d989211246 0x120c3fa835b0ee6 0x1b7c2bb86a50c06 0x1e445038acb085e)) (q (w 0x10bc245848f08c2 0x120c3fa844104aa 0x13c427386a50c06 0xf6c2bf85770b06) (w 0x12c403286dd0dbe 0x1b746228acb09ae 0x285a220cacb085e 0x2a1234fca070d02))) (q (q (w 0x20462738ba30d02 0x1fc28482d10761 0x226c442869f1022 0x1dcc38687bb1256) (w 0x123c358835b0fea 0x135c44888a711c6 0x15dc30186a50dbe 0xf6c12a848309e2)) (q (w 0x110425b8acb085e 0xb46565842f1872 0x1a7e2ea83a90f0d 0xb4432180f5174a) (w 0x12c41488acb0882 0x3d61eb86dd00ca 0x50c168c1c10231 0x2ff407a88008883)))))) (q (q (q (q (q (w 0x22d440040f589e2 0xafc2788bfd01ea 0x2a943c88ada81eb 0x3d607a87989023) (w 0x46c409cc8711d9 0x1fc33b8b9d0d62 0xfdc1ea89fd0c12 0x19425884f70ba2)) (q (w 0x262412486431456 0x2f745188a2b15ee 0x12c427b879f174e 0x3cc5fe860307b6) (w 0x1941eb80f50f32 0x206e3408a3281e7 0x171c3b9870d0f6d 0xdb41b78941145a))) (q (q (w 0x225c494848f06b6 0x206c35888e911d6 0x9544c486430866 0x28ac4fe8a1915ee) (w 0x2ff41ed86df1446 0xfcc1fb84eb01ea 0x206e1eb80f30f3e 0xf6a420c8830765)) (q (w 0x264a1edc81b175e 0x13ac57b83db100a 0x3d61eb80f301ea 0x3d454f8791159d) (w 0x28c2079c0f309d6 0x2ff43cc80f31596 0x2f543cf40f38c06 0x1ada1ebc19301eb)))) (q (q (q (w 0x64c5ea43db966a 0x20161fc879e8c07 0x15542e540f381e6 0x1dda40dc0ff01ee) (w 0x7140ff487d8fb6 0x22d65bf8976910b 0x4cc5d548cf8c7a 0x42c11348e98872)) (q (w 0x248662f83b0923f 0x28ae21c823918e5 0x1e7a565c4070f3d 0x10743c34ae797b2) (w 0x10dc3d9441d883e 0x2c7c46e441f8e22 0x1a3e34788dd8a56 0x38257bc41308b9))) (q (q (w 0xdb42474b05869e 0x2dfe21c898a963f 0xf2221dc4470875 0x2ea43d94b9d8562) (w 0x8a42c187fc9747 0x1ff62588b03045a 0x13dc581c6970d81 0x1ff429686650b7e)) (q (w 0x26844ab879f07aa 0x8f412382511382 0x122424784610462 0xb7443289131126) (w 0x12c4542807f0df6 0xdbc2178acf00ca 0x2b545258adb142e 0x1c9c15947fd856a))))) (q (q (q (q (w 0x147c36786d30066 0x1db2393c5b70986 0x231436089230462 0x1e1c2f486210c36) (w 0x6454b85db025e 0x12dc28784cb098e 0xf3c3938c2b0a72 0xdbc3fe84e70f3e)) (q (w 0x1942588291142e 0x1f9c56a8acf0dba 0x1fac525842f075a 0x3cc55a87dd15b6) (w 0x24943d946dd8f32 0x1b72393c87f1226 0x156436846dd857e 0x20144bf476d8da6))) (q (q (w 0x1b0236ec6dd0ffb 0x2ff451948658aee 0x147a36ec6dd10ff 0x318424748c58066) (w 0x2e9e2e885f6974b 0x2ea62198247091d 0x8ba474c64911d1 0x2f0623e8185039a)) (q (w 0x6825eac34f01c5 0x1fc37d82dd18ae 0x2f7603f82dc97b3 0x19242f34bf18df6) (w 0x24b64968760980b 0x302e17f83010901 0x1432607c6cb0dc9 0x1a543034c27988e)))) (q (q (q (w 0xe845eb8ce49853 0x175c348860697af 0x311e2ec860a988b 0x6245344c4d8312) (w 0x1fc03c894498bf 0x10f4226830a98cf 0x31de678819898d3 0x31fe031806507c5)) (q (w 0x812642c5810e9d 0x1cec5ad4ca3864e 0x1b2c3714ca58e72 0x244e4898902995b) (w 0xf8463f834d0595 0x33560c1860b07c6 0x31a266bc439076d 0x337625384a908ee))) (q (q (w 0xe041858c691841 0x1b22610ccdd071a 0x1ee266fc6630b6e 0x1a5c3634b45968a) (w 0x33ce0c189ac99c3 0x1a543634cd599aa 0x1b0a67bc5b119eb 0x309267cc6910caa)) (q (w 0x6dc0da80cf01a2 0x33e11a82170436 0x6b20dac4d70dd1 0x22a211ac1b10062) (w 0xe2c58b48a99226 0xc2a489c4a30952 0x12a42398477071a 0xb141ef4c258946))))))))) (q (q (q (q (q (q (q (q (w 0x33f625b856299f7 0x108267fc4730615 0x29428e4d018386 0x1bf43798a789a07) (w 0x341e38b87ce9a0b 0x1b925b9c34716e5 0x5342fb4d0980b2 0x343601a86d29a17)) (q (w 0x1432687c7830789 0x168c2864d11896e 0x34562a986c89a27 0x1b52406c80d0009) (w 0x1f42864d178646 0x346e16483e29a33 0x255a68ec78d1549 0x8b268fcad506e2))) (q (q (w 0x34c07f4d2181ae 0x120620884809a47 0xf8a692c35107bd 0x349e1d08ae1069a) (w 0x1d84694c8a90a15 0x1202695c5a30e5e 0x1472240cae11a4e 0xdc44a14d2d89de)) (q (w 0xdbc1b689509a5f 0x226644d88989a63 0x11fc1f2834f0459 0x34d61a283e49a67) (w 0x81269bc5c90201 0x31542404d398072 0x12061d083c71a4e 0x2a4262ac0d90b15)))) (q (q (q (w 0x1472693c94706e2 0x17407b4d3b8b86 0x197c2fa4d3d80ae 0x1c6426186ce9a7f) (w 0x113c21f830a9a83 0x30160998c049a87 0x351617f830708bd 0x129a6a3c6cb0dc1)) (q (w 0x215a69ac4771a6a 0x5ec0d648579136 0x352e3c68b669a93 0x12326a6c4ef1a75) (w 0x1be453f4d4f971a 0x1dec36a4d518dfa 0x2be26aac7cd1aa7 0x1745ea4af98b12))) (q (q (w 0x2c1602e8b0497ab 0x1d42385c70b0f55 0x1c1c3a547518e0e 0x13ee25884fa8e97) (w 0x13e23a6c7070e99 0x12c427b44f98962 0x177625985dc89ef 0xb2a26ac4af09a9)) (q (w 0x1c1c3a742cb8522 0x1cae382872a8e9f 0x2d52159c28f0565 0xa3c5b947ab8e0e) (w 0x1c1e3838c8496ab 0x1c4a38ac7010e29 0xa3415b47138e02 0x12fe25584be856f))))) (q (q (q (q (w 0x1382271c4ad09c5 0x1c0c3a044e1895a 0x1cfe381873e8e83 0x2f5a14fc28b053d) (w 0xfdc3cf4b7387da 0x30b63828c2c97af 0x28aa489c2691225 0x1c0c6524a2b8c86)) (q (w 0x31664b48c58990b 0x12652c6ed1a55 0x1ffc00248099012 0x1640380048fff) (w 0xbf2403c86d05f9 0x21cc17e486d90de 0x103e443840e85fb 0x14aa437c8b10a55))) (q (q (w 0x22dc29548739166 0x22c645c852a910f 0x185a295c8bb0a55 0x234c30b48b391a2) (w 0x215649788548c2f 0x103a459c92f1165 0x248c30b440f9246 0x20b6483882c8c2f)) (q (w 0x214a422c8eb1089 0x226c41748539136 0x201e48d8806905f 0x1ffa437c91b10dd) (w 0x247443647ff923a 0x21ce48e887290db 0x217a42dc90d10b5 0x243444f485f921a)))) (q (q (q (w 0x227e48688a09137 0xbf2002c8f90009 0x23e444342fd91f2 0x208646f8820910f) (w 0x2162414c8df1051 0x237c451485991be 0x228e46f88c09143 0x202245bc8df11b1)) (q (w 0x237c458480991be 0x212e446884a9163 0x208a430c88d10c1 0x22344154823911a) (w 0x14ce29980189057 0x62259c4b30031 0x273c00c44af895e 0x22e65308018911b))) (q (q (w 0x62258c4b10031 0x14bc00c44b5896a 0x14de29b80188a5f 0x6245dca010031) (w 0x294c00c48c1949e 0x234e51a801891a3 0x6246cca6d0031 0x299400c48df94e2)) (q (w 0x23e652b801891d7 0x62483ca5d0031 0x296400c490d92d2 0x247650e80189237) (w 0x14e200cc98d0031 0x274429c4017802e 0x3600685389247 0x248a009c0130a71)))))) (q (q (q (q (q (w 0xa24446453993d6 0x22364f488b88513 0x22ea25ac2950969 0x275446048b9938a) (w 0x23064ec88d09177 0x2362468c9cd11a5 0x27ec46f48d393ee 0x237e4f788ea91b3)) (q (w 0x241a475c9dd11f1 0x257c48648f993ca 0x24364f0891a920f 0x6248dc9c91239) (w 0x31ac1f24019930a 0x248e4af8c58923b 0x267a497c08d1a99 0x30324b4c42d085e))) (q (q (w 0x5c53449858b86 0x2636563800d0026 0x27162e184cb0a3d 0x273e099842d17d9) (w 0x122a1cfc347073d 0x1cbc51349d1971a 0x10cc4c449eb945a 0x16c435f4a01885e)) (q (w 0xdfc1c58cfe943b 0x129a51ac4a90946 0x350c1bf8a4f88ee 0x9546384a53946a) (w 0x29660b1860a94af 0x143252ec03d0789 0x4a45c24a618b3e 0x68415385e494cb)))) (q (q (q (w 0x29c665f850c94db 0x1f543e8832316d1 0x3166396875c96d3 0x31ae1c5837f0615) (w 0x14aa65fc0690201 0x182a67fc5930b36 0x4940d04d2b8efa 0x353633e86b0824b)) (q (w 0x1f5e3b087d70d69 0x1d726abc36f091d 0xb626acc7010e06 0x304216cc28d0516) (w 0x30463d2869b0bae 0x4626adc8471215 0x254a6aec5d9030e 0x357e4f98ac718d6))) (q (q (w 0x1f5e476890b0fad 0x20de0b88005106d 0x358645888f50e29 0x63c6b1c47907c1) (w 0x359e31685e29acb 0x18b46b4c67b0d61 0x35b623c89c09ad7 0x66a6b7c62d1a99)) (q (w 0x32ba6b8c11f02ca 0x331c3584d7387d2 0x35d63968760998f 0x35de14b806905bd) (w 0x20ca6bcc0d901f9 0x18c46b44833800a 0x35ee2ad80ca9ad3 0x2d226bec4e90a2d))))) (q (q (q (q (w 0x5542fa4d7f8cd2 0x1a7434d898c9b03 0x4c00b88d09b07 0x4c46c4d85801a) (w 0x4026c3cacf001a 0x348a6c4c0b5012a 0x18ac2f34d238112 0x363605c80f69b17)) (q (w 0x1ada6c7c3e907c1 0x32fc0d0459b8b36 0x1b40b4819e997f 0x364e03f819e9b23) (w 0x26aa6cac297195d 0x46c6194d97831e 0x36660c888d89867 0x1ada5a5c18d1695))) (q (q (w 0x1a743064d9b8c76 0x36246918a689b3b 0x3686335898c9b3f 0x368e0c3818d14d1) (w 0x68262fc19118bd 0x201c43c4da58236 0x21bc45f437786ee 0x181a6d3c5a7117f)) (q (w 0xfa41e34da989d6 0x6244694dab8742 0x1c043d84dad8322 0xc4618887ba9b5f) (w 0x4e26d8c4270f69 0x4b40d041399066 0x112c6d5483380ea 0x36ce42389189b57)))) (q (q (q (w 0x32ba6dac07f05b5 0x1f426dbc3e90896 0x1f8c56a4db98efe 0x86a6ddcadb1496) (w 0x1e5a6dec3370672 0x13ac3704db39b66 0x37062e885f89b7f 0x363a6e1c4650915)) (q (w 0x41409c4d8f8742 0x4e602084ae820b 0x122a6e2c07f0341 0xf9a6e3c42708c6) (w 0x47c2f34dc9858a 0xc4618a83109b97 0x2d0a6e6c4b71b81 0x315c16f4dcf8ba2))) (q (q (w 0x245a6e8c1a118af 0x46c6e64dd39902 0x4e614781389bab 0x123c5c6cb8d0f2d) (w 0x37660c783e69baf 0x58c6edc6770c19 0x290e5218d849bbb 0x376a6c2c7850c11)) (q (w 0x377e0b18ddb89ae 0x37864ab839715a9 0x19d26f1c4670919 0x162a6f2c5f70aae) (w 0x3642da874309e2 0x5c2584de78d3a 0x37ae2a087b09bd3 0x67a6f6c8fd0e7d))))))) (q (q (q (q (q (q (w 0x37c63588def95ba 0x21d26e1c4271b85 0x1b8a6f9c35d06ca 0x23aa6fac745058a) (w 0x2a7c00b800d0026 0x37de60d850c953f 0x1e3c39f4df98d6a 0x9746cf4dfb8fb2)) (q (w 0x11c644584709b3f 0x222e2468be905b9 0x182a6fecc5f0c11 0x122a6ffc4ed0322) (w 0x307435b4e019132 0x380e15a82da983b 0x12dc4238da51b81 0x369635a8df911da))) (q (q (w 0x2d6c47b84651bf5 0x224c245487390e6 0x314c0d048f798a2 0x381658387d89bf7) (w 0x2d362468b4d0fb1 0x381e337865b1319 0x1432704c7a70fa5 0x1292705c8431156)) (q (w 0x36a2706c39704d2 0x135c3064da98ba2 0x3846275851c9c1f 0x384e2d685b91319) (w 0x2b6a70ac7a70f9d 0x123270bc9bf0d12 0x20cc64a4e199bf6 0x14226c8cd911ae2)))) (q (q (q (w 0x1a246394e1b896e 0x387e00981389c3b 0x22c263ccc790915 0x332a710c6850cf6) (w 0x361a711c6850cf6 0x23826c3cacf002e 0x135c52c4e059c0a 0x2cd659a86b094b3)) (q (w 0x65a712c4b71bf1 0x18ec3584e2798a2 0xe341c0830a9c53 0x38b656e86b49c57) (w 0x1e043724e2f8342 0x13d43054e318c1e 0x37de6fb86ac9c67 0x37a627284ed1bd1))) (q (q (w 0x2b0c00b801311bd 0x38de0a284b09c6b 0x147a71cc5d11619 0x123a71dc5bb098a) (w 0xf362188711079a 0x181a71ec4eb0c19 0x33a271fc4e50d3a 0x25471d4ce998a2)) (q (w 0x147401a85149c77 0x390e0a285f69c83 0x145a52eca5d078d 0x391604a84c50b76) (w 0x1832723c61b0e15 0x12ca724c4ed0322 0x2ec1024e4b8bb2 0x393e06b80fc9c9b))))) (q (q (q (q (w 0x11fc67d4e518706 0x395606980f69ca7 0x1a2472bc46b1699 0x396e2bd874e9cb3) (w 0x181a72ec3611bc5 0x135c2824e5f89ae 0x3fc01780fc9cc3 0x39961b4848e9cc7)) (q (w 0xf7a733c6870d69 0x1b743714e698572 0x10bc3d946dd8dc2 0x42400684b09cd7) (w 0x17cc2fb865d0ca2 0x181427b4e6d80c6 0x75a302c0630afe 0x167c3564e6f8222))) (q (q (w 0x39ce59989169ce3 0x1ad273ac7e90f41 0x1b1a73bc2530b42 0xd4c0704e798b56) (w 0x1e7273dc229044e 0x7e40654e7d8fba 0x3fc19080370abe 0x13ac62641f981f2)) (q (w 0x1af635c86bc8abf 0x6c40af800f014d 0x350c7158a4e9cff 0x17aa612cc25087e) (w 0x60c0d645eb970e 0x329626d8ca49d03 0x2d1a741c05909f1 0x1c3436b4e8582fa)))) (q (q (q (w 0x342602b8d089d0f 0x1aca744c7190ef1 0x60c3044af195e2 0x190c21c8c729d17) (w 0x3a3e73986b49d1b 0x28aa748c7250f9d 0x1c943ea4a2b8d12 0x3a565948c049d27)) (q (w 0x1941a886df0595 0x30963f18c249d2f 0x1e7274cc0d70449 0x2e4c305479d8fbe) (w 0x2342594e9b8306 0xdcc2d28ccc9d3b 0x3a862bf84f89d3f 0x17643058ea38c12))) (q (q (w 0x98c0bc81b09d4b 0x1cbc3ec4179810a 0x3aa623586891d4f 0x3aae3b08cb10d6d) (w 0x127a756c0e10459 0xab43684eaf8716 0x163407f4eb18e36 0x233e12788ce9d67)) (q (w 0x3ad637080f30dc5 0x3ade12186830d69 0x6a275cc6cb0da1 0x1b3a75dc1470122) (w 0xd546924ebd8d96 0x3afe0aa8b9c9a4b 0x17ea760c5d10c15 0xb246074ec3898e)))))) (q (q (q (q (q (w 0x3b1e3ed879a9d8b 0x10f621e8c6b1911 0x17ca644c6cb1d69 0x10f44894ec98ba2) (w 0x244e0a78b9c887b 0x3b2e1348c6b093d 0x1f52766c58d0ec1 0x170c3bc4ecf8cbe)) (q (w 0x294e1408a529da3 0x3b02229c4531979 0xc442474cbd8322 0x127436043118862) (w 0x127634a85ab0d7e 0x1e1a769c6130bcd 0xfc2fa4ed58d96 0x1b2c27c4ed78be6))) (q (q (w 0x3b6e093819a9db3 0x18f42f24edd8492 0x17ac4204edf8252 0x3b863968c888bd7) (w 0x3b8e0a884c90bf5 0x12ac25686f71991 0x3b9e41280b09dcb 0x2192774c4e70dc1)) (q (w 0x30458048658d2a 0x1a542d586c09dd7 0x3bbe6e985089ddb 0x1422778c1330765) (w 0x3bce25584ad0dfa 0x1f5277ac3290565 0x11443e84ef788a2 0x374e6e987969df3)))) (q (q (q (w 0x3bce03f86fd1de6 0x6aa77dc4eb0a35 0x3bf60a38205005e 0x182a77fc5b30d8d) (w 0x78a780c6090afe 0x1de2427c3b3109e 0x4cc2f54f038b82 0x17d42ab85f68bd7)) (q (w 0x37966f285f49e0b 0x1ac2783c2430d61 0xdb42464f09847e 0x3c3632e85fa9e17) (w 0x1822787c8190769 0x3322788c60700c6 0x1832256c4ab095a 0x3c560c68f1389e6))) (q (q (w 0x2baa78bc5d11e21 0x6343074f19885e 0x3c763f387989e37 0x1b4a78fc7170da1) (w 0x1843054f2189aa 0x3c9613086c29e47 0x3c9e255812f0bd1 0x67a794c3bf0da1)) (q (w 0x1bdc6e94f2b80f6 0x10b41d94dd39dca 0x1184066822c9dcb 0x3cb62e88d7e819b) (w 0x2db2797c4f30c1d 0x3cce2e88f318292 0x147a79ac4390765 0x13b41094f378b5a))))) (q (q (q (q (w 0x3cee277851a9e73 0x1f5279ec77d1e21 0x8f42454d159a2a 0x12ac170819a9e7f) (w 0x3d062ea85f485c3 0x3c4a70ac7171c29 0x2712789c6950302 0xcbc39549c58132)) (q (w 0x3d162ea8bc29e87 0x2e527a3c6cb0da5 0x3c442584b958d22 0x3d2e26385149e93) (w 0x17cc7a6c77d0f99 0x145a7a7c54f0aa6 0x13ac3734f518132 0x3d562168c6c9ea7))) (q (q (w 0x3d5e33282610d81 0x3d661b985a30ec1 0x1d827adc32d0e55 0x17645a14f5d86de) (w 0x2c8e59187d89ebf 0x2d8a7b0c7db0f31 0x2ec0804f638292 0x6727b3c5c11ecb)) (q (w 0xfec3cd42a7854e 0x13942d68f4a87f7 0x3dae127848a9ed3 0x183404685790a2d) (w 0x1a0c3584f6d8302 0x3dc627c86069edf 0x3dce6178ce70615 0x3b227bac14d16c5)))) (q (q (q (w 0x11841f34f77898e 0x3dee2eb86089ef3 0x3df6533878914dd 0x1b3a7bfc7810d9d) (w 0x3bd43674f818e32 0x3e0e3c08ef58da6 0x3d127c2c5c30a3d 0x2340d84f87827e)) (q (w 0x3df27c5c17f1f13 0xfe47be4f8d8f3e 0x2dac1f34f8d9f1a 0x3e3e3f08b5696d7) (w 0xf8a7c8c65f0be5 0xfc0d74f93857e 0x16474d4f95806a 0x14c43504f9780ae))) (q (q (w 0x3e6e48787969f33 0x6c27cec62b0fa5 0x217c15b4f9f8146 0x3e8e19382b29f43) (w 0x7262ed81c90231 0x3bce7c68ef312cd 0x145a7d2c42f0915 0x5c4604fa7812a)) (q (w 0x2a3e5478013001a 0x183430484f51c95 0x3ea61a5874e9c97 0xe8e15483a30789) (w 0x2bd21e2c379169d 0x1041594b4f8c76 0x3eb636783251f57 0x1f343bd8faf8da2)))))))) (q (q (q (q (q (q (q (w 0x3ec63ed871716ae 0x3152597c6cb165d 0x9546004c558b5e 0xc2c5e48e089803) (w 0x48c09a880c9c13 0x3ed631d8c4a9f67 0x247a7dbc6f70f2d 0x175c5ca491f8212)) (q (w 0x11f47b94b958ca6 0x10640ea4f7388fe 0x16ac2db80128833 0x1bc437b8ab89f73) (w 0x3ef6208830a9f77 0x3efe3e887cd065a 0x2b0e561800d1c69 0x37a71ac2331db5))) (q (q (w 0xfc41f2805b02f6 0xbc175405b960a 0x1064113402f8072 0x2ed621c8bb481bf) (w 0x38427885870c1d 0x3b6e0c1860c81c3 0x11725a4c65d1691 0x310222ec2ff060e)) (q (w 0x15340594c418516 0x15363c889f88167 0x331a47bc8f70335 0x167c60e4fc18d12) (w 0x3f1625b86d69f87 0x386603c836d1c31 0x182a7e3c6890d61 0x1e244f84fc98306)))) (q (q (q (w 0xa346da4fcb97fa 0x6445ae4db58516 0x3f2e7e589f896bb 0x27e27e6c2a91b6d) (w 0x122a4f8c9f10f12 0xb146564fcf846e 0x3f466d9819a995b 0x331a5c8c7e11721)) (q (w 0x6827e9c63d0472 0x3e5c0d84fd580f2 0x3f663c283c89faf 0x3400980170511) (w 0x3f761568cda9fb7 0x36fa7efc5d11785 0x156426a4fe18d96 0x1a6c34e8fda9fc7))) (q (q (w 0x18ec2f349e793ce 0x3f962d086b69fb7 0x6827f3c1630c1d 0x160427b4fe9848a) (w 0x31044e34feb8dc6 0x131c2fc4fed9f96 0x3dbe11f8f6e9fdf 0x2bf27f8cb751fd9)) (q (w 0x18e42cd4ff38fc2 0x3fde1fb879a9feb 0x33bc7fcc80512b9 0x33fa677cfcb138e) (w 0x39f2411c0831046 0x199c3e84ffb87f2 0x3ffe5a088629ffb 0x193a800c5790d91))))) (q (q (q (q (w 0xe9c68050038a7e 0x401625b8ebc9a03 0x1ed2803cb7b0bcd 0x2064217863b1256) (w 0x1f9c67789f513be 0x3f2c4e387990fb6 0x278c37a8db4a013 0x32f46ff84f513a6)) (q (w 0x5240a1895d0512 0x1ed43158b631dae 0x218c5fc892b1306 0x10bc6208ff11032) (w 0x1f6c3f389f513be 0x40244eb85d10516 0x3f2c4e3854d13b6 0x2f5c4e1495d8f32))) (q (q (w 0x272a4aec95d1307 0x272a4e1c95d1cea 0x25764e1895d07e6 0x9542cf87d70919) (w 0x27b43ee89f913be 0x279c41a49c392ba 0x123423589a3031e 0x277c4e982551e5a)) (q (w 0x1e643ee89c313f2 0xb6459f886b112a 0x27b41b7854d13b6 0x272c7f689f512ba) (w 0x1f1c75e49a387e6 0x274c4f184c71eee 0x268c37d86ef0f32 0xfcc4e58fed13ea)))) (q (q (q (w 0x15344ed895d13da 0x318c4e549a38f3e 0x27b416c836f1387 0x268c4408b3f12ba) (w 0x13ac1ea8c0e9347 0x1e7c4e989e31b9e 0x276c4d186fb0dde 0x260c4ae89ed0a9a)) (q (w 0x1e76202879c9347 0x271e59f88810761 0xa224d1c9a31ff1 0x3b14626851b0996) (w 0x1a44e989e309d6 0xb6416b86fb0dde 0x276c145828d06de 0x2cfc4ae89ed0a9a))) (q (q (w 0x18ec5d542899102 0x270c14489828517 0x268c67789d68513 0x5dc7af42898512) (w 0xa2614489f0851b 0x1de216cc04109a9 0x34522a6c71d0b7a 0x2e1c4bb495d8cc6)) (q (w 0x172436349839106 0x174469f49a384fa 0x272e2288b769387 0x17d24e9c3f11841) (w 0x124c1f249d78cc2 0x3e344b344938362 0x276e2b08f4292cf 0x272a4efcf2712cd)))))) (q (q (q (q (q (w 0x15447a749cb8fc6 0x279e32b8afe93c7 0x39724f6c00f1d49 0x1f743cc49f18482) (w 0x27e63808d6093eb 0x259a57fc2431cb1 0x1f9452942e185c2 0x2fe61288e1894a7)) (q (w 0x5821e6c36b0799 0x37aa0adc15b0012 0x2844a941618c8a 0x23c5344c419426) (w 0x4246234cef9426 0xa861508db6988f 0x345631686390a55 0x25aa6b0c0171c3d))) (q (q (w 0x178a611cc671846 0xa243fd4c27984e 0x228e45188f48ff7 0x1b2247ac5590fa9) (w 0x155c16c4c678b8a 0x1e343c98aba9b6b 0x3c003815e9bd7 0x387e0aa8e369c33)) (q (w 0x96c0ea4e378bea 0x2a9a0eac22d045e 0x2702117c6890d06 0x8be11789b30d02) (w 0x1f4a72cd0010d85 0x19943624e5d8cce 0xcfc3b04e758b7a 0xc544fc4ea5866a)))) (q (q (q (w 0x1ed2793c75b0ec2 0x9447324f438862 0xd4c1958fbc9ccb 0x8a45a981fd03fe) (w 0x15402c860c86a7 0x24b649687d896a7 0x3e9a7a7c4eb1889 0x9ac1134f5f8992)) (q (w 0x16fc2d9800c9f1b 0x3ef639287cc9f4f 0x1ac27e5c7810bf1 0x33a7f6c6b50a7e) (w 0xa2464240cf8512 0x29f61448a7c990b 0x1ffa002c2890009 0xa2440647ff8512))) (q (q (w 0x32561448c94901b 0x21d2404c2891011 0xa2443b48758512 0x21c6144887090ef) (w 0x21b2403c289100d 0xa2417e486d8512 0x20de144883685fb 0x2d6a439c28910e5)) (q (w 0xa246f94b5b8512 0xdde14483769be7 0x4126c8c2891b21 0xa247d941058512) (w 0x3ece2c78b5a8513 0x2ae279fc46b1e7d 0x3fda7f8c7350e72 0x51c5344ff98fb6))))) (q (q (q (q (w 0x221c46b50018276 0x864025880ca013 0x4c40ed8121042e 0x85c0258218a017) (w 0x48c14481bd0097 0x212c46a900b2006 0x3fb42b5852b10de 0x215438186b10d6a)) (q (w 0x235644b8b33111e 0x2d6a801c6190d41 0x2a2a1b4cda706d2 0x2a6a805cb631912) (w 0x1ac4315900b1912 0x46c24588971666 0x11ac3ec872d0486 0x402e3c787910d12))) (q (q (w 0x2ccc358862b0be9 0x2a4c2e8848b112e 0x90c08d900b1546 0x1e243c8868908d6) (w 0x403657d83e2a017 0x11ac121900b18d9 0x403e0978c6ca017 0x1cb4644880512e5)) (q (w 0x402c807878f0fb2 0x404623582430d12 0x1b8a809cfe11545 0x21ca80ac6cb057e) (w 0x15ac2cf88d505f2 0x1ac435a8fed0c76 0xa6444b8b331ade 0x284c2458c6d1242)))) (q (q (q (w 0x2aec8098a81202a 0x402c80789672022 0x1f64381872d0486 0x1e3c3c8868908d6) (w 0xf5437342f98f12 0x1e7c6e784eb10e7 0x2a0c2d0895491ab 0x402e144852a9243)) (q (w 0x11ac17c8e011271 0xc743b942f98486 0x29f440e4e018652 0x167c496481d8106) (w 0x404e2cf8760a023 0x405e33c862d198d 0x5c00680131219 0x20342954aad955a))) (q (q (w 0x163c26c8504a033 0x407613a84a4a037 0x1822488c9110f2d 0x23d280fc5d90312) (w 0x1e9433948f58aae 0xbb2810c7cf0faa 0x1f32811c2f30066 0x1e2c55f50258efe)) (q (w 0x2642814c789204f 0x40b6097902b824e 0x812817c27f0d91 0x6aa818c32f065a) (w 0xf82819c18116a6 0x40d63c2818307e2 0x183281bc1831069 0x1b5a81cce4b09f2))))))) (q (q (q (q (q (q (w 0xc1c22d503b855e 0xfac657503d85fe 0xb0427a86e4995f 0x19fc33c8ccaa07f) (w 0x1cfe19d873ea083 0x410e2ae85530d81 0x3bc2064c32f0191 0x12e480c432f885a)) (q (w 0x13240a585fa9de3 0x6d615a81b4a08b 0x2b3a787cf0f1231 0xed2563cac70f12) (w 0x1943704acf8236 0x227c27050478dc6 0x13d478d44e19996 0x3c6e0c183e2913f))) (q (q (w 0x6ce0d881090365 0x672824c23b0341 0x17447b8504b825e 0x1c445ad504d9e2e) (w 0x271e4e382dea09f 0x1352828c7eb1935 0x3eac3675053807e 0x1c1418190558da2)) (q (w 0xfc474043038e12 0x5dc09f81ae8e0b 0x3a060c181b08e13 0x415e01f810b0961) (w 0x6ac0a3813b0961 0x353c3cb505984de 0x416e2e88f909a9f 0x417632f85d11dad)))) (q (q (q (w 0x417e212842b10ed 0x2ce424450619a2a 0x418e31d8c909673 0x1232832c4cb0a31) (w 0x18cc3d8506784aa 0x41ae0c183e4a0d3 0x6aa836c07f05bd 0x3e2741c60b1d06)) (q (w 0x194791506f816a 0x23f643b88fc9e47 0x2d6a838c06509f1 0xebc24750738e66) (w 0x2ff41fb8302a0eb 0xa5c1dc43038f3e 0x41e60978b80a0ef 0x123a83dc1490359))) (q (q (w 0x37ec2474b35966a 0x5f411a8e4a9bf7 0x2140d8507d84ce 0x123c5f482dea0ff) (w 0x42064098c7097d3 0x13e23ebc8990fad 0xa5c36a508380be 0x421e21183b2a10b)) (q (w 0x412181c303158d 0x201c478402b8056 0x16a645f85a8820b 0x17541d481850881) (w 0x14342a286b68883 0x1ffc43d48bf8b2e 0x2b1e1ba807700de 0x1432844cdcb106d))))) (q (q (q (q (w 0x1714360508b80fe 0x423e1b78488a11b 0x42460b3816d1019 0x1eca849c29b05b5) (w 0x425e5ad90958852 0x3e9284cc36b0911 0xfbc2534fa584aa 0x427631c86b6a137)) (q (w 0x1d8a84fc5710d1d 0x15bc28250a18a7e 0x119443a50a38ad2 0x11e484d50a588d2) (w 0x1f943338ef6a137 0x42a60a88bdea14f 0x1dd2855c5110dad 0x2e3424450ad8b92))) (q (q (w 0x27464e88796971b 0x2d6a857c03509a9 0x145a858c9f10b2a 0x9c483d50b38b1a) (w 0xb461d482d0a0f7 0x25da85ac2571e15 0x4d464a50b79652 0x15c42b48760a173)) (q (w 0x221c46b864c8ae3 0xb7c19a82b68c9b 0xf40ac488785b6 0x2b020accdab1b6e) (w 0x70c11248d78eb6 0x2da464e83e6a177 0x327618187e5094a 0x1de285ec5c30a29)))) (q (q (q (w 0x136480c50bf8e2e 0x3e8443844d98976 0x406616486e49f43 0x11cc23b82910615) (w 0x430618183e107c6 0x430e14c842b0771 0x1f6264ecdb91939 0x34c0334db98e6e)) (q (w 0x431e1f881aca18b 0x43261b3835f10e1 0x432e32286331995 0x4336231846710e1) (w 0x1fea15bc861056d 0x21862f385e90a8a 0x433e4df86671301 0x274a6d5cdab1465))) (q (q (w 0x27ec4d08ad504e2 0x2b6a4e9c30312fe 0x41dc6aa4dab9b56 0x41de38b8b570846) (w 0x12e625c84dd09b1 0x1366326854b2141 0x13627d1c0391f45 0xee226cc5710c26)) (q (w 0x1422850c299086a 0x1b3a26ec4dd00e2 0x1c9415950d18ef6 0x43561b78762a1a7) (w 0x435e5138b111d79 0x2c5a185c3030615 0xc0c61f4b178606 0x2476181891c987f)))))) (q (q (q (q (q (w 0x30aa5e4c3031791 0xc0c21d4c2b8606 0x31a61818c688877 0x2d5266ec30319b9) (w 0xc0c6a14b558606 0x30be1818c2e9a87 0x32240c3030901 0xc0c51a400d8606)) (q (w 0x2da61818b68946b 0x4a635c30318d5 0xc0c00b40138606 0x38ae1818e2a802f) (w 0x3092736c3031cd9 0xc0c6104c258606 0x37a61818de89843 0x10f2765c3031d95))) (q (q (w 0xc0c529443d8606 0x3dce1818f7294a7 0xf127dfc3031f7d 0xc0c7dc43c58606) (w 0x38261818e089f73 0xd4a7d3c3031f4d 0xc0c6b043538606 0x35861ad849e8607)) (q (w 0xf9286cc00d1235 0x5c46950db8316 0x16ac7dc800d21bb 0x16ac6c350df8b6e) (w 0x4c47c50e18b6e 0x3e12871c00d002e 0x4c86c4f858146 0x1c6c36850d9802e)))) (q (q (q (w 0xa3c1e450e5854a 0x10fc1e250e78526 0x128c23983c4a1d3 0xf1452750eb8952) (w 0x293e875843f1a86 0x1eea876c0b50085 0x4c86e50ef885e 0x10ac43a50dd801a)) (q (w 0x4bc51250f1884a 0x4bc51650f392e2 0x4cc4b150f592f2 0x1d7287bcc8d12b2) (w 0x10ac5ad50f9867e 0x32be1548caea1f7 0xc2a87ec39505e5 0x8140ff80b90386))) (q (q (w 0x119c5ad50ff9792 0x11fc23e830aa203 0x426e874909a88fb 0x68435a80692165) (w 0xb60168860a167 0x3400b80130031 0x218619287d48033 0x14621a9c1c106a5)) (q (w 0xb41da50e98aa6 0x16fc86e402d8bd2 0x4416239830aa207 0x246a883c63d1341) (w 0x36dc4fb51098212 0x426c875510b851e 0xd4a84dc7e504da 0x11dc882417382e6))))) (q (q (q (q (w 0x3bc625d8ef086a7 0x441608f812d1019 0x2e0a0b9c01502e5 0x1c1c80a510d88fe) (w 0x16c4362510f965e 0x1fb461051118fc2 0x11f4650830a9843 0xc5e18b829e9943)) (q (w 0x2ada889ce2b0949 0xde46345115965e 0x2d12875d0eb19ba 0x2d1660286490872) (w 0x1b8a602cfeb0dc9 0x4a44bd4feb8e0e 0x32c43b05117933a 0x446e3c888d8a233))) (q (q (w 0x2afa88ec79311f1 0x1f747fe511f8f26 0x44861528cda9ffb 0x1b8a050c0a121f9) (w 0x19544c650fd8e8a 0xa9e15385e8a247 0x44962d985bf1319 0x1b227f2c2571fc9)) (q (w 0x44a63f091278b92 0x4442895c6991319 0x1d1c3ba51118d32 0x44be392830aa25b) (w 0xe8c6878cdb0615 0xbc417a8345185e 0xe8e13a849e868b 0x343e3698fe30da1)))) (q (q (q (w 0x242a898cc952081 0x2e241a251339132 0xfc7f143458552 0x33aa7f1c6d30da2) (w 0x1c3c82751358c76 0x19543328016a09f 0x44e6899848ca26f 0x44ee3b1856b0eb9)) (q (w 0x1ec1b98ce9033d 0x382e705819e99d3 0x142a89ec4d51855 0x944674513f9156) (w 0x3c963338f2499d3 0x448a875c27921d5 0x130c36b51238cca 0x15dc27d51418e32))) (q (q (w 0x3a1a8a1c51b0a3e 0x132c36b4e87896e 0x16dc4c651458556 0x45263c08c2aa28f) (w 0x352a8a5c78f14b5 0x1a0c783514d97ae 0x3a7e12b8e9e9e0f 0xcba8a7cc7f0961)) (q (w 0x2ad28a8c97716f6 0x62c46951538f22 0xa5c65d5155830a 0x45663c78a3ea2af) (w 0x1e3c554515b9496 0x457e39a8b5aa2bb 0x4586322863316b5 0x1ada082c1050e25)))))))))) (q (q (q (q (q (q (w 0x2caa8b1c2530b4a 0x25de4bb863d0492 0x37ea595cc952199 0x4596128807b06e6) (w 0x11fc1f3516792a6 0x45ae2de86c8a2d3 0x43aa8b6c5b90ef1 0x321c46650eb87de)) (q (w 0x45c65ba832ea2df 0x4054887835507c9 0x16943b05173857e 0x2dd4594802ca2eb) (w 0x95c1b9848c805b 0x169412b8b3722ef 0x44c67fa9130a2f3 0x26328bdc68115b1))) (q (q (w 0x3a9a8bec6530cc6 0x401c197517f88d6 0xe9c87e830aa00f 0x460623e83e70f06) (w 0x1f32843cb75210d 0x434639184c321a2 0x180435a859309c1 0x20f44238aed11da)) (q (w 0x2aa2270c19b0f26 0x4cc4d04aed9ff6 0x1d6c65886b4a307 0xd1e1a38b689963) (w 0x46161ab8beb181d 0x3462613c4b7184d 0xd4460751878b42 0x462e3a784f72313)))) (q (q (q (w 0x3f528c6c9052025 0x322c56e918f84a6 0xad4607519184a6 0x217c864519389ae) (w 0x6728cac88705be 0x12ac7784c5798ae 0x46665078bbca32f 0x18ac3e390050bc5)) (q (w 0x466e2c28ca0a00b 0x1d3a8c2c2c52309 0x461623e91852336 0xc2a8cdc3250565) (w 0xd5c5f5519d81b6 0x135422788f497d7 0x1b3c36880411f56 0x352a7d5c6cb0e2e))) (q (q (w 0x1cdc5ad5199a332 0x1b4a8d0c593233f 0x1b4a869c6cf21a6 0x1de28d1c4cb0562) (w 0x38ac26183030b5a 0x469636886cf0f4a 0xbca8d3ce151c55 0x46925c4cb89078a)) (q (w 0x1c5c6838e150ef6 0x132c1558f469c2b 0x46a63c88a84a34b 0x46ae132817b1a69) (w 0x1b928d6c34b1959 0xd4c1ef4feb9fd6 0xc2c5f586e4a35f 0x2bee1d383cf15f6))))) (q (q (q (q (w 0x42fa5f5c3ef2135 0x2c5c889509b8b86 0x313e62783b8a17f 0x46c63b887451a85) (w 0x1f42624c4c31891 0x1d0c6c351b38cb6 0x46de38f830aa36b 0x8140e280c31319)) (q (w 0x1d0c77451b983fe 0x3406680830a9dd3 0x46ee0978255198d 0x46f682a831d0da1) (w 0x46fe3d2865b0fa5 0xb628e0cf611a95 0x1dec36786d111ea 0x341e38b87db1a0e))) (q (q (w 0x3e28e1c47d0459 0x11f46e451c58b5e 0x3e41a4839a9b93 0x5ac27051c78202) (w 0x29bc2fe89c1045e 0x11f448e51c9959a 0x11f43c18afaa397 0x4ec47c4afba396)) (q (w 0xfe40d682351f16 0x35261fc8d48a39b 0x12228afc73722bd 0x20cc89851cf9122) (w 0x5b40b3884711c6 0x179c67588cd1652 0x44be3d3912ea263 0x255c016883f231d)))) (q (q (q (w 0x17f4644918504ba 0x58c4fd8a6f156a 0x3192016c16702da 0x2b94153875f0ace) (w 0x210c000806d120a 0xb4396819b09c2 0x405c5668a6f1912 0x447c55a89771342)) (q (w 0xdbc3e9870d0e4a 0x46ec31c862b04aa 0x3192016cab52332 0x1b457282a709be) (w 0x27048e4816b0002 0xa9e80b8acd14de 0x211c41990910335 0x17a42b288cd1a2a))) (q (q (w 0x1b4425b84c30606 0x1dec3d287bd0d9e 0x46ec31c82a7005a 0x108c5428acd14de) (w 0x1f7455a825517da 0x46643d68cd106de 0x1c9423e8d00805b 0xd0c3af42a78fa6)) (q (w 0x232444c890520ce 0x1b3c25b85e9119a 0xccc153877b0f7a 0x18e4353887713f2) (w 0x44c44d08d150c56 0xb4216867f045e 0x2fb4211842b084a 0x2ad42fe8255202e)))))) (q (q (q (q (w 0x2b3453789fb0fba 0x46643d68cd106de 0xc0e386875e805b 0x47043cc802d0ff9) (w 0x1c8c33787cc805b 0x138609787fc89bf 0x4152016ca17005a 0xb22b3c7cd0ef6)) (q (w 0x67a016ca330f22 0x1e4401647fd80da 0x95403f8e2e805b 0x2b9612a88ac92ef) (w 0x1f525f6c2730d91 0x31965e487d1225e 0x45a2680c70d21a9 0x62c8c55017858a))) (q (q (w 0x11fc65683e70e92 0x13548695091858a 0x1fc1238dfaa25f 0x1b8416484f69bf7) (w 0x336a898c74f0dc6 0x2afa430c72510c2 0x135c26d82b5181e 0xdbc12a8ae517b2)) (q (w 0x1f240a38d3889b7 0x3af486986d304b6 0x401475b84b71382 0x24245948b330bd2) (w 0x32243968f5d1202 0x1eb466891990d96 0x25fc88f87dd156a 0x233c4d086fb09b6)))) (w 0x46643d68cd10b3e 0x402a26dc7dd156a 0x18e431684dd2036 0x4dd8bc2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(21,207994783005536658841307095046),(22,76473745379914300399460424),(23,6789194545579405975685),(37,86441664369572614550798343),(45,7600927857560291246223),(80,8892235968219517862033),(89,9887945740058838016004),(100,1067465272343003277),(102,8191075032088661450767),(103,389300641935207681905832873525591345864708),(111,4503234731599910820776388678795406),(112,571993285661066193087746924678),(121,1121523314164293729),(122,16710533144),(130,33853944816841031409844268),(146,10330320812410021150725),(156,108312969494662),(172,76472380379406792505098386),(173,954862087519273109),(176,1711436583582441549),(185,549711874266461908909560070291),(188,828749752879423623),(217,828750302635253896),(218,1071983720074371111),(228,8080475631340185878675),(234,4503234731298638596562915014361230),(243,837758051981418645),(252,66800826099900788803485832),(264,3579091735397427052573),(265,112713432350856),(279,117658348167263),(282,828750302635278469),(324,15089819494550180372486),(325,4612122914324513988628),(326,1040449724912705683),(335,1315075283132653572),(336,1139516820744937641),(339,626473225859542498252908912797),(345,810742502202318980),(347,1842028325774876678),(357,1035923583082487942),(360,7748348669620493910163),(364,954875284611965093),(368,382842804113686548),(380,4685909879624235917343),(382,1806001728584532012),(385,13577871053491706396720),(389,102266259734690),(392,114859759342597481028755488),(395,1315084628981489668),(407,1387155418836803613),(418,1139511872942579848),(419,77380587498734498214191266),(425,106115691282594),(436,1248986025796747394734326425294449235749904430),(443,277330607695589446404865884176),(463,8855301951524280041616),(465,58337681405931764137042065),(482,869296994543542434),(486,4612194975767178092576),(491,16711360564),(493,1445708812874547232),(509,140754200043701),(510,16711139392),(511,77379369968584137202663508),(519,1878035133500973082),(523,186930197864468),(524,981889732597473426),(526,124258908332187),(527,1711436585461260333),(541,869298644079460514),(542,77378373727300121617735825),(544,117108659953811),(553,101167217877149),(554,1121513967375269952),(558,1135012671898681519),(568,14757962747159198941214),(574,105014904504479),(576,7084378486152579170452),(585,77680605182205977531957384),(590,68010194889103056108527801),(598,12101573076292473528387),(599,887298196832829572),(600,896305396087570564),(601,950348591616016516),(602,124804368744580),(604,2150158273491421285300415744196626),(606,1126004373065261210),(607,1459212463857246212),(618,954875284611965060),(620,500916249433730844350698202408922258997276),(621,2865990165142381681932466151267288774034661396),(622,3657466509564528242338971407261137930371276821),(623,1153060609606656157),(624,1121465582152491029),(625,12027736550504854511622),(635,963883583378350214),(636,1035941177416278150),(637,1035945575865442438),(661,15053020595190753755202),(663,923326993851793540),(665,932334193106534532),(667,986377388634980484),(668,119860593524899),(678,9445872508951267483824),(687,127008023060627),(691,77380587570808034633810088),(696,13577312602189103489072),(698,12080308276),(717,12987016787981905797152),(724,2271892347914856037619194541916176),(750,981902380739747986),(757,3394583752918306299933),(758,279803768797938284000541147144),(769,136901614051380),(770,122608969900183),(779,1878052727834763290),(806,2515281263158786803703400460992540),(839,2555846082063747991168796903096350),(847,137454121820307),(862,9335178524913900683425),(878,1121527164602957950),(898,968380033495408788),(899,131957435981998),(900,7933059319581075726472),(901,138555311210682),(905,1639371844329504812),(906,1639378441399271468),(915,169882935984188),(917,1135039063399170220),(927,13503521126143398363185),(928,13503584176538181550126),(933,131957436235982),(934,131957436235950),(935,131957436039342),(936,131407076245678),(950,15168282788),(974,139104932602009),(977,9150310206077084893214),(981,131407076188334),(991,11275001896),(992,9482765988851342614706),(1003,6510967953698156456450646360850464),(1021,22972247214609227875139588),(1022,10330361346455935041543),(1023,1769950938648330244),(1024,14362771508),(1025,14227791956),(1026,2039961),(1027,1751958533056086060),(1028,1823994134176776196),(1029,3318039),(1030,1842008532686258180),(1031,7748447747163028619411),(1032,16913186940),(1033,1589788262325714952),(1034,124259109470341),(1035,117660630114368),(1036,3547445),(1037,4868332964281059952614886513688712),(1038,178283314408939000453610389508),(1040,3318025),(1041,1260136399559269751729759626670037723579990020),(1044,3318029),(1045,3350797),(1046,3481873),(1047,3547409),(1049,10330559509787811454981),(1050,122060220833942),(1051,25994340227052891329839108),(1052,1153060608666992819),(1053,3350807),(1056,235299515310100),(1058,3514649),(1059,3547417),(1061,3350811),(1062,3416349),(1063,27807507699133690547486740),(1064,3514653),(1065,3547421),(1066,3383583),(1067,3547423),(1068,3318049),(1069,3252517),(1071,3252519),(1072,1153060607996166317),(1074,8302025743298712887456),(1075,1445673074249875464),(1076,864776896871931929),(1077,3547433),(1078,1769972931565568044),(1079,14352044320389790793794),(1080,1783483730447679532),(1081,1071983718196256919),(1082,1819512527466643500),(1083,1842030525603495980),(1086,9335174030111373131952),(1087,16711139380),(1090,66499000599473590939918484),(1091,732949363142068955020605325318),(1093,257511175503540295367743766536),(1094,80273342496875),(1100,3547457),(1101,3252549),(1102,11843025890646184722440),(1103,8523395679382683246727),(1104,3318087),(1105,2990417),(1108,3023177),(1109,3481929),(1110,279803768023161506162335227924),(1112,14942340130748496445506),(1113,1860038329325281306),(1114,29319845709414272392757277),(1115,3318109),(1116,756685010740740136),(1117,900800198816596040),(1118,66497856775239681491239059),(1119,871608923411475771952847912968),(1120,954843394345042004),(1122,936859236566343813),(1123,563009333223923732),(1125,37783101313542317509255200),(1128,864771401797632064),(1129,1134987379439861884),(1130,9187550532426694041801),(1131,111230030337156604477898832),(1132,80273342496894),(1134,12950091770787864870978),(1135,1080944183911415920),(1140,68725181423645),(1141,963850593599782998),(1146,1153060606586691772),(1147,19647332235236435579551764),(1148,1035908187637710950),(1150,1652879341253935148),(1154,3481969),(1155,684627416702812184),(1158,1008886589873487968),(1160,28253823080),(1161,828761849185149061),(1165,810728206269186100),(1166,1040435979876663446),(1167,8191075032088595030158),(1168,9298059812248247607377),(1169,75261240684760147736109080),(1174,314470926191642825358326612016),(1175,8892371098750474723463),(1181,1139534965237235890),(1183,169335864131637),(1198,9445872500153832145056),(1203,548888),(1204,1134992872366907445),(1211,240188780329932567419241570324),(1217,1391665616876118045),(1218,1085491219550249096),(1222,1117012568181407864),(1233,9445818456959444263057),(1234,711649014467035166),(1238,12349366422),(1249,1139534415213011092),(1250,1085491218744549509),(1251,31434285157986374970015752),(1253,1139543210634780829),(1255,3136239255646682480669),(1256,4464580475937247166496),(1257,9445602229744121905176),(1259,1013427028240867476),(1261,138554573168781),(1263,186922681524277),(1265,1153060607123661005),(1267,1153060609002791125),(1269,8855473082259450224692),(1270,1035946125218201747),(1272,1441187618040832017),(1274,16980582625),(1276,37480722203628425615786028),(1280,810733703222796349),(1287,16980582593),(1294,9445818456959444811983),(1301,4686035998005518393373),(1306,77378373745326614956474513),(1313,981897982156210240),(1319,77380587377133458709299360),(1321,9335065917328412917905),(1323,106389641527147772022104089),(1324,118211593429015),(1326,846777897163571333),(1328,99136086640987943144554504),(1330,240188176051521727687804821529),(1332,1116972980930379896),(1334,27808430103891370167140360),(1336,257520848017045989605989679112),(1342,1751936540138848260),(1351,981901280825409620),(1359,981902380337037398),(1366,1008926177124515936),(1377,1080983771162443888),(1379,152458630924802334858062705820768063848457),(1381,16711491737),(1383,169334790332452),(1390,2892057),(1391,29319919527889374464344072),(1392,104465954152598),(1393,6383316631413488566420),(1394,279803768023161519357078741012),(1395,136903425425432),(1396,10330415389651463372805),(1397,1387155418501259289),(1398,9335174024058354057312),(1399,3416445),(1400,14056855885013754445856),(1401,4612172460519766851664),(1402,4612172460519766851616),(1403,9298023808193998979227),(1404,131401304367238),(1405,4685791280265271776764225809277078),(1406,1153060609606951132),(1407,4685968444011913281567),(1408,544759509646406076895413289100),(1409,8302025743298779676831),(1410,113260906021007),(1411,3383679),(1412,1013428127551529110),(1413,959382182840926341),(1414,959382182841196677),(1415,1387141674135953433),(1416,1067452076055724084),(1417,1157564209166024768),(1418,1157562001754161216),(1419,869299742987010207),(1420,7121271962204766388360),(1421,176475173322772),(1422,1157562001888608320),(1423,11806208974137992675345),(1424,29319919505397767626555414),(1425,38387453493361538668937248),(1426,3121461),(1427,1157494381789249600),(1428,3416405),(1429,2150098845719631791801134055735300),(1430,101709120864280),(1431,15503769769),(1432,1040455773166575782),(1433,3514721),(1434,29319919527907518755242016),(1435,1445708813008764960),(1436,1391648023146627120),(1437,11400380605617169367072),(1438,15348127970173423058976),(1439,3481897),(1440,229251731456020),(1441,1040449725517078678),(1442,563009332753899549),(1443,1013428127752511638),(1444,1013427028241260745),(1445,999917328266420359),(1446,38387453479834795660148768),(1447,4612172460519766794272),(1448,990909029768831124),(1449,122060220211335),(1450,105015844151461),(1451,1153060609002799292),(1452,689132665060360244),(1453,262470492037476332793191841836),(1454,968375086901174407),(1455,846777897163399315),(1456,7933005284632488460420),(1457,120960709206164),(1458,104465953898643),(1459,16643981399),(1460,77380587498732848208527522),(1461,96720633357740580454924320),(1462,1139527817807241364),(1463,62870636653085369849487502),(1464,9150310226421875671070),(1465,136901815607429),(1466,3416373),(1467,9445872508949925167261),(1468,154485410668564),(1469,2793781),(1470,382843355278901268),(1471,7084252354570109820981),(1472,229252201357332),(1473,855785096015585430),(1474,29319845709414273399390228),(1475,3514709),(1476,7121280983148990349448),(1477,1153060607593250925),(1478,4464580475937247166512),(1479,1013428126947205270),(1480,1139543212849635536),(1481,116010826121366),(1482,1139534415481462938),(1483,57429880105953286979477646),(1484,9445872500154973159629),(1485,29319845686869884097691656),(1486,828761849185075333),(1487,15167946821),(1488,8892199939422498898056),(1489,563009331076177940),(1490,19647258394216945212899348),(1491,118211795779732),(1492,11806479192864883712025),(1493,563000534983155732),(1494,563003283292266516),(1495,563003283292266521),(1496,169882935853116),(1497,4612100382582011887636),(1498,1711436584387518493),(1499,1481701871268839432),(1500,72845455256526777146785932),(1501,1017935026519163058),(1502,12885614656),(1503,959379434061930644),(1504,999901932284960910),(1505,117112082866324),(1506,176475643224084),(1507,7416311777694326096017),(1508,1139514621251829917),(1509,7416419867933875028113),(1510,117112082432133),(1511,124258841370820),(1512,15168315597),(1513,8855455092055700259016),(1514,113260906135695),(1515,2039977),(1516,279796513545776008663348224020),(1517,9482765988852080984242),(1518,89464347903039054343880729),(1519,120960574455941),(1520,169335864074260),(1521,3121473),(1522,4612100385331395133472),(1523,209460992057380),(1524,257511175429753319072771342344),(1525,9335065917327406284959),(1526,9445746396615687774361),(1527,124259109773476),(1528,89464679944432381115809817),(1529,120960574963913),(1530,1017933926738911410),(1531,563000534983155748),(1532,2398355975300804935697),(1533,1017930627264094341),(1534,2039989),(1535,10201260056),(1536,711652310518341665),(1537,15168208933),(1538,8523413693230765883526),(1539,671105070129446965),(1540,66498779337604652276875317),(1541,105565935476894),(1542,117111948648584),(1543,15503769766),(1544,1139531116677685405),(1545,11806488200064138477599),(1546,11806488217657465503775),(1547,71333560125763488272449669),(1548,3449161),(1549,2892105),(1550,257520848017045989606123896840),(1551,257520848090832965900962103304),(1552,72846082535910471099482269),(1553,900803498021822473),(1554,9335137974922450845856),(1555,59543433953165718772588552),(1556,1013428127752904902),(1557,1135039062660972740),(1558,76171182140342292813521032),(1559,1139514621721690274),(1560,3449129),(1561,959382182504931349),(1562,117657945759768),(1563,208923115102268),(1564,229256563753020),(1565,194072191664188),(1566,4612122918174146920480),(1567,9298240001319292731525),(1568,9150490359409638965264),(1569,136901345706132),(1570,123709756727494),(1571,118210788761747),(1572,139103389196489),(1573,229254349103172),(1574,14430027923),(1575,1265544484197007380),(1576,3449113),(1577,2629913),(1578,71939277553794800009076881),(1579,257506036793989630105254789128),(1580,13577880060690827116592),(1581,137454121795771),(1582,124259512541371),(1583,1117010915222388856),(1584,1445673074249875476),(1585,2040001),(1586,9445872497402972487837),(1587,9445746396615218036881),(1588,869298643609600157),(1589,869296994543485073),(1590,2398355985748044546068),(1591,1531274456545533977),(1592,12987016787981905764384),(1593,4612122919274463854624),(1594,1544788004811014176),(1595,27808429941757935089778696),(1596,4612172442925433061408),(1597,4612172442924828983328),(1598,16107044951),(1599,109413756452999),(1600,3514697),(1601,2695465),(1602,314470321470415540720478142508),(1603,1950076232515354632),(1604,136905171460193),(1605,12987016787982039646225),(1606,810733700538114069),(1607,8338666980381257539604),(1608,4612100396326712680473),(1609,58033088484009311853781017),(1610,1787965337157812228),(1611,9445602263833815408807),(1612,563000535318700052),(1613,17181909185),(1614,42540427871886547525338012638814404758),(1615,17181909173),(1616,549697972062271710891632468118),(1617,66497856833789775383339156),(1618,314470925933311835585707646984),(1619,1261090910939324436),(1620,1711436584052170821),(1621,277331515939624790701357154348),(1622,15973802159),(1623,12617949353),(1624,279807698323500492044639010848),(1625,99136086501361510953328648),(1626,99136086609449551411879944),(1627,99136086609449551411879961),(1628,66497856896837421320347788),(1629,1387155418031357977),(1630,118211795796103),(1631,5679589725277450111145773069705236),(1632,19647332181193240051105812),(1633,7379454324941129851014),(1634,229254349103124),(1635,3579091739247865233428),(1636,99136086640987943144570948),(1637,14610298737421724516418),(1638,279807093712985204193264795680),(1639,13023869734385554604100),(1640,1157562001888608368),(1641,75566055071195379098968221),(1642,69521167673649961417113753),(1643,11363757328497979400212),(1644,16712081601),(1645,139103388934308),(1646,77378373727307818400481437),(1647,9445872500153832251552),(1648,9445746393866908729503),(1649,66497856775238581375606917),(1650,136901815607460),(1651,1139548159443697837),(1652,34154847921516098097430545),(1653,3394583733124747935764),(1654,5571331088157394542612),(1655,74960817064825511073480744),(1656,154487558414356),(1657,118209849352345),(1658,9445746393866909114528),(1659,9445818456958974943392),(1660,9445746396066401747101),(1661,1040435979876712623),(1662,8707854109071897624645),(1663,123314603042287727034376258),(1664,111229919670200760267186217),(1665,515043812170821170972993831044),(1666,1035937873579024425),(1667,9335174030109628235964),(1668,127008760733831),(1669,959382182505652377),(1670,124255820914821),(1671,1017930077441392772),(1672,12101951378660031799304),(1673,99136086640974748669059080),(1674,123314344747336099095494722),(1675,1017921279804940452),(1676,99135754491495030840434705),(1677,1040432680938946695),(1678,138552827412601),(1679,1080943083862237225),(1680,67102393539577835217404049),(1681,62871559003799854343397511),(1682,131403989008559),(1683,8855391997672062066729),(1684,13614165544744260255752),(1685,138003139313814),(1686,1040445876621869191),(1687,7084198304777511510057),(1688,1080943079768596521),(1689,8191183127276483240086),(1690,9445602261634188050582),(1691,72846082459336082153635976),(1693,1085491218744918152),(1694,6494006103054195196039),(1695,1139534415078768788),(1696,132506319429833),(1697,1139516821281816738),(1698,1135011022027219100),(1699,15973802182),(1700,1121484278817038484),(1701,2031703),(1702,12986944727639021322271),(1703,4464580475937247068192),(1704,1080973869852729385),(1705,138004548583588),(1706,9445872506202152796324),(1707,11806425149670160670752),(1708,1657386792460812336),(1709,3023129),(1710,7932901679850289528979),(1711,9150454357554480742416),(1712,7121298999747529670705),(1713,869295895098941590),(1714,968380035106226335),(1715,1531277205727518788),(1716,12987079838376621506589),(1717,12987079838376621940768),(1718,106115690905630),(1719,12986944727088862855199),(1720,10330559504839942021139),(1721,106115490029732),(1722,13577880060690558484528),(1723,10921215660898096906281),(1724,62871780364728738858016908),(1725,887303695062114436),(1726,7674777890300112208007),(1727,1139527817807634633),(1728,990909030104211589),(1729,9150589481488032718968),(1730,122060220555414),(1731,119860593524862),(1732,62871559003799854209179781),(1733,186931808477204),(1734,53199119357155448965939336),(1735,106115624247446),(1736,983009019136208714960300400665),(1737,10330505466592283009046),(1738,103366442524709),(1739,968379483134885918),(1740,968356942811529342),(1741,12987070831176964505632),(1742,968387732626989206),(1743,5030552625516973389041000359534712),(1744,74961555258889419034435704),(1745,9150553421901131186296),(1746,299484210213223333887750577621363996172296),(1747,2271892346101135253292025345753104),(1748,1040453574143418569),(1749,869276100399693876),(1750,1135025313731870844),(1751,208915598762076),(1752,1711436584052072507),(1753,18858582120),(1754,995412079304810661),(1755,139101174407332),(1756,14093884491595489198127),(1757,1157494381789184064),(1758,86441664311034065799340054),(1759,1071983720075550921),(1760,990910129817288852),(1761,11806488233050628382752),(1762,10330505466592283009044),(1763,11806479192865621934111),(1764,69822033911859579102421142),(1765,1531274456545304595),(1766,990910129816895557),(1767,1040449725718405270),(1768,257506036793989633953746812936),(1769,544997683828957251),(1770,990910129816248341),(1771,4464580475937112850464),(1772,968378385436033183),(1773,118207567093831),(1774,118210788319255),(1775,118203875909655),(1776,869292043318198288),(1777,11806208967541325561887),(1778,76170591758968490734878868),(1779,8892371093253319286929),(1780,65894390187793823386845316),(1781,16644882519),(1782,15053047628335000698926),(1783,1589788262325731336),(1784,29319919527889374464360456),(1785,14905446628855839596585),(1786,132506655146159),(1787,257520848090887012944982867976),(1788,257520848090832965900827885576),(1789,180758892994059742028555821076),(1790,9150584977888807780472),(1791,118211594494087),(1792,1085498366040055973),(1793,10921224649951181832200),(1794,1589840494832894014),(1795,9335169515514481582200),(1796,76473265944715673285705885),(1797,257515709381282286892631638024),(1798,77380144655278989489987729),(1799,122060220317767),(1800,1040449725382860936),(1801,9150670547930928717944),(1802,77380587593315588282744994),(1803,1134993975838253151),(1804,954862087519248519),(1805,12101951378659562012680),(1806,38388006895682649101434911),(1807,7859209291242790887558),(1808,122408425186410819356295234),(1809,119688342092277903713206338),(1810,487779811128841541318787465224),(1811,15532302638996890222600),(1812,12987070831177568526368),(1813,1085473625552068770),(1814,1265564827913945120),(1815,29319919473846178935898120),(1816,8523395679381877997718),(1817,1040449725516660871),(1818,10330415389101976133654),(1819,66498779337645340180627590),(1820,968391031363379333),(1821,112713431916677),(1822,1040453574143320214),(1823,968389382498754719),(1824,114362699792517),(1825,959382182505652371),(1826,923348437818286213),(1827,138555311235258),(1828,122060220735623),(1829,8523395679379461947524),(1830,66498484090639526938181777),(1831,62870636662092569238446220),(1832,72845455265533977341075596),(1833,1040432680939151519),(1834,53198639737299335484866695),(1835,38387453479834794720493599),(1836,1153045214430617760),(1837,131957436063918),(1838,9335178530961348853917),(1839,122060220809287),(1840,12101960385859286540356),(1841,7674638256168252850309),(1842,11806208974138261053457),(1843,12986944721041146249247),(1844,855785096216961193),(1845,1711436585125814325),(1846,557137400726875964603970633879),(1847,981886983952621719),(1848,12987016787982040137801),(1849,3088737),(1850,77380144799411770892746909),(1851,12986944728737324933137),(1852,9445746397715132653728),(1853,549707643026093256057979797638),(1854,139104932864184),(1855,2364151247513677956551495202796186372716757124),(1856,968375085693083784),(1857,4665486586532983400160371099746452),(1858,1013428127752511641),(1859,11006746693),(1860,1153054009718317232),(1861,122060220809369),(1862,4612122919271846379549),(1863,1697910392141512736),(1864,1153060609606516909),(1865,1153060607593250989),(1866,1878069769794920477),(1867,131404995559591),(1868,57430433512784046031290513),(1869,968382783885197465),(1870,63778253305456582278062212),(1871,34156139369260889183625233),(1872,1035950523265114246),(1873,69521167673658758919274630),(1874,13577312602188096593959),(1875,14093884491596093440062),(1876,115457101755155197662339103),(1877,279807698175895011507852148768),(1878,4503205020737253030085446568378502),(1879,58337681405931763935740049),(1880,132506319233197),(1881,6493974569610265034833),(1882,1121527164602957921),(1884,15839584420),(1885,55616491367525793297211525),(1886,15839584452),(1887,959367887847833733),(1888,118211795796118),(1889,120960574890132),(1890,15503769735),(1891,139104932995256),(1892,120960709206212),(1893,477902286077402023408285507729),(1894,13577744952702140219440),(1895,9445872506202488479932),(1896,9445818463006959935664),(1897,1531276106215890964),(1898,137454457340082),(1899,120960574963845),(1900,1022430378534166662),(1901,122060220711065),(1902,10330613559580208341014),(1903,12544222866020157857817),(1904,136904700715105),(1905,990909029500035205),(1906,1387144422915022868),(1907,14315015698960621871108),(1908,1085494518957596873),(1909,4462669916623847844076646281920645),(1910,8302025743298712903840),(1911,13909313446075121041416),(1912,2150158272886700121074969509773318),(1913,66525352976425),(1914,1017921280006226052),(1915,9445872506202152771741),(1916,9445872513898734166173),(1917,1040449724913057928),(1918,66497856775238581711192197),(1919,9445746397715132317841),(1920,118211594543254),(1921,9445818463005617553553),(1922,117112082899092),(1923,12986944727638753157151),(1924,12986944728738600050713),(1925,11806208975237504303121),(1926,1013427027905642644),(1927,207261498900500),(1928,122060220809351),(1929,1013428127551135879),(1930,999917328669073543),(1931,122060220833927),(1932,11363757346092111798297),(1933,968375086901149849),(1934,16712081633),(1935,139104396001444),(1936,8338883196601329025156),(1937,118211594215559),(1938,9445872500154972758173),(1939,61147003104704681136571173945312116802),(1940,1062973769558466741),(1941,10330505461644010897425),(1942,1139528917520589001),(1943,8191322758109539254407),(1944,1139527817807241369),(1945,1139528917520195737),(1946,1387177408263856148),(1947,1085481323140251784),(1948,968386633316499591),(1949,1040442027995627655),(1950,138003609215111),(1951,11806488200064943775769),(1952,120960574455955),(1953,1711436584052072493),(1954,117111478452371),(1955,15503753380),(1956,67103316034428948330987652),(1957,117111948648646),(1958,1153060608667254995),(1959,1040455223679312073),(1960,7674750867053080682629),(1961,1071983719337238694),(1962,2398355981898344538132),(1963,8302034746649542385821),(1964,111225344864159680946511889),(1965,1135039063399170237),(1966,111225344864159681416273961),(1967,7859249834636969386117),(1968,16980582641),(1969,990910129816969369),(1970,62871706577752443885592712),(1971,72845344589573134576918664),(1972,1085485721992159433),(1973,11806353092076257116189),(1974,64987400661665223802036359),(1975,12986944727638752878617),(1976,69521425950599287018160262),(1977,76473782453559083605967007),(1978,990910129817165977),(1979,120960709206217),(1980,97867676172351),(1981,122060489285782),(1982,2031683),(1983,15839420612),(1984,132506319429828),(1985,950367285595668612),(1986,8892344063958235553945),(1987,117111478493331),(1988,7416419867933875028103),(1989,905324690909896839),(1990,68010268423848631332905102),(1991,1139543211977179324),(1992,1139534415078768836),(1993,1040432680939102358),(1994,887310291930628229),(1995,968375085223190663),(1996,1008928925903593630),(1997,27918278760),(1998,1139548160517439581),(1999,7416419872882147139734),(2000,32040297616812779986280454),(2001,98967322140813),(2002,96718677692073663508422681),(2003,1013429776952729733),(2004,131957436039345),(2005,5192923329041010013366141993779368),(2006,8707881120222623891621),(2007,1062973769558425768),(2008,9335174030110164943016),(2009,17614238560735380151456110419145769004),(2010,1878069770600489028),(2011,206716307120201),(2012,1013429776953188487),(2013,1080990362527146057),(2014,1153060609606779053),(2015,77380587633858430155210914),(2016,38386973855492673059938324),(2017,279805884528888644087987830792),(2018,15839035461),(2019,12987079838376688615455),(2020,118211594469529),(2021,1022438075987951764),(2022,139101174407337),(2023,11806208975238779363357),(2024,4464580457792821968916),(2025,3579091735395950632980),(2026,10330361346455935025169),(2027,7932928701997742473351),(2028,950360688592978068),(2029,1531292599292960788),(2030,139103388999853),(2031,118211795820692),(2032,130857387614409),(2033,1017930077441392789),(2034,12986944727637813633041),(2035,999917328870719511),(2036,10330307299411780313096),(2037,1080990919329956006),(2038,1585320401457225760),(2039,990909030104375444),(2040,1080990362929848399),(2041,1139548160853287132),(2042,12987016787981436035104),(2043,17181909161),(2044,139104932995241),(2045,139104932864153),(2046,9335178538108174434461),(2047,163281033789460),(2048,9150292209824074612856),(2049,1008928926910234782),(2051,3394583751268568899604),(2052,12876304794493026664514),(2054,1071983717256577174),(2055,25692072022796618007052313),(2056,2576145827361938038853907807453232),(2057,111225344864159682557190192),(2058,15973802153),(2059,1040429382202810518),(2060,127008761233543),(2062,77378373754336014173970577),(2063,14899929235),(2064,633901773380077451713015414940),(2065,828759099802173573),(2066,1153060608667254963),(2067,15436071033),(2068,1884281),(2069,7822122094977765023765),(2070,954848886466486293),(2071,9445746396615688069273),(2072,8744747577974843482260),(2073,8191322730618124664967),(2074,968389931314954393),(2075,122060220833945),(2076,549710364806472495737670254724),(2077,129755526832261),(2078,864795044384989340),(2079,1040455773166313607),(2080,119687567288493311217205314),(2081,1067476821644779680),(2082,990909029500002437),(2083,130857387704455),(2084,10330316306611035054088),(2085,10330559516384411435016),(2086,8486502191235465855176),(2087,2535581007852476998544656895000622),(2088,16711950529),(2089,954875284611965077),(2090,1062973768954380456),(2091,7342691439533838475398),(2092,492749102924242514252317917318),(2093,1139534415213011140),(2094,1139534415213011077),(2095,15089914069593136472110),(2096,17614238568164229386743457245607403566),(2097,4612122914324849532953),(2098,936859236700323973),(2099,11806353092076257017881),(2100,1711436585126027349),(2101,968378385838686361),(2102,89464347903039054343864345),(2103,62870046285209169761992837),(2104,1035941177416278183),(2105,18777597050402363529304283675741339692),(2106,96716463884617087231197205),(2107,762648444787387575371703951380),(2108,1878047777884643353),(2109,7859182271293958594710),(2110,571996308418521753707340882073),(2111,6789122479188201316487),(2112,279803768724151286813908172808),(2113,1035941177416278159),(2114,129757540286501),(2115,229260858400788),(2116,56494056015493839417948360825565659140),(2117,99135754491495030840434713),(2118,8302034753246343725201),(2119,11806425149670295044137),(2120,72544072536520087662092447),(2121,89464347812963213304201221),(2122,1711436585125765173),(2123,517249969098023311461261407400700556984364),(2124,11806425149670295044141),(2125,9445872508951267451056),(2126,12986944723789992796192),(2127,2555858464788871334371309776289822),(2128,11363433064927097757716),(2129,12101532538946816909380),(2130,14905541226988472623148),(2131,1139540463197888669),(2132,120960574529669),(2133,1062960026334036105),(2134,77380144857966263972266129),(2135,954875284611965065),(2136,3568263527607189246879915393821370851401130001),(2137,58491711386937065727840588273484505108),(2138,11806353092076256960529),(2139,1878054376632131613),(2140,119989023840511190087385094),(2141,57430876234641815261855886),(2142,1085491218744918212),(2143,5192893603971370791764669741924511),(2144,869295895099048086),(2145,11363487112520941248532),(2146,59847953106111429574983815),(2147,869282699281612948),(2148,14610330271413866733609),(2149,119688268305299409180672066),(2150,14610298723676822274079),(2151,8302030215556687446044),(2152,1153060607593390281),(2153,9335070422577039343748),(2154,111225344855152482161532969),(2155,7231934393004308873268),(2156,981897982156111924),(2157,855785095411523719),(2158,1135026966690889852),(2159,9298172442926567202940),(2160,1013429776953188478),(2161,1035947774888738918),(2162,132506319167657),(2163,101167217795220),(2164,8744680039376146169992),(2165,9445746381769663594653),(2166,59243416400319521383055493),(2167,14020088505352482988085),(2168,14905446628856040955950),(2169,8264952076524132671509),(2170,8855247886883912065045),(2171,810733705034899477),(2172,111225344855152480013901863),(2173,17614096554156082120668584884350394414),(2174,1085494518957334694),(2175,5131994375935408803559223275454609),(2176,17614096554156082120668585983861948447),(2177,76170628652454438862200956),(2178,15089819494548301324294),(2179,702630817612669013),(2180,6641507992001781465140),(2181,106115020120188),(2182,828758550046302358),(2183,131956898906281),(2184,76473450434699699634307231),(2185,633898145016045481903791554720),(2186,108862993424486),(2187,9150287705672744869909),(2188,13023910283276955811888),(2189,80273342496855),(2190,1035908187637710935),(2191,15436070999),(2192,139103388934313),(2193,9150598491985956544632),(2194,9150598490336890331256),(2195,9445818456959310102673),(2196,9335137992517052792977),(2197,74961702855362755492569208),(2198,77380144848943670346776751),(2199,626465972009548977187404972164),(2200,72544072590570981651185838),(2201,3023169),(2202,37782510914131023553019924),(2203,1013431426018943123),(2204,1661864000788758560),(2205,13577312604388730724400),(2206,76171182090807096301387908),(2207,15680200880999730036744),(2208,132504910110884),(2209,8486466154740724072582),(2210,129755862343813),(2211,74961702832839809687953528),(2212,1135039061654339780),(2213,15436079171),(2214,1384535),(2215,7342632901535245418628),(2216,436895897461628957),(2217,15033172055),(2218,1134994527406293116),(2219,1387199400644091929),(2220,126456723136576),(2221,15436611648),(2222,126458870620256),(2223,2576145827664243249198766473297964),(2224,2535563671855448907461402672087084),(2225,12987016787981905371153),(2226,34154847921514998585786385),(2227,5030394144708872336056133819244564),(2228,801736952080752790),(2229,9445818456959310471328),(2230,9445818463005617758384),(2231,1535745066797269000),(2232,1878047778220187677),(2233,1080990916511342742),(2234,111225344864159682556985361),(2235,11806425167262682431505),(2236,4169401061503622692881),(2237,1116958684795887703),(2238,9335169517714511872120),(2239,115457101755155197461012511),(2240,72846303802253867834663062),(2241,702630816807034901),(2242,326710787616266279551556101680521381388438),(2243,99135754568056224505733137),(2244,131407143289007),(2245,72544367760994159140864134),(2246,128452537793668148296753200),(2247,10330613552982870097937),(2248,34155733495824480477544465),(2249,15502729255),(2250,49183728018801824099406388264465137670),(2251,262470492295739760873408970758),(2252,16979255360),(2253,851279296895164548),(2254,6862963503626974257287),(2255,21103786620225480697445307646606786604),(2256,172882219992887139989534888947869112811564),(2257,124258304303237),(2258,127007083274373),(2259,77380587593311189900599458),(2260,13422485576),(2261,9445602261634188042393),(2262,15503597743),(2263,7121271972651402051746),(2264,5192923329041194566371423450169506),(2265,9445872513898667016349),(2266,8892407130847169839230),(2267,9335137999111840972962),(2268,41210530509533317509903960959219826808),(2270,1062973768954421416),(2271,1139540462795194525),(2273,67101729398244386517729422),(2274,62569327476830355533693064),(2275,4868293345967529398097962876371080),(2277,8523224518954121945238),(2278,616563660215058997970860163174),(2279,1873533183275270192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543340,get4 s2543340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc425c80711969 0x178c356867f0cf2 0x2ca460c8b3309ba 0x1bec48089031212) (w 0x447a25cc1230b3e 0x12e4809872d1912 0x2b3437d836f09b6 0x1eb46688ab514de)) (q (w 0x1e643c887dd2332 0x136e1578cda8973 0x1efa26ec36321e1 0xb60168a330972) (w 0x319225ccc8314c1 0x1e4401646798cce 0x19fe3989072805b 0x19bc2dd80bb0ac5))) (q (q (w 0x123a467c7230986 0x320e12b8901966e 0x21846328afb1b91 0x51c6714afb8d96) (w 0x2ce659c83b899c7 0x177269cc62303ad 0x122208bc1170c4a 0x45c2104625978a)) (q (w 0x35ea08bc3a718b6 0x15840644d7b8076 0x15363f0854c8193 0x1fea6e4c7e12135) (w 0x1eb486b44ab8956 0x308613c8c208ff7 0x41f2527c3ef149d 0x1c048274eb78d2e)))) (q (q (q (w 0x19fe381867e9de3 0x1362240d0e70901 0x4ec0b944d99ab2 0xa9e5e482a682e7) (w 0x2ae2016cbfd0059 0xb26acc6fb0dea 0x1e9c8db402d97ae 0x2f24802c7d10faa)) (q (w 0x16b43a38776a017 0x1e9c890830aa037 0x682827c2a70ef6 0x39f2839c25100f6) (w 0x1dfc1f3507d87e6 0x435e349912aa137 0x348623e8d211941 0x325b5c2b516d5))) (q (q (w 0x1b3a873c5b70b56 0x91c0cd4417882e 0x1d0647e8740a23f 0x6b247ec1c50451) (w 0xfc46125121a002 0x1f3c3bd8cdaa257 0x11cc1a98b550e4a 0x46661f884a90946)) (q (w 0x46de0cf80690a31 0x45da25cc4b905bd 0x45de12b85a507b6 0x47128ddc0910355) (w 0x98436251c181b2 0x472639b8b4ca38b 0x32016c02d1a95 0xd8c43b51d18e52))))) (q (q (q (q (w 0x153c26a51d386d6 0x1e0c1f051d58a1e 0x1b2c7d68eb8a3af 0x47660c588d89f5b) (w 0x4c00b800d0969 0x47763bd87d0a3b7 0x29e28efc355221d 0x21d2375ca7f0dd6)) (q (w 0x109421590a52392 0x27d454451c989ba 0x1f1c01e8ec2a3c3 0x2fbc3cc86cf21a6) (w 0xb440191e3898e 0x464c5ec51e58d96 0x46a41b7825515ca 0x31f68f28f6118fa))) (q (q (w 0x424270dc4d71c35 0x1e6c6328afb07a2 0x31f44fa91528f37 0x1c5c7d68f8e95f7) (w 0x394e3c28e5298fb 0x352a7c7c5b30d81 0x1efe5ff87bf15f6 0x1ad257dca0f1471)) (q (w 0x17545b65091a232 0x2c543cc51198286 0x2b740cd51538f5a 0x1a0c0b586b52353) (w 0x479e50789fea3cb 0x47a671786811495 0x21a44d5866d0f35 0x17f48f48231047e)))) (q (q (q (w 0x167c4e68afb13ea 0xb48a98a45146e 0x396c8de8d788f37 0xbfc39280b92262) (w 0x1d248c54d798d96 0x46143de818b054e 0x26ac3368d7920aa 0x250c118823f10d2)) (q (w 0x2c7434091911c5e 0x273403f859f0f36 0x1eb42fe8a37148a 0x2bec8f189f523ce) (w 0xb48a98c890d96 0x1e6e3df8f61141e 0x21d2434c66d1ded 0x283c4b248299052))) (q (q (w 0x1dda3cdc7bf0f36 0x167c71747778e8a 0x1e6c5b347bf80fe 0x2bee01e85fa8f37) (w 0x1b0a6bcc4d3102a 0x1e8c4de8cdf21ae 0x1e8e5238ab10fca 0x3bde252837f16d1)) (q (w 0x1b2411d85c512a5 0x2ac43f2865f0f46 0x204a3d1c231148e 0x36cc0d0481380fe) (w 0x44c603f86fd1b67 0x37ca8a9c0d71a85 0x394c2fc5185884a 0x462e63580fc9ca7)))))) (q (q (q (q (q (w 0x2ad28f3c2c50615 0x137424651e98fc2 0x47ae85284dd8916 0x8128e5c9ad2395) (w 0x8b28f6c0b502a2 0x47c634c91ef81b2 0xd4a8f9c6cb17dd 0xd1c25451f58e4a)) (q (w 0x1e343cd43478946 0x1e6e01688028953 0x12a217ec2fd08e1 0x19a44c64471a29a) (w 0x211c57444a98cae 0x45362358c6c9007 0x1ec2d1913f1085 0x19a400c513fa0e6))) (q (q (w 0x429200cc66d0cae 0x199c4c851f786d6 0x477c80a51f98cbe 0x122c8fb848ea3bf) (w 0x47dc17b90f0a3ef 0x50c48d51eba3d6 0x22f60a188bca3ef 0x2a3a8fdc14314d1)) (q (w 0xc3c24751fd8b66 0x1ba2187c42b0772 0xdb416f51ff8e92 0x4c00b84aea403) (w 0x480e26984cd0a72 0x419a902c25513a1 0x9e41a35207a14a 0x2d40e088c0a413)))) (q (q (q (w 0x3a3a905c1ff040a 0x1ff2747cfb70b3e 0x1f9490447fd82da 0x41d416f520988a2) (w 0x211459f889720eb 0x48361b7819f1086 0x17542e985390961 0x139c27784c90982)) (q (w 0x130628e851f0bea 0x1b9468482910965 0xd428887810baa 0x130626085f50bf6) (w 0x3caa288c8ed0d69 0x1bec845520f84a2 0x143c80c84b2a423 0x130426487810baa))) (q (q (w 0x37ca260c5fb0bea 0x484e247848b08ca 0x483603f86fb2419 0x41d290ac7290615) (w 0x1ad283ac89910d6 0x22bc4768cb70bfe 0x9541b7920d20ea 0x17fe37d807f0b3e)) (q (w 0x97c906c3f3068d 0x17fc58e8a4b08a2 0x2ad43d68bd7142e 0x19b42608a8513ea) (w 0x46c4fd81271342 0x1fc5978a16963b 0x2c747b08ad4a42f 0x2c763c884711a96))))) (q (q (q (q (w 0x135c4239217033d 0x8bc35a8b2111da 0x270411f816b0bfa 0xe0c3a2887c9643) (w 0x334456a89572016 0x2c842c6859f0b42 0x1eb42608a85163a 0x46c6a589f5156a)) (q (w 0x1e444d0866d13f6 0x67a238c471024e 0x11c43cd44c19c5a 0x3edc7398a5688e3) (w 0x21f633490d88f37 0x21f258ec7811891 0x11c4519487d8cae 0xd407c4b218f22))) (q (q (w 0xa644384e2d8076 0x29f441881369ce7 0x97487f413792ce 0x2c865908bfe9063) (w 0x24062cf836f1201 0x3e21cfcc0b073d 0x35407b50ff81a6 0x12cc2578f90a42f)) (q (w 0x4c00680170a72 0x1b2472c89e70b7a 0x37b290cc7e10cbe 0xd4c48e4ded90ee) (w 0x1e9c38f90bea437 0x352a85fc7d10faa 0x2f0a90ecb21100a 0x3dfe38b84c71efe)))) (q (q (q (w 0x487e32b85d30be5 0x2e82012c025053d 0x44aa5d0c4010146 0x1c5c7d6522184ca) (w 0x19b412f90be9f5b 0x254c03d8a80a17f 0x12cc0ab85f8a447 0x14e400b800d0026)) (q (w 0x682912c7232406 0x10b40938c4f989e 0x3be63368ef8a44f 0x48625dbcbb70a15) (w 0x16143ba521984fe 0x350c715912ca453 0x16d44a5512d887e 0x40166a19004a457))) (q (q (w 0x485a916c5ad0a39 0x9fc72c5217810a 0x1bae7dd86eaa45f 0x55a7ddc5ab0d7d) (w 0x485c25752318212 0x350c6bd813f06fe 0x3ef477c85f51dae 0x1e942e9921f0fa2)) (q (w 0x1b244f185cd131a 0x27cc32f827f245e 0x3ec43bd8f289af7 0x1c5c57e8ec716ae) (w 0x3ca633689949df3 0x34c66988c2305bd 0x480c9128f4d1f21 0x14e42594f4d8cbe))))))) (q (q (q (q (q (q (w 0x1df426f8013242f 0x3d347c891192152 0x29e27a6c65f2406 0x35666ac8a7f0dde) (w 0x8b288cc27f2255 0x163c295512b80be 0x114485f52258b2e 0x1ac42cb9040a17f)) (q (w 0x165c32086b6a45f 0xd761ae848ca467 0xd72900c07d2401 0x112c82a435d88d2) (w 0x2bf45ab877b089e 0xe0c18552358e2e 0x46ae1f891aa8707 0x146a1a1c34305f9))) (q (q (w 0x4024327523789d2 0x49603a8124a013 0x17ca03ac07515d1 0xa5c36b52399f06) (w 0x1d8c16f84b70e1a 0x34661b8807d1a32 0x2a1291dc7810da9 0x11b43ec523d8f12)) (q (w 0x1c0438188d6a47f 0x141401084be91af 0xa414f52418a16 0x2032014c3b30762) (w 0x25ca921c12b023a 0x131c28c52458f1e 0x49268788dd6a48f 0x2a128ecc18523b1)))) (q (q (q (w 0x1e4455f524b8dee 0x492e9258ad4a49b 0x2a12772c1271dc9 0x55a378cabf0de2) (w 0xa545f7524f8216 0x9f43605251851e 0x495601c82b2a4a7 0x495e28f80590a29)) (q (w 0xf9a92ccb5912fd 0x1244734525b8316 0x3f3a734c7851a86 0x16e40064fcf885a) (w 0x9dc846525d8b5a 0x497e174851ea11b 0x330a25ec4730979 0x330e08080fd00a6))) (q (q (w 0x496a930c5590fa5 0x1f247d7525b8592 0x498e3c48ab49f5f 0x49963ed87e3148d) (w 0x499e1ba880710f1 0x2cfc44b8b6b17e1 0x2dae1b78843108a 0xbb2934c1831685)) (q (w 0x9dc36243eb87d6 0x2b042cf88d6a4d7 0x49b62178c7891af 0x4bc937c63b118d) (w 0x2f362e88bcca4e3 0x2232939c2552261 0x49d6009800d002e 0x49de42390750341))))) (q (q (q (q (w 0x290293cc5d10c0d 0x2ada93dca291cd6 0x1e24562527d8f1e 0x3832940c80524ff) (w 0x454e23c822d22a6 0x2b12941c7891599 0x49fa942c7890f32 0x4a1656692850fba)) (q (w 0x139480f8e411119 0x1d0c6a352879c92 0x4a1e2d59286a513 0x327c3158c911451) (w 0xac4621528b8d7e 0x231c648811b1452 0x33a44a748c78e02 0x1f9c56086c104ee))) (q (q (w 0x15ec3704c43a516 0x18ac32489991886 0x26e4446846b118e 0x1e040b1818f0322) (w 0x49e4303860d151a 0x407c3c78ab709e2 0x2904564928714f6 0x4a143c48ac520a2)) (q (w 0x2a74566928112ea 0x39b4269888c918f 0x174441a92791e2e 0x10bc5144c4393d2) (w 0x31e25b9c42316e6 0x1c045b9846b047a 0x41445204ce99592 0x392c93e4ce999d2)))) (q (q (q (w 0x407c4f4888d0322 0x4bc60183b89cdb 0x24ac40c83ed1452 0x28a45208e6b085e) (w 0x13443cf83ed07e6 0x2d1c7bd878124ea 0x39b467489b9031e 0x1c0480f8c43151a)) (q (w 0x4a044ba927f1592 0x231e4638a9d159a 0x310e329866324e9 0x2b02463d285118d) (w 0x11ac5a6836f1f62 0xfb45208a0d047a 0x1c0c73e8c9b07ee 0x39b6901905a99d3))) (q (q (w 0x1e2456287dd19d1 0x480c2f94c439886 0x8f4235926c99d3 0x49b464d8a40a4db) (w 0x2b243808c9f1452 0x2d74446526d9886 0x28a44cc83a116be 0x39ac211843316e6)) (q (w 0x226457783f71e7e 0xdbc49c8931141a 0x8f42358b4d0fb2 0x1f9c3f58ac11482) (w 0x2b2493687030e02 0x26e493f89751886 0x231c33b86970d2a 0x231e54e8acd2502)))))) (q (q (q (q (q (w 0x2d7e0c481911119 0x2b125b9c36f15fd 0x37c2621c78917fa 0x3b5c4dc862b047e) (w 0x22340b1818f0cee 0x313465e860b0c0e 0x499477c4df18ba2 0x2b24560846b0c56)) (q (w 0x2d3c3df87d90d62 0x211c11f8b0711da 0x63c0ce89b9107a 0x1fc381870102c6) (w 0x179277ccac5141a 0x13fc5948fb10c56 0x38bc564883f1582 0x1c045a781a10f7e))) (q (q (w 0x28a4506812f00fe 0x2b24211828a89ff 0x10f41d387df1d96 0x29041f9847907c2) (w 0x9544dc894f1332 0x13fc11f82530492 0x4bc56289e91df2 0xfcc6b144ff9452)) (q (w 0x2ca46c58fb09ac7 0x2b2441f8ac11d97 0x95483181a116d6 0x183c3c28d631482) (w 0x19dc34489b9031e 0x37c4546812f09fe 0x2b145148a0d00fe 0x445227fcac517ae)))) (q (q (q (w 0x167c5794ef98f1e 0x2b2456086770c76 0x1e143ef87e90c1e 0x63c1f98d63087a) (w 0x26e44a789991482 0x8fc129824904aa 0x2b2221ec9e90e02 0x179c315863b1f62)) (q (w 0x2ca44558cb71582 0x10f40d0883f1086 0x1fc6f88a8d025e 0x28a427f8ef9141a) (w 0x1c04937443d958a 0x3b2c41f44ff825e 0x3fe4506807f0342 0x28a4546812f14f6))) (q (q (w 0x44348878ab68fbf 0x3c9c50686ed07ee 0x239c60c8905196e 0x148c2938c7111ca) (w 0x167c52f87030a52 0x443482745239582 0x22b4506452787ee 0x18ac31e89990a4e)) (q (w 0x2b243ef8ac10a46 0x20d4546812f09fe 0x19dc34489b9031e 0x135c53d8a2913d2) (w 0x1fc2f68ac089ff 0x2b02291ca0d1f62 0x239460c8cb71ec2 0x2834291862b0d62))))) (q (q (q (q (w 0x49f2291c4d717ae 0x17cc0a184af09ea 0x26642e88b631dae 0x2d3c321862b151a) (w 0x1c042918ac915ea 0x13fe53d84ff13d2 0x31ac2c185771cc5 0x3cc0329071111a)) (q (w 0x358c1f283a9074e 0x29040c783f308f2 0x94c12a89b9129e 0x10f427f8231047e) (w 0x10f656289e914f6 0x13fe12a8c631481 0x26e2291c4eb24f9 0x19dc344860d031e))) (q (q (w 0x14a6097819a8a4f 0x2d7c2c290031dad 0x36a46e788d5031e 0x161493a45ed8ba2) (w 0x30444678fe10c1a 0x2bfc4a789b9031e 0x2664560836f2322 0x331c564863d1ec2)) (q (w 0x17b4546812f20c6 0x2adc3cf83f31482 0x2f5c50685270f1e 0x2b1421e84ff0a46) (w 0x2aac6218a292506 0x2b349408975118e 0x13ea21ec703153a 0x14d430c8537203e)))) (q (q (q (w 0x147c33a80590062 0x1dac5e185f30a2a 0x450436b82950f02 0x13fe26391f317de) (w 0x174c36787190ce9 0x131c5e185fb0f02 0x16e43a88e008a47 0x39ea293c2ff0a5a)) (q (w 0x1d4470085c7050e 0x149c33a85350c32 0x3af416583e71816 0x42c2f982ff0e36) (w 0xacc00783a90212 0x13fc01e81571f06 0x13ea143c523098e 0x186430d88351daa))) (q (q (w 0x4342f986750a6a 0x16425885d50212 0x1c6428a851f0136 0x1f9c29184c70ed6) (w 0x186430444ffa4a2 0x15dc2dc801709f6 0x3c084851b0a3e 0x2b2c2f9815705d2)) (q (w 0x1b5c3c082a90f3e 0x13fc8a28ebd0d9e 0x13fe3f38523098e 0x1e7c1e083f9050d) (w 0x148c26387e90dae 0x4da143c4ff0fce 0x325466590cb0c6e 0x1f9c569413792ce)))))))) (q (q (q (q (q (q (q (w 0x1a647c744ff9566 0x17b60c183e68a47 0x1ad22a3c5470e25 0x1a7427c469984ae) (w 0x73a3efc6090c16 0x874088841303d2 0x279c2e6488d8fa2 0x194c5f985310a6a)) (q (w 0x2e544468f7a915b 0x223632986c30f4a 0x2a4c456c5d31159 0x23567f985cc918f) (w 0x231c016888d1545 0x194c361826b0d7e 0x14c429a88d4929f 0x1d7a4bac7a50ca6))) (q (q (w 0x1e644a74999a266 0x26e63c48aa6929f 0x8744a7878d1ef6 0x26e24f3c6530d86) (w 0x253c3c689e7172a 0x223401689b8929f 0x14d413e88d493cf 0x1b0c35f87a50a62)) (q (w 0xf5437148d58ca6 0x22343cc8aa293d3 0x79a4f3c9e7005a 0x34fc51186290886) (w 0x194c3d2878d0ba6 0x297e3c48a96941b 0x253c3d287d1141a 0x279c44686530d86)))) (q (q (q (w 0x2a763c68a86941b 0x34fc76b924f0c51 0x28341d68a9d0ba6 0x1e9446a897504ee) (w 0x279c32986c30d7e 0x104c0f3488d911a 0x1e942e98d3f0c52 0x1e6454941e78ca6)) (q (w 0x1e9444687d103ce 0x279c4a786530d86 0xa0c1ff845a83cf 0x171446387a1092a) (w 0x1e943298fbd0fa2 0x1e3480f8a868507 0x104c0f481cf0506 0x22b44a786c30c52))) (q (q (w 0x1afc0f389e70b8a 0x73e3d286530fa2 0x1e64543878d118d 0x171445681cf0bae) (w 0x279c32986bf03ce 0x5940b4880c839f 0x1e2c54d41e78a56 0xa0e3c689b883d3)) (q (w 0x1e1a1ffc8290161 0x36aa22dc293052a 0xf9a24ac7ad0f12 0x1a440e7482980ca) (w 0x1f52446c7e5039f 0x288a456c71f089e 0x682463ca21005a 0x1e2455148d596f2))))) (q (q (q (q (w 0x25d644689b8929f 0x2a8a46ac24511a9 0x2236446897520fa 0x2aec4bac78f15b1) (w 0x223464d8d4a93cf 0x48646bd488d8fca 0x28363f2897b1526 0x112c15683530945)) (q (w 0x352a555cdb707d2 0xf142504ac1a0fa 0x2d7e64b83de9597 0xd4c25091a7073a) (w 0xe8422587e5055a 0x442c1f48a531b6e 0x1394303439d8f5a 0x41740ab8d3e972b))) (q (q (w 0x396429c4c0b8ba2 0x197c228827911ea 0x27744ec905b1816 0x4952621c7e5002a) (w 0x158c3ea8d55089e 0x1f942db84c30e46 0x358e34a8fba9aab 0x1f9452f8c9b1525)) (q (w 0x37f434a8f4c9af7 0x36ae55185d120ba 0x1a5493c901f1e91 0x36de2e8905d1e9a) (w 0x36dc83e89b91b55 0x310c6bd87e5111a 0x35ee560888d073a 0x36ac6218db71371)))) (q (q (q (w 0x2b0444687e51f9a 0x2a4a560d07d1af6 0x310e1f78e7d14be 0xa840ac81892181) (w 0x2b0462141598742 0xfbc0ac42a19af6 0x46423981d282b3 0xea42ec818907c2)) (q (w 0x12c48e887d488e7 0x2c24304860b0d72 0x41c434a86089583 0x293c4468ac10c16) (w 0x1df47484ac18fca 0x43041f184911582 0x293c5ae8f9307c2 0x1f948758beb08e6))) (q (q (w 0x350a560c88d07de 0x310e1f784911706 0x1e1462186bd0c11 0x1f945278ac10efe) (w 0xe9c1ec8aca8d7b 0x10841e243d987de 0xfbc3e791f50942 0x22345f590eb03a2)) (q (w 0xcc20e8c7e507b2 0x181c25882a3005e 0xbe3be86b90f86 0x26341ecc7891b0d) (w 0xf740178e928843 0x1e9c1e284a106a6 0x1f9452783ef03a2 0x43ac1f784730322)))))) (q (q (q (q (q (w 0x1af44468beb0fca 0x160c2c08358805f 0x1ae430384b1001a 0x154c00641d18cc6) (w 0xd6630386bf0aee 0xd6434a87230019 0x14cc297842086b3 0xd660e88e7d06b2)) (q (w 0x40921e2c7891465 0xae41ef81d106b2 0x124424c8d431cd2 0x11cc35e8191005e) (w 0x2fac527815902b6 0x177c44687e521d6 0x27ea017c3ef0542 0xbc4f981598f12))) (q (q (w 0x25fa017c3ef1cfa 0x16043ba41d18f12 0x253c3f28ff686b3 0xbc150802d154e) (w 0x10863f28e92805f 0x11ce368832720a9 0x41f424cc9b91545 0x1af615086b9805a)) (q (w 0x914867920d1379 0x1f943d682310476 0x1f0e23b8d4308f2 0xd4a33cc7e50cf1) (w 0x108623b8d430842 0x28ba4a7c6951729 0x1dec1ce86d517c2 0x29b425b87250f9e)))) (q (q (q (w 0x20fc5ba84210c56 0x326c33c91170342 0xbc15087e50f86 0x1e423b8d4306a6) (w 0x19e667881a08843 0x18ac333899d048a 0x344a3e1c12f00f2 0x263424e8a81173e)) (q (w 0x47745ab872315a2 0x32ec21182970faa 0x4bc5ba80790766 0x12763e188ab0fca) (w 0x58c4ce84511939 0x6840ce8231048a 0x22343f2849d1086 0x1f0c097842100f2))) (q (q (w 0x1af483e83e9145e 0x2c1484d449d8542 0x1b1411687d10afa 0x26f44ce869708a2) (w 0x8c411d824502c6 0x127441f81a1033a 0xfa4517812f0f86 0x108403c82a10fca)) (q (w 0x127635e907d12a6 0x12843bf8b5f16d1 0x1e446a4ac18fa2 0x23542258a2e91ab) (w 0x267488b8ac10846 0x41f415087e52412 0xe7451744218842 0xa8424e84210f86))))) (q (q (q (q (w 0x108683e8953005e 0x1c8c3ea844f0acd 0x1f943628695131a 0x22348928281005e) (w 0x27cc2108a5307d2 0x19e224ec6bd20fa 0x33d48be4567825e 0x10841409125093a)) (q (w 0x41f44f9888d0fca 0x41f40178a130d7a 0x43446b1898c8843 0x48d456886fb1502) (w 0x12ca24eca130fca 0x392480f87c39c82 0x1a542d584e5129e 0x1f941ce8faa91ab))) (q (q (w 0x1bd455d86fb15a2 0x12748be88d51502 0x27cc44682a10bbe 0xbc509897b0842) (w 0x39ba210c6bd20fa 0x57464e81ff031e 0x14e400b800d06a6 0xe7435e85df111a)) (q (w 0x1c8c13c82a1005e 0x1f443d390a70e4a 0x31a24ec7e508a2 0x39bc10081ff006e) (w 0x16cc2bb860f031e 0x1e9c24e86950d8a 0x1f4439187250efa 0x1f9422890a704f2)))) (q (q (q (w 0xd1a01bc6bd111a 0x40a4374829107aa 0x47743e8877d0c1e 0x1ba414891e6868f) (w 0x10fc22790290d96 0x1b142bd8577068e 0x1af434a84210fca 0x179c0ef80ee868f)) (q (w 0x2dd4594882d0766 0x168c0d0883f1086 0x2b5468f89571846 0x25fc50b89a1150a) (w 0xa048148c7d0f12 0x43dc21083470462 0xa84017839d006e 0x1f54843883e83bf))) (q (q (w 0x361c61187230342 0xd1e3c4897f142e 0x25fc4d0824512ad 0xd1e87b8789068e) (w 0x361c24ec5bf0d91 0x108444687e50f12 0x1f940ef83470502 0xe7401b8421111a)) (q (w 0x56c24a82a1005e 0xe7421085df006e 0x255a01bc2a1005e 0x8cc12289c123e2) (w 0x233403f88470342 0x179c4d08a851b0e 0x1e2450b41df8f12 0x268411989c0868f))))))) (q (q (q (q (q (q (w 0x58c0c7878919d6 0x1fc1198c86892b 0x268454289c1119a 0x11e4560c7890bce) (w 0x22341a3849503be 0x198c31584210d7a 0xe7401b866721ee 0x2b020efc2a1005e)) (q (w 0x7440ef834704da 0xdc315866721ee 0xa84210802f073a 0x77e3318d54806f) (w 0x358c584862b19d9 0xe7487b81df07b2 0x1af4017888d0fca 0x8c421082a1006e))) (q (q (w 0x1a5473c402f84f2 0xbc66f83d903bf 0x1af401b888d0fca 0x37a485e402f8842) (w 0x5c0068ac3095e 0xbc0e840378026 0x33cc4ee402f8842 0x2a3c0ef8a9c8543)) (q (w 0x337c7fd888d1526 0x197c017827f0fca 0x34d40c18498873b 0x3fec3f291991a86) (w 0xb4017827f07e2 0xfc41ce802d0542 0xb44ec439d805e 0x3f2454f43d993ba)))) (q (q (q (w 0x12cc7c88a8f005a 0x5c00684af0962 0x337c1ce8e590a72 0x9fc44687e51f16) (w 0x1a8a1cec02f07e2 0x350c8d58d350306 0x396436485cd12ba 0x9fc44687e50d86)) (q (w 0xfc45299119073a 0xb45474421805e 0x33cc1ec4495953e 0xbc1f8842107b3) (w 0x10843c682a08933 0x64c24c85df141a 0xe7401783f11ff6 0x197c1ec8aaa8543))) (q (q (w 0x9fc3f283f10542 0x32945454421805e 0x349c4a3807d243a 0x2a5c5398a91140a) (w 0x1ae45434499805a 0x293c52984210932 0xfc41ec91190fca 0x9fc1ce82a10cbe)) (q (w 0x8d473f4499805e 0x108424c8183218e 0x199c1ec8a4f14a6 0xfc41ce82a10cbe) (w 0xbe3f2802f04fe 0x13e2150c7810c0d 0x2aea1cec5770026 0x1e2451743d9a052))))) (q (q (q (q (w 0x12c425986068843 0x14e4257905a8933 0x3e9c5478013002e 0x1a5477f46a38b7e) (w 0x182c30f86a08d73 0x842f2461f8c1a 0x23b4423812d0342 0x1b5a35ec8e31652)) (q (w 0x624257488d898e 0x10e45874a0d8322 0xd942188be894a7 0x1fdc3ea4a9d84aa) (w 0x2b0632e85f29557 0x1e147824ac3a406 0x2c3e1268e8c9597 0x2d7e1b083631b4d))) (q (q (w 0x17641d481890231 0x2e7e3c28606972b 0xbe25f0c5a31a31 0xd548064be9885a) (w 0x2fae17f82c5123a 0x307a611c42f05f1 0x10bc2444c7d8b42 0x32763c78a8a990f)) (q (w 0x128a652c78f152d 0x94458f44a398d2 0x33ae84283b899bf 0x33b614882950dc9) (w 0x27ca4eec9dd09d6 0x3ae267ac95f100a 0x1e2446c4d138e2e 0xa440088c049a33)))) (q (q (q (w 0x23743464c05852a 0xa5414786d08d1b 0x40dc750860a91bb 0x1b52693c5d10306) (w 0x355614a828f0e2e 0x2d6a6bdc1232171 0x56467a4da78b2e 0x39ec2c1822699eb)) (q (w 0x2c945da4dab8c1a 0x37c63c789fa9b6f 0x135c35686770c0d 0x397e33b8e5e9cd3) (w 0x13e2737c4f90c1d 0x18848264e798aee 0x1ab273dc70b0a6a 0xa3c3b64e7f8d0e))) (q (q (w 0x44e4809476d852a 0x3a4e71090a49d23 0x3702679c3f119e5 0x65608d81951a22) (w 0x1ec2688c78f11f1 0x1e345344ea18e1e 0x3be63978afe9d97 0x23e261bcc370da9)) (q (w 0x37c447c4eff8f16 0x3c9e4ee89e49be3 0x3d2612a836f1ba1 0x1b227a6c5510d85) (w 0x3faa47ac8f503e6 0xc1414a82910ea6 0x156c2a78100860b 0x49c6fd4f8b89aa)))))) (q (q (q (q (q (w 0x541828df09f1f 0x2492182c0110016 0x1b0a488c7b51222 0x3e463488df18ca2) (w 0x3eae1b98251091d 0xf9a7ddc2511fa9 0x29a27dec18f08f2 0x1714581415982b2)) (q (w 0x3f560c78d209f9b 0x2e3a7f9c78914d1 0x3fcc46c4b8f82fa 0x1f5480b8bc89fef) (w 0x19147505013a04a 0x12cc2588fc89d43 0x47c09688089f93 0x1b841a8874e823f))) (q (q (w 0x12d43a9904f8dca 0x344418285330962 0x41f603f904aa0e3 0x2362842c63b0d59) (w 0x19842f95071a0e2 0x23e43c788d8a10f 0x1b541928ca291f3 0xc7468b4ca3a062)) (q (w 0x40c63488f109a2f 0xae0cf802b0341 0x30aa5b3cb671545 0xcc28c4bcf979e) (w 0x1b3c19485530566 0x155c93050a79856 0x52c2fb50b98ef6 0x5d40bf88eaa19f)))) (q (q (q (w 0x443604490fea217 0x131c28f8d770dad 0x2bbc61887b70e1a 0x1bbc6ab88911126) (w 0x285c3f38ad506de 0x91c2738abf0f32 0x26848708d870866 0x18ac33086510cba)) (q (w 0x2f8c6ab4d7792fe 0x1ede21982470f6e 0x2c7a887c5810ee5 0x9042474b1f84ae) (w 0x16fc6c3511586da 0x18ec56d51198b66 0x44e631f86b6a267 0x1fc26051458b2e))) (q (q (w 0x46ae2789288a333 0x271a43fc87f15b1 0x2b6c1b786fb085e 0x1f9c3ee8a4b15aa) (w 0x489a3f5c07f0fd6 0x1fac3cc49c7848e 0x2fca3f5ca17052e 0x3b0c01e84c71f06)) (q (w 0x43846bb8f4a9d87 0x3b0c32f8adb0ca2 0xeb44bf87eb150a 0x1fac8288a4a8fd7) (w 0x35de6ab8cd08fd7 0x1eb4386828715a9 0x1e646bb90ef1aae 0x24ac5ba8891142e))))) (q (q (q (q (w 0x10b414b83b91032 0x49c3f58ab504aa 0x4762143c97f1342 0x97406c822d1b12) (w 0x3c1c35889c10cee 0x3da45534d7784aa 0x255c1ad85c71aee 0x337c247846115aa)) (q (w 0x22444718fa51aae 0x2b6c6c3842f1872 0xa1c33686590cd6 0x25fc50b83fd04aa) (w 0xa1e31587eb156a 0x182c41a857f1b0d 0x26840b186590cd6 0x174412a89c7033e))) (q (q (w 0x167c7348cb49aef 0x35dc5258cd915aa 0x18ac41f88a711c6 0x2b6265ac5d100fe) (w 0x10bc61c4d7787fa 0x271c4d0866d15b6 0xa5c65a8d771cd3 0x2a1450b807f0c56)) (q (w 0x1fac55a897f050e 0x18ac7344cb595b2 0x285c03f82971aee 0x2b644bf8287150a) (w 0x325491786b69aef 0x67c574811d02da 0x318c52582550342 0x2a9c6bb883f11c6)))) (q (q (q (w 0x18ac5378acd196a 0xa1c5428a1700fe 0x2b643f58ab512fe 0x292c2ff8f4882db) (w 0x1fc14b879f07e6 0x285c3f58ab50df6 0x3d241fe428792fe 0xa1c5538b630236)) (q (w 0x285c14b807f0df6 0x2b643f58ab512fe 0x10457d428782da 0x2bee2638f828bff) (w 0x337c1b682b51139 0x87c10e895707ce 0x80c10281d704ba 0x292c4e3842f1342))) (q (q (w 0x174c2f787990fd2 0x25fc50b87850baa 0x9542178c4e83af 0x80c66c8a4a8407) (w 0x48e40eb85f50236 0xa1c56a8fb115b6 0xc941938a8500fe 0x17fc1598ec30602)) (q (w 0x285c1d6829702da 0x2b643f58ab512fe 0x4042be80f682db 0x8761bf8c6883af) (w 0x3dea10fcafb1785 0xf6c58f42878d36 0xdbc64343db8b42 0x2b64402816c8afb))))))))) (q (q (q (q (q (q (q (q (w 0x10401e85f682db 0x1fd43cc45ef8ba2 0x21fc5eb816c8fd7 0x23620b6ca9715b2) (w 0xe9c185487f8556 0x1e34553489da182 0x19444a78d8695f7 0x23624a7c5d11692)) (q (w 0x40a46ff8dcf0212 0x2d262e88fdf007a 0x1bf4365903f142d 0x40a2643ca850de2) (w 0x21fc50b4cb59c66 0x21fe54286fd190e 0xafc185841b07cd 0x6246fa83a90d3e))) (q (q (w 0x1bf43658a17054a 0x2a14378924b10fe 0x2a5c3cb8b4913f6 0x37740cd4b4982da) (w 0x4962643c2492166 0x3f7c08d8297076a 0x13b46434d77952e 0x54c0a289a111b2)) (q (w 0x253c55a8acf1466 0x211c40c8b331aee 0xa5c5a48919122e 0xf408d8f77098e) (w 0x35824a7ca971fbe 0x270452582df162e 0x8c4119824710d6 0x27ec5a491311232)))) (q (q (q (w 0x2a1403f816d052e 0x285c4d0887f129e 0x54c0a283c10786 0x46c54b82a9055a) (w 0x2d221e1c16d129e 0xf0c519887f9e1e 0xf0e08d829712fe 0x46c1e1887f16b1)) (q (w 0x15fc90143c3852e 0x1744725860b0c32 0x1b842c2860690ff 0x1044fd8a0c929f) (w 0x2a5c2e883c30bee 0x16042c2860c959f 0x14146ed86ac9693 0x2b3c43f902896b3))) (q (q (w 0x27ec2fb85f50082 0x5b41e18a970ba2 0x1bc026819e8787 0x321e0c48d98959f) (w 0x358633586590019 0x1822614c4f11851 0x4026bbc5d10d22 0x45aa110c0fb0442)) (q (w 0x49c66b4d878cba 0x36662ea8e4299af 0x2bea6edc6fd20d9 0x5ca0b6c16d0786) (w 0x2bdc102417384b6 0xfc47eb43c383fa 0x275e0a489d695ef 0x1afa6eec6911ef5))))) (q (q (q (q (w 0x480a721c5b10fce 0x13ac85e4e698d36 0x3c1e26490ce9d87 0x17d27a4c1491341) (w 0x15242554fb18cb2 0x17946e5806d00fe 0x2e1c09281a103ca 0x12ae094884510a2)) (q (w 0x12c236ec6cb0db9 0x40e27ebc03d021a 0x904785503f8d2e 0x3b5c9188d769e17) (w 0x42ce2eb86510bea 0x22c45ad8df31bc5 0x1adc6b785970b1e 0x225c4768db10622))) (q (q (w 0x20fc422884715de 0x3d0c3894de38c76 0x18ec2cb859f0f62 0x12327a1caef11e6) (w 0x226418890cfa19a 0x37cc7a186b711da 0x3d0e31d8aef1b62 0x238c35b8d6f2449)) (q (w 0x5a4404880d1e86 0x36446b888331b26 0x378e31d82551bc6 0x3d0e1ae8e2110e9) (w 0x19d2870c72122d9 0x288a877c52d0a6a 0x328b5c4eb1642 0x1f0a6f4cde909ca)))) (q (q (q (w 0x253c2bd8061022a 0x1b2c607904f1692 0x4362030c4eb1912 0x1f0e30c85790aa2) (w 0x3c328b6c1091fbd 0x15dc3064f0d899a 0x1a5472c86bf0346 0x14c43328eea8347)) (q (w 0x47460a381aa9dd7 0x2f928ecc35701c5 0x1cd48b051e788d6 0x449e13e9126a2c3) (w 0x47d60c081771235 0x26a2904c36f1d55 0x196c86c520d82fa 0x2bfc3968872a433))) (q (q (w 0x489e3c78a26a44b 0x231c7b089c900c2 0x28cc5188a1f0bbe 0x231e9138a3280c3) (w 0x184917c9f51449 0x37a430540619462 0x174479688350d36 0x1e445119235831e)) (q (w 0x1845108a331392 0x373a91cca31143e 0x45ac5118a25244a 0x28cc5188b2113ea) (w 0x1860308a21143e 0x1845138ea9245d 0x11ac246888f160e 0xdbc91c89a9047a)))))) (q (q (q (q (q (w 0x28c44b18f61145a 0x180c50c89fd1466 0x1865eb879f07e6 0x26a2301c36f2021) (w 0x483441a4ea9831e 0x39428b5c6770d12 0x40f43a8520d8b82 0x6340c38498a44b)) (q (w 0x12dc3fd44999c96 0x1fc518916f1dbe 0x9245eb89fd00c2 0x27f403f916e8ff7) (w 0x48928b7c06117ae 0x1dc43bc83f30af6 0x1b5c14b8dd106b6 0x3b7c25b8ec71a0e))) (q (q (w 0x1b6437a8b1122de 0x28c43a987db0ff6 0x27f4030807f09fa 0x43dc2ef824917ae) (w 0x28b23fdc9890326 0x43dc31e87fb2102 0x27f4030807f0326 0x1fee4c4824917ae)) (q (w 0x181c0b184d7176d 0x307a588c5d1106a 0x2c4433b919914b2 0x1fc51686fb0b3e) (w 0x2f5c4fe85d100c2 0x55a52cc5751446 0x3d8452c4b11800e 0x28c412487fb1442)))) (q (q (q (w 0x52c5e647fb9312 0x1fec4b191f514b3 0x180a763c5751446 0x11ac7b08a2d13d6) (w 0x28c43ce8a191352 0x27f451386f51466 0x13d4734806117ae 0x17cc76b813f1236)) (q (w 0x182c780887d16c6 0x17448b58ec7106a 0x28c43fd89631466 0x28c2301c5751446) (w 0x167c904487d9ec2 0x1bd443e8a2d13d6 0x28cc5eb89fd144e 0x258c3ce8a19049e))) (q (q (w 0x18f40308a310ff6 0x21f64c486031442 0xdbc4f5cee11d55 0x3d8451686fb0b3e) (w 0x180c510863d10fa 0x258c3ce8a19049e 0x18451889890ff6 0x27aa301cbd713fa)) (q (w 0x167c5eb89fd0df6 0x3bf23cec061145a 0x1b2c24c8faf0f8e 0x12dc33b87991d7a) (w 0x30645998b590d5a 0x3b847ae89031212 0x90c4b189a902fa 0x27243ce823104aa))))) (q (q (q (q (w 0x180c2ba8a231462 0xdbc030859f0df6 0x1e765eb89fd145a 0x2f742f08acf0055) (w 0x1fc12a908b0342 0x167c37d8a1b12c6 0x21ac42389fd06de 0x20144818c191216)) (q (w 0x1bec30181d91eba 0x2f5c4fe80610b3e 0xae516879d1dc2 0x1d14805866f2431) (w 0x1f6c64489c90e86 0xae51886030056 0x28c40158a0f1431 0xae518922f118e))) (q (q (w 0x413a030c6490f6d 0x272427586cb11aa 0x304a301ca1f0ea6 0x63c41a4745847a) (w 0x1fee27a8cbc8f3b 0x21f631d8c3b0d59 0x31c2484cc690949 0xfcc51748139026)) (q (w 0x2d6634e8e6893d7 0x27ae4f5879f145d 0x304e37d83670ec5 0x87666e821d1469) (w 0x10743c386270e15 0x32f62dc8e889877 0x469a66ecd911995 0x1ab2734c3811a86)))) (q (q (q (w 0xeac08c4ec78b2a 0x3b8656190d89dbf 0x43430486210f0d 0x44c3c34faf8212) (w 0x17d42fb861b10fe 0x21fe36585d11f5e 0x480c7d7c7191d79 0x13ac3e18514a017)) (q (w 0x46a435b47c39b52 0x17d476b9108a103 0x3b843288ddd2062 0x21fa770c5d11852) (w 0x92489851098012 0x45be90185f6a2d7 0x47628d3c18f0c1d 0x1bc64a51a98b12))) (q (q (w 0x97c11451d980ee 0x1d943e851f5831e 0x1e046df877d0fa6 0x1a2423587d8a413) (w 0x37a491690d8a433 0x1f8c73452259392 0x131c6f485149cd3 0x8fc35a522d9e5a)) (q (w 0x37a4306522f8d12 0x1d3c2759188a473 0x23428b474b8e96 0x3a7604c8e9ca313) (w 0x3e6262acb4918a9 0x3abc48e4f998a5a 0x131406085629d5f 0x40761cb901c8183))))))) (q (q (q (q (q (q (w 0x138a927c08521fd 0x4956282850d0092 0x1ab27eac25d1fa9 0xf8a92cc6850b1e) (w 0x3fba930c3a90312 0x491a936c5d50286 0x42b2923c08f09d2 0x182a856c3970fda)) (q (w 0x307a937c5d100b2 0x182c30484d70cee 0x49f633090a8a4eb 0x28ba93fc67d16b5) (w 0x1fd21e2c3c507ae 0x1e643ca89eb1dc2 0x28be913802b0f5a 0x12c2770c15123ed))) (q (q (w 0x49e478b88350212 0x1fc5eb89fca3ef 0x1ac447688470342 0x1e544f58a1904aa) (w 0x27245068834a503 0x373c9408a1ea50b 0x3b844c492310c86 0x258c2e88ed70ff6)) (q (w 0x1f9c512802b078a 0x46c51792270f32 0x1f0c50f52878cee 0x4a1c31585f12502) (w 0x28941e289630cee 0x28bc91387990fce 0x11ac75445f18236 0x3b840b18a0111ee)))) (q (q (q (w 0x46c2f88f17106a 0x1f9c51282550056 0x28641e289630f32 0xf16517879513d6) (w 0x21ca2f8c4d32509 0x4364780857f0e86 0x17dc2fa85f10c32 0x489c3cf83c51e0a)) (q (w 0x35721e2c5d1145e 0x1a2478441cd839a 0xf161e284208be3 0x2c423e1c65919a5) (w 0x398430647e7801e 0x3f4448b81631902 0x226c25f48738f2e 0x28be1298f2a897f))) (q (q (w 0x32e2588c0d301f9 0x32e61bf8c6b18d2 0x2d6a669c4d31b81 0xf14519456d8ada) (w 0x3b5c8fb8b629abb 0x163c7334e618ba2 0x3b8685b88e29d53 0x373a784c3550e9d)) (q (w 0x3baa795c4c9141a 0x3bae1398009028e 0xee01d855b09a9 0x44322adc17d1631) (w 0x11d485d45bb8b76 0x1e5a23ac25d18d6 0x352c4dc4b198dfa 0x5940b48b2a9373))))) (q (q (q (q (w 0x123c0cf83651657 0x274448c8899108e 0x42de37e823d1632 0x42ee0b281691929) (w 0x44362338463100d 0x319e13b866118cd 0x2eea940c4ef2031 0x31646df4bbb8bb6)) (q (w 0x1e3448a8aa5120a 0x2b5c1b786f90f2e 0x33945698a49142a 0xcb438d8d73195e) (w 0x1b2c15686d10e1a 0xf4c78486e295a7 0x31661d08117078e 0xe841e383d5101d))) (q (q (w 0xab45698d0e901f 0xd541f34ad38d96 0x3162657c2c5195a 0x104400b84f71a82) (w 0x1b2c37283e70b02 0x17543be800f0742 0x176c08a810f0bb2 0x10441e983c698b3)) (q (w 0x3ba400b44118742 0x156426a8d0f8e56 0x110c1df86d30da2 0x24365811715c2) (w 0x17642ea877d0602 0x1b8a08ac5db022a 0x43c08a841118b2 0x350427b41158d96)))) (q (q (q (w 0x16043838189002e 0x3c37286e307ce 0x4543c3841b0f52 0x45e18386cb0742) (w 0x1b4c36885591a1d 0x42457083c11fc6 0x106c08b880f028a 0x10743d384150f52)) (q (w 0x1b2c18081150f0e 0x14d438541158742 0x284c0308ad0822f 0x2a4c4ce8a4712f6) (w 0x45c3a78fe11372 0x43c7f18ad30f0e 0x339409e8141028a 0xcb438d83cb1ae6))) (q (q (w 0xab47ee86d10e1a 0x1b2c15f82c50616 0x45400a80090742 0x1b4438d8f0880c3) (w 0xf9c1f1830b0782 0x541d08109195e 0x1b8c3728581022a 0xf2a087c6cb00c2)) (q (w 0x45e15686d1065a 0x2ad409ec7911531 0x10464dc8b66877f 0x349465783ed0312) (w 0x1b8c08781170616 0x1b2c00a811500c2 0x3f8c5ce40618742 0x23aa087c2b12346)))))) (q (q (q (q (q (w 0x344c4f74115a236 0x2b6a20ec28f060a 0x3b2c475480f8f12 0x2b4e20e89f69373) (w 0xfc7f19281095d 0x1b2c15681170da6 0x104208bc0610742 0x1b9463f841187da)) (q (w 0x4541d086cb0592 0x1044087411580c2 0x43e1d086cb022a 0x4a08ad2511809) (w 0x1e1c2e992031f02 0x13dc03183e70836 0x3ac418583a10dbe 0x43c08a86cb1bea))) (q (q (w 0xac44dc44118e86 0x2054257441b8592 0x327c20d46df8da6 0x1b9416486df0eca) (w 0x45436580610822 0x1b7c09c86cf021e 0x1b2c20886e50592 0x1046087811500c2)) (q (w 0xb2425882b10dbd 0x18436586e30dc2 0x237a20dc10f022a 0x1b7c15889b9a0e2) (w 0x18c6578706973b 0x1b2c5ce82c90dca 0x43c08a80610742 0x1e4447541158836)))) (q (q (q (w 0x4a048d191f302da 0x177c20d81150822 0x43e03086cb021e 0x14cc0c790bd0d41) (w 0x373c6d48b9d0a6e 0x468c27584c713ba 0x17f403086cb2502 0x327c7f94115821e)) (q (w 0x1b84208d1b50eca 0x12c429785370d9e 0x1b7c5ce82b10272 0x2c6220dc6cb00c2) (w 0x1b7e03f86fd1dde 0x27cc36f83eb1171 0x12dc7ba8c9f12be 0x391c3b2876909ae))) (q (q (w 0x10744ea86d30dc6 0xc144f788dd19da 0x2c14782910612 0x17443c380610836) (w 0x45436583a1021e 0xfae27a9018822b 0x3422187430e55 0x4e426883cb0da2)) (q (w 0xfe36584af007e 0x41c4297841111bd 0xfc36986cf0562 0xb1408b830b17ea) (w 0xe8437286e119da 0x43c1f5811500c2 0x1f14395403f8d96 0xc2c3c382c521fa))))) (q (q (q (q (w 0xf2c0068bf50bae 0x1b4c3688fe309a2 0xe8408b84b10562 0x1b2c1f5811500c2) (w 0x43c01f84f109d6 0xa3c3b68f2080c3 0xfc27580610016 0x1b2c08783eb022a)) (q (w 0x18618289ee807f 0x2b44087c78915a9 0x45e2eb893a822b 0x682208c7891495) (w 0x14d43a7441b96d6 0xab46b944438e16 0x26023b4c3530876 0x1044523476d847a))) (q (q (w 0x22e60c88d1a8f8b 0x5060a0814f1371 0x53e3a2823d10cd 0x25ba20dc07f0835) (w 0x281a433c96d005a 0x1b3a46eca05005a 0x23a44c348dfa406 0x257e474899a9277)) (q (w 0x1f9a4c3c8e91339 0x1e1456585f30cd6 0x17cc32c87e693ab 0x185a565c5d30bee) (w 0xe9c5aa46178c66 0x12c4257851a96ab 0x30162dc851e96d7 0x1eec19b854116b5)))) (q (q (q (w 0xc446d8848f0916 0x316614086b88f77 0x325263fc1271fd1 0x344a092c1250ffa) (w 0x1ff638b8ebd1b6a 0x27bc14a828f1e3d 0x17249354295860a 0x1ad43178fb2860b)) (q (w 0x182a4f7cfed0d62 0x2d765ae8f9309f2 0x263264fcddd1f4d 0x8aa672c6510cba) (w 0x32e40804ced8386 0x346e6aa80609a1f 0x1e72692c1832215 0xa3c7eb479d8d2e))) (q (q (w 0x7361d581cc9aab 0x47c21d5c26f19c5 0x175c8184ce384d6 0x36d61358fcc9ae7) (w 0x1da23e1c5d30f85 0x1f8c70a476988ee 0x391e3f190049c2b 0x1a8a758c7e3217d)) (q (w 0x13c44a746a38b66 0x2bde0bf8af6929f 0x47d265accb50505 0x1c0c6f64ecb88f2) (w 0x348612e8d209bdb 0x3faa777c7e32259 0x14e401b4f218d96 0x124e1f88492806f)))))))) (q (q (q (q (q (q (q (w 0x479229cc2751971 0x9749054cb9847e 0xbee17d8b5e9eeb 0xf6a5afcf011d05) (w 0xbec1b443db84ae 0xda603f90b685f7 0x2d423ddcdaf0f75 0xd240714b518286)) (q (w 0x28c26d7c10101f2 0xf7a741c97d025e 0x477c94084b10226 0x1b2c5979173057e) (w 0x178461c411380c2 0xc9410243df885e 0x12f2597cfa30786 0x72e3d48c690396))) (q (q (w 0x3eba3d4c70124f5 0xea40e44f818986 0x195434991c48393 0x3ebe00689b89f27) (w 0x46ac7a784c3006d 0xfea761c7531d86 0x184c3da43fb8fd2 0x1d2472d85149f67)) (q (w 0x42727e6ceb509ce 0x1c842b14fd78b2e 0x6247374fdd8186 0xfa48d74e6f801e) (w 0x3fce26586d29fd3 0x16ea598c6cb1661 0x1e3c53c45bb8176 0x3b3e3f08ecea00b)))) (q (q (q (w 0x33827a0c1431e81 0x40fa670c6971e9a 0x99c11a81b100b2 0x438a7a6c17d171e) (w 0x33e435150198b7e 0x1a8e13b86670d92 0x1e3454d8e6d1515 0x29e437588729cdb)) (q (w 0x26dc2c685c5047a 0x39b43488c110d82 0x25cc35187e5147e 0x17d479984b70236) (w 0x2a6c54585d120b6 0x199c13b91290f1a 0x1f963ee83d88dd7 0x9dc0168a9b19f2))) (q (q (w 0x39b62d9901890e7 0x21cc73687e50d91 0x2afa3f2c2770cce 0x476443848738f12) (w 0x162c1aa874c9cdb 0x1d360c684f3045a 0x1b027c6c1c11f19 0x1bac80cc5b30d2a)) (q (w 0x199c35187dd1576 0x2aea351c7e504ee 0x1bae54d878d13ea 0x278c47a46a38d46) (w 0x39845b1869521c6 0x73c33389e520b6 0x181a3f2c6eb0fba 0x1a546b186bf073a))))) (q (q (q (q (w 0x1f543be872321c6 0x199c0f986079ffa 0x23d63ee86eb039e 0xdcc4f1c46b0c49) (w 0x115c55c8a3f144e 0x16f44db842308a2 0x438c34b8abf12ba 0x23d43648e590d86)) (q (w 0x1a8c4a686670236 0x23d637587dd039e 0x2c040fe811113d9 0x3dc2088c6970d76) (w 0x1f343be81111e7a 0x199c2a985550b6e 0x44629687dd039e 0x4bc4db914d157d))) (q (q (w 0x1b244b9823104c2 0x108c3ee866717da 0x115c5138451147e 0x53a2aac7e51516) (w 0x26dc03d837302c6 0x3c9453c8ab90c1a 0x390c2bb8abf12e6 0x438c0d186951ac6)) (q (w 0x114451f85550222 0x73c351894d0cce 0x23d43758e7d0fba 0x199c3ee81cf0c0e) (w 0xc2a088c3d90dd6 0x68e8eb8b8321ca 0x68a1ecc19107cd 0x23f20d1c3e1074e)))) (q (q (q (w 0x1a4c6f8455584b6 0x1a8e506860a8c0f 0x3af2375cbd71429 0x2648e847e58aba) (w 0x480c56090dc91eb 0x292458a8c9a91fb 0x27963c78abc92bb 0x2c5601f8ac195b6)) (q (w 0xacc39584cd0da5 0x2af479082ff20aa 0xb343c183cf0f1e 0x1e7c58a86eb0ea6) (w 0x267c4b48f8e9707 0x32bc1648f2092d3 0x25a422088d313ca 0x25741b787531706))) (q (q (w 0x2c5451886eb0d4a 0x4554402897d1506 0x49f44b449e595b6 0x1a944ae836f13ca) (w 0x2a0c58a8a310dd6 0x2b6a4f2c80512fa 0x27944df816b029e 0x2a0c402897d00fe)) (q (w 0x1bac352895d06de 0x1a5434890dc93cb 0x19848438e61099a 0x23f25c1c5d113ee) (w 0x49c0cb81631e02 0x31445c1899f2166 0x26fc11e87451126 0x2a942e8879d15b6)))))) (q (q (q (q (q (w 0x1fc58a8a3113ca 0xdbc402897d1506 0x23f637586a512ba 0x374421183ed1b29) (w 0x91c0948dfb0056 0x4a603f899f12d2 0x46c4df823d0835 0x36b4570848108fa)) (q (w 0xfb41d084531226 0x43fa20dc48313ee 0x1a5c5a984f32206 0x30ac06c8e2c88a7) (w 0x234c7d38f5721ba 0x3f543c080b908a6 0x2d1c6ee860d203e 0x25544df818f0d2e))) (q (q (w 0x27dc1188251047a 0x1a944ae880512fa 0x2d1c3c28dd888a7 0x12344df8461031e) (w 0xad442288970e8a 0x3a0c2298bd90342 0x1fc56d81290836 0x25741b786fb0ea6)) (q (w 0x23f454a86eb0d4a 0x4a6402897d1506 0x204220dc4f7209d 0x13fc3cc41298252) (w 0x4a6352812908a7 0x1452229c6a508a5 0x437c3c08e410d46 0x13ac7a788d5209e)))) (q (q (q (w 0x114c3a9812913ee 0x3b8a229c8111582 0x195431444818cc2 0x19445f944f3838a) (w 0x351464b44ff8ba6 0x1a8e1b6888a8c53 0x1bae26190e90d9d 0x3e22445c78b1579)) (q (w 0x19142d448fd8302 0xfc54d45a98c66 0x257603f8ade9227 0x2f2a4b4ccff2271) (w 0x364486749e584f6 0x18ec6ae8a2093ef 0x2b0626785fa9463 0xa5c6078e1b1e8d))) (q (q (w 0x30c416e906d056a 0x330a56fc07f1832 0x1b448de847304ee 0x1d8438689410b1a) (w 0x1bec1b7875d1eb2 0x28046fd4ae193fa 0x2864015898921ee 0x26264b1879513d6)) (q (w 0xe0a08fc11f0bcd 0x13447a34383871e 0x13c465090d9055e 0x12646a38cad1bba) (w 0x1cb434b818f04c2 0x240c3a28ae11352 0x231c56f86cb1126 0x27f41b786fb1312))))) (q (q (q (q (w 0x1e544f58a191392 0x288450f8f1d145a 0x15d45118a33078a 0x26265eb83d712c6) (w 0x28b427e8603118d 0x26242ba8a231e3a 0x2894518802a8aeb 0x3af451346038aea)) (q (w 0x2ca42f184b70f1e 0x2d3c358870d11c6 0x2894402896304aa 0x1e544f58a190aea) (w 0xf1451086770c06 0x41621e2c02b1466 0x246a04fc4ed013e 0x13b41e2901f0996))) (q (q (w 0x18342658a0c918f 0x231e1e289c9118e 0x1e544f585750fd5 0x45024c4c02b0f5a) (w 0x489a462c5b9118a 0x53c4d44a019e8e 0x58c0c7836d00f2 0x48942e38f7b1282)) (q (w 0x231450080330a3e 0x28cc80f8e491236 0x262446383c513fa 0x2f5c3ca89eb1432) (w 0x19c20a7c3d712c6 0x1b4c3678b2f0aba 0x28ca338c7810bae 0x3f5c6d883111e86)))) (q (q (q (w 0x226447189291c52 0x180c4668b29170e 0x28a46ae8a2104aa 0x15d45128a1b1432) (w 0x53c50f80f50056 0x1e544f58bd713fa 0x3cc37a8a268623 0x11f42d083e7183a)) (q (w 0x1b4c12e82af1282 0x323425b8f830ce2 0xc442f385e30236 0x18343c2878109ae) (w 0x378c4d4818f0c12 0x95403f8d5d1442 0xf140a78a1f01ea 0x27243018bd713fa))) (q (q (w 0x28943d68a1b1452 0x27ac50c802b0aea 0x4102015c8010f2a 0x2fec7c140f3824a) (w 0x2b7c48140f58f02 0x167c644872d1eba 0x1082092c6fb06de 0x2ee2015ca330056)) (q (w 0x1a5476d414f8172 0xd481d431189e2 0x1b3c2ae8c2a878b 0x149c7c282b28843) (w 0x15d68a084c3138a 0x6840cf81692209 0x35c42958ccb23b2 0x178e6b78fd71d52))))))) (q (q (q (q (q (w 0x1ada301c1472375 0x8fc2f146718f76 0x20063f191128bc7 0x23161cb85c71a45) (w 0x68e23c818f0345 0x36fa388c7111825 0x160c84142a18542 0x2a8c3c58912918f)) (q (w 0x246e0998f349227 0x4cc2168b3b0765 0x112e225802a9283 0x146a4b1c5451951) (w 0x18f454a498980ca 0xa8627582a09353 0x22124e4c7e11731 0x3a6463448858cb2))) (q (q (w 0x31a24f5c25d03e2 0x1c742b149fd88f6 0x2c5c6764a018b82 0x2ca50ccc6b0716) (w 0x8e18d81dd0046 0xaa059d00b1485 0x38cc4dc41dd807e 0x417409f89b88637)) (q (w 0x2b0250dc5d11a7e 0x6047194a1f8cba 0x288e3c78ab89443 0x28960a881431371) (w 0x1aba513c1511615 0x4bc14546af9dc2 0x28a60978cf08517 0x335a516c12f2269)))) (q (q (q (w 0x1a4c2794a319b6e 0x1a4e21483b289e7 0xa3427591891371 0x6ac04689b89467) (w 0x13a428a4ae191ea 0x45663181149617 0x335258ac12f1fb5 0x26e41d4828d0bb2)) (q (w 0x60c47e8f9f046a 0x8a42c3822491fb 0x2cee1f4802a965f 0x2e0e0c881891371) (w 0x22725cccd851ac9 0xd4c6c783e50c52 0x2ee62758e408c53 0x2f2e4bf904b152d))) (q (q (w 0x2fb62e18bb92051 0x2fee0158c8d2055 0x43820f4c78d03d1 0x2fb41414c13871a) (w 0x307627390bc97db 0x1b1e36386190d91 0xf925f6cbed0229 0x340a618c05700aa)) (q (w 0x1452644c2c91d2e 0x6440c48a0d0962 0x5c2578514991b 0x32346ee8de90026) (w 0x1e2c7934c9791aa 0xa0c2fe85c3192e 0x450264dcbed022a 0x32343144ca9851e))))) (q (q (w 0xbc1f790eb1826 0x18a2646c5c30fda 0x1fb40178c211826 0x304c15991409987) (w 0x323466183e90fda 0x6242974c139952 0x304e6548c130322 0xa0a646c78d1535)) (w 0x4545f68c9b1826 0xbeda47a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1139532216055480348),(17,1207024627612819469),(18,1315075283132653581),(20,11364509433485181943848),(21,1474612),(22,16979255381),(23,16980385985),(27,68010121102126211715899504),(29,116561655931021),(31,1892533),(37,86441664369572614550798343),(45,7600927857560291246223),(48,1966243),(58,10330415394599735599109),(79,532374972757682964120619630737),(80,8892235968219517862033),(89,72846304009445292170018880),(96,71334740861516989435453573),(100,130302598054029),(102,8191075032088661450767),(103,389300641935207681905832873525591345864708),(111,4503234731599910820776388678795406),(112,571993285661066193087746924678),(121,3122248623636678210952499758036985970612707346),(122,64383085325809398305849481),(130,33853944816841031409844268),(135,16107118704),(136,1139537164662710374),(137,8855477597407775367300),(138,16107708528),(139,1139534965237276850),(143,122416283436329225825755142),(146,616563959199603171693353574425),(148,1135044010396156028),(155,20771337599837721755763337266649415684),(156,108312969494662),(158,123159664648288),(160,1080963426908545158),(167,72845455256526777952116878),(172,1116982327584538756),(173,954862087519273109),(176,1711436583582441549),(182,11073994836),(185,8191345248066774179987),(188,828749752879423623),(202,54502810489672950186440450513119158293),(209,72845713601028997378228383),(217,828750302635253896),(218,1071983720074371111),(228,986374640124461203),(229,8080543201828881580189),(230,968376734893375635),(231,1153060607929049303),(232,10201538584),(234,4503234731298638596562915014361230),(235,7637744768020833730696),(238,1892404),(239,9445746393866841956512),(243,2150158270771006118226982751887364),(244,15436791929),(252,66800826099900788803485832),(257,309514328670786163637647212552),(264,3579091735397427052573),(265,112713432350856),(270,77378373727300121684844689),(271,7859218297892692459652),(272,67405289081771194986889352),(279,117658348167263),(282,828750302635278469),(321,1753209),(323,120410952949910),(324,15089819494550180372486),(325,4612122914324513988633),(326,1040449724912705683),(330,2072739),(335,1315075283132653572),(336,1071983719807115465),(339,76473782453549736482037917),(345,810742502202318980),(347,1842028325774876678),(357,1035923583082487942),(360,7748348669620493910163),(364,954875284611965093),(368,382842804113686548),(380,4685909879624235917343),(381,152464114477142015958780081212701322723377),(382,38085074311363110877102110),(385,13577871053491706396720),(386,77380144799411771899355281),(389,102266259734690),(391,96725429056282854917668884),(392,1040455223410811033),(395,1315084628981489668),(397,72544072541029182968316036),(407,1387155418836803613),(417,38085258972461381533925406),(418,1139511872942579848),(419,11275280424),(425,106115691282594),(428,77380144848943670346965168),(430,11806488200064071442464),(436,20106723552424035064771149813984206852),(443,277330607695589446404865884176),(449,1085469776657268881),(462,8486484173537817460935),(463,8855301951524279926928),(465,58337681405931764137042065),(469,8117414155484079988869),(479,15034138720),(481,5111711971772587458231506138464396),(482,129753983033477),(486,4612194975767178092576),(491,16711360564),(492,968378385436033159),(493,29319845655362830996938769),(495,126035128763687424691183637),(501,127008761372807),(509,136905372475573),(510,16711139392),(511,262466260059102798556430442500),(519,1878035133500973082),(520,12885893184),(523,1531353630845345812),(524,981889732597473426),(525,72544072590570981651185798),(526,16980435107),(527,1711436585461260333),(528,1135039062661112004),(541,869298644079460514),(542,876630),(544,117108659953811),(545,9298289548613519884462),(549,139101174472756),(553,138555177050236),(554,1121513967375269952),(557,16778936483),(558,1135012671898681519),(568,76473081297118850762317849),(569,1062973768954347661),(570,477898356109135971996419629198),(574,105014904504479),(576,1013427027636887685),(585,9482495739884526026888),(586,9335034403677772824780),(588,8523395679379462021252),(590,9445746396615486472337),(593,633883637795502612615481524381),(596,9335169515514951745656),(597,1062180362136924143384868921369),(598,12101573076292473528387),(599,887298196832829572),(600,896305396087570564),(601,950348591616016516),(602,124804368744580),(604,2292169806059954773563903186337800),(606,1126006022332702874),(607,1787975236655292420),(608,29319919473846178935914504),(618,954875284611965060),(620,61147003104702867452716371966354128924),(621,139103388934277),(622,1000352269977598010409617891360),(623,1153060609606656157),(624,1121465582152491029),(625,12027736550504854511622),(633,9224385467181551575197),(635,963883583378350214),(636,1035941177416278150),(637,1035945575865442438),(639,123709756711113),(648,1945608371646890016),(657,8302025738897511932049),(659,8892366584155731239077),(660,10330559516384881221654),(661,15053020595190753755202),(663,923326993851793540),(665,932334193106534532),(667,986377388634980484),(668,544751954487240799467821211788),(675,1639371844329447468),(678,1139543211977056432),(682,67103463518287554891948182),(685,7932969247588931018888),(687,127008023060627),(691,3394583744670089814024),(694,2150158271677700482952799449350159),(696,13577312602189103489072),(698,72846267147477943760355481),(702,96718677764131257546350633),(717,12987016787981905797152),(724,20771459326487225480858085001590751248),(733,61964864567030738534408327),(750,981902380739747986),(753,7140101458947501073167453675315225),(757,3394583752918306299933),(758,968378385436033177),(759,118211795525765),(760,12987079838376688607257),(767,120960574595205),(769,5903665252851260727429),(770,122608969900183),(771,9445746396066267529375),(779,15385147559110341468186),(783,8265109732204750291094),(786,2398355985748044677140),(788,633901469562022391738554089622),(806,2515281263158786803703400460992540),(824,4237620758465098451033610514185888561751359520),(828,3394583733124747919368),(831,279808000370424893023302664236),(838,2150173131189928875084353894891550),(839,2555846082063747991168796903096350),(841,1387177408666705940),(844,12986944728737795022865),(847,137454121820307),(849,257511175503508768520681955336),(855,240188780772708476630941827101),(860,9445746393866841620625),(862,13023815693936053395461),(867,1153045214363517088),(878,136905171460222),(879,4464440867097980248089),(885,1017926229218082952),(888,1035937873914699881),(898,968380033495408788),(899,131957435981998),(900,7933059319581075726472),(901,138555311210682),(904,111225787599515054718165033),(905,1639371844329504812),(906,1639378441399271468),(915,169882935984188),(917,1135039063399170220),(927,13503521126143398363185),(928,311994441502579288907440308268),(930,11806488200064138469401),(933,1080995316638531785),(934,39881505377466680951602715807198593159),(935,131957436039342),(936,131407076245678),(948,106115691356322),(950,5829873724570430832665),(955,9445818460257039810735),(973,36574175444402937182822425),(974,123709488275615),(977,5132063712366074191956375471661081),(980,1711473423597674603),(981,131407076188334),(987,309519165960660268822827343897),(989,517282369375186869726752533728843304239136),(991,279803768797938268057018507284),(992,9482765988851342614706),(993,9224371956382870790301),(994,16644571200),(1003,6510967953698156456450646360850464),(1007,69521167673658756234920070),(1010,127008425746628),(1011,810733705035423879),(1013,1135044011402985664),(1021,127008023158919),(1022,9335137995815655211208),(1023,1769950938648330244),(1024,626470504780333200254396809376),(1025,15975119076206586167301),(1026,2039961),(1027,1751958533056086060),(1028,1823994134176776196),(1029,3318039),(1030,1842008532686258180),(1031,16912449657),(1032,16913186940),(1033,279803768724151291762180300820),(1034,124259109470341),(1035,117660630114368),(1036,3547445),(1037,4868332964281059952614886513688712),(1038,178283314408939000453610389508),(1040,3318025),(1041,1260136399559269751729759626670037723579990020),(1044,896320791397974151),(1045,3350797),(1046,3481873),(1047,3547409),(1048,626464157218677831915835392145),(1049,10330559509787811454981),(1050,122060220833942),(1051,25994340227052891329839108),(1052,1153060608666992819),(1053,3350807),(1056,235299515310100),(1058,3514649),(1059,3547417),(1061,3350811),(1062,3416349),(1063,27807507699133690547486740),(1064,3514653),(1065,3547421),(1066,3383583),(1067,3547423),(1068,3318049),(1069,3252517),(1071,3252519),(1072,1153060607996166317),(1074,8302025743298712887456),(1075,1139528367697231896),(1076,9445872506201683009693),(1077,3547433),(1078,1769972931565568044),(1079,14352044320389790793794),(1080,1783483730447679532),(1081,15436030054),(1082,1819512527466643500),(1083,1842030525603495980),(1086,4612122919273994256444),(1087,69823546725040148368744580),(1090,66196547783641049131622548),(1091,732949363142068955020605325318),(1093,138553901154425),(1094,129756667912356),(1100,3547457),(1101,3252549),(1102,7121271970452378763414),(1103,8523395679382683246727),(1104,3318087),(1105,2990417),(1108,3023177),(1109,3481929),(1110,9445872508950931841197),(1112,14942340130748496445506),(1113,1860038329325281306),(1114,29319845709414272392757277),(1115,3318109),(1116,1040449723772059783),(1117,900800198816596040),(1118,66498779238544706425299091),(1119,871608923411475771952847912968),(1120,954843394345042004),(1122,72845197092181738700021895),(1123,126457260597391),(1125,37783101313542317509255200),(1127,1139523419156750481),(1128,864771401797632064),(1129,1134987379439861884),(1130,1013428127551529122),(1131,13577884560991651110985),(1132,80273342496894),(1134,1139528367697362984),(1135,1062973771504853198),(1140,68725181423645),(1141,963850593599782998),(1146,7416311779893550694533),(1147,19647332235236435579551764),(1148,126453636186244),(1150,8855405539813737365657),(1152,279803768797938281253037219872),(1154,3481969),(1155,684627416702812184),(1156,633883637795466583818462560413),(1158,1008886589873487968),(1160,563016480854868028),(1161,136353804623958),(1165,1387177410411536413),(1166,1040435979876663446),(1167,8191075032088595030158),(1168,9298059812248247607377),(1169,75261240684760147736109080),(1174,314470926191642825358326612016),(1175,8892371098750474723463),(1181,6198808639033460564008),(1183,169335864131637),(1184,25692072022792769380810781),(1191,1040455773166649551),(1198,240188780772654411993527296020),(1199,8855139785649448198197),(1201,208915598516293),(1203,548888),(1204,67797767502730360792979213779187810336),(1210,16643981415),(1211,240188780329932567419241570324),(1217,1391665616876118045),(1218,1085491219550249096),(1219,9150287690829337894965),(1220,905331288449286279),(1222,1117012568181407864),(1228,11843318662559812943920),(1233,9445818456959444263057),(1234,711649014467035166),(1236,9298113844446847803421),(1238,12349366422),(1244,131951194325124),(1249,1139534415213011092),(1250,1085491218744549509),(1251,2398315440155648008200),(1252,9335137992517187403981),(1253,1139543210634780829),(1255,3136239255646682480669),(1256,4464580475937247166496),(1257,9445602229744121905176),(1258,64382863942353719494115463),(1259,1013427028240867481),(1261,138554573168781),(1262,127007083225174),(1263,186922681524277),(1265,38385793119739176460476436),(1266,7416460413524660895889),(1267,16644882552),(1268,1071983720075305111),(1269,3914975527847423274356054047203469),(1270,1035946125218201747),(1271,479138343962291102634094280808997119688736),(1272,1441187618040832017),(1274,16980582625),(1275,3568500365629846266118971612470086499058311193),(1276,37480722203628425615786028),(1278,7121303503895436451997),(1280,76473450412173454421926028),(1286,968382232652865668),(1287,16980582593),(1292,4503172830366779974592985813885070),(1293,76473413541208803838730374),(1294,9445818456959444811983),(1295,1013427027905249413),(1296,1040449725516685447),(1297,131956831412336),(1298,1080981019094589574),(1299,959382182841000069),(1300,1265562078530674713),(1301,4686035998005518393373),(1302,37782510914142568894898198),(1303,10330613570575056158737),(1304,4612122896730717134873),(1305,594281042256102087718092349572),(1306,77378373745326614956474513),(1313,981897982156210240),(1319,9445872482559229968544),(1321,1387177408263856153),(1323,106389641527147772022104089),(1324,118211795427461),(1326,846777897163571333),(1327,14228070484),(1328,99136086640987943144554504),(1330,240188176051521727687804821529),(1332,1116972980930379896),(1334,27808430103891370167140360),(1336,257520848017045989605989679112),(1342,1751936540138848260),(1351,981901280825409620),(1358,2535558721303479567159450793091080),(1359,981902380337037398),(1365,626472622134718654160500687036),(1366,1008926177124515936),(1376,990909029768396933),(1377,8302016735000147902669),(1379,152458630924802334858062705820768063848457),(1381,8080633278769633886343),(1383,10330505465492771381255),(1385,15503483004),(1390,2892057),(1391,127247965378616271093178393),(1392,594271973283083419918869364882),(1393,6383316631413488566420),(1394,279803768023161519357078741012),(1395,136903425425432),(1396,10330415389651463372805),(1397,1387155418501259289),(1398,9335174024058354057312),(1399,3416445),(1400,14056855885013754445856),(1401,4612172460519766851664),(1402,4612172460519766851616),(1403,968380033495408775),(1404,131401304367238),(1405,14362329209),(1406,1153060609606951132),(1407,4685968444011913281567),(1408,544759509646406076895413289100),(1409,8302025743298779676831),(1410,113260906021007),(1411,3383679),(1412,1013428127551529110),(1413,936862535437025415),(1414,959382182841196677),(1415,4612122919271846354961),(1416,62870636594538024132509831),(1417,1157564209166024768),(1418,12544348973407935045657),(1419,869299742987010207),(1420,206716306792489),(1421,176475173322772),(1422,139102382563529),(1423,11806353092076122742801),(1424,1139537711398584407),(1425,38387453493361538668937248),(1426,3121461),(1427,1157494381789249600),(1428,3416405),(1429,2150098845719631791801134525636612),(1430,101709120864280),(1431,7637807818416556556438),(1432,127008023060646),(1433,3514721),(1434,29319919527907518755242016),(1435,1445708813008764960),(1436,19647332235247981995261972),(1437,12953526324),(1438,15348127970173423058976),(1439,3481897),(1440,229251731456020),(1441,1040449725517078678),(1442,563009332753899549),(1443,1013428127752511638),(1444,131406069620886),(1445,999917328266420359),(1446,38387453479834795660148768),(1447,4612172460519766794272),(1448,8117526771866264641683),(1449,122060220211335),(1450,105015374389413),(1451,1153060609002799292),(1452,1004420928699408543),(1453,262470492037476332793191841836),(1454,532377693099202665699121373334),(1455,569517405582612531626422485140),(1456,7933005284632488460420),(1457,120960709206164),(1458,104465953898643),(1459,16644751480),(1460,77380587498732848208527522),(1461,7416320781044350500996),(1462,1139527817807241364),(1463,62870636653085369849487502),(1464,9150310226421875671070),(1465,38387564232374424342700063),(1466,3416373),(1467,9445872508949925167261),(1468,154485410668564),(1469,2793781),(1470,382843355278901268),(1471,7084252354570109820981),(1472,229252201357332),(1473,131955824976004),(1474,29319845709414273399390228),(1475,3514709),(1476,7121280983148990349448),(1477,1153060607593250925),(1478,4464580475937247166512),(1479,1013428126947205273),(1480,1139543212849635536),(1481,116010826121366),(1482,118207835963539),(1483,57429880105953286979477646),(1484,8191322748762146988182),(1485,29319845686869884097691656),(1486,72543888064565304504762502),(1487,122060220711091),(1488,8892235973167320187033),(1489,563009331076177940),(1490,19647258394216945212899348),(1491,118211795779732),(1492,11806479192864883712025),(1493,563000534983155732),(1494,563003283292266516),(1495,563003283292266521),(1496,169882935853116),(1497,4612100382582011887636),(1498,1711436584387518493),(1499,257515709381291294091886379016),(1500,1040449725382860933),(1501,1017935026518900883),(1502,12885614656),(1503,959379434061930644),(1504,999901932284960910),(1505,117112082866324),(1506,176475643224084),(1507,7416311777694326096017),(1508,1139514621251829917),(1509,84632629477127711229132808),(1510,118211795386501),(1511,1135039062661013700),(1512,15168315597),(1513,8855455092055700259016),(1514,113260906135695),(1515,2039977),(1516,279796513545776008663348224020),(1517,9482765988852080984242),(1518,89464347903039054343880729),(1519,120960574455941),(1520,911223011752229737491532685329),(1521,3121473),(1522,4612100385331395133472),(1523,209460992057380),(1524,4685909879623765975069),(1525,127005942472854),(1526,1013416027151532104),(1527,124259109773476),(1528,89464679944432381115809817),(1529,120960574963913),(1530,1017933926738911410),(1531,563000534983155748),(1532,2398355975300804935697),(1533,954862087518232597),(1534,2039989),(1535,10201260056),(1536,711652310518341665),(1537,15168208933),(1538,1085480223628624008),(1539,671105070129446965),(1540,66498779337604652276875317),(1541,626465669888815059372287918226),(1542,117111948648584),(1543,15503769766),(1544,1139531116677685405),(1546,11806488217657465503775),(1547,71333560125763488272449669),(1548,3449161),(1549,2892105),(1550,8892371098750877769924),(1551,257520848090832965900962103304),(1552,8892344059559383679133),(1553,4686035998006323879967),(1554,9335137974922450845856),(1555,59543433953165718772588552),(1556,1040455223410835663),(1557,1135039062660972740),(1558,76171182140342292813521032),(1559,1139514621721690274),(1560,104465953792135),(1561,959382182504931349),(1562,117657945759768),(1563,14020543417298191360060),(1564,229256563753020),(1565,1135031365005623451),(1566,4612122918174146920480),(1567,9298240001319292731525),(1568,9150490359409638965264),(1569,76471679385110996365615254),(1570,123709756727494),(1571,118210788761747),(1572,139103389196489),(1573,229254349103172),(1574,14430027923),(1575,18135842811238431282331656),(1576,3449113),(1577,2629913),(1578,549710364843370507276530139281),(1579,257506036793989630105254789128),(1580,9445746393866841890961),(1581,137454121795771),(1582,124259512541371),(1583,1117010915222388856),(1584,1445673074249875476),(1585,2040001),(1586,9445872497402972487837),(1587,9445746392766927315089),(1588,869298643609600157),(1589,869296994543485073),(1590,2398355985748044546068),(1591,1531274456545533977),(1592,12987016787981905764384),(1593,4612122919274463854624),(1594,1544788004811014176),(1595,27808429941757935089778696),(1596,4612172442925433061408),(1597,4612172442924828983328),(1598,257520848090801439051752808456),(1599,10330415388002196004872),(1600,3514697),(1601,29319919473864323226796049),(1602,314470321470415540720478142508),(1603,118207634505854),(1604,4848067886442458044785301598109828),(1605,12987016787982039646225),(1606,126458199482470),(1607,8338666980381257539604),(1608,4612100396326712680473),(1609,58033088484009311853781017),(1610,1787965337157812228),(1611,68010010390135472353722500),(1612,563000535318700052),(1614,126458065313876),(1615,8302003221998215504005),(1616,549697972062271710891632468118),(1617,68312426258419626032734356),(1618,14227923028),(1619,1261090910939324436),(1621,277331515939624790701357154348),(1622,15973802159),(1623,127005539819670),(1624,279807698323500492044639010848),(1625,99136086501361510953328648),(1626,115458788352121),(1627,99136086609449551411879961),(1628,3579060207449779937300),(1629,1387155418031357977),(1630,1153054009516957872),(1631,5679589725277450111145773069705236),(1632,19647332181193240051105812),(1634,229254349103124),(1635,3579091739247865233428),(1636,99136086640987943144570948),(1637,14610298737421724516418),(1638,279807093712985204193264795680),(1639,13023869734385554604100),(1640,1157562001888608368),(1641,990910129816895621),(1643,11363757328497979400217),(1644,16712081601),(1645,139103388934308),(1646,381133865048022566926482073413704879431705),(1647,11806208974137992618001),(1648,9445746393866707402911),(1649,8301967182756440096913),(1650,9150598491986426708088),(1651,1139548159443697837),(1652,990911779084845262),(1653,93095995991450509312958484),(1655,74960817064825511073480744),(1656,154487558414356),(1657,118210453332121),(1658,1335320),(1659,9445818456958974943392),(1660,9445746396066401747101),(1661,1040435979876712623),(1662,8707854109071897624645),(1663,123314603042287727034376258),(1664,111229919670200760267186217),(1666,1035937873579024425),(1667,9335174030109628235964),(1668,127008760733831),(1669,959382182505652377),(1670,124255820914821),(1671,36557989103176568615828316027817656456),(1672,1035908187637710975),(1673,139104396042404),(1674,123314344747336099095494722),(1675,124257968726189),(1676,80273342496889),(1677,16980148387),(1678,138552827412601),(1679,1080943083862237225),(1680,67101729398243836627697809),(1682,84122774044758),(1683,8486470664937689784454),(1684,13614165544744260255752),(1685,138003139313814),(1686,1040445876621869191),(1687,7084198304777511510057),(1688,6004187514351650867525729707696164),(1689,8191183127276483240086),(1690,9445602261634188050582),(1691,72846082459336082153635976),(1692,1004404982089474194),(1693,1085491218744918152),(1694,6494006103054195196039),(1695,1139534415078768788),(1696,132506319429833),(1697,1139516821281816738),(1698,1135011022027219100),(1700,1121484278817038484),(1701,2031703),(1702,12986944727639021322271),(1703,4464580475937247068192),(1704,1080973869852729385),(1705,138004548583588),(1706,896314743211597958),(1707,11806425149670160670752),(1708,1080990367828746281),(1709,3023129),(1711,9150454357554480742416),(1712,995412629462950021),(1713,9445746396616157946057),(1714,968380035106226335),(1715,1531277205727518788),(1716,12987079838376621506589),(1717,12987079838376621940768),(1718,106115690905630),(1719,12986944727088862855199),(1720,10330559504839942021139),(1721,123709756727431),(1722,13577880060690558484528),(1723,1013430327111753878),(1724,124259579633797),(1725,14647097636781151133702),(1726,7674777890300112208007),(1727,1139527817807634633),(1728,990909030104211589),(1729,9150589481488032718968),(1731,9445818456958840709280),(1732,62871559003799854209179781),(1733,186931808477204),(1734,53199119357155448965939336),(1735,106115624247446),(1736,983009019136208714960300400665),(1737,10330505466592283009046),(1739,968379483134885918),(1740,117111143178387),(1741,12987070831176964505632),(1742,968387732626989206),(1743,5030552625516973389041000359534712),(1744,74961555258889419034435704),(1745,9150553421901131186296),(1746,299484210213223333887750577621363996172296),(1747,17614238560735380225243086713983975468),(1748,1040453574143418569),(1749,549710363109187388973622886534),(1750,1135025313731870844),(1751,515045321926098099812703469702),(1753,4464580457792821952520),(1754,8302025743298309906577),(1756,14093884491595489198127),(1757,1157494381789184064),(1758,86441664311034065799340054),(1759,1071983720075550921),(1760,990910129817288852),(1761,11806488233050628382752),(1762,10330505466592283009044),(1763,11806479192865621934111),(1764,1139543211977023664),(1765,1531274456545304595),(1766,990910129816895557),(1767,1040449725718405270),(1768,257506036793989633953746812936),(1769,544997683828957251),(1770,990910129816248341),(1771,4464580475937112850464),(1772,968378385436033183),(1773,89464975092337560468619289),(1774,123709756727446),(1775,118203875909655),(1776,869292043318198288),(1778,76170591758968490734878868),(1779,8892371093253319286929),(1780,8043748802220925706402),(1781,16644882519),(1782,33854018585804027250196524),(1783,1589788262325731336),(1785,14905446628855839596585),(1786,132506655146159),(1787,257520848090887012944982867976),(1788,257520848090832965900827885576),(1790,9150584977888807780472),(1791,118211594494087),(1792,1085498366040055973),(1793,10921224649951181832200),(1794,1589840494832894014),(1795,9335169515514481582200),(1796,76473265944715673285705885),(1797,257515709381282286892631638024),(1798,77380144655278989489987729),(1799,122060220317767),(1800,1040449725382860936),(1801,9150670547930928717944),(1802,9335137979321101549730),(1803,1134993975838253151),(1804,954862087519248519),(1806,38388006895682649101434911),(1807,7859209291242790887558),(1808,122408425186410819356295234),(1809,119688342092277903713206338),(1810,487779811128841541318787465224),(1811,15532302638996890222600),(1812,12987070831177568526368),(1813,1085473625552068770),(1815,29319919473846178935898120),(1816,8523395679381877997718),(1817,1040449725516660871),(1818,10330415389101976133654),(1819,66498779337645340180627590),(1820,968391031363379333),(1821,112713431916677),(1822,1040453574143320214),(1823,968389382498754719),(1824,114362699792517),(1826,923348437818286213),(1827,9335137989766461898914),(1828,122060220735623),(1829,8523395679379461947524),(1830,66498484090639526938181777),(1831,62870636662092569238446220),(1832,72845455265533977341075596),(1833,571994796929120273702052946068),(1834,53198639737299335484866695),(1835,38387453479834794720493599),(1837,131957436063918),(1838,9335178530961348853917),(1839,118211593625671),(1840,999920077985456290),(1841,7674638256168252850309),(1842,11806208974138261053457),(1843,12986944721041146249247),(1844,1139543209829343394),(1845,1711436585125814325),(1846,2150116177182228783602249391816713),(1847,69521425950599287018160275),(1848,12987016787982040137801),(1849,119687567112829833253822501),(1850,77380144799411770892746909),(1851,12986944728737324933137),(1852,1035942826683719814),(1853,76171587937192766292426938),(1855,12986944727638283509791),(1856,968375085693083784),(1857,9297969744653746610197),(1858,1013428127752511641),(1859,11006746693),(1860,1153054009718317232),(1861,122060220809369),(1862,4612122919271846379549),(1863,4464621025928227135520),(1864,2292184663456931848695686485114912),(1865,2576128492272046993798201755557932),(1866,1878069769794920477),(1869,968382783885197465),(1870,7785431311701242953865),(1871,34156139369260889183625233),(1872,1711436585461522509),(1873,69521167673658758919274630),(1874,13577312602188096593959),(1875,14093884491596093440062),(1876,12986944720490987782175),(1877,279807698175895011507852148768),(1878,4503205020737253030085446568378502),(1879,571986635831251618766458634385),(1880,76473450380641657678979229),(1881,6493974569610265034833),(1882,1121527164602957921),(1883,69823768085953089964859545),(1884,15839584420),(1885,55616491367525793297211525),(1886,15839584452),(1887,959367887847833733),(1888,118211795796118),(1889,1085494518890553545),(1890,15503769735),(1891,12986944728738600443921),(1892,120960709206212),(1893,8191322748760469250202),(1894,13577744952702140219440),(1895,9335137998564702724284),(1896,9445818463006959935664),(1897,1531276106215890964),(1898,137454457340082),(1899,120960574963845),(1900,1022430378534166662),(1901,122060220711065),(1902,10330613559580208341014),(1903,7748474768760792842387),(1904,1589824000480419869),(1905,990909029500035205),(1906,1387144422915022873),(1907,14315015698960621871108),(1908,1085494518957596873),(1909,8301958157964865118341),(1910,8302025743298712903840),(1911,626470506366834265832541364386),(1912,309519165997544756919495245870),(1913,66525352976425),(1914,1017921280006226052),(1915,5192923322692747408753945948192913),(1916,38387564200849226951163935),(1917,1040449724913057928),(1918,66497856775238581711192197),(1919,1035908187637710969),(1920,118211594543254),(1921,9445818463005617553553),(1922,117112082899092),(1923,959382182840967301),(1924,131957436039359),(1925,11806208975237504294929),(1926,123709353992340),(1927,207261498900500),(1928,122060220809351),(1929,1013428127551135879),(1930,999917328669073543),(1931,122060220833927),(1932,11363757346092111798297),(1933,968375086901149849),(1934,16712081633),(1935,139104396001444),(1936,131956898906278),(1937,118211594215559),(1938,9445872500154972758173),(1940,9335061429123893952540),(1941,8523364153085176357026),(1942,1139528917520589001),(1943,8191322758109539254407),(1944,1139527817807241369),(1945,1139528917520195737),(1947,1085481323140251784),(1948,968386633316499591),(1949,1040442027995627655),(1950,138003609215111),(1951,11806488200064943775769),(1952,120960574529683),(1953,3568292112821534112498423335988793390680842272),(1954,117111478452371),(1955,15503753380),(1956,959350843269693468),(1957,117111948648646),(1958,557138005042184789482498416793),(1959,1040455223679312073),(1960,7674750867053080682629),(1961,1071983719337238694),(1962,2398355981898344538132),(1964,111225344864159680946511889),(1965,1135039063399170237),(1966,111225344864159681416273961),(1967,7859249834636969386117),(1968,16980582641),(1969,990910129816969369),(1970,62871706577752443885592712),(1971,72845344589573134576918664),(1972,1085485721992159433),(1973,11806353092076257116189),(1974,64987400661665223802036359),(1975,12986944727638752878617),(1977,76473782453559083605967007),(1978,4462655056205404788154478449705044),(1979,120960709206217),(1980,97867676172351),(1981,122060489285782),(1982,2031683),(1983,1139543211171717268),(1984,132506654974153),(1985,950367285595668612),(1987,117111478493331),(1989,524947030216791854562606645380),(1990,557140118928181498678174949518),(1992,9445746396066402181280),(1993,9445746396065931976861),(1994,887310291930628229),(1995,968375085223190663),(1996,123160269267102),(1997,27918278760),(1998,1139548160517439581),(2000,32040297616812779986280454),(2001,98967322140813),(2002,96718677692073663508422681),(2004,131957436039345),(2005,11806425149670160539665),(2006,9335137995813507465384),(2007,8855419053362740609158),(2008,986405430476644500),(2009,1711436584253612092),(2010,1878069770600489028),(2011,206716307120201),(2012,1013429776953188487),(2013,10330469437794794242065),(2014,968380034703474847),(2015,77380587633858430155210914),(2016,38386973855492673059938324),(2017,279805884528888644087987830792),(2018,15839035461),(2019,12987079838376688615455),(2020,7932829618957179732100),(2021,1022438075987951764),(2022,616566683636709944032788775009),(2023,11806208975238309601309),(2024,4464580457792821968916),(2025,3579091735395950632980),(2026,67103315863271821324558481),(2027,12986944723789791436832),(2028,950360688592978068),(2029,1531292599292960788),(2030,72845898136035275568423069),(2031,118211795820692),(2032,130857387614409),(2033,1017930077441392789),(2034,12986944727637813633041),(2035,999917328870719511),(2036,7121258461852519940258),(2037,1080990919329956006),(2038,1585320401457225760),(2039,990909030104375444),(2040,1080990362929848399),(2041,124258304163973),(2042,12987016787981436035104),(2043,136349240836228),(2044,139104932995241),(2045,139104932864153),(2047,163281033789460),(2048,9150292209824074612856),(2049,1008928926910234782),(2050,126457260007496),(2051,3394583751268568899604),(2052,2515281262251981731506388558430236),(2053,8892371094902989766861),(2054,1071983717256577174),(2055,25692072022796618007052313),(2056,2576145827361938038853907807453232),(2057,5192923327529852774855759541543062),(2058,15973802153),(2059,1040429382202810518),(2060,8302025743298712567953),(2061,9445818447062430515375),(2062,77380144655278989489971345),(2063,14899929235),(2064,633901773380077451713015414940),(2065,828759099802173573),(2066,1153060608667254963),(2067,15436071033),(2068,1884281),(2070,954848886466486293),(2071,9445746396615688069273),(2073,8191322730618124664967),(2074,968389931314954393),(2075,122060220833945),(2076,549710364806472495737670254724),(2077,129755526832261),(2078,864795044384989340),(2081,1067476821644779680),(2082,990909029500002437),(2083,130857387704455),(2084,10330316306611035054088),(2086,8486502191235465855176),(2087,1080990919330218182),(2088,16711950529),(2089,954875284611965077),(2090,1062973768954380456),(2091,7342691439533838475398),(2093,1139534415213011140),(2094,1139534415213011077),(2095,15089914069593136472110),(2096,17614238568164229386743457245607403566),(2097,4612122914324849532953),(2098,936859236700323973),(2099,11806353092076257017881),(2100,1711436585126027349),(2101,968378385838686361),(2102,89464347903039054343864345),(2103,62870046285209169761992837),(2104,80273342496881),(2105,10330505479785952739345),(2106,8782540869556344792471200375939080),(2107,762648444787387575371703951380),(2108,1878047777884643353),(2109,7859182271293958594710),(2110,84627943648308485461057558),(2111,6789122479188201316487),(2112,29319845686869884097708052),(2114,12987070831177568526416),(2116,56494056015493839417948360825565659140),(2117,99135754491495030840434713),(2118,8302034753246343700625),(2119,11806425149670295044137),(2120,279807698175895012607363776544),(2121,89464347812963213304201221),(2122,1711436585125765173),(2123,517249969098023311461261407400700556984364),(2124,11806425149670295044141),(2125,138001461330070),(2127,2555858464788871334371309776289822),(2128,11363433064927097757716),(2129,12101532538946816909380),(2130,14905541226988472623148),(2131,5111761499650803220531328954204325),(2132,120960574529669),(2133,1062960026334036105),(2134,8892402629996791210129),(2135,954875284611965065),(2136,3568263527607189246879915393821370851401130001),(2138,11806353092076256960529),(2140,1139535514053419196),(2141,14647012049144898576388),(2144,869295895099048086),(2145,11363487112520941248532),(2146,59847953106111429574983815),(2147,869282699281612948),(2148,14610330271413866733609),(2149,119688268305299409180672066),(2150,14610298723676822274079),(2152,1153060607593390281),(2153,9335070422577039343748),(2154,111225344855152482161532969),(2155,9150598493085333971064),(2157,855785095411523719),(2161,1035947774888738918),(2163,1013429776953188485),(2164,8744680039376146169992),(2166,59243416400319521383055493),(2167,1135030266232430748),(2168,14905446628856040955950),(2169,8264952076524132671509),(2170,8855247886883912065045),(2172,111225344855152480013901863),(2173,17614096554156082120668584884350394414),(2174,1085494518957334694),(2176,17614096554156082120668585983861948447),(2179,702630817612669013),(2180,8523382168584002486419),(2182,14352044306644888551455),(2183,8892393607403165769904),(2184,76473450434699699634307231),(2186,11806208974137992667153),(2187,9150287705672744869909),(2188,1013429776952729726),(2190,1035908187637710935),(2191,10330469431197724491796),(2192,614073875976916142143262736504),(2193,9150598491985956544632),(2194,9150598490336890331256),(2195,9445818456959310045329),(2196,9335137992517052792977),(2197,67102725648525156399890567),(2199,626465972009548977187404972164),(2200,4464440851152645595156),(2201,1134976381840236629),(2203,1013431426018943123),(2205,13577312604388730724400),(2206,76171182090807096301387908),(2207,279805883643345844957060694033),(2208,132504910110884),(2209,8486466154740724072582),(2210,12987070831176427577376),(2211,74961702832839809687953528),(2212,1135039061654339780),(2213,15436079171),(2214,38385793119739175386734612),(2215,7342632901535245418628),(2216,436895897461628957),(2217,42540427911501233245253872567243161745),(2219,1387199400644091929),(2220,126456723136576),(2221,15436611648),(2222,126458870620256),(2223,2576145827664243249198766473297964),(2224,172884213875458018691234231915361341915180),(2225,12987016787981905371153),(2226,34154847921514998585786385),(2227,5030394144708872336056133819244564),(2228,801736952080752790),(2229,36573585040478146920652820),(2230,968391031363133587),(2231,981901830849675412),(2232,1878047778220187677),(2234,111225344864159682556985361),(2235,4169401060404111065105),(2236,4169401061503622692881),(2237,1116958684795887703),(2238,9335169517714511872120),(2239,115457101755155197461012511),(2240,72846303802253867834663062),(2241,702630816807034901),(2242,122105418783588687511167017),(2243,99135754568056224505733137),(2245,515041393876433066745964642444),(2246,128452537793668148296753200),(2247,10330613552982870097937),(2248,34155733495824480477544465),(2249,15502729255),(2250,49183728018801824099406388264465137670),(2251,262470492295739760873408970758),(2252,240188780329932554224498057238),(2253,851279296895164548),(2254,6862963503626974257287),(2255,21103786620225480697445307646606786604),(2256,172882219992887139989534888947869112811564),(2257,124258304303237),(2258,127007083274373),(2259,999917328870719647),(2260,131402243891334),(2261,132506655056079),(2262,15503597743),(2264,5192923329041194566371423450169506),(2265,9445872513898667016349),(2267,693309293558915852772340604950),(2268,41210530509533317509903960959219826808),(2270,1062973768954421416),(2271,1139540462795194525),(2272,62569327476838052316414088),(2273,67101729398244386517729422),(2275,4868293345967529398097962876371080),(2276,8194407950801318875095517702299680),(2277,1040432680536367254),(2278,616563660215058997970860163174),(2279,1873533183275270192),(2281,15089945617330784911409),(2282,954878033323925636),(2283,124807321944214),(2284,14647043593583743614985),(2285,124809201172684),(2286,1153060608063275196),(2288,1139547609150259284),(2289,76473745587104629921317032),(2291,38388006873149807557607455),(2292,1157564208629399648),(2293,1000352270494138392211066626080),(2294,66498779238544706290983045),(2295,67103020796430335752716433),(2297,127007888842916),(2299,8191322759755786788996),(2300,1139534415614607388),(2301,74961259836229473207877752),(2302,68010121088617062100770900),(2303,8523413689382341042342),(2304,89464347903048400192700433),(2305,119861063303365),(2306,36573843402994766265679897),(2307,8194885799887723414043628885344281),(2308,626470506182420872690228863164),(2310,72845344585069535083765900),(2311,10330505479785952755729),(2312,99136086532888357612363801),(2313,1000352270494106844473351020576),(2314,9335119967121145446562),(2315,65894242622850078675615876),(2316,14093884489946423107615),(2317,8523265057948509159574),(2318,139103724535895),(2319,139102919499972),(2320,9335137974920974426265),(2321,9150485859658302169097),(2324,77380144848951916751347888),(2325,8892339564757392293904),(2326,76472601839432464497975458),(2327,12987079838375883300889),(2328,6641530511650326749316),(2329,12986944719391476154397),(2330,9335020892328396341407),(2331,932355636938735751),(2332,67103426737414140121596054),(2333,129756533653668),(2334,13422764104),(2335,14093884489946221633567),(2336,812186592599899358982828531782),(2337,15089733919008555704326),(2338,126454038781976),(2339,7859249837935705792647),(2340,8194393093405153348619335882883104),(2341,1080973870188404841),(2342,15435874391),(2343,62870046294220767264604295),(2344,14295834787),(2345,8302034753246813429905),(2346,6653437518339196800118881595760708),(2347,114362699776135),(2348,12987079838376689000521),(2349,1040435979473903751),(2350,1085487370991116421),(2351,7674750865952830988453),(2352,118209849376915),(2353,15033376864),(2354,1157564208629350464),(2355,277330607474187983474303238160),(2356,1040449725517078681),(2358,990909029500035219),(2359,968391027940466823),(2360,4612172460519162552345),(2361,36573585040491341865492500),(2362,4361238044940164596073191516143624),(2363,8782540869556344792471200375971848),(2364,122060220833990),(2367,17614238573113873849913672600012554271),(2368,127008761258119),(2369,991339),(2372,132506654990534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec8e5838d093d 0x1c4a609c3f108f2 0x15062a085a71146 0x169e31d86431321) (w 0x40a2451c78d1531 0xa4421d835319f6 0xa4622383a107d2 0x111c14889fb1fd1)) (q (w 0x27ec3b442918742 0x363c52e8c868877 0xfa43c68aa70876 0xac3c482910742) (w 0xfa66f4860e8523 0x48f221dc0310a65 0x40a2223c1151c2a 0x111c14883ad1f5a))) (q (q (w 0x14dc24a49fb822a 0x48c47bf81a3030a 0x408c0478cbd050a 0x2e2480d8ba10142) (w 0xfbc5278c430572 0x350c21f838113f6 0x48f45f6844708a2 0x4543f18291075a)) (q (w 0x222423740a1852a 0x12ac44b41a390da 0x18c11642919aae 0x10fe4cc848e8703) (w 0x3d0c5ad858f12ed 0x2baa223c25506ba 0x35ac223846f884a 0x225c47690c31fae)))) (q (q (q (w 0x20fc422884716ea 0x1fc12a812f0342 0xd748789212888f 0x20442af84ae892b) (w 0x12ae56986cb2502 0x4e43c883eb1549 0x2a5446f86591e82 0x1fc4e38447133e)) (q (w 0x2b6c5648a6b0e86 0x1042558a83052e 0x1e643b286cf0da2 0xfc01586cb1d6a) (w 0x20144be8bd7142a 0x20462178bf68957 0x110409c83eb1869 0x18ec321896d12b2))) (q (q (w 0x25fc611895b1022 0x1b4414b803f0056 0x46c62748118d96 0x271c4c986590bea) (w 0x237c53a85d300fe 0xa5c5438a07098e 0x1c2a444c2550da2 0x3b54304896d8c42)) (q (w 0x283409c83a90bb2 0x5b43c8888907d6 0x104180881120c6 0x1b3c3689055051e) (w 0x2f5c40287990eca 0xac3a184ab085e 0x12ae3658eb5007e 0x1f92408c125140d))))) (q (q (q (q (w 0x1b2c6bc8c3f09a6 0x1f96365869f1372 0x1faa1efc3df1895 0x12ae25584830d4a) (w 0x1d3a444c72b20a9 0x9744c9497d8a5a 0x10fc07b89b3085a 0x173c8d6835715fe)) (q (w 0x1c1c5538fcd0b1a 0xfc015851f0a36 0x312475a872d0d4a 0x3af438686cb0956) (w 0x356c3af40f79df6 0x10fe1b785a51f76 0x219c1b7825501ed 0x3e8c0198efb11ba))) (q (q (w 0x12ac59084cb1fe6 0x264a07bc03f0d96 0x3f4034825d138e 0x152c4fc499981f6) (w 0x169421f867b170a 0xc744cc89492322 0xc3466d82971f46 0x16142c48bc10616)) (q (w 0x405c3a78e5b0aca 0x4bc57f89b3030a 0x2954553836f04aa 0x1b2c46e8867150e) (w 0x2c8420e87ad0e5a 0x157c1d4803f0056 0x3dc86989b9096e 0x4a042558eb5007e)))) (q (q (q (w 0x469408940f78d96 0x2d2207bc0f707ee 0x1b94827811387aa 0x1076365879f1d6a) (w 0x280c5428b73135d 0x285c90c89a6887f 0x2c1c482875f06de 0x167c35a88e111ce)) (q (w 0xa1c33b8c01087e 0x3408b83d11ef6 0x41543868723225e 0x1074278870705fe) (w 0x12ac3658eb50e5a 0x10763cf803f17ae 0x2374433812514e9 0x2c8407b8bd7083a))) (q (q (w 0x284207bc03f0956 0x298c5eb8a7f088e 0x1d2a092c03f0056 0x4943cf8b310226) (w 0x2a844bc8a9115aa 0xfc590843d01ee 0x201425586cb1d6a 0x2f5c4088a7481ef)) (q (w 0x10765eb91e2824b 0x1f1c34f8d791371 0x1d3c17f90550f7a 0x1e641f585d1129e) (w 0x10fe365803f17ae 0x2c844b781251541 0x107421f803f0956 0x3ad401f80f7100a)))))) (q (q (q (q (q (w 0x12ac7b084ab0d96 0x3fe47d68d0681ef 0x176476a4125807e 0x1b2c1f581390752) (w 0x14c43858817083b 0x415402084d50602 0x1e643b286cf0da2 0xfc3658a4b1d6a)) (q (w 0x4e2092ccd9024a 0x1e4422a83eb10fe 0x1d9436786d109a6 0x49405987990f3e) (w 0x2f5c4e68a4b0e86 0x336407b86cb1d6a 0x175c1ea860a8167 0x205c3cf8b3109d6))) (q (q (w 0x292c0598f811486 0x1b2c75a8cd90e86 0x18ec61340b381ee 0x167c51c8a491856) (w 0x44ba092ca45146e 0x27fc37d812509b6 0x32da092ca45146e 0x167c37d875b1152)) (q (w 0x413c3868a3709ae 0xbfc3a490550e96 0x27fc522872d0d96 0x12dc6019194887f) (w 0x41f465b9211009e 0x240c423886b1832 0x167c03f875b1216 0x2d243a744479482)))) (q (q (q (w 0x111a22acb3107aa 0x4154185870d0816 0x102e4ff86fb0056 0x1fc205897d0249) (w 0x27fc21f8455146e 0x1b6451c8bd70f3e 0x1b2c75a872d007e 0x20144b28a4500c2)) (q (w 0x3dc0598bbd1476 0x253c21f874e824b 0x259409285d117ae 0xfc5de8a3b100a) (w 0x2cc07b86cb1d6a 0x14b4003841a8167 0x3d1c61583290566 0x2ca07bc6cb1d7a))) (q (q (w 0x2b7c49240b398c6 0x4961b78e6b0df6 0x8c413b8d2f1ba1 0x4bc474898b0786) (w 0x1bec092802b1472 0xee2092c07f0056 0x43d4217840b8e4e 0x106e0158a451522)) (q (w 0x102e217812f0815 0x4a40928a3714e6 0x471c69841258056 0x31ec495823110d6) (w 0x248c1b786fb0f66 0xfac092896512d6 0x154c2ae803d1f46 0x4a420d86cb1856))))) (q (q (q (q (w 0xacc2f780331df6 0x1c347a382970652 0xfc402802b1d7a 0x27fc2058a04824b) (w 0x1fd4094812512c2 0xac63188050f32 0x3bec2f782970e1a 0x3af419482b30066)) (q (w 0x73a092cf47007e 0x44fc4a541298fba 0x4bc37d80fb0817 0x25c45448a7717a6) (w 0x4a45048aaf147a 0xc2c8d68cad06ae 0x343d285d718b6 0x201403086cb0e46))) (q (q (w 0x17bc7d1802b18c6 0xca415980331df6 0x135c7a3803f1d7a 0x1e7a07dc12509e2) (w 0x1b94370904f0226 0x222207dc6cb01f6 0x3408b870705fe 0xf441ea8c0f09e2)) (q (w 0x2e0c01f86cb0f3e 0x2e0c268879f13d2 0x1fd2089c0fb0d96 0x3208bc1171bba) (w 0x884205412589a2 0x29dc350812f0df6 0x282455789711512 0xc0438587dd1626)))) (q (q (q (w 0x15643c391bd20aa 0x2a48ea8e4b0bb2 0xec09289b909aa 0x1e7c1e781172406) (w 0x20141f580610f32 0x3ec01f802b18c6 0x135c3718dbf0226 0x45e36586e109e2)) (q (w 0x107417f87071a55 0xfc36586d120aa 0x26d411e8e568253 0x3dec1438ab50cee) (w 0x28f44b8836f155a 0x1c1a110ca09155e 0x1f74444904f05fe 0x2d2409485590442))) (q (q (w 0x44c08b872d0f32 0xfc365880501f6 0x281207dc0b318c6 0x257c54841139276) (w 0x28e4474898a822f 0xac08981171196 0x322407e823104ee 0x1e1c2ee8009227a)) (q (w 0xf3c29a85890fca 0x1d3c72d84431d8a 0xc0419187071e42 0x114c4ed888905fe) (w 0x20143cf86cb0fba 0x263868799007e 0x44e54c8b210fe9 0x262a004c5590011))))))) (q (q (q (q (q (q (w 0x2dd466b83b9085e 0xac5fd81a1107e 0xdbc4e7411797fe 0x2a845038a871326) (w 0x8c413b81171476 0x1474644806901fa 0x14b42c487e5227a 0x1d3c72d84431d8a)) (q (w 0xbfc18087071e42 0x415423982970082 0x114c00491bd0da2 0x1e6436581130fba) (w 0xfc0158c63100a 0x154c28f80f68013 0xacc01986cb1856 0x3d1c01f8ebd0652))) (q (q (w 0x2c843ee8a9881ef 0x1c2c3f28a86822f 0x2224431830120f2 0x29d4296853517e2) (w 0xfc01586cb09ee 0x281c1b7880512de 0xa5c59c41299542 0x26cc386846b0da2)) (q (w 0x56c118826118f6 0x189c31081190d82 0x4bc2ed8bbb1daa 0x143c5438a9f0962) (w 0x131c26184cb09ce 0x25bc217836f0252 0x1b2c51d8aa1140e 0xfc015880500c2)))) (q (q (q (w 0x44c3c8845301ee 0xad416483d5079e 0x2437186e10dba 0x1e643cf811701ee) (w 0x318c01f86cb100a 0x3de2298ab28013 0x2605980fb0011 0x1074506896d1c95)) (q (w 0x1c6c36786d10082 0x2ab207dc6cb0602 0xc2c38c83a717ea 0xfc8d580fb20aa) (w 0x27847b086cb1bea 0x3c7455a813d1e3a 0x265eb80b30012 0x1802059cc6120cd))) (q (q (w 0x22f483840fb98ea 0x38848f54113a3da 0x4664238ca6822f 0x4a67718f4120e1) (w 0x95c8c39075115d 0x634719413d80fa 0xf3e21888768443 0x1a5c0c78c9f0d81)) (q (w 0xf5634b8f2487a3 0x2eda18dcb830635 0x49d40b191991cbe 0xb245c9440b80fe) (w 0x305220dc31b20e2 0x436a20ec689166e 0x190c3db443188f2 0x110e11e914c887f))))) (q (q (q (q (w 0x26c2223c68912b9 0x1b9a229ca971846 0x2d6a22ac74309e2 0x5141e5416182c2) (w 0x22446c43a5874a 0x2142594473812a 0x480a255c1ab0c06 0x358456044d18d22)) (q (w 0xdcc64144db801a 0x143e20f909689cf 0x18ec21783df1755 0x157e215915e87bf) (w 0x176e72581811371 0x176e2ed81771c95 0x3ec22eec17d1b39 0x98c92745ef8ba6))) (q (q (w 0x189e6848d2c8c03 0x2c0220ec2430839 0x439c720469f8cde 0x1d3c1ab80fc8dbb) (w 0x3490b47079f52 0x5542ff8fd88e17 0xc8406545ff9b02 0x3eba065c0ff01f2)) (q (w 0x19dc93c43218026 0x44dc32a83208e4f 0x5c19046558cca 0x127613b849c8643) (w 0x127467c86b90641 0x1cd459146b984ee 0x1c2e009870a8e87 0x419a3b2c7351de1)))) (q (q (q (w 0x381435847919132 0xcd419f8e908f8f 0x196c3378320866b 0x204639e8b228fcb) (w 0x109463648178b1e 0x195c334832090cf 0x21fe33b88348cd3 0x47622dbc5b70641)) (q (w 0x458a444c19f023a 0x2e8a454d18f15ba 0x4012465c1270872 0x2451148dd8012) (w 0x248e3c78a4a91c3 0x4562492c0092489 0x19847a0493b8012 0x17640c386089297))) (q (q (w 0x10e45d88a52929f 0x25860048c9c92bf 0x16e4261925f2281 0x37a434e8c5492cb) (w 0x243c78a0a92db 0x1276332849c92fb 0x266612e817b1d75 0x3bba224c4490055)) (q (w 0x25f450b49a78b6a 0x9d41cb8f6492fb 0x27363358b50938f 0x2f0a4f0c15119a5) (w 0x34f408949e98292 0x284a4fdc66b0176 0x17721a3c97d068e 0x13947b645dd89ca)))))) (q (q (q (q (q (w 0x27fe7a786dc92fb 0x334a501c4d72481 0x3ecc3dd4a059ac2 0x54e0a9802a8f77) (w 0x2ba24e4c5bd1391 0x10bc5bc4a07a3b2 0x282e2558b5e9413 0x287a508c59f199d)) (q (w 0x1f8c4564a158296 0x91c093830e915b 0x2ec7288bc8942f 0x44447c98a8f16ee) (w 0x9ac4ec85c90fc2 0x47f250fc1d923f2 0x5047ba4a3b8b7e 0x2a2c01f921c8283))) (q (q (w 0x1a5c54b8a870f1e 0x34c7b9822a807f 0x276401584570282 0x28ec0e287a5143e) (w 0x9ac0ec91f90d82 0x1e2c5454141807e 0x2a1c0a083ad243a 0x28ec3ee8c111526)) (q (w 0x47e401f86c10d86 0x143201fc1d904d6 0xbca0a0c9630b32 0xaa115c2ef0782) (w 0xf1c01543c98792 0xfb61f6802a878f 0xaa0a6c14d0055 0xeb40ab43cb8796)))) (q (q (q (w 0x5761d6815c82af 0xaa0afc3ad02bd 0x5540154145828a 0xf061e0802a82ab) (w 0x117a1d0c3a10055 0xeec015445f875a 0xef61de802a8777 0xaa154c2a90055)) (q (w 0xac401542ad855a 0x10261d684088563 0xaa159c3ad0565 0x342c015445788ae) (w 0x258e617802a8b33 0xaa4ecc3ad1a89 0x2c340154a1f9b1e 0x11761d6845c9477))) (q (q (w 0xaa520c3ad1f05 0x38dc0154a439c72 0x295670f802a949f 0x56a52ec3ad1c31) (w 0xeb481e415b875a 0x2a3e1d690f294eb 0x434a54cc3ad21e9 0x468c0154ab3875a)) (q (w 0x11c61d684709583 0x3bd21a2c3450055 0xeb45904ac9875a 0x2b761d6923095a7) (w 0xf0a56fc3ad1815 0xeb485343c3875a 0x2c361d6919a95d3 0x3e8a589cd990055))))) (q (q (q (q (w 0x1da40154b21875a 0x1ea61d687a88ed3 0x275259bc3ad1d05 0x2e7401549d5875a) (w 0x2b2e1d68aca9673 0xaa3f3c3ad0fcd 0xeb42ba4b519d7e 0x3d61d680f48aeb)) (q (w 0xaa489c9130055 0xfec0154b7397fa 0xe961d2802a87f7 0xaa10fc3ad043d) (w 0x8ac01543ad8bfe 0x8601085e88057 0x2a2a115c5c10201 0x128a2ffca930012))) (q (q (w 0x345c24f44a39a6a 0x2e16365921b089a 0x6d616e81b50a15 0xee25c4c14721d9) (w 0x1e3c54d4b9d8532 0x62c0c288ea9537 0x2e8e03d8c7e9743 0xc825d8c2332261)) (q (w 0x1b5a5dbc6590cd6 0x2eee38c87790a9e 0x2ef60448f5f14d1 0x16da5e0cbc51aad) (w 0x9e44ce45ab8b56 0x33e48a386c88b6f 0x2ce25fac1df2246 0x2c4c365851509de)))) (q (q (q (w 0x276e4ed923a97ef 0xac40aa80430bee 0x2a025fdcb1314d2 0x109c1e74bfd9b8a) (w 0x13ac7a88a32879f 0x3b4066848c884f 0x28ce2258a46819b 0x26325ffc69519c9)) (q (w 0x2ed2601c6190aa2 0x47ea578c64315e2 0x52c5ef4c0b9dc6 0x30567bb8a8497bf) (w 0x2b644de844312f5 0x33d47e48906985f 0xdc3a98320986b 0x5c8b68b08806f))) (q (q (w 0x30fe7bb865d0ca2 0x2f0c28b8b530875 0x291221dc5d1098e 0x1a5421d4a45822a) (w 0x18419085ab1bd2 0x30fc7bb865d0ca2 0x194432e80371ed2 0x98473a40379eee)) (q (w 0x194638b8ece8877 0x416c7808ddd2405 0x243e24c3f8ba2 0x310e3a58fe08f8b) (w 0x279a625cf090dd1 0x8e47e34c5583ba 0x16fc05e918a98b7 0x38c5ae898d014e)))))))) (q (q (q (q (q (q (q (w 0x9fc6ee81b11e02 0xc0417f85d913e6 0xfc453483a92182 0x3f4c4ce4b5d8306) (w 0x1a24863811b2002 0x2b641038b5d1562 0x2aea630c4fd0306 0x8444ce4c758f1e)) (q (w 0x1a24630823104e2 0x13f456c8b5d1562 0x1a243574211840e 0x8c456c863d0b42) (w 0x9c44ce827b12a6 0x3632357c27f1562 0x2d7618089531abe 0x84610886af15ed))) (q (q (w 0x8d2515ca2b15b1 0x1abc108818307e2 0x1b22108cd4b1546 0x6aa357ccf722fa) (w 0x14ba630c08d0302 0x31a63fc1470276 0x2454d40c78072 0x38844f74a9b954e)) (q (w 0x321e15486d69907 0x2a8a644d25d0a3d 0x95c7484c9b9536 0x8e45784c9d86e6) (w 0x329e3978f5c993f 0x244e64d87951225 0x3032654c1e913cd 0x30369288f871d3a)))) (q (q (q (w 0x2e02656c5510ce9 0x15dc3854cbd8872 0x131c367851b0aa6 0x494474e85d30f02) (w 0xc82606cc0d1f0e 0x13fc32e8fb91afa 0x26e40468bf3098e 0x330e6068f071f0e)) (q (w 0x32b2667c5af1af9 0x183428b86690c32 0x2340c084ed12fa 0x23479d81e912fb) (w 0x3c1c7c389b91986 0x131c60689e917e6 0x26f41178c9e99ab 0x1e64558899d15ae))) (q (q (w 0x8e43418b3c845f 0x267456b89bd197a 0x69411388051562 0x8ba0d2cc9b0236) (w 0x1e7c4f281790ff2 0xc8430c861d034a 0x18c02f86690b9e 0x18ac5e185990aee)) (q (w 0x3e1c4dc8cc312fa 0x335426389e91e0e 0x30345f985510b1a 0x3e1c4dc808d0a36) (w 0x147c2638c0d1e0e 0x131c7c389b9011a 0x12c20bccc0d1e0e 0x69628f8515011a))))) (q (q (q (q (w 0x12d428d80a31591 0x16647c392510962 0x8be6068f07098e 0x20142e7cdeb1935) (w 0x23479d851b09da 0x7a2117c4c7045e 0x23479d851b09da 0x2aca117c4c7045e)) (q (w 0x12d428d86750146 0x170c11784b10a6e 0x3c1c0bc81a50aa2 0x30342cc89e917e6) (w 0x5e626392511f0e 0x19d48ed871711bd 0x2a945d7896e834b 0x1a04587422f9326))) (q (q (w 0x2b6456b899d12a6 0x16662e3876b0f32 0x223417482e307c5 0x2f5c55845998b32) (w 0x7a42e18c9b0b32 0x43430687870d96 0xc40ab80a515ba 0x186432b861b1786)) (q (w 0x171c2d681a50ba6 0x146c28a85510b86 0x3b52086c179098e 0x174c30d8bc31aaa) (w 0x13ec8f98f810cea 0x1e2c4cb4551a1de 0x2ebc3c589728b33 0x487c0d2465782f2)))) (q (q (q (w 0x1a067b484c71e5a 0x13ac2cc86571116 0x3af40f445998d4a 0x1e342cc822f0e2e) (w 0x8be0868179098e 0x4322ccc65f1145 0x154611785990aa2 0x131c54f8c1d03d1)) (q (w 0x154432e878d09fe 0xc407a8bc283d3 0x2aa207ac4c70136 0x7a401b84eb0f16) (w 0x26720f4c10d045e 0x1e644bd8ad71196 0x147c36b870d0ed6 0x5e42638031007a))) (q (q (w 0x3f7c92891f71fbe 0x450414b8a30845f 0xdc34086190cea 0x149c4b282b28aa3) (w 0x2ac22ccd1410f3e 0x25ec56b899d0aa2 0x450428f80330b32 0x8bc30c8675195a)) (q (w 0x131c01b84eb0d02 0x8be0f4810d02f2 0x7a611781e916cd 0x43bc38b87db0edd) (w 0x13ec28985811e3a 0x8bc0f480092286 0x19d2086c4c7021a 0x1e040478d41130a)))))) (q (q (q (q (q (w 0x2b2c5e18f7f043e 0x131c08680070fce 0x35e40ab410d82f2 0x17cc2fd87810baa) (w 0x4360bc84c7021a 0x35040478f370025 0x1e042e98a410966 0x49442f990a91e82)) (q (w 0x491a0f4c10d098e 0x1c2c52084b30b5a 0x87e26392510baa 0x8be00985ad1615) (w 0x1e843738eff14d1 0x1dac05282e905c6 0x2fbc36785c70ece 0x12c425a851b0a2a))) (q (q (w 0x494410f8bc30286 0x19ac32c822f02f2 0x296263810d03d2 0x196405280f51911) (w 0x296263810d03d2 0x1c2c1178ac10a65 0x2efc5e185ef0f02 0x294589925102a6)) (q (w 0x170c0d240f5898e 0x14cc25985150be6 0x2c4c92884b10a5e 0x3d607a84c7014a) (w 0x43611785b924ad 0x69656087811475 0x694263810d01e9 0x1b2c65440f5814a)))) (q (q (q (w 0x49440d285371e22 0x2942f986191626 0x43607a85d3098e 0x1e7c3b583c10dad) (w 0x14dc92b810d0f32 0x2f0c5899251034a 0x131c05280f50ba6 0x13b45a9851a821b)) (q (w 0x2fbc1de8786834b 0x2f0c2f9861b021a 0x131c05280f50ba6 0x17542e9870a814b) (w 0x436031882881eb 0x46da0f4d1f31bd5 0x3ec47684d7108e 0x2a8a07dc16b0d62))) (q (q (w 0x233c3f8421f8f26 0x198463385230642 0x26744a989bd09fe 0x91c128823d1562) (w 0x25ec0528a4704aa 0x29a2117c23102f2 0x12044a582e3a4ae 0x2ac427f85ab098e)) (q (w 0x2fdc63a43bd814a 0x5e4263925102ae 0x29456c84ff0b56 0x17ec3c085d51af2) (w 0xef455884c70be6 0x2f0c59089da82af 0x2fec0fc80f90722 0x131c00380951cc6))))) (q (q (q (q (w 0x8bc24187a30462 0x36405284ff0b56 0x254c558815719ca 0x267411989bd048a) (w 0x12060bc897b077a 0x2244dc891f1e89 0x435c06c84810196 0x254c0ab865d19ca)) (q (w 0x26741198245137a 0x2ac427f85ab077a 0x8c40bc897b014a 0x55e0a18f448197) (w 0x28642bf8bbd0a2d 0xef62d780d91b3e 0x17cc09485bb01e9 0x49440ab83bd176e))) (q (q (w 0x8c40528ad1098e 0x26f41298953045e 0x32c124899d047e 0x3ea065c17912f6) (w 0x55c4dc40fb8d06 0x4a605280950112 0x50c7ef80fb1545 0x32c0bc897b098e)) (q (w 0x3ee3308ab10c56 0x2a8c0b58def1edd 0x32c0bc897b1fbe 0x8be3308ab10c56) (w 0x46c0a888a919dd 0x198455880fb045e 0x25ec0528ad10c56 0x3ee4a9806902f2)))) (q (q (q (w 0xb8a1dec5a51971 0x3ec93684c702a2 0x31c5f742e38252 0xb8c7e58b011946) (w 0x4a426380fb24da 0x31e4de85350a5a 0x3ee263822f0bf5 0x694117c3bd1545)) (q (w 0x3ec08d815114d2 0x16ac2bc8ab102ae 0x2b4426389bd018e 0x1a40bc897b014a) (w 0x31e29a812912a6 0x89c52081ef0be5 0x5440a984c70af2 0x29a42748f4a81f7))) (q (q (w 0x15407d814302a2 0x33bc53482cd01ba 0x31e063814302a2 0x2f0c07dc66d2291) (w 0x131c29680c70bf6 0x2c3422440c7814a 0x15845348205011e 0x3d45f786cf0066)) (q (w 0x49b42638fef1f96 0x4a605280c7176e 0x131c6248ae917dd 0x29a40478059014a) (w 0x31c5db926d02a2 0x6960948153014a 0x131c0d28ab31855 0x544534808f02a6))))))) (q (q (q (q (q (q (w 0x31c5db926d0252 0x1e045f9408f814a 0x2940638bb7011e 0x2b5c2178bc0811f) (w 0x17cc08d8cef0cda 0x1e040ab8bc3144e 0x32c0528ad1098e 0x19b461540c7948e)) (q (w 0xb34677926d0cd6 0x1b3c01983290566 0x29426380c717de 0x2f0c5df80fa818f) (w 0x131c06381530bf6 0x1a0c26040c7814a 0x25ec7ef8aa302d6 0x26f403480cb02f2))) (q (q (w 0x254c0528ad10b4a 0x97c13c8ab104ea 0x8ba07dc0c7011e 0x3ec08d81f51eee) (w 0x9d455889bd12a6 0x31c047827904be 0x5e44bd80a515a2 0x31e2388dea811f)) (q (w 0x68441f8cbd15ae 0x267409380690196 0x23e0bc897b011e 0x315207dc9f90ec5) (w 0x2d0c4f3408f811e 0x2a8c7ef85d10212 0x37fc4dc4109811e 0x3f7c2e880310212)))) (q (q (q (w 0x23e052808f1546 0x4263b48b3b07c9 0x2d442e78b83143d 0x2940ee83a10ed2) (w 0x5144dc4129a4a2 0x55e0528fdf1486 0x5ae55d86cb0841 0x197c67284e917f5)) (q (w 0x29427f85ab0a2e 0x453a0d2c08f098e 0x145c5f983ad0f0a 0x13fc2d581a51626) (w 0x23c05284c724a2 0x1c1d0914e834b 0x2ce2007d251001e 0x29545278fcb0baa))) (q (q (w 0x2942639251001e 0x3e04784c70a36 0x29a45518f3b1bd5 0x1e142ea85d116a2) (w 0x2cd20f7c08f098e 0xe841e3842322f6 0xdbc007862b0196 0x2945688129148e)) (q (w 0x3ca117c1a51562 0x224c387816718a2 0x2ea421f8b35174a 0x333c3348ad70866) (w 0x22a44ce8a6912a6 0x46c0a98155028a 0x2b1453384c7045e 0x694558808f0196))))) (q (q (q (q (w 0x5e44bd800f0c56 0x2b440948a4706de 0x37fc0ab40cb814a 0x32e0f780cb1546) (w 0x321c1a2855d1859 0x131c00780cb1426 0x29a2007c08f014a 0xe9401581551312)) (q (w 0x1cac7ad83230796 0x48dc534402b8aba 0xf2c1d281550197 0xac079c7cb0952) (w 0xaa46438bef0f06 0xae04780a5098e 0x18c0328109148d 0x29a44ce851b0f6e))) (q (q (w 0xf2c1d2815302aa 0x49440798ad71eb6 0x25ec0528ad1098e 0x284c315808f02f2) (w 0xae2ae870d0056 0x1cac2548b130195 0x131c01582b1055a 0xae2ae808f014a)) (q (w 0x1963c183bb17dd 0xf0455d8fdf043d 0xac36786d70d96 0xae00784c700ca) (w 0x2a8c00783c103d1 0x173a007c02b1eee 0x3d2032c02b1eee 0x411c28c86eb0af6)))) (q (q (q (w 0x131c9288b3909de 0x3f2c03285d5014a 0x23c263800f1fde 0x1e3c0b5400f8056) (w 0xae05284c715b2 0xae0158f7716cd 0x3ddc25484e50a35 0x196015808f098e)) (q (w 0xac03280c71545 0x3e0bc897b001e 0x2032032c5d113ad 0x168434c408f8092) (w 0x123c18a8e6a818f 0x19ac72640cb885e 0x3d60c68f2e81e7 0x19b4228827523d9))) (q (q (w 0x4a62cf8b228213 0x4bc839414584aa 0x246440c8f1882a7 0x55e2348db882ab) (w 0x40920b3c59f2109 0x2aac5e490170fee 0x4bc20b416b8012 0x2140c081a8834b)) (q (w 0x7be1a686e883d3 0x87e6228d7309f1 0x87a117cd5b1eb1 0x183a156c0090a6a) (w 0x31ba158c5d90312 0x35ec2f342e39652 0x15a421787ba862b 0x428c06380808647)))))) (q (q (q (q (q (w 0x35ec3ff8ccb103e 0x18e428280490246 0x1262cf8d6714c2 0xd1a040c5bf24a5) (w 0x2487143458802 0x1a444c643a1931a 0x1d44048494874b 0xeee0a88a04875b)) (q (w 0xb0e0c882c322d1 0xd1a1dec031174d 0x3aa493f43c7a02a 0x171c70043cb93de) (w 0xd1c03e86a28803 0x23a20bc2b5057e 0x7e2868505003e 0x23e2d389a9133d))) (q (q (w 0xb654b802d154d 0x24ac2f48e871cd5 0xecc4418819170e 0x1f3a210c42f025e) (w 0x13c41b44338ef6 0xaa61548346887f 0x19ca224cff9068d 0x210a238c52d0a6a)) (q (w 0x2f640d086db231a 0xdbc377807f15ca 0x98c8f7448184aa 0x246444c867084c7) (w 0x245c599890f15de 0x13a63428ec68983 0xd1a277d25d0a2d 0x60c0d442f585ea)))) (q (q (q (w 0x13fe3c78ab489f7 0x143627a91ab0c3d 0x3412289c55921d1 0x1da450f4517981e) (w 0x146e4898cf30306 0x182a291c9dd16d5 0x6044f98a8116c2 0x604534455194d2)) (q (w 0x9ec83f455982ee 0x18b431c909e84f7 0x15fe64e917722f2 0x45722ccc78f0bfd) (w 0x2b9c54945a78012 0x173e3c9851a8b5b 0x146a045c08b068d 0x493428d45d39a96))) (q (q (w 0x146e2e785d30012 0x173e00487932499 0x265c2e9c78f1341 0x1016202879e8bab) (w 0x40ba2f7c68915e1 0x27b230cc6650b7a 0xe820bbc00902ee 0x2bdc69343a19586)) (q (w 0x11dc7df8ad68c37 0x168424983e515e2 0x26742a889531562 0x1a848018621196a) (w 0x3c447918f010cee 0x41ec13d84050a36 0x6040d8823104fe 0x1c240c98cf51f92))))) (q (q (q (q (w 0xbc41a3427b8ab6 0x17f4146852285e3 0x146e1f8906a8927 0x148e34e869b1559) (w 0x123c232836510ed 0x15461ae905f0916 0x2b421c6c38d0661 0x2aea094cad90252)) (q (w 0x256a2adc6ed0dee 0x2562310c247046e 0xc82310c6210eda 0x8f44b8465789e2) (w 0x25ea338cc01136a 0x2702339c9bd047a 0x25fa33ac9b70f1e 0x91c4bd4681924a))) (q (q (w 0x49144bf4683933a 0x1a8e3c789968d33 0x293236dc1dd2051 0x33fc73346eb9de6) (w 0x90c215905f16b6 0x1c2e6a987d28e13 0x3fda298c5310d3d 0xf2234fc9b91e3a)) (q (w 0x323c08d812f07da 0x18ec257829319ea 0x234c34f890d1182 0x26e425a81391e3e) (w 0x174473d845a8527 0x44721e4c0090612 0x49441e488eb0012 0x12bc25a81391e3e)))) (q (q (q (w 0x12bc0ac82931372 0x5664698d1b0273 0x16aa149c5010d69 0x540ac43c98b86) (w 0xfb634e8f1482b3 0x300a22dc18f1741 0x1a5c29144af8af2 0x148e004904c8a03)) (q (w 0x38522d5c00915d9 0xc240e54295852a 0xc2613786028397 0x2312301c26f1d75) (w 0x9742dd469f84d2 0x6160c282d08b77 0x402a168c15109b5 0x17044e344db8a5a))) (q (q (w 0x1cae0488b888e1f 0x39ba10ec2750439 0x99460947678bb2 0x1db64d6889c8ed3) (w 0x1d02030c0610bb5 0x1c0408245db8e06 0x1c0e00491cc820b 0x32aa3a0d2512459)) (q (w 0x97408947018e02 0x1e0e4fe89ea8227 0x343a3b2c7370ec9 0x18ec2d4479384d2) (w 0x106e5c1841a8b53 0x139a255c26f0955 0xcf419a44e78b4a 0x1e8612e89fa866b))))))))) (q (q (q (q (q (q (q (q (w 0x2ca3a6c0dd0e99 0x1bec25c40b384aa 0x8609680208973 0x4f2096c4390bd5) (w 0x101c1a3413d86da 0xe161c28346880f 0xd1a1c3c387068d 0xa8c1a343898712)) (q (w 0xde61bc83468547 0xd1a1c8c391068d 0xfdc1a343938726 0x100e201834687ef) (w 0xd1a1f7c3ef068d 0xdf41a34395872a 0xdee1bd834686fb 0xd1a172c2e5068d))) (q (q (w 0x28c1a3409d813a 0x25e04b83468147 0xd1a049c093068d 0xfd41a34087810e) (w 0xae615c834687eb 0xd1a15dc2bb068d 0xafc1a342c18582 0xa961528346857f)) (q (w 0xd1a155c2ab068d 0xb9c1a3409b8136 0xba6174834685cf 0xd1a15ec2bd068d) (w 0xbac1a342ed85da 0xbce179834685d7 0xb2a177c2ef068d 0xb3415942cb859a)))) (q (q (q (w 0xd1e16683988567 0x29a1ccc2cd0735 0xb3405440a7859a 0xb3616684088153) (w 0x4e425a87170d9d 0x35321cdc8d31372 0xf2428a44098c5e 0xaa615486d28bd7)) (q (w 0x14563cc876b0a29 0x23442178be70f65 0x1e641cd89b90fd2 0xa5c367870d0552) (w 0x12d468c8a690da6 0x19dc8d3476b8272 0x95425984b1169e 0xf043cf47a38736))) (q (q (w 0x23443d188c1174e 0xacc1eb83fb120e 0x2ab438683290ed6 0x29a478e86cf0da6) (w 0x4e425a89a51a32 0x14cc29b852f1372 0x23640ee8d108783 0x1b4c19482b287f7)) (q (w 0x4e41fd83298d9e 0xe4c17943fb896a 0x1e8e0b291d88ed7 0x148c0b18a2d1181) (w 0x12cc258839b0c1e 0x346453486a10a66 0x14cc29b8907047e 0x1a9427e83c1040e))))) (q (q (q (q (w 0xaa625a81390552 0xaa21cdc4070f3d 0x14dc78e8aad07f6 0x145445d852f0a66) (w 0x12c453484b50d9e 0xe6a154c1391372 0x29a415483d70652 0x1b92154c139096a)) (q (w 0x346415443c1857e 0x30e461983b88553 0xf5c14b8c3687af 0x2447c43d795de) (w 0x101e68c83fb94d2 0x1b4a258c1390651 0x12d409c82a9051e 0x127c15c8c688273))) (q (q (w 0x63c23c89ad07ca 0x2064529428f87de 0x3ecc26042a99232 0x1adc2b4890f15de) (w 0x34da25ac9171666 0x498420344c184ee 0xba601982e90a2b 0x14561fa80970a29)) (q (w 0x3c6a291c3ef0ed5 0x24c080452f87ea 0x8aa299c0b7070e 0x2bac22b422b872a) (w 0x299222bc8190846 0x18e40f285430a92 0xc4c24745378846 0x112c1998a4710ea)))) (q (q (q (w 0x2b140dd8aeb12c6 0x202440c889913e6 0x78c08381e5003a 0x267431e842310a6) (w 0x445c0cd81a1008e 0x6ee423819308ae 0x1034225848b148d 0x206444c81bf15d6)) (q (w 0x79400e80051092 0x108c42981e3020e 0x684023899d0c7a 0x64c22b91170336) (w 0x291a002c1bb108e 0xccc0738d43090e 0x2b1421188750162 0x28ca073c01d13e6))) (q (q (w 0xc4c18c84870772 0x83c0db853701ce 0x29f44048825000a 0x7940f1801d020e) (w 0x6840cd80470c7a 0x214c22b899d222e 0x64c44c88471032 0x260c57540058846)) (q (w 0x318c7b08a48803b 0x11448d940e7948a 0x1a1468a41b78f4a 0x12c20ddc6b70d6a) (w 0x16149408d890562 0x1b2c7f0874b0af6 0x5f430641bf89d6 0x25cc2028a3e841f)))))) (q (q (q (q (q (w 0xdf418543138012 0xdbc25c43198712 0x428c0ab8ad886fb 0x2c1c60c8ccb10e2) (w 0x1c447f89031af6 0x2b442cf837d21aa 0xacc385870d0e2e 0xeac102803b0172)) (q (w 0x259c09e895304de 0x2ca46b38ac50326 0x18e43159171133a 0x34020abc11b1526) (w 0x2ac45688aab0b3e 0x49945ab437d8906 0x13b415e8e9a8757 0x28c0c181af2002))) (q (q (w 0x10bc617444b87ea 0x1a541d2445795ae 0x2db46ff8c0a874b 0x15b2258c5d10cda) (w 0x35bc66086b51b7a 0x164c88044b98436 0x20f442a86b50972 0x66c42388ed1ade)) (q (w 0x5442fc44b9847e 0x2a4c29bc5d1099e 0x1b5a2a1c52d1c0e 0x24722b6c719099a) (w 0xd4c1f784f700c6 0x1fb43bc40638782 0x17e62de87190726 0x393a3b5c5391621)))) (q (q (q (w 0x14c07e47b386f6 0x1dac20340538202 0xe436a47b78882 0xe415947bb8ac2) (w 0x1b542b183270073 0x2a2193c5bd0e32 0x5fc20347e98062 0x101a0d9c1b30362)) (q (w 0x332a3fcc1b31862 0x71c20347ff8b22 0x207e16282c90616 0x101a412c2ab05d9) (w 0x8d457b88298276 0x60c1f882710e0a 0x212615182ea8e0b 0x220e15e819107c9))) (q (q (w 0x4262445cbeb1fd5 0x2740d8488d8856 0x6b47cb8828913b 0x8d4414c1830362) (w 0x22ee3e28a3e9147 0x15ec3138e41080d 0x13ac7f086cb0e96 0xed2313c28d0af7)) (q (w 0x358477143b5823a 0x71e0e38ede9183 0x3b02462c39505e9 0xaac40a48cb9d46) (w 0x1f9c27c48158d96 0x2b72468c52d1e0a 0x135c39348d39dae 0x1c7cb827a8e4f))))) (q (q (q (q (w 0xaca13dc5d107e2 0xafc5c945278a4e 0x237e1fa818324d2 0x14bc17983a70631) (w 0x130c60248eb87ea 0x1404143923891f3 0x23fe26184cb1706 0xef2465c5d11195)) (q (w 0x15493743bd806a 0x240e15f851480ab 0x49841f0834d0595 0x53a1a6c3a90312) (w 0xbca111c47d0446 0x241e1f283e316aa 0xfea486c2b90615 0x8b40e081c3233a))) (q (q (w 0xafc17949138452 0x247e15f900c923b 0x39524a5c2bf181d 0x241c1784959810e) (w 0x231604988c4920f 0x183a1acc57706b1 0x15de1ac85b52452 0x566005801102b1)) (q (w 0x46c45ab82950ff9 0x5b468949638e2e 0x409c734896292cb 0x15e430749638bbe) (w 0x25f615d90fc92df 0x340098017080d 0x5e3318653001b 0x1b3c78f854d05b1)))) (q (q (q (w 0x2bf420a877b0632 0x1c5c3d6815916ae 0x105634a8a1c82b3 0x1de22a6c0410565) (w 0x314193871b0712 0x17cc2b1814d0f02 0x449c9018f0d0e32 0x361c13985bd142a)) (q (w 0x53613c8e74818b 0x32193c2791211 0x33dc00645639b0e 0x9b61368ce10c0e) (w 0x158e67b8f910ac5 0x33dc67c86190019 0x1c6c75c460784fe 0x15740064619854a))) (q (q (w 0x77e0ef86c70d92 0xa9405c83870661 0x194e15286d08abb 0x25c20346c78e4a) (w 0x1b461d480978116 0x2426595880909b9 0x14aa46bc8d714f5 0x17840244983a3a6)) (q (w 0x48c2f0801e8093 0x2d404980f8803f 0x18ec25a8c72930b 0x3ed225ac797085e) (w 0x26640d94989896e 0x39fa0d9c09d07ea 0x17640c249998b1e 0x26961fa8e80830b))))))) (q (q (q (q (q (q (w 0x2caa4d4c111132d 0x24f21b5c36b00ee 0x5624d6c27704c2 0x36400649c7802e) (w 0x246442385e293af 0x178a4edc9171666 0x164c73349dd91ae 0x1c244c1848e93d3)) (q (w 0x22c426e846708c6 0x246444c8ff513d2 0x35bc4878b2913be 0x45d2384c9171666) (w 0x27c443849eb86e6 0x35c40b490bb103a 0xc3c23789df0042 0xf24581481d825e))) (q (q (w 0x1c26121870893db 0x1d8a2aec7250ab9 0x586834913b02c2 0x540058011080d) (w 0x27a46b781e68017 0x2464423823f0a52 0xe8a008c9171666 0xebc2f340158722)) (q (w 0xcc42a985ca8747 0x27be05c810103ae 0x60c1fa8903120d 0x27c636583eb057e) (w 0x324f9c2130641 0xe1c08049fb8b7a 0x4312502c25d0172 0x13d41608087031a)))) (q (q (q (w 0x433442d8028831b 0x10bc11e80cb13a2 0x246440c88990dee 0xa67db890f15de) (w 0xb066a7918513a1 0x118c2338df32491 0x3f5c75488b10582 0x1c241218a7f1ade)) (q (w 0x1e5c48b8b330dd6 0x81c33889f68e13 0x22480f813893ef 0xd3c1654089812a) (w 0x284e21787b4812b 0x2d6c038835f05bd 0x266433e8ccb062a 0x46c29842df93be))) (q (q (w 0x393218ac3a90766 0xebc16f467d84de 0x1c443da8fdb0852 0x21ac75081670b3e) (w 0x243c5778b291232 0x245448289171666 0xb7e31d86f90f2e 0x27da4ccd2150fa5)) (q (w 0x1c2250ac36f2186 0x2cac24647099aa2 0x8f41878fd11066 0x2064423889906de) (w 0x286637c87971232 0x3fd44f48d6f19b9 0x30a40064a1d847e 0x289e7078cb6943f))))) (q (q (q (q (w 0x325440689691995 0x67c7e8806d023a 0x27a448c884700ea 0x1e5c48b8b330812) (w 0x18fc2cd480d8df2 0x10240f3880c8b37 0x2464423807513d2 0x1e5c48b8b330b36)) (q (w 0x1c522cdc23f0df2 0x8d43fc47158a42 0x17602e80948ff3 0x35bc7eb8ea91161) (w 0x20368a0800c812b 0x24424b4cb2913bd 0xf0a488c42f0c76 0x1c48cb49e98236))) (q (q (w 0x28c62178b8c945b 0x28ce1ef842f239d 0x28ee231809510e9 0x2ccc12180950581) (w 0x243c59489df122e 0x10a43da42c18f2e 0xf2e23183ca9483 0x364c754914503cd)) (q (w 0x8fc2048919108e 0xaca0f3c9171666 0x200c0f34a438182 0x79e11f891900fe) (w 0x26e2401c07b158d 0x2422522c0870126 0x22641878fd102ca 0x1dc3cb89191032)))) (q (q (q (w 0x211c7e881a102d2 0x2562484c7971232 0xeec00684070176 0x26e2527c25d1493) (w 0xe0427c49b993c2 0x50c6e04381918e 0x13d46648407096e 0x17445c1860f09ae)) (q (w 0x8ae05d822a89f3 0x18252ac5650019 0x227c4dc4a6594b2 0x1fc83a913094f7) (w 0xda603a836894fb 0x375c2468467079d 0x3aa429588b11be6 0x226437e84091b8e))) (q (q (w 0x245c59991451232 0x52c20343cf9632 0x2a7e9018dc08813 0x2a8e5c18b65080d) (w 0x41cc907812b2175 0x4334886887906ea 0x211c577848f0196 0x246448784671132)) (q (w 0x8f4217879713a2 0x21e62178b7e8197 0x86c10c81070379 0x86e4f89028837b) (w 0x292c54b832f1341 0x2a5a4e8c9191032 0x86c0e84aa5a20e 0x4ec0a388d88437)))))) (q (q (q (q (q (w 0x159460883209557 0x18b44e0868f15b6 0x3a3c4ee8ff51b36 0x29bc54b859f18e2) (w 0x246442385fd15aa 0x241446b89171666 0xed2556c797122a 0x388c42d91d9062e)) (q (w 0x1e2455643178042 0xfbc5cc4aad8436 0x293433b8117146e 0x28de0b18a7f150a) (w 0x28dc64588230d69 0x840238011135e 0x14a47fa8d6b1b66 0x29345428a7f025e))) (q (q (w 0x2464423889914e6 0x245c599890f1652 0x1e5c48a890511ae 0x2b545528c708023) (w 0x4455688238f12 0x86c3cb89171666 0x28de23c88828023 0x231c70486cb0d8d)) (q (w 0x97440d872301ae 0x18342b8895706b6 0x1a3c56d806900f6 0x366c6d981631382) (w 0x2a5c097852913b6 0x4429d852d0bfa 0x235c48c88470d4a 0x374c2cf8915120a)))) (q (q (q (w 0x31c4309862b0cee 0x3a3c3cb89171666 0x43c3c4800b0436 0x2ccc4114011a47a) (w 0x48f40088797122e 0x23ac93080968023 0x40a41fa852d857e 0x208e008897f0016)) (q (w 0x3fa27dc3f509f5 0x1e2441148eb93ae 0x366c6088ada9047 0x275e2b2858f001a) (w 0x18b42f4868f0525 0x9747b389d70bce 0x255c4ed83951382 0x2ca44ef85fd159a))) (q (q (w 0x2ccc7eb812f121e 0x1e2403d8069122e 0xa4e3cb812f1b66 0x23ae12e8f6711d5) (w 0x1f8e3f184512039 0x44411829314bd 0xa4e1ca88ea8023 0x179a008c0112479)) (q (w 0x243c5948789154a 0x44411902d0f2e 0x16d4006401194be 0x208e1ca8f6711d6) (w 0x25c203814709f5 0xfd444183e10752 0x7fc0e0809693af 0x277e450925483ff))))) (q (q (q (q (w 0xa3a556c18f12b5 0x270452589570722 0x8fc12a82530f12 0x86e00882310436) (w 0x127c559c2b91a85 0x35b41c88ac18a36 0x25fc5968a4b12ae 0x8e4127824d15b6)) (q (w 0x8c44d088e90492 0x10ac1d943918016 0x86c3c483909587 0x11e456040118022) (w 0x297a10dc00b068a 0x27c44bf40118022 0xec36b43458de2 0xe4638d82a5071a))) (q (q (w 0xd12560c2e905d9 0x38221a2c0110f12 0x37d43fe87170d8e 0x1bc49258adb0d96) (w 0x4483187890016 0xfac5604345868a 0x1b2c1f783930a46 0x292c9258ac1857e)) (q (w 0xd14378c7890de2 0x45444d043458022 0x441a286f10f12 0x1a747ea401194be) (w 0x1bc669e82ca868b 0xc82563c59f194d 0x1c8c3928c11068a 0x1f7e79187de868b)))) (q (q (q (w 0x5aa1a2c00b0689 0x43544e0870d1b16 0x2ca43528a4b0e12 0x1e5c48a8905121e) (w 0x2c5428ad50b3e 0xcc414b8f0e9593 0x486c1c587250172 0x60c564845107e2)) (q (w 0x24544828be112ae 0x2a1448b8c8115aa 0x2c3cb891910d6 0x98c1e986e89593) (w 0x1a434e84f10352 0x1cb40b581b50fca 0x43547ae89c10e1a 0x1a94525870906de))) (q (q (w 0x245c640891910d6 0x167c3cb8915120a 0x9bc0c18a8515aa 0xea45ed42638016) (w 0x2e446c82050bb2 0x486c10e860303d2 0x46c131845107e2 0x1b2c0c1826f1592)) (q (w 0x24544828be112ae 0x2a1448b8c8115aa 0x2c3cb891910d6 0x20dc14b83b483d3) (w 0x12dc25d83450daa 0x32dc90889c1009e 0x7a44bf89dd20fa 0x211c3758be112ae)))))))) (q (q (q (q (q (q (q (w 0x320448c881910d6 0x245448289171666 0x167c2fe843d0f2e 0x7a63658a8515aa) (w 0x8767ae83430af9 0x128c1f88a2712fd 0x63c10e8a4b1ada 0x1adc33b89c10462)) (q (w 0x59c3888a4105be 0x1e5456d87ef0c76 0x2bbc48c88990d4a 0x245c5998c81121e) (w 0x443cb8915120a 0x2b542cf85fd087a 0x440f4800b150a 0x1fa40804167a052))) (q (q (w 0x345e988310176 0x1dfc7198f01202e 0x3bdc3e9849b0efa 0x114436583451d5e) (w 0x7a600584791822 0x8763be84590f9d 0x404a0b3c78902cd 0x460c66242638016)) (q (w 0x59c3c4890f154a 0xd045ad41678f2e 0x10ac2858ed30ade 0x3f5c07683af084a) (w 0x480403e85a1018e 0x95c1b68b1f216a 0x37cc878848e81db 0x90c04a846708c6)))) (q (q (q (w 0x2ccc48c88990582 0x3204ac797122e 0x89434e81f1241a 0x116423f80d71faa) (w 0x304412e818f1792 0x1a748e141f18016 0x63c2da80d9029e 0x49ca160c00b04ba)) (q (w 0x180455542df825e 0x19bc05d85c10cfa 0xb0460881f1001a 0xd044888ada8683) (w 0x2544e082df12fe 0x21ac44c80ed12ae 0x243c5948919105e 0x1e5c48b8b331902))) (q (q (w 0x380a04ac5fd087a 0x23640d4926100d2 0x1b5c1f582971556 0x486c365871b2076) (w 0x274c6dd89892052 0x64c0c1827107e2 0x1e5c487891910d6 0x25452581d90ea6)) (q (w 0x2c00886eb02ce 0x1f8c7ed8ada81db 0x276c8c78d6d12ae 0x292c076897f025e) (w 0x246442386eb012a 0x443cb890f1652 0x2560b385fd087a 0x1a1435485511a29))))) (q (q (q (q (w 0x1aac2a8852a81db 0x1c2a0d4c67b0b2e 0x1dec01d8ca30072 0xf9a01cc7d3040a) (w 0x8b41a788c7173e 0x142a138c18308fe 0x81216fc505145a 0xfac01d8bc918fe)) (q (w 0x1c743658ebd1bea 0xb6475e43418016 0x1ff468987170682 0x321491f8b5a85b3) (w 0x48f43c480948683 0x2b6c6dd8962812b 0x26844e888e9065e 0x1d4c3cb89191032))) (q (q (w 0x59c04a87890016 0x340e18b2e812b 0x114460889cb1002 0x297a0b3c00b04be) (w 0xe6c4bf4343812a 0xfd44bd434f95b2 0x1e8c25c43b587ee 0x260c43886871c5e)) (q (w 0x167c31c862d06c6 0x2ccc2f143d384aa 0x224c44b8c510937 0x123444683d28947) (w 0xc3c51d43d38946 0x119c12a812f0946 0x211c476883f16ea 0x954097852905c2)))) (q (q (q (w 0x95443383d285c3 0x305c0ae43d3825e 0x20c439482010216 0x97423f847d1792) (w 0x266225cc00b0176 0x1dfc1d382b91792 0xc8425c83e107ca 0x2c1ad89830aca)) (q (w 0x22445ba8ac28643 0xc8474890670cfe 0x15fc0c78c1112ae 0x17f443383d31382) (w 0x18e4316862b0bbe 0x4bc0c98ad514de 0xae4153432184aa 0x63c1f083e50efe))) (q (q (w 0xa9e005862b1382 0xf9418683a71219 0xb840b18b2b07c2 0x220c551801b054e) (w 0x2afc1a7832108c2 0x2b64537800907ee 0x2b6c2fe843d0016 0x1cd40a242a78c76)) (q (w 0x2b0c5ad41458d0a 0x3a44448873716ea 0xb86458898323d6 0x452c12a8867028a) (w 0xd3e39a8cb08643 0x1c348528b5b1c42 0x2f2418587d3061a 0xf943bf83a70572)))))) (q (q (q (q (q (w 0x11a4232846107c2 0x45c35a43d38016 0x2114423889711da 0xc841e981630a52) (w 0x4bc2cf80092296 0xc348cf44b984aa 0xc844c191cb1d22 0xf4c12a8867028a)) (q (w 0x12e453389bd031e 0x17f421e812f04aa 0x1a143a143218b3e 0x7c43382e08973) (w 0x22c48f588931832 0x18e431684b91a2a 0x6cc4a642e18b3e 0x6ce0048973136e))) (q (q (w 0x2ccc1d981350091 0x121440c8b291832 0x24e44988933126e 0x6cc3978ea72022) (w 0x10f411882570d52 0x2ab2024c9670bfa 0x12417041358306 0x1264b385fd087a)) (q (w 0x8c412b878f0365 0x18b4315804907a6 0x167c2fe843d0c72 0x3192024c13512ce) (w 0x1fdc12d89d708fe 0x4d4024897b137a 0x1a94241862b0642 0x2c15386390c5a)))) (q (q (q (w 0x98c1a289528093 0x1cbc6288abb20e6 0x260c8f58e911126 0x10f40a288671162) (w 0x120c3fb8a670bfa 0x63c12a812f0d4a 0x1433b8510826b 0x426c3c287d10c12)) (q (w 0x1e3c55d82bf1bb2 0x9540c7813508c2 0xed453389bd0fee 0x120c315804907ee) (w 0xa9c31c862d0d4a 0x306425640498b3e 0x12e421288e51306 0xbe420e82430d6a))) (q (q (w 0x167c024868908d6 0x17f421e86390c5a 0x1ca452a4049854e 0x2f2418687d316b6) (w 0x1dfc1d382b90616 0x119423483e107ca 0x2b4209ac00b08c2 0x126153804911c2)) (q (w 0x2b640d9c3f70f3d 0x2ca440e8528854f 0x238c44c88471032 0x4bc35a8e2f11da) (w 0x840d042e184aa 0x224c85d8b2918a2 0x260c26e80b31122 0x95443388b11996))))) (q (q (q (q (w 0xa741db4321825e 0x2e9444890bb16ea 0x260c5ad905f091e 0x4bc2c98cff1996) (w 0x164c4c1429d84aa 0x31b42af8b23169a 0x98c55d43b790ce 0x1d8c3b0870d0e5e)) (q (w 0x45c4c18895120a 0x63c1db86850d4e 0x6cc53387f7137a 0x1a94241862b10ce) (w 0x17f421e86390c5a 0xf4e12a812f054e 0xfdc0c78c110269 0x10f45408a4d135e))) (q (q (w 0x1c341a741358bfa 0x148f587d51162 0x95435a88ed1132 0x233c6c1434f94ce) (w 0x2d6c4a9830d1faa 0x17f421e85930b4a 0x1f5a1fbc00b14ce 0xd3c34281171306)) (q (w 0x299c3fb89bd07ee 0x119423481350366 0x1a94241862b07a6 0x17f421e86390c5a) (w 0x4d612a82a70092 0x11ac1db81b314cd 0x4bc12a81350d12 0x17f421e86390c5a)))) (q (q (q (w 0x112c4bd4135854e 0xe6c4b542a78366 0x12409a82a71502 0x1240d98ad08093) (w 0x417c5e291ea8093 0xc3a09acd151162 0x208a1a7c8991032 0x205a1e9c06904ba)) (q (w 0x304441143f78d0a 0x90c4a989bd013a 0x254a225c23104ae 0xf4e83981a107a6) (w 0x2d6c43b858f0375 0x2dd444b88ed061e 0xf4c41f8845108e 0x119423589bd1822))) (q (q (w 0x6ee0978a67158a 0x1e42242d0791121 0x1ad403d88ed06ea 0x38842c7887b1c5e) (w 0x10ac8788b5b10da 0x1d4c0dd8867201e 0x1ee0978a67158a 0x2ca445583170a15)) (q (w 0x20fc42184d716ea 0x26f40c783d30c1a 0x18e433b86890d4e 0x6ee0978a67158a) (w 0x30c5ba91570661 0xf4c8c0883f0712 0x11544c6812f031e 0x126a18bc00b057e))))))) (q (q (w 0x1f6449c8937108e 0x128c1c4c48d0e7e 0x263438e8317137a 0x1e3c55d82bf08aa) (w 0xccc5e487530376 0x2b6403d8469201e 0x2b1453388b111f6 0x18b431c80490892)) (w 0x1bb8016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,71949597335563681151716696958540447769),(4,2040039),(5,163),(6,14631420108),(7,136353737678968),(8,64987585124560023427915816),(9,119860593524871),(10,58337681405931762861875240),(11,139103322218702),(12,1139532216055480348),(14,3579051189256885346329),(15,67963434172373460583078148600001634325),(16,1531270604227944453),(17,1207024627612819469),(18,1315075283132653581),(20,20771641885507840472476410611734143001),(21,1135043459835043960),(22,139102583947390),(23,16980385985),(27,123709488275657),(28,344404972012520439876437936699615713075241),(29,116561655931021),(31,76472860080309007312625748),(36,2821370974412554950493625676548004824413020200),(37,86441664369572614550798343),(41,7674638256168252833927),(42,118211795296391),(45,7600927857560291246223),(46,126455045546025),(48,8855477608954727702660),(49,4685796232026425168583138523496488),(50,1013428127953821849),(58,10330415394599735599109),(61,852710346734763107764572759940275206712915281087261809393748213497881),(64,8302034753246612103313),(67,79723788034088),(68,999917328266305673),(69,84121834545192),(71,1135023664799686749),(73,79723788017704),(74,532378297340395715772730220597),(75,84122438541352),(77,110510113595432),(78,84122371432488),(79,532374972757682964120619630737),(80,1139516816717905992),(81,110511187370024),(82,16174981321),(83,7379346223155702169641),(84,7379382251952721133609),(89,29318849481633906582274068),(96,71334740861516989435453573),(98,5192893613643958084440151568261273),(99,12986944728737325260817),(100,130302598054029),(101,1393961290185095814482701465898801829138128921),(102,3568489495869432145972232978303389259463270408),(103,389300641935207681905832873525591345864708),(111,4503234731599910820776388678795406),(112,571993285661066193087746924678),(115,136897520074816),(118,435582533303409925842719967248893776142377),(121,64382863906313925882445969),(122,8191322758109539328135),(123,138555176222816),(125,500916249433725888358710319855722331242540),(130,4132561606655657492524),(132,9335011874131072393349),(134,109414159106183),(135,16107118704),(136,1139537164662710374),(137,544757999522153730336105742449),(138,16107708528),(139,435582533445409076593525453312685498605600),(140,1950141653927010324),(143,122416283436329225825755142),(146,119860593467525),(148,5030631829196304556706807041998880),(150,4612100396326914007069),(154,778592301082131016824632484243461838122165949702525419540),(155,20771337599837721755763337266649415684),(156,118207298977924),(158,2109610781212800345787967090106385),(160,940933566386292390880713711624),(162,314470925711914877905315282969),(166,77380144799411770893017245),(167,72845455256526777952116878),(169,84627943648315083336130577),(170,13909408028264029921305),(171,94314214332759562494114156692073378677986413562457190104759171684749638139925),(172,633901773564549400448321781800),(173,954848893111279669),(174,7822104116319625445429),(175,7822122130718134927413),(176,34714767393885434938667962935482419152891448508460),(179,626470505592003451394198839446),(181,344405636951083934969029613263178094059670),(182,11073994836),(185,8191345248066774179987),(187,1121514518138265747),(188,14295834777),(194,968361341596369043),(198,8523364123394603802664),(202,54502810489672950186440450513119158293),(209,32038895686787773401235486),(210,12544848943885073162265),(212,3568292112821534112499934936021202642653323305),(217,2039848),(218,446499651663900788226638423720145010892808),(219,1153060607526183069),(221,12706190409430719481476514487178914290200596309176063201902617),(222,47525620721578902731620967879989755918),(223,39881525642540891632105873153645256745),(227,7748474770410060284051),(228,986374640124461203),(229,986394433817002141),(230,968376734893375635),(231,1153060607929049303),(232,10201538584),(234,4503234731298638596562915014361230),(235,7637744768020833730696),(238,1892404),(239,77379997225455333127299232),(243,62642404865037224442543075635033792537),(244,1551065097780402617920592321398290253719234304995335741481),(247,8781690634857772212399),(248,76473450389646657709121681),(252,66800826099900788803485832),(255,4462595626621038352601628049219624),(257,309514328670786163637647212552),(263,999917328065093785),(264,614076595801589187452196003871),(265,112713432350856),(269,626462646762442639375003230248),(270,9445872506201548628125),(271,8486515704233505439944),(272,1040449725516734599),(273,4888612898608763857641877938610321),(277,72845344517513890466168872),(279,84931208287541496396652561),(282,828750302635278469),(305,633901773380108981305433366678),(310,77380144799407923139190943),(312,569519521387264306211380781209),(317,968391030826279047),(321,1753209),(323,120410952949910),(324,15089819494550180372486),(325,4612122914324513988633),(326,1040449724912705683),(327,64986884040220276046405672),(328,2292140091871939281655592816713753),(329,596752993067283983116719423528),(330,1139543210366345404),(334,84566322259472694372942767884441747489040233012650009),(335,1315075283132653572),(336,1071983719807115465),(337,95118829854760),(338,11611185192),(339,7933005261539924836376),(340,1697925782552420377),(341,11074052136),(342,1121520016971981000),(344,122060220711059),(345,774709854475821097),(347,1842028325774876678),(348,11745419304),(349,127005338427432),(350,11208286248),(351,15503515688),(352,8892299031258013606033),(353,968371788164882567),(357,1035923583015108649),(358,9150449853403419287593),(360,981901830580838533),(364,5132046386646207308120768803741849),(367,446468079780808867878734050117595882135570),(368,144295842370683777344538342911763284221977),(369,1878051627853062169),(370,101716705206312),(371,101716033871912),(372,7932847639952155000872),(373,6789194543930004275240),(374,828759099600830504),(375,792724804889280552),(376,828753601908244520),(377,828759099600601128),(378,828759099466383400),(380,4685909879624235917343),(381,152464114477142015958780081212701322723377),(382,38085074311363110877102110),(385,13577871053491706396720),(386,77380144799411771899355281),(388,707149264204210309),(389,102266259734690),(391,96725429056282854917668884),(392,1040455223410811033),(393,136896043286552),(394,51180409794958506420517256488817229877),(396,1085469776657268776),(397,8855477605106101403780),(400,10323037385189537887314687580033055724582859956249),(401,63144820480370397701593152072028954656),(403,633893309312767016789217656989),(404,1017921276784058409),(407,1387155418836803613),(410,279805884528803071295477833760),(416,4259615213976105121872004117032728697103548447),(417,64987585124560023898038325),(418,76473413595251995743330449),(419,7084346957107567919145),(422,8486470648991214256169),(423,15975173130948329078804),(425,106115691282594),(428,9445818463005751959728),(430,11806488200064071442464),(436,3122269042073628697510251163484095463016357913),(437,153825243599987664419887988331581316194313),(443,277330607695589446404865884176),(444,106114751782952),(445,97318524297256),(446,4103681523495894850068501014635214284526198825),(448,569519521055222926080761659551),(449,1085469776657268881),(450,106114751766568),(451,97318390079528),(452,150579737153924495553283560535438158079533847072432808606992424985),(454,72846488364282292471103628),(456,72845602952094701589995560),(457,132504104607784),(458,132503030603816),(460,8855301943827497320489),(461,16711360552),(462,8486484173537817460935),(463,8855301951524279926928),(464,68010121093121211617968230),(465,12544200348021551439909),(466,9150598493086072537208),(469,9335137989766125912128),(470,3568500369119495685656052648375407914512433158),(474,101712878960664),(475,11601929382713601264145400663551917276891313340436),(477,968391031698727045),(478,118211795296389),(479,15034138720),(480,127008761233448),(481,5111711971772292256281481385705525),(482,129753983033477),(483,15973802024),(484,123709689569481),(485,32154429962150614369998101988517061029858499624991),(486,4612194975767178092576),(487,20771641868173959839391464044267569183),(488,68010194889077214766309509),(490,9445872500154502996125),(491,8458527444099114428100972563103797),(492,968378385436033159),(493,29319845655362830996938769),(495,15385147560759206092853),(500,549711271832923659125763883158),(501,127008761372807),(502,118211392823431),(503,12953526312),(506,12416393256),(507,38386973796939282847752224),(509,80273342496888),(510,16711139392),(511,262466260059102798556430442500),(512,8892402610751847833745),(513,136902151184424),(514,16711688345),(515,9798992004),(516,959350843269857414),(517,4361238031037259339522879969820697),(519,1878035133500973082),(520,12885893184),(522,9445818456959310553295),(523,571978774640066163614113071121),(524,981889732597473426),(525,72544072541014889048604785),(526,4685909887870908629023),(527,1711436585461260333),(528,6051095052863760932889),(531,72544072541028086879649945),(536,869295894293635207),(537,1153060608667312316),(541,77380144799411770892738717),(542,876630),(543,25994524856627063637032964),(544,117108659953811),(545,38385793119739175319576596),(547,2576106207839370768051042945015828),(548,139104932995112),(549,344406966280452133569924070475348494843937),(553,64078898173705923850674229),(554,1085494518219399334),(555,623996739030503505968629194772),(557,87421308928086),(558,1135012671898640437),(559,9298010295745312423989),(567,11363577191111498047513),(568,1008927826794635420),(569,905303799182205054),(570,477898356109135971996419629198),(574,105014904504479),(576,279805582297348167637781389332),(578,1445702213657075737),(585,69823399088004176815374468),(586,1000352270494106844472881258528),(588,8523395679379462021252),(590,1153045213423575185),(593,794789545334485120562950823961),(596,9335169515514951745656),(597,522459663867091640850098307217),(599,1117015317967151224),(600,76473708644076886600949880),(601,950348591616016516),(602,2535600813381616226192846766907424),(606,1126006022332702874),(607,1787975236655292420),(608,72846082459334432886194312),(616,8302039254097997709509),(618,954875284611965060),(620,61147003104702867452716371966354128924),(621,1085494518420775117),(623,1153060609606656157),(624,1121465582152491029),(625,12027736550504854511622),(627,4169401061503622676497),(628,12987079838376689000465),(631,72845824317529935047622789),(633,9224385467181551575197),(635,963883583378350214),(636,29963459969165131072445186413860711061234400370761),(637,7932820611758059225128),(639,15033229408),(640,1004420928095117408),(646,72846304036467986224300167),(647,517249969199440316075822910370519823327278),(649,1067465825119158408),(650,7932847633355085234216),(651,7379589433477626142761),(653,968380035508781209),(657,1085473624209555496),(659,596756619734251518143509209129),(660,10330559516384881221654),(662,72846303995918547416195112),(663,968371787560853544),(664,626459623230327427493937692812),(665,7674624745369370665000),(667,8117535783463834329221),(668,544751954487240799467821211788),(672,33853944704252141176717328),(673,626472621212241802047096029268),(675,1639371844329447468),(678,887303695665373225),(682,67103463518287554891948182),(684,9150553418602596302968),(685,1117019159009239113),(686,9334899273145271853096),(689,9445818456958974992544),(691,3394583744670089814024),(694,132505447014564),(696,13577312602189103489072),(698,72846267147477943760134197),(699,5192893616968319584907547135623313),(701,1080990918591979666),(702,96718677764131257546350633),(716,116556756353108),(717,20771641885507841357924629749487099929),(723,136904231084128),(724,2535578531065224425210870703341584),(725,1139547605190885472),(726,116556286296088),(731,9150598476589773553692),(733,7564070381167729320071),(743,2039895),(745,10469826588),(746,15436316700),(749,38085258954455229361668140),(750,968387732828315801),(757,1013429776416293060),(758,968378385436033177),(759,314474552489378214395135647773),(760,12987079838376688607257),(764,1085491219013312552),(767,116556286443604),(770,122608969900183),(771,77380144799407921796718745),(779,15385147559110341468186),(780,132506654711848),(781,69521167687169557398814873),(783,8265109732204750291094),(784,711654513232584737),(786,2398355985748044677140),(787,1080990918591979673),(788,633901469562022391738554089622),(806,2515281263158786803703400460992540),(808,1139543211977121980),(809,129757540098088),(810,1080987620459790493),(811,8855477606755704864967),(820,1139542661952872654),(824,1008893188150665249),(825,9150296712871999447073),(826,15436333086),(828,3394583733124747919368),(830,66498484090637877402304657),(831,279808000370424893023302664236),(832,16711352344),(833,9150287705672744706081),(838,2150173131189928875084353894891550),(839,2555846082063747991168796903096350),(841,1387177408666705940),(844,15436283928),(847,8892235973166648926343),(849,126454307217436),(855,5192923331156999191128259740041336),(860,77380107905922524633079953),(862,13023815693936053395461),(867,139103388934184),(872,98416559464488),(877,991284),(878,1013429776416292997),(879,4464440867097980248089),(885,109959283499049),(888,569505617227557096896641204265),(896,33853944744784538091667500),(897,75263048582790559676153958),(898,118210453282969),(899,72544367657406966577373324),(901,9335115471768526487716),(903,8892253987565024190600),(905,1639371844329504812),(906,1639378441399296044),(915,118211794952263),(917,7231862353554964619397),(928,9335034404227595763913),(930,11806488200064138469401),(933,1080995316638531785),(934,4868347824397788202099940894433415),(935,131957436039342),(936,131407076245678),(946,314474553079813667132507963450),(947,8486502191234996043923),(948,8892371081157416312985),(949,36557989103176568615828316027817656455),(950,869295894830612630),(955,9445818460257039810735),(961,477901982886594815883943747725),(969,4462645154196358469107155039518856),(973,36574175444402937182822425),(974,123709488275615),(976,4320660857819920334203549620772977),(980,1711473419906539573),(981,131407076188334),(985,62870599701049876713406504),(987,299483877805032712614996692024806098436228),(989,1017926228882071685),(991,279803768797938268057018507284),(992,9482765988851342614706),(993,9224371956382870790301),(994,15503720512),(995,38387453493361539474243616),(1007,69521167673658756771864726),(1010,1139542661952815261),(1011,702645114753835061),(1012,7379382258549992243241),(1013,1135044011402985664),(1020,7010591498312264892562),(1021,127008023158919),(1022,9335137995815655211208),(1023,980482667179540403122501918786),(1025,18610672720312785016853357644136726537),(1026,2039961),(1027,1751958533056086060),(1028,1823994134176776196),(1029,3318039),(1030,1085487370789789860),(1031,16912449657),(1032,314466089897960461844319952928),(1033,279803768724151291762180300820),(1034,127007888285736),(1036,3547445),(1037,4868332964281059952614886513688712),(1039,69821812514896399675121796),(1040,3318025),(1041,596752991296396552040602468392),(1042,828759099600576552),(1044,7932928701998010933380),(1045,3350797),(1046,3481873),(1047,3547409),(1048,626464157218677831915835392145),(1049,10330559509787811454981),(1050,122060220833942),(1051,25994340227052891329839108),(1052,1153060608666992819),(1053,3350807),(1056,235299515310100),(1058,3514649),(1059,3547417),(1060,55617081735400891926749224),(1061,3350811),(1062,3416349),(1063,27807507699133690547486740),(1064,3514653),(1065,3547421),(1066,3383583),(1067,3547423),(1068,3318049),(1069,3252517),(1071,3252519),(1072,1153060607996166317),(1074,8302025743298712887456),(1075,2398355985198288732180),(1076,9445872506201683009693),(1077,3547433),(1078,1769972931565568044),(1079,14352044320389790793794),(1080,1783483730447679532),(1081,15436030054),(1082,1819512527466643500),(1084,864776898751209525),(1086,4612122919273994256444),(1087,118211795402847),(1089,968378385838432296),(1090,66196547783641049131622548),(1091,732949363142068955020605325318),(1092,8052809881137044388154088483897365),(1093,8855477611151670689942),(1100,3547457),(1101,3252549),(1102,6789122479188201316392),(1103,8523395679382683246727),(1104,3318087),(1105,7932928701998010933398),(1108,34155733486817281222803473),(1109,3481929),(1110,1139543211641413805),(1112,14942340130748496445506),(1113,1860038329325281306),(1114,29319845709414272392757277),(1115,3318109),(1116,1040449723772059783),(1117,12885737536),(1118,66498779238544706425299091),(1119,871608923411475771952847912968),(1120,959379983817744517),(1122,8892159396029125402664),(1123,126457260597391),(1125,8486470664937689759878),(1127,1139523419156750481),(1128,4665481634772789365172564762230837),(1129,544758000333796956032067608629),(1130,1013428127551529122),(1131,13577884612119143186529),(1134,136902620471368),(1135,1040449724912705576),(1140,68725181423645),(1141,596752993067360545410701729928),(1146,7416311779893550694533),(1147,19647332235236435579551764),(1148,132504910110856),(1150,8855405539813737365657),(1151,72543482182161283459309664),(1152,279803768797938281253037219872),(1153,8523364120095532040232),(1154,3481969),(1155,828753600968720424),(1156,1349348909755331459756506900521918566605463572),(1161,36889930966756450204000665196936855672),(1165,1387177410411536413),(1166,1040432680804614184),(1167,1071983717256445992),(1168,9298059812248247607377),(1169,12885745728),(1170,136899399245848),(1174,314470926191642825358326612016),(1175,8892371098750474723463),(1181,136902083600448),(1183,169335864131637),(1184,25692072022792769380810781),(1189,15503769640),(1191,122060220391571),(1196,53198639737299335484858408),(1198,240188780772654411993527296020),(1199,563000534513197081),(1200,136903425777748),(1202,1139543212379062356),(1203,548888),(1204,229253879193653),(1206,4422097670382395207890436906729617),(1207,7933045822529713258646),(1210,16643981415),(1211,240188780329932567419241570324),(1214,1085494518957334568),(1217,2292174755704676234238833057022001),(1218,62870046285209169761968168),(1219,9150287690829337894965),(1222,1117012568181407864),(1233,9445818456959444263057),(1234,968361891083649064),(1235,626470506366829754536063942801),(1236,1139537164662259740),(1238,1013398437380734992),(1244,72543666712661211095384198),(1249,1139534415213011092),(1250,1085491218744549509),(1251,633901773564549396049872617512),(1252,1139543211977195725),(1254,959379434061930643),(1255,3136239255646682480669),(1258,64382863942353167926222901),(1259,64986773287696590081015848),(1260,1135011021691519029),(1263,8215188009580532564283919541280836),(1264,990910129816969349),(1265,38385793119739176460476436),(1266,7416460413524660895889),(1267,16644882552),(1268,5111711971772292256281480848121877),(1269,111225344864159682557124625),(1270,68010194902618253036880031),(1271,326708294684930341953505692676495208751240),(1272,127008022667304),(1273,8855419053362539708552),(1274,16980582625),(1275,29233155155864110894540176063082547909818365239321),(1276,37480722203628425615786028),(1277,1085491219885859022),(1278,7121303503895436451997),(1279,8523409190180961697925),(1280,76473450412173454421926028),(1281,812186596104870807179482464329),(1282,62870525909568882736169000),(1283,8052809881137044388154088483864581),(1284,1265580219130355732),(1285,313095504626533167666277228008017442783377),(1286,968382232652865668),(1287,16980582593),(1288,106691873013579375486484548),(1289,1711436584052072501),(1290,1961824790849314816428766324909047820846989461469761052692),(1291,96725429056282854917644313),(1292,164715443085320565996407994941129705594900),(1293,76473413541208803838730374),(1294,58491711169031809867253138237641973785),(1295,8523409191831168762060),(1296,1040449725516685447),(1297,131956831412336),(1298,1080981019094589574),(1300,1265562078530674713),(1301,74958013042610721375117341),(1303,10330613570575056158737),(1304,37783396443433098956677168),(1305,37782510914149167978160176),(1306,77378373745326614956474513),(1307,7932969247588930871336),(1313,39216688520812842825494848264185749545),(1314,1080944184649654312),(1316,296761951278108389826778061775202835111976),(1319,36225824130628465555022114169166110760),(1321,1387177408263856153),(1322,14631403599),(1323,106389641527147772022104089),(1324,118211795427461),(1326,954848892909838389),(1327,14228070484),(1328,99136086640987943144554504),(1330,8855477608954728194201),(1332,1116972980930379896),(1334,27808430103891370167140360),(1336,257520848017045989605989679112),(1338,864795044049289269),(1341,39881525659877796018829124158407024786),(1342,71946919700934206938922365670058623001),(1351,8264825944947502260245),(1356,8855121764102300934165),(1357,16711860310),(1358,2535558721303479567159450793091080),(1359,8117549295362765340820),(1362,954848891366023261),(1365,707149264137011326),(1369,9334921799940172955688),(1376,1085494518219284520),(1379,7464241205069784993407111455580201),(1383,10330505465492771381255),(1385,1139537709519003701),(1390,5756068781163868618805),(1391,626465669888815046177879900213),(1392,594271973283083419918869364882),(1393,6383316631413488566420),(1394,279803768023161519357078741012),(1395,136903425425432),(1399,3416445),(1401,4612172460519766851664),(1402,4612172460519766851616),(1403,968380033495408775),(1404,131401304367238),(1405,14362329209),(1406,1153060609606951132),(1407,4685968444011913281567),(1409,8302025743298779676831),(1410,113260906021007),(1411,3383679),(1412,1013428127551529110),(1415,4612122919271846354961),(1418,12544348973407935045657),(1419,869299742987010207),(1420,206716306792489),(1421,176475173322772),(1422,139102382563529),(1425,38387453493361538668937248),(1426,3121461),(1427,1157494381789249600),(1428,3416405),(1429,2150098845719631791801134525636612),(1432,127008023060646),(1433,3514721),(1435,9297843628468399939605),(1439,3481897),(1440,229251731456020),(1441,1040449725517078678),(1442,563009332753899549),(1443,1013428127752511638),(1444,131406069620886),(1445,999917328266420359),(1446,38387453479834795660148768),(1452,1004420928699408543),(1453,262470492037476332793191841836),(1454,5030515478852723785504544193970192),(1455,569517405582612531626422485140),(1456,7933005284632488460420),(1457,120960709206164),(1459,16644751480),(1460,77380587498732848208527522),(1462,1139527817807241364),(1463,62870636653085369849487502),(1464,9150310226421875671070),(1465,2039860),(1466,3416373),(1467,9445872508949925167261),(1468,154485410668564),(1469,2793781),(1470,382843355278901268),(1472,229252201357332),(1473,131955824976004),(1474,4685721949276617124904845429678230),(1475,3514709),(1477,1153060607593250925),(1479,1013428126947205273),(1480,1139543212849635536),(1482,118207835963539),(1483,57429880105953286979477646),(1485,29319845686869884097691656),(1486,11363464594522804396052),(1487,122060220711091),(1489,10330505473189151449105),(1490,19647258394216945212899348),(1492,11806479192864883712025),(1493,563000534983155732),(1494,563003283292266516),(1495,563003283292266521),(1496,36572699452641923228180500),(1497,4612100382582011887636),(1498,1711436584387518493),(1499,1080985420899664029),(1500,1040449725382860933),(1501,1153054009516753060),(1504,34154552751087973879250964),(1506,176475643224084),(1507,7416311777694326096017),(1508,1139514621251829917),(1509,84632629477127711229132808),(1510,118211795386501),(1511,1135039062661013700),(1512,15168315597),(1514,113260906135695),(1516,279796513545776008663348224020),(1518,89464347903039054343880729),(1519,120960574496901),(1520,911223011752229737491532685329),(1521,3121473),(1522,4612100385331395133472),(1524,4685909879623765975069),(1525,127005942472854),(1526,1013416027151532104),(1528,89464679944432381115809817),(1530,633900261816934025358023565432),(1532,2398355975300804935697),(1534,693321382779867144933582512148),(1535,74961702855364405498650744),(1539,671105070129446965),(1540,66498779337604652276875317),(1544,1139531116677685405),(1546,990910129816715336),(1548,3449161),(1549,2892105),(1551,257520848090832965900962103304),(1552,8892344059559383679133),(1553,4686035998006323879967),(1554,9335137974922450845856),(1555,59543433953165718772588552),(1556,1040455223410835663),(1559,614066017663774060303509528596),(1562,968354193227153432),(1565,1135031365005623451),(1566,4612122918174146920480),(1567,1139534415213011094),(1568,9150490359409638965264),(1569,1080990918592020681),(1571,118210788761747),(1572,139103389196489),(1573,72544072590566583067730086),(1574,14430027923),(1575,18135842811238431282331656),(1576,3449113),(1577,2629913),(1579,257506036793989630105254789128),(1580,9445746393866841890961),(1581,12987079838376688607261),(1582,124259512541371),(1583,1117010915222388856),(1584,7933005263191407755399),(1585,2040001),(1586,9445872497402972487837),(1588,869298643609600157),(1589,869296994543485073),(1590,2398355985748044546068),(1591,1531274456545533977),(1592,12987016787981905764384),(1593,4612122919274463854624),(1594,136354877923448),(1595,27808429941757935089778696),(1596,4612172442925433061408),(1597,4612172442924828983328),(1598,257520848090801439051752808456),(1600,3514697),(1601,36998185298977635240150162691437845901240288247840),(1602,314470321470415540720478142508),(1606,126458199482470),(1608,4612100396326712680473),(1609,58033088484009311853781017),(1611,68010010390135472353722500),(1612,563000535318700052),(1616,549697972062271710891632468118),(1618,14227923028),(1623,127005539819670),(1625,99136086501361510953328648),(1626,115458788352121),(1627,99136086609449551411879961),(1629,1387155418031357977),(1630,1878069767647240212),(1631,5679589725277450111145773069705236),(1634,229254349103124),(1635,3579091739247865233428),(1637,14610298737421724516418),(1638,279807093712985204193264795680),(1640,1157562001888608368),(1641,990910129816895621),(1644,16712081601),(1645,139103388934308),(1647,11806208974137992618001),(1648,9445746393866707402911),(1649,8301967182756440096913),(1650,9150598491986426708088),(1651,1139548159443697837),(1652,990911779084845262),(1653,93095995991450509312958484),(1656,154487558414356),(1659,9445818456958974943392),(1662,8707854109071897624645),(1663,123314603042287727034376258),(1666,1035937873579024425),(1667,9335174030109628235964),(1668,127008760733831),(1670,124255820914821),(1673,139104396042404),(1674,123314344747336099095494722),(1675,124257968726189),(1678,138552827412601),(1679,1080943083862237225),(1680,67101729398243836627697809),(1682,84122774044758),(1683,8486470664937689784454),(1684,13614165544744260255752),(1685,138003139313814),(1689,8191183127276483240086),(1692,1004404982089474194),(1693,1085491218744918152),(1694,6494006103054195196039),(1695,1139534415078768788),(1697,1139516821281816738),(1700,1121484278817038484),(1703,4464580475937247068192),(1704,1080973869852729385),(1706,896314743211597958),(1707,11806425149670160670752),(1708,1080990367828746281),(1711,9150454357554480742416),(1713,9445746396616157946057),(1714,968380035106226335),(1716,12987079838376621506589),(1717,12987079838376621940768),(1718,106115690905630),(1719,12986944727088862855199),(1720,10330559504839942021139),(1721,123709756727431),(1722,13577880060690558484528),(1723,1013430327111753878),(1725,14647097636781151133702),(1727,1139527817807634633),(1729,9150589481488032718968),(1732,62871559003799854209179781),(1733,186931808477204),(1736,983009019136208714960300400665),(1737,10330505466592283009046),(1739,968379483134885918),(1741,12987070831176964505632),(1743,5030552625516973389041000359534712),(1744,74961555258889419034435704),(1745,9150553421901131186296),(1746,299484210213223333887750577621363996172296),(1747,17614238560735380225243086713983975468),(1748,1040453574143418569),(1749,549710363109187388973622886534),(1750,1135025313731870844),(1751,515045321926098099812703469702),(1754,8302025743298309906577),(1759,1071983720075550921),(1760,990910129817288852),(1761,11806488233050628382752),(1764,1139543211977023664),(1765,1531274456545304595),(1766,990910129816895557),(1767,1040449725718405270),(1770,990910129816248341),(1771,4464580475937112850464),(1772,968378385436033183),(1773,89464975092337560468619289),(1774,123709756727446),(1775,118203875909655),(1776,869292043318198288),(1778,76170591758968490734878868),(1779,8892371093253319286929),(1780,8043748802220925706402),(1782,33854018585804027250196524),(1783,1589788262325731336),(1785,14905446628855839596585),(1786,132506655146159),(1787,257520848090887012944982867976),(1788,257520848090832965900827885576),(1790,9150584977888807780472),(1791,118211594494087),(1792,1085498366040055973),(1795,9335169515514481582200),(1796,76473265944715673285705885),(1797,257515709381282286892631638024),(1798,77380144655278989489987729),(1800,1040449725382860936),(1801,9150670547930928717944),(1803,1134993975838253151),(1806,38388006895682649101434911),(1808,122408425186410819356295234),(1809,119688342092277903713206338),(1810,487779811128841541318787465224),(1811,15532302638996890222600),(1812,12987070831177568526368),(1813,1085473625552068770),(1815,29319919473846178935898120),(1816,8523395679381877997718),(1817,1040449725516660871),(1818,10330415389101976133654),(1821,112713431916677),(1822,1040453574143320214),(1823,968389382498754719),(1826,923348437818286213),(1827,9335137989766461898914),(1828,122060220735623),(1829,8523395679379461947524),(1832,72845455265533977341075596),(1833,571994796929120273702052946068),(1835,38387453479834794720493599),(1838,9335178530961348853917),(1840,999920077985456290),(1842,11806208974138261053457),(1844,1139543209829343394),(1846,2150116177182228783602249391816713),(1848,12987016787982040137801),(1849,119687567112829833253822501),(1851,12986944728737324933137),(1852,1035942826683719814),(1858,1013428127752511641),(1860,1153054009718317232),(1861,122060220809369),(1862,4612122919271846379549),(1863,4464621025928227135520),(1865,2576128492272046993798201755557932),(1866,1878069769794920477),(1869,968382783885197465),(1870,7785431311701242953865),(1871,34156139369260889183625233),(1872,1711436585461522509),(1874,13577312602188096593959),(1875,14093884491596093440062),(1876,12986944720490987782175),(1877,279807698175895011507852148768),(1878,4503205020737253030085446568378502),(1879,571986635831251618766458634385),(1880,76473450380641657678979229),(1881,6493974569610265034833),(1883,69823768085953089964859545),(1884,15839584420),(1886,15839584452),(1888,118211795796118),(1889,1085494518890553545),(1892,120960709206212),(1893,8191322748760469250202),(1894,13577744952702140219440),(1896,9445818463006959935664),(1899,120960574963845),(1900,1022430378534166662),(1901,122060220711065),(1902,10330613559580208341014),(1904,1589824000480419869),(1906,1387144422915022873),(1907,14315015698960621871108),(1908,1085494518957596873),(1909,8301958157964865118341),(1910,8302025743298712903840),(1911,626470506366834265832541364386),(1916,38387564200849226951163935),(1918,66497856775238581711192197),(1920,118211594543254),(1921,9445818463005617553553),(1922,117112082899092),(1924,131957436039359),(1925,11806208975237504294929),(1926,123709353992340),(1928,122060220809351),(1929,1013428127551135879),(1931,122060220833927),(1934,16712081633),(1935,139104396001444),(1937,118211594215559),(1940,9335061429123893952540),(1941,8523364153085176357026),(1942,1139528917520589001),(1944,1139527817807241369),(1945,1139528917520195737),(1948,968386633316499591),(1950,138003609215111),(1951,11806488200064943775769),(1952,120960574529683),(1955,15503753380),(1956,959350843269693468),(1958,557138005042184789482498416793),(1959,1040455223679312073),(1961,1071983719337238694),(1962,2398355981898344538132),(1964,111225344864159680946511889),(1966,111225344864159681416273961),(1968,16980582641),(1969,990910129816969369),(1970,62871706577752443885592712),(1971,72845344589573134576918664),(1973,11806353092076257116189),(1979,120960709206217),(1980,97867676172351),(1981,122060489285782),(1982,2031683),(1984,132506654974153),(1989,524947030216791854562606645380),(1990,557140118928181498678174949518),(1992,9445746396066402181280),(1994,887310291930628229),(1996,123160269267102),(1997,27918278760),(1998,1139548160517439581),(2000,32040297616812779986280454),(2002,96718677692073663508422681),(2004,131957436039345),(2005,11806425149670160539665),(2011,206716307120201),(2013,10330469437794794242065),(2014,968380034703474847),(2016,38386973855492673059938324),(2017,279805884528888644087987830792),(2018,15839035461),(2020,7932829618957179732100),(2023,11806208975238309601309),(2026,67103315863271821324558481),(2029,1531292599292960788),(2030,72845898136035275568423069),(2032,130857387614409),(2033,1017930077441392789),(2034,12986944727637813633041),(2035,999917328870719511),(2037,1080990919329956006),(2038,1585320401457225760),(2040,1080990362929848399),(2042,12987016787981436035104),(2045,139104932864153),(2047,163281033789460),(2048,9150292209824074612856),(2049,1008928926910234782),(2051,3394583751268568899604),(2052,2515281262251981731506388558430236),(2054,1071983717256577174),(2055,25692072022796618007052313),(2059,1040429382202810518),(2060,8302025743298712567953),(2063,14899929235),(2064,633901773380077451713015414940),(2068,1884281),(2070,954848886466486293),(2073,8191322730618124664967),(2074,968389931314954393),(2075,122060220833945),(2076,549710364806472495737670254724),(2081,1067476821644779680),(2082,990909029500002437),(2084,10330316306611035054088),(2087,1080990919330218182),(2088,16711950529),(2089,954875284611965077),(2091,7342691439533838475398),(2093,1139534415213011140),(2094,1139534415213011077),(2095,15089914069593136472110),(2096,17614238568164229386743457245607403566),(2097,4612122914324849532953),(2098,936859236700323973),(2099,11806353092076257017881),(2102,89464347903039054343864345),(2103,62870046285209169761992837),(2106,8782540869556344792471200375939080),(2107,762648444787387575371703951380),(2108,1878047777884643353),(2110,84627943648308485461057558),(2112,29319845686869884097708052),(2116,56494056015493839417948360825565659140),(2117,99135754491495030840434713),(2118,8302034753246343700625),(2119,11806425149670295044137),(2120,279807698175895012607363776544),(2121,89464347812963213304201221),(2122,1711436585125765173),(2125,138001461330070),(2128,11363433064927097757716),(2130,14905541226988472623148),(2132,120960574529669),(2133,1062960026334036105),(2134,8892402629996791210129),(2135,954875284611965065),(2136,3568263527607189246879915393821370851401130001),(2140,1139535514053419196),(2141,14647012049144898576388),(2144,869295895099048086),(2145,11363487112520941248532),(2146,59847953106111429574983815),(2147,869282699281612948),(2148,14610330271413866733609),(2149,119688268305299409180672066),(2152,1153060607593390281),(2168,14905446628856040955950),(2172,111225344855152480013901863),(2173,17614096554156082120668584884350394414),(2180,8523382168584002486419),(2183,8892393607403165769904),(2186,11806208974137992667153),(2188,1013429776952729726),(2191,10330469431197724491796),(2192,614073875976916142143262736504),(2193,9150598491985956544632),(2194,9150598490336890331256),(2196,9335137992517052792977),(2197,67102725648525156399890567),(2200,4464440851152645595156),(2201,1134976381840236629),(2203,1013431426018943123),(2207,279805883643345844957060694033),(2208,132504910110884),(2210,12987070831176427577376),(2214,38385793119739175386734612),(2216,436895897461628957),(2217,42540427911501233245253872567243161745),(2220,126456723136576),(2221,15436611648),(2222,126458870620256),(2224,172884213875458018691234231915361341915180),(2225,12987016787981905371153),(2226,34154847921514998585786385),(2227,5030394144708872336056133819244564),(2229,36573585040478146920652820),(2231,981901830849675412),(2232,1878047778220187677),(2238,9335169517714511872120),(2239,115457101755155197461012511),(2240,72846303802253867834663062),(2241,702630816807034901),(2247,10330613552982870097937),(2248,34155733495824480477544465),(2249,15502729255),(2252,240188780329932554224498057238),(2255,21103786620225480697445307646606786604),(2256,172882219992887139989534888947869112811564),(2259,999917328870719647),(2260,131402243891334),(2261,132506655056079),(2262,15503597743),(2268,41210530509533317509903960959219826808),(2271,1139540462795194525),(2272,62569327476838052316414088),(2276,8194407950801318875095517702299680),(2277,1040432680536367254),(2282,954878033323925636),(2283,124807321944214),(2286,1153060608063275196),(2288,1139547609150259284),(2291,38388006873149807557607455),(2292,1157564208629399648),(2293,1000352270494138392211066626080),(2295,67103020796430335752716433),(2299,8191322759755786788996),(2303,8523413689382341042342),(2304,89464347903048400192700433),(2305,119861063303365),(2306,36573843402994766265679897),(2307,8194885799887723414043628885344281),(2308,626470506182420872690228863164),(2317,8523265057948509159574),(2319,139102919499972),(2320,9335137974920974426265),(2321,9150485859658302169097),(2325,8892339564757392293904),(2327,12987079838375883300889),(2329,12986944719391476154397),(2330,9335020892328396341407),(2334,13422764104),(2337,15089733919008555704326),(2338,126454038781976),(2341,1080973870188404841),(2346,6653437518339196800118881595760708),(2348,12987079838376689000521),(2349,1040435979473903751),(2350,1085487370991116421),(2352,118209849376915),(2353,15033376864),(2354,1157564208629350464),(2355,277330607474187983474303238160),(2356,1040449725517078681),(2360,4612172460519162552345),(2363,8782540869556344792471200375971848),(2364,122060220833990),(2369,991339),(2372,132506654990534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a24251878f0711 0x23ec0dd8c11137a 0x299c56287531162 0x112456c807b08d2) (w 0xfdc31686390092 0x2a0456c807b08d2 0x18b431c80490892 0x11ac5b889d68377)) (q (w 0x6f218bc18308c2 0x2d3449c833910ae 0x6f617b873b0682 0x2c8a17bc00b0a59) (w 0xce6342858f0e72 0x13ea1a0c77f0fa5 0x14bc15e900103fe 0x11f45e4871f0682))) (q (q (w 0x60c12d89d708fe 0x157470441ff8016 0xe264a9800b0e2e 0x32141998b230b42) (w 0x108c215842520be 0x7fc4de868905f2 0xbdc55d83391a2a 0x6ec1da897b062e)) (q (w 0x2a0456c8a67158a 0x18b431c80490892 0x112c4bd41bb8c56 0x23ac4a943d384aa) (w 0x39941ad83f79882 0x417c5c08891091e 0x18e43168d1516b6 0x384c0978a67158a)))) (q (q (q (w 0x254c50291808897 0x2aec2ca82bf1882 0x1a14476878f0d6a 0x40c203447f8016) (w 0x5c4251c2bd0937 0x42940238dd91016 0xd3c0d085290682 0x30423f8847000a)) (q (w 0x112c2b2898d0e3a 0x26f40c78c111c26 0x1184232846b08d2 0x2b645338ac50bfa) (w 0xf4c0dd82a7025e 0x12b6024862b0892 0x12e668a905f18d9 0x1dcc2ca872d1645))) (q (q (w 0x2264246835b06ea 0x384c4c6847f0e3a 0xf4c3a9818f1822 0x11fe56c86850aca) (w 0x15ac2ca837515fd 0x21ec23f89bd05c2 0x1a14636842b10da 0x299c56287530972)) (q (w 0x12b443384fd15b2 0xf4c0dd82a7025e 0xfda1bac0490892 0xd86709835b06c2) (w 0x37a45b0871d0181 0x40c2f484b70a32 0x684034804702e2 0x22444498b2918a2))))) (q (q (q (q (w 0x384c1b090670166 0xf4c2fe82071822 0x3d4a059c00b025e 0x2aec57f82bf0e5a) (w 0x1a2417081bd05f6 0x212c41d80b3137a 0x18b40ec862b1a2a 0x299c56287530c72)) (q (w 0xf4c43384fd15b2 0xe22059c2a7025e 0x1a1439e8b230b2a 0xdd41998bc90166) (w 0x2b641e981bb095a 0x2c024862b0892 0xce483082f88093 0x7fc18b8abb137a))) (q (q (w 0x1ec1da897b05ee 0x299c56286390c5a 0x1ee56c862b07a6 0x1f4c704877b0d8d) (w 0xccc0058bc90e2e 0x1ee315807b0167 0x2d342ca842b24cd 0x1a1439c8b2318da)) (q (w 0x254a0ddc8670972 0x6f67098c410526 0xd0441b84a31bb1 0x1cc42380050a52) (w 0x1ad471788ed00d6 0x1c7406081bd0b2a 0x112c2b28685131a 0x11ac4de8c111c26)))) (q (q (q (w 0x299c2fe846108ca 0x4bc56c862b07a6 0x1603d8a81054e 0x1bfc636905f11dd) (w 0x299c56280050376 0x2b6402483d30ea6 0x1ec54082a7025e 0x137a002c62b0166)) (q (w 0x30444c6818f2136 0x4a4344807b937a 0x2ce35284830fee 0x3c24059846b00f5) (w 0x1b9437184f10e5a 0x2b643fb8c650576 0x1b2c35284830c56 0x2b440248a810ab6))) (q (q (w 0x319203dc00b000a 0x6ee00580b38fee 0x254c4bd809d1035 0x954278834b06ae) (w 0x1b94371823104ae 0x1b2c0dd82bb00f6 0x120c3158a810ab6 0x1456880490d4a)) (q (w 0x2f245c5875e8093 0x22541998737120a 0x1a9c08b84b91306 0x18ac1db88670d0a) (w 0x1ee00586390c5a 0x360c1f4878507cd 0x304463290d10572 0x11ac4de800b031e)))))) (q (q (q (q (q (w 0xa9c097807b08c2 0x120c3158ad90fee 0x2b445338ac50d4a 0x27ca03dc049000a) (w 0x5ec04f8c110bba 0x31044a9897b137a 0x1ec12b82550486 0x1600580050092)) (q (w 0x1dec3a38bd10019 0x4d2024c7790ee2 0x1203dc6390c5a 0x3f9c70540058366) (w 0x26346f384f12446 0x27e5408c111b06 0x42940c7830d2301 0x2b1417c848b137a))) (q (q (w 0x429440841178016 0xafc08b842b20be 0xb0452741179576 0x369209ac441072a) (w 0x2a044a992230b42 0xa4e19d8dec83ff 0x1074591842b084a 0x26f4344846b05f2)) (q (w 0x22643c78116854f 0x236c45b86b511da 0x402432786850b1e 0xa9a08bca67158a) (w 0xafc22a898d1822 0x14ec2cb89751576 0x2a0456c87530a42 0x3ccc4bd8255001e)))) (q (q (q (w 0x2632153c0051526 0xafc22a82e189b6 0x45c30889751576 0x2b640078a81054e) (w 0x25ec12a81d90f5a 0x45e0028a931e66 0xbe460c89df21e1 0x4a44de88e50e6e)) (q (w 0x17f433b8d831fda 0x14ec568859f158a 0x228460c92548253 0xbe491791c911ca) (w 0xa9e2cf82550d12 0x304418bc657234d 0x151409482a7137a 0x17f40a290090a76))) (q (q (w 0x17445338ac503b2 0x31d436c8a8104aa 0x2a4c799897b15a2 0x6340ff41298f5a) (w 0x150c80484070d0a 0x7643d6862b0a76 0x3ccc4bd8a67158a 0x360c18b41459526)) (q (w 0x26f46088441028a 0x174463a812908d6 0x2a4c799897b04aa 0x4a656c8117000a) (w 0x13e403385870d41 0x64427a818d010e 0x12dc6e08a2502a2 0x47ac4509255057e))))) (q (q (q (q (w 0x239455d88991832 0x1ad40ff878f11da 0x4a429286110cf6 0x18ac2fe8a810b3e) (w 0x25ec12a8ac50d4a 0x2b440028a931e66 0x17d2033cad9022e 0x1b9427a8129944a)) (q (w 0x156c36581bb0576 0x2b440078a8100ce 0x18ac54985d1022e 0x1600286a50906) (w 0x1ad2033c599152d 0x3b0208bc59f1422 0x1ad426b88ed0232 0x1208bc59f022e))) (q (q (w 0x18648c040058366 0xa1c78092028233 0x174476b85f31b46 0x267456c8be9137a) (w 0x5465108c74828b 0x2a020a2c1451525 0xfea0ddc55b001e 0xa9e2e8813f1442)) (q (w 0x18ac4ce863d0289 0x18f43514145800a 0x2a942cc8aa50012 0x232a18bc145000a) (w 0xcce56e87e71eee 0x17445b18ed70736 0x140a28009062e 0x5242fa40058c56)))) (q (q (q (w 0x222447b414592f6 0x59450390ba862f 0x2ccc7548ccb062e 0x3e94449889718a2) (w 0x51218bc255085e 0x63c08c43398ba2 0x308c4de8c75057e 0x2b5c56c81198016)) (q (w 0x14dc4c64357800a 0x10bc17c8ad886c3 0x254c0c683fa86eb 0x19dc6c184e70a6e) (w 0x13c41b084068713 0xe248d3889f0f86 0x63c22085d12136 0x1b2c3294361857e))) (q (q (w 0x118423e8c790e1a 0x2b6463a800b06c2 0xce412a8375137a 0xd5c5688a93085e) (w 0x2b5c31d8643133a 0x2a5a002c0050c56 0x6cc00243578c76 0xc2c1d383e0800b)) (q (w 0x2caa1b0c00b08fa 0x1a1c423919900ea 0xf2c5ad88ed0b1e 0xc5c231846704aa) (w 0xb868d582e0862f 0xfea1bac2991539 0x47441b804519a6 0x1d46c981a10236))))))) (q (q (q (q (q (q (w 0x1fc53385fd18a2 0xd741b28c828713 0x23946e1848f092a 0x26f422083891126) (w 0x10bc12a8ad91846 0x5145408a67158a 0x2a4c4ce802b0ba2 0x29bc18b402b8f5a)) (q (w 0x308c03f82030532 0x17f4611843d150a 0x1fc50481a0828b 0x2d8c08d8145135e) (w 0xdd418b414584aa 0x29cc4d886f500fe 0x5142ff8a8d14a2 0x39845ac8ec8828b))) (q (q (w 0x18ac1ab82038016 0x51410185ff0f1e 0x1431d863f0c5e 0x308c54b41458c56) (w 0x80e31d862b1eee 0xc5e3d684830fd5 0x450438c8fdd1485 0x1a7400685b90986)) (q (w 0x1c341b68c7a86af 0x38ec92e80c1128e 0x253c30684071bd2 0xa1c18b83571696) (w 0x23c10189b1031e 0x1a9412a81451eee 0x190c31f802b0f5a 0x2c31580050c76)))) (q (q (q (w 0x265c0a489728057 0x5167a4897e811f 0x2d644ad81491301 0x3b245b181451846) (w 0xac2d6800b1cc2 0xae315863b0c86 0x1072101d07511d9 0x193c2c788b71be6)) (q (w 0x1bec1494317a012 0x165c6fc8b23083a 0xa4e23585210a8a 0x1fdc37482c518c9) (w 0x1a9424182e10d96 0x1614278800b1576 0xa4c18b86110d42 0x81c17c842b084a))) (q (q (w 0x9545338ac50d4a 0x2b6455d899d0bbe 0x18ac0158ad70cee 0xd5e0028a8100fe) (w 0x24041aec2e115a1 0xd966088a8104aa 0x3b021bac6fb06b9 0x8042f9822120ae)) (q (w 0x7fc12e80bb01e6 0x368c1b2842306ea 0x26f46088d830a86 0x177c12a8a8106ae) (w 0x19dc55d899d0ba2 0x18ac002802b15ae 0x1072079c00f0016 0xd74110c36f0b3e))))) (q (q (q (q (w 0x109414983170c22 0x2b6434482f90856 0x9545338ac50056 0x36a4540807f0bbe) (w 0xa4e0028abb01e6 0x12dc8459277115d 0x28941b7859f1b82 0xc5e03f825515a2)) (q (w 0x7fc6f383bb0931 0x30441ba831704aa 0x36a454085d1113e 0x151404f43578016) (w 0x1a9c34290090a76 0x2b6418b83570cf6 0x26f4608889f06ea 0x3cc6d48a810526))) (q (q (w 0x2b14002862b1576 0x17442ef825514ce 0x27e4ce802b15ae 0x3ce44c88470759) (w 0x2b4204fc975013d 0x211468988971aae 0x1fc62781a1052e 0x49c21682551502)) (q (w 0x2d8c4698dce8527 0x7642e881930526 0x14315809f13ce 0x69204fc02b15ae) (w 0xdf2149c6cb0e2e 0x2b4437d8d570846 0x2ca448288970526 0x2ff441f8843108a)))) (q (q (q (w 0x4bc12a86a51502 0x8548788ba4862f 0x1a1c458832108ce 0x2ca10ac12f04aa) (w 0x120c7f08b3106a2 0xc5c31e899d0d4a 0x2b5c04f8a931576 0x2c31580050056)) (q (w 0x1c5c8df898c86a3 0xbe47cc84232512 0x2b6427586a5040e 0x2248328c5e86af) (w 0x48244a9860f0b8e 0xbe4235842317f2 0xd7618b84eb025e 0x30447c092890019))) (q (q (w 0xd5c1ae436589d6 0xc5c56c8365137a 0x8040e083fa862f 0x1c7405d85bb0182) (w 0x171c608825d131a 0x3e048df800c8183 0xc5c55d43578e2e 0x2a4c31e899d06a2)) (q (w 0x140158ad7013e 0x27e204fc9750c56 0x42843b18f5d0e62 0x224444a8b75120a) (w 0x10b41b7859f1aae 0x3a2a18bc6f5049e 0x2b645f489bd16b2 0x2b5c799899d0ba2)))))) (q (q (q (q (q (w 0x18ac54985d10be6 0xd4604f897b0056 0x10941d7815711c5 0x240435a84230856) (w 0x2a042cf86fb0bbe 0x27c4bd83510bc2 0x55e0158ad7000a 0x2c0be872302d5)) (q (w 0x13c43a481ee82d7 0x360c4c6817303aa 0x20c418380d702d6 0x2c3658c1102fa) (w 0x22bc038907482d7 0x1a1c68a801f0512 0x5ac4de824302ae 0x46c2f0813d12a6))) (q (q (w 0x2b1435284830c56 0x25ec0158ad714ce 0xdbc31e899d013e 0x167c00286fb06a2) (w 0xdf200fcad11502 0x1ad421188e7120a 0x167c37d86a51202 0x430c07d407195a2)) (q (w 0x224444a8b75120a 0x119c82f40fb86de 0x345407d8d57091a 0x18ac12180710d0e) (w 0x18e43168a67158a 0x2b442cf86fb06de 0x1a1407d415795ae 0x299c5628ad901da)))) (q (q (q (w 0x5ce56886390c5a 0x21486282c70165 0x254c0b5900109ea 0x5f40b9807104ae) (w 0x167c00f8157137a 0x120c3158a810df6 0xac56b80050d4a 0x18f44ce809f12f6)) (q (w 0x7e0058ad106a2 0x25ec00f86271575 0x2bfa00fcabb013e 0x38044a9872d06da) (w 0xacc211867d17a2 0x2b6402082f909aa 0x1b2c68987171d7a 0x1c608d85df15ae))) (q (q (w 0xe402084590565 0x96c68987171d7a 0x177c56b8071137a 0x482493440718236) (w 0x101a059c2f90846 0x96c0be8c6111ea 0xa3456c80b3137a 0x14315811b00e2)) (q (w 0x27c4bd802b15ae 0x1c61a8863d133a 0x31c4a9826f05b1 0x2d0444888e301da) (w 0x2a04689829715b2 0x2b5c5338ac5000a 0x177c04f897b0056 0x1c41a8863d133a))))) (q (q (q (q (w 0x2d0c74e8e1080e3 0x26f4608817d1c26 0x1c41468ad90166 0xac56b862b003e) (w 0x18f44ce809f12f6 0x25d40058abb06a2 0x1c61378bc6803f 0x10ac212867f2121)) (q (w 0x3d7204fc5a509ce 0x225407d89050e62 0x2d644db40b38dde 0x25dc0478abf17d2) (w 0x3b245b186770236 0x2c2cf80091cc2 0x2ae41108abe811f 0x5f450540c78012))) (q (q (w 0x253413780c7136e 0x17844b9813d02ee 0x29e46ac811b025e 0x2c004863d132e) (w 0x14415b8d14818f 0x2f644bb856f066a 0x167c1b7825515ca 0x3b61fc88a280a3)) (q (w 0x8844db825b02fa 0x31c0288973157e 0x23c2ff863d132e 0x143158a791ab2) (w 0x2455c8a5b156e 0x10948d04051803e 0xbe420e8aff0856 0x26dc12d8d48811f)))) (q (q (q (w 0x4bc4b98abf011e 0xdbc52d8ab70236 0x265c31c862d1572 0x467a047c0090c7a) (w 0x2bfc21584251fe2 0x2ae452d8ab705f2 0x1ec4678a54818f 0xedc8c88469129a)) (q (w 0x95431e89970c72 0x1ee55b8a5b0c5a 0x18343048b1d1bd1 0x30440c7807b0cee) (w 0x2c004863d132e 0x96c0be870280f7 0x31c4db807b12e6 0x18e44cb808f157e))) (q (q (w 0x3ddc2ff862d0c7a 0x18ac55c836f00a2 0x240158abd000a 0x15343674051803e) (w 0x1c5c57e877b1e3e 0x2af47b0805080f7 0x14600f80090056 0x2fc408e8acf0759)) (q (w 0x2264423886b04aa 0x2a5c563890b15ce 0xdbc5288a8d14e6 0x46c5b18a910dde) (w 0x233c4b6800c811f 0x242a063c00b1822 0x251c03c89eb20ea 0x2b9c0c78255018e)))))))) (q (q (q (q (q (q (q (w 0x2a5c3978ef91362 0x2a44377836f011e 0x16b203cc11b16c6 0x2d8c54a8079205a) (w 0xac002862b0236 0x305203cc051003e 0x2d8c56a81450902 0x18ac3c781d9152e)) (q (w 0xc5c2638a84811f 0x2b5432086311d92 0x18ac4d08aa514de 0x1403c808f0f1e) (w 0x3b203cc0510056 0x1e3c270408f8306 0x119c231829c81db 0x43ea09ec5930642))) (q (q (w 0x355c399873108c6 0x4f4059909120ce 0x954377836f042a 0x1a3c4828570828b) (w 0x255c7dd809f1086 0x2a144e0818f018e 0xdbc12a8481028a 0x25fc2fe843d0dde)) (q (w 0x3b456d880514de 0x1e3c56a862d0c72 0x1fc0638a7e813f 0x3b68c781a112a2) (w 0x1e431e809f0ba5 0x14400f802b000a 0x1d4c6688798800b 0x7c02880050f1e)))) (q (q (q (w 0x3b5c19940058056 0x7e00485d116c6 0x2aa2015c7db00f5 0x395c4da40518222) (w 0x2d641b7872f0ce2 0x2ad433b87dd155e 0x398476487990fba 0x4784005800900a2)) (q (w 0x18ac7b081b3100a 0x2d644da4079800a 0x2ad421789710886 0x27e21789e280f7) (w 0x1ec088c69509a1 0x2d8c08d8ec91cc2 0x1ee03380f70016 0x1e403d8f6300cd))) (q (q (w 0x14203cc0050c56 0x54a028c00909fe 0x11642ae407b845e 0x101c01e89ee828b) (w 0x8044ac81c1148a 0x116417f825d1062 0x55e00580b9070e 0x32028c00500a1)) (q (w 0x27d4028416b8e46 0x5ce6298cde80a3 0x88c6ec417782a6 0xb2c203901f0752) (w 0x2ec71d85bb1ca2 0x171c160825d001a 0x5cc7dd41d58016 0x63c14381d482e7))))) (q (q (q (q (w 0x2de40a941d58012 0x8562d38ab483df 0x2f441ce4223800a 0x377430687810792) (w 0x1b04004818f168e 0x16fc006422f8d2e 0x984117426f8b66 0x26dc0978442845f)) (q (w 0x10bc004878f12e6 0x8f45e04289845e 0x25fc09789c115aa 0x3c74144822f085e) (w 0x1402880f70c56 0x23a028c22300f2 0x146111805104e6 0x6ca03cc46b201d))) (q (q (w 0x7c033405180a2 0x1f343bd886080cf 0xae3ed802b0e3e 0x23e10a89f501ed) (w 0x19c04786490ba9 0x14400480050c56 0x23e0888ec880cf 0x1e3c54581119cc2)) (q (w 0x88e00582150012 0x8541118111152d 0x16ac07b41118016 0x243c789970c92) (w 0x19247fd80f68447 0x44410a82231342 0x14315805100ce 0x1f840f9856280a3)))) (q (q (q (w 0xfea033c9c30ca2 0x42a41d08f411ae6 0x18ac3c78abb1852 0x1445588a930ba2) (w 0x4460288ad9000a 0x254c1b68485090d 0x11ac5bb849d0846 0x10544de8673131a)) (q (w 0x1f844bd83d5039e 0x111418c8e8883e7 0x10544c68b770b7a 0x88e00587e1039e) (w 0xad46ec41f383e6 0x135c5ec8461173e 0x1bec89f825117f2 0xf248928a8112a6))) (q (q (w 0x1a5c1308c110d82 0x45fa144c36f12f6 0xa761b786ef09b2 0xade2758c4d0af5) (w 0x24145fe829d1576 0x224c44a8b0718a2 0x26f43398745111e 0x4bc0ec8a670512)) (q (w 0x2b441b787ad12f6 0x14558811103e6 0x1bc2144c0510c56 0x1dec7f183e3063a) (w 0x2e467388310682 0xd147ea8d3308b2 0x1cbc03d8953031e 0x2b4437d85df0db2)))))) (q (q (q (q (q (w 0x3e2a163c00b1502 0x1b3c4a982af063a 0x1fa42308bf919b6 0xd0401c88b907c2) (w 0x63c8e584590e4a 0x98424182cd12f6 0x314c5fe42af8d96 0xabc55d4317891a)) (q (w 0x177c34b8261058e 0x7cc24182cd025e 0x11ac18b42af92f6 0xabe15789bd0ce6) (w 0x20b444b818f0199 0x54c066c843108a 0x254c911825106e6 0x16341e491251502))) (q (q (w 0x1a5c1308c110d82 0xd6c4238cbe858f 0x19dc7538b4d1272 0x44944c686c10176) (w 0x254c13b9019043e 0x1b6439786ed00f6 0x32ba10fca81025e 0xd047f5904f0c0a)) (q (w 0x108c15f87230d96 0x18ac34a83a518da 0x11ac09780051562 0x3434177431980a2) (w 0x3fac1fd91ad0556 0xbbe15f86cb07d6 0x87c55d8319203e 0x26f423586730512)))) (q (q (q (w 0x4440f98ad1058e 0x18ac0028ab112f6 0x9dc7b2421f80a2 0xd6c1b98c4112a6) (w 0x1a441d28b4d0792 0x152c3af43198cee 0x1a2c482864d0a7e 0x1d145a688950c26)) (q (w 0xc64846895306e6 0x299c5628ab10c56 0x42e218ec46b03b2 0x36fc1d282bb1792) (w 0x3d3c15086e70bd6 0x1cb43978abb09d6 0x26f4339821f063a 0x2b443d6897b058e))) (q (q (w 0x14558811103e6 0x2c14480510c56 0x368c7c68406843f 0x3643a68289930a) (w 0x14cc18542bb84ee 0x8040e081c302ba 0x2ec3d98bc91062 0x304489282bb001a)) (q (w 0xa2215dc00b04ee 0xc2a144c2610d2e 0x7040e18a45140a 0x2f2400680bb0402) (w 0x449414480d701b2 0x2c6088261031a 0x54c2d180cc8513 0x254c911825106e6))))) (q (q (q (q (w 0x2b4434b82610512 0x170c58140cd9502 0x13041e280a88513 0xe3c05c871b01a6) (w 0x254c2e48fd5029e 0x9841448a8102ee 0x14558862b0d2e 0x2b5c217811112f6)) (q (w 0x30bc0058051043e 0x444217897b025e 0x53e028821f15ae 0x1dec0fe9053179d) (w 0x16fc2eb84f3038a 0x5dc4a991250172 0x2fd46998a8106c2 0x1a5c130818f0d8a))) (q (q (w 0x5de56b842f0bbe 0x11ac18b8d631885 0x5dc4de89e70ce6 0x53c56887f106de) (w 0x2ac4241862b059a 0x25ec088812f000a 0x101a0a7c051043e 0x1d9c5028533010e)) (q (w 0x172400582c11faa 0x254a0bbc2610d2e 0x2a04217812f03de 0x984144817703df) (w 0x53c31580051562 0x25ec088821f15ae 0x15a42d4417780a2 0x229c49885070fb2)))) (q (q (q (w 0x1cb47e2842f20f2 0x804230832d0ee6 0x135c1d481c11bb2 0x38c41748069080e) (w 0xafc50285330172 0x299c562818f1faa 0x17240728a810d2e 0x7bc0bb818d072a)) (q (w 0x1455882610512 0x87c56b87530c56 0x53c028897b0222 0x25ec0978c2f0016) (w 0x87c56b8111085e 0x3f8c0fe417780a2 0x71405c82a50ef6 0x44947ea85d709e6))) (q (q (w 0x1b14540916512a6 0x18ac34b826117ea 0x4bc2ef80051562 0x2b5c217897b0222) (w 0x5dc3f88ad1029e 0x2c2418051043e 0x26f43398078829f 0x87c56b842f029e)) (q (w 0x1e6028897b0222 0x123c0cd836b0341 0x446448883f0916 0x1e6028807915b1) (w 0x1f4c5e4901704e1 0x3a2c3be87850fe2 0x16f4821800b02fa 0x21946ee83c9001a))))))) (q (q (q (q (q (q (w 0x2e3c0be86c30d82 0x53e13984830d2e 0x1abc36185bd0749 0xbfc1e141778fc2) (w 0x14c07e81a701c6 0x27a0c6c0bb1ece 0x120c1ad838f13d2 0x14c0c6912083df)) (q (w 0x26f424180bb03de 0x3424053418d95ae 0x6ac55d8fe10d96 0x2d3408d878f0e5a) (w 0x254c120836d18da 0x16f42358559031a 0x1a541d28ad91dd6 0x10bc0a789bd0cee))) (q (q (w 0x636139817715ae 0x26340f7c5d71d15 0x7f636085b10b7a 0x8aa0c6c273031a) (w 0xb9c28a421f813a 0x46c0d581ad0116 0x87c4a9824118da 0x2b64775846b0ab2)) (q (w 0x10bc4de8273074a 0x5dc56b818d03fa 0x2ac403c814f04e6 0x22e028862b000a) (w 0x1a454084d71965 0x14c40d58071189a 0x224c08d85e11832 0x11ac139908f0c4a)))) (q (q (q (w 0x3bac2ac8ad9137a 0x2a4c1d280bb029e 0x18ac35c87f11e66 0x1e40028ab10906) (w 0x1440458ad106de 0xc1c1cc8052835b 0x42c69c90010602 0x6b42118201040a)) (q (w 0x1e40a782730906 0x1a44892808b0c56 0x1455883a50176 0x1b9c63a410b80a2) (w 0x3e46d782e500be 0x42c04e81b10202 0x9cc89280bb0e0e 0x22c56c86910d2a))) (q (q (w 0x53c1d28eeb0ab2 0x1e40028ab10c56 0x35ec739409d80a2 0x2dd431283b1081e) (w 0xc6c3be8e5c8217 0x202c0b781030e46 0x12c08584232392 0x19345498615042e)) (q (w 0x2b142fe87ad1e66 0x14ec0c981d914ce 0x1cdc44883a51dd6 0x1cbc55d88550e6a) (w 0x223c1208373169a 0x11ac04e89531e16 0x18ac03c814f137a 0x2b6433b808b15a2))))) (q (q (q (q (w 0x42e02880051562 0x1b2c3748059014d 0x46c54084170356 0x31ec04f8bf50eaa) (w 0x2aec0858ad70fe2 0x120c5a6872d0e5e 0x2b64235867704e6 0x9041d28eeb0ab2)) (q (w 0x2ac403c814f137a 0x254c1b9862b000a 0x1440458ad1013a 0x64c1da8828813b) (w 0xe94775809d013f 0x2ac403c814f04e6 0x276028862b000a 0x1732085c1ef2249))) (q (q (w 0x3bac0c183111c7a 0x241414e8abb00c2 0x3c2c4478895160e 0x1fc43d6810b12a6) (w 0x764533848308d6 0x22c568814f137a 0x9cc04e86c30d82 0x140288ab100f2)) (q (w 0x22e0288ad90c56 0xed40c18235013d 0x9cc045809d8326 0x140288ab100f2) (w 0x22e22189bc80f3 0x49c216869715b2 0x2a4a04fc99d12f6 0x1455886490f3a)))) (q (q (q (w 0x42e0288079133a 0x27240e784150019 0x58c713416f8fc2 0x26f479f86091126) (w 0x49c341842d0216 0x14558809f12f6 0x26743248a930ba2 0x115a0d6c05100f2)) (q (w 0x5bc085cad70216 0x27c4ce897b024e 0x1440028ab100f2 0x1f840ac41ef8c56) (w 0x25ec0938bfc83fb 0x2cc55d4201933a 0x2a4c3088f4f0c8e 0x1634100803713da))) (q (q (w 0x27c0938a670d82 0x314431580051562 0x25ec3418d571126 0x267421681ef15a2) (w 0x9ac3d6805100f2 0x14558817312a6 0x2674216897b024e 0x2a4a059c05100f2)) (q (w 0x2cc0454201865e 0x26744bd8127085a 0x3b32045c05100f2 0x1a4c35f876505a6) (w 0x1fc431b8c7b035a 0x24141dc808b15ae 0x355c448889516ea 0x1a0c2168a670906)))))) (q (q (q (q (q (w 0x27c4ce897b024e 0x18ac0028ab100f2 0x1440f78ad106de 0x2ce46985f48117) (w 0x22e028808b15b1 0x27b489291671501 0x1eec02141ad8d82 0x2d846f484c50136)) (q (w 0xee40a982971502 0x22444498b7518a2 0x6b413589531f56 0x18343048ddd0f02) (w 0x2a4c0ad818f203e 0x25ec093842d0f3a 0x6b6005809f133a 0x407c56f900f1525))) (q (q (w 0x10b40d689bd08d6 0x27c4ce897b0d06 0x18ac0028ab100f2 0x1440f78ad10116) (w 0x6b68a689bc8117 0x25ec093808b0215 0x2b640288079133a 0x314549408b80a2)) (q (w 0xe9434886950fc2 0xd6c4a040c582de 0x11ac062871d0ef2 0xe9411886bb137a) (w 0x5bc0bb87e10d2e 0x9f444e40c5933a 0x11ac11b8f548217 0x2a4a0bbc697137a)))) (q (q (q (w 0x7be08d81331386 0x2a4c2e881511435 0x1cd47ac4151818a 0x1bec44a80fb120a) (w 0x3d344a983f51aae 0x21942c691251502 0x299c13386c113da 0x377421681ad0016)) (q (w 0x449207dc60d15a2 0x92c36089531bba 0x191c0c180fb0462 0x7bc0bb81510c6a) (w 0x267431587ad018a 0x144558808b00f2 0x15cc09b40fb800a 0x2c1c10c804b0fb2))) (q (q (w 0x4c40ed888f10aa 0x11ac6368fcf0242 0x19dc34b89bd046e 0x10b456280051562) (w 0x2b5c325808b0326 0x14403c899d01f6 0x1924549808b206e 0x1e44ce80fb15ae)) (q (w 0x1e3c1d0400580a2 0x12e2e886950d22 0x16028800515b1 0x140048cd922b1) (w 0x2bf438b804880a3 0x14507893a8093 0x1a2411f87be80f3 0x2400291588117))))) (q (q (q (q (w 0x26dc0458a7881f7 0x37fc2188a230f1e 0x3c8c08d800907e6 0x17443158b63144a) (w 0x24922862b003e 0x248ae805101f6 0x146201879e803f 0x2a2a00fc0fb003e)) (q (w 0x243c78abd0c76 0x48621b8b9c81f7 0x1e400f80fb0b4d 0x1eb45938798803f) (w 0x8fc08b4079800a 0x35644e08ad5150a 0x19dc0048f7716b2 0x46c76484b71cc2))) (q (q (w 0x18ac66c800b16c6 0x45e8998a9681f7 0x25fc525805101f6 0x2ad400f800500f2) (w 0xb148ff401f803e 0x26343c78abb09e2 0x21a40db8c650e46 0x18ac523845123ba)) (q (w 0x3bba028c0050016 0x480c506835912de 0x2bf483b87a509a6 0x18ac1d587171cd2) (w 0x1e600585d1000a 0x135c33b91a71379 0x2b4465b87bf0116 0x210c5ba88ab00f2)))) (q (q (q (w 0x2a0403f81a1107e 0x17440028a47001e 0x1444ce8249024e 0x14600f897b1562) (w 0x239480488ab117d 0xe2433d86851086 0x2b1431587bf0342 0x1bec03f85df14ce)) (q (w 0x2d7470440798116 0xf6406982c300ae 0x254c1a281130682 0x97c220807904a6) (w 0x18ac04589bd08f2 0x11440ec8ad10f5a 0x12c45408005148e 0x3d41fd40798016))) (q (q (w 0x30442208b59153e 0x22ac473922f137a 0x370466984b714c2 0x174431580790236) (w 0x2a042cf86fb00fe 0x25ec5588ad10962 0x7c002805124ca 0x226c4558a0280f3)) (q (w 0x19dc7118843234e 0x22c3df81a1137a 0x2a0403f86fb0b3e 0x177c5338ac5001e) (w 0x49c124808b8ba2 0x2674320897b133a 0x1449328ad100f2 0x14600f8ab1000a))))))))) (q (q (q (q (q (q (q (w 0x1e612f847b0949 0x3ee17782bf24c1 0x4c658b8d831225 0x12209bc25303fd) (w 0x391c1c98afd0f4a 0x28da024c00b24ca 0x3ec63a41ad87de 0x18ac02480fb87de)) (q (w 0x7c0288005148e 0xc0a024c01f15b2 0x3ec5234051920a 0x4c207dc01f000a) (w 0x22ac65b41318172 0x2ff4306884309ae 0x6de4bd8ab11502 0x2aec7f085890e95))) (q (q (w 0x63c11681b70f1e 0x1a244de825f08f2 0x25ec09786770d52 0x291c549863d133a) (w 0x2ac40248ad101f6 0x27e20dbc01f000a 0xb4c84887630e6a 0x241465d8299059e)) (q (w 0x38bc47688e71032 0x26320edc12f0d6a 0x11e40c78d8323de 0x41ba0f7c2751822) (w 0x1ef425e881f0112 0xe2c5b485850b12 0x1d2c3a481a518d6 0x3f843658b31037e)))) (q (q (q (w 0x20fc594878f1576 0x332c0f789bd1b22 0x233c0ed858d0b26 0x299c56287bf1502) (w 0x254c13a84510f5a 0x2c568812f2322 0x1df40f487de837f 0xd043e988cf1f7a)) (q (w 0x26f40c7834503de 0x9d422881bf047e 0x2a4c097919112a6 0x6dc558897b15a2) (w 0x14523862b01f6 0x18f44ce86390c5a 0x7c55880491526 0x2674228862b0756))) (q (q (w 0x2ac40248a930c7a 0x2b64002801f148e 0x27f41144049803e 0x26e207dc1c1117a) (w 0xafc93086cb07d6 0x18ac1f7878f1576 0x18ec5498005148e 0x6de56b8643133a)) (q (w 0x2c12f818701f5 0x1e3c53d8aba81f7 0x1a244de80fb0ba2 0x2a4c321899d0cee) (w 0x2ac40248ad70c76 0x18ac002801f148e 0x36c0f68224837f 0x37043a78fa900f2))))) (q (q (q (q (w 0x13d434e8b590dd2 0x2aec44f86cb0592 0x174431589b90f1e 0x190c4ce844104be) (w 0x291c23c863b1526 0x370203cc18f000a 0x1fc37d859f1c4a 0x3c0458a810236)) (q (w 0x6fc03c89bd047e 0x18ec549863f0c56 0x1fbc0db8ad115ae 0x7c558897b0092) (w 0x22e12f828e80f3 0x36e15e80590a45 0x13343d5839d0ee5 0xae436681c9057e))) (q (q (w 0x49845ca8dc11876 0x36c1fd81430752 0x27841f783930ba2 0xbb4152835281b7) (w 0x2c1f782bd1106 0x16142bc8772836f 0x30ec4c681bf8d9a 0xea45ca81c91b82)) (q (w 0x3e640db83fb0286 0x278462f80db0c1e 0xe4c04585d1001e 0x254c9118c7c81b7) (w 0x36c54941b79502 0x26740028a470c56 0x2ac456b863b0c86 0x227c07a838081b7)))) (q (q (q (w 0x278420391a708f2 0x3ec12f85d1001e 0x18ac33b8689137a 0x18ec5498005148e) (w 0x227a07ac643133a 0x76e2e882e10d36 0x1daa0f4d12b234d 0x2c12f85c10176)) (q (w 0x7fc09b895283ff 0x1bd423c81e91b06 0x97c2e881db1576 0x27846d1800f1502) (w 0x3ec5ac8dc0826f 0x278409b83fb0286 0x267403c80db01ea 0x2b5c31d8a930c86))) (q (q (w 0x14523897b0092 0x4de00f862b1562 0x307c13a83971d65 0x16455d86f5036e) (w 0x2a0403f805f09ea 0x39e488741b789ae 0x38ac1708a9f0d9a 0x71c0e48dc11876)) (q (w 0xfec0a183a9172a 0x278462f860f036e 0x18ac00585d1001e 0x190c4ce8005148e) (w 0x36c07a863b1526 0x4dc4de823f00f2 0x12456b8ab112f6 0x1b2c1f540db803e)))))) (q (q (q (q (q (w 0x2a7a07ac78f1576 0x370461d8e2b037e 0xea45ca81c70392 0x317c07a83fb0286) (w 0x3d600585d113c2 0x36a09bc1c91bd1 0x14523862b01ea 0x18ec5498643133a)) (q (w 0x2ac40248ad700f2 0x7e00f8ad9003e 0x17443158ed71bf9 0x2b5c4ce86491526) (w 0x7c0028a47005e 0x2a4c315808e8093 0x291c0178ad70c92 0x7c4ce8049000a))) (q (q (w 0x1e67888a248093 0x3ea206dc5d10bea 0xf0437182ed09e2 0x1e3c55d86cb057e) (w 0x291c56c83ef0556 0xafc44540f5800a 0x317c3c78abb0d96 0x291c56c83ef01ea)) (q (w 0x3ea441240f5800a 0x498437184f1080e 0x1b2c15f83c107d6 0x3740ae91b8836f) (w 0x34a42b840dd889a 0x2d6a0aec68d0ade 0x20fc14c8b750d26 0x1fc097907d18ae)))) (q (q (q (w 0x2cfc45581b4837f 0x71e39b9160836b 0x68c435833d17e1 0x71c3b0892d1216) (w 0x249c440841f0d26 0xdc42d1815d036a 0x299c562895315f2 0x1fc3228633025e)) (q (w 0xc43c9415d8df6 0x338c892844d2372 0x1c0ae8fd5016a 0x2b5c352862b0bfa) (w 0x63c23c822d005e 0x291c76581c504f2 0x1e00589bd000a 0x1c48980dd07f5))) (q (q (w 0x63c765822d0382 0x2b4431589bd08f2 0x291c024827901ea 0x2a4c4bd801f000a) (w 0x42540e340078016 0x20fc1b3875715de 0x432c85d907d037e 0x191431987370e6a)) (q (w 0x125c5c240b58df6 0x2c0188035040a 0x3767ff8886806b 0x432c000829b10be) (w 0x1fc0978735016a 0x1ebc1d940018df6 0x576482875b016b 0x4bc41f884316ea))))) (q (q (q (q (w 0x20640ae41a38df6 0x82c3ec8939126a 0x68c83e8bfd041a 0x57637d84fd025e) (w 0x2d6c2878b250d25 0x68e1af83670eb2 0x2dd448280b50eb9 0x1bec097883f1086)) (q (w 0x42ec14d80dc816b 0x68c05a907d02d2 0x5742c890cb10be 0x1bec00380018002) (w 0x3d45338ac500fe 0x25ec09786d915a2 0x2b5c54986450c66 0x7c0028a47005e))) (q (q (w 0x3bb43a582a0800f 0x1b2c06d80071502 0x12413c862b18ea 0x7c0028a4715b2) (w 0x1bec3c78000800f 0x4bc5338ac500fe 0x31d2000ca930c66 0x2a0405ac74b1fc2)) (q (w 0x23c4de853b0002 0x1c34a8697074a 0x2b4407a897b0c56 0x14523802f15ae) (w 0x40e2000cad9003e 0x3b5c2fa80b30fce 0x2a4c20a800b0ba2 0x2b5c315899d0c92)))) (q (q (q (w 0x291c00f87ed005e 0x3082003c001000a 0x1c059c00b07de 0x40028a47003e) (w 0x17e41d2400789fa 0x145238001000e 0x19242db4007803e 0xdc2e18a930d92)) (q (w 0x1fb40178ad70c56 0x3d60e28eca81bb 0x2ca4185871b0349 0x2ff46fa883f0396) (w 0x254c07a89bd0476 0x4bc0a68305131a 0x158c54991ab0d96 0x2c4bd87ed04f2))) (q (q (w 0x20fc59481a482bb 0xe5c4a9823b17fa 0x26f42de87190ef2 0x1b2c0ae8697074a) (w 0x158c549812f13ce 0x2a04003804904f2 0x25ec00087ed01ba 0x7c002862b148e)) (q (w 0x456c00f90510003 0x60008009000a 0x3b5c09f827b07f5 0x18ac54985d10bea) (w 0x1e0028a470002 0x18f44ce87050001 0x2ac40038005148e 0x52c153861a800f))))))) (q (q (q (q (q (q (w 0x1924549803704fe 0x291c000802f15ae 0x17442fa8007000a 0x2b5c31586491526) (w 0x1c0028a47005e 0x7e3f68606800f 0x400387051339 0x248a003c005148e)) (q (w 0x1c0c98313080a 0x6da000c0050002 0x26c17a400587de 0x12600289e6800f) (w 0x63c1c2837906c1 0xa52045c3ef0116 0x2acc25040dd8846 0x63c23c814b87ca))) (q (q (w 0x52a0aec00b07de 0x12a20a5c00b07de 0xd4c456871f0aee 0x120c93283930296) (w 0x269a0d1c00b0ba2 0x1046e084a90f96 0x350c15c82eb007a 0x317c04983ef0726)) (q (w 0x212201ec00b0346 0xf4250835307ba 0xe4c0d18c5f0126 0x2c241926507de) (w 0x1dd42e09020807b 0x22b438f84710ea2 0x2c1a984770922 0xae404982f28083)))) (q (q (q (w 0x12840a58d4318be 0x574142803d0082 0x30941c9848324ca 0x79201ec00b07de) (w 0x165c2d0886f1dce 0x30f433d868510a6 0x10e45da8e8d1256 0x2b140008a8115b2)) (q (w 0xa8c186800714ce 0xae41fd830b0036 0x35941f283a9074e 0xe4c0c781ad08f2) (w 0x26f2003c00b07de 0x2b5c12480071456 0x26740938ab1007a 0x57200dc04912f6))) (q (q (w 0x1241c9848324ca 0xa1404382e8807b 0xafc48e8c2505da 0xf4005839307de) (w 0x2b5a00dc0490036 0x2674093801b175a 0xf8a00dcab112f6 0xa8c62f8407057a)) (q (w 0x7ac41c8331172a 0x22b438f81f503ee 0xfbc61284a106a6 0xe4c241845124ca) (w 0xf6005801b0092 0x10633586590019 0x254c91185a11735 0x10dc43840879502))))) (q (q (q (q (w 0xa8c19840938852 0xea43b68407017e 0x220c1f283e10572 0x247c55d40bf87de) (w 0x1184591878f0e5a 0x211c0cc8163017e 0x1ad4211870d11da 0xe4c3448e1d15e6)) (q (w 0x22c4de823f07de 0x2b644a992230b42 0x317c80640bf9502 0xcc455d82a3057e) (w 0x1f1c05c878f0e5a 0xe4c00a846106a6 0x22c4de868907de 0x2a4a00ac00b15b2))) (q (q (w 0x5405f80a5198e 0x108c3448af50e1a 0x26f411f8ad91c3a 0x3aa05fc0010116) (w 0x209c049802301a2 0x488c2d08a2f2176 0x8fc5338ac51502 0x2a4c052812b12a6)) (q (w 0x20bc00a80bf025e 0x108c476870d108e 0x470e85f115ea 0x22c4de8689047e) (w 0x1394277401595b2 0x230404d84c90a6a 0xf400a8ad68047 0x2ac44bd80490036)))) (q (q (q (w 0x10340838e6c802b 0x123c84081a1066e 0x49c7b58a1703c6 0x2da200dc255085a) (w 0x1a74524837b1792 0x19b460881571faa 0x2b5a01ec00b04ba 0x5944de803d1426)) (q (w 0x47ac3fb88090206 0x226412a8a67158a 0x295c4718aef11da 0x291c5588ad11502) (w 0x11c03b8ad90002 0x95404390810342 0x2064429801b133a 0x295c4768899108e))) (q (q (w 0x291c5408ad10b3e 0x45628a671562 0x6ec40a83fa807b 0x13c4de8fc30882) (w 0x114037819f02d2 0x20248f58ad8809f 0xf4095811d009e 0x214c00d899d04aa)) (q (w 0x23b444c88471032 0x2a04568859f14ae 0x2b145338ab1148e 0x31bc549401b8002) (w 0x295c4718b290036 0x291c56880011502 0x3884358401b9562 0x225c47691eb1fea)))))) (q (q (q (q (q (w 0x458a01ec845108e 0x372c0418b2911c6 0x208440581710006 0x848444003808e) (w 0xc8f588911652 0xf40d08529008e 0x9547e0812f04aa 0x2ca48444003825e)) (q (w 0x4f2010c8e30d7a 0x9547fa86b71ade 0x2a4c0018ad8809f 0x2b4400d84fd001e) (w 0x299c56280010bfa 0x2ac44bd8015148e 0x1ac49198e928007 0x225c4768a171ed6))) (q (q (w 0x20fc422884716ea 0x213a00dc42d04aa 0x11c03b8837020e 0x2fa400d911f0342) (w 0x2b64093842d04aa 0x299c56280010bfa 0x25ec00a8a47133a 0x1ada023ca811562)) (q (w 0x225c47686b10646 0x20fc422884715de 0x22e60881348107 0x68419d81651005) (w 0x2264423848d0336 0x17c421587c711da 0x95417c846b0d12 0x19ec3428da68127)))) (q (q (q (w 0x30f42348465069e 0x1ed45f2892b18e6 0x26f40458ad7085e 0x2b1400080870126) (w 0x2a043a9825514ce 0x28bc21f8506817f 0x23b447288471832 0x254c9118fe50b42)) (q (w 0x299c2fe82070116 0x42ec0cf408b9502 0x1d1419d880310e2 0x1f1c4768899108e) (w 0x1a242f8842b084a 0x34612a82f908d6 0x22e3368dcd0115 0x26f4045811915ad))) (q (q (w 0x46c095811d01a2 0x299c5628001017e 0x2a043a98ab1148e 0x12dc500408b95b2) (w 0x263403480bb14da 0x97416088231c0e 0x24c4de818f050e 0x418c0438ad715b2)) (q (w 0x40458a93025e 0x2ac4523825514ce 0xc0238a810ea6 0x2a4a023c97b002a) (w 0x291c00080a5200e 0x273409b408b824e 0x317c203860b0286 0x26742e880231bfe))))) (q (q (q (q (w 0x481a011c00b0116 0x13a429e8e2105f6 0x179435886b71ad6 0x225c476830f08de) (w 0x21144238b751652 0x24e0978255107e 0x22641a78e21240d 0x1adc466859d01d2)) (q (w 0x20dc0108dcb0d62 0x14a40d0806b00e6 0x81c60881bd0126 0x299c56280010bfa) (w 0x4bc27e875304aa 0x26f2010d06315ae 0x2b64010806b9f82 0x40118a93025e))) (q (q (w 0x22c4ce8a4704aa 0x2ac44bd8003008e 0x204c5404003802a 0x924093800f002b) (w 0x2ac44bd8001133a 0x29c2010cad10006 0x167c03f80151baa 0xd02011ca810df6)) (q (w 0x2ec7de87b70aa6 0x34c23a81ef0f42 0x254c08481131b46 0x8c411f8253137a) (w 0x4228866d0046 0x2c0018ab112f6 0x50425f90c88047 0x21ac5778c1920da)))) (q (q (w 0x238c4728429075e 0x29c461e812b11da 0x1fc562801518e2 0x11e54086fb0b3e) (w 0x3c406c8bb70a71 0x2a7a039c00b08ea 0x46c34e869b095e 0x2eac06b8fd501fa)) (q (w 0x108c634844d0f06 0x63c23c8073094a 0x8fc12989bd12a6 0x2b5c3f780470462) (w 0x2b4400180010046 0x25ec55880210bbe 0x10c00f0016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118205553811509),(1,74961665925809521532772392),(2,1080990918591914024),(3,22655962911100324574863707896880645647163610865684),(4,2040039),(5,163),(6,14631420108),(7,136353737678968),(8,64987585124560023427915816),(9,119860593524871),(10,41210124648392887556080891576430305300),(11,139103322218702),(12,1139532216055480348),(13,382498484063743524635001208446674190704665),(14,3579051189256885346329),(15,8892344071654615523481),(16,5030631860632250205414632492826677),(18,1315075283132653581),(20,20771641885507840472476410611734143001),(21,9335174030110163902505),(22,139102583947390),(23,16980385985),(26,349848659115711044974590940869316781875333),(27,123709488275657),(28,344404972012520439876437936699615713075241),(29,116561655931021),(30,382498484205742676293128374621284046643232),(31,76472860080309007312625748),(32,121510330744989),(36,9150666042680959500328),(37,8302039254097997062264),(39,479136350120297424656264737152709901410329),(40,15680799877894595280944),(41,7674638256168252833927),(42,118211795296391),(45,7600927857560291246223),(46,126455045546025),(48,8855477608954727702660),(49,4685796232026425168583138523496488),(50,1013428127953821849),(51,9335137992516717682845),(53,5030428809145850873547700125827092),(56,7416298266895443984529),(57,594275601278117447962775961745),(58,10330415394599735599109),(60,72543740499637509490450581),(61,2292184663456489126837916851707921),(64,8302034753246612103313),(65,695760084589329389408634708000),(67,5030532801247085578852962087936020),(68,999917328266305673),(69,5030634333791729078592471786823705),(71,1013432526470570197),(73,25669038755408203814667822373368669600905861210129),(74,532378297340395715772730220597),(75,84122438541352),(77,110510113595432),(78,7932820613957417893928),(79,5030594722128839932375007329001525),(80,1139516816717905992),(81,110511187370024),(82,16174981321),(83,7379346223155702169641),(84,7379382251952721133609),(89,1085491218207711272),(90,74962256221649572488798328),(96,2821381867769565433869902056682599522818465912),(98,2821381867769666858300039130618044708221886517),(99,76472491095887937220558993),(100,130302598054029),(101,1393961290185095814482701465898801829138128921),(102,12706374327609604961994763817218399500198268474527515467382809),(103,389300641935207681905832873525591345864708),(109,8855437075458570231965),(110,1139543210366345277),(111,4503234731599910820776388678795406),(112,571993285661066193087746924678),(115,136897520074816),(118,25579100024265213664171418871622305717694104805396),(121,589390163151597349977310011418315700977670),(122,8191340775255888355485),(123,138555176222816),(125,549711876295846971189100781715),(130,4132561606655657492524),(133,8301863579623441440808),(134,109414159106183),(135,16107118704),(136,566248636051998242322247214104268205400084),(137,544757999522153730336105742449),(138,16107708528),(139,1135023662786420829),(143,122416283436329225825755142),(144,11363757328498583478292),(146,119860593467525),(148,8855428064410688790662),(150,4612100396326914007069),(152,22655672986440319593175471943100393820926055055480),(156,118207298977924),(162,1139505824017817640),(166,77380144799411770893017245),(167,614086269680437693014841958465),(168,2821381865111109442284956966967630438811050037),(169,84627943648315083336130577),(170,13909408028264029921305),(172,633901773564549400448321781800),(173,954848893111279669),(175,7822122130718134927413),(176,34714767393885434938667962935482419152891448508460),(179,626470505592003451394198839446),(181,139104127500494),(182,11073994836),(183,9335137992517187502295),(185,2398346968101550194705),(187,41210631963679455655960758338575376404),(188,14295834777),(194,968361341596369043),(198,337600155543030895770806021511273152684073),(202,54502810489672950186440450513119158293),(210,12544848943885073162265),(212,3568292112821534112499934936021202642653323305),(214,968380033428152360),(217,2039848),(218,70620065061555931141512658512138018824),(230,968376734893375635),(231,1153060607929049303),(232,10201538584),(234,616566985277756420949460262953),(235,7637744768020833730696),(238,1892404),(239,77379997225455333127299232),(243,62642404865037224442543075635033792537),(244,549710364954001411232165445767),(247,5132063712970648111025545972686968),(248,76473450389646657709121681),(249,23112760260769110903193920860217583665264911196213),(252,66800826099900788803485832),(254,76473450434699699970179112),(255,596753597419666449476697071751),(256,93096438650216102452699165),(257,7159948101264211158555420273057800),(263,999917328065093785),(264,614076595801589187452196003871),(265,112713432350856),(266,16711942240),(269,626462646762442639375003230248),(270,9445872506201548628125),(272,38387564173814435047350303),(273,5132063720829440823399707673821224),(279,9187491979584223830173),(282,828750302635278469),(305,633901773380108981305433366678),(310,77380144799407923139190943),(311,123709689569425),(317,968391030826279047),(321,1753209),(323,120410952949910),(325,4612122914324513988633),(326,1040449724912705683),(328,2292140091871939281655592816713753),(329,102768029805239286377127961),(335,1315075283132653572),(337,95118829854760),(338,11611185192),(340,1697925782552420377),(341,11074052136),(342,1121520016971981000),(343,104090618399819919305824716306632211053750951250086076181299535892),(344,122060220711059),(345,774709854475821097),(347,131956899242185),(349,12706374327609513618145153725793244009481118845899930958471208),(351,15503515688),(352,8892299031258013606033),(355,23112760238990208551205796322302074509339121852441),(357,1035923583015108649),(358,9150449853403419287593),(360,981901830580838533),(364,5132046386646207308120768803741849),(367,446468079780808867878734050117595882135570),(368,74962293187201911955824760),(369,1878051627853062169),(373,6789194543930004275240),(376,828753601908244520),(378,828759099466383400),(379,8892371093251775733800),(380,4685909879624235917343),(382,38085074311363110877102110),(386,77380144799411771899355281),(388,707149264204210309),(389,102266259734690),(392,1040455223410811033),(394,51180409794958506420517256488817229877),(396,185596186755329460635872858873580456495812393979674656),(397,8855477605106101403780),(403,633893309312767016789217656989),(404,1017921276784058409),(407,1387155418836803613),(412,74961518351890469444583448),(416,1139540462862303411),(417,64987585124560023898038325),(418,76473413595251995743330449),(419,7084346957107567919145),(422,8486470648991214256169),(423,15975173130948329078804),(425,106115691282594),(427,76473450461713600414711965),(436,3122269042073628697510251163484095463016357913),(443,277330607695589446404865884176),(444,106114751782952),(449,1085469776657268881),(450,106114751766568),(451,97318390079528),(452,38458527424158211045831335391512132834218817601561),(454,72846488364282292471103628),(456,72845602952094701589995560),(457,132504104607784),(458,132503030603816),(460,8855301943827497320489),(463,8855301951524279926928),(465,12544200348021551439909),(466,9150598493086072537208),(469,9335137989766125912128),(477,968391031698727045),(478,118211795296389),(479,15034138720),(481,5111711971772292256281481385705525),(483,15973802024),(486,4612194975767178092576),(487,20771641868173959839391464044267569183),(488,68010194889077214766309509),(491,8458527444099114428100972563103797),(493,29319845655362830996938769),(495,15385147560759206092853),(501,127008761372807),(502,118211392823431),(503,12953526312),(506,12416393256),(509,80273342496888),(510,16711139392),(511,262466260059102798556430442500),(512,8892402610751847833745),(515,9798992004),(516,959350843269857414),(517,4361238031037259339522879969820697),(520,12885893184),(524,981889732597473426),(525,72544072541014889048604785),(528,6051095052863760932889),(531,72544072541028086879649945),(537,1153060608667312316),(541,77380144799411770892738717),(542,876630),(544,117108659953811),(547,2576106207839370768051042945015828),(553,64078898173705923850674229),(554,1085494518219399334),(557,87421308928086),(558,1135012671898640437),(559,9298010295745312423989),(567,11363577191111498047513),(569,905303799182205054),(570,477898356109135971996419629198),(585,69823399088004176815374468),(588,8523395679379462021252),(589,8993669139),(590,1153045213423575185),(597,522459663867091640850098307217),(601,950348591616016516),(602,2535600813381616226192846766907424),(625,12027736550504854511622),(635,963883583378350214),(636,29963459969165131072445186413860711061234400370761),(640,1004420928095117408),(646,72846304036467986224300167),(649,1067465825119158408),(651,7379589433477626142761),(653,968380035508781209),(659,596756619734251518143509209129),(660,10330559516384881221654),(664,626459623230327427493937692812),(665,7674624745369370665000),(672,33853944704252141176717328),(675,1639371844329447468),(682,67103463518287554891948182),(685,1117019159009239113),(689,9445818456958974992544),(691,3394583744670089814024),(694,132505447014564),(698,72846267147477943760134197),(701,1080990918591979666),(702,96718677764131257546350633),(717,20771641885507841357924629749487099929),(733,7564070381167729320071),(743,2039895),(749,38085258954455229361668140),(750,968387732828315801),(758,968378385436033177),(759,314474552489378214395135647773),(760,12987079838376688607257),(764,1085491219013312552),(779,15385147559110341468186),(780,132506654711848),(783,8265109732204750291094),(784,711654513232584737),(787,1080990918591979673),(788,633901469562022391738554089622),(810,1080987620459790493),(820,1139542661952872654),(825,9150296712871999447073),(826,15436333086),(828,3394583733124747919368),(830,66498484090637877402304657),(832,16711352344),(833,9150287705672744706081),(841,1387177408666705940),(844,15436283928),(847,8892235973166648926343),(860,77380107905922524633079953),(872,98416559464488),(877,991284),(878,1013429776416292997),(879,4464440867097980248089),(885,109959283499049),(896,33853944744784538091667500),(898,118210453282969),(901,9335115471768526487716),(903,8892253987565024190600),(905,1639371844329504812),(906,1639378441399296044),(915,118211794952263),(917,7231862353554964619397),(928,9335034404227595763913),(933,1080995316638531785),(935,131957436039342),(936,131407076245678),(946,314474553079813667132507963450),(948,8892371081157416312985),(949,36557989103176568615828316027817656455),(950,869295894830612630),(955,9445818460257039810735),(973,36574175444402937182822425),(974,123709488275615),(980,1711473419906539573),(992,9482765988851342614706),(994,15503720512),(995,38387453493361539474243616),(1010,1139542661952815261),(1012,7379382258549992243241),(1020,7010591498312264892562),(1021,127008023158919),(1022,9335137995815655211208),(1023,980482667179540403122501918786),(1026,2039961),(1027,1751958533056086060),(1028,1823994134176776196),(1030,1085487370789789860),(1031,16912449657),(1034,127007888285736),(1036,3547445),(1044,7932928701998010933380),(1045,3350797),(1047,3547409),(1049,10330559509787811454981),(1050,122060220833942),(1051,25994340227052891329839108),(1056,235299515310100),(1058,3514649),(1059,3547417),(1062,3416349),(1064,3514653),(1065,3547421),(1066,3383583),(1068,3318049),(1069,3252517),(1074,8302025743298712887456),(1077,3547433),(1080,1783483730447679532),(1081,15436030054),(1082,1819512527466643500),(1084,864776898751209525),(1086,4612122919273994256444),(1087,118211795402847),(1090,66196547783641049131622548),(1100,3547457),(1103,8523395679382683246727),(1108,34155733486817281222803473),(1109,3481929),(1112,14942340130748496445506),(1113,1860038329325281306),(1114,29319845709414272392757277),(1117,12885737536),(1119,871608923411475771952847912968),(1120,959379983817744517),(1122,8892159396029125402664),(1123,126457260597391),(1125,8486470664937689759878),(1127,1139523419156750481),(1128,4665481634772789365172564762230837),(1130,1013428127551529122),(1131,13577884612119143186529),(1134,136902620471368),(1135,1040449724912705576),(1140,68725181423645),(1146,7416311779893550694533),(1148,132504910110856),(1150,8855405539813737365657),(1151,72543482182161283459309664),(1153,8523364120095532040232),(1154,3481969),(1155,828753600968720424),(1156,1349348909755331459756506900521918566605463572),(1165,1387177410411536413),(1168,9298059812248247607377),(1170,136899399245848),(1175,8892371098750474723463),(1183,169335864131637),(1189,15503769640),(1198,240188780772654411993527296020),(1199,563000534513197081),(1200,136903425777748),(1202,1139543212379062356),(1203,548888),(1204,229253879193653),(1214,1085494518957334568),(1219,9150287690829337894965),(1222,1117012568181407864),(1233,9445818456959444263057),(1234,968361891083649064),(1236,1139537164662259740),(1238,1013398437380734992),(1249,1139534415213011092),(1250,1085491218744549509),(1251,633901773564549396049872617512),(1255,3136239255646682480669),(1258,64382863942353167926222901),(1260,1135011021691519029),(1264,990910129816969349),(1266,7416460413524660895889),(1267,16644882552),(1272,127008022667304),(1274,16980582625),(1275,29233155155864110894540176063082547909818365239321),(1277,1085491219885859022),(1279,8523409190180961697925),(1286,968382232652865668),(1290,1961824790849314816428766324909047820846989461469761052692),(1292,164715443085320565996407994941129705594900),(1294,58491711169031809867253138237641973785),(1295,8523409191831168762060),(1296,1040449725516685447),(1298,1080981019094589574),(1300,1265562078530674713),(1304,37783396443433098956677168),(1305,37782510914149167978160176),(1306,77378373745326614956474513),(1314,1080944184649654312),(1321,1387177408263856153),(1323,106389641527147772022104089),(1324,118211795427461),(1326,954848892909838389),(1327,14228070484),(1330,8855477608954728194201),(1332,1116972980930379896),(1338,864795044049289269),(1342,71946919700934206938922365670058623001),(1351,8264825944947502260245),(1356,8855121764102300934165),(1357,16711860310),(1362,954848891366023261),(1365,707149264137011326),(1376,1085494518219284520),(1383,10330505465492771381255),(1385,1139537709519003701),(1390,5756068781163868618805),(1392,594271973283083419918869364882),(1393,6383316631413488566420),(1399,3416445),(1402,4612172460519766851616),(1403,968380033495408775),(1405,14362329209),(1410,113260906021007),(1411,3383679),(1412,1013428127551529110),(1415,4612122919271846354961),(1418,12544348973407935045657),(1420,206716306792489),(1421,176475173322772),(1428,3416405),(1432,127008023060646),(1433,3514721),(1435,9297843628468399939605),(1441,1040449725517078678),(1442,563009332753899549),(1444,131406069620886),(1452,1004420928699408543),(1455,569517405582612531626422485140),(1456,7933005284632488460420),(1457,120960709206164),(1459,16644751480),(1462,1139527817807241364),(1463,62870636653085369849487502),(1465,2039860),(1466,3416373),(1469,2793781),(1470,382843355278901268),(1472,229252201357332),(1473,131955824976004),(1475,3514709),(1479,1013428126947205273),(1480,1139543212849635536),(1482,118207835963539),(1483,57429880105953286979477646),(1485,29319845686869884097691656),(1489,10330505473189151449105),(1492,11806479192864883712025),(1493,563000534983155732),(1495,563003283292266521),(1496,36572699452641923228180500),(1497,4612100382582011887636),(1498,1711436584387518493),(1499,1080985420899664029),(1500,1040449725382860933),(1501,1153054009516753060),(1504,34154552751087973879250964),(1506,176475643224084),(1507,7416311777694326096017),(1508,1139514621251829917),(1509,84632629477127711229132808),(1510,118211795386501),(1514,113260906135695),(1518,89464347903039054343880729),(1519,120960574496901),(1520,911223011752229737491532685329),(1521,3121473),(1522,4612100385331395133472),(1524,4685909879623765975069),(1525,127005942472854),(1526,1013416027151532104),(1528,89464679944432381115809817),(1530,633900261816934025358023565432),(1534,693321382779867144933582512148),(1535,74961702855364405498650744),(1539,671105070129446965),(1540,66498779337604652276875317),(1544,1139531116677685405),(1548,3449161),(1549,2892105),(1553,4686035998006323879967),(1555,59543433953165718772588552),(1562,968354193227153432),(1566,4612122918174146920480),(1567,1139534415213011094),(1569,1080990918592020681),(1571,118210788761747),(1572,139103389196489),(1573,72544072590566583067730086),(1574,14430027923),(1575,18135842811238431282331656),(1577,2629913),(1580,9445746393866841890961),(1581,12987079838376688607261),(1582,124259512541371),(1583,1117010915222388856),(1584,7933005263191407755399),(1585,2040001),(1588,869298643609600157),(1589,869296994543485073),(1592,12987016787981905764384),(1593,4612122919274463854624),(1594,136354877923448),(1595,27808429941757935089778696),(1600,3514697),(1606,126458199482470),(1608,4612100396326712680473),(1609,58033088484009311853781017),(1611,68010010390135472353722500),(1612,563000535318700052),(1616,549697972062271710891632468118),(1618,14227923028),(1626,115458788352121),(1627,99136086609449551411879961),(1629,1387155418031357977),(1630,1878069767647240212),(1634,229254349103124),(1635,3579091739247865233428),(1638,279807093712985204193264795680),(1647,11806208974137992618001),(1648,9445746393866707402911),(1649,8301967182756440096913),(1650,9150598491986426708088),(1651,1139548159443697837),(1652,990911779084845262),(1653,93095995991450509312958484),(1656,154487558414356),(1659,9445818456958974943392),(1662,8707854109071897624645),(1663,123314603042287727034376258),(1666,1035937873579024425),(1667,9335174030109628235964),(1673,139104396042404),(1675,124257968726189),(1678,138552827412601),(1679,1080943083862237225),(1680,67101729398243836627697809),(1682,84122774044758),(1683,8486470664937689784454),(1685,138003139313814),(1693,1085491218744918152),(1694,6494006103054195196039),(1695,1139534415078768788),(1703,4464580475937247068192),(1704,1080973869852729385),(1706,896314743211597958),(1707,11806425149670160670752),(1708,1080990367828746281),(1711,9150454357554480742416),(1714,968380035106226335),(1716,12987079838376621506589),(1717,12987079838376621940768),(1718,106115690905630),(1719,12986944727088862855199),(1720,10330559504839942021139),(1722,13577880060690558484528),(1723,1013430327111753878),(1727,1139527817807634633),(1729,9150589481488032718968),(1732,62871559003799854209179781),(1733,186931808477204),(1737,10330505466592283009046),(1739,968379483134885918),(1741,12987070831176964505632),(1743,5030552625516973389041000359534712),(1744,74961555258889419034435704),(1748,1040453574143418569),(1749,549710363109187388973622886534),(1750,1135025313731870844),(1754,8302025743298309906577),(1764,1139543211977023664),(1767,1040449725718405270),(1771,4464580475937112850464),(1772,968378385436033183),(1773,89464975092337560468619289),(1774,123709756727446),(1775,118203875909655),(1776,869292043318198288),(1778,76170591758968490734878868),(1780,8043748802220925706402),(1783,1589788262325731336),(1786,132506655146159),(1787,257520848090887012944982867976),(1790,9150584977888807780472),(1791,118211594494087),(1792,1085498366040055973),(1795,9335169515514481582200),(1796,76473265944715673285705885),(1798,77380144655278989489987729),(1800,1040449725382860936),(1801,9150670547930928717944),(1803,1134993975838253151),(1806,38388006895682649101434911),(1812,12987070831177568526368),(1813,1085473625552068770),(1817,1040449725516660871),(1818,10330415389101976133654),(1822,1040453574143320214),(1823,968389382498754719),(1826,923348437818286213),(1828,122060220735623),(1829,8523395679379461947524),(1832,72845455265533977341075596),(1833,571994796929120273702052946068),(1838,9335178530961348853917),(1840,999920077985456290),(1848,12987016787982040137801),(1851,12986944728737324933137),(1858,1013428127752511641),(1861,122060220809369),(1863,4464621025928227135520),(1866,1878069769794920477),(1869,968382783885197465),(1870,7785431311701242953865),(1871,34156139369260889183625233),(1872,1711436585461522509),(1874,13577312602188096593959),(1877,279807698175895011507852148768),(1878,4503205020737253030085446568378502),(1879,571986635831251618766458634385),(1880,76473450380641657678979229),(1883,69823768085953089964859545),(1884,15839584420),(1886,15839584452),(1888,118211795796118),(1889,1085494518890553545),(1892,120960709206212),(1893,8191322748760469250202),(1896,9445818463006959935664),(1900,1022430378534166662),(1901,122060220711065),(1902,10330613559580208341014),(1904,1589824000480419869),(1906,1387144422915022873),(1908,1085494518957596873),(1909,8301958157964865118341),(1918,66497856775238581711192197),(1920,118211594543254),(1921,9445818463005617553553),(1922,117112082899092),(1926,123709353992340),(1929,1013428127551135879),(1931,122060220833927),(1934,16712081633),(1940,9335061429123893952540),(1941,8523364153085176357026),(1942,1139528917520589001),(1944,1139527817807241369),(1945,1139528917520195737),(1948,968386633316499591),(1950,138003609215111),(1951,11806488200064943775769),(1955,15503753380),(1959,1040455223679312073),(1968,16980582641),(1979,120960709206217),(1980,97867676172351),(1981,122060489285782),(1982,2031683),(1992,9445746396066402181280),(1994,887310291930628229),(1997,27918278760),(1998,1139548160517439581),(2000,32040297616812779986280454),(2005,11806425149670160539665),(2011,206716307120201),(2013,10330469437794794242065),(2014,968380034703474847),(2016,38386973855492673059938324),(2020,7932829618957179732100),(2026,67103315863271821324558481),(2029,1531292599292960788),(2032,130857387614409),(2034,12986944727637813633041),(2037,1080990919329956006),(2038,1585320401457225760),(2042,12987016787981436035104),(2048,9150292209824074612856),(2049,1008928926910234782),(2052,2515281262251981731506388558430236),(2059,1040429382202810518),(2060,8302025743298712567953),(2063,14899929235),(2068,1884281),(2070,954848886466486293),(2073,8191322730618124664967),(2074,968389931314954393),(2075,122060220833945),(2081,1067476821644779680),(2082,990909029500002437),(2084,10330316306611035054088),(2088,16711950529),(2093,1139534415213011140),(2094,1139534415213011077),(2097,4612122914324849532953),(2108,1878047777884643353),(2110,84627943648308485461057558),(2118,8302034753246343700625),(2119,11806425149670295044137),(2121,89464347812963213304201221),(2133,1062960026334036105),(2134,8892402629996791210129),(2135,954875284611965065),(2136,3568263527607189246879915393821370851401130001),(2141,14647012049144898576388),(2144,869295895099048086),(2147,869282699281612948),(2168,14905446628856040955950),(2172,111225344855152480013901863),(2180,8523382168584002486419),(2186,11806208974137992667153),(2188,1013429776952729726),(2193,9150598491985956544632),(2194,9150598490336890331256),(2196,9335137992517052792977),(2200,4464440851152645595156),(2203,1013431426018943123),(2208,132504910110884),(2210,12987070831176427577376),(2216,436895897461628957),(2217,42540427911501233245253872567243161745),(2222,126458870620256),(2226,34154847921514998585786385),(2229,36573585040478146920652820),(2231,981901830849675412),(2232,1878047778220187677),(2238,9335169517714511872120),(2240,72846303802253867834663062),(2241,702630816807034901),(2247,10330613552982870097937),(2249,15502729255),(2259,999917328870719647),(2260,131402243891334),(2261,132506655056079),(2271,1139540462795194525),(2272,62569327476838052316414088),(2277,1040432680536367254),(2282,954878033323925636),(2283,124807321944214),(2291,38388006873149807557607455),(2292,1157564208629399648),(2293,1000352270494138392211066626080),(2295,67103020796430335752716433),(2299,8191322759755786788996),(2304,89464347903048400192700433),(2305,119861063303365),(2306,36573843402994766265679897),(2317,8523265057948509159574),(2319,139102919499972),(2320,9335137974920974426265),(2321,9150485859658302169097),(2325,8892339564757392293904),(2330,9335020892328396341407),(2334,13422764104),(2337,15089733919008555704326),(2341,1080973870188404841),(2348,12987079838376689000521),(2349,1040435979473903751),(2352,118209849376915),(2353,15033376864),(2354,1157564208629350464),(2356,1040449725517078681),(2360,4612172460519162552345),(2364,122060220833990),(2369,991339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2543340 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x782011c2e31525 0x41c46680b110a6 0x33fc41b85e71056 0x3fd46b486b700da) (w 0x238c41985290342 0x7421a8023107e 0x2a4c124812f1152 0x17f40008ac514ce)) (q (w 0x8c7708c5a8047 0x2b4456c8a930002 0x233c0f740239562 0x54035804792a6) (w 0x4549812f1152 0x8c4ce8ab115a2 0x25ec0018a470042 0x32dc6ef86ac80db))) (q (q (w 0x20fc45388e320fa 0x13c40b540b18b3e 0x2a0466280b0817f 0x8fc4de804701a3) (w 0x2a4c09788a900da 0x26745588ad10002 0xc52380210046 0x4bc068404792f6)) (q (w 0x25ec54980030002 0x3f84165406d9562 0x364069874f1f7a 0x31ac23a837f074e) (w 0x9d40c78479094a 0x8fc7e040d18016 0x108c03680d1137a 0x11c56b87ef0516)))) (q (q (q (w 0x4bc454895315b2 0x2ac456880011526 0x291c0108023133a 0x80a010c97b0006) (w 0x5403f8a570df6 0x561b782551502 0xc5688021001e 0x8e000897b1562)) (q (w 0xe62023c42d0521 0x8b407f80b906aa 0x3642d7858b2382 0x9744c68d831bd2) (w 0x1a44678c110016 0x33c429481a102c6 0x22a44a980150906 0x954023899d025e))) (q (q (w 0x2b5c001800115a2 0x25ec0118a9320c6 0x285200acab10042 0x23b444c88471032) (w 0x4bc00a89bd009e 0x2b4401080231526 0x25ec5338ac50002 0x454a00ac0031562)) (q (w 0x26f45238269031e 0x2b5c2f8801b24ca 0x211c65e88ed15b2 0x25740d08677107e) (w 0x4540808700fe 0x540018a67158a 0x25ec0938ab10492 0x6e4ce800f0016))))) (q (q (q (q (w 0x26f456c823f088d 0x1c02010c00b1d62 0x23b409087b1228a 0x20fc4238b7515de) (w 0x25740d0867b0d0a 0x11e4706402380fe 0x360c33581fe80db 0x11e41dd83fb03d2)) (q (w 0x174422082c1031e 0x45d5408784be 0x21e043895281a3 0x2b6401180d784a6) (w 0x8456b875314ce 0xc00a801b1502 0x3a6000897b1562 0x26f411f802315b1))) (q (q (w 0x2a040108ad701d2 0x2ac44bd8a670002 0x6c00a87530006 0x38fc46084068043) (w 0x8e2e884411bfe 0x86523800f0041 0x1adc2c781a915b1 0x2114423889711da)) (q (w 0x2a0403f895d0342 0x9545338ac50002 0x2ac44bd8021001e 0x160c30740218006) (w 0x19ac6c1800d045a 0x23942118389110a 0x174400086b7187a 0x63c22082071502)))) (q (q (q (w 0x3a42d0808681d3 0x97c540811b08f2 0x2c5238eb115ae 0xeaa043ca4701ae) (w 0x141a06bc66d08a2 0x14842cb878f09c6 0x23cc45285470e26 0x364c0b490bb2486)) (q (w 0x239421b88471832 0x17c470e8af511da 0x8fc03f812b0d12 0x26f406b8ad715b2) (w 0x42fe8a81010e 0x21e523875314ce 0x35e11f8def0be1 0x3e558800f010d))) (q (q (w 0x1ac435b92590351 0x11041c4889311ca 0x2b14000866d15b2 0x81c540825514ce) (w 0x163c44c81a8810f 0x1ed461e8c731256 0x2b5c56c80e9885e 0x299c5628001010e)) (q (w 0x3ca043ca8104aa 0x17c406b88ed02d2 0x26f456c80d784aa 0x4540807f010e) (w 0x26f2043ca67158a 0x2b6456b80231846 0x474007808716da 0x174400d80210236)))))) (q (q (q (q (q (w 0x540018ab112f6 0x6e6788bfc801f 0x21e1248021825e 0x404380dd0039) (w 0x2ac44748ad7148e 0x3c549800312f6 0x120c04540dd802a 0xc000808701ba)) (q (w 0x3c5498ab1002a 0x1144036408792f6 0xc2a045ca4724ca 0x7ec01981c3071a) (w 0x14c72887e90152 0x1c3c2e080bb0e32 0x32019c00b072e 0x37616080a9850e))) (q (q (w 0x33c483e81630066 0x22c56b828b0846 0x8fc12989bd12a6 0x454080210462) (w 0x4bc55880150006 0x26744bd800f1526 0x59a019ca47010e 0x1c02045c479031e)) (q (w 0x1adc6b5853d0d0a 0x23b42f287b11c52 0x20fc4238b2915de 0x4046c4813081d7) (w 0x1a42e383970e1e 0x463c0d0816312a6 0x2c12f812f0a52 0x1d4c533800101d6)))) (q (q (q (w 0xa2c21b8ad9025e 0xddc19b87d881d7 0xacc20082d70e5a 0x450415a8069052e) (w 0x19dc6c18fbd0e1e 0x218c4988ecb0752 0x25ec562800105c6 0x97c6c48ad90ea6)) (q (w 0x291c1cb8d9f0382 0x3ac12989530b8e 0x2b5c1458429086e 0x2ac400a80030116) (w 0x26744bd800f1526 0xce0198a47010e 0x22e2f882e311c5 0x401989bd15b2))) (q (q (w 0x25ec0078a931562 0x8612a80208067 0x3061608e070181 0x3ae0b9895303e2) (w 0x3c609780011989 0x20fc8c780c112a5 0x401080eb0846 0x3c4097906315ae)) (q (w 0xcc12a8ad900d6 0x2a4c0978087133a 0x25ec0008015001e 0x342001c0031562) (w 0x3e21c897b024e 0x2674001802f15ae 0x339489286c8802b 0x861408c591f22))))) (q (q (q (q (w 0xc330808f01b5 0x488c8244015802a 0x124523403392a6 0x1ae0008a288093) (w 0x469c3c2805d07cd 0x7a4070405d918e 0x309c68b4087845a 0xd246af8ca10b46)) (q (w 0x3b2c0e18479045a 0x6d2060c00b0d96 0x179c46489051aea 0x34637d83710b46) (w 0x448c1fd80350201 0x3f5405c80d3224a 0x1294068895319c6 0x71402e86cb0182))) (q (q (w 0x11e4765822d0382 0x9e454086fb0d2e 0x22cc3b240358016 0x2c1c49487d90f62) (w 0x8242f388c3170e 0xd44de820d0416 0x1ac5fe907d02c6 0x2674568807f14ce)) (q (w 0x2eac214842311d2 0x44bd812f1502 0xbc56b80151526 0x291c0248ad90006) (w 0x2c246ee800c802b 0x126005830a806b 0x31a2035c00b1791 0x2c51a40c18016)))) (q (q (q (w 0x34e00584b281a3 0x37a206dc00b1c55 0x2c72540e18016 0x3c60058e0881d7) (w 0xd4a079c00b1d6d 0x2c8c040ff8016 0x40e0058d208203 0x486a083c00b2441)) (q (w 0x2c46a41098016 0x4ae0058a0c8233 0x1262098c00b1fa9 0x2c88441358016) (w 0x4f600591f6826f 0x3f220a0c00b1d39 0x2c73041438016 0x55e0058f2a8297))) (q (q (w 0x48d20aec00b0705 0x2c25541658016 0x5ae0058c9682cf 0x2d820b8c00b0c51) (w 0x2c03141998016 0x68e00588fe80c7 0x1daa0dbc00b064d 0x23a4549400b8016)) (q (w 0x407c2bd8c748377 0x1a5405a41bd95b2 0xc05acad9037a 0x257c4ce4015802a) (w 0x291c0178ad70002 0xbd20dec97b0006 0x1de20dfc2ab077a 0x5c41d286bb0e42))))))) (q (q (q (q (q (q (w 0x158c0df8c5f1bfa 0xbc1c987ed0ba2 0x291c00a80b307de 0x2ffc04741bf8006) (w 0x3f48d490ac8383 0xcac19681c380a6 0x344253847901fe 0x3463f685c90502)) (q (w 0xc9436b90af05e9 0x58c0b883910e36 0xe4c3f685f918ee 0x6fc54980b307de) (w 0x488c01781270002 0xfbc0688953048a 0x54059899d0726 0x2ce4bd8003148e))) (q (q (w 0x2a4c0178b4515ad 0x9e44ce870d006e 0x1fb41c98ed103be 0x291c00a80b30b86) (w 0x1a2c06740b38006 0x2bc082870108da 0x1a4c3dc81b9015a 0x21540f181e50242)) (q (w 0x20f44268b7515de 0x10e40938197107e 0x58c0e08834815b 0x299c5628001015a) (w 0x1fc3a9802f15ae 0x9b44de897b0166 0x267401089530462 0x543f6856304f2)))) (q (q (q (w 0x2a0456c8003148e 0x341928bba8043 0x2764209861d0092 0x1b43628ce30452) (w 0x17241cb869708f2 0x8c41198953137a 0x41f45fe8ba302c6 0x40ec8cc5107e)) (q (w 0x291c00a87ed005e 0x84549812f0006 0x1b6059897b1502 0x8b44c691ab00b9) (w 0x11e40c780f50876 0x2cc00a87ed0d2e 0x291c036899d04f2 0x33c401940ad8006))) (q (q (w 0x2a4c097800101ca 0x2b44de897b0042 0xce8d58c748043 0x9e438c80bb0385) (w 0x448a057c3970b92 0x2bc1d283050066 0x543f6802112a6 0x1b44ce8003148e)) (q (w 0x2fd2010cad9015a 0x1fb401081bd04f2 0x560018a47002a 0x270c82e8add187d) (w 0xecc5bd811e8043 0x2b64662889123d6 0x331441f81a100de 0x2b1400080211526))))) (q (q (q (q (w 0x2b44540800314ce 0x10b44bd81270d06 0x2eca010c015133a 0x1034438885b004a) (w 0x7945d4848b06c6 0xf34428889103c6 0x8456b88411702 0x1a0c5688ac50002)) (q (w 0x2674216897b024e 0x23c03c4021802a 0x199c54985d11386 0x1a5c09840258006) (w 0x4444a989bd028a 0x2b140008cc522ca 0x4bc00a800314ce 0x1ec4a9403392f6))) (q (q (w 0x2aec2ad82bb0e5e 0x2a044bd8697019a 0x177c00180210cce 0x2c6a036cad1002a) (w 0x202442e91eb053e 0x6846b8806f00ee 0x26f4678842b025e 0x2b14000803300da)) (q (w 0x4bc568801514ce 0x2a04010802512f6 0x9456c806d0ce6 0x2a4a019c021002a) (w 0x4604406d9922 0x19842e88015085e 0x2b5c03cc06d0006 0x4010803300f7)))) (q (q (q (w 0x5ba010c97b002a 0x254a019c65f011e 0x16c40a98779072a 0x56483c917d107e) (w 0x1f8438b80331526 0x2a044bd80150006 0x1e744de40338042 0x1a0c001800123ce)) (q (w 0x2b6400a899d085a 0xcc56b806d015b 0x2674216897b0002 0x19c0fe4033802a) (w 0xc000807b0cce 0xcc010897b002a 0x6e00d8a928043 0x5482e809f1bf9))) (q (q (w 0x2b5a019c0030ba2 0x49c00d8033015a 0x54000899d0d06 0xaba00dc97b0042) (w 0x25ec0128ad9025e 0xdbc001801b0cce 0x86010801515a2 0x19c54981f315b1)) (q (w 0x5400186670042 0x403c40218036 0x2b5c00d801512f6 0x1714064401b8042) (w 0xaac021851f0dae 0x37f2010c09b0996 0xd404f8c490f02 0xc00d801518be)))))) (q (q (q (q (q (w 0x6c01b815b0042 0x15241ff40258006 0x78c0f2840d004e 0xd8c44888510916) (w 0x4b474a884106e6 0x2b1456883cd139e 0x5aa013cad7085a 0x45d982972282)) (q (w 0x25ec01b8a93025e 0x84001801b0b86 0x9c56b842d02b6 0x4bc4ce8683004a) (w 0x25ec00180371526 0x8600d8001002a 0x1b5c44a858d00a1 0x132c155848d0a3e))) (q (q (w 0x254c20383730136 0xc648468e49203e 0x1d2c7f08abb0e5e 0x26f423586730232) (w 0xdc5498ad1058e 0x843338ad912f6 0x9600a801b0006 0x2fd2019c4eb13fd)) (q (w 0x3eac4a982770fe2 0x2b5c2178b811122 0x542418ad1004a 0x6c01b8a93025e) (w 0x96010897b0006 0x8400186670445 0x326456b4021804a 0x540008021004b)))) (q (q (q (w 0x6c01b8a93025e 0x2242010c97b0006 0x10b40108d5722e2 0x2a4c4ce868315a2) (w 0x54001801b006e 0xd2c08c87508043 0x170c6e48ec31722 0x86001801b0042)) (q (w 0x8456b800f1339 0xc05a801a801f 0x5433381f28043 0x8456c80371526) (w 0x94001801b001e 0x6c01b8a93025e 0x44bd8003002a 0xe141bc876c8007))) (q (q (w 0x8444de82650436 0x33a2007c0030306 0x174478082870cd2 0x6e09b83fa802b) (w 0x182433486a117be 0x349c2e88e331e02 0x2a4c0c1827b002a 0x155c6c140158006)) (q (w 0x3abc24f80871a2e 0x424162844f19ce 0x35943bf847923ae 0x9602e822c8043) (w 0x40d428d802118e9 0xfc44de826508f2 0x2a0400182110306 0x565238ad9002a))))) (q (q (q (q (w 0x3792010c8e915ad 0x5f414383b30236 0x2ed449588190872 0x17445588ad7133a) (w 0x8e42f740518006 0x17402889bc80bb 0x2ac4540859f15ae 0x2b5c4ce81bb133a)) (q (w 0x56568801515b2 0x187c7ca8579084d 0x13ac0c1841b1c7a 0x189c4f34051851a) (w 0x56001801500bb 0x19e4f389f10005 0x2ccc359867714c9 0x123c45a88971526))) (q (q (w 0x167c4f3806706de 0x2b4400180011502 0x544ce842d049e 0x360c107406d9562) (w 0x84c56c8be9137a 0x1e627580030146 0x22440bc8b750401 0x1e4216824f1aae)) (q (w 0x2ac400a806d13ce 0x56568899d0006 0x296478683a500c1 0x246c1d98a930236) (w 0x24ac40c84390006 0x2b5c21c89e70f6a 0x1b60008a47005e 0x13d40d78d5505d5)))) (q (q (q (w 0xf8c74d8097073e 0x3cc085926107ca 0x1e60c183f5057e 0x1b4241800313ce) (w 0x40da03dc99d002a 0x92025c0030096 0x60c6ee826701be 0x21e76d88c7203e)) (q (w 0x2dd4391812519d5 0x254c125848f1122 0x3a2c03080810f02 0xdbc216817722fa) (w 0x3774188800d15a2 0x2a4c09980030306 0x33844de40618096 0x1fc40138231046e))) (q (q (w 0x12c549813300c2 0xc4400684830002 0x2b6400181831bba 0x2674036807b13ce) (w 0xfc447e4015802a 0xb8452c801a804f 0x349a00dc5d11442 0xa8c462404b84f6)) (q (w 0x934203845f12a6 0x2b5c0d68007093e 0x4cc00a8393001e 0xea423c8265133a) (w 0x8444de8d65074e 0x34f2003c00307e2 0x117c4a982cb0656 0x19dc24f8b0f13b2)))))))) (q (q (q (q (q (q (q (w 0x41c01280db15ae 0x359428d83a7000e 0x8444de826508f2 0x544ce804b1526) (w 0xc1f881831502 0x1c00d8014800f 0x3ae2007c0031562 0x26f43b4832d064a)) (q (w 0x4240078a930422 0x2ac40c183f1000e 0x291c54080150006 0x158c4c38a92800f) (w 0x2b5c13f80150fda 0x291c0018007005e 0x197c0a88ad8800f 0x6a2007c5df0006))) (q (q (w 0x22d435892591122 0x4cc1278ee1198a 0x12e00d8a92804b 0x5400183f505ed) (w 0x94025406193ce 0x2b14533800115b2 0x26740038a81002a 0xc03089e71562)) (q (w 0x2b5c11b91e6804b 0x1e7400789bd15b2 0x944ce842d0002 0x29d41a3400f800e) (w 0x1dd43be87cf063e 0x2d242d88f011346 0x314331917d074a 0x543f0871715b2)))) (q (q (q (w 0xc0c180250906 0x2a4c0108061000e 0x149a003c99d001e 0x3e47c91410132) (w 0x2d0c70981411c21 0x86146817d050e 0x49a430f87811dd1 0x84012c4eb0306)) (q (w 0x5400389e70043 0x15d401a404b8006 0x12c00a80030306 0x2ee45344061800e) (w 0x170c030828d125e 0xc00a80070096 0x360c2aa898c800f 0x2d7c2ec8166802b))) (q (q (w 0x18638b91be8097 0x1c00182730139 0xce47808bb680db 0x1ee2e8819302fa) (w 0x291c0018705000d 0x183c10e81028103 0x98c3f284f10d3a 0x1cb40da409b868a)) (q (w 0x95c7f28eab11ce 0xdbc37d859f00fa 0x19bc1a2826280fb 0x5f418480eb1b06) (w 0x276001800713ce 0x1f4211870d0865 0x2744a983db1d3e 0x44f38ad10df6))))) (q (q (q (q (w 0x19dc184813480fb 0x10bc1ed887d12a6 0x2a4c3fb807d15ae 0xc000817d00f6) (w 0x2b442cf89e7000e 0x1c5203dcab10906 0x10ac40385db11e2 0x355c2318467085e)) (q (w 0x33344768899091a 0x167c11086b71d56 0x26f4121836f0df6 0x4568808100f6) (w 0x2a044f386d9158a 0x5203dc0671562 0x37d4060401582fa 0x279c00186cb0ed2))) (q (q (w 0x368203ec07b000e 0xa1c2e883391e02 0x1ec16c89e6813b 0xc0038f3304b6) (w 0x5f40c9809c813f 0xb7c16a8506813b 0x1de426b84b70b1a 0x1c6c571860f0dae)) (q (w 0x40c30885d7038a 0xd6c5628d83131a 0x28c38c8f028147 0x24fc39540a386b6) (w 0x7341e18a690aae 0x2ec3bc815d071e 0x118400a87190b82 0x24ac40c80a31466)))) (q (q (q (w 0x96c3da92590fe6 0x229c8d5812302fa 0x254c1f583df11c6 0x326408d842f07b6) (w 0x2a4c0008ab1148e 0x2b5c0018007013a 0x27c56c89e70d96 0x1ec0338a8100fa)) (q (w 0xc00d89e6802b 0x844001401b80f6 0x26f4523801b1526 0x3802033ca81002a) (w 0x3af4078812523aa 0x1c5c03086e11bea 0x108c39687fd1a26 0x308c17c87c715ae))) (q (q (w 0x1b2c121868908d6 0x400d91ab15b2 0x1ec55889e7000e 0x560338015137a) (w 0x2a4a00dc4f12245 0xc00a800700ca 0x53c00d8b8e80c3 0x6e4f380070006)) (q (w 0x11ac3da8be30af9 0x1b400a4065885e 0x279c188800280cf 0x1e0462585ec80db) (w 0xc6c27a82c90f0a 0x1f0203dc13b2002 0xc5429886c90bb2 0x1b545ba803b0a9e)))))) (q (q (q (q (q (w 0x116484782b31122 0x1b2c39180390846 0x1842ef8ad104e6 0x1ec4de8ad908d6) (w 0x60c6ee898d1dd6 0x6c033866700da 0x1c4f380150102 0x19456c40398006)) (q (w 0x26f4033803915ae 0x456880810036 0xc44891401b802a 0x7c5238067031a) (w 0x1c00180150036 0xc02e800793ce 0x1c4f38021002b 0x1b74534401b8006))) (q (q (w 0x5400d8f4f125e 0x279c003828d09d6 0x10b400e40038006 0x564b5898f000f) (w 0xa00dcc530351 0x1e3c56a401d8366 0x58c43f86b0803f 0x865c0819b11c6)) (q (w 0x23b465b87270d59 0x167c42188471156 0xee4b08a968073 0x19dc65b8c1b0d59) (w 0x167c760883509ae 0x4e40c3867480bb 0x12dc6fb86771e2e 0x67408d8bcd0bee)))) (q (q (q (w 0x102c11f805d02c6 0x167c03f80090072 0xe60048d590ba2 0xe401d82e30161) (w 0xe400f8ab88073 0x19ac468401f8012 0x7c34c40399d92 0xc0048001003a)) (q (w 0x7c46e8002803f 0x301a00fc01f150a 0x2a2a01dcbcd10f2 0x2a5a02eca3f1922) (w 0x324454440619926 0x197c047813c80cf 0x174410a8d3f20ba 0x23c32e800c80db))) (q (q (w 0x1944db407b8d2a 0x2e0a032ca3f157e 0x20d433090510076 0x854156807b0296) (w 0x7c000806d01ee 0x91c023403b8006 0x4bc1238678808f 0x7c4fa821480db)) (q (w 0x1e3c02e407d8006 0x3dc82880610012 0x7c000821500fa 0x2434c803b0006) (w 0x1ec81b401f8006 0xc402801e8077 0x3842bc9278803f 0x3ddc90f86690e82))))) (q (q (q (q (w 0x1762e88d7f098e 0x18656d9063152d 0x28fa03dcc9101ed 0xff43c7800918c6) (w 0x3f044db407d8006 0x265c2948163018e 0x22a4023803d129a 0x25cc5458255025e)) (q (w 0x1743c7800914b6 0x17f421e87990fea 0x254201ec4830d4a 0x266c06380ed0126) (w 0x298c27e818f000e 0x20602e8a9104aa 0x2a640408fc11375 0x1e643fa805d1522))) (q (q (w 0x120c35285fd087a 0x401e897904aa 0x1f4001801f003a 0x2060c780c6807b) (w 0x2264423834f13ed 0x2044e0804f11da 0x22a402389571342 0x1fd402e8a97025e)) (q (w 0x1a942fe843d0f32 0x25fc12a8a6f0906 0x401e8ad506de 0xc00f801d00fa) (w 0x243ee915c807b 0x195411740478f32 0x120c0048065132e 0x24ac44c8ba90f1e)))) (q (q (q (w 0x1fd421781190f6a 0x120c3cc804701ee 0x7c00e800106de 0x249403e803d0006) (w 0x22428f40478006 0x254434b81a30b8a 0x224479f8cdf1376 0x27d407b842f1702)) (q (w 0xdc5488a99155e 0x1f40238979155e 0xf4001801f003a 0x270432a8db4808f) (w 0x91c11e89571342 0x2b6c2178bc104a2 0x4bc56a89f50232 0x25fc55a8037152e))) (q (q (w 0xc03e803d008e 0xc402801d003e 0xf60f88d06803f 0x2af2023cf1d1479) (w 0x13e52d8abf01d2 0x9544ae801b0341 0x26fa00dc58f00fe 0x267c06b8dad01ba)) (q (w 0x49c08e8bcd1e0a 0x2b6c490801b0236 0x17f421e85d114d6 0x1964350405d80fe) (w 0x268441a80dd1e02 0x46c093816316c6 0x20c2b680211b26 0x1e3c537816d12ae))))))) (q (q (q (q (q (q (w 0x102c2d0805d085e 0x3c74004804f0dea 0x10f47b085d10bbe 0x32010c2550bfa) (w 0x3c045ac810d13aa 0x20d476088cb050e 0x26bc5f2818f08c2 0x2a145418c23085e)) (q (w 0x174400482550042 0xe2010c1b31ec2 0x20d4760850116b2 0x226479f89b5031e) (w 0x3dc21787b51256 0x17447b08021156a 0x2e6a010cf1d0012 0x2a2c097801b8036))) (q (q (w 0xe603f825514b6 0x6e03f82550035 0x40b44d8803d128d 0x25a4528403d825e) (w 0xf40d0801b107e 0x1fc12a82f907b6 0x2a5a00dcd070846 0x1fc12a801b0ace)) (q (w 0x17f4010843d0366 0x1843c780388037 0x242fe843d0036 0x251200dc0210366) (w 0xbe40b989af03e2 0x4bc5418d070846 0x2a14539801520c6 0x5601081b30036)))) (q (q (q (w 0x1d1c0a9922b0edd 0x196c662800d107e 0x1c5c015806b0cde 0x1b44ca87db1a0e) (w 0x3c745448a7700fe 0x545448a8f00f6 0x1a640d98f1d0042 0x1e744db40158012)) (q (w 0x400a401b9552 0x5603e801f0006 0x8654590631579 0x20fc0ea918f1285) (w 0x23a44c5812f05c6 0x26ac3a980e718c6 0x740528a390116 0x7c6318a4b0002))) (q (q (w 0x318c02380150006 0x331a00ec003003e 0x95454a8b371c2e 0xac83184528057) (w 0x2554049918e8057 0x2cdc003899f03aa 0x1d4c5358a9515b6 0x17f421e81b309fa)) (q (w 0x3292003c0a51ec2 0x24010800720c6 0x29401580a51ec2 0x3c7403340079ec2) (w 0x7400380f7014a 0x7c00a8f610002 0x201400186810006 0x1d2403140018006))))) (q (q (q (q (w 0xafc7f586e305fe 0x45b340038d96 0x1fb43bb81b6800f 0x1de438d80fe8013) (w 0x262e487ed0012 0x68441f8b7514a5 0x7615f8100802b 0x7e042809101a5)) (q (w 0xafc1f186d1120d 0x4fc204402187ea 0x10c26785ca8057 0x14cc05b82a303ae) (w 0x14c0714039870e 0x117418f80b916de 0x1fe201ec2050786 0x11e4863805b172e))) (q (q (w 0x2a6a021c17b07e2 0x600380010b9e 0x924093807f0029 0xe0028002800f) (w 0x2afa002c7890001 0x5627e80050006 0x2a9c00889e109f1 0x245c6408adb15a6)) (q (w 0x18ac27e924b0f2e 0x474786771342 0x289401c404795aa 0x9740988a45080e) (w 0x255c2e8889f0882 0x45c7d58aa71382 0x1eb4217878d0052 0x3a3c4d08677008e)))) (q (q (q (w 0x292c12a879b1dca 0x246444c8819002a 0x2b5455f8acd0f2e 0x427e80052496) (w 0x26a01cc0010f16 0xe49314047831e 0xe600081d10002 0xeca027c18f0c19)) (q (w 0x1cc2528423032a 0x19dc738862b0686 0x1bf427e818f009e 0x167c59989191032) (w 0x245c6408cb709ae 0x11e411880011632 0x184c2b7900880b7 0x31c445f812f024e))) (q (q (w 0x1bac37e91311d1e 0x32dc03f8b3309fa 0x458c89171902 0x404a8a9680bb) (w 0xd042a9800a80c3 0x44c006925b0176 0x1144608869d0cda 0x27044ab804f00c2)) (q (w 0x94c55389a11ada 0x1e341188249047e 0x1bf427e8adb00ba 0x245c6408cb709ae) (w 0x2e55f80011632 0x1ad473b805b12ad 0x167c599804f0cee 0x245c6408cb709ae)))))) (q (q (q (q (q (w 0xa0c00080391632 0x79c3f789a11382 0x292c00587ad000e 0x235c3758795000a) (w 0x13f458c8915120a 0x1e00080390dfa 0xb6c26983af07ad 0x20dc0228acf080e)) (q (w 0x1bac37e85fd0ba2 0x2064435890f09fa 0x2464423807500fe 0x4898811d1632) (w 0x1160028ad48017 0xdbc0874007800e 0x2464003825514fa 0x401c86fd1632))) (q (q (w 0x4093916a800f 0x43c580068073 0x40e8800124c6 0x1e240178ada800f) (w 0x13d424d404f8002 0x1bc03b801b106e 0x46c0d0819b1212 0x1bdc35289c320ba)) (q (w 0x47db8919108e 0x6c62384068037 0x2b6c3fd89c320ba 0x13c45d87892052) (w 0xc55e401b8002 0x1882027c4fd005e 0x1fec3e289c3144a 0x40a456d804f0f3a)))) (q (q (q (w 0x4003801b0f12 0x1b2c1a286d48037 0x255c14b84b71382 0x32ec2f489091342) (w 0x1f14097832f02a6 0x40a456d8a97005e 0x211c37b80070f12 0x243c59489191032)) (q (w 0x13e00d80011f6e 0x1e2456d802f1495 0x251a02dc0070002 0xfe4c889b1007e) (w 0x1b2c4a580bf0349 0x2704608890f1652 0x40a456d8a971342 0x16c123823d0f12))) (q (q (w 0x47db801b009e 0xa0c00087951efa 0xbc45d401b8002 0x135c760404f800e) (w 0x67436f816300b7 0x270c82d811b096e 0x12dc385405d80fe 0x423c2f4870d0846)) (q (w 0x3e8419f833d0eba 0x41f4237804d1b16 0x211c44c803f025e 0x10f44878b291032) (w 0xa5c5ee8915120a 0x91c4358ddb0532 0xdbc53e8251047a 0x47db89190dee))))) (q (q (q (q (w 0x11643bf8ce6807f 0x1aa026d1cb07c6 0x44c51284d31ca6 0x2524026818b08b6) (w 0x197c02e89931366 0x8f412889a9007e 0x2f7453e82b5048e 0x13c241836f059a)) (q (w 0x21ac42386f70f2a 0x3edc21e801b1232 0x44078001000e 0x41548fb68037) (w 0x1363ce8980807f 0x1ae436186971279 0xfc02689ad0cc2 0x22642178fab0052))) (q (q (w 0x1fc40008fb71232 0x43ca80151176 0x5600082830f5a 0x2a5c0aa80031175) (w 0x5427e8005157e 0x47db80070036 0x12dc02d86de8007 0x287c4cb40158bf6)) (q (w 0x35dc00a86610cba 0x49c0b18a5f0ba2 0x44c40cf811b025e 0x47db8919108e) (w 0x1984094401580fe 0x1fec4e082331342 0x17440028abf0f3a 0xa60038003002a)))) (q (q (q (w 0xbf442c857d04b1 0xdc40b0403f90ea 0x43e45f8403f807e 0x179c3d7803f06be) (w 0x21ac44c86f70766 0x24144878aef1652 0x23a427e86eb122a 0x206409786930242)) (q (w 0xfe0008fb71232 0x21c47d090932175 0x42ec3ff404d82d2 0x376c5f8829b1d4a) (w 0x82430b804d06be 0x484349803f041a 0x2a5c5e5812f1d42 0x1a9400a8029000a))) (q (q (w 0x21ac42386f7000e 0x243c57789191032 0x6c7db8915120a 0x1fc27e80010dd6) (w 0x4a0c00082830006 0x270c54b40038002 0x43c58002800f 0xe02280010f1a)) (q (w 0xc00ac00512fd 0x41740958c3e8007 0x44543401ba0b6 0x2a9a014c0011512) (w 0x454b8ab5012a 0x1f8400d89c6807f 0xafc5538adb08aa 0xb40088ab48037))))))))) (q (q (q (q (q (q (q (w 0x13f456d89650bbe 0x13f455f801b0002 0x1e3400080030f12 0x464c36f401b8002) (w 0x3af414b84b705b6 0x1fc37e87171a26 0xc58c891910d6 0x6c0028adb157e)) (q (w 0x3ec203401b8002 0x27841948b59113e 0x17448d586cb0082 0x205422d801c805b) (w 0x2b0455340418c32 0xb44e040459496 0xe40f380611342 0x29bc5668a4b09fa))) (q (q (w 0x11458c86fd154e 0x3d4006402d8002 0x46ac47489a1029a 0x6c34b826d152e) (w 0x13600187ed000a 0x13e00081271761 0x8ec4ab8de10011 0x158c54b812f2262)) (q (w 0x270402789a104f2 0xb455a87ed009a 0x1d4c5258aa7008a 0x1455f801b0006) (w 0x10401440098002 0x2ad455f84fd20c6 0x7415284208053 0x2a9c3ce818f152e)))) (q (q (q (w 0x480a00ecabf0052 0x1864369804918ba 0x25f48d58a9702da 0x140c5be40298d96) (w 0x4bc2108297189e 0x29bc56680cb0052 0x744e0823d154e 0x10bc0008abf0ea6)) (q (w 0x11048eb800a803b 0x48144d08d9308c2 0xfc55a803904aa 0x211c37e842f09fa) (w 0x2c6448c89c1031e 0x55454b400b8002 0x7458c800b0f3a 0xb3455380011382))) (q (q (w 0xc00e84830f2a 0x4002801b0012 0x2c11e83688017 0x243c4238aef0f52) (w 0x743758b191232 0x13f40048483085e 0x1400d80010006 0x43c580010f1a)) (q (w 0x4302001c00103a2 0x2a12004c1890752 0x2afc15f8aa71662 0x2b6c0178ab48017) (w 0xc002800a8037 0x36a479685008017 0x18ac5b1401d936a 0x72014c6b10236))))) (q (q (q (q (w 0xa40cd401d806e 0x373c6d481630cee 0xb60028aa68053 0x2e000878d0015) (w 0x2017d0290001 0x2b4c0164039a47a 0x6434e89808083 0x17446d48b6316da)) (q (w 0x11634e91ee8033 0x2844c087531449 0x646cb81650322 0x40148edd047e) (w 0x17ca00ccdcf02c6 0x740ab8e351e52 0x373c01b81630032 0x11462140198ba2))) (q (q (w 0x46ac1ab401d84d2 0x39140c780348053 0x255c0c7801c806f 0x28748c789c11ada) (w 0x2ccc00c8a97025e 0x1e5c48c8917108e 0x6c05087530df2 0x2a14537843d1496)) (q (w 0x3d1a00cc0010bfa 0x6e2ef815702da 0x1e5c37c829315a9 0x20fc4228b29122e) (w 0x11c4e0401d8002 0x1e543a98a190fee 0x747dd89570906 0x45444d086a5025e)))) (q (q (q (w 0x42fe843d14de 0x2fac0358028808b 0x45444d0804515aa 0x7412a819b02c6) (w 0x2a1400d8a97025e 0xdc4e04029957e 0x34ec56a8a190836 0xa455a8c4d08e6)) (q (w 0x4bc00e8fbb12ae 0x120c166801b152e 0x29bc54284eb0032 0xc3ca8005157e) (w 0x17f421e80010016 0x6440780008033 0x640208c8c8033 0x400c8d1d0002))) (q (q (w 0x1a7c6c484068033 0x6200dc269072e 0x6a00cc0010f16 0x1e2c005401b8b8e) (w 0x3b0c814400b8002 0x2a140008ad515f6 0xba00ec003000a 0x743a98afb056e)) (q (w 0x40018005150a 0xa60528ad4803b 0x32ec34d82971019 0x233400d88190562) (w 0x3f6c27591ab12ae 0xb8c41f9029231e 0x45c09790631496 0x27040148a97154e)))))) (q (q (q (q (q (w 0x2ebc4d08a850f5a 0x2a1200dc00115aa 0x1502014cad5014a 0x331c8c78d9b0d0e) (w 0x10dc171883f11c6 0x45c097828b24e2 0x6c11f8029152e 0x8c553401b8f5a)) (q (w 0x2ebc4d08a851382 0x6c5378acd0b36 0x2c5454b40238002 0x1e5c4878b290046) (w 0x7455a801b0df2 0x2c00c80010006 0x54000878d000a 0x5fc4e284f68007))) (q (q (w 0xefc55080211a4a 0xf1c4a589f10b02 0x240c4d2400b8006 0x1e4001401595ee) (w 0x6413f80148033 0x2c01740158006 0x1400a8abe8017 0x498c0058753005a)) (q (w 0x25c178400b8002 0xafc010816d02ea 0x2a00ac00307ea 0x52005c0010f1a) (w 0x4200ac5df000a 0xa0c000401191be 0x5f42ee80a88033 0x5400880188037)))) (q (q (q (w 0xc00086d90016 0x33dc4fd86c88017 0x40a2008d1e9039e 0x2b6a005c0010016) (w 0x2e540cc401591d2 0x1a848018623208a 0xb4461a4019a06e 0x6140a1401d8882)) (q (w 0x60c12d88f518c2 0x154780801c8043 0x2a1200ec2870ba2 0x3c0456d8019079e) (w 0x259c2e88ec11e62 0xc0c1800b0326 0x17f44e08243087a 0x42c200cc001156a))) (q (q (w 0x64c4b386b51fda 0x382011c2430006 0x18347bd88b10a76 0x35bc01186770d0e) (w 0x119c231842b21e2 0x353c6eb88991666 0x1e5c1b68919122e 0x18454b807112ae)) (q (w 0x2c0c989670032 0x90c21e80030306 0x455a85fd1382 0x3c0480185f48033) (w 0xc0c185d1206e 0xa66628f9a8047 0xb654b8aa50266 0x2ad400c89a10046))))) (q (q (q (q (w 0x15e428e40198002 0x23472480238c3e 0x4ec0a380610332 0xc0c18aab0292) (w 0xaa01bc019156a 0x60c00085d1196a 0x2a9401440418006 0xdc014c041152e)) (q (w 0x455a80190236 0x6ac00e803e8033 0x60c0c9825b0042 0x17f452580190006) (w 0x3c048b7401d800a 0xb400181830ba2 0xa1c55a801d1342 0x140008a4b0032))) (q (q (w 0x2b6a00ec0030306 0x12d466384231f3a 0x255c1b682571bae 0x34ac28985bb0cee) (w 0x66400681a71c92 0xfb44148061152e 0x96c0a4813b028e 0x2c0c989671556)) (q (w 0xc0c182870002 0x7408d80290236 0x145258ab50032 0x19f400640198002) (w 0x7600182732032 0x2a0c54a83a32401 0x3bf4315866712aa 0x9cc0058423085e)))) (q (q (q (w 0x16f43f840298006 0x219436186c1001a 0xc5c780010f2a 0xacc855402d8d2e) (w 0x2b840618561189a 0x60c0d5800b006a 0x3ba01bc00304e6 0x2c642d18919105e)) (q (w 0x255c1208037150a 0x7456a8d1f0156 0x199c0088efd040a 0x2c211842f15b6) (w 0x6ac0348ddd0d4a 0x270400182730306 0xa3481440378002 0x64c04688f5186a))) (q (q (w 0x60c00082730356 0x33f201fc0190006 0x7401e85090f92 0x44dc05d849d09ae) (w 0xc4461a800d189a 0x4464184804b010a 0x2264640911512ae 0x2a1458c8919122e)) (q (w 0x64c4e08037007e 0x1a46ee80010016 0x6413981830356 0x122200ec0050006) (w 0xb7401482b51ef2 0xdb444c886b1652 0x2c644ab8919121e 0x1e14542840702ce))))))) (q (q (q (q (q (w 0x3a140108059203e 0x745c7879d0d2e 0x60c0d58069000a 0x6413980010016) (w 0x2f1488a401d8006 0xe9c7bc40218016 0x2f541ad815d1462 0x127407c80530fe2)) (q (w 0x844ab91190176 0x46c3ca8adb085e 0x69c00080051382 0x377400982731052) (w 0x101c00c8f130302 0xc00e813b028e 0x34ac2898e5c8053 0x24145f040378332))) (q (q (w 0x245c48a886b1902 0xdc5428b191232 0x2b5400580210846 0x199413986a50022) (w 0x3c4c0c08ddd0026 0xde00084070006 0x1ac1cc87291cb9 0x14c02f80d51a56)) (q (w 0x255c88c80bb01f2 0x19940148011006e 0x20a46ee81a70026 0x1a9400580051382) (w 0x64789811b04e6 0x4ec0a384070302 0xb2008c003003a 0x199482181ed1cba)))) (q (q (q (w 0x17c79e8013044e 0x445c786971bba 0x51c2038f130302 0x64139801d0276) (w 0x3b643c340118006 0x407c1d485d90d2a 0x1e9c0e94013989a 0xec54b40138026)) (q (w 0x60c6ee89a111d2 0x460c003401d8006 0x4c5ca40078236 0x6ac0428091080e) (w 0x9f40c18ddd178e 0x44a456a40138006 0x22646628d570c56 0x2a5c3cb8919121e))) (q (q (w 0x255c13e80130082 0x7456d80070042 0x27044d0842d046e 0x64000800b000a) (w 0x3ab2003c0110006 0x21c20c8311202e 0x40cc00f81411b56 0x407c133800b0356)) (q (w 0x3a2c3c2817d1bba 0x2c12009c0030d2e 0x10641168dd90b06 0x5200ed01f1b56) (w 0x44640fc80d9002e 0x57c00e803107a2 0x377454b878514ba 0x1e7480f8e8b0026))))) (q (q (q (q (w 0x99c34b80051342 0x440038b8f02fa 0x420880030032 0x23402b8516800b) (w 0x2c001800100b2 0x13b4011860c800f 0x4600380030302 0x446a8850d1a09)) (q (w 0xc0c080010016 0x4e43980008023 0xc04c8407051a 0x5600580010de6) (w 0x5e04c828d080d 0x6600b80330925 0x2c00086f30025 0x13ac0118e3c8027))) (q (q (w 0x4600880150026 0x2ae2003c0071e71 0x1c00c800f801e 0x437986f9006a) (w 0x4e00181830016 0x1bcc37c800f0005 0x84a007c00b0002 0x1c007801709d6)) (q (w 0x60c00980110036 0x1bf401c40078006 0x140058001000e 0x2fb43a98026800b) (w 0x14001800104fe 0x14408a400789fa 0xfc4003802f004a 0x10a003c0050006)))) (q (q (q (w 0x9942ee83f113ca 0x14001800702fa 0x400c01585f4800f 0x174481b827b1e02) (w 0xc35283430306 0x3e00380050002 0x3e00792630001 0x2f5400680bd01f9)) (q (w 0x2493084f10716 0x101c1378c4d069a 0x8d40d88af7014e 0x2c007827f1bba) (w 0x60c00283f1000e 0xea43fc40098006 0x60c13283f11aca 0xc004800508f2))) (q (w 0xc37e923c8007 0xa0c000800b000e 0x77463a40018002 0x1600086da8007) (w 0x1456c80010006 0x116e6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h59 h64 h91 h108 h114 h116 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z721,Z4021,Z721,Z721⟩,Z1437,(R (R Z2192 u41 41) u44 44)⟩,⟨⟨Z162,Z3568,Z162,Z162⟩,⟨Z823,Z4111,Z823,Z823⟩,(R Z1603 u127 127),Z2388⟩,⟨⟨Z405,Z3827,Z405,Z405⟩,(R u85 Z1062 85),Z1831,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z547,Z3940,Z547,Z547⟩,Z1217,(R u101 Z1996 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z759,Z4039,Z759,Z759⟩,Z1496,(R u101 Z2316 101)⟩,⟨⟨Z186,Z3645,Z186,Z186⟩,⟨Z920,Z4129,Z920,Z920⟩,Z1654,(R Z2432 u127 127)⟩,⟨⟨Z465,Z3874,Z465,Z465⟩,(R u85 Z1105 85),(R u37 Z1873 37),Z2795⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z3960 u127 127),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u121 (R u91 Z1265 91) 121),Z2029,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z785,Z4073,Z785,Z785⟩,Z1532,Z2344⟩,⟨⟨Z291,Z3694,Z291,Z291⟩,⟨Z972,Z4154,Z972,Z972⟩,Z1749,(R Z2483 u108 108)⟩,⟨⟨Z491,Z3901,Z491,Z491⟩,(R u21 Z1143 21),(R u37 Z1908 37),Z2832⟩,⟨⟨Z645,(R Z3980 u127 127),Z645,Z645⟩,Z1328,Z2053,Z3188⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z807,Z4093,Z807,Z807⟩,Z1553,Z2368⟩,⟨⟨(R Z349 u69 69),Z3758,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1017,Z1788,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z511,Z3922,Z511,Z511⟩,Z1190,(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨Z693,Z4000,Z693,Z693⟩,(R (R u91 Z1390 91) u123 123),Z2135,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z725,Z4025,Z725,Z725⟩,Z1446,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨Z174,Z3608,Z174,Z174⟩,⟨Z830,Z4115,Z830,Z830⟩,(R (R Z1628 u28 28) u64 64),Z2392⟩,⟨⟨(R u65 Z434 65),Z3831,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1069 85),(R Z1842 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u91 Z554 91),Z3944,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1221,(R u101 Z2000 101),(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z773,Z4044,Z773,Z773⟩,Z1507,Z2325⟩,⟨⟨Z191,Z3654,Z191,Z191⟩,⟨(R u114 Z924 114),Z4134,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1658,Z2439⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,(R u85 Z1109 85),(R u37 Z1885 37),Z2799⟩,⟨⟨Z612,Z3964,Z612,Z612⟩,(R u121 (R u91 Z1277 91) 121),Z2035,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z790,Z4077,Z790,Z790⟩,Z1538,Z2348⟩,⟨⟨(R Z297 u69 69),Z3712,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z982 91),Z4158,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1753,(R Z2487 u108 108)⟩,⟨⟨Z498,Z3908,Z498,Z498⟩,(R u85 Z1158 85),(R u37 Z1912 37),Z2851⟩,⟨⟨Z651,Z3984,Z651,Z651⟩,(R Z1338 u122 122),Z2057,Z3199⟩⟩,⟨⟨⟨Z141,Z3514,Z141,Z141⟩,⟨Z811,Z4098,Z811,Z811⟩,Z1562,Z2372⟩,⟨⟨Z372,Z3762,Z372,Z372⟩,Z1029,Z1798,(R Z2646 u123 123)⟩,⟨⟨Z517,Z3927,Z517,Z517⟩,Z1196,(R u37 Z1960 37),Z2889⟩,⟨⟨Z700,Z4007,Z700,Z700⟩,(R u91 Z1421 91),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z741,Z4030,Z741,Z741⟩,(R u85 Z1475 85),Z2276⟩,⟨⟨Z178,Z3615,Z178,Z178⟩,⟨(R u85 (R u65 Z868 65) 85),Z4120,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1635,Z2409⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1078 21),Z1848,Z2768⟩,⟨⟨(R u91 Z558 91),Z3950,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1225,Z2017,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z777,Z4048,Z777,Z777⟩,Z1515,Z2333⟩,⟨⟨(R Z270 u5 5),Z3661,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u114 Z929 114),Z4138,(R u114 Z929 114),(R u114 Z929 114)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z476,Z3882,Z476,Z476⟩,Z1128,(R u101 Z1891 101),Z2812⟩,⟨⟨(R Z616 u108 108),Z3970,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2045,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z794,Z4081,Z794,Z794⟩,Z1542,Z2356⟩,⟨⟨Z308,Z3733,Z308,Z308⟩,⟨Z1002,Z4162,Z1002,Z1002⟩,(R u114 Z1757 114),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z503,Z3914,Z503,Z503⟩,(R u85 Z1168 85),(R u101 Z1933 101),(R Z2858 u127 127)⟩,⟨⟨(R Z666 u69 69),Z3992,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1370 91),(R u121 Z2093 121),(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z151,Z3521,Z151,Z151⟩,⟨Z815,(R Z4102 u127 127),Z815,Z815⟩,(R Z1579 u27 27),Z2376⟩,⟨⟨Z382,Z3810,Z382,Z382⟩,(R Z1039 u116 116),Z1808,Z2655⟩,⟨⟨(R Z538 u27 27),Z3931,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1201,(R u37 Z1972 37),(R Z2907 u116 116)⟩,⟨⟨Z705,Z4011,Z705,Z705⟩,(R u91 Z1426 91),Z2161,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z748,Z4035,Z748,Z748⟩,(R u85 Z1487 85),(R u101 Z2304 101)⟩,⟨⟨Z182,Z3619,Z182,Z182⟩,⟨Z894,Z4124,Z894,Z894⟩,Z1646,Z2417⟩,⟨⟨Z455,Z3864,Z455,Z455⟩,(R u21 Z1082 21),(R Z1867 u116 116),(R u114 Z2791 114)⟩,⟨⟨(R Z587 u44 44),Z3955,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1229,Z2023,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3428,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,Z4068,Z781,Z781⟩,Z1519,Z2340⟩,⟨⟨Z287,Z3668,Z287,Z287⟩,⟨(R u91 Z967 91),Z4150,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1723,Z2465⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,(R u21 Z1132 21),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,(R (R Z1314 u28 28) u58 58),Z2049,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3473,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z801,Z4086,Z801,Z801⟩,Z1546,Z2362⟩,⟨⟨Z335,Z3747,Z335,Z335⟩,⟨(R Z1011 u28 28),(R Z4166 u127 127),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1770,Z2594⟩,⟨⟨Z507,Z3918,Z507,Z507⟩,Z1180,(R u101 Z1937 101),Z2875⟩,⟨⟨Z671,Z3996,Z671,Z671⟩,(R u91 Z1379 91),(R u121 Z2106 121),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z158,Z3545,Z158,Z158⟩,⟨Z819,Z4107,Z819,Z819⟩,(R u91 Z1585 91),Z2383⟩,⟨⟨Z401,Z3823,Z401,Z401⟩,(R u21 Z1050 21),Z1814,Z2665⟩,⟨⟨Z543,Z3936,Z543,Z543⟩,Z1213,(R u101 Z1986 101),(R Z2911 u116 116)⟩,⟨⟨Z715,(R Z4015 u127 127),Z715,Z715⟩,(R u91 Z1430 91),(R Z2168 u122 122),Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z722,Z4022,Z722,Z722⟩,Z1438,Z2207⟩,⟨⟨Z164,Z3569,Z164,Z164⟩,⟨Z824,Z4112,Z824,Z824⟩,Z1606,Z2389⟩,⟨⟨Z406,Z3828,Z406,Z406⟩,(R u85 Z1064 85),Z1834,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u91 Z548 91),Z3941,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1218,(R u101 Z1997 101),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z770,Z4040,Z770,Z770⟩,Z1500,(R u101 Z2317 101)⟩,⟨⟨Z187,Z3649,Z187,Z187⟩,⟨Z921,Z4130,Z921,Z921⟩,Z1655,(R Z2434 u127 127)⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,(R u85 Z1106 85),(R u37 Z1876 37),(R u114 Z2796 114)⟩,⟨⟨Z597,Z3961,Z597,Z597⟩,(R u121 Z1268 121),Z2030,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩⟩,⟨⟨⟨Z87,Z3436,Z87,Z87⟩,⟨Z787,Z4074,Z787,Z787⟩,Z1533,Z2345⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨(R u91 Z979 91),Z4155,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u114 Z1750 114),(R Z2484 u108 108)⟩,⟨⟨Z492,Z3903,Z492,Z492⟩,(R u21 Z1144 21),(R u37 Z1909 37),Z2838⟩,⟨⟨Z647,Z3981,Z647,Z647⟩,Z1331,Z2054,Z3192⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z808,Z4095,Z808,Z808⟩,Z1556,Z2369⟩,⟨⟨(R Z352 u69 69),Z3759,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1018,Z1791,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z512,Z3923,Z512,Z512⟩,Z1191,Z1957,(R Z2885 u64 64)⟩,⟨⟨Z694,Z4003,Z694,Z694⟩,(R (R u91 Z1391 91) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z730,Z4027,Z730,Z730⟩,Z1447,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨Z175,Z3610,Z175,Z175⟩,⟨(R u21 (R u1 Z836 1) 21),Z4117,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1629 u28 28) u64 64),Z2402⟩,⟨⟨(R u65 Z437 65),Z3832,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1843 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u91 Z555 91),Z3946,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1222,Z2009,(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z774,Z4045,Z774,Z774⟩,Z1511,Z2329⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨(R u114 Z925 114),Z4135,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u37 (R u1 Z1666 1) 37),Z2444⟩,⟨⟨Z473,Z3879,Z473,Z473⟩,(R u85 Z1110 85),(R u37 (R Z1888 u5 5) 37),Z2803⟩,⟨⟨(R Z613 u108 108),Z3966,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u121 Z1280 121),Z2042,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3449,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z791,(R Z4078 u127 127),Z791,Z791⟩,Z1539,Z2349⟩,⟨⟨(R Z298 u69 69),Z3713,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z985,Z4159,Z985,Z985⟩,(R u114 Z1754 114),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z500,Z3909,Z500,Z500⟩,(R u85 Z1159 85),(R u37 Z1913 37),(R Z2853 u127 127)⟩,⟨⟨Z654,Z3987,Z654,Z654⟩,(R Z1339 u122 122),Z2058,Z3204⟩⟩,⟨⟨⟨Z146,Z3515,Z146,Z146⟩,⟨Z812,Z4099,Z812,Z812⟩,Z1563,Z2373⟩,⟨⟨Z375,Z3763,Z375,Z375⟩,Z1036,Z1799,Z2652⟩,⟨⟨Z519,Z3928,Z519,Z519⟩,Z1197,(R u37 Z1961 37),Z2899⟩,⟨⟨Z701,Z4008,Z701,Z701⟩,(R u91 Z1422 91),(R (R Z2142 u41 41) u58 58),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z742,Z4031,Z742,Z742⟩,(R u85 Z1481 85),(R u37 Z2278 37)⟩,⟨⟨Z179,Z3616,Z179,Z179⟩,⟨(R u85 (R u65 Z873 65) 85),Z4121,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1642,Z2412⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1079 21),Z1851,(R Z2776 u50 50)⟩,⟨⟨Z565,Z3951,Z565,Z565⟩,Z1226,Z2019,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z778,(R Z4049 u127 127),Z778,Z778⟩,Z1516,Z2335⟩,⟨⟨(R Z272 u5 5),Z3663,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z930,Z4139,Z930,Z930⟩,(R u101 (R u65 Z1703 65) 101),(R Z2459 u64 64)⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,Z1129,(R u101 Z1894 101),Z2813⟩,⟨⟨(R Z617 u108 108),Z3971,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2046,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z795,Z4082,Z795,Z795⟩,Z1543,Z2358⟩,⟨⟨Z331,Z3735,Z331,Z331⟩,⟨Z1005,Z4163,Z1005,Z1005⟩,(R u114 Z1758 114),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z504,Z3915,Z504,Z504⟩,(R u85 Z1169 85),(R u101 Z1934 101),Z2859⟩,⟨⟨(R Z668 u69 69),Z3993,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1372 91),(R u121 Z2096 121),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z152,Z3522,Z152,Z152⟩,⟨Z816,Z4103,Z816,Z816⟩,(R u91 Z1580 91),Z2377⟩,⟨⟨Z389,Z3813,Z389,Z389⟩,(R Z1040 u116 116),Z1809,Z2656⟩,⟨⟨Z539,Z3933,Z539,Z539⟩,Z1202,(R u37 Z1974 37),(R Z2908 u116 116)⟩,⟨⟨Z709,Z4012,Z709,Z709⟩,(R u91 Z1427 91),(R (R Z2164 u108 108) u122 122),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z749,Z4036,Z749,Z749⟩,(R u85 Z1488 85),(R u101 Z2310 101)⟩,⟨⟨Z183,Z3620,Z183,Z183⟩,⟨Z897,Z4126,Z897,Z897⟩,Z1650,Z2421⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R u21 Z1085 21),(R (R Z1868 u108 108) u116 116),(R u114 Z2792 114)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3957,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1230,Z2025,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3430,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z782,Z4069,Z782,Z782⟩,Z1527,Z2341⟩,⟨⟨Z288,Z3670,Z288,Z288⟩,⟨Z969,Z4151,Z969,Z969⟩,Z1727,Z2470⟩,⟨⟨Z486,Z3895,Z486,Z486⟩,(R u21 Z1133 21),Z1905,Z2824⟩,⟨⟨Z628,Z3977,Z628,Z628⟩,Z1316,Z2050,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z804,Z4089,Z804,Z804⟩,Z1547,Z2365⟩,⟨⟨Z343,Z3749,Z343,Z343⟩,⟨(R Z1013 u28 28),(R Z4167 u127 127),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1773,Z2613⟩,⟨⟨Z508,Z3919,Z508,Z508⟩,Z1182,(R u101 Z1938 101),(R Z2880 u64 64)⟩,⟨⟨Z678,Z3997,Z678,Z678⟩,(R u91 Z1381 91),(R u121 Z2109 121),Z3301⟩⟩,⟨⟨⟨Z159,Z3546,Z159,Z159⟩,⟨Z820,Z4108,Z820,Z820⟩,Z1587,Z2385⟩,⟨⟨Z402,Z3824,Z402,Z402⟩,(R u21 Z1052 21),Z1817,Z2666⟩,⟨⟨(R u91 Z544 91),Z3937,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1214,(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨Z718,(R Z4016 u127 127),Z718,Z718⟩,Z1433,(R (R Z2169 u108 108) u122 122),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z723,Z4023,Z723,Z723⟩,Z1439,Z2214⟩,⟨⟨Z172,Z3570,Z172,Z172⟩,⟨Z825,(R Z4113 u127 127),Z825,Z825⟩,Z1620,Z2390⟩,⟨⟨(R u1 Z408 1),Z3829,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1065 85),(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u91 Z550 91),Z3942,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1219,(R u101 Z1998 101),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z4041,Z771,Z771⟩,Z1501,(R u101 Z2320 101)⟩,⟨⟨Z188,Z3651,Z188,Z188⟩,⟨(R u114 Z922 114),Z4131,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1656,Z2435⟩,⟨⟨Z470,Z3876,Z470,Z470⟩,(R u85 Z1107 85),(R u37 Z1879 37),(R u114 Z2797 114)⟩,⟨⟨Z603,Z3962,Z603,Z603⟩,(R u121 Z1271 121),Z2031,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨Z788,Z4075,Z788,Z788⟩,Z1536,Z2346⟩,⟨⟨(R Z294 u69 69),Z3708,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z980 91),Z4156,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1751,Z2485⟩,⟨⟨Z495,Z3906,Z495,Z495⟩,(R u85 Z1156 85),(R u37 Z1910 37),Z2839⟩,⟨⟨Z648,Z3982,Z648,Z648⟩,(R Z1336 u122 122),Z2055,Z3193⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z809,Z4096,Z809,Z809⟩,Z1557,Z2370⟩,⟨⟨Z353,Z3760,Z353,Z353⟩,Z1020,Z1796,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z513,Z3925,Z513,Z513⟩,Z1193,Z1958,Z2887⟩,⟨⟨Z697,Z4004,Z697,Z697⟩,(R (R u91 Z1392 91) u123 123),(R (R Z2139 u41 41) u44 44),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z731,Z4028,Z731,Z731⟩,(R u21 Z1461 21),(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z176,Z3613,Z176,Z176⟩,⟨(R u21 (R u1 Z842 1) 21),Z4118,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1631 u28 28) u64 64),Z2404⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1076,(R Z1844 u44 44),Z2753⟩,⟨⟨Z556,Z3948,Z556,Z556⟩,Z1223,Z2011,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z775,Z4046,Z775,Z775⟩,Z1512,Z2330⟩,⟨⟨Z258,Z3658,Z258,Z258⟩,⟨(R u114 Z927 114),Z4136,(R u114 Z927 114),(R u114 Z927 114)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z474,Z3880,Z474,Z474⟩,(R u85 Z1111 85),(R u101 Z1889 101),Z2806⟩,⟨⟨(R Z614 u108 108),Z3968,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1288,Z2043,Z3158⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z792,Z4079,Z792,Z792⟩,Z1540,Z2353⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨Z989,(R Z4160 u127 127),Z989,Z989⟩,(R u114 Z1755 114),(R u114 Z2573 114)⟩,⟨⟨Z501,Z3911,Z501,Z501⟩,(R u85 Z1166 85),(R u37 Z1915 37),(R Z2854 u127 127)⟩,⟨⟨Z656,Z3988,Z656,Z656⟩,(R Z1340 u122 122),Z2060,(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z149,Z3517,Z149,Z149⟩,⟨Z813,Z4100,Z813,Z813⟩,Z1573,Z2374⟩,⟨⟨Z378,Z3764,Z378,Z378⟩,(R Z1037 u116 116),Z1800,Z2653⟩,⟨⟨Z521,Z3929,Z521,Z521⟩,Z1199,(R u37 Z1962 37),Z2900⟩,⟨⟨Z703,Z4009,Z703,Z703⟩,(R u91 Z1424 91),(R (R Z2143 u44 44) u58 58),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z743,Z4032,Z743,Z743⟩,(R u85 Z1482 85),(R u37 Z2285 37)⟩,⟨⟨Z180,Z3617,Z180,Z180⟩,⟨(R u85 (R u65 Z875 65) 85),Z4122,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1644,Z2413⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1080 21),(R (R Z1865 u108 108) u116 116),(R Z2778 u50 50)⟩,⟨⟨Z576,Z3952,Z576,Z576⟩,Z1227,Z2020,Z3052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3424,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z779,Z4066,Z779,Z779⟩,Z1517,Z2336⟩,⟨⟨Z284,Z3665,Z284,Z284⟩,⟨Z936,(R Z4140 u127 127),Z936,Z936⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z479,Z3884,Z479,Z479⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2814⟩,⟨⟨Z619,Z3972,Z619,Z619⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2047,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z796,Z4083,Z796,Z796⟩,Z1544,Z2359⟩,⟨⟨Z332,Z3742,Z332,Z332⟩,⟨Z1008,(R Z4164 u127 127),Z1008,Z1008⟩,Z1760,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z505,Z3916,Z505,Z505⟩,(R u85 Z1170 85),(R u101 Z1935 101),Z2860⟩,⟨⟨(R Z669 u69 69),Z3994,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1375 91),(R u121 Z2100 121),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z155,Z3524,Z155,Z155⟩,⟨Z817,Z4104,Z817,Z817⟩,Z1582,Z2379⟩,⟨⟨Z393,Z3816,Z393,Z393⟩,(R Z1041 u116 116),Z1811,Z2657⟩,⟨⟨(R u91 Z541 91),Z3934,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1205,Z1983,Z2909⟩,⟨⟨Z710,Z4013,Z710,Z710⟩,(R u91 Z1428 91),(R (R Z2166 u108 108) u122 122),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3351,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z751,Z4037,Z751,Z751⟩,(R u85 Z1490 85),(R u101 Z2311 101)⟩,⟨⟨Z184,Z3632,Z184,Z184⟩,⟨Z900,Z4127,Z900,Z900⟩,Z1651,Z2426⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,(R u85 Z1103 85),(R (R Z1869 u108 108) u116 116),Z2793⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3958,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1231,Z2026,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z783,Z4070,Z783,Z783⟩,Z1529,Z2342⟩,⟨⟨Z289,Z3680,Z289,Z289⟩,⟨(R u91 Z970 91),Z4152,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1735 u50 50),Z2471⟩,⟨⟨Z488,Z3897,Z488,Z488⟩,(R u21 Z1140 21),(R u37 Z1906 37),Z2826⟩,⟨⟨(R Z643 u5 5),Z3978,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1322,Z2051,Z3186⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z805,Z4090,Z805,Z805⟩,Z1548,Z2366⟩,⟨⟨Z344,Z3752,Z344,Z344⟩,(R Z1014 u28 28),Z1774,Z2636⟩,⟨⟨Z509,Z3920,Z509,Z509⟩,Z1187,(R u101 Z1939 101),(R Z2881 u64 64)⟩,⟨⟨Z688,Z3998,Z688,Z688⟩,(R u91 Z1384 91),Z2112,Z3302⟩⟩,⟨⟨⟨Z160,Z3564,Z160,Z160⟩,⟨Z821,Z4109,Z821,Z821⟩,(R u91 Z1591 91),Z2386⟩,⟨⟨Z403,Z3825,Z403,Z403⟩,(R u21 (R Z1059 u5 5) 21),Z1818,Z2667⟩,⟨⟨Z545,Z3938,Z545,Z545⟩,Z1215,(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨⟨Z719,Z4017,Z719,Z719⟩,Z1435,Z2170,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4024,Z724,Z724⟩,Z1440,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨Z173,Z3591,Z173,Z173⟩,⟨Z829,Z4114,Z829,Z829⟩,(R Z1627 u28 28),Z2391⟩,⟨⟨(R u1 Z417 1),Z3830,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1066 85),(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z551,Z3943,Z551,Z551⟩,Z1220,(R u101 Z1999 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z772,Z4043,Z772,Z772⟩,Z1504,(R u101 Z2322 101)⟩,⟨⟨Z190,Z3653,Z190,Z190⟩,⟨Z923,(R Z4132 u127 127),Z923,Z923⟩,Z1657,Z2437⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,(R u85 Z1108 85),(R u37 Z1880 37),(R u114 Z2798 114)⟩,⟨⟨Z605,Z3963,Z605,Z605⟩,(R u121 (R u91 Z1274 91) 121),Z2034,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3439,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z789,Z4076,Z789,Z789⟩,Z1537,Z2347⟩,⟨⟨(R Z296 u69 69),Z3710,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z981,Z4157,Z981,Z981⟩,(R u114 Z1752 114),(R Z2486 u108 108)⟩,⟨⟨Z496,Z3907,Z496,Z496⟩,(R u85 Z1157 85),(R u37 Z1911 37),Z2842⟩,⟨⟨Z650,Z3983,Z650,Z650⟩,(R Z1337 u122 122),Z2056,Z3198⟩⟩,⟨⟨⟨Z139,Z3512,Z139,Z139⟩,⟨Z810,Z4097,Z810,Z810⟩,Z1561,Z2371⟩,⟨⟨Z365,Z3761,Z365,Z365⟩,Z1023,Z1797,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z516,Z3926,Z516,Z516⟩,Z1195,(R u37 Z1959 37),Z2888⟩,⟨⟨Z698,Z4006,Z698,Z698⟩,(R (R u91 Z1393 91) u123 123),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z736,Z4029,Z736,Z736⟩,(R (R Z1470 u25 25) u61 61),(R Z2222 u123 123)⟩,⟨⟨Z177,Z3614,Z177,Z177⟩,⟨(R u85 (R u65 Z862 65) 85),Z4119,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1632 u28 28) u64 64),Z2408⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1077 21),Z1845,Z2767⟩,⟨⟨(R u91 Z557 91),Z3949,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1224,Z2016,(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,Z4047,Z776,Z776⟩,Z1513,Z2332⟩,⟨⟨Z262,Z3660,Z262,Z262⟩,⟨(R u114 Z928 114),Z4137,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2457 u44 44)⟩,⟨⟨Z475,Z3881,Z475,Z475⟩,(R u85 Z1112 85),(R u101 Z1890 101),Z2811⟩,⟨⟨(R Z615 u108 108),Z3969,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1305,Z2044,Z3178⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z793,Z4080,Z793,Z793⟩,Z1541,Z2354⟩,⟨⟨Z305,Z3716,Z305,Z305⟩,⟨Z1001,(R Z4161 u127 127),Z1001,Z1001⟩,Z1756,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z502,Z3912,Z502,Z502⟩,(R u85 Z1167 85),(R u101 Z1932 101),(R Z2856 u127 127)⟩,⟨⟨(R Z665 u69 69),Z3990,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1369 91),Z2061,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z150,Z3519,Z150,Z150⟩,⟨Z814,(R Z4101 u127 127),Z814,Z814⟩,(R Z1574 u27 27),Z2375⟩,⟨⟨Z379,Z3800,Z379,Z379⟩,(R Z1038 u116 116),Z1801,Z2654⟩,⟨⟨(R Z536 u27 27),Z3930,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1200,(R u37 Z1969 37),(R Z2906 u116 116)⟩,⟨⟨Z704,Z4010,Z704,Z704⟩,(R u91 Z1425 91),Z2152,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z747,(R Z4033 u127 127),Z747,Z747⟩,(R u85 Z1484 85),(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z181,Z3618,Z181,Z181⟩,⟨Z883,(R Z4123 u127 127),Z883,Z883⟩,Z1645,Z2415⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1081 21),(R Z1866 u108 108),(R u114 Z2790 114)⟩,⟨⟨(R Z586 u28 28),Z3954,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1228,Z2022,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z780,Z4067,Z780,Z780⟩,Z1518,Z2339⟩,⟨⟨Z285,Z3666,Z285,Z285⟩,⟨(R Z962 u27 27),Z4148,(R Z962 u27 27),(R Z962 u27 27)⟩,Z1712,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,(R u21 Z1131 21),(R u101 Z1898 101),Z2815⟩,⟨⟨Z621,Z3974,Z621,Z621⟩,(R (R Z1313 u25 25) u58 58),Z2048,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z797,Z4084,Z797,Z797⟩,Z1545,Z2361⟩,⟨⟨Z334,Z3746,Z334,Z334⟩,⟨(R Z1010 u28 28),Z4165,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1765,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z506,(R Z3917 u127 127),Z506,Z506⟩,(R u85 Z1171 85),(R u101 Z1936 101),Z2863⟩,⟨⟨(R Z670 u69 69),Z3995,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1378 91),(R u121 Z2102 121),Z3231⟩⟩,⟨⟨⟨Z156,Z3525,Z156,Z156⟩,⟨Z818,Z4105,Z818,Z818⟩,(R u91 Z1584 91),Z2382⟩,⟨⟨Z400,Z3820,Z400,Z400⟩,(R u21 Z1044 21),Z1813,Z2664⟩,⟨⟨Z542,Z3935,Z542,Z542⟩,Z1206,(R u101 Z1985 101),(R Z2910 u116 116)⟩,⟨⟨Z712,Z4014,Z712,Z712⟩,(R u91 Z1429 91),(R (R Z2167 u108 108) u122 122),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z753,Z4038,Z753,Z753⟩,(R u85 Z1493 85),(R u101 Z2313 101)⟩,⟨⟨Z185,Z3635,Z185,Z185⟩,⟨(R Z906 u50 50),Z4128,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1653,(R Z2429 u127 127)⟩,⟨⟨Z463,Z3873,Z463,Z463⟩,(R u85 Z1104 85),(R (R Z1870 u108 108) u116 116),Z2794⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3959,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1232,Z2028,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z784,Z4072,Z784,Z784⟩,Z1530,Z2343⟩,⟨⟨Z290,Z3689,Z290,Z290⟩,⟨(R u91 Z971 91),(R Z4153 u127 127),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z1737 u50 50),(R Z2482 u108 108)⟩,⟨⟨Z489,Z3900,Z489,Z489⟩,(R u21 Z1142 21),(R u37 Z1907 37),Z2829⟩,⟨⟨(R Z644 u5 5),Z3979,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1325,Z2052,Z3187⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z806,Z4091,Z806,Z806⟩,Z1551,Z2367⟩,⟨⟨(R Z348 u69 69),Z3756,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1015 u28 28),Z1783,Z2639⟩,⟨⟨Z510,Z3921,Z510,Z510⟩,Z1189,(R u101 Z1940 101),(R Z2883 u64 64)⟩,⟨⟨Z691,Z3999,Z691,Z691⟩,(R (R u91 Z1389 91) u123 123),Z2117,Z3303⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z822,Z4110,Z822,Z822⟩,(R u91 Z1596 91),Z2387⟩,⟨⟨Z404,Z3826,Z404,Z404⟩,(R u85 Z1060 85),Z1819,Z2672⟩,⟨⟨(R u91 Z546 91),(R Z3939 u127 127),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1216,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z720,Z4019,Z720,Z720⟩,Z1436,Z2188,Z3319⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
